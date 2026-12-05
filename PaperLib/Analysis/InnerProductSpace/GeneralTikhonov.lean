module

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# General-Form Finite-Dimensional Tikhonov Regularization

General-form $\ell_2$--$\ell_2$ Tikhonov regularization over $\mathbb{R}$ for finite index types
$m, M, N$, minimizing $J_\mu(x) = \frac{\mu}{2}\|A x - b\|_2^2 + \frac{1}{2}\|L x - v\|_2^2$ and
its diagonally damped variant $J_{\mu,\varepsilon}(x) = J_\mu(x) + \frac{\varepsilon}{2}\|x\|_2^2$,
reusing `PaperLib.Matrix.vecL2NormSq` from `PaperLib.Statistics.HighDimensional.SparseRegression`.

## Main declarations

- `HasJointTrivialKernel`, `hasJointTrivialKernel_iff_inf_ker_eq_bot`,
  `exists_coercivity_const_of_hasJointTrivialKernel`.
- `genTikhonovNormal`, `genTikhonovRHS`, `genTikhonovObj`, `genTikhonovSol`,
  `genTikhonovNormal_posDef_iff`, `genTikhonovObj_sub_of_normal_eq`,
  `isMinOn_genTikhonovObj_iff_normal_eq`, `isMinOn_genTikhonovObj_iff_eq_sol`,
  `existsUnique_isMinOn_genTikhonovObj`, `continuousOn_genTikhonovSol`.
- `dampedGenTikhonovNormal`, `dampedGenTikhonovObj`, `dampedGenTikhonovSol`,
  `dampedGenTikhonovNormal_posDef`, `dampedGenTikhonovNormal_mulVec_sol_sub`,
  `dampedGenTikhonovSol_eq_genTikhonovSol_iff`, `vecL2NormSq_dampedGenTikhonovSol_sub_le`,
  `continuousAt_dampedGenTikhonovSol_zero`, `tendsto_dampedGenTikhonovSol_nhdsWithin_zero`.
- `antitoneOn_of_isMinOn_weighted_add`, `antitoneOn_residualNormSq_genTikhonovSol`,
  `strictAntiOn_residualNormSq_genTikhonovSol_iff`, `strictAntiOn_residualNorm_genTikhonovSol_iff`,
  `injOn_residualNormSq_genTikhonovSol_iff`, `strictAntiOn_residualNormSq_genTikhonovSol_zero_iff`.
- `finTwoCoordProj`, `finTwoForwardDiff`, and non-vacuity / sharpness witnesses on `Fin 2`.
-/

@[expose] public section

open Filter Set Topology

namespace Matrix

open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def vecL2NormSq_zero vecL2NormSq_nonneg
  vecL2NormSq_smul vecL2NormSq_eq_zero_iff vecL2NormSq_eq_dotProduct vecL2NormSq_add)

/-! ### 1. Euclidean Squared-Norm Identities and Continuity -/

section Helpers

variable {J : Type*} [Fintype J]

lemma vecL2NormSq_pos_iff {v : J → ℝ} : 0 < vecL2NormSq v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (vecL2NormSq_nonneg v), ne_comm,
    ne_eq, vecL2NormSq_eq_zero_iff]

/-- Continuity of `PaperLib.Matrix.vecL2NormSq` in the product topology on `J → ℝ`. -/
lemma continuous_vecL2NormSq : Continuous (vecL2NormSq : (J → ℝ) → ℝ) := by
  rw [show (vecL2NormSq : (J → ℝ) → ℝ) = fun v ↦ ∑ j : J, (v j) ^ 2 from funext vecL2NormSq_def]
  fun_prop

private lemma dotProduct_transpose_mulVec_left {m N : Type*} [Fintype m] [Fintype N]
    (A : Matrix m N ℝ) (y : m → ℝ) (x : N → ℝ) :
    dotProduct (Aᵀ *ᵥ y) x = dotProduct y (A *ᵥ x) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

/-- Quadratic form identity $x^\top (A^\top A x) = \|A x\|_2^2$ for real matrices. -/
lemma dotProduct_transpose_mul_self_mulVec {m N : Type*} [Fintype m] [Fintype N]
    (A : Matrix m N ℝ) (x : N → ℝ) : dotProduct x ((Aᵀ * A) *ᵥ x) = vecL2NormSq (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_transpose_mulVec_left,
    dotProduct_comm, vecL2NormSq_eq_dotProduct]

private lemma vecL2NormSq_mulVec_sub_expand {m N : Type*} [Fintype m] [Fintype N]
    (A : Matrix m N ℝ) (b : m → ℝ) (xStar d : N → ℝ) :
    vecL2NormSq (A *ᵥ (xStar + d) - b) = vecL2NormSq (A *ᵥ xStar - b) +
      2 * dotProduct (Aᵀ *ᵥ (A *ᵥ xStar - b)) d + vecL2NormSq (A *ᵥ d) := by
  rw [show A *ᵥ (xStar + d) - b = (A *ᵥ xStar - b) + A *ᵥ d by
      rw [Matrix.mulVec_add, sub_add_eq_add_sub],
    vecL2NormSq_add, dotProduct_transpose_mulVec_left]

private lemma mulVec_eq_rhs_iff_inv_mulVec {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} (hM : IsUnit M) (r x : N → ℝ) : M *ᵥ x = r ↔ x = M⁻¹ *ᵥ r := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  refine ⟨fun hx ↦ ?_, fun h ↦ by
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩
  calc x = (1 : Matrix N N ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (M⁻¹ * M) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = M⁻¹ *ᵥ r := by rw [← Matrix.mulVec_mulVec, hx]

private lemma isMinOn_iff_grad_eq_zero {N : Type*} [Fintype N] {J q : (N → ℝ) → ℝ}
    {g xStar : N → ℝ} (hq_nn : ∀ d, 0 ≤ q d) (hq_smul : ∀ t d, q (t • d) = t ^ 2 * q d)
    (hexp : ∀ x, J x - J xStar = dotProduct g (x - xStar) + q (x - xStar)) :
    IsMinOn J Set.univ xStar ↔ g = 0 := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ vecL2NormSq_eq_zero_iff.mp ?_, fun hg x ↦ by
    have := hexp x; rw [hg, zero_dotProduct, zero_add] at this; linarith [hq_nn (x - xStar)]⟩
  by_contra hgn
  set a := q g; set b := vecL2NormSq g; set t := -b / (2 * (a + 1))
  have ha : 0 ≤ a := hq_nn g; have hdiff := hexp (xStar + t • g)
  rw [add_sub_cancel_left, hq_smul, dotProduct_smul, smul_eq_mul,
    ← vecL2NormSq_eq_dotProduct] at hdiff
  have hcalc : t * b + t ^ 2 * a = -(b ^ 2 * (a + 2)) / (4 * (a + 1) ^ 2) := by
    dsimp only [t]; field_simp [show 2 * (a + 1) ≠ 0 by linarith]; ring
  have hlt : -(b ^ 2 * (a + 2)) / (4 * (a + 1) ^ 2) < 0 := by
    rw [neg_div]; exact neg_lt_zero.mpr (div_pos (mul_pos (sq_pos_of_ne_zero hgn) (by linarith))
      (by positivity))
  linarith [hmin (xStar + t • g)]

private lemma continuousAt_inv_mulVec {N : Type*} [Fintype N] [DecidableEq N]
    {F : ℝ → Matrix N N ℝ} {g : ℝ → N → ℝ} {t₀ : ℝ}
    (hF : Continuous F) (hg : Continuous g) (hdet : (F t₀).det ≠ 0) :
    ContinuousAt (fun t ↦ (F t)⁻¹ *ᵥ g t) t₀ := by
  have hdetC : Continuous (fun t ↦ (F t).det) := by simp only [Matrix.det_apply]; fun_prop
  have hadjC : ∀ i j, Continuous (fun t ↦ (F t).adjugate i j) := fun i j ↦ by
    simp only [Matrix.adjugate_apply, Matrix.det_apply]; fun_prop
  rw [continuousAt_pi]; intro i
  rw [show (fun t ↦ ((F t)⁻¹ *ᵥ g t) i) =
      fun t ↦ ∑ j : N, (((F t).det)⁻¹ * (F t).adjugate i j) * g t j by
    ext t; simp [Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv']]
  have hinv := hdetC.continuousAt.inv₀ hdet
  generalize (Finset.univ : Finset N) = S
  induction S using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((hinv.mul (hadjC i j).continuousAt).mul
      (((continuous_apply j).comp hg).continuousAt)).add ih

end Helpers

/-! ### 2. Trivial Joint Kernel Predicate and Coercivity -/

section JointKernel

variable {m M N : Type*} [Fintype N]

/-- Trivial joint kernel condition $\ker(A) \cap \ker(L) = \{0\}$. -/
def HasJointTrivialKernel (A : Matrix m N ℝ) (L : Matrix M N ℝ) : Prop :=
  ∀ x : N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0

lemma hasJointTrivialKernel_def (A : Matrix m N ℝ) (L : Matrix M N ℝ) :
    HasJointTrivialKernel A L = (∀ x : N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0) := rfl

@[simp, grind =] lemma hasJointTrivialKernel_iff {A : Matrix m N ℝ} {L : Matrix M N ℝ} :
    HasJointTrivialKernel A L ↔ ∀ x : N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0 := Iff.rfl

/-- `Matrix.HasJointTrivialKernel` is equivalent to $\ker(A) \sqcap \ker(L) = \bot$. -/
theorem hasJointTrivialKernel_iff_inf_ker_eq_bot (A : Matrix m N ℝ) (L : Matrix M N ℝ) :
    HasJointTrivialKernel A L ↔ LinearMap.ker A.mulVecLin ⊓ LinearMap.ker L.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; exact ⟨fun h x hx ↦ h x hx.1 hx.2, fun h x hA hL ↦ h x ⟨hA, hL⟩⟩

lemma HasJointTrivialKernel.symm {A : Matrix m N ℝ} {L : Matrix M N ℝ}
    (h : HasJointTrivialKernel A L) : HasJointTrivialKernel L A := fun x hL hA ↦ h x hA hL

/-- Commutativity of `Matrix.HasJointTrivialKernel`. -/
lemma hasJointTrivialKernel_comm (A : Matrix m N ℝ) (L : Matrix M N ℝ) :
    HasJointTrivialKernel A L ↔ HasJointTrivialKernel L A :=
  ⟨HasJointTrivialKernel.symm, HasJointTrivialKernel.symm⟩

lemma HasJointTrivialKernel.of_left_injective {A : Matrix m N ℝ} (L : Matrix M N ℝ)
    (hA : Function.Injective A.mulVec) : HasJointTrivialKernel A L :=
  fun _ hx _ ↦ hA (hx.trans (Matrix.mulVec_zero A).symm)

lemma HasJointTrivialKernel.of_right_injective (A : Matrix m N ℝ) {L : Matrix M N ℝ}
    (hL : Function.Injective L.mulVec) : HasJointTrivialKernel A L :=
  (HasJointTrivialKernel.of_left_injective A hL).symm

/-- For $\mu > 0$, trivial joint kernel iff $\mu \|A x\|_2^2 + \|L x\|_2^2 > 0$ for $x \ne 0$. -/
theorem hasJointTrivialKernel_iff_weighted_vecL2NormSq_pos [Fintype m] [Fintype M]
    (A : Matrix m N ℝ) (L : Matrix M N ℝ) {μ : ℝ} (hμ : 0 < μ) :
    HasJointTrivialKernel A L ↔
      ∀ x : N → ℝ, x ≠ 0 → 0 < μ * vecL2NormSq (A *ᵥ x) + vecL2NormSq (L *ᵥ x) := by
  refine ⟨fun hker x hx ↦ ?_, fun hpos x hA hL ↦ ?_⟩
  · by_contra hle; push Not at hle
    have h1 := mul_nonneg hμ.le (vecL2NormSq_nonneg (A *ᵥ x))
    have h2 := vecL2NormSq_nonneg (L *ᵥ x)
    have hA0 := (mul_eq_zero.mp (by linarith : μ * vecL2NormSq (A *ᵥ x) = 0)).resolve_left hμ.ne'
    exact hx (hker x (vecL2NormSq_eq_zero_iff.mp hA0) (vecL2NormSq_eq_zero_iff.mp (by linarith)))
  · by_contra hx; have hp := hpos x hx
    simp only [hA, hL, vecL2NormSq_zero, mul_zero, add_zero] at hp; exact lt_irrefl 0 hp

/-- **Quadratic coercivity / Rayleigh lower bound**: when $\ker(A) \cap \ker(L) = \{0\}$ and
$\mu > 0$, compactness of the unit sphere yields $c > 0$ with
$c \|x\|_2^2 \le \mu \|A x\|_2^2 + \|L x\|_2^2$ for all $x \in \mathbb{R}^N$. -/
theorem exists_coercivity_const_of_hasJointTrivialKernel [Fintype m] [Fintype M]
    {A : Matrix m N ℝ} {L : Matrix M N ℝ} {μ : ℝ} (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) :
    ∃ c > 0, ∀ x : N → ℝ, c * vecL2NormSq x ≤ μ * vecL2NormSq (A *ᵥ x) + vecL2NormSq (L *ᵥ x) := by
  by_cases hN : IsEmpty N
  · exact ⟨1, zero_lt_one, fun x ↦ by rw [Subsingleton.elim x 0]; simp [Matrix.mulVec_zero]⟩
  · rw [not_isEmpty_iff] at hN; classical
    obtain ⟨i₀⟩ := hN
    let S : Set (EuclideanSpace ℝ N) := Metric.sphere 0 1
    have hne : S.Nonempty := ⟨EuclideanSpace.single i₀ (1 : ℝ), by
      rw [Metric.mem_sphere, dist_zero_right]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := N)).1 i₀⟩
    let q : EuclideanSpace ℝ N → ℝ := fun u ↦
      μ * vecL2NormSq (A *ᵥ u.ofLp) + vecL2NormSq (L *ᵥ u.ofLp)
    have hofLp : Continuous (fun u : EuclideanSpace ℝ N ↦ u.ofLp) :=
      continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : N ↦ ℝ) j
    have hcont : Continuous q := (continuous_const.mul (continuous_vecL2NormSq.comp
      (A.mulVecLin.continuous_of_finiteDimensional.comp hofLp))).add
      (continuous_vecL2NormSq.comp (L.mulVecLin.continuous_of_finiteDimensional.comp hofLp))
    obtain ⟨u₀, hu₀S, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ N) 1).exists_isMinOn
      hne hcont.continuousOn
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
      have hu : u₀ = 0 := by ext j; exact congr_fun h0 j
      rw [Metric.mem_sphere, hu, dist_self] at hu₀S; norm_num at hu₀S
    refine ⟨q u₀,
      (hasJointTrivialKernel_iff_weighted_vecL2NormSq_pos A L hμ).mp hker u₀.ofLp hu₀_ne,
      fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [Matrix.mulVec_zero]
    · have hpos : 0 < vecL2NormSq x := vecL2NormSq_pos_iff.mpr hx0
      set r := Real.sqrt (vecL2NormSq x); have hr2 : r ^ 2 = vecL2NormSq x := Real.sq_sqrt hpos.le
      let u : EuclideanSpace ℝ N := WithLp.toLp 2 (r⁻¹ • x)
      have huS : u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right]
        refine (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp ?_
        have hsum : ∑ i : N, ‖u.ofLp i‖ ^ 2 = vecL2NormSq (r⁻¹ • x) := by
          rw [vecL2NormSq_def]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [u, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, sq_abs]
        rw [EuclideanSpace.norm_sq_eq, one_pow, hsum, vecL2NormSq_smul, inv_pow, hr2,
          inv_mul_cancel₀ hpos.ne']
      have hle : q u₀ ≤ q u := hmin huS
      rw [show q u = (vecL2NormSq x)⁻¹ * (μ * vecL2NormSq (A *ᵥ x) + vecL2NormSq (L *ᵥ x)) from by
        change μ * vecL2NormSq (A *ᵥ (r⁻¹ • x)) + vecL2NormSq (L *ᵥ (r⁻¹ • x)) = _
        simp only [Matrix.mulVec_smul, vecL2NormSq_smul, inv_pow, hr2]; ring] at hle
      calc q u₀ * vecL2NormSq x ≤ _ * vecL2NormSq x := mul_le_mul_of_nonneg_right hle hpos.le
        _ = μ * vecL2NormSq (A *ᵥ x) + vecL2NormSq (L *ᵥ x) := by field_simp [hpos.ne']

end JointKernel

/-! ### 3. Normal Matrix, Objective, Unique Minimizer, and Normal Equations -/

section GeneralTikhonovCore

variable {m M N : Type*} [Fintype m] [Fintype M] (A : Matrix m N ℝ) (L : Matrix M N ℝ)

/-- Normal matrix $\mu A^\top A + L^\top L \in \mathbb{R}^{N \times N}$. -/
def genTikhonovNormal (μ : ℝ) : Matrix N N ℝ := μ • (Aᵀ * A) + Lᵀ * L

lemma genTikhonovNormal_def (μ : ℝ) : genTikhonovNormal A L μ = μ • (Aᵀ * A) + Lᵀ * L := rfl

@[simp, grind =] lemma genTikhonovNormal_zero_param : genTikhonovNormal A L 0 = Lᵀ * L := by
  simp [genTikhonovNormal_def]

@[simp, grind =] lemma genTikhonovNormal_transpose (μ : ℝ) :
    (genTikhonovNormal A L μ)ᵀ = genTikhonovNormal A L μ := by
  rw [genTikhonovNormal_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma genTikhonovNormal_isHermitian (μ : ℝ) : (genTikhonovNormal A L μ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact genTikhonovNormal_transpose A L μ

/-- Positive semidefiniteness of `Matrix.genTikhonovNormal` for all $\mu \ge 0$. -/
theorem genTikhonovNormal_posSemidef {μ : ℝ} (hμ : 0 ≤ μ) :
    (genTikhonovNormal A L μ).PosSemidef := by
  rw [genTikhonovNormal_def, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
    ← Matrix.conjTranspose_eq_transpose_of_trivial L]
  exact ((Matrix.posSemidef_conjTranspose_mul_self A).smul hμ).add
    (Matrix.posSemidef_conjTranspose_mul_self L)

/-- Right-hand side $\mu A^\top b + L^\top v \in \mathbb{R}^N$ of the normal equations. -/
def genTikhonovRHS (b : m → ℝ) (v : M → ℝ) (μ : ℝ) : N → ℝ := μ • (Aᵀ *ᵥ b) + Lᵀ *ᵥ v

lemma genTikhonovRHS_def (b : m → ℝ) (v : M → ℝ) (μ : ℝ) :
    genTikhonovRHS A L b v μ = μ • (Aᵀ *ᵥ b) + Lᵀ *ᵥ v := rfl

@[simp, grind =] lemma genTikhonovRHS_zero_param (b : m → ℝ) (v : M → ℝ) :
    genTikhonovRHS A L b v 0 = Lᵀ *ᵥ v := by simp [genTikhonovRHS_def]

@[simp, grind =] lemma genTikhonovRHS_zero (μ : ℝ) : genTikhonovRHS A L 0 0 μ = 0 := by
  simp [genTikhonovRHS_def]

variable [Fintype N]

/-- General-form Tikhonov objective
$J_\mu(x) = \frac{\mu}{2}\|A x - b\|_2^2 + \frac{1}{2}\|L x - v\|_2^2$. -/
noncomputable def genTikhonovObj (b : m → ℝ) (v : M → ℝ) (μ : ℝ) (x : N → ℝ) : ℝ :=
  (μ / 2) * vecL2NormSq (A *ᵥ x - b) + (1 / 2) * vecL2NormSq (L *ᵥ x - v)

lemma genTikhonovObj_def (b : m → ℝ) (v : M → ℝ) (μ : ℝ) (x : N → ℝ) :
    genTikhonovObj A L b v μ x =
      (μ / 2) * vecL2NormSq (A *ᵥ x - b) + (1 / 2) * vecL2NormSq (L *ᵥ x - v) := rfl

@[simp, grind =] lemma genTikhonovObj_zero_param (b : m → ℝ) (v : M → ℝ) (x : N → ℝ) :
    genTikhonovObj A L b v 0 x = (1 / 2) * vecL2NormSq (L *ᵥ x - v) := by simp [genTikhonovObj_def]

@[simp, grind =] lemma genTikhonovObj_zero (b : m → ℝ) (v : M → ℝ) (μ : ℝ) :
    genTikhonovObj A L b v μ 0 = (μ / 2) * vecL2NormSq b + (1 / 2) * vecL2NormSq v := by
  simp [genTikhonovObj_def]

lemma genTikhonovObj_nonneg (b : m → ℝ) (v : M → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (x : N → ℝ) :
    0 ≤ genTikhonovObj A L b v μ x := by
  rw [genTikhonovObj_def]
  exact add_nonneg (mul_nonneg (by linarith) (vecL2NormSq_nonneg _))
    (mul_nonneg (by norm_num) (vecL2NormSq_nonneg _))

lemma genTikhonovNormal_mulVec (μ : ℝ) (x : N → ℝ) :
    genTikhonovNormal A L μ *ᵥ x = μ • (Aᵀ *ᵥ (A *ᵥ x)) + Lᵀ *ᵥ (L *ᵥ x) := by
  rw [genTikhonovNormal_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

lemma genTikhonovNormal_mulVec_sub_rhs (b : m → ℝ) (v : M → ℝ) (μ : ℝ) (x : N → ℝ) :
    genTikhonovNormal A L μ *ᵥ x - genTikhonovRHS A L b v μ =
      μ • (Aᵀ *ᵥ (A *ᵥ x - b)) + Lᵀ *ᵥ (L *ᵥ x - v) := by
  rw [genTikhonovNormal_mulVec, genTikhonovRHS_def, Matrix.mulVec_sub, Matrix.mulVec_sub,
    smul_sub]; abel

lemma dotProduct_genTikhonovNormal_mulVec (μ : ℝ) (x : N → ℝ) :
    dotProduct x (genTikhonovNormal A L μ *ᵥ x) =
      μ * vecL2NormSq (A *ᵥ x) + vecL2NormSq (L *ᵥ x) := by
  rw [genTikhonovNormal_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_self_mulVec,
    dotProduct_transpose_mul_self_mulVec]

/-- For $\mu > 0$, $\mu A^\top A + L^\top L$ is positive definite iff `HasJointTrivialKernel`. -/
theorem genTikhonovNormal_posDef_iff {μ : ℝ} (hμ : 0 < μ) :
    (genTikhonovNormal A L μ).PosDef ↔ HasJointTrivialKernel A L := by
  rw [Matrix.posDef_iff_dotProduct_mulVec,
    hasJointTrivialKernel_iff_weighted_vecL2NormSq_pos A L hμ]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨genTikhonovNormal_isHermitian A L μ, fun x hx ↦ ?_⟩⟩
  · simpa [star_trivial, dotProduct_genTikhonovNormal_mulVec] using h.2 hx
  · simpa [star_trivial, dotProduct_genTikhonovNormal_mulVec] using h x hx

/-- Positive definiteness of `Matrix.genTikhonovNormal` under $\mu > 0$ and trivial joint kernel. -/
theorem genTikhonovNormal_posDef {A : Matrix m N ℝ} {L : Matrix M N ℝ} {μ : ℝ}
    (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) : (genTikhonovNormal A L μ).PosDef :=
  (genTikhonovNormal_posDef_iff A L hμ).mpr hker

/-- **Exact quadratic expansion (completing the square)** around any vector $x^*$. -/
theorem genTikhonovObj_sub_eq (b : m → ℝ) (v : M → ℝ) (μ : ℝ) (x xStar : N → ℝ) :
    genTikhonovObj A L b v μ x - genTikhonovObj A L b v μ xStar =
      dotProduct (genTikhonovNormal A L μ *ᵥ xStar - genTikhonovRHS A L b v μ) (x - xStar) +
        (μ / 2) * vecL2NormSq (A *ᵥ (x - xStar)) + (1 / 2) * vecL2NormSq (L *ᵥ (x - xStar)) := by
  set d := x - xStar
  have hgrad : dotProduct (genTikhonovNormal A L μ *ᵥ xStar - genTikhonovRHS A L b v μ) d =
      μ * dotProduct (Aᵀ *ᵥ (A *ᵥ xStar - b)) d + dotProduct (Lᵀ *ᵥ (L *ᵥ xStar - v)) d := by
    rw [genTikhonovNormal_mulVec_sub_rhs, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [genTikhonovObj_def, genTikhonovObj_def, (add_sub_cancel xStar x).symm,
    vecL2NormSq_mulVec_sub_expand A b xStar d, vecL2NormSq_mulVec_sub_expand L v xStar d, hgrad]
  ring

/-- **Exact quadratic excess identity** around any normal-equation solution $x^*$. -/
theorem genTikhonovObj_sub_of_normal_eq {A : Matrix m N ℝ} {L : Matrix M N ℝ}
    {b : m → ℝ} {v : M → ℝ} {μ : ℝ} {xStar : N → ℝ}
    (hx : genTikhonovNormal A L μ *ᵥ xStar = genTikhonovRHS A L b v μ) (x : N → ℝ) :
    genTikhonovObj A L b v μ x - genTikhonovObj A L b v μ xStar =
      (μ / 2) * vecL2NormSq (A *ᵥ (x - xStar)) + (1 / 2) * vecL2NormSq (L *ᵥ (x - xStar)) := by
  rw [genTikhonovObj_sub_eq, hx, sub_self, zero_dotProduct, zero_add]

/-- **Global optimality equivalence (no kernel assumption)**: for $\mu \ge 0$, $x^*$ minimizes
`genTikhonovObj` globally if and only if $x^*$ solves the normal equations. -/
theorem isMinOn_genTikhonovObj_iff_normal_eq (b : m → ℝ) (v : M → ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (xStar : N → ℝ) :
    IsMinOn (genTikhonovObj A L b v μ) Set.univ xStar ↔
      genTikhonovNormal A L μ *ᵥ xStar = genTikhonovRHS A L b v μ := by
  rw [← sub_eq_zero]
  exact isMinOn_iff_grad_eq_zero
    (q := fun d ↦ (μ / 2) * vecL2NormSq (A *ᵥ d) + (1 / 2) * vecL2NormSq (L *ᵥ d))
    (fun _ ↦ add_nonneg (mul_nonneg (by linarith) (vecL2NormSq_nonneg _))
      (mul_nonneg (by norm_num) (vecL2NormSq_nonneg _)))
    (fun _ _ ↦ by simp only [Matrix.mulVec_smul, vecL2NormSq_smul]; ring)
    (fun _ ↦ by rw [genTikhonovObj_sub_eq]; ring)

end GeneralTikhonovCore

section GeneralTikhonovSol

variable {m M N : Type*} [Fintype m] [Fintype M] [Fintype N] [DecidableEq N]

/-- Closed-form normal-equation solution
$x^*(\mu) = (\mu A^\top A + L^\top L)^{-1} (\mu A^\top b + L^\top v)$. -/
noncomputable def genTikhonovSol (A : Matrix m N ℝ) (L : Matrix M N ℝ)
    (b : m → ℝ) (v : M → ℝ) (μ : ℝ) : N → ℝ :=
  (genTikhonovNormal A L μ)⁻¹ *ᵥ genTikhonovRHS A L b v μ

lemma genTikhonovSol_def (A : Matrix m N ℝ) (L : Matrix M N ℝ) (b : m → ℝ) (v : M → ℝ) (μ : ℝ) :
    genTikhonovSol A L b v μ = (genTikhonovNormal A L μ)⁻¹ *ᵥ genTikhonovRHS A L b v μ := rfl

@[simp, grind =] lemma genTikhonovSol_zero (A : Matrix m N ℝ) (L : Matrix M N ℝ) (μ : ℝ) :
    genTikhonovSol A L 0 0 μ = 0 := by simp [genTikhonovSol_def]

variable {A : Matrix m N ℝ} {L : Matrix M N ℝ}

/-- Invertibility (`IsUnit`) of `genTikhonovNormal` under $\mu > 0$ and trivial joint kernel. -/
theorem isUnit_genTikhonovNormal {μ : ℝ} (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) :
    IsUnit (genTikhonovNormal A L μ) := (genTikhonovNormal_posDef hker hμ).isUnit

lemma genTikhonovNormal_mulVec_eq_rhs_iff {μ : ℝ} (hu : IsUnit (genTikhonovNormal A L μ))
    (b : m → ℝ) (v : M → ℝ) (x : N → ℝ) :
    genTikhonovNormal A L μ *ᵥ x = genTikhonovRHS A L b v μ ↔ x = genTikhonovSol A L b v μ :=
  mulVec_eq_rhs_iff_inv_mulVec hu (genTikhonovRHS A L b v μ) x

lemma genTikhonovNormal_mulVec_genTikhonovSol {μ : ℝ} (hu : IsUnit (genTikhonovNormal A L μ))
    (b : m → ℝ) (v : M → ℝ) :
    genTikhonovNormal A L μ *ᵥ genTikhonovSol A L b v μ = genTikhonovRHS A L b v μ :=
  (genTikhonovNormal_mulVec_eq_rhs_iff hu b v _).mpr rfl

lemma genTikhonovSol_grad_eq_zero {μ : ℝ} (hu : IsUnit (genTikhonovNormal A L μ))
    (b : m → ℝ) (v : M → ℝ) :
    μ • (Aᵀ *ᵥ (A *ᵥ genTikhonovSol A L b v μ - b)) +
      Lᵀ *ᵥ (L *ᵥ genTikhonovSol A L b v μ - v) = 0 := by
  rw [← genTikhonovNormal_mulVec_sub_rhs, genTikhonovNormal_mulVec_genTikhonovSol hu b v, sub_self]

/-- Quadratic excess around `genTikhonovSol` whenever the normal matrix is invertible. -/
theorem genTikhonovObj_sub_genTikhonovSol {μ : ℝ} (hu : IsUnit (genTikhonovNormal A L μ))
    (b : m → ℝ) (v : M → ℝ) (x : N → ℝ) :
    genTikhonovObj A L b v μ x - genTikhonovObj A L b v μ (genTikhonovSol A L b v μ) =
      (μ / 2) * vecL2NormSq (A *ᵥ (x - genTikhonovSol A L b v μ)) +
        (1 / 2) * vecL2NormSq (L *ᵥ (x - genTikhonovSol A L b v μ)) :=
  genTikhonovObj_sub_of_normal_eq (genTikhonovNormal_mulVec_genTikhonovSol hu b v) x

/-- **Unique global minimizer equivalence**: under $\mu > 0$ and `HasJointTrivialKernel`,
$x^*$ minimizes `genTikhonovObj` globally if and only if $x^* = x^*(\mu)$. -/
theorem isMinOn_genTikhonovObj_iff_eq_sol {μ : ℝ} (hker : HasJointTrivialKernel A L) (hμ : 0 < μ)
    (b : m → ℝ) (v : M → ℝ) (xStar : N → ℝ) :
    IsMinOn (genTikhonovObj A L b v μ) Set.univ xStar ↔ xStar = genTikhonovSol A L b v μ := by
  rw [isMinOn_genTikhonovObj_iff_normal_eq A L b v hμ.le xStar,
    genTikhonovNormal_mulVec_eq_rhs_iff (isUnit_genTikhonovNormal hker hμ)]

lemma isMinOn_genTikhonovObj_genTikhonovSol {μ : ℝ} (hker : HasJointTrivialKernel A L)
    (hμ : 0 < μ) (b : m → ℝ) (v : M → ℝ) :
    IsMinOn (genTikhonovObj A L b v μ) Set.univ (genTikhonovSol A L b v μ) :=
  (isMinOn_genTikhonovObj_iff_eq_sol hker hμ b v _).mpr rfl

/-- Strict global minimality of `genTikhonovSol` under $\mu > 0$ and trivial joint kernel. -/
theorem genTikhonovObj_lt_of_ne_genTikhonovSol {μ : ℝ} (hker : HasJointTrivialKernel A L)
    (hμ : 0 < μ) (b : m → ℝ) (v : M → ℝ) {x : N → ℝ} (hx : x ≠ genTikhonovSol A L b v μ) :
    genTikhonovObj A L b v μ (genTikhonovSol A L b v μ) < genTikhonovObj A L b v μ x := by
  have hdiff := genTikhonovObj_sub_genTikhonovSol (isUnit_genTikhonovNormal hker hμ) b v x
  have hpos := (hasJointTrivialKernel_iff_weighted_vecL2NormSq_pos A L hμ).mp hker _
    (sub_ne_zero.mpr hx)
  linarith

/-- Continuity of the regularization path $\mu \mapsto x^*(\mu)$ on $(0, \infty)$. -/
theorem continuousOn_genTikhonovSol (hker : HasJointTrivialKernel A L) (b : m → ℝ) (v : M → ℝ) :
    ContinuousOn (fun μ : ℝ ↦ genTikhonovSol A L b v μ) (Set.Ioi 0) := fun μ₀ hμ₀ ↦ by
  have hdet : (genTikhonovNormal A L μ₀).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_genTikhonovNormal hker hμ₀))
  have hF : Continuous (fun μ : ℝ ↦ genTikhonovNormal A L μ) := by
    change Continuous (fun μ : ℝ ↦ μ • (Aᵀ * A) + Lᵀ * L); fun_prop
  have hg : Continuous (fun μ : ℝ ↦ genTikhonovRHS A L b v μ) := by
    change Continuous (fun μ : ℝ ↦ μ • (Aᵀ *ᵥ b) + Lᵀ *ᵥ v); fun_prop
  exact (continuousAt_inv_mulVec hF hg hdet).continuousWithinAt

end GeneralTikhonovSol

/-- Existence and uniqueness of the global minimizer of `genTikhonovObj`. -/
theorem existsUnique_isMinOn_genTikhonovObj {m M N : Type*} [Fintype m] [Fintype M] [Fintype N]
    {A : Matrix m N ℝ} {L : Matrix M N ℝ} {μ : ℝ} (hker : HasJointTrivialKernel A L) (hμ : 0 < μ)
    (b : m → ℝ) (v : M → ℝ) :
    ∃! x : N → ℝ, IsMinOn (genTikhonovObj A L b v μ) Set.univ x := by
  classical
  exact ⟨genTikhonovSol A L b v μ, isMinOn_genTikhonovObj_genTikhonovSol hker hμ b v,
    fun _ hx ↦ (isMinOn_genTikhonovObj_iff_eq_sol hker hμ b v _).mp hx⟩

/-! ### 4. Diagonal Damping (`+ (ε/2) ‖x‖₂²`), Perturbation Error, and `ε → 0⁺` Convergence -/

section DampedGeneralTikhonovCore

variable {m M N : Type*} [Fintype m] [Fintype M] (A : Matrix m N ℝ) (L : Matrix M N ℝ)

/-- Damped normal matrix $\mu A^\top A + L^\top L + \varepsilon I_N \in \mathbb{R}^{N \times N}$. -/
def dampedGenTikhonovNormal [DecidableEq N] (μ ε : ℝ) : Matrix N N ℝ :=
  genTikhonovNormal A L μ + ε • (1 : Matrix N N ℝ)

lemma dampedGenTikhonovNormal_def [DecidableEq N] (μ ε : ℝ) :
    dampedGenTikhonovNormal A L μ ε = genTikhonovNormal A L μ + ε • (1 : Matrix N N ℝ) := rfl

@[simp, grind =] lemma dampedGenTikhonovNormal_zero_damp [DecidableEq N] (μ : ℝ) :
    dampedGenTikhonovNormal A L μ 0 = genTikhonovNormal A L μ := by
  simp [dampedGenTikhonovNormal_def]

@[simp, grind =] lemma dampedGenTikhonovNormal_transpose [DecidableEq N] (μ ε : ℝ) :
    (dampedGenTikhonovNormal A L μ ε)ᵀ = dampedGenTikhonovNormal A L μ ε := by
  rw [dampedGenTikhonovNormal_def, Matrix.transpose_add, genTikhonovNormal_transpose,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Unconditional positive definiteness of `dampedGenTikhonovNormal` ($\mu \ge 0$,
$\varepsilon > 0$, no kernel assumptions). -/
theorem dampedGenTikhonovNormal_posDef [DecidableEq N]
    {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε) : (dampedGenTikhonovNormal A L μ ε).PosDef := by
  rw [dampedGenTikhonovNormal_def, add_comm]
  exact (Matrix.PosDef.one.smul hε).add_posSemidef (genTikhonovNormal_posSemidef A L hμ)

/-- Diagonally damped Tikhonov objective $J_{\mu,\varepsilon}(x) =
J_\mu(x) + \frac{\varepsilon}{2}\|x\|_2^2$. -/
noncomputable def dampedGenTikhonovObj [Fintype N] (b : m → ℝ) (v : M → ℝ) (μ ε : ℝ)
    (x : N → ℝ) : ℝ := genTikhonovObj A L b v μ x + (ε / 2) * vecL2NormSq x

lemma dampedGenTikhonovObj_def [Fintype N] (b : m → ℝ) (v : M → ℝ) (μ ε : ℝ) (x : N → ℝ) :
    dampedGenTikhonovObj A L b v μ ε x = genTikhonovObj A L b v μ x + (ε / 2) * vecL2NormSq x := rfl

@[simp, grind =] lemma dampedGenTikhonovObj_zero_damp [Fintype N] (b : m → ℝ) (v : M → ℝ)
    (μ : ℝ) (x : N → ℝ) : dampedGenTikhonovObj A L b v μ 0 x = genTikhonovObj A L b v μ x := by
  simp [dampedGenTikhonovObj_def]

end DampedGeneralTikhonovCore

section DampedGeneralTikhonovSol

variable {m M N : Type*} [Fintype m] [Fintype M] [Fintype N] [DecidableEq N]

/-- Closed-form damped solution
$(\mu A^\top A + L^\top L + \varepsilon I_N)^{-1}(\mu A^\top b + L^\top v)$. -/
noncomputable def dampedGenTikhonovSol (A : Matrix m N ℝ) (L : Matrix M N ℝ)
    (b : m → ℝ) (v : M → ℝ) (μ ε : ℝ) : N → ℝ :=
  (dampedGenTikhonovNormal A L μ ε)⁻¹ *ᵥ genTikhonovRHS A L b v μ

lemma dampedGenTikhonovSol_def (A : Matrix m N ℝ) (L : Matrix M N ℝ) (b : m → ℝ) (v : M → ℝ)
    (μ ε : ℝ) : dampedGenTikhonovSol A L b v μ ε =
      (dampedGenTikhonovNormal A L μ ε)⁻¹ *ᵥ genTikhonovRHS A L b v μ := rfl

@[simp, grind =] lemma dampedGenTikhonovSol_zero_damp (A : Matrix m N ℝ) (L : Matrix M N ℝ)
    (b : m → ℝ) (v : M → ℝ) (μ : ℝ) : dampedGenTikhonovSol A L b v μ 0 = genTikhonovSol A L b v μ :=
  by simp [dampedGenTikhonovSol_def, genTikhonovSol_def]

@[simp, grind =] lemma dampedGenTikhonovSol_zero (A : Matrix m N ℝ) (L : Matrix M N ℝ)
    (μ ε : ℝ) : dampedGenTikhonovSol A L 0 0 μ ε = 0 := by simp [dampedGenTikhonovSol_def]

lemma dotProduct_dampedGenTikhonovNormal_mulVec (A : Matrix m N ℝ) (L : Matrix M N ℝ)
    (μ ε : ℝ) (x : N → ℝ) : dotProduct x (dampedGenTikhonovNormal A L μ ε *ᵥ x) =
      μ * vecL2NormSq (A *ᵥ x) + vecL2NormSq (L *ᵥ x) + ε * vecL2NormSq x := by
  rw [dampedGenTikhonovNormal_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_genTikhonovNormal_mulVec,
    ← vecL2NormSq_eq_dotProduct]

/-- Unconditional invertibility of `dampedGenTikhonovNormal` for $\mu \ge 0$, $\varepsilon > 0$. -/
theorem isUnit_dampedGenTikhonovNormal (A : Matrix m N ℝ) (L : Matrix M N ℝ)
    {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε) : IsUnit (dampedGenTikhonovNormal A L μ ε) :=
  (dampedGenTikhonovNormal_posDef A L hμ hε).isUnit

/-- Exact quadratic expansion of `dampedGenTikhonovObj` around any vector `xStar`. -/
theorem dampedGenTikhonovObj_sub_eq (A : Matrix m N ℝ) (L : Matrix M N ℝ)
    (b : m → ℝ) (v : M → ℝ) (μ ε : ℝ) (x xStar : N → ℝ) :
    dampedGenTikhonovObj A L b v μ ε x - dampedGenTikhonovObj A L b v μ ε xStar =
      dotProduct (dampedGenTikhonovNormal A L μ ε *ᵥ xStar - genTikhonovRHS A L b v μ)
        (x - xStar) + (μ / 2) * vecL2NormSq (A *ᵥ (x - xStar)) +
        (1 / 2) * vecL2NormSq (L *ᵥ (x - xStar)) + (ε / 2) * vecL2NormSq (x - xStar) := by
  set d := x - xStar
  have hX : vecL2NormSq x - vecL2NormSq xStar = 2 * dotProduct xStar d + vecL2NormSq d := by
    rw [(add_sub_cancel xStar x).symm, vecL2NormSq_add]; ring
  have hgrad : dotProduct (dampedGenTikhonovNormal A L μ ε *ᵥ xStar - genTikhonovRHS A L b v μ) d =
      dotProduct (genTikhonovNormal A L μ *ᵥ xStar - genTikhonovRHS A L b v μ) d +
        ε * dotProduct xStar d := by
    rw [dampedGenTikhonovNormal_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      add_sub_right_comm, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dampedGenTikhonovObj_def, dampedGenTikhonovObj_def]
  linear_combination genTikhonovObj_sub_eq A L b v μ x xStar + (ε / 2) * hX - hgrad

variable {A : Matrix m N ℝ} {L : Matrix M N ℝ}

lemma dampedGenTikhonovNormal_mulVec_eq_rhs_iff {μ ε : ℝ}
    (hu : IsUnit (dampedGenTikhonovNormal A L μ ε)) (b : m → ℝ) (v : M → ℝ) (x : N → ℝ) :
    dampedGenTikhonovNormal A L μ ε *ᵥ x = genTikhonovRHS A L b v μ ↔
      x = dampedGenTikhonovSol A L b v μ ε :=
  mulVec_eq_rhs_iff_inv_mulVec hu (genTikhonovRHS A L b v μ) x

lemma dampedGenTikhonovNormal_mulVec_dampedGenTikhonovSol {μ ε : ℝ}
    (hu : IsUnit (dampedGenTikhonovNormal A L μ ε)) (b : m → ℝ) (v : M → ℝ) :
    dampedGenTikhonovNormal A L μ ε *ᵥ dampedGenTikhonovSol A L b v μ ε =
      genTikhonovRHS A L b v μ := (dampedGenTikhonovNormal_mulVec_eq_rhs_iff hu b v _).mpr rfl

/-- Exact quadratic excess identity around any damped normal-equation solution `xStar`. -/
theorem dampedGenTikhonovObj_sub_of_normal_eq {b : m → ℝ} {v : M → ℝ} {μ ε : ℝ} {xStar : N → ℝ}
    (hx : dampedGenTikhonovNormal A L μ ε *ᵥ xStar = genTikhonovRHS A L b v μ) (x : N → ℝ) :
    dampedGenTikhonovObj A L b v μ ε x - dampedGenTikhonovObj A L b v μ ε xStar =
      (μ / 2) * vecL2NormSq (A *ᵥ (x - xStar)) + (1 / 2) * vecL2NormSq (L *ᵥ (x - xStar)) +
        (ε / 2) * vecL2NormSq (x - xStar) := by
  rw [dampedGenTikhonovObj_sub_eq, hx, sub_self, zero_dotProduct, zero_add]

/-- Global minimizer equivalence for `dampedGenTikhonovObj` ($\mu \ge 0$, $\varepsilon \ge 0$). -/
theorem isMinOn_dampedGenTikhonovObj_iff_normal_eq (A : Matrix m N ℝ) (L : Matrix M N ℝ)
    (b : m → ℝ) (v : M → ℝ) {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 ≤ ε) (xStar : N → ℝ) :
    IsMinOn (dampedGenTikhonovObj A L b v μ ε) Set.univ xStar ↔
      dampedGenTikhonovNormal A L μ ε *ᵥ xStar = genTikhonovRHS A L b v μ := by
  rw [← sub_eq_zero]
  exact isMinOn_iff_grad_eq_zero
    (q := fun d ↦ (μ / 2) * vecL2NormSq (A *ᵥ d) + (1 / 2) * vecL2NormSq (L *ᵥ d) +
      (ε / 2) * vecL2NormSq d)
    (fun d ↦ by
      have := vecL2NormSq_nonneg (A *ᵥ d); have := vecL2NormSq_nonneg (L *ᵥ d)
      have := vecL2NormSq_nonneg d; positivity)
    (fun _ _ ↦ by simp only [Matrix.mulVec_smul, vecL2NormSq_smul]; ring)
    (fun _ ↦ by rw [dampedGenTikhonovObj_sub_eq]; ring)

/-- Unique global minimizer of `dampedGenTikhonovObj` ($\mu \ge 0$, $\varepsilon > 0$). -/
theorem isMinOn_dampedGenTikhonovObj_iff_eq_sol (A : Matrix m N ℝ) (L : Matrix M N ℝ)
    (b : m → ℝ) (v : M → ℝ) {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε) (xStar : N → ℝ) :
    IsMinOn (dampedGenTikhonovObj A L b v μ ε) Set.univ xStar ↔
      xStar = dampedGenTikhonovSol A L b v μ ε := by
  rw [isMinOn_dampedGenTikhonovObj_iff_normal_eq A L b v hμ hε.le xStar,
    dampedGenTikhonovNormal_mulVec_eq_rhs_iff (isUnit_dampedGenTikhonovNormal A L hμ hε)]

/-- **Exact perturbation error equation**:
$(\mu A^\top A + L^\top L + \varepsilon I_N)(x_\varepsilon - x_0) = -\varepsilon x_0$. -/
theorem dampedGenTikhonovNormal_mulVec_sub_of_normal_eq {b : m → ℝ} {v : M → ℝ} {μ ε : ℝ}
    {x₀ xε : N → ℝ} (hx₀ : genTikhonovNormal A L μ *ᵥ x₀ = genTikhonovRHS A L b v μ)
    (hxε : dampedGenTikhonovNormal A L μ ε *ᵥ xε = genTikhonovRHS A L b v μ) :
    dampedGenTikhonovNormal A L μ ε *ᵥ (xε - x₀) = (-ε) • x₀ := by
  rw [Matrix.mulVec_sub, hxε, dampedGenTikhonovNormal_def, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, hx₀, sub_add_cancel_left, neg_smul]

/-- Perturbation error equation for `dampedGenTikhonovSol` and `genTikhonovSol`. -/
theorem dampedGenTikhonovNormal_mulVec_sol_sub {μ ε : ℝ}
    (hu₀ : IsUnit (genTikhonovNormal A L μ)) (huε : IsUnit (dampedGenTikhonovNormal A L μ ε))
    (b : m → ℝ) (v : M → ℝ) :
    dampedGenTikhonovNormal A L μ ε *ᵥ
        (dampedGenTikhonovSol A L b v μ ε - genTikhonovSol A L b v μ) =
      (-ε) • genTikhonovSol A L b v μ :=
  dampedGenTikhonovNormal_mulVec_sub_of_normal_eq
    (genTikhonovNormal_mulVec_genTikhonovSol hu₀ b v)
    (dampedGenTikhonovNormal_mulVec_dampedGenTikhonovSol huε b v)

/-- For $\varepsilon \ne 0$, damped and undamped solutions agree iff $x^*(\mu) = 0$. -/
theorem dampedGenTikhonovSol_eq_genTikhonovSol_iff {μ ε : ℝ}
    (hu₀ : IsUnit (genTikhonovNormal A L μ)) (huε : IsUnit (dampedGenTikhonovNormal A L μ ε))
    (hε : ε ≠ 0) (b : m → ℝ) (v : M → ℝ) :
    dampedGenTikhonovSol A L b v μ ε = genTikhonovSol A L b v μ ↔
      genTikhonovSol A L b v μ = 0 := by
  refine ⟨fun heq ↦ ?_, fun h0 ↦ ?_⟩
  · have herr := dampedGenTikhonovNormal_mulVec_sol_sub hu₀ huε b v
    rw [heq, sub_self, Matrix.mulVec_zero] at herr
    exact (smul_eq_zero.mp herr.symm).resolve_left (neg_ne_zero.mpr hε)
  · have hrhs : genTikhonovRHS A L b v μ = 0 := by
      rw [← genTikhonovNormal_mulVec_genTikhonovSol hu₀ b v, h0, Matrix.mulVec_zero]
    rw [dampedGenTikhonovSol_def, hrhs, Matrix.mulVec_zero, h0]

/-- Diagonal damping strictly perturbs every nonzero undamped Tikhonov minimizer. -/
theorem dampedGenTikhonovSol_ne_genTikhonovSol_of_ne_zero {μ ε : ℝ}
    (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) (hε : 0 < ε) (b : m → ℝ) (v : M → ℝ)
    (hne : genTikhonovSol A L b v μ ≠ 0) :
    dampedGenTikhonovSol A L b v μ ε ≠ genTikhonovSol A L b v μ := by
  rw [ne_eq, dampedGenTikhonovSol_eq_genTikhonovSol_iff
    (isUnit_genTikhonovNormal hker hμ) (isUnit_dampedGenTikhonovNormal A L hμ.le hε) hε.ne' b v]
  exact hne

/-- Quantitative perturbation bound under coercivity constant $c > 0$:
$(c + \varepsilon)^2 \|x_\varepsilon^*(\mu) - x^*(\mu)\|_2^2 \le \varepsilon^2 \|x^*(\mu)\|_2^2$. -/
theorem vecL2NormSq_dampedGenTikhonovSol_sub_le {μ ε c : ℝ} (hker : HasJointTrivialKernel A L)
    (hμ : 0 < μ) (hε : 0 < ε) (hc : 0 < c)
    (hcoer : ∀ x : N → ℝ, c * vecL2NormSq x ≤ μ * vecL2NormSq (A *ᵥ x) + vecL2NormSq (L *ᵥ x))
    (b : m → ℝ) (v : M → ℝ) :
    (c + ε) ^ 2 * vecL2NormSq (dampedGenTikhonovSol A L b v μ ε - genTikhonovSol A L b v μ) ≤
      ε ^ 2 * vecL2NormSq (genTikhonovSol A L b v μ) := by
  set x₀ := genTikhonovSol A L b v μ; set d := dampedGenTikhonovSol A L b v μ ε - x₀
  by_cases hd : d = 0
  · rw [hd, vecL2NormSq_zero, mul_zero]; exact mul_nonneg (sq_nonneg _) (vecL2NormSq_nonneg _)
  · have hdpos : 0 < vecL2NormSq d := vecL2NormSq_pos_iff.mpr hd
    have hlow : (c + ε) * vecL2NormSq d ≤ (-ε) * dotProduct d x₀ := by
      have hdot : dotProduct d (dampedGenTikhonovNormal A L μ ε *ᵥ d) =
          (-ε) * dotProduct d x₀ := by
        rw [dampedGenTikhonovNormal_mulVec_sol_sub (isUnit_genTikhonovNormal hker hμ)
          (isUnit_dampedGenTikhonovNormal A L hμ.le hε) b v, dotProduct_smul, smul_eq_mul]
      rw [← hdot, dotProduct_dampedGenTikhonovNormal_mulVec]; linarith [hcoer d]
    have hcs : (dotProduct d x₀) ^ 2 ≤ vecL2NormSq d * vecL2NormSq x₀ := by
      rw [dotProduct, vecL2NormSq_def, vecL2NormSq_def]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d x₀
    refine le_of_mul_le_mul_right (calc
      ((c + ε) ^ 2 * vecL2NormSq d) * vecL2NormSq d = ((c + ε) * vecL2NormSq d) ^ 2 := by ring
      _ ≤ ((-ε) * dotProduct d x₀) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) hdpos.le) hlow 2
      _ = ε ^ 2 * (dotProduct d x₀) ^ 2 := by ring
      _ ≤ ε ^ 2 * (vecL2NormSq d * vecL2NormSq x₀) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (ε ^ 2 * vecL2NormSq x₀) * vecL2NormSq d := by ring) hdpos

/-- Continuity of $\varepsilon \mapsto x_\varepsilon^*(\mu)$ at $\varepsilon = 0$. -/
theorem continuousAt_dampedGenTikhonovSol_zero {μ : ℝ} (hu : IsUnit (genTikhonovNormal A L μ))
    (b : m → ℝ) (v : M → ℝ) : ContinuousAt (fun ε : ℝ ↦ dampedGenTikhonovSol A L b v μ ε) 0 := by
  have hdet : (dampedGenTikhonovNormal A L μ 0).det ≠ 0 := by
    rw [dampedGenTikhonovNormal_zero_damp]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hF : Continuous (fun ε : ℝ ↦ dampedGenTikhonovNormal A L μ ε) := by
    change Continuous (fun ε : ℝ ↦ genTikhonovNormal A L μ + ε • (1 : Matrix N N ℝ)); fun_prop
  exact continuousAt_inv_mulVec hF continuous_const hdet

/-- **Zero-damping convergence**: $\lim_{\varepsilon \to 0^+} x_\varepsilon^*(\mu) = x^*(\mu)$. -/
theorem tendsto_dampedGenTikhonovSol_nhdsWithin_zero {μ : ℝ} (hker : HasJointTrivialKernel A L)
    (hμ : 0 < μ) (b : m → ℝ) (v : M → ℝ) :
    Tendsto (fun ε : ℝ ↦ dampedGenTikhonovSol A L b v μ ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (genTikhonovSol A L b v μ)) := by
  rw [← dampedGenTikhonovSol_zero_damp A L b v μ]
  exact (continuousAt_dampedGenTikhonovSol_zero (isUnit_genTikhonovNormal hker hμ) b v).tendsto
    |>.mono_left nhdsWithin_le_nhds

end DampedGeneralTikhonovSol

/-! ### 5. Residual Norm Monotonicity, Strict Antitonicity, and Discrepancy Curve Equivalence -/

section DiscrepancyCurve

/-- **General composite antitonicity**: for any minimizer family $x(\mu)$ of $\mu F(x) + G(x)$ on
$s \subseteq \mathbb{R}$, $\mu \mapsto F(x(\mu))$ is antitone on $s$. -/
theorem antitoneOn_of_isMinOn_weighted_add {α : Type*} (F G : α → ℝ) {s : Set ℝ} {xSol : ℝ → α}
    (hmin : ∀ μ ∈ s, IsMinOn (fun x ↦ μ * F x + G x) Set.univ (xSol μ)) :
    AntitoneOn (fun μ ↦ F (xSol μ)) s := fun μ₁ hμ₁ μ₂ hμ₂ hle ↦ by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h1 := (isMinOn_univ_iff.mp (hmin μ₁ hμ₁)) (xSol μ₂)
    have h2 := (isMinOn_univ_iff.mp (hmin μ₂ hμ₂)) (xSol μ₁)
    linarith [nonpos_of_mul_nonpos_right
      (by linarith : (μ₂ - μ₁) * (F (xSol μ₂) - F (xSol μ₁)) ≤ 0) (sub_pos.mpr hlt)]

/-- Any minimizer family `xSol μ` of $\frac{\mu}{2}\|A x - b\|_2^2 + G(x)$ on $(0, \infty)$ has
antitone squared residual norm $\mu \mapsto \|A x(\mu) - b\|_2^2$. -/
theorem antitoneOn_residualNormSq_of_isMinOn {m N : Type*} [Fintype m] [Fintype N]
    (A : Matrix m N ℝ) (b : m → ℝ) (G : (N → ℝ) → ℝ) {xSol : ℝ → N → ℝ}
    (hmin : ∀ μ ∈ Set.Ioi (0 : ℝ),
      IsMinOn (fun x ↦ (μ / 2) * vecL2NormSq (A *ᵥ x - b) + G x) Set.univ (xSol μ)) :
    AntitoneOn (fun μ ↦ vecL2NormSq (A *ᵥ xSol μ - b)) (Set.Ioi 0) := by
  let F : (N → ℝ) → ℝ := fun x ↦ (1 / 2) * vecL2NormSq (A *ᵥ x - b)
  have hmin' : ∀ μ ∈ Set.Ioi (0 : ℝ), IsMinOn (fun x ↦ μ * F x + G x) Set.univ (xSol μ) :=
    fun μ hμ ↦ isMinOn_univ_iff.mpr fun y ↦ by
      have := (isMinOn_univ_iff.mp (hmin μ hμ)) y; dsimp only [F]; linarith
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  have hF := antitoneOn_of_isMinOn_weighted_add F G hmin' hμ₁ hμ₂ hle
  dsimp only [F] at hF; linarith

variable {m M N : Type*} [Fintype m] [Fintype M] [Fintype N] [DecidableEq N]
variable {A : Matrix m N ℝ} {L : Matrix M N ℝ}

/-- Unconditional antitonicity of $\mu \mapsto \|A x^*(\mu) - b\|_2^2$ on $(0, \infty)$. -/
theorem antitoneOn_residualNormSq_genTikhonovSol (hker : HasJointTrivialKernel A L)
    (b : m → ℝ) (v : M → ℝ) :
    AntitoneOn (fun μ ↦ vecL2NormSq (A *ᵥ genTikhonovSol A L b v μ - b)) (Set.Ioi 0) :=
  antitoneOn_residualNormSq_of_isMinOn A b (fun x ↦ (1 / 2) * vecL2NormSq (L *ᵥ x - v))
    fun _ hμ ↦ isMinOn_genTikhonovObj_genTikhonovSol hker hμ b v

/-- Unconditional antitonicity of $\mu \mapsto \|A x^*(\mu) - b\|_2$ on $(0, \infty)$. -/
theorem antitoneOn_residualNorm_genTikhonovSol (hker : HasJointTrivialKernel A L)
    (b : m → ℝ) (v : M → ℝ) :
    AntitoneOn (fun μ ↦ Real.sqrt (vecL2NormSq (A *ᵥ genTikhonovSol A L b v μ - b))) (Set.Ioi 0) :=
  fun _ hμ₁ _ hμ₂ hle ↦
    Real.sqrt_le_sqrt (antitoneOn_residualNormSq_genTikhonovSol hker b v hμ₁ hμ₂ hle)

/-- A simultaneous solution of both uncoupled normal equations makes `genTikhonovSol` constant
for all $\mu > 0$. -/
theorem genTikhonovSol_eq_of_simultaneous_normal_eq (hker : HasJointTrivialKernel A L)
    {b : m → ℝ} {v : M → ℝ} {x₀ : N → ℝ} (hA : Aᵀ *ᵥ (A *ᵥ x₀ - b) = 0)
    (hL : Lᵀ *ᵥ (L *ᵥ x₀ - v) = 0) {μ : ℝ} (hμ : 0 < μ) : genTikhonovSol A L b v μ = x₀ := by
  have hnorm : genTikhonovNormal A L μ *ᵥ x₀ = genTikhonovRHS A L b v μ :=
    sub_eq_zero.mp (by rw [genTikhonovNormal_mulVec_sub_rhs, hA, hL, smul_zero, add_zero])
  exact ((genTikhonovNormal_mulVec_eq_rhs_iff (isUnit_genTikhonovNormal hker hμ) b v x₀).mp
    hnorm).symm

private lemma genTikhonovSol_one_eq_two (hker : HasJointTrivialKernel A L) {b : m → ℝ} {v : M → ℝ}
    (h : ∃ x : N → ℝ, Aᵀ *ᵥ (A *ᵥ x - b) = 0 ∧ Lᵀ *ᵥ (L *ᵥ x - v) = 0) :
    genTikhonovSol A L b v 1 = genTikhonovSol A L b v 2 := by
  obtain ⟨_, hA, hL⟩ := h
  rw [genTikhonovSol_eq_of_simultaneous_normal_eq hker hA hL zero_lt_one,
    genTikhonovSol_eq_of_simultaneous_normal_eq hker hA hL zero_lt_two]

private lemma genTikhonovSol_ne_of_no_simultaneous (hker : HasJointTrivialKernel A L)
    (b : m → ℝ) (v : M → ℝ)
    (hno : ¬ ∃ x : N → ℝ, Aᵀ *ᵥ (A *ᵥ x - b) = 0 ∧ Lᵀ *ᵥ (L *ᵥ x - v) = 0)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hne : μ₁ ≠ μ₂) :
    genTikhonovSol A L b v μ₁ ≠ genTikhonovSol A L b v μ₂ := by
  intro heq; set x₁ := genTikhonovSol A L b v μ₁
  have hn1 := genTikhonovSol_grad_eq_zero (isUnit_genTikhonovNormal hker hμ₁) b v
  have hn2 := genTikhonovSol_grad_eq_zero (isUnit_genTikhonovNormal hker hμ₂) b v
  rw [← heq] at hn2
  have hA : Aᵀ *ᵥ (A *ᵥ x₁ - b) = 0 := by
    ext i; have h1 := congr_fun hn1 i; have h2 := congr_fun hn2 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2
    exact (mul_eq_zero.mp (by linarith : (μ₂ - μ₁) * (Aᵀ *ᵥ (A *ᵥ x₁ - b)) i = 0)).resolve_left
      (sub_ne_zero.mpr hne.symm)
  exact hno ⟨x₁, hA, by simpa [x₁, hA] using hn1⟩

/-- Exact characterization of strict antitonicity of $\mu \mapsto \|A x^*(\mu) - b\|_2^2$ on
$(0, \infty)$. -/
theorem strictAntiOn_residualNormSq_genTikhonovSol_iff (hker : HasJointTrivialKernel A L)
    (b : m → ℝ) (v : M → ℝ) :
    StrictAntiOn (fun μ ↦ vecL2NormSq (A *ᵥ genTikhonovSol A L b v μ - b)) (Set.Ioi 0) ↔
      ¬ ∃ x : N → ℝ, Aᵀ *ᵥ (A *ᵥ x - b) = 0 ∧ Lᵀ *ᵥ (L *ᵥ x - v) = 0 := by
  refine ⟨fun hanti hex ↦ ?_, fun hno μ₁ hμ₁ μ₂ hμ₂ hlt ↦ ?_⟩
  · have hlt := hanti (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr zero_lt_two) one_lt_two
    simp only [genTikhonovSol_one_eq_two hker hex] at hlt; exact lt_irrefl _ hlt
  · have hxne := genTikhonovSol_ne_of_no_simultaneous hker b v hno hμ₁ hμ₂ hlt.ne
    have hs1 := genTikhonovObj_lt_of_ne_genTikhonovSol hker hμ₁ b v hxne.symm
    have hs2 := genTikhonovObj_lt_of_ne_genTikhonovSol hker hμ₂ b v hxne
    rw [genTikhonovObj_def, genTikhonovObj_def] at hs1 hs2
    nlinarith [div_pos (sub_pos.mpr hlt) zero_lt_two]

/-- Exact characterization of strict antitonicity of $\mu \mapsto \|A x^*(\mu) - b\|_2$ on
$(0, \infty)$. -/
theorem strictAntiOn_residualNorm_genTikhonovSol_iff (hker : HasJointTrivialKernel A L)
    (b : m → ℝ) (v : M → ℝ) :
    StrictAntiOn (fun μ ↦ Real.sqrt (vecL2NormSq (A *ᵥ genTikhonovSol A L b v μ - b)))
        (Set.Ioi 0) ↔
      ¬ ∃ x : N → ℝ, Aᵀ *ᵥ (A *ᵥ x - b) = 0 ∧ Lᵀ *ᵥ (L *ᵥ x - v) = 0 := by
  rw [← strictAntiOn_residualNormSq_genTikhonovSol_iff hker b v]
  exact ⟨fun h _ hμ₁ _ hμ₂ hlt ↦
      (Real.sqrt_lt_sqrt_iff (vecL2NormSq_nonneg _)).mp (h hμ₁ hμ₂ hlt),
    fun h _ hμ₁ _ hμ₂ hlt ↦ Real.sqrt_lt_sqrt (vecL2NormSq_nonneg _) (h hμ₁ hμ₂ hlt)⟩

/-- Exact characterization of injectivity of the squared residual norm curve on $(0, \infty)$. -/
theorem injOn_residualNormSq_genTikhonovSol_iff (hker : HasJointTrivialKernel A L)
    (b : m → ℝ) (v : M → ℝ) :
    Set.InjOn (fun μ ↦ vecL2NormSq (A *ᵥ genTikhonovSol A L b v μ - b)) (Set.Ioi 0) ↔
      ¬ ∃ x : N → ℝ, Aᵀ *ᵥ (A *ᵥ x - b) = 0 ∧ Lᵀ *ᵥ (L *ᵥ x - v) = 0 :=
  ⟨fun hinj hex ↦ by
    have heq : (1 : ℝ) = 2 := hinj (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr zero_lt_two)
      (by simp [genTikhonovSol_one_eq_two hker hex])
    norm_num at heq,
   fun hno ↦ ((strictAntiOn_residualNormSq_genTikhonovSol_iff hker b v).mpr hno).injOn⟩

/-- Homogeneous specialization ($v = 0$): strict antitonicity of the squared residual norm on
$(0, \infty)$ iff no least-squares stationary point lies in $\ker(L)$. -/
theorem strictAntiOn_residualNormSq_genTikhonovSol_zero_iff (hker : HasJointTrivialKernel A L)
    (b : m → ℝ) :
    StrictAntiOn (fun μ ↦ vecL2NormSq (A *ᵥ genTikhonovSol A L b 0 μ - b)) (Set.Ioi 0) ↔
      ¬ ∃ x : N → ℝ, Aᵀ *ᵥ (A *ᵥ x - b) = 0 ∧ L *ᵥ x = 0 := by
  rw [strictAntiOn_residualNormSq_genTikhonovSol_iff hker b 0]
  refine not_congr (exists_congr fun x ↦ and_congr_right fun _ ↦ ?_); rw [sub_zero]
  refine ⟨fun h ↦ vecL2NormSq_eq_zero_iff.mp ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
  rw [← dotProduct_transpose_mul_self_mulVec, ← Matrix.mulVec_mulVec, h, dotProduct_zero]

end DiscrepancyCurve

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Coordinate projection onto the first entry on $\mathbb{R}^2$: $(x_0, x_1) \mapsto (x_0, 0)$. -/
def finTwoCoordProj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Forward difference operator on $\mathbb{R}^2$: $(x_0, x_1) \mapsto (x_1 - x_0, 0)$. -/
def finTwoForwardDiff : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 1) else 0

private lemma finTwoCoordProj_mulVec (x : Fin 2 → ℝ) :
    finTwoCoordProj *ᵥ x = fun i ↦ if i = 0 then x 0 else 0 := by
  ext i; fin_cases i <;> simp [finTwoCoordProj, Matrix.mulVec, dotProduct]

private lemma finTwoForwardDiff_mulVec (x : Fin 2 → ℝ) :
    finTwoForwardDiff *ᵥ x = fun i ↦ if i = 0 then x 1 - x 0 else 0 := by
  ext i; fin_cases i <;> simp [finTwoForwardDiff, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma finTwoCoordProj_ones_sub :
    finTwoCoordProj *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) - Pi.single 0 (1 : ℝ) = 0 := by
  rw [finTwoCoordProj_mulVec]; ext i; fin_cases i <;> simp

private lemma finTwoForwardDiff_ones :
    finTwoForwardDiff *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 := by
  rw [finTwoForwardDiff_mulVec]; ext i; fin_cases i <;> simp

/-- `finTwoCoordProj` is not injective: $e_1 = (0, 1) \in \ker(\mathrm{finTwoCoordProj})$. -/
theorem not_injective_finTwoCoordProj : ¬ Function.Injective finTwoCoordProj.mulVec := fun h ↦ by
  have h1 : finTwoCoordProj *ᵥ Pi.single 1 (1 : ℝ) = finTwoCoordProj *ᵥ 0 := by
    rw [finTwoCoordProj_mulVec, Matrix.mulVec_zero]; ext i; fin_cases i <;> simp
  have h0 := congr_fun (h h1) 1; simp at h0

/-- `finTwoForwardDiff` is not injective: $(1, 1) \in \ker(\mathrm{finTwoForwardDiff})$. -/
theorem not_injective_finTwoForwardDiff : ¬ Function.Injective finTwoForwardDiff.mulVec :=
  fun h ↦ by
    have h1 : finTwoForwardDiff *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = finTwoForwardDiff *ᵥ 0 := by
      rw [finTwoForwardDiff_ones, Matrix.mulVec_zero]
    have h0 := congr_fun (h h1) 0; simp at h0

/-- Positive witness: neither operator is injective, yet `HasJointTrivialKernel` holds. -/
theorem hasJointTrivialKernel_finTwoCoordProj_finTwoForwardDiff :
    HasJointTrivialKernel finTwoCoordProj finTwoForwardDiff := fun x hA hL ↦ by
  rw [finTwoCoordProj_mulVec] at hA; rw [finTwoForwardDiff_mulVec] at hL
  have hx0 : x 0 = 0 := by simpa using congr_fun hA 0
  have hx1 : x 1 - x 0 = 0 := by simpa using congr_fun hL 0
  ext i; fin_cases i
  · exact hx0
  · change x 1 = 0; linarith

/-- Negative witness: repeating `finTwoCoordProj` violates `HasJointTrivialKernel`. -/
theorem not_hasJointTrivialKernel_finTwoCoordProj_self :
    ¬ HasJointTrivialKernel finTwoCoordProj finTwoCoordProj := fun hker ↦ by
  have hA : finTwoCoordProj *ᵥ Pi.single 1 (1 : ℝ) = 0 := by
    rw [finTwoCoordProj_mulVec]; ext i; fin_cases i <;> simp
  have h0 := congr_fun (hker _ hA hA) 1; simp at h0

/-- Sharpness witness: with $b = e_0$, $v = 0$, `genTikhonovSol` is constantly $(1, 1)$. -/
theorem genTikhonovSol_finTwo_const_witness {μ : ℝ} (hμ : 0 < μ) :
    genTikhonovSol finTwoCoordProj finTwoForwardDiff (Pi.single 0 (1 : ℝ)) 0 μ = fun _ ↦ 1 :=
  genTikhonovSol_eq_of_simultaneous_normal_eq
    hasJointTrivialKernel_finTwoCoordProj_finTwoForwardDiff
    (by rw [finTwoCoordProj_ones_sub, Matrix.mulVec_zero])
    (by rw [sub_zero, finTwoForwardDiff_ones, Matrix.mulVec_zero]) hμ

/-- Sharpness counterexample: even with `HasJointTrivialKernel` and $b = e_0 \ne 0$, the
discrepancy curve is constant (not strictly antitone on $(0, \infty)$). -/
theorem not_strictAntiOn_residualNormSq_finTwo_witness :
    ¬ StrictAntiOn (fun μ ↦ vecL2NormSq (finTwoCoordProj *ᵥ
        genTikhonovSol finTwoCoordProj finTwoForwardDiff (Pi.single 0 (1 : ℝ)) 0 μ -
        Pi.single 0 (1 : ℝ))) (Set.Ioi 0) := by
  rw [strictAntiOn_residualNormSq_genTikhonovSol_zero_iff
    hasJointTrivialKernel_finTwoCoordProj_finTwoForwardDiff]; push Not
  exact ⟨fun _ ↦ 1, by rw [finTwoCoordProj_ones_sub, Matrix.mulVec_zero], finTwoForwardDiff_ones⟩

/-- Strict-perturbation witness: damping perturbs $(1, 1)$ for all $\mu, \varepsilon > 0$. -/
theorem dampedGenTikhonovSol_ne_genTikhonovSol_finTwo_witness {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    dampedGenTikhonovSol finTwoCoordProj finTwoForwardDiff (Pi.single 0 (1 : ℝ)) 0 μ ε ≠
      genTikhonovSol finTwoCoordProj finTwoForwardDiff (Pi.single 0 (1 : ℝ)) 0 μ := by
  refine dampedGenTikhonovSol_ne_genTikhonovSol_of_ne_zero
    hasJointTrivialKernel_finTwoCoordProj_finTwoForwardDiff hμ hε _ 0 ?_
  rw [genTikhonovSol_finTwo_const_witness hμ]
  intro h0; have h := congr_fun h0 0; norm_num at h

/-- Positive discrepancy-curve witness: for $A = I_2$, $L = \mathrm{finTwoForwardDiff}$,
$b = e_0$, $v = 0$, the squared residual norm is strictly antitone on $(0, \infty)$. -/
theorem strictAntiOn_residualNormSq_finTwo_id_diff_witness :
    StrictAntiOn (fun μ ↦ vecL2NormSq ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        genTikhonovSol (1 : Matrix (Fin 2) (Fin 2) ℝ) finTwoForwardDiff (Pi.single 0 (1 : ℝ)) 0 μ -
        Pi.single 0 (1 : ℝ))) (Set.Ioi 0) := by
  have hker : HasJointTrivialKernel (1 : Matrix (Fin 2) (Fin 2) ℝ) finTwoForwardDiff :=
    HasJointTrivialKernel.of_left_injective finTwoForwardDiff (by intro x y h; simpa using h)
  rw [strictAntiOn_residualNormSq_genTikhonovSol_zero_iff hker]
  rintro ⟨x, hA, hL⟩
  have hx : x = Pi.single 0 (1 : ℝ) := by simpa [sub_eq_zero] using hA
  rw [hx, finTwoForwardDiff_mulVec] at hL; have h0 := congr_fun hL 0; norm_num at h0

end Witnesses

end Matrix
