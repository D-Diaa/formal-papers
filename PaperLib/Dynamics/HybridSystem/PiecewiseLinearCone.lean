module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous Two-Zone Piecewise Linear Systems and Homogeneous Invariant Cones

Mathematical foundations of continuous two-zone piecewise linear (`2CPL_n`) vector fields on
$\mathbb{R}^n$, their reduction to Lur'e canonical normal form, positive homogeneity of first
return times and Poincaré return maps, and invariant cone rays (Carmona et al., *IEEE Trans.
Circuits Systems I* 49(5) (2002), 609–620; Küpper, *Math. Comput. Simulation* 79(4) (2008),
1396–1408).

## Main declarations

- `Dynamics.twoZonePWLField`: general two-zone affine vector field separated by
  $\{v^\top x = \delta\}$.
- `Dynamics.continuous_twoZonePWLField_iff`, `Dynamics.twoZonePWLField_hyperplane_jump_iff`:
  equivalence of global continuity, hyperplane matching, and rank-one jump structure
  $A^+ - A^- = c v^\top$, $b^+ - b^- = -\delta c$.
- `Dynamics.lurePWLField`: Lur'e canonical piecewise linear vector field
  $A x + b + \max(x_0, 0) c$.
- `Dynamics.exists_lureNormalForm`: invertible affine coordinate transformation reducing every
  continuous two-zone piecewise linear system ($n \ge 1$, $v \neq 0$) to Lur'e canonical form.
- `Dynamics.firstReturnTime`, `Dynamics.pwlHalfMap`, `Dynamics.pwlPoincareMap`: first return
  times and Poincaré return maps on the switching hyperplane $\{x_0 = 0\}$.
- `Dynamics.firstReturnTime_smul`, `Dynamics.pwlPoincareMap_smul`,
  `Dynamics.iterate_pwlPoincareMap_smul_of_eigenray`: degree-$0$ and degree-$1$ positive
  homogeneity and invariant cone ray iteration $\mathcal{P}^{[k]}(\beta \xi) = (\mu^k \beta) \xi$.
-/

namespace Dynamics

open scoped Matrix

section TwoZonePWL

variable {n : ℕ}

/-- Two-zone piecewise affine vector field on $\mathbb{R}^n$ separated by the switching
hyperplane $\{x \in \mathbb{R}^n \mid v^\top x = \delta\}$. -/
@[expose] public noncomputable def twoZonePWLField (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (b_neg b_pos v : Fin n → ℝ) (δ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  if dotProduct v x < δ then A_neg *ᵥ x + b_neg else A_pos *ᵥ x + b_pos

/-- Definitional unfolding of `Dynamics.twoZonePWLField`. -/
public theorem twoZonePWLField_def (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (b_neg b_pos v : Fin n → ℝ) (δ : ℝ) (x : Fin n → ℝ) :
    twoZonePWLField A_neg A_pos b_neg b_pos v δ x =
      if dotProduct v x < δ then A_neg *ᵥ x + b_neg else A_pos *ᵥ x + b_pos :=
  rfl

/-- Evaluation of `twoZonePWLField` in the negative subregion $\{v^\top x < \delta\}$. -/
@[simp]
public theorem twoZonePWLField_of_lt {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b_neg b_pos v : Fin n → ℝ} {δ : ℝ} {x : Fin n → ℝ} (hx : dotProduct v x < δ) :
    twoZonePWLField A_neg A_pos b_neg b_pos v δ x = A_neg *ᵥ x + b_neg :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `twoZonePWLField` in the nonnegative subregion $\{v^\top x \ge \delta\}$. -/
@[simp]
public theorem twoZonePWLField_of_le {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b_neg b_pos v : Fin n → ℝ} {δ : ℝ} {x : Fin n → ℝ} (hx : δ ≤ dotProduct v x) :
    twoZonePWLField A_neg A_pos b_neg b_pos v δ x = A_pos *ᵥ x + b_pos :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Evaluation of `twoZonePWLField` on the switching hyperplane $\{v^\top x = \delta\}$. -/
public theorem twoZonePWLField_of_eq {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b_neg b_pos v : Fin n → ℝ} {δ : ℝ} {x : Fin n → ℝ} (hx : dotProduct v x = δ) :
    twoZonePWLField A_neg A_pos b_neg b_pos v δ x = A_pos *ᵥ x + b_pos :=
  twoZonePWLField_of_le (le_of_eq hx.symm)

private lemma continuous_dotProduct_left (v : Fin n → ℝ) :
    Continuous fun x : Fin n → ℝ ↦ dotProduct v x := by
  unfold dotProduct
  fun_prop

private lemma continuous_affine_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Continuous fun x : Fin n → ℝ ↦ A *ᵥ x + b := by
  have hlin : Continuous (Matrix.mulVecLin A) := LinearMap.continuous_of_finiteDimensional _
  exact hlin.add continuous_const

/-- Global continuity of `twoZonePWLField` (for $v \neq 0$) is equivalent to agreement of the two
affine branches on the switching hyperplane $\{v^\top x = \delta\}$. -/
public theorem continuous_twoZonePWLField_iff {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b_neg b_pos v : Fin n → ℝ} (hv : v ≠ 0) (δ : ℝ) :
    Continuous (twoZonePWLField A_neg A_pos b_neg b_pos v δ) ↔
      ∀ x : Fin n → ℝ, dotProduct v x = δ → A_neg *ᵥ x + b_neg = A_pos *ᵥ x + b_pos := by
  constructor
  · intro hcont x hx
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := Function.ne_iff.mp hv
    let u : Fin n → ℝ := (v i₀)⁻¹ • Pi.single i₀ 1
    have hvu : dotProduct v u = 1 := by
      simp [u, dotProduct, Pi.single_apply, mul_inv_cancel₀ hi₀]
    let seq : ℕ → Fin n → ℝ := fun k ↦ x - (((k : ℝ) + 1)⁻¹) • u
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds x) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
        simpa [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0))
      simpa [seq] using tendsto_const_nhds.sub (h0.smul_const u)
    have hseq_lt : ∀ k : ℕ, dotProduct v (seq k) < δ := by
      intro k
      have hkpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      simp [seq, dotProduct_sub, dotProduct_smul, hx, hvu, hkpos]
    have h1 : Filter.Tendsto (fun k : ℕ ↦ twoZonePWLField A_neg A_pos b_neg b_pos v δ (seq k))
        Filter.atTop (nhds (twoZonePWLField A_neg A_pos b_neg b_pos v δ x)) :=
      (hcont.tendsto x).comp hseq_lim
    have h2 : Filter.Tendsto (fun k : ℕ ↦ A_neg *ᵥ seq k + b_neg)
        Filter.atTop (nhds (A_neg *ᵥ x + b_neg)) :=
      ((continuous_affine_mulVec A_neg b_neg).tendsto x).comp hseq_lim
    rw [twoZonePWLField_of_eq hx] at h1
    have h1' : Filter.Tendsto (fun k : ℕ ↦ A_neg *ᵥ seq k + b_neg)
        Filter.atTop (nhds (A_pos *ᵥ x + b_pos)) :=
      h1.congr fun k ↦ twoZonePWLField_of_lt (hseq_lt k)
    exact tendsto_nhds_unique h2 h1'
  · intro hmatch
    have heq : twoZonePWLField A_neg A_pos b_neg b_pos v δ =
        fun x ↦ if dotProduct v x ≤ δ then A_neg *ᵥ x + b_neg else A_pos *ᵥ x + b_pos := by
      ext x
      by_cases hlt : dotProduct v x < δ
      · simp [twoZonePWLField_of_lt hlt, le_of_lt hlt]
      · push Not at hlt
        rcases eq_or_lt_of_le hlt with heqδ | hgt
        · simp [twoZonePWLField_of_eq heqδ.symm, hmatch x heqδ.symm]
        · simp [twoZonePWLField_of_le hlt, not_le.mpr hgt]
    rw [heq]
    refine Continuous.if ?_
      (continuous_affine_mulVec A_neg b_neg) (continuous_affine_mulVec A_pos b_pos)
    intro x hx
    have hfr : frontier { y : Fin n → ℝ | dotProduct v y ≤ δ } ⊆
        { y : Fin n → ℝ | dotProduct v y = δ } :=
      frontier_le_subset_eq (continuous_dotProduct_left v) (continuous_const (y := δ))
    exact hmatch x (hfr hx)

/-- Algebraic jump characterization of hyperplane continuity (for $v \neq 0$): the two affine
vector fields match on $\{v^\top x = \delta\}$ if and only if there exists a unique jump vector
$c \in \mathbb{R}^n$ such that $A^+ - A^- = c v^\top$ and $b^+ - b^- = -\delta c$. -/
public theorem twoZonePWLField_hyperplane_jump_iff {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b_neg b_pos v : Fin n → ℝ} (hv : v ≠ 0) (δ : ℝ) :
    (∀ x : Fin n → ℝ, dotProduct v x = δ → A_neg *ᵥ x + b_neg = A_pos *ᵥ x + b_pos) ↔
      ∃ c : Fin n → ℝ,
        A_pos - A_neg = Matrix.vecMulVec c v ∧ b_pos - b_neg = (-δ) • c := by
  constructor
  · intro hmatch
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := Function.ne_iff.mp hv
    let u : Fin n → ℝ := (v i₀)⁻¹ • Pi.single i₀ 1
    have hvu : dotProduct v u = 1 := by
      simp [u, dotProduct, Pi.single_apply, mul_inv_cancel₀ hi₀]
    let x₀ : Fin n → ℝ := δ • u
    have hvx₀ : dotProduct v x₀ = δ := by
      simp [x₀, dotProduct_smul, hvu]
    have hx₀_eq : (A_pos - A_neg) *ᵥ x₀ + (b_pos - b_neg) = 0 := by
      have hm := hmatch x₀ hvx₀
      rw [Matrix.sub_mulVec]
      ext i
      have hmi := congrFun hm i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hmi ⊢
      linarith
    refine ⟨(A_pos - A_neg) *ᵥ u, ?_, ?_⟩
    · ext i j
      let y : Fin n → ℝ := x₀ + Pi.single j 1 - v j • u
      have hvy : dotProduct v y = δ := by
        simp [y, dotProduct_add, dotProduct_sub, dotProduct_smul, hvx₀, hvu]
      have hy_eq : (A_pos - A_neg) *ᵥ y + (b_pos - b_neg) = 0 := by
        have hm := hmatch y hvy
        rw [Matrix.sub_mulVec]
        ext k
        have hmk := congrFun hm k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hmk ⊢
        linarith
      have hlin : (A_pos - A_neg) *ᵥ y =
          (A_pos - A_neg) *ᵥ x₀ + (A_pos - A_neg) *ᵥ (Pi.single j 1) -
            v j • ((A_pos - A_neg) *ᵥ u) := by
        simp [y, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
      have hdiff : (A_pos - A_neg) *ᵥ (Pi.single j 1) = v j • ((A_pos - A_neg) *ᵥ u) := by
        ext k
        have h1 := congrFun hy_eq k
        have h2 := congrFun hx₀_eq k
        have h3 := congrFun hlin k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply] at h1 h2 h3 ⊢
        linarith
      have hi := congrFun hdiff i
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hi
      simp only [Matrix.vecMulVec_apply]
      rw [mul_comm]
      exact hi
    · have hb : b_pos - b_neg = -((A_pos - A_neg) *ᵥ x₀) := eq_neg_of_add_eq_zero_right hx₀_eq
      rw [hb]
      simp [x₀, Matrix.mulVec_smul, neg_smul]
  · rintro ⟨c, hA, hb⟩ x hx
    ext i
    have hAi := congrFun (Matrix.sub_mulVec A_pos A_neg x) i
    have hAi' := congrFun (congrArg (· *ᵥ x) hA) i
    have hbi := congrFun hb i
    have hdot : ∑ j : Fin n, c i * v j * x j = c i * δ := by
      calc
        ∑ j : Fin n, c i * v j * x j = c i * ∑ j : Fin n, v j * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = c i * δ := by rw [← dotProduct, hx]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply] at hAi hAi' hbi hdot ⊢
    linarith

end TwoZonePWL

section LureCanonical

variable {n : ℕ} [NeZero n]

/-- Lur'e canonical piecewise linear vector field
$F(z) = A z + b + \max(z_0, 0) c$ on $\mathbb{R}^n$ ($n \ge 1$). -/
@[expose] public noncomputable def lurePWLField (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  A *ᵥ z + b + max (z 0) 0 • c

/-- Definitional unfolding of `Dynamics.lurePWLField`. -/
public theorem lurePWLField_def (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) (z : Fin n → ℝ) :
    lurePWLField A b c z = A *ᵥ z + b + max (z 0) 0 • c :=
  rfl

/-- Evaluation of `lurePWLField` in the negative half-space $\{z_0 < 0\}$. -/
@[simp]
public theorem lurePWLField_of_neg {A : Matrix (Fin n) (Fin n) ℝ}
    {b c z : Fin n → ℝ} (hz : z 0 < 0) :
    lurePWLField A b c z = A *ᵥ z + b := by
  simp [lurePWLField_def, max_eq_right (le_of_lt hz)]

/-- Evaluation of `lurePWLField` in the nonnegative half-space $\{z_0 \ge 0\}$. -/
@[simp]
public theorem lurePWLField_of_nonneg {A : Matrix (Fin n) (Fin n) ℝ}
    {b c z : Fin n → ℝ} (hz : 0 ≤ z 0) :
    lurePWLField A b c z = (A + Matrix.vecMulVec c (Pi.single 0 1)) *ᵥ z + b := by
  ext i
  simp [lurePWLField_def, max_eq_left hz, Matrix.add_mulVec, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, Pi.single_apply]
  ring

/-- Every `lurePWLField` is globally continuous on $\mathbb{R}^n$. -/
public theorem continuous_lurePWLField (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) :
    Continuous (lurePWLField A b c) := by
  unfold lurePWLField
  have hlin : Continuous (Matrix.mulVecLin A) := LinearMap.continuous_of_finiteDimensional _
  have hmax : Continuous fun z : Fin n → ℝ ↦ max (z 0) 0 :=
    (continuous_apply (0 : Fin n)).max continuous_const
  exact (hlin.add continuous_const).add (hmax.smul continuous_const)

private noncomputable def normalFormMatrix (v : Fin n → ℝ) (i₀ : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦
    if r = 0 then v s
    else if s = Equiv.swap 0 i₀ r then 1 else 0

private noncomputable def swapColMatrix (i₀ : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k r ↦ if k = Equiv.swap (0 : Fin n) i₀ r then 1 else 0

private lemma normalFormMatrix_mulVec_zero (v : Fin n → ℝ) (i₀ : Fin n) (x : Fin n → ℝ) :
    (normalFormMatrix v i₀ *ᵥ x) 0 = dotProduct v x := by
  simp [normalFormMatrix, Matrix.mulVec, dotProduct]

private lemma det_normalFormMatrix_ne_zero {v : Fin n → ℝ} {i₀ : Fin n} (hi₀ : v i₀ ≠ 0) :
    (normalFormMatrix v i₀).det ≠ 0 := by
  let P : Matrix (Fin n) (Fin n) ℝ := swapColMatrix i₀
  let M : Matrix (Fin n) (Fin n) ℝ := normalFormMatrix v i₀ * P
  have hM_entry : ∀ r s : Fin n,
      M r s = if r = 0 then v (Equiv.swap 0 i₀ s) else if r = s then 1 else 0 := by
    intro r s
    simp only [M, Matrix.mul_apply, normalFormMatrix, P, swapColMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (Equiv.swap (0 : Fin n) i₀ s)]
    · by_cases hr0 : r = 0
      · simp [hr0]
      · simp only [hr0, ↓reduceIte]
        by_cases hrs : r = s
        · subst hrs
          simp
        · have hne : Equiv.swap 0 i₀ s ≠ Equiv.swap 0 i₀ r :=
            (Equiv.swap 0 i₀).injective.ne (Ne.symm hrs)
          simp [hrs, hne]
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hM_tri : Matrix.BlockTriangular M (fun r : Fin n ↦ r.val) := by
    intro r s hrs
    rw [hM_entry]
    have hr0 : r ≠ 0 := by
      intro h0
      subst h0
      exact Nat.not_lt_zero _ hrs
    have hrs' : r ≠ s := Fin.ne_of_val_ne (ne_of_gt hrs)
    simp [hr0, hrs']
  have hM_det : M.det = v i₀ := by
    rw [Matrix.det_of_isUpperTriangular hM_tri]
    have hprod : ∏ r : Fin n, M r r =
        M 0 0 * ∏ r ∈ Finset.univ.erase 0, M r r :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)).symm
    rw [hprod]
    have h00 : M 0 0 = v i₀ := by
      rw [hM_entry]
      simp
    have hrest : ∏ r ∈ Finset.univ.erase 0, M r r = 1 := by
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      rw [hM_entry]
      simp [hr0]
    rw [h00, hrest, mul_one]
  have hdet_prod : (normalFormMatrix v i₀).det * P.det = v i₀ := by
    rw [← Matrix.det_mul]
    exact hM_det
  exact left_ne_zero_of_mul (hdet_prod.symm ▸ hi₀)

/-- Lur'e canonical normal form theorem (Carmona et al. 2002, Proposition 1): every continuous
two-zone piecewise linear system on $\mathbb{R}^n$ ($n \ge 1$, $v \neq 0$) transforms via an
invertible affine coordinate change $z = T(x - x_0)$ to Lur'e canonical form
$A z + b + \max(z_0, 0) c$. -/
public theorem exists_lureNormalForm {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {b_neg b_pos v : Fin n → ℝ} (hv : v ≠ 0) (δ : ℝ)
    (hcont : ∀ x : Fin n → ℝ, dotProduct v x = δ → A_neg *ᵥ x + b_neg = A_pos *ᵥ x + b_pos) :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
      (b c : Fin n → ℝ),
      IsUnit T.det ∧
      (∀ x : Fin n → ℝ, (T *ᵥ (x - x₀)) 0 = dotProduct v x - δ) ∧
      (∀ x : Fin n → ℝ,
        T *ᵥ twoZonePWLField A_neg A_pos b_neg b_pos v δ x =
          lurePWLField A b c (T *ᵥ (x - x₀))) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨c₀, hA_jump, hb_jump⟩ := (twoZonePWLField_hyperplane_jump_iff hv δ).mp hcont
  let T : Matrix (Fin n) (Fin n) ℝ := normalFormMatrix v i₀
  have hT_unit : IsUnit T.det := isUnit_iff_ne_zero.mpr (det_normalFormMatrix_ne_zero hi₀)
  let x₀ : Fin n → ℝ := (δ * (v i₀)⁻¹) • Pi.single i₀ 1
  have hvx₀ : dotProduct v x₀ = δ := by
    simp [x₀, dotProduct, Pi.single_apply, mul_left_comm, mul_inv_cancel₀ hi₀]
  let A : Matrix (Fin n) (Fin n) ℝ := T * A_neg * T⁻¹
  let b : Fin n → ℝ := T *ᵥ (A_neg *ᵥ x₀ + b_neg)
  let c : Fin n → ℝ := T *ᵥ c₀
  refine ⟨T, x₀, A, b, c, hT_unit, ?_, ?_⟩
  · intro x
    rw [Matrix.mulVec_sub, Pi.sub_apply, normalFormMatrix_mulVec_zero,
      normalFormMatrix_mulVec_zero, hvx₀]
  · intro x
    have hcoord : (T *ᵥ (x - x₀)) 0 = dotProduct v x - δ := by
      rw [Matrix.mulVec_sub, Pi.sub_apply, normalFormMatrix_mulVec_zero,
        normalFormMatrix_mulVec_zero, hvx₀]
    have hTinv : T⁻¹ *ᵥ (T *ᵥ (x - x₀)) = x - x₀ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hT_unit, Matrix.one_mulVec]
    have hbase : A *ᵥ (T *ᵥ (x - x₀)) + b = T *ᵥ (A_neg *ᵥ x + b_neg) := by
      simp only [A, b, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hTinv]
      rw [← Matrix.mulVec_add, Matrix.mulVec_sub]
      abel_nf
    by_cases hlt : dotProduct v x < δ
    · have hz0 : (T *ᵥ (x - x₀)) 0 < 0 := by linarith
      rw [twoZonePWLField_of_lt hlt, lurePWLField_of_neg hz0, hbase]
    · push Not at hlt
      have hz0 : 0 ≤ (T *ᵥ (x - x₀)) 0 := by linarith
      rw [twoZonePWLField_of_le hlt, lurePWLField_of_nonneg hz0, Matrix.add_mulVec]
      have hrank : Matrix.vecMulVec c (Pi.single (0 : Fin n) (1 : ℝ)) *ᵥ (T *ᵥ (x - x₀)) =
          (dotProduct v x - δ) • c := by
        ext i
        have hc0 : ∑ x_1 : Fin n, T 0 x_1 * (x - x₀) x_1 = (T *ᵥ (x - x₀)) 0 := rfl
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply,
          mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        rw [hc0, hcoord, mul_comm]
        rfl
      rw [hrank, add_right_comm, hbase]
      have hAplus : A_pos = A_neg + Matrix.vecMulVec c₀ v := eq_add_of_sub_eq' hA_jump
      have hbplus : b_pos = b_neg + (-δ) • c₀ := eq_add_of_sub_eq' hb_jump
      rw [hAplus, hbplus, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_add, Matrix.mulVec_smul]
      have hrank₀ : T *ᵥ (Matrix.vecMulVec c₀ v *ᵥ x) = dotProduct v x • c := by
        ext i
        have hdot_expand :
            ∑ j : Fin n, T i j * ∑ k : Fin n, c₀ j * v k * x k =
              (∑ k : Fin n, v k * x k) * ∑ j : Fin n, T i j * c₀ j := by
          calc
            ∑ j : Fin n, T i j * ∑ k : Fin n, c₀ j * v k * x k =
                ∑ j : Fin n, ∑ k : Fin n, T i j * (c₀ j * v k * x k) :=
              Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
            _ = ∑ k : Fin n, ∑ j : Fin n, T i j * (c₀ j * v k * x k) := Finset.sum_comm
            _ = ∑ k : Fin n, (v k * x k) * ∑ j : Fin n, T i j * c₀ j := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (∑ k : Fin n, v k * x k) * ∑ j : Fin n, T i j * c₀ j :=
              (Finset.sum_mul _ _ _).symm
        simpa [c, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply] using hdot_expand
      rw [hrank₀, Matrix.mulVec_add]
      simp only [c, sub_smul, neg_smul]
      abel

end LureCanonical

section HomogeneousCone

variable {n : ℕ} [NeZero n]

/-- Positive homogeneity of the homogeneous Lur'e piecewise linear vector field ($b = 0$). -/
public theorem lurePWLField_zero_smul (A : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    lurePWLField A 0 c (β • x) = β • lurePWLField A 0 c x := by
  simp only [lurePWLField_def, add_zero, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    smul_add, smul_smul]
  have hmax : max (β * x 0) 0 = β * max (x 0) 0 := by
    rcases le_or_gt 0 (x 0) with hx | hx
    · rw [max_eq_left (mul_nonneg hβ hx), max_eq_left hx]
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hβ (le_of_lt hx)),
        max_eq_right (le_of_lt hx), mul_zero]
  rw [hmax]

/-- First return time $t(\xi) = \inf \{ t > 0 \mid (\exp(t A)\xi)_0 = 0 \}$ to the switching
hyperplane $\{x_0 = 0\}$ along the linear subsystem $\dot{x} = A x$. -/
@[expose] public noncomputable def firstReturnTime' (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ (NormedSpace.exp (t • A) *ᵥ ξ) 0 = 0 }

/-- Definitional unfolding of `Dynamics.firstReturnTime`. -/
private theorem firstReturnTime_def (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) :
    firstReturnTime' A ξ = sInf { t : ℝ | 0 < t ∧ (NormedSpace.exp (t • A) *ᵥ ξ) 0 = 0 } :=
  rfl

/-- Degree-$0$ positive homogeneity of the first return time:
$t(\beta \xi) = t(\xi)$ for all $\beta > 0$ (Küpper 2008). -/
public theorem firstReturnTime_smul (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    firstReturnTime' A (β • ξ) = firstReturnTime' A ξ := by
  simp only [firstReturnTime_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    mul_eq_zero, ne_of_gt hβ, false_or]

/-- Poincaré half-map $\mathcal{P}_A(\xi) = \exp(t(\xi) A)\xi$ mapping a state on the switching
hyperplane to its first return point. -/
@[expose] public noncomputable def pwlHalfMap (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) : Fin n → ℝ :=
  NormedSpace.exp (firstReturnTime' A ξ • A) *ᵥ ξ

/-- Definitional unfolding of `Dynamics.pwlHalfMap`. -/
public theorem pwlHalfMap_def (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) :
    pwlHalfMap A ξ = NormedSpace.exp (firstReturnTime' A ξ • A) *ᵥ ξ :=
  rfl

/-- Degree-$1$ positive homogeneity of the Poincaré half-map:
$\mathcal{P}_A(\beta \xi) = \beta \mathcal{P}_A(\xi)$ for all $\beta > 0$. -/
public theorem pwlHalfMap_smul (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    pwlHalfMap A (β • ξ) = β • pwlHalfMap A ξ := by
  rw [pwlHalfMap_def, firstReturnTime_smul A ξ hβ, Matrix.mulVec_smul, pwlHalfMap_def]

/-- Full two-zone Poincaré return map
$\mathcal{P}(\xi) = \mathcal{P}_{A^+}(\mathcal{P}_{A^-}(\xi))$ of a homogeneous $2\mathrm{CPL}_n$
system. -/
@[expose] public noncomputable def pwlPoincareMap' (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) : Fin n → ℝ :=
  pwlHalfMap A_pos (pwlHalfMap A_neg ξ)

/-- Definitional unfolding of `Dynamics.pwlPoincareMap`. -/
public theorem pwlPoincareMap_def' (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) :
    pwlPoincareMap' A_neg A_pos ξ = pwlHalfMap A_pos (pwlHalfMap A_neg ξ) :=
  rfl

/-- Degree-$1$ positive homogeneity of the full Poincaré map:
$\mathcal{P}(\beta \xi) = \beta \mathcal{P}(\xi)$ for all $\beta > 0$. -/
public theorem pwlPoincareMap_smul' (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    pwlPoincareMap' A_neg A_pos (β • ξ) = β • pwlPoincareMap' A_neg A_pos ξ := by
  rw [pwlPoincareMap_def', pwlHalfMap_smul A_neg ξ hβ, pwlHalfMap_smul A_pos _ hβ,
    pwlPoincareMap_def']

/-- Invariant cone ray iteration: if $\mathcal{P}(\xi) = \mu \xi$ with $\mu > 0$, then every point
$\beta \xi$ ($\beta > 0$) on the ray satisfies $\mathcal{P}^{[k]}(\beta \xi) = (\mu^k \beta) \xi$
for all $k \in \mathbb{N}$. -/
public theorem iterate_pwlPoincareMap_smul_of_eigenray {A_neg A_pos : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ) (heig : pwlPoincareMap' A_neg A_pos ξ = μ • ξ)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (pwlPoincareMap' A_neg A_pos)^[k] (β • ξ) = (μ ^ k * β) • ξ := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      pwlPoincareMap_smul' A_neg A_pos ξ (mul_pos (pow_pos hμ k) hβ), heig, smul_smul, pow_succ]
    ring_nf

end HomogeneousCone

end Dynamics
