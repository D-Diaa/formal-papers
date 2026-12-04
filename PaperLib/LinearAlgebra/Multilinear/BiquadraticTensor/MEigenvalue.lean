module

public import PaperLib.LinearAlgebra.Multilinear.BiquadraticTensor.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# M-Eigenvalues, KKT Stationarity, and Variational Characterization for Biquadratic Tensors

Spectral theory of M-eigenpairs and M-eigenvalues for real fourth-order biquadratic tensors
`PaperLib.BiquadraticTensor I J ℝ`: the product unit sphere `unitSphereProd I J`, continuity of
`eval`, `gradX`, and `gradY`, M-eigenpairs and M-eigenvalues with sign-orbit, reindexing, and
symmetrization invariance, purely algebraic KKT stationarity on `unitSphereProd I J`, the
Qi–Dai–Han / Qi–Cui variational existence and compactness theorem (`maxMEigenvalue`,
`minMEigenvalue`, `mSpectralRadius`), M-eigenvalue characterizations of positive semidefiniteness
and positive definiteness, and explicit `Fin 2` witnesses.

## Main declarations

* `PaperLib.BiquadraticTensor.unitSphereProd`: product of Euclidean unit spheres
  `PaperLib.Matrix.unitDotSphere I ×ˢ PaperLib.Matrix.unitDotSphere J`, with compactness,
  closedness, and nonemptiness.
* `PaperLib.BiquadraticTensor.continuous_eval`, `PaperLib.BiquadraticTensor.continuous_gradX`,
  `PaperLib.BiquadraticTensor.continuous_gradY`: continuity of evaluation and half-gradients.
* `PaperLib.BiquadraticTensor.IsMEigenpair`, `PaperLib.BiquadraticTensor.IsMEigenvalue`,
  `PaperLib.BiquadraticTensor.mEigenvalueSet`: M-eigenpairs, M-eigenvalues, Rayleigh identity,
  sign-orbit symmetries, reindexing invariance, and symmetrization invariance.
* `PaperLib.BiquadraticTensor.isMEigenpair_of_isMaxOn_unitSphereProd`,
  `PaperLib.BiquadraticTensor.isMEigenpair_of_isMinOn_unitSphereProd`: calculus-free algebraic KKT
  stationarity theorems on `unitSphereProd I J`.
* `PaperLib.BiquadraticTensor.exists_isMEigenpair_isGreatest_eval`,
  `PaperLib.BiquadraticTensor.exists_isMEigenpair_isLeast_eval`,
  `PaperLib.BiquadraticTensor.mEigenvalueSet_nonempty`,
  `PaperLib.BiquadraticTensor.isCompact_mEigenvalueSet`,
  `PaperLib.BiquadraticTensor.isClosed_mEigenvalueSet`,
  `PaperLib.BiquadraticTensor.bddAbove_mEigenvalueSet`,
  `PaperLib.BiquadraticTensor.bddBelow_mEigenvalueSet`: existence and topological properties of the
  M-spectrum.
* `PaperLib.BiquadraticTensor.maxMEigenvalue`, `PaperLib.BiquadraticTensor.minMEigenvalue`,
  `PaperLib.BiquadraticTensor.mSpectralRadius`: extremal M-eigenvalues and M-spectral radius,
  variational identities, reindexing invariance, and definiteness equivalences
  (`isPosSemidef_iff_forall_isMEigenvalue_nonneg`, `isPosSemidef_iff_minMEigenvalue_nonneg`,
  `isPosDef_iff_forall_isMEigenvalue_pos`, `isPosDef_iff_minMEigenvalue_pos`).
* `PaperLib.BiquadraticTensor.idTensor_isMEigenpair`,
  `PaperLib.BiquadraticTensor.idTensor_maxMEigenvalue`,
  `PaperLib.BiquadraticTensor.exists_idTensor_mEigenvalue_fin_two`,
  `PaperLib.BiquadraticTensor.exists_neg_idTensor_not_isPosSemidef_fin_two`: concrete `Fin 2`
  witnesses.
-/

public section

open scoped Matrix

namespace PaperLib

namespace BiquadraticTensor

/-! ### Product Unit Sphere and Continuity -/

section ProductSphereAndContinuity

variable (I J : Type*) [Fintype I] [Fintype J]

/-- The product of Euclidean unit spheres
`PaperLib.Matrix.unitDotSphere I ×ˢ PaperLib.Matrix.unitDotSphere J`. -/
def unitSphereProd : Set ((I → ℝ) × (J → ℝ)) :=
  PaperLib.Matrix.unitDotSphere I ×ˢ PaperLib.Matrix.unitDotSphere J

/-- Definitional formula for `unitSphereProd`. -/
theorem unitSphereProd_def :
    unitSphereProd I J = PaperLib.Matrix.unitDotSphere I ×ˢ PaperLib.Matrix.unitDotSphere J := by
  rfl

variable {I J}

/-- Membership characterization for `unitSphereProd`. -/
@[simp, grind =] theorem mem_unitSphereProd_iff {p : (I → ℝ) × (J → ℝ)} :
    p ∈ unitSphereProd I J ↔
      p.1 ∈ PaperLib.Matrix.unitDotSphere I ∧ p.2 ∈ PaperLib.Matrix.unitDotSphere J :=
  by rfl

/-- `unitSphereProd I J` is compact. -/
theorem isCompact_unitSphereProd : IsCompact (unitSphereProd I J) :=
  PaperLib.Matrix.isCompact_unitDotSphere.prod PaperLib.Matrix.isCompact_unitDotSphere

/-- `unitSphereProd I J` is closed. -/
theorem isClosed_unitSphereProd : IsClosed (unitSphereProd I J) :=
  isCompact_unitSphereProd.isClosed

/-- `unitSphereProd I J` is nonempty whenever `I` and `J` are nonempty. -/
theorem nonempty_unitSphereProd [Nonempty I] [Nonempty J] : (unitSphereProd I J).Nonempty :=
  PaperLib.Matrix.nonempty_unitDotSphere.prod PaperLib.Matrix.nonempty_unitDotSphere

/-- Continuity of biquadratic evaluation `(x, y) ↦ A.eval x y` on `(I → ℝ) × (J → ℝ)`. -/
theorem continuous_eval (A : BiquadraticTensor I J ℝ) :
    Continuous fun p : (I → ℝ) × (J → ℝ) ↦ A.eval p.1 p.2 := by
  rw [show (fun p : (I → ℝ) × (J → ℝ) ↦ A.eval p.1 p.2) =
    fun p ↦ ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, A i₁ j₁ i₂ j₂ * p.1 i₁ * p.2 j₁ * p.1 i₂ * p.2 j₂ from
      funext fun p ↦ eval_apply A p.1 p.2]
  fun_prop

/-- Continuity of the `x`-half-gradient `(x, y) ↦ A.gradX x y` on `(I → ℝ) × (J → ℝ)`. -/
theorem continuous_gradX (A : BiquadraticTensor I J ℝ) :
    Continuous fun p : (I → ℝ) × (J → ℝ) ↦ A.gradX p.1 p.2 := by
  refine continuous_pi fun i ↦ ?_
  rw [show (fun p : (I → ℝ) × (J → ℝ) ↦ A.gradX p.1 p.2 i) =
    fun p ↦ (2 : ℝ)⁻¹ *
      ((∑ i₁, ∑ j₁, ∑ j₂, A i₁ j₁ i j₂ * p.1 i₁ * p.2 j₁ * p.2 j₂) +
        (∑ i₂, ∑ j₁, ∑ j₂, A i j₁ i₂ j₂ * p.2 j₁ * p.1 i₂ * p.2 j₂)) from
      funext fun p ↦ by rw [gradX_apply, contractXRight_apply, contractXLeft_apply]]
  fun_prop

/-- Continuity of the `y`-half-gradient `(x, y) ↦ A.gradY x y` on `(I → ℝ) × (J → ℝ)`. -/
theorem continuous_gradY (A : BiquadraticTensor I J ℝ) :
    Continuous fun p : (I → ℝ) × (J → ℝ) ↦ A.gradY p.1 p.2 := by
  refine continuous_pi fun j ↦ ?_
  rw [show (fun p : (I → ℝ) × (J → ℝ) ↦ A.gradY p.1 p.2 j) =
    fun p ↦ (2 : ℝ)⁻¹ *
      ((∑ i₁, ∑ i₂, ∑ j₁, A i₁ j₁ i₂ j * p.1 i₁ * p.2 j₁ * p.1 i₂) +
        (∑ i₁, ∑ i₂, ∑ j₂, A i₁ j i₂ j₂ * p.1 i₁ * p.1 i₂ * p.2 j₂)) from
      funext fun p ↦ by rw [gradY_apply, contractYRight_apply, contractYLeft_apply]]
  fun_prop

end ProductSphereAndContinuity

/-! ### M-Eigenpairs, M-Eigenvalues, and Invariance Properties -/

section MEigenDef

variable {I J I' J' : Type*} [Fintype I] [Fintype J]

/-- A triple `(lam, x, y)` is an **M-eigenpair** of a real biquadratic tensor `A` if
`A.gradX x y = lam • x`, `A.gradY x y = lam • y`, `x ∈ PaperLib.Matrix.unitDotSphere I`, and
`y ∈ PaperLib.Matrix.unitDotSphere J`. -/
def IsMEigenpair (A : BiquadraticTensor I J ℝ) (lam : ℝ) (x : I → ℝ) (y : J → ℝ) : Prop :=
  A.gradX x y = lam • x ∧ A.gradY x y = lam • y ∧
    x ∈ PaperLib.Matrix.unitDotSphere I ∧ y ∈ PaperLib.Matrix.unitDotSphere J

/-- Definitional formula for `IsMEigenpair`. -/
theorem isMEigenpair_def (A : BiquadraticTensor I J ℝ) (lam : ℝ) (x : I → ℝ) (y : J → ℝ) :
    A.IsMEigenpair lam x y = (A.gradX x y = lam • x ∧ A.gradY x y = lam • y ∧
      x ∈ PaperLib.Matrix.unitDotSphere I ∧ y ∈ PaperLib.Matrix.unitDotSphere J) := by rfl

/-- Characterization of `IsMEigenpair`. -/
@[grind =] theorem isMEigenpair_iff {A : BiquadraticTensor I J ℝ} {lam : ℝ} {x : I → ℝ}
    {y : J → ℝ} :
    A.IsMEigenpair lam x y ↔ A.gradX x y = lam • x ∧ A.gradY x y = lam • y ∧
      x ∈ PaperLib.Matrix.unitDotSphere I ∧ y ∈ PaperLib.Matrix.unitDotSphere J := by rfl

/-- A real scalar `lam` is an **M-eigenvalue** of `A` if there exist unit vectors `x, y` forming
an M-eigenpair `(lam, x, y)`. -/
def IsMEigenvalue (A : BiquadraticTensor I J ℝ) (lam : ℝ) : Prop :=
  ∃ x y, A.IsMEigenpair lam x y

/-- Definitional formula for `IsMEigenvalue`. -/
theorem isMEigenvalue_def (A : BiquadraticTensor I J ℝ) (lam : ℝ) :
    A.IsMEigenvalue lam = (∃ x y, A.IsMEigenpair lam x y) := by rfl

/-- Characterization of `IsMEigenvalue`. -/
@[grind =] theorem isMEigenvalue_iff {A : BiquadraticTensor I J ℝ} {lam : ℝ} :
    A.IsMEigenvalue lam ↔ ∃ x y, A.IsMEigenpair lam x y := by rfl

/-- The **M-spectrum** (set of all M-eigenvalues) of a real biquadratic tensor `A`. -/
def mEigenvalueSet (A : BiquadraticTensor I J ℝ) : Set ℝ :=
  {lam | A.IsMEigenvalue lam}

/-- Definitional formula for `mEigenvalueSet`. -/
theorem mEigenvalueSet_def (A : BiquadraticTensor I J ℝ) :
    A.mEigenvalueSet = {lam | A.IsMEigenvalue lam} := by rfl

/-- Membership characterization for `mEigenvalueSet`. -/
@[simp, grind =] theorem mem_mEigenvalueSet_iff {A : BiquadraticTensor I J ℝ} {lam : ℝ} :
    lam ∈ A.mEigenvalueSet ↔ A.IsMEigenvalue lam := by rfl

variable {A : BiquadraticTensor I J ℝ} {lam : ℝ} {x : I → ℝ} {y : J → ℝ}

/-- First stationarity equation of an M-eigenpair. -/
theorem IsMEigenpair.gradX_eq (h : A.IsMEigenpair lam x y) : A.gradX x y = lam • x := h.1

/-- Second stationarity equation of an M-eigenpair. -/
theorem IsMEigenpair.gradY_eq (h : A.IsMEigenpair lam x y) : A.gradY x y = lam • y := h.2.1

/-- Left unit-sphere membership of an M-eigenpair. -/
theorem IsMEigenpair.mem_unitDotSphere_left (h : A.IsMEigenpair lam x y) :
    x ∈ PaperLib.Matrix.unitDotSphere I := h.2.2.1

/-- Right unit-sphere membership of an M-eigenpair. -/
theorem IsMEigenpair.mem_unitDotSphere_right (h : A.IsMEigenpair lam x y) :
    y ∈ PaperLib.Matrix.unitDotSphere J := h.2.2.2

/-- Left unit-norm identity `x ⬝ᵥ x = 1` for an M-eigenpair. -/
theorem IsMEigenpair.dotProduct_left (h : A.IsMEigenpair lam x y) : x ⬝ᵥ x = 1 :=
  PaperLib.Matrix.mem_unitDotSphere_iff.mp h.mem_unitDotSphere_left

/-- Right unit-norm identity `y ⬝ᵥ y = 1` for an M-eigenpair. -/
theorem IsMEigenpair.dotProduct_right (h : A.IsMEigenpair lam x y) : y ⬝ᵥ y = 1 :=
  PaperLib.Matrix.mem_unitDotSphere_iff.mp h.mem_unitDotSphere_right

/-- Rayleigh identity: at any M-eigenpair `(lam, x, y)`, `A.eval x y = lam`. -/
theorem IsMEigenpair.eval_eq (h : A.IsMEigenpair lam x y) : A.eval x y = lam := by
  rw [← dotProduct_gradX, h.gradX_eq, dotProduct_smul, smul_eq_mul, h.dotProduct_left, mul_one]

/-- Every M-eigenpair witnesses that its scalar is an M-eigenvalue. -/
theorem IsMEigenpair.isMEigenvalue (h : A.IsMEigenpair lam x y) : A.IsMEigenvalue lam :=
  ⟨x, y, h⟩

/-- Sign-orbit symmetry: `(lam, -x, y)` is an M-eigenpair whenever `(lam, x, y)` is. -/
theorem IsMEigenpair.neg_left (h : A.IsMEigenpair lam x y) : A.IsMEigenpair lam (-x) y :=
  ⟨by rw [gradX_neg_left, h.gradX_eq, smul_neg],
    by rw [gradY_neg_left, h.gradY_eq],
    PaperLib.Matrix.neg_mem_unitDotSphere_iff.mpr h.mem_unitDotSphere_left,
    h.mem_unitDotSphere_right⟩

/-- Sign-orbit symmetry: `(lam, x, -y)` is an M-eigenpair whenever `(lam, x, y)` is. -/
theorem IsMEigenpair.neg_right (h : A.IsMEigenpair lam x y) : A.IsMEigenpair lam x (-y) :=
  ⟨by rw [gradX_neg_right, h.gradX_eq],
    by rw [gradY_neg_right, h.gradY_eq, smul_neg],
    h.mem_unitDotSphere_left,
    PaperLib.Matrix.neg_mem_unitDotSphere_iff.mpr h.mem_unitDotSphere_right⟩

/-- Sign-orbit symmetry: `(lam, -x, -y)` is an M-eigenpair whenever `(lam, x, y)` is. -/
theorem IsMEigenpair.neg_both (h : A.IsMEigenpair lam x y) : A.IsMEigenpair lam (-x) (-y) :=
  h.neg_left.neg_right

private lemma comp_equiv_mem_unitDotSphere_iff [Fintype I'] (eI : I ≃ I') (u : I' → ℝ) :
    u ∘ eI ∈ PaperLib.Matrix.unitDotSphere I ↔ u ∈ PaperLib.Matrix.unitDotSphere I' := by
  simp only [PaperLib.Matrix.mem_unitDotSphere_iff, dotProduct, Function.comp_apply]
  rw [eI.sum_comp (fun i' ↦ u i' * u i')]

/-- Reindexing invariance of M-eigenpairs. -/
theorem isMEigenpair_reindex_iff [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J ℝ)
    (eI : I ≃ I') (eJ : J ≃ J') (lam : ℝ) (x : I' → ℝ) (y : J' → ℝ) :
    (A.reindex eI eJ).IsMEigenpair lam x y ↔ A.IsMEigenpair lam (x ∘ eI) (y ∘ eJ) := by
  simp only [isMEigenpair_iff, gradX_reindex, gradY_reindex,
    ← comp_equiv_mem_unitDotSphere_iff eI x, ← comp_equiv_mem_unitDotSphere_iff eJ y]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · constructor
    · intro h
      funext i
      have hi := congrFun h (eI i)
      simpa [Function.comp_apply] using hi
    · intro h
      funext i'
      have hi := congrFun h (eI.symm i')
      simpa [Function.comp_apply] using hi
  · constructor
    · intro h
      funext j
      have hj := congrFun h (eJ j)
      simpa [Function.comp_apply] using hj
    · intro h
      funext j'
      have hj := congrFun h (eJ.symm j')
      simpa [Function.comp_apply] using hj

/-- Reindexing invariance of M-eigenvalues. -/
theorem isMEigenvalue_reindex_iff [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J ℝ)
    (eI : I ≃ I') (eJ : J ≃ J') (lam : ℝ) :
    (A.reindex eI eJ).IsMEigenvalue lam ↔ A.IsMEigenvalue lam := by
  refine ⟨fun ⟨x, y, h⟩ ↦ ⟨x ∘ eI, y ∘ eJ, (isMEigenpair_reindex_iff A eI eJ lam x y).mp h⟩,
    fun ⟨x, y, h⟩ ↦ ⟨x ∘ eI.symm, y ∘ eJ.symm,
      (isMEigenpair_reindex_iff A eI eJ lam (x ∘ eI.symm) (y ∘ eJ.symm)).mpr ?_⟩⟩
  simpa [Function.comp_def] using h

/-- For a symmetric biquadratic tensor, M-eigenpairs can be written using `contractXLeft` and
`contractYLeft`. -/
theorem IsSymm.isMEigenpair_iff (hA : A.IsSymm) :
    A.IsMEigenpair lam x y ↔ A.contractXLeft x y = lam • x ∧ A.contractYLeft x y = lam • y ∧
      x ∈ PaperLib.Matrix.unitDotSphere I ∧ y ∈ PaperLib.Matrix.unitDotSphere J := by
  rw [BiquadraticTensor.isMEigenpair_iff, hA.gradX_eq_contractXLeft, hA.gradY_eq_contractYLeft]

/-- For a symmetric biquadratic tensor, M-eigenpairs can be written using `contractXRight` and
`contractYRight`. -/
theorem IsSymm.isMEigenpair_iff_contractRight (hA : A.IsSymm) :
    A.IsMEigenpair lam x y ↔ A.contractXRight x y = lam • x ∧ A.contractYRight x y = lam • y ∧
      x ∈ PaperLib.Matrix.unitDotSphere I ∧ y ∈ PaperLib.Matrix.unitDotSphere J := by
  rw [BiquadraticTensor.isMEigenpair_iff, hA.gradX_eq_contractXRight, hA.gradY_eq_contractYRight]

/-- Symmetrization preserves M-eigenpairs. -/
theorem symmetrize_isMEigenpair_iff :
    A.symmetrize.IsMEigenpair lam x y ↔ A.IsMEigenpair lam x y := by
  simp only [isMEigenpair_iff, symmetrize_gradX, symmetrize_gradY]

/-- Symmetrization preserves M-eigenvalues. -/
theorem symmetrize_isMEigenvalue_iff :
    A.symmetrize.IsMEigenvalue lam ↔ A.IsMEigenvalue lam := by
  simp only [isMEigenvalue_iff, symmetrize_isMEigenpair_iff]

end MEigenDef

/-! ### Algebraic KKT Stationarity on `unitSphereProd` -/

section KKTStationarity

variable {I J : Type*} [Fintype I] [Fintype J]

private lemma eq_zero_of_forall_quad_nonpos {p q : ℝ}
    (h : ∀ t : ℝ, 2 * p * t + q * t ^ 2 ≤ 0) : p = 0 := by
  have hq : q ≤ 0 := by linarith [h 1, h (-1)]
  have hden : 0 < 1 - q := by linarith
  have hval := h (p / (1 - q))
  rw [show 2 * p * (p / (1 - q)) + q * (p / (1 - q)) ^ 2 = p ^ 2 * (2 - q) / (1 - q) ^ 2 by
    field_simp [hden.ne']; ring, div_nonpos_iff] at hval
  have hsq : p ^ 2 * (2 - q) ≤ 0 :=
    hval.elim (fun ⟨_, hle⟩ ↦ by linarith [sq_pos_of_pos hden, hle]) (·.1)
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_left hsq (by linarith)) (sq_nonneg p))

private lemma eq_zero_of_dotProduct_self_le_zero {K : Type*} [Fintype K] {v : K → ℝ}
    (hv : v ⬝ᵥ v ≤ 0) : v = 0 := by
  by_contra hne
  have hpos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := v)).mpr hne
  exact hpos.not_ge hv

private lemma mulVec_eq_smul_of_isMax_unitDotSphere {K : Type*} [Fintype K] {M : Matrix K K ℝ}
    (hM : M.IsSymm) {x : K → ℝ} (hx : x ∈ PaperLib.Matrix.unitDotSphere K)
    (hmax : ∀ u ∈ PaperLib.Matrix.unitDotSphere K, u ⬝ᵥ (M *ᵥ u) ≤ x ⬝ᵥ (M *ᵥ x)) :
    M *ᵥ x = (x ⬝ᵥ (M *ᵥ x)) • x := by
  set lam := x ⬝ᵥ (M *ᵥ x)
  have hx1 : x ⬝ᵥ x = 1 := PaperLib.Matrix.mem_unitDotSphere_iff.mp hx
  have hsym (u v : K → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    calc u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
      _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = (M *ᵥ u) ⬝ᵥ v := by rw [hM.eq]
      _ = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
  have horth (v : K → ℝ) (hv : x ⬝ᵥ v = 0) : v ⬝ᵥ (M *ᵥ x) = 0 := by
    refine eq_zero_of_forall_quad_nonpos (q := v ⬝ᵥ (M *ᵥ v) - lam * (v ⬝ᵥ v)) fun t ↦ ?_
    set xt := x + t • v
    have hxt_dot : xt ⬝ᵥ xt = 1 + t ^ 2 * (v ⬝ᵥ v) := by
      simp only [xt, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm v x, hv, hx1]
      ring
    have hxt_pos : 0 < xt ⬝ᵥ xt :=
      hxt_dot ▸ by linarith [mul_nonneg (sq_nonneg t) (Matrix.dotProduct_self_nonneg v)]
    have hxt_ne : xt ≠ 0 := fun h0 ↦ by
      rw [h0, zero_dotProduct] at hxt_pos
      exact lt_irrefl 0 hxt_pos
    have hle := hmax _ (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hxt_ne)
    set r := Real.sqrt (xt ⬝ᵥ xt)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hxt_pos).ne'
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hle
    have h1 := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    have hcancel : r ^ 2 * (r⁻¹ * (r⁻¹ * (xt ⬝ᵥ (M *ᵥ xt)))) = xt ⬝ᵥ (M *ᵥ xt) := by
      field_simp [hr]
    have hquad : xt ⬝ᵥ (M *ᵥ xt) = lam + 2 * t * (v ⬝ᵥ (M *ᵥ x)) + t ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
      simp only [xt, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym x v]
      ring
    rw [hcancel, Real.sq_sqrt hxt_pos.le, hxt_dot, hquad] at h1
    linarith
  set v := M *ᵥ x - lam • x
  have hxv : x ⬝ᵥ v = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hx1, mul_one, sub_self]
  exact sub_eq_zero.mp <| eq_zero_of_dotProduct_self_le_zero <| le_of_eq <| by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, horth v hxv, dotProduct_comm v x, hxv,
      mul_zero, sub_zero]

private lemma mulVec_eq_smul_of_isMin_unitDotSphere {K : Type*} [Fintype K] {M : Matrix K K ℝ}
    (hM : M.IsSymm) {x : K → ℝ} (hx : x ∈ PaperLib.Matrix.unitDotSphere K)
    (hmin : ∀ u ∈ PaperLib.Matrix.unitDotSphere K, x ⬝ᵥ (M *ᵥ x) ≤ u ⬝ᵥ (M *ᵥ u)) :
    M *ᵥ x = (x ⬝ᵥ (M *ᵥ x)) • x := by
  have hnegM : (-M).IsSymm := hM.neg
  have hmax : ∀ u ∈ PaperLib.Matrix.unitDotSphere K,
      u ⬝ᵥ ((-M) *ᵥ u) ≤ x ⬝ᵥ ((-M) *ᵥ x) := by
    intro u hu
    simp only [Matrix.neg_mulVec, dotProduct_neg, neg_le_neg_iff]
    exact hmin u hu
  have heq := mulVec_eq_smul_of_isMax_unitDotSphere hnegM hx hmax
  simp only [Matrix.neg_mulVec, dotProduct_neg, neg_smul, neg_inj] at heq
  exact heq

/-- **Algebraic KKT stationarity (maximizer)**: any global maximizer `(x, y)` of `A.eval` on
`unitSphereProd I J` forms an M-eigenpair `(A.eval x y, x, y)`. -/
theorem isMEigenpair_of_isMaxOn_unitSphereProd {A : BiquadraticTensor I J ℝ}
    {x : I → ℝ} {y : J → ℝ} (hx : x ∈ PaperLib.Matrix.unitDotSphere I)
    (hy : y ∈ PaperLib.Matrix.unitDotSphere J)
    (hmax : ∀ u ∈ PaperLib.Matrix.unitDotSphere I, ∀ v ∈ PaperLib.Matrix.unitDotSphere J,
      A.eval u v ≤ A.eval x y) :
    A.IsMEigenpair (A.eval x y) x y := by
  refine ⟨?_, ?_, hx, hy⟩
  · have hmx := mulVec_eq_smul_of_isMax_unitDotSphere (A.matX_isSymm y) hx fun u hu ↦ by
      rw [dotProduct_matX_mulVec, dotProduct_matX_mulVec]
      exact hmax u hu y hy
    rwa [matX_mulVec, dotProduct_gradX] at hmx
  · have hmy := mulVec_eq_smul_of_isMax_unitDotSphere (A.matY_isSymm x) hy fun v hv ↦ by
      rw [dotProduct_matY_mulVec, dotProduct_matY_mulVec]
      exact hmax x hx v hv
    rwa [matY_mulVec, dotProduct_gradY] at hmy

/-- **Algebraic KKT stationarity (minimizer)**: any global minimizer `(x, y)` of `A.eval` on
`unitSphereProd I J` forms an M-eigenpair `(A.eval x y, x, y)`. -/
theorem isMEigenpair_of_isMinOn_unitSphereProd {A : BiquadraticTensor I J ℝ}
    {x : I → ℝ} {y : J → ℝ} (hx : x ∈ PaperLib.Matrix.unitDotSphere I)
    (hy : y ∈ PaperLib.Matrix.unitDotSphere J)
    (hmin : ∀ u ∈ PaperLib.Matrix.unitDotSphere I, ∀ v ∈ PaperLib.Matrix.unitDotSphere J,
      A.eval x y ≤ A.eval u v) :
    A.IsMEigenpair (A.eval x y) x y := by
  refine ⟨?_, ?_, hx, hy⟩
  · have hmx := mulVec_eq_smul_of_isMin_unitDotSphere (A.matX_isSymm y) hx fun u hu ↦ by
      rw [dotProduct_matX_mulVec, dotProduct_matX_mulVec]
      exact hmin u hu y hy
    rwa [matX_mulVec, dotProduct_gradX] at hmx
  · have hmy := mulVec_eq_smul_of_isMin_unitDotSphere (A.matY_isSymm x) hy fun v hv ↦ by
      rw [dotProduct_matY_mulVec, dotProduct_matY_mulVec]
      exact hmin x hx v hv
    rwa [matY_mulVec, dotProduct_gradY] at hmy

end KKTStationarity

/-! ### Variational Existence, Compactness of the M-Spectrum, and Definiteness -/

section QiCui

variable {I J I' J' : Type*} [Fintype I] [Fintype J]

/-- The **maximal M-eigenvalue** `sSup A.mEigenvalueSet` of a real biquadratic tensor `A`. -/
noncomputable def maxMEigenvalue (A : BiquadraticTensor I J ℝ) : ℝ :=
  sSup A.mEigenvalueSet

/-- Definitional formula for `maxMEigenvalue`. -/
theorem maxMEigenvalue_def (A : BiquadraticTensor I J ℝ) :
    A.maxMEigenvalue = sSup A.mEigenvalueSet := by rfl

/-- The **minimal M-eigenvalue** `sInf A.mEigenvalueSet` of a real biquadratic tensor `A`. -/
noncomputable def minMEigenvalue (A : BiquadraticTensor I J ℝ) : ℝ :=
  sInf A.mEigenvalueSet

/-- Definitional formula for `minMEigenvalue`. -/
theorem minMEigenvalue_def (A : BiquadraticTensor I J ℝ) :
    A.minMEigenvalue = sInf A.mEigenvalueSet := by rfl

/-- The **M-spectral radius** `sSup (abs '' A.mEigenvalueSet)` of a real biquadratic tensor `A`. -/
noncomputable def mSpectralRadius (A : BiquadraticTensor I J ℝ) : ℝ :=
  sSup (abs '' A.mEigenvalueSet)

/-- Definitional formula for `mSpectralRadius`. -/
theorem mSpectralRadius_def (A : BiquadraticTensor I J ℝ) :
    A.mSpectralRadius = sSup (abs '' A.mEigenvalueSet) := by rfl

/-- The set of all M-eigenvalues `A.mEigenvalueSet` is compact. -/
theorem isCompact_mEigenvalueSet (A : BiquadraticTensor I J ℝ) : IsCompact A.mEigenvalueSet := by
  let S : Set ((I → ℝ) × (J → ℝ)) :=
    {p ∈ unitSphereProd I J |
      A.gradX p.1 p.2 = A.eval p.1 p.2 • p.1 ∧ A.gradY p.1 p.2 = A.eval p.1 p.2 • p.2}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : (I → ℝ) × (J → ℝ) | A.gradX p.1 p.2 = A.eval p.1 p.2 • p.1} :=
      isClosed_eq A.continuous_gradX (A.continuous_eval.smul continuous_fst)
    have h2 : IsClosed {p : (I → ℝ) × (J → ℝ) | A.gradY p.1 p.2 = A.eval p.1 p.2 • p.2} :=
      isClosed_eq A.continuous_gradY (A.continuous_eval.smul continuous_snd)
    exact isClosed_unitSphereProd.inter (h1.inter h2)
  have hS_compact : IsCompact S :=
    isCompact_unitSphereProd.of_isClosed_subset hS_closed (fun _ hp ↦ hp.1)
  have himg : (fun p : (I → ℝ) × (J → ℝ) ↦ A.eval p.1 p.2) '' S = A.mEigenvalueSet := by
    ext lam
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hgx, hgy⟩, rfl⟩
      exact ⟨x, y, hgx, hgy, hx, hy⟩
    · rintro ⟨x, y, hpair⟩
      have hev := hpair.eval_eq
      refine ⟨(x, y), ⟨⟨hpair.mem_unitDotSphere_left, hpair.mem_unitDotSphere_right⟩, ?_, ?_⟩, hev⟩
      · rw [hev, hpair.gradX_eq]
      · rw [hev, hpair.gradY_eq]
  rw [← himg]
  exact hS_compact.image A.continuous_eval

/-- The M-spectrum `A.mEigenvalueSet` is closed. -/
theorem isClosed_mEigenvalueSet (A : BiquadraticTensor I J ℝ) : IsClosed A.mEigenvalueSet :=
  A.isCompact_mEigenvalueSet.isClosed

/-- The M-spectrum `A.mEigenvalueSet` is bounded above. -/
theorem bddAbove_mEigenvalueSet (A : BiquadraticTensor I J ℝ) : BddAbove A.mEigenvalueSet :=
  A.isCompact_mEigenvalueSet.bddAbove

/-- The M-spectrum `A.mEigenvalueSet` is bounded below. -/
theorem bddBelow_mEigenvalueSet (A : BiquadraticTensor I J ℝ) : BddBelow A.mEigenvalueSet :=
  A.isCompact_mEigenvalueSet.bddBelow

/-- The image `abs '' A.mEigenvalueSet` is compact. -/
theorem isCompact_image_abs_mEigenvalueSet (A : BiquadraticTensor I J ℝ) :
    IsCompact (abs '' A.mEigenvalueSet) :=
  A.isCompact_mEigenvalueSet.image continuous_abs

/-- The image `abs '' A.mEigenvalueSet` is bounded above. -/
theorem bddAbove_image_abs_mEigenvalueSet (A : BiquadraticTensor I J ℝ) :
    BddAbove (abs '' A.mEigenvalueSet) :=
  A.isCompact_image_abs_mEigenvalueSet.bddAbove

/-- Every M-eigenvalue satisfies `|lam| ≤ A.mSpectralRadius`. -/
theorem IsMEigenvalue.abs_le_mSpectralRadius {A : BiquadraticTensor I J ℝ} {lam : ℝ}
    (h : A.IsMEigenvalue lam) : |lam| ≤ A.mSpectralRadius :=
  le_csSup A.bddAbove_image_abs_mEigenvalueSet ⟨lam, h, rfl⟩

/-- Every M-eigenvalue satisfies `lam ≤ A.mSpectralRadius`. -/
theorem IsMEigenvalue.le_mSpectralRadius {A : BiquadraticTensor I J ℝ} {lam : ℝ}
    (h : A.IsMEigenvalue lam) : lam ≤ A.mSpectralRadius :=
  (le_abs_self lam).trans h.abs_le_mSpectralRadius

/-- The M-spectral radius is always nonnegative (including when `I` or `J` is empty). -/
theorem mSpectralRadius_nonneg (A : BiquadraticTensor I J ℝ) : 0 ≤ A.mSpectralRadius := by
  by_cases hne : A.mEigenvalueSet.Nonempty
  · obtain ⟨lam, hlam⟩ := hne
    exact (abs_nonneg lam).trans hlam.abs_le_mSpectralRadius
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [mSpectralRadius_def, hne]

/-- Reindexing preserves `mEigenvalueSet`. -/
theorem mEigenvalueSet_reindex [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J ℝ)
    (eI : I ≃ I') (eJ : J ≃ J') : (A.reindex eI eJ).mEigenvalueSet = A.mEigenvalueSet := by
  ext lam
  exact isMEigenvalue_reindex_iff A eI eJ lam

/-- Reindexing preserves `maxMEigenvalue`. -/
theorem maxMEigenvalue_reindex [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J ℝ)
    (eI : I ≃ I') (eJ : J ≃ J') : (A.reindex eI eJ).maxMEigenvalue = A.maxMEigenvalue :=
  congrArg sSup (mEigenvalueSet_reindex A eI eJ)

/-- Reindexing preserves `minMEigenvalue`. -/
theorem minMEigenvalue_reindex [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J ℝ)
    (eI : I ≃ I') (eJ : J ≃ J') : (A.reindex eI eJ).minMEigenvalue = A.minMEigenvalue :=
  congrArg sInf (mEigenvalueSet_reindex A eI eJ)

/-- Reindexing preserves `mSpectralRadius`. -/
theorem mSpectralRadius_reindex [Fintype I'] [Fintype J'] (A : BiquadraticTensor I J ℝ)
    (eI : I ≃ I') (eJ : J ≃ J') : (A.reindex eI eJ).mSpectralRadius = A.mSpectralRadius := by
  rw [mSpectralRadius_def, mSpectralRadius_def, mEigenvalueSet_reindex]

section NonemptyIndex

variable [Nonempty I] [Nonempty J]

/-- **Existence of a maximal M-eigenpair**: on nonempty finite index types, there exists an
M-eigenpair `(lam, x, y)` attaining the global maximum of `A.eval` on `unitSphereProd I J`. -/
theorem exists_isMEigenpair_isGreatest_eval (A : BiquadraticTensor I J ℝ) :
    ∃ (lam : ℝ) (x : I → ℝ) (y : J → ℝ), A.IsMEigenpair lam x y ∧
      IsGreatest ((fun p : (I → ℝ) × (J → ℝ) ↦ A.eval p.1 p.2) '' unitSphereProd I J) lam := by
  set img := (fun p : (I → ℝ) × (J → ℝ) ↦ A.eval p.1 p.2) '' unitSphereProd I J
  have hcomp : IsCompact img := isCompact_unitSphereProd.image A.continuous_eval
  have hne : img.Nonempty := (nonempty_unitSphereProd (I := I) (J := J)).image _
  have hmem : sSup img ∈ img := hcomp.sSup_mem hne
  obtain ⟨⟨x, y⟩, hxy, hval⟩ := hmem
  dsimp only at hval
  have hmax : ∀ u ∈ PaperLib.Matrix.unitDotSphere I, ∀ v ∈ PaperLib.Matrix.unitDotSphere J,
      A.eval u v ≤ A.eval x y := by
    intro u hu v hv
    rw [hval]
    exact le_csSup hcomp.bddAbove ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  refine ⟨A.eval x y, x, y, isMEigenpair_of_isMaxOn_unitSphereProd hxy.1 hxy.2 hmax,
    ⟨(x, y), hxy, rfl⟩, ?_⟩
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  exact hmax u hu v hv

/-- **Existence of a minimal M-eigenpair**: on nonempty finite index types, there exists an
M-eigenpair `(lam, x, y)` attaining the global minimum of `A.eval` on `unitSphereProd I J`. -/
theorem exists_isMEigenpair_isLeast_eval (A : BiquadraticTensor I J ℝ) :
    ∃ (lam : ℝ) (x : I → ℝ) (y : J → ℝ), A.IsMEigenpair lam x y ∧
      IsLeast ((fun p : (I → ℝ) × (J → ℝ) ↦ A.eval p.1 p.2) '' unitSphereProd I J) lam := by
  set img := (fun p : (I → ℝ) × (J → ℝ) ↦ A.eval p.1 p.2) '' unitSphereProd I J
  have hcomp : IsCompact img := isCompact_unitSphereProd.image A.continuous_eval
  have hne : img.Nonempty := (nonempty_unitSphereProd (I := I) (J := J)).image _
  have hmem : sInf img ∈ img := hcomp.sInf_mem hne
  obtain ⟨⟨x, y⟩, hxy, hval⟩ := hmem
  dsimp only at hval
  have hmin : ∀ u ∈ PaperLib.Matrix.unitDotSphere I, ∀ v ∈ PaperLib.Matrix.unitDotSphere J,
      A.eval x y ≤ A.eval u v := by
    intro u hu v hv
    rw [hval]
    exact csInf_le hcomp.bddBelow ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  refine ⟨A.eval x y, x, y, isMEigenpair_of_isMinOn_unitSphereProd hxy.1 hxy.2 hmin,
    ⟨(x, y), hxy, rfl⟩, ?_⟩
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  exact hmin u hu v hv

/-- On nonempty finite index types, the M-spectrum `A.mEigenvalueSet` is nonempty. -/
theorem mEigenvalueSet_nonempty (A : BiquadraticTensor I J ℝ) : A.mEigenvalueSet.Nonempty :=
  let ⟨lam, _, _, hpair, _⟩ := A.exists_isMEigenpair_isGreatest_eval
  ⟨lam, hpair.isMEigenvalue⟩

/-- On nonempty finite index types, `abs '' A.mEigenvalueSet` is nonempty. -/
theorem image_abs_mEigenvalueSet_nonempty (A : BiquadraticTensor I J ℝ) :
    (abs '' A.mEigenvalueSet).Nonempty :=
  A.mEigenvalueSet_nonempty.image abs

/-- `A.maxMEigenvalue` is the greatest element of `A.mEigenvalueSet`. -/
theorem isGreatest_mEigenvalueSet (A : BiquadraticTensor I J ℝ) :
    IsGreatest A.mEigenvalueSet A.maxMEigenvalue :=
  ⟨A.isCompact_mEigenvalueSet.sSup_mem A.mEigenvalueSet_nonempty,
    fun _ ↦ le_csSup A.bddAbove_mEigenvalueSet⟩

/-- `A.minMEigenvalue` is the least element of `A.mEigenvalueSet`. -/
theorem isLeast_mEigenvalueSet (A : BiquadraticTensor I J ℝ) :
    IsLeast A.mEigenvalueSet A.minMEigenvalue :=
  ⟨A.isCompact_mEigenvalueSet.sInf_mem A.mEigenvalueSet_nonempty,
    fun _ ↦ csInf_le A.bddBelow_mEigenvalueSet⟩

/-- `A.maxMEigenvalue` is an M-eigenvalue of `A`. -/
theorem isMEigenvalue_maxMEigenvalue (A : BiquadraticTensor I J ℝ) :
    A.IsMEigenvalue A.maxMEigenvalue :=
  A.isGreatest_mEigenvalueSet.1

/-- `A.minMEigenvalue` is an M-eigenvalue of `A`. -/
theorem isMEigenvalue_minMEigenvalue (A : BiquadraticTensor I J ℝ) :
    A.IsMEigenvalue A.minMEigenvalue :=
  A.isLeast_mEigenvalueSet.1

/-- Variational characterization of `maxMEigenvalue` as the supremum of `A.eval` over
`unitSphereProd I J`. -/
theorem maxMEigenvalue_eq_sSup_image_unitSphereProd (A : BiquadraticTensor I J ℝ) :
    A.maxMEigenvalue =
      sSup ((fun p : (I → ℝ) × (J → ℝ) ↦ A.eval p.1 p.2) '' unitSphereProd I J) := by
  obtain ⟨lam, x, y, hpair, hgr⟩ := A.exists_isMEigenpair_isGreatest_eval
  have hgr_spec : IsGreatest A.mEigenvalueSet lam := by
    refine ⟨hpair.isMEigenvalue, ?_⟩
    rintro mu ⟨u, v, hmu⟩
    rw [← hmu.eval_eq]
    exact hgr.2 ⟨(u, v), ⟨hmu.mem_unitDotSphere_left, hmu.mem_unitDotSphere_right⟩, rfl⟩
  rw [A.isGreatest_mEigenvalueSet.unique hgr_spec, hgr.csSup_eq]

/-- Variational characterization of `minMEigenvalue` as the infimum of `A.eval` over
`unitSphereProd I J`. -/
theorem minMEigenvalue_eq_sInf_image_unitSphereProd (A : BiquadraticTensor I J ℝ) :
    A.minMEigenvalue =
      sInf ((fun p : (I → ℝ) × (J → ℝ) ↦ A.eval p.1 p.2) '' unitSphereProd I J) := by
  obtain ⟨lam, x, y, hpair, hle⟩ := A.exists_isMEigenpair_isLeast_eval
  have hle_spec : IsLeast A.mEigenvalueSet lam := by
    refine ⟨hpair.isMEigenvalue, ?_⟩
    rintro mu ⟨u, v, hmu⟩
    rw [← hmu.eval_eq]
    exact hle.2 ⟨(u, v), ⟨hmu.mem_unitDotSphere_left, hmu.mem_unitDotSphere_right⟩, rfl⟩
  rw [A.isLeast_mEigenvalueSet.unique hle_spec, hle.csInf_eq]

/-- Upper variational bound: `A.eval x y ≤ A.maxMEigenvalue` on `unitSphereProd I J`. -/
theorem eval_le_maxMEigenvalue {A : BiquadraticTensor I J ℝ} {x : I → ℝ} {y : J → ℝ}
    (hx : x ∈ PaperLib.Matrix.unitDotSphere I) (hy : y ∈ PaperLib.Matrix.unitDotSphere J) :
    A.eval x y ≤ A.maxMEigenvalue := by
  rw [A.maxMEigenvalue_eq_sSup_image_unitSphereProd]
  exact le_csSup (isCompact_unitSphereProd.image A.continuous_eval).bddAbove ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Lower variational bound: `A.minMEigenvalue ≤ A.eval x y` on `unitSphereProd I J`. -/
theorem minMEigenvalue_le_eval {A : BiquadraticTensor I J ℝ} {x : I → ℝ} {y : J → ℝ}
    (hx : x ∈ PaperLib.Matrix.unitDotSphere I) (hy : y ∈ PaperLib.Matrix.unitDotSphere J) :
    A.minMEigenvalue ≤ A.eval x y := by
  rw [A.minMEigenvalue_eq_sInf_image_unitSphereProd]
  exact csInf_le (isCompact_unitSphereProd.image A.continuous_eval).bddBelow ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- `A.maxMEigenvalue ≤ A.mSpectralRadius` on nonempty finite index types. -/
theorem maxMEigenvalue_le_mSpectralRadius (A : BiquadraticTensor I J ℝ) :
    A.maxMEigenvalue ≤ A.mSpectralRadius :=
  A.isMEigenvalue_maxMEigenvalue.le_mSpectralRadius

/-- **Spectral characterization of positive semidefiniteness**: `A` is positive semidefinite iff
every M-eigenvalue of `A` is nonnegative. -/
theorem isPosSemidef_iff_forall_isMEigenvalue_nonneg (A : BiquadraticTensor I J ℝ) :
    A.IsPosSemidef ↔ ∀ lam, A.IsMEigenvalue lam → 0 ≤ lam := by
  rw [isPosSemidef_iff]
  constructor
  · rintro hpsd lam ⟨x, y, hpair⟩
    rw [← hpair.eval_eq]
    exact hpsd x y
  · intro hall x y
    by_cases hx : x = 0
    · subst hx; rw [eval_zero_left]
    by_cases hy : y = 0
    · subst hy; rw [eval_zero_right]
    have hunit : 0 ≤ A.eval ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x) ((Real.sqrt (y ⬝ᵥ y))⁻¹ • y) :=
      (hall A.minMEigenvalue A.isMEigenvalue_minMEigenvalue).trans
        (minMEigenvalue_le_eval (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hx)
          (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hy))
    rw [eval_smul_left, eval_smul_right] at hunit
    have hrx : 0 < Real.sqrt (x ⬝ᵥ x) := by
      refine Real.sqrt_pos.mpr ?_
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
    have hry : 0 < Real.sqrt (y ⬝ᵥ y) := by
      refine Real.sqrt_pos.mpr ?_
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y)).mpr hy
    have hpos : 0 < ((Real.sqrt (x ⬝ᵥ x))⁻¹) ^ 2 * ((Real.sqrt (y ⬝ᵥ y))⁻¹) ^ 2 := by positivity
    have hmul : 0 ≤ (((Real.sqrt (x ⬝ᵥ x))⁻¹) ^ 2 * ((Real.sqrt (y ⬝ᵥ y))⁻¹) ^ 2) * A.eval x y :=
      by simpa [mul_assoc] using hunit
    exact nonneg_of_mul_nonneg_right hmul hpos

/-- `A` is positive semidefinite iff its minimal M-eigenvalue is nonnegative. -/
theorem isPosSemidef_iff_minMEigenvalue_nonneg (A : BiquadraticTensor I J ℝ) :
    A.IsPosSemidef ↔ 0 ≤ A.minMEigenvalue := by
  rw [A.isPosSemidef_iff_forall_isMEigenvalue_nonneg]
  exact ⟨fun h ↦ h A.minMEigenvalue A.isMEigenvalue_minMEigenvalue,
    fun h lam hlam ↦ h.trans (A.isLeast_mEigenvalueSet.2 hlam)⟩

/-- **Spectral characterization of positive definiteness**: `A` is positive definite iff every
M-eigenvalue of `A` is strictly positive. -/
theorem isPosDef_iff_forall_isMEigenvalue_pos (A : BiquadraticTensor I J ℝ) :
    A.IsPosDef ↔ ∀ lam, A.IsMEigenvalue lam → 0 < lam := by
  rw [isPosDef_iff]
  constructor
  · rintro hpd lam ⟨x, y, hpair⟩
    rw [← hpair.eval_eq]
    exact hpd x hpair.mem_unitDotSphere_left y hpair.mem_unitDotSphere_right
  · intro hall x hx y hy
    exact (hall A.minMEigenvalue A.isMEigenvalue_minMEigenvalue).trans_le
      (minMEigenvalue_le_eval hx hy)

/-- `A` is positive definite iff its minimal M-eigenvalue is strictly positive. -/
theorem isPosDef_iff_minMEigenvalue_pos (A : BiquadraticTensor I J ℝ) :
    A.IsPosDef ↔ 0 < A.minMEigenvalue := by
  rw [A.isPosDef_iff_forall_isMEigenvalue_pos]
  exact ⟨fun h ↦ h A.minMEigenvalue A.isMEigenvalue_minMEigenvalue,
    fun h lam hlam ↦ h.trans_le (A.isLeast_mEigenvalueSet.2 hlam)⟩

end NonemptyIndex

end QiCui

/-! ### Concrete Witnesses on `Fin 2` -/

section Witnesses

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Every pair of unit vectors `(x, y)` gives an M-eigenpair `(1, x, y)` of `idTensor`. -/
theorem idTensor_isMEigenpair {x : I → ℝ} {y : J → ℝ} (hx : x ∈ PaperLib.Matrix.unitDotSphere I)
    (hy : y ∈ PaperLib.Matrix.unitDotSphere J) :
    (idTensor : BiquadraticTensor I J ℝ).IsMEigenpair 1 x y := by
  refine ⟨?_, ?_, hx, hy⟩
  · rw [idTensor_gradX, PaperLib.Matrix.mem_unitDotSphere_iff.mp hy]
  · rw [idTensor_gradY, PaperLib.Matrix.mem_unitDotSphere_iff.mp hx]

/-- The maximal M-eigenvalue of `idTensor` on nonempty finite index types equals `1`. -/
theorem idTensor_maxMEigenvalue [Nonempty I] [Nonempty J] :
    (idTensor : BiquadraticTensor I J ℝ).maxMEigenvalue = 1 := by
  obtain ⟨x, hx⟩ := PaperLib.Matrix.nonempty_unitDotSphere (I := I)
  obtain ⟨y, hy⟩ := PaperLib.Matrix.nonempty_unitDotSphere (I := J)
  have h1 : (idTensor : BiquadraticTensor I J ℝ).IsMEigenvalue 1 :=
    (idTensor_isMEigenpair hx hy).isMEigenvalue
  have hgr : IsGreatest (idTensor : BiquadraticTensor I J ℝ).mEigenvalueSet 1 := by
    refine ⟨h1, ?_⟩
    rintro lam ⟨u, v, hpair⟩
    have hev := hpair.eval_eq
    rw [idTensor_eval, hpair.dotProduct_left, hpair.dotProduct_right, one_mul] at hev
    exact hev.symm.le
  exact (idTensor : BiquadraticTensor I J ℝ).isGreatest_mEigenvalueSet.unique hgr

/-- Concrete `Fin 2` witness: `idTensor` has M-eigenvalue `1` and `maxMEigenvalue = 1`. -/
theorem exists_idTensor_mEigenvalue_fin_two :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ,
      A.IsMEigenvalue 1 ∧ A.maxMEigenvalue = 1 ∧ A.IsPosDef := by
  refine ⟨idTensor, ?_, idTensor_maxMEigenvalue, ?_⟩
  · exact (idTensor_isMEigenpair (PaperLib.Matrix.single_one_mem_unitDotSphere (0 : Fin 2))
      (PaperLib.Matrix.single_one_mem_unitDotSphere (0 : Fin 2))).isMEigenvalue
  · rw [isPosDef_iff]
    intro x hx y hy
    rw [idTensor_eval, PaperLib.Matrix.mem_unitDotSphere_iff.mp hx,
      PaperLib.Matrix.mem_unitDotSphere_iff.mp hy, one_mul]
    exact zero_lt_one

/-- Concrete `Fin 2` witness: `-idTensor` has M-eigenvalue `-1` and is not positive
semidefinite. -/
theorem exists_neg_idTensor_not_isPosSemidef_fin_two :
    ∃ A : BiquadraticTensor (Fin 2) (Fin 2) ℝ,
      A.IsMEigenvalue (-1) ∧ ¬ A.IsPosSemidef := by
  let e : Fin 2 → ℝ := Pi.single 0 1
  have he : e ∈ PaperLib.Matrix.unitDotSphere (Fin 2) :=
    PaperLib.Matrix.single_one_mem_unitDotSphere 0
  have hpair : (-idTensor : BiquadraticTensor (Fin 2) (Fin 2) ℝ).IsMEigenpair (-1) e e := by
    refine ⟨?_, ?_, he, he⟩
    · funext i
      have h0 := congrFun
        (gradX_add (-idTensor : BiquadraticTensor (Fin 2) (Fin 2) ℝ) idTensor e e) i
      rw [neg_add_cancel] at h0
      have hzero : (0 : BiquadraticTensor (Fin 2) (Fin 2) ℝ).gradX e e i = 0 := by
        simp [gradX_apply]
      rw [hzero, Pi.add_apply, idTensor_gradX,
        PaperLib.Matrix.mem_unitDotSphere_iff.mp he, one_smul] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    · funext j
      have h0 := congrFun
        (gradY_add (-idTensor : BiquadraticTensor (Fin 2) (Fin 2) ℝ) idTensor e e) j
      rw [neg_add_cancel] at h0
      have hzero : (0 : BiquadraticTensor (Fin 2) (Fin 2) ℝ).gradY e e j = 0 := by
        simp [gradY_apply]
      rw [hzero, Pi.add_apply, idTensor_gradY,
        PaperLib.Matrix.mem_unitDotSphere_iff.mp he, one_smul] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
  refine ⟨-idTensor, hpair.isMEigenvalue, ?_⟩
  rw [isPosSemidef_iff_forall_isMEigenvalue_nonneg]
  intro h
  linarith [h (-1) hpair.isMEigenvalue]

end Witnesses

end BiquadraticTensor

end PaperLib
