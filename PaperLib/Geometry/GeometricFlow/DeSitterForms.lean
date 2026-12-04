module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperLib.Geometry.SpaceForm.Quermassintegral.BallCurvatures
import PaperLib.Geometry.SpaceForm.Quermassintegral.BeltramiBoostVol

/-!
# Multilinear Determinant Algebra and Spherical Skew-Divergence for De Sitter Variations

Establishes the multilinear linear-algebraic and spherical integration-by-parts infrastructure
(under standard Lean axioms) underlying the Solanes–Teufel first variation formula for curvature
integrals of spacelike graphs in de Sitter space $\mathbb{S}_+^{n,1} \subset \mathbb{R}^{n+1, 1}$.

## Main declarations

* `PaperLib.SpaceForm.ambientDet`, `PaperLib.SpaceForm.det2`,
  `PaperLib.SpaceForm.sphereFormContract`, `PaperLib.SpaceForm.sphereFormContract_zero`,
  `PaperLib.SpaceForm.exists_posOriented_orthFrame`,
  `PaperLib.SpaceForm.sphereFormContract_eq_det2_of_orthonormal`,
  `PaperLib.SpaceForm.det2_eq_neg_lorentzForm_left`, `PaperLib.SpaceForm.det2_eq_lorentzForm_right`.
* `PaperLib.SpaceForm.det_id_add_smul_eq_sum_normElemSymm`,
  `PaperLib.SpaceForm.det2_comp_id_add_smul`, `PaperLib.SpaceForm.sum_det2_update_comp_W`,
  `PaperLib.SpaceForm.smul_sum_det2_update_comp_id`,
  `PaperLib.SpaceForm.hasDerivWithinAt_of_poly_sum`.
* `PaperLib.SpaceForm.integral_toSphere_skew_div_eq_zero`,
  `PaperLib.SpaceForm.integral_toSphere_det2_fderiv_eq`.

## References

* L. A. Santaló, *Integral Geometry and Geometric Probability*, Cambridge Univ. Press, 2004.
* B. Andrews, B. Chow, C. Guenther, M. Langford, *Extrinsic Geometric Flows*, AMS, 2020.
* G. Solanes and E. Teufel, *Integral geometry in constant curvature Lorentz spaces*,
  Manuscripta Math. 118 (2005), 411–423.
* R. C. Reilly, *Variational properties of functions of the mean curvatures for hypersurfaces in
  space forms*, J. Differential Geom. 8 (1973), 465–477.
-/

public section
open PaperLib.Geometry.GeometricFlow
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped Matrix RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Ambient Determinants, Sphere Contractions, and Lorentzian Projections -/

/-- The standard alternating $(n + 2)$-form on ambient Minkowski space
$\mathbb{R}^{n+1, 1} = \mathbb{R} \times \mathbb{R}^{n+1}$. -/
@[expose] def ambientDet (n : ℕ) :
    AlternatingMap ℝ (SpaceForm.DeSitterAmbient n) ℝ (Fin (n + 2)) :=
  Matrix.detRowAlternating.compLinearMap
    { toFun := fun v ↦ Fin.cons v.1 (fun i ↦ v.2 i)
      map_add' := fun u v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }

/-- Contraction of the ambient determinant `ambientDet n` with two fixed vectors
$v_0, v_1 \in \mathbb{R}^{n+1, 1}$ and an $n$-tuple $w \colon \mathrm{Fin}\, n \to
\mathbb{R}^{n+1, 1}$. -/
@[expose] def det2 {n : ℕ} (v₀ v₁ : SpaceForm.DeSitterAmbient n)
    (w : Fin n → SpaceForm.DeSitterAmbient n) : ℝ :=
  ambientDet n (Fin.cons v₀ (Fin.cons v₁ w))

/-- Spherical alternating contraction
$\sum_{j=0}^n (-1)^j x_j\,\det_2(v_0, v_1, T \circ j.\mathrm{succAbove})$. -/
@[expose] def sphereFormContract {n : ℕ} (x : SpaceForm.EuclideanAmbient n)
    (v₀ v₁ : SpaceForm.DeSitterAmbient n) (T : Fin (n + 1) → SpaceForm.DeSitterAmbient n) : ℝ :=
  ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * x j * det2 v₀ v₁ (T ∘ j.succAbove)

/-- The spherical contraction `sphereFormContract` vanishes at `x = 0`. -/
@[simp] theorem sphereFormContract_zero {n : ℕ} (v₀ v₁ : SpaceForm.DeSitterAmbient n)
    (T : Fin (n + 1) → SpaceForm.DeSitterAmbient n) :
    sphereFormContract (0 : SpaceForm.EuclideanAmbient n) v₀ v₁ T = 0 := by
  simp [sphereFormContract]

/-- Definitional unfolding of `det2` in terms of `ambientDet`. -/
theorem det2_def {n : ℕ} (v₀ v₁ : SpaceForm.DeSitterAmbient n)
    (w : Fin n → SpaceForm.DeSitterAmbient n) :
    det2 v₀ v₁ w = ambientDet n (Fin.cons v₀ (Fin.cons v₁ w)) := rfl

/-- Definitional expansion of `sphereFormContract`. -/
theorem sphereFormContract_def {n : ℕ} (x : SpaceForm.EuclideanAmbient n)
    (v₀ v₁ : SpaceForm.DeSitterAmbient n) (T : Fin (n + 1) → SpaceForm.DeSitterAmbient n) :
    sphereFormContract x v₀ v₁ T =
      ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * x j * det2 v₀ v₁ (T ∘ j.succAbove) := rfl

private def ambientCoordLin (n : ℕ) :
    SpaceForm.DeSitterAmbient n →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun v := Fin.cons v.1 (fun i ↦ v.2 i)
  map_add' u v := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c v := by ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma abs_ambientCoordLin_le {n : ℕ} (v : SpaceForm.DeSitterAmbient n)
    (i : Fin (n + 2)) : |ambientCoordLin n v i| ≤ ‖v‖ := by
  refine Fin.cases ?_ ?_ i
  · calc |ambientCoordLin n v 0| = ‖v.1‖ := (Real.norm_eq_abs v.1).symm
      _ ≤ ‖v‖ := le_max_left ‖v.1‖ ‖v.2‖
  · intro j
    calc |ambientCoordLin n v j.succ| = ‖v.2 j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v.2‖ := PiLp.norm_apply_le v.2 j
      _ ≤ ‖v‖ := le_max_right ‖v.1‖ ‖v.2‖

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hga
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (le_trans hfa hga)

private def ambientDetCMM (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) ↦ SpaceForm.DeSitterAmbient n) ℝ :=
  (ambientDet n).toMultilinearMap.mkContinuous (Nat.factorial (n + 2)) fun m ↦ by
    have hval : (ambientDet n).toMultilinearMap m =
        ∑ σ : Equiv.Perm (Fin (n + 2)),
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (n + 2), ambientCoordLin n (m (σ i)) i := by
      change Matrix.det (Matrix.of fun r c : Fin (n + 2) ↦ ambientCoordLin n (m r) c) = _
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
    rw [hval, Real.norm_eq_abs]
    calc |∑ σ : Equiv.Perm (Fin (n + 2)),
            (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (n + 2), ambientCoordLin n (m (σ i)) i|
        ≤ ∑ σ : Equiv.Perm (Fin (n + 2)),
            |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (n + 2), ambientCoordLin n (m (σ i)) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin (n + 2)), ∏ i : Fin (n + 2), ‖m i‖ := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [abs_mul, hsign, one_mul, Finset.abs_prod]
          calc ∏ i : Fin (n + 2), |ambientCoordLin n (m (σ i)) i|
              ≤ ∏ i : Fin (n + 2), ‖m (σ i)‖ :=
                prod_le_prod_nonneg _ (fun _ _ ↦ abs_nonneg _)
                  (fun i _ ↦ abs_ambientCoordLin_le (m (σ i)) i)
            _ = ∏ i : Fin (n + 2), ‖m i‖ := Equiv.prod_comp σ (fun i ↦ ‖m i‖)
      _ = (Nat.factorial (n + 2) : ℝ) * ∏ i : Fin (n + 2), ‖m i‖ := by
          simp [Finset.sum_const, Fintype.card_perm]

private lemma ambientDetCMM_apply {n : ℕ} (m : Fin (n + 2) → SpaceForm.DeSitterAmbient n) :
    ambientDetCMM n m = ambientDet n m := rfl

private lemma hasFDerivAt_ambientDet {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Fin (n + 2) → E → SpaceForm.DeSitterAmbient n}
    {u' : Fin (n + 2) → E →L[ℝ] SpaceForm.DeSitterAmbient n} {x : E}
    (hu : ∀ i, HasFDerivAt (u i) (u' i) x) :
    HasFDerivAt (fun y ↦ ambientDet n (fun i ↦ u i y))
      ((ambientDetCMM n).linearDeriv (fun i ↦ u i x) |>.comp (ContinuousLinearMap.pi u')) x :=
  ((ambientDetCMM n).hasFDerivAt (fun i ↦ u i x)).comp x (hasFDerivAt_pi.mpr hu)

private lemma fderiv_ambientDet_apply {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Fin (n + 2) → E → SpaceForm.DeSitterAmbient n} {x : E}
    (hu : ∀ i, DifferentiableAt ℝ (u i) x) (v : E) :
    fderiv ℝ (fun y ↦ ambientDet n (fun i ↦ u i y)) x v =
      ∑ m : Fin (n + 2),
        ambientDet n (Function.update (fun i ↦ u i x) m (fderiv ℝ (u m) x v)) := by
  rw [(hasFDerivAt_ambientDet (fun i ↦ (hu i).hasFDerivAt)).fderiv]
  simp [ContinuousMultilinearMap.linearDeriv_apply, ambientDetCMM_apply]

private lemma contDiffOn_ambientDet {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {k : WithTop ℕ∞}
    {u : Fin (n + 2) → E → SpaceForm.DeSitterAmbient n}
    (hu : ∀ i, ContDiffOn ℝ k (u i) s) :
    ContDiffOn ℝ k (fun y ↦ ambientDet n (fun i ↦ u i y)) s :=
  ((ambientDetCMM n).contDiff (n := k)).comp_contDiffOn (contDiffOn_pi.mpr hu)

private def insertPerm {k : ℕ} : Fin (k + 1) → Equiv.Perm (Fin (k + 1)) :=
  Fin.induction 1 (fun j p ↦ Equiv.swap j.castSucc j.succ * p)

private lemma insertPerm_zero_arg {k : ℕ} : insertPerm (0 : Fin (k + 1)) = 1 :=
  Fin.induction_zero _ _

private lemma insertPerm_succ_arg {k : ℕ} (j : Fin k) :
    insertPerm j.succ = Equiv.swap j.castSucc j.succ * insertPerm j.castSucc :=
  Fin.induction_succ _ _ j

private lemma insertPerm_zero {k : ℕ} (r : Fin (k + 1)) : insertPerm r 0 = r := by
  refine Fin.induction (by simp [insertPerm_zero_arg]) (fun j ih ↦ ?_) r
  rw [insertPerm_succ_arg, Equiv.Perm.coe_mul, Function.comp_apply, ih, Equiv.swap_apply_left]

private lemma insertPerm_succ {k : ℕ} (r : Fin (k + 1)) (q : Fin k) :
    insertPerm r q.succ = r.succAbove q := by
  refine Fin.induction (by simp [insertPerm_zero_arg]) (fun j ih ↦ ?_) r
  rw [insertPerm_succ_arg, Equiv.Perm.coe_mul, Function.comp_apply, ih]
  rcases lt_trichotomy q j with hlt | rfl | hgt
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt),
      Fin.succAbove_of_castSucc_lt _ _
        (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) Fin.castSucc_lt_succ),
      Equiv.swap_apply_of_ne_of_ne (ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hlt))
        (ne_of_lt (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) Fin.castSucc_lt_succ))]
  · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, Equiv.swap_apply_right]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hgt)),
      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt),
      Equiv.swap_apply_of_ne_of_ne
        (ne_of_gt (lt_trans Fin.castSucc_lt_succ (Fin.succ_lt_succ_iff.mpr hgt)))
        (ne_of_gt (Fin.succ_lt_succ_iff.mpr hgt))]

private lemma sign_insertPerm {k : ℕ} (r : Fin (k + 1)) :
    (Equiv.Perm.sign (insertPerm r) : ℝ) = (-1 : ℝ) ^ (r : ℕ) := by
  refine Fin.induction (by simp [insertPerm_zero_arg]) (fun j ih ↦ ?_) r
  rw [insertPerm_succ_arg, map_mul,
    Equiv.Perm.sign_swap (ne_of_lt (Fin.castSucc_lt_succ (i := j))),
    Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
    ih, Fin.val_castSucc, Fin.val_succ, pow_succ]
  ring

private lemma alternatingMap_update_eq_cons {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (A : AlternatingMap ℝ M ℝ (Fin (k + 1))) (f : Fin (k + 1) → M) (r : Fin (k + 1)) (x : M) :
    A (Function.update f r x) = ((-1 : ℝ) ^ (r : ℕ)) * A (Fin.cons x (f ∘ r.succAbove)) := by
  have hcomp : Function.update f r x ∘ insertPerm r = Fin.cons x (f ∘ r.succAbove) := by
    funext i
    refine Fin.cases (by simp [insertPerm_zero])
      (fun q ↦ by simp [insertPerm_succ, Fin.succAbove_ne]) i
  have hperm := A.map_perm (Function.update f r x) (insertPerm r)
  rw [hcomp, Units.smul_def, zsmul_eq_mul, sign_insertPerm] at hperm
  have hsq : ((-1 : ℝ) ^ (r : ℕ)) * ((-1 : ℝ) ^ (r : ℕ)) = 1 := by rw [← mul_pow]; norm_num
  calc A (Function.update f r x)
      = ((-1 : ℝ) ^ (r : ℕ)) * (((-1 : ℝ) ^ (r : ℕ)) * A (Function.update f r x)) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = ((-1 : ℝ) ^ (r : ℕ)) * A (Fin.cons x (f ∘ r.succAbove)) := by rw [← hperm]

private lemma vecCons_eq_finCons {α : Type*} {k : ℕ} (x : α) (u : Fin k → α) :
    Matrix.vecCons x u = Fin.cons x u := by
  funext i
  exact Fin.cases (by simp [Matrix.cons_val_zero]) (fun j ↦ by simp [Matrix.cons_val_succ]) i

private lemma update_cons_succ {α : Type*} {k : ℕ} (x : α) (p : Fin k → α)
    (i : Fin k) (z : α) :
    Function.update (Fin.cons (α := fun _ ↦ α) x p) i.succ z =
      Fin.cons (α := fun _ ↦ α) x (Function.update p i z) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · intro q
    by_cases hqi : q = i
    · subst hqi; simp
    · simp [Function.update_of_ne hqi, Function.update_of_ne (fun h ↦ hqi (Fin.succ_injective _ h))]

private lemma sphere_coe_ne_zero {n : ℕ}
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) :
    (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := by
  intro h
  have hnorm : ‖(θ : SpaceForm.EuclideanAmbient n)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  rw [h, norm_zero] at hnorm; norm_num at hnorm

/-- Every unit vector $\theta \in \mathbb{S}^n$ ($n \ge 1$) extends to a positively oriented
orthonormal basis $(\theta, f_1, \dots, f_n)$ of $\mathbb{R}^{n+1}$. -/
theorem exists_posOriented_orthFrame {n : ℕ} (hn : 1 ≤ n)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) :
    ∃ f : Fin n → SpaceForm.EuclideanAmbient n,
      (∀ i, ⟪f i, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0) ∧
      (∀ i j, ⟪f i, f j⟫ = if i = j then 1 else 0) ∧
      Matrix.det (Matrix.of fun r c : Fin (n + 1) ↦
        (Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n)
          (θ : SpaceForm.EuclideanAmbient n) f c) r) = 1 := by
  set θv : SpaceForm.EuclideanAmbient n := (θ : SpaceForm.EuclideanAmbient n)
  have hθ_norm : ‖θv‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hθ_ne : θv ≠ 0 := sphere_coe_ne_zero θ
  have hθ_inner : ⟪θv, θv⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ_norm, one_pow]
  set W : Submodule ℝ (SpaceForm.EuclideanAmbient n) := (Submodule.span ℝ {θv})ᗮ
  have hdim_W : Module.finrank ℝ W = n := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {θv})
    change Module.finrank ℝ (Submodule.span ℝ {θv}) + Module.finrank ℝ W = _ at hsum
    rw [finrank_span_singleton hθ_ne, finrank_euclideanSpace_fin] at hsum; omega
  obtain ⟨L, _, hLW, _, _, _⟩ := SpaceForm.exists_orth_frame W hdim_W
  set f₀ : Fin n → SpaceForm.EuclideanAmbient n := fun i ↦ L (EuclideanSpace.single i 1)
  have hf₀θ : ∀ i, ⟪f₀ i, θv⟫ = 0 := fun i ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hLW _)
  have hf₀_orth : ∀ i j, ⟪f₀ i, f₀ j⟫ = if i = j then 1 else 0 := fun i j ↦ by
    rw [L.inner_map_map, EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, PiLp.single_apply]
  set M : (Fin n → SpaceForm.EuclideanAmbient n) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun f ↦ Matrix.of fun r c : Fin (n + 1) ↦
      (Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n) θv f c) r
  have hM_orth : (M f₀)ᵀ * M f₀ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin (n + 1),
        (Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n) θv f₀ a) k *
          (Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n) θv f₀ b) k =
        ⟪Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n) θv f₀ a,
          Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n) θv f₀ b⟫ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [hsum]
    refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
    · simp only [Fin.cons_zero, hθ_inner, ↓reduceIte]
    · intro j
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [real_inner_comm, hf₀θ j]
      simp [Ne.symm (Fin.succ_ne_zero j)]
    · intro i; simp only [Fin.cons_zero, Fin.cons_succ, hf₀θ i]; simp
    · intro i j; simp only [Fin.cons_succ, Fin.succ_inj]; exact hf₀_orth j i
  have hdet_sq : (M f₀).det * (M f₀).det = 1 := by
    calc (M f₀).det * (M f₀).det = (M f₀)ᵀ.det * (M f₀).det := by rw [Matrix.det_transpose]
      _ = ((M f₀)ᵀ * M f₀).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hM_orth, Matrix.det_one]
  rcases mul_self_eq_one_iff.mp hdet_sq with hpos | hneg
  · exact ⟨f₀, hf₀θ, hf₀_orth, hpos⟩
  · set i₀ : Fin n := ⟨0, hn⟩
    set f : Fin n → SpaceForm.EuclideanAmbient n := Function.update f₀ i₀ (-f₀ i₀)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i; by_cases hi : i = i₀
      · subst hi; simp [f, hf₀θ i₀]
      · simp [f, hi, hf₀θ i]
    · intro i j; by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · subst hi hj
        simp only [f, Function.update_self, inner_neg_left, inner_neg_right, neg_neg,
          hf₀_orth i₀ i₀, ↓reduceIte]
      · subst hi; simp [f, hj, hf₀_orth i₀ j, Ne.symm hj]
      · subst hj; simp [f, hi, hf₀_orth i i₀]
      · simp only [f, Function.update_of_ne hi, Function.update_of_ne hj, hf₀_orth i j]
    · change (M f).det = 1
      have hMf : M f = (M f₀).updateCol i₀.succ ((-1 : ℝ) • fun r ↦ M f₀ r i₀.succ) := by
        ext r c; by_cases hc : c = i₀.succ
        · subst hc; simp [M, f]
        · rw [Matrix.updateCol_ne hc]
          rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
          · simp [M]
          · have hj : j ≠ i₀ := fun h ↦ hc (by rw [h])
            simp [M, f, hj]
      rw [hMf, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, hneg]; ring

/-- For a positively oriented orthonormal frame $(\theta, f_1, \dots, f_n)$ and any linear map
$L \colon \mathbb{R}^{n+1} \to \mathbb{R}^{n+1, 1}$, the spherical contraction of $L$ on the
standard basis equals $\det_2(v_0, v_1, L \circ f)$. -/
theorem sphereFormContract_eq_det2_of_orthonormal {n : ℕ}
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1)
    (f : Fin n → SpaceForm.EuclideanAmbient n)
    (hfθ : ∀ i, ⟪f i, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0)
    (hdet : Matrix.det (Matrix.of fun r c : Fin (n + 1) ↦
      (Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n)
        (θ : SpaceForm.EuclideanAmbient n) f c) r) = 1)
    (v₀ v₁ : SpaceForm.DeSitterAmbient n)
    (L : SpaceForm.EuclideanAmbient n →ₗ[ℝ] SpaceForm.DeSitterAmbient n) :
    sphereFormContract (θ : SpaceForm.EuclideanAmbient n) v₀ v₁
        (fun j ↦ L (EuclideanSpace.single j 1)) =
      det2 v₀ v₁ (fun i ↦ L (f i)) := by
  set θv : SpaceForm.EuclideanAmbient n := (θ : SpaceForm.EuclideanAmbient n)
  have hθ_inner : ⟪θv, θv⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp θ.2, one_pow]
  let liftLin : SpaceForm.EuclideanAmbient n →ₗ[ℝ] (Fin (n + 3) → ℝ) :=
    { toFun := fun x ↦ Fin.cons ⟪x, θv⟫ (ambientCoordLin n (L x))
      map_add' := fun x y ↦ by
        ext i; refine Fin.cases (by simp [inner_add_left]) (fun j ↦ by simp) i
      map_smul' := fun c x ↦ by
        ext i; refine Fin.cases (by simp [inner_smul_left]) (fun j ↦ by simp) i }
  let F : AlternatingMap ℝ (SpaceForm.EuclideanAmbient n) ℝ (Fin (n + 1)) :=
    (((Matrix.detRowAlternating (R := ℝ) (n := Fin (n + 3))).curryLeft
        (Fin.cons 0 (ambientCoordLin n v₀))).curryLeft
        (Fin.cons 0 (ambientCoordLin n v₁))).compLinearMap liftLin
  have hF_eval : ∀ u : Fin (n + 1) → SpaceForm.EuclideanAmbient n,
      F u = ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * ⟪u j, θv⟫ *
        det2 v₀ v₁ (fun i ↦ L (u (j.succAbove i))) := fun u ↦ by
    have hF_mat : F u = Matrix.det (Matrix.of (Fin.cons (Fin.cons 0 (ambientCoordLin n v₀))
        (Fin.cons (Fin.cons 0 (ambientCoordLin n v₁)) (fun j ↦ liftLin (u j))))) := by
      change Matrix.det (Matrix.vecCons (Fin.cons 0 (ambientCoordLin n v₀))
        (Matrix.vecCons (Fin.cons 0 (ambientCoordLin n v₁)) (fun j ↦ liftLin (u j)))) = _
      rw [vecCons_eq_finCons, vecCons_eq_finCons]; rfl
    rw [hF_mat, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsign : (-1 : ℝ) ^ ((j.succ.succ : Fin (n + 3)) : ℕ) = (-1 : ℝ) ^ (j : ℕ) := by
      simp [pow_add]
    have hentry : liftLin (u j) 0 = ⟪u j, θv⟫ := rfl
    have hsub : (Matrix.of (Fin.cons (Fin.cons 0 (ambientCoordLin n v₀))
        (Fin.cons (Fin.cons 0 (ambientCoordLin n v₁)) (fun k ↦ liftLin (u k))))).submatrix
        j.succ.succ.succAbove Fin.succ =
        Matrix.of (Fin.cons (ambientCoordLin n v₀)
          (Fin.cons (ambientCoordLin n v₁)
            (fun i ↦ ambientCoordLin n (L (u (j.succAbove i)))))) := by
      ext r c; refine Fin.cases (by simp) (Fin.cases (by simp) (fun i ↦ by simp [liftLin])) r
    rw [hsign, hentry, hsub]
    congr 1; change Matrix.det _ = Matrix.det _; congr 1; ext r c
    exact Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) r
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have hEval := congrArg
    (fun g : AlternatingMap ℝ (SpaceForm.EuclideanAmbient n) ℝ (Fin (n + 1)) ↦
      g (Fin.cons θv f)) (AlternatingMap.eq_smul_basis_det b F)
  simp only [smul_apply, smul_eq_mul] at hEval
  have hLHS : F (Fin.cons θv f) = det2 v₀ v₁ (fun i ↦ L (f i)) := by
    rw [hF_eval, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin n, ((-1 : ℝ) ^ (i.succ : ℕ)) * ⟪f i, θv⟫ *
        det2 v₀ v₁ (fun k ↦
          L (Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n) θv f (i.succ.succAbove k))) =
        0 := Finset.sum_eq_zero fun i _ ↦ by simp [hfθ i]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul, hθ_inner,
      Fin.succAbove_zero]
    rw [hrest, add_zero]
  have hFb : F ⇑b = sphereFormContract θv v₀ v₁ (fun j ↦ L (EuclideanSpace.single j 1)) := by
    rw [hF_eval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb_apply : ∀ k, b k = EuclideanSpace.single k 1 := fun k ↦ by
      simp [b, EuclideanSpace.basisFun_apply]
    have hinner : ⟪b j, θv⟫ = θv j := by rw [hb_apply j, EuclideanSpace.inner_single_left]; simp
    rw [hinner]; simp only [hb_apply]; rfl
  have hbdet : b.det (Fin.cons θv f) = 1 := by
    rw [Module.Basis.det_apply]
    have hmat : b.toMatrix (Fin.cons θv f) =
        Matrix.of fun r c : Fin (n + 1) ↦
          (Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n) θv f c) r := by
      ext r c; simp [b, Module.Basis.toMatrix_apply]
    rw [hmat, hdet]
  rw [hLHS, hFb, hbdet, mul_one] at hEval
  exact hEval.symm

private lemma det2_eq_zero_of_orth {n : ℕ} {ν Y : SpaceForm.DeSitterAmbient n}
    {z : Fin n → SpaceForm.DeSitterAmbient n}
    (hν : TauCeti.lorentzForm ν ν = -1) (hY : TauCeti.lorentzForm Y Y = 1)
    (hνY : TauCeti.lorentzForm ν Y = 0)
    (hzν : ∀ i, TauCeti.lorentzForm (z i) ν = 0)
    (hzY : ∀ i, TauCeti.lorentzForm (z i) Y = 0)
    {u : SpaceForm.DeSitterAmbient n}
    (huν : TauCeti.lorentzForm u ν = 0) (huY : TauCeti.lorentzForm u Y = 0) :
    ¬LinearIndependent ℝ (Fin.cons u z) := by
  let Φ : SpaceForm.DeSitterAmbient n →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x ↦ (TauCeti.lorentzForm x ν, TauCeti.lorentzForm x Y)
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
  have hsurj : Function.Surjective Φ := fun ⟨a, b⟩ ↦ by
    refine ⟨(-a) • ν + b • Y, ?_⟩
    have hYν : TauCeti.lorentzForm Y ν = 0 := by rw [TauCeti.lorentzForm_comm, hνY]
    apply Prod.ext
    · change TauCeti.lorentzForm ((-a) • ν + b • Y) ν = a
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hν, hYν]; ring
    · change TauCeti.lorentzForm ((-a) • ν + b • Y) Y = b
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hνY, hY]; ring
  have hker_dim : Module.finrank ℝ (LinearMap.ker Φ) = n := by
    have hrank := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
    have hdom : Module.finrank ℝ (SpaceForm.DeSitterAmbient n) = n + 2 := by
      change Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1))) = n + 2
      simp [finrank_prod]; ring
    have hcod : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [finrank_prod]
    omega
  intro hli
  have hmem : ∀ j : Fin (n + 1),
      Fin.cons (α := fun _ ↦ SpaceForm.DeSitterAmbient n) u z j ∈ LinearMap.ker Φ := fun j ↦ by
    refine Fin.cases ?_ ?_ j
    · simp only [Φ, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
        Prod.mk_eq_zero, huν, huY, and_self]
    · intro i
      simp only [Φ, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ,
        Prod.mk_eq_zero, hzν i, hzY i, and_self]
  let subVec : Fin (n + 1) → LinearMap.ker Φ :=
    fun j ↦ ⟨Fin.cons (α := fun _ ↦ SpaceForm.DeSitterAmbient n) u z j, hmem j⟩
  have hcomp : (LinearMap.ker Φ).subtype ∘ subVec = Fin.cons u z := rfl
  rw [← hcomp] at hli
  have hle := (hli.of_comp (LinearMap.ker Φ).subtype).fintype_card_le_finrank
  rw [Fintype.card_fin, hker_dim] at hle
  omega

private lemma det2_swap01 {n : ℕ} (a b : SpaceForm.DeSitterAmbient n)
    (z : Fin n → SpaceForm.DeSitterAmbient n) : det2 a b z = -det2 b a z := by
  have h := (ambientDet n).map_swap (Fin.cons b (Fin.cons a z)) (i := 0) (j := 1) Fin.zero_ne_one
  have hcomp : Fin.cons b (Fin.cons a z) ∘ Equiv.swap (0 : Fin (n + 2)) 1 =
      Fin.cons a (Fin.cons b z) := by
    funext k
    refine Fin.cases (by simp) (Fin.cases (by simp) (fun i ↦ ?_)) k
    have hne0 : i.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have hne1 : i.succ.succ ≠ (1 : Fin (n + 2)) :=
      fun h' ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h')
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1, Fin.cons_succ]
  rw [hcomp] at h; exact h

private lemma det2_linear_right {n : ℕ} (v : SpaceForm.DeSitterAmbient n)
    (z : Fin n → SpaceForm.DeSitterAmbient n) (a b : ℝ)
    (x y u : SpaceForm.DeSitterAmbient n) :
    det2 v (a • x + b • y + u) z = a * det2 v x z + b * det2 v y z + det2 v u z := by
  let g : SpaceForm.DeSitterAmbient n →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ det2 v w z
      map_add' := fun p q ↦ by
        have h := ((ambientDet n).curryLeft v).map_update_add
          (Fin.cons (α := fun _ ↦ SpaceForm.DeSitterAmbient n) p z) 0 p q
        simp only [Fin.update_cons_zero] at h
        simpa [det2, vecCons_eq_finCons] using h
      map_smul' := fun c p ↦ by
        have h := ((ambientDet n).curryLeft v).map_update_smul
          (Fin.cons (α := fun _ ↦ SpaceForm.DeSitterAmbient n) p z) 0 c p
        simp only [Fin.update_cons_zero] at h
        simpa [det2, vecCons_eq_finCons] using h }
  change g (a • x + b • y + u) = a * g x + b * g y + g u
  simp [map_add, map_smul]

private lemma det2_lorentz_decomp {n : ℕ} {ν Y : SpaceForm.DeSitterAmbient n}
    (hν : TauCeti.lorentzForm ν ν = -1) (hY : TauCeti.lorentzForm Y Y = 1)
    (hνY : TauCeti.lorentzForm ν Y = 0) (w : SpaceForm.DeSitterAmbient n) :
    ∃ u : SpaceForm.DeSitterAmbient n,
      w = (-TauCeti.lorentzForm w ν) • ν + (TauCeti.lorentzForm w Y) • Y + u ∧
      TauCeti.lorentzForm u ν = 0 ∧ TauCeti.lorentzForm u Y = 0 := by
  let u := w - (-TauCeti.lorentzForm w ν) • ν - (TauCeti.lorentzForm w Y) • Y
  have hYν : TauCeti.lorentzForm Y ν = 0 := by rw [TauCeti.lorentzForm_comm, hνY]
  refine ⟨u, by simp [u], ?_, ?_⟩
  · simp only [u, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hν, hYν]; ring
  · simp only [u, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hνY, hY]; ring

/-- Lorentzian projection in the second slot of `det2`: when $\nu, Y$ satisfy
$\langle \nu, \nu \rangle_L = -1$, $\langle Y, Y \rangle_L = 1$, $\langle \nu, Y \rangle_L = 0$
and $z_i \perp_L \{\nu, Y\}$, we have
$\det_2(\nu, w, z) = \langle w, Y \rangle_L\, \det_2(\nu, Y, z)$. -/
theorem det2_eq_lorentzForm_right {n : ℕ} {ν Y : SpaceForm.DeSitterAmbient n}
    {z : Fin n → SpaceForm.DeSitterAmbient n}
    (hν : TauCeti.lorentzForm ν ν = -1) (hY : TauCeti.lorentzForm Y Y = 1)
    (hνY : TauCeti.lorentzForm ν Y = 0)
    (hzν : ∀ i, TauCeti.lorentzForm (z i) ν = 0)
    (hzY : ∀ i, TauCeti.lorentzForm (z i) Y = 0)
    (w : SpaceForm.DeSitterAmbient n) :
    det2 ν w z = (TauCeti.lorentzForm w Y) * det2 ν Y z := by
  obtain ⟨u, hw, huν, huY⟩ := det2_lorentz_decomp hν hY hνY w
  have hνν : det2 ν ν z = 0 :=
    (ambientDet n).map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) Fin.zero_ne_one
  have hu_zero : det2 ν u z = 0 := by
    have h := ((ambientDet n).curryLeft ν).map_linearDependent (Fin.cons u z)
      (det2_eq_zero_of_orth hν hY hνY hzν hzY huν huY)
    simpa [det2, vecCons_eq_finCons] using h
  conv_lhs => rw [hw]
  rw [det2_linear_right, hνν, hu_zero]; ring

/-- Lorentzian projection in the first slot of `det2`: when $\nu, Y$ satisfy
$\langle \nu, \nu \rangle_L = -1$, $\langle Y, Y \rangle_L = 1$, $\langle \nu, Y \rangle_L = 0$
and $z_i \perp_L \{\nu, Y\}$, we have
$\det_2(w, Y, z) = -\langle w, \nu \rangle_L\, \det_2(\nu, Y, z)$. -/
theorem det2_eq_neg_lorentzForm_left {n : ℕ} {ν Y : SpaceForm.DeSitterAmbient n}
    {z : Fin n → SpaceForm.DeSitterAmbient n}
    (hν : TauCeti.lorentzForm ν ν = -1) (hY : TauCeti.lorentzForm Y Y = 1)
    (hνY : TauCeti.lorentzForm ν Y = 0)
    (hzν : ∀ i, TauCeti.lorentzForm (z i) ν = 0)
    (hzY : ∀ i, TauCeti.lorentzForm (z i) Y = 0)
    (w : SpaceForm.DeSitterAmbient n) :
    det2 w Y z = (-TauCeti.lorentzForm w ν) * det2 ν Y z := by
  obtain ⟨u, hw, huν, huY⟩ := det2_lorentz_decomp hν hY hνY w
  have hYY : det2 Y Y z = 0 :=
    (ambientDet n).map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) Fin.zero_ne_one
  have hu_zero : det2 Y u z = 0 := by
    have h := ((ambientDet n).curryLeft Y).map_linearDependent (Fin.cons u z)
      (det2_eq_zero_of_orth hν hY hνY hzν hzY huν huY)
    simpa [det2, vecCons_eq_finCons] using h
  rw [det2_swap01 w Y z]
  conv_lhs => rw [hw]
  rw [det2_linear_right, hYY, hu_zero, det2_swap01 Y ν z]; ring

/-! ### 2. Symmetric-Operator Characteristic Polynomials and Variational Derivatives -/

private lemma choose_succ_mul_real {n k : ℕ} (hk : k < n) :
    (n.choose (k + 1) : ℝ) * (k + 1 : ℝ) = (n.choose k : ℝ) * ((n : ℝ) - k) := by
  have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  push_cast [Nat.cast_sub (le_of_lt hk)] at hcast; linarith

/-- Characteristic polynomial expansion for a symmetric operator $W$ on $\mathbb{R}^n$:
$\det(\mathrm{id} + s W) = \sum_{k=0}^n \binom{n}{k} s^k E_k(\kappa)$. -/
theorem det_id_add_smul_eq_sum_normElemSymm {n : ℕ}
    {W : Module.End ℝ (EuclideanSpace ℝ (Fin n))} (hW : W.IsSymmetric) (s : ℝ) :
    LinearMap.det (LinearMap.id + s • W) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * s ^ k *
          normElemSymm k
            (hW.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))) := by
  let hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  let b := (hW.eigenvectorBasis hn).toBasis
  let κ : Fin n → ℝ := hW.eigenvalues hn
  have hmat : LinearMap.toMatrix b b (LinearMap.id + s • W) =
      Matrix.diagonal (fun i : Fin n ↦ 1 + s * κ i) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have happ : ((LinearMap.id + s • W : Module.End ℝ (EuclideanSpace ℝ (Fin n))) (b j)) =
        (1 + s * κ j) • b j := by
      simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, b,
        OrthonormalBasis.coe_toBasis, hW.apply_eigenvectorBasis hn j, RCLike.ofReal_real_eq_id,
        id_eq, κ]
      rw [smul_smul, add_smul, one_smul]
    rw [happ, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  have hprod : ∏ i : Fin n, (1 + s * κ i) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, s ^ t.card * ∏ i ∈ t, κ i := by
    have h := Finset.prod_add (fun i : Fin n ↦ s * κ i) (fun _ ↦ (1 : ℝ)) Finset.univ
    simp only [add_comm (s * κ _), Finset.prod_const_one, mul_one] at h
    rw [h]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hprod]
  have hsplit : ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, s ^ t.card * ∏ i ∈ t, κ i =
      ∑ k ∈ Finset.range (n + 1),
        ∑ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), s ^ k * ∏ i ∈ t, κ i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun t ↦ t.card = k) =
          Finset.powersetCard k Finset.univ := by ext t; simp [Finset.mem_powersetCard]
      rw [hfilt]
      exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_powersetCard.mp ht).2]
    · intro t _; rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ t)
  rw [hsplit]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.mul_sum, ← elemSymmCurv_def, normElemSymm_def]
  have hchoose_ne : (n.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).ne'
  dsimp only [κ]; field_simp [hchoose_ne]

/-- Expansion of $\det_2(v_0, v_1, (A + s A \circ W) \circ e)$ in normalized elementary symmetric
polynomials of the eigenvalues of a symmetric operator $W$. -/
theorem det2_comp_id_add_smul {n : ℕ}
    {W : Module.End ℝ (EuclideanSpace ℝ (Fin n))} (hW : W.IsSymmetric)
    (v₀ v₁ : SpaceForm.DeSitterAmbient n)
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] SpaceForm.DeSitterAmbient n)
    (e : Fin n → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    det2 v₀ v₁ (fun i ↦ A (e i) + s • A (W (e i))) =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * s ^ k *
          normElemSymm k
            (hW.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))) *
        det2 v₀ v₁ (fun i ↦ A (e i)) := by
  let F : AlternatingMap ℝ (EuclideanSpace ℝ (Fin n)) ℝ (Fin n) :=
    (((ambientDet n).curryLeft v₀).curryLeft v₁).compLinearMap A
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hEq := AlternatingMap.eq_smul_basis_det b F
  have h1 : F (((LinearMap.id + s • W) : Module.End ℝ _) ∘ e) =
      det2 v₀ v₁ (fun i ↦ A (e i) + s • A (W (e i))) := by
    simp [F, det2, vecCons_eq_finCons, map_add, map_smul]
  have h2 : F e = det2 v₀ v₁ (fun i ↦ A (e i)) := by simp [F, det2, vecCons_eq_finCons]
  rw [← h1, ← h2, ← det_id_add_smul_eq_sum_normElemSymm hW s]
  have hlhs := congrArg (fun g : AlternatingMap ℝ _ ℝ (Fin n) ↦
    g (((LinearMap.id + s • W) : Module.End ℝ _) ∘ e)) hEq
  have hrhs := congrArg (fun g : AlternatingMap ℝ _ ℝ (Fin n) ↦ g e) hEq
  simp only [smul_apply, smul_eq_mul] at hlhs hrhs
  rw [hlhs, hrhs, Module.Basis.det_comp]; ring

/-- First variational $s$-derivative identity for `det2_comp_id_add_smul`: replacing one slot
by $A(W(e_m))$ and summing over $m$. -/
theorem sum_det2_update_comp_W {n : ℕ}
    {W : Module.End ℝ (EuclideanSpace ℝ (Fin n))} (hW : W.IsSymmetric)
    (v₀ v₁ : SpaceForm.DeSitterAmbient n)
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] SpaceForm.DeSitterAmbient n)
    (e : Fin n → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ∑ m : Fin n,
        det2 v₀ v₁
          (Function.update (fun i ↦ A (e i) + s • A (W (e i))) m (A (W (e m)))) =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((n : ℝ) - k) * s ^ k *
          normElemSymm (k + 1)
            (hW.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))) *
        det2 v₀ v₁ (fun i ↦ A (e i)) := by
  let κ := hW.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  let C : ℝ → Fin n → SpaceForm.DeSitterAmbient n := fun t i ↦ A (e i) + t • A (W (e i))
  let U : Fin (n + 2) → ℝ → SpaceForm.DeSitterAmbient n :=
    Fin.cons (fun _ ↦ v₀) (Fin.cons (fun _ ↦ v₁) (fun i t ↦ C t i))
  let U' : Fin (n + 2) → ℝ →L[ℝ] SpaceForm.DeSitterAmbient n :=
    Fin.cons (α := fun _ ↦ ℝ →L[ℝ] SpaceForm.DeSitterAmbient n) 0
      (Fin.cons (α := fun _ ↦ ℝ →L[ℝ] SpaceForm.DeSitterAmbient n) 0
        (fun i ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (A (W (e i)))))
  have hU : ∀ j : Fin (n + 2), HasFDerivAt (U j) (U' j) s := fun j ↦ by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ ?_)) j
    · simpa [U, U'] using hasFDerivAt_const v₀ s
    · simpa [U, U'] using hasFDerivAt_const v₁ s
    · have hadd : HasFDerivAt (fun t : ℝ ↦ A (e i) + t • A (W (e i)))
          (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight (A (W (e i)))) s :=
        (hasFDerivAt_const (A (e i)) s).add
          ((hasFDerivAt_id (𝕜 := ℝ) s).smul_const (A (W (e i))))
      have hL : (0 : ℝ →L[ℝ] SpaceForm.DeSitterAmbient n) +
          (ContinuousLinearMap.id ℝ ℝ).smulRight (A (W (e i))) =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (A (W (e i))) :=
        ContinuousLinearMap.ext fun v ↦ by simp
      rw [hL] at hadd; exact hadd
  have hL_deriv : HasDerivAt (fun t ↦ det2 v₀ v₁ (C t))
      (∑ m : Fin n, det2 v₀ v₁ (Function.update (C s) m (A (W (e m))))) s := by
    have h1 := (hasFDerivAt_ambientDet hU).hasDerivAt
    have hfun : (fun y ↦ ambientDet n (fun i ↦ U i y)) = (fun t ↦ det2 v₀ v₁ (C t)) := by
      funext t; congr 1; funext j; exact Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) j
    rw [hfun] at h1
    convert h1 using 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousMultilinearMap.linearDeriv_apply, ambientDetCMM_apply]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hzero0 : ambientDet n (Function.update (fun i ↦ U i s) 0 (U' 0 1)) = 0 := by
      have : U' 0 1 = 0 := by simp [U']
      rw [this]; exact (ambientDet n).map_update_zero _ 0
    have hzero1 : ambientDet n
        (Function.update (fun i ↦ U i s) (Fin.succ 0) (U' (Fin.succ 0) 1)) = 0 := by
      have : U' (Fin.succ 0) 1 = 0 := by simp [U']
      rw [this]; exact (ambientDet n).map_update_zero _ (Fin.succ 0)
    rw [hzero0, hzero1, zero_add, zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hUs : (fun i ↦ U i s) = Fin.cons v₀ (Fin.cons v₁ (C s)) := by
      funext j; exact Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) j
    rw [hUs, update_cons_succ, update_cons_succ]
    have hUm : U' m.succ.succ 1 = A (W (e m)) := by simp [U']
    rw [hUm]; rfl
  have hR_deriv : HasDerivAt
      (fun t ↦ (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * t ^ k * normElemSymm k κ) * det2 v₀ v₁ (fun i ↦ A (e i)))
      ((∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((k : ℝ) * s ^ (k - 1)) * normElemSymm k κ) *
        det2 v₀ v₁ (fun i ↦ A (e i))) s := by
    refine (HasDerivAt.fun_sum fun k _ ↦ ?_).mul_const _
    simpa [mul_assoc] using ((hasDerivAt_pow k s).const_mul (n.choose k : ℝ)).mul_const
      (normElemSymm k κ)
  have hfun_eq : (fun t ↦ det2 v₀ v₁ (C t)) =
      (fun t ↦ (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * t ^ k * normElemSymm k κ) * det2 v₀ v₁ (fun i ↦ A (e i))) :=
    funext fun t ↦ det2_comp_id_add_smul hW v₀ v₁ A e t
  rw [hfun_eq] at hL_deriv
  rw [hL_deriv.unique hR_deriv]
  congr 1
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_self]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hchoose := choose_succ_mul_real (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  calc (n.choose (k + 1) : ℝ) * ((k + 1 : ℝ) * s ^ k) * normElemSymm (k + 1) κ
      = ((n.choose (k + 1) : ℝ) * (k + 1 : ℝ)) * s ^ k * normElemSymm (k + 1) κ := by ring
    _ = (n.choose k : ℝ) * ((n : ℝ) - k) * s ^ k * normElemSymm (k + 1) κ := by rw [hchoose]

/-- Complementary Euler identity for `det2_comp_id_add_smul`: replacing one slot by $A(e_m)$,
summing over $m$, and multiplying by $s$. -/
theorem smul_sum_det2_update_comp_id {n : ℕ}
    {W : Module.End ℝ (EuclideanSpace ℝ (Fin n))} (hW : W.IsSymmetric)
    (v₀ v₁ : SpaceForm.DeSitterAmbient n)
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] SpaceForm.DeSitterAmbient n)
    (e : Fin n → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    s * ∑ m : Fin n,
        det2 v₀ v₁
          (Function.update (fun i ↦ A (e i) + s • A (W (e i))) m (A (e m))) =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (k : ℝ) * s ^ k *
          normElemSymm (k - 1)
            (hW.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))) *
        det2 v₀ v₁ (fun i ↦ A (e i)) := by
  let κ := hW.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  let C : Fin n → SpaceForm.DeSitterAmbient n := fun i ↦ A (e i) + s • A (W (e i))
  have heuler : ∑ m : Fin n, det2 v₀ v₁ (Function.update C m (A (e m))) +
      s * ∑ m : Fin n, det2 v₀ v₁ (Function.update C m (A (W (e m)))) =
      (n : ℝ) * det2 v₀ v₁ C := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ m : Fin n, det2 v₀ v₁ (Function.update C m (A (e m))) +
        s * det2 v₀ v₁ (Function.update C m (A (W (e m)))) = det2 v₀ v₁ C := fun m ↦ by
      let G := ((ambientDet n).curryLeft v₀).curryLeft v₁
      have hadd := G.map_update_add C m (A (e m)) (s • A (W (e m)))
      have hupd : Function.update C m (A (e m) + s • A (W (e m))) = C := by
        funext i; by_cases him : i = m
        · subst him; simp [C]
        · simp [Function.update_of_ne him]
      rw [hupd, G.map_update_smul, smul_eq_mul] at hadd
      simpa [G, det2, vecCons_eq_finCons] using hadd.symm
    simp [hterm]
  have hsum_id : ∑ m : Fin n, det2 v₀ v₁ (Function.update C m (A (e m))) =
      (n : ℝ) * det2 v₀ v₁ C - s * ∑ m : Fin n, det2 v₀ v₁ (Function.update C m (A (W (e m)))) := by
    linarith
  rw [hsum_id, det2_comp_id_add_smul hW v₀ v₁ A e s, sum_det2_update_comp_W hW v₀ v₁ A e s]
  have hfactor : ∀ (X Y Z : ℝ), s * ((n : ℝ) * (X * Z) - s * (Y * Z)) =
      (s * ((n : ℝ) * X - s * Y)) * Z := fun _ _ _ ↦ by ring
  rw [hfactor]
  congr 1
  have hinner : (n : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * s ^ k * normElemSymm k κ -
      s * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((n : ℝ) - k) * s ^ k * normElemSymm (k + 1) κ =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((n : ℝ) - k) * s ^ k * normElemSymm k κ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ' (f := fun k ↦
      (n : ℝ) * ((n.choose k : ℝ) * s ^ k * normElemSymm k κ)),
      Finset.sum_range_succ (f := fun k ↦
        s * ((n.choose k : ℝ) * ((n : ℝ) - k) * s ^ k * normElemSymm (k + 1) κ)),
      Finset.sum_range_succ' (f := fun k ↦
        (n.choose k : ℝ) * ((n : ℝ) - k) * s ^ k * normElemSymm k κ)]
    simp only [sub_self, mul_zero, zero_mul, add_zero, Nat.cast_zero, sub_zero]
    have htail :
        (∑ k ∈ Finset.range n,
          (n : ℝ) * ((n.choose (k + 1) : ℝ) * s ^ (k + 1) * normElemSymm (k + 1) κ)) -
        (∑ k ∈ Finset.range n,
          s * ((n.choose k : ℝ) * ((n : ℝ) - k) * s ^ k * normElemSymm (k + 1) κ)) =
        ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * ((n : ℝ) - (k + 1 : ℕ)) *
          s ^ (k + 1) * normElemSymm (k + 1) κ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← choose_succ_mul_real (Finset.mem_range.mp hk)]; push_cast [pow_succ]; ring
    linarith
  rw [hinner, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [sub_self, mul_zero, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hchoose := choose_succ_mul_real (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  calc s * ((n.choose k : ℝ) * ((n : ℝ) - k) * s ^ k * normElemSymm k κ)
      = ((n.choose k : ℝ) * ((n : ℝ) - k)) * (s * s ^ k) * normElemSymm k κ := by ring
    _ = (n.choose (k + 1) : ℝ) * (k + 1 : ℝ) * s ^ (k + 1) * normElemSymm k κ := by
        rw [← hchoose, pow_succ']

/-- Coefficient-wise derivative extraction for binomial polynomial combinations via Vandermonde
inversion. -/
theorem hasDerivWithinAt_of_poly_sum {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    {F : ℕ → ℝ → ℝ} {G : ℕ → ℝ}
    (h : ∀ s : ℝ,
      HasDerivWithinAt
        (fun t ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * s ^ k * F k t)
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * s ^ k * G k) I t₀) :
    ∀ k ≤ n, HasDerivWithinAt (F k) (G k) I t₀ := by
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.vandermonde (fun j : Fin (n + 1) ↦ (j : ℝ))
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hj))
    linarith
  have hV_inv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_det)
  intro k hk
  let k₀ : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hrow : ∀ j : Fin (n + 1),
      HasDerivWithinAt
        (fun t ↦ V⁻¹ k₀ j * ∑ l : Fin (n + 1), V j l * ((n.choose (l : ℕ) : ℝ) * F l t))
        (V⁻¹ k₀ j * ∑ l : Fin (n + 1), V j l * ((n.choose (l : ℕ) : ℝ) * G l)) I t₀ := fun j ↦ by
    have hj := (h (j : ℝ)).const_mul (V⁻¹ k₀ j)
    convert hj using 1
    · funext t; congr 1; rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [V, Matrix.vandermonde_apply]; ring
    · congr 1; rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [V, Matrix.vandermonde_apply]; ring
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ hrow j
  have hcollapse : ∀ (c : ℕ → ℝ),
      ∑ j : Fin (n + 1), V⁻¹ k₀ j *
        ∑ l : Fin (n + 1), V j l * ((n.choose (l : ℕ) : ℝ) * c l) =
      (n.choose k : ℝ) * c k := fun c ↦ by
    calc ∑ j : Fin (n + 1), V⁻¹ k₀ j *
          ∑ l : Fin (n + 1), V j l * ((n.choose (l : ℕ) : ℝ) * c l)
        = ∑ j : Fin (n + 1), ∑ l : Fin (n + 1),
            (V⁻¹ k₀ j * V j l) * ((n.choose (l : ℕ) : ℝ) * c l) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l : Fin (n + 1),
            ((V⁻¹ * V) k₀ l) * ((n.choose (l : ℕ) : ℝ) * c l) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (n.choose k : ℝ) * c k := by rw [hV_inv]; simp [Matrix.one_apply, k₀]
  have hscaled : HasDerivWithinAt (fun t ↦ (n.choose k : ℝ) * F k t)
      ((n.choose k : ℝ) * G k) I t₀ := by
    convert hsum using 1
    · funext t; exact (hcollapse (fun l ↦ F l t)).symm
    · exact (hcollapse G).symm
  have hchoose_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  convert hscaled.const_mul (n.choose k : ℝ)⁻¹ using 1
  · funext t; field_simp [hchoose_ne]
  · field_simp [hchoose_ne]

/-! ### 3. Spherical Skew-Divergence and Stokes Integration by Parts -/

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_real s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma sum_skew_eq_zero {ι : Type*} [Fintype ι] (F : ι → ι → ℝ)
    (hF : ∀ i j, F i j = -F j i) : ∑ i : ι, ∑ j : ι, F i j = 0 := by
  have h1 : ∑ i : ι, ∑ j : ι, F i j = -(∑ i : ι, ∑ j : ι, F i j) := by
    calc ∑ i : ι, ∑ j : ι, F i j
        = ∑ i : ι, ∑ j : ι, (-F j i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hF i j
      _ = -(∑ i : ι, ∑ j : ι, F j i) := by simp [Finset.sum_neg_distrib]
      _ = -(∑ j : ι, ∑ i : ι, F j i) := by rw [Finset.sum_comm]
  linarith

private lemma contDiffOn_unitDir {n : ℕ} :
    ContDiffOn ℝ ⊤ (fun x : SpaceForm.EuclideanAmbient n ↦ ‖x‖⁻¹ • x) {x | x ≠ 0} := fun _ hx ↦
  (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id).contDiffWithinAt

private lemma hasFDerivAt_unitDir_sphere {n : ℕ}
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) :
    HasFDerivAt (fun x : SpaceForm.EuclideanAmbient n ↦ ‖x‖⁻¹ • x)
      (ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n) -
        (innerSL ℝ (θ : SpaceForm.EuclideanAmbient n)).smulRight
          (θ : SpaceForm.EuclideanAmbient n))
      (θ : SpaceForm.EuclideanAmbient n) := by
  set θv : SpaceForm.EuclideanAmbient n := (θ : SpaceForm.EuclideanAmbient n)
  have hθ_norm : ‖θv‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hθ_sq : ⟪θv, θv⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ_norm, one_pow]
  have hinner_deriv : HasFDerivAt (fun x : SpaceForm.EuclideanAmbient n ↦ ⟪x, x⟫)
      ((2 : ℝ) • innerSL ℝ θv) θv := by
    have h := (hasFDerivAt_id θv).inner ℝ (hasFDerivAt_id θv)
    have hL : (fderivInnerCLM ℝ (id θv, id θv)).comp
        ((ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n)).prod
          (ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n))) = (2 : ℝ) • innerSL ℝ θv := by
      ext v; simp [two_mul, real_inner_comm]
    rw [hL] at h; exact h
  have hnorm_deriv : HasFDerivAt (fun x : SpaceForm.EuclideanAmbient n ↦ ‖x‖)
      (innerSL ℝ θv) θv := by
    have hsqrt := (Real.hasDerivAt_sqrt (by rw [hθ_sq]; norm_num)).hasFDerivAt.comp θv hinner_deriv
    have hfun : ((fun x ↦ Real.sqrt x) ∘ fun x : SpaceForm.EuclideanAmbient n ↦ ⟪x, x⟫) =
        fun x ↦ ‖x‖ := by
      funext x
      simp only [Function.comp_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
    have hL : (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt ⟪θv, θv⟫))).comp
        ((2 : ℝ) • innerSL ℝ θv) = innerSL ℝ θv := by
      ext v; simp [hθ_norm]; ring
    rw [hfun, hL] at hsqrt; exact hsqrt
  have hinv_deriv : HasFDerivAt (fun x : SpaceForm.EuclideanAmbient n ↦ ‖x‖⁻¹)
      (-(innerSL ℝ θv)) θv := by
    have hne : ‖θv‖ ≠ 0 := by rw [hθ_norm]; norm_num
    have h := (hasDerivAt_inv hne).hasFDerivAt.comp θv hnorm_deriv
    have hL : (ContinuousLinearMap.toSpanSingleton ℝ (-(‖θv‖ ^ 2)⁻¹)).comp (innerSL ℝ θv) =
        -(innerSL ℝ θv) := by ext v; simp [hθ_norm]
    rw [hL] at h; exact h
  have hsmul := hinv_deriv.smul (hasFDerivAt_id θv)
  have hL : ‖θv‖⁻¹ • ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n) +
      (-(innerSL ℝ θv)).smulRight (id θv) =
      ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n) - (innerSL ℝ θv).smulRight θv := by
    ext v; simp [hθ_norm, sub_eq_add_neg]
  rw [hL] at hsmul; exact hsmul

/-- Spherical skew-divergence theorem: for every $C^1$ skew-symmetric family
$B_{ij} \colon \mathbb{R}^{n+1} \setminus \{0\} \to \mathbb{R}$ ($B_{ij} = -B_{ji}$),
$\int_{\mathbb{S}^n} \sum_{i,j} \theta_i\,\partial_j B_{ij}(\theta)\,d\sigma(\theta) = 0$. -/
theorem integral_toSphere_skew_div_eq_zero {n : ℕ}
    (B : Fin (n + 1) → Fin (n + 1) → SpaceForm.EuclideanAmbient n → ℝ)
    (hskew : ∀ i j x, x ≠ 0 → B i j x = -B j i x)
    (hC1 : ∀ i j, ContDiffOn ℝ 1 (B i j) {x | x ≠ 0}) :
    ∫ θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1,
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (θ : SpaceForm.EuclideanAmbient n) i *
            fderiv ℝ (B i j) (θ : SpaceForm.EuclideanAmbient n)
              (EuclideanSpace.single j 1))
        ∂(volume : Measure (SpaceForm.EuclideanAmbient n)).toSphere = 0 := by
  let g : Fin (n + 1) → Fin (n + 1) → Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ :=
    fun i j θ ↦ (θ : SpaceForm.EuclideanAmbient n) i * B i j (θ : SpaceForm.EuclideanAmbient n)
  let hopen : IsOpen ({x : SpaceForm.EuclideanAmbient n | x ≠ 0}) := isOpen_ne
  have hgC1 : ∀ i j, ContDiffOn ℝ 1 (SpaceForm.sphereRadialExt (g i j)) {x | x ≠ 0} := fun i j ↦ by
    have hmaps : MapsTo (fun x : SpaceForm.EuclideanAmbient n ↦ ‖x‖⁻¹ • x)
        {x | x ≠ 0} {x | x ≠ 0} := fun x hx ↦ by
      have hx' : x ≠ 0 := hx; change ‖x‖⁻¹ • x ≠ 0; simp [hx']
    have hcoord : ContDiffOn ℝ 1
        (fun x : SpaceForm.EuclideanAmbient n ↦ (‖x‖⁻¹ • x) i) {x | x ≠ 0} :=
      (EuclideanSpace.proj i).contDiff.comp_contDiffOn (contDiffOn_unitDir.of_le (by simp))
    have hBcomp : ContDiffOn ℝ 1
        (fun x : SpaceForm.EuclideanAmbient n ↦ B i j (‖x‖⁻¹ • x)) {x | x ≠ 0} :=
      (hC1 i j).comp (contDiffOn_unitDir.of_le (by simp)) hmaps
    refine (hcoord.mul hBcomp).congr fun x hx ↦ ?_
    have hx' : x ≠ 0 := hx; simp [SpaceForm.sphereRadialExt_def, hx', g]
  have hfderiv_g : ∀ i j (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1),
      fderiv ℝ (SpaceForm.sphereRadialExt (g i j)) ↑θ (EuclideanSpace.single j 1) =
        ((if i = j then (1 : ℝ) else 0) -
          (θ : SpaceForm.EuclideanAmbient n) j * (θ : SpaceForm.EuclideanAmbient n) i) * B i j ↑θ +
          (θ : SpaceForm.EuclideanAmbient n) i * fderiv ℝ (B i j) ↑θ (EuclideanSpace.single j 1) -
          (θ : SpaceForm.EuclideanAmbient n) i * (θ : SpaceForm.EuclideanAmbient n) j *
            fderiv ℝ (B i j) ↑θ ↑θ := by
    intro i j θ
    set θv : SpaceForm.EuclideanAmbient n := (θ : SpaceForm.EuclideanAmbient n)
    have hθ_norm : ‖θv‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hθ_ne : θv ≠ 0 := sphere_coe_ne_zero θ
    have heq_ev : SpaceForm.sphereRadialExt (g i j) =ᶠ[𝓝 θv]
        fun x ↦ (‖x‖⁻¹ • x) i * B i j (‖x‖⁻¹ • x) := by
      filter_upwards [hopen.mem_nhds hθ_ne] with x hx
      have hx' : x ≠ 0 := hx; simp [SpaceForm.sphereRadialExt_def, hx', g]
    rw [heq_ev.fderiv_eq]
    have hu_deriv : HasFDerivAt (fun x : SpaceForm.EuclideanAmbient n ↦ ‖x‖⁻¹ • x)
        (ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n) -
          (innerSL ℝ θv).smulRight θv) θv := hasFDerivAt_unitDir_sphere θ
    have hu_val : ‖θv‖⁻¹ • θv = θv := by simp [hθ_norm]
    have hcoord_d : HasFDerivAt (fun x : SpaceForm.EuclideanAmbient n ↦ (‖x‖⁻¹ • x) i)
        ((EuclideanSpace.proj i).comp (ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n) -
          (innerSL ℝ θv).smulRight θv)) θv := by
      change HasFDerivAt (⇑(EuclideanSpace.proj i) ∘ fun x ↦ ‖x‖⁻¹ • x) _ θv
      exact (EuclideanSpace.proj i).hasFDerivAt.comp θv hu_deriv
    have hB_diff : DifferentiableAt ℝ (B i j) θv :=
      ((hC1 i j).contDiffAt (hopen.mem_nhds hθ_ne)).differentiableAt (by simp)
    have hB_d : HasFDerivAt (fun x : SpaceForm.EuclideanAmbient n ↦ B i j (‖x‖⁻¹ • x))
        ((fderiv ℝ (B i j) θv).comp (ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n) -
          (innerSL ℝ θv).smulRight θv)) θv := by
      let u : SpaceForm.EuclideanAmbient n → SpaceForm.EuclideanAmbient n := fun x ↦ ‖x‖⁻¹ • x
      have h : HasFDerivAt (B i j) (fderiv ℝ (B i j) θv) (u θv) := by
        simpa [u, hu_val] using hB_diff.hasFDerivAt
      exact h.comp θv hu_deriv
    have hmul : HasFDerivAt
        (fun x : SpaceForm.EuclideanAmbient n ↦ (‖x‖⁻¹ • x) i * B i j (‖x‖⁻¹ • x)) _ θv :=
      hcoord_d.mul hB_d
    rw [hmul.fderiv]
    have hinner_e : ⟪θv, EuclideanSpace.single j (1 : ℝ)⟫ = θv j := by
      rw [EuclideanSpace.inner_single_right]; simp
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      hinner_e, hu_val, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, map_sub, map_smul,
      EuclideanSpace.single]
    have hsingle : (PiLp.single 2 j (1 : ℝ) : SpaceForm.EuclideanAmbient n).ofLp i =
        if i = j then (1 : ℝ) else 0 := PiLp.single_apply 2 ℝ j 1 i
    rw [hsingle]; by_cases hij : i = j <;> simp [hij] <;> ring
  have hskew_fderiv : ∀ i j (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1),
      fderiv ℝ (B i j) ↑θ = -fderiv ℝ (B j i) ↑θ := fun i j θ ↦ by
    have hev : B i j =ᶠ[𝓝 (θ : SpaceForm.EuclideanAmbient n)] -(B j i) := by
      filter_upwards [hopen.mem_nhds (sphere_coe_ne_zero θ)] with x hx; exact hskew i j x hx
    rw [hev.fderiv_eq, fderiv_neg]
  have hpoint : ∀ θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1,
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (θ : SpaceForm.EuclideanAmbient n) i * fderiv ℝ (B i j) ↑θ (EuclideanSpace.single j 1)) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (fderiv ℝ (SpaceForm.sphereRadialExt (g i j)) ↑θ (EuclideanSpace.single j 1) -
          (n : ℝ) * g i j θ * ⟪↑θ, EuclideanSpace.single j (1 : ℝ)⟫) := fun θ ↦ by
    set θv : SpaceForm.EuclideanAmbient n := (θ : SpaceForm.EuclideanAmbient n)
    have hθ_ne : θv ≠ 0 := sphere_coe_ne_zero θ
    have hdiag : ∀ i, B i i θv = 0 := fun i ↦ by have h := hskew i i θv hθ_ne; linarith
    have h1 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (if i = j then (1 : ℝ) else 0) * B i j θv = 0 := by simp [hdiag]
    have h2 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), θv i * θv j * B i j θv = 0 :=
      sum_skew_eq_zero _ fun i j ↦ by rw [hskew i j θv hθ_ne]; ring
    have h3 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), θv i * θv j * fderiv ℝ (B i j) θv θv = 0 :=
      sum_skew_eq_zero _ fun i j ↦ by rw [hskew_fderiv i j θ]; simp; ring
    have hexpand : ∀ i j,
        fderiv ℝ (SpaceForm.sphereRadialExt (g i j)) θv (EuclideanSpace.single j 1) -
          (n : ℝ) * g i j θ * ⟪θv, EuclideanSpace.single j (1 : ℝ)⟫ =
        ((if i = j then (1 : ℝ) else 0) * B i j θv - ((n : ℝ) + 1) * (θv i * θv j * B i j θv)) +
          (θv i * fderiv ℝ (B i j) θv (EuclideanSpace.single j 1) -
          θv i * θv j * fderiv ℝ (B i j) θv θv) := fun i j ↦ by
      rw [hfderiv_g i j θ]
      have hinner_e : ⟪θv, EuclideanSpace.single j (1 : ℝ)⟫ = θv j := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [hinner_e]; simp only [g, θv]; ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, h3]; ring
  simp_rw [hpoint]
  have hint : ∀ i j : Fin (n + 1),
      Integrable (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 ↦
        fderiv ℝ (SpaceForm.sphereRadialExt (g i j)) ↑θ (EuclideanSpace.single j 1) -
          (n : ℝ) * g i j θ * ⟪↑θ, EuclideanSpace.single j (1 : ℝ)⟫)
        (volume : Measure (SpaceForm.EuclideanAmbient n)).toSphere := fun i j ↦ by
    have hmaps_s : MapsTo (Subtype.val : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → _)
        Set.univ {x | x ≠ 0} := fun θ _ ↦ sphere_coe_ne_zero θ
    have hcont1 : Continuous (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 ↦
        fderiv ℝ (SpaceForm.sphereRadialExt (g i j)) ↑θ (EuclideanSpace.single j 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
        (continuousOn_univ.mp (((hgC1 i j).continuousOn_fderiv_of_isOpen hopen le_rfl).comp
          continuous_subtype_val.continuousOn hmaps_s))
    have hcontB : Continuous (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 ↦
        B i j ↑θ) :=
      continuousOn_univ.mp ((hC1 i j).continuousOn.comp continuous_subtype_val.continuousOn hmaps_s)
    have hcont2 : Continuous (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 ↦
        (n : ℝ) * g i j θ * ⟪↑θ, EuclideanSpace.single j (1 : ℝ)⟫) :=
      (continuous_const.mul (((EuclideanSpace.proj i).continuous.comp
        continuous_subtype_val).mul hcontB)).mul (continuous_subtype_val.inner continuous_const)
    exact (hcont1.sub hcont2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum_real _ _ fun i _ ↦ integrable_finset_sum_real _ _ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finset_sum_real _ _ fun j _ ↦ hint i j]
  exact Finset.sum_eq_zero fun j _ ↦
    SpaceForm.integral_toSphere_fderiv_sub_nsmul_eq_zero (hgC1 i j) (EuclideanSpace.single j 1)

private def predAboveNe {n : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j) : Fin (n + 1) :=
  if h : (j : ℕ) < (i : ℕ) then ⟨j, by omega⟩
  else ⟨(j : ℕ) - 1, by have : (i : ℕ) ≠ (j : ℕ) := fun h' ↦ hij (Fin.ext h'); omega⟩

private lemma succAbove_predAboveNe {n : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j) :
    i.succAbove (predAboveNe i j hij) = j := by
  ext; unfold predAboveNe
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, h])]; simp
  · have : (i : ℕ) ≠ (j : ℕ) := fun h' ↦ hij (Fin.ext h')
    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp; omega

private lemma predAboveNe_succAbove {n : ℕ} (i : Fin (n + 2)) (m : Fin (n + 1)) :
    predAboveNe i (i.succAbove m) (Fin.succAbove_ne i m).symm = m :=
  Fin.succAbove_right_injective (p := i) (succAbove_predAboveNe _ _ _)

private lemma succAbove_succAbove_swap {n : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j) (r : Fin n) :
    i.succAbove ((predAboveNe i j hij).succAbove r) =
      j.succAbove ((predAboveNe j i hij.symm).succAbove r) := by
  ext; unfold predAboveNe
  have : (i : ℕ) ≠ (j : ℕ) := fun h' ↦ hij (Fin.ext h')
  split_ifs with h1 h2
  · omega
  · simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  · simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  · omega

private lemma neg_one_pow_predAboveNe_swap {n : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j) :
    ((-1 : ℝ) ^ ((i : ℕ) + (predAboveNe i j hij : ℕ))) =
      -((-1 : ℝ) ^ ((j : ℕ) + (predAboveNe j i hij.symm : ℕ))) := by
  have : (i : ℕ) ≠ (j : ℕ) := fun h' ↦ hij (Fin.ext h')
  unfold predAboveNe
  split_ifs with h1 h2
  · omega
  · have hadd : (i : ℕ) + (j : ℕ) = ((j : ℕ) + ((i : ℕ) - 1)) + 1 := by omega
    rw [hadd, pow_succ]; ring
  · have hadd : (j : ℕ) + (i : ℕ) = ((i : ℕ) + ((j : ℕ) - 1)) + 1 := by omega
    rw [hadd, pow_succ]; ring
  · omega

private lemma ambientDet_swap12 {n : ℕ} (a b c : SpaceForm.DeSitterAmbient (n + 1))
    (u : Fin n → SpaceForm.DeSitterAmbient (n + 1)) :
    ambientDet (n + 1) (Fin.cons a (Fin.cons b (Fin.cons c u))) =
      -ambientDet (n + 1) (Fin.cons a (Fin.cons c (Fin.cons b u))) := by
  let V : Fin (n + 2) → SpaceForm.DeSitterAmbient (n + 1) := Fin.cons c (Fin.cons b u)
  have h := ((ambientDet (n + 1)).curryLeft a).map_swap V (i := 0) (j := 1) Fin.zero_ne_one
  have hcomp : V ∘ Equiv.swap (0 : Fin (n + 2)) 1 = Fin.cons b (Fin.cons c u) := by
    funext k
    refine Fin.cases (by simp [V]) (Fin.cases (by simp [V]) (fun r ↦ ?_)) k
    have hne0 : r.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have hne1 : r.succ.succ ≠ (1 : Fin (n + 2)) := fun h' ↦
      Fin.succ_ne_zero r (Fin.succ_injective _ h')
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1, V, Fin.cons_succ]
  rw [hcomp] at h
  simpa [V, vecCons_eq_finCons] using h

private lemma ambientDet_swap02 {n : ℕ} (a b c : SpaceForm.DeSitterAmbient (n + 1))
    (u : Fin n → SpaceForm.DeSitterAmbient (n + 1)) :
    ambientDet (n + 1) (Fin.cons a (Fin.cons b (Fin.cons c u))) =
      -ambientDet (n + 1) (Fin.cons c (Fin.cons b (Fin.cons a u))) := by
  change det2 a b (Fin.cons c u) = -det2 c b (Fin.cons a u)
  rw [det2_swap01 a b, det2, ambientDet_swap12 b a c u, ← det2, det2_swap01 b c]
  ring

private lemma det2_update_eq_pow_cons {n : ℕ} (a b u : SpaceForm.DeSitterAmbient (n + 1))
    (f : Fin (n + 1) → SpaceForm.DeSitterAmbient (n + 1)) (m : Fin (n + 1)) :
    det2 a b (Function.update f m u) =
      ((-1 : ℝ) ^ (m : ℕ)) *
        ambientDet (n + 1) (Fin.cons a (Fin.cons b (Fin.cons u (f ∘ m.succAbove)))) := by
  have h := alternatingMap_update_eq_cons (((ambientDet (n + 1)).curryLeft a).curryLeft b) f m u
  simpa [det2, vecCons_eq_finCons] using h

private lemma snd_fderiv_dZ_symm {n : ℕ}
    {Z : SpaceForm.EuclideanAmbient (n + 1) → SpaceForm.DeSitterAmbient (n + 1)}
    (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0}) {x : SpaceForm.EuclideanAmbient (n + 1)} (hx : x ≠ 0)
    (a b : Fin (n + 2)) :
    fderiv ℝ (fun y ↦ fderiv ℝ Z y (EuclideanSpace.single b (1 : ℝ))) x
        (EuclideanSpace.single a (1 : ℝ)) =
      fderiv ℝ (fun y ↦ fderiv ℝ Z y (EuclideanSpace.single a (1 : ℝ))) x
        (EuclideanSpace.single b (1 : ℝ)) := by
  have hopen : IsOpen ({y : SpaceForm.EuclideanAmbient (n + 1) | y ≠ 0}) := isOpen_ne
  have hsymm : IsSymmSndFDerivAt ℝ Z x :=
    (hZ.contDiffAt (hopen.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    ((hZ.fderiv_of_isOpen (m := 1) hopen (by norm_num)).contDiffAt
      (hopen.mem_nhds hx)).differentiableAt (by simp)
  have h1 : ∀ c d : Fin (n + 2),
      fderiv ℝ (fun y ↦ fderiv ℝ Z y (EuclideanSpace.single d (1 : ℝ))) x
        (EuclideanSpace.single c (1 : ℝ)) =
      ((fderiv ℝ (fderiv ℝ Z) x) (EuclideanSpace.single c (1 : ℝ)))
        (EuclideanSpace.single d (1 : ℝ)) := fun c d ↦ by
    let ev := ContinuousLinearMap.apply ℝ (SpaceForm.DeSitterAmbient (n + 1))
      (EuclideanSpace.single d (1 : ℝ))
    have hcomp : HasFDerivAt (⇑ev ∘ fderiv ℝ Z) (ev.comp (fderiv ℝ (fderiv ℝ Z) x)) x :=
      ev.hasFDerivAt.comp x hfderiv_diff.hasFDerivAt
    change fderiv ℝ (⇑ev ∘ fderiv ℝ Z) x (EuclideanSpace.single c (1 : ℝ)) = _
    rw [hcomp.fderiv]; rfl
  rw [h1 a b, h1 b a]
  exact hsymm.eq (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))

private lemma sum_d2Z_cancel {n : ℕ}
    {Z : SpaceForm.EuclideanAmbient (n + 1) → SpaceForm.DeSitterAmbient (n + 1)}
    (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0}) {x : SpaceForm.EuclideanAmbient (n + 1)} (hx : x ≠ 0)
    (v₀ v₁ w : SpaceForm.DeSitterAmbient (n + 1)) (i : Fin (n + 2)) :
    ∑ m : Fin (n + 1), ((-1 : ℝ) ^ (m : ℕ)) *
      ∑ r : Fin n, ambientDet (n + 1)
        (Fin.cons v₀ (Fin.cons v₁ (Fin.cons w
          (Function.update
            (fun q : Fin n ↦ fderiv ℝ Z x (EuclideanSpace.single (i.succAbove (m.succAbove q)) 1))
            r (fderiv ℝ (fun y ↦ fderiv ℝ Z y
              (EuclideanSpace.single (i.succAbove (m.succAbove r)) 1)) x
              (EuclideanSpace.single (i.succAbove m) 1)))))) = 0 := by
  cases n with
  | zero => simp
  | succ k =>
    let dZ : Fin (k + 3) → SpaceForm.EuclideanAmbient (k + 2) → SpaceForm.DeSitterAmbient (k + 2) :=
      fun p y ↦ fderiv ℝ Z y (EuclideanSpace.single p 1)
    let A : AlternatingMap ℝ (SpaceForm.DeSitterAmbient (k + 2)) ℝ (Fin (k + 1)) :=
      (((ambientDet (k + 2)).curryLeft v₀).curryLeft v₁).curryLeft w
    have hstep : ∀ (m : Fin (k + 2)) (r : Fin (k + 1)),
        ambientDet (k + 2)
          (Fin.cons v₀ (Fin.cons v₁ (Fin.cons w
            (Function.update (fun q : Fin (k + 1) ↦ dZ (i.succAbove (m.succAbove q)) x) r
              (fderiv ℝ (dZ (i.succAbove (m.succAbove r))) x
                (EuclideanSpace.single (i.succAbove m) 1)))))) =
        ((-1 : ℝ) ^ (r : ℕ)) *
          ambientDet (k + 2)
            (Fin.cons v₀ (Fin.cons v₁ (Fin.cons w
              (Fin.cons (fderiv ℝ (dZ (i.succAbove (m.succAbove r))) x
                (EuclideanSpace.single (i.succAbove m) 1))
                (fun q : Fin k ↦
                  dZ (i.succAbove (m.succAbove (r.succAbove q))) x))))) := fun m r ↦ by
      have h := alternatingMap_update_eq_cons A
        (fun q : Fin (k + 1) ↦ dZ (i.succAbove (m.succAbove q)) x) r
        (fderiv ℝ (dZ (i.succAbove (m.succAbove r))) x (EuclideanSpace.single (i.succAbove m) 1))
      simpa [A, vecCons_eq_finCons, Function.comp_def] using h
    let F : Fin (k + 2) → Fin (k + 2) → ℝ := fun a b ↦
      if hab : a = b then 0
      else
        ((-1 : ℝ) ^ ((a : ℕ) + (predAboveNe a b hab : ℕ))) *
          ambientDet (k + 2)
            (Fin.cons v₀ (Fin.cons v₁ (Fin.cons w
              (Fin.cons (fderiv ℝ (dZ (i.succAbove b)) x (EuclideanSpace.single (i.succAbove a) 1))
                (fun q : Fin k ↦
                  dZ (i.succAbove (a.succAbove ((predAboveNe a b hab).succAbove q))) x)))))
    have hF_skew : ∀ a b, F a b = -F b a := fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simp [F]
      · have hba : b ≠ a := Ne.symm hab
        simp only [F, hab, hba, ↓reduceDIte]
        rw [neg_one_pow_predAboveNe_swap a b hab, snd_fderiv_dZ_symm hZ hx]
        have htail : (fun q : Fin k ↦
            dZ (i.succAbove (a.succAbove ((predAboveNe a b hab).succAbove q))) x) =
            (fun q : Fin k ↦
              dZ (i.succAbove (b.succAbove ((predAboveNe b a hba).succAbove q))) x) := by
          funext q; rw [succAbove_succAbove_swap a b hab q]
        rw [htail]; ring
    rw [← sum_skew_eq_zero F hF_skew]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fin.sum_univ_succAbove (F m) m]
    have hdiag : F m m = 0 := by simp [F]
    rw [hdiag, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hstep m r]
    have hne : m ≠ m.succAbove r := (Fin.succAbove_ne m r).symm
    simp only [F, hne, ↓reduceDIte, predAboveNe_succAbove, pow_add]; ring

/-- Spherical Stokes integration by parts for ambient determinants of $C^1$ fields $v_0, v_1, w$
and a $C^2$ field $Z$ on $\mathbb{R}^{n+1} \setminus \{0\}$ ($n \ge 1$). -/
theorem integral_toSphere_det2_fderiv_eq {n : ℕ} (hn : 1 ≤ n)
    {v₀ v₁ w Z : SpaceForm.EuclideanAmbient n → SpaceForm.DeSitterAmbient n}
    (hv₀ : ContDiffOn ℝ 1 v₀ {x | x ≠ 0})
    (hv₁ : ContDiffOn ℝ 1 v₁ {x | x ≠ 0})
    (hw : ContDiffOn ℝ 1 w {x | x ≠ 0})
    (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0}) :
    ∫ θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1,
        (∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
          ∑ m : Fin n, det2 (v₀ (θ : SpaceForm.EuclideanAmbient n))
            (v₁ (θ : SpaceForm.EuclideanAmbient n))
            (Function.update
              (fun r ↦ fderiv ℝ Z (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove r) 1))
              m (fderiv ℝ w (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove m) 1))))
        ∂(volume : Measure (SpaceForm.EuclideanAmbient n)).toSphere =
      (∫ θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1,
        (∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
          ∑ m : Fin n, det2 (w (θ : SpaceForm.EuclideanAmbient n))
            (v₁ (θ : SpaceForm.EuclideanAmbient n))
            (Function.update
              (fun r ↦ fderiv ℝ Z (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove r) 1))
              m (fderiv ℝ v₀ (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove m) 1))))
        ∂(volume : Measure (SpaceForm.EuclideanAmbient n)).toSphere) +
      (∫ θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1,
        (∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
          ∑ m : Fin n, det2 (v₀ (θ : SpaceForm.EuclideanAmbient n))
            (w (θ : SpaceForm.EuclideanAmbient n))
            (Function.update
              (fun r ↦ fderiv ℝ Z (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove r) 1))
              m (fderiv ℝ v₁ (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove m) 1))))
        ∂(volume : Measure (SpaceForm.EuclideanAmbient n)).toSphere) := by
  cases n with
  | zero => omega
  | succ n =>
    let hopen : IsOpen ({x : SpaceForm.EuclideanAmbient (n + 1) | x ≠ 0}) := isOpen_ne
    let e : Fin (n + 2) → SpaceForm.EuclideanAmbient (n + 1) := fun k ↦ EuclideanSpace.single k 1
    let dZ : Fin (n + 2) → SpaceForm.EuclideanAmbient (n + 1) → SpaceForm.DeSitterAmbient (n + 1) :=
      fun k x ↦ fderiv ℝ Z x (e k)
    have hdZ_C1 : ∀ k, ContDiffOn ℝ 1 (dZ k) {x | x ≠ 0} := fun k ↦ by
      let ev := ContinuousLinearMap.apply ℝ (SpaceForm.DeSitterAmbient (n + 1)) (e k)
      change ContDiffOn ℝ 1 (⇑ev ∘ fderiv ℝ Z) {x | x ≠ 0}
      exact ev.contDiff.comp_contDiffOn (hZ.fderiv_of_isOpen (m := 1) hopen (by norm_num))
    let term :
        (SpaceForm.EuclideanAmbient (n + 1) → SpaceForm.DeSitterAmbient (n + 1)) →
        (SpaceForm.EuclideanAmbient (n + 1) → SpaceForm.DeSitterAmbient (n + 1)) →
        (SpaceForm.EuclideanAmbient (n + 1) → SpaceForm.DeSitterAmbient (n + 1)) →
        Fin (n + 2) → SpaceForm.EuclideanAmbient (n + 1) → ℝ :=
      fun a b c i x ↦
        ∑ m : Fin (n + 1), det2 (a x) (b x)
          (Function.update (fun r ↦ dZ (i.succAbove r) x) m (fderiv ℝ c x (e (i.succAbove m))))
    let mkInt :
        (SpaceForm.EuclideanAmbient (n + 1) → SpaceForm.DeSitterAmbient (n + 1)) →
        (SpaceForm.EuclideanAmbient (n + 1) → SpaceForm.DeSitterAmbient (n + 1)) →
        (SpaceForm.EuclideanAmbient (n + 1) → SpaceForm.DeSitterAmbient (n + 1)) →
        Metric.sphere (0 : SpaceForm.EuclideanAmbient (n + 1)) 1 → ℝ :=
      fun a b c θ ↦
        ∑ j : Fin (n + 2), ((-1 : ℝ) ^ (j : ℕ)) *
          (θ : SpaceForm.EuclideanAmbient (n + 1)) j * term a b c j θ
    let B : Fin (n + 2) → Fin (n + 2) → SpaceForm.EuclideanAmbient (n + 1) → ℝ := fun i j x ↦
      if hij : i = j then 0
      else ((-1 : ℝ) ^ ((i : ℕ) + (predAboveNe i j hij : ℕ))) *
        ambientDet (n + 1) (Fin.cons (v₀ x) (Fin.cons (v₁ x) (Fin.cons (w x)
          (fun r : Fin n ↦ dZ (i.succAbove ((predAboveNe i j hij).succAbove r)) x))))
    have hB_skew : ∀ i j x, x ≠ 0 → B i j x = -B j i x := fun i j x _ ↦ by
      by_cases hij : i = j
      · subst hij; simp [B]
      · have hji : j ≠ i := Ne.symm hij
        simp only [B, hij, hji, ↓reduceDIte]
        rw [neg_one_pow_predAboveNe_swap i j hij]
        have htail : (fun r : Fin n ↦ dZ (i.succAbove ((predAboveNe i j hij).succAbove r)) x) =
            (fun r : Fin n ↦ dZ (j.succAbove ((predAboveNe j i hji).succAbove r)) x) := by
          funext r; rw [succAbove_succAbove_swap i j hij r]
        rw [htail]; ring
    have hB_C1 : ∀ i j, ContDiffOn ℝ 1 (B i j) {x | x ≠ 0} := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa [B] using contDiffOn_const (c := (0 : ℝ))
      · simp only [B, hij, ↓reduceDIte]
        refine contDiffOn_const.mul ?_
        let U : Fin (n + 3) → SpaceForm.EuclideanAmbient (n + 1) →
            SpaceForm.DeSitterAmbient (n + 1) :=
          Fin.cons v₀ (Fin.cons v₁ (Fin.cons w
            (fun r : Fin n ↦ dZ (i.succAbove ((predAboveNe i j hij).succAbove r)))))
        have hfun : (fun x ↦ ambientDet (n + 1) (Fin.cons (v₀ x) (Fin.cons (v₁ x) (Fin.cons (w x)
              (fun r : Fin n ↦ dZ (i.succAbove ((predAboveNe i j hij).succAbove r)) x))))) =
            (fun x ↦ ambientDet (n + 1) (fun k ↦ U k x)) := by
          funext x; congr 1; funext k
          exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl))) k
        rw [hfun]
        exact contDiffOn_ambientDet fun k ↦
          Fin.cases hv₀ (Fin.cases hv₁ (Fin.cases hw (fun _ ↦ hdZ_C1 _))) k
    have hskew_int := integral_toSphere_skew_div_eq_zero B hB_skew hB_C1
    have hpoint : ∀ (i : Fin (n + 2)) (x : SpaceForm.EuclideanAmbient (n + 1)), x ≠ 0 →
        ∑ j : Fin (n + 2), fderiv ℝ (B i j) x (e j) =
        ((-1 : ℝ) ^ (i : ℕ)) * term v₀ v₁ w i x -
        ((-1 : ℝ) ^ (i : ℕ)) * term w v₁ v₀ i x -
        ((-1 : ℝ) ^ (i : ℕ)) * term v₀ w v₁ i x := by
      intro i x hx
      rw [Fin.sum_univ_succAbove (fun j ↦ fderiv ℝ (B i j) x (e j)) i]
      have hdiag : fderiv ℝ (B i i) x (e i) = 0 := by
        have hB0 : B i i = fun _ ↦ (0 : ℝ) := by funext y; simp [B]
        rw [hB0, fderiv_fun_const]; simp
      rw [hdiag, zero_add]
      have hterm : ∀ m : Fin (n + 1),
          fderiv ℝ (B i (i.succAbove m)) x (e (i.succAbove m)) =
          ((-1 : ℝ) ^ (i : ℕ)) * det2 (v₀ x) (v₁ x)
            (Function.update (fun r ↦ dZ (i.succAbove r) x) m (fderiv ℝ w x (e (i.succAbove m)))) -
          ((-1 : ℝ) ^ (i : ℕ)) * det2 (w x) (v₁ x)
            (Function.update (fun r ↦ dZ (i.succAbove r) x) m
              (fderiv ℝ v₀ x (e (i.succAbove m)))) -
          ((-1 : ℝ) ^ (i : ℕ)) * det2 (v₀ x) (w x)
            (Function.update (fun r ↦ dZ (i.succAbove r) x) m
              (fderiv ℝ v₁ x (e (i.succAbove m)))) +
          ((-1 : ℝ) ^ (i : ℕ)) * (((-1 : ℝ) ^ (m : ℕ)) *
            ∑ r : Fin n, ambientDet (n + 1) (Fin.cons (v₀ x) (Fin.cons (v₁ x) (Fin.cons (w x)
              (Function.update (fun q : Fin n ↦ dZ (i.succAbove (m.succAbove q)) x) r
                (fderiv ℝ (dZ (i.succAbove (m.succAbove r))) x
                  (e (i.succAbove m)))))))) := fun m ↦ by
        have hne : i ≠ i.succAbove m := (Fin.succAbove_ne i m).symm
        let tail : Fin n → SpaceForm.EuclideanAmbient (n + 1) →
            SpaceForm.DeSitterAmbient (n + 1) :=
          fun r ↦ dZ (i.succAbove (m.succAbove r))
        let U : Fin (n + 3) → SpaceForm.EuclideanAmbient (n + 1) →
            SpaceForm.DeSitterAmbient (n + 1) :=
          Fin.cons v₀ (Fin.cons v₁ (Fin.cons w tail))
        have hU_diff : ∀ k : Fin (n + 3), DifferentiableAt ℝ (U k) x := fun k ↦
          Fin.cases ((hv₀.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp))
            (Fin.cases ((hv₁.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp))
              (Fin.cases ((hw.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp))
                (fun _ ↦ ((hdZ_C1 _).contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)))) k
        have hB_eq : B i (i.succAbove m) =
            fun y ↦ ((-1 : ℝ) ^ ((i : ℕ) + (m : ℕ))) * ambientDet (n + 1) (fun k ↦ U k y) := by
          funext y; simp only [B, hne, ↓reduceDIte, predAboveNe_succAbove]
          congr 2; funext k; exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl))) k
        rw [hB_eq, fderiv_const_mul ((hasFDerivAt_ambientDet
          (fun k ↦ (hU_diff k).hasFDerivAt)).differentiableAt)]
        simp only [smul_apply, smul_eq_mul]
        rw [fderiv_ambientDet_apply hU_diff, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ]
        have hUx : (fun k ↦ U k x) =
            Fin.cons (v₀ x) (Fin.cons (v₁ x) (Fin.cons (w x) (fun r ↦ tail r x))) := by
          funext k; exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl))) k
        have hU0 : U 0 = v₀ := rfl
        have hU1 : U (Fin.succ 0) = v₁ := rfl
        have hU2 : U (Fin.succ (Fin.succ 0)) = w := rfl
        have hUR : ∀ r : Fin n, U r.succ.succ.succ = tail r := fun _ ↦ rfl
        rw [hUx, hU0, hU1, hU2]
        simp_rw [hUR, update_cons_succ, Fin.update_cons_zero]
        rw [ambientDet_swap02 (fderiv ℝ v₀ x (e (i.succAbove m))) (v₁ x) (w x),
          ambientDet_swap12 (v₀ x) (fderiv ℝ v₁ x (e (i.succAbove m))) (w x)]
        have hdet2_w := det2_update_eq_pow_cons (v₀ x) (v₁ x)
          (fderiv ℝ w x (e (i.succAbove m))) (fun r ↦ dZ (i.succAbove r) x) m
        have hdet2_v0 := det2_update_eq_pow_cons (w x) (v₁ x)
          (fderiv ℝ v₀ x (e (i.succAbove m))) (fun r ↦ dZ (i.succAbove r) x) m
        have hdet2_v1 := det2_update_eq_pow_cons (v₀ x) (w x)
          (fderiv ℝ v₁ x (e (i.succAbove m))) (fun r ↦ dZ (i.succAbove r) x) m
        simp only [Function.comp_def] at hdet2_w hdet2_v0 hdet2_v1
        rw [hdet2_w, hdet2_v0, hdet2_v1, pow_add]
        have hcancel : ∀ A B C D : ℝ,
            ((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (m : ℕ)) * (-A + (-B + (C + D))) =
            ((-1 : ℝ) ^ (i : ℕ)) * (((-1 : ℝ) ^ (m : ℕ)) * C) -
            ((-1 : ℝ) ^ (i : ℕ)) * (((-1 : ℝ) ^ (m : ℕ)) * A) -
            ((-1 : ℝ) ^ (i : ℕ)) * (((-1 : ℝ) ^ (m : ℕ)) * B) +
            ((-1 : ℝ) ^ (i : ℕ)) * (((-1 : ℝ) ^ (m : ℕ)) * D) := fun _ _ _ _ ↦ by ring
        exact hcancel _ _ _ _
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_d2Z_cancel hZ hx (v₀ x) (v₁ x) (w x) i, mul_zero, add_zero]
    have hint_gen :
        ∀ {a b c : SpaceForm.EuclideanAmbient (n + 1) → SpaceForm.DeSitterAmbient (n + 1)},
          ContDiffOn ℝ 1 a {x | x ≠ 0} → ContDiffOn ℝ 1 b {x | x ≠ 0} →
          ContDiffOn ℝ 1 c {x | x ≠ 0} →
          Integrable (mkInt a b c)
            (volume : Measure (SpaceForm.EuclideanAmbient (n + 1))).toSphere :=
      fun {a b c} ha hb hc ↦ by
        have hmaps_s : MapsTo
            (Subtype.val : Metric.sphere (0 : SpaceForm.EuclideanAmbient (n + 1)) 1 → _)
            Set.univ {x | x ≠ 0} := fun θ _ ↦ sphere_coe_ne_zero θ
        have hca : Continuous (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient (n + 1)) 1 ↦
            a ↑θ) :=
          continuousOn_univ.mp (ha.continuousOn.comp continuous_subtype_val.continuousOn hmaps_s)
        have hcb : Continuous (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient (n + 1)) 1 ↦
            b ↑θ) :=
          continuousOn_univ.mp (hb.continuousOn.comp continuous_subtype_val.continuousOn hmaps_s)
        have hcdc : ∀ k : Fin (n + 2), Continuous
            (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient (n + 1)) 1 ↦
              fderiv ℝ c ↑θ (e k)) := fun k ↦
          (ContinuousLinearMap.apply ℝ _ (e k)).continuous.comp
            (continuousOn_univ.mp ((hc.continuousOn_fderiv_of_isOpen hopen le_rfl).comp
              continuous_subtype_val.continuousOn hmaps_s))
        have hcdZ : ∀ k : Fin (n + 2), Continuous
            (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient (n + 1)) 1 ↦ dZ k ↑θ) :=
          fun k ↦ continuousOn_univ.mp
            ((hdZ_C1 k).continuousOn.comp continuous_subtype_val.continuousOn hmaps_s)
        have hcont : Continuous (mkInt a b c) := by
          refine continuous_finset_sum_real _ _ fun j _ ↦
            (continuous_const.mul ((EuclideanSpace.proj j).continuous.comp
              continuous_subtype_val)).mul (continuous_finset_sum_real _ _ fun m _ ↦ ?_)
          have hpi : Continuous (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient (n + 1)) 1 ↦
              (Fin.cons (a ↑θ) (Fin.cons (b ↑θ) (Function.update
                (fun r ↦ dZ (j.succAbove r) ↑θ) m (fderiv ℝ c ↑θ (e (j.succAbove m))))) :
                Fin (n + 3) → SpaceForm.DeSitterAmbient (n + 1))) := by
            refine continuous_pi fun k ↦ Fin.cases hca (Fin.cases hcb (fun r ↦ ?_)) k
            by_cases hrm : r = m
            · subst hrm; convert hcdc (j.succAbove r) using 1; funext θ; simp
            · convert hcdZ (j.succAbove r) using 1
              funext θ; simp only [Fin.cons_succ, Function.update_of_ne hrm]
          exact (ambientDetCMM (n + 1)).cont.comp hpi
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hL_int := hint_gen hv₀ hv₁ hw; have hR0_int := hint_gen hw hv₁ hv₀
    have hR1_int := hint_gen hv₀ hw hv₁
    have hsum_eq : (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient (n + 1)) 1 ↦
        ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          (θ : SpaceForm.EuclideanAmbient (n + 1)) i * fderiv ℝ (B i j) ↑θ (e j)) =
        fun θ ↦ (mkInt v₀ v₁ w - mkInt w v₁ v₀) θ - mkInt v₀ w v₁ θ := funext fun θ ↦ by
      have hrow : ∀ i : Fin (n + 2),
          ∑ j : Fin (n + 2), (θ : SpaceForm.EuclideanAmbient (n + 1)) i *
            fderiv ℝ (B i j) ↑θ (e j) =
          ((-1 : ℝ) ^ (i : ℕ)) * (θ : SpaceForm.EuclideanAmbient (n + 1)) i * term v₀ v₁ w i θ -
          ((-1 : ℝ) ^ (i : ℕ)) * (θ : SpaceForm.EuclideanAmbient (n + 1)) i * term w v₁ v₀ i θ -
          ((-1 : ℝ) ^ (i : ℕ)) * (θ : SpaceForm.EuclideanAmbient (n + 1)) i * term v₀ w v₁ i θ :=
        fun i ↦ by rw [← Finset.mul_sum, hpoint i _ (sphere_coe_ne_zero θ)]; ring
      simp_rw [hrow, Finset.sum_sub_distrib]; rfl
    rw [hsum_eq, integral_sub (hL_int.sub hR0_int) hR1_int] at hskew_int
    rw [show ∫ θ, (mkInt v₀ v₁ w - mkInt w v₁ v₀) θ ∂volume.toSphere =
        (∫ θ, mkInt v₀ v₁ w θ ∂volume.toSphere) - ∫ θ, mkInt w v₁ v₀ θ ∂volume.toSphere from
        integral_sub hL_int hR0_int] at hskew_int
    change ∫ θ, mkInt v₀ v₁ w θ ∂volume.toSphere =
      (∫ θ, mkInt w v₁ v₀ θ ∂volume.toSphere) + ∫ θ, mkInt v₀ w v₁ θ ∂volume.toSphere
    linarith

end PaperLib.SpaceForm
