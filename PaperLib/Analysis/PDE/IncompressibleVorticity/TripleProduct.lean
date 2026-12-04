module

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Dimensional Triple Product Trace Identities and Adjoint Transport

Algebraic, bilinear, and Fréchet/Gâteaux calculus infrastructure for `crossProduct3D` on
`IncompressibleNavierStokes.Vec3`, together with the divergence bridge between
`IncompressibleNavierStokes.spatialDiv` and `TauCeti.PDE.pointwiseDiv`, the linear-map scalar
triple-product trace identity
$$
\langle A b \times c, d \rangle + \langle b \times A c, d \rangle + \langle b \times c, A d \rangle
= \mathrm{tr}(A)\,\langle b \times c, d \rangle,
$$
and the variational / adjoint transport identities along trajectories of a vector field $f$ on
$\mathbb{R}^3$.

## Main declarations

* Algebraic and bilinear cross-product API: `crossProduct3D_add_left`, `crossProduct3D_add_right`,
  `crossProduct3D_sub_left`, `crossProduct3D_sub_right`, `crossProduct3D_neg_left`,
  `crossProduct3D_neg_right`, `crossProduct3D_smul_left`, `crossProduct3D_smul_right`,
  `norm_sq_crossProduct3D`, `norm_crossProduct3D_le`, `crossProduct3DBilinear`,
  `crossProduct3DBilinear_def`, `crossProduct3DBilinear_apply`, `crossProduct3D_crossProduct3D`,
  `crossProduct3D_right_crossProduct3D`, `inner_crossProduct3D_left_self`,
  `inner_crossProduct3D_right_self`, `inner_crossProduct3D_eq_det`, `inner_crossProduct3D_cycle`,
  `inner_crossProduct3D_swap`, `inner_crossProduct3D_swap_right`, `crossProduct3D_eq_zero_iff`,
  `crossProduct3D_ne_zero_iff_linearIndependent`, `crossProduct3D_ne_zero_of_linearIndependent`,
  `inner_crossProduct3D_ne_zero_iff_linearIndependent`,
  `inner_crossProduct3D_ne_zero_of_linearIndependent`.
* Calculus API for `crossProduct3D`: `continuous_crossProduct3D`, `continuousAt_crossProduct3D`,
  `continuousWithinAt_crossProduct3D`, `hasFDerivAt_crossProduct3D`, `hasDerivAt_crossProduct3D`,
  `differentiableAt_crossProduct3D`, `contDiff_crossProduct3D`, `contDiffAt_crossProduct3D`,
  `contDiffOn_crossProduct3D`.
* Divergence bridge: `spatialDiv_vec3_eq_pointwiseDiv`.
* Scalar triple-product differential trace identities: `tripleProduct3D_linearMap_eq_trace_mul`,
  `tripleProduct3D_clm_eq_trace_mul`, `tripleProduct3D_fderiv_eq_pointwiseDiv_mul`,
  `tripleProduct3D_fderiv_eq_spatialDiv_mul`.
* Variational and adjoint cross-product transport:
  `hasDerivAt_inner_crossProduct3D_of_variational`, `hasDerivAt_exp_integral_smul_crossProduct3D`,
  `hasDerivAt_exp_integral_smul_crossProduct3D_of_continuousOn`.
* Non-vacuity witnesses: `crossProduct3D_basis_zero_one`, `inner_crossProduct3D_basis_eq_one`.
-/

public section
noncomputable section

namespace PaperLib.PDE

open ContinuousLinearMap EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace
  Matrix MeasureTheory TauCeti.PDE WithLp
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Algebraic, determinant, and bilinear API for `crossProduct3D` -/

section CrossProductAlgebra

private lemma inner_vec3_eq_dotProduct (u v : Vec3) :
    ⟪u, v⟫_ℝ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Left additivity of `crossProduct3D`. -/
theorem crossProduct3D_add_left (a₁ a₂ b : Vec3) :
    crossProduct3D (a₁ + a₂) b = crossProduct3D a₁ b + crossProduct3D a₂ b := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

/-- Right additivity of `crossProduct3D`. -/
theorem crossProduct3D_add_right (a b₁ b₂ : Vec3) :
    crossProduct3D a (b₁ + b₂) = crossProduct3D a b₁ + crossProduct3D a b₂ := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

/-- Left subtraction linearity of `crossProduct3D`. -/
theorem crossProduct3D_sub_left (a₁ a₂ b : Vec3) :
    crossProduct3D (a₁ - a₂) b = crossProduct3D a₁ b - crossProduct3D a₂ b := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

/-- Right subtraction linearity of `crossProduct3D`. -/
theorem crossProduct3D_sub_right (a b₁ b₂ : Vec3) :
    crossProduct3D a (b₁ - b₂) = crossProduct3D a b₁ - crossProduct3D a b₂ := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

/-- Left negation linearity of `crossProduct3D`. -/
@[simp]
theorem crossProduct3D_neg_left (a b : Vec3) :
    crossProduct3D (-a) b = -crossProduct3D a b := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

/-- Right negation linearity of `crossProduct3D`. -/
@[simp]
theorem crossProduct3D_neg_right (a b : Vec3) :
    crossProduct3D a (-b) = -crossProduct3D a b := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

/-- Left scalar multiplication linearity of `crossProduct3D`. -/
@[simp]
theorem crossProduct3D_smul_left (c : ℝ) (a b : Vec3) :
    crossProduct3D (c • a) b = c • crossProduct3D a b := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

/-- Right scalar multiplication linearity of `crossProduct3D`. -/
@[simp]
theorem crossProduct3D_smul_right (c : ℝ) (a b : Vec3) :
    crossProduct3D a (c • b) = c • crossProduct3D a b := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two] <;> ring

/-- Orthogonality of $a \times b$ to its left factor $a$ (inner-product left slot). -/
@[simp, grind =]
theorem inner_crossProduct3D_left_self (a b : Vec3) :
    ⟪crossProduct3D a b, a⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_crossProduct3D_left]

/-- Orthogonality of $a \times b$ to its right factor $b$ (inner-product left slot). -/
@[simp, grind =]
theorem inner_crossProduct3D_right_self (a b : Vec3) :
    ⟪crossProduct3D a b, b⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_crossProduct3D_right]

/-- **Lagrange's identity**: $\|a \times b\|^2 = \|a\|^2 \|b\|^2 - \langle a, b \rangle^2$. -/
theorem norm_sq_crossProduct3D (a b : Vec3) :
    ‖crossProduct3D a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq a,
    ← real_inner_self_eq_norm_sq b]
  simp only [inner_vec3_eq_dotProduct, crossProduct3D_def, cross_dot_cross,
    dotProduct_comm (WithLp.ofLp b) (WithLp.ofLp a)]
  ring

/-- Pointwise operator-norm bound $\|a \times b\| \le \|a\| \|b\|$. -/
theorem norm_crossProduct3D_le (a b : Vec3) :
    ‖crossProduct3D a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_crossProduct3D]
  nlinarith [sq_nonneg ⟪a, b⟫_ℝ]

/-- Continuous bilinear operator realizing `crossProduct3D` on `Vec3`. -/
@[expose] def crossProduct3DBilinear : Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3 :=
  (LinearMap.mk₂ ℝ crossProduct3D crossProduct3D_add_left crossProduct3D_smul_left
    crossProduct3D_add_right crossProduct3D_smul_right).mkContinuous₂ 1 fun a b ↦ by
    simpa [one_mul] using norm_crossProduct3D_le a b

/-- Definitional unfolding of `crossProduct3DBilinear`. -/
theorem crossProduct3DBilinear_def :
    crossProduct3DBilinear =
      (LinearMap.mk₂ ℝ crossProduct3D crossProduct3D_add_left crossProduct3D_smul_left
        crossProduct3D_add_right crossProduct3D_smul_right).mkContinuous₂ 1 fun a b ↦ by
        simpa [one_mul] using norm_crossProduct3D_le a b := rfl

/-- Evaluation of `crossProduct3DBilinear` on two vectors equals `crossProduct3D`. -/
@[simp, grind =]
theorem crossProduct3DBilinear_apply (a b : Vec3) :
    crossProduct3DBilinear a b = crossProduct3D a b := rfl

/-- **BAC–CAB vector triple product identity** (right-associated):
$a \times (b \times c) = \langle a, c \rangle b - \langle a, b \rangle c$. -/
theorem crossProduct3D_crossProduct3D (a b c : Vec3) :
    crossProduct3D a (crossProduct3D b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  ext i
  have h := congrFun
    (cross_cross_eq_smul_sub_smul' (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp c)) i
  simpa [crossProduct3D_def, inner_vec3_eq_dotProduct,
    dotProduct_comm (WithLp.ofLp b) (WithLp.ofLp a)] using h

/-- **Vector triple product identity** (left-associated):
$(a \times b) \times c = \langle a, c \rangle b - \langle b, c \rangle a$. -/
theorem crossProduct3D_right_crossProduct3D (a b c : Vec3) :
    crossProduct3D (crossProduct3D a b) c = ⟪a, c⟫_ℝ • b - ⟪b, c⟫_ℝ • a := by
  ext i
  have h := congrFun
    (cross_cross_eq_smul_sub_smul (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp c)) i
  simpa [crossProduct3D_def, inner_vec3_eq_dotProduct] using h

/-- **Determinant formula** for the scalar triple product:
$\langle a \times b, c \rangle = \det [a; b; c]$. -/
theorem inner_crossProduct3D_eq_det (a b c : Vec3) :
    ⟪crossProduct3D a b, c⟫_ℝ =
      Matrix.det (Matrix.of ![WithLp.ofLp a, WithLp.ofLp b, WithLp.ofLp c]) := by
  rw [real_inner_comm, inner_vec3_eq_dotProduct, crossProduct3D_def, WithLp.ofLp_toLp,
    triple_product_eq_det]
  rw [show Matrix.det ![c.ofLp, a.ofLp, b.ofLp] = Matrix.det (Matrix.of ![c.ofLp, a.ofLp, b.ofLp])
    from rfl, det_fin_three, det_fin_three]
  simp [Matrix.of_apply]
  ring

/-- **Cyclic symmetry** of the scalar triple product:
$\langle a \times b, c \rangle = \langle b \times c, a \rangle$. -/
theorem inner_crossProduct3D_cycle (a b c : Vec3) :
    ⟪crossProduct3D a b, c⟫_ℝ = ⟪crossProduct3D b c, a⟫_ℝ := by
  rw [real_inner_comm, inner_vec3_eq_dotProduct, crossProduct3D_def, WithLp.ofLp_toLp,
    triple_product_permutation, ← inner_vec3_eq_dotProduct, real_inner_comm]
  simp [crossProduct3D_def]

/-- Swapping the first two arguments negates the scalar triple product. -/
theorem inner_crossProduct3D_swap (a b c : Vec3) :
    ⟪crossProduct3D a b, c⟫_ℝ = -⟪crossProduct3D b a, c⟫_ℝ := by
  rw [← crossProduct3D_anticomm b a, inner_neg_left]

/-- Swapping the last two arguments negates the scalar triple product. -/
theorem inner_crossProduct3D_swap_right (a b c : Vec3) :
    ⟪crossProduct3D a b, c⟫_ℝ = -⟪crossProduct3D a c, b⟫_ℝ := by
  rw [inner_crossProduct3D_cycle, inner_crossProduct3D_swap, ← inner_crossProduct3D_cycle,
    ← crossProduct3D_anticomm, inner_neg_left, neg_neg]

/-- Two vectors in $\mathbb{R}^3$ have zero cross product if and only if one is a scalar multiple
of the other. -/
theorem crossProduct3D_eq_zero_iff (a b : Vec3) :
    crossProduct3D a b = 0 ↔ ∃ c : ℝ, a = c • b ∨ b = c • a := by
  constructor
  · intro h
    have hcr : WithLp.ofLp a ⨯₃ WithLp.ofLp b = 0 := by
      have := congrArg WithLp.ofLp h
      simpa [crossProduct3D_def] using this
    by_cases ha : a = 0
    · exact ⟨0, Or.inl (by simp [ha])⟩
    · have ha' : WithLp.ofLp a ≠ 0 := fun h0 ↦ ha (by ext i; exact congrFun h0 i)
      have hnli : ¬ LinearIndependent ℝ ![WithLp.ofLp a, WithLp.ofLp b] :=
        (crossProduct_ne_zero_iff_linearIndependent (v := WithLp.ofLp a)
          (w := WithLp.ofLp b)).not.mp (not_not.mpr hcr)
      rw [LinearIndependent.pair_iff' ha', not_forall] at hnli
      obtain ⟨c, hc⟩ := hnli
      rw [not_ne_iff] at hc
      refine ⟨c, Or.inr ?_⟩
      ext i
      simpa using congrFun hc.symm i
  · rintro ⟨c, rfl | rfl⟩ <;> simp

/-- The cross product of two vectors in $\mathbb{R}^3$ is nonzero if and only if they are linearly
independent. -/
theorem crossProduct3D_ne_zero_iff_linearIndependent (a b : Vec3) :
    crossProduct3D a b ≠ 0 ↔ LinearIndependent ℝ ![a, b] := by
  have heq : LinearIndependent ℝ ![a, b] ↔ LinearIndependent ℝ ![WithLp.ofLp a, WithLp.ofLp b] := by
    let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
    have hcomp : (fun i : Fin 2 ↦ e (![a, b] i)) = ![WithLp.ofLp a, WithLp.ofLp b] := by
      ext i j; fin_cases i <;> rfl
    rw [← hcomp]
    exact (e.toLinearMap.linearIndependent_iff e.ker).symm
  rw [heq, ← crossProduct_ne_zero_iff_linearIndependent]
  constructor
  · intro h hcr
    apply h
    ext i
    simpa [crossProduct3D_def] using congrFun hcr i
  · intro h hcr
    apply h
    have := congrArg (WithLp.toLp 2) hcr
    simpa [crossProduct3D_def] using this

/-- Linearly independent pairs in $\mathbb{R}^3$ have nonzero cross product. -/
theorem crossProduct3D_ne_zero_of_linearIndependent {a b : Vec3}
    (h : LinearIndependent ℝ ![a, b]) : crossProduct3D a b ≠ 0 :=
  (crossProduct3D_ne_zero_iff_linearIndependent a b).mpr h

/-- The scalar triple product of three vectors in $\mathbb{R}^3$ is nonzero if and only if they
are linearly independent. -/
theorem inner_crossProduct3D_ne_zero_iff_linearIndependent (a b c : Vec3) :
    ⟪crossProduct3D a b, c⟫_ℝ ≠ 0 ↔ LinearIndependent ℝ ![a, b, c] := by
  rw [inner_crossProduct3D_eq_det]
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![WithLp.ofLp a, WithLp.ofLp b, WithLp.ofLp c]
  have hrow : M.row = fun i : Fin 3 ↦ e (![a, b, c] i) := by
    ext i j; fin_cases i <;> rfl
  have hli : LinearIndependent ℝ ![a, b, c] ↔ LinearIndependent ℝ M.row := by
    rw [hrow]
    exact (e.toLinearMap.linearIndependent_iff e.ker).symm
  rw [hli, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- Linearly independent triples in $\mathbb{R}^3$ have nonzero scalar triple product. -/
theorem inner_crossProduct3D_ne_zero_of_linearIndependent {a b c : Vec3}
    (h : LinearIndependent ℝ ![a, b, c]) : ⟪crossProduct3D a b, c⟫_ℝ ≠ 0 :=
  (inner_crossProduct3D_ne_zero_iff_linearIndependent a b c).mpr h

end CrossProductAlgebra

/-! ### 2. Continuity, differentiability, and smoothness of `crossProduct3D` -/

section CrossProductCalculus

/-- Continuity of the cross product of two continuous `Vec3`-valued maps. -/
theorem continuous_crossProduct3D {X : Type*} [TopologicalSpace X] {f g : X → Vec3}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ crossProduct3D (f x) (g x) :=
  crossProduct3DBilinear.continuous₂.comp₂ hf hg

/-- Pointwise continuity of the cross product of two maps continuous at `x`. -/
theorem continuousAt_crossProduct3D {X : Type*} [TopologicalSpace X] {f g : X → Vec3}
    {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ crossProduct3D (f y) (g y)) x :=
  (continuous_crossProduct3D continuous_fst continuous_snd).continuousAt.comp (hf.prodMk hg)

/-- Continuity within a set of the cross product of two maps continuous within `s` at `x`. -/
theorem continuousWithinAt_crossProduct3D {X : Type*} [TopologicalSpace X]
    {f g : X → Vec3} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x) :
    ContinuousWithinAt (fun y ↦ crossProduct3D (f y) (g y)) s x :=
  (continuous_crossProduct3D continuous_fst continuous_snd).continuousAt.comp_continuousWithinAt
    (hf.prodMk hg)

/-- Fréchet Leibniz rule for `crossProduct3D`. -/
theorem hasFDerivAt_crossProduct3D {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : G → Vec3} {f' g' : G →L[ℝ] Vec3} {x : G}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ crossProduct3D (f y) (g y))
      (crossProduct3DBilinear.precompR G (f x) g' +
        crossProduct3DBilinear.precompL G f' (g x)) x :=
  crossProduct3DBilinear.hasFDerivAt_of_bilinear hf hg

/-- One-dimensional Leibniz rule (`HasDerivAt`) for `crossProduct3D`. -/
theorem hasDerivAt_crossProduct3D {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ crossProduct3D (f s) (g s))
      (crossProduct3D f' (g t) + crossProduct3D (f t) g') t := by
  simpa [add_comm] using (hasFDerivAt_crossProduct3D hf.hasFDerivAt hg.hasFDerivAt).hasDerivAt

/-- Differentiability of the cross product of two differentiable `Vec3`-valued maps. -/
theorem differentiableAt_crossProduct3D {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f g : G → Vec3} {x : G}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ crossProduct3D (f y) (g y)) x :=
  (hasFDerivAt_crossProduct3D hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

/-- Global $C^n$ regularity of the cross product of two $C^n$ `Vec3`-valued maps. -/
theorem contDiff_crossProduct3D {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : WithTop ℕ∞} {f g : G → Vec3} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun y ↦ crossProduct3D (f y) (g y) :=
  (crossProduct3DBilinear.contDiff.comp hf).clm_apply hg

/-- Local $C^n$ regularity at `x` of the cross product of two $C^n$ maps at `x`. -/
theorem contDiffAt_crossProduct3D {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : WithTop ℕ∞} {f g : G → Vec3} {x : G}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y ↦ crossProduct3D (f y) (g y)) x :=
  ((crossProduct3DBilinear.contDiff.contDiffAt).comp x hf).clm_apply hg

/-- $C^n$ regularity on `s` of the cross product of two $C^n$ maps on `s`. -/
theorem contDiffOn_crossProduct3D {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : WithTop ℕ∞} {f g : G → Vec3} {s : Set G}
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) :
    ContDiffOn ℝ n (fun y ↦ crossProduct3D (f y) (g y)) s :=
  (crossProduct3DBilinear.contDiff.comp_contDiffOn hf).clm_apply hg

end CrossProductCalculus

/-! ### 3. Divergence bridge and scalar triple-product trace identity -/

section TripleProductTrace

/-- At any Fréchet differentiability point $x \in \mathbb{R}^3$,
`IncompressibleNavierStokes.spatialDiv` coincides with `TauCeti.PDE.pointwiseDiv`. -/
theorem spatialDiv_vec3_eq_pointwiseDiv {w : Vec3 → Vec3} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) : spatialDiv w x = pointwiseDiv w x := by
  rw [spatialDiv_apply, pointwiseDiv_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (fun y ↦ w y i) = (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘ w := rfl
  rw [hcomp, fderiv_comp x (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt hw,
    (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).fderiv]
  simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]

private lemma vec3_eq_sum_single (v : Vec3) :
    v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

private lemma linearMap_vec3_apply_coord (A : Vec3 →ₗ[ℝ] Vec3) (v : Vec3) (i : Fin 3) :
    A v i = ∑ j : Fin 3, A (EuclideanSpace.single j 1) i * v j := by
  conv_lhs => rw [vec3_eq_sum_single v]
  simp [map_smul, Fin.sum_univ_three, mul_comm]

private lemma trace_vec3_eq_sum (A : Vec3 →ₗ[ℝ] Vec3) :
    LinearMap.trace ℝ Vec3 A = ∑ i : Fin 3, A (EuclideanSpace.single i 1) i := by
  rw [LinearMap.trace_eq_sum_inner A (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]

private lemma inner_crossProduct3D_expand (u v w : Vec3) :
    ⟪crossProduct3D u v, w⟫_ℝ =
      (u 1 * v 2 - u 2 * v 1) * w 0 +
        (u 2 * v 0 - u 0 * v 2) * w 1 +
        (u 0 * v 1 - u 1 * v 0) * w 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    crossProduct3D_apply_zero, crossProduct3D_apply_one, crossProduct3D_apply_two]
  ring

/-- **Linear-map scalar triple-product trace identity**: for every linear endomorphism
$A : \mathbb{R}^3 \to \mathbb{R}^3$ and vectors $b, c, d \in \mathbb{R}^3$,
$\langle A b \times c, d \rangle + \langle b \times A c, d \rangle + \langle b \times c, A d \rangle
= \mathrm{tr}(A)\,\langle b \times c, d \rangle$. -/
theorem tripleProduct3D_linearMap_eq_trace_mul (A : Vec3 →ₗ[ℝ] Vec3) (b c d : Vec3) :
    ⟪crossProduct3D (A b) c, d⟫_ℝ + ⟪crossProduct3D b (A c), d⟫_ℝ +
        ⟪crossProduct3D b c, A d⟫_ℝ =
      LinearMap.trace ℝ Vec3 A * ⟪crossProduct3D b c, d⟫_ℝ := by
  simp only [inner_crossProduct3D_expand]
  rw [linearMap_vec3_apply_coord A b 0, linearMap_vec3_apply_coord A b 1,
    linearMap_vec3_apply_coord A b 2, linearMap_vec3_apply_coord A c 0,
    linearMap_vec3_apply_coord A c 1, linearMap_vec3_apply_coord A c 2,
    linearMap_vec3_apply_coord A d 0, linearMap_vec3_apply_coord A d 1,
    linearMap_vec3_apply_coord A d 2, trace_vec3_eq_sum]
  simp only [Fin.sum_univ_three]
  ring

/-- Continuous-linear-map specialization of `tripleProduct3D_linearMap_eq_trace_mul`. -/
theorem tripleProduct3D_clm_eq_trace_mul (A : Vec3 →L[ℝ] Vec3) (b c d : Vec3) :
    ⟪crossProduct3D (A b) c, d⟫_ℝ + ⟪crossProduct3D b (A c), d⟫_ℝ +
        ⟪crossProduct3D b c, A d⟫_ℝ =
      LinearMap.trace ℝ Vec3 (A : Vec3 →ₗ[ℝ] Vec3) * ⟪crossProduct3D b c, d⟫_ℝ :=
  tripleProduct3D_linearMap_eq_trace_mul (A : Vec3 →ₗ[ℝ] Vec3) b c d

/-- Fréchet-derivative scalar triple-product identity in terms of `pointwiseDiv`. -/
theorem tripleProduct3D_fderiv_eq_pointwiseDiv_mul (u : Vec3 → Vec3) (x b c d : Vec3) :
    ⟪crossProduct3D (fderiv ℝ u x b) c, d⟫_ℝ + ⟪crossProduct3D b (fderiv ℝ u x c), d⟫_ℝ +
        ⟪crossProduct3D b c, fderiv ℝ u x d⟫_ℝ =
      pointwiseDiv u x * ⟪crossProduct3D b c, d⟫_ℝ := by
  rw [pointwiseDiv_apply]
  exact tripleProduct3D_clm_eq_trace_mul (fderiv ℝ u x) b c d

/-- Fréchet-derivative scalar triple-product identity in terms of `spatialDiv` at a
differentiability point. -/
theorem tripleProduct3D_fderiv_eq_spatialDiv_mul {u : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (b c d : Vec3) :
    ⟪crossProduct3D (fderiv ℝ u x b) c, d⟫_ℝ + ⟪crossProduct3D b (fderiv ℝ u x c), d⟫_ℝ +
        ⟪crossProduct3D b c, fderiv ℝ u x d⟫_ℝ =
      spatialDiv u x * ⟪crossProduct3D b c, d⟫_ℝ := by
  rw [spatialDiv_vec3_eq_pointwiseDiv hu]
  exact tripleProduct3D_fderiv_eq_pointwiseDiv_mul u x b c d

end TripleProductTrace

/-! ### 4. Variational and adjoint cross-product transport along trajectories -/

section AdjointTransport

/-- **Variational scalar triple-product derivative**: along a trajectory $x(\tau)$ of $f$,
a variational tangent $v(\tau)$ satisfying $v'(s) = Df(x(s))(v(s))$, and any differentiable curve
$z(\tau)$ with $z'(s) = z'$,
$$
\frac{d}{d\tau}\Big|_{\tau=s} \langle f(x(\tau)) \times v(\tau), z(\tau) \rangle
= (\mathrm{div}\, f)(x(s))\,\langle f(x(s)) \times v(s), z(s) \rangle
  + \langle f(x(s)) \times v(s), z' - Df(x(s))(z(s)) \rangle.
$$ -/
theorem hasDerivAt_inner_crossProduct3D_of_variational {f : Vec3 → Vec3} {x v z : ℝ → Vec3}
    {z' : Vec3} {s : ℝ} (hx : HasDerivAt x (f (x s)) s)
    (hv : HasDerivAt v (fderiv ℝ f (x s) (v s)) s) (hz : HasDerivAt z z' s)
    (hf : DifferentiableAt ℝ f (x s)) :
    HasDerivAt (fun τ ↦ ⟪crossProduct3D (f (x τ)) (v τ), z τ⟫_ℝ)
      (pointwiseDiv f (x s) * ⟪crossProduct3D (f (x s)) (v s), z s⟫_ℝ +
        ⟪crossProduct3D (f (x s)) (v s), z' - fderiv ℝ f (x s) (z s)⟫_ℝ) s := by
  have hfx : HasDerivAt (fun τ ↦ f (x τ)) (fderiv ℝ f (x s) (f (x s))) s :=
    hf.hasFDerivAt.comp_hasDerivAt s hx
  have hcross : HasDerivAt (fun τ ↦ crossProduct3D (f (x τ)) (v τ))
      (crossProduct3D (fderiv ℝ f (x s) (f (x s))) (v s) +
        crossProduct3D (f (x s)) (fderiv ℝ f (x s) (v s))) s :=
    hasDerivAt_crossProduct3D hfx hv
  have hraw := hcross.inner ℝ hz
  have htrace := tripleProduct3D_fderiv_eq_pointwiseDiv_mul f (x s) (f (x s)) (v s) (z s)
  refine hraw.congr_deriv ?_
  rw [inner_add_left, inner_sub_right]
  linarith

/-- **Adjoint cross-product transport identity**: along a trajectory $x(\tau)$ of $f$ and a
variational tangent $v(\tau)$ satisfying $v'(s) = Df(x(s))(v(s))$, weighting
$f(x(\tau)) \times v(\tau)$ by $\exp\bigl(\int_\tau^p \mathrm{div}\, f(x(\eta))\,d\eta\bigr)$
produces a vector $w(\tau)$ solving $w'(s) = - (Df(x(s)))^\dagger w(s)$. -/
theorem hasDerivAt_exp_integral_smul_crossProduct3D {f : Vec3 → Vec3} {x v : ℝ → Vec3}
    {p s : ℝ} (hx : HasDerivAt x (f (x s)) s)
    (hv : HasDerivAt v (fderiv ℝ f (x s) (v s)) s) (hf : DifferentiableAt ℝ f (x s))
    (hint : IntervalIntegrable (fun η ↦ pointwiseDiv f (x η)) volume p s)
    (hmeas : StronglyMeasurableAtFilter (fun η ↦ pointwiseDiv f (x η)) (𝓝 s))
    (hcont : ContinuousAt (fun η ↦ pointwiseDiv f (x η)) s) :
    HasDerivAt
      (fun τ ↦ Real.exp (∫ η in τ..p, pointwiseDiv f (x η)) • crossProduct3D (f (x τ)) (v τ))
      (-(ContinuousLinearMap.adjoint (fderiv ℝ f (x s))
        (Real.exp (∫ η in s..p, pointwiseDiv f (x η)) • crossProduct3D (f (x s)) (v s)))) s := by
  have hint_deriv : HasDerivAt (fun τ ↦ ∫ η in τ..p, pointwiseDiv f (x η))
      (-pointwiseDiv f (x s)) s :=
    intervalIntegral.integral_hasDerivAt_left hint.symm hmeas hcont
  have hexp : HasDerivAt (fun τ ↦ Real.exp (∫ η in τ..p, pointwiseDiv f (x η)))
      (Real.exp (∫ η in s..p, pointwiseDiv f (x η)) * (-pointwiseDiv f (x s))) s :=
    hint_deriv.exp
  have hfx : HasDerivAt (fun τ ↦ f (x τ)) (fderiv ℝ f (x s) (f (x s))) s :=
    hf.hasFDerivAt.comp_hasDerivAt s hx
  have hcross : HasDerivAt (fun τ ↦ crossProduct3D (f (x τ)) (v τ))
      (crossProduct3D (fderiv ℝ f (x s) (f (x s))) (v s) +
        crossProduct3D (f (x s)) (fderiv ℝ f (x s) (v s))) s :=
    hasDerivAt_crossProduct3D hfx hv
  have hsmul := hexp.smul hcross
  refine hsmul.congr_deriv ?_
  refine ext_inner_right ℝ fun d ↦ ?_
  have htrace := tripleProduct3D_fderiv_eq_pointwiseDiv_mul f (x s) (f (x s)) (v s) d
  rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left]
  linear_combination Real.exp (∫ η in s..p, pointwiseDiv f (x η)) * htrace

/-- Convenience form of `hasDerivAt_exp_integral_smul_crossProduct3D` when
$\eta \mapsto \mathrm{div}\, f(x(\eta))$ is continuous on an open set $U$ containing the closed
interval between $p$ and $s$. -/
theorem hasDerivAt_exp_integral_smul_crossProduct3D_of_continuousOn {f : Vec3 → Vec3}
    {x v : ℝ → Vec3} {p s : ℝ} {U : Set ℝ} (hU : IsOpen U) (hsub : Set.uIcc p s ⊆ U)
    (hx : HasDerivAt x (f (x s)) s) (hv : HasDerivAt v (fderiv ℝ f (x s) (v s)) s)
    (hf : DifferentiableAt ℝ f (x s))
    (hcont : ContinuousOn (fun η ↦ pointwiseDiv f (x η)) U) :
    HasDerivAt
      (fun τ ↦ Real.exp (∫ η in τ..p, pointwiseDiv f (x η)) • crossProduct3D (f (x τ)) (v τ))
      (-(ContinuousLinearMap.adjoint (fderiv ℝ f (x s))
        (Real.exp (∫ η in s..p, pointwiseDiv f (x η)) • crossProduct3D (f (x s)) (v s)))) s := by
  have hsU : s ∈ U := hsub Set.right_mem_uIcc
  have hint : IntervalIntegrable (fun η ↦ pointwiseDiv f (x η)) volume p s :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun η ↦ pointwiseDiv f (x η)) (𝓝 s) := by
    rw [← hU.nhdsWithin_eq hsU]
    exact hcont.stronglyMeasurableAtFilter_nhdsWithin hU.measurableSet s
  have hcont_s : ContinuousAt (fun η ↦ pointwiseDiv f (x η)) s :=
    hcont.continuousAt (hU.mem_nhds hsU)
  exact hasDerivAt_exp_integral_smul_crossProduct3D hx hv hf hint hmeas hcont_s

end AdjointTransport

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Standard right-handed basis witness: $e_0 \times e_1 = e_2$. -/
theorem crossProduct3D_basis_zero_one :
    crossProduct3D (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [crossProduct3D_apply_zero, crossProduct3D_apply_one,
    crossProduct3D_apply_two]

/-- Basis scalar triple-product witness: $\langle e_0 \times e_1, e_2 \rangle = 1$. -/
theorem inner_crossProduct3D_basis_eq_one :
    ⟪crossProduct3D (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)),
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ = 1 := by
  rw [crossProduct3D_basis_zero_one, real_inner_self_eq_norm_sq]
  simp

/-- Sharpness witness for `crossProduct3D_ne_zero_of_linearIndependent`: two nonzero parallel
vectors have vanishing cross product. -/
private theorem crossProduct3D_parallel_eq_zero_witness :
    ∃ a b : Vec3, a ≠ 0 ∧ b ≠ 0 ∧ crossProduct3D a b = 0 := by
  refine ⟨EuclideanSpace.single 0 1, (2 : ℝ) • EuclideanSpace.single 0 1, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : Vec3 ↦ v 0) h
    simp at h0
  · intro h
    have h0 := congrArg (fun v : Vec3 ↦ v 0) h
    simp at h0
  · simp

/-- Non-trivial shear-dilation witness for `tripleProduct3D_linearMap_eq_trace_mul` with
$\mathrm{tr}(A) \ne 0$ and $\langle b \times c, d \rangle \ne 0$. -/
private theorem tripleProduct3D_linearMap_shear_witness :
    ∃ A : Vec3 →ₗ[ℝ] Vec3, ∃ b c d : Vec3,
      LinearMap.trace ℝ Vec3 A ≠ 0 ∧ ⟪crossProduct3D b c, d⟫_ℝ ≠ 0 ∧
        ⟪crossProduct3D (A b) c, d⟫_ℝ + ⟪crossProduct3D b (A c), d⟫_ℝ +
            ⟪crossProduct3D b c, A d⟫_ℝ =
          LinearMap.trace ℝ Vec3 A * ⟪crossProduct3D b c, d⟫_ℝ := by
  let A : Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0 + v 1, 2 * v 1, 3 * v 2]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  let e₀ : Vec3 := EuclideanSpace.single 0 1
  let e₁ : Vec3 := EuclideanSpace.single 1 1
  let e₂ : Vec3 := EuclideanSpace.single 2 1
  have htr : LinearMap.trace ℝ Vec3 A = 6 := by
    rw [trace_vec3_eq_sum]
    simp [A, Fin.sum_univ_three]
    norm_num
  refine ⟨A, e₀, e₁, e₂, ?_, ?_, tripleProduct3D_linearMap_eq_trace_mul A e₀ e₁ e₂⟩
  · rw [htr]; norm_num
  · rw [inner_crossProduct3D_basis_eq_one]; norm_num

/-- Nonzero trace-free shear witness where the linear-map triple-product derivative vanishes
identically on a nondegenerate triple. -/
private theorem tripleProduct3D_linearMap_divFree_witness :
    ∃ A : Vec3 →ₗ[ℝ] Vec3, ∃ b c d : Vec3,
      A ≠ 0 ∧ LinearMap.trace ℝ Vec3 A = 0 ∧ ⟪crossProduct3D b c, d⟫_ℝ ≠ 0 ∧
        ⟪crossProduct3D (A b) c, d⟫_ℝ + ⟪crossProduct3D b (A c), d⟫_ℝ +
          ⟪crossProduct3D b c, A d⟫_ℝ = 0 := by
  let A : Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0 + v 1, -v 1, 0]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i <;> simp; ring }
  let e₀ : Vec3 := EuclideanSpace.single 0 1
  let e₁ : Vec3 := EuclideanSpace.single 1 1
  let e₂ : Vec3 := EuclideanSpace.single 2 1
  have hne : A ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Vec3 ↦ v 0) (DFunLike.congr_fun h e₀)
    simp [A, e₀] at h0
  have htr : LinearMap.trace ℝ Vec3 A = 0 := by
    rw [trace_vec3_eq_sum]
    simp [A, Fin.sum_univ_three]
  refine ⟨A, e₀, e₁, e₂, hne, htr, ?_, ?_⟩
  · rw [inner_crossProduct3D_basis_eq_one]; norm_num
  · rw [tripleProduct3D_linearMap_eq_trace_mul, htr, zero_mul]

/-- Concrete radial-dilation witness for `hasDerivAt_exp_integral_smul_crossProduct3D` showing
a non-constant divergence factor ($\mathrm{div}\, f = 3$) and exact cancellation to
$-(Df(x(s)))^\dagger w(s)$. -/
private theorem hasDerivAt_exp_integral_smul_crossProduct3D_witness :
    let f : Vec3 → Vec3 := fun y ↦ y
    let x : ℝ → Vec3 := fun τ ↦ Real.exp τ • EuclideanSpace.single 0 1
    let v : ℝ → Vec3 := fun τ ↦ Real.exp τ • EuclideanSpace.single 1 1
    ∀ s : ℝ, HasDerivAt
      (fun τ ↦ Real.exp (∫ η in τ..0, pointwiseDiv f (x η)) • crossProduct3D (f (x τ)) (v τ))
      (-(ContinuousLinearMap.adjoint (fderiv ℝ f (x s))
        (Real.exp (∫ η in s..0, pointwiseDiv f (x η)) • crossProduct3D (f (x s)) (v s)))) s := by
  intro f x v s
  have hf : DifferentiableAt ℝ f (x s) := differentiableAt_id
  have hx : HasDerivAt x (f (x s)) s := by
    have hexp : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
    simpa [f, x] using hexp.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hv : HasDerivAt v (fderiv ℝ f (x s) (v s)) s := by
    have hexp : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
    simpa [f, v, fderiv_fun_id] using hexp.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hdiv : ∀ η : ℝ, pointwiseDiv f (x η) = 3 := fun η ↦ by
    dsimp only [f]
    rw [← spatialDiv_vec3_eq_pointwiseDiv differentiableAt_fun_id, spatialDiv_id_vec3]
  have hcont : ContinuousOn (fun η ↦ pointwiseDiv f (x η)) Set.univ := by
    simp only [hdiv]
    exact continuousOn_const
  exact hasDerivAt_exp_integral_smul_crossProduct3D_of_continuousOn isOpen_univ
    (Set.subset_univ _) hx hv hf hcont

end Witnesses

end PaperLib.PDE
