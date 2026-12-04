module

public import PaperLib.Geometry.MetricLieGroup.QuadraticCurvature
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ExteriorSquare
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Divergence
public import TauCeti.LinearAlgebra.ExteriorPower.Bilinear

/-!
# Exterior Curvature Endomorphism, Weyl/Cotton Tensors, and Left-Invariant Bridges

Algebraic curvature endomorphism $\overline{R} \in \mathrm{End}(\Lambda^2 L)$, bivector
skew-adjoint endomorphisms $\widetilde{h} \in \mathrm{End}(L)$, algebraic Schouten, Weyl, and
Cotton tensors, algebraic second Bianchi identity, Gladunova--Rodionov--Slavskii
diagonalization under vanishing Weyl tensor, and bridges to left-invariant Riemannian metrics in
`TauCeti`.

## Main declarations

* `LieAlgebra.bivectorEndo`, `LieAlgebra.bivectorEndo_def`, `LieAlgebra.bivectorEndo_ιMulti`,
  `LieAlgebra.inner_bivectorEndo_ιMulti`, `LieAlgebra.inner_bivectorEndo_add`,
  `LieAlgebra.bivectorEndo_injective`.
* `LieAlgebra.metricCurvatureOp`, `LieAlgebra.metricCurvatureOp_def`,
  `LieAlgebra.inner_metricCurvatureOp_ιMulti`, `LieAlgebra.metricCurvatureOp_eq_iff`,
  `LieAlgebra.isSymmetric_metricCurvatureOp`, `LieAlgebra.bivectorEndo_metricCurvatureOp_ιMulti`.
* `LieAlgebra.metricSchouten`, `LieAlgebra.metricWeyl`, `LieAlgebra.derivMetricRicci`,
  `LieAlgebra.derivMetricSchouten`, `LieAlgebra.metricCotton`, `LieAlgebra.derivMetricCurvature`,
  `LieAlgebra.HasParallelMetricCurvature`, `LieAlgebra.metric_secondBianchi`,
  `LieAlgebra.metricCurvatureOp_exteriorPower_of_metricWeyl_eq_zero`.
* `CovariantDerivative.HasHarmonicWeyl`,
  `CovariantDerivative.hasHarmonicWeyl_iff_cottonTensor_eq_zero_of_finrank_eq_four`.
* `CovariantDerivative.IsLeviCivitaConnection`:
  `curvatureEndomorphism_mulInvariantVectorField_eq`,
  `derivCurvatureTensor_mulInvariantVectorField_eq`,
  `hasParallelCurvature_iff_hasParallelMetricCurvature`,
  `weylTensor_mulInvariantVectorField_eq_metricWeyl`,
  `cottonTensor_mulInvariantVectorField_eq_metricCotton`,
  `hasHarmonicWeyl_iff_metricCotton_eq_zero_of_finrank_eq_four`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace LieAlgebra

/-! ### Bivector Skew-Adjoint Endomorphisms -/

section BivectorEndo

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Alternating map underlying `LieAlgebra.bivectorEndo`. -/
def bivectorEndoAlt : W [⋀^Fin 2]→ₗ[ℝ] Module.End ℝ W where
  toFun u :=
    { toFun := fun x ↦ ⟪u 0, x⟫ • u 1 - ⟪u 1, x⟫ • u 0
      map_add' := fun x y ↦ by simp only [inner_add_right, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul] }
  map_update_add' := fun {inst} m i x y ↦ by
    cases Subsingleton.elim inst inferInstance
    refine LinearMap.ext fun z ↦ ?_
    fin_cases i <;>
      simp [Function.update_self, Function.update_of_ne, inner_add_left, add_smul, smul_add] <;>
      abel
  map_update_smul' := fun {inst} m i c x ↦ by
    cases Subsingleton.elim inst inferInstance
    refine LinearMap.ext fun z ↦ ?_
    fin_cases i <;>
      simp [Function.update_self, Function.update_of_ne, real_inner_smul_left, smul_sub,
        smul_smul] <;>
      module
  map_eq_zero_of_eq' := fun m i j h hij ↦ by
    refine LinearMap.ext fun z ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all

/-- The canonical linear map identifying a bivector $h \in \Lambda^2 W$ with a skew-adjoint
endomorphism $\widetilde{h} \in \mathrm{End}(W)$, determined on pure wedges by
$(u \wedge w)(x) = \langle u, x \rangle w - \langle w, x \rangle u$. -/
def bivectorEndo : (⋀[ℝ]^2 W) →ₗ[ℝ] Module.End ℝ W :=
  exteriorPower.alternatingMapLinearEquiv bivectorEndoAlt

/-- Definitional unfolding of `LieAlgebra.bivectorEndo`. -/
theorem bivectorEndo_def :
    (bivectorEndo : (⋀[ℝ]^2 W) →ₗ[ℝ] Module.End ℝ W) =
      exteriorPower.alternatingMapLinearEquiv bivectorEndoAlt := rfl

/-- Evaluation of `bivectorEndo` on a decomposable bivector. -/
@[simp]
theorem bivectorEndo_ιMulti (u : Fin 2 → W) (x : W) :
    bivectorEndo (exteriorPower.ιMulti ℝ 2 u) x = ⟪u 0, x⟫ • u 1 - ⟪u 1, x⟫ • u 0 := by
  simp [bivectorEndo, bivectorEndoAlt]

/-- Pairing `bivectorEndo h` against a decomposable bivector recovers the inner product on
$\Lambda^2 W$: $\langle \widetilde{h}(u_0), u_1 \rangle = \langle h, u_0 \wedge u_1 \rangle$. -/
theorem inner_bivectorEndo_ιMulti [FiniteDimensional ℝ W] (h : ⋀[ℝ]^2 W) (u : Fin 2 → W) :
    ⟪bivectorEndo h (u 0), u 1⟫ = ⟪h, exteriorPower.ιMulti ℝ 2 u⟫ := by
  let lhs : (⋀[ℝ]^2 W) →ₗ[ℝ] ℝ :=
    { toFun := fun ξ ↦ ⟪bivectorEndo ξ (u 0), u 1⟫
      map_add' := fun ξ η ↦ by simp [inner_add_left]
      map_smul' := fun c ξ ↦ by simp [real_inner_smul_left] }
  let rhs : (⋀[ℝ]^2 W) →ₗ[ℝ] ℝ :=
    { toFun := fun ξ ↦ ⟪ξ, exteriorPower.ιMulti ℝ 2 u⟫
      map_add' := fun ξ η ↦ inner_add_left _ _ _
      map_smul' := fun c ξ ↦ real_inner_smul_left _ _ _ }
  have heq : lhs = rhs := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk,
      bivectorEndo_ιMulti, inner_sub_left, real_inner_smul_left,
      exteriorPower.inner_ιMulti_ιMulti, Matrix.det_fin_two, Matrix.of_apply]
  exact LinearMap.congr_fun heq h

/-- Skew-adjointness of `bivectorEndo h`:
$\langle \widetilde{h}(x), y \rangle + \langle x, \widetilde{h}(y) \rangle = 0$. -/
theorem inner_bivectorEndo_add [FiniteDimensional ℝ W] (h : ⋀[ℝ]^2 W) (x y : W) :
    ⟪bivectorEndo h x, y⟫ + ⟪x, bivectorEndo h y⟫ = 0 := by
  have hswap : exteriorPower.ιMulti ℝ 2 ![y, x] = -exteriorPower.ιMulti ℝ 2 ![x, y] := by
    simpa using (exteriorPower.ιMulti ℝ 2).map_swap ![x, y] (by decide : (0 : Fin 2) ≠ 1)
  have h1 : ⟪bivectorEndo h x, y⟫ = ⟪h, exteriorPower.ιMulti ℝ 2 ![x, y]⟫ :=
    inner_bivectorEndo_ιMulti h ![x, y]
  have h2 : ⟪x, bivectorEndo h y⟫ = ⟪h, exteriorPower.ιMulti ℝ 2 ![y, x]⟫ := by
    rw [real_inner_comm]
    exact inner_bivectorEndo_ιMulti h ![y, x]
  rw [h1, h2, hswap, inner_neg_right, add_neg_cancel]

/-- Injectivity of `bivectorEndo` on finite-dimensional real inner product spaces. -/
theorem bivectorEndo_injective [FiniteDimensional ℝ W] :
    Function.Injective (bivectorEndo (W := W)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro h hh
  rw [LinearMap.mem_ker] at hh
  apply (InnerProductSpace.toDual ℝ (⋀[ℝ]^2 W)).injective
  apply ContinuousLinearMap.coe_injective
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro u
  simp only [LinearMap.compAlternatingMap_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.toDual_apply_apply, map_zero, zero_apply]
  have h1 : ⟪bivectorEndo h (u 0), u 1⟫ = (0 : ℝ) := by simp [hh]
  exact (inner_bivectorEndo_ιMulti h u).symm.trans h1

end BivectorEndo

/-! ### Algebraic Curvature Endomorphism on $\Lambda^2 L$ -/

section ExteriorCurvatureOp

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- Quadrilinear $(0, 4)$ Riemann curvature tensor bundled as a multilinear map. -/
def metricRiemann4Quad : L →ₗ[ℝ] L →ₗ[ℝ] L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ LinearMap.mk₂ ℝ (fun Z W ↦ metricRiemann4 X Y Z W)
      (metricRiemann4_add_third X Y) (fun c Z W ↦ metricRiemann4_smul_third c X Y Z W)
      (metricRiemann4_add_fourth X Y) (fun c Z W ↦ metricRiemann4_smul_fourth c X Y Z W))
    (fun X₁ X₂ Y ↦ by ext Z W; exact metricRiemann4_add_first X₁ X₂ Y Z W)
    (fun c X Y ↦ by ext Z W; exact metricRiemann4_smul_first c X Y Z W)
    (fun X Y₁ Y₂ ↦ by ext Z W; exact metricRiemann4_add_second X Y₁ Y₂ Z W)
    (fun c X Y ↦ by ext Z W; exact metricRiemann4_smul_second c X Y Z W)

/-- Symmetric bilinear form on $\Lambda^2 L$ representing the algebraic curvature operator. -/
def exteriorCurvatureForm :
    LinearMap.BilinForm ℝ (⋀[ℝ]^2 L) :=
  -(metricRiemann4Quad (L := L)).exteriorSquareBilinear
    (fun X Z W ↦ metricRiemann4_self_left X Z W)
    (fun X Y ↦ show (metricRiemann4Quad (L := L) X Y).IsAlt from
      fun Z ↦ metricRiemann4_self_right X Y Z)

/-- The algebraic curvature endomorphism $\overline{R} \in \mathrm{End}(\Lambda^2 L)$ characterized
by $\langle \overline{R}(u \wedge v), w \wedge z \rangle = \langle R(u, v) z, w \rangle$. -/
def metricCurvatureOp : Module.End ℝ (⋀[ℝ]^2 L) :=
  (InnerProductSpace.toDual ℝ (⋀[ℝ]^2 L)).symm.toLinearEquiv.toLinearMap ∘ₗ
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ exteriorCurvatureForm)

/-- Definitional unfolding of `LieAlgebra.metricCurvatureOp`. -/
theorem metricCurvatureOp_def :
    (metricCurvatureOp : Module.End ℝ (⋀[ℝ]^2 L)) =
      (InnerProductSpace.toDual ℝ (⋀[ℝ]^2 L)).symm.toLinearEquiv.toLinearMap ∘ₗ
        (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ exteriorCurvatureForm) := rfl

private theorem inner_metricCurvatureOp (a b : ⋀[ℝ]^2 L) :
    ⟪metricCurvatureOp a, b⟫ = exteriorCurvatureForm a b := by
  simp [metricCurvatureOp, InnerProductSpace.toDual_symm_apply]

/-- Evaluation of `metricCurvatureOp` paired against pure wedges. -/
@[simp]
theorem inner_metricCurvatureOp_ιMulti (u v : Fin 2 → L) :
    ⟪metricCurvatureOp (exteriorPower.ιMulti ℝ 2 u), exteriorPower.ιMulti ℝ 2 v⟫ =
      ⟪metricCurvature (u 0) (u 1) (v 1), v 0⟫ := by
  rw [inner_metricCurvatureOp]
  simp only [exteriorCurvatureForm, LinearMap.neg_apply,
    LinearMap.exteriorSquareBilinear_ιMulti_ιMulti, metricRiemann4Quad, LinearMap.mk₂_apply]
  rw [metricRiemann4_swap_right, neg_neg, metricRiemann4_def]

/-- Characterization of `metricCurvatureOp` by its inner products on pure wedges. -/
theorem metricCurvatureOp_eq_iff (A : Module.End ℝ (⋀[ℝ]^2 L)) :
    metricCurvatureOp = A ↔
      ∀ u v : Fin 2 → L,
        ⟪A (exteriorPower.ιMulti ℝ 2 u), exteriorPower.ιMulti ℝ 2 v⟫ =
          ⟪metricCurvature (u 0) (u 1) (v 1), v 0⟫ := by
  refine ⟨by rintro rfl u v; exact inner_metricCurvatureOp_ιMulti u v, fun h ↦ ?_⟩
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro u
  apply (InnerProductSpace.toDual ℝ (⋀[ℝ]^2 L)).injective
  apply ContinuousLinearMap.coe_injective
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simpa using (inner_metricCurvatureOp_ιMulti u v).trans (h u v).symm

/-- Symmetry of the algebraic curvature endomorphism $\overline{R}$ on $\Lambda^2 L$. -/
theorem isSymmetric_metricCurvatureOp : (metricCurvatureOp (L := L)).IsSymmetric := by
  have hflip : (exteriorCurvatureForm (L := L)).flip = exteriorCurvatureForm := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    simp only [LinearMap.BilinForm.flip, LinearMap.BilinForm.flip_apply,
      exteriorCurvatureForm, LinearMap.neg_apply]
    exact congrArg Neg.neg (LinearMap.congr_fun₂
      (LinearMap.flip_exteriorSquareBilinear _ _ _
        (fun x y z w ↦ metricRiemann4_swap_pairs x y z w)) a b)
  intro a b
  rw [real_inner_comm (metricCurvatureOp b) a, inner_metricCurvatureOp, inner_metricCurvatureOp]
  exact (LinearMap.congr_fun₂ hflip a b).symm

/-- Under the bivector-to-endomorphism identification, $\overline{R}(u \wedge v)$ corresponds to
$-R(u, v)$. -/
theorem bivectorEndo_metricCurvatureOp_ιMulti (u : Fin 2 → L) (x : L) :
    bivectorEndo (metricCurvatureOp (exteriorPower.ιMulti ℝ 2 u)) x =
      -metricCurvature (u 0) (u 1) x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  have h1 := inner_bivectorEndo_ιMulti (metricCurvatureOp (exteriorPower.ιMulti ℝ 2 u)) ![x, y]
  have h2 := inner_metricCurvatureOp_ιMulti u ![x, y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  rw [h1, h2, inner_metricCurvature_swap_right, inner_neg_left]

end ExteriorCurvatureOp

/-! ### Algebraic Schouten, Weyl, Cotton Tensors, and Second Bianchi Identity -/

section WeylCottonBianchi

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- The algebraic Schouten bilinear form
$P = \frac{1}{n - 2}\left(\mathrm{Ric} - \frac{\mathrm{Scal}}{2(n - 1)} g\right)$ of a
finite-dimensional real metric Lie algebra. -/
def metricSchouten : LinearMap.BilinForm ℝ L :=
  ((Module.finrank ℝ L : ℝ) - 2)⁻¹ •
    (metricRicciBilin - (metricScalarCurv L / (2 * ((Module.finrank ℝ L : ℝ) - 1))) • innerₗ L)

/-- Definitional unfolding of `LieAlgebra.metricSchouten`. -/
theorem metricSchouten_def :
    (metricSchouten : LinearMap.BilinForm ℝ L) =
      ((Module.finrank ℝ L : ℝ) - 2)⁻¹ •
        (metricRicciBilin -
          (metricScalarCurv L / (2 * ((Module.finrank ℝ L : ℝ) - 1))) • innerₗ L) :=
  rfl

/-- Evaluation of `metricSchouten`. -/
theorem metricSchouten_apply (u v : L) :
    metricSchouten u v =
      ((Module.finrank ℝ L : ℝ) - 2)⁻¹ *
        (metricRicci u v - metricScalarCurv L / (2 * ((Module.finrank ℝ L : ℝ) - 1)) * ⟪u, v⟫) := by
  simp [metricSchouten_def]

/-- Symmetry of `metricSchouten`. -/
theorem metricSchouten_symm (u v : L) : metricSchouten u v = metricSchouten v u := by
  rw [metricSchouten_apply, metricSchouten_apply, metricRicci_symm, real_inner_comm]

/-- The algebraic Weyl $(0, 4)$ curvature tensor $W = \mathrm{Rm} - P \odot g$. -/
def metricWeyl (u v w z : L) : ℝ :=
  metricRiemann4 u v w z - LinearMap.BilinForm.kulkarniNomizu metricSchouten (innerₗ L) u v w z

/-- Definitional unfolding of `LieAlgebra.metricWeyl`. -/
theorem metricWeyl_def (u v w z : L) :
    metricWeyl u v w z =
      metricRiemann4 u v w z -
        LinearMap.BilinForm.kulkarniNomizu metricSchouten (innerₗ L) u v w z :=
  rfl

/-- Algebraic covariant derivative of the left-invariant Ricci tensor along `d`:
$(\nabla_d \mathrm{Ric})(u, v) = -\mathrm{Ric}(\nabla_d u, v) - \mathrm{Ric}(u, \nabla_d v)$. -/
def derivMetricRicci (d u v : L) : ℝ :=
  -metricRicci (metricLeviCivita d u) v - metricRicci u (metricLeviCivita d v)

/-- Definitional unfolding of `LieAlgebra.derivMetricRicci`. -/
theorem derivMetricRicci_def (d u v : L) :
    derivMetricRicci d u v =
      -metricRicci (metricLeviCivita d u) v - metricRicci u (metricLeviCivita d v) := rfl

/-- Algebraic covariant derivative of the left-invariant Schouten tensor along `d`:
$(\nabla_d P)(u, v) = \frac{1}{n - 2} (\nabla_d \mathrm{Ric})(u, v)$. -/
def derivMetricSchouten (u v d : L) : ℝ :=
  ((Module.finrank ℝ L : ℝ) - 2)⁻¹ * derivMetricRicci d u v

/-- Definitional unfolding of `LieAlgebra.derivMetricSchouten`. -/
theorem derivMetricSchouten_def (u v d : L) :
    derivMetricSchouten u v d = ((Module.finrank ℝ L : ℝ) - 2)⁻¹ * derivMetricRicci d u v := rfl

/-- The algebraic Cotton $(0, 3)$ tensor
$C(u, v, w) = (\nabla_w P)(u, v) - (\nabla_v P)(u, w)$ of a finite-dimensional real metric Lie
algebra. -/
def metricCotton (u v w : L) : ℝ :=
  derivMetricSchouten u v w - derivMetricSchouten u w v

/-- Definitional unfolding of `LieAlgebra.metricCotton`. -/
theorem metricCotton_def (u v w : L) :
    metricCotton u v w = derivMetricSchouten u v w - derivMetricSchouten u w v := rfl

/-- Antisymmetry of `metricCotton` in the last two arguments. -/
theorem metricCotton_antisymm_last (u v w : L) : metricCotton u v w = -metricCotton u w v := by
  rw [metricCotton_def, metricCotton_def]; ring

/-- Algebraic covariant derivative of the left-invariant curvature tensor along `d`:
$(\nabla_d R)(u, v) w = \nabla_d (R(u, v) w) - R(\nabla_d u, v) w - R(u, \nabla_d v) w -
R(u, v)(\nabla_d w)$. -/
def derivMetricCurvature (d u v w : L) : L :=
  metricLeviCivita d (metricCurvature u v w) -
    metricCurvature (metricLeviCivita d u) v w -
    metricCurvature u (metricLeviCivita d v) w -
    metricCurvature u v (metricLeviCivita d w)

/-- Definitional unfolding of `LieAlgebra.derivMetricCurvature`. -/
theorem derivMetricCurvature_def (d u v w : L) :
    derivMetricCurvature d u v w =
      metricLeviCivita d (metricCurvature u v w) -
        metricCurvature (metricLeviCivita d u) v w -
        metricCurvature u (metricLeviCivita d v) w -
        metricCurvature u v (metricLeviCivita d w) := rfl

/-- Algebraic local symmetry predicate $\nabla R = 0$ on a finite-dimensional real metric Lie
algebra. -/
def HasParallelMetricCurvature : Prop :=
  ∀ d u v w : L, derivMetricCurvature d u v w = 0

/-- Characterization of `LieAlgebra.HasParallelMetricCurvature` by the Leibniz rule. -/
theorem hasParallelMetricCurvature_iff :
    HasParallelMetricCurvature (L := L) ↔
      ∀ d u v w : L,
        metricLeviCivita d (metricCurvature u v w) =
          metricCurvature (metricLeviCivita d u) v w +
            metricCurvature u (metricLeviCivita d v) w +
            metricCurvature u v (metricLeviCivita d w) := by
  refine ⟨fun h d u v w ↦ ?_, fun h d u v w ↦ ?_⟩
  · have hd := h d u v w
    rw [derivMetricCurvature_def] at hd
    rw [← sub_eq_zero, ← hd]
    abel
  · rw [derivMetricCurvature_def, h d u v w]
    abel

/-- Parallel curvature implies vanishing algebraic Cotton tensor (`metricCotton = 0`). -/
theorem HasParallelMetricCurvature.metricCotton_eq_zero
    (h : HasParallelMetricCurvature (L := L)) (u v w : L) :
    metricCotton u v w = 0 := by
  have hRic (d a c : L) : derivMetricRicci d a c = 0 := by
    let b := stdOrthonormalBasis ℝ L
    rw [derivMetricRicci_def, metricRicci_eq_sum_inner b, metricRicci_eq_sum_inner b]
    have htr : ∑ i, ⟪metricLeviCivita d (b i), metricCurvature (b i) a c⟫ +
        ∑ i, ⟪b i, metricCurvature (metricLeviCivita d (b i)) a c⟫ = 0 := by
      have hskew (j k : _) :
          ⟪metricLeviCivita d (b j), b k⟫ = -⟪b j, metricLeviCivita d (b k)⟫ := by
        linarith [inner_metricLeviCivita_add d (b j) (b k)]
      calc
        ∑ i, ⟪metricLeviCivita d (b i), metricCurvature (b i) a c⟫ +
            ∑ i, ⟪b i, metricCurvature (metricLeviCivita d (b i)) a c⟫
            = ∑ i, ∑ k, ⟪metricLeviCivita d (b i), b k⟫ * ⟪b k, metricCurvature (b i) a c⟫ +
              ∑ k, ∑ i, ⟪b k, metricCurvature (b i) a c⟫ * ⟪b i, metricLeviCivita d (b k)⟫ := by
              congr 1
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                conv_lhs => rw [← b.sum_repr' (metricCurvature (b i) a c)]
                simp [inner_sum, real_inner_smul_right, mul_comm]
              · have hcurv0 : metricCurvature (0 : L) a c = 0 := by
                  simpa using metricCurvature_smul_first (0 : ℝ) (0 : L) a c
                have hcurv_sum (f : Fin (Module.finrank ℝ L) → L) :
                    metricCurvature (∑ i, f i) a c = ∑ i, metricCurvature (f i) a c := by
                  refine Finset.univ.induction_on ?_ ?_
                  · simp [hcurv0]
                  · intro x s hx ih
                    rw [Finset.sum_insert hx, Finset.sum_insert hx, metricCurvature_add_first, ih]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                conv_lhs =>
                  rw [← b.sum_repr' (metricLeviCivita d (b k)), hcurv_sum]
                simp [inner_sum, metricCurvature_smul_first, real_inner_smul_right, mul_comm]
        _ = 0 := by
              rw [Finset.sum_comm]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              rw [hskew i k]; ring
    have hcomp :
        ∑ i, ⟪metricLeviCivita d (b i), metricCurvature (b i) a c⟫ +
          ∑ i, ⟪b i, metricLeviCivita d (metricCurvature (b i) a c)⟫ = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦
        inner_metricLeviCivita_add d (b i) (metricCurvature (b i) a c)
    have hexpand :
        ∑ i, ⟪b i, metricLeviCivita d (metricCurvature (b i) a c)⟫ =
          ∑ i, ⟪b i, metricCurvature (metricLeviCivita d (b i)) a c⟫ +
            ∑ i, ⟪b i, metricCurvature (b i) (metricLeviCivita d a) c⟫ +
            ∑ i, ⟪b i, metricCurvature (b i) a (metricLeviCivita d c)⟫ := by
      simp_rw [← Finset.sum_add_distrib, ← inner_add_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hi := h d (b i) a c
      rw [derivMetricCurvature_def] at hi
      rw [← sub_eq_zero, ← hi]
      abel
    linarith
  simp only [metricCotton_def, derivMetricSchouten_def, hRic, mul_zero, sub_self]

/-- **Algebraic second Bianchi identity** on any finite-dimensional real metric Lie algebra:
$(\nabla_d R)(u, v) w + (\nabla_u R)(v, d) w + (\nabla_v R)(d, u) w = 0$. -/
theorem metric_secondBianchi (d u v w : L) :
    derivMetricCurvature d u v w + derivMetricCurvature u v d w +
      derivMetricCurvature v d u w = 0 := by
  have htor (a b c : L) :
      metricCurvature (metricLeviCivita a b) c w - metricCurvature (metricLeviCivita b a) c w =
        metricCurvature ⁅a, b⁆ c w := by
    have hneg : -metricCurvature (metricLeviCivita b a) c w =
        metricCurvature (-metricLeviCivita b a) c w := by
      simpa using (metricCurvature_smul_first (-1 : ℝ) (metricLeviCivita b a) c w).symm
    rw [sub_eq_add_neg, hneg, ← metricCurvature_add_first, ← sub_eq_add_neg,
      metricLeviCivita_sub_swap]
  have hbr (a b c : L) : metricCurvature ⁅a, b⁆ c w = -metricCurvature ⁅b, a⁆ c w := by
    rw [← lie_skew a b, ← neg_one_smul ℝ ⁅b, a⁆, metricCurvature_smul_first]
    simp
  have hexp (a b c : L) :
      derivMetricCurvature a b c w =
        metricLeviCivita a (metricCurvature b c w) - metricCurvature b c (metricLeviCivita a w) -
          metricCurvature ⁅a, b⁆ c w + metricCurvature ⁅a, c⁆ b w -
          metricCurvature (metricLeviCivita b a) c w +
          metricCurvature (metricLeviCivita c a) b w := by
    have h1 := htor a b c
    have h2 := htor a c b
    rw [derivMetricCurvature_def, metricCurvature_swap b (metricLeviCivita a c), ← h1, ← h2]
    abel
  have hsum :
      derivMetricCurvature d u v w + derivMetricCurvature u v d w +
        derivMetricCurvature v d u w +
        (metricCurvature ⁅u, v⁆ d w + metricCurvature ⁅v, d⁆ u w +
          metricCurvature ⁅d, u⁆ v w) =
      (metricLeviCivita d (metricCurvature u v w) - metricCurvature u v (metricLeviCivita d w)) +
      (metricLeviCivita u (metricCurvature v d w) - metricCurvature v d (metricLeviCivita u w)) +
      (metricLeviCivita v (metricCurvature d u w) -
        metricCurvature d u (metricLeviCivita v w)) := by
    have h1 := hexp d u v
    have h2 := hexp u v d
    have h3 := hexp v d u
    have ht1 := htor d u v
    have ht2 := htor u v d
    have ht3 := htor v d u
    have hb1 := hbr d v u
    have hb2 := hbr u d v
    have hb3 := hbr v u d
    calc
      derivMetricCurvature d u v w + derivMetricCurvature u v d w +
          derivMetricCurvature v d u w +
          (metricCurvature ⁅u, v⁆ d w + metricCurvature ⁅v, d⁆ u w +
            metricCurvature ⁅d, u⁆ v w)
          = (metricLeviCivita d (metricCurvature u v w) -
              metricCurvature u v (metricLeviCivita d w)) +
            (metricLeviCivita u (metricCurvature v d w) -
              metricCurvature v d (metricLeviCivita u w)) +
            (metricLeviCivita v (metricCurvature d u w) -
              metricCurvature d u (metricLeviCivita v w)) +
            ((metricCurvature (metricLeviCivita d u) v w -
              metricCurvature (metricLeviCivita u d) v w) - metricCurvature ⁅d, u⁆ v w) +
            ((metricCurvature (metricLeviCivita u v) d w -
              metricCurvature (metricLeviCivita v u) d w) - metricCurvature ⁅u, v⁆ d w) +
            ((metricCurvature (metricLeviCivita v d) u w -
              metricCurvature (metricLeviCivita d v) u w) - metricCurvature ⁅v, d⁆ u w) +
            (metricCurvature ⁅d, v⁆ u w + metricCurvature ⁅v, d⁆ u w) +
            (metricCurvature ⁅u, d⁆ v w + metricCurvature ⁅d, u⁆ v w) +
            (metricCurvature ⁅v, u⁆ d w + metricCurvature ⁅u, v⁆ d w) := by
            rw [h1, h2, h3]; abel
      _ = (metricLeviCivita d (metricCurvature u v w) -
            metricCurvature u v (metricLeviCivita d w)) +
          (metricLeviCivita u (metricCurvature v d w) -
            metricCurvature v d (metricLeviCivita u w)) +
          (metricLeviCivita v (metricCurvature d u w) -
            metricCurvature d u (metricLeviCivita v w)) := by
            rw [ht1, ht2, ht3, hb1, hb2, hb3]; abel
  have hjac :
      metricCurvature ⁅u, v⁆ d w + metricCurvature ⁅v, d⁆ u w + metricCurvature ⁅d, u⁆ v w =
        -(metricLeviCivita ⁅⁅u, v⁆, d⁆ w + metricLeviCivita ⁅⁅v, d⁆, u⁆ w +
          metricLeviCivita ⁅⁅d, u⁆, v⁆ w) +
          (metricLeviCivita ⁅u, v⁆ (metricLeviCivita d w) -
            metricLeviCivita d (metricLeviCivita ⁅u, v⁆ w)) +
          (metricLeviCivita ⁅v, d⁆ (metricLeviCivita u w) -
            metricLeviCivita u (metricLeviCivita ⁅v, d⁆ w)) +
          (metricLeviCivita ⁅d, u⁆ (metricLeviCivita v w) -
            metricLeviCivita v (metricLeviCivita ⁅d, u⁆ w)) := by
    simp only [metricCurvature_def]; abel
  have hjac0 :
      metricLeviCivita ⁅⁅u, v⁆, d⁆ w + metricLeviCivita ⁅⁅v, d⁆, u⁆ w +
        metricLeviCivita ⁅⁅d, u⁆, v⁆ w = 0 := by
    rw [← metricLeviCivita_add_left, ← metricLeviCivita_add_left,
      ← lie_skew ⁅u, v⁆ d, ← lie_skew ⁅v, d⁆ u, ← lie_skew ⁅d, u⁆ v]
    have hj := lie_jacobi d u v
    have hrew : -⁅d, ⁅u, v⁆⁆ + -⁅u, ⁅v, d⁆⁆ + -⁅v, ⁅d, u⁆⁆ =
        -(⁅d, ⁅u, v⁆⁆ + ⁅u, ⁅v, d⁆⁆ + ⁅v, ⁅d, u⁆⁆) := by abel
    rw [hrew, hj, neg_zero, metricLeviCivita_zero_left]
  rw [hjac0, neg_zero, zero_add] at hjac
  have hcancel :
      (metricLeviCivita d (metricCurvature u v w) - metricCurvature u v (metricLeviCivita d w)) +
      (metricLeviCivita u (metricCurvature v d w) - metricCurvature v d (metricLeviCivita u w)) +
      (metricLeviCivita v (metricCurvature d u w) - metricCurvature d u (metricLeviCivita v w)) =
      (metricLeviCivita ⁅u, v⁆ (metricLeviCivita d w) -
        metricLeviCivita d (metricLeviCivita ⁅u, v⁆ w)) +
      (metricLeviCivita ⁅v, d⁆ (metricLeviCivita u w) -
        metricLeviCivita u (metricLeviCivita ⁅v, d⁆ w)) +
      (metricLeviCivita ⁅d, u⁆ (metricLeviCivita v w) -
        metricLeviCivita v (metricLeviCivita ⁅d, u⁆ w)) := by
    simp only [metricCurvature_def, metricLeviCivita_sub_right]; abel
  calc
    derivMetricCurvature d u v w + derivMetricCurvature u v d w +
        derivMetricCurvature v d u w
        = (derivMetricCurvature d u v w + derivMetricCurvature u v d w +
            derivMetricCurvature v d u w +
            (metricCurvature ⁅u, v⁆ d w + metricCurvature ⁅v, d⁆ u w +
              metricCurvature ⁅d, u⁆ v w)) -
          (metricCurvature ⁅u, v⁆ d w + metricCurvature ⁅v, d⁆ u w +
            metricCurvature ⁅d, u⁆ v w) := by abel
    _ = 0 := by rw [hsum, hjac, hcancel, sub_self]

/-! ### Gladunova--Rodionov--Slavskii Diagonalization under Vanishing Weyl Tensor -/

/-- **Gladunova--Rodionov--Slavskii diagonalization theorem.** If a finite-dimensional real metric
Lie algebra of dimension at least $3$ has vanishing algebraic Weyl tensor ($W = 0$) and
$(e_i)$ is an orthonormal basis diagonalizing the Ricci tensor, then $(e_i \wedge e_j)_{i < j}$
is an orthonormal eigenbasis of $\overline{R}$ with eigenvalues $K(e_i, e_j)$. -/
theorem metricCurvatureOp_exteriorPower_of_metricWeyl_eq_zero
    (hdim : 3 ≤ Module.finrank ℝ L)
    (hW : ∀ u v w z : L, metricWeyl u v w z = 0)
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (e : OrthonormalBasis ι ℝ L)
    (hRic : ∀ i j : ι, i ≠ j → metricRicci (e i) (e j) = 0)
    (p : Set.powersetCard ι 2) :
    let i := (Set.powersetCard.ofFinEmbEquiv.symm p) 0
    let j := (Set.powersetCard.ofFinEmbEquiv.symm p) 1
    metricCurvatureOp (e.exteriorPower 2 p) =
      metricSectionalNum (e i) (e j) • e.exteriorPower 2 p := by
  intro i j
  have hn2 : (Module.finrank ℝ L : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ L := by exact_mod_cast hdim
    linarith
  have hPdiag : ∀ a b : ι, a ≠ b → metricSchouten (e a) (e b) = 0 := fun a b hab ↦ by
    rw [metricSchouten_apply, hRic a b hab, e.inner_eq_zero hab]; ring
  have hRdiag (a b c d : ι) :
      metricRiemann4 (e a) (e b) (e d) (e c) =
        metricSchouten (e a) (e c) * (if b = d then 1 else 0) +
        metricSchouten (e b) (e d) * (if a = c then 1 else 0) -
        metricSchouten (e a) (e d) * (if b = c then 1 else 0) -
        metricSchouten (e b) (e c) * (if a = d then 1 else 0) := by
    have h0 := hW (e a) (e b) (e d) (e c)
    rw [metricWeyl_def, sub_eq_zero, LinearMap.BilinForm.kulkarniNomizu_apply] at h0
    dsimp only [innerₗ, innerₛₗ] at h0
    simp only [LinearMap.mk₂'ₛₗ_apply, e.inner_eq_ite] at h0
    exact h0
  have hij_ne : i ≠ j :=
    (Set.powersetCard.ofFinEmbEquiv.symm p).injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have hKdiag : metricSectionalNum (e i) (e j) =
      metricSchouten (e i) (e i) + metricSchouten (e j) (e j) := by
    rw [metricSectionalNum_def, ← metricRiemann4_def, hRdiag i j i j]
    simp [hij_ne, hij_ne.symm]
  let b₂ := e.exteriorPower 2
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [← b₂.sum_repr' y, inner_sum, inner_sum]
  simp_rw [real_inner_smul_left]
  have hcoord (q : Set.powersetCard ι 2) :
      ⟪metricCurvatureOp (b₂ p), b₂ q⟫ =
        if p = q then metricSectionalNum (e i) (e j) else 0 := by
    let k := (Set.powersetCard.ofFinEmbEquiv.symm q) 0
    let l := (Set.powersetCard.ofFinEmbEquiv.symm q) 1
    have hp : b₂ p = exteriorPower.ιMulti ℝ 2 ![e i, e j] := by
      rw [show b₂ = e.exteriorPower 2 from rfl, OrthonormalBasis.exteriorPower,
        Module.Basis.coe_toOrthonormalBasis, exteriorPower.coe_basis,
        exteriorPower.ιMulti_family]
      congr 1; ext t; fin_cases t <;> rfl
    have hq : b₂ q = exteriorPower.ιMulti ℝ 2 ![e k, e l] := by
      rw [show b₂ = e.exteriorPower 2 from rfl, OrthonormalBasis.exteriorPower,
        Module.Basis.coe_toOrthonormalBasis, exteriorPower.coe_basis,
        exteriorPower.ιMulti_family]
      congr 1; ext t; fin_cases t <;> rfl
    rw [hp, hq, inner_metricCurvatureOp_ιMulti]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← metricRiemann4_def, hRdiag i j k l]
    have hkl_ne : k ≠ l :=
      (Set.powersetCard.ofFinEmbEquiv.symm q).injective.ne (by decide : (0 : Fin 2) ≠ 1)
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, hKdiag]
      have hik : i = k := rfl
      have hjl : j = l := rfl
      simp [hik, hjl, hkl_ne, hkl_ne.symm]
    · simp only [hpq, ↓reduceIte]
      have hij_lt : i < j :=
        (Set.powersetCard.ofFinEmbEquiv.symm p).strictMono (by decide : (0 : Fin 2) < 1)
      have hkl_lt : k < l :=
        (Set.powersetCard.ofFinEmbEquiv.symm q).strictMono (by decide : (0 : Fin 2) < 1)
      have hnotboth : ¬ (i = k ∧ j = l) := by
        rintro ⟨hik, hjl⟩
        apply hpq
        apply Set.powersetCard.ofFinEmbEquiv.symm.injective
        ext t; fin_cases t <;> assumption
      by_cases hik : i = k
      · have hjl : j ≠ l := fun h ↦ hnotboth ⟨hik, h⟩
        have hil : i ≠ l := by rw [hik]; exact hkl_ne
        have hjk : j ≠ k := by rw [← hik]; exact hij_ne.symm
        split_ifs; all_goals simp_all
      · by_cases hjl : j = l
        · have hil : i ≠ l := by rw [← hjl]; exact hij_ne
          have hjk : j ≠ k := by rw [hjl]; exact hkl_ne.symm
          split_ifs; simp_all
        · by_cases hil : i = l
          · have hjk : j ≠ k := fun h ↦
              lt_asymm (h ▸ hkl_lt) (hil ▸ hij_lt)
            split_ifs; simp_all
          · by_cases hjk : j = k
            · split_ifs; simp_all
            · split_ifs; simp_all
  simp only [real_inner_smul_right]
  change ∑ x, ⟪b₂ x, y⟫ * ⟪metricCurvatureOp (b₂ p), b₂ x⟫ =
    ∑ x, metricSectionalNum (e i) (e j) * (⟪b₂ x, y⟫ * ⟪b₂ p, b₂ x⟫)
  simp only [hcoord, b₂.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

end WeylCottonBianchi

end LieAlgebra

/-! ### Manifold Bridges for Exterior Curvature, Local Symmetry, Weyl, and Cotton -/

open Bundle Manifold VectorField
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace CovariantDerivative

section HarmonicWeyl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- A Riemannian manifold has *harmonic Weyl tensor* ($\mathrm{div}\, W = 0$) if the trace
$\sum_i (\nabla_{e_i} W)(e_i, u, v, w)$ vanishes at every point in an orthonormal basis. -/
def HasHarmonicWeyl : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    ∑ i, cov.derivWeylTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (stdOrthonormalBasis ℝ (TangentSpace I x) i) u v w = 0

/-- Characterization of `CovariantDerivative.HasHarmonicWeyl`. -/
theorem hasHarmonicWeyl_iff :
    cov.HasHarmonicWeyl ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        ∑ i, cov.derivWeylTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) i) u v w = 0 :=
  Iff.rfl

/-- In dimension $4$, harmonicity of the Weyl tensor ($\mathrm{div}\, W = 0$) for the Levi-Civita
connection is equivalent to vanishing of the Cotton tensor ($C = 0$). -/
theorem hasHarmonicWeyl_iff_cottonTensor_eq_zero_of_finrank_eq_four
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E = 4) :
    cov.HasHarmonicWeyl ↔ ∀ x : M, cov.cottonTensor x = 0 := by
  have hn2 : Module.finrank ℝ E ≠ 2 := by omega
  have hdim4 : (Module.finrank ℝ E : ℝ) - 3 = 1 := by
    have : (Module.finrank ℝ E : ℝ) = 4 := by exact_mod_cast hdim
    linarith
  refine ⟨fun h x ↦ ?_, fun h x u v w ↦ ?_⟩
  · ext u v w
    have hdiv := hcov.sum_derivWeylTensor_self_eq_mul_cottonTensor ht hn2 x
      (stdOrthonormalBasis ℝ (TangentSpace I x)) u v w
    rw [h x u v w, hdim4, one_mul] at hdiv
    exact hdiv.symm
  · rw [hcov.sum_derivWeylTensor_self_eq_mul_cottonTensor ht hn2 x
      (stdOrthonormalBasis ℝ (TangentSpace I x)) u v w, h x, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply, mul_zero]

end HarmonicWeyl

end CovariantDerivative

namespace CovariantDerivative.IsLeviCivitaConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I ∞ E (fun g : G ↦ TangentSpace I g)]
  {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Left-translation linear isometry $T_1 G \simeq_{\mathrm{li}} T_g G$ for a left-invariant
Riemannian metric. -/
def mulInvariantIso
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (g : G) : TangentSpace I (1 : G) ≃ₗᵢ[ℝ] TangentSpace I g :=
  ({ toFun := fun u ↦ mulInvariantVectorField u g
     map_add' := fun u v ↦ by
       simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_add]; rfl
     map_smul' := fun c u ↦ by
       simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_smul, RingHom.id_apply]; rfl
     invFun := fun v ↦ mfderiv I I (g⁻¹ * ·) g v
     left_inv := fun u ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField u g
     right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v } :
    TangentSpace I (1 : G) ≃ₗ[ℝ] TangentSpace I g).isometryOfInner fun u v ↦ hL g u v

/-- On a smooth finite-dimensional real Lie group with a left-invariant Riemannian metric, the
curvature endomorphism on $\Lambda^2 T_g G$ intertwines `LieAlgebra.metricCurvatureOp` via left
translation. -/
theorem curvatureEndomorphism_mulInvariantVectorField_eq
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (g : G) (ξ : ⋀[ℝ]^2 (TangentSpace I (1 : G))) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov.curvatureEndomorphism hcov.isMetricCompatible g
        (exteriorPower.map 2 (mulInvariantIso (I := I) hL g).toLinearMap ξ) =
      exteriorPower.map 2 (mulInvariantIso (I := I) hL g).toLinearMap
        (LieAlgebra.metricCurvatureOp ξ) := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  let eIso := mulInvariantIso (I := I) hL g
  let e2 : (⋀[ℝ]^2 (TangentSpace I (1 : G))) →ₗ[ℝ] ⋀[ℝ]^2 (TangentSpace I g) :=
    exteriorPower.map 2 eIso.toLinearMap
  have h1 : IsContMDiffRiemannianBundle I 1 E (fun y : G ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num)
  have hconn := hcov.isMetricCompatible
  have heq : (cov.curvatureEndomorphism hconn g).comp e2 =
      e2.comp LieAlgebra.metricCurvatureOp := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro u
    apply (InnerProductSpace.toDual ℝ (⋀[ℝ]^2 (TangentSpace I g))).injective
    apply ContinuousLinearMap.coe_injective
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    let v₀ : Fin 2 → TangentSpace I (1 : G) := fun i ↦ eIso.symm (v i)
    have hv : (eIso.toLinearMap ∘ v₀) = v := by ext i; simp [v₀]
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply]
    dsimp only [e2]
    have hmap :
        exteriorPower.map 2 (eIso.toLinearEquiv : TangentSpace I (1 : G) →ₗ[ℝ] TangentSpace I g) =
          exteriorPower.map 2 eIso.toLinearIsometry.toLinearMap := rfl
    rw [← hv, exteriorPower.map_apply_ιMulti eIso.toLinearMap u,
      cov.inner_curvatureEndomorphism_ιMulti hconn g,
      ← exteriorPower.map_apply_ιMulti eIso.toLinearMap v₀, hmap,
      exteriorPower.inner_map_map eIso.toLinearIsometry, LieAlgebra.inner_metricCurvatureOp_ιMulti]
    change ⟪cov.curvatureTensor g (mulInvariantVectorField (u 0) g)
      (mulInvariantVectorField (u 1) g) (mulInvariantVectorField (v₀ 1) g),
      mulInvariantVectorField (v₀ 0) g⟫ =
      ⟪LieAlgebra.metricCurvature (u 0) (u 1) (v₀ 1), v₀ 0⟫
    rw [hcov.curvatureTensor_mulInvariantVectorField_eq_metricCurvature hL, hL]
  exact LinearMap.congr_fun heq ξ

/-- On a smooth finite-dimensional real Lie group with a left-invariant Riemannian metric, the
covariant derivative of the curvature tensor on left-invariant vector fields agrees with
`LieAlgebra.derivMetricCurvature`. -/
theorem derivCurvatureTensor_mulInvariantVectorField_eq
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (d a b c : TangentSpace I (1 : G)) (g : G) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov.derivCurvatureTensor cov g (mulInvariantVectorField d g) (mulInvariantVectorField a g)
        (mulInvariantVectorField b g) (mulInvariantVectorField c g) =
      mulInvariantVectorField (LieAlgebra.derivMetricCurvature d a b c) g := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  dsimp only
  have h1 : IsContMDiffRiemannianBundle I 1 E (fun y : G ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num)
  have happ (u v : TangentSpace I (1 : G)) :
      (fun y ↦ cov (mulInvariantVectorField v) y (mulInvariantVectorField u y)) =
        mulInvariantVectorField (LieAlgebra.metricLeviCivita u v) :=
    funext (hcov.apply_mulInvariantVectorField_eq_metricLeviCivita hL u v)
  rw [derivCurvatureTensor_apply_eq_curvatureOperator cov cov g
    (contMDiff_mulInvariantVectorField_infty d) (contMDiff_mulInvariantVectorField_infty a)
    (contMDiff_mulInvariantVectorField_infty b) (contMDiff_mulInvariantVectorField_infty c),
    hcov.curvatureOperator_mulInvariantVectorField_eq_metricCurvature hL a b c,
    happ d a, happ d b, happ d c,
    hcov.apply_mulInvariantVectorField_eq_metricLeviCivita hL d
      (LieAlgebra.metricCurvature a b c) g,
    hcov.curvatureOperator_mulInvariantVectorField_eq_metricCurvature hL,
    hcov.curvatureOperator_mulInvariantVectorField_eq_metricCurvature hL,
    hcov.curvatureOperator_mulInvariantVectorField_eq_metricCurvature hL,
    LieAlgebra.derivMetricCurvature_def (L := TangentSpace I (1 : G))]
  simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_sub]; rfl

/-- On a smooth finite-dimensional real Lie group with a left-invariant Riemannian metric, local
symmetry ($\nabla R = 0$) is equivalent to `LieAlgebra.HasParallelMetricCurvature`. -/
theorem hasParallelCurvature_iff_hasParallelMetricCurvature
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov.HasParallelCurvature ↔
      LieAlgebra.HasParallelMetricCurvature (L := TangentSpace I (1 : G)) := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  dsimp only
  rw [hasParallelCurvature_iff]
  refine ⟨fun h d a b c ↦ ?_, fun h g ↦ ?_⟩
  · have h1 := congr($(h (1 : G)) (mulInvariantVectorField d (1 : G))
      (mulInvariantVectorField a (1 : G)) (mulInvariantVectorField b (1 : G))
      (mulInvariantVectorField c (1 : G)))
    rw [hcov.derivCurvatureTensor_mulInvariantVectorField_eq hL] at h1
    simp only [LinearMap.zero_apply] at h1
    exact (mulInvariantIso (I := I) hL (1 : G)).injective
      (h1.trans (map_zero (mulInvariantIso (I := I) hL (1 : G))).symm)
  · ext v u w s
    let eIso := mulInvariantIso (I := I) hL g
    have hv : mulInvariantVectorField (eIso.symm v) g = v := eIso.apply_symm_apply v
    have hu : mulInvariantVectorField (eIso.symm u) g = u := eIso.apply_symm_apply u
    have hw : mulInvariantVectorField (eIso.symm w) g = w := eIso.apply_symm_apply w
    have hs : mulInvariantVectorField (eIso.symm s) g = s := eIso.apply_symm_apply s
    rw [← hv, ← hu, ← hw, ← hs, hcov.derivCurvatureTensor_mulInvariantVectorField_eq hL,
      h (eIso.symm v) (eIso.symm u) (eIso.symm w) (eIso.symm s)]
    simp

/-- On a smooth finite-dimensional real Lie group with a left-invariant Riemannian metric, the Weyl
tensor on left-invariant vector fields agrees with `LieAlgebra.metricWeyl`. -/
theorem weylTensor_mulInvariantVectorField_eq_metricWeyl
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (a b c d : TangentSpace I (1 : G)) (g : G) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov.weylTensor g (mulInvariantVectorField a g) (mulInvariantVectorField b g)
        (mulInvariantVectorField c g) (mulInvariantVectorField d g) =
      LieAlgebra.metricWeyl a b c d := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  dsimp only
  have hdim : Module.finrank ℝ (TangentSpace I g) =
      Module.finrank ℝ (TangentSpace I (1 : G)) :=
    (mulInvariantIso (I := I) hL g).toLinearEquiv.finrank_eq.symm
  have hP (u v : TangentSpace I (1 : G)) :
      cov.schoutenTensor g (mulInvariantVectorField u g) (mulInvariantVectorField v g) =
        LieAlgebra.metricSchouten u v := by
    rw [cov.schoutenTensor_apply, LieAlgebra.metricSchouten_apply, hdim,
      hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci hL,
      hcov.scalarCurvature_eq_metricScalarCurv hL, hL]
  rw [cov.weylTensor_apply, LieAlgebra.metricWeyl_def (L := TangentSpace I (1 : G)),
    riemannCurvatureTensor_apply,
    hcov.curvatureTensor_mulInvariantVectorField_eq_metricCurvature hL, hL,
    LieAlgebra.metricRiemann4_def, LinearMap.BilinForm.kulkarniNomizu_apply,
    LinearMap.BilinForm.kulkarniNomizu_apply]
  dsimp only [innerₗ, innerₛₗ]
  simp only [LinearMap.mk₂'ₛₗ_apply, hP, hL]

/-- On a smooth finite-dimensional real Lie group with a left-invariant Riemannian metric, the
Cotton tensor on left-invariant vector fields agrees with `LieAlgebra.metricCotton`. -/
theorem cottonTensor_mulInvariantVectorField_eq_metricCotton
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (a b c : TangentSpace I (1 : G)) (g : G) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov.cottonTensor g (mulInvariantVectorField a g) (mulInvariantVectorField b g)
        (mulInvariantVectorField c g) =
      LieAlgebra.metricCotton a b c := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  dsimp only
  have h1 : IsContMDiffRiemannianBundle I 1 E (fun y : G ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num)
  have hdim : Module.finrank ℝ (TangentSpace I g) =
      Module.finrank ℝ (TangentSpace I (1 : G)) :=
    (mulInvariantIso (I := I) hL g).toLinearEquiv.finrank_eq.symm
  have happ (u v : TangentSpace I (1 : G)) :
      (fun y ↦ cov (mulInvariantVectorField v) y (mulInvariantVectorField u y)) =
        mulInvariantVectorField (LieAlgebra.metricLeviCivita u v) :=
    funext (hcov.apply_mulInvariantVectorField_eq_metricLeviCivita hL u v)
  have hPconst (u v : TangentSpace I (1 : G)) :
      (fun y ↦ cov.schoutenTensor y (mulInvariantVectorField u y) (mulInvariantVectorField v y)) =
        fun _ ↦ LieAlgebra.metricSchouten u v := by
    ext y
    rw [cov.schoutenTensor_apply, LieAlgebra.metricSchouten_apply,
      (mulInvariantIso (I := I) hL y).toLinearEquiv.finrank_eq.symm,
      hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci hL,
      hcov.scalarCurvature_eq_metricScalarCurv hL, hL]
  have hdP (u v d : TangentSpace I (1 : G)) :
      cov.derivSchoutenTensor g (mulInvariantVectorField u g) (mulInvariantVectorField v g)
          (mulInvariantVectorField d g) =
        LieAlgebra.derivMetricSchouten u v d := by
    have hskew : ⟪LieAlgebra.metricLeviCivita d u, v⟫ + ⟪u, LieAlgebra.metricLeviCivita d v⟫ = 0 :=
      LieAlgebra.inner_metricLeviCivita_add d u v
    rw [cov.derivSchoutenTensor_apply
      ((contMDiff_mulInvariantVectorField_infty u).mdifferentiableAt (by simp))
      ((contMDiff_mulInvariantVectorField_infty v).mdifferentiableAt (by simp)),
      hPconst, mvfderiv_const, zero_apply, zero_sub,
      congrFun (happ d u) g, congrFun (happ d v) g,
      cov.schoutenTensor_apply, cov.schoutenTensor_apply, hdim,
      hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci hL,
      hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci hL,
      hL, hL,
      LieAlgebra.derivMetricSchouten_def (L := TangentSpace I (1 : G)),
      LieAlgebra.derivMetricRicci_def (L := TangentSpace I (1 : G))]
    linear_combination
      ((Module.finrank ℝ (TangentSpace I (1 : G)) : ℝ) - 2)⁻¹ *
        (cov.scalarCurvature g /
          (2 * ((Module.finrank ℝ (TangentSpace I (1 : G)) : ℝ) - 1))) * hskew
  rw [cov.cottonTensor_apply, hdP a b c, hdP a c b,
    LieAlgebra.metricCotton_def (L := TangentSpace I (1 : G))]

/-- On a $4$-dimensional smooth real Lie group with a left-invariant Riemannian metric, the Weyl
tensor is harmonic ($\mathrm{div}\, W = 0$) if and only if `LieAlgebra.metricCotton = 0`. -/
theorem hasHarmonicWeyl_iff_metricCotton_eq_zero_of_finrank_eq_four
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (hdim : Module.finrank ℝ E = 4) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov.HasHarmonicWeyl ↔ ∀ u v w : TangentSpace I (1 : G), LieAlgebra.metricCotton u v w = 0 := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  rw [cov.hasHarmonicWeyl_iff_cottonTensor_eq_zero_of_finrank_eq_four hcov.isMetricCompatible
    hcov.torsion hdim]
  refine ⟨fun h u v w ↦ ?_, fun h g ↦ ?_⟩
  · have hg := congr($(h (1 : G)) (mulInvariantVectorField u (1 : G))
      (mulInvariantVectorField v (1 : G)) (mulInvariantVectorField w (1 : G)))
    rw [hcov.cottonTensor_mulInvariantVectorField_eq_metricCotton hL] at hg
    simpa only [LinearMap.zero_apply] using hg
  · ext u v w
    let eIso := mulInvariantIso (I := I) hL g
    rw [← eIso.apply_symm_apply u, ← eIso.apply_symm_apply v, ← eIso.apply_symm_apply w]
    change cov.cottonTensor g (mulInvariantVectorField (eIso.symm u) g)
      (mulInvariantVectorField (eIso.symm v) g) (mulInvariantVectorField (eIso.symm w) g) = 0
    rw [hcov.cottonTensor_mulInvariantVectorField_eq_metricCotton hL]
    exact h _ _ _

end CovariantDerivative.IsLeviCivitaConnection

end
