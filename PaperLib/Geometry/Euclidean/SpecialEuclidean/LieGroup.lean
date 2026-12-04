module

public import PaperLib.Geometry.Lie.SpecialEuclidean.LieGroup
public import PaperLib.Geometry.Euclidean.SpecialEuclidean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.PullbackGroupoid

import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import PaperLib.Dynamics.RigidBody.FrameMotion
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Lie Group Structure and Homogeneous Space Geometry of $\mathrm{SE}(3)$

Smooth $6$-dimensional real Lie group structure on `PaperLib.SpecialEuclidean.Group3`, rigid-body
action on `EuclideanSpace ℝ (Fin 3)` via affine isometries, stabilizer-quotient identification
$\mathbb{R}^3 \simeq \mathrm{SE}(3)/\mathrm{SO}(3)$, and Lie-algebraic velocity bridge from the
tangent space at the identity to `PaperLib.SpecialEuclidean.Twist3` ($\mathfrak{se}(3)$).

## Main definitions

- `PaperLib.SpecialEuclidean.instTopologicalSpaceGroup3`,
  `PaperLib.SpecialEuclidean.group3Homeomorph`,
  `PaperLib.SpecialEuclidean.group3MulEquivSubgroup`: product topology on `Group3` and continuous
  group isomorphism with `Matrix.specialEuclideanSubgroup 3`.
- `PaperLib.SpecialEuclidean.Model3`, `PaperLib.SpecialEuclidean.model3`,
  `PaperLib.SpecialEuclidean.instChartedSpaceGroup3`,
  `PaperLib.SpecialEuclidean.group3Diffeomorph`: $6$-dimensional $C^\infty$ manifold atlas on
  `Group3` pulled back from `Matrix.specialEuclideanSubgroup 3`.
- `PaperLib.SpecialEuclidean.frobeniusTopologicalSpace`: Frobenius-norm matrix topology.
- `PaperLib.SpecialEuclidean.instMulActionGroup3EuclideanSpace`,
  `PaperLib.SpecialEuclidean.toAffineIsometryEquiv`: rigid-body action of `Group3` on
  `EuclideanSpace ℝ (Fin 3)` and embedding into affine isometries.
- `PaperLib.SpecialEuclidean.stabilizerZeroEquivSO3`,
  `PaperLib.SpecialEuclidean.euclideanSpaceEquivGroup3QuotStabilizer`: identification of the
  origin stabilizer with $\mathrm{SO}(3)$ and $\mathrm{SE}(3)$-equivariant quotient bijection
  $\mathbb{R}^3 \simeq \mathrm{SE}(3)/\mathrm{SO}(3)$.
- `PaperLib.SpecialEuclidean.tangentSpaceOneEquivTwist3`: $\mathbb{R}$-linear isomorphism
  identifying `TangentSpace model3 (1 : Group3)` with `PaperLib.SpecialEuclidean.Twist3`.

## Main results

- `PaperLib.SpecialEuclidean.finrank_model3`,
  `PaperLib.SpecialEuclidean.instIsManifoldGroup3`,
  `PaperLib.SpecialEuclidean.instLieGroupGroup3`: $6$-dimensional smooth real Lie group structure
  on `Group3`.
- `PaperLib.SpecialEuclidean.contMDiff_trans`,
  `PaperLib.SpecialEuclidean.ContMDiff.group3Mk_of_entries`,
  `PaperLib.SpecialEuclidean.ContMDiff.group3Mk`,
  `PaperLib.SpecialEuclidean.contMDiff_toHomMatrix`: coordinate and homogeneous-matrix smoothness.
- `PaperLib.SpecialEuclidean.contMDiff_smul_euclideanSpace`,
  `PaperLib.SpecialEuclidean.contMDiff_inv_smul_euclideanSpace`,
  `PaperLib.SpecialEuclidean.mem_stabilizer_zero_iff`,
  `PaperLib.SpecialEuclidean.euclideanSpaceEquivGroup3QuotStabilizer_smul`: smooth rigid action
  and equivariant homogeneous-space quotient.
- `PaperLib.SpecialEuclidean.toHomMatrix_tangentSpaceOneEquivTwist3_hat`,
  `PaperLib.SpecialEuclidean.mfderiv_toHomMatrix_one`,
  `PaperLib.SpecialEuclidean.hasDerivAt_toHomMatrix_curveVelocity`: differential of the
  homogeneous matrix embedding at the identity and curve-velocity bridge to $\mathfrak{se}(3)$.

## References

- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, New York, 2012,
  doi:10.1007/978-1-4419-9982-5.
- B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer, Cham, 2015,
  doi:10.1007/978-3-319-13467-3.
- G. S. Chirikjian, *Stochastic Models, Information Theory, and Lie Groups, Volume 2*, Birkhäuser,
  Boston, 2011, doi:10.1007/978-0-8176-4944-9.
- F. C. Park and B. J. Martin, *Robot sensor calibration: solving AX=XB on the Euclidean group*,
  IEEE Trans. Robotics and Automation 10 (1994), 717–721, doi:10.1109/70.326576.
- F. C. Park, *Distance Metrics on the Rigid-Body Motions with Applications to Mechanism Design*,
  J. Mech. Des. 117 (1995), 48–54, doi:10.1115/1.2826116.
-/

open PaperLib
open scoped ContDiff Manifold Matrix Topology

public section

namespace PaperLib.SpecialEuclidean

/-! ### 1. Product topology, homeomorphism, and smooth manifold structure on `Group3` -/

/-- Product topology on `Group3` induced from `SO(3) × (Fin 3 → ℝ)`. -/
instance instTopologicalSpaceGroup3 : TopologicalSpace Group3 :=
  TopologicalSpace.induced (fun T : Group3 ↦ (T.rot, T.trans)) inferInstance

/-- Canonical homeomorphism `Group3 ≃ₜ SO(3) × (Fin 3 → ℝ)`. -/
@[expose]
def group3Homeomorph :
    Group3 ≃ₜ Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) where
  toFun T := (T.rot, T.trans)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Definitional formula for `group3Homeomorph`. -/
@[simp, grind =]
theorem group3Homeomorph_apply (T : Group3) : group3Homeomorph T = (T.rot, T.trans) := rfl

/-- Definitional formula for `group3Homeomorph.symm`. -/
@[simp, grind =]
theorem group3Homeomorph_symm_apply
    (p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    group3Homeomorph.symm p = ⟨p.1, p.2⟩ := rfl

/-- Rotation projection `Group3.rot` is continuous. -/
theorem continuous_rot : Continuous Group3.rot :=
  continuous_fst.comp group3Homeomorph.continuous

/-- Translation projection `Group3.trans` is continuous. -/
theorem continuous_trans : Continuous Group3.trans :=
  continuous_snd.comp group3Homeomorph.continuous

/-- Constructor `Group3.mk` is continuous for pairs of continuous maps. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X]
    {f : X → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {g : X → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : Group3)) :=
  group3Homeomorph.symm.continuous.comp (hf.prodMk hg)

/-- Canonical continuous group isomorphism `Group3 ≃ₜ* Matrix.specialEuclideanSubgroup 3`. -/
@[expose]
def group3MulEquivSubgroup : Group3 ≃ₜ* Matrix.specialEuclideanSubgroup 3 where
  toFun T := Matrix.seMk T.rot T.trans
  invFun g := ⟨Matrix.seRot g, Matrix.seTrans g⟩
  left_inv T := Group3.ext (Matrix.seRot_seMk T.rot T.trans) (Matrix.seTrans_seMk T.rot T.trans)
  right_inv g := Matrix.seMk_seRot_seTrans g
  map_mul' T₁ T₂ := by
    simp [mul_def, Matrix.seMk_mul, add_comm]
  continuous_toFun :=
    (group3Homeomorph.trans (Matrix.specialEuclideanHomeomorph 3).symm).continuous
  continuous_invFun :=
    (group3Homeomorph.trans (Matrix.specialEuclideanHomeomorph 3).symm).symm.continuous

/-- Definitional formula for `group3MulEquivSubgroup`. -/
@[simp, grind =]
theorem group3MulEquivSubgroup_apply (T : Group3) :
    group3MulEquivSubgroup T = Matrix.seMk T.rot T.trans := rfl

/-- Definitional formula for `group3MulEquivSubgroup.symm`. -/
@[simp, grind =]
theorem group3MulEquivSubgroup_symm_apply (g : Matrix.specialEuclideanSubgroup 3) :
    group3MulEquivSubgroup.symm g = ⟨Matrix.seRot g, Matrix.seTrans g⟩ := rfl

/-- Coordinate model space `Matrix.specialEuclideanModel 3` (dimension `6`) for `Group3`. -/
abbrev Model3 := Matrix.specialEuclideanModel 3

/-- Boundaryless model with corners `𝓘(ℝ, Model3)` for `Group3`. -/
noncomputable abbrev model3 : ModelWithCorners ℝ Model3 Model3 := 𝓘(ℝ, Model3)

/-- Dimension of the manifold model space of `Group3` is `6`. -/
theorem finrank_model3 : Module.finrank ℝ Model3 = 6 :=
  (Matrix.specialEuclideanModelEquivSE 3).finrank_eq.trans
    (LieAlgebra.SpecialEuclidean.finrank_se 3)

/-- Charted space structure on `Group3` pulled back from `Matrix.specialEuclideanSubgroup 3`. -/
@[instance_reducible]
noncomputable instance instChartedSpaceGroup3 : ChartedSpace Model3 Group3 :=
  group3MulEquivSubgroup.toHomeomorph.pullbackChartedSpace

/-- `Group3` is a smooth (`C^∞`) `6`-dimensional real manifold. -/
instance instIsManifoldGroup3 : IsManifold model3 ∞ Group3 :=
  group3MulEquivSubgroup.toHomeomorph.pullback_isManifold model3 ∞

/-- `Group3` is a smooth (`C^∞`) real Lie group under `model3`. -/
noncomputable instance instLieGroupGroup3 : LieGroup model3 ∞ Group3 :=
  group3MulEquivSubgroup.lieGroup_pullbackChartedSpace

/-- Pulled-back `C^∞` diffeomorphism
`Group3 ≃ₘ^∞⟮model3, model3⟯ Matrix.specialEuclideanSubgroup 3`. -/
noncomputable def group3Diffeomorph :
    Group3 ≃ₘ^∞⟮model3, model3⟯ Matrix.specialEuclideanSubgroup 3 :=
  group3MulEquivSubgroup.toHomeomorph.pullbackDiffeomorph model3 ∞

/-- Underlying map of `group3Diffeomorph`. -/
@[simp, grind =]
theorem coe_group3Diffeomorph :
    (group3Diffeomorph : Group3 → Matrix.specialEuclideanSubgroup 3) =
      group3MulEquivSubgroup :=
  group3MulEquivSubgroup.toHomeomorph.coe_pullbackDiffeomorph model3 ∞

/-- Underlying inverse map of `group3Diffeomorph`. -/
@[simp, grind =]
theorem coe_group3Diffeomorph_symm :
    (group3Diffeomorph.symm : Matrix.specialEuclideanSubgroup 3 → Group3) =
      group3MulEquivSubgroup.symm :=
  group3MulEquivSubgroup.toHomeomorph.coe_pullbackDiffeomorph_symm model3 ∞

/-! ### 2. Entrywise smoothness and coordinate smoothness -/

section EntrywiseSmoothness

private structure SECharts3 where
  top : TopologicalSpace (Matrix.specialEuclideanSubgroup 3)
  charted : let _ := top; ChartedSpace Model3 (Matrix.specialEuclideanSubgroup 3)

private noncomputable def linftySECharts3 : SECharts3 :=
  let _ := Matrix.linftyOpTopologicalSpace (Fin 4) (Fin 4) ℝ
  open scoped Matrix.Norms.Operator in
  ⟨inferInstance, (Matrix.specialEuclideanEmbeddedLieSubgroupData 3).chartedSpace⟩

private noncomputable abbrev stdSECharts3 : SECharts3 :=
  ⟨inferInstance, Matrix.instChartedSpaceSpecialEuclideanSubgroup 3⟩

private lemma heq_rec3 {α : Type*} {P : α → Sort*} {a b : α} (h : a = b) (x : P a) :
    HEq x (h.rec (motive := fun s _ ↦ P s) x) := by
  cases h; rfl

private lemma seCharts3_eq
    {t₀ t₁ : TopologicalSpace (Matrix.specialEuclideanSubgroup 3)} (ht : t₀ = t₁)
    {c₀ : let _ := t₀; ChartedSpace Model3 (Matrix.specialEuclideanSubgroup 3)}
    {c₁ : let _ := t₁; ChartedSpace Model3 (Matrix.specialEuclideanSubgroup 3)}
    (hc : HEq c₀ c₁) :
    (⟨t₀, c₀⟩ : SECharts3) = ⟨t₁, c₁⟩ := by
  cases ht
  cases eq_of_heq hc
  rfl

private lemma linftySECharts3_eq_stdSECharts3 : linftySECharts3 = stdSECharts3 := by
  let ht := congrArg (fun t : TopologicalSpace (Matrix (Fin 4) (Fin 4) ℝ) ↦
      let _ := t; (inferInstance : TopologicalSpace (Matrix.specialEuclideanSubgroup 3)))
    (Matrix.linftyOpTopologicalSpace_eq (Fin 4) (Fin 4) ℝ)
  unfold linftySECharts3 stdSECharts3 Matrix.instChartedSpaceSpecialEuclideanSubgroup
  exact seCharts3_eq ht (heq_rec3 ht _)

section LinftyOpEntries

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

private noncomputable def matrixEntry4CLM (i j : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma contMDiff_entry_seSubgroup_linfty (i j : Fin 4) :
    let _ := (Matrix.specialEuclideanEmbeddedLieSubgroupData 3).chartedSpace
    ContMDiff model3 𝓘(ℝ, ℝ) ∞
      (fun g : Matrix.specialEuclideanSubgroup 3 ↦
        ((g : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) i j) := by
  let _ := (Matrix.specialEuclideanEmbeddedLieSubgroupData 3).chartedSpace
  have hsub : ContMDiff model3 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) ∞
      (fun g : Matrix.specialEuclideanSubgroup 3 ↦ (g : GL (Fin 4) ℝ)) :=
    (Matrix.specialEuclideanEmbeddedLieSubgroupData 3).contMDiff_subtypeVal
  have hval : ContMDiff model3 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) ∞
      (fun g : Matrix.specialEuclideanSubgroup 3 ↦
        ((g : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ)) :=
    (Units.contMDiff_val (𝕜 := ℝ) (R := Matrix (Fin 4) (Fin 4) ℝ)).comp hsub
  exact (matrixEntry4CLM i j).contMDiff.comp hval

private lemma contMDiff_seSubgroup_of_entries_linfty
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : M → Matrix.specialEuclideanSubgroup 3}
    (hf : ∀ i j : Fin 4, ContMDiff I 𝓘(ℝ, ℝ) n
      (fun x ↦ ((f x : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) i j)) :
    let _ := (Matrix.specialEuclideanEmbeddedLieSubgroupData 3).chartedSpace
    ContMDiff I model3 n f := by
  let _ := (Matrix.specialEuclideanEmbeddedLieSubgroupData 3).chartedSpace
  have hemb :=
    ((Matrix.specialEuclideanEmbeddedLieSubgroupData 3).isSmoothEmbedding_subtypeVal).of_le hn
  rw [hemb.contMDiff_iff_comp]
  apply ContMDiff.of_comp_isOpenEmbedding
    (Units.isOpenEmbedding_val (R := Matrix (Fin 4) (Fin 4) ℝ))
  have hpi : ContMDiff I 𝓘(ℝ, Fin 4 → Fin 4 → ℝ) n
      (fun x (i j : Fin 4) ↦ ((f x : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) i j) :=
    contMDiff_pi_module_iff.mpr fun i ↦ contMDiff_pi_module_iff.mpr fun j ↦ hf i j
  have hcomp :
      Units.val ∘ (Subtype.val ∘ f) =
        (Matrix.ofContinuousLinearEquiv ℝ (m := Fin 4) (n := Fin 4) (α := ℝ)) ∘
          (fun x (i j : Fin 4) ↦ ((f x : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) i j) := by
    ext x i j
    simp
  rw [hcomp]
  exact (Matrix.ofContinuousLinearEquiv ℝ (m := Fin 4) (n := Fin 4)
    (α := ℝ)).toContinuousLinearMap.contMDiff.comp hpi

end LinftyOpEntries

private lemma contMDiff_entry_seSubgroup (i j : Fin 4) :
    ContMDiff model3 𝓘(ℝ, ℝ) ∞
      (fun g : Matrix.specialEuclideanSubgroup 3 ↦
        ((g : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) i j) := by
  change (fun S : SECharts3 ↦
      let _ := S.top; let _ := S.charted
      ContMDiff model3 𝓘(ℝ, ℝ) ∞
        (fun g : Matrix.specialEuclideanSubgroup 3 ↦
          ((g : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) i j)) stdSECharts3
  exact linftySECharts3_eq_stdSECharts3 ▸ contMDiff_entry_seSubgroup_linfty i j

private lemma contMDiff_seSubgroup_of_entries
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : M → Matrix.specialEuclideanSubgroup 3}
    (hf : ∀ i j : Fin 4, ContMDiff I 𝓘(ℝ, ℝ) n
      (fun x ↦ ((f x : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) i j)) :
    ContMDiff I model3 n f := by
  change (fun S : SECharts3 ↦
      let _ := S.top; let _ := S.charted
      ContMDiff I model3 n f) stdSECharts3
  exact linftySECharts3_eq_stdSECharts3 ▸ contMDiff_seSubgroup_of_entries_linfty hn hf

end EntrywiseSmoothness

/-- The translation projection `Group3.trans : Group3 → (Fin 3 → ℝ)` is `C^∞`. -/
theorem contMDiff_trans :
    ContMDiff model3 𝓘(ℝ, Fin 3 → ℝ) ∞ Group3.trans := by
  rw [contMDiff_pi_module_iff]
  intro i
  have hfun : (fun T : Group3 ↦ T.trans i) =
      (fun g : Matrix.specialEuclideanSubgroup 3 ↦
        ((g : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) i.castSucc (Fin.last 3)) ∘
        group3Diffeomorph := by
    funext T
    simp only [Function.comp_apply, coe_group3Diffeomorph, group3MulEquivSubgroup_apply,
      Matrix.coe_seMk, Matrix.affineHomogeneousMatrix_castSucc_last]
  rw [hfun]
  exact (contMDiff_entry_seSubgroup i.castSucc (Fin.last 3)).comp group3Diffeomorph.contMDiff

/-- Entrywise `C^n` criterion for maps into `Group3` (`n ≤ ∞`). -/
theorem ContMDiff.group3Mk_of_entries
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} (hn : n ≤ ∞ := by simp)
    {f : M → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {g : M → Fin 3 → ℝ}
    (hf : ∀ i j : Fin 3, ContMDiff I 𝓘(ℝ, ℝ) n (fun x ↦ (f x).1 i j))
    (hg : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) n g) :
    ContMDiff I model3 n (fun x ↦ (⟨f x, g x⟩ : Group3)) := by
  have hfun : (fun x ↦ (⟨f x, g x⟩ : Group3)) =
      group3Diffeomorph.symm ∘ (fun x ↦ Matrix.seMk (f x) (g x)) := by
    funext x
    simp [coe_group3Diffeomorph_symm]
  rw [hfun]
  refine (group3Diffeomorph.symm.contMDiff.of_le hn).comp ?_
  refine contMDiff_seSubgroup_of_entries hn fun i j ↦ ?_
  simp only [Matrix.coe_seMk]
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Matrix.affineHomogeneousMatrix_last_last]
      exact contMDiff_const (c := (1 : ℝ))
    | cast j =>
      simp only [Matrix.affineHomogeneousMatrix_last_castSucc]
      exact contMDiff_const (c := (0 : ℝ))
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Matrix.affineHomogeneousMatrix_castSucc_last]
      exact (contMDiff_pi_module_iff.mp hg) i
    | cast j =>
      simp only [Matrix.affineHomogeneousMatrix_castSucc_castSucc]
      exact hf i j

/-- Topology underlying the Frobenius norm on finite matrices, definitionally equal to the
canonical product topology. -/
protected noncomputable abbrev frobeniusTopologicalSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

section FrobeniusSmoothness

open scoped Matrix.Norms.Frobenius
attribute [local instance] PaperLib.SpecialEuclidean.frobeniusTopologicalSpace

private noncomputable def matrixEntry3FrobCLM (i j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def matrixOf3FrobCLM :
    (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def mulVecCLM :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (R : Matrix (Fin 3) (Fin 3) ℝ) ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun (v : Fin 3 → ℝ) ↦ R *ᵥ v
            map_add' := fun u v ↦ Matrix.mulVec_add R u v
            map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul] }
      map_add' := fun R₁ R₂ ↦ by ext v i; simp [Matrix.add_mulVec]
      map_smul' := fun c R ↦ by ext v i; simp [Matrix.smul_mulVec] }

private noncomputable def homLinearCLM :
    (Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)) →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)) ↦ Matrix.of fun i j ↦
        if hi : i.val < 3 then
          if hj : j.val < 3 then p.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else p.2 ⟨i.val, hi⟩
        else 0
      map_add' := fun p q ↦ by
        ext i j
        by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> simp [hi, hj]
      map_smul' := fun c p ↦ by
        ext i j
        by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> simp [hi, hj] }

private lemma contMDiff_rot_coe :
    ContMDiff model3 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞ (fun T : Group3 ↦ T.rot.1) := by
  have hpi : ContMDiff model3 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞
      (fun T : Group3 ↦ fun i j : Fin 3 ↦ T.rot.1 i j) := by
    rw [contMDiff_pi_module_iff]
    intro i
    rw [contMDiff_pi_module_iff]
    intro j
    have hfun : (fun T : Group3 ↦ T.rot.1 i j) =
        (fun g : Matrix.specialEuclideanSubgroup 3 ↦
          ((g : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) i.castSucc j.castSucc) ∘
          group3Diffeomorph := by
      funext T
      simp only [Function.comp_apply, coe_group3Diffeomorph, group3MulEquivSubgroup_apply,
        Matrix.coe_seMk, Matrix.affineHomogeneousMatrix_castSucc_castSucc]
    rw [hfun]
    exact (contMDiff_entry_seSubgroup i.castSucc j.castSucc).comp group3Diffeomorph.contMDiff
  have hcomp : (fun T : Group3 ↦ T.rot.1) =
      matrixOf3FrobCLM ∘ (fun T : Group3 ↦ fun i j : Fin 3 ↦ T.rot.1 i j) := rfl
  rw [hcomp]
  exact matrixOf3FrobCLM.contMDiff.comp hpi

/-- Constructor `ContMDiff` criterion for `Group3` under `Matrix.Norms.Frobenius` (`n ≤ ∞`). -/
theorem ContMDiff.group3Mk
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} (hn : n ≤ ∞ := by simp)
    {f : M → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {g : M → Fin 3 → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) n (fun x ↦ (f x).1))
    (hg : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) n g) :
    ContMDiff I model3 n (fun x ↦ (⟨f x, g x⟩ : Group3)) :=
  ContMDiff.group3Mk_of_entries hn
    (fun i j ↦ (matrixEntry3FrobCLM i j).contMDiff.comp hf) hg

private lemma toHomMatrix_eq_homLinearCLM (T : Group3) :
    toHomMatrix T = homLinearCLM (T.rot.1, T.trans) + Matrix.single 3 3 1 := by
  ext i j
  rw [toHomMatrix_apply]
  change _ = homLinearCLM (T.rot.1, T.trans) i j + (Matrix.single 3 3 (1 : ℝ)) i j
  fin_cases i <;> fin_cases j <;> simp [homLinearCLM, Matrix.single]

/-- The homogeneous `4 × 4` matrix representation `toHomMatrix` is `C^∞` under
`Matrix.Norms.Frobenius`. -/
theorem contMDiff_toHomMatrix :
    ContMDiff model3 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) ∞ toHomMatrix := by
  have hfun : toHomMatrix =
      fun T : Group3 ↦ homLinearCLM (T.rot.1, T.trans) + Matrix.single 3 3 1 :=
    funext toHomMatrix_eq_homLinearCLM
  rw [hfun]
  exact (homLinearCLM.contMDiff.comp (contMDiff_rot_coe.prodMk_space contMDiff_trans)).add
    contMDiff_const

private lemma contMDiff_mulVec_rot_euclideanSpace :
    ContMDiff (model3.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p : Group3 × EuclideanSpace ℝ (Fin 3) ↦
        p.1.rot.1 *ᵥ (EuclideanSpace.equiv (Fin 3) ℝ p.2)) :=
  (mulVecCLM.contMDiff.comp (contMDiff_rot_coe.comp contMDiff_fst)).clm_apply
    ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.contMDiff.comp contMDiff_snd)

end FrobeniusSmoothness

/-! ### 3. Rigid-body action on `EuclideanSpace ℝ (Fin 3)` and affine isometries -/

/-- Rigid-body action of `Group3` on `EuclideanSpace ℝ (Fin 3)` (via `WithLp.instMulAction`). -/
@[expose, instance_reducible]
def instMulActionGroup3EuclideanSpace : MulAction Group3 (EuclideanSpace ℝ (Fin 3)) :=
  inferInstance

/-- Action formula `T • x = WithLp.toLp 2 (T • WithLp.ofLp x)` on `EuclideanSpace ℝ (Fin 3)`. -/
@[grind =]
theorem smul_euclideanSpace_def (T : Group3) (x : EuclideanSpace ℝ (Fin 3)) :
    T • x = WithLp.toLp 2 (T • WithLp.ofLp x) := rfl

private noncomputable def rotLinearIsometryEquiv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun x ↦ WithLp.toLp 2 (R.1 *ᵥ WithLp.ofLp x)
    invFun := fun x ↦ WithLp.toLp 2 (R.1ᵀ *ᵥ WithLp.ofLp x)
    left_inv := fun x ↦ by
      have h : R.1ᵀ * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2.1
      ext i; simp [Matrix.mulVec_mulVec, h]
    right_inv := fun x ↦ by
      have h : R.1 * R.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp R.2.1
      ext i; simp [Matrix.mulVec_mulVec, h]
    map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
    map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
    norm_map' := fun x ↦ by
      have h : R.1ᵀ * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2.1
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hdot : (R.1 *ᵥ WithLp.ofLp x) ⬝ᵥ (R.1 *ᵥ WithLp.ofLp x) =
          WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h,
          Matrix.one_mulVec]
      simpa [dotProduct, Fin.sum_univ_three, sq] using hdot }

/-- Homomorphism embedding `Group3` into the affine isometry group of
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def toAffineIsometryEquiv :
    Group3 →* (EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun T :=
    { toFun := fun x ↦ T • x
      invFun := fun x ↦ T⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul T x
      right_inv := fun x ↦ smul_inv_smul T x
      linear := (rotLinearIsometryEquiv T.rot).toLinearEquiv
      map_vadd' := fun p v ↦ by
        ext i
        simp [rotLinearIsometryEquiv, smul_def, Matrix.mulVec_add, add_left_comm]
      norm_map := fun v ↦ (rotLinearIsometryEquiv T.rot).norm_map v }
  map_one' := by ext x i; simp
  map_mul' := fun T₁ T₂ ↦ by ext x i; simp [mul_smul]

/-- Evaluation of `toAffineIsometryEquiv`. -/
@[simp, grind =]
theorem toAffineIsometryEquiv_apply (T : Group3) (x : EuclideanSpace ℝ (Fin 3)) :
    toAffineIsometryEquiv T x = T • x := by rfl

/-- The rigid-body action `(T, x) ↦ T • x` on `Group3 × EuclideanSpace ℝ (Fin 3)` is `C^∞`. -/
theorem contMDiff_smul_euclideanSpace :
    ContMDiff (model3.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : Group3 × EuclideanSpace ℝ (Fin 3) ↦ p.1 • p.2) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  have hfun : (fun p : Group3 × EuclideanSpace ℝ (Fin 3) ↦ p.1 • p.2) =
      fun p ↦ e.symm (p.1.trans + p.1.rot.1 *ᵥ e p.2) := rfl
  rw [hfun]
  exact e.symm.toContinuousLinearMap.contMDiff.comp
    ((contMDiff_trans.comp contMDiff_fst).add contMDiff_mulVec_rot_euclideanSpace)

/-- For fixed `x : EuclideanSpace ℝ (Fin 3)`, the map `T ↦ T⁻¹ • x` is `C^∞`. -/
theorem contMDiff_inv_smul_euclideanSpace (x : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff model3 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun T : Group3 ↦ T⁻¹ • x) :=
  contMDiff_smul_euclideanSpace.comp ((contMDiff_inv model3 ∞).prodMk contMDiff_const)

/-! ### 4. Stabilizer of the origin and quotient
$\mathbb{R}^3 \simeq \mathrm{SE}(3)/\mathrm{SO}(3)$ -/

/-- Characterization of the stabilizer of `0 : EuclideanSpace ℝ (Fin 3)` in `Group3`. -/
@[grind =]
theorem mem_stabilizer_zero_iff (T : Group3) :
    T ∈ MulAction.stabilizer Group3 (0 : EuclideanSpace ℝ (Fin 3)) ↔ T.trans = 0 := by
  simp [MulAction.mem_stabilizer_iff, WithLp.ext_iff, smul_def]

/-- Group isomorphism between the stabilizer of `0` in `Group3` and `SO(3)`. -/
def stabilizerZeroEquivSO3 :
    MulAction.stabilizer Group3 (0 : EuclideanSpace ℝ (Fin 3)) ≃*
      Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun T := T.1.rot
  invFun R := ⟨⟨R, 0⟩, (mem_stabilizer_zero_iff ⟨R, 0⟩).mpr rfl⟩
  left_inv T := by
    ext1
    ext1
    · rfl
    · exact ((mem_stabilizer_zero_iff T.1).mp T.2).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `stabilizerZeroEquivSO3`. -/
@[simp, grind =]
theorem stabilizerZeroEquivSO3_apply
    (T : MulAction.stabilizer Group3 (0 : EuclideanSpace ℝ (Fin 3))) :
    stabilizerZeroEquivSO3 T = T.1.rot := by rfl

/-- Inverse evaluation of `stabilizerZeroEquivSO3`. -/
@[simp, grind =]
theorem stabilizerZeroEquivSO3_symm_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (stabilizerZeroEquivSO3.symm R : Group3) = ⟨R, 0⟩ := by rfl

/-- Canonical bijection $\mathbb{R}^3 \simeq \mathrm{SE}(3)/\mathrm{SO}(3)$. -/
def euclideanSpaceEquivGroup3QuotStabilizer :
    EuclideanSpace ℝ (Fin 3) ≃
      Group3 ⧸ MulAction.stabilizer Group3 (0 : EuclideanSpace ℝ (Fin 3)) where
  toFun x := (⟨1, WithLp.ofLp x⟩ : Group3)
  invFun := Quotient.lift (fun T : Group3 ↦ T • (0 : EuclideanSpace ℝ (Fin 3)))
    fun T₁ T₂ h ↦ by
      have hmem : T₁⁻¹ * T₂ ∈ MulAction.stabilizer Group3 (0 : EuclideanSpace ℝ (Fin 3)) :=
        (QuotientGroup.leftRel_apply).mp h
      rw [MulAction.mem_stabilizer_iff] at hmem
      have hact : T₁ • (0 : EuclideanSpace ℝ (Fin 3)) =
          T₁ • ((T₁⁻¹ * T₂) • (0 : EuclideanSpace ℝ (Fin 3))) :=
        congrArg (T₁ • ·) hmem.symm
      rwa [← mul_smul, mul_inv_cancel_left] at hact
  left_inv x := by
    change (⟨1, WithLp.ofLp x⟩ : Group3) • (0 : EuclideanSpace ℝ (Fin 3)) = x
    ext i; simp [smul_def]
  right_inv q := by
    refine Quotient.inductionOn q fun T ↦ ?_
    change ((⟨1, WithLp.ofLp (T • (0 : EuclideanSpace ℝ (Fin 3)))⟩ : Group3) :
      Group3 ⧸ MulAction.stabilizer Group3 (0 : EuclideanSpace ℝ (Fin 3))) = T
    rw [QuotientGroup.eq, mem_stabilizer_zero_iff, mul_trans, inv_trans, inv_rot]
    simp [smul_def]

/-- Evaluation of `euclideanSpaceEquivGroup3QuotStabilizer`. -/
@[simp, grind =]
theorem euclideanSpaceEquivGroup3QuotStabilizer_apply (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanSpaceEquivGroup3QuotStabilizer x = (⟨1, WithLp.ofLp x⟩ : Group3) := by rfl

/-- Evaluation of `euclideanSpaceEquivGroup3QuotStabilizer.symm` on cosets. -/
@[simp, grind =]
theorem euclideanSpaceEquivGroup3QuotStabilizer_symm_mk (T : Group3) :
    euclideanSpaceEquivGroup3QuotStabilizer.symm
      (T : Group3 ⧸ MulAction.stabilizer Group3 (0 : EuclideanSpace ℝ (Fin 3))) =
        T • (0 : EuclideanSpace ℝ (Fin 3)) := by rfl

/-- `euclideanSpaceEquivGroup3QuotStabilizer` is `Group3`-equivariant. -/
theorem euclideanSpaceEquivGroup3QuotStabilizer_smul
    (T : Group3) (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanSpaceEquivGroup3QuotStabilizer (T • x) =
      T • euclideanSpaceEquivGroup3QuotStabilizer x := by
  change ((⟨1, WithLp.ofLp (T • x)⟩ : Group3) :
      Group3 ⧸ MulAction.stabilizer Group3 (0 : EuclideanSpace ℝ (Fin 3))) =
    ((T * ⟨1, WithLp.ofLp x⟩ : Group3) :
      Group3 ⧸ MulAction.stabilizer Group3 (0 : EuclideanSpace ℝ (Fin 3)))
  rw [QuotientGroup.eq, mem_stabilizer_zero_iff, mul_trans, inv_trans, inv_rot, mul_trans]
  simp [smul_def]

/-! ### 5. Tangent space at the identity, `Twist3` equivalence, and curve velocity bridge -/

section TangentSpaceBridge

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

private def seProdEquivTwist3 :
    (LieAlgebra.Orthogonal.so (Fin 3) ℝ × (Fin 3 → ℝ)) ≃ₗ[ℝ] Twist3 where
  toFun p := ⟨p.2, (TauCeti.soThreeEquiv ℝ).symm p.1⟩
  invFun ξ := (TauCeti.soThreeEquiv ℝ ξ.angular, ξ.linear)
  left_inv p := Prod.ext ((TauCeti.soThreeEquiv ℝ).apply_symm_apply p.1) rfl
  right_inv ξ := Twist3.ext rfl ((TauCeti.soThreeEquiv ℝ).symm_apply_apply ξ.angular)
  map_add' _ _ := Twist3.ext rfl (map_add _ _ _)
  map_smul' _ _ := Twist3.ext rfl (map_smul _ _ _)

/-- Canonical `ℝ`-linear isomorphism identifying `TangentSpace model3 (1 : Group3)` with
`Twist3` ($\mathfrak{se}(3)$). -/
noncomputable def tangentSpaceOneEquivTwist3 :
    TangentSpace model3 (1 : Group3) ≃ₗ[ℝ] Twist3 :=
  (Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv 3).toLinearEquiv.trans
    ((LieAlgebra.SpecialEuclidean.seLinearEquiv 3).trans seProdEquivTwist3)

private lemma hat_seProdEquivTwist3
    (p : LieAlgebra.Orthogonal.so (Fin 3) ℝ × (Fin 3 → ℝ)) :
    (seProdEquivTwist3 p).hat = Matrix.affineLieMatrix p.1.1 p.2 := by
  ext i j
  have hcross :
      TauCeti.crossProductMatrix ℝ ((TauCeti.soThreeEquiv ℝ).symm p.1) = p.1.1 := by
    rw [← TauCeti.coe_soThreeEquiv, LinearEquiv.apply_symm_apply]
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last =>
      rw [Twist3.hat_last_last, Matrix.affineLieMatrix_last_last]
    | cast j =>
      rw [Twist3.hat_last_castSucc, Matrix.affineLieMatrix_last_castSucc]
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [Twist3.hat_castSucc_last, Matrix.affineLieMatrix_castSucc_last]
      rfl
    | cast j =>
      simp only [Twist3.hat_castSucc_castSucc, Matrix.affineLieMatrix_castSucc_castSucc,
        seProdEquivTwist3]
      exact congrFun (congrFun hcross i) j

/-- Matrix representation `(tangentSpaceOneEquivTwist3 v).hat` equals the embedded Lie algebra
matrix of `v` under `Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv 3`. -/
@[simp, grind =]
theorem toHomMatrix_tangentSpaceOneEquivTwist3_hat (v : TangentSpace model3 (1 : Group3)) :
    (tangentSpaceOneEquivTwist3 v).hat =
      (Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv 3
        (v : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3)) :
        Matrix (Fin 4) (Fin 4) ℝ) := by
  let X := Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv 3
    (v : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3))
  change (seProdEquivTwist3 (LieAlgebra.SpecialEuclidean.seLinearEquiv 3 X)).hat = X.1
  rw [hat_seProdEquivTwist3, LieAlgebra.SpecialEuclidean.seLinearEquiv_apply]
  exact ((Matrix.eq_affineLieMatrix_iff X.1).mpr X.2.2).symm

/-- Linear-velocity component of `tangentSpaceOneEquivTwist3 v`. -/
theorem tangentSpaceOneEquivTwist3_linear (v : TangentSpace model3 (1 : Group3)) :
    (tangentSpaceOneEquivTwist3 v).linear =
      Matrix.seTransVec
        (Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv 3
          (v : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3)) :
          Matrix (Fin 4) (Fin 4) ℝ) := by
  have h := congrArg Matrix.seTransVec (toHomMatrix_tangentSpaceOneEquivTwist3_hat v)
  ext i
  have hi := congrFun h i
  simpa only [Matrix.seTransVec_apply, Twist3.hat_castSucc_last] using hi

/-- Skew-symmetric matrix of the angular velocity `(tangentSpaceOneEquivTwist3 v).angular`. -/
theorem crossProductMatrix_tangentSpaceOneEquivTwist3_angular
    (v : TangentSpace model3 (1 : Group3)) :
    TauCeti.crossProductMatrix ℝ (tangentSpaceOneEquivTwist3 v).angular =
      Matrix.seRotBlock
        (Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv 3
          (v : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3)) :
          Matrix (Fin 4) (Fin 4) ℝ) := by
  have h := congrArg Matrix.seRotBlock (toHomMatrix_tangentSpaceOneEquivTwist3_hat v)
  ext i j
  have hij := congrFun (congrFun h i) j
  simpa only [Matrix.seRotBlock_apply, Twist3.hat_castSucc_castSucc] using hij

end TangentSpaceBridge

section AdjointUniqueness

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma mem_so3_diag_one_neg_neg :
    !![(1 : ℝ), 0, 0; 0, -1, 0; 0, 0, -1] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]

private lemma mem_so3_diag_neg_one_neg :
    !![(-1 : ℝ), 0, 0; 0, 1, 0; 0, 0, -1] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]

private lemma mem_so3_diag_neg_neg_one :
    !![(-1 : ℝ), 0, 0; 0, -1, 0; 0, 0, 1] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]

private lemma mem_so3_cyc :
    !![(0 : ℝ), 0, 1; 1, 0, 0; 0, 1, 0] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]

private lemma linear_comm_so3_eq_smul (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hT : ∀ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ v : Fin 3 → ℝ,
      T (Q.1 *ᵥ v) = Q.1 *ᵥ T v) :
    ∃ c : ℝ, ∀ v : Fin 3 → ℝ, T v = c • v := by
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  let e₁ : Fin 3 → ℝ := ![0, 1, 0]
  let e₂ : Fin 3 → ℝ := ![0, 0, 1]
  let Q₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨_, mem_so3_diag_one_neg_neg⟩
  let Q₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨_, mem_so3_diag_neg_one_neg⟩
  let Q₃ : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨_, mem_so3_diag_neg_neg_one⟩
  let Qc : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨_, mem_so3_cyc⟩
  have hQ₁e₀ : Q₁.1 *ᵥ e₀ = e₀ := by
    ext i; fin_cases i <;> simp [Q₁, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQ₂e₁ : Q₂.1 *ᵥ e₁ = e₁ := by
    ext i; fin_cases i <;> simp [Q₂, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQ₃e₂ : Q₃.1 *ᵥ e₂ = e₂ := by
    ext i; fin_cases i <;> simp [Q₃, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQce₀ : Qc.1 *ᵥ e₀ = e₁ := by
    ext i; fin_cases i <;> simp [Qc, e₀, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQce₁ : Qc.1 *ᵥ e₁ = e₂ := by
    ext i; fin_cases i <;> simp [Qc, e₁, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h0_1 : T e₀ 1 = 0 := by
    have h := congrFun (hT Q₁ e₀) 1
    rw [hQ₁e₀] at h
    have hm : (Q₁.1 *ᵥ T e₀) 1 = -(T e₀ 1) := by
      simp [Q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  have h0_2 : T e₀ 2 = 0 := by
    have h := congrFun (hT Q₁ e₀) 2
    rw [hQ₁e₀] at h
    have hm : (Q₁.1 *ᵥ T e₀) 2 = -(T e₀ 2) := by
      simp [Q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  have h1_0 : T e₁ 0 = 0 := by
    have h := congrFun (hT Q₂ e₁) 0
    rw [hQ₂e₁] at h
    have hm : (Q₂.1 *ᵥ T e₁) 0 = -(T e₁ 0) := by
      simp [Q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  have h1_2 : T e₁ 2 = 0 := by
    have h := congrFun (hT Q₂ e₁) 2
    rw [hQ₂e₁] at h
    have hm : (Q₂.1 *ᵥ T e₁) 2 = -(T e₁ 2) := by
      simp [Q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  have h2_0 : T e₂ 0 = 0 := by
    have h := congrFun (hT Q₃ e₂) 0
    rw [hQ₃e₂] at h
    have hm : (Q₃.1 *ᵥ T e₂) 0 = -(T e₂ 0) := by
      simp [Q₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  have h2_1 : T e₂ 1 = 0 := by
    have h := congrFun (hT Q₃ e₂) 1
    rw [hQ₃e₂] at h
    have hm : (Q₃.1 *ᵥ T e₂) 1 = -(T e₂ 1) := by
      simp [Q₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  have h1_1 : T e₁ 1 = T e₀ 0 := by
    have h := congrFun (hT Qc e₀) 1
    rw [hQce₀] at h
    have hm : (Qc.1 *ᵥ T e₀) 1 = T e₀ 0 := by
      simp [Qc, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  have h2_2 : T e₂ 2 = T e₀ 0 := by
    have h := congrFun (hT Qc e₁) 2
    rw [hQce₁] at h
    have hm : (Qc.1 *ᵥ T e₁) 2 = T e₁ 1 := by
      simp [Qc, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  refine ⟨T e₀ 0, fun v ↦ ?_⟩
  have hv : v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ := by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul]
  ext i
  fin_cases i <;>
    simp [e₀, e₁, e₂, h0_1, h0_2, h1_0, h1_2, h2_0, h2_1, h1_1, h2_2, mul_comm]

private noncomputable def seTransElem (w : Fin 3 → ℝ) : LieAlgebra.SpecialEuclidean.se 3 :=
  ⟨Matrix.affineLieMatrix 0 w, LieAlgebra.SpecialEuclidean.affineLieMatrix_mem_se (zero_mem _) w⟩

private noncomputable def seRotElem (u : Fin 3 → ℝ) : LieAlgebra.SpecialEuclidean.se 3 :=
  ⟨Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ u) 0,
    LieAlgebra.SpecialEuclidean.affineLieMatrix_mem_se (TauCeti.crossProductMatrix_mem_so u) 0⟩

private lemma se3_lieEquiv_eq_refl_of_comm_seAd
    (Ψ : LieAlgebra.SpecialEuclidean.se 3 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialEuclidean.se 3)
    (hΨ : ∀ (g : Matrix.specialEuclideanSubgroup 3) (X : LieAlgebra.SpecialEuclidean.se 3),
      Ψ (LieAlgebra.SpecialEuclidean.seAd g X) = LieAlgebra.SpecialEuclidean.seAd g (Ψ X)) :
    Ψ = LieEquiv.refl := by
  have htrans_diff (X : LieAlgebra.SpecialEuclidean.se 3) (p : Fin 3 → ℝ) :
      Ψ (seTransElem (-(Matrix.seRotBlock X.1 *ᵥ p))) =
        seTransElem (-(Matrix.seRotBlock (Ψ X).1 *ᵥ p)) := by
    have hX : X = ⟨Matrix.affineLieMatrix (Matrix.seRotBlock X.1) (Matrix.seTransVec X.1),
        by rw [← (Matrix.eq_affineLieMatrix_iff X.1).mpr X.2.2]; exact X.2⟩ :=
      Subtype.ext ((Matrix.eq_affineLieMatrix_iff X.1).mpr X.2.2)
    have hΨX : Ψ X =
        ⟨Matrix.affineLieMatrix (Matrix.seRotBlock (Ψ X).1) (Matrix.seTransVec (Ψ X).1),
          by rw [← (Matrix.eq_affineLieMatrix_iff (Ψ X).1).mpr (Ψ X).2.2]; exact (Ψ X).2⟩ :=
      Subtype.ext ((Matrix.eq_affineLieMatrix_iff (Ψ X).1).mpr (Ψ X).2.2)
    have hLHS : LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk 1 p) X - X =
        seTransElem (-(Matrix.seRotBlock X.1 *ᵥ p)) := by
      apply Subtype.ext
      change (LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk 1 p) X :
          Matrix (Fin 4) (Fin 4) ℝ) - X.1 = Matrix.affineLieMatrix 0 (-(Matrix.seRotBlock X.1 *ᵥ p))
      conv_lhs =>
        rw [hX, LieAlgebra.SpecialEuclidean.coe_seAd_seMk_affineLieMatrix 1 p
          (Matrix.seRotBlock X.1) X.2.1 (Matrix.seTransVec X.1)]
      simp only [OneMemClass.coe_one, one_mul, Matrix.transpose_one, Matrix.mul_one,
        ← Matrix.affineLieMatrix_sub, sub_self]
      congr 1
      rw [Matrix.one_mulVec]
      abel
    have hRHS : LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk 1 p) (Ψ X) - Ψ X =
        seTransElem (-(Matrix.seRotBlock (Ψ X).1 *ᵥ p)) := by
      apply Subtype.ext
      change (LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk 1 p) (Ψ X) :
          Matrix (Fin 4) (Fin 4) ℝ) - (Ψ X).1 =
        Matrix.affineLieMatrix 0 (-(Matrix.seRotBlock (Ψ X).1 *ᵥ p))
      conv_lhs =>
        rw [hΨX, LieAlgebra.SpecialEuclidean.coe_seAd_seMk_affineLieMatrix 1 p
          (Matrix.seRotBlock (Ψ X).1) (Ψ X).2.1 (Matrix.seTransVec (Ψ X).1)]
      simp only [OneMemClass.coe_one, one_mul, Matrix.transpose_one, Matrix.mul_one,
        ← Matrix.affineLieMatrix_sub, sub_self]
      congr 1
      rw [Matrix.one_mulVec]
      abel
    have heq : Ψ (LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk 1 p) X - X) =
        LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk 1 p) (Ψ X) - Ψ X := by
      rw [map_sub, hΨ]
    rwa [hLHS, hRHS] at heq
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  let e₁ : Fin 3 → ℝ := ![0, 1, 0]
  let e₂ : Fin 3 → ℝ := ![0, 0, 1]
  have hrot_trans_zero (w : Fin 3 → ℝ) :
      Matrix.seRotBlock (Ψ (seTransElem w)).1 = 0 := by
    have h0 : Matrix.seRotBlock (Ψ (seTransElem e₀)).1 = 0 := by
      have h := htrans_diff (seRotElem e₁) (-e₂)
      have hmul : -(TauCeti.crossProductMatrix ℝ e₁ *ᵥ (-e₂)) = e₀ := by
        ext i; fin_cases i <;>
          simp [e₀, e₁, e₂, TauCeti.crossProductMatrix_apply]
      simp only [seRotElem, Matrix.seRotBlock_affineLieMatrix, hmul] at h
      rw [h]
      simp [seTransElem]
    have h1 : Matrix.seRotBlock (Ψ (seTransElem e₁)).1 = 0 := by
      have h := htrans_diff (seRotElem e₂) (-e₀)
      have hmul : -(TauCeti.crossProductMatrix ℝ e₂ *ᵥ (-e₀)) = e₁ := by
        ext i; fin_cases i <;>
          simp [e₀, e₁, e₂, TauCeti.crossProductMatrix_apply]
      simp only [seRotElem, Matrix.seRotBlock_affineLieMatrix, hmul] at h
      rw [h]
      simp [seTransElem]
    have h2 : Matrix.seRotBlock (Ψ (seTransElem e₂)).1 = 0 := by
      have h := htrans_diff (seRotElem e₀) (-e₁)
      have hmul : -(TauCeti.crossProductMatrix ℝ e₀ *ᵥ (-e₁)) = e₂ := by
        ext i; fin_cases i <;>
          simp [e₀, e₁, e₂, TauCeti.crossProductMatrix_apply]
      simp only [seRotElem, Matrix.seRotBlock_affineLieMatrix, hmul] at h
      rw [h]
      simp [seTransElem]
    have hw : w = w 0 • e₀ + w 1 • e₁ + w 2 • e₂ := by
      ext i; fin_cases i <;> simp [e₀, e₁, e₂]
    have hsum : seTransElem w =
        w 0 • seTransElem e₀ + w 1 • seTransElem e₁ + w 2 • seTransElem e₂ := by
      apply Subtype.ext
      change Matrix.affineLieMatrix 0 w =
        w 0 • Matrix.affineLieMatrix 0 e₀ + w 1 • Matrix.affineLieMatrix 0 e₁ +
          w 2 • Matrix.affineLieMatrix 0 e₂
      rw [← Matrix.affineLieMatrix_smul, ← Matrix.affineLieMatrix_smul,
        ← Matrix.affineLieMatrix_smul, ← Matrix.affineLieMatrix_add, ← Matrix.affineLieMatrix_add]
      simp only [smul_zero, add_zero, ← hw]
    rw [hsum, map_add, map_add, map_smul, map_smul, map_smul]
    simp [h0, h1, h2]
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun w ↦ Matrix.seTransVec (Ψ (seTransElem w)).1
      map_add' := fun w₁ w₂ ↦ by
        have h : seTransElem (w₁ + w₂) = seTransElem w₁ + seTransElem w₂ := by
          apply Subtype.ext
          change Matrix.affineLieMatrix 0 (w₁ + w₂) =
            Matrix.affineLieMatrix 0 w₁ + Matrix.affineLieMatrix 0 w₂
          rw [← Matrix.affineLieMatrix_add, add_zero]
        rw [h, map_add]
        simp
      map_smul' := fun c w ↦ by
        have h : seTransElem (c • w) = c • seTransElem w := by
          apply Subtype.ext
          change Matrix.affineLieMatrix 0 (c • w) = c • Matrix.affineLieMatrix 0 w
          rw [← Matrix.affineLieMatrix_smul, smul_zero]
        rw [h, map_smul]
        simp }
  have hT_comm : ∀ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ v : Fin 3 → ℝ,
      T (Q.1 *ᵥ v) = Q.1 *ᵥ T v := fun Q v ↦ by
    have hse := hΨ (Matrix.seMk Q 0) (seTransElem v)
    have hL : LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk Q 0) (seTransElem v) =
        seTransElem (Q.1 *ᵥ v) := by
      apply Subtype.ext
      change (LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk Q 0) (seTransElem v) :
          Matrix (Fin 4) (Fin 4) ℝ) = Matrix.affineLieMatrix 0 (Q.1 *ᵥ v)
      have hsub := LieAlgebra.SpecialEuclidean.coe_seAd_seMk_affineLieMatrix Q 0 0
        (zero_mem (LieAlgebra.Orthogonal.so (Fin 3) ℝ)) v
      simpa only [seTransElem, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec,
        sub_zero] using hsub
    have hΨv : Ψ (seTransElem v) = seTransElem (T v) := by
      apply Subtype.ext
      have heq := (Matrix.eq_affineLieMatrix_iff (Ψ (seTransElem v)).1).mpr
        (Ψ (seTransElem v)).2.2
      rw [hrot_trans_zero v] at heq
      exact heq
    have hR : LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk Q 0) (Ψ (seTransElem v)) =
        seTransElem (Q.1 *ᵥ T v) := by
      apply Subtype.ext
      rw [hΨv]
      change (LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk Q 0) (seTransElem (T v)) :
          Matrix (Fin 4) (Fin 4) ℝ) = Matrix.affineLieMatrix 0 (Q.1 *ᵥ T v)
      have hsub := LieAlgebra.SpecialEuclidean.coe_seAd_seMk_affineLieMatrix Q 0 0
        (zero_mem (LieAlgebra.Orthogonal.so (Fin 3) ℝ)) (T v)
      simpa only [seTransElem, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec,
        sub_zero] using hsub
    rw [hL, hR] at hse
    have := congrArg (fun Y : LieAlgebra.SpecialEuclidean.se 3 ↦ Matrix.seTransVec Y.1) hse
    simpa [T, seTransElem] using this
  obtain ⟨lam, hlam⟩ := linear_comm_so3_eq_smul T hT_comm
  have hΨ_trans (w : Fin 3 → ℝ) : Ψ (seTransElem w) = seTransElem (lam • w) := by
    apply Subtype.ext
    have heq := (Matrix.eq_affineLieMatrix_iff (Ψ (seTransElem w)).1).mpr (Ψ (seTransElem w)).2.2
    rw [hrot_trans_zero w] at heq
    change (Ψ (seTransElem w)).1 = Matrix.affineLieMatrix 0 (lam • w)
    rw [← hlam w]
    exact heq
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hz : Ψ (seTransElem e₀) = Ψ 0 := by
      rw [hΨ_trans e₀, h0, zero_smul, map_zero]
      apply Subtype.ext; simp [seTransElem]
    have hinj := Ψ.injective hz
    have he0 := congrArg (fun Y : LieAlgebra.SpecialEuclidean.se 3 ↦ Matrix.seTransVec Y.1) hinj
    simp only [seTransElem, Matrix.seTransVec_affineLieMatrix, ZeroMemClass.coe_zero,
      Matrix.seTransVec_zero] at he0
    have h10 := congrFun he0 0
    simp [e₀] at h10
  have hrot_eq_lam (X : LieAlgebra.SpecialEuclidean.se 3) :
      Matrix.seRotBlock (Ψ X).1 = lam • Matrix.seRotBlock X.1 := by
    ext i j
    have hdiff := congrArg (fun Y : LieAlgebra.SpecialEuclidean.se 3 ↦ Matrix.seTransVec Y.1)
      (htrans_diff X (Pi.single j 1))
    rw [hΨ_trans] at hdiff
    simp only [seTransElem, Matrix.seTransVec_affineLieMatrix] at hdiff
    have hi := congrFun hdiff i
    simpa [Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul] using hi.symm
  have hlam_one : lam = 1 := by
    have hlie : Ψ ⁅seRotElem e₀, seRotElem e₁⁆ = ⁅Ψ (seRotElem e₀), Ψ (seRotElem e₁)⁆ :=
      Ψ.map_lie (seRotElem e₀) (seRotElem e₁)
    have hbr := congrArg (fun Y : LieAlgebra.SpecialEuclidean.se 3 ↦ Matrix.seRotBlock Y.1) hlie
    have hLHS : Matrix.seRotBlock (Ψ ⁅seRotElem e₀, seRotElem e₁⁆).1 =
        lam • ⁅TauCeti.crossProductMatrix ℝ e₀, TauCeti.crossProductMatrix ℝ e₁⁆ := by
      rw [hrot_eq_lam]
      change lam • Matrix.seRotBlock ⁅(seRotElem e₀).1, (seRotElem e₁).1⁆ = _
      simp [seRotElem, LieAlgebra.SpecialEuclidean.bracket_affineLieMatrix]
    have hRHS : Matrix.seRotBlock ⁅Ψ (seRotElem e₀), Ψ (seRotElem e₁)⁆.1 =
        (lam * lam) • ⁅TauCeti.crossProductMatrix ℝ e₀, TauCeti.crossProductMatrix ℝ e₁⁆ := by
      change Matrix.seRotBlock ⁅(Ψ (seRotElem e₀)).1, (Ψ (seRotElem e₁)).1⁆ = _
      have hX0 := (Matrix.eq_affineLieMatrix_iff (Ψ (seRotElem e₀)).1).mpr (Ψ (seRotElem e₀)).2.2
      have hX1 := (Matrix.eq_affineLieMatrix_iff (Ψ (seRotElem e₁)).1).mpr (Ψ (seRotElem e₁)).2.2
      conv_lhs => rw [hX0, hX1]
      rw [LieAlgebra.SpecialEuclidean.bracket_affineLieMatrix, Matrix.seRotBlock_affineLieMatrix,
        hrot_eq_lam, hrot_eq_lam]
      simp [seRotElem, smul_lie, lie_smul, smul_smul]
    rw [hLHS, hRHS] at hbr
    have h01 := congrFun (congrFun hbr 0) 1
    have hbr_mat : ⁅TauCeti.crossProductMatrix ℝ e₀, TauCeti.crossProductMatrix ℝ e₁⁆ =
        TauCeti.crossProductMatrix ℝ e₂ := by
      rw [← TauCeti.coe_soThreeEquiv, ← TauCeti.coe_soThreeEquiv, ← TauCeti.coe_soThreeEquiv,
        ← LieSubalgebra.coe_bracket, TauCeti.lie_soThreeEquiv]
      congr 2
      ext i; fin_cases i <;> simp [e₀, e₁, e₂, crossProduct]
    have hent : (⁅TauCeti.crossProductMatrix ℝ e₀, TauCeti.crossProductMatrix ℝ e₁⁆) 0 1 =
        (-1 : ℝ) := by
      rw [hbr_mat]
      simp [e₂, TauCeti.crossProductMatrix_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, hent] at h01
    exact mul_left_cancel₀ hlam_ne (by linarith)
  have hrot_eq (X : LieAlgebra.SpecialEuclidean.se 3) :
      Matrix.seRotBlock (Ψ X).1 = Matrix.seRotBlock X.1 := by
    rw [hrot_eq_lam, hlam_one, one_smul]
  have htrans_id (w : Fin 3 → ℝ) : Ψ (seTransElem w) = seTransElem w := by
    rw [hΨ_trans, hlam_one, one_smul]
  let S : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun u ↦ Matrix.seTransVec (Ψ (seRotElem u)).1
      map_add' := fun u₁ u₂ ↦ by
        have h : seRotElem (u₁ + u₂) = seRotElem u₁ + seRotElem u₂ := by
          apply Subtype.ext
          change Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ (u₁ + u₂)) 0 =
            Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ u₁) 0 +
              Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ u₂) 0
          rw [map_add, ← Matrix.affineLieMatrix_add, add_zero]
        rw [h, map_add]
        simp
      map_smul' := fun c u ↦ by
        have h : seRotElem (c • u) = c • seRotElem u := by
          apply Subtype.ext
          change Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ (c • u)) 0 =
            c • Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ u) 0
          rw [map_smul, ← Matrix.affineLieMatrix_smul, smul_zero]
        rw [h, map_smul]
        simp }
  have hS_comm : ∀ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ u : Fin 3 → ℝ,
      S (Q.1 *ᵥ u) = Q.1 *ᵥ S u := fun Q u ↦ by
    have hse := hΨ (Matrix.seMk Q 0) (seRotElem u)
    have hconj := Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup Q.2 u
    have hL : LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk Q 0) (seRotElem u) =
        seRotElem (Q.1 *ᵥ u) := by
      apply Subtype.ext
      change (LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk Q 0) (seRotElem u) :
          Matrix (Fin 4) (Fin 4) ℝ) =
        Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ (Q.1 *ᵥ u)) 0
      have hsub := LieAlgebra.SpecialEuclidean.coe_seAd_seMk_affineLieMatrix Q 0
        (TauCeti.crossProductMatrix ℝ u) (TauCeti.crossProductMatrix_mem_so u) 0
      simpa only [seRotElem, hconj, Matrix.mulVec_zero, sub_zero] using hsub
    have hΨu : Ψ (seRotElem u) =
        ⟨Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ u) (S u),
          LieAlgebra.SpecialEuclidean.affineLieMatrix_mem_se
            (TauCeti.crossProductMatrix_mem_so u) (S u)⟩ := by
      apply Subtype.ext
      have heq := (Matrix.eq_affineLieMatrix_iff (Ψ (seRotElem u)).1).mpr (Ψ (seRotElem u)).2.2
      have hr : Matrix.seRotBlock (Ψ (seRotElem u)).1 = TauCeti.crossProductMatrix ℝ u := by
        simpa [seRotElem] using hrot_eq (seRotElem u)
      rw [hr] at heq
      exact heq
    have hR : Matrix.seTransVec (LieAlgebra.SpecialEuclidean.seAd (Matrix.seMk Q 0)
        (Ψ (seRotElem u)) : Matrix (Fin 4) (Fin 4) ℝ) = Q.1 *ᵥ S u := by
      rw [hΨu, LieAlgebra.SpecialEuclidean.coe_seAd_seMk_affineLieMatrix Q 0
        (TauCeti.crossProductMatrix ℝ u) (TauCeti.crossProductMatrix_mem_so u) (S u)]
      simp
    rw [hL] at hse
    have := congrArg (fun Y : LieAlgebra.SpecialEuclidean.se 3 ↦ Matrix.seTransVec Y.1) hse
    rw [hR] at this
    exact this
  obtain ⟨mu, hmu⟩ := linear_comm_so3_eq_smul S hS_comm
  have hΨ_rot_eq (u : Fin 3 → ℝ) :
      Ψ (seRotElem u) =
        ⟨Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ u) (mu • u),
          LieAlgebra.SpecialEuclidean.affineLieMatrix_mem_se
            (TauCeti.crossProductMatrix_mem_so u) (mu • u)⟩ := by
    apply Subtype.ext
    have heq := (Matrix.eq_affineLieMatrix_iff (Ψ (seRotElem u)).1).mpr (Ψ (seRotElem u)).2.2
    have hr : Matrix.seRotBlock (Ψ (seRotElem u)).1 = TauCeti.crossProductMatrix ℝ u := by
      simpa [seRotElem] using hrot_eq (seRotElem u)
    rw [hr] at heq
    change (Ψ (seRotElem u)).1 = Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ u) (mu • u)
    rw [← hmu u]
    exact heq
  have hmu_zero : mu = 0 := by
    have hlie : Ψ ⁅seRotElem e₀, seRotElem e₁⁆ = ⁅Ψ (seRotElem e₀), Ψ (seRotElem e₁)⁆ :=
      Ψ.map_lie (seRotElem e₀) (seRotElem e₁)
    have ht := congrArg (fun Y : LieAlgebra.SpecialEuclidean.se 3 ↦ Matrix.seTransVec Y.1) hlie
    have hcross01 : TauCeti.crossProductMatrix ℝ e₀ *ᵥ e₁ = e₂ := by
      ext i; fin_cases i <;> simp [e₀, e₁, e₂, TauCeti.crossProductMatrix_apply]
    have hcross10 : TauCeti.crossProductMatrix ℝ e₁ *ᵥ e₀ = -e₂ := by
      ext i; fin_cases i <;> simp [e₀, e₁, e₂, TauCeti.crossProductMatrix_apply]
    have hbr01 : ⁅seRotElem e₀, seRotElem e₁⁆ = seRotElem e₂ := by
      apply Subtype.ext
      change ⁅(seRotElem e₀).1, (seRotElem e₁).1⁆ = (seRotElem e₂).1
      simp only [seRotElem, LieAlgebra.SpecialEuclidean.bracket_affineLieMatrix,
        Matrix.mulVec_zero, sub_self]
      congr 1
      rw [← TauCeti.coe_soThreeEquiv, ← TauCeti.coe_soThreeEquiv, ← TauCeti.coe_soThreeEquiv,
        ← LieSubalgebra.coe_bracket, TauCeti.lie_soThreeEquiv]
      congr 2
      ext i; fin_cases i <;> simp [e₀, e₁, e₂, crossProduct]
    rw [hbr01, hΨ_rot_eq e₂, hΨ_rot_eq e₀, hΨ_rot_eq e₁] at ht
    simp only [Matrix.seTransVec_affineLieMatrix] at ht
    change mu • e₂ =
      Matrix.seTransVec
        ⁅Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ e₀) (mu • e₀),
          Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ e₁) (mu • e₁)⁆ at ht
    rw [LieAlgebra.SpecialEuclidean.bracket_affineLieMatrix,
      Matrix.seTransVec_affineLieMatrix, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hcross01, hcross10] at ht
    have h2 : mu * 1 = mu * 1 - mu * (-1) := by
      simpa [e₂] using congrFun ht 2
    linarith
  have hrot_id (u : Fin 3 → ℝ) : Ψ (seRotElem u) = seRotElem u := by
    rw [hΨ_rot_eq, hmu_zero, zero_smul]
    rfl
  apply LieEquiv.ext
  intro X
  let u := (TauCeti.soThreeEquiv ℝ).symm ⟨Matrix.seRotBlock X.1, X.2.1⟩
  have hu : TauCeti.crossProductMatrix ℝ u = Matrix.seRotBlock X.1 := by
    rw [← TauCeti.coe_soThreeEquiv, LinearEquiv.apply_symm_apply]
  have hXsplit : X = seRotElem u + seTransElem (Matrix.seTransVec X.1) := by
    apply Subtype.ext
    change X.1 = Matrix.affineLieMatrix (TauCeti.crossProductMatrix ℝ u) 0 +
      Matrix.affineLieMatrix 0 (Matrix.seTransVec X.1)
    rw [hu, ← Matrix.affineLieMatrix_add, add_zero, zero_add]
    exact (Matrix.eq_affineLieMatrix_iff X.1).mpr X.2.2
  rw [hXsplit, map_add, hrot_id u, htrans_id]
  rfl

private lemma specialEuclideanSubgroupLieAlgebraLieEquiv_eq_specialEuclideanLieEquiv
    (w : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3)) :
    Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv 3 w =
      Matrix.specialEuclideanLieEquiv 3
        ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := model3)
          (G := Matrix.specialEuclideanSubgroup 3)
          (ContMDiffMul.isInteriorPoint (I := model3) (n := ∞) (by simp)
            (1 : Matrix.specialEuclideanSubgroup 3))).symm w) := by
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra (I := model3)
    (G := Matrix.specialEuclideanSubgroup 3)
    (ContMDiffMul.isInteriorPoint (I := model3) (n := ∞) (by simp)
      (1 : Matrix.specialEuclideanSubgroup 3))
  let Φ₁ := Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv 3
  let Φ₂ : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3) ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialEuclidean.se 3 :=
    eG.symm.trans (Matrix.specialEuclideanLieEquiv 3)
  let Ψ : LieAlgebra.SpecialEuclidean.se 3 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialEuclidean.se 3 :=
    Φ₂.symm.trans Φ₁
  have hΨ : ∀ (g : Matrix.specialEuclideanSubgroup 3) (X : LieAlgebra.SpecialEuclidean.se 3),
      Ψ (LieAlgebra.SpecialEuclidean.seAd g X) = LieAlgebra.SpecialEuclidean.seAd g (Ψ X) := by
    intro g X
    have hAd2 : Φ₂ (TauCeti.Lie.adjointContinuousLinearMap g (Φ₂.symm X)) =
        LieAlgebra.SpecialEuclidean.seAd g X := by
      dsimp only [Φ₂, LieEquiv.trans_apply]
      have hderiv :
          eG.symm (TauCeti.Lie.adjointContinuousLinearMap g
            (eG ((Matrix.specialEuclideanLieEquiv 3).symm X))) =
          TauCeti.Lie.Ad g ((Matrix.specialEuclideanLieEquiv 3).symm X) := by
        apply eG.injective
        change eG (eG.symm _) = eG _
        rw [eG.apply_symm_apply, TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
          TauCeti.Lie.tangentAd_apply]
      have hsymm : eG.symm (Φ₂.symm X) = (Matrix.specialEuclideanLieEquiv 3).symm X := by
        have h : Φ₂ (eG ((Matrix.specialEuclideanLieEquiv 3).symm X)) = X := by
          dsimp only [Φ₂, LieEquiv.trans_apply]
          rw [eG.symm_apply_apply, LieEquiv.apply_symm_apply]
        have h' : Φ₂.symm X = eG ((Matrix.specialEuclideanLieEquiv 3).symm X) :=
          Φ₂.symm_apply_eq.mpr h.symm
        rw [h', eG.symm_apply_apply]
      have heq : eG ((Matrix.specialEuclideanLieEquiv 3).symm X) = Φ₂.symm X := by
        rw [← hsymm, eG.apply_symm_apply]
      rw [← heq, hderiv, Matrix.specialEuclideanLieEquiv_Ad, LieEquiv.apply_symm_apply]
    have hse2 : Φ₂.symm (LieAlgebra.SpecialEuclidean.seAd g X) =
        TauCeti.Lie.adjointContinuousLinearMap g (Φ₂.symm X) :=
      Φ₂.injective (by
        change Φ₂ (Φ₂.symm _) = Φ₂ _
        rw [Φ₂.apply_symm_apply, hAd2])
    dsimp only [Ψ, LieEquiv.trans_apply]
    rw [hse2]
    exact Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv_adjointContinuousLinearMap
      3 g (Φ₂.symm X)
  have hrefl := se3_lieEquiv_eq_refl_of_comm_seAd Ψ hΨ
  have h := congrArg (fun f : LieAlgebra.SpecialEuclidean.se 3 ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialEuclidean.se 3 ↦ f (Φ₂ w)) hrefl
  simpa [Ψ, Φ₁, Φ₂, eG] using h

end AdjointUniqueness

section OperatorExpBridge

open scoped Matrix.Norms.Operator

private structure MatExpTop4 where
  top : TopologicalSpace (Matrix (Fin 4) (Fin 4) ℝ)
  ring : let _ := top; IsTopologicalRing (Matrix (Fin 4) (Fin 4) ℝ)

private noncomputable abbrev linftyMatExpTop4 : MatExpTop4 :=
  let _ := Matrix.linftyOpTopologicalSpace (Fin 4) (Fin 4) ℝ
  ⟨inferInstance, inferInstance⟩

private noncomputable abbrev stdMatExpTop4 : MatExpTop4 :=
  ⟨inferInstance, inferInstance⟩

private lemma matExpTop4_eq
    {t₀ t₁ : TopologicalSpace (Matrix (Fin 4) (Fin 4) ℝ)} (ht : t₀ = t₁)
    {r₀ : let _ := t₀; IsTopologicalRing (Matrix (Fin 4) (Fin 4) ℝ)}
    {r₁ : let _ := t₁; IsTopologicalRing (Matrix (Fin 4) (Fin 4) ℝ)} :
    (⟨t₀, r₀⟩ : MatExpTop4) = ⟨t₁, r₁⟩ := by
  cases ht
  cases Subsingleton.elim r₀ r₁
  rfl

private lemma linftyMatExpTop4_eq_std : linftyMatExpTop4 = stdMatExpTop4 :=
  matExpTop4_eq (Matrix.linftyOpTopologicalSpace_eq (Fin 4) (Fin 4) ℝ)

section LinftyOpDeriv

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

private noncomputable def matrixEntry4OpCLM (i j : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma hasDerivAt_exp_smul_entry_linfty (Y : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    let _ := linftyMatExpTop4.top
    let _ := linftyMatExpTop4.ring
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Y) i j) (Y i j) 0 := by
  have h := TauCeti.hasDerivAt_expUnitHom_val_zero Y
  have h2 := (matrixEntry4OpCLM i j).hasFDerivAt.comp_hasDerivAt 0 h
  simp only [Function.comp_def, TauCeti.expUnitHom_apply, TauCeti.expUnit_coe] at h2
  exact h2

end LinftyOpDeriv

private lemma hasDerivAt_exp_smul_entry_std (Y : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Y) i j) (Y i j) 0 := by
  change (fun S : MatExpTop4 ↦
      let _ := S.top
      let _ := S.ring
      HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Y) i j) (Y i j) 0) stdMatExpTop4
  exact linftyMatExpTop4_eq_std ▸ hasDerivAt_exp_smul_entry_linfty Y i j

end OperatorExpBridge

section ExpCurveBridge

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private noncomputable def group3ExpCurve
    (v : TangentSpace model3 (1 : Group3)) (t : ℝ) : Group3 :=
  let w : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3) := v
  group3Diffeomorph.symm
    (mulInvariantExp (I := model3) (G := Matrix.specialEuclideanSubgroup 3) (t • w))

private lemma group3ExpCurve_zero (v : TangentSpace model3 (1 : Group3)) :
    group3ExpCurve v 0 = 1 := by
  let w : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3) := v
  have h0 : ((0 : ℝ) • w : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3)) = 0 :=
    zero_smul ℝ w
  change group3Diffeomorph.symm
    (mulInvariantExp (I := model3) (G := Matrix.specialEuclideanSubgroup 3) ((0 : ℝ) • w)) = 1
  rw [h0, mulInvariantExp_zero, coe_group3Diffeomorph_symm, map_one]

private lemma mfderiv_group3Diffeomorph_symm
    (g : Matrix.specialEuclideanSubgroup 3) (w : TangentSpace model3 g) :
    mfderiv model3 model3 group3Diffeomorph.symm g w = w := by
  have hwritten :
      writtenInExtChartAt model3 model3 g group3Diffeomorph.symm =ᶠ[𝓝 (extChartAt model3 g g)]
        id := by
    have hmem : extChartAt model3 g g ∈ (extChartAt model3 g).target :=
      (extChartAt model3 g).map_source (mem_extChartAt_source _)
    have hopen : IsOpen (extChartAt model3 g).target :=
      isOpen_extChartAt_target g
    filter_upwards [hopen.mem_nhds hmem] with y hy
    let e := group3MulEquivSubgroup.toHomeomorph
    have hext : extChartAt model3 (e.symm g) =
        e.toEquiv.transPartialEquiv (extChartAt model3 g) := by
      have h := e.pullbackChartedSpace_extChartAt model3 (e.symm g)
      simpa only [Homeomorph.apply_symm_apply] using h
    rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, coe_group3Diffeomorph_symm]
    change (extChartAt model3 (e.symm g)) (e.symm ((extChartAt model3 g).symm y)) = y
    rw [hext]
    simp only [Equiv.transPartialEquiv_apply, Homeomorph.coe_toEquiv]
    rw [e.apply_symm_apply]
    exact (extChartAt model3 g).right_inv hy
  rw [(group3Diffeomorph.symm.contMDiff.mdifferentiable (by simp) g).mfderiv_abuse]
  change fderivWithin ℝ (writtenInExtChartAt model3 model3 g group3Diffeomorph.symm)
      (Set.range model3) (extChartAt model3 g g) w = w
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have hf : HasFDerivAt (writtenInExtChartAt model3 model3 g group3Diffeomorph.symm)
      (ContinuousLinearMap.id ℝ _) (extChartAt model3 g g) :=
    (hasFDerivAt_id _).congr_of_eventuallyEq hwritten
  rw [hf.fderiv]
  rfl

private lemma hasMFDerivAt_group3ExpCurve (v : TangentSpace model3 (1 : Group3)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) model3 (group3ExpCurve v) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  let w : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3) := v
  let γ₁ : ℝ → Matrix.specialEuclideanSubgroup 3 :=
    fun t ↦ mulInvariantExp (I := model3) (G := Matrix.specialEuclideanSubgroup 3) (t • w)
  have hγ₁_deriv :
      HasMFDerivAt 𝓘(ℝ, ℝ) model3 γ₁ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
    hasMFDerivAt_mulInvariantExp_smul_zero (I := model3)
      (G := Matrix.specialEuclideanSubgroup 3) w
  have hγ₁_0 : γ₁ 0 = 1 := by
    simp [γ₁, zero_smul, mulInvariantExp_zero]
  have hφ_deriv :
      HasMFDerivAt model3 model3 group3Diffeomorph.symm (γ₁ 0)
        (ContinuousLinearMap.id ℝ Model3) := by
    rw [hγ₁_0]
    have hm := (group3Diffeomorph.symm.contMDiff.mdifferentiable (by simp) 1).hasMFDerivAt
    have hid : mfderiv model3 model3 group3Diffeomorph.symm 1 =
        ContinuousLinearMap.id ℝ Model3 := by
      ext u
      exact mfderiv_group3Diffeomorph_symm 1 u
    rwa [hid] at hm
  exact (hφ_deriv.comp 0 hγ₁_deriv).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma toHomMatrix_group3Diffeomorph_symm (g : Matrix.specialEuclideanSubgroup 3) :
    toHomMatrix (group3Diffeomorph.symm g) =
      ((g : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [coe_group3Diffeomorph_symm, group3MulEquivSubgroup_symm_apply,
    Matrix.coe_specialEuclideanSubgroup_eq]
  ext i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last =>
      rw [toHomMatrix_last_last, Matrix.affineHomogeneousMatrix_last_last]
    | cast j =>
      rw [toHomMatrix_last_castSucc, Matrix.affineHomogeneousMatrix_last_castSucc]
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [toHomMatrix_castSucc_last, Matrix.affineHomogeneousMatrix_castSucc_last]
    | cast j =>
      rw [toHomMatrix_castSucc_castSucc, Matrix.affineHomogeneousMatrix_castSucc_castSucc]

section OperatorExpCurve

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_toHomMatrix_group3ExpCurve_entry
    (v : TangentSpace model3 (1 : Group3)) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ toHomMatrix (group3ExpCurve v t) i j)
      ((tangentSpaceOneEquivTwist3 v).hat i j) 0 := by
  let w : GroupLieAlgebra model3 (Matrix.specialEuclideanSubgroup 3) := v
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra (I := model3)
    (G := Matrix.specialEuclideanSubgroup 3)
    (ContMDiffMul.isInteriorPoint (I := model3) (n := ∞) (by simp)
      (1 : Matrix.specialEuclideanSubgroup 3))
  let X := eG.symm w
  have hγ_eq (t : ℝ) : toHomMatrix (group3ExpCurve v t) =
      NormedSpace.exp (t • (tangentSpaceOneEquivTwist3 v).hat) := by
    rw [group3ExpCurve, toHomMatrix_group3Diffeomorph_symm]
    have hexp_eq :
        mulInvariantExp (I := model3) (G := Matrix.specialEuclideanSubgroup 3) (t • w) =
          lieExp (t • X) := by
      rw [lieExp_eq_mulInvariantExp]
      congr 1
      have h1 : leftInvariantDerivationEquivGroupLieAlgebra (I := model3)
          (G := Matrix.specialEuclideanSubgroup 3) BoundarylessManifold.isInteriorPoint (t • X) =
          eG (t • X) := by
        rw [leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
      rw [h1, map_smul, eG.apply_symm_apply]
    rw [hexp_eq, Matrix.coe_specialEuclideanLieExp 3 X t]
    have hmat : (Matrix.specialEuclideanLieEquiv 3 X : Matrix (Fin 4) (Fin 4) ℝ) =
        (tangentSpaceOneEquivTwist3 v).hat := by
      rw [toHomMatrix_tangentSpaceOneEquivTwist3_hat]
      exact congrArg Subtype.val
        (specialEuclideanSubgroupLieAlgebraLieEquiv_eq_specialEuclideanLieEquiv w).symm
    rw [hmat]
  have hfun : (fun t : ℝ ↦ toHomMatrix (group3ExpCurve v t) i j) =
      fun t : ℝ ↦ NormedSpace.exp (t • (tangentSpaceOneEquivTwist3 v).hat) i j := by
    funext t
    exact congrFun (congrFun (hγ_eq t) i) j
  rw [hfun]
  exact hasDerivAt_exp_smul_entry_std (tangentSpaceOneEquivTwist3 v).hat i j

end OperatorExpCurve

end ExpCurveBridge

section MatrixDerivativeBridge

open scoped Matrix.Norms.Frobenius
attribute [local instance] PaperLib.SpecialEuclidean.frobeniusTopologicalSpace

private noncomputable def matrixEntry4FrobCLM (i j : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- At the identity `1 : Group3`, the manifold differential of `toHomMatrix` sends `v` to
`(tangentSpaceOneEquivTwist3 v).hat` (under `Matrix.Norms.Frobenius`). -/
theorem mfderiv_toHomMatrix_one (v : TangentSpace model3 (1 : Group3)) :
    mfderiv model3 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) toHomMatrix 1 v =
      (tangentSpaceOneEquivTwist3 v).hat := by
  have hγ_deriv := hasMFDerivAt_group3ExpCurve v
  have hγ_0 : group3ExpCurve v 0 = 1 := group3ExpCurve_zero v
  have hcomp_deriv :
      HasDerivAt (toHomMatrix ∘ group3ExpCurve v)
        (mfderiv model3 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) toHomMatrix 1 v) 0 := by
    have h := TauCeti.Manifold.hasDerivAt_comp_curve
      (contMDiff_toHomMatrix.mdifferentiable (by simp) (group3ExpCurve v 0)) hγ_deriv
    rw [hγ_0] at h
    exact h
  apply Matrix.ext
  intro i j
  have hRHS :
      HasDerivAt (fun t : ℝ ↦ toHomMatrix (group3ExpCurve v t) i j)
        ((mfderiv model3 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) toHomMatrix 1 v) i j) 0 :=
    (matrixEntry4FrobCLM i j).hasFDerivAt.comp_hasDerivAt 0 hcomp_deriv
  have hLHS := hasDerivAt_toHomMatrix_group3ExpCurve_entry v i j
  exact hRHS.unique hLHS

/-- **Velocity-derivative bridge on `SE(3)`**: if a curve `γ : ℝ → Group3` is manifold
differentiable at `t` with `γ t = 1`, then `s ↦ toHomMatrix (γ s)` has derivative
`(tangentSpaceOneEquivTwist3 (curveVelocity model3 γ t)).hat` at `t`
(under `Matrix.Norms.Frobenius`). -/
theorem hasDerivAt_toHomMatrix_curveVelocity {γ : ℝ → Group3} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) model3 γ t) (hγt : γ t = 1) :
    HasDerivAt (fun s : ℝ ↦ toHomMatrix (γ s))
      (tangentSpaceOneEquivTwist3 (TauCeti.Manifold.curveVelocity model3 γ t)).hat t := by
  have hcurve := TauCeti.Manifold.hasDerivAt_comp_curve
    (contMDiff_toHomMatrix.mdifferentiable (by simp) (γ t))
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)
  let v : TangentSpace model3 (1 : Group3) := TauCeti.Manifold.curveVelocity model3 γ t
  have hval : mfderiv model3 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) toHomMatrix (γ t)
      (TauCeti.Manifold.curveVelocity model3 γ t) =
      (tangentSpaceOneEquivTwist3 (TauCeti.Manifold.curveVelocity model3 γ t)).hat := by
    have hv : mfderiv model3 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) toHomMatrix (γ t) v =
        mfderiv model3 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) toHomMatrix 1 v := by
      rw [hγt]
    exact hv.trans (mfderiv_toHomMatrix_one v)
  change HasDerivAt (toHomMatrix ∘ γ) _ t
  rwa [← hval]

end MatrixDerivativeBridge

end PaperLib.SpecialEuclidean
