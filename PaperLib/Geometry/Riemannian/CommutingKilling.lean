/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Geometry.Lie.InvariantVectorField.Commutation
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Lie.Tangent.LeftInvariantDerivation
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Flatness from Commuting Killing Fields and Torus Coordinate Fields

Reusable Riemannian geometry foundations for flatness forced by spanning pairwise commuting
Killing vector fields, the multiplicative `r`-torus `CircleTorus r`, and concrete non-vacuity and
sharpness witnesses:

1. **Flatness from commuting Killing fields**: pairwise commuting Killing fields spanning `T_p N`
   force `curvatureTensor` and `sectionalCurvature` at `p` to vanish.
2. **The multiplicative `r`-torus `CircleTorus r`**: `Fin r → Circle` with its analytic Lie group
   structure, dimension `r`, and smooth commuting coordinate Killing fields.
3. **Witnesses**: coordinate fields on `EuclideanSpace ℝ (Fin d)` and `CircleTorus r` are flat,
   while skew-adjoint Killing fields on `S²` span every `T_p S²` without commuting (`K = 1 ≠ 0`).

## Main declarations

* `RiemannianGeometry.curvatureTensor_eq_zero_of_commuting_killingFields`,
  `RiemannianGeometry.sectionalCurvature_eq_zero_of_commuting_killingFields`
* `RiemannianGeometry.CircleTorus`, `RiemannianGeometry.circleTorusModel`,
  `RiemannianGeometry.instLieGroupCircleTorus`,
  `RiemannianGeometry.instBoundarylessManifoldCircleTorus`,
  `RiemannianGeometry.finrank_circleTorusModel`, `RiemannianGeometry.circleTorusCoordVec`,
  `RiemannianGeometry.circleTorusCoordVec_def`, `RiemannianGeometry.circleTorusCoordField`,
  `RiemannianGeometry.circleTorusCoordField_def`,
  `RiemannianGeometry.contMDiff_circleTorusCoordField`,
  `RiemannianGeometry.mlieBracket_circleTorusCoordField`,
  `RiemannianGeometry.span_circleTorusCoordField`,
  `RiemannianGeometry.isKillingField_mulInvariantVectorField_of_leftInvariant`,
  `RiemannianGeometry.isKillingField_circleTorusCoordField`
* `RiemannianGeometry.curvatureTensor_euclideanSpace_eq_zero_of_killing`,
  `RiemannianGeometry.exists_leftInvariantMetric_circleTorus_curvatureTensor_eq_zero`,
  `RiemannianGeometry.sphereSkewField`, `RiemannianGeometry.sphereSkewField_def`,
  `RiemannianGeometry.mvfderiv_coe_sphereSkewField`, `RiemannianGeometry.contMDiff_sphereSkewField`,
  `RiemannianGeometry.isKillingField_sphereSkewField`,
  `RiemannianGeometry.exists_spanning_killingFields_noncommuting_sphere_two`
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Set Topology VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Flatness from commuting Killing fields -/

section FlatnessFromKilling

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N]
  [RiemannianBundle (TangentSpace I (M := N))]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I (M := N))]

omit [T2Space N] in
private lemma inner_leviCivitaConnection_eq_zero_of_commuting_killing
    {U Y Z : Π x : N, TangentSpace I x}
    (hU : IsKillingField I U) (hY : IsKillingField I Y) (hZ : IsKillingField I Z)
    (hUY : mlieBracket I U Y = 0) (hUZ : mlieBracket I U Z = 0) (hYZ : mlieBracket I Y Z = 0)
    (y : N) : inner ℝ (leviCivitaConnection I N Y y (U y)) (Z y) = 0 := by
  have hk := two_inner_leviCivitaConnection_eq_koszul
    (hU.contMDiff.mdifferentiable (by simp) y) (hY.contMDiff.mdifferentiable (by simp) y)
    (hZ.contMDiff.mdifferentiable (by simp) y)
  have hU_in := hU.mvfderiv_inner hY.contMDiff hZ.contMDiff y
  have hY_in := hY.mvfderiv_inner hZ.contMDiff hU.contMDiff y
  have hZ_in := hZ.mvfderiv_inner hU.contMDiff hY.contMDiff y
  have hYU : mlieBracket I Y U y = 0 := by rw [mlieBracket_swap_apply, hUY, Pi.zero_apply, neg_zero]
  have hZU : mlieBracket I Z U y = 0 := by rw [mlieBracket_swap_apply, hUZ, Pi.zero_apply, neg_zero]
  have hZY : mlieBracket I Z Y y = 0 := by rw [mlieBracket_swap_apply, hYZ, Pi.zero_apply, neg_zero]
  rw [hUY, hUZ] at hU_in; rw [hYZ, hYU] at hY_in; rw [hZU, hZY] at hZ_in
  simp only [Pi.zero_apply, inner_zero_left, inner_zero_right, add_zero] at hU_in hY_in hZ_in
  rw [koszul_apply, hU_in, hY_in, hZ_in, hUY, hUZ, hYZ] at hk
  simp only [Pi.zero_apply, inner_zero_left, add_zero, sub_zero] at hk; linarith

/-- **Flatness from commuting Killing fields.** If a family of pairwise commuting Killing vector
fields on a finite-dimensional smooth Hausdorff Riemannian manifold `N` spans the tangent space
`T_p N` at `p`, then the Riemann curvature tensor vanishes at `p`. -/
theorem curvatureTensor_eq_zero_of_commuting_killingFields
    {ι : Type*} (X : ι → Π x : N, TangentSpace I x) (p : N)
    (hK : ∀ i, IsKillingField I (X i)) (hcomm : ∀ i j, mlieBracket I (X i) (X j) = 0)
    (hspan : Submodule.span ℝ (Set.range fun i ↦ X i p) = ⊤) (u v w : TangentSpace I p) :
    (leviCivitaConnection I N).curvatureTensor p u v w = 0 := by
  obtain ⟨κ, a, _, hsp, hli⟩ := exists_linearIndependent' ℝ (fun i ↦ X i p)
  let b : Module.Basis κ ℝ (TangentSpace I p) := Module.Basis.mk hli (by rw [hsp, hspan])
  let _ : Finite κ := Module.Finite.finite_basis b; let _ : Fintype κ := Fintype.ofFinite κ
  let eqv : Fin (Module.finrank ℝ E) ≃ κ := (Fintype.equivFinOfCardEq
    ((Module.finrank_eq_card_basis b).symm.trans (TauCeti.finrank_tangentSpace (I := I) p))).symm
  let e : Fin (Module.finrank ℝ E) → ι := a ∘ eqv
  let G : N → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y ↦ Matrix.gram ℝ (fun k ↦ X (e k) y)
  obtain ⟨g, hg, hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
    (IB := I) (n := ∞) (F := E) (E := TangentSpace I (M := N))
  have hG_cont : Continuous G := continuous_matrix fun k₁ k₂ ↦ by
    have h1 : ContMDiff I (I.prod 𝓘(ℝ)) ∞ (fun y : N ↦ TotalSpace.mk' ℝ
        (E := Bundle.Trivial N ℝ) y (g y (X (e k₁) y) (X (e k₂) y))) := fun y ↦
      hg.contMDiffAt.clm_bundle_apply₂
        (hK (e k₁)).contMDiff.contMDiffAt (hK (e k₂)).contMDiff.contMDiffAt
    have h2 : Continuous (fun y : N ↦ g y (X (e k₁) y) (X (e k₂) y)) :=
      continuous_iff_continuousAt.2 fun y ↦ (contMDiffAt_totalSpace_iff.mp (h1 y)).2.continuousAt
    simpa only [G, Matrix.gram_apply, hinner] using h2
  let U : Set N := (fun y ↦ (G y).det) ⁻¹' {0}ᶜ
  have hU_open : IsOpen U := isClosed_singleton.isOpen_compl.preimage hG_cont.matrix_det
  have hpU : p ∈ U := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hli.comp eqv eqv.injective)
  have hcov_zero (j l : ι) {y : N} (hy : y ∈ U) : leviCivitaConnection I N (X l) y (X j y) = 0 := by
    have hspan_y : Submodule.span ℝ (Set.range fun k ↦ X (e k) y) = ⊤ :=
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hy).span_eq_top_of_card_eq_finrank'
        ((Fintype.card_fin _).trans (TauCeti.finrank_tangentSpace (I := I) y).symm)
    have horth : ∀ z ∈ Submodule.span ℝ (Set.range fun k ↦ X (e k) y),
        inner ℝ (leviCivitaConnection I N (X l) y (X j y)) z = 0 := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨k, rfl⟩ := hm
        exact inner_leviCivitaConnection_eq_zero_of_commuting_killing
          (hK j) (hK l) (hK (e k)) (hcomm j l) (hcomm j (e k)) (hcomm l (e k)) y
      | zero => exact inner_zero_right _
      | add _ _ _ _ hz₁ hz₂ => rw [inner_add_right, hz₁, hz₂, add_zero]
      | smul _ _ _ hz₁ => rw [real_inner_smul_right, hz₁, mul_zero]
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (horth _ (hspan_y ▸ Submodule.mem_top))
  have hcurv_gens (i j l : ι) :
      (leviCivitaConnection I N).curvatureTensor p (X i p) (X j p) (X l p) = 0 := by
    rw [(leviCivitaConnection I N).curvatureTensor_apply p
      (hK i).contMDiff (hK j).contMDiff (hK l).contMDiff, curvatureOperator_apply]
    have hcov_ev (c d : ι) : leviCivitaConnection I N
        (fun y ↦ leviCivitaConnection I N (X d) y (X c y)) p = 0 := by
      have h0 : MDiffAt (T% (0 : Π y : N, TangentSpace I y)) p :=
        (contMDiff_zeroSection (n := ∞) ℝ (TangentSpace I)).mdifferentiable (by simp) p
      rw [(leviCivitaConnection I N).isCovariantDerivativeOn.congr_of_eventuallyEq
        (((leviCivitaConnection I N).contMDiff_apply (hK c).contMDiff
          (by simpa using (hK d).contMDiff)).mdifferentiable (by simp) p)
        h0 Filter.univ_mem (Filter.eventually_of_mem (hU_open.mem_nhds hpU) fun _ hy ↦
          hcov_zero c d hy), (leviCivitaConnection I N).zero]; rfl
    rw [hcov_ev j l, hcov_ev i l, zero_apply, zero_apply, hcomm i j, Pi.zero_apply, map_zero,
      sub_zero, sub_zero]
  have hu : u ∈ Submodule.span ℝ (Set.range fun i ↦ X i p) := hspan ▸ Submodule.mem_top
  have hv : v ∈ Submodule.span ℝ (Set.range fun i ↦ X i p) := hspan ▸ Submodule.mem_top
  have hw : w ∈ Submodule.span ℝ (Set.range fun i ↦ X i p) := hspan ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    induction hv using Submodule.span_induction with
    | mem _ hj =>
      obtain ⟨j, rfl⟩ := hj
      induction hw using Submodule.span_induction with
      | mem _ hl => obtain ⟨l, rfl⟩ := hl; exact hcurv_gens i j l
      | zero => exact map_zero _
      | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | smul _ _ _ h₁ => rw [map_smul, h₁, smul_zero]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
    | smul _ _ _ h₁ => simp only [map_smul, LinearMap.smul_apply, h₁, smul_zero]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | smul _ _ _ h₁ => simp only [map_smul, LinearMap.smul_apply, h₁, smul_zero]

/-- If a family of pairwise commuting Killing vector fields on a finite-dimensional smooth
Hausdorff Riemannian manifold `N` spans `T_p N`, then every sectional curvature at `p` vanishes. -/
theorem sectionalCurvature_eq_zero_of_commuting_killingFields
    {ι : Type*} (X : ι → Π x : N, TangentSpace I x) (p : N)
    (hK : ∀ i, IsKillingField I (X i)) (hcomm : ∀ i j, mlieBracket I (X i) (X j) = 0)
    (hspan : Submodule.span ℝ (Set.range fun i ↦ X i p) = ⊤) (u v : TangentSpace I p) :
    (leviCivitaConnection I N).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v = 0 := by
  rw [sectionalCurvature_apply,
    curvatureTensor_eq_zero_of_commuting_killingFields X p hK hcomm hspan u v v,
    inner_zero_left, zero_div]

end FlatnessFromKilling

/-! ### 2. The multiplicative `r`-torus `CircleTorus r` and invariant coordinate fields -/

section CircleTorus

/-- The multiplicative `r`-torus `(S¹)ʳ = Fin r → Circle`. -/
abbrev CircleTorus (r : ℕ) : Type := Fin r → Circle

/-- The product model with corners `(𝓡 1)ʳ` for `CircleTorus r`. -/
abbrev circleTorusModel (r : ℕ) : ModelWithCorners ℝ (Fin r → EuclideanSpace ℝ (Fin 1))
    (ModelPi fun _ : Fin r ↦ EuclideanSpace ℝ (Fin 1)) := ModelWithCorners.pi fun _ : Fin r ↦ 𝓡 1

/-- The multiplicative `r`-torus `CircleTorus r` is an analytic Lie group. -/
scoped instance instLieGroupCircleTorus (r : ℕ) :
    LieGroup (circleTorusModel r) ω (CircleTorus r) where
  contMDiff_mul := contMDiff_pi_iff.2 fun _ ↦ (contMDiff_mul (𝓡 1) ω (G := Circle)).comp
    (((contMDiff_apply (Ii := fun _ : Fin r ↦ 𝓡 1) (Mi := fun _ ↦ Circle)).comp
      contMDiff_fst).prodMk
      ((contMDiff_apply (Ii := fun _ : Fin r ↦ 𝓡 1) (Mi := fun _ ↦ Circle)).comp contMDiff_snd))
  contMDiff_inv := contMDiff_pi_iff.2 fun _ ↦ (contMDiff_inv (𝓡 1) ω (G := Circle)).comp
    (contMDiff_apply (Ii := fun _ : Fin r ↦ 𝓡 1) (Mi := fun _ ↦ Circle))

/-- The multiplicative `r`-torus `CircleTorus r` is a boundaryless manifold. -/
scoped instance instBoundarylessManifoldCircleTorus (r : ℕ) :
    BoundarylessManifold (circleTorusModel r) (CircleTorus r) := inferInstance

/-- The real dimension of the model space of `CircleTorus r` is `r`. -/
@[simp] theorem finrank_circleTorusModel (r : ℕ) :
    Module.finrank ℝ (Fin r → EuclideanSpace ℝ (Fin 1)) = r := by
  rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun _ _ ↦ finrank_euclideanSpace_fin]; simp

/-- The `i`-th standard coordinate vector in the Lie algebra of `CircleTorus r`. -/
def circleTorusCoordVec (r : ℕ) (i : Fin r) :
    GroupLieAlgebra (circleTorusModel r) (CircleTorus r) :=
  Pi.single i (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))

/-- Definitional unfolding of `circleTorusCoordVec`. -/
theorem circleTorusCoordVec_def (r : ℕ) (i : Fin r) : circleTorusCoordVec r i =
    Pi.single i (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) := by rw [circleTorusCoordVec]

/-- The `i`-th left-invariant coordinate vector field on `CircleTorus r`. -/
def circleTorusCoordField (r : ℕ) (i : Fin r) :
    Π t : CircleTorus r, TangentSpace (circleTorusModel r) t :=
  mulInvariantVectorField (I := circleTorusModel r) (G := CircleTorus r) (circleTorusCoordVec r i)

/-- Definitional unfolding of `circleTorusCoordField`. -/
theorem circleTorusCoordField_def (r : ℕ) (i : Fin r) : circleTorusCoordField r i =
    mulInvariantVectorField (I := circleTorusModel r) (G := CircleTorus r)
      (circleTorusCoordVec r i) := by rw [circleTorusCoordField]

/-- Every coordinate vector field on `CircleTorus r` is smooth. -/
theorem contMDiff_circleTorusCoordField (r : ℕ) (i : Fin r) :
    ContMDiff (circleTorusModel r) (circleTorusModel r).tangent ∞ (fun t : CircleTorus r ↦
      (circleTorusCoordField r i t : TangentBundle (circleTorusModel r) (CircleTorus r))) := by
  simp_rw [circleTorusCoordField_def]
  exact contMDiff_mulInvariantVectorField_infty (I := circleTorusModel r) (G := CircleTorus r) _

private lemma mulRightInvariantVectorField_eq_mulInvariantVectorField_of_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G]
    (v : GroupLieAlgebra I G) : mulRightInvariantVectorField v = mulInvariantVectorField v := by
  funext g; rw [mulRightInvariantVectorField_apply, GroupLieAlgebra.mulInvariantVectorField_apply]
  congr 2; funext x; exact mul_comm x g

/-- The coordinate vector fields on `CircleTorus r` pairwise commute. -/
theorem mlieBracket_circleTorusCoordField (r : ℕ) (i j : Fin r) :
    mlieBracket (circleTorusModel r) (circleTorusCoordField r i) (circleTorusCoordField r j) =
      0 := by
  rw [circleTorusCoordField_def, circleTorusCoordField_def,
    ← mulRightInvariantVectorField_eq_mulInvariantVectorField_of_comm]
  exact TauCeti.Lie.mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField
    (I := circleTorusModel r) (G := CircleTorus r) _ _

/-- The coordinate vector fields on `CircleTorus r` span the tangent space at every point. -/
theorem span_circleTorusCoordField (r : ℕ) (t : CircleTorus r) :
    Submodule.span ℝ (Set.range fun i ↦ circleTorusCoordField r i t) = ⊤ := by
  rw [eq_top_iff]; intro u _
  obtain ⟨w, rfl⟩ := exists_mulInvariantVectorField_eq (I := circleTorusModel r) u
  let eG := groupLieAlgebraEquivModelVectorSpace (I := circleTorusModel r) (G := CircleTorus r)
  have hw : w = ∑ i : Fin r, (WithLp.ofLp (eG w i) 0) • circleTorusCoordVec r i := by
    refine funext fun j ↦ PiLp.ext fun k ↦ ?_; fin_cases k
    rw [show (∑ i : Fin r, (WithLp.ofLp (eG w i) 0) • circleTorusCoordVec r i) j =
      ∑ i : Fin r, ((WithLp.ofLp (eG w i) 0) • circleTorusCoordVec r i) j from
        Finset.sum_apply _ _ _, Finset.sum_eq_single j]
    · rw [show ((eG w j).ofLp 0 • circleTorusCoordVec r j) j =
        (eG w j).ofLp 0 • circleTorusCoordVec r j j from rfl, circleTorusCoordVec_def,
        Pi.single_eq_same]
      change (w j).ofLp 0 = (w j).ofLp 0 * 1; exact (mul_one _).symm
    · intro b _ hb
      rw [show ((eG w b).ofLp 0 • circleTorusCoordVec r b) j =
        (eG w b).ofLp 0 • circleTorusCoordVec r b j from rfl, circleTorusCoordVec_def,
        Pi.single_eq_of_ne hb.symm, smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsum : mulInvariantVectorField (I := circleTorusModel r) w t =
      ∑ i : Fin r, (WithLp.ofLp (eG w i) 0) • circleTorusCoordField r i t := by
    conv_lhs => rw [hw]
    simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_sum, map_smul,
      circleTorusCoordField_def]; rfl
  rw [hsum]; exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- On `CircleTorus r` with any `C¹` left-translation-invariant Riemannian metric, every
left-invariant vector field is a Killing field. -/
theorem isKillingField_mulInvariantVectorField_of_leftInvariant (r : ℕ)
    [RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r))]
    [IsContMDiffRiemannianBundle (circleTorusModel r) 1
      (Fin r → EuclideanSpace ℝ (Fin 1)) (TangentSpace (circleTorusModel r) (M := CircleTorus r))]
    (hinv : ∀ (s t : CircleTorus r) (u v : TangentSpace (circleTorusModel r) t),
      inner ℝ (mfderiv (circleTorusModel r) (circleTorusModel r) (fun y ↦ s * y) t u)
        (mfderiv (circleTorusModel r) (circleTorusModel r) (fun y ↦ s * y) t v) = inner ℝ u v)
    (a : GroupLieAlgebra (circleTorusModel r) (CircleTorus r)) :
    IsKillingField (circleTorusModel r)
      (mulInvariantVectorField (I := circleTorusModel r) (G := CircleTorus r) a) := by
  have hcov := isMetricCompatible_leviCivitaConnection (M := CircleTorus r) (circleTorusModel r)
  have htor := torsion_leviCivitaConnection_eq_zero (M := CircleTorus r) (circleTorusModel r)
  rw [hcov.isKillingField_iff htor]
  refine ⟨contMDiff_mulInvariantVectorField_infty a, fun t u v ↦ ?_⟩
  obtain ⟨b, rfl⟩ := exists_mulInvariantVectorField_eq (I := circleTorusModel r) u
  obtain ⟨c, rfl⟩ := exists_mulInvariantVectorField_eq (I := circleTorusModel r) v
  have hLie := hcov.mvfderiv_inner_sub_inner_mlieBracket htor
    ((contMDiff_mulInvariantVectorField_infty a).mdifferentiable (by simp) t)
    ((contMDiff_mulInvariantVectorField_infty b).mdifferentiable (by simp) t)
    ((contMDiff_mulInvariantVectorField_infty c).mdifferentiable (by simp) t)
  have hconst : (fun y : CircleTorus r ↦ inner ℝ (mulInvariantVectorField (I := circleTorusModel r)
      b y) (mulInvariantVectorField (I := circleTorusModel r) c y)) = fun _ ↦
      @inner ℝ (TangentSpace (circleTorusModel r) (1 : CircleTorus r)) _ b c := funext fun y ↦ by
    have hmul : ∀ {z : CircleTorus r}, y * 1 = z →
        ∀ (u' v' : TangentSpace (circleTorusModel r) (1 : CircleTorus r)),
        @inner ℝ (TangentSpace (circleTorusModel r) z) _
          (mfderiv (circleTorusModel r) (circleTorusModel r) (fun w ↦ y * w) 1 u')
          (mfderiv (circleTorusModel r) (circleTorusModel r) (fun w ↦ y * w) 1 v') =
          inner ℝ u' v' := by rintro _ rfl u' v'; exact hinv y 1 u' v'
    exact hmul (mul_one y) b c
  have hbr (x y : GroupLieAlgebra (circleTorusModel r) (CircleTorus r)) :
      mlieBracket (circleTorusModel r) (mulInvariantVectorField (I := circleTorusModel r) x)
        (mulInvariantVectorField (I := circleTorusModel r) y) = 0 := by
    rw [← mulRightInvariantVectorField_eq_mulInvariantVectorField_of_comm]
    exact TauCeti.Lie.mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField x y
  rw [hconst, mvfderiv_const, zero_apply, hbr a b, hbr a c] at hLie
  simp only [Pi.zero_apply, inner_zero_left, inner_zero_right, sub_zero] at hLie; linarith

/-- On `CircleTorus r` with any `C¹` left-translation-invariant Riemannian metric, every
coordinate vector field `circleTorusCoordField r i` is a Killing field. -/
theorem isKillingField_circleTorusCoordField (r : ℕ)
    [RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r))]
    [IsContMDiffRiemannianBundle (circleTorusModel r) 1
      (Fin r → EuclideanSpace ℝ (Fin 1)) (TangentSpace (circleTorusModel r) (M := CircleTorus r))]
    (hinv : ∀ (s t : CircleTorus r) (u v : TangentSpace (circleTorusModel r) t),
      inner ℝ (mfderiv (circleTorusModel r) (circleTorusModel r) (fun y ↦ s * y) t u)
        (mfderiv (circleTorusModel r) (circleTorusModel r) (fun y ↦ s * y) t v) = inner ℝ u v)
    (i : Fin r) : IsKillingField (circleTorusModel r) (circleTorusCoordField r i) := by
  rw [circleTorusCoordField_def]
  exact isKillingField_mulInvariantVectorField_of_leftInvariant r hinv (circleTorusCoordVec r i)

end CircleTorus

/-! ### 3. Concrete non-vacuity and sharpness witnesses -/

section PositiveWitnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin d)`: standard constant coordinate fields are
pairwise commuting Killing fields spanning every tangent space, yielding flatness. -/
theorem curvatureTensor_euclideanSpace_eq_zero_of_killing (d : ℕ) (p : EuclideanSpace ℝ (Fin d))
    (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).curvatureTensor p u v w = 0 := by
  let X : Fin d → Π x : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x :=
    fun i _ ↦ (EuclideanSpace.basisFun (Fin d) ℝ i : EuclideanSpace ℝ (Fin d))
  have hK (i : Fin d) : IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (X i) := by
    rw [(isMetricCompatible_leviCivitaConnection (M := EuclideanSpace ℝ (Fin d))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d))).isKillingField_iff
      (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))]
    refine ⟨(contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := X i)).2 contDiff_const, fun x a b ↦
      by
        have hz (z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) : leviCivitaConnection
            𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (X i) x z = 0 := by
          change leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
            (fun _ ↦ (EuclideanSpace.basisFun (Fin d) ℝ i : EuclideanSpace ℝ (Fin d))) x z = 0
          rw [leviCivitaConnection_const_model_space, zero_apply]
        rw [hz a, hz b, inner_zero_left, inner_zero_right, neg_zero]⟩
  exact curvatureTensor_eq_zero_of_commuting_killingFields X p hK (fun i j ↦ funext fun x ↦
    mlieBracket_const_model_space _ _ x) (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.span_eq u v w

private def torusStdBilin (r : ℕ) : TangentSpace (circleTorusModel r) (1 : CircleTorus r) →L[ℝ]
    TangentSpace (circleTorusModel r) (1 : CircleTorus r) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u ↦ LinearMap.toContinuousLinearMap {
      toFun := fun v ↦ ∑ i : Fin r, (u i).ofLp 0 * (v i).ofLp 0
      map_add' := fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦
          by change (u i).ofLp 0 * (c * (v i).ofLp 0) = _; ring }
    map_add' := fun _ _ ↦ by
      ext; simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
    map_smul' := fun c u ↦ by
      ext v; simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by change (c * (u i).ofLp 0) * (v i).ofLp 0 = _; ring }

/-- Concrete non-vacuity witness: `CircleTorus r` endowed with the smooth left-invariant metric
extending the standard coordinate product on its Lie algebra has vanishing curvature. -/
theorem exists_leftInvariantMetric_circleTorus_curvatureTensor_eq_zero (r : ℕ) :
    ∃ g : ContMDiffRiemannianMetric (circleTorusModel r) ∞ (Fin r → EuclideanSpace ℝ (Fin 1))
        (TangentSpace (circleTorusModel r) (M := CircleTorus r)),
      let _ : RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
        ⟨g.toRiemannianMetric⟩
      ∀ (t : CircleTorus r) (u v w : TangentSpace (circleTorusModel r) t),
        (leviCivitaConnection (circleTorusModel r) (CircleTorus r)).curvatureTensor t u v w =
          0 := by
  have hsymm : ∀ a b, torusStdBilin r a b = torusStdBilin r b a := fun _ _ ↦ by
    simp only [torusStdBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hpos : ∀ v, v ≠ 0 → 0 < torusStdBilin r v v := fun v hv ↦ by
    simp only [torusStdBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i,
      mul_self_pos.mpr fun h0 ↦ hi (PiLp.ext fun k ↦ by fin_cases k; exact h0)⟩
  let g := TauCeti.leftInvariantMetric (I := circleTorusModel r) (G := CircleTorus r)
    (m := ∞) (n := ∞) le_rfl (torusStdBilin r) hsymm hpos
  refine ⟨g, fun t u v w ↦ ?_⟩
  let _ : RiemannianBundle (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (circleTorusModel r) ∞ (Fin r → EuclideanSpace ℝ (Fin 1))
      (TangentSpace (circleTorusModel r) (M := CircleTorus r)) :=
    Bundle.instIsContMDiffRiemannianBundle _
  exact curvatureTensor_eq_zero_of_commuting_killingFields (circleTorusCoordField r) t
    (isKillingField_circleTorusCoordField r fun s x a b ↦ by
      rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle,
        Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle]
      exact TauCeti.leftInvariantMetric_inner_mfderiv_mul_left (m := ∞) (n := ∞) (by simp)
        (torusStdBilin r) hsymm hpos s x a b)
    (mlieBracket_circleTorusCoordField r) (span_circleTorusCoordField r t) u v w

end PositiveWitnesses

section SharpnessSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- Tangent vector field on the unit sphere `Sⁿ ⊂ E` induced by an ambient skew-adjoint linear map
`A : E →ₗ[ℝ] E`, sending `p ↦ A(p) ∈ p⊥ ≃ T_p Sⁿ`. -/
def sphereSkewField (A : E →ₗ[ℝ] E) (hA : ∀ x y : E, inner ℝ (A x) y = -inner ℝ x (A y))
    (p : Metric.sphere (0 : E) 1) : TangentSpace (𝓡 n) p :=
  (TauCeti.sphereTangentEquiv p).symm ⟨A (p : E), Submodule.mem_orthogonal_singleton_iff_inner_right
    |>.mpr (by linarith [hA (p : E) (p : E), real_inner_comm (A (p : E)) (p : E)])⟩

/-- Definitional unfolding of `sphereSkewField`. -/
theorem sphereSkewField_def (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, inner ℝ (A x) y = -inner ℝ x (A y)) (p : Metric.sphere (0 : E) 1) :
    sphereSkewField (n := n) A hA p = (TauCeti.sphereTangentEquiv p).symm ⟨A (p : E),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by linarith [hA (p : E) (p : E), real_inner_comm (A (p : E)) (p : E)])⟩ := by
  rw [sphereSkewField]

/-- Under the inclusion `Sⁿ ↪ E`, the manifold differential on `sphereSkewField A hA` evaluates to
`p ↦ A(p)`. -/
@[simp] theorem mfderiv_coe_sphereSkewField (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, inner ℝ (A x) y = -inner ℝ x (A y)) (p : Metric.sphere (0 : E) 1) :
    mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E) p
        (sphereSkewField (n := n) A hA p) = A (p : E) := by
  rw [sphereSkewField_def, ← TauCeti.coe_sphereTangentEquiv_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Under the inclusion `Sⁿ ↪ E`, `sphereSkewField A hA` evaluates to `p ↦ A(p)`. -/
theorem mvfderiv_coe_sphereSkewField (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, inner ℝ (A x) y = -inner ℝ x (A y)) (p : Metric.sphere (0 : E) 1) :
    mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p (sphereSkewField (n := n) A hA p) =
      A (p : E) := by
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_coe_sphereSkewField]

/-- Every skew-adjoint-induced tangent field `sphereSkewField A hA` on the unit sphere is smooth. -/
theorem contMDiff_sphereSkewField [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, inner ℝ (A x) y = -inner ℝ x (A y)) :
    CMDiff ∞ (T% (sphereSkewField (n := n) A hA)) := by
  classical
  let e := stdOrthonormalBasis ℝ E |>.reindex (finCongr (Fact.out : Module.finrank ℝ E = n + 1))
  let c : Fin (n + 1) → Metric.sphere (0 : E) 1 → ℝ := fun i q ↦ inner ℝ (A (q : E)) (e i)
  let G : Fin (n + 1) → Π q : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) q :=
    fun i q ↦ Manifold.mgradient (𝓡 n) (fun y : Metric.sphere (0 : E) 1 ↦ inner ℝ (e i) (y : E)) q
  have hc (i : Fin (n + 1)) : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (c i) :=
    ((show (fun y : E ↦ inner ℝ (A y) (e i)) = ⇑((innerSL ℝ (e i)).comp A.toContinuousLinearMap)
        from by ext y; simp [real_inner_comm]) ▸
      ((innerSL ℝ (e i)).comp A.toContinuousLinearMap).contDiff.contMDiff).comp
        (contMDiff_coe_sphere.of_le le_top)
  have hG (i : Fin (n + 1)) : CMDiff ∞ (T% (G i)) := Manifold.contMDiff_mgradient
    (((innerSL ℝ (e i)).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top)
  refine (ContMDiff.sum_section (s := Finset.univ) (t := fun i q ↦ c i q • G i q)
    fun i _ ↦ (hc i).smul_section (hG i)).congr fun p ↦ congrArg
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p) (injective_mvfderiv_subtypeVal_sphere p ?_)
  rw [mvfderiv_coe_sphereSkewField, map_sum]
  simp only [map_smul, G, TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, smul_sub,
    Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
  have hAp : (∑ i : Fin (n + 1), c i p • e i) = A (p : E) := by
    simpa only [c, real_inner_comm] using (e.sum_repr' (A (p : E)))
  have h0 : inner ℝ (A (p : E)) (p : E) = 0 := by
    linarith [hA (p : E) (p : E), real_inner_comm (A (p : E)) (p : E)]
  have hcoeff : (∑ i : Fin (n + 1), c i p * inner ℝ (e i) (p : E)) = 0 := by
    rw [← h0, ← hAp, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, real_inner_comm]
  rw [hAp, hcoeff, zero_smul, sub_zero]

/-- Every skew-adjoint-induced tangent field `sphereSkewField A hA` on the unit sphere is a
Killing field for the round metric. -/
theorem isKillingField_sphereSkewField [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E)
    (hA : ∀ x y : E, inner ℝ (A x) y = -inner ℝ x (A y)) :
    IsKillingField (𝓡 n) (sphereSkewField (n := n) A hA) := by
  rw [(isMetricCompatible_leviCivitaConnection (M := Metric.sphere (0 : E) 1)
      (𝓡 n)).isKillingField_iff_inner_self (torsion_leviCivitaConnection_eq_zero (𝓡 n))]
  refine ⟨contMDiff_sphereSkewField A hA, fun x u ↦ ?_⟩
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) ∞ u
  rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).inner_apply_eq_inner_mvfderiv
    (contMDiff_coe_sphere (m := 2) x) TauCeti.inner_tangentSpace_sphere
    (hU.mdifferentiable (by simp) x) ((contMDiff_sphereSkewField A hA).mdifferentiable (by simp) x),
    show (fun y : Metric.sphere (0 : E) 1 ↦ mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) y
      (sphereSkewField (n := n) A hA y)) = A.toContinuousLinearMap ∘ (↑) from
        funext fun y ↦ mvfderiv_coe_sphereSkewField A hA y,
    A.toContinuousLinearMap.mvfderiv_comp_apply
      ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero)]
  simp only [LinearMap.coe_toContinuousLinearMap']
  set w := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) x (U x)
  linarith [hA w w, real_inner_comm (A w) w]

private local instance fact_finrank_fin3 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

private def fin3SkewOp (i j : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  { toFun := fun x ↦ inner ℝ (e i) x • e j - inner ℝ (e j) x • e i
    map_add' := fun _ _ ↦ by simp only [inner_add_right, add_smul]; module
    map_smul' := fun _ _ ↦ by simp only [real_inner_smul_right, RingHom.id_apply]; module }

private lemma fin3SkewOp_skew (i j : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (fin3SkewOp i j x) y = -inner ℝ x (fin3SkewOp i j y) := by
  simp only [fin3SkewOp, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x]; ring

private lemma fin3SkewOp_sum_eq (q wE : EuclideanSpace ℝ (Fin 3))
    (hq : inner ℝ q q = 1) (hw : inner ℝ wE q = 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, (inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) q *
      inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j) wE) • fin3SkewOp i j q) = wE := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  change (∑ i : Fin 3, ∑ j : Fin 3, (inner ℝ (e i) q * inner ℝ (e j) wE) • fin3SkewOp i j q) = wE
  have hsub (i j : Fin 3) : (inner ℝ (e i) q * inner ℝ (e j) wE) • fin3SkewOp i j q =
      inner ℝ (e i) q ^ 2 • (inner ℝ (e j) wE • e j) -
        (inner ℝ (e j) wE * inner ℝ (e j) q) • (inner ℝ (e i) q • e i) := by
    change (inner ℝ (e i) q * inner ℝ (e j) wE) • (inner ℝ (e i) q • e j -
      inner ℝ (e j) q • e i) = _; rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]; ring_nf
  simp_rw [hsub, Finset.sum_sub_distrib]
  have hnorm : (∑ i : Fin 3, inner ℝ (e i) q ^ 2) = 1 := by
    simpa only [pow_two, real_inner_comm q] using (e.sum_inner_mul_inner q q).trans hq
  have hdot : (∑ j : Fin 3, inner ℝ (e j) wE * inner ℝ (e j) q) = 0 := by
    simpa only [real_inner_comm wE] using (e.sum_inner_mul_inner wE q).trans hw
  have hL : (∑ i : Fin 3, ∑ j : Fin 3, inner ℝ (e i) q ^ 2 • (inner ℝ (e j) wE • e j)) = wE := by
    simp_rw [← Finset.smul_sum]; rw [← Finset.sum_smul, hnorm, one_smul]
    simpa only [real_inner_comm] using e.sum_repr' wE
  rw [hL, Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_smul, hdot, zero_smul], sub_zero]

/-- **Sharpness of the commutation hypothesis on `S²`.** On the round unit `2`-sphere `S²`,
ambient skew-adjoint rotations induce a finite family of smooth Killing vector fields that spans
`T_p S²` at every point `p : S²`, yet fails to pairwise commute (`mlieBracket ≠ 0`), and `S²` has
sectional curvature `1 ≠ 0` — demonstrating that pairwise commutation cannot be omitted from
`curvatureTensor_eq_zero_of_commuting_killingFields` or
`sectionalCurvature_eq_zero_of_commuting_killingFields`. -/
theorem exists_spanning_killingFields_noncommuting_sphere_two :
    ∃ (X : Fin 3 × Fin 3 →
        Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) x)
      (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u v : TangentSpace (𝓡 2) p),
      (∀ ij, IsKillingField (𝓡 2) (X ij)) ∧
      (∀ q, Submodule.span ℝ (Set.range fun ij ↦ X ij q) = ⊤) ∧
      (∃ a b, mlieBracket (𝓡 2) (X a) (X b) ≠ 0) ∧ LinearIndependent ℝ ![u, v] ∧
      (leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 2)) p u v = 1 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := (↑)
  let X : Fin 3 × Fin 3 →
      Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) x :=
    fun ij ↦ sphereSkewField (n := 2) (fin3SkewOp ij.1 ij.2) (fin3SkewOp_skew ij.1 ij.2)
  have hK : ∀ ij, IsKillingField (𝓡 2) (X ij) := fun ij ↦ isKillingField_sphereSkewField _ _
  let p0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨e 0, by simp⟩
  let u := X (0, 1) p0; let v := X (0, 2) p0
  have hev (i j k : Fin 3) :
      fin3SkewOp i j (e k) = inner ℝ (e i) (e k) • e j - inner ℝ (e j) (e k) • e i := rfl
  have huv : LinearIndependent ℝ ![u, v] := by
    have huE : mvfderiv (𝓡 2) ι p0 u = e 1 := by
      dsimp only [u, X, p0, ι]; rw [mvfderiv_coe_sphereSkewField, hev]; simp [e.inner_eq_ite]
    have hvE : mvfderiv (𝓡 2) ι p0 v = e 2 := by
      dsimp only [v, X, p0, ι]; rw [mvfderiv_coe_sphereSkewField, hev]; simp [e.inner_eq_ite]
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hmap := congrArg (mvfderiv (𝓡 2) ι p0) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, huE, hvE] at hmap
    have hli : LinearIndependent ℝ ![e 1, e 2] := (show (![e 1, e 2] : Fin 2 →
        EuclideanSpace ℝ (Fin 3)) = e ∘ ![1, 2] from funext fun k ↦ by fin_cases k <;> rfl) ▸
      e.orthonormal.linearIndependent.comp ![1, 2] (by decide)
    exact (Fintype.linearIndependent_iff.mp hli) c (by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hmap) i
  refine ⟨X, p0, u, v, hK, ?_, ?_, huv, (TauCeti.hasConstantSectionalCurvature_sphere
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).hasSectionalCurvatureAt p0
      |>.sectionalCurvature_eq u v huv⟩
  · intro q; rw [eq_top_iff]; intro w _
    have hsum : (∑ ij : Fin 3 × Fin 3,
        (inner ℝ (e ij.1) (ι q) * inner ℝ (e ij.2) (mvfderiv (𝓡 2) ι q w)) • X ij q) = w := by
      apply injective_mvfderiv_subtypeVal_sphere q
      simp only [map_sum, map_smul, X, mvfderiv_coe_sphereSkewField, Fintype.sum_prod_type]
      exact fin3SkewOp_sum_eq (ι q) (mvfderiv (𝓡 2) ι q w)
        (by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow])
        (by rw [real_inner_comm]; exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere q w)
    rw [← hsum]; exact Submodule.sum_mem _ fun ij _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self ij))
  · refine ⟨(0, 1), (1, 2), fun hzero ↦ ?_⟩
    have hval := congrArg (fun V : Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        TangentSpace (𝓡 2) x ↦ mvfderiv (𝓡 2) ι p0 (V p0)) hzero
    rw [Pi.zero_apply, map_zero, mvfderiv_mlieBracket (contMDiff_coe_sphere (m := 2) p0) (by simp)
      ((hK (0, 1)).contMDiff.mdifferentiable (by simp) p0)
      ((hK (1, 2)).contMDiff.mdifferentiable (by simp) p0)] at hval
    have hpush (ij : Fin 3 × Fin 3) : (fun y ↦ mvfderiv (𝓡 2) ι y (X ij y)) =
        (fin3SkewOp ij.1 ij.2).toContinuousLinearMap ∘ ι := funext fun y ↦
      mvfderiv_coe_sphereSkewField _ _ y
    rw [hpush (1, 2), hpush (0, 1), (fin3SkewOp 1 2).toContinuousLinearMap.mvfderiv_comp_apply
      ((contMDiff_coe_sphere (m := 1) p0).mdifferentiableAt one_ne_zero),
      (fin3SkewOp 0 1).toContinuousLinearMap.mvfderiv_comp_apply
        ((contMDiff_coe_sphere (m := 1) p0).mdifferentiableAt one_ne_zero)] at hval
    dsimp only [X, p0, ι] at hval; rw [mvfderiv_coe_sphereSkewField, mvfderiv_coe_sphereSkewField]
      at hval
    simp only [LinearMap.coe_toContinuousLinearMap', hev, e.inner_eq_ite, Fin.reduceEq, ↓reduceIte,
      one_smul, zero_smul, sub_zero, map_zero] at hval
    have hnorm := e.orthonormal.norm_eq_one 2; rw [hval, norm_zero] at hnorm; norm_num at hnorm
end SharpnessSphere
end RiemannianGeometry
end
