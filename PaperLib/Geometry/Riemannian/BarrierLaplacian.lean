/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BusemannFunction
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.Regularity.Interior
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Ball.Touching
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Topology.Connected.Basic

/-!
# Chart Laplacian Formulas, Barrier-Superharmonic Functions, and Strong Minimum Principle

This module bridges the intrinsic Riemannian Laplace–Beltrami operator `laplaceBeltrami I` on a
boundaryless `C^∞` Riemannian manifold of dimension `n + 1` with TauCeti's Euclidean PDE operators
on `EuclideanSpace ℝ (Fin (n + 1))` in both divergence form (`divMatrixGradient`) and
non-divergence form (`∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∂_b u`).

Using these coordinate formulas, we define barrier-superharmonic functions
(`IsBarrierSuperharmonic`, Calabi's upper support-function notion), prove the weak minimum
principle on coordinate balls and Calabi's strong minimum principle on connected manifolds, and
deduce the fundamental Cheeger–Gromoll identity `b₊ + b₋ = 0` for the opposite Busemann functions
of a geodesic line under `Ric ≥ 0`.
-/

noncomputable section
public section

open Bundle FiberBundle Filter Matrix Metric Riemannian.Tensor Set Topology
open TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Gradient Manifold Matrix RealInnerProductSpace Topology

namespace TauCeti

/-! ### 1. Matrix positive-definiteness and uniform ellipticity on compact sets -/

section MatrixHelpers

/-- The inverse of a real positive-definite matrix is positive-definite. -/
theorem posDef_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A⁻¹.PosDef := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hAherm : Aᴴ = A := hA.isHermitian.eq
  have hsymm : A⁻¹ᴴ = A⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hAherm]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  set y : ι → ℝ := A⁻¹ *ᵥ x
  have hAy : A *ᵥ y = x := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hmul, one_mulVec]
  have hy : y ≠ 0 := by
    intro h0
    apply hx
    rw [← hAy, h0, Matrix.mulVec_zero]
  have heq : star x ⬝ᵥ (A⁻¹ *ᵥ x) = star y ⬝ᵥ (A *ᵥ y) := by
    change star x ⬝ᵥ y = star y ⬝ᵥ (A *ᵥ y)
    rw [← hAy, star_trivial, star_trivial, dotProduct_comm (A *ᵥ y) y]
  rw [heq]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy

/-- Reindexing a positive-definite real matrix along an equivalence preserves
positive-definiteness. -/
theorem posDef_submatrix_of_posDef {ι ι' : Type*} [Finite ι] [Finite ι']
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (e : ι' ≃ ι) :
    (A.submatrix e e).PosDef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hsymm : (A.submatrix e e)ᴴ = A.submatrix e e := by
    ext i j
    have h := congrFun (congrFun hA.isHermitian.eq (e i)) (e j)
    simpa [Matrix.conjTranspose_apply] using h
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  set y : ι → ℝ := x ∘ e.symm
  have hy : y ≠ 0 := by
    intro h0
    apply hx
    funext i
    have := congrFun h0 (e i)
    simpa [y] using this
  have heq : star x ⬝ᵥ ((A.submatrix e e) *ᵥ x) = star y ⬝ᵥ (A *ᵥ y) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [y, Function.comp_apply, Equiv.symm_apply_apply]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
  rw [heq]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy

/-- Scaling a real positive-definite matrix by a positive real preserves positive-definiteness. -/
theorem posDef_smul_of_pos {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • A).PosDef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsymm : (c • A)ᴴ = c • A := by
    ext i j
    have h := congrFun (congrFun hA.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using congrArg (c * ·) h
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx
  have heq : star x ⬝ᵥ ((c • A) *ᵥ x) = c * (star x ⬝ᵥ (A *ᵥ x)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [heq]
  exact mul_pos hc hpos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A continuous field of positive-definite matrices on a compact subset of `EuclideanSpace ℝ ι`
is uniformly elliptic on that set. -/
theorem exists_uniformlyEllipticOn_of_compact_posDef [Nonempty ι]
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hcont : ∀ i j, ContinuousOn (fun z ↦ a z i j) K)
    (hpos : ∀ z ∈ K, (a z).PosDef) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn K a lam Lam := by
  by_cases hKne : K.Nonempty
  · let q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
      fun p ↦ (WithLp.ofLp p.2) ⬝ᵥ (a p.1 *ᵥ WithLp.ofLp p.2)
    have hq_cont : ContinuousOn q (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) := by
      have heq : q = fun p ↦ ∑ i, ∑ j, p.2 i * (a p.1 i j * p.2 j) := by
        funext p
        simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [heq]
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
      have hcoord : ∀ k, ContinuousOn
          (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 k)
          (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) := fun k ↦
        ((EuclideanSpace.proj k).continuous.comp continuous_snd).continuousOn
      have ha_ij : ContinuousOn
          (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ a p.1 i j)
          (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) :=
        (hcont i j).comp continuousOn_fst (fun _ hp ↦ hp.1)
      exact (hcoord i).mul (ha_ij.mul (hcoord j))
    have hcomp : IsCompact (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) :=
      hK.prod (isCompact_sphere 0 1)
    have hne : (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty :=
      hKne.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
    obtain ⟨⟨z₀, ξ₀⟩, hmem₀, hmin⟩ := hcomp.exists_isMinOn hne hq_cont
    set lam : ℝ := q (z₀, ξ₀)
    have hlam_pos : 0 < lam := by
      have hξ₀_ne : (WithLp.ofLp ξ₀ : ι → ℝ) ≠ 0 := by
        intro h0
        have hnorm : ‖ξ₀‖ = 1 := by simpa using hmem₀.2
        have hξ0 : ξ₀ = 0 := WithLp.ofLp_injective 2 h0
        rw [hξ0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hpd := (Matrix.posDef_iff_dotProduct_mulVec.mp (hpos z₀ hmem₀.1)).2 hξ₀_ne
      simpa only [lam, q, star_trivial] using hpd
    have hsum_cont : ContinuousOn (fun z ↦ ∑ i, ∑ j, |a z i j|) K :=
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (hcont i j).abs
    obtain ⟨z₁, -, hmax⟩ := hK.exists_isMaxOn hKne hsum_cont
    set Lam : ℝ := max lam (∑ i, ∑ j, |a z₁ i j|)
    refine ⟨lam, Lam, uniformlyEllipticOn_iff.mpr ⟨hlam_pos, le_max_left _ _,
      fun z hz ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
    · by_cases hξ : ξ = 0
      · subst hξ
        simp
      · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        set u : EuclideanSpace ℝ ι := ‖ξ‖⁻¹ • ξ
        have hu_mem : u ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hlam_le : lam ≤ q (z, u) := hmin ⟨hz, hu_mem⟩
        have hscale : q (z, ξ) = ‖ξ‖ ^ 2 * q (z, u) := by
          have hξu : ξ = ‖ξ‖ • u := by
            dsimp only [u]
            rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
          dsimp only [q]
          conv_lhs => rw [hξu]
          rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul]
          ring
        rw [Matrix.toQuadraticForm'_apply]
        change lam * ‖ξ‖ ^ 2 ≤ q (z, ξ)
        rw [hscale]
        nlinarith [sq_nonneg ‖ξ‖]
    · have hnorm_le : ‖matrixBilinearForm (a z)‖ ≤ Lam :=
        (norm_matrixBilinearForm_le_sum_abs (a z)).trans
          ((hmax hz).trans (le_max_right _ _))
      have h1 := (matrixBilinearForm (a z)).le_opNorm₂ η ξ
      rw [matrixBilinearForm_apply, Real.norm_eq_abs] at h1
      calc |η ⬝ᵥ (a z *ᵥ ξ)|
          ≤ ‖matrixBilinearForm (a z)‖ * ‖η‖ * ‖ξ‖ := h1
        _ ≤ Lam * ‖η‖ * ‖ξ‖ := by
            gcongr
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, 1, uniformlyEllipticOn_iff.mpr ⟨zero_lt_one, le_rfl, fun _ h ↦ h.elim⟩⟩

private theorem matrixBilinearForm_basisFun_gradient (A : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (i : ι) (w : EuclideanSpace ℝ ι) :
    matrixBilinearForm A (EuclideanSpace.basisFun ι ℝ i) (∇ u w) =
      ∑ j, A i j * fderiv ℝ u w (EuclideanSpace.single j 1) := by
  have hcoord : ∀ j, (∇ u w) j = fderiv ℝ u w (EuclideanSpace.single j 1) := fun j ↦ by
    rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, EuclideanSpace.basisFun_apply]
  rw [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply]
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_eq_single i]
  · change (EuclideanSpace.single i (1 : ℝ)) i * _ = _
    simp only [PiLp.single_apply, ite_true, one_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoord j]
  · intro k _ hki
    have h0 : (EuclideanSpace.single i (1 : ℝ)) k = 0 := by
      simp [hki]
    change (EuclideanSpace.single i (1 : ℝ)) k * _ = 0
    rw [h0, zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- General expansion of `divMatrixGradient a u` into non-divergence form at a point `z` where
`a` has `C¹` entries and `u` is `C²`. -/
theorem divMatrixGradient_eq_nondivergence {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} {z : EuclideanSpace ℝ ι}
    (ha : ∀ i j, DifferentiableAt ℝ (fun w ↦ a w i j) z) (hu : ContDiffAt ℝ 2 u z) :
    divMatrixGradient a u z =
      ∑ i, ∑ j, a z i j * fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      ∑ j, (∑ i, fderiv ℝ (fun w ↦ a w i j) z (EuclideanSpace.single i 1)) *
        fderiv ℝ u z (EuclideanSpace.single j 1) := by
  have hdu_c1 : ContDiffAt ℝ 1 (fderiv ℝ u) z := hu.fderiv_right (m := 1) (by norm_num)
  have hdu_diff : DifferentiableAt ℝ (fderiv ℝ u) z := hdu_c1.differentiableAt one_ne_zero
  rw [divMatrixGradient_def]
  have hterm : ∀ i,
      lineDeriv ℝ (fun w ↦ matrixBilinearForm (a w)
        (EuclideanSpace.basisFun ι ℝ i) (∇ u w)) z
        (EuclideanSpace.basisFun ι ℝ i) =
      ∑ j, (fderiv ℝ (fun w ↦ a w i j) z (EuclideanSpace.single i 1) *
            fderiv ℝ u z (EuclideanSpace.single j 1) +
          a z i j * fderiv ℝ (fderiv ℝ u) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := fun i ↦ by
    have hfun : (fun w ↦ matrixBilinearForm (a w) (EuclideanSpace.basisFun ι ℝ i) (∇ u w)) =
        fun w ↦ ∑ j, a w i j * fderiv ℝ u w (EuclideanSpace.single j 1) :=
      funext fun w ↦ matrixBilinearForm_basisFun_gradient (a w) u i w
    rw [hfun, EuclideanSpace.basisFun_apply]
    have hd_j : ∀ j,
        DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) z :=
      fun j ↦ hdu_diff.clm_apply (differentiableAt_const _)
    have hd_prod : ∀ j, DifferentiableAt ℝ
        (fun w ↦ a w i j * fderiv ℝ u w (EuclideanSpace.single j 1)) z :=
      fun j ↦ (ha i j).mul (hd_j j)
    have hd_sum : DifferentiableAt ℝ
        (fun w ↦ ∑ j, a w i j * fderiv ℝ u w (EuclideanSpace.single j 1)) z :=
      DifferentiableAt.fun_sum fun j _ ↦ hd_prod j
    rw [hd_sum.lineDeriv_eq_fderiv, fderiv_fun_sum fun j _ ↦ hd_prod j, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_mul (ha i j) (hd_j j), add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, fderiv_clm_apply_const_apply hdu_diff]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]

end MatrixHelpers

/-! ### 2. Euclidean chart coordinates and coordinate formulas for `laplaceBeltrami` -/

section ChartCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ}

/-- Linear topological equivalence identifying the model space `E` with
`EuclideanSpace ℝ (Fin (n + 1))` by mapping `Module.finBasis ℝ E` to the standard basis. -/
def coordModelEquiv (hdim : Module.finrank ℝ E = n + 1) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (((Module.finBasis ℝ E).reindex (finCongr hdim)).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm).toContinuousLinearEquiv

theorem coordModelEquiv_finBasis (hdim : Module.finrank ℝ E = n + 1) (i : Fin (n + 1)) :
    coordModelEquiv hdim (Module.finBasis ℝ E ((finCongr hdim).symm i)) =
      EuclideanSpace.single i 1 := by
  have hre : Module.finBasis ℝ E ((finCongr hdim).symm i) =
      ((Module.finBasis ℝ E).reindex (finCongr hdim)) i := by
    simp [Module.Basis.reindex_apply]
  ext j
  rw [hre]
  change (((Module.finBasis ℝ E).reindex (finCongr hdim)).equivFun
      (((Module.finBasis ℝ E).reindex (finCongr hdim)) i)) j =
    (EuclideanSpace.single i (1 : ℝ)) j
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply,
    PiLp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp]
theorem coordModelEquiv_symm_single (hdim : Module.finrank ℝ E = n + 1) (i : Fin (n + 1)) :
    (coordModelEquiv hdim).symm (EuclideanSpace.single i 1) =
      Module.finBasis ℝ E ((finCongr hdim).symm i) := by
  apply (coordModelEquiv hdim).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, coordModelEquiv_finBasis]

variable (I) in
/-- Forward Euclidean coordinate map on the chart at `α`. -/
def coordToEuc (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    M → EuclideanSpace ℝ (Fin (n + 1)) :=
  coordModelEquiv hdim ∘ extChartAt I α

variable (I) in
/-- Inverse Euclidean coordinate map from `EuclideanSpace ℝ (Fin (n + 1))` into the chart
at `α`. -/
def coordFromEuc (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    EuclideanSpace ℝ (Fin (n + 1)) → M :=
  (extChartAt I α).symm ∘ (coordModelEquiv hdim).symm

variable (I) in
/-- Open target domain in `EuclideanSpace ℝ (Fin (n + 1))` of the chart at `α`. -/
def coordTarget (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  (coordModelEquiv hdim).symm ⁻¹' (extChartAt I α).target

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem isOpen_coordTarget (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    IsOpen (coordTarget I hdim α) :=
  (isOpen_extChartAt_target (I := I) α).preimage (coordModelEquiv hdim).symm.continuous

omit [I.Boundaryless] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem coordToEuc_mem_coordTarget (hdim : Module.finrank ℝ E = n + 1) {α y : M}
    (hy : y ∈ (chartAt H α).source) :
    coordToEuc I hdim α y ∈ coordTarget I hdim α := by
  change (coordModelEquiv hdim).symm (coordModelEquiv hdim (extChartAt I α y)) ∈
    (extChartAt I α).target
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I α).map_source (by rwa [extChartAt_source])

omit [I.Boundaryless] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem coordFromEuc_mem_chart_source (hdim : Module.finrank ℝ E = n + 1) {α : M}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ coordTarget I hdim α) :
    coordFromEuc I hdim α z ∈ (chartAt H α).source := by
  have hmem := (extChartAt I α).map_target hz
  rwa [extChartAt_source] at hmem

omit [I.Boundaryless] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem coordFromEuc_coordToEuc (hdim : Module.finrank ℝ E = n + 1) {α y : M}
    (hy : y ∈ (chartAt H α).source) :
    coordFromEuc I hdim α (coordToEuc I hdim α y) = y := by
  change (extChartAt I α).symm ((coordModelEquiv hdim).symm
    (coordModelEquiv hdim (extChartAt I α y))) = y
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I α).left_inv (by rwa [extChartAt_source])

omit [I.Boundaryless] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem coordToEuc_coordFromEuc (hdim : Module.finrank ℝ E = n + 1) {α : M}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ coordTarget I hdim α) :
    coordToEuc I hdim α (coordFromEuc I hdim α z) = z := by
  change coordModelEquiv hdim (extChartAt I α ((extChartAt I α).symm
    ((coordModelEquiv hdim).symm z))) = z
  rw [(extChartAt I α).right_inv hz, ContinuousLinearEquiv.apply_symm_apply]

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem contMDiffOn_coordToEuc (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (coordToEuc I hdim α) (chartAt H α).source :=
  (coordModelEquiv hdim).contDiff.contMDiff.comp_contMDiffOn
    (by simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := α))

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem contMDiffOn_coordFromEuc (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞
      (coordFromEuc I hdim α) (coordTarget I hdim α) :=
  (contMDiffOn_extChartAt_symm (I := I) α).comp
    (coordModelEquiv hdim).symm.contDiff.contMDiff.contMDiffOn (fun _ hz ↦ hz)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem contDiffAt_comp_coordFromEuc (hdim : Module.finrank ℝ E = n + 1) {α : M}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ coordTarget I hdim α)
    {k : ℕ∞} {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) k f (coordFromEuc I hdim α z)) :
    ContDiffAt ℝ k (f ∘ coordFromEuc I hdim α) z :=
  contMDiffAt_iff_contDiffAt.mp <| hf.comp z
    (((contMDiffOn_coordFromEuc hdim α).of_le (by simp)).contMDiffAt
      ((isOpen_coordTarget hdim α).mem_nhds hz))

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem contMDiffAt_comp_coordToEuc (hdim : Module.finrank ℝ E = n + 1) {α y : M}
    (hy : y ∈ (chartAt H α).source) {k : ℕ∞} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffAt ℝ k u (coordToEuc I hdim α y)) :
    ContMDiffAt I 𝓘(ℝ) k (u ∘ coordToEuc I hdim α) y :=
  (contMDiffAt_iff_contDiffAt.mpr hu).comp y
    (((contMDiffOn_coordToEuc hdim α).of_le (by simp)).contMDiffAt
      ((chartAt H α).open_source.mem_nhds hy))

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Differentiating along the reindexed chart-local frame equals the Euclidean coordinate partial
derivative of `f ∘ coordFromEuc`. -/
theorem mvfderiv_chartLocalFrame_coordFromEuc (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {y : M} (hy : y ∈ (chartAt H α).source) {f : M → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f y) (i : Fin (n + 1)) :
    mvfderiv I f y (chartLocalFrame (I := I) α ((finCongr hdim).symm i) y) =
      fderiv ℝ (f ∘ coordFromEuc I hdim α) (coordToEuc I hdim α y)
        (EuclideanSpace.single i 1) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [mvfderiv_chartLocalFrame α hy hf]
  have hsymm_eq : (coordModelEquiv hdim).symm (coordToEuc I hdim α y) = extChartAt I α y := by
    change (coordModelEquiv hdim).symm (coordModelEquiv hdim (extChartAt I α y)) =
      extChartAt I α y
    exact (coordModelEquiv hdim).symm_apply_apply _
  have hdiff_ext : DifferentiableAt ℝ (f ∘ (extChartAt I α).symm)
      ((coordModelEquiv hdim).symm (coordToEuc I hdim α y)) := by
    rw [hsymm_eq]
    have hmem : extChartAt I α y ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source (by rwa [extChartAt_source])
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α y) := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hmem
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have hy' : (extChartAt I α).symm (extChartAt I α y) = y :=
      (extChartAt I α).left_inv (by rwa [extChartAt_source])
    exact mdifferentiableAt_iff_differentiableAt.mp ((hy'.symm ▸ hf).comp _ hsymm)
  have hcomp := (hdiff_ext.hasFDerivAt.comp (coordToEuc I hdim α y)
    (coordModelEquiv hdim).symm.hasFDerivAt).fderiv
  rw [hsymm_eq] at hcomp
  have hfun : (f ∘ (extChartAt I α).symm) ∘ (coordModelEquiv hdim).symm =
      f ∘ coordFromEuc I hdim α := rfl
  rw [hfun] at hcomp
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    coordModelEquiv_symm_single]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The local-frame coefficients of the Riemannian gradient are given by contracting the inverse
Gram matrix against the frame derivatives of `f`. -/
theorem localFrameCoeff_mgradient (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f : M → ℝ} (k : Fin (Module.finrank ℝ E)) :
    (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (mgradient I f y) =
      ∑ j, chartInvGramMatrix (I := I) α y k j *
        mvfderiv I f y (chartLocalFrame (I := I) α j y) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hexp := (sum_inner_chartDualFrame_smul (I := I) α hy (mgradient I f y)).1
  conv_lhs => rw [← hexp]
  rw [map_sum]
  have hcoeff : ∀ j,
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (inner ℝ (chartDualFrame (I := I) α j y) (mgradient I f y) •
          chartLocalFrame (I := I) α j y) =
      if k = j then inner ℝ (chartDualFrame (I := I) α j y) (mgradient I f y) else 0 :=
    fun j ↦ by
      rw [map_smul, chartLocalFrame_def, localFrameCoeff_localFrame (Module.finBasis ℝ E) hy_base]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte]
        exact mul_one _
      · simp only [hkj, ↓reduceIte]
        exact mul_zero _
  simp_rw [hcoeff]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, chartDualFrame_apply,
    sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, inner_mgradient]

variable (I) in
/-- The reindexed inverse metric matrix in Euclidean chart coordinates at `α`. -/
def chartMetricInv (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (chartInvGramMatrix (I := I) α (coordFromEuc I hdim α z)).submatrix
    (finCongr hdim).symm (finCongr hdim).symm

variable (I) in
/-- The chart volume density read in Euclidean chart coordinates at `α`. -/
def chartDensityCoord (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  chartVolumeDensity (I := I) α (coordFromEuc I hdim α z)

variable (I) in
/-- The divergence-form elliptic coefficient matrix `a(z) = ρ(z) G(z)⁻¹` in coordinates. -/
def chartDivMatrix (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  chartDensityCoord I hdim α z • chartMetricInv I hdim α z

variable (I) in
/-- The non-divergence drift vector field `bʲ(z) = ρ(z)⁻¹ ∑ᵢ ∂ᵢ(aⁱʲ)(z)` in coordinates. -/
def chartDrift (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ j, ((chartDensityCoord I hdim α z)⁻¹ *
    ∑ i, fderiv ℝ (fun w ↦ chartDivMatrix I hdim α w i j) z (EuclideanSpace.single i 1)) •
      EuclideanSpace.single j 1

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem chartDensityCoord_pos (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ coordTarget I hdim α) :
    0 < chartDensityCoord I hdim α z :=
  chartVolumeDensity_pos (I := I) α (by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      coordFromEuc_mem_chart_source hdim hz)

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem posDef_chartMetricInv (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ coordTarget I hdim α) :
    (chartMetricInv I hdim α z).PosDef := by
  have hbase : coordFromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using coordFromEuc_mem_chart_source hdim hz
  dsimp only [chartMetricInv]
  rw [chartInvGramMatrix_def]
  exact posDef_submatrix_of_posDef
    (posDef_inv_of_posDef (posDef_chartGramMatrix (I := I) α hbase)) (finCongr hdim).symm

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem posDef_chartDivMatrix (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ coordTarget I hdim α) :
    (chartDivMatrix I hdim α z).PosDef :=
  posDef_smul_of_pos (posDef_chartMetricInv hdim α hz) (chartDensityCoord_pos hdim α hz)

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem isSymm_chartDivMatrix (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ coordTarget I hdim α) :
    (chartDivMatrix I hdim α z).IsSymm := by
  have hH := (posDef_chartDivMatrix hdim α hz).isHermitian.eq
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j

omit [I.Boundaryless] in
theorem contDiffOn_chartMetricInv_entry (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (i j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ chartMetricInv I hdim α z i j) (coordTarget I hdim α) := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hinv := contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) α
    ((finCongr hdim).symm i) ((finCongr hdim).symm j)
  refine contMDiffOn_iff_contDiffOn.mp ?_
  exact hinv.comp (contMDiffOn_coordFromEuc hdim α) fun z hz ↦
    show coordFromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        coordFromEuc_mem_chart_source hdim hz

omit [I.Boundaryless] in
theorem contDiffOn_chartDensityCoord (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContDiffOn ℝ ∞ (chartDensityCoord I hdim α) (coordTarget I hdim α) := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hρ := contMDiffOn_chartVolumeDensity (I := I) (n := ∞) α
  refine contMDiffOn_iff_contDiffOn.mp ?_
  exact hρ.comp (contMDiffOn_coordFromEuc hdim α) fun z hz ↦
    show coordFromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        coordFromEuc_mem_chart_source hdim hz

omit [I.Boundaryless] in
theorem contDiffOn_chartDivMatrix_entry (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (i j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ chartDivMatrix I hdim α z i j) (coordTarget I hdim α) :=
  (contDiffOn_chartDensityCoord hdim α).mul (contDiffOn_chartMetricInv_entry hdim α i j)

theorem continuousOn_chartDrift (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContinuousOn (chartDrift I hdim α) (coordTarget I hdim α) := by
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  have hinv : ContinuousOn (fun z ↦ (chartDensityCoord I hdim α z)⁻¹)
      (coordTarget I hdim α) :=
    (contDiffOn_chartDensityCoord hdim α).continuousOn.inv₀ fun z hz ↦
      (chartDensityCoord_pos hdim α hz).ne'
  have hsum : ContinuousOn (fun z ↦ ∑ i, fderiv ℝ (fun w ↦ chartDivMatrix I hdim α w i j) z
      (EuclideanSpace.single i 1)) (coordTarget I hdim α) := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hd : ContDiffOn ℝ 1 (fun z ↦ chartDivMatrix I hdim α z i j) (coordTarget I hdim α) :=
      (contDiffOn_chartDivMatrix_entry hdim α i j).of_le (by simp)
    have hfd : ContinuousOn (fderiv ℝ (fun z ↦ chartDivMatrix I hdim α z i j))
        (coordTarget I hdim α) :=
      hd.continuousOn_fderiv_of_isOpen (isOpen_coordTarget hdim α) le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i 1)).continuous.comp_continuousOn hfd
  exact (hinv.mul hsum).smul continuousOn_const

omit [I.Boundaryless] in
/-- Uniform ellipticity of the divergence-form matrix `chartDivMatrix` on any compact subset of
the coordinate domain. -/
theorem exists_uniformlyEllipticOn_chartDivMatrix (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKsub : K ⊆ coordTarget I hdim α) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn K (chartDivMatrix I hdim α) lam Lam :=
  exists_uniformlyEllipticOn_of_compact_posDef hK
    (fun i j ↦ ((contDiffOn_chartDivMatrix_entry hdim α i j).mono hKsub).continuousOn)
    (fun _ hz ↦ posDef_chartDivMatrix hdim α (hKsub hz))

/-- Uniform ellipticity, trace bound, and drift bound for the non-divergence form of
`laplaceBeltrami` on any compact subset of the coordinate domain. -/
theorem exists_nondivergence_bounds_on_compact (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKsub : K ⊆ coordTarget I hdim α) :
    ∃ (lam Λ β : ℝ), 0 < lam ∧
      (∀ z ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        lam * ‖ξ‖ ^ 2 ≤ (chartMetricInv I hdim α z).toQuadraticForm' ξ) ∧
      (∀ z ∈ K, (chartMetricInv I hdim α z).trace ≤ Λ) ∧
      (∀ z ∈ K, ‖chartDrift I hdim α z‖ ≤ β) := by
  obtain ⟨lam, Lam, hUE⟩ := exists_uniformlyEllipticOn_of_compact_posDef hK
    (fun i j ↦ ((contDiffOn_chartMetricInv_entry hdim α i j).mono hKsub).continuousOn)
    (fun _ hz ↦ posDef_chartMetricInv hdim α (hKsub hz))
  have htr_cont : ContinuousOn (fun z ↦ (chartMetricInv I hdim α z).trace) K := by
    have hfun : (fun z ↦ (chartMetricInv I hdim α z).trace) =
        fun z ↦ ∑ i, chartMetricInv I hdim α z i i := by
      funext z; rfl
    rw [hfun]
    exact continuousOn_finsetSum _ fun i _ ↦
      ((contDiffOn_chartMetricInv_entry hdim α i i).mono hKsub).continuousOn
  have hb_cont : ContinuousOn (fun z ↦ ‖chartDrift I hdim α z‖) K :=
    ((continuousOn_chartDrift hdim α).mono hKsub).norm
  by_cases hKne : K.Nonempty
  · obtain ⟨z₁, -, hz₁⟩ := hK.exists_isMaxOn hKne htr_cont
    obtain ⟨z₂, -, hz₂⟩ := hK.exists_isMaxOn hKne hb_cont
    exact ⟨lam, (chartMetricInv I hdim α z₁).trace, ‖chartDrift I hdim α z₂‖, hUE.pos,
      fun _ hz ξ ↦ hUE.lower_bound hz ξ, fun _ hz ↦ hz₁ hz, fun _ hz ↦ hz₂ hz⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨lam, 0, 0, hUE.pos, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- **Divergence-form coordinate formula for `laplaceBeltrami`.**
At any point `y` of the chart at `α` where `f` is `C²`, `ρ(y) * Δ f(y)` equals
`divMatrixGradient (chartDivMatrix α) (f ∘ coordFromEuc α) (coordToEuc α y)`. -/
theorem chartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient
    (hdim : Module.finrank ℝ E = n + 1) (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f y) :
    chartVolumeDensity (I := I) α y * laplaceBeltrami I f y =
      divMatrixGradient (chartDivMatrix I hdim α) (f ∘ coordFromEuc I hdim α)
        (coordToEuc I hdim α y) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hgrad_c1 : ContMDiffAt I I.tangent 1
      (fun x ↦ TotalSpace.mk' E x (mgradient I f x)) y :=
    contMDiffAt_mgradient (I := I) (f := f) (x := y) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)
  have hgrad_mdiff : MDiffAt (T% (mgradient I f)) y := hgrad_c1.mdifferentiableAt one_ne_zero
  rw [laplaceBeltrami_def, chartVolumeDensity_mul_divergence α hy_base hgrad_mdiff,
    divMatrixGradient_def, ← (finCongr hdim).symm.sum_comp]
  have hf_ev : ∀ᶠ x in 𝓝 y, ContMDiffAt I 𝓘(ℝ) 2 f x :=
    (TauCeti.isOpen_setOfPred_contMDiffAt (I := I) (I' := 𝓘(ℝ)) (n := 2) (f := f)
      (by simp)).mem_nhds hf
  have hsrc_ev : ∀ᶠ x in 𝓝 y, x ∈ (chartAt H α).source :=
    (chartAt H α).open_source.mem_nhds hy
  have hzu : coordToEuc I hdim α y ∈ coordTarget I hdim α := coordToEuc_mem_coordTarget hdim hy
  have hu_c2 : ContDiffAt ℝ 2 (f ∘ coordFromEuc I hdim α) (coordToEuc I hdim α y) := by
    have hf' : ContMDiffAt I 𝓘(ℝ) 2 f (coordFromEuc I hdim α (coordToEuc I hdim α y)) := by
      rwa [coordFromEuc_coordToEuc hdim hy]
    exact contDiffAt_comp_coordFromEuc hdim hzu hf'
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set φ_i : M → ℝ := fun x ↦
    chartVolumeDensity (I := I) α x *
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E)
        ((finCongr hdim).symm i) x (mgradient I f x)
  set ψ_i : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun w ↦
    matrixBilinearForm (chartDivMatrix I hdim α w)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (∇ (f ∘ coordFromEuc I hdim α) w)
  have hψ_eq_ev : φ_i =ᶠ[𝓝 y] ψ_i ∘ coordToEuc I hdim α := by
    filter_upwards [hf_ev, hsrc_ev] with x hfx hx
    dsimp only [φ_i, ψ_i, Function.comp_apply]
    rw [localFrameCoeff_mgradient α hx, ← (finCongr hdim).symm.sum_comp, Finset.mul_sum,
      matrixBilinearForm_basisFun_gradient]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mvfderiv_chartLocalFrame_coordFromEuc hdim α hx (hfx.mdifferentiableAt two_ne_zero) j]
    dsimp only [chartDivMatrix, chartDensityCoord, chartMetricInv]
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, coordFromEuc_coordToEuc hdim hx]
    ring
  have hψ_diff : DifferentiableAt ℝ ψ_i (coordToEuc I hdim α y) := by
    have hψ_exp : ψ_i = fun w ↦ ∑ j, chartDivMatrix I hdim α w i j *
        fderiv ℝ (f ∘ coordFromEuc I hdim α) w (EuclideanSpace.single j 1) :=
      funext fun w ↦ matrixBilinearForm_basisFun_gradient _ _ i w
    rw [hψ_exp]
    have hdu : DifferentiableAt ℝ (fderiv ℝ (f ∘ coordFromEuc I hdim α))
        (coordToEuc I hdim α y) :=
      (hu_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    have ha_diff : DifferentiableAt ℝ (fun w ↦ chartDivMatrix I hdim α w i j)
        (coordToEuc I hdim α y) :=
      ((contDiffOn_chartDivMatrix_entry hdim α i j).contDiffAt
        ((isOpen_coordTarget hdim α).mem_nhds hzu)).differentiableAt (by simp)
    exact ha_diff.mul (hdu.clm_apply (differentiableAt_const _))
  have hψ_mdiff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) ψ_i
      (coordToEuc I hdim α y) :=
    hψ_diff.mdifferentiableAt
  have hψ_comp_mdiff : MDifferentiableAt I 𝓘(ℝ) (ψ_i ∘ coordToEuc I hdim α) y :=
    hψ_mdiff.comp y
      (((contMDiffOn_coordToEuc hdim α).contMDiffAt
        ((chartAt H α).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [hψ_eq_ev.mvfderiv_eq, mvfderiv_chartLocalFrame_coordFromEuc hdim α hy hψ_comp_mdiff i,
    EuclideanSpace.basisFun_apply, hψ_diff.lineDeriv_eq_fderiv]
  have hcomp_ev :
      (ψ_i ∘ coordToEuc I hdim α) ∘ coordFromEuc I hdim α =ᶠ[𝓝 (coordToEuc I hdim α y)]
        ψ_i := by
    filter_upwards [(isOpen_coordTarget hdim α).mem_nhds hzu] with w hw
    simp only [Function.comp_apply, coordToEuc_coordFromEuc hdim hw]
  rw [hcomp_ev.fderiv_eq]

/-- Relation between `divMatrixGradient (chartDivMatrix α)` and the non-divergence elliptic
operator of `chartMetricInv` and `chartDrift`. -/
theorem divMatrixGradient_chartDivMatrix_eq_mul_nondivergence
    (hdim : Module.finrank ℝ E = n + 1) (α : M) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ coordTarget I hdim α) {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffAt ℝ 2 u z) :
    divMatrixGradient (chartDivMatrix I hdim α) u z =
      chartDensityCoord I hdim α z *
        (∑ i, ∑ j, chartMetricInv I hdim α z i j *
            fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ u z (chartDrift I hdim α z)) := by
  have ha_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ chartDivMatrix I hdim α w i j) z :=
    fun i j ↦ ((contDiffOn_chartDivMatrix_entry hdim α i j).contDiffAt
      ((isOpen_coordTarget hdim α).mem_nhds hz)).differentiableAt (by simp)
  rw [divMatrixGradient_eq_nondivergence ha_diff hu]
  have hρ_ne : chartDensityCoord I hdim α z ≠ 0 := (chartDensityCoord_pos hdim α hz).ne'
  have hdrift : fderiv ℝ u z (chartDrift I hdim α z) =
      (chartDensityCoord I hdim α z)⁻¹ *
        ∑ j, (∑ i, fderiv ℝ (fun w ↦ chartDivMatrix I hdim α w i j) z
          (EuclideanSpace.single i 1)) * fderiv ℝ u z (EuclideanSpace.single j 1) := by
    dsimp only [chartDrift]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_assoc]
  rw [hdrift, mul_add, ← mul_assoc, mul_inv_cancel₀ hρ_ne, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [chartDivMatrix]
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- **Non-divergence coordinate formula for `laplaceBeltrami`.** -/
theorem laplaceBeltrami_eq_nondivergence (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {y : M} (hy : y ∈ (chartAt H α).source) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f y) :
    laplaceBeltrami I f y =
      ∑ i, ∑ j, chartMetricInv I hdim α (coordToEuc I hdim α y) i j *
          fderiv ℝ (fderiv ℝ (f ∘ coordFromEuc I hdim α)) (coordToEuc I hdim α y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (f ∘ coordFromEuc I hdim α) (coordToEuc I hdim α y)
          (chartDrift I hdim α (coordToEuc I hdim α y)) := by
  have hz : coordToEuc I hdim α y ∈ coordTarget I hdim α := coordToEuc_mem_coordTarget hdim hy
  have hu : ContDiffAt ℝ 2 (f ∘ coordFromEuc I hdim α) (coordToEuc I hdim α y) := by
    have hf' : ContMDiffAt I 𝓘(ℝ) 2 f (coordFromEuc I hdim α (coordToEuc I hdim α y)) := by
      rwa [coordFromEuc_coordToEuc hdim hy]
    exact contDiffAt_comp_coordFromEuc hdim hz hf'
  have h1 := chartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim α hy hf
  rw [divMatrixGradient_chartDivMatrix_eq_mul_nondivergence hdim α hz hu] at h1
  have hρ_eq : chartDensityCoord I hdim α (coordToEuc I hdim α y) =
      chartVolumeDensity (I := I) α y := by
    dsimp only [chartDensityCoord]
    rw [coordFromEuc_coordToEuc hdim hy]
  rw [hρ_eq] at h1
  have hρ_pos : 0 < chartVolumeDensity (I := I) α y := by
    rw [← hρ_eq]
    exact chartDensityCoord_pos hdim α hz
  exact mul_left_cancel₀ hρ_pos.ne' h1

/-- Pointwise linearity of `laplaceBeltrami` for functions that are `C²` at a point `y`. -/
theorem laplaceBeltrami_add_smul_of_contMDiffAt (hdim : Module.finrank ℝ E = n + 1)
    {f g : M → ℝ} {y : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f y)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g y) (r : ℝ) :
    laplaceBeltrami I (f + r • g) y = laplaceBeltrami I f y + r * laplaceBeltrami I g y := by
  have hy : y ∈ (chartAt H y).source := mem_chart_source H y
  have hz : coordToEuc I hdim y y ∈ coordTarget I hdim y := coordToEuc_mem_coordTarget hdim hy
  have huf : ContDiffAt ℝ 2 (f ∘ coordFromEuc I hdim y) (coordToEuc I hdim y y) := by
    have hf' : ContMDiffAt I 𝓘(ℝ) 2 f (coordFromEuc I hdim y (coordToEuc I hdim y y)) := by
      rwa [coordFromEuc_coordToEuc hdim hy]
    exact contDiffAt_comp_coordFromEuc hdim hz hf'
  have hug : ContDiffAt ℝ 2 (g ∘ coordFromEuc I hdim y) (coordToEuc I hdim y y) := by
    have hg' : ContMDiffAt I 𝓘(ℝ) 2 g (coordFromEuc I hdim y (coordToEuc I hdim y y)) := by
      rwa [coordFromEuc_coordToEuc hdim hy]
    exact contDiffAt_comp_coordFromEuc hdim hz hg'
  have hrg : ContMDiffAt I 𝓘(ℝ) 2 (r • g) y :=
    show ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ r * g x) y from contMDiffAt_const.mul hg
  have hfg : ContMDiffAt I 𝓘(ℝ) 2 (f + r • g) y := hf.add hrg
  rw [laplaceBeltrami_eq_nondivergence hdim y hy hfg,
    laplaceBeltrami_eq_nondivergence hdim y hy hf,
    laplaceBeltrami_eq_nondivergence hdim y hy hg]
  have hcomp : (f + r • g) ∘ coordFromEuc I hdim y =
      (f ∘ coordFromEuc I hdim y) + r • (g ∘ coordFromEuc I hdim y) := rfl
  rw [hcomp]
  exact sum_mul_fderiv_fderiv_add_fderiv_add_smul huf hug r _

/-- At a local minimum of a `C²` function, its Laplace–Beltrami operator is nonnegative. -/
theorem laplaceBeltrami_nonneg_of_isLocalMin (hdim : Module.finrank ℝ E = n + 1)
    {f : M → ℝ} {y : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f y) (hmin : IsLocalMin f y) :
    0 ≤ laplaceBeltrami I f y := by
  have hy : y ∈ (chartAt H y).source := mem_chart_source H y
  have hz : coordToEuc I hdim y y ∈ coordTarget I hdim y := coordToEuc_mem_coordTarget hdim hy
  set z := coordToEuc I hdim y y
  set u := f ∘ coordFromEuc I hdim y
  have hu : ContDiffAt ℝ 2 u z := by
    have hf' : ContMDiffAt I 𝓘(ℝ) 2 f (coordFromEuc I hdim y z) := by
      rwa [coordFromEuc_coordToEuc hdim hy]
    exact contDiffAt_comp_coordFromEuc hdim hz hf'
  have hmin_u : IsLocalMin u z := by
    have hcont : ContinuousAt (coordFromEuc I hdim y) z :=
      (contMDiffOn_coordFromEuc hdim y).continuousOn.continuousAt
        ((isOpen_coordTarget hdim y).mem_nhds hz)
    have hfz : coordFromEuc I hdim y z = y := coordFromEuc_coordToEuc hdim hy
    have hcont' : Filter.Tendsto (coordFromEuc I hdim y) (𝓝 z) (𝓝 y) := by
      simpa only [hfz] using hcont.tendsto
    change ∀ᶠ w in 𝓝 z, f (coordFromEuc I hdim y z) ≤ f (coordFromEuc I hdim y w)
    rw [hfz]
    exact hcont'.eventually hmin
  have hmax_neg : IsLocalMax (-u) z := hmin_u.neg
  have hpd := posDef_chartMetricInv hdim y hz
  have hnn : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
      0 ≤ (chartMetricInv I hdim y z).toQuadraticForm' ξ := fun ξ ↦ by
    by_cases hξ : (WithLp.ofLp ξ : Fin (n + 1) → ℝ) = 0
    · simp [Matrix.toQuadraticForm'_apply, hξ]
    · exact le_of_lt (by
        simpa [Matrix.toQuadraticForm'_apply, star_trivial] using
          (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hξ)
  by_contra hlt
  push Not at hlt
  rw [laplaceBeltrami_eq_nondivergence hdim y hy hf] at hlt
  have hpos : 0 < ∑ i, ∑ j, chartMetricInv I hdim y z i j *
        fderiv ℝ (fderiv ℝ (-u)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (-u) z (chartDrift I hdim y z) := by
    rw [sum_mul_fderiv_fderiv_add_fderiv_neg (chartMetricInv I hdim y z) u z
      (chartDrift I hdim y z)]
    linarith
  exact not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos hnn hu.neg hpos hmax_neg

end ChartCoordinates

/-! ### 3. Barrier-superharmonic functions and weak/strong minimum principles -/

section BarrierSuperharmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ}

variable (I) in
/-- **Calabi barrier-superharmonicity.** A continuous function `u : M → ℝ` is
barrier-superharmonic (`Δ u ≤ 0` in the barrier sense) if at every point `p` and for every
`ε > 0`, there is a `C²` upper support function `g` touching `u` from above at `p` with
`laplaceBeltrami I g p ≤ ε`. -/
@[expose] def IsBarrierSuperharmonic (u : M → ℝ) : Prop :=
  Continuous u ∧ ∀ (p : M) (ε : ℝ), 0 < ε →
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 g p ∧ g p = u p ∧
      (∀ᶠ x in 𝓝 p, u x ≤ g x) ∧ laplaceBeltrami I g p ≤ ε

/-- The sum of two barrier-superharmonic functions is barrier-superharmonic. -/
theorem IsBarrierSuperharmonic.add (hdim : Module.finrank ℝ E = n + 1)
    {u v : M → ℝ} (hu : IsBarrierSuperharmonic I u) (hv : IsBarrierSuperharmonic I v) :
    IsBarrierSuperharmonic I (u + v) := by
  refine ⟨hu.1.add hv.1, fun p ε hε ↦ ?_⟩
  obtain ⟨g₁, hg₁_sm, hg₁_p, hg₁_ge, hg₁_lap⟩ := hu.2 p (ε / 2) (half_pos hε)
  obtain ⟨g₂, hg₂_sm, hg₂_p, hg₂_ge, hg₂_lap⟩ := hv.2 p (ε / 2) (half_pos hε)
  refine ⟨g₁ + g₂, hg₁_sm.add hg₂_sm, by simp [hg₁_p, hg₂_p], ?_, ?_⟩
  · filter_upwards [hg₁_ge, hg₂_ge] with x hx₁ hx₂
    exact add_le_add hx₁ hx₂
  · have hlin := laplaceBeltrami_add_smul_of_contMDiffAt (I := I) hdim hg₁_sm hg₂_sm 1
    simp only [one_smul, one_mul] at hlin
    linarith

/-- Every Busemann function of a ray on a complete `C^∞` Riemannian manifold with `Ric ≥ 0` is
barrier-superharmonic. -/
theorem isBarrierSuperharmonic_busemannFun {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] [RiemannianBundle (fun x : M' ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M' ↦ TangentSpace I x)]
    [IsRiemannianManifold I M'] [CompleteSpace M']
    (hRic : ∀ (x : M') (v : TangentSpace I x),
      0 ≤ (CovariantDerivative.leviCivitaConnection I M').ricciTensor x v v)
    {γ : ℝ → M'} (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) :
    IsBarrierSuperharmonic I (busemannFun γ) := by
  refine ⟨continuous_busemannFun hγ, fun p ε hε ↦ ?_⟩
  set r : ℝ := ((Module.finrank ℝ E : ℝ) + 1) / ε
  have hr : 0 < r := by positivity
  obtain ⟨g, hg_sm, hg_p, hg_ge, hg_lap⟩ :=
    exists_smooth_upperBarrier_busemannFun (I := I) hRic hγ p hr
  refine ⟨g, hg_sm.of_le (by simp), hg_p, hg_ge, hg_lap.trans ?_⟩
  rw [div_le_iff₀ hr]
  dsimp only [r]
  rw [mul_div_cancel₀ _ hε.ne']
  linarith

/-- **Weak minimum principle on a Euclidean coordinate ball.**
If `v` is continuous on `closedBall z₀ R ⊆ coordTarget α`, nonnegative on `sphere z₀ R`, and
admits `C²` upper barriers with arbitrarily small Laplacian at every interior point of
`ball z₀ R`, then `0 ≤ v` on all of `closedBall z₀ R`. -/
theorem nonneg_of_barrierSuperharmonic_on_ball (hdim : Module.finrank ℝ E = n + 1)
    {α : M} {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall z₀ R ⊆ coordTarget I hdim α)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcont : ContinuousOn v (closedBall z₀ R))
    (hbar : ∀ z ∈ ball z₀ R, ∀ ε : ℝ, 0 < ε →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 g (coordFromEuc I hdim α z) ∧
        g (coordFromEuc I hdim α z) = v z ∧
        (∀ᶠ w in 𝓝 z, v w ≤ g (coordFromEuc I hdim α w)) ∧
        laplaceBeltrami I g (coordFromEuc I hdim α z) ≤ ε)
    (hbdy : ∀ z ∈ sphere z₀ R, 0 ≤ v z) :
    ∀ z ∈ closedBall z₀ R, 0 ≤ v z := by
  by_contra hnot
  push Not at hnot
  obtain ⟨z_neg, hz_neg_mem, hv_neg⟩ := hnot
  obtain ⟨lam, -, β, hlam, hA, -, hb⟩ :=
    exists_nondivergence_bounds_on_compact hdim α (isCompact_closedBall z₀ R) hsub
  set e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set α_exp : ℝ := β / lam + 1
  set ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ Real.exp (α_exp * ⟪e₀, z⟫)
  have hψ_sm : ContDiff ℝ ∞ ψ :=
    (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).exp
  have hKne : (closedBall z₀ R).Nonempty := ⟨z₀, mem_closedBall_self hR.le⟩
  obtain ⟨z_min_ψ, hz_min_ψ, hψ_min⟩ :=
    (isCompact_closedBall z₀ R).exists_isMinOn hKne hψ_sm.continuous.continuousOn
  obtain ⟨z_max_ψ, -, hψ_max⟩ :=
    (isCompact_closedBall z₀ R).exists_isMaxOn hKne hψ_sm.continuous.continuousOn
  set M_ψ : ℝ := ψ z_max_ψ + 1
  have hψ_lt_M : ∀ z ∈ closedBall z₀ R, ψ z - M_ψ ≤ -1 := fun z hz ↦ by
    have hle : ψ z ≤ ψ z_max_ψ := hψ_max hz
    dsimp only [M_ψ]
    linarith
  have hβ_nn : 0 ≤ β := (norm_nonneg _).trans (hb z₀ (mem_closedBall_self hR.le))
  have hα_pos : 0 < α_exp := by positivity
  set c₀ : ℝ := α_exp * lam * ψ z_min_ψ
  have hc₀_pos : 0 < c₀ := by
    have hψp : 0 < ψ z_min_ψ := Real.exp_pos _
    positivity
  -- Perturb `v` upward by `-η * (ψ - M_ψ) > 0` so it stays negative at `z_neg`.
  set η : ℝ := (-v z_neg) / (2 * (M_ψ - ψ z_neg))
  have hdenom_pos : 0 < M_ψ - ψ z_neg := by
    have := hψ_lt_M z_neg hz_neg_mem
    linarith
  have hη_pos : 0 < η := by
    have hneg : 0 < -v z_neg := neg_pos.mpr hv_neg
    positivity
  set w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ v z - η * (ψ z - M_ψ)
  have hw_cont : ContinuousOn w (closedBall z₀ R) :=
    hcont.sub (continuousOn_const.mul (hψ_sm.continuous.continuousOn.sub continuousOn_const))
  have hw_neg : w z_neg < 0 := by
    dsimp only [w, η]
    have hne : M_ψ - ψ z_neg ≠ 0 := hdenom_pos.ne'
    have hcalc : (-v z_neg) / (2 * (M_ψ - ψ z_neg)) * (ψ z_neg - M_ψ) = v z_neg / 2 := by
      field_simp [hne]
      ring
    rw [hcalc]
    linarith
  obtain ⟨z_star, hz_star_mem, hz_star_min⟩ :=
    (isCompact_closedBall z₀ R).exists_isMinOn hKne hw_cont
  have hw_star_lt : w z_star < 0 := (hz_star_min hz_neg_mem).trans_lt hw_neg
  have hz_star_ball : z_star ∈ ball z₀ R := by
    by_contra hnot_ball
    have hsph : z_star ∈ sphere z₀ R := by
      rw [mem_sphere]
      rw [mem_closedBall] at hz_star_mem
      rw [mem_ball] at hnot_ball
      linarith
    have hv_nn : 0 ≤ v z_star := hbdy z_star hsph
    have hsub_le : ψ z_star - M_ψ ≤ -1 := hψ_lt_M z_star hz_star_mem
    have hw_nn : 0 ≤ w z_star := by
      dsimp only [w]
      nlinarith
    linarith
  -- Construct a `C²` upper barrier for `v` at `y_star = coordFromEuc z_star` with tiny Laplacian.
  obtain ⟨g, hg_sm, hg_val, hg_ge, hg_lap⟩ :=
    hbar z_star hz_star_ball (η * c₀ / 2) (by positivity)
  set y_star := coordFromEuc I hdim α z_star
  have hy_star_src : y_star ∈ (chartAt H α).source :=
    coordFromEuc_mem_chart_source hdim (hsub hz_star_mem)
  have hto_star : coordToEuc I hdim α y_star = z_star :=
    coordToEuc_coordFromEuc hdim (hsub hz_star_mem)
  set ψM : M → ℝ := fun y ↦ ψ (coordToEuc I hdim α y) - M_ψ
  have hψM_sm : ContMDiffAt I 𝓘(ℝ) 2 ψM y_star :=
    contMDiffAt_comp_coordToEuc hdim hy_star_src
      ((hψ_sm.sub contDiff_const).contDiffAt.of_le (by simp))
  have hψM_lap : c₀ ≤ laplaceBeltrami I ψM y_star := by
    rw [laplaceBeltrami_eq_nondivergence hdim α hy_star_src hψM_sm, hto_star]
    have hcomp_ev : ψM ∘ coordFromEuc I hdim α =ᶠ[𝓝 z_star] fun z ↦ ψ z - M_ψ := by
      filter_upwards [(isOpen_coordTarget hdim α).mem_nhds (hsub hz_star_mem)] with z hz
      simp only [ψM, Function.comp_apply, coordToEuc_coordFromEuc hdim hz]
    have hfd_eq : fderiv ℝ (ψM ∘ coordFromEuc I hdim α) z_star = fderiv ℝ ψ z_star := by
      rw [hcomp_ev.fderiv_eq, fderiv_sub_const]
    have hfd2_eq : fderiv ℝ (fderiv ℝ (ψM ∘ coordFromEuc I hdim α)) z_star =
        fderiv ℝ (fderiv ℝ ψ) z_star := by
      have hfd_ev :
          fderiv ℝ (ψM ∘ coordFromEuc I hdim α) =ᶠ[𝓝 z_star] fderiv ℝ ψ := by
        filter_upwards [hcomp_ev.eventuallyEq_nhds] with z hz
        rw [hz.fderiv_eq, fderiv_sub_const]
      exact hfd_ev.fderiv_eq
    rw [hfd_eq, hfd2_eq]
    have hexp_lb := mul_exp_le_sum_mul_fderiv_fderiv_add_fderiv_exp_inner hlam
      (hA z_star hz_star_mem) he₀ (hb z_star hz_star_mem) z_star
    have hmin_le : ψ z_min_ψ ≤ ψ z_star := hψ_min hz_star_mem
    have hc₀_le : c₀ ≤ α_exp * lam * ψ z_star := by
      dsimp only [c₀]
      gcongr
    exact hc₀_le.trans hexp_lb
  set h_tot : M → ℝ := g + (-η) • ψM
  have hh_sm : ContMDiffAt I 𝓘(ℝ) 2 h_tot y_star :=
    hg_sm.add (show ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (-η) * ψM y) y_star from
      contMDiffAt_const.mul hψM_sm)
  have hh_min : IsLocalMin h_tot y_star := by
    have hto_cont : ContinuousAt (coordToEuc I hdim α) y_star :=
      (contMDiffOn_coordToEuc hdim α).continuousOn.continuousAt
        ((chartAt H α).open_source.mem_nhds hy_star_src)
    have hball_nhds : ∀ᶠ y in 𝓝 y_star, coordToEuc I hdim α y ∈ ball z₀ R :=
      hto_cont.preimage_mem_nhds (by rw [hto_star]; exact isOpen_ball.mem_nhds hz_star_ball)
    have hge_nhds : ∀ᶠ y in 𝓝 y_star, v (coordToEuc I hdim α y) ≤
        g (coordFromEuc I hdim α (coordToEuc I hdim α y)) :=
      hto_cont.eventually (by rwa [hto_star])
    filter_upwards [(chartAt H α).open_source.mem_nhds hy_star_src, hball_nhds, hge_nhds] with
      y hy_src hy_ball hy_ge
    rw [coordFromEuc_coordToEuc hdim hy_src] at hy_ge
    have hw_le : w z_star ≤ w (coordToEuc I hdim α y) :=
      hz_star_min (ball_subset_closedBall hy_ball)
    dsimp only [h_tot, ψM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg_val, hto_star]
    dsimp only [w] at hw_le
    linarith
  have hlap_nn : 0 ≤ laplaceBeltrami I h_tot y_star :=
    laplaceBeltrami_nonneg_of_isLocalMin hdim hh_sm hh_min
  have hlap_lin : laplaceBeltrami I h_tot y_star =
      laplaceBeltrami I g y_star + (-η) * laplaceBeltrami I ψM y_star :=
    laplaceBeltrami_add_smul_of_contMDiffAt hdim hg_sm hψM_sm (-η)
  rw [hlap_lin] at hlap_nn
  nlinarith

/-- Hopf-type touching-ball contradiction for a nonnegative barrier-superharmonic function in a
chart: there is no interior ball on which `u ∘ coordFromEuc > 0` while `u ∘ coordFromEuc` vanishes
at a boundary point `y + R • e`. -/
private theorem not_touchingBall_of_isBarrierSuperharmonic (hdim : Module.finrank ℝ E = n + 1)
    {u : M → ℝ} (hu : IsBarrierSuperharmonic I u) (hnn : ∀ x : M, 0 ≤ u x) (x : M)
    {y e : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hsub : closedBall y R ⊆ coordTarget I hdim x)
    (hval : u (coordFromEuc I hdim x (y + R • e)) = 0)
    (hpos : ∀ z ∈ ball y R, 0 < u (coordFromEuc I hdim x z)) : False := by
  set φ := coordToEuc I hdim x
  set φ_inv := coordFromEuc I hdim x
  set s := coordTarget I hdim x
  set z₂ := y + R • e
  have hz₂_s : z₂ ∈ s := hsub (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
      he, mul_one])
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_coordTarget hdim x) z₂ hz₂_s
  set r : ℝ := min (R / 2) (δ / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_R : r ≤ R / 2 := min_le_left _ _
  have hr_δ : r ≤ δ / 3 := min_le_right _ _
  set y' := z₂ - r • e
  have hball_in : ∀ z ∈ closedBall y' r, z ≠ z₂ → z ∈ ball y R := fun z hz hne ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsq_le : ‖z - y'‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z - y')]
    have hdiff_ne : z - z₂ ≠ 0 := sub_ne_zero.mpr hne
    have hsq_pos : 0 < ‖z - z₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)
    have hz_sub : z - z₂ = (z - y') - r • e := by dsimp only [y']; abel
    have hzy : z - y = (z - y') + (R - r) • e := by
      dsimp only [y', z₂]
      rw [sub_smul]; abel
    have hexp1 : ‖z - z₂‖ ^ 2 = ‖z - y'‖ ^ 2 - 2 * r * ⟪z - y', e⟫ + r ^ 2 := by
      rw [hz_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one,
        real_inner_smul_right]
      ring
    have hexp2 : ‖z - y‖ ^ 2 =
        ‖z - y'‖ ^ 2 + 2 * (R - r) * ⟪z - y', e⟫ + (R - r) ^ 2 := by
      rw [hzy, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R - r), he,
        mul_one, real_inner_smul_right]
      ring
    have hinner_lt : ⟪z - y', e⟫ < r := by nlinarith
    have hnorm_sq_lt : ‖z - y‖ ^ 2 < R ^ 2 := by nlinarith
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (z - y)]
  set K := closedBall z₂ (r / 2)
  have hKsub : K ⊆ s := fun z hz ↦ hδ_sub (by
    rw [mem_ball]
    rw [mem_closedBall] at hz
    linarith)
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨lam, Λ, β, hlam, hA, htr, hb⟩ :=
    exists_nondivergence_bounds_on_compact hdim x hKc hKsub
  have hdist_y'_z₂ : dist z₂ y' = r := by
    rw [dist_eq_norm]
    have : z₂ - y' = r • e := by dsimp only [y']; abel
    rw [this, norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one]
  have hK_ann : ∀ z ∈ K, r / 2 ≤ ‖z - y'‖ ∧ ‖z - y'‖ ≤ 3 * r / 2 := fun z hz ↦ by
    rw [mem_closedBall] at hz
    constructor
    · have htri := dist_triangle z₂ z y'
      rw [dist_comm z₂ z, dist_eq_norm z y'] at htri
      linarith
    · have htri := dist_triangle z z₂ y'
      rw [dist_eq_norm z y'] at htri
      linarith
  set α_g : ℝ := max 1 ((1 + 2 * |Λ| + 3 * r * |β|) / (4 * lam * (r / 2) ^ 2))
  have hα_ge1 : 1 ≤ α_g := le_max_left _ _
  have hα_pos : 0 < α_g := zero_lt_one.trans_le hα_ge1
  have hα_big : 1 + 2 * |Λ| + 3 * r * |β| ≤ 4 * lam * (r / 2) ^ 2 * α_g := by
    have hd_pos : 0 < 4 * lam * (r / 2) ^ 2 := by positivity
    have hle : (1 + 2 * |Λ| + 3 * r * |β|) / (4 * lam * (r / 2) ^ 2) ≤ α_g := le_max_right _ _
    rwa [div_le_iff₀' hd_pos] at hle
  set wg : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    Real.exp (-α_g * ‖z - y'‖ ^ 2) - Real.exp (-α_g * r ^ 2)
  have hwg_sm : ContDiff ℝ ∞ wg :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  set c₀ : ℝ := Real.exp (-α_g * (3 * r / 2) ^ 2)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hwg_lap : ∀ z ∈ K, c₀ ≤ laplaceBeltrami I (wg ∘ φ) (φ_inv z) := fun z hz ↦ by
    have hz_s : z ∈ s := hKsub hz
    have hy_src : φ_inv z ∈ (chartAt H x).source := coordFromEuc_mem_chart_source hdim hz_s
    have hwgM_sm : ContMDiffAt I 𝓘(ℝ) 2 (wg ∘ φ) (φ_inv z) :=
      contMDiffAt_comp_coordToEuc hdim hy_src (hwg_sm.contDiffAt.of_le (by simp))
    rw [laplaceBeltrami_eq_nondivergence hdim x hy_src hwgM_sm,
      coordToEuc_coordFromEuc hdim hz_s]
    have hcomp_ev : (wg ∘ φ) ∘ φ_inv =ᶠ[𝓝 z] wg := by
      filter_upwards [(isOpen_coordTarget hdim x).mem_nhds hz_s] with w hw
      simp only [Function.comp_apply, φ, φ_inv, coordToEuc_coordFromEuc hdim hw]
    have hfd_eq : fderiv ℝ ((wg ∘ φ) ∘ φ_inv) z =
        fderiv ℝ (fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) z := by
      rw [hcomp_ev.fderiv_eq]
      exact fderiv_sub_const _
    have hfd2_eq : fderiv ℝ (fderiv ℝ ((wg ∘ φ) ∘ φ_inv)) z =
        fderiv ℝ (fderiv ℝ fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) z := by
      have hfd_ev : fderiv ℝ ((wg ∘ φ) ∘ φ_inv) =ᶠ[𝓝 z]
          fderiv ℝ (fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) := by
        filter_upwards [hcomp_ev.eventuallyEq_nhds] with w hw
        rw [hw.fderiv_eq]
        exact fderiv_sub_const _
      exact hfd_ev.fderiv_eq
    rw [hfd_eq, hfd2_eq, sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq]
    obtain ⟨hlo, hhi⟩ := hK_ann z hz
    have hQ : lam * (r / 2) ^ 2 ≤ (chartMetricInv I hdim x z).toQuadraticForm' (z - y') :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) hlam.le).trans
        (hA z hz (z - y'))
    have hinner : ⟪z - y', chartDrift I hdim x z⟫ ≤ (3 * r / 2) * |β| :=
      (real_inner_le_norm _ _).trans (mul_le_mul hhi ((hb z hz).trans (le_abs_self β))
        (norm_nonneg _) (by positivity))
    have hexp_ge : c₀ ≤ Real.exp (-α_g * ‖z - y'‖ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ‖z - y'‖ ^ 2 ≤ (3 * r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhi 2
      nlinarith
    have hcoef_ge : 1 ≤ 4 * α_g ^ 2 * (chartMetricInv I hdim x z).toQuadraticForm' (z - y') -
        2 * α_g * (chartMetricInv I hdim x z).trace -
        2 * α_g * ⟪z - y', chartDrift I hdim x z⟫ := by
      have htr_le : (chartMetricInv I hdim x z).trace ≤ |Λ| :=
        (htr z hz).trans (le_abs_self Λ)
      nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 4 * α_g ^ 2),
        mul_le_mul_of_nonneg_left hα_big hα_pos.le,
        mul_le_mul_of_nonneg_left htr_le (by positivity : (0 : ℝ) ≤ 2 * α_g),
        mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * α_g)]
    calc c₀ = 1 * c₀ := (one_mul c₀).symm
      _ ≤ _ := mul_le_mul hcoef_ge hexp_ge hc₀_pos.le (by linarith)
  set F₁ := sphere z₂ (r / 2) ∩ closedBall y' r
  have hF₁_comp : IsCompact F₁ := (isCompact_sphere z₂ (r / 2)).inter_right isClosed_closedBall
  have hF₁_cont : ContinuousOn (fun z ↦ u (φ_inv z)) F₁ :=
    hu.1.comp_continuousOn ((contMDiffOn_coordFromEuc hdim x).continuousOn.mono
      (fun _ hz ↦ hKsub (sphere_subset_closedBall hz.1)))
  have hF₁_pos : ∀ z ∈ F₁, 0 < u (φ_inv z) := fun z hz ↦ by
    have hne : z ≠ z₂ := by
      intro h0
      have h1 := hz.1
      rw [h0, mem_sphere, dist_self] at h1
      linarith
    exact hpos z (hball_in z hz.2 hne)
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ z ∈ F₁, m ≤ u (φ_inv z) := by
    by_cases hF₁_ne : F₁.Nonempty
    · obtain ⟨z_m, hz_m, hmin_m⟩ := hF₁_comp.exists_isMinOn hF₁_ne hF₁_cont
      exact ⟨u (φ_inv z_m), hF₁_pos z_m hz_m, fun _ hz ↦ hmin_m hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hF₁_ne
      exact ⟨1, zero_lt_one, fun _ hz ↦ by simp [hF₁_ne] at hz⟩
  set η : ℝ := m / 2
  have hη_pos : 0 < η := half_pos hm_pos
  have hwg_le1 : ∀ z, wg z ≤ 1 := fun z ↦ by
    have h1 : Real.exp (-α_g * ‖z - y'‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z - y'‖])
    linarith [Real.exp_pos (-α_g * r ^ 2)]
  set f_test : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ u (φ_inv z) - η * wg z
  have hf_cont : ContinuousOn f_test K :=
    (hu.1.comp_continuousOn ((contMDiffOn_coordFromEuc hdim x).continuousOn.mono hKsub)).sub
      (continuousOn_const.mul hwg_sm.continuous.continuousOn)
  have hf_z₂ : f_test z₂ = 0 := by
    have hwg_z₂ : wg z₂ = 0 := by
      dsimp only [wg]
      rw [← dist_eq_norm, hdist_y'_z₂, sub_self]
    simp [f_test, φ_inv, z₂, hval, hwg_z₂]
  obtain ⟨z_star, hz_star_K, hz_star_min⟩ :=
    hKc.exists_isMinOn ⟨z₂, mem_closedBall_self (by positivity)⟩ hf_cont
  have hf_star_le : f_test z_star ≤ 0 := by
    rw [← hf_z₂]
    exact hz_star_min (mem_closedBall_self (by positivity))
  have hz_star_ball : z_star ∈ ball z₂ (r / 2) := by
    by_contra hnot_ball
    have hsph : z_star ∈ sphere z₂ (r / 2) := by
      rw [mem_sphere]
      rw [mem_closedBall] at hz_star_K
      rw [mem_ball] at hnot_ball
      linarith
    by_cases hcb : z_star ∈ closedBall y' r
    · have h1 := hm_le z_star ⟨hsph, hcb⟩
      have h2 := hwg_le1 z_star
      dsimp only [f_test, η] at hf_star_le
      nlinarith
    · rw [mem_closedBall, dist_eq_norm, not_le] at hcb
      have hsq : r ^ 2 < ‖z_star - y'‖ ^ 2 := by nlinarith [norm_nonneg (z_star - y')]
      have hwg_neg : wg z_star < 0 := by
        dsimp only [wg]
        have : Real.exp (-α_g * ‖z_star - y'‖ ^ 2) < Real.exp (-α_g * r ^ 2) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        linarith
      have hnn_star := hnn (φ_inv z_star)
      dsimp only [f_test] at hf_star_le
      nlinarith
  set y_star := φ_inv z_star
  have hy_star_src : y_star ∈ (chartAt H x).source :=
    coordFromEuc_mem_chart_source hdim (hKsub hz_star_K)
  obtain ⟨g, hg_sm, hg_val, hg_ge, hg_lap⟩ := hu.2 y_star (η * c₀ / 2) (by positivity)
  set h_tot : M → ℝ := g + (-η) • (wg ∘ φ)
  have hwgM_sm : ContMDiffAt I 𝓘(ℝ) 2 (wg ∘ φ) y_star :=
    contMDiffAt_comp_coordToEuc hdim hy_star_src (hwg_sm.contDiffAt.of_le (by simp))
  have hh_sm : ContMDiffAt I 𝓘(ℝ) 2 h_tot y_star :=
    hg_sm.add (show ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (-η) * (wg ∘ φ) y) y_star from
      contMDiffAt_const.mul hwgM_sm)
  have hh_min : IsLocalMin h_tot y_star := by
    have hφ_cont : ContinuousAt φ y_star :=
      (contMDiffOn_coordToEuc hdim x).continuousOn.continuousAt
        ((chartAt H x).open_source.mem_nhds hy_star_src)
    have hφ_star : φ y_star = z_star := coordToEuc_coordFromEuc hdim (hKsub hz_star_K)
    have hball_nhds : ∀ᶠ y in 𝓝 y_star, φ y ∈ ball z₂ (r / 2) :=
      hφ_cont.preimage_mem_nhds (by rw [hφ_star]; exact isOpen_ball.mem_nhds hz_star_ball)
    filter_upwards [(chartAt H x).open_source.mem_nhds hy_star_src, hball_nhds, hg_ge] with
      y hy_src hy_ball hy_ge
    have hmin_y := hz_star_min (ball_subset_closedBall hy_ball)
    change u (φ_inv z_star) - η * wg z_star ≤ u (φ_inv (φ y)) - η * wg (φ y) at hmin_y
    rw [show φ_inv (φ y) = y from coordFromEuc_coordToEuc hdim hy_src] at hmin_y
    dsimp only [h_tot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [hg_val, hφ_star]
    linarith
  have hlap_nn : 0 ≤ laplaceBeltrami I h_tot y_star :=
    laplaceBeltrami_nonneg_of_isLocalMin hdim hh_sm hh_min
  have hlap_lin : laplaceBeltrami I h_tot y_star =
      laplaceBeltrami I g y_star + (-η) * laplaceBeltrami I (wg ∘ φ) y_star :=
    laplaceBeltrami_add_smul_of_contMDiffAt hdim hg_sm hwgM_sm (-η)
  have hlap_wg := hwg_lap z_star hz_star_K
  rw [hlap_lin] at hlap_nn
  nlinarith

/-- **Calabi's strong minimum principle for barrier-superharmonic functions.**
On a connected boundaryless `C^∞` Riemannian manifold of dimension `n + 1`, a nonnegative
barrier-superharmonic function that vanishes at one point vanishes identically. -/
theorem eq_zero_of_isBarrierSuperharmonic_of_nonneg [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = n + 1) {u : M → ℝ} (hu : IsBarrierSuperharmonic I u)
    (hnn : ∀ x : M, 0 ≤ u x) {x₀ : M} (hx₀ : u x₀ = 0) :
    ∀ x : M, u x = 0 := by
  have heqOn := isPreconnected_univ.eqOn_const_of_eventually_eq (mem_univ x₀)
    (fun _ _ ↦ hu.1.continuousAt) fun x _ hx ↦ ?_
  · intro x
    have := heqOn (mem_univ x)
    simpa only [Function.const_apply, hx₀] using this
  rw [hx₀] at hx
  set φ := coordToEuc I hdim x
  set φ_inv := coordFromEuc I hdim x
  set z_x := φ x
  have hx_src : x ∈ (chartAt H x).source := mem_chart_source H x
  have hzx_mem : z_x ∈ coordTarget I hdim x := coordToEuc_mem_coordTarget hdim hx_src
  set u_neg : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ -(u (φ_inv z))
  have hu_x : u (φ_inv z_x) = 0 := by
    simp only [φ_inv, z_x, φ, coordFromEuc_coordToEuc hdim hx_src, hx]
  have hu_neg_zx : u_neg z_x = 0 := by simp [u_neg, hu_x]
  have hcont_near : ∀ᶠ z in 𝓝 z_x, ContinuousAt u_neg z := by
    filter_upwards [(isOpen_coordTarget hdim x).mem_nhds hzx_mem] with z hz
    have hinv_cont : ContinuousAt φ_inv z :=
      (contMDiffOn_coordFromEuc hdim x).continuousOn.continuousAt
        ((isOpen_coordTarget hdim x).mem_nhds hz)
    exact (hu.1.continuousAt.comp hinv_cont).neg
  have hmax_zx : IsLocalMax u_neg z_x := Filter.Eventually.of_forall fun z ↦ by
    change -(u (φ_inv z)) ≤ u_neg z_x
    rw [hu_neg_zx]
    linarith [hnn (φ_inv z)]
  have hzero_coord : ∀ᶠ z in 𝓝 z_x, u_neg z = u_neg z_x := by
    refine eventually_eq_of_isLocalMax_of_forall_not_lt_ball
      ((isOpen_coordTarget hdim x).mem_nhds hzx_mem) hcont_near hmax_zx
      fun y e R hR he hsub _ hval hlt ↦ ?_
    have hval0 : u (φ_inv (y + R • e)) = 0 := by
      rw [hu_neg_zx] at hval
      change -(u (φ_inv (y + R • e))) = 0 at hval
      linarith
    have hpos : ∀ z ∈ ball y R, 0 < u (φ_inv z) := fun z hz ↦ by
      have hz' := hlt z hz
      rw [hval, hu_neg_zx] at hz'
      change -(u (φ_inv z)) < 0 at hz'
      linarith
    exact not_touchingBall_of_isBarrierSuperharmonic hdim hu hnn x hR he hsub hval0 hpos
  have hφ_cont : ContinuousAt φ x :=
    (contMDiffOn_coordToEuc hdim x).continuousOn.continuousAt
      ((chartAt H x).open_source.mem_nhds hx_src)
  filter_upwards [(chartAt H x).open_source.mem_nhds hx_src, hφ_cont.preimage_mem_nhds hzero_coord]
    with y hy_src hy_eq
  rw [hu_neg_zx] at hy_eq
  change -(u (φ_inv (φ y))) = 0 at hy_eq
  rw [show φ_inv (φ y) = y from coordFromEuc_coordToEuc hdim hy_src] at hy_eq
  linarith

/-- **Opposite Busemann functions sum to zero.**
On a complete connected boundaryless `C^∞` Riemannian manifold of dimension `n + 1` with
`Ric ≥ 0`, the Busemann functions `b₊` and `b₋` of a geodesic line `γ` and its reversal satisfy
`b₊(x) + b₋(x) = 0` everywhere. -/
theorem busemannFun_add_reverse_eq_zero {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
    [ConnectedSpace M'] [IsManifold I ∞ M'] [RiemannianBundle (fun x : M' ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M' ↦ TangentSpace I x)]
    [IsRiemannianManifold I M'] [CompleteSpace M']
    (hdim : Module.finrank ℝ E = n + 1)
    (hRic : ∀ (x : M') (v : TangentSpace I x),
      0 ≤ (CovariantDerivative.leviCivitaConnection I M').ricciTensor x v v)
    {γ : ℝ → M'} (hγ : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) :
    ∀ x : M', busemannFun γ x + busemannFun (fun t ↦ γ (-t)) x = 0 := by
  have hγ_pos : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t| :=
    fun s t _ _ ↦ hγ s t
  have hγ_neg : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ (-s)) (γ (-t)) = |s - t| :=
    fun s t _ _ ↦ by
      rw [hγ (-s) (-t), show -s - -t = -(s - t) by ring, abs_neg]
  have hsup_pos : IsBarrierSuperharmonic I (busemannFun γ) :=
    isBarrierSuperharmonic_busemannFun hRic hγ_pos
  have hsup_neg : IsBarrierSuperharmonic I (busemannFun (fun t ↦ γ (-t))) :=
    isBarrierSuperharmonic_busemannFun hRic hγ_neg
  exact eq_zero_of_isBarrierSuperharmonic_of_nonneg (I := I) hdim (hsup_pos.add hdim hsup_neg)
    (busemannFun_add_reverse_nonneg hγ) (busemannFun_add_reverse_apply hγ 0)

end BarrierSuperharmonic

end TauCeti

end
