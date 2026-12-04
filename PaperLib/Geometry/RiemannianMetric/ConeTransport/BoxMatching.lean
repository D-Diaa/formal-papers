module

public import PaperLib.Geometry.RiemannianMetric.ConeTransport.ChartBox

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic

/-!
# Chart Jacobian, Basis-Aligned Linearization, and Multi-Box Matching

Layer 3 differential-topology and Riemannian-volume box-matching infrastructure:

1. **Chart Jacobian (`jacobian_ofDiffeomorph_mul_chartVolumeDensity_eq`,
   `jacobian_ofDiffeomorph_eq_of_affine`)**: expresses the Jacobian of
   `Φ : M ≃ₘ^∞⟮I, I⟯ M` at interior points in terms of coordinate Fréchet
   determinants and `TauCeti.chartVolumeDensity`.
2. **Basis-aligned chart linearization (`flipZeroCLE`, `chartAlignCLE`,
   `exists_linearize_local_at_chart`, `exists_isOrientationPreserving_chartAffine_near_fin`)**:
   simultaneously linearizes an orientation-preserving diffeomorphism around finitely many interior
   points into exact affine chart maps `c_T + (B₂ ∘ B₁)(p - c_S)`.
3. **Multi-box matching (`exists_diffeomorph_match_boxes`)**: constructs a global
   orientation-preserving `Φ : M ≃ₘ^∞⟮I, I⟯ M` mapping shrunk source boxes affinely onto
   target boxes.

## Main declarations

- `Manifold.jacobian_ofDiffeomorph_mul_chartVolumeDensity_eq`,
  `Manifold.jacobian_ofDiffeomorph_eq_of_affine`
- `Diffeomorph.flipZeroCLE`, `Diffeomorph.chartAlignCLE`
- `Diffeomorph.exists_linearize_local_at_chart`,
  `Diffeomorph.exists_isOrientationPreserving_chartAffine_near_fin`
- `Diffeomorph.exists_diffeomorph_match_boxes`
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

/-! ### 1. Smooth Chart Jacobian Formula -/

namespace Manifold

section ChartJacobian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma normDet_mfderiv_mul_chartVolumeDensity_eq {α β x y : M}
    (hx : x ∈ (chartAt H α).source) (hy : y ∈ (chartAt H β).source)
    (D : TangentSpace I x →L[ℝ] TangentSpace I y) :
    D.toLinearMap.normDet * TauCeti.chartVolumeDensity (I := I) α x =
      |(tangentCoordChange I y β y ∘L D ∘L tangentCoordChange I α x x : E →L[ℝ] E).det| *
        TauCeti.chartVolumeDensity (I := I) β y := by
  have hα : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    (TangentBundle.trivializationAt_baseSet (I := I) α).symm ▸ hx
  have hβ : y ∈ (trivializationAt E (TangentSpace I) β).baseSet :=
    (TangentBundle.trivializationAt_baseSet (I := I) β).symm ▸ hy
  let b := Module.finBasis ℝ E
  let bα := (trivializationAt E (TangentSpace I) α).basisAt b hα
  let bβ := (trivializationAt E (TangentSpace I) β).basisAt b hβ
  let e₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr rfl)
  let L : E →L[ℝ] E := tangentCoordChange I y β y ∘L D ∘L tangentCoordChange I α x x
  have hmat : LinearMap.toMatrix bα bβ D.toLinearMap = LinearMap.toMatrix b b L.toLinearMap := by
    ext k i
    simp only [LinearMap.toMatrix_apply, bα, bβ, Trivialization.basisAt, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Trivialization.linearEquivAt_symm_apply, Trivialization.linearEquivAt_apply]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hβ,
      ← Trivialization.symmL_apply (R := ℝ) _ hα,
      TangentBundle.symmL_trivializationAt_eq_core hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy]; rfl
  have hsq₁ : D.toLinearMap.normDet ^ 2 * (Riemannian.Tensor.chartGramMatrix (I := I) α x).det =
      (LinearMap.BilinForm.toMatrix bα (LinearMap.BilinForm.comp (innerₗ (TangentSpace I y))
        D.toLinearMap D.toLinearMap)).det := by
    have hn : D.toLinearMap.normDet ^ 2 = (LinearMap.BilinForm.toMatrix e₀.toBasis
        (LinearMap.BilinForm.comp (innerₗ (TangentSpace I y))
          D.toLinearMap D.toLinearMap)).det := by
      have h := D.toLinearMap.normDet_sq_eq_det_gram e₀
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h
      refine h.trans (congrArg Matrix.det ?_)
      ext i j; simp [Matrix.gram_apply, LinearMap.BilinForm.toMatrix_apply]
    have hgα : (Riemannian.Tensor.chartGramMatrix (I := I) α x).det =
        (e₀.toBasis.toMatrix bα).det ^ 2 := by
      have hid :
          (LinearMap.BilinForm.toMatrix e₀.toBasis (innerₗ (TangentSpace I x))).det = 1 := by
        rw [show LinearMap.BilinForm.toMatrix e₀.toBasis (innerₗ (TangentSpace I x)) = 1 from by
          ext i j; simp [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply,
            orthonormal_iff_ite.1 e₀.orthonormal], Matrix.det_one]
      rw [Riemannian.Tensor.chartGramMatrix_eq_toMatrix α hα,
        ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e₀.toBasis bα,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hid]; ring
    rw [hn, hgα, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e₀.toBasis bα,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsq₂ : (LinearMap.BilinForm.toMatrix bα (LinearMap.BilinForm.comp
      (innerₗ (TangentSpace I y)) D.toLinearMap D.toLinearMap)).det =
      L.det ^ 2 * (Riemannian.Tensor.chartGramMatrix (I := I) β y).det := by
    rw [Riemannian.Tensor.chartGramMatrix_eq_toMatrix β hβ,
      LinearMap.BilinForm.toMatrix_comp bβ bα, hmat, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix, ContinuousLinearMap.det]; ring
  exact (sq_eq_sq₀
    (mul_nonneg (LinearMap.normDet_nonneg _) (TauCeti.chartVolumeDensity_nonneg _ _))
    (mul_nonneg (abs_nonneg _) (TauCeti.chartVolumeDensity_nonneg _ _))).1 <| by
    rw [mul_pow, mul_pow, TauCeti.chartVolumeDensity_sq, TauCeti.chartVolumeDensity_sq,
      sq_abs, hsq₁, hsq₂]

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For an orientation-preserving `C^∞` diffeomorphism `Φ` and interior points
`x ∈ (chartAt H α).source` with `Φ x ∈ (chartAt H β).source`,
`jacobian * chartVolumeDensity α x` equals the absolute coordinate Fréchet determinant times
`chartVolumeDensity β (Φ x)`. -/
theorem jacobian_ofDiffeomorph_mul_chartVolumeDensity_eq {ι : Type*} [Fintype ι]
    {o : TauCeti.Manifold.Orientation I M ι} (Φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hΦ : ∀ z : M, o.IsOrientationPreservingAt o Φ z) {α β x : M}
    (hx : x ∈ (chartAt H α).source) (hΦx : Φ x ∈ (chartAt H β).source)
    (hx_int : x ∈ I.interior M) (hΦx_int : Φ x ∈ I.interior M) :
    (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦ).jacobian x *
        TauCeti.chartVolumeDensity (I := I) α x =
      |(fderiv ℝ (extChartAt I β ∘ Φ ∘ (extChartAt I α).symm) (extChartAt I α x)).det| *
        TauCeti.chartVolumeDensity (I := I) β (Φ x) := by
  have hx' : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  have hΦx' : Φ x ∈ (extChartAt I β).source := by rwa [extChartAt_source]
  have hx_nb : x ∉ I.boundary M := by rwa [← I.compl_boundary] at hx_int
  have hΦx_nb : Φ x ∉ I.boundary M := by rwa [← I.compl_boundary] at hΦx_int
  have htarget : (extChartAt I α).target ∈ 𝓝 (extChartAt I α x) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint one_ne_zero α hx' hx_int
  have hrange : range I ∈ 𝓝 (extChartAt I α x) :=
    Filter.mem_of_superset htarget (extChartAt_target_subset_range α)
  have hmd : MDifferentiableAt I I Φ x := Φ.contMDiffAt.mdifferentiableAt (by simp)
  have hnd : (mfderiv I I (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦ) x).toLinearMap.normDet =
      (mfderiv I I Φ x).toLinearMap.normDet := by
    rw [show (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦ : M → M) = Φ from
      funext (OrientedBiLipDiffeo.ofDiffeomorph_apply Φ hΦ)]
  rw [(OrientedBiLipDiffeo.ofDiffeomorph Φ hΦ).jacobian_of_notMem_boundary hx_nb hΦx_nb, hnd,
    normDet_mfderiv_mul_chartVolumeDensity_eq hx hΦx (mfderiv I I Φ x),
    ← hmd.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm hx' hΦx',
    fderivWithin_of_mem_nhds hrange]

/-- If `Φ` reads in charts `(α, β)` as an affine map `p ↦ q₀ + L (p - p₀)` on an open ball,
then at every interior point `x = (extChartAt I α).symm p` in that ball whose image is interior,
the Riemannian Jacobian equals
`|det L| * chartVolumeDensity β (Φ x) / chartVolumeDensity α x`. -/
theorem jacobian_ofDiffeomorph_eq_of_affine {ι : Type*} [Fintype ι]
    {o : TauCeti.Manifold.Orientation I M ι} (Φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hΦ : ∀ z : M, o.IsOrientationPreservingAt o Φ z) {α β : M} {p₀ q₀ p : E} {r : ℝ}
    (L : E →L[ℝ] E) (hp : p ∈ ball p₀ r)
    (hball : ball p₀ r ⊆ interior (extChartAt I α).target)
    (haff : ∀ q ∈ ball p₀ r,
      extChartAt I β (Φ ((extChartAt I α).symm q)) = q₀ + L (q - p₀))
    (hx_int : (extChartAt I α).symm p ∈ I.interior M)
    (hΦx_int : Φ ((extChartAt I α).symm p) ∈ I.interior M)
    (hΦx_src : Φ ((extChartAt I α).symm p) ∈ (chartAt H β).source) :
    (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦ).jacobian ((extChartAt I α).symm p) =
      |L.det| * TauCeti.chartVolumeDensity (I := I) β (Φ ((extChartAt I α).symm p)) /
        TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm p) := by
  let x := (extChartAt I α).symm p
  have hpt : p ∈ (extChartAt I α).target := interior_subset (hball hp)
  have hx_src : x ∈ (chartAt H α).source := by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I α).map_target hpt
  have hpx : extChartAt I α x = p := (extChartAt I α).right_inv hpt
  have hρ_pos : TauCeti.chartVolumeDensity (I := I) α x ≠ 0 :=
    (TauCeti.chartVolumeDensity_pos (I := I) α
      (by rwa [TangentBundle.trivializationAt_baseSet])).ne'
  have hev : (extChartAt I β ∘ Φ ∘ (extChartAt I α).symm) =ᶠ[𝓝 p]
      fun q ↦ q₀ + L (q - p₀) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) haff
  have hd : HasFDerivAt (fun q : E ↦ q₀ + L (q - p₀)) L p := by
    simpa using (L.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p₀)).const_add q₀
  have hfderiv : fderiv ℝ (extChartAt I β ∘ Φ ∘ (extChartAt I α).symm)
      (extChartAt I α x) = L := by rw [hpx, hev.fderiv_eq, hd.fderiv]
  have hmul :=
    jacobian_ofDiffeomorph_mul_chartVolumeDensity_eq Φ hΦ hx_src hΦx_src hx_int hΦx_int
  rw [hfderiv] at hmul; exact (eq_div_iff hρ_pos).2 hmul

end ChartJacobian

end Manifold

/-! ### 2. Basis-Aligned Chart Linearization -/

namespace Diffeomorph

section BasisAlignedLinearization

/-- Involution on `E` negating coordinate `0` of `Module.finBasis ℝ E` (and equal to `1` when
`Module.finrank ℝ E = 0`). It preserves every `closedCoordBox (Module.finBasis ℝ E) 0 w` and
has determinant `-1` whenever `0 < Module.finrank ℝ E`. -/
def flipZeroCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] E :=
  if hd : 0 < Module.finrank ℝ E then
    let b := Module.finBasis ℝ E; let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hd⟩
    let f : E → E := fun v ↦ v - (2 * b.equivFun v i₀) • b i₀
    let invol : ∀ v : E, f (f v) = v := fun v ↦ by
      have hv : b.equivFun (f v) i₀ = -b.equivFun v i₀ := by
        simp only [f, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Module.Basis.equivFun_self, ↓reduceIte, mul_one]; ring
      dsimp only [f]; rw [hv]; module
    ({ toFun := f, invFun := f, left_inv := invol, right_inv := invol
       map_add' := fun u v ↦ by simp only [f, map_add, Pi.add_apply]; module
       map_smul' := fun c v ↦ by
         simp only [f, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module } :
      E ≃ₗ[ℝ] E).toContinuousLinearEquiv
  else 1

lemma flipZeroCLE_apply_equivFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 0 < Module.finrank ℝ E) (v : E)
    (j : Fin (Module.finrank ℝ E)) :
    (Module.finBasis ℝ E).equivFun (flipZeroCLE E v) j =
      if j = ⟨0, hd⟩ then -(Module.finBasis ℝ E).equivFun v j
      else (Module.finBasis ℝ E).equivFun v j := by
  dsimp only [flipZeroCLE]; rw [dite_eq_left hd]
  let b := Module.finBasis ℝ E
  change b.equivFun (v - (2 * b.equivFun v ⟨0, hd⟩) • b ⟨0, hd⟩) j = _
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self]
  by_cases hj : j = ⟨0, hd⟩
  · subst hj; simp only [b, ↓reduceIte, mul_one]; ring
  · simp [b, Ne.symm hj, hj]

@[simp]
lemma flipZeroCLE_trans_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : flipZeroCLE E * flipZeroCLE E = 1 := by
  ext v
  by_cases hd : 0 < Module.finrank ℝ E
  · apply (Module.finBasis ℝ E).equivFun.injective; ext j
    change (Module.finBasis ℝ E).equivFun (flipZeroCLE E (flipZeroCLE E v)) j =
      (Module.finBasis ℝ E).equivFun v j
    rw [flipZeroCLE_apply_equivFun hd, flipZeroCLE_apply_equivFun hd]; split_ifs <;> ring
  · have : Subsingleton E := by rw [← Module.finrank_eq_zero_iff_of_free ℝ]; omega
    exact Subsingleton.elim _ _

@[simp]
lemma flipZeroCLE_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (flipZeroCLE E).symm = flipZeroCLE E := by
  ext v; exact (flipZeroCLE E).symm_apply_eq.2
    (congrArg (fun e : E ≃L[ℝ] E ↦ e v) flipZeroCLE_trans_self).symm

lemma flipZeroCLE_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 0 < Module.finrank ℝ E) :
    (flipZeroCLE E).toLinearMap.det = -1 := by
  let b := Module.finBasis ℝ E; let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hd⟩
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (flipZeroCLE E).toLinearMap = Matrix.diagonal
      (fun i : Fin (Module.finrank ℝ E) ↦ if i = i₀ then (-1 : ℝ) else 1) := by
    ext r s; simp only [LinearMap.toMatrix_apply]
    change b.equivFun (flipZeroCLE E (b s)) r = _
    rw [flipZeroCLE_apply_equivFun hd, Module.Basis.equivFun_self, Matrix.diagonal_apply]
    by_cases hr : r = i₀ <;> by_cases hs : s = i₀ <;> by_cases hrs : r = s <;>
      simp_all [i₀, eq_comm]
  rw [hmat, Matrix.det_diagonal, Finset.prod_eq_single i₀
    (fun _ _ hj ↦ by simp [hj]) (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]; simp

lemma abs_det_flipZeroCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : |(flipZeroCLE E).toLinearMap.det| = 1 := by
  by_cases hd : 0 < Module.finrank ℝ E
  · rw [flipZeroCLE_det hd, abs_neg, abs_one]
  · have : Subsingleton E := by rw [← Module.finrank_eq_zero_iff_of_free ℝ]; omega
    rw [show flipZeroCLE E = 1 from by ext v; exact Subsingleton.elim _ _]
    change |LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)| = 1; rw [LinearMap.det_id, abs_one]

lemma mem_closedCoordBox_flipZeroCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (w : Fin (Module.finrank ℝ E) → ℝ) (v : E) :
    flipZeroCLE E v ∈ closedCoordBox (Module.finBasis ℝ E) 0 w ↔
      v ∈ closedCoordBox (Module.finBasis ℝ E) 0 w := by
  by_cases hd : 0 < Module.finrank ℝ E
  · simp only [mem_closedCoordBox_iff, sub_zero, flipZeroCLE_apply_equivFun hd]
    constructor <;> intro hv j <;> have h := hv j <;> split_ifs at h ⊢ <;> simpa using h
  · have : Subsingleton E := by rw [← Module.finrank_eq_zero_iff_of_free ℝ]; omega
    rw [Subsingleton.elim (flipZeroCLE E v) v]

lemma flipZeroCLE_comm_diagScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : Fin (Module.finrank ℝ E) → ℝ) (v : E) :
    flipZeroCLE E ((Module.finBasis ℝ E).equivFunL.symm
      (fun j ↦ f j * (Module.finBasis ℝ E).equivFun v j)) =
      (Module.finBasis ℝ E).equivFunL.symm
        (fun j ↦ f j * (Module.finBasis ℝ E).equivFun (flipZeroCLE E v) j) := by
  let b := Module.finBasis ℝ E
  by_cases hd : 0 < Module.finrank ℝ E
  · apply b.equivFun.injective; ext j
    have h1 : b.equivFun (b.equivFunL.symm (fun k ↦ f k * b.equivFun v k)) j =
        f j * b.equivFun v j := congrArg (· j) (b.equivFunL.apply_symm_apply _)
    have h2 : b.equivFun (b.equivFunL.symm (fun k ↦ f k * b.equivFun (flipZeroCLE E v) k)) j =
        f j * b.equivFun (flipZeroCLE E v) j := congrArg (· j) (b.equivFunL.apply_symm_apply _)
    change b.equivFun (flipZeroCLE E _) j = b.equivFun (b.equivFunL.symm _) j
    dsimp only [b]
    rw [flipZeroCLE_apply_equivFun hd, h1, h2, flipZeroCLE_apply_equivFun hd]
    split_ifs <;> ring
  · have : Subsingleton E := by rw [← Module.finrank_eq_zero_iff_of_free ℝ]; omega
    exact Subsingleton.elim _ _

section Align

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι]

/-- Canonical model-space orientation induced by an orientation index `ι` of `M`. -/
def modelOrientationOf (o : TauCeti.Manifold.Orientation I M ι) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, E) E ι := by
  classical
  exact TauCeti.Manifold.Orientation.model
    ((Module.finBasis ℝ E).reindex (Fintype.equivFinOfCardEq o.card_eq).symm).orientation
    (by simp [o.card_eq])

/-- Chart-alignment involution `B : E ≃L[ℝ] E` at `(α, x)`: equals `1` when
`extChartAt I α` is orientation-preserving at `x` relative to `(o, modelOrientationOf o)`, and
`flipZeroCLE E` otherwise. -/
def chartAlignCLE (o : TauCeti.Manifold.Orientation I M ι) (α x : M) : E ≃L[ℝ] E := by
  classical exact if o.IsOrientationPreservingAt (modelOrientationOf o) (extChartAt I α) x
    then 1 else flipZeroCLE E

@[simp]
lemma chartAlignCLE_trans_self (o : TauCeti.Manifold.Orientation I M ι) (α x : M) :
    chartAlignCLE o α x * chartAlignCLE o α x = 1 := by
  classical dsimp only [chartAlignCLE]; split_ifs <;> simp

@[simp]
lemma chartAlignCLE_symm (o : TauCeti.Manifold.Orientation I M ι) (α x : M) :
    (chartAlignCLE o α x).symm = chartAlignCLE o α x := by
  classical dsimp only [chartAlignCLE]; split_ifs <;> first | rfl | exact flipZeroCLE_symm

lemma chartAlignCLE_comm (o : TauCeti.Manifold.Orientation I M ι) (α₁ x₁ α₂ x₂ : M) :
    chartAlignCLE o α₁ x₁ * chartAlignCLE o α₂ x₂ =
      chartAlignCLE o α₂ x₂ * chartAlignCLE o α₁ x₁ := by
  classical dsimp only [chartAlignCLE]; split_ifs <;> simp

lemma chartAlignCLE_comm_diagScale (o : TauCeti.Manifold.Orientation I M ι) (α x : M)
    (f : Fin (Module.finrank ℝ E) → ℝ) (v : E) :
    chartAlignCLE o α x ((Module.finBasis ℝ E).equivFunL.symm
      (fun j ↦ f j * (Module.finBasis ℝ E).equivFun v j)) =
      (Module.finBasis ℝ E).equivFunL.symm
        (fun j ↦ f j * (Module.finBasis ℝ E).equivFun (chartAlignCLE o α x v) j) := by
  classical dsimp only [chartAlignCLE]; split_ifs
  · rfl
  · exact flipZeroCLE_comm_diagScale f v

lemma abs_det_chartAlignCLE (o : TauCeti.Manifold.Orientation I M ι) (α x : M) :
    |(chartAlignCLE o α x).toLinearMap.det| = 1 := by
  classical dsimp only [chartAlignCLE]; split_ifs
  · change |LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)| = 1; rw [LinearMap.det_id, abs_one]
  · exact abs_det_flipZeroCLE

lemma mem_closedCoordBox_chartAlignCLE (o : TauCeti.Manifold.Orientation I M ι) (α x : M)
    (w : Fin (Module.finrank ℝ E) → ℝ) (v : E) :
    chartAlignCLE o α x v ∈ closedCoordBox (Module.finBasis ℝ E) 0 w ↔
      v ∈ closedCoordBox (Module.finBasis ℝ E) 0 w := by
  classical dsimp only [chartAlignCLE]; split_ifs
  · rfl
  · exact mem_closedCoordBox_flipZeroCLE w v

lemma isOrientationPreservingAt_chartAlignCLE_comp (hd : 0 < Module.finrank ℝ E)
    (o : TauCeti.Manifold.Orientation I M ι) {α x : M}
    (hx : x ∈ (chartAt H α).source) (hxI : x ∈ I.interior M) :
    o.IsOrientationPreservingAt (modelOrientationOf o)
      (chartAlignCLE o α x ∘ extChartAt I α) x := by
  have hx' : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  have htarget : (extChartAt I α).target ∈ 𝓝 (extChartAt I α x) :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint one_ne_zero α hx' hxI
  have hd_ext := mdifferentiableAt_extChartAt (I := I) hx
  have hd_inv : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α x) :=
    ((contMDiffOn_extChartAt_symm α).contMDiffAt htarget).mdifferentiableAt one_ne_zero
  have hcomp_id : (extChartAt I α).symm ∘ extChartAt I α =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem ((isOpen_extChartAt_source α).mem_nhds hx')
      fun _ hz ↦ (extChartAt I α).left_inv hz
  have hD_inv : (mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α x)).comp
      (mfderiv I 𝓘(ℝ, E) (extChartAt I α) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) :=
    ((hd_inv.hasMFDerivAt.comp x hd_ext.hasMFDerivAt).congr_of_eventuallyEq
      hcomp_id.symm).mfderiv.symm.trans mfderiv_id
  have hcomp_id2 :
      extChartAt I α ∘ (extChartAt I α).symm =ᶠ[𝓝 (extChartAt I α x)] id :=
    Filter.eventually_of_mem htarget fun _ hp ↦ (extChartAt I α).right_inv hp
  have hD_inv2 : (mfderiv I 𝓘(ℝ, E) (extChartAt I α) x).comp
      (mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α x)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (extChartAt I α x)) := by
    have h1 : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I α)
        ((extChartAt I α).symm (extChartAt I α x))
        (mfderiv I 𝓘(ℝ, E) (extChartAt I α) x) := by
      rw [(extChartAt I α).left_inv hx']; exact hd_ext.hasMFDerivAt
    exact ((h1.comp (extChartAt I α x) hd_inv.hasMFDerivAt).congr_of_eventuallyEq
      hcomp_id2.symm).mfderiv.symm.trans mfderiv_id
  let D : TangentSpace I x ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (extChartAt I α x) :=
    { toFun := mfderiv I 𝓘(ℝ, E) (extChartAt I α) x
      invFun := mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α x)
      left_inv := fun v ↦
        congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I x ↦ f v) hD_inv
      right_inv := fun v ↦ congrArg (fun f : E →L[ℝ] E ↦ f v) hD_inv2
      map_add' := (mfderiv I 𝓘(ℝ, E) (extChartAt I α) x).map_add
      map_smul' := (mfderiv I 𝓘(ℝ, E) (extChartAt I α) x).map_smul
      continuous_toFun := (mfderiv I 𝓘(ℝ, E) (extChartAt I α) x).continuous
      continuous_invFun :=
        (mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α x)).continuous }
  rcases TauCeti.Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt
      o (modelOrientationOf o) (extChartAt I α) x D rfl with hp | hr
  · rw [show chartAlignCLE o α x = 1 by classical simp only [chartAlignCLE, hp, ↓reduceIte]]
    exact hp
  · have hnp : ¬ o.IsOrientationPreservingAt (modelOrientationOf o) (extChartAt I α) x :=
      fun hp ↦
        TauCeti.Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
          o (modelOrientationOf o) (extChartAt I α) x ⟨hp, hr⟩
    rw [show chartAlignCLE o α x = flipZeroCLE E by
      classical simp only [chartAlignCLE, hnp, ↓reduceIte]]
    exact (TauCeti.Manifold.Orientation.isOrientationReversingAt_of_det_neg (modelOrientationOf o)
      (flipZeroCLE E) (by rw [flipZeroCLE_det hd]; norm_num) (extChartAt I α x)).comp hr

/-- Locally linearizes a `C^n` (`1 ≤ n`) diffeomorphism `Φ` around an interior point `x₀` in
prescribed charts `(α, β)` by composing with an orientation-preserving `C^n` diffeomorphism `Ψ`
compactly supported in any given open neighborhood `W` of `Φ x₀`. -/
theorem exists_linearize_local_at_chart [T2Space M] {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n)
    (Φ : M ≃ₘ^n⟮I, I⟯ M) {α β x₀ : M}
    (hx₀ : x₀ ∈ (chartAt H α).source) (hx₀I : x₀ ∈ I.interior M)
    (hΦx₀ : Φ x₀ ∈ (chartAt H β).source) {W : Set M}
    (hW : IsOpen W) (hΦW : Φ x₀ ∈ W) :
    ∃ (Ψ : M ≃ₘ^n⟮I, I⟯ M) (K : Set M) (δ : ℝ) (A : E ≃L[ℝ] E),
      IsCompact K ∧ K ⊆ W ∩ I.interior M ∧ 0 < δ ∧
      closedBall (extChartAt I α x₀) δ ⊆ interior (extChartAt I α).target ∧
      (∀ z ∉ K, Ψ z = z) ∧
      (∀ p ∈ ball (extChartAt I α x₀) δ,
        Ψ (Φ ((extChartAt I α).symm p)) =
          (extChartAt I β).symm
            (extChartAt I β (Φ x₀) + A (p - extChartAt I α x₀)) ∧
        extChartAt I β (Ψ (Φ ((extChartAt I α).symm p))) =
          extChartAt I β (Φ x₀) + A (p - extChartAt I α x₀)) ∧
      ∀ {κ : Type*} [Fintype κ] (o' : TauCeti.Manifold.Orientation I M κ),
        Ψ.IsOrientationPreserving o' o' := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne'
  set e₁ := extChartAt I α; set e₂ := extChartAt I β
  have hx₀' : x₀ ∈ e₁.source := by rwa [extChartAt_source]
  have hΦx₀' : Φ x₀ ∈ e₂.source := by rwa [extChartAt_source]
  let p₀ := e₁ x₀; let q₀ := e₂ (Φ x₀)
  have hΦx₀I : Φ x₀ ∈ I.interior M :=
    ((Φ.isLocalDiffeomorph x₀).isInteriorPoint_iff hn0).1 hx₀I
  have hp₀_t : e₁.target ∈ 𝓝 p₀ :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := (1 : ℕ∞ω)) one_ne_zero α hx₀' hx₀I
  have hq₀_t : e₂.target ∈ 𝓝 q₀ :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := (1 : ℕ∞ω)) one_ne_zero β hΦx₀' hΦx₀I
  let F : E → E := e₂ ∘ Φ ∘ e₁.symm; let G : E → E := e₁ ∘ Φ.symm ∘ e₂.symm
  have hF_m : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n F p₀ :=
    (contMDiffAt_extChartAt' (I := I) (x := β) (x' := Φ x₀) hΦx₀).comp_of_eq
      (Φ.contMDiffAt.comp p₀ ((contMDiffOn_extChartAt_symm α).contMDiffAt hp₀_t))
      (by simp [p₀, e₁.left_inv hx₀'])
  let W₂ : Set E := interior e₂.target ∩ e₂.symm ⁻¹' (Φ.symm ⁻¹' e₁.source)
  have hW₂_open : IsOpen W₂ :=
    ((continuousOn_extChartAt_symm β).mono interior_subset).isOpen_inter_preimage
      isOpen_interior (Φ.symm.continuous.isOpen_preimage _ (isOpen_extChartAt_source α))
  have hq₀_W₂ : q₀ ∈ W₂ := ⟨mem_interior_iff_mem_nhds.mpr hq₀_t, by
    change Φ.symm (e₂.symm (e₂ (Φ x₀))) ∈ e₁.source
    rw [e₂.left_inv hΦx₀', Φ.symm_apply_apply]; exact hx₀'⟩
  have hG_m : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n G W₂ := fun q hq ↦
    ((contMDiffAt_extChartAt' (I := I) (x := α)
      (by rw [← extChartAt_source (I := I)]; exact hq.2)).comp q
      (Φ.symm.contMDiffAt.comp q ((contMDiffOn_extChartAt_symm β).contMDiffAt
        (mem_interior_iff_mem_nhds.mp hq.1)))).contMDiffWithinAt
  have hGF : G ∘ F =ᶠ[𝓝 p₀] id := by
    have hcont : ContinuousAt (Φ ∘ e₁.symm) p₀ :=
      Φ.continuous.continuousAt.comp ((continuousOn_extChartAt_symm α).continuousAt hp₀_t)
    filter_upwards [hp₀_t, hcont.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) β).mem_nhds (by
        change Φ (e₁.symm p₀) ∈ e₂.source; rw [e₁.left_inv hx₀']; exact hΦx₀'))]
      with p hp₁ hp₃
    change Φ (e₁.symm p) ∈ e₂.source at hp₃; dsimp only [Function.comp_apply, G, F, id_eq]
    rw [e₂.left_inv hp₃, Φ.symm_apply_apply, e₁.right_inv hp₁]
  have hFG : F ∘ G =ᶠ[𝓝 q₀] id := by
    have hcont : ContinuousAt (Φ.symm ∘ e₂.symm) q₀ :=
      Φ.symm.continuous.continuousAt.comp ((continuousOn_extChartAt_symm β).continuousAt hq₀_t)
    filter_upwards [hq₀_t, hcont.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) α).mem_nhds (by
        change Φ.symm (e₂.symm q₀) ∈ e₁.source
        rw [e₂.left_inv hΦx₀', Φ.symm_apply_apply]; exact hx₀'))] with q hq₁ hq₂
    change Φ.symm (e₂.symm q) ∈ e₁.source at hq₂
    dsimp only [Function.comp_apply, F, G, id_eq]
    rw [e₁.left_inv hq₂, Φ.apply_symm_apply, e₂.right_inv hq₁]
  let AF := fderiv ℝ F p₀; let AG := fderiv ℝ G q₀
  have hFp₀ : F p₀ = q₀ := by simp [F, p₀, q₀, e₁.left_inv hx₀']
  have hGq₀ : G q₀ = p₀ := by simp [G, p₀, q₀, e₂.left_inv hΦx₀']
  have hFd : DifferentiableAt ℝ F p₀ := hF_m.contDiffAt.differentiableAt hn0
  have hGd : DifferentiableAt ℝ G q₀ :=
    (hG_m.contMDiffAt (hW₂_open.mem_nhds hq₀_W₂)).contDiffAt.differentiableAt hn0
  have hAGF : AG.comp AF = ContinuousLinearMap.id ℝ E := by
    have h1 := ((by rw [hFp₀]; exact hGd.hasFDerivAt : HasFDerivAt G AG (F p₀)).comp p₀
      hFd.hasFDerivAt |>.congr_of_eventuallyEq hGF.symm).fderiv
    rw [fderiv_id] at h1; exact h1.symm
  have hAFG : AF.comp AG = ContinuousLinearMap.id ℝ E := by
    have h1 := ((by rw [hGq₀]; exact hFd.hasFDerivAt : HasFDerivAt F AF (G q₀)).comp q₀
      hGd.hasFDerivAt |>.congr_of_eventuallyEq hFG.symm).fderiv
    rw [fderiv_id] at h1; exact h1.symm
  let A : E ≃L[ℝ] E :=
    { toFun := AF, invFun := AG, left_inv := fun v ↦ congrArg (fun f : E →L[ℝ] E ↦ f v) hAGF
      right_inv := fun v ↦ congrArg (fun f : E →L[ℝ] E ↦ f v) hAFG, map_add' := AF.map_add
      map_smul' := AF.map_smul, continuous_toFun := AF.continuous
      continuous_invFun := AG.continuous }
  let u : E → E := fun q ↦ (q₀ + AF (G q - p₀)) - q
  have hu_diff : ∀ q ∈ W₂, ContDiffAt ℝ n u q := fun q hq ↦
    (contDiffAt_const.add (AF.contDiff.contDiffAt.comp q
      (((hG_m.contMDiffAt (hW₂_open.mem_nhds hq)).contDiffAt).sub contDiffAt_const))).sub
      contDiffAt_id
  have hu_deriv : fderiv ℝ u q₀ = 0 := by
    have h := ((AF.hasFDerivAt.comp q₀ (hGd.hasFDerivAt.sub_const p₀)).const_add q₀).sub
      (hasFDerivAt_id q₀)
    rw [show u = (fun x ↦ q₀ + (⇑AF ∘ fun x ↦ G x - p₀) x) - id from rfl, h.fderiv,
      hAFG, sub_self]
  let ρ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  obtain ⟨Lρ, hLρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport
    (ρ.contDiff (n := 1)) one_ne_zero
  let ε : ℝ := 1 / (4 * ((Lρ : ℝ) + 1)); have hε : 0 < ε := by positivity
  have hpreWI : e₂.symm ⁻¹' (W ∩ I.interior M) ∈ 𝓝 q₀ :=
    ((continuousOn_extChartAt_symm β).continuousAt hq₀_t).preimage_mem_nhds (by
      rw [e₂.left_inv hΦx₀']
      exact (hW.inter (I.isOpen_interior hn0)).mem_nhds ⟨hΦW, hΦx₀I⟩)
  have hderiv_nhd : ∀ᶠ q in 𝓝 q₀, ‖fderiv ℝ u q‖ ≤ ε := by
    have hc : Filter.Tendsto (fderiv ℝ u) (𝓝 q₀) (𝓝 0) :=
      hu_deriv ▸ (hu_diff q₀ hq₀_W₂).continuousAt_fderiv hn0
    filter_upwards [hc.eventually (Metric.closedBall_mem_nhds 0 hε)] with q hq
    simpa [dist_zero_right] using hq
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp <|
    Filter.inter_mem (hW₂_open.mem_nhds hq₀_W₂)
      (Filter.inter_mem (interior_mem_nhds.mpr hq₀_t) (Filter.inter_mem hpreWI hderiv_nhd))
  let r : ℝ := R₀ / 2; have hr : 0 < r := half_pos hR₀
  have hball_r : closedBall q₀ r ⊆ ball q₀ R₀ :=
    closedBall_subset_ball (by dsimp [r]; linarith)
  let v : E → E := fun z ↦ ρ z • (r⁻¹ • u (q₀ + r • z))
  have hv_in (z : E) (hz : ‖z‖ < 3 / 2) : q₀ + r • z ∈ ball q₀ R₀ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    dsimp [r]; nlinarith
  have hv_zero_nhd {z : E} (hz : 1 < ‖z‖) : v =ᶠ[𝓝 z] 0 :=
    Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds
      (show z ∉ closedBall (0 : E) 1 by rw [mem_closedBall_zero_iff]; linarith))
      fun w hw ↦ by
        dsimp [v]; rw [ρ.zero_of_le_dist (by simpa [mem_closedBall] using (le_of_not_ge
          (by simpa [mem_closedBall] using hw))), zero_smul]
  have hv_diff : ContDiff ℝ n v := by
    rw [contDiff_iff_contDiffAt]; intro z
    rcases lt_or_ge ‖z‖ (3 / 2) with hz | hz
    · exact (ρ.contDiff (n := n)).contDiffAt.smul (contDiffAt_const.smul
        ((hu_diff _ (hR₀_sub (hv_in z hz)).1).comp z
          (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id))))
    · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq (hv_zero_nhd (by linarith))
  have hv_bound : ∀ z : E, ‖fderiv ℝ v z‖ ≤ 1 / 2 := fun z ↦ by
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · have hqz : q₀ + r • z ∈ ball q₀ R₀ := hv_in z (by linarith)
      have hu_mvt : ‖u (q₀ + r • z)‖ ≤ ε * r := by
        have hle := (convex_ball q₀ R₀).norm_image_sub_le_of_norm_fderiv_le
          (fun q hq ↦ (hu_diff q (hR₀_sub hq).1).differentiableAt hn0)
          (fun q hq ↦ (hR₀_sub hq).2.2.2) (mem_ball_self hR₀) hqz
        rw [show u q₀ = 0 by simp [u, hGq₀], sub_zero, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hz hr.le).trans_eq (mul_one r)) hε.le)
      have hu_at : HasFDerivAt (fun w ↦ r⁻¹ • u (q₀ + r • w))
          (fderiv ℝ u (q₀ + r • z)) z := by
        refine ((((hu_diff _ (hR₀_sub hqz).1).differentiableAt hn0).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_smul r |>.const_add q₀)).const_smul r⁻¹).congr_fderiv ?_
        ext w; change r⁻¹ • fderiv ℝ u (q₀ + r • z) (r • w) = _
        rw [map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      have hsr : ‖(fderiv ℝ ρ z).smulRight (r⁻¹ • u (q₀ + r • z))‖ ≤
          ‖fderiv ℝ ρ z‖ * ‖r⁻¹ • u (q₀ + r • z)‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
          rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right ((fderiv ℝ (⇑ρ) z).le_opNorm w)
            (norm_nonneg _)).trans_eq (by ring)
      change ‖fderiv ℝ (⇑ρ • fun w ↦ r⁻¹ • u (q₀ + r • w)) z‖ ≤ 1 / 2
      rw [(((ρ.contDiff (n := 1)).differentiable one_ne_zero z).hasFDerivAt.smul hu_at).fderiv]
      calc ‖ρ z • fderiv ℝ u (q₀ + r • z) +
              (fderiv ℝ ρ z).smulRight (r⁻¹ • u (q₀ + r • z))‖
          ≤ ‖ρ z • fderiv ℝ u (q₀ + r • z)‖ +
            ‖(fderiv ℝ ρ z).smulRight (r⁻¹ • u (q₀ + r • z))‖ := norm_add_le _ _
        _ ≤ |ρ z| * ‖fderiv ℝ u (q₀ + r • z)‖ +
            ‖fderiv ℝ ρ z‖ * ‖r⁻¹ • u (q₀ + r • z)‖ :=
            add_le_add (by simp [norm_smul]) hsr
        _ ≤ 1 * ε + (Lρ : ℝ) * ε := add_le_add
            (mul_le_mul (by rw [abs_of_nonneg ρ.nonneg]; exact ρ.le_one)
              (hR₀_sub hqz).2.2.2 (norm_nonneg _) zero_le_one)
            (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hLρ)
              (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul,
                    div_le_iff₀ hr]; exact hu_mvt) (norm_nonneg _) (by positivity))
        _ = 1 / 4 := by dsimp [ε]; field_simp; ring
        _ ≤ 1 / 2 := by norm_num
    · rw [(hv_zero_nhd hz).fderiv_eq]; simp
  obtain ⟨φ₀, hφ₀⟩ := ContDiff.exists_diffeomorph_apply_eq_add_of_lipschitzWith hv_diff
    (by exact_mod_cast hn)
    (lipschitzWith_of_nnNorm_fderiv_le (hv_diff.differentiable (by exact_mod_cast hn0))
      fun z ↦ by rw [← NNReal.coe_le_coe]; simpa using hv_bound z)
    (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hcd_aff : ∀ {ψ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E},
      ContDiff ℝ n fun q ↦ q₀ + r • ψ (r⁻¹ • (q - q₀)) := fun {ψ} ↦
    contDiff_const.add (contDiff_const.smul ((contMDiff_iff_contDiff.mp ψ.contMDiff).comp
      (contDiff_const.smul (contDiff_id.sub contDiff_const))))
  let φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toFun := fun q ↦ q₀ + r • φ₀ (r⁻¹ • (q - q₀))
      invFun := fun q ↦ q₀ + r • φ₀.symm (r⁻¹ • (q - q₀))
      left_inv := fun q ↦ by simp [smul_smul, hr.ne']
      right_inv := fun q ↦ by simp [smul_smul, hr.ne']
      contMDiff_toFun := contMDiff_iff_contDiff.mpr hcd_aff
      contMDiff_invFun := contMDiff_iff_contDiff.mpr (hcd_aff (ψ := φ₀.symm)) }
  have hφ_out : ∀ q ∉ closedBall q₀ r, φ q = q := fun q hq ↦ by
    have hnorm : 1 ≤ dist (r⁻¹ • (q - q₀)) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        ← div_eq_inv_mul, le_div_iff₀ hr, one_mul]
      exact (not_le.mp (by simpa [mem_closedBall, dist_eq_norm] using hq)).le
    change q₀ + r • φ₀ (r⁻¹ • (q - q₀)) = q; rw [hφ₀]; dsimp [v]
    rw [ρ.zero_of_le_dist hnorm, zero_smul, add_zero, smul_smul, mul_inv_cancel₀ hr.ne',
      one_smul, add_sub_cancel]
  have hKt₂ : closedBall q₀ r ⊆ interior e₂.target :=
    fun q hq ↦ (hR₀_sub (hball_r hq)).2.1
  let Ψ := φ.chartExtend β (isCompact_closedBall q₀ r) hKt₂ hφ_out
  have hcont_src : (Φ ∘ e₁.symm) ⁻¹' e₂.source ∈ 𝓝 p₀ :=
    (Φ.continuous.continuousAt.comp
      ((continuousOn_extChartAt_symm α).continuousAt hp₀_t)).preimage_mem_nhds
        ((isOpen_extChartAt_source (I := I) β).mem_nhds <| by
          change Φ (e₁.symm p₀) ∈ e₂.source; rw [e₁.left_inv hx₀']; exact hΦx₀')
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp <|
    Filter.inter_mem (interior_mem_nhds.mpr hp₀_t) (Filter.inter_mem
      (hF_m.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (F p₀) (half_pos hr)))
      (Filter.inter_mem hGF hcont_src))
  refine ⟨Ψ, e₂.symm '' closedBall q₀ r, δ / 2, A,
    (isCompact_closedBall q₀ r).image_of_continuousOn
      ((continuousOn_extChartAt_symm β).mono (hKt₂.trans interior_subset)),
    fun z ⟨q, hq, hqz⟩ ↦ hqz ▸ (hR₀_sub (hball_r hq)).2.2.1, half_pos hδ,
    (closedBall_subset_ball (by linarith)).trans (fun p hp ↦ (hδ_sub hp).1),
    fun z hz ↦ Diffeomorph.chartExtend_eq_self hz, fun p hp ↦ ?_,
    fun o' ↦ isOrientationPreserving_chartExtend_of_eqOn_compl_ball hn β hr hKt₂ hφ_out o'⟩
  have hpδ : p ∈ ball p₀ δ := ball_subset_ball (by linarith) hp
  have hFp_ball : F p ∈ ball q₀ (r / 2) := by simpa [hFp₀] using (hδ_sub hpδ).2.1
  have hmem : r⁻¹ • (F p - q₀) ∈ closedBall (0 : E) (1 / 2) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      ← div_eq_inv_mul, div_le_iff₀ hr]; linarith [mem_ball_iff_norm.mp hFp_ball]
  have hφF : φ (F p) = q₀ + A (p - p₀) := by
    change q₀ + r • φ₀ (r⁻¹ • (F p - q₀)) = q₀ + AF (p - p₀)
    rw [hφ₀]; dsimp [v]
    rw [ρ.one_of_mem_closedBall hmem, one_smul, smul_add, smul_smul, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul, one_smul, add_sub_cancel]
    have hGFp : G (F p) = p := (hδ_sub hpδ).2.2.1; simp only [u, hGFp]; abel
  have hFp_c : F p ∈ closedBall q₀ r :=
    ball_subset_closedBall (ball_subset_ball (by linarith) hFp_ball)
  have hΨ_eq := Diffeomorph.chartExtend_extChartAt_symm (φ := φ) (x := β)
    (hK := isCompact_closedBall q₀ r) (hKt := hKt₂) (hφ := hφ_out)
    (hKt₂.trans interior_subset hFp_c)
  have hφFp_c : φ (F p) ∈ closedBall q₀ r := by
    by_contra hnot; exact hnot ((φ.injective (hφ_out (φ (F p)) hnot)).symm ▸ hFp_c)
  have hΨ_symm : Ψ (Φ (e₁.symm p)) = e₂.symm (q₀ + A (p - p₀)) := by
    rw [← hφF, ← hΨ_eq]; congr 1; exact (e₂.left_inv (hδ_sub hpδ).2.2.2).symm
  exact ⟨hΨ_symm,
    by rw [hΨ_symm, e₂.right_inv (hKt₂.trans interior_subset (hφF ▸ hφFp_c))]⟩

end Align

private def foldrDiffeo {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞} {k : ℕ}
    (ψ : Fin k → M ≃ₘ^n⟮I, I⟯ M) (l : List (Fin k)) : M ≃ₘ^n⟮I, I⟯ M :=
  l.foldr (fun i acc ↦ acc.trans (ψ i)) (Diffeomorph.refl I M n)

private lemma foldrDiffeo_isOrientationPreserving {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞}
    [IsManifold I 1 M] {ι : Type*} [Fintype ι]
    (o : TauCeti.Manifold.Orientation I M ι) {k : ℕ} (ψ : Fin k → M ≃ₘ^n⟮I, I⟯ M)
    (hψo : ∀ i, (ψ i).IsOrientationPreserving o o) (l : List (Fin k)) :
    (foldrDiffeo ψ l).IsOrientationPreserving o o := by
  induction l with
  | nil => exact IsOrientationPreserving.refl o
  | cons i is ih => exact ih.trans (hψo i)

private lemma foldrDiffeo_eq_self {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞} {k : ℕ}
    (ψ : Fin k → M ≃ₘ^n⟮I, I⟯ M) (K : Fin k → Set M)
    (hψ_out : ∀ i z, z ∉ K i → ψ i z = z) (l : List (Fin k)) (z : M)
    (hz : ∀ i ∈ l, z ∉ K i) : foldrDiffeo ψ l z = z := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    change ψ i (foldrDiffeo ψ is z) = z
    rw [ih fun j hj ↦ hz j (List.mem_cons_of_mem i hj), hψ_out i z (hz i List.mem_cons_self)]

private lemma foldrDiffeo_apply_of_mem {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞} {k : ℕ}
    (ψ : Fin k → M ≃ₘ^n⟮I, I⟯ M) (K W : Fin k → Set M)
    (hKW : ∀ i, K i ⊆ W i) (hψ_out : ∀ i z, z ∉ K i → ψ i z = z)
    (hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (l : List (Fin k)) (hl : l.Nodup)
    {i : Fin k} (hi : i ∈ l) {z : M} (hz : z ∈ W i) : foldrDiffeo ψ l z = ψ i z := by
  induction l with
  | nil => simp at hi
  | cons j js ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hi with rfl | hi_js
    · change ψ i (foldrDiffeo ψ js z) = ψ i z
      rw [foldrDiffeo_eq_self ψ K hψ_out js z fun m hm hmK ↦
        (disjoint_left.mp (hW_disj (show i ≠ m from fun h ↦ hl.1 (h ▸ hm))) hz) (hKW m hmK)]
    · have hψiz : ψ i z ∈ W i := by
        by_cases hzK : z ∈ K i
        · exact hKW i (by_contra fun hnot ↦
            hnot (((ψ i).injective (hψ_out i (ψ i z) hnot)).symm ▸ hzK))
        · rwa [hψ_out i z hzK]
      change ψ j (foldrDiffeo ψ js z) = ψ i z
      rw [ih hl.2 hi_js, hψ_out j (ψ i z) fun hK ↦
        disjoint_left.mp (hW_disj (show j ≠ i from fun h ↦ hl.1 (h ▸ hi_js)))
          (hKW j hK) hψiz]

private lemma isOrientationPreservingAt_of_eventuallyEq {E H M E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] {ι : Type*} [Fintype ι]
    {o : TauCeti.Manifold.Orientation I M ι} {o' : TauCeti.Manifold.Orientation I' M' ι}
    {f g : M → M'} {x : M} (hfg : f =ᶠ[𝓝 x] g)
    (hf : o.IsOrientationPreservingAt o' f x) :
    o.IsOrientationPreservingAt o' g x := by
  have hgen : ∀ {y₁ y₂ : M'} (_ : y₁ = y₂)
      {d₁ : TangentSpace I x →L[ℝ] TangentSpace I' y₁}
      {d₂ : TangentSpace I x →L[ℝ] TangentSpace I' y₂}, HEq d₁ d₂ →
      (∃ e₁ : TangentSpace I x ≃L[ℝ] TangentSpace I' y₁,
        (e₁ : TangentSpace I x →L[ℝ] TangentSpace I' y₁) = d₁ ∧
        _root_.Orientation.map ι e₁.toLinearEquiv (o.orientationAt x) =
          o'.orientationAt y₁) →
      (∃ e₂ : TangentSpace I x ≃L[ℝ] TangentSpace I' y₂,
        (e₂ : TangentSpace I x →L[ℝ] TangentSpace I' y₂) = d₂ ∧
        _root_.Orientation.map ι e₂.toLinearEquiv (o.orientationAt x) =
          o'.orientationAt y₂) := by
    rintro y₁ _ rfl d₁ _ rfl h; exact h
  rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff] at hf ⊢
  exact hgen hfg.eq_of_nhds (heq_of_eq hfg.mfderiv_eq) hf

section ChartAffine

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι]

/-- Modifies an orientation-preserving `C^n` (`1 ≤ n`) diffeomorphism `Φ` locally inside pairwise
disjoint open neighborhoods `W i` of `Φ (x i)` so that around each interior point `x i` it reads in
the prescribed charts `(α i, β i)` as the exact basis-aligned affine map. -/
theorem exists_isOrientationPreserving_chartAffine_near_fin [T2Space M] {n : ℕ∞}
    [IsManifold I n M] (hn : 1 ≤ n) (o : TauCeti.Manifold.Orientation I M ι)
    (hd : 0 < Module.finrank ℝ E)
    (Φ : M ≃ₘ^n⟮I, I⟯ M) (hΦo : Φ.IsOrientationPreserving o o) {k : ℕ}
    {x α β : Fin k → M} (hx : ∀ i, x i ∈ (chartAt H (α i)).source)
    (hxI : ∀ i, x i ∈ I.interior M) (hΦx : ∀ i, Φ (x i) ∈ (chartAt H (β i)).source)
    {W : Fin k → Set M} (hWo : ∀ i, IsOpen (W i)) (hWΦ : ∀ i, Φ (x i) ∈ W i)
    (hWdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) :
    ∃ (Φ' : M ≃ₘ^n⟮I, I⟯ M) (K : Fin k → Set M) (δ : ℝ),
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ W i ∩ I.interior M) ∧ 0 < δ ∧
      (∀ i, closedBall (extChartAt I (α i) (x i)) δ ⊆
        interior (extChartAt I (α i)).target) ∧
      (∀ z, Φ z ∉ (⋃ i, K i) → Φ' z = Φ z) ∧ (∀ i, Φ' (x i) = Φ (x i)) ∧
      (∀ i, ∀ p ∈ ball (extChartAt I (α i) (x i)) δ,
        Φ' ((extChartAt I (α i)).symm p) ∈ W i ∧
        extChartAt I (β i) (Φ' ((extChartAt I (α i)).symm p)) =
          extChartAt I (β i) (Φ (x i)) +
            (chartAlignCLE o (β i) (Φ (x i)) * chartAlignCLE o (α i) (x i))
              (p - extChartAt I (α i) (x i))) ∧
      Φ'.IsOrientationPreserving o o := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne'
  have hsingle (i : Fin k) :
      ∃ (Ψ : M ≃ₘ^n⟮I, I⟯ M) (K : Set M) (δ : ℝ),
        IsCompact K ∧ K ⊆ W i ∩ I.interior M ∧ 0 < δ ∧
        closedBall (extChartAt I (α i) (x i)) δ ⊆ interior (extChartAt I (α i)).target ∧
        (∀ z ∉ K, Ψ z = z) ∧ Ψ (Φ (x i)) = Φ (x i) ∧
        (∀ p ∈ ball (extChartAt I (α i) (x i)) δ,
          Φ ((extChartAt I (α i)).symm p) ∈ W i ∧
          Ψ (Φ ((extChartAt I (α i)).symm p)) ∈ W i ∧
          extChartAt I (β i) (Ψ (Φ ((extChartAt I (α i)).symm p))) =
            extChartAt I (β i) (Φ (x i)) +
              (chartAlignCLE o (β i) (Φ (x i)) * chartAlignCLE o (α i) (x i))
                (p - extChartAt I (α i) (x i))) ∧
        Ψ.IsOrientationPreserving o o := by
    set e₁ := extChartAt I (α i); set e₂ := extChartAt I (β i)
    let p₀ := e₁ (x i); let q₀ := e₂ (Φ (x i))
    have hx' : x i ∈ e₁.source := (extChartAt_source (I := I) (α i)).symm ▸ hx i
    have hΦx' : Φ (x i) ∈ e₂.source := (extChartAt_source (I := I) (β i)).symm ▸ hΦx i
    have hΦxI : Φ (x i) ∈ I.interior M :=
      ((Φ.isLocalDiffeomorph (x i)).isInteriorPoint_iff hn0).1 (hxI i)
    have hq₀_t : e₂.target ∈ 𝓝 q₀ :=
      TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
        (k := (1 : ℕ∞ω)) one_ne_zero (β i) hΦx' hΦxI
    have hq_inv : e₂.symm q₀ = Φ (x i) := e₂.left_inv hΦx'
    obtain ⟨Ψ₁, K₁, δ₁, A₁, hK₁c, hK₁W, hδ₁, hδ₁t, hΨ₁_out,
        hΨ₁_in, ho₁⟩ :=
      exists_linearize_local_at_chart hn Φ (hx i) (hxI i) (hΦx i) (hWo i) (hWΦ i)
    have hpreWI : e₂.symm ⁻¹' (W i ∩ I.interior M) ∈ 𝓝 q₀ :=
      ((continuousOn_extChartAt_symm (β i)).continuousAt hq₀_t).preimage_mem_nhds <| by
        rw [hq_inv]; exact ((hWo i).inter (I.isOpen_interior hn0)).mem_nhds ⟨hWΦ i, hΦxI⟩
    obtain ⟨R₂, hR₂, hR₂_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (Filter.inter_mem (interior_mem_nhds.mpr hq₀_t) hpreWI)
    let B₁ := chartAlignCLE o (α i) (x i); let B₂ := chartAlignCLE o (β i) (Φ (x i))
    let L : E ≃L[ℝ] E := (B₂ * B₁) * A₁.symm
    have hL_det : 0 < L.toLinearMap.det := by
      let oE := modelOrientationOf o; let g : M → M := Ψ₁ ∘ Φ
      have hg_o : o.IsOrientationPreservingAt o g (x i) := (ho₁ o (Φ (x i))).comp (hΦo (x i))
      have hg_eq : ∀ p ∈ ball p₀ δ₁,
          (B₂ ∘ e₂ ∘ g ∘ e₁.symm ∘ B₁.symm) (B₁ p) =
            B₂ q₀ + (B₂ * A₁ * B₁.symm) (B₁ p - B₁ p₀) := fun p hp ↦ by
        change B₂ (e₂ (Ψ₁ (Φ (e₁.symm (B₁.symm (B₁ p)))))) = _
        rw [B₁.symm_apply_apply, (hΨ₁_in p hp).2, map_add]
        change B₂ q₀ + B₂ (A₁ (p - p₀)) =
          B₂ q₀ + B₂ (A₁ (B₁.symm (B₁ p - B₁ p₀)))
        rw [← map_sub B₁, B₁.symm_apply_apply]
      let M_lin : E ≃L[ℝ] E := B₂ * A₁ * B₁.symm
      have hM_pres : oE.IsOrientationPreservingAt oE
          (B₂ ∘ e₂ ∘ g ∘ e₁.symm ∘ B₁.symm) (B₁ p₀) := by
        have hp_inv : e₁.symm (B₁.symm (B₁ p₀)) = x i := by
          rw [B₁.symm_apply_apply]; exact e₁.left_inv hx'
        have hp₁ : oE.IsOrientationPreservingAt o (e₁.symm ∘ B₁.symm) (B₁ p₀) := by
          have hp₀_t : e₁.target ∈ 𝓝 p₀ :=
            TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
              (k := (1 : ℕ∞ω)) one_ne_zero (α i) hx' (hxI i)
          have hmd₂ : MDifferentiableAt 𝓘(ℝ, E) I (e₁.symm ∘ B₁.symm) (B₁ p₀) :=
            (by rw [B₁.symm_apply_apply]
                exact ((contMDiffOn_extChartAt_symm (α i) (n := (1 : ℕ∞ω))).contMDiffAt
                  hp₀_t).mdifferentiableAt one_ne_zero :
              MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I (α i)).symm
                (B₁.symm (B₁ p₀))).comp (B₁ p₀)
              (B₁.symm.toContinuousLinearMap.differentiableAt (x := B₁ p₀)).mdifferentiableAt
          have hid : (B₁ ∘ e₁) ∘ (e₁.symm ∘ B₁.symm) =ᶠ[𝓝 (B₁ p₀)] id := by
            filter_upwards [(B₁.symm.continuous.continuousAt.preimage_mem_nhds
              (by rw [B₁.symm_apply_apply]; exact hp₀_t))] with q hq
            change B₁ (e₁ (e₁.symm (B₁.symm q))) = q
            rw [e₁.right_inv hq, B₁.apply_symm_apply]
          exact TauCeti.Manifold.Orientation.IsOrientationPreservingAt.of_comp
            (f := e₁.symm ∘ B₁.symm) (g := B₁ ∘ e₁)
            (by change o.IsOrientationPreservingAt oE (B₁ ∘ e₁)
                  (e₁.symm (B₁.symm (B₁ p₀)))
                rw [hp_inv]; exact isOrientationPreservingAt_chartAlignCLE_comp hd o (hx i) (hxI i))
            (isOrientationPreservingAt_of_eventuallyEq hid.symm
              (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id oE (B₁ p₀))) hmd₂
        have hg_at' : g (e₁.symm (B₁.symm (B₁ p₀))) = Φ (x i) := by
          dsimp [g]; rw [hp_inv]; have h0 := (hΨ₁_in p₀ (mem_ball_self hδ₁)).1
          rw [e₁.left_inv hx', sub_self, map_zero, add_zero, hq_inv] at h0; exact h0
        have hc₂' : o.IsOrientationPreservingAt oE (B₂ ∘ e₂)
            (g (e₁.symm (B₁.symm (B₁ p₀)))) := by
          rw [hg_at']; exact isOrientationPreservingAt_chartAlignCLE_comp hd o (hΦx i) hΦxI
        exact TauCeti.Manifold.Orientation.IsOrientationPreservingAt.comp
          (f := e₁.symm ∘ B₁.symm) (g := B₂ ∘ e₂ ∘ g)
          (hc₂'.comp (by rw [hp_inv]; exact hg_o)) hp₁
      have hev_lin : (B₂ ∘ e₂ ∘ g ∘ e₁.symm ∘ B₁.symm) =ᶠ[𝓝 (B₁ p₀)]
          fun q ↦ B₂ q₀ + M_lin (q - B₁ p₀) := by
        filter_upwards [(B₁.symm.continuous.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (mem_ball_self hδ₁)))] with q hq
        rw [B₁.symm_apply_apply] at hq; simpa [B₁.apply_symm_apply] using hg_eq (B₁.symm q) hq
      have hM_pres' := isOrientationPreservingAt_of_eventuallyEq hev_lin hM_pres
      have hdet_ne (e : E ≃L[ℝ] E) : e.toLinearMap.det ≠ 0 := fun h0 ↦ by
        have h1 := LinearMap.det_comp e.symm.toLinearMap e.toLinearMap
        rw [show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from by ext; simp,
          LinearMap.det_id, h0, mul_zero] at h1; exact one_ne_zero h1
      have hM_det_pos : 0 < M_lin.toLinearMap.det := by
        by_contra hle; push Not at hle
        have hd' : HasFDerivAt (fun q ↦ B₂ q₀ + M_lin (q - B₁ p₀))
            (M_lin : E →L[ℝ] E) (B₁ p₀) := by
          simpa using ((M_lin.hasFDerivAt.comp (B₁ p₀)
            ((hasFDerivAt_id (B₁ p₀)).sub_const (B₁ p₀))).const_add (B₂ q₀))
        have hrev : oE.IsOrientationReversingAt oE
            (fun q ↦ B₂ q₀ + M_lin (q - B₁ p₀)) (B₁ p₀) :=
          TauCeti.Manifold.Orientation.isOrientationReversingAt_of_det_fderiv_neg oE
            (by rw [hd'.fderiv]; exact lt_of_le_of_ne hle (hdet_ne M_lin))
        exact
          TauCeti.Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
            oE oE (fun q ↦ B₂ q₀ + M_lin (q - B₁ p₀)) (B₁ p₀) ⟨hM_pres', hrev⟩
      have hB_sq : (B₂.toLinearMap.det * B₁.toLinearMap.det) ^ 2 = 1 := by
        rw [mul_pow, ← sq_abs B₂.toLinearMap.det, ← sq_abs B₁.toLinearMap.det,
          abs_det_chartAlignCLE, abs_det_chartAlignCLE]; norm_num
      have hL_eq : L.toLinearMap.det =
          (B₂.toLinearMap.det * B₁.toLinearMap.det) ^ 2 / M_lin.toLinearMap.det := by
        have hM_det : M_lin.toLinearMap.det =
            B₂.toLinearMap.det * A₁.toLinearMap.det * B₁.symm.toLinearMap.det := by
          change (B₂.toLinearMap.comp (A₁.toLinearMap.comp B₁.symm.toLinearMap)).det = _
          rw [LinearMap.det_comp, LinearMap.det_comp]; ring
        have hL_det' : L.toLinearMap.det =
            B₂.toLinearMap.det * B₁.toLinearMap.det * A₁.symm.toLinearMap.det := by
          change ((B₂.toLinearMap.comp B₁.toLinearMap).comp A₁.symm.toLinearMap).det = _
          rw [LinearMap.det_comp, LinearMap.det_comp]
        have hA₁_inv : A₁.symm.toLinearMap.det * A₁.toLinearMap.det = 1 := by
          rw [← LinearMap.det_comp, show A₁.symm.toLinearMap.comp A₁.toLinearMap =
            LinearMap.id from by ext; simp, LinearMap.det_id]
        have hB₁_symm : B₁.symm = B₁ := chartAlignCLE_symm o (α i) (x i)
        rw [hL_det', hM_det, hB₁_symm, eq_inv_of_mul_eq_one_left hA₁_inv]
        have := hdet_ne A₁; have := hdet_ne B₁; have := hdet_ne B₂; field_simp
      rw [hL_eq]; exact div_pos (by linarith) hM_det_pos
    obtain ⟨r₂, φ₂, hr₂, hφ₂_in, hφ₂_out, -⟩ :=
      realizableGerm_of_det_pos hn L hL_det q₀ (R := R₂) hR₂
    have hKt₂ : closedBall q₀ R₂ ⊆ interior e₂.target := fun q hq ↦ (hR₂_sub hq).1
    have hφ₂_c : ∀ q ∉ closedBall q₀ R₂, φ₂ q = q :=
      fun q hq ↦ hφ₂_out q fun hb ↦ hq (ball_subset_closedBall hb)
    let Ψ₂ := φ₂.chartExtend (β i) (isCompact_closedBall q₀ R₂) hKt₂ hφ₂_c
    have hpreW₁ : e₁.symm ⁻¹' (Φ ⁻¹' W i) ∈ 𝓝 p₀ :=
      (Φ.continuous.continuousAt.comp ((continuousOn_extChartAt_symm (α i)).continuousAt
        (TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
          (k := (1 : ℕ∞ω)) one_ne_zero (α i) hx' (hxI i)))).preimage_mem_nhds <| by
        change W i ∈ 𝓝 (Φ (e₁.symm p₀))
        rw [e₁.left_inv hx']; exact (hWo i).mem_nhds (hWΦ i)
    obtain ⟨rW, hrW, hrW_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpreW₁
    let M₁ : ℝ := ‖A₁.toContinuousLinearMap‖ + 1; have hM₁ : 0 < M₁ := by positivity
    let δ : ℝ := min (min δ₁ rW) (min r₂ R₂ / M₁)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hrW) (div_pos (lt_min hr₂ hR₂) hM₁)
    have hΨ₁_fix : Ψ₁ (Φ (x i)) = Φ (x i) := by
      have h0 := (hΨ₁_in p₀ (mem_ball_self hδ₁)).1
      rw [e₁.left_inv hx', show e₂ (Φ (x i)) = q₀ from rfl, sub_self, map_zero, add_zero,
        hq_inv] at h0; exact h0
    have hΨ₂_fix : Ψ₂ (Φ (x i)) = Φ (x i) := by
      have hq' := Diffeomorph.chartExtend_extChartAt_symm (φ := φ₂) (x := β i)
        (hK := isCompact_closedBall q₀ R₂) (hKt := hKt₂) (hφ := hφ₂_c)
        (hKt₂.trans interior_subset (mem_closedBall_self hR₂.le))
      rwa [hq_inv, hφ₂_in q₀ (mem_ball_self hr₂), sub_self, map_zero,
        add_zero, hq_inv] at hq'
    refine ⟨Ψ₁.trans Ψ₂, K₁ ∪ e₂.symm '' closedBall q₀ R₂, δ,
      hK₁c.union ((isCompact_closedBall q₀ R₂).image_of_continuousOn
        ((continuousOn_extChartAt_symm (β i)).mono (hKt₂.trans interior_subset))),
      union_subset hK₁W (fun z ⟨q, hq, hqz⟩ ↦ hqz ▸ (hR₂_sub hq).2), hδ,
      (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))).trans hδ₁t,
      fun z hz ↦ by
        simp only [mem_union, not_or] at hz; change Ψ₂ (Ψ₁ z) = z
        rw [hΨ₁_out z hz.1, Diffeomorph.chartExtend_eq_self hz.2],
      by change Ψ₂ (Ψ₁ (Φ (x i))) = Φ (x i); rw [hΨ₁_fix, hΨ₂_fix], fun p hp ↦ ?_,
      (ho₁ o).trans (isOrientationPreserving_chartExtend_of_eqOn_compl_ball
        hn (β i) hR₂ hKt₂ hφ₂_c o)⟩
    have hpW : Φ (e₁.symm p) ∈ W i :=
      hrW_sub (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp)
    have hAp_ball : q₀ + A₁ (p - p₀) ∈ ball q₀ (min r₂ R₂) := by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      have hpM : ‖p - p₀‖ < min r₂ R₂ / M₁ :=
        (mem_ball_iff_norm.mp hp).trans_le (min_le_right _ _)
      exact ((A₁.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))).trans_lt
        ((mul_lt_mul_of_pos_left hpM hM₁).trans_eq (mul_div_cancel₀ _ hM₁.ne'))
    have hAp_R₂ : q₀ + A₁ (p - p₀) ∈ closedBall q₀ R₂ :=
      ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hAp_ball)
    have hΨ₂_eq := Diffeomorph.chartExtend_extChartAt_symm (φ := φ₂) (x := β i)
      (hK := isCompact_closedBall q₀ R₂) (hKt := hKt₂) (hφ := hφ₂_c)
      (hKt₂.trans interior_subset hAp_R₂)
    have hφ₂_c_mem : φ₂ (q₀ + A₁ (p - p₀)) ∈ closedBall q₀ R₂ := by
      by_contra hnot; exact hnot ((φ₂.injective (hφ₂_c _ hnot)).symm ▸ hAp_R₂)
    have hΨ_memW : Ψ₂ (Ψ₁ (Φ (e₁.symm p))) ∈ W i := by
      have h1 : Ψ₁ (Φ (e₁.symm p)) ∈ W i := by
        by_cases hm : Φ (e₁.symm p) ∈ K₁
        · have hK : Ψ₁ (Φ (e₁.symm p)) ∈ K₁ := by
            by_contra hnot; exact hnot ((Ψ₁.injective (hΨ₁_out _ hnot)).symm ▸ hm)
          exact (hK₁W hK).1
        · rwa [hΨ₁_out _ hm]
      by_cases hm2 : Ψ₁ (Φ (e₁.symm p)) ∈ e₂.symm '' closedBall q₀ R₂
      · have hΨ₂_c :
            Ψ₂ (Ψ₁ (Φ (e₁.symm p))) ∈ e₂.symm '' closedBall q₀ R₂ := by
          by_contra hnot
          exact hnot ((Ψ₂.injective (Diffeomorph.chartExtend_eq_self hnot)).symm ▸ hm2)
        obtain ⟨q', hq', hq'e⟩ := hΨ₂_c; exact hq'e ▸ (hR₂_sub hq').2.1
      · rwa [Diffeomorph.chartExtend_eq_self hm2]
    refine ⟨hpW, hΨ_memW, ?_⟩
    change e₂ (Ψ₂ (Ψ₁ (Φ (e₁.symm p)))) = q₀ + (B₂ * B₁) (p - p₀)
    rw [(hΨ₁_in p (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp)).1,
      hΨ₂_eq, e₂.right_inv (hKt₂.trans interior_subset hφ₂_c_mem),
      hφ₂_in _ (ball_subset_ball (min_le_left _ _) hAp_ball), add_sub_cancel_left]
    change q₀ + (B₂ * B₁) (A₁.symm (A₁ (p - p₀))) = q₀ + (B₂ * B₁) (p - p₀)
    rw [A₁.symm_apply_apply]
  choose Ψ K δi hKc hKW hδi hδit hΨ_out hΨ_fix hΨ_in hoΨ using hsingle
  let F_all := foldrDiffeo Ψ (List.finRange k); let Φ' := Φ.trans F_all
  have hΦ'_out (z : M) (hz : Φ z ∉ ⋃ i, K i) : Φ' z = Φ z :=
    foldrDiffeo_eq_self Ψ K hΨ_out _ (Φ z) fun i _ hKi ↦ hz (mem_iUnion.mpr ⟨i, hKi⟩)
  by_cases hk : k = 0
  · refine ⟨Φ', K, 1, hKc, hKW, zero_lt_one, fun i ↦ Fin.elim0 (hk ▸ i),
      hΦ'_out, fun i ↦ Fin.elim0 (hk ▸ i), fun i ↦ Fin.elim0 (hk ▸ i),
      hΦo.trans (foldrDiffeo_isOrientationPreserving o Ψ hoΨ _)⟩
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hk⟩, by simp⟩
    let δ : ℝ := Finset.univ.inf' hne δi
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).2 fun j _ ↦ hδi j
    have hδ_le (i : Fin k) : δ ≤ δi i := Finset.inf'_le _ (Finset.mem_univ i)
    have hKW' (i : Fin k) : K i ⊆ W i := (hKW i).trans inter_subset_left
    refine ⟨Φ', K, δ, hKc, hKW, hδ,
      fun i ↦ (closedBall_subset_closedBall (hδ_le i)).trans (hδit i), hΦ'_out,
      fun i ↦ ?_, fun i p hp ↦ ?_,
      hΦo.trans (foldrDiffeo_isOrientationPreserving o Ψ hoΨ _)⟩
    · change F_all (Φ (x i)) = Φ (x i)
      rw [foldrDiffeo_apply_of_mem Ψ K W hKW' hΨ_out hWdisj (List.finRange k)
        (List.nodup_finRange k) (List.mem_finRange i) (hWΦ i)]
      exact hΨ_fix i
    · have hpi := hΨ_in i p (ball_subset_ball (hδ_le i) hp)
      change F_all (Φ ((extChartAt I (α i)).symm p)) ∈ W i ∧
        extChartAt I (β i) (F_all (Φ ((extChartAt I (α i)).symm p))) = _
      rw [foldrDiffeo_apply_of_mem Ψ K W hKW' hΨ_out hWdisj (List.finRange k)
        (List.nodup_finRange k) (List.mem_finRange i) hpi.1]
      exact ⟨hpi.2.1, hpi.2.2⟩

end ChartAffine

end BasisAlignedLinearization

end Diffeomorph

/-! ### 3. Multi-Box Smooth Matching -/

namespace Diffeomorph

section MultiBoxMatching

private lemma isOrientationPreserving_of_reindex {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (o : TauCeti.Manifold.Orientation I M ι) (Φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hΦ : Φ.IsOrientationPreserving (o.reindex e) (o.reindex e)) :
    Φ.IsOrientationPreserving o o := by
  intro x
  obtain ⟨L, hL, hmap⟩ :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp (hΦ x)
  refine (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mpr ⟨L, hL, ?_⟩
  rw [TauCeti.Manifold.Orientation.orientationAt_reindex,
    TauCeti.Manifold.Orientation.orientationAt_reindex] at hmap
  have hcomm : _root_.Orientation.map ι' L.toLinearEquiv
      (_root_.Orientation.reindex ℝ (TangentSpace I x) e (o.orientationAt x)) =
      _root_.Orientation.reindex ℝ (TangentSpace I (Φ x)) e
        (_root_.Orientation.map ι L.toLinearEquiv (o.orientationAt x)) := by
    induction (o.orientationAt x) using Quotient.inductionOn with | h v => rfl
  exact (_root_.Orientation.reindex ℝ (TangentSpace I (Φ x)) e).injective (hcomm.symm.trans hmap)

private lemma isOrientationPreserving_chartExtend_of_eqOn_compl_box {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {n : ℕ∞} [IsManifold I 1 M] [IsManifold I n M] (hn : 1 ≤ n) (x₀ : M)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (c : E)
    (w : Fin (Module.finrank ℝ E) → ℝ) (hw : ∀ j, 0 < w j)
    (hKt : closedCoordBox b c w ⊆ interior (extChartAt I x₀).target)
    {φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hφ : ∀ p ∉ closedCoordBox b c w, φ p = p)
    {κ : Type*} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ) :
    (φ.chartExtend x₀ (isCompact_closedCoordBox b c w) hKt hφ).IsOrientationPreserving
      o o := by
  let Φ := φ.chartExtend x₀ (isCompact_closedCoordBox b c w) hKt hφ
  have hn0 : (n : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne'
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hid : (Φ : M → M) = id := funext fun z ↦ by
      dsimp [Φ]; rw [Diffeomorph.coe_chartExtend]
      by_cases hs : z ∈ (extChartAt I x₀).source
      · rw [TauCeti.chartExtend_of_mem hs, Subsingleton.elim (φ _) _,
          (extChartAt I x₀).left_inv hs]
      · exact TauCeti.chartExtend_of_notMem hs
    intro z; change o.IsOrientationPreservingAt o (Φ : M → M) z; rw [hid]
    exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o z
  · have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
    let j₀ : Fin (Module.finrank ℝ E) := ⟨0, hd⟩
    have hK_closed : IsClosed ((extChartAt I x₀).symm '' closedCoordBox b c w) :=
      ((isCompact_closedCoordBox b c w).image_of_continuousOn
        ((continuousOn_extChartAt_symm x₀).mono (hKt.trans interior_subset))).isClosed
    have hsign_out : ∀ z ∉ (extChartAt I x₀).symm '' closedCoordBox b c w,
        o.orientationSign o Φ z = 1 := fun z hz ↦ by
      have hev : (Φ : M → M) =ᶠ[𝓝 z] id := Filter.eventually_of_mem
        (hK_closed.isOpen_compl.mem_nhds hz) fun w hw ↦ Diffeomorph.chartExtend_eq_self hw
      obtain ⟨e, he, heo⟩ := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff
        o o id z).mp (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o z)
      rw [TauCeti.Manifold.Orientation.orientationSign_eq_one_iff,
        TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff]
      exact ⟨e, he.trans hev.mfderiv_eq.symm, hev.eq_of_nhds ▸ heo⟩
    obtain ⟨δ, hδ, hthick⟩ :=
      (isCompact_closedCoordBox b c w).exists_thickening_subset_open isOpen_interior hKt
    let N_b : ℝ := ∑ j, ‖b j‖ + 1; let ε : ℝ := δ / (2 * N_b)
    have hN_b : 0 < N_b := by positivity
    have hε : 0 < ε := by positivity
    have hbox_sub : coordBox b c (fun j ↦ w j + ε) ⊆ interior (extChartAt I x₀).target :=
      fun p hp ↦ hthick <| mem_thickening_iff.mpr <| by
        let t' : Fin (Module.finrank ℝ E) → ℝ :=
          fun j ↦ max (-w j) (min (w j) (b.equivFun (p - c) j))
        have hev_t' (j) : b.equivFun ((c + b.equivFunL.symm t') - c) j = t' j := by
          rw [add_sub_cancel_left]; exact congrArg (· j) (b.equivFunL.apply_symm_apply t')
        refine ⟨c + b.equivFunL.symm t', fun j ↦ ?_, ?_⟩
        · rw [hev_t', abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith [hw j]) (min_le_left _ _)⟩
        · rw [dist_eq_norm]
          have hsub : p - (c + b.equivFunL.symm t') =
              ∑ j, (b.equivFun (p - c) j - t' j) • b j := by
            rw [show p - (c + b.equivFunL.symm t') = (p - c) - b.equivFunL.symm t' by abel]
            conv_lhs => rw [← b.sum_equivFun (p - c), ← b.sum_equivFun (b.equivFunL.symm t')]
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← sub_smul]; congr 2; exact congrArg (· j) (b.equivFunL.apply_symm_apply t')
          have hdist_j (j : Fin (Module.finrank ℝ E)) : |b.equivFun (p - c) j - t' j| ≤ ε := by
            let x := b.equivFun (p - c) j
            have hpc : -(w j + ε) ≤ x ∧ x ≤ w j + ε := abs_le.1 (hp j).le
            change |x - max (-w j) (min (w j) x)| ≤ ε
            rcases le_total x (-w j) with hlo | hlo
            · rw [max_eq_left (min_le_of_right_le hlo), abs_le]; constructor <;> linarith
            · rcases le_total x (w j) with hhi | hhi
              · rw [(max_eq_right (le_min (by linarith [hw j]) hlo)).trans (min_eq_right hhi),
                  sub_self, abs_zero]; exact hε.le
              · rw [(congrArg (max (-w j)) (min_eq_left hhi)).trans
                  (max_eq_right (by linarith [hw j])), abs_le]; constructor <;> linarith
          calc ‖p - (c + b.equivFunL.symm t')‖
              ≤ ∑ j, ‖(b.equivFun (p - c) j - t' j) • b j‖ := hsub ▸ norm_sum_le _ _
            _ ≤ ∑ j, ε * ‖b j‖ := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hdist_j j) (norm_nonneg _)
            _ ≤ ε * N_b := by
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg le_rfl zero_le_one) hε.le
            _ < δ := by
                have hεN : ε * N_b = δ / 2 := by dsimp [ε]; field_simp [hN_b.ne']
                linarith
    have hpre_box : IsPreconnected (coordBox b c (fun j ↦ w j + ε)) := by
      have heq : coordBox b c (fun j ↦ w j + ε) = (fun t ↦ c + b.equivFunL.symm t) ''
          (Set.pi univ fun j ↦ Ioo (-(w j + ε)) (w j + ε)) := by
        ext p; constructor
        · intro hp; refine ⟨b.equivFun (p - c), fun j _ ↦ abs_lt.1 (hp j), ?_⟩
          change c + b.equivFunL.symm (b.equivFunL (p - c)) = p
          rw [b.equivFunL.symm_apply_apply, add_sub_cancel]
        · rintro ⟨t, ht, rfl⟩; rw [mem_coordBox_iff]; intro j
          rw [add_sub_cancel_left]; change |b.equivFunL (b.equivFunL.symm t) j| < _
          rw [b.equivFunL.apply_symm_apply]; exact abs_lt.2 (ht j (mem_univ j))
      rw [heq]; exact (convex_pi fun j _ ↦
        convex_Ioo (-(w j + ε)) (w j + ε)).isPreconnected.image _
          (continuous_const.add b.equivFunL.symm.continuous).continuousOn
    let U : Set M := (extChartAt I x₀).symm '' coordBox b c (fun j ↦ w j + ε)
    have hU_pre : IsPreconnected U := hpre_box.image _
      ((continuousOn_extChartAt_symm x₀).mono (hbox_sub.trans interior_subset))
    let p₀ : E := c + (w j₀ + ε / 2) • b j₀
    have hp₀_coord : ∀ j, b.equivFun (p₀ - c) j =
        if j = j₀ then w j₀ + ε / 2 else 0 := fun j ↦ by
      change b.equivFun (c + (w j₀ + ε / 2) • b j₀ - c) j = _
      rw [add_sub_cancel_left, map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self]
      by_cases hj : j = j₀ <;> simp [hj, eq_comm]
    have hp₀_in : p₀ ∈ coordBox b c (fun j ↦ w j + ε) := fun j ↦ by
      rw [hp₀_coord]; split_ifs with hj
      · rw [hj, abs_of_pos (by linarith [hw j₀])]; linarith
      · rw [abs_zero]; linarith [hw j]
    let y₀ := (extChartAt I x₀).symm p₀
    have hy₀_not : y₀ ∉ (extChartAt I x₀).symm '' closedCoordBox b c w := by
      rintro ⟨q, hq, hqy⟩; have heq := congrArg (extChartAt I x₀) hqy
      rw [(extChartAt I x₀).right_inv (hKt.trans interior_subset hq),
        (extChartAt I x₀).right_inv (hbox_sub.trans interior_subset hp₀_in)] at heq
      have hq0 := heq ▸ hq j₀
      rw [hp₀_coord, ite_eq_left rfl, abs_of_pos (by linarith [hw j₀])] at hq0; linarith
    intro z; rw [← TauCeti.Manifold.Orientation.orientationSign_eq_one_iff]
    by_cases hz : z ∈ (extChartAt I x₀).symm '' closedCoordBox b c w
    · obtain ⟨q, hq, rfl⟩ := hz
      exact ((isLocallyConstant_orientationSign o o Φ hn0).apply_eq_of_isPreconnected
        hU_pre ⟨q, fun j ↦ (hq j).trans_lt (lt_add_of_pos_right _ hε), rfl⟩
        ⟨p₀, hp₀_in, rfl⟩).trans (hsign_out y₀ hy₀_not)
    · exact hsign_out z hz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι]

/-- Given `k` pairwise disjoint source coordinate boxes `S i` and `k` pairwise disjoint target
coordinate boxes `T i` in `I.interior M`, plus a shrink factor `τ ∈ (0, 1)`, constructs a global
orientation-preserving `C^∞` diffeomorphism `Φ : M ≃ₘ^∞⟮I, I⟯ M` mapping each shrunk
source box `S' i` affinely onto the corresponding shrunk target box `T' i` with constant
coordinate Jacobian ratio `(∏ j, w_T i j) / (∏ j, w_S i j)` times the chart volume-density
ratio. -/
theorem exists_diffeomorph_match_boxes (hdim : 1 < Module.rank ℝ E)
    (o : TauCeti.Manifold.Orientation I M ι) {k : ℕ}
    {x_S α_S y_T α_T : Fin k → M}
    {w_S w_T : Fin k → (Fin (Module.finrank ℝ E) → ℝ)}
    (hwS : ∀ i j, 0 < w_S i j) (hwT : ∀ i j, 0 < w_T i j)
    (hxS_src : ∀ i, x_S i ∈ (chartAt H (α_S i)).source)
    (hyT_src : ∀ i, y_T i ∈ (chartAt H (α_T i)).source)
    (hxS_t : ∀ i,
      closedCoordBox (Module.finBasis ℝ E) (extChartAt I (α_S i) (x_S i)) (w_S i) ⊆
        interior (extChartAt I (α_S i)).target)
    (hyT_t : ∀ i,
      closedCoordBox (Module.finBasis ℝ E) (extChartAt I (α_T i) (y_T i)) (w_T i) ⊆
        interior (extChartAt I (α_T i)).target)
    (hS_int : ∀ i, (extChartAt I (α_S i)).symm ''
      closedCoordBox (Module.finBasis ℝ E) (extChartAt I (α_S i) (x_S i)) (w_S i) ⊆
        I.interior M)
    (hT_int : ∀ i, (extChartAt I (α_T i)).symm ''
      closedCoordBox (Module.finBasis ℝ E) (extChartAt I (α_T i) (y_T i)) (w_T i) ⊆
        I.interior M)
    (hS_disj : Pairwise (Disjoint on fun i ↦ (extChartAt I (α_S i)).symm ''
      closedCoordBox (Module.finBasis ℝ E) (extChartAt I (α_S i) (x_S i)) (w_S i)))
    (hT_disj : Pairwise (Disjoint on fun i ↦ (extChartAt I (α_T i)).symm ''
      closedCoordBox (Module.finBasis ℝ E) (extChartAt I (α_T i) (y_T i)) (w_T i)))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let b₀ := Module.finBasis ℝ E
    let S' : Fin k → Set M := fun i ↦ (extChartAt I (α_S i)).symm ''
      closedCoordBox b₀ (extChartAt I (α_S i) (x_S i)) (fun j ↦ τ * w_S i j)
    let T' : Fin k → Set M := fun i ↦ (extChartAt I (α_T i)).symm ''
      closedCoordBox b₀ (extChartAt I (α_T i) (y_T i)) (fun j ↦ τ * w_T i j)
    ∃ (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hΦo : Φ.IsOrientationPreserving o o),
      (∀ i, Φ '' S' i = T' i) ∧
      (∀ i, ∀ x ∈ S' i,
        (_root_.Manifold.OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo).jacobian x =
          ((∏ j, w_T i j) / (∏ j, w_S i j)) *
            (TauCeti.chartVolumeDensity (I := I) (α_T i) (Φ x) /
              TauCeti.chartVolumeDensity (I := I) (α_S i) x)) := by
  intro b₀ S' T'
  have hd_pos : 0 < Module.finrank ℝ E :=
    Module.finrank_pos_iff.2 (rank_pos_iff_nontrivial.1 (zero_lt_one.trans hdim))
  let cS (i : Fin k) : E := extChartAt I (α_S i) (x_S i)
  let cT (i : Fin k) : E := extChartAt I (α_T i) (y_T i)
  let S (i : Fin k) : Set M := (extChartAt I (α_S i)).symm '' closedCoordBox b₀ (cS i) (w_S i)
  let T (i : Fin k) : Set M := (extChartAt I (α_T i)).symm '' closedCoordBox b₀ (cT i) (w_T i)
  have hxS_S (i : Fin k) : x_S i ∈ S i := ⟨cS i, fun j ↦ by simp [(hwS i j).le],
    (extChartAt I (α_S i)).left_inv (by rw [extChartAt_source]; exact hxS_src i)⟩
  have hyT_T (i : Fin k) : y_T i ∈ T i := ⟨cT i, fun j ↦ by simp [(hwT i j).le],
    (extChartAt I (α_T i)).left_inv (by rw [extChartAt_source]; exact hyT_src i)⟩
  have hxS_inj : Injective x_S := fun i j hij ↦ by
    by_contra hne; exact (hS_disj hne).notMem_of_mem_left (hxS_S i) (hij ▸ hxS_S j)
  have hyT_inj : Injective y_T := fun i j hij ↦ by
    by_contra hne; exact (hT_disj hne).notMem_of_mem_left (hyT_T i) (hij ▸ hyT_T j)
  have hxS_I (i : Fin k) : x_S i ∈ I.interior M := hS_int i (hxS_S i)
  have hyT_I (i : Fin k) : y_T i ∈ I.interior M := hT_int i (hyT_T i)
  obtain ⟨Φ₀, -, -, -, -, hΦ₀_eq, hΦ₀_o⟩ :=
    exists_isOrientationPreserving_comp_eq_of_connected (I := I) (n := (⊤ : ℕ∞))
      le_top hdim hxS_inj hyT_inj hxS_I hyT_I
  have hΦ₀_o' : Φ₀.IsOrientationPreserving o o :=
    isOrientationPreserving_of_reindex (Fintype.equivFinOfCardEq o.card_eq) o Φ₀ (hΦ₀_o _)
  have hΦ₀_at (i : Fin k) : Φ₀ (x_S i) = y_T i := congrFun hΦ₀_eq i
  let W (i : Fin k) : Set M :=
    (extChartAt I (α_T i)).source ∩ extChartAt I (α_T i) ⁻¹' coordBox b₀ (cT i) (w_T i)
  have hWo (i : Fin k) : IsOpen (W i) :=
    isOpen_extChartAt_preimage' (α_T i) (isOpen_coordBox _ _ _)
  have hW_sub_T (i : Fin k) : W i ⊆ T i := fun z hz ↦
    ⟨extChartAt I (α_T i) z, coordBox_subset_closedCoordBox _ _ _ hz.2,
      (extChartAt I (α_T i)).left_inv hz.1⟩
  have hW_mem (i : Fin k) : Φ₀ (x_S i) ∈ W i := by
    rw [hΦ₀_at i]; refine ⟨by rw [extChartAt_source]; exact hyT_src i, fun j ↦ ?_⟩
    simp only [cT, sub_self, map_zero, Pi.zero_apply, abs_zero]; exact hwT i j
  have hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j) :=
    fun i j hij ↦ (hT_disj hij).mono (hW_sub_T i) (hW_sub_T j)
  have hΦx_src (i : Fin k) : Φ₀ (x_S i) ∈ (chartAt H (α_T i)).source := by
    rw [hΦ₀_at i]; exact hyT_src i
  obtain ⟨Φ₁, -, δ, -, -, hδ, -, -, hΦ₁_at, hΦ₁_aff, hΦ₁_o⟩ :=
    exists_isOrientationPreserving_chartAffine_near_fin (n := (⊤ : ℕ∞)) le_top o hd_pos Φ₀
      hΦ₀_o' hxS_src hxS_I hΦx_src hWo hW_mem hW_disj
  let d := Module.finrank ℝ E; let τ' : ℝ := (τ + 1) / 2
  have ⟨hτ_lt', hτ'0, hτ'1⟩ : τ < τ' ∧ 0 < τ' ∧ τ' < 1 :=
    ⟨by dsimp [τ']; linarith, by dsimp [τ']; linarith, by dsimp [τ']; linarith⟩
  have haS_lt (i : Fin k) (j : Fin d) := mul_lt_of_lt_one_left (hwS i j) hτ'1
  have haT_lt (i : Fin k) (j : Fin d) := mul_lt_of_lt_one_left (hwT i j) hτ'1
  have haS_pos (i : Fin k) (j : Fin d) := mul_pos hτ'0 (hwS i j)
  have haT_pos (i : Fin k) (j : Fin d) := mul_pos hτ'0 (hwT i j)
  let N_b : ℝ := ∑ j : Fin d, ‖b₀ j‖ + 1; have hN_b : 0 < N_b := by positivity
  by_cases hk : k = 0
  · refine ⟨Φ₁, hΦ₁_o, fun i ↦ Fin.elim0 (hk ▸ i), fun i ↦ Fin.elim0 (hk ▸ i)⟩
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hk⟩, by simp⟩
    have hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, by simp⟩
    let mS : ℝ := Finset.univ.inf' hne fun i ↦ Finset.univ.inf' hne_d fun j ↦ τ' * w_S i j
    let mT : ℝ := Finset.univ.inf' hne fun i ↦ Finset.univ.inf' hne_d fun j ↦ τ' * w_T i j
    let r : ℝ := min (min (mS / 2) (mT / 2)) (δ / (2 * N_b))
    have hmS : 0 < mS :=
      (Finset.lt_inf'_iff hne).2 fun i _ ↦ (Finset.lt_inf'_iff hne_d).2 fun j _ ↦ haS_pos i j
    have hmT : 0 < mT :=
      (Finset.lt_inf'_iff hne).2 fun i _ ↦ (Finset.lt_inf'_iff hne_d).2 fun j _ ↦ haT_pos i j
    have hr : 0 < r := lt_min (lt_min (half_pos hmS) (half_pos hmT)) (div_pos hδ (by positivity))
    have hr_S (i : Fin k) (j : Fin d) : r < τ' * w_S i j :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt <| (half_lt_self hmS).trans_le
        ((Finset.inf'_le _ (Finset.mem_univ i)).trans (Finset.inf'_le _ (Finset.mem_univ j)))
    have hr_T (i : Fin k) (j : Fin d) : r < τ' * w_T i j :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt <| (half_lt_self hmT).trans_le
        ((Finset.inf'_le _ (Finset.mem_univ i)).trans (Finset.inf'_le _ (Finset.mem_univ j)))
    have hr_ball (i : Fin k) :
        closedCoordBox b₀ (cS i) (fun _ ↦ r) ⊆ ball (cS i) δ := fun p hp ↦ by
      have hsum : ∑ j : Fin d, max r 0 * ‖b₀ j‖ ≤ r * N_b := by
        rw [max_eq_left hr.le, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg le_rfl zero_le_one) hr.le
      have hcb := closedCoordBox_subset_closedBall b₀ (cS i) (fun _ ↦ r) hsum hp
      have hrN : r * N_b ≤ δ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
        hN_b.le).trans_eq (by field_simp [hN_b.ne'])
      rw [mem_closedBall] at hcb; rw [mem_ball]; linarith
    have mkStep (α : Fin k → M) (c : Fin k → E) (w : Fin k → Fin d → ℝ)
        (hw_pos : ∀ i j, 0 < w i j) (hw_lt : ∀ i j, τ' * w i j < w i j)
        (hr_w : ∀ i j, r < τ' * w i j)
        (h_t : ∀ i, closedCoordBox b₀ (c i) (w i) ⊆ interior (extChartAt I (α i)).target)
        (i : Fin k) : ∃ ψ : M ≃ₘ^∞⟮I, I⟯ M,
          (∀ z ∉ (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i), ψ z = z) ∧
          (∀ p ∈ closedCoordBox b₀ (c i) (fun j ↦ τ' * w i j),
            ψ ((extChartAt I (α i)).symm p) = (extChartAt I (α i)).symm
              (c i + b₀.equivFunL.symm
                (fun j ↦ (r / (τ' * w i j)) * b₀.equivFun (p - c i) j))) ∧
          ψ.IsOrientationPreserving o o := by
      obtain ⟨φ, hφ_out, hφ_in, -⟩ :=
        exists_diffeomorph_box_contract b₀ (c i) hr (hr_w i) (hw_lt i)
      let hKc := isCompact_closedCoordBox b₀ (c i) (w i)
      refine ⟨φ.chartExtend (α i) hKc (h_t i) hφ_out,
        fun z hz ↦ Diffeomorph.chartExtend_eq_self hz, fun p hp ↦ ?_,
        isOrientationPreserving_chartExtend_of_eqOn_compl_box le_top (α i) b₀ (c i) (w i)
          (hw_pos i) (h_t i) hφ_out o⟩
      rw [Diffeomorph.chartExtend_extChartAt_symm (φ := φ) (x := α i) (hK := hKc)
        (hKt := h_t i) (hφ := hφ_out)
        (interior_subset (h_t i (closedCoordBox_mono b₀ (c i) (fun j ↦ (hw_lt i j).le) hp))),
        hφ_in p hp]
    choose ψS hψS_out hψS_in hψS_o using mkStep α_S cS w_S hwS haS_lt hr_S hxS_t
    choose ψT hψT_out hψT_in hψT_o using mkStep α_T cT w_T hwT haT_lt hr_T hyT_t
    let ΨS := foldrDiffeo ψS (List.finRange k); let ΨT := foldrDiffeo ψT (List.finRange k)
    let Φ := ΨS.trans (Φ₁.trans ΨT.symm)
    have hΦo : Φ.IsOrientationPreserving o o :=
      (foldrDiffeo_isOrientationPreserving o ψS hψS_o _).trans
        (hΦ₁_o.trans ((foldrDiffeo_isOrientationPreserving o ψT hψT_o _).symm (by simp)))
    let B (i : Fin k) : E ≃L[ℝ] E :=
      chartAlignCLE o (α_T i) (Φ₀ (x_S i)) * chartAlignCLE o (α_S i) (x_S i)
    let S_diag (i : Fin k) : E →L[ℝ] E := (b₀.equivFunL.symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.pi fun j ↦
        (w_T i j / w_S i j) • ContinuousLinearMap.proj (R := ℝ) j).comp
        b₀.equivFunL.toContinuousLinearMap)
    let D_aff (i : Fin k) : E →L[ℝ] E := (B i).toContinuousLinearMap.comp (S_diag i)
    have hB_idem (i : Fin k) (v : E) : B i (B i v) = v := by
      have h1 : B i * B i = 1 := by
        dsimp [B]; rw [mul_assoc, ← mul_assoc (chartAlignCLE o (α_S i) (x_S i)),
          chartAlignCLE_comm, mul_assoc, chartAlignCLE_trans_self, mul_one,
          chartAlignCLE_trans_self]
      exact congrArg (fun e : E ≃L[ℝ] E ↦ e v) h1
    have hB_diag (i : Fin k) (f : Fin d → ℝ) (v : E) :
        B i (b₀.equivFunL.symm (fun j ↦ f j * b₀.equivFun v j)) =
          b₀.equivFunL.symm (fun j ↦ f j * b₀.equivFun (B i v) j) := by
      change chartAlignCLE o (α_T i) (Φ₀ (x_S i)) (chartAlignCLE o (α_S i) (x_S i) _) = _
      rw [chartAlignCLE_comm_diagScale, chartAlignCLE_comm_diagScale]; rfl
    have hB_box (i : Fin k) (w : Fin d → ℝ) {v : E} (hv : v ∈ closedCoordBox b₀ 0 w) :
        B i v ∈ closedCoordBox b₀ 0 w := by
      change chartAlignCLE o (α_T i) (Φ₀ (x_S i)) (chartAlignCLE o (α_S i) (x_S i) v) ∈ _
      rwa [mem_closedCoordBox_chartAlignCLE, mem_closedCoordBox_chartAlignCLE]
    have hev_symm (f : Fin d → ℝ) (j : Fin d) : b₀.equivFun (b₀.equivFunL.symm f) j = f j :=
      congrArg (· j) (b₀.equivFunL.apply_symm_apply f)
    have hΦ_aff (i : Fin k) {p : E}
        (hp : p ∈ closedCoordBox b₀ (cS i) (fun j ↦ τ' * w_S i j)) :
        Φ ((extChartAt I (α_S i)).symm p) =
          (extChartAt I (α_T i)).symm (cT i + D_aff i (p - cS i)) ∧
        cT i + D_aff i (p - cS i) ∈ closedCoordBox b₀ (cT i) (fun j ↦ τ' * w_T i j) ∧
        extChartAt I (α_T i) (Φ ((extChartAt I (α_S i)).symm p)) =
          cT i + D_aff i (p - cS i) := by
      let q : E := cT i + D_aff i (p - cS i)
      have hq_def : q = cT i + B i (b₀.equivFunL.symm
          (fun j ↦ (w_T i j / w_S i j) * b₀.equivFun (p - cS i) j)) := rfl
      have hp_S : (extChartAt I (α_S i)).symm p ∈ S i :=
        ⟨p, closedCoordBox_mono b₀ (cS i) (fun j ↦ (haS_lt i j).le) hp, rfl⟩
      let p₁ : E :=
        cS i + b₀.equivFunL.symm (fun j ↦ (r / (τ' * w_S i j)) * b₀.equivFun (p - cS i) j)
      have hΨS_eq : ΨS ((extChartAt I (α_S i)).symm p) = (extChartAt I (α_S i)).symm p₁ :=
        (foldrDiffeo_apply_of_mem ψS S S (fun _ ↦ Subset.rfl) hψS_out hS_disj (List.finRange k)
          (List.nodup_finRange k) (List.mem_finRange i) hp_S).trans (hψS_in i p hp)
      have hp₁_ball : p₁ ∈ ball (cS i) δ := hr_ball i fun j ↦ by
        rw [show p₁ - cS i = _ from add_sub_cancel_left _ _, hev_symm, abs_mul,
          abs_of_pos (div_pos hr (haS_pos i j))]
        exact (mul_le_mul_of_nonneg_left (hp j) (div_nonneg hr.le (haS_pos i j).le)).trans_eq
          (div_mul_cancel₀ _ (haS_pos i j).ne')
      have hΦ₁_inW := (hΦ₁_aff i p₁ hp₁_ball).1
      have hΦ₁_eq : extChartAt I (α_T i) (Φ₁ ((extChartAt I (α_S i)).symm p₁)) =
          cT i + B i (p₁ - cS i) := by
        simpa [cS, cT, B, hΦ₀_at i] using (hΦ₁_aff i p₁ hp₁_ball).2
      let q₁ : E := cT i + B i (p₁ - cS i)
      have hΦ₁_symm :
          Φ₁ ((extChartAt I (α_S i)).symm p₁) = (extChartAt I (α_T i)).symm q₁ := by
        change _ = (extChartAt I (α_T i)).symm (cT i + B i (p₁ - cS i))
        rw [← hΦ₁_eq, (extChartAt I (α_T i)).left_inv hΦ₁_inW.1]
      have hq_box : q ∈ closedCoordBox b₀ (cT i) (fun j ↦ τ' * w_T i j) := fun j ↦ by
        have hB := hB_box i (fun j ↦ τ' * w_T i j)
          (v := b₀.equivFunL.symm fun j ↦ (w_T i j / w_S i j) * b₀.equivFun (p - cS i) j)
          fun m ↦ by
            rw [sub_zero, hev_symm, abs_mul, abs_of_pos (div_pos (hwT i m) (hwS i m))]
            exact (mul_le_mul_of_nonneg_left (hp m)
              (div_nonneg (hwT i m).le (hwS i m).le)).trans_eq (by field_simp [(hwS i m).ne'])
        simpa [hq_def] using hB j
      have hq_T : (extChartAt I (α_T i)).symm q ∈ T i :=
        ⟨q, closedCoordBox_mono b₀ (cT i) (fun j ↦ (haT_lt i j).le) hq_box, rfl⟩
      have hΨT_q : ΨT ((extChartAt I (α_T i)).symm q) = (extChartAt I (α_T i)).symm q₁ := by
        rw [foldrDiffeo_apply_of_mem ψT T T (fun _ ↦ Subset.rfl) hψT_out hT_disj
          (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i) hq_T, hψT_in i q hq_box]
        have hp₁_sub : p₁ - cS i = b₀.equivFunL.symm (fun j ↦
            (r / (τ' * w_S i j)) * b₀.equivFun (p - cS i) j) := add_sub_cancel_left _ _
        have hq_sub : q - cT i = b₀.equivFunL.symm
            (fun j ↦ (w_T i j / w_S i j) * b₀.equivFun (B i (p - cS i)) j) := by
          rw [hq_def, add_sub_cancel_left, hB_diag]
        change (extChartAt I (α_T i)).symm (cT i + b₀.equivFunL.symm
          (fun j ↦ (r / (τ' * w_T i j)) * b₀.equivFun (q - cT i) j)) =
          (extChartAt I (α_T i)).symm (cT i + B i (p₁ - cS i))
        rw [hq_sub, hp₁_sub, hB_diag]
        refine congrArg (extChartAt I (α_T i)).symm (congrArg (cT i + ·)
          (congrArg b₀.equivFunL.symm (funext fun j ↦ ?_)))
        rw [hev_symm]; have := (hwT i j).ne'; have := (hwS i j).ne'; have := hτ'0.ne'; field_simp
      have hΦ_eq : Φ ((extChartAt I (α_S i)).symm p) = (extChartAt I (α_T i)).symm q := by
        change ΨT.symm (Φ₁ (ΨS ((extChartAt I (α_S i)).symm p))) = _
        rw [hΨS_eq, hΦ₁_symm]; exact ΨT.symm_apply_eq.2 hΨT_q.symm
      have hqt : q ∈ (extChartAt I (α_T i)).target := interior_subset
        (hyT_t i (closedCoordBox_mono b₀ (cT i) (fun j ↦ (haT_lt i j).le) hq_box))
      exact ⟨hΦ_eq, hq_box, by rw [hΦ_eq, (extChartAt I (α_T i)).right_inv hqt]⟩
    refine ⟨Φ, hΦo, fun i ↦ ?_, fun i x hx ↦ ?_⟩
    · ext y; constructor
      · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
        have hp' : p ∈ closedCoordBox b₀ (cS i) (fun j ↦ τ' * w_S i j) :=
          closedCoordBox_mono b₀ (cS i)
            (fun j ↦ mul_le_mul_of_nonneg_right hτ_lt'.le (hwS i j).le) hp
        refine ⟨cT i + D_aff i (p - cS i), ?_, (hΦ_aff i hp').1.symm⟩
        change cT i + B i (b₀.equivFunL.symm (fun j ↦ (w_T i j / w_S i j) *
          b₀.equivFun (p - cS i) j)) ∈ _
        rw [mem_closedCoordBox_iff, add_sub_cancel_left, hB_diag]; intro j
        rw [hev_symm, abs_mul, abs_of_pos (div_pos (hwT i j) (hwS i j))]
        have hBp := hB_box i (fun j ↦ τ * w_S i j) (v := p - cS i)
          (fun m ↦ by simpa [cS] using hp m)
        exact (mul_le_mul_of_nonneg_left (by simpa using hBp j)
          (div_nonneg (hwT i j).le (hwS i j).le)).trans_eq (by field_simp [(hwS i j).ne'])
      · rintro ⟨q, hq, rfl⟩
        let p : E := cS i + B i (b₀.equivFunL.symm
          (fun j ↦ (w_S i j / w_T i j) * b₀.equivFun (q - cT i) j))
        have hp_box : p ∈ closedCoordBox b₀ (cS i) (fun j ↦ τ * w_S i j) := by
          rw [mem_closedCoordBox_iff, show p - cS i = B i (b₀.equivFunL.symm
            (fun j ↦ (w_S i j / w_T i j) * b₀.equivFun (q - cT i) j)) from
            add_sub_cancel_left _ _, hB_diag]
          intro j; rw [hev_symm, abs_mul, abs_of_pos (div_pos (hwS i j) (hwT i j))]
          have hBq := hB_box i (fun j ↦ τ * w_T i j) (v := q - cT i)
            (fun m ↦ by simpa [cT] using hq m)
          exact (mul_le_mul_of_nonneg_left (by simpa using hBq j)
            (div_nonneg (hwS i j).le (hwT i j).le)).trans_eq (by field_simp [(hwT i j).ne'])
        have hp' : p ∈ closedCoordBox b₀ (cS i) (fun j ↦ τ' * w_S i j) :=
          closedCoordBox_mono b₀ (cS i)
            (fun j ↦ mul_le_mul_of_nonneg_right hτ_lt'.le (hwS i j).le) hp_box
        refine ⟨(extChartAt I (α_S i)).symm p, ⟨p, hp_box, rfl⟩, ?_⟩
        rw [(hΦ_aff i hp').1]; congr 1
        have hp_sub : p - cS i = B i (b₀.equivFunL.symm
            (fun j ↦ (w_S i j / w_T i j) * b₀.equivFun (q - cT i) j)) := add_sub_cancel_left _ _
        change cT i + B i (b₀.equivFunL.symm
          (fun j ↦ (w_T i j / w_S i j) * b₀.equivFun (p - cS i) j)) = q
        rw [hp_sub, hB_diag, hB_idem]
        have heq_sub : b₀.equivFunL.symm (fun j ↦ (w_T i j / w_S i j) * b₀.equivFun
            (b₀.equivFunL.symm (fun k ↦ (w_S i k / w_T i k) * b₀.equivFun (q - cT i) k)) j) =
            q - cT i := by
          apply b₀.equivFun.injective; ext j; rw [hev_symm, hev_symm]
          field_simp [(hwS i j).ne', (hwT i j).ne']
        rw [heq_sub, add_sub_cancel]
    · obtain ⟨p, hp, rfl⟩ := hx
      have hopen_sub : coordBox b₀ (cS i) (fun j ↦ τ' * w_S i j) ⊆
          interior (extChartAt I (α_S i)).target := fun q hq ↦
        hxS_t i (closedCoordBox_mono b₀ (cS i) (fun j ↦ (haS_lt i j).le)
          (coordBox_subset_closedCoordBox _ _ _ hq))
      obtain ⟨r_p, hr_p, hr_p_sub⟩ := Metric.isOpen_iff.1 (isOpen_coordBox b₀ (cS i)
        (fun j ↦ τ' * w_S i j)) p fun j ↦ (hp j).trans_lt (mul_lt_mul_of_pos_right hτ_lt'
          (hwS i j))
      have haff_p : ∀ q ∈ ball p r_p,
          extChartAt I (α_T i) (Φ ((extChartAt I (α_S i)).symm q)) =
            (cT i + D_aff i (p - cS i)) + D_aff i (q - p) := fun q hq ↦ by
        rw [(hΦ_aff i (coordBox_subset_closedCoordBox _ _ _ (hr_p_sub hq))).2.2,
          show q - cS i = (p - cS i) + (q - p) by abel, map_add]; abel
      have hx_int : (extChartAt I (α_S i)).symm p ∈ I.interior M := hS_int i ⟨p,
        closedCoordBox_mono b₀ (cS i) (fun j ↦ (mul_le_mul_of_nonneg_right hτ_lt'.le
          (hwS i j).le).trans (haS_lt i j).le) hp, rfl⟩
      have hp' : p ∈ closedCoordBox b₀ (cS i) (fun j ↦ τ' * w_S i j) :=
        closedCoordBox_mono b₀ (cS i)
          (fun j ↦ mul_le_mul_of_nonneg_right hτ_lt'.le (hwS i j).le) hp
      have hΦx_T : Φ ((extChartAt I (α_S i)).symm p) ∈ T i :=
        ⟨cT i + D_aff i (p - cS i), closedCoordBox_mono b₀ (cT i) (fun j ↦ (haT_lt i j).le)
          (hΦ_aff i hp').2.1, (hΦ_aff i hp').1.symm⟩
      have hΦx_src' : Φ ((extChartAt I (α_S i)).symm p) ∈ (chartAt H (α_T i)).source := by
        obtain ⟨q, hq, hqe⟩ := hΦx_T; rw [← hqe, ← extChartAt_source (I := I)]
        exact (extChartAt I (α_T i)).map_target (interior_subset (hyT_t i hq))
      have hjac := _root_.Manifold.jacobian_ofDiffeomorph_eq_of_affine Φ hΦo (D_aff i)
        (mem_ball_self hr_p) (hr_p_sub.trans hopen_sub) haff_p hx_int (hT_int i hΦx_T) hΦx_src'
      have hdet_D : |(D_aff i).det| = (∏ j, w_T i j) / (∏ j, w_S i j) := by
        have hS_mat : LinearMap.toMatrix b₀ b₀ (S_diag i).toLinearMap =
            Matrix.diagonal (fun j ↦ w_T i j / w_S i j) := by
          ext r s; simp only [LinearMap.toMatrix_apply, S_diag, ContinuousLinearMap.coe_comp,
            ContinuousLinearMap.coe_coe, Function.comp_apply, Matrix.diagonal_apply]
          change b₀.equivFunL (b₀.equivFunL.symm (fun k ↦ (w_T i k / w_S i k) *
            b₀.equivFun (b₀ s) k)) r = _
          rw [b₀.equivFunL.apply_symm_apply, Module.Basis.equivFun_self]
          by_cases hrs : r = s <;> simp [hrs, eq_comm]
        have hB_det : |(B i).toLinearMap.det| = 1 := by
          change |((chartAlignCLE o (α_T i) (Φ₀ (x_S i)) : E ≃L[ℝ] E).toLinearMap.comp
            (chartAlignCLE o (α_S i) (x_S i) : E ≃L[ℝ] E).toLinearMap).det| = 1
          rw [LinearMap.det_comp, abs_mul, abs_det_chartAlignCLE, abs_det_chartAlignCLE, mul_one]
        change |((B i).toLinearMap.comp (S_diag i).toLinearMap).det| = _
        rw [LinearMap.det_comp, abs_mul, hB_det, one_mul, ← ContinuousLinearMap.det,
          ContinuousLinearMap.det, ← LinearMap.det_toMatrix b₀, hS_mat, Matrix.det_diagonal,
          Finset.prod_div_distrib, abs_of_pos (div_pos (Finset.prod_pos fun j _ ↦ hwT i j)
            (Finset.prod_pos fun j _ ↦ hwS i j))]
      rwa [hdet_D, mul_div_assoc] at hjac

end MultiBoxMatching

end Diffeomorph
