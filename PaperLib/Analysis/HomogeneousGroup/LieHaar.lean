module

public import PaperLib.Analysis.HomogeneousGroup.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Automatic Haar Bi-Invariance on $C^1$ Homogeneous Lie Groups

In Folland–Stein's definition of a homogeneous Lie group, $G$ is a Lie group globally identified
with $\mathbb{R}^n$ ($1 \mapsto 0$) and equipped with positive-weight coordinatewise dilations
$\delta_r(x_1, \dots, x_n) = (r^{d_1} x_1, \dots, r^{d_n} x_n)$ ($d_i > 0$) that are group
automorphisms for all $r > 0$. A foundational consequence is that **bi-invariance of coordinate
Lebesgue measure does not need to be assumed**: because $\delta_{r^{-1}} \circ L_{\delta_r(a)} \circ
\delta_r = L_a$ has identical Jacobian determinant to $L_{\delta_r(a)}$ at $\delta_r(x)$, sending
$r \to 0^+$ forces $\det D L_a(x) = \det D L_0(0) = \det(\mathrm{id}) = 1$ everywhere (and
symmetrically $\det D R_a(x) = 1$).

This module proves this automatic Jacobian identity and provides ergonomic constructors
`HomogeneousGroup.ofContDiffMul` and `SmoothHomogeneousGroup.ofContDiff` requiring zero manual
Haar-invariance proofs, together with positive Heisenberg/Euclidean instantiations and an explicit
sharpness counterexample on the smooth real $a x + b$ affine group law showing that without
positive-weight dilation automorphisms, coordinate Lebesgue measure fails left-invariance.

## Main declarations

- `HomogeneousGroup.det_fderiv_slice_eq_one_of_dilation`: Fréchet Jacobian determinant identity
  $\det D_2 m(a, x) = 1$ for any $C^1$ map $m : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}^n$
  satisfying $m(0, y) = y$ and positive-weight dilation equivariance.
- `HomogeneousGroup.isMulLeftInvariant_map_coords_symm_volume_of_contDiff`,
  `HomogeneousGroup.isMulRightInvariant_map_coords_symm_volume_of_contDiff`: automatic left- and
  right-invariance of `Measure.map coords.symm volume` for $C^1$ coordinate multiplication.
- `HomogeneousGroup.ofContDiffMul`, `SmoothHomogeneousGroup.ofContDiff`: constructors building
  `HomogeneousGroup G` and `SmoothHomogeneousGroup G` without assuming Haar invariance.
- `HomogeneousGroup.smoothHomogeneousGroupHeisenberg_ofContDiff`: positive `[Nontrivial]` witness
  constructing `SmoothHomogeneousGroup (TauCeti.HeisenbergGroup ℝ)` purely from polynomial
  smoothness and Carnot dilation automorphisms.
- `HomogeneousGroup.affineCoordMul`, `HomogeneousGroup.contDiff_affineCoordMul`,
  `HomogeneousGroup.map_affineCoordMul_left_ne_volume`: sharpness counterexample showing that the
  smooth non-unimodular $a x + b$ multiplication on $\mathbb{R}^2$ does not preserve Lebesgue
  measure under left translation.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace HomogeneousGroup

section JacobianScaling

private noncomputable def coordAnisoDilation {d : ℕ} (w : Fin d → ℝ) (r : ℝ)
    (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ r ^ w i * u i

private noncomputable def coordAnisoCLM {d : ℕ} (w : Fin d → ℝ) (r : ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := coordAnisoDilation w r
      map_add' u v := by ext i; simp [coordAnisoDilation, mul_add]
      map_smul' c u := by ext i; simp [coordAnisoDilation, mul_left_comm] }

private lemma coordAnisoDilation_inv_apply_self {d : ℕ} (w : Fin d → ℝ) {r : ℝ} (hr : 0 < r)
    (u : Fin d → ℝ) :
    coordAnisoDilation w r⁻¹ (coordAnisoDilation w r u) = u := by
  ext i
  simp [coordAnisoDilation, ← mul_assoc, ← Real.mul_rpow (inv_pos.mpr hr).le hr.le,
    inv_mul_cancel₀ hr.ne']

private lemma det_coordAnisoCLM_inv_mul {d : ℕ} (w : Fin d → ℝ) {r : ℝ} (hr : 0 < r)
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    ((coordAnisoCLM w r⁻¹).comp (L.comp (coordAnisoCLM w r))).toLinearMap.det =
      L.toLinearMap.det := by
  have hcancel : ((coordAnisoCLM w r⁻¹).comp (coordAnisoCLM w r)).toLinearMap = LinearMap.id :=
    LinearMap.ext fun u ↦ coordAnisoDilation_inv_apply_self w hr u
  calc ((coordAnisoCLM w r⁻¹).comp (L.comp (coordAnisoCLM w r))).toLinearMap.det
    _ = (coordAnisoCLM w r⁻¹).toLinearMap.det *
          (L.toLinearMap.det * (coordAnisoCLM w r).toLinearMap.det) := by
        change ((coordAnisoCLM w r⁻¹).toLinearMap.comp
          (L.toLinearMap.comp (coordAnisoCLM w r).toLinearMap)).det = _
        rw [LinearMap.det_comp, LinearMap.det_comp]
    _ = ((coordAnisoCLM w r⁻¹).toLinearMap.det * (coordAnisoCLM w r).toLinearMap.det) *
          L.toLinearMap.det := by ring
    _ = ((coordAnisoCLM w r⁻¹).comp (coordAnisoCLM w r)).toLinearMap.det * L.toLinearMap.det := by
        rw [← LinearMap.det_comp]; rfl
    _ = L.toLinearMap.det := by rw [hcancel, LinearMap.det_id, one_mul]

private lemma fderiv_slice_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : E × E → E} (hm : Differentiable ℝ m) (z u : E) :
    fderiv ℝ (fun y ↦ m (z, y)) u =
      (fderiv ℝ m (z, u)).comp (ContinuousLinearMap.inr ℝ E E) := by
  have hprod : HasFDerivAt (fun y : E ↦ (z, y)) (ContinuousLinearMap.inr ℝ E E) u :=
    ((hasFDerivAt_const z u).prodMk (hasFDerivAt_id u)).congr_fderiv (by ext x <;> simp)
  exact (hm.differentiableAt.hasFDerivAt.comp u hprod).fderiv

/-- **Anisotropic scaling Jacobian identity**: if $m : \mathbb{R}^d \times \mathbb{R}^d \to
\mathbb{R}^d$ is $C^1$, satisfies $m(0, y) = y$, and is equivariant under positive coordinatewise
dilations $u_i \mapsto r^{w_i} u_i$ with $w_i > 0$, then $\det D_2 m(a, x) = 1$ for all
$a, x \in \mathbb{R}^d$. -/
theorem det_fderiv_slice_eq_one_of_dilation {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    {m : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ)} (hm : ContDiff ℝ 1 m)
    (hm_zero : ∀ y, m (0, y) = y)
    (hm_dil : ∀ {r : ℝ}, 0 < r → ∀ a y,
      (fun i ↦ r⁻¹ ^ w i * m (fun i ↦ r ^ w i * a i, fun i ↦ r ^ w i * y i) i) = m (a, y))
    (a x : Fin d → ℝ) :
    (fderiv ℝ (fun y ↦ m (a, y)) x).toLinearMap.det = 1 := by
  have hdiff : Differentiable ℝ m := hm.differentiable one_ne_zero
  have hscale : ∀ {r : ℝ}, 0 < r → (fderiv ℝ (fun y ↦ m (a, y)) x).toLinearMap.det =
      (fderiv ℝ (fun u ↦ m (coordAnisoDilation w r a, u))
        (coordAnisoDilation w r x)).toLinearMap.det := by
    intro r hr
    have hfun : (fun y ↦ m (a, y)) =
        ⇑(coordAnisoCLM w r⁻¹) ∘ (fun u ↦ m (coordAnisoDilation w r a, u)) ∘ ⇑(coordAnisoCLM w r) :=
      funext fun y ↦ (hm_dil hr a y).symm
    have h2 : HasFDerivAt (fun u ↦ m (coordAnisoDilation w r a, u))
        (fderiv ℝ (fun u ↦ m (coordAnisoDilation w r a, u)) (coordAnisoCLM w r x))
        (coordAnisoCLM w r x) :=
      (hdiff.comp ((differentiable_const _).prodMk differentiable_id)).differentiableAt.hasFDerivAt
    have h3 := (coordAnisoCLM w r⁻¹).hasFDerivAt.comp x (h2.comp x (coordAnisoCLM w r).hasFDerivAt)
    rw [hfun, h3.fderiv, det_coordAnisoCLM_inv_mul w hr]
    rfl
  have hdil_cont (z : Fin d → ℝ) : Continuous (fun r : ℝ ↦ coordAnisoDilation w r z) :=
    continuous_pi fun i ↦ (continuous_id.rpow_const fun _ ↦ Or.inr (hw i).le).mul continuous_const
  let γ : ℝ → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun r ↦ (coordAnisoDilation w r a, coordAnisoDilation w r x)
  have hγ_cont : Continuous γ := (hdil_cont a).prodMk (hdil_cont x)
  have hγ0 : γ 0 = (0, 0) := by
    ext i <;> simp [γ, coordAnisoDilation, Real.zero_rpow (hw i).ne']
  let L : ℝ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    fun r ↦ (fderiv ℝ m (γ r)).comp (ContinuousLinearMap.inr ℝ _ _)
  have hL_cont : Continuous L :=
    ((hm.continuous_fderiv one_ne_zero).comp hγ_cont).clm_comp continuous_const
  have hdet_cont : Continuous (fun r : ℝ ↦ (L r).toLinearMap.det) := by
    classical
    have heq : (fun r : ℝ ↦ (L r).toLinearMap.det) = fun r : ℝ ↦
        ((L r).toLinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))).det :=
      funext fun _ ↦ (LinearMap.det_toMatrix _ _).symm
    rw [heq]
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    have h1 : Continuous (fun r : ℝ ↦ (L r) (Pi.single j 1)) :=
      hL_cont.clm_apply continuous_const
    have h2 : Continuous (fun r : ℝ ↦ (L r) (Pi.single j 1) i) := (continuous_apply i).comp h1
    simpa [LinearMap.toMatrix_apply] using h2
  have hL0 : (L 0).toLinearMap.det = 1 := by
    have hslice0 : fderiv ℝ (fun y ↦ m (0, y)) 0 = L 0 := by
      simpa [L, hγ0] using fderiv_slice_snd hdiff 0 0
    rw [← hslice0, show (fun y ↦ m (0, y)) = id from funext hm_zero, fderiv_id]
    exact LinearMap.det_id
  have htend1 : Tendsto (fun r : ℝ ↦ (L r).toLinearMap.det) (𝓝[>] 0) (𝓝 1) :=
    hL0 ▸ hdet_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend2 : Tendsto (fun r : ℝ ↦ (L r).toLinearMap.det) (𝓝[>] 0)
      (𝓝 ((fderiv ℝ (fun y ↦ m (a, y)) x).toLinearMap.det)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [hscale hr, fderiv_slice_snd hdiff]
  exact tendsto_nhds_unique htend2 htend1

private lemma map_volume_eq_self_of_det_one {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf_diff : Differentiable ℝ f) (hf_inj : Function.Injective f) (hf_surj : Function.Surjective f)
    (hdet : ∀ x, (fderiv ℝ f x).toLinearMap.det = 1) :
    Measure.map f volume = (volume : Measure (Fin d → ℝ)) := by
  ext s hs
  have hmeas : Measurable f := hf_diff.continuous.measurable
  rw [Measure.map_apply hmeas hs, ← setLIntegral_one (f ⁻¹' s), ← setLIntegral_one s]
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs.preimage hmeas)
    (fun x _ ↦ hf_diff.differentiableAt.hasFDerivAt.hasFDerivWithinAt) hf_inj.injOn
    (fun _ : Fin d → ℝ ↦ (1 : ENNReal))
  rw [hf_surj.image_preimage s] at hjac
  rw [hjac]
  exact setLIntegral_congr_fun (hs.preimage hmeas) fun x _ ↦ by simp [hdet x]

private lemma map_coordSlice_volume_eq_self {G : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (coords : G ≃ₜ (Fin d → ℝ))
    (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) (op : G → G) (hop_bij : Function.Bijective op)
    (m : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ))
    (hm : ContDiff ℝ 1 m) (hm_zero : ∀ y, m (0, y) = y)
    (hm_dil : ∀ {r : ℝ}, 0 < r → ∀ a y,
      (fun i ↦ r⁻¹ ^ w i * m (fun i ↦ r ^ w i * a i, fun i ↦ r ^ w i * y i) i) = m (a, y))
    (a : Fin d → ℝ) (hop : ∀ x, coords (op x) = m (a, coords x)) :
    Measure.map op (Measure.map coords.symm volume) = Measure.map coords.symm volume := by
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun y ↦ m (a, y)
  have hf_diff : Differentiable ℝ f :=
    (hm.differentiable one_ne_zero).comp ((differentiable_const _).prodMk differentiable_id)
  have hf_eq : f = ⇑coords ∘ op ∘ ⇑coords.symm := funext fun y ↦ by simp [f, hop]
  have hf_bij : Function.Bijective f :=
    hf_eq ▸ coords.bijective.comp (hop_bij.comp coords.symm.bijective)
  have hop_cont : Continuous op := by
    have : op = fun x ↦ coords.symm (f (coords x)) :=
      funext fun x ↦ by dsimp only [f]; rw [← hop x, coords.symm_apply_apply]
    exact this ▸ coords.symm.continuous.comp (hf_diff.continuous.comp coords.continuous)
  have hmap_vol : Measure.map f volume = volume :=
    map_volume_eq_self_of_det_one hf_diff hf_bij.1 hf_bij.2
      (det_fderiv_slice_eq_one_of_dilation w hw hm hm_zero hm_dil a)
  rw [Measure.map_map hop_cont.measurable coords.symm.continuous.measurable]
  have hcomp : op ∘ ⇑coords.symm = ⇑coords.symm ∘ f := funext fun y ↦ by simp [hf_eq]
  rw [hcomp, ← Measure.map_map coords.symm.continuous.measurable hf_diff.continuous.measurable,
    hmap_vol]

/-- **Automatic left-invariance of coordinate Lebesgue measure**: for any topological group $G$
with global coordinate homeomorphism `coords : G ≃ₜ (Fin dim → ℝ)` sending `1 ↦ 0`, positive
dilation weights `weights`, positive dilation automorphisms, and $C^1$ coordinate multiplication,
`Measure.map coords.symm volume` is automatically left-invariant. -/
theorem isMulLeftInvariant_map_coords_symm_volume_of_contDiff
    {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (dim : ℕ) (coords : G ≃ₜ (Fin dim → ℝ)) (coords_one : coords 1 = 0)
    (weights : Fin dim → ℝ) (weights_pos : ∀ i, 0 < weights i)
    (dilation_mul_raw : ∀ {r : ℝ}, 0 < r → ∀ x y : G,
      coords.symm (fun i ↦ r ^ weights i * coords x i) *
        coords.symm (fun i ↦ r ^ weights i * coords y i) =
      coords.symm (fun i ↦ r ^ weights i * coords (x * y) i))
    (hmul : ContDiff ℝ 1 (fun p : (Fin dim → ℝ) × (Fin dim → ℝ) ↦
      coords (coords.symm p.1 * coords.symm p.2))) :
    (Measure.map coords.symm volume).IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    have hzero : coords.symm 0 = (1 : G) := coords.injective (by simp [coords_one])
    refine map_coordSlice_volume_eq_self coords weights weights_pos (g * ·)
      (Equiv.mulLeft g).bijective
      (fun p ↦ coords (coords.symm p.1 * coords.symm p.2)) hmul
      (fun y ↦ by simp [hzero])
      (fun {r} hr a y ↦ ?_) (coords g) (fun x ↦ by simp)
    have h := congrArg coords (dilation_mul_raw hr (coords.symm a) (coords.symm y))
    simp only [Homeomorph.apply_symm_apply] at h
    ext i
    have hi := congrFun h i
    dsimp only at hi ⊢
    rw [hi, ← mul_assoc, ← Real.mul_rpow (inv_pos.mpr hr).le hr.le, inv_mul_cancel₀ hr.ne',
      Real.one_rpow, one_mul]

/-- **Automatic right-invariance of coordinate Lebesgue measure**: under the same $C^1$ and
positive-weight dilation automorphism hypotheses, `Measure.map coords.symm volume` is automatically
right-invariant (hence $G$ is unimodular). -/
theorem isMulRightInvariant_map_coords_symm_volume_of_contDiff
    {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (dim : ℕ) (coords : G ≃ₜ (Fin dim → ℝ)) (coords_one : coords 1 = 0)
    (weights : Fin dim → ℝ) (weights_pos : ∀ i, 0 < weights i)
    (dilation_mul_raw : ∀ {r : ℝ}, 0 < r → ∀ x y : G,
      coords.symm (fun i ↦ r ^ weights i * coords x i) *
        coords.symm (fun i ↦ r ^ weights i * coords y i) =
      coords.symm (fun i ↦ r ^ weights i * coords (x * y) i))
    (hmul : ContDiff ℝ 1 (fun p : (Fin dim → ℝ) × (Fin dim → ℝ) ↦
      coords (coords.symm p.1 * coords.symm p.2))) :
    (Measure.map coords.symm volume).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have hzero : coords.symm 0 = (1 : G) := coords.injective (by simp [coords_one])
    refine map_coordSlice_volume_eq_self coords weights weights_pos (· * g)
      (Equiv.mulRight g).bijective
      (fun p ↦ coords (coords.symm p.2 * coords.symm p.1))
      (hmul.comp (contDiff_snd.prodMk contDiff_fst))
      (fun y ↦ by simp [hzero])
      (fun {r} hr a y ↦ ?_) (coords g) (fun x ↦ by simp)
    have h := congrArg coords (dilation_mul_raw hr (coords.symm y) (coords.symm a))
    simp only [Homeomorph.apply_symm_apply] at h
    ext i
    have hi := congrFun h i
    dsimp only at hi ⊢
    rw [hi, ← mul_assoc, ← Real.mul_rpow (inv_pos.mpr hr).le hr.le, inv_mul_cancel₀ hr.ne',
      Real.one_rpow, one_mul]

/-- Construct a `HomogeneousGroup G` from global coordinates, positive-weight dilation
automorphisms, and $C^1$ coordinate multiplication — deriving left- and right-invariance of the
pushforward Lebesgue Haar measure automatically. -/
@[instance_reducible]
def ofContDiffMul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (dim : ℕ) (coords : G ≃ₜ (Fin dim → ℝ)) (coords_one : coords 1 = 0)
    (weights : Fin dim → ℝ) (weights_pos : ∀ i, 0 < weights i)
    (dilation_mul_raw : ∀ {r : ℝ}, 0 < r → ∀ x y : G,
      coords.symm (fun i ↦ r ^ weights i * coords x i) *
        coords.symm (fun i ↦ r ^ weights i * coords y i) =
      coords.symm (fun i ↦ r ^ weights i * coords (x * y) i))
    (contDiff_mul_coords : ContDiff ℝ 1 (fun p : (Fin dim → ℝ) × (Fin dim → ℝ) ↦
      coords (coords.symm p.1 * coords.symm p.2))) :
    HomogeneousGroup G where
  dim := dim
  coords := coords
  coords_one := coords_one
  weights := weights
  weights_pos := weights_pos
  dilation_mul_raw := dilation_mul_raw
  isLeftInvariant_haarMeasure := isMulLeftInvariant_map_coords_symm_volume_of_contDiff
    dim coords coords_one weights weights_pos dilation_mul_raw contDiff_mul_coords
  isRightInvariant_haarMeasure := isMulRightInvariant_map_coords_symm_volume_of_contDiff
    dim coords coords_one weights weights_pos dilation_mul_raw contDiff_mul_coords

end JacobianScaling

end HomogeneousGroup

namespace SmoothHomogeneousGroup

/-- Construct a `SmoothHomogeneousGroup G` from global coordinates, positive-weight dilation
automorphisms, and $C^\infty$ coordinate multiplication and inversion — deriving left- and
right-invariance of the pushforward Lebesgue Haar measure automatically. -/
@[instance_reducible]
def ofContDiff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (dim : ℕ) (coords : G ≃ₜ (Fin dim → ℝ)) (coords_one : coords 1 = 0)
    (weights : Fin dim → ℝ) (weights_pos : ∀ i, 0 < weights i)
    (dilation_mul_raw : ∀ {r : ℝ}, 0 < r → ∀ x y : G,
      coords.symm (fun i ↦ r ^ weights i * coords x i) *
        coords.symm (fun i ↦ r ^ weights i * coords y i) =
      coords.symm (fun i ↦ r ^ weights i * coords (x * y) i))
    (contDiff_mul_coords : ContDiff ℝ ⊤ (fun p : (Fin dim → ℝ) × (Fin dim → ℝ) ↦
      coords (coords.symm p.1 * coords.symm p.2)))
    (contDiff_inv_coords : ContDiff ℝ ⊤ (fun u : Fin dim → ℝ ↦ coords (coords.symm u)⁻¹)) :
    SmoothHomogeneousGroup G where
  toHomogeneousGroup := HomogeneousGroup.ofContDiffMul dim coords coords_one weights weights_pos
    dilation_mul_raw (contDiff_mul_coords.of_le le_top)
  contDiff_mul_coords := contDiff_mul_coords
  contDiff_inv_coords := contDiff_inv_coords

end SmoothHomogeneousGroup

namespace HomogeneousGroup

section Witnesses

/-- Positive `[Nontrivial]` witness: `SmoothHomogeneousGroup.ofContDiff` constructs the smooth
homogeneous group structure on the non-abelian Heisenberg group `TauCeti.HeisenbergGroup ℝ` directly
from polynomial smoothness and Carnot dilations `(1, 1, 2)` without assuming Haar invariance, and
agrees definitionally with `instSmoothHomogeneousGroupHeisenberg`. -/
theorem smoothHomogeneousGroupHeisenberg_ofContDiff :
    SmoothHomogeneousGroup.ofContDiff 3 heisenbergCoords
      (by ext i; fin_cases i <;> rfl) ![1, 1, 2]
      (fun i ↦ by fin_cases i <;> norm_num)
      instSmoothHomogeneousGroupHeisenberg.dilation_mul_raw
      instSmoothHomogeneousGroupHeisenberg.contDiff_mul_coords
      instSmoothHomogeneousGroupHeisenberg.contDiff_inv_coords =
    instSmoothHomogeneousGroupHeisenberg := by
  rfl

/-- Coordinate multiplication `(u₁, u₂) ⋆ (v₁, v₂) = (u₁ + v₁, e^{u₁} v₂ + u₂)` of the real
non-unimodular $a x + b$ affine group $\mathrm{Aff}_+(\mathbb{R}) \simeq \mathbb{R}^2$. -/
noncomputable def affineCoordMul (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![p.1 0 + p.2 0, Real.exp (p.1 0) * p.2 1 + p.1 1]

@[simp, grind =]
theorem affineCoordMul_zero_left (y : Fin 2 → ℝ) : affineCoordMul (0, y) = y := by
  ext i; fin_cases i <;> simp [affineCoordMul]

@[simp, grind =]
theorem affineCoordMul_zero_right (x : Fin 2 → ℝ) : affineCoordMul (x, 0) = x := by
  ext i; fin_cases i <;> simp [affineCoordMul]

/-- Associativity of `affineCoordMul` on `Fin 2 → ℝ`. -/
theorem affineCoordMul_assoc (a b c : Fin 2 → ℝ) :
    affineCoordMul (affineCoordMul (a, b), c) = affineCoordMul (a, affineCoordMul (b, c)) := by
  ext i; fin_cases i
  · simp [affineCoordMul, add_assoc]
  · simp [affineCoordMul, Real.exp_add]
    ring

/-- Smoothness ($C^\infty$) of `affineCoordMul` on `(Fin 2 → ℝ) × (Fin 2 → ℝ)`. -/
theorem contDiff_affineCoordMul : ContDiff ℝ ⊤ affineCoordMul := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have h01 : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp contDiff_fst
  have h02 : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp contDiff_snd
  have h11 : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp contDiff_fst
  have h12 : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp contDiff_snd
  fin_cases i
  · exact h01.add h02
  · exact (h01.exp.mul h12).add h11

/-- **Sharpness of dilation automorphisms**: although `affineCoordMul` is a $C^\infty$ associative
group law on `Fin 2 → ℝ` with identity `0`, left translation by `![1, 0]` does NOT preserve
two-dimensional Lebesgue measure `volume` (scaling areas by $e^{-1} \ne 1$), showing that the
positive-weight dilation automorphism hypothesis in
`isMulLeftInvariant_map_coords_symm_volume_of_contDiff` cannot be omitted. -/
theorem map_affineCoordMul_left_ne_volume :
    Measure.map (fun y : Fin 2 → ℝ ↦ affineCoordMul (![1, 0], y)) volume ≠
      (volume : Measure (Fin 2 → ℝ)) := by
  intro hmap
  let Q : Set (Fin 2 → ℝ) := Set.pi Set.univ ![Ioo (1 : ℝ) 2, Ioo (0 : ℝ) 1]
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun i ↦ by
    fin_cases i <;> exact measurableSet_Ioo
  have hmeas_L : Measurable (fun y : Fin 2 → ℝ ↦ affineCoordMul (![1, 0], y)) :=
    (contDiff_affineCoordMul.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hpre : (fun y : Fin 2 → ℝ ↦ affineCoordMul (![1, 0], y)) ⁻¹' Q =
      Set.pi Set.univ ![Ioo (0 : ℝ) 1, Ioo (0 : ℝ) (Real.exp (-1))] := by
    ext y
    simp only [Q, mem_preimage, mem_univ_pi, Fin.forall_fin_two, affineCoordMul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo, add_zero]
    constructor
    · rintro ⟨⟨h0a, h0b⟩, h1a, h1b⟩
      have hexp : 0 < Real.exp 1 := Real.exp_pos 1
      refine ⟨⟨by linarith, by linarith⟩,
        (pos_iff_pos_of_mul_pos (by simpa using h1a)).mp hexp, ?_⟩
      rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀' hexp]
      linarith
    · rintro ⟨⟨h0a, h0b⟩, h1a, h1b⟩
      have hexp : 0 < Real.exp 1 := Real.exp_pos 1
      rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀' hexp] at h1b
      exact ⟨⟨by linarith, by linarith⟩, mul_pos hexp h1a, h1b⟩
  have hval := congrArg (fun μ : Measure (Fin 2 → ℝ) ↦ μ Q) hmap
  rw [Measure.map_apply hmeas_L hQ_meas, hpre, volume_pi_pi, volume_pi_pi] at hval
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.volume_Ioo, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    at hval
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlt : ENNReal.ofReal (Real.exp (-1)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hexp_lt
  exact hlt.ne hval

end Witnesses

end HomogeneousGroup
