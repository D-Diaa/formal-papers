module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Parabolic Aleksandrov–Bakelman–Pucci–Krylov–Tso Maximum Principle

This module proves the parabolic Aleksandrov–Bakelman–Pucci (Tso) maximum principle in measure form
on space-time cylinders `ball c R ×ˢ Ioo t₀ t₁` in `EuclideanSpace ℝ (Fin n) × ℝ` (`0 < n`):

1. **Parabolic upper contact set** (`TauCeti.PDE.qbParUpContactSet`): causal upper-support
   points in `ball c R ×ˢ Ioo t₀ t₁` where `u > 0`.
2. **Tso normal map and Jacobian determinant** (`TauCeti.PDE.tsoNormalMap`): the map
   `Φ(y, s) = (∇_x u(y, s), u(y, s) - ⟪∇_x u(y, s), y - c⟫)` has block-triangular derivative
   yielding `det(DΦ(y, s)) = det(hessianOperator (u · s) y) * ∂_s u(y, s)`.
3. **First-hitting-time image inclusion and Parabolic ABP**
   (`TauCeti.PDE.ball_prod_Ioo_subset_image_tsoNormalMap`,
   `TauCeti.PDE.parabolic_abp_lintegral`): if `u ≤ 0` on the parabolic boundary of
   `closedBall c R ×ˢ Icc t₀ t₁`, `u` is continuous on the closed cylinder and `C²` on the open
   cylinder, and `∂_t u - ∑ a_{ij} D²_{ij} u ≤ f` on the parabolic upper contact set with
   `(lam, Lam)`-uniformly parabolic symmetric coefficients `a`, then for every
   `(x*, t*) ∈ ball c R ×ˢ Ioo t₀ t₁` with `0 < u x* t*`,
   `ENNReal.ofReal ((u x* t*)^(n+1) / (2 * (4 * R)^n)) * volume (ball 0 1) ≤`
   `∫⁻ z in Γ⁺, ENNReal.ofReal ((max (f z.1 z.2) 0)^(n+1) / (n^n * lam^n))`.

## References

* K. Tso, *On an Aleksandrov–Bakel'man type maximum principle for second-order parabolic equations*,
  Comm. Partial Differential Equations **10** (1985), 543–553.
* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Comm. Pure Appl.
  Math. **45** (1992), 27–76.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function InnerProductSpace Matrix Metric MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

variable {n : ℕ}

/-! ### Uniformly parabolic matrix determinant lower bound -/

section MatrixDet

/-- A symmetric real matrix is Hermitian. -/
private theorem isHermitian_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose] using congrFun (congrFun hA i) j

/-- A symmetric `(lam, Lam)`-uniformly parabolic `n × n` matrix is positive definite. -/
theorem IsUniformlyParabolicMatrix.posDef {lam Lam : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUniformlyParabolicMatrix lam Lam A) : A.PosDef := by
  obtain ⟨hlam, -, hsymm, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_isSymm hsymm, fun x hx ↦ ?_⟩
  let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hξ : ξ ≠ 0 := fun h ↦ hx (by simpa [ξ] using congrArg WithLp.ofLp h)
  have hlow := (hquad ξ).1
  have hdot : ∑ i, ∑ j, A i j * ξ i * ξ j = star x ⬝ᵥ (A *ᵥ x) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, ξ]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot] at hlow
  exact lt_of_lt_of_le (mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hξ))) hlow

/-- The determinant of a `(lam, Lam)`-uniformly parabolic `n × n` matrix is at least `lam ^ n`. -/
theorem IsUniformlyParabolicMatrix.pow_le_det {lam Lam : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUniformlyParabolicMatrix lam Lam A) : lam ^ n ≤ A.det := by
  obtain ⟨hlam, -, hsymm, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  have hH : A.IsHermitian := isHermitian_of_isSymm hsymm
  have hdet : A.det = ∏ i : Fin n, hH.eigenvalues i := by
    simpa using hH.det_eq_prod_eigenvalues
  rw [hdet]
  have hcard : lam ^ n = ∏ _i : Fin n, lam := by simp
  rw [hcard]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), lam ≤ hH.eigenvalues i := fun i _ ↦ by
    let v : EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hlow := (hquad v).1
    rw [hv_norm, one_pow, mul_one] at hlow
    have heig : A *ᵥ v.ofLp = hH.eigenvalues i • v.ofLp := by
      simpa [v] using hH.mulVec_eigenvectorBasis i
    have hquad_eq : ∑ r, ∑ c, A r c * v r * v c = hH.eigenvalues i := by
      have h1 : ∑ r, ∑ c, A r c * v r * v c = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      rw [h1, heig, dotProduct_smul, smul_eq_mul]
      have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have hsq : ‖v‖ ^ 2 = ∑ r : Fin n, (v r) ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq]
        rw [hv_norm, one_pow] at hsq
        simpa [dotProduct, sq] using hsq.symm
      rw [hvv, mul_one]
    linarith
  exact Finset.prod_le_prod₀ (fun _ _ ↦ hlam.le) hle

end MatrixDet

/-! ### Parabolic upper contact set and Tso normal map -/

section ContactAndTso

/-- The parabolic upper contact set of `u` on `ball c R ×ˢ Ioo t₀ t₁`: points `(y, s)` in the
open cylinder with `u y s > 0` admitting a spatial slope `p` supporting `u` from above on all
earlier times `ball c R ×ˢ Ioo t₀ s`. -/
def qbParUpContactSet (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (R t₀ t₁ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {z | z.1 ∈ ball c R ∧ z.2 ∈ Ioo t₀ t₁ ∧ 0 < u z.1 z.2 ∧
    ∃ p : EuclideanSpace ℝ (Fin n), ∀ x ∈ ball c R, ∀ τ ∈ Ioo t₀ z.2,
      u x τ ≤ u z.1 z.2 + ⟪p, x - z.1⟫}

@[simp]
theorem qb_mem_parUpContactSet {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {R t₀ t₁ : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ} :
    z ∈ qbParUpContactSet u c R t₀ t₁ ↔
      z.1 ∈ ball c R ∧ z.2 ∈ Ioo t₀ t₁ ∧ 0 < u z.1 z.2 ∧
        ∃ p : EuclideanSpace ℝ (Fin n), ∀ x ∈ ball c R, ∀ τ ∈ Ioo t₀ z.2,
          u x τ ≤ u z.1 z.2 + ⟪p, x - z.1⟫ := by
  rw [qbParUpContactSet]
  rfl

/-- The Tso normal map `(y, s) ↦ (∇_x u(y, s), u(y, s) - ⟪∇_x u(y, s), y - c⟫)` centered at `c`. -/
def tsoNormalMap (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  (∇ (fun x ↦ u x z.2) z.1, u z.1 z.2 - ⟪∇ (fun x ↦ u x z.2) z.1, z.1 - c⟫)

@[simp]
theorem tsoNormalMap_apply (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (c y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    tsoNormalMap u c (y, s) =
      (∇ (fun x ↦ u x s) y, u y s - ⟪∇ (fun x ↦ u x s) y, y - c⟫) := by
  rw [tsoNormalMap]

private theorem continuousAt_slice_time {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (h : ContinuousAt (uncurry u) (x, s)) :
    ContinuousAt (fun r ↦ u x r) s := by
  have heq : (fun r ↦ u x r) = uncurry u ∘ fun r ↦ (x, r) := rfl
  rw [heq]
  exact h.comp (continuousAt_const.prodMk continuousAt_id)

private theorem contDiffAt_slice_space {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {m : WithTop ℕ∞} {y : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (h : ContDiffAt ℝ m (uncurry u) (y, s)) :
    ContDiffAt ℝ m (fun x ↦ u x s) y := by
  have heq : (fun x ↦ u x s) = uncurry u ∘ fun x ↦ (x, s) := rfl
  rw [heq]
  exact h.comp y (contDiffAt_id.prodMk contDiffAt_const)

/-- By continuity of `u` on `ball c R ×ˢ Ioo t₀ t₁`, a causal upper-support inequality on
`Ioo t₀ s` extends to `Ioc t₀ s` (including the current time slice `τ = s`). -/
theorem parabolicUpperContactSet_le_Ioc {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c y : EuclideanSpace ℝ (Fin n)} {R t₀ t₁ s : ℝ}
    (hcont : ContinuousOn (uncurry u) (ball c R ×ˢ Ioo t₀ t₁))
    (hs : s ∈ Ioo t₀ t₁) {p : EuclideanSpace ℝ (Fin n)}
    (hp : ∀ x ∈ ball c R, ∀ τ ∈ Ioo t₀ s, u x τ ≤ u y s + ⟪p, x - y⟫)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball c R) {τ : ℝ} (hτ : τ ∈ Ioc t₀ s) :
    u x τ ≤ u y s + ⟪p, x - y⟫ := by
  rcases hτ.2.lt_or_eq with hlt | hτs
  · exact hp x hx τ ⟨hτ.1, hlt⟩
  · rw [hτs]
    have h1 : ContinuousAt (fun r ↦ u x r) s :=
      continuousAt_slice_time (hcont.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hx, hs⟩))
    have hne : (𝓝[Ioo t₀ s] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hs.1.ne]
      exact ⟨hs.1.le, le_rfl⟩
    refine le_of_tendsto (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo t₀ s))) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hp x hx r hr

/-- At a parabolic upper contact point of a `C¹` function, the supporting slope equals the
spatial gradient. -/
theorem mem_parabolicUpperContactSet_iff_gradient {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {R t₀ t₁ : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry u) (ball c R ×ˢ Ioo t₀ t₁)) :
    z ∈ qbParUpContactSet u c R t₀ t₁ ↔
      z.1 ∈ ball c R ∧ z.2 ∈ Ioo t₀ t₁ ∧ 0 < u z.1 z.2 ∧
        ∀ x ∈ ball c R, ∀ τ ∈ Ioo t₀ z.2,
          u x τ ≤ u z.1 z.2 + ⟪∇ (fun w ↦ u w z.2) z.1, x - z.1⟫ := by
  rw [qb_mem_parUpContactSet]
  constructor
  · rintro ⟨hy, hs, hpos, p, hp⟩
    have hslice : ∀ x ∈ ball c R, u x z.2 ≤ u z.1 z.2 + ⟪p, x - z.1⟫ := fun x hx ↦
      parabolicUpperContactSet_le_Ioc hu.continuousOn hs hp hx ⟨hs.1, le_rfl⟩
    have hdiff : DifferentiableAt ℝ (fun w ↦ u w z.2) z.1 :=
      (contDiffAt_slice_space
        (hu.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy, hs⟩))).differentiableAt
        one_ne_zero
    have hpeq : p = ∇ (fun w ↦ u w z.2) z.1 :=
      eq_gradient_of_forall_le (isOpen_ball.mem_nhds hy) hdiff hslice
    exact ⟨hy, hs, hpos, hpeq ▸ hp⟩
  · rintro ⟨hy, hs, hpos, h⟩
    exact ⟨hy, hs, hpos, _, h⟩

/-- Spatial gradient as a continuous linear image of the space-time Fréchet derivative. -/
private def spatialGradCLM (n : ℕ) :
    ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × ℝ) ℝ |>.flip (ContinuousLinearMap.inl ℝ _ ℝ))

private theorem spatialGradCLM_fderiv_eq {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hd : DifferentiableAt ℝ (uncurry u) z) :
    spatialGradCLM n (fderiv ℝ (uncurry u) z) = ∇ (fun x ↦ u x z.2) z.1 := by
  have hcomp : HasFDerivAt (fun x ↦ u x z.2)
      ((fderiv ℝ (uncurry u) z).comp (ContinuousLinearMap.inl ℝ _ ℝ)) z.1 := by
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, z.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) z.1 := by
      simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    exact hd.hasFDerivAt.comp z.1 h0
  rw [gradient, hcomp.fderiv]
  rfl

/-- For a `C¹` function on the open cylinder, the parabolic upper contact set is measurable. -/
theorem qb_meas_parUpContactSet {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {R t₀ t₁ : ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry u) (ball c R ×ˢ Ioo t₀ t₁)) :
    MeasurableSet (qbParUpContactSet u c R t₀ t₁) := by
  set Ω := ball c R ×ˢ Ioo t₀ t₁
  have hΩ : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  set P := {z ∈ Ω | 0 < u z.1 z.2}
  set Γ := qbParUpContactSet u c R t₀ t₁
  have hP_open : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcu : ContinuousAt (uncurry u) z := hu.continuousOn.continuousAt (hΩ.mem_nhds hz.1)
    exact Filter.inter_mem (hΩ.mem_nhds hz.1) (hcu.eventually (isOpen_Ioi.mem_nhds hz.2))
  suffices hcl : P ∩ closure Γ ⊆ Γ by
    have hsub : Γ ⊆ P ∩ closure Γ := subset_inter
      (fun z hz ↦ by
        obtain ⟨hy, hs, hpos, -⟩ := qb_mem_parUpContactSet.mp hz
        exact ⟨⟨hy, hs⟩, hpos⟩)
      subset_closure
    rw [Subset.antisymm hsub hcl]
    exact hP_open.measurableSet.inter isClosed_closure.measurableSet
  rintro z ⟨⟨⟨hy, hs⟩, hpos⟩, hzcl⟩
  rw [mem_parabolicUpperContactSet_iff_gradient hu]
  refine ⟨hy, hs, hpos, fun x hx τ hτ ↦ ?_⟩
  have hzΩ : Ω ∈ 𝓝 z := hΩ.mem_nhds ⟨hy, hs⟩
  have hgrad_cont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∇ (fun q ↦ u q w.2) w.1) z := by
    have hfd : ContinuousAt (fun w ↦ spatialGradCLM n (fderiv ℝ (uncurry u) w)) z :=
      (spatialGradCLM n).continuous.continuousAt.comp
        ((hu.contDiffAt hzΩ).fderiv_right (m := 0) (by simp)).continuousAt
    refine hfd.congr ?_
    filter_upwards [hzΩ] with w hw
    exact spatialGradCLM_fderiv_eq ((hu.contDiffAt (hΩ.mem_nhds hw)).differentiableAt one_ne_zero)
  have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      u w.1 w.2 + ⟪∇ (fun q ↦ u q w.2) w.1, x - w.1⟫) z :=
    (hu.continuousOn.continuousAt hzΩ).add
      (hgrad_cont.inner (continuousAt_const.sub continuousAt_fst))
  have hne : (𝓝[Γ] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzcl
  have hlt_ev : ∀ᶠ w in 𝓝[Γ] z, τ < w.2 :=
    nhdsWithin_le_nhds (continuousAt_snd.eventually (isOpen_Ioi.mem_nhds hτ.2))
  refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Γ))) ?_
  filter_upwards [self_mem_nhdsWithin, hlt_ev] with w hw hτw
  exact ((mem_parabolicUpperContactSet_iff_gradient hu).1 hw).2.2.2 x hx τ ⟨hτ.1, hτw⟩

/-- At a parabolic upper contact point of a `C¹` function, the time derivative is nonnegative. -/
theorem deriv_time_nonneg_of_mem_parabolicUpperContactSet {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c y : EuclideanSpace ℝ (Fin n)} {R t₀ t₁ s : ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry u) (ball c R ×ˢ Ioo t₀ t₁))
    (hz : (y, s) ∈ qbParUpContactSet u c R t₀ t₁) :
    0 ≤ deriv (u y) s := by
  obtain ⟨hy, hs, -, p, hp⟩ := qb_mem_parUpContactSet.mp hz
  have hdiff : DifferentiableAt ℝ (u y) s :=
    ((hu.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy, hs⟩)).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have hmid : (t₀ + s) / 2 < s := by linarith [hs.1]
  have hmax : IsLocalMaxOn (u y) (Iic s) s := by
    rw [IsLocalMaxOn, IsMaxFilter]
    refine Filter.Eventually.mono (Icc_mem_nhdsLE hmid) fun τ hτ ↦ ?_
    have hle := parabolicUpperContactSet_le_Ioc hu.continuousOn hs hp hy
      ⟨by linarith [hs.1, hτ.1], hτ.2⟩
    simpa only [sub_self, inner_zero_right, add_zero] using hle
  exact hmax.hasDerivWithinAt_Iic_nonneg hdiff.hasDerivAt.hasDerivWithinAt

/-- Every parabolic upper contact point belongs to the elliptic upper contact set of its time
slice. -/
theorem mem_upperContactSet_slice_of_mem_parabolicUpperContactSet
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c y : EuclideanSpace ℝ (Fin n)} {R t₀ t₁ s : ℝ}
    (hcont : ContinuousOn (uncurry u) (ball c R ×ˢ Ioo t₀ t₁))
    (hz : (y, s) ∈ qbParUpContactSet u c R t₀ t₁) :
    y ∈ upperContactSet (fun x ↦ u x s) (ball c R) := by
  obtain ⟨hy, hs, -, p, hp⟩ := qb_mem_parUpContactSet.mp hz
  exact mem_upperContactSet.mpr ⟨hy, p, fun x hx ↦
    parabolicUpperContactSet_le_Ioc hcont hs hp hx ⟨hs.1, le_rfl⟩⟩

/-! ### Derivative and determinant of the Tso normal map -/

/-- The determinant of a unitriangular shear `(w, r) ↦ (w, r - ⟪w, v⟫)` on `ℝⁿ × ℝ` is `1`. -/
private theorem det_shear_eq_one (v : EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (LinearMap.prod
      (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ -
        (innerSL ℝ v).toLinearMap.comp (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ))) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod (Module.Basis.singleton Unit ℝ)
  rw [← LinearMap.det_toMatrix b]
  let S : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    LinearMap.prod (LinearMap.fst ℝ _ ℝ)
      (LinearMap.snd ℝ _ ℝ - (innerSL ℝ v).toLinearMap.comp (LinearMap.fst ℝ _ ℝ))
  have hblk : LinearMap.toMatrix b b S =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0
        (Matrix.of fun _ j ↦ -(v j)) (1 : Matrix Unit Unit ℝ) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp [b, S, LinearMap.toMatrix_apply, Matrix.one_apply, EuclideanSpace.basisFun_apply]
    · simp [b, S, LinearMap.toMatrix_apply]
    · simp [b, S, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_right]
    · simp [b, S, LinearMap.toMatrix_apply]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

/-- The determinant of a block upper-triangular map `(w, τ) ↦ (A w + τ • q, τ * d)` on `ℝⁿ × ℝ`
equals `det A * d`. -/
private theorem det_blockUpper_eq (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    LinearMap.det (LinearMap.prod
      (A.comp (LinearMap.fst ℝ _ ℝ) +
        (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) q).comp (LinearMap.snd ℝ _ ℝ))
      (d • LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) =
      LinearMap.det A * d := by
  let bE := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b := bE.prod (Module.Basis.singleton Unit ℝ)
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix bE]
  let B : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    LinearMap.prod
      (A.comp (LinearMap.fst ℝ _ ℝ) +
        (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) q).comp (LinearMap.snd ℝ _ ℝ))
      (d • LinearMap.snd ℝ _ ℝ)
  have hblk : LinearMap.toMatrix b b B =
      Matrix.fromBlocks (LinearMap.toMatrix bE bE A) (Matrix.of fun i _ ↦ q i)
        0 (Matrix.of fun _ _ ↦ d) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp [b, bE, B, LinearMap.toMatrix_apply]
    · simp [b, bE, B, LinearMap.toMatrix_apply]
    · simp [b, bE, B, LinearMap.toMatrix_apply]
    · simp [b, bE, B, LinearMap.toMatrix_apply]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  exact Matrix.det_unique _

/-- Explicit Fréchet derivative of the Tso normal map at `z = (y, s)`. -/
private def tsoNormalMapDeriv (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
  let Dg : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (spatialGradCLM n).comp (fderiv ℝ (fderiv ℝ (uncurry u)) z)
  let Dh : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    fderiv ℝ (uncurry u) z -
      ((innerSL ℝ (z.1 - c)).comp Dg +
        (innerSL ℝ (∇ (fun x ↦ u x z.2) z.1)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
  Dg.prod Dh

/-- At any `C²` point `(y, s)` of `uncurry u`, the Tso normal map has Fréchet derivative
`tsoNormalMapDeriv u c (y, s)` whose determinant equals
`det(hessianOperator (u · s) y) * ∂_s u(y, s)`. -/
private theorem hasFDerivAt_tsoNormalMap_and_det {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c y : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (y, s)) :
    HasFDerivAt (tsoNormalMap u c) (tsoNormalMapDeriv u c (y, s)) (y, s) ∧
      LinearMap.det (tsoNormalMapDeriv u c (y, s)).toLinearMap =
        LinearMap.det (hessianOperator (fun x ↦ u x s) y).toLinearMap * deriv (u y) s := by
  set z : EuclideanSpace ℝ (Fin n) × ℝ := (y, s)
  have h1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (uncurry u) w :=
    (hu.eventually (by decide : (2 : WithTop ℕ∞) ≠ (∞ : WithTop ℕ∞))).mono fun w hw ↦
      hw.differentiableAt (by decide)
  have hg_ev : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ ∇ (fun x ↦ u x w.2) w.1) =ᶠ[𝓝 z]
      fun w ↦ spatialGradCLM n (fderiv ℝ (uncurry u) w) :=
    h1.mono fun w hw ↦ (spatialGradCLM_fderiv_eq hw).symm
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry u)) z :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  let Dg : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (spatialGradCLM n).comp (fderiv ℝ (fderiv ℝ (uncurry u)) z)
  have hDg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ ∇ (fun x ↦ u x w.2) w.1) Dg z :=
    ((spatialGradCLM n).hasFDerivAt.comp z hfd_diff.hasFDerivAt).congr_of_eventuallyEq hg_ev
  have hu_fd : HasFDerivAt (uncurry u) (fderiv ℝ (uncurry u) z) z :=
    (hu.differentiableAt (by decide)).hasFDerivAt
  have hxc : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ w.1 - c)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) z :=
    hasFDerivAt_fst.sub_const c
  have hinn : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ⟪∇ (fun x ↦ u x w.2) w.1, w.1 - c⟫)
      ((innerSL ℝ (y - c)).comp Dg +
        (innerSL ℝ (∇ (fun x ↦ u x s) y)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) z := by
    refine (HasFDerivAt.inner ℝ hDg hxc).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨v, τ⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', fderivInnerCLM_apply, inner_gradient_left, map_sub,
      ContinuousLinearMap.sub_comp, add_apply, sub_apply, coe_innerSL_apply, z]
    rw [inner_sub_right, real_inner_comm y, real_inner_comm c]
    ring
  let Dh : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    fderiv ℝ (uncurry u) z -
      ((innerSL ℝ (y - c)).comp Dg +
        (innerSL ℝ (∇ (fun x ↦ u x s) y)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
  have hDh : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      u w.1 w.2 - ⟪∇ (fun x ↦ u x w.2) w.1, w.1 - c⟫) Dh z :=
    hu_fd.sub hinn
  have hL_eq : tsoNormalMapDeriv u c z = Dg.prod Dh := rfl
  have hmap_eq : tsoNormalMap u c = fun w ↦
      (∇ (fun x ↦ u x w.2) w.1, u w.1 w.2 - ⟪∇ (fun x ↦ u x w.2) w.1, w.1 - c⟫) := by
    ext w <;> simp [tsoNormalMap]
  refine ⟨hL_eq ▸ hmap_eq ▸ hDg.prodMk hDh, ?_⟩
  have hslice_c2 : ContDiffAt ℝ 2 (fun x ↦ u x s) y := contDiffAt_slice_space hu
  have h0_inl : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, s))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) y := by
    simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  have hDg_inl : ∀ v : EuclideanSpace ℝ (Fin n),
      Dg (v, 0) = hessianOperator (fun x ↦ u x s) y v := by
    intro v
    have hslice := hDg.comp y h0_inl
    have hslice2 := hslice_c2.hasFDerivAt_gradient
    exact congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] _ ↦ f v) (hslice.unique hslice2)
  have hu_inl : ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (uncurry u) z (v, 0) = ⟪∇ (fun x ↦ u x s) y, v⟫ := by
    intro v
    have h1' := hu_fd.comp y h0_inl
    have h2' := (hslice_c2.differentiableAt (by decide)).hasFDerivAt
    have h3' := congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ f v) (h1'.unique h2')
    have h4' : fderiv ℝ (fun x ↦ u x s) y v = ⟪∇ (fun x ↦ u x s) y, v⟫ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    exact h3'.trans h4'
  have hu_inr : fderiv ℝ (uncurry u) z (0, 1) = deriv (u y) s := by
    have h0 : HasDerivAt (fun t : ℝ ↦ (y, t)) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) s :=
      (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
    exact (hu_fd.comp_hasDerivAt s h0).deriv.symm
  let S : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    LinearMap.prod (LinearMap.fst ℝ _ ℝ)
      (LinearMap.snd ℝ _ ℝ - (innerSL ℝ (y - c)).toLinearMap.comp (LinearMap.fst ℝ _ ℝ))
  let B : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    LinearMap.prod
      ((hessianOperator (fun x ↦ u x s) y).toLinearMap.comp (LinearMap.fst ℝ _ ℝ) +
        (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (Dg (0, 1))).comp (LinearMap.snd ℝ _ ℝ))
      (deriv (u y) s • LinearMap.snd ℝ _ ℝ)
  have hfac : (tsoNormalMapDeriv u c z).toLinearMap = S.comp B := by
    apply LinearMap.ext
    rintro ⟨v, τ⟩
    have hsplit : (v, τ) = (v, (0 : ℝ)) + τ • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
      ext <;> simp
    have hDg_eval : Dg (v, τ) = hessianOperator (fun x ↦ u x s) y v + τ • Dg (0, 1) := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, hDg_inl]
    have hu_eval : fderiv ℝ (uncurry u) z (v, τ) =
        ⟪∇ (fun x ↦ u x s) y, v⟫ + τ * deriv (u y) s := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, hu_inl, hu_inr, smul_eq_mul]
    ext
    · simp [hL_eq, S, B, hDg_eval]
    · simp [hL_eq, S, B, Dh, hDg_eval, hu_eval]
      ring
  rw [hfac, LinearMap.det_comp, det_shear_eq_one, one_mul, det_blockUpper_eq]

/-! ### First-hitting-time image inclusion -/

/-- First hitting time helper: for a continuous function `g` on `closedBall c R ×ˢ Icc t₀ t*` that
is strictly below `h` at `t₀` and on the lateral boundary and strictly above `h` at `(x*, t*)`,
there exists `(y, s) ∈ ball c R ×ˢ Ioo t₀ t*` with `g(y, s) = h` and `g ≤ h` on
`closedBall c R ×ˢ Icc t₀ s`. -/
private theorem exists_first_hitting_time
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {c x_star : EuclideanSpace ℝ (Fin n)}
    {R t₀ t_star h : ℝ} (ht₀ : t₀ < t_star)
    (hg_cont : ContinuousOn g (closedBall c R ×ˢ Icc t₀ t_star))
    (hbot : ∀ x ∈ closedBall c R, g (x, t₀) < h)
    (hlat : ∀ x ∈ sphere c R, ∀ t ∈ Icc t₀ t_star, g (x, t) < h)
    (hx_star : x_star ∈ ball c R) (hg_star : h < g (x_star, t_star)) :
    ∃ y ∈ ball c R, ∃ s ∈ Ioo t₀ t_star,
      g (y, s) = h ∧ ∀ x ∈ closedBall c R, ∀ τ ∈ Icc t₀ s, g (x, τ) ≤ h := by
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (closedBall c R ×ˢ Icc t₀ t_star) ∩ {z | h ≤ g z}
  have hK_compact : IsCompact K := by
    have hcb : IsCompact (closedBall c R ×ˢ Icc t₀ t_star) :=
      (isCompact_closedBall c R).prod isCompact_Icc
    exact hcb.of_isClosed_subset
      (hg_cont.preimage_isClosed_of_isClosed hcb.isClosed isClosed_Ici) inter_subset_left
  let S : Set ℝ := Prod.snd '' K
  have hS_compact : IsCompact S := hK_compact.image continuous_snd
  have hS_nonempty : S.Nonempty :=
    ⟨t_star, (x_star, t_star), ⟨⟨ball_subset_closedBall hx_star, ht₀.le, le_rfl⟩,
      show h ≤ g (x_star, t_star) from hg_star.le⟩, rfl⟩
  set s := sInf S
  have hs_mem : s ∈ S := hS_compact.isClosed.csInf_mem hS_nonempty hS_compact.bddBelow
  obtain ⟨⟨y, s₁⟩, ⟨⟨hy_cb, hs_icc⟩, hys_ge⟩, hs_eq⟩ := hs_mem
  dsimp only at hs_eq
  rw [hs_eq] at hs_icc hys_ge
  have hs_gt : t₀ < s := by
    rcases hs_icc.1.eq_or_lt with h0 | hlt
    · exfalso; exact not_lt.2 hys_ge (h0 ▸ hbot y hy_cb)
    · exact hlt
  have hs_lt : s < t_star := by
    have hct : ContinuousWithinAt (fun τ ↦ g (x_star, τ)) (Icc t₀ t_star) t_star :=
      (hg_cont (x_star, t_star) ⟨ball_subset_closedBall hx_star, ht₀.le, le_rfl⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id) fun τ hτ ↦
          ⟨ball_subset_closedBall hx_star, hτ⟩
    have hev : {τ | h < g (x_star, τ)} ∈ 𝓝[Icc t₀ t_star] t_star :=
      hct.eventually (isOpen_Ioi.mem_nhds hg_star)
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let τ₁ := max ((t₀ + t_star) / 2) (t_star - δ / 2)
    have hτ₁_lt : τ₁ < t_star := max_lt (by linarith) (by linarith)
    have hτ₁_mem : τ₁ ∈ Icc t₀ t_star :=
      ⟨le_trans (by linarith) (le_max_left _ _), hτ₁_lt.le⟩
    have hτ₁_ball : τ₁ ∈ ball t_star δ := by
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ₁_lt)]
      linarith [le_max_right ((t₀ + t_star) / 2) (t_star - δ / 2)]
    have hτ₁_gt : h < g (x_star, τ₁) := hball_sub ⟨hτ₁_ball, hτ₁_mem⟩
    have hτ₁_S : τ₁ ∈ S :=
      ⟨(x_star, τ₁), ⟨⟨ball_subset_closedBall hx_star, hτ₁_mem⟩,
        show h ≤ g (x_star, τ₁) from hτ₁_gt.le⟩, rfl⟩
    exact (csInf_le hS_compact.bddBelow hτ₁_S).trans_lt hτ₁_lt
  have hg_lt_before : ∀ x ∈ closedBall c R, ∀ τ ∈ Ico t₀ s, g (x, τ) < h := by
    intro x hx τ hτ
    by_contra hge
    have hge' : h ≤ g (x, τ) := not_lt.mp hge
    have hτS : τ ∈ S :=
      ⟨(x, τ), ⟨⟨hx, hτ.1, hτ.2.le.trans hs_icc.2⟩, show h ≤ g (x, τ) from hge'⟩, rfl⟩
    exact not_le.2 hτ.2 (csInf_le hS_compact.bddBelow hτS)
  have hg_le_at : ∀ x ∈ closedBall c R, g (x, s) ≤ h := by
    intro x hx
    have hct : ContinuousWithinAt (fun τ ↦ g (x, τ)) (Ico t₀ s) s :=
      (hg_cont (x, s) ⟨hx, hs_icc⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id) fun τ hτ ↦
          ⟨hx, hτ.1, hτ.2.le.trans hs_icc.2⟩
    have hne : (𝓝[Ico t₀ s] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hs_gt.ne]
      exact ⟨hs_gt.le, le_rfl⟩
    refine le_of_tendsto hct.tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hg_lt_before x hx τ hτ).le
  have hg_eq : g (y, s) = h := le_antisymm (hg_le_at y hy_cb) hys_ge
  have hy_ball : y ∈ ball c R := by
    rw [mem_closedBall] at hy_cb
    rw [mem_ball]
    rcases hy_cb.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso; exact not_lt.2 hg_eq.ge (hlat y heq s hs_icc)
  refine ⟨y, hy_ball, s, ⟨hs_gt, hs_lt⟩, hg_eq, fun x hx τ hτ ↦ ?_⟩
  rcases hτ.2.lt_or_eq with hlt | rfl
  · exact (hg_lt_before x hx τ ⟨hτ.1, hlt⟩).le
  · exact hg_le_at x hx

/-- **First-hitting-time image inclusion (Tso 1985)**: if `u` is continuous on the closed cylinder
`closedBall c R ×ˢ Icc t₀ t₁`, `C¹` on the open cylinder `ball c R ×ˢ Ioo t₀ t₁`, nonpositive on
the parabolic boundary, and `u x* t* = M > 0` at an interior point `(x*, t*)`, then every
`(p, h) ∈ ball 0 (M / (4 * R)) ×ˢ Ioo (M / 4) (3 * M / 4)` lies in the Tso image of the parabolic
upper contact set. -/
theorem ball_prod_Ioo_subset_image_tsoNormalMap {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c x_star : EuclideanSpace ℝ (Fin n)} {R t₀ t₁ t_star : ℝ}
    (hR : 0 < R)
    (hcont : ContinuousOn (uncurry u) (closedBall c R ×ˢ Icc t₀ t₁))
    (hu : ContDiffOn ℝ 1 (uncurry u) (ball c R ×ˢ Ioo t₀ t₁))
    (hbot : ∀ x ∈ closedBall c R, u x t₀ ≤ 0)
    (hlat : ∀ x ∈ sphere c R, ∀ t ∈ Icc t₀ t₁, u x t ≤ 0)
    (hx_star : x_star ∈ ball c R) (ht_star : t_star ∈ Ioo t₀ t₁)
    (_hM : 0 < u x_star t_star) :
    ball (0 : EuclideanSpace ℝ (Fin n)) (u x_star t_star / (4 * R)) ×ˢ
      Ioo (u x_star t_star / 4) (3 * u x_star t_star / 4) ⊆
      tsoNormalMap u c '' qbParUpContactSet u c R t₀ t₁ := by
  set M := u x_star t_star
  rintro ⟨p, h⟩ ⟨hp, hh⟩
  rw [mem_ball_zero_iff] at hp
  have hpR : ‖p‖ * R < M / 4 := by
    have h4R : (0 : ℝ) < 4 * R := by positivity
    have h1 := (lt_div_iff₀ h4R).1 hp
    linarith
  let g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ uncurry u z - ⟪p, z.1 - c⟫
  have hg_cont : ContinuousOn g (closedBall c R ×ˢ Icc t₀ t_star) :=
    (hcont.mono (prod_mono Subset.rfl (Icc_subset_Icc_right ht_star.2.le))).sub
      (continuousOn_const.inner (continuousOn_fst.sub continuousOn_const))
  have hinner_le : ∀ x ∈ closedBall c R, |⟪p, x - c⟫| ≤ ‖p‖ * R := fun x hx ↦
    (abs_real_inner_le_norm p (x - c)).trans
      (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hx) (norm_nonneg p))
  have hg_bot : ∀ x ∈ closedBall c R, g (x, t₀) < h := fun x hx ↦ by
    have h1 := hbot x hx
    have h2 := neg_le_of_abs_le (hinner_le x hx)
    dsimp only [g, uncurry]; linarith [hh.1]
  have hg_lat : ∀ x ∈ sphere c R, ∀ t ∈ Icc t₀ t_star, g (x, t) < h := fun x hx t ht ↦ by
    have h1 := hlat x hx t ⟨ht.1, ht.2.trans ht_star.2.le⟩
    have h2 := neg_le_of_abs_le (hinner_le x (sphere_subset_closedBall hx))
    dsimp only [g, uncurry]; linarith [hh.1]
  have hg_star : h < g (x_star, t_star) := by
    have h2 := le_of_abs_le (hinner_le x_star (ball_subset_closedBall hx_star))
    dsimp only [g, uncurry]; linarith [hh.2]
  obtain ⟨y, hy_ball, s, hs_star, hg_eq, hg_le⟩ :=
    exists_first_hitting_time ht_star.1 hg_cont hg_bot hg_lat hx_star hg_star
  have hs_ioo : s ∈ Ioo t₀ t₁ := ⟨hs_star.1, hs_star.2.trans ht_star.2⟩
  have hu_pos : 0 < u y s := by
    have h1 := neg_le_of_abs_le (hinner_le y (ball_subset_closedBall hy_ball))
    dsimp only [g, uncurry] at hg_eq
    linarith [hh.1]
  have hsupp : ∀ x ∈ ball c R, ∀ τ ∈ Ioo t₀ s, u x τ ≤ u y s + ⟪p, x - y⟫ := by
    intro x hx τ hτ
    have hle : g (x, τ) ≤ g (y, s) :=
      (hg_le x (ball_subset_closedBall hx) τ ⟨hτ.1.le, hτ.2.le⟩).trans hg_eq.ge
    dsimp only [g, uncurry] at hle
    have hdiff : x - y = (x - c) - (y - c) := by abel
    rw [hdiff, inner_sub_right]
    linarith
  have hz_mem : (y, s) ∈ qbParUpContactSet u c R t₀ t₁ :=
    qb_mem_parUpContactSet.mpr ⟨hy_ball, hs_ioo, hu_pos, p, hsupp⟩
  have hslice_supp : ∀ x ∈ ball c R, u x s ≤ u y s + ⟪p, x - y⟫ :=
    fun x hx ↦ parabolicUpperContactSet_le_Ioc hu.continuousOn hs_ioo hsupp hx ⟨hs_star.1, le_rfl⟩
  have hdiff_y : DifferentiableAt ℝ (fun x ↦ u x s) y :=
    (contDiffAt_slice_space
      (hu.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy_ball, hs_ioo⟩))).differentiableAt
      one_ne_zero
  have hp_eq : ∇ (fun x ↦ u x s) y = p :=
    (eq_gradient_of_forall_le (isOpen_ball.mem_nhds hy_ball) hdiff_y hslice_supp).symm
  refine ⟨(y, s), hz_mem, ?_⟩
  rw [tsoNormalMap_apply, hp_eq]
  exact Prod.ext rfl hg_eq

/-! ### Parabolic ABP maximum principle in measure form -/

/-- Pointwise Jacobian determinant bound on the parabolic upper contact set. -/
private theorem abs_det_tsoNormalMapDeriv_le (hn : 0 < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {fval lam Lam R t₀ t₁ : ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hlam : 0 < lam)
    (hu : ContDiffOn ℝ 2 (uncurry u) (ball c R ×ˢ Ioo t₀ t₁))
    (hz : z ∈ qbParUpContactSet u c R t₀ t₁)
    (hA : IsUniformlyParabolicMatrix lam Lam A)
    (hf : deriv (u z.1) z.2 -
      ∑ i, ∑ j, A i j * hessianMatrix (fun x ↦ u x z.2) z.1 i j ≤ fval) :
    |(tsoNormalMapDeriv u c z).det| ≤
      (max fval 0) ^ (n + 1) / ((n : ℝ) ^ n * lam ^ n) := by
  rcases z with ⟨y, s⟩
  have hΩ : IsOpen (ball c R ×ˢ Ioo t₀ t₁) := isOpen_ball.prod isOpen_Ioo
  obtain ⟨hy, hs, -⟩ := qb_mem_parUpContactSet.mp hz
  have hdet_eq : (tsoNormalMapDeriv u c (y, s)).det =
      LinearMap.det (hessianOperator (fun x ↦ u x s) y).toLinearMap * deriv (u y) s :=
    (hasFDerivAt_tsoNormalMap_and_det (c := c) (hu.contDiffAt (hΩ.mem_nhds ⟨hy, hs⟩))).2
  rw [hdet_eq, abs_mul]
  have hdt_nn : 0 ≤ deriv (u y) s :=
    deriv_time_nonneg_of_mem_parabolicUpperContactSet (hu.of_le (by norm_num)) hz
  rw [abs_of_nonneg hdt_nn]
  have hslice_c2 : ContDiffOn ℝ 2 (fun x ↦ u x s) (ball c R) := fun x hx ↦
    (contDiffAt_slice_space (hu.contDiffAt (hΩ.mem_nhds ⟨hx, hs⟩))).contDiffWithinAt
  have hslice_mem : y ∈ upperContactSet (fun x ↦ u x s) (ball c R) :=
    mem_upperContactSet_slice_of_mem_parabolicUpperContactSet hu.continuousOn hz
  have hA_pd : A.PosDef := hA.posDef
  have hA_det : lam ^ n ≤ A.det := hA.pow_le_det
  have hA_det_pos : 0 < A.det := lt_of_lt_of_le (pow_pos hlam n) hA_det
  have htr_nonpos : ∑ i, ∑ j, A i j * hessianMatrix (fun x ↦ u x s) y i j ≤ 0 := by
    have hq : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ A.toQuadraticForm' ξ := fun ξ ↦ by
      have h1 := ((isUniformlyParabolicMatrix_iff.mp hA).2.2.2 ξ).1
      rw [Matrix.toQuadraticForm'_apply]
      have h2 : ∑ i, ∑ j, A i j * ξ i * ξ j = ξ.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [mul_nonneg hlam.le (sq_nonneg ‖ξ‖)]
    simpa only [hessianMatrix_apply] using
      sum_mul_fderiv_fderiv_nonpos_of_mem_upperContactSet isOpen_ball hslice_c2 hslice_mem hq
  set Sa := -∑ i, ∑ j, A i j * hessianMatrix (fun x ↦ u x s) y i j
  have hSa_nn : 0 ≤ Sa := neg_nonneg.mpr htr_nonpos
  have hhess := abs_det_hessianOperator_mul_det_le_of_mem_upperContactSet isOpen_ball
    hslice_c2 hslice_mem hA_pd.posSemidef
  simp only [Fintype.card_fin, ContinuousLinearMap.det] at hhess
  have hhess' : |LinearMap.det (hessianOperator (fun x ↦ u x s) y).toLinearMap| *
      A.det ≤ (Sa / n) ^ n := by
    simpa only [Sa, hessianMatrix_apply] using hhess
  set fp := max fval 0
  have hfp_nn : 0 ≤ fp := le_max_right _ _
  have hsum_le : deriv (u y) s + Sa ≤ fp := by
    have h1 : fval ≤ fp := le_max_left _ _
    dsimp only [Sa]; linarith
  have hdt_le : deriv (u y) s ≤ fp := by linarith
  have hSa_le : Sa ≤ fp := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul : |LinearMap.det (hessianOperator (fun x ↦ u x s) y).toLinearMap| *
      deriv (u y) s * A.det ≤ fp ^ (n + 1) / (n : ℝ) ^ n := by
    calc |LinearMap.det (hessianOperator (fun x ↦ u x s) y).toLinearMap| *
          deriv (u y) s * A.det
        = |LinearMap.det (hessianOperator (fun x ↦ u x s) y).toLinearMap| *
            A.det * deriv (u y) s := by ring
      _ ≤ (Sa / n) ^ n * deriv (u y) s := mul_le_mul_of_nonneg_right hhess' hdt_nn
      _ ≤ (fp / n) ^ n * fp :=
          mul_le_mul (pow_le_pow_left₀ (div_nonneg hSa_nn hn_pos.le)
            (div_le_div_of_nonneg_right hSa_le hn_pos.le) n) hdt_le hdt_nn (by positivity)
      _ = fp ^ (n + 1) / (n : ℝ) ^ n := by rw [div_pow, pow_succ]; ring
  have hdiv1 : |LinearMap.det (hessianOperator (fun x ↦ u x s) y).toLinearMap| *
      deriv (u y) s ≤ fp ^ (n + 1) / ((n : ℝ) ^ n * A.det) := by
    rw [le_div_iff₀ (mul_pos (pow_pos hn_pos n) hA_det_pos)]
    calc |LinearMap.det (hessianOperator (fun x ↦ u x s) y).toLinearMap| *
          deriv (u y) s * ((n : ℝ) ^ n * A.det)
        = (|LinearMap.det (hessianOperator (fun x ↦ u x s) y).toLinearMap| *
            deriv (u y) s * A.det) * (n : ℝ) ^ n := by ring
      _ ≤ (fp ^ (n + 1) / (n : ℝ) ^ n) * (n : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = fp ^ (n + 1) := div_mul_cancel₀ _ (pow_ne_zero n hn_pos.ne')
  refine hdiv1.trans (div_le_div_of_nonneg_left (pow_nonneg hfp_nn (n + 1))
    (mul_pos (pow_pos hn_pos n) (pow_pos hlam n)) ?_)
  exact mul_le_mul_of_nonneg_left hA_det (by positivity)

/-- **Parabolic Aleksandrov–Bakelman–Pucci–Krylov–Tso maximum principle (measure form)**:
if `u` is continuous on `closedBall c R ×ˢ Icc t₀ t₁`, `C²` on `ball c R ×ˢ Ioo t₀ t₁`,
nonpositive on the parabolic boundary, `a` is `(lam, Lam)`-uniformly parabolic on the parabolic
upper contact set `Γ⁺`, and `∂_t u - ∑ a_{ij} D²_{ij} u ≤ f` on `Γ⁺`, then for every interior
point `(x*, t*) ∈ ball c R ×ˢ Ioo t₀ t₁` with `0 < u x* t*`,
`ENNReal.ofReal ((u x* t*)^(n+1) / (2 * (4 * R)^n)) * volume (ball 0 1) ≤`
`∫⁻ z in Γ⁺, ENNReal.ofReal ((max (f z.1 z.2) 0)^(n+1) / (n^n * lam^n))`. -/
theorem parabolic_abp_lintegral (hn : 0 < n) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c x_star : EuclideanSpace ℝ (Fin n)} {R t₀ t₁ t_star lam Lam : ℝ}
    (hR : 0 < R) (hlam : 0 < lam)
    (hcont : ContinuousOn (uncurry u) (closedBall c R ×ˢ Icc t₀ t₁))
    (hu : ContDiffOn ℝ 2 (uncurry u) (ball c R ×ˢ Ioo t₀ t₁))
    (hbot : ∀ x ∈ closedBall c R, u x t₀ ≤ 0)
    (hlat : ∀ x ∈ sphere c R, ∀ t ∈ Icc t₀ t₁, u x t ≤ 0)
    (ha : ∀ z ∈ qbParUpContactSet u c R t₀ t₁,
      IsUniformlyParabolicMatrix lam Lam (a z.1 z.2))
    (hf : ∀ z ∈ qbParUpContactSet u c R t₀ t₁,
      deriv (u z.1) z.2 -
        ∑ i, ∑ j, a z.1 z.2 i j * hessianMatrix (fun x ↦ u x z.2) z.1 i j ≤ f z.1 z.2)
    (hx_star : x_star ∈ ball c R) (ht_star : t_star ∈ Ioo t₀ t₁)
    (hM : 0 < u x_star t_star) :
    ENNReal.ofReal (u x_star t_star ^ (n + 1) / (2 * (4 * R) ^ n)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      ∫⁻ z in qbParUpContactSet u c R t₀ t₁,
        ENNReal.ofReal ((max (f z.1 z.2) 0) ^ (n + 1) / ((n : ℝ) ^ n * lam ^ n)) := by
  set M := u x_star t_star
  set Γ := qbParUpContactSet u c R t₀ t₁
  have hΩ : IsOpen (ball c R ×ˢ Ioo t₀ t₁) := isOpen_ball.prod isOpen_Ioo
  have hmeas : MeasurableSet Γ := qb_meas_parUpContactSet (hu.of_le (by norm_num))
  have hbox_sub : ball (0 : EuclideanSpace ℝ (Fin n)) (M / (4 * R)) ×ˢ Ioo (M / 4) (3 * M / 4) ⊆
      tsoNormalMap u c '' Γ :=
    ball_prod_Ioo_subset_image_tsoNormalMap hR hcont (hu.of_le (by norm_num)) hbot hlat
      hx_star ht_star hM
  have hvol_box : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (M / (4 * R)) ×ˢ
        Ioo (M / 4) (3 * M / 4)) =
      ENNReal.ofReal (M ^ (n + 1) / (2 * (4 * R) ^ n)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n))
        (by positivity : 0 < M / (4 * R)), finrank_euclideanSpace_fin]
    have hdiff : 3 * M / 4 - M / 4 = M / 2 := by ring
    rw [hdiff, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [div_pow, pow_succ]
    ring
  have hf'_der : ∀ z ∈ Γ, HasFDerivWithinAt (tsoNormalMap u c) (tsoNormalMapDeriv u c z) Γ z :=
    fun z hz ↦ by
      obtain ⟨hy, hs, -⟩ := qb_mem_parUpContactSet.mp hz
      exact (hasFDerivAt_tsoNormalMap_and_det (c := c)
        (hu.contDiffAt (hΩ.mem_nhds ⟨hy, hs⟩))).1.hasFDerivWithinAt
  have harea : volume (tsoNormalMap u c '' Γ) ≤
      ∫⁻ z in Γ, ENNReal.ofReal |(tsoNormalMapDeriv u c z).det| := by
    rw [Measure.volume_eq_prod]
    exact addHaar_image_le_lintegral_abs_det_fderiv
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)) hmeas hf'_der
  rw [← hvol_box]
  refine (measure_mono hbox_sub).trans (harea.trans (setLIntegral_mono' hmeas fun z hz ↦ ?_))
  exact ENNReal.ofReal_le_ofReal
    (abs_det_tsoNormalMapDeriv_le hn hlam hu hz (ha z hz) (hf z hz))

end ContactAndTso

end TauCeti.PDE

end
