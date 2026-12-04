module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.HafnerTransfer
public import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.SmoothConvexSupport
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Geometry.SpaceForm.Quermassintegral.BallCurvatures
import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.BorelSaddle
import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.ConvexFourier
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Nowak's Borel-Mean Asymptotic for Smooth Convex Lattice-Point Discrepancy

Support-point geometry, uniform principal-curvature bounds on smooth positively curved convex
boundaries, Nowak's curvature weight $\theta(m) = 2 / \sqrt{\kappa_1 \kappa_2}$, the theorem for
the Borel-mean exponential-sum asymptotic of $P_K(w)$ in dimension $3$, and witnesses (under
standard Lean axioms) on the unit $3$-ball and the $3$-cube:

- **Support points**: `PaperLib.ConvexBody.supportPoint`, `PaperLib.ConvexBody.supportPoint_mem`,
  `PaperLib.ConvexBody.inner_supportPoint_eq`, `PaperLib.ConvexBody.supportPoint_mem_frontier`,
  and `PaperLib.ConvexBody.supportPoint_closedBall_zero`.
- **Uniform curvature bounds**:
  `PaperLib.SpaceForm.exists_bounds_euclideanPrincipalCurvatures_of_pos`, proved under standard
  Lean axioms by extending a local smooth signed distance function and taking a finite subcover
  over the compact frontier.
- **Nowak exponential sum and Borel-mean pillar**:
  `PaperLib.AnalyticNumberTheory.nowakCurvatureWeight`,
  `PaperLib.AnalyticNumberTheory.exists_bounds_nowakCurvatureWeight`,
  `PaperLib.AnalyticNumberTheory.nowakExponentialSum`, and the theorem
  `PaperLib.AnalyticNumberTheory.nowak_borelMean_latticePointDiscrepancy_asymptotic`.
- **Unmarked domain witnesses under standard Lean axioms**:
  `PaperLib.AnalyticNumberTheory.closedBall_unit_satisfies_nowak_hypotheses` (verifying every
  hypothesis of the Borel-mean pillar on the unit $3$-ball with `nowakCurvatureWeight = 2`) and
  `PaperLib.AnalyticNumberTheory.unitCube3` with
  `PaperLib.AnalyticNumberTheory.not_isSmoothEuclideanDomain_unitCube3` and
  `PaperLib.AnalyticNumberTheory.exists_latticePointDiscrepancy_unitCube3_le_neg_mul` (showing
  why smooth positive-curvature boundaries are essential).
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise RealInnerProductSpace Topology

/-! ### 1. Support Points of Convex Bodies in Inner Product Spaces -/

namespace PaperLib.ConvexBody

/-- A boundary support point `x ∈ K` realizing `⟪x, u⟫ = K.innerSupportFun u`. -/
noncomputable def supportPoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u : E) : E :=
  (K.exists_mem_inner_eq_innerSupportFun u).choose

/-- Definitional unfolding of `PaperLib.ConvexBody.supportPoint`. -/
theorem supportPoint_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u : E) :
    supportPoint K u = (K.exists_mem_inner_eq_innerSupportFun u).choose := by
  rw [supportPoint]

/-- Every support point `PaperLib.ConvexBody.supportPoint K u` belongs to `K`. -/
theorem supportPoint_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u : E) : supportPoint K u ∈ K :=
  (K.exists_mem_inner_eq_innerSupportFun u).choose_spec.1

/-- `PaperLib.ConvexBody.supportPoint K u` achieves `K.innerSupportFun u`. -/
theorem inner_supportPoint_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u : E) : ⟪supportPoint K u, u⟫ = K.innerSupportFun u :=
  (K.exists_mem_inner_eq_innerSupportFun u).choose_spec.2

/-- For any nonzero direction `u ≠ 0`, `PaperLib.ConvexBody.supportPoint K u` lies on the
frontier `frontier K`. -/
theorem supportPoint_mem_frontier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) {u : E} (hu : u ≠ 0) :
    supportPoint K u ∈ frontier (K : Set E) := by
  refine ⟨subset_closure (supportPoint_mem K u), ?_⟩
  intro hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v : E := supportPoint K u + ((r / 2) / ‖u‖) • u
  have hv_ball : v ∈ Metric.ball (supportPoint K u) r := by
    rw [Metric.mem_ball, dist_eq_norm, show v - supportPoint K u = ((r / 2) / ‖u‖) • u by
      dsimp only [v]; abel]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu_pos.ne']
    linarith
  have hv_mem : v ∈ K := hball hv_ball
  have hv_le : ⟪v, u⟫ ≤ K.innerSupportFun u := K.inner_le_innerSupportFun u hv_mem
  have hv_eq : ⟪v, u⟫ = ⟪supportPoint K u, u⟫ + (r / 2) * ‖u‖ := by
    simp only [v, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hu_pos.ne']
  rw [hv_eq, inner_supportPoint_eq K u] at hv_le
  linarith [mul_pos (half_pos hr) hu_pos]

/-- On a centered closed Euclidean ball of radius `r > 0`, `supportPoint K u = (r / ‖u‖) • u` for
every nonzero `u`. -/
theorem supportPoint_closedBall_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) {u : E} (hu : u ≠ 0) :
    supportPoint (_root_.ConvexBody.closedBall (0 : E) _ hr.le) u = (r / ‖u‖) • u := by
  let K := _root_.ConvexBody.closedBall (0 : E) _ hr.le
  let p := supportPoint K u
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hp_norm_le : ‖p‖ ≤ r := by
    have hmem := supportPoint_mem K u
    rw [_root_.ConvexBody.mem_closedBall, dist_zero_right] at hmem
    exact hmem
  let q : E := (r / ‖u‖) • u
  have hq_mem : q ∈ K := by
    rw [_root_.ConvexBody.mem_closedBall, dist_zero_right]
    dsimp only [q]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu_pos.ne']
  have hq_in : ⟪q, u⟫ = r * ‖u‖ := by
    simp only [q, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hu_pos.ne']
  have hp_ge : r * ‖u‖ ≤ ⟪p, u⟫ := by
    calc r * ‖u‖ = ⟪q, u⟫ := hq_in.symm
      _ ≤ K.innerSupportFun u := K.inner_le_innerSupportFun u hq_mem
      _ = ⟪p, u⟫ := (inner_supportPoint_eq K u).symm
  have hp_le : ⟪p, u⟫ ≤ ‖p‖ * ‖u‖ := real_inner_le_norm p u
  have hpn_le : ‖p‖ * ‖u‖ ≤ r * ‖u‖ := mul_le_mul_of_nonneg_right hp_norm_le hu_pos.le
  have hp_eq : ⟪p, u⟫ = r * ‖u‖ := le_antisymm (hp_le.trans hpn_le) hp_ge
  have hp_norm : ‖p‖ = r := by
    nlinarith [hp_norm_le, hp_le, hp_ge, hu_pos]
  have hdiff_sq : ‖‖u‖ • p - r • u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hu_pos.le,
      Real.norm_of_nonneg hr.le, hp_norm, real_inner_smul_left, real_inner_smul_right, hp_eq]
    ring
  have hdiff0 : ‖u‖ • p - r • u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  have hsmul : ‖u‖ • p = r • u := sub_eq_zero.mp hdiff0
  calc p = (‖u‖⁻¹ * ‖u‖) • p := by rw [inv_mul_cancel₀ hu_pos.ne', one_smul]
    _ = ‖u‖⁻¹ • (‖u‖ • p) := (smul_smul _ _ _).symm
    _ = ‖u‖⁻¹ • (r • u) := by rw [hsmul]
    _ = (r / ‖u‖) • u := by rw [smul_smul, mul_comm, ← div_eq_mul_inv]

end PaperLib.ConvexBody

/-! ### 2. Uniform Principal Curvature Bounds via Local Signed Distance and Compactness -/

namespace PaperLib.SpaceForm

open _root_.SpaceForm

private lemma inj_of_fderiv_iso_nbm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanAmbient n}
    (hIso : ∀ v w, ⟪f v, f w⟫ = ⟪v, w⟫) : Function.Injective f := fun v w hvw ↦ by
  have h0 : ‖f (v - w)‖ = 0 := by rw [map_sub, hvw, sub_self, norm_zero]
  have h1 : ‖v - w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← hIso, real_inner_self_eq_norm_sq, h0, zero_pow two_ne_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))

private lemma exists_boundaryChart_signedDist_nbm {n : ℕ} {K : Set (EuclideanAmbient n)}
    {p : EuclideanAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n}
    (hc : IsEuclideanBoundaryChart K p φ ν) :
    ∃ S : EuclideanAmbient n → ℝ,
      ContDiffAt ℝ ⊤ S p ∧ HasFDerivAt S (innerSL ℝ (ν 0)) p ∧
      (∀ᶠ x in 𝓝 p, x ∈ K ↔ S x ≤ 0) := by
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, hνd, hν_orth, hIso, _, _, hmem⟩
  let L : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanAmbient n :=
    (fderiv ℝ φ 0).comp (ContinuousLinearMap.fst ℝ _ _) +
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight (ν 0)
  let L_inv : EuclideanAmbient n →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    (fderiv ℝ φ 0).adjoint.prod (innerSL ℝ (ν 0))
  have hν0_norm : ‖ν 0‖ = 1 := (hν_orth 0 (Metric.mem_ball_self hr)).1
  have hφν0 : ∀ v, ⟪ν 0, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
    rw [real_inner_comm]; exact (hν_orth 0 (Metric.mem_ball_self hr)).2 v
  have hleft : ∀ q, L_inv (L q) = q := by
    rintro ⟨v, t⟩; apply Prod.ext
    · apply ext_inner_right ℝ; intro w
      change ⟪(fderiv ℝ φ 0).adjoint (fderiv ℝ φ 0 v + t • ν 0), w⟫ = ⟪v, w⟫
      rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left, real_inner_smul_left,
        hφν0 w, mul_zero, add_zero, hIso v w]
    · change ⟪ν 0, fderiv ℝ φ 0 v + t • ν 0⟫ = t
      rw [inner_add_right, real_inner_smul_right, hφν0 v, zero_add,
        real_inner_self_eq_norm_sq, hν0_norm, one_pow, mul_one]
  have hL_inj : Function.Injective L := fun q₁ q₂ h ↦ by
    have := congrArg L_inv h; rwa [hleft q₁, hleft q₂] at this
  have hL_surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod])).mp hL_inj
  have hright : ∀ x, L (L_inv x) = x := fun x ↦ by obtain ⟨q, rfl⟩ := hL_surj x; rw [hleft q]
  let L_equiv := ContinuousLinearEquiv.equivOfInverse L L_inv hleft hright
  let Ψ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanAmbient n := fun q ↦ φ q.1 + q.2 • ν q.1
  have hφ_at : ContDiffAt ℝ ⊤ φ 0 := hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hν_at : ContDiffAt ℝ ⊤ ν 0 := hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  let p₀ : EuclideanSpace ℝ (Fin n) × ℝ := (0, 0)
  have hΨ_at : ContDiffAt ℝ ⊤ Ψ p₀ :=
    (hφ_at.comp p₀ contDiffAt_fst).add (contDiffAt_snd.smul (hν_at.comp p₀ contDiffAt_fst))
  have hΨ_deriv : HasFDerivAt Ψ (L_equiv : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] _) p₀ := by
    have h1 := ((hφ_at.differentiableAt (by simp)).hasFDerivAt).comp p₀
      (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (p := p₀))
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ q.2 • ν q.1)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight (ν 0)) p₀ :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (p := p₀)).smul
        (((hν_at.differentiableAt (by simp)).hasFDerivAt).comp p₀
          (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
            (p := p₀)))).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [p₀])
    exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp [L_equiv, L])
  have hstrict := hΨ_at.hasStrictFDerivAt hΨ_deriv (by simp)
  let e := hΨ_at.toOpenPartialHomeomorph Ψ hΨ_deriv (by simp)
  let S : EuclideanAmbient n → ℝ := fun x ↦ (e.symm x).2
  have hΨ0 : Ψ p₀ = p := by simp [Ψ, p₀, hφ0]
  refine ⟨S, contDiffAt_snd.comp p (by rw [← hΨ0]; exact hΨ_at.to_localInverse hΨ_deriv (by simp)),
    ?_, ?_⟩
  · have hd : HasFDerivAt e.symm (L_equiv.symm : EuclideanAmbient n →L[ℝ] _) p := by
      rw [← hΨ0]; exact hstrict.to_localInverse.hasFDerivAt
    exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := e.symm p)).comp p hd).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  · have h1 : ∀ᶠ x in 𝓝 p, Ψ (e.symm x) = x := by
      rw [← hΨ0]; exact hstrict.eventually_right_inverse
    have h2 : ∀ᶠ x in 𝓝 p,
        e.symm x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo (-δ) δ := by
      rw [← hΨ0]
      exact hstrict.localInverse_tendsto.eventually
        (prod_mem_nhds (Metric.ball_mem_nhds 0 hr) (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ))
    filter_upwards [h1, h2] with x hx1 hx2
    conv_lhs => rw [← hx1]
    dsimp only [Ψ, S]
    exact hmem (e.symm x).1 hx2.1 (e.symm x).2 hx2.2

private lemma signedDist_comp_chart_eq_zero_nbm {n : ℕ} {K : Set (EuclideanAmbient n)}
    {p : EuclideanAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n}
    {S : EuclideanAmbient n → ℝ} (hS_cd : ContDiffAt ℝ ⊤ S p)
    (hS_mem : ∀ᶠ x in 𝓝 p, x ∈ K ↔ S x ≤ 0) (hc : IsEuclideanBoundaryChart K p φ ν) :
    ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), S (φ y) = 0 := by
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, _, _, _, _, _, hmem⟩
  have hS_ev_cont : ∀ᶠ x in 𝓝 p, ContinuousAt S x :=
    ((hS_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).eventually (by simp)).mono
      fun _ hx ↦ hx.continuousAt
  have hcomb : ∀ᶠ x in 𝓝 (φ 0),
      (x ∈ K ↔ S x ≤ 0) ∧ ContinuousAt S x ∧ (∀ᶠ z in 𝓝 x, z ∈ K ↔ S z ≤ 0) := by
    rw [hφ0]; exact hS_mem.and (hS_ev_cont.and (eventually_eventually_nhds.mpr hS_mem))
  have hφ_at := (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).continuousAt
  filter_upwards [Metric.ball_mem_nhds 0 hr, hφ_at.tendsto.eventually hcomb]
    with y hy ⟨hiff, hS_at, hy_nhds⟩
  refine le_antisymm (hiff.mp (by simpa using (hmem y hy 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).mpr le_rfl)) ?_
  have htend : Tendsto (fun s : ℝ ↦ φ y + s • ν y) (𝓝[>] 0) (𝓝 (φ y)) := by
    have hcont : Continuous (fun s : ℝ ↦ φ y + s • ν y) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hS_at.tendsto.comp htend) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ, htend.eventually hy_nhds] with s hs hs_iff
  have hout : ¬ (φ y + s • ν y ∈ K) := by
    rw [hmem y hy s ⟨by linarith [hs.1], hs.2⟩]; linarith [hs.1]
  exact le_of_lt (not_le.mp fun h0 ↦ hout (hs_iff.mpr h0))

private lemma signedDist_hessian_shapeOperator_formula {n : ℕ} {K : Set (EuclideanAmbient n)}
    {p : EuclideanAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n}
    {S : EuclideanAmbient n → ℝ} (hS_cd : ContDiffAt ℝ ⊤ S p)
    (hS_ne : fderiv ℝ S p ≠ 0) (hS_mem : ∀ᶠ x in 𝓝 p, x ∈ K ↔ S x ≤ 0)
    (hc : IsEuclideanBoundaryChart K p φ ν) :
    let g := (InnerProductSpace.toDual ℝ (EuclideanAmbient n)).symm (fderiv ℝ S p)
    0 < ‖g‖ ∧ fderiv ℝ S p = innerSL ℝ g ∧ ν 0 = ‖g‖⁻¹ • g ∧
      ∀ v w : EuclideanSpace ℝ (Fin n),
        ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫ =
          ‖g‖⁻¹ * fderiv ℝ (fderiv ℝ S) p (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) := by
  intro g
  have hS_fd_eq : fderiv ℝ S p = innerSL ℝ g := by
    ext x
    rw [innerSL_apply_apply, ← InnerProductSpace.toDual_apply_apply]
    exact (congrArg (fun F : EuclideanAmbient n →L[ℝ] ℝ ↦ F x)
      ((InnerProductSpace.toDual ℝ (EuclideanAmbient n)).apply_symm_apply (fderiv ℝ S p))).symm
  have hg_pos : 0 < ‖g‖ := by
    rw [show ‖g‖ = ‖fderiv ℝ S p‖ from
      (InnerProductSpace.toDual ℝ (EuclideanAmbient n)).symm.norm_map _]
    exact norm_pos_iff.mpr hS_ne
  have hSφ := signedDist_comp_chart_eq_zero_nbm hS_cd hS_mem hc
  have hc' := hc
  obtain ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, _, hν_orth, hIso, _, _, hmem⟩ := hc'
  have hφ2 : ContDiffAt ℝ 2 φ 0 := (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
  have hS2 : ContDiffAt ℝ 2 S p := hS_cd.of_le (by simp)
  have hInj := inj_of_fderiv_iso_nbm hIso
  have hS_fd : HasFDerivAt S (innerSL ℝ g) p :=
    (hS2.differentiableAt (by simp)).hasFDerivAt.congr_fderiv hS_fd_eq
  have hg_orth : ∀ v, ⟪g, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
    have hcomp := (show HasFDerivAt S (innerSL ℝ g) (φ 0) by rwa [hφ0]).comp 0
      (hφ2.differentiableAt (by simp)).hasFDerivAt
    have h0 : fderiv ℝ (S ∘ φ) 0 = 0 := by
      have hcon : S ∘ φ =ᶠ[𝓝 0] fun _ ↦ 0 := hSφ
      rw [hcon.fderiv_eq]; simp
    simpa using congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v)
      (hcomp.fderiv.symm.trans h0)
  have hν_eq : ν 0 = ‖g‖⁻¹ • g := by
    have hg_mem : g ∈ (fderiv ℝ φ 0).rangeᗮ := by
      rintro _ ⟨v, rfl⟩; rw [real_inner_comm]; exact hg_orth v
    have hν_mem : ν 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
      rintro _ ⟨v, rfl⟩; exact (hν_orth 0 (Metric.mem_ball_self hr)).2 v
    have hν_norm : ‖ν 0‖ = 1 := (hν_orth 0 (Metric.mem_ball_self hr)).1
    have hdim_orth : Module.finrank ℝ (fderiv ℝ φ 0).rangeᗮ = 1 := by
      have h1 := (fderiv ℝ φ 0).range.finrank_add_finrank_orthogonal
      have hdom : Module.finrank ℝ (fderiv ℝ φ 0).range = n := by
        rw [LinearMap.finrank_range_of_inj hInj, finrank_euclideanSpace_fin]
      have hamb : Module.finrank ℝ (EuclideanAmbient n) = n + 1 := finrank_euclideanSpace_fin
      omega
    have hspan : Submodule.span ℝ {ν 0} = (fderiv ℝ φ 0).rangeᗮ :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hν_mem))
        (by rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hν_norm), hdim_orth])
    rcases Submodule.mem_span_singleton.mp (hspan ▸ hg_mem) with ⟨c, hc_eq⟩
    have hc_sq : c ^ 2 = ‖g‖ ^ 2 := by
      have h := congrArg (fun x ↦ ‖x‖ ^ 2) hc_eq
      rw [norm_smul, hν_norm, mul_one, Real.norm_eq_abs, sq_abs] at h; exact h
    have hc_nn : 0 ≤ c := by
      let γ : ℝ → EuclideanAmbient n := fun t ↦ p + t • ν 0
      have hγ : HasDerivAt γ (ν 0) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (ν 0)).const_add p).congr_deriv (one_smul ℝ (ν 0))
      have hS_fd' : HasFDerivAt S (innerSL ℝ g) (γ 0) := by simpa [γ] using hS_fd
      have hg_deriv : HasDerivAt (S ∘ γ) ⟪g, ν 0⟫ 0 := hS_fd'.comp_hasDerivAt 0 hγ
      have hg0 : (S ∘ γ) 0 = 0 := by simpa [γ, hφ0] using hSφ.self_of_nhds
      have hg_pos' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (S ∘ γ) t := by
        have htend : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
          simpa [γ] using hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        filter_upwards [Ioo_mem_nhdsGT hδ, htend.eventually hS_mem] with t ht ht_iff
        have hout : ¬ (γ t ∈ K) := by
          rw [show γ t = φ 0 + t • ν 0 by simp [γ, hφ0],
            hmem 0 (Metric.mem_ball_self hr) t ⟨by linarith [ht.1], ht.2⟩]
          linarith [ht.1]
        exact le_of_lt (not_le.mp fun hle ↦ hout (ht_iff.mpr hle))
      have hderiv_nn : 0 ≤ ⟪g, ν 0⟫ := by
        refine ge_of_tendsto hg_deriv.tendsto_slope_zero_right ?_
        filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin, hg_pos']
          with t ht hgt
        rw [hg0, sub_zero, smul_eq_mul]
        exact by simpa using mul_nonneg (inv_nonneg.mpr ht.le) hgt
      have hc_in : ⟪g, ν 0⟫ = c := by
        rw [← hc_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
      rwa [← hc_in]
    have hc_eq_norm : c = ‖g‖ := by
      nlinarith [norm_nonneg g, hc_nn, hc_sq]
    calc ν 0 = 1 • ν 0 := (one_smul ℝ _).symm
      _ = (‖g‖⁻¹ * ‖g‖) • ν 0 := by rw [inv_mul_cancel₀ hg_pos.ne']
      _ = ‖g‖⁻¹ • (c • ν 0) := by rw [← hc_eq_norm, smul_smul]
      _ = ‖g‖⁻¹ • g := by rw [hc_eq]
  refine ⟨hg_pos, hS_fd_eq, hν_eq, fun v w ↦ ?_⟩
  have h0 : fderiv ℝ (fderiv ℝ (S ∘ φ)) 0 v w = 0 := by
    have h1 : fderiv ℝ (S ∘ φ) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      (eventually_eventually_nhds.mpr hSφ).mono fun _ hx ↦ by
        have hcon : S ∘ φ =ᶠ[𝓝 _] fun _ ↦ 0 := hx
        rw [hcon.fderiv_eq]; simp
    rw [h1.fderiv_eq]; simp
  have hc'' := TauCeti.fderiv_fderiv_comp_apply (f := S) (φ := φ) (b := 0)
    (by rwa [hφ0]) hφ2 v w
  rw [h0, hφ0, hS_fd_eq] at hc''
  have hS_in : ⟪fderiv ℝ φ 0 (TauCeti.shapeOperator φ 0 (-ν 0) v), fderiv ℝ φ 0 w⟫ =
      ⟪-ν 0, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ := by
    rw [TauCeti.inner_fderiv_shapeOperator_apply hInj]
    refine TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal ?_ v w
    rintro x ⟨u, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, inner_neg_right]
    rw [(hν_orth 0 (Metric.mem_ball_self hr)).2 u, neg_zero]
  rw [hIso] at hS_in
  have hinner_g : ⟪g, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ =
      -‖g‖ * ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫ := by
    calc ⟪g, fderiv ℝ (fderiv ℝ φ) 0 v w⟫
        = ⟪‖g‖ • ν 0, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ := by
            rw [hν_eq, smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
      _ = ‖g‖ * ⟪ν 0, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ := real_inner_smul_left _ _ _
      _ = -‖g‖ * ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫ := by
            rw [hS_in, inner_neg_left]; ring
  simp only [innerSL_apply_apply] at hc''
  rw [hinner_g] at hc''
  have hhess_eq : ‖g‖ * ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫ =
      fderiv ℝ (fderiv ℝ S) p (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) := by linarith
  calc ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫
      = ‖g‖⁻¹ * (‖g‖ * ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, w⟫) := by
          rw [← mul_assoc, inv_mul_cancel₀ hg_pos.ne', one_mul]
    _ = ‖g‖⁻¹ * fderiv ℝ (fderiv ℝ S) p (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) := by rw [hhess_eq]

private lemma local_curvature_bounds_around {n : ℕ} (hn : 0 < n) {K : Set (EuclideanAmbient n)}
    (hsm : IsSmoothEuclideanDomain K)
    (hpos : ∀ p ∈ frontier K, ∀ i : Fin n, 0 < euclideanPrincipalCurvatures K p i)
    {p₀ : EuclideanAmbient n} (hp₀ : p₀ ∈ frontier K) :
    ∃ U : Set (EuclideanAmbient n), IsOpen U ∧ p₀ ∈ U ∧
      ∃ κ_lo κ_hi : ℝ, 0 < κ_lo ∧ κ_lo ≤ κ_hi ∧
        ∀ p ∈ U ∩ frontier K, ∀ i : Fin n,
          κ_lo ≤ euclideanPrincipalCurvatures K p i ∧
          euclideanPrincipalCurvatures K p i ≤ κ_hi := by
  obtain ⟨φ₀, ν₀, hc₀, hS₀, heig₀⟩ := euclideanPrincipalCurvatures_spec K p₀ (hsm.2.2 p₀ hp₀)
  obtain ⟨S, hS_cd, hS_fd, hS_mem⟩ := exists_boundaryChart_signedDist_nbm hc₀
  let g : EuclideanAmbient n → EuclideanAmbient n := fun p ↦
    (InnerProductSpace.toDual ℝ (EuclideanAmbient n)).symm (fderiv ℝ S p)
  have hc₀' := hc₀
  obtain ⟨r₀, hr₀, _, _, _, _, _, _, _, _, hν₀_orth, hIso₀, _, _, _⟩ := hc₀'
  have hν₀_norm : ‖ν₀ 0‖ = 1 := (hν₀_orth 0 (Metric.mem_ball_self hr₀)).1
  have hg₀_eq : g p₀ = ν₀ 0 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanAmbient n)).injective
    dsimp only [g]
    rw [LinearIsometryEquiv.apply_symm_apply, hS_fd.fderiv]
    ext x; rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hg₀_norm : ‖g p₀‖ = 1 := by rw [hg₀_eq, hν₀_norm]
  have hS_ne₀ : fderiv ℝ S p₀ ≠ 0 := by
    intro h0
    have hnorm0 := congrArg norm h0
    rw [hS_fd.fderiv, norm_zero] at hnorm0
    have hnorm1 : ‖innerSL ℝ (ν₀ 0)‖ = 1 := by
      have h1 : innerSL ℝ (ν₀ 0) = InnerProductSpace.toDual ℝ (EuclideanAmbient n) (ν₀ 0) := by
        ext x; simp
      rw [h1, (InnerProductSpace.toDual ℝ (EuclideanAmbient n)).norm_map, hν₀_norm]
    linarith
  have hform₀ := signedDist_hessian_shapeOperator_formula hS_cd hS_ne₀ hS_mem hc₀
  let huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let c₀ : ℝ := Finset.univ.inf' huniv_ne (euclideanPrincipalCurvatures K p₀)
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hpos p₀ hp₀ i
  let P₀ : EuclideanAmbient n →L[ℝ] EuclideanSpace ℝ (Fin n) := (fderiv ℝ φ₀ 0).adjoint
  have hP₀_orth : ∀ u : EuclideanAmbient n,
      fderiv ℝ φ₀ 0 (P₀ u) = u - ⟪u, g p₀⟫ • g p₀ := fun u ↦ by
    have hInj₀ := inj_of_fderiv_iso_nbm hIso₀
    have hrange₀ : (fderiv ℝ φ₀ 0).range = (ℝ ∙ g p₀)ᗮ := by
      have hle : (fderiv ℝ φ₀ 0).range ≤ (ℝ ∙ g p₀)ᗮ := by
        rintro _ ⟨v, rfl⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hg₀_eq]
        exact (hν₀_orth 0 (Metric.mem_ball_self hr₀)).2 v
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      have h1 := (ℝ ∙ g p₀).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hg₀_norm)] at h1
      have hdom : Module.finrank ℝ (fderiv ℝ φ₀ 0).range = n := by
        rw [LinearMap.finrank_range_of_inj hInj₀, finrank_euclideanSpace_fin]
      have hamb : Module.finrank ℝ (EuclideanAmbient n) = n + 1 := finrank_euclideanSpace_fin
      omega
    have hu_tan : u - ⟪u, g p₀⟫ • g p₀ ∈ (ℝ ∙ g p₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hg₀_norm, one_pow, mul_one, sub_self]
    obtain ⟨v, hv⟩ : u - ⟪u, g p₀⟫ • g p₀ ∈ (fderiv ℝ φ₀ 0).range := by rwa [hrange₀]
    have hP₀_g : P₀ (g p₀) = 0 := by
      apply ext_inner_right ℝ; intro w
      rw [inner_zero_left]
      dsimp only [P₀]
      rw [ContinuousLinearMap.adjoint_inner_left, hg₀_eq,
        real_inner_comm, (hν₀_orth 0 (Metric.mem_ball_self hr₀)).2 w]
    have hP₀_v : P₀ (fderiv ℝ φ₀ 0 v) = v := by
      apply ext_inner_right ℝ; intro w
      dsimp only [P₀]
      rw [ContinuousLinearMap.adjoint_inner_left, hIso₀ v w]
    have hdecomp : u = fderiv ℝ φ₀ 0 v + ⟪u, g p₀⟫ • g p₀ := by
      have : u - ⟪u, g p₀⟫ • g p₀ = fderiv ℝ φ₀ 0 v := hv.symm
      rw [← this]; abel
    change fderiv ℝ φ₀ 0 (P₀ u) = u - ⟪u, g p₀⟫ • g p₀
    conv_lhs => rw [hdecomp, map_add, map_smul, hP₀_g, smul_zero, add_zero, hP₀_v]
    exact hv
  have hP₀_norm_sq : ∀ u : EuclideanAmbient n,
      ‖P₀ u‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, g p₀⟫ ^ 2 := fun u ↦ by
    have h1 : ‖fderiv ℝ φ₀ 0 (P₀ u)‖ ^ 2 = ‖P₀ u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hIso₀, real_inner_self_eq_norm_sq]
    rw [← h1, hP₀_orth, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hg₀_norm, mul_one,
      real_inner_smul_right, sq_abs]
    ring
  have hquad₀ : ∀ v : EuclideanSpace ℝ (Fin n),
      c₀ * ‖v‖ ^ 2 ≤ ⟪TauCeti.shapeOperator φ₀ 0 (-ν₀ 0) v, v⟫ := fun v ↦ by
    let b := hS₀.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    have hsum : ⟪TauCeti.shapeOperator φ₀ 0 (-ν₀ 0) v, v⟫ =
        ∑ k : Fin n, hS₀.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) k *
          (b.repr v k) ^ 2 := by
      rw [real_inner_comm, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrepr : b.repr (TauCeti.shapeOperator φ₀ 0 (-ν₀ 0) v) k =
          hS₀.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) k * b.repr v k := by
        rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, ← hS₀ (b k) v,
          hS₀.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) k,
          real_inner_smul_left]
        rfl
      rw [hrepr]; ring
    have hv_sq : ‖v‖ ^ 2 = ∑ k : Fin n, (b.repr v k) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hsum, hv_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← heig₀]
    exact Finset.inf'_le _ (Finset.mem_univ k)
  have hhess₀_lb : ∀ u : EuclideanAmbient n,
      c₀ * (‖u‖ ^ 2 - ⟪u, g p₀⟫ ^ 2) ≤
        fderiv ℝ (fderiv ℝ S) p₀ (u - ⟪u, g p₀⟫ • g p₀) (u - ⟪u, g p₀⟫ • g p₀) := fun u ↦ by
    have hsp := hform₀.2.2.2 (P₀ u) (P₀ u)
    change ⟪TauCeti.shapeOperator φ₀ 0 (-ν₀ 0) (P₀ u), P₀ u⟫ =
      ‖g p₀‖⁻¹ * fderiv ℝ (fderiv ℝ S) p₀ (fderiv ℝ φ₀ 0 (P₀ u)) (fderiv ℝ φ₀ 0 (P₀ u)) at hsp
    rw [hg₀_norm, inv_one, one_mul] at hsp
    rw [← hP₀_norm_sq u, ← hP₀_orth u, ← hsp]
    exact hquad₀ (P₀ u)
  let M₀ : ℝ := ‖fderiv ℝ (fderiv ℝ S) p₀‖
  let δg : ℝ := min (1 / 4) (c₀ / (8 * M₀ + 4 * c₀ + 4))
  have hδg_pos : 0 < δg := lt_min (by norm_num) (div_pos hc₀_pos (by positivity))
  have hS_cont : ContinuousAt (fderiv ℝ S) p₀ :=
    (hS_cd.fderiv_right (m := 1) (by simp)).continuousAt
  have hS2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ S)) p₀ :=
    ((hS_cd.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hg_cont : ContinuousAt g p₀ :=
    (InnerProductSpace.toDual ℝ (EuclideanAmbient n)).symm.continuous.continuousAt.comp hS_cont
  have hcond_cd : ∀ᶠ x in 𝓝 p₀, ContDiffAt ℝ ⊤ S x := hS_cd.eventually (by simp)
  have hcond_mem : ∀ᶠ x in 𝓝 p₀, ∀ᶠ z in 𝓝 x, z ∈ K ↔ S z ≤ 0 :=
    eventually_eventually_nhds.mpr hS_mem
  have hcond_g : ∀ᶠ x in 𝓝 p₀, ‖g x - g p₀‖ < δg := by
    simpa [dist_eq_norm] using hg_cont.tendsto.eventually (Metric.ball_mem_nhds (g p₀) hδg_pos)
  have hcond_H : ∀ᶠ x in 𝓝 p₀, ‖fderiv ℝ (fderiv ℝ S) x - fderiv ℝ (fderiv ℝ S) p₀‖ < c₀ / 4 := by
    simpa [dist_eq_norm] using
      hS2_cont.tendsto.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < c₀ / 4))
  obtain ⟨U, hU_sub, hU_open, hp₀U⟩ :=
    eventually_nhds_iff.mp (hcond_cd.and (hcond_mem.and (hcond_g.and hcond_H)))
  let κ_lo : ℝ := c₀ / 4
  let κ_hi : ℝ := max κ_lo (2 * (M₀ + c₀ / 4 + 1))
  refine ⟨U, hU_open, hp₀U, κ_lo, κ_hi, by positivity, le_max_left _ _, fun p hp i ↦ ?_⟩
  obtain ⟨hpU, hpfr⟩ := hp
  obtain ⟨hp_cd, hp_mem, hp_g, hp_H⟩ := hU_sub p hpU
  have hδg_quarter : δg ≤ 1 / 4 := min_le_left _ _
  have hδg_frac : δg ≤ c₀ / (8 * M₀ + 4 * c₀ + 4) := min_le_right _ _
  have hg_norm_lo : 1 / 2 ≤ ‖g p‖ := by
    have h1 : ‖g p₀‖ - ‖g p‖ ≤ ‖g p - g p₀‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le (g p₀) (g p)
    linarith [hg₀_norm, hp_g, hδg_quarter]
  have hg_norm_hi : ‖g p‖ ≤ 2 := by
    have h1 : ‖g p‖ - ‖g p₀‖ ≤ ‖g p - g p₀‖ := norm_sub_norm_le (g p) (g p₀)
    linarith [hg₀_norm, hp_g, hδg_quarter]
  have hp_ne : fderiv ℝ S p ≠ 0 := fun h0 ↦ by
    have hgn : ‖g p‖ = 0 := by
      dsimp only [g]; rw [h0, map_zero, norm_zero]
    linarith
  obtain ⟨φ, ν, hc, hS, heig⟩ := euclideanPrincipalCurvatures_spec K p (hsm.2.2 p hpfr)
  have hform := signedDist_hessian_shapeOperator_formula hp_cd hp_ne hp_mem hc
  have hc_copy := hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hIso, _, _, _⟩ := hc_copy
  let v := hS.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i
  have hv_norm : ‖v‖ = 1 := (hS.eigenvectorBasis _).orthonormal.1 i
  have heig_val : ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ = euclideanPrincipalCurvatures K p i := by
    rw [heig, hS.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    rfl
  let u : EuclideanAmbient n := fderiv ℝ φ 0 v
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, ← real_inner_self_eq_norm_sq]
    dsimp only [u]
    rw [hIso, real_inner_self_eq_norm_sq, hv_norm, one_pow]
  have hug : ⟪u, g p⟫ = 0 := by
    have hcomp_deriv : fderiv ℝ (S ∘ φ) 0 = 0 := by
      have hcon : S ∘ φ =ᶠ[𝓝 0] fun _ ↦ 0 := signedDist_comp_chart_eq_zero_nbm hp_cd hp_mem hc
      rw [hcon.fderiv_eq]
      simp
    have hφ2 : ContDiffAt ℝ 2 φ 0 := by
      rcases hc with ⟨r', hr', _, _, _, _, _, _, hφd', _⟩
      exact (hφd'.contDiffAt (Metric.ball_mem_nhds 0 hr')).of_le (by simp)
    have h0 : φ 0 = p := by rcases hc with ⟨_, _, _, _, _, _, _, hφ0, _⟩; exact hφ0
    have hS_at : HasFDerivAt S (innerSL ℝ (g p)) (φ 0) := by
      rw [h0]
      exact (hp_cd.differentiableAt (by simp)).hasFDerivAt.congr_fderiv hform.2.1
    have h2 := hS_at.comp (0 : EuclideanSpace ℝ (Fin n))
      (hφ2.differentiableAt (by simp)).hasFDerivAt
    have h3 : innerSL ℝ (g p) (fderiv ℝ φ 0 v) = 0 := by
      have hcomp0 := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v)
        (h2.fderiv.symm.trans hcomp_deriv)
      simpa using hcomp0
    rw [real_inner_comm]
    simpa [u] using h3
  let u₀ : EuclideanAmbient n := u - ⟪u, g p₀⟫ • g p₀
  have hug₀ : |⟪u, g p₀⟫| ≤ δg := by
    rw [show ⟪u, g p₀⟫ = ⟪u, g p₀ - g p⟫ by rw [inner_sub_right, hug, sub_zero]]
    calc |⟪u, g p₀ - g p⟫| ≤ ‖u‖ * ‖g p₀ - g p‖ := abs_real_inner_le_norm u _
      _ = ‖g p - g p₀‖ := by rw [hu_norm, one_mul, norm_sub_rev]
      _ ≤ δg := hp_g.le
  have hu₀_norm_le : ‖u₀‖ ≤ 1 := by
    have h1 : ‖u₀‖ ^ 2 = 1 - ⟪u, g p₀⟫ ^ 2 := by
      dsimp only [u₀]
      rw [norm_sub_sq_real, hu_norm, one_pow, norm_smul, Real.norm_eq_abs, hg₀_norm, mul_one,
        real_inner_smul_right, sq_abs]
      ring
    have h2 : ‖u₀‖ ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg ⟪u, g p₀⟫]
    exact le_of_sq_le_sq h2 zero_le_one
  have hu_diff : ‖u - u₀‖ ≤ δg := by
    rw [show u - u₀ = ⟪u, g p₀⟫ • g p₀ by dsimp only [u₀]; abel,
      norm_smul, Real.norm_eq_abs, hg₀_norm, mul_one]
    exact hug₀
  let B := fderiv ℝ (fderiv ℝ S) p
  let B₀ := fderiv ℝ (fderiv ℝ S) p₀
  have hB_diff : |B u u - B₀ u u| ≤ c₀ / 4 := by
    have heq : B u u - B₀ u u = (B - B₀) u u := rfl
    rw [heq]
    calc |((B - B₀) u) u| ≤ ‖(B - B₀) u‖ * ‖u‖ := ((B - B₀) u).le_opNorm u
      _ ≤ (‖B - B₀‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right ((B - B₀).le_opNorm u) (norm_nonneg u)
      _ = ‖B - B₀‖ := by rw [hu_norm, mul_one, mul_one]
      _ ≤ c₀ / 4 := hp_H.le
  have hB₀_diff : |B₀ u u - B₀ u₀ u₀| ≤ 2 * M₀ * δg := by
    have hsub1 : B₀ (u - u₀) u = B₀ u u - B₀ u₀ u := by rw [map_sub]; rfl
    have hsub2 : B₀ u₀ (u - u₀) = B₀ u₀ u - B₀ u₀ u₀ := map_sub _ _ _
    have heq : B₀ u u - B₀ u₀ u₀ = B₀ (u - u₀) u + B₀ u₀ (u - u₀) := by linarith
    rw [heq]
    have h1 : |B₀ (u - u₀) u| ≤ M₀ * δg := by
      calc |B₀ (u - u₀) u| ≤ ‖B₀ (u - u₀)‖ * ‖u‖ := (B₀ (u - u₀)).le_opNorm u
        _ ≤ (‖B₀‖ * ‖u - u₀‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (B₀.le_opNorm (u - u₀)) (norm_nonneg u)
        _ ≤ (M₀ * δg) * 1 := by
            gcongr; rw [hu_norm]
        _ = M₀ * δg := mul_one _
    have h2 : |B₀ u₀ (u - u₀)| ≤ M₀ * δg := by
      calc |B₀ u₀ (u - u₀)| ≤ ‖B₀ u₀‖ * ‖u - u₀‖ := (B₀ u₀).le_opNorm (u - u₀)
        _ ≤ (‖B₀‖ * ‖u₀‖) * ‖u - u₀‖ :=
            mul_le_mul_of_nonneg_right (B₀.le_opNorm u₀) (norm_nonneg _)
        _ ≤ (M₀ * 1) * δg := by gcongr
        _ = M₀ * δg := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hB₀_lo : c₀ * (1 - δg) ≤ B₀ u₀ u₀ := by
    have h1 := hhess₀_lb u
    rw [hu_norm, one_pow] at h1
    have hsq_le : ⟪u, g p₀⟫ ^ 2 ≤ δg := by
      have hsq1 : ⟪u, g p₀⟫ ^ 2 ≤ δg ^ 2 := by
        nlinarith [hug₀, sq_abs ⟪u, g p₀⟫, abs_nonneg ⟪u, g p₀⟫]
      have hsq2 : δg ^ 2 ≤ δg := by nlinarith [hδg_pos, hδg_quarter]
      exact hsq1.trans hsq2
    have h2 : c₀ * (1 - δg) ≤ c₀ * (1 - ⟪u, g p₀⟫ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc₀_pos.le
    exact h2.trans h1
  have hcomb_err : (2 * M₀ + c₀) * δg ≤ c₀ / 4 := by
    have hden : 0 < 8 * M₀ + 4 * c₀ + 4 := by positivity
    calc (2 * M₀ + c₀) * δg
        ≤ (2 * M₀ + c₀) * (c₀ / (8 * M₀ + 4 * c₀ + 4)) :=
          mul_le_mul_of_nonneg_left hδg_frac (by positivity)
      _ ≤ c₀ / 4 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hden (by norm_num)]
          nlinarith [hc₀_pos, (norm_nonneg (fderiv ℝ (fderiv ℝ S) p₀) : 0 ≤ M₀)]
  have hBuu_lo : c₀ / 2 ≤ B u u := by
    have hB_abs := (abs_le.mp hB_diff).1
    have hB₀_abs := (abs_le.mp hB₀_diff).1
    linarith [hB₀_lo, hcomb_err]
  have hBuu_hi : B u u ≤ M₀ + c₀ / 4 := by
    have hB₀_uu : |B₀ u u| ≤ M₀ := by
      calc |B₀ u u| ≤ ‖B₀ u‖ * ‖u‖ := (B₀ u).le_opNorm u
        _ ≤ (‖B₀‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (B₀.le_opNorm u) (norm_nonneg u)
        _ = M₀ := by rw [hu_norm, mul_one, mul_one]
    have h1 := (abs_le.mp hB_diff).2
    have h2 := (abs_le.mp hB₀_uu).2
    linarith
  have heig_eq : euclideanPrincipalCurvatures K p i = ‖g p‖⁻¹ * B u u := by
    rw [← heig_val, hform.2.2.2 v v]
  rw [heig_eq]
  constructor
  · have hinv : (1 / 2 : ℝ) ≤ ‖g p‖⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
      linarith
    calc κ_lo = (1 / 2 : ℝ) * (c₀ / 2) := by dsimp only [κ_lo]; ring
      _ ≤ ‖g p‖⁻¹ * (c₀ / 2) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ ≤ ‖g p‖⁻¹ * B u u := mul_le_mul_of_nonneg_left hBuu_lo (inv_nonneg.mpr (norm_nonneg _))
  · have hinv : ‖g p‖⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    calc ‖g p‖⁻¹ * B u u ≤ 2 * (M₀ + c₀ / 4) := by
          refine mul_le_mul hinv hBuu_hi (by linarith [hc₀_pos]) (by norm_num)
      _ ≤ 2 * (M₀ + c₀ / 4 + 1) := by linarith
      _ ≤ κ_hi := le_max_right _ _

/-- Uniform positive lower and upper bounds on all principal curvatures of a smooth bounded domain
`K ⊂ ℝ^{n+1}` with strictly positive principal curvatures on `frontier K`. -/
theorem exists_bounds_euclideanPrincipalCurvatures_of_pos {n : ℕ}
    (K : Set (EuclideanAmbient n)) (hsm : IsSmoothEuclideanDomain K)
    (hpos : ∀ p ∈ frontier K, ∀ i : Fin n, 0 < euclideanPrincipalCurvatures K p i) :
    ∃ κ_lo κ_hi : ℝ, 0 < κ_lo ∧ κ_lo ≤ κ_hi ∧
      ∀ p ∈ frontier K, ∀ i : Fin n,
        κ_lo ≤ euclideanPrincipalCurvatures K p i ∧
        euclideanPrincipalCurvatures K p i ≤ κ_hi := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, 1, zero_lt_one, le_rfl, fun _ _ i ↦ Fin.elim0 i⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  by_cases hfr : (frontier K).Nonempty
  · have hloc : ∀ p : frontier K,
        ∃ U : Set (EuclideanAmbient n), IsOpen U ∧ (p : EuclideanAmbient n) ∈ U ∧
          ∃ κ_lo κ_hi : ℝ, 0 < κ_lo ∧ κ_lo ≤ κ_hi ∧
            ∀ q ∈ U ∩ frontier K, ∀ i : Fin n,
              κ_lo ≤ euclideanPrincipalCurvatures K q i ∧
              euclideanPrincipalCurvatures K q i ≤ κ_hi := fun p ↦
      local_curvature_bounds_around hn_pos hsm hpos p.2
    choose U hUo hpU κ_lo κ_hi hκ_lo hκ_le hκ using hloc
    have hK_fr_cpt : IsCompact (frontier K) := by
      refine hsm.1.of_isClosed_subset isClosed_frontier ?_
      rw [frontier_eq_closure_inter_closure]
      exact Set.inter_subset_left.trans hsm.1.isClosed.closure_eq.subset
    obtain ⟨s, hs⟩ := hK_fr_cpt.elim_finite_subcover (fun p : frontier K ↦ U p) hUo
      fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hfr
      obtain ⟨_, hq_s, _⟩ := Set.mem_iUnion₂.mp (hs hp₀)
      exact ⟨_, hq_s⟩
    refine ⟨s.inf' hs_ne κ_lo, s.sup' hs_ne κ_hi,
      (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ hκ_lo p, ?_, fun q hq i ↦ ?_⟩
    · obtain ⟨p₀, hp₀⟩ := hs_ne
      exact (Finset.inf'_le κ_lo hp₀).trans ((hκ_le p₀).trans (Finset.le_sup' κ_hi hp₀))
    · obtain ⟨p, hp_s, hqU⟩ := Set.mem_iUnion₂.mp (hs hq)
      have hq_bounds := hκ p q ⟨hqU, hq⟩ i
      exact ⟨(Finset.inf'_le κ_lo hp_s).trans hq_bounds.1,
        hq_bounds.2.trans (Finset.le_sup' κ_hi hp_s)⟩
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun p hp _ ↦ absurd ⟨p, hp⟩ hfr⟩

end PaperLib.SpaceForm

/-! ### 3. Nowak's Curvature Weight, Exponential Sum, and Borel-Mean Asymptotic Pillar -/

namespace PaperLib.AnalyticNumberTheory

/-- Nowak's curvature weight $\theta(m) = 2 / \sqrt{\kappa_1(p(m)) \kappa_2(p(m))}$ for nonzero
integer lattice vectors $m \in \mathbb{Z}^3 \setminus \{0\}$, evaluated at the boundary support
point $p(m) \in \partial K$ realizing $\langle p(m), m \rangle = H(m)$. -/
noncomputable def nowakCurvatureWeight (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (m : Fin 3 → ℤ) : ℝ :=
  2 / Real.sqrt (∏ i : Fin 2, _root_.SpaceForm.euclideanPrincipalCurvatures
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (PaperLib.ConvexBody.supportPoint K (WithLp.toLp 2 fun j ↦ (m j : ℝ))) i)

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.nowakCurvatureWeight`. -/
theorem nowakCurvatureWeight_def (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (m : Fin 3 → ℤ) :
    nowakCurvatureWeight K m =
      2 / Real.sqrt (∏ i : Fin 2, _root_.SpaceForm.euclideanPrincipalCurvatures
        (K : Set (EuclideanSpace ℝ (Fin 3)))
        (PaperLib.ConvexBody.supportPoint K (WithLp.toLp 2 fun j ↦ (m j : ℝ))) i) := by
  rw [nowakCurvatureWeight]

/-- For the closed unit $3$-ball `ConvexBody.closedBall 0 zero_le_one`,
`nowakCurvatureWeight K m = 2` for every nonzero integer vector `m ≠ 0`. -/
theorem nowakCurvatureWeight_closedBall_zero {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    nowakCurvatureWeight
        (_root_.ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 zero_le_one) m =
      2 := by
  let K := _root_.ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 zero_le_one
  let mv : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ (m j : ℝ)
  have hmv : mv ≠ 0 := by
    intro h0
    apply hm
    ext j
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) h0
    simpa [mv] using hj
  have hfr : PaperLib.ConvexBody.supportPoint K mv ∈
      frontier (K : Set (EuclideanSpace ℝ (Fin 3))) :=
    PaperLib.ConvexBody.supportPoint_mem_frontier K hmv
  have hK_eq : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      _root_.SpaceForm.euclideanGeodesicBall 0 1 := by
    rw [_root_.ConvexBody.coe_closedBall, _root_.SpaceForm.euclideanGeodesicBall_def]
  have hκ : ∀ i : Fin 2,
      _root_.SpaceForm.euclideanPrincipalCurvatures (K : Set (EuclideanSpace ℝ (Fin 3)))
        (PaperLib.ConvexBody.supportPoint K mv) i = 1 := fun i ↦ by
    have hfr' : PaperLib.ConvexBody.supportPoint K mv ∈ frontier
        (_root_.SpaceForm.euclideanGeodesicBall (0 : _root_.SpaceForm.EuclideanAmbient 2) 1) := by
      simpa [hK_eq] using hfr
    simpa [hK_eq] using _root_.SpaceForm.euclideanPrincipalCurvatures_geodesicBall
      (0 : _root_.SpaceForm.EuclideanAmbient 2) zero_lt_one hfr' i
  rw [nowakCurvatureWeight_def]
  simp only [Fin.prod_univ_two]
  have hprod : (∏ i : Fin 2, _root_.SpaceForm.euclideanPrincipalCurvatures
      (K : Set (EuclideanSpace ℝ (Fin 3))) (PaperLib.ConvexBody.supportPoint K mv) i) = 1 := by
    simp [hκ]
  rw [Fin.prod_univ_two] at hprod
  change 2 / Real.sqrt (_root_.SpaceForm.euclideanPrincipalCurvatures
      (K : Set (EuclideanSpace ℝ (Fin 3))) (PaperLib.ConvexBody.supportPoint K mv) 0 *
    _root_.SpaceForm.euclideanPrincipalCurvatures
      (K : Set (EuclideanSpace ℝ (Fin 3))) (PaperLib.ConvexBody.supportPoint K mv) 1) = 2
  rw [hprod, Real.sqrt_one, div_one]

/-- Uniform positive lower and upper bounds on
`PaperLib.AnalyticNumberTheory.nowakCurvatureWeight K m` over all nonzero `m : Fin 3 → ℤ` when `K`
is smooth and has strictly positive principal curvatures. -/
theorem exists_bounds_nowakCurvatureWeight (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hsm : _root_.SpaceForm.IsSmoothEuclideanDomain (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hpos : ∀ p ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ i : Fin 2,
        0 < _root_.SpaceForm.euclideanPrincipalCurvatures
          (K : Set (EuclideanSpace ℝ (Fin 3))) p i) :
    ∃ θ_lo θ_hi : ℝ, 0 < θ_lo ∧ θ_lo ≤ θ_hi ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 →
        θ_lo ≤ nowakCurvatureWeight K m ∧ nowakCurvatureWeight K m ≤ θ_hi := by
  obtain ⟨κ_lo, κ_hi, hκ_lo, hκ_le, hκ⟩ :=
    PaperLib.SpaceForm.exists_bounds_euclideanPrincipalCurvatures_of_pos
      (K : Set (EuclideanSpace ℝ (Fin 3))) hsm hpos
  refine ⟨2 / κ_hi, 2 / κ_lo, div_pos zero_lt_two (lt_of_lt_of_le hκ_lo hκ_le),
    div_le_div_of_nonneg_left zero_le_two hκ_lo hκ_le, fun m hm ↦ ?_⟩
  let mv : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ (m j : ℝ)
  have hmv : mv ≠ 0 := by
    intro h0; apply hm; ext j
    simpa [mv] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) h0
  have hfr : PaperLib.ConvexBody.supportPoint K mv ∈
      frontier (K : Set (EuclideanSpace ℝ (Fin 3))) :=
    PaperLib.ConvexBody.supportPoint_mem_frontier K hmv
  have h0 := hκ (PaperLib.ConvexBody.supportPoint K mv) hfr 0
  have h1 := hκ (PaperLib.ConvexBody.supportPoint K mv) hfr 1
  have hκ_hi : 0 < κ_hi := lt_of_lt_of_le hκ_lo hκ_le
  let P : ℝ := ∏ i : Fin 2, _root_.SpaceForm.euclideanPrincipalCurvatures
    (K : Set (EuclideanSpace ℝ (Fin 3))) (PaperLib.ConvexBody.supportPoint K mv) i
  have hP_lo : κ_lo ^ 2 ≤ P := by
    dsimp only [P]; rw [Fin.prod_univ_two, sq]
    exact mul_le_mul h0.1 h1.1 hκ_lo.le (le_trans hκ_lo.le h0.1)
  have hP_hi : P ≤ κ_hi ^ 2 := by
    dsimp only [P]; rw [Fin.prod_univ_two, sq]
    exact mul_le_mul h0.2 h1.2 (le_trans hκ_lo.le h1.1) hκ_hi.le
  have hsqrt_lo : κ_lo ≤ Real.sqrt P := by
    rw [← Real.sqrt_sq hκ_lo.le]; exact Real.sqrt_le_sqrt hP_lo
  have hsqrt_hi : Real.sqrt P ≤ κ_hi := by
    rw [← Real.sqrt_sq hκ_hi.le]; exact Real.sqrt_le_sqrt hP_hi
  rw [nowakCurvatureWeight_def]
  change 2 / κ_hi ≤ 2 / Real.sqrt P ∧ 2 / Real.sqrt P ≤ 2 / κ_lo
  exact ⟨div_le_div_of_nonneg_left zero_le_two (lt_of_lt_of_le hκ_lo hsqrt_lo) hsqrt_hi,
    div_le_div_of_nonneg_left zero_le_two hκ_lo hsqrt_lo⟩

/-- Nowak's Gaussian-damped trigonometric exponential sum
`∑_{0 < ‖m‖ ≤ R} (θ(m) / ‖m‖²) exp(-½ π² (log t)⁻¹ H(m)²) cos(2π H(m) t)`. -/
noncomputable def nowakExponentialSum (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (t R : ℝ) : ℝ :=
  ∑ m ∈ (intThreeBox R).filter
      (fun m ↦ m ≠ 0 ∧ ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ≤ R),
    nowakCurvatureWeight K m / (‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 2) *
      Real.exp (-(1 / 2 : ℝ) * Real.pi ^ 2 * (Real.log t)⁻¹ *
        K.innerSupportFun (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ^ 2) *
      Real.cos (2 * Real.pi *
        K.innerSupportFun (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) * t)

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.nowakExponentialSum`. -/
theorem nowakExponentialSum_def (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) (t R : ℝ) :
    nowakExponentialSum K t R =
      ∑ m ∈ (intThreeBox R).filter
          (fun m ↦ m ≠ 0 ∧ ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ≤ R),
        nowakCurvatureWeight K m / (‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * Real.pi ^ 2 * (Real.log t)⁻¹ *
            K.innerSupportFun (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ^ 2) *
          Real.cos (2 * Real.pi *
            K.innerSupportFun (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) * t) := by
  rw [nowakExponentialSum]

/-- **Nowak's Borel-mean asymptotic for lattice-point discrepancy of smooth strictly convex bodies
in ℝ³** (Nowak 1986, Arch. Math. 47, Eq. (13); Kühleitner–Nowak 2004, Arch. Math. 83, §2). For
every convex body `K ⊂ ℝ³` with `0 ∈ int(K)`, smooth `C^∞` boundary, and strictly positive
principal curvatures everywhere on `∂K`, and every `ε > 0`, the Borel mean
`B(t) = borelMean (latticePointDiscrepancy K) (log t)⁻¹ (t² log t)` satisfies
`|B(t) - (-(1/(2π)) * t * nowakExponentialSum K t (t^ε √(log t)))| ≤ C * t^(3/4 + ε)` for `t ≥ t₀`.
-/
theorem nowak_borelMean_latticePointDiscrepancy_asymptotic
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hK₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hsm : _root_.SpaceForm.IsSmoothEuclideanDomain (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hpos : ∀ p ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ i : Fin 2,
        0 < _root_.SpaceForm.euclideanPrincipalCurvatures
          (K : Set (EuclideanSpace ℝ (Fin 3))) p i) :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ C > 0, ∃ t₀ ≥ Real.exp 2,
        ∀ t : ℝ, t₀ ≤ t →
          |borelMean (latticePointDiscrepancy K) (Real.log t)⁻¹ (t ^ 2 * Real.log t) -
              (-(1 / (2 * Real.pi)) * t *
                nowakExponentialSum K t (t ^ ε * Real.sqrt (Real.log t)))| ≤
            C * t ^ ((3 / 4 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨C_FT, hCFT_pos, hFT0⟩ :=
    PaperLib.LatticePointDiscrepancy.exists_fourier_indicator_convexBody_asymptotic
      K hsm hpos (PaperLib.ConvexBody.supportPoint_mem K)
      (PaperLib.ConvexBody.inner_supportPoint_eq K)
  obtain ⟨C, hC_pos, t₀, ht₀, hcore⟩ :=
    PaperLib.LatticePointDiscrepancy.nowak_borelMean_asymptotic_core
      K hK₀ (nowakCurvatureWeight K) (exists_bounds_nowakCurvatureWeight K hsm hpos)
      ⟨C_FT, hCFT_pos, fun m hm ρ hρ hρm ↦ by
        rw [nowakCurvatureWeight_def K m, nowakCurvatureWeight_def K (-m)]
        exact hFT0 m hm ρ hρ hρm⟩ hε
  refine ⟨C, hC_pos, t₀, ht₀, fun t ht ↦ ?_⟩
  rw [nowakExponentialSum_def]
  exact hcore t ht

/-! ### 4. Unmarked Domain Witnesses Under Standard Lean Axioms -/

/-- Joint non-vacuity witness (unmarked): the closed unit $3$-ball
`ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one` satisfies every geometric and
curvature hypothesis of
`PaperLib.AnalyticNumberTheory.nowak_borelMean_latticePointDiscrepancy_asymptotic`, and its
curvature weight is identically `2` for every nonzero `m : Fin 3 → ℤ`. -/
theorem closedBall_unit_satisfies_nowak_hypotheses :
    let K := _root_.ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 zero_le_one
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 3))) ∧
      _root_.SpaceForm.IsSmoothEuclideanDomain (K : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (∀ p ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3))),
        ∀ i : Fin 2,
          0 < _root_.SpaceForm.euclideanPrincipalCurvatures
            (K : Set (EuclideanSpace ℝ (Fin 3))) p i) ∧
      (∀ m : Fin 3 → ℤ, m ≠ 0 → nowakCurvatureWeight K m = 2) := by
  intro K
  have hK_eq : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      _root_.SpaceForm.euclideanGeodesicBall 0 1 := by
    rw [_root_.ConvexBody.coe_closedBall, _root_.SpaceForm.euclideanGeodesicBall_def]
  refine ⟨?_, ?_, ?_, fun m hm ↦ nowakCurvatureWeight_closedBall_zero hm⟩
  · refine mem_interior.mpr ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
    rw [_root_.ConvexBody.coe_closedBall]
    exact Metric.ball_subset_closedBall
  · rw [hK_eq]; exact _root_.SpaceForm.isSmoothEuclideanDomain_geodesicBall 0 zero_lt_one
  · intro p hp i
    rw [hK_eq] at hp ⊢
    rw [_root_.SpaceForm.euclideanPrincipalCurvatures_geodesicBall 0 zero_lt_one hp i, inv_one]
    exact zero_lt_one

/-- The centered closed unit $3$-cube `[-1, 1]³` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def unitCube3 : ConvexBody (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1}
  convex' := fun x hx y hy a b ha hb hab i ↦ by
    have hxi := hx i
    have hyi := hy i
    change a * x i + b * y i ∈ Set.Icc (-1 : ℝ) 1
    exact ⟨by nlinarith [hxi.1, hyi.1], by nlinarith [hxi.2, hyi.2]⟩
  isCompact' := by
    have hclosed : IsClosed
        {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1} := by
      have heq : {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1} =
          ⋂ i : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
    have hsub : {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1} ⊆
        Metric.closedBall 0 3 := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : x 0 ^ 2 ≤ 1 := by have := hx 0; nlinarith [this.1, this.2]
        have h1 : x 1 ^ 2 ≤ 1 := by have := hx 1; nlinarith [this.1, this.2]
        have h2 : x 2 ^ 2 ≤ 1 := by have := hx 2; nlinarith [this.1, this.2]
        linarith
      exact le_of_sq_le_sq hsq (by norm_num)
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3).of_isClosed_subset hclosed hsub
  nonempty' := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Definitional unfolding of `PaperLib.AnalyticNumberTheory.unitCube3`. -/
theorem unitCube3_def :
    (unitCube3 : Set (EuclideanSpace ℝ (Fin 3))) =
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Membership characterization for `PaperLib.AnalyticNumberTheory.unitCube3`. -/
@[grind =]
theorem mem_unitCube3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitCube3 ↔ ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rfl

/-- Exact Euclidean volume of `PaperLib.AnalyticNumberTheory.unitCube3` (`vol([-1, 1]³) = 8`). -/
theorem unitCube3_volume :
    (MeasureTheory.volume (unitCube3 : Set (EuclideanSpace ℝ (Fin 3)))).toReal = 8 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hpre : (unitCube3 : Set (EuclideanSpace ℝ (Fin 3))) =
      e ⁻¹' Set.Icc (fun _ : Fin 3 ↦ (-1 : ℝ)) (fun _ : Fin 3 ↦ 1) := by
    ext x
    simp only [unitCube3_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
      measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi_toReal (fun _ ↦ by norm_num)]
  norm_num

/-- Non-smoothness witness (unmarked): `PaperLib.AnalyticNumberTheory.unitCube3` is not a smooth
Euclidean domain (`¬ SpaceForm.IsSmoothEuclideanDomain (unitCube3 : Set _)`) because no smooth
boundary chart can exist at the corner `(1, 1, 1)`. -/
theorem not_isSmoothEuclideanDomain_unitCube3 :
    ¬ _root_.SpaceForm.IsSmoothEuclideanDomain (unitCube3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hsm
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hp_mem : p ∈ unitCube3 := mem_unitCube3_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hp_fr : p ∈ frontier (unitCube3 : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine ⟨subset_closure hp_mem, fun hp_int ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
    let q : EuclideanSpace ℝ (Fin 3) := p + (r / 2) • EuclideanSpace.single 0 1
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, show q - p = (r / 2) • EuclideanSpace.single 0 (1 : ℝ) by
        dsimp only [q]; abel]
      rw [norm_smul, Real.norm_of_nonneg (half_pos hr).le, PiLp.norm_single, norm_one, mul_one]
      linarith
    have hq_mem : q ∈ unitCube3 := hball hq_ball
    have hq0 := (mem_unitCube3_iff.mp hq_mem 0).2
    have hq0_eq : q 0 = 1 + r / 2 := by simp [q, p]
    linarith
  obtain ⟨φ, ν, hc⟩ := hsm.2.2 p hp_fr
  obtain ⟨S, hS_cd, hS_fd, hS_mem⟩ := PaperLib.SpaceForm.exists_boundaryChart_signedDist_nbm hc
  have hS0 : S p = 0 := by
    have h0 := (PaperLib.SpaceForm.signedDist_comp_chart_eq_zero_nbm hS_cd hS_mem hc).self_of_nhds
    rcases hc with ⟨_, _, _, _, _, _, _, hφ0, _⟩
    simpa [hφ0] using h0
  have hν_nonneg : ∀ i : Fin 3, 0 ≤ ν 0 i := fun i ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ p - t • EuclideanSpace.single i 1
    have hγ : HasDerivAt γ (-EuclideanSpace.single i 1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ p + (-t) • EuclideanSpace.single i (1 : ℝ))
          (-EuclideanSpace.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add p
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [γ, sub_eq_add_neg, neg_smul]
    have hg : HasDerivAt (S ∘ γ) ⟪ν 0, -EuclideanSpace.single i 1⟫ 0 := by
      have hS_γ0 : HasFDerivAt S (innerSL ℝ (ν 0)) (γ 0) := by simpa [γ] using hS_fd
      exact hS_γ0.comp_hasDerivAt (0 : ℝ) hγ
    have hg0 : (S ∘ γ) 0 = 0 := by simpa [γ] using hS0
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S ∘ γ) t ≤ 0 := by
      have htend : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
        simpa [γ] using hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1), htend.eventually hS_mem]
        with t ht ht_iff
      refine ht_iff.mp (mem_unitCube3_iff.mpr fun k ↦ ?_)
      by_cases hk : k = i
      · subst hk; simp [γ]
        constructor <;> linarith [ht.1, ht.2]
      · simp [γ, hk]; norm_num
    have hderiv_le : ⟪ν 0, -EuclideanSpace.single i 1⟫ ≤ 0 := by
      refine le_of_tendsto hg.tendsto_slope_zero_right ?_
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin, hle]
        with t ht hgt
      have hgt' : (S ∘ γ) (0 + t) ≤ 0 := by simpa using hgt
      rw [hg0, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) hgt'
    have hin : ⟪ν 0, -EuclideanSpace.single i 1⟫ = -ν 0 i := by
      rw [inner_neg_right, EuclideanSpace.inner_single_right]
      simp
    linarith
  have hν_norm : ‖ν 0‖ = 1 := by
    rcases hc with ⟨r, hr, _, _, _, _, _, _, _, _, hν_orth, _⟩
    exact (hν_orth 0 (Metric.mem_ball_self hr)).1
  have hν_ne : ν 0 ≠ 0 := fun h0 ↦ by simp [h0] at hν_norm
  have hex_i₀ : ∃ i₀ : Fin 3, ν 0 i₀ ≠ 0 := by
    by_contra! h
    exact hν_ne (PiLp.ext h)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hi₀_pos : 0 < ν 0 i₀ := lt_of_le_of_ne (hν_nonneg i₀) hi₀.symm
  let j : Fin 3 := if i₀ = 0 then 1 else 0
  let v : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun k ↦ if k = j then (1 : ℝ) else if k = i₀ then -((ν 0 j + 1) / ν 0 i₀) else 0
  have hv_inner : ⟪ν 0, v⟫ = -1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases i₀ <;> dsimp only [j, v] <;> simp at hi₀_pos ⊢ <;>
      field_simp [hi₀_pos.ne'] <;> ring
  let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ p + t • v
  have hδ : HasDerivAt δ v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul ℝ v)
  have hS_δ : HasDerivAt (S ∘ δ) (-1) 0 := by
    have hS_δ0 : HasFDerivAt S (innerSL ℝ (ν 0)) (δ 0) := by simpa [δ] using hS_fd
    simpa [hv_inner] using hS_δ0.comp_hasDerivAt (0 : ℝ) hδ
  have hS_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), S (δ t) < 0 := by
    have hlt := hS_δ.tendsto_slope_zero_right.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin, hlt] with t ht hslope
    have h0 : S (δ 0) = 0 := by simpa [δ] using hS0
    change t⁻¹ * (S (δ (0 + t)) - S (δ 0)) < 0 at hslope
    rw [zero_add, h0, sub_zero] at hslope
    exact (mul_neg_iff.mp hslope).elim (fun h ↦ h.2)
      (fun h ↦ absurd (inv_pos.mpr ht) (not_lt.mpr h.1.le))
  have htend : Tendsto δ (𝓝[>] 0) (𝓝 p) := by
    simpa [δ] using hδ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht_pos, hSt, ht_iff⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (hS_neg.and (htend.eventually hS_mem))).exists
  have hδ_mem : δ t ∈ unitCube3 := ht_iff.mpr hSt.le
  have hδ_j := (mem_unitCube3_iff.mp hδ_mem j).2
  have hδ_j_eq : δ t j = 1 + t := by
    simp [δ, p, v]
  linarith

/-- Sharpness witness (unmarked): for the non-smooth cube
`PaperLib.AnalyticNumberTheory.unitCube3`, the lattice-point discrepancy attains
`P_cube(t) ≤ -(1 / 2) * t` at arbitrarily large `t`, violating the
`O(t^{11/16})` / `Ω_-(t^{1/2} (log t)^{1/3} ...)` regime of smooth strictly convex bodies. -/
theorem exists_latticePointDiscrepancy_unitCube3_le_neg_mul :
    ∀ t₀ : ℝ, ∃ t ≥ t₀, 0 < t ∧
      latticePointDiscrepancy unitCube3 t ≤ -(1 / 2 : ℝ) * t := by
  intro t₀
  let k : ℕ := max 2 (Nat.ceil (Real.sqrt (max t₀ 1)) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_real : Real.sqrt (max t₀ 1) ≤ (k : ℝ) := by
    have h1 : Nat.ceil (Real.sqrt (max t₀ 1)) ≤ k :=
      le_trans (Nat.le_succ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let s : ℝ := (k : ℝ) + 99 / 100
  have hs_pos : 0 < s := by positivity
  let t : ℝ := s ^ 2
  have ht_pos : 0 < t := sq_pos_of_pos hs_pos
  have ht_ge : t₀ ≤ t := by
    have h1 : Real.sqrt (max t₀ 1) ≤ s := by dsimp only [s]; linarith
    have h2 : max t₀ 1 ≤ t := by
      have := Real.sq_sqrt (by positivity : 0 ≤ max t₀ 1)
      dsimp only [t]
      nlinarith [Real.sqrt_nonneg (max t₀ 1)]
    exact le_trans (le_max_left t₀ 1) h2
  have hsqrt_t : Real.sqrt t = s := Real.sqrt_sq hs_pos.le
  have hsub : (unitCube3 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.closedBall 0 3 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have hx' := mem_unitCube3_iff.mp hx
      have h0 : x 0 ^ 2 ≤ 1 := by have := hx' 0; nlinarith [this.1, this.2]
      have h1 : x 1 ^ 2 ≤ 1 := by have := hx' 1; nlinarith [this.1, this.2]
      have h2 : x 2 ^ 2 ≤ 1 := by have := hx' 2; nlinarith [this.1, this.2]
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  classical
  have hcnt : latticePointCount (unitCube3 : Set (EuclideanSpace ℝ (Fin 3))) t =
      (2 * k + 1) ^ 3 := by
    rw [latticePointCount_of_nonneg _ ht_pos.le]
    let B : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(k : ℤ)) k
    have hset : {m : Fin 3 → ℤ | (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈
        Set.image (fun x ↦ Real.sqrt t • x) (unitCube3 : Set (EuclideanSpace ℝ (Fin 3)))} =
        (B : Set _) := by
      ext m
      dsimp only [B]
      rw [Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset]
      change (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ∈
          Real.sqrt t • (unitCube3 : Set (EuclideanSpace ℝ (Fin 3))) ↔ _
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by rw [hsqrt_t]; exact hs_pos.ne')]
      simp only [hsqrt_t, Finset.mem_Icc]
      refine forall_congr' fun i ↦ ?_
      have hcoord : (s⁻¹ • WithLp.toLp 2 (fun j : Fin 3 ↦ (m j : ℝ))) i = s⁻¹ * (m i : ℝ) := rfl
      rw [Set.mem_Icc, hcoord]
      constructor
      · intro hi
        have hlo : -s ≤ (m i : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hi.1 hs_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hm
          linarith
        have hhi : (m i : ℝ) ≤ s := by
          have hm := mul_le_mul_of_nonneg_left hi.2 hs_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hm
          linarith
        have hlo_int : (-(k : ℤ) - 1 : ℤ) < m i := by
          refine (Int.cast_lt (R := ℝ)).mp ?_
          push_cast; dsimp only [s] at hlo; linarith
        have hhi_int : m i < ((k : ℤ) + 1 : ℤ) := by
          refine (Int.cast_lt (R := ℝ)).mp ?_
          push_cast; dsimp only [s] at hhi; linarith
        omega
      · intro hi
        have h1 : -s ≤ (m i : ℝ) := by
          have : -(k : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hi.1
          dsimp only [s]; linarith
        have h2 : (m i : ℝ) ≤ s := by
          have : (m i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi.2
          dsimp only [s]; linarith
        have hs_inv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs_pos.le
        have hm1 := mul_le_mul_of_nonneg_left h1 hs_inv
        have hm2 := mul_le_mul_of_nonneg_left h2 hs_inv
        rw [mul_neg, inv_mul_cancel₀ hs_pos.ne'] at hm1
        rw [inv_mul_cancel₀ hs_pos.ne'] at hm2
        exact ⟨hm1, hm2⟩
    have hsmul_eq : Real.sqrt t • (unitCube3 : Set (EuclideanSpace ℝ (Fin 3))) =
        Set.image (fun x ↦ Real.sqrt t • x) (unitCube3 : Set (EuclideanSpace ℝ (Fin 3))) := rfl
    rw [hsmul_eq, hset, Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have hnat : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
    rw [hnat]
  have hrpow : t ^ (((3 : ℕ) : ℝ) / 2) = s ^ 3 := by
    dsimp only [t]
    rw [Nat.cast_ofNat, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
    norm_num
  refine ⟨t, ht_ge, ht_pos, ?_⟩
  rw [latticePointDiscrepancy_of_nonneg _ ht_pos.le, hcnt, unitCube3_volume, hrpow]
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hcast : (((2 * k + 1) ^ 3 : ℕ) : ℝ) = (2 * (k : ℝ) + 1) ^ 3 := by push_cast; ring
  rw [hcast]
  dsimp only [t, s]
  nlinarith [sq_nonneg ((k : ℝ) - 2)]

end PaperLib.AnalyticNumberTheory
