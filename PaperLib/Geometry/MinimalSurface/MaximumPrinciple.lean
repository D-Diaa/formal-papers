module

public import PaperLib.Geometry.MinimalSurface.MinimalGraph

/-!
# Maximum and Comparison Principles for Minimal Graphs

Second-derivative local extremum tests, quasilinear elliptic comparison principles, Dirichlet
uniqueness, affine and constant boundary barriers, and sharpness witnesses for minimal graphs
`u : ℝ² → ℝ` over planar domains `Ω ⊆ ℝ²`.

## Main declarations

- **Hessian & local extremum tests**: `fderiv_fderiv_apply_eq_partials`,
  `fderiv_fderiv_self_eq_partials`, `continuousOn_partials_of_contDiffOn`, linearity of second
  partials (`partial*_add`, `partial*_sub`, `partials_add_at`, `partials_sub_at`), first-derivative
  vanishing (`isLocalMin_partial*_eq_zero`, `isLocalMax_partial*_eq_zero`),
  `isLocalMin_hessian_nonneg`, `isLocalMax_hessian_nonpos`, and trace/determinant corollaries.
- **Comparison principles**: `minimalGraphOp_comparison_principle`,
  `minimalGraph_comparison_principle`, `minimalGraph_sub_le_of_frontier_sub_le`,
  `minimalGraph_abs_sub_le_of_frontier_abs_sub_le`, `subsolution_le_of_frontier_le`,
  `le_supersolution_of_le_frontier`.
- **Dirichlet uniqueness & barriers**: `minimalGraph_eq_of_eq_on_frontier`, affine barriers
  (`TauCeti.IsAffineGraphFunOn`, `TauCeti.IsAffineGraphFun`, explicit `a * x 0 + b * x 1 + c`),
  and constant, `Set.Icc m M`, and `|u x| ≤ M` bounds.
- **Witnesses**: `witness_scherk_saddle_at_zero`, `witness_paraboloid_localMin`,
  `witness_comparison_scherk_ball`, `witness_comparison_fails_unbounded`,
  `witness_comparison_fails_nonminimal`.
-/

public section

open scoped ContDiff RealInnerProductSpace Topology

namespace MinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Second-order partial calculus and local extremum Hessian tests -/

section SecondOrderCalculus
private theorem basis_decomp (w : ℝ²) :
    w = w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- Bilinear expansion of `D²v(x₀)(w₁, w₂)` in terms of `partialXX`, `partialXY`, `partialYY`. -/
theorem fderiv_fderiv_apply_eq_partials {v : ℝ² → ℝ} {x₀ : ℝ²} (hv : ContDiffAt ℝ 2 v x₀)
    (w₁ w₂ : ℝ²) :
    fderiv ℝ (fderiv ℝ v) x₀ w₁ w₂ =
      w₁ 0 * w₂ 0 * partialXX v x₀ + (w₁ 0 * w₂ 1 + w₁ 1 * w₂ 0) * partialXY v x₀ +
        w₁ 1 * w₂ 1 * partialYY v x₀ := by
  conv_lhs => rw [basis_decomp w₁, basis_decomp w₂]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [← partialXX_eq_fderiv_fderiv hv, ← partialXY_eq_fderiv_fderiv hv,
    ← partialXY_eq_fderiv_fderiv_swap hv, ← partialYY_eq_fderiv_fderiv hv]; ring

/-- Quadratic-form expansion of `D²v(x₀)(w, w)` in terms of second planar partials. -/
theorem fderiv_fderiv_self_eq_partials {v : ℝ² → ℝ} {x₀ : ℝ²} (hv : ContDiffAt ℝ 2 v x₀)
    (w : ℝ²) :
    fderiv ℝ (fderiv ℝ v) x₀ w w =
      w 0 ^ 2 * partialXX v x₀ + 2 * w 0 * w 1 * partialXY v x₀ + w 1 ^ 2 * partialYY v x₀ := by
  rw [fderiv_fderiv_apply_eq_partials hv w w]; ring

/-- If `u` is `C²` on an open set `Ω ⊆ ℝ²`, all five first and second partials are continuous. -/
theorem continuousOn_partials_of_contDiffOn {u : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (partialX u) Ω ∧ ContinuousOn (partialY u) Ω ∧
      ContinuousOn (partialXX u) Ω ∧ ContinuousOn (partialXY u) Ω ∧
      ContinuousOn (partialYY u) Ω := by
  obtain ⟨hpx, hpy⟩ := contDiffOn_partials_of_isOpen hΩ hu (m := 1) (by norm_num)
  obtain ⟨hpxx, hpxy⟩ := contDiffOn_partials_of_isOpen hΩ hpx (m := 0) (by norm_num)
  obtain ⟨_, hpyy⟩ := contDiffOn_partials_of_isOpen hΩ hpy (m := 0) (by norm_num)
  rw [show partialXX u = partialX (partialX u) from funext (partialXX_def u),
    show partialXY u = partialY (partialX u) from funext (partialXY_def u),
    show partialYY u = partialY (partialY u) from funext (partialYY_def u)]
  exact ⟨hpx.continuousOn, hpy.continuousOn, hpxx.continuousOn, hpxy.continuousOn,
    hpyy.continuousOn⟩

section LinearPartials
variable {u v : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
include hu hv
private theorem eventuallyEq_partialX_add :
    partialX (fun y ↦ u y + v y) =ᶠ[𝓝 x] fun y ↦ partialX u y + partialX v y := by
  filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y huy hvy
  exact partialX_add (huy.differentiableAt (by norm_num)) (hvy.differentiableAt (by norm_num))

private theorem eventuallyEq_partialY_add :
    partialY (fun y ↦ u y + v y) =ᶠ[𝓝 x] fun y ↦ partialY u y + partialY v y := by
  filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y huy hvy
  exact partialY_add (huy.differentiableAt (by norm_num)) (hvy.differentiableAt (by norm_num))

/-- Additivity of `partialXX` at a `C²` point `x`. -/
theorem partialXX_add : partialXX (fun y ↦ u y + v y) x = partialXX u x + partialXX v x := by
  rw [partialXX_def, partialX_congr_nhds (eventuallyEq_partialX_add hu hv),
    partialX_add (differentiableAt_partials_of_contDiffAt hu).1
      (differentiableAt_partials_of_contDiffAt hv).1, ← partialXX_def, ← partialXX_def]

/-- Additivity of `partialXY` at a `C²` point `x`. -/
theorem partialXY_add : partialXY (fun y ↦ u y + v y) x = partialXY u x + partialXY v x := by
  rw [partialXY_def, partialY_congr_nhds (eventuallyEq_partialX_add hu hv),
    partialY_add (differentiableAt_partials_of_contDiffAt hu).1
      (differentiableAt_partials_of_contDiffAt hv).1, ← partialXY_def, ← partialXY_def]

/-- Additivity of `partialYY` at a `C²` point `x`. -/
theorem partialYY_add : partialYY (fun y ↦ u y + v y) x = partialYY u x + partialYY v x := by
  rw [partialYY_def, partialY_congr_nhds (eventuallyEq_partialY_add hu hv),
    partialY_add (differentiableAt_partials_of_contDiffAt hu).2
      (differentiableAt_partials_of_contDiffAt hv).2, ← partialYY_def, ← partialYY_def]

/-- Subtractivity of `partialXX` at a `C²` point `x`. -/
theorem partialXX_sub : partialXX (fun y ↦ u y - v y) x = partialXX u x - partialXX v x := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, partialXX_neg] using partialXX_add (v := -v) hu hv.neg

/-- Subtractivity of `partialXY` at a `C²` point `x`. -/
theorem partialXY_sub : partialXY (fun y ↦ u y - v y) x = partialXY u x - partialXY v x := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, partialXY_neg] using partialXY_add (v := -v) hu hv.neg

/-- Subtractivity of `partialYY` at a `C²` point `x`. -/
theorem partialYY_sub : partialYY (fun y ↦ u y - v y) x = partialYY u x - partialYY v x := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, partialYY_neg] using partialYY_add (v := -v) hu hv.neg

/-- Bundled additivity of all first and second planar partials at a `C²` point `x`. -/
theorem partials_add_at :
    partialX (fun y ↦ u y + v y) x = partialX u x + partialX v x ∧
      partialY (fun y ↦ u y + v y) x = partialY u x + partialY v x ∧
      partialXX (fun y ↦ u y + v y) x = partialXX u x + partialXX v x ∧
      partialXY (fun y ↦ u y + v y) x = partialXY u x + partialXY v x ∧
      partialYY (fun y ↦ u y + v y) x = partialYY u x + partialYY v x :=
  ⟨partialX_add (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)),
    partialY_add (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)),
    partialXX_add hu hv, partialXY_add hu hv, partialYY_add hu hv⟩

/-- Bundled subtractivity of all first and second planar partials at a `C²` point `x`. -/
theorem partials_sub_at :
    partialX (fun y ↦ u y - v y) x = partialX u x - partialX v x ∧
      partialY (fun y ↦ u y - v y) x = partialY u x - partialY v x ∧
      partialXX (fun y ↦ u y - v y) x = partialXX u x - partialXX v x ∧
      partialXY (fun y ↦ u y - v y) x = partialXY u x - partialXY v x ∧
      partialYY (fun y ↦ u y - v y) x = partialYY u x - partialYY v x :=
  ⟨partialX_sub (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)),
    partialY_sub (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)),
    partialXX_sub hu hv, partialXY_sub hu hv, partialYY_sub hu hv⟩
end LinearPartials

variable {v : ℝ² → ℝ} {x₀ : ℝ²}
/-- At any local minimum `x₀`, `partialX v x₀ = 0` unconditionally. -/
theorem isLocalMin_partialX_eq_zero (hmin : IsLocalMin v x₀) : partialX v x₀ = 0 := by
  rw [partialX_def, hmin.fderiv_eq_zero, zero_apply]

/-- At any local minimum `x₀`, `partialY v x₀ = 0` unconditionally. -/
theorem isLocalMin_partialY_eq_zero (hmin : IsLocalMin v x₀) : partialY v x₀ = 0 := by
  rw [partialY_def, hmin.fderiv_eq_zero, zero_apply]

/-- At any local maximum `x₀`, `partialX v x₀ = 0` unconditionally. -/
theorem isLocalMax_partialX_eq_zero (hmax : IsLocalMax v x₀) : partialX v x₀ = 0 := by
  rw [partialX_def, hmax.fderiv_eq_zero, zero_apply]

/-- At any local maximum `x₀`, `partialY v x₀ = 0` unconditionally. -/
theorem isLocalMax_partialY_eq_zero (hmax : IsLocalMax v x₀) : partialY v x₀ = 0 := by
  rw [partialY_def, hmax.fderiv_eq_zero, zero_apply]

private theorem sq_le_mul_of_quadForm_nonneg {a b c : ℝ}
    (hq : ∀ w : ℝ², 0 ≤ w 0 ^ 2 * a + 2 * w 0 * w 1 * b + w 1 ^ 2 * c) : b ^ 2 ≤ a * c := by
  rcases (by simpa using hq (EuclideanSpace.single 0 1) : 0 ≤ a).eq_or_lt with rfl | ha_pos
  · have hb : b = 0 := by
      by_contra hb_ne; let t : ℝ := -((|c| + 1) / (2 * b))
      have h := hq (WithLp.toLp 2 ![t, 1])
      change 0 ≤ t ^ 2 * 0 + 2 * t * 1 * b + 1 ^ 2 * c at h
      have hcalc : 2 * t * b = -(|c| + 1) := by dsimp only [t]; field_simp [hb_ne]
      linarith [le_abs_self c]
    simp [hb]
  · have h := hq (WithLp.toLp 2 ![-b, a])
    change 0 ≤ (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * c at h
    linarith [nonneg_of_mul_nonneg_right (show 0 ≤ a * (a * c - b ^ 2) by linarith) ha_pos]

section LocalMinTest
variable (hv : ContDiffAt ℝ 2 v x₀) (hmin : IsLocalMin v x₀)
include hv hmin
/-- **Second-Derivative Test at an Interior Local Minimum**: if `v : ℝ² → ℝ` is `C²` at `x₀` and
attains a local minimum at `x₀`, then `v_x(x₀) = v_y(x₀) = 0` and the Hessian quadratic form is
positive semidefinite at `x₀`. -/
theorem isLocalMin_hessian_nonneg :
    partialX v x₀ = 0 ∧ partialY v x₀ = 0 ∧
      ∀ w : ℝ², 0 ≤ w 0 ^ 2 * partialXX v x₀ +
        2 * w 0 * w 1 * partialXY v x₀ + w 1 ^ 2 * partialYY v x₀ := by
  refine ⟨isLocalMin_partialX_eq_zero hmin, isLocalMin_partialY_eq_zero hmin, fun w ↦ ?_⟩
  rw [← fderiv_fderiv_self_eq_partials hv w]
  exact TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
    ((hv.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)) hmin w

/-- At a `C²` local minimum `x₀`, `0 ≤ partialXX v x₀`. -/
theorem isLocalMin_partialXX_nonneg : 0 ≤ partialXX v x₀ := by
  simpa using (isLocalMin_hessian_nonneg hv hmin).2.2 (EuclideanSpace.single 0 1)

/-- At a `C²` local minimum `x₀`, `0 ≤ partialYY v x₀`. -/
theorem isLocalMin_partialYY_nonneg : 0 ≤ partialYY v x₀ := by
  simpa using (isLocalMin_hessian_nonneg hv hmin).2.2 (EuclideanSpace.single 1 1)

/-- At a `C²` local minimum `x₀`, the Laplacian `partialXX v x₀ + partialYY v x₀` is nonnegative. -/
theorem isLocalMin_hessian_trace_nonneg : 0 ≤ partialXX v x₀ + partialYY v x₀ :=
  add_nonneg (isLocalMin_partialXX_nonneg hv hmin) (isLocalMin_partialYY_nonneg hv hmin)

/-- At a `C²` local minimum `x₀`, `partialXY v x₀ ^ 2 ≤ partialXX v x₀ * partialYY v x₀`. -/
theorem isLocalMin_hessian_det_nonneg : partialXY v x₀ ^ 2 ≤ partialXX v x₀ * partialYY v x₀ :=
  sq_le_mul_of_quadForm_nonneg (isLocalMin_hessian_nonneg hv hmin).2.2
end LocalMinTest

section LocalMaxTest
variable (hv : ContDiffAt ℝ 2 v x₀) (hmax : IsLocalMax v x₀)
include hv hmax
/-- **Second-Derivative Test at an Interior Local Maximum**: if `v : ℝ² → ℝ` is `C²` at `x₀` and
attains a local maximum at `x₀`, then `v_x(x₀) = v_y(x₀) = 0` and the Hessian quadratic form is
negative semidefinite at `x₀`. -/
theorem isLocalMax_hessian_nonpos :
    partialX v x₀ = 0 ∧ partialY v x₀ = 0 ∧
      ∀ w : ℝ², w 0 ^ 2 * partialXX v x₀ +
        2 * w 0 * w 1 * partialXY v x₀ + w 1 ^ 2 * partialYY v x₀ ≤ 0 := by
  obtain ⟨hx, hy, hq⟩ := isLocalMin_hessian_nonneg (v := -v) hv.neg hmax.neg
  rw [partialX_neg, neg_eq_zero] at hx; rw [partialY_neg, neg_eq_zero] at hy
  exact ⟨hx, hy, fun w ↦ by
    have hw := hq w; rw [partialXX_neg, partialXY_neg, partialYY_neg] at hw; linarith⟩

/-- At a `C²` local maximum `x₀`, `partialXX v x₀ ≤ 0`. -/
theorem isLocalMax_partialXX_nonpos : partialXX v x₀ ≤ 0 := by
  have h := isLocalMin_partialXX_nonneg (v := -v) hv.neg hmax.neg; rw [partialXX_neg] at h; linarith

/-- At a `C²` local maximum `x₀`, `partialYY v x₀ ≤ 0`. -/
theorem isLocalMax_partialYY_nonpos : partialYY v x₀ ≤ 0 := by
  have h := isLocalMin_partialYY_nonneg (v := -v) hv.neg hmax.neg; rw [partialYY_neg] at h; linarith

/-- At a `C²` local maximum `x₀`, the Laplacian `partialXX v x₀ + partialYY v x₀` is nonpositive. -/
theorem isLocalMax_hessian_trace_nonpos : partialXX v x₀ + partialYY v x₀ ≤ 0 :=
  add_nonpos (isLocalMax_partialXX_nonpos hv hmax) (isLocalMax_partialYY_nonpos hv hmax)

/-- At a `C²` local maximum `x₀`, `partialXY v x₀ ^ 2 ≤ partialXX v x₀ * partialYY v x₀`. -/
theorem isLocalMax_hessian_det_nonneg : partialXY v x₀ ^ 2 ≤ partialXX v x₀ * partialYY v x₀ := by
  have h := isLocalMin_hessian_det_nonneg (v := -v) hv.neg hmax.neg
  simp only [partialXX_neg, partialXY_neg, partialYY_neg, neg_sq, neg_mul_neg] at h; exact h
end LocalMaxTest
end SecondOrderCalculus

/-! ### 2. Comparison principle for the minimal graph operator -/

section ComparisonPrinciple
private theorem expBarrier_partials (η Λ : ℝ) (x : ℝ²) :
    let ψ : ℝ² → ℝ := fun y ↦ η * Real.exp (Λ * y 0)
    ContDiff ℝ 2 ψ ∧ partialX ψ x = Λ * (η * Real.exp (Λ * x 0)) ∧ partialY ψ x = 0 ∧
      partialXX ψ x = Λ ^ 2 * (η * Real.exp (Λ * x 0)) ∧
      partialXY ψ x = 0 ∧ partialYY ψ x = 0 := by
  intro ψ
  have hdf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ η * Real.exp (Λ * s))
      (Λ * (η * Real.exp (Λ * t))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Λ * s) Λ t := by
      simpa using (hasDerivAt_id' t).const_mul Λ
    convert hlin.exp.const_mul η using 1; ring
  have hψ_sep : ψ = fun y : ℝ² ↦ η * Real.exp (Λ * y 0) + (0 : ℝ) := by ext y; simp [ψ]
  have hpx : ∀ z : ℝ², partialX ψ z = Λ * (η * Real.exp (Λ * z 0)) := fun z ↦ by
    rw [hψ_sep]; exact partialX_separable (hdf (z 0)) (hasDerivAt_const (z 1) 0)
  have hpy : ∀ z : ℝ², partialY ψ z = 0 := fun z ↦ by
    rw [hψ_sep]; exact partialY_separable (hdf (z 0)) (hasDerivAt_const (z 1) 0)
  have hpx_fn : partialX ψ = fun y : ℝ² ↦ Λ * (η * Real.exp (Λ * y 0)) + (0 : ℝ) := by
    ext z; simp [hpx z]
  have hd_px : HasDerivAt (fun s : ℝ ↦ Λ * (η * Real.exp (Λ * s)))
      (Λ ^ 2 * (η * Real.exp (Λ * x 0))) (x 0) := by convert (hdf (x 0)).const_mul Λ using 1; ring
  exact ⟨contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)), hpx x, hpy x,
    by rw [partialXX_def, hpx_fn]; exact partialX_separable hd_px (hasDerivAt_const (x 1) 0),
    by rw [partialXY_def, hpx_fn]; exact partialY_separable hd_px (hasDerivAt_const (x 1) 0),
    by rw [partialYY_def, funext hpy, partialY_const]⟩

private theorem isCompact_superlevel_subset {Ω : Set ℝ²} {u₁ u₂ : ℝ² → ℝ} {δ : ℝ}
    (hΩ_open : IsOpen Ω) (hcl_compact : IsCompact (closure Ω))
    (hc₁ : ContinuousOn u₁ (closure Ω)) (hc₂ : ContinuousOn u₂ (closure Ω))
    (hbdry : ∀ x ∈ frontier Ω, u₁ x ≤ u₂ x) (hδ : 0 < δ) :
    IsCompact {x ∈ closure Ω | δ / 2 ≤ u₁ x - u₂ x} ∧
      {x ∈ closure Ω | δ / 2 ≤ u₁ x - u₂ x} ⊆ Ω := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have : CompactSpace ↥(closure Ω) := isCompact_iff_compactSpace.mp hcl_compact
    have hcl : IsClosed {p : ↥(closure Ω) | δ / 2 ≤ u₁ p.1 - u₂ p.1} :=
      isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp (hc₁.sub hc₂))
    rw [show {x ∈ closure Ω | δ / 2 ≤ u₁ x - u₂ x} =
        Subtype.val '' {p : ↥(closure Ω) | δ / 2 ≤ u₁ p.1 - u₂ p.1} from by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
      exact ⟨fun hx ↦ ⟨x, hx.1, hx.2, rfl⟩, fun ⟨_, hx1, hx2, heq⟩ ↦ heq ▸ ⟨hx1, hx2⟩⟩]
    exact hcl.isCompact.image continuous_subtype_val
  · by_contra hxΩ; linarith [hbdry x (by rw [hΩ_open.frontier_eq]; exact ⟨hx.1, hxΩ⟩), hx.2]

private theorem comparison_contradiction_at_max {u₁ u₂ : ℝ² → ℝ} {x₀ : ℝ²} {η Λ M : ℝ}
    (hη : 0 < η) (hΛ : 0 < Λ) (hΛ_gt : M < Λ)
    (hu₁ : ContDiffAt ℝ 2 u₁ x₀) (hu₂ : ContDiffAt ℝ 2 u₂ x₀)
    (hpde : minimalGraphOp u₂ x₀ ≤ minimalGraphOp u₁ x₀)
    (hbound : 2 * |partialY u₂ x₀| * |partialXY u₂ x₀| +
      (|partialX u₁ x₀| + |partialX u₂ x₀|) * |partialYY u₂ x₀| ≤ M)
    (hmax : IsLocalMax (fun x ↦ (u₁ x - u₂ x) + η * Real.exp (Λ * x 0)) x₀) : False := by
  obtain ⟨hc2_ψ, hψ_x, hψ_y, hψ_xx, hψ_xy, hψ_yy⟩ := expBarrier_partials η Λ x₀
  have hc2_diff : ContDiffAt ℝ 2 (fun y ↦ u₁ y - u₂ y) x₀ := hu₁.sub hu₂
  obtain ⟨hΦ_x0, hΦ_y0, hΦ_hess⟩ := isLocalMax_hessian_nonpos (hc2_diff.add hc2_ψ.contDiffAt) hmax
  obtain ⟨hd_x, hd_y, hd_xx, hd_xy, hd_yy⟩ := partials_sub_at hu₁ hu₂
  obtain ⟨ha_x, ha_y, ha_xx, ha_xy, ha_yy⟩ := partials_add_at hc2_diff hc2_ψ.contDiffAt
  set E₀ : ℝ := η * Real.exp (Λ * x₀ 0)
  set p₁ : ℝ := partialX u₁ x₀; set p₂ : ℝ := partialX u₂ x₀; set q : ℝ := partialY u₂ x₀
  set Hxx : ℝ := partialXX u₁ x₀ - partialXX u₂ x₀
  set Hxy : ℝ := partialXY u₁ x₀ - partialXY u₂ x₀
  set Hyy : ℝ := partialYY u₁ x₀ - partialYY u₂ x₀
  have hq_eq : partialY u₁ x₀ = q := by linarith [hΦ_y0, ha_y, hd_y, hψ_y]
  have hp_diff : p₁ - p₂ = -(Λ * E₀) := by linarith [hΦ_x0, ha_x, hd_x, hψ_x]
  have hw1 : Hxx + Λ ^ 2 * E₀ ≤ 0 := by
    simpa [ha_xx, hd_xx, hψ_xx, ha_xy, hd_xy, hψ_xy, ha_yy, hd_yy, hψ_yy, Hxx, E₀] using
      hΦ_hess (EuclideanSpace.single 0 1)
  have hw2 : Hyy ≤ 0 := by
    simpa [ha_xx, hd_xx, hψ_xx, ha_xy, hd_xy, hψ_xy, ha_yy, hd_yy, hψ_yy, Hyy] using
      hΦ_hess (EuclideanSpace.single 1 1)
  have hw3 : q ^ 2 * (Hxx + Λ ^ 2 * E₀) - 2 * p₁ * q * Hxy + p₁ ^ 2 * Hyy ≤ 0 := by
    have h := hΦ_hess (WithLp.toLp 2 ![q, -p₁])
    rw [ha_xx, hd_xx, hψ_xx, ha_xy, hd_xy, hψ_xy, add_zero, ha_yy, hd_yy, hψ_yy, add_zero] at h
    change q ^ 2 * (Hxx + Λ ^ 2 * E₀) + 2 * q * (-p₁) * Hxy + (-p₁) ^ 2 * Hyy ≤ 0 at h; linarith
  have hdiff_id : (1 + q ^ 2) * Hxx - 2 * p₁ * q * Hxy + (1 + p₁ ^ 2) * Hyy =
      (minimalGraphOp u₁ x₀ - minimalGraphOp u₂ x₀) +
        2 * (p₁ - p₂) * q * partialXY u₂ x₀ - (p₁ - p₂) * (p₁ + p₂) * partialYY u₂ x₀ := by
    rw [minimalGraphOp_def, minimalGraphOp_def, hq_eq]; dsimp only [Hxx, Hxy, Hyy, p₁, p₂, q]; ring
  have hmain : (1 + q ^ 2) * Λ ^ 2 * E₀ ≤
      Λ * E₀ * (2 * q * partialXY u₂ x₀ - (p₁ + p₂) * partialYY u₂ x₀) := by
    have hsum : ((1 + q ^ 2) * Hxx - 2 * p₁ * q * Hxy + (1 + p₁ ^ 2) * Hyy) +
        (1 + q ^ 2) * Λ ^ 2 * E₀ ≤ 0 := by linarith
    rw [hdiff_id, hp_diff] at hsum; linarith
  have hterm1 : 2 * q * partialXY u₂ x₀ ≤ 2 * |q| * |partialXY u₂ x₀| := by
    have h := le_abs_self (q * partialXY u₂ x₀); rw [abs_mul] at h; linarith
  have hterm2 : -(p₁ + p₂) * partialYY u₂ x₀ ≤ (|p₁| + |p₂|) * |partialYY u₂ x₀| :=
    (le_abs_self _).trans <| by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right (abs_add_le p₁ p₂) (abs_nonneg _)
  have hΛE₀ : 0 < Λ * E₀ := mul_pos hΛ (mul_pos hη (Real.exp_pos _))
  have hsq : 0 ≤ q ^ 2 * Λ ^ 2 * E₀ := by positivity
  have hΛ2 : Λ * E₀ * Λ ≤ Λ * E₀ * M :=
    (show Λ * E₀ * Λ ≤ (1 + q ^ 2) * Λ ^ 2 * E₀ by linarith).trans
      (hmain.trans (mul_le_mul_of_nonneg_left (by linarith) hΛE₀.le))
  linarith [le_of_mul_le_mul_left hΛ2 hΛE₀]

/-- **Quasilinear Elliptic Comparison Principle for `minimalGraphOp`**: let `Ω ⊆ ℝ²` be a bounded
open set, and let `u₁, u₂ : ℝ² → ℝ` be `C²` on `Ω` and continuous on `closure Ω`. If
`minimalGraphOp u₂ x ≤ minimalGraphOp u₁ x` on `Ω` (subsolution `u₁` vs supersolution `u₂`) and
`u₁ x ≤ u₂ x` on `frontier Ω`, then `u₁ x ≤ u₂ x` for all `x ∈ closure Ω`. -/
theorem minimalGraphOp_comparison_principle {Ω : Set ℝ²} {u₁ u₂ : ℝ² → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hu₁ : ContDiffOn ℝ 2 u₁ Ω) (hu₂ : ContDiffOn ℝ 2 u₂ Ω)
    (hc₁ : ContinuousOn u₁ (closure Ω)) (hc₂ : ContinuousOn u₂ (closure Ω))
    (hpde : ∀ x ∈ Ω, minimalGraphOp u₂ x ≤ minimalGraphOp u₁ x)
    (hbdry : ∀ x ∈ frontier Ω, u₁ x ≤ u₂ x) :
    ∀ x ∈ closure Ω, u₁ x ≤ u₂ x := by
  intro x_star hx_star; by_contra! hlt
  set δ : ℝ := u₁ x_star - u₂ x_star; have hδ : 0 < δ := sub_pos.mpr hlt
  have hcl_compact : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  obtain ⟨hK_compact, hK_sub⟩ := isCompact_superlevel_subset hΩ_open hcl_compact hc₁ hc₂ hbdry hδ
  obtain ⟨hc1x, _, _, _, _⟩ := continuousOn_partials_of_contDiffOn hΩ_open hu₁
  obtain ⟨hc2x, hc2y, _, hc2xy, hc2yy⟩ := continuousOn_partials_of_contDiffOn hΩ_open hu₂
  let Bfn : ℝ² → ℝ := fun x ↦
    2 * |partialY u₂ x| * |partialXY u₂ x| + (|partialX u₁ x| + |partialX u₂ x|) * |partialYY u₂ x|
  have hB_cont : ContinuousOn Bfn Ω :=
    ((continuousOn_const.mul hc2y.abs).mul hc2xy.abs).add ((hc1x.abs.add hc2x.abs).mul hc2yy.abs)
  obtain ⟨xB, _, hxB_max⟩ :=
    hK_compact.exists_isMaxOn ⟨x_star, hx_star, by linarith⟩ (hB_cont.mono hK_sub)
  let M : ℝ := max (Bfn xB) 0; let Λ : ℝ := M + 1
  have hΛ_pos : 0 < Λ := by linarith [le_max_right (Bfn xB) 0]
  have hexp_cont : Continuous (fun x : ℝ² ↦ Real.exp (Λ * x 0)) :=
    Real.continuous_exp.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
  obtain ⟨xE, _, hxE_max⟩ := hcl_compact.exists_isMaxOn ⟨x_star, hx_star⟩ hexp_cont.continuousOn
  let Emax : ℝ := Real.exp (Λ * xE 0); have hEmax_pos : 0 < Emax := Real.exp_pos _
  let η : ℝ := δ / (4 * Emax); have hη_pos : 0 < η := div_pos hδ (by positivity)
  have hψ_le : ∀ x ∈ closure Ω, η * Real.exp (Λ * x 0) ≤ δ / 4 := fun x hx ↦
    (mul_le_mul_of_nonneg_left (hxE_max hx) hη_pos.le).trans_eq (by
      dsimp only [η, Emax]; field_simp [hEmax_pos.ne'])
  let Φ : ℝ² → ℝ := fun x ↦ (u₁ x - u₂ x) + η * Real.exp (Λ * x 0)
  have hΦ_cont : ContinuousOn Φ (closure Ω) :=
    (hc₁.sub hc₂).add (continuous_const.mul hexp_cont).continuousOn
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hcl_compact.exists_isMaxOn ⟨x_star, hx_star⟩ hΦ_cont
  have hΦ_gt : δ < Φ x₀ := lt_of_lt_of_le (by
    have := mul_pos hη_pos (Real.exp_pos (Λ * x_star 0)); dsimp only [Φ]; linarith)
    (hx₀_max hx_star)
  have hx₀_K : x₀ ∈ {x ∈ closure Ω | δ / 2 ≤ u₁ x - u₂ x} := ⟨hx₀_cl, by linarith [hψ_le x₀ hx₀_cl]⟩
  have hx₀_Ω : x₀ ∈ Ω := hK_sub hx₀_K
  have hloc_max : IsLocalMax Φ x₀ := by
    change ∀ᶠ x in 𝓝 x₀, Φ x ≤ Φ x₀
    filter_upwards [hΩ_open.mem_nhds hx₀_Ω] with x hx; exact hx₀_max (subset_closure hx)
  exact comparison_contradiction_at_max hη_pos hΛ_pos (by linarith)
    (hu₁.contDiffAt (hΩ_open.mem_nhds hx₀_Ω)) (hu₂.contDiffAt (hΩ_open.mem_nhds hx₀_Ω))
    (hpde x₀ hx₀_Ω) ((hxB_max hx₀_K).trans (le_max_left _ _)) hloc_max

section MinimalPair
variable {Ω : Set ℝ²} {u₁ u₂ : ℝ² → ℝ}
  (hΩ_bdd : Bornology.IsBounded Ω) (hu₁ : IsMinimalGraphOn u₁ Ω) (hu₂ : IsMinimalGraphOn u₂ Ω)
  (hc₁ : ContinuousOn u₁ (closure Ω)) (hc₂ : ContinuousOn u₂ (closure Ω))
include hΩ_bdd hu₁ hu₂ hc₁ hc₂
/-- **Comparison Principle for Minimal Graphs**: if `Ω ⊆ ℝ²` is bounded and open, `u₁` and `u₂`
are minimal graphs on `Ω` that are continuous on `closure Ω`, and `u₁ ≤ u₂` on `frontier Ω`, then
`u₁ ≤ u₂` everywhere on `closure Ω`. -/
theorem minimalGraph_comparison_principle (hbdry : ∀ x ∈ frontier Ω, u₁ x ≤ u₂ x) :
    ∀ x ∈ closure Ω, u₁ x ≤ u₂ x :=
  minimalGraphOp_comparison_principle hu₁.isOpen_domain hΩ_bdd hu₁.contDiffOn hu₂.contDiffOn
    hc₁ hc₂ (fun x hx ↦ by rw [hu₁.minimal_pde x hx, hu₂.minimal_pde x hx]) hbdry

/-- Vertical-offset comparison: if `u₁ x - u₂ x ≤ C` on `frontier Ω`, then `u₁ x - u₂ x ≤ C`
everywhere on `closure Ω`. -/
theorem minimalGraph_sub_le_of_frontier_sub_le {C : ℝ}
    (hbdry : ∀ x ∈ frontier Ω, u₁ x - u₂ x ≤ C) : ∀ x ∈ closure Ω, u₁ x - u₂ x ≤ C := fun x hx ↦ by
  have h := minimalGraph_comparison_principle hΩ_bdd hu₁ (hu₂.add_const C) hc₁
    (hc₂.add continuousOn_const) (fun y hy ↦ sub_le_iff_le_add'.mp (hbdry y hy)) x hx
  linarith

/-- **`L∞`-Contraction Stability for Minimal Graphs**: if `|u₁ x - u₂ x| ≤ C` on `frontier Ω`,
then `|u₁ x - u₂ x| ≤ C` everywhere on `closure Ω`. -/
theorem minimalGraph_abs_sub_le_of_frontier_abs_sub_le {C : ℝ}
    (hbdry : ∀ x ∈ frontier Ω, |u₁ x - u₂ x| ≤ C) :
    ∀ x ∈ closure Ω, |u₁ x - u₂ x| ≤ C := fun x hx ↦ by
  rw [abs_le]
  have h1 := minimalGraph_sub_le_of_frontier_sub_le hΩ_bdd hu₁ hu₂ hc₁ hc₂
    (fun y hy ↦ (abs_le.mp (hbdry y hy)).2) x hx
  have h2 := minimalGraph_sub_le_of_frontier_sub_le hΩ_bdd hu₂ hu₁ hc₂ hc₁
    (fun y hy ↦ by linarith [(abs_le.mp (hbdry y hy)).1]) x hx
  exact ⟨by linarith, h1⟩
end MinimalPair

section SubSuperBounds
variable {Ω : Set ℝ²} {u : ℝ² → ℝ} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
  (hu : ContDiffOn ℝ 2 u Ω) (hc : ContinuousOn u (closure Ω))
include hΩ_open hΩ_bdd hu hc
/-- Constant maximum principle for `C²` subsolutions (`0 ≤ minimalGraphOp u`). -/
theorem subsolution_le_of_frontier_le {M : ℝ} (hsub : ∀ x ∈ Ω, 0 ≤ minimalGraphOp u x)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ M) : ∀ x ∈ closure Ω, u x ≤ M :=
  minimalGraphOp_comparison_principle hΩ_open hΩ_bdd hu contDiffOn_const hc continuousOn_const
    (fun x hx ↦ by rw [minimalGraphOp_const]; exact hsub x hx) hbdry

/-- Constant minimum principle for `C²` supersolutions (`minimalGraphOp u ≤ 0`). -/
theorem le_supersolution_of_le_frontier {m : ℝ} (hsup : ∀ x ∈ Ω, minimalGraphOp u x ≤ 0)
    (hbdry : ∀ x ∈ frontier Ω, m ≤ u x) : ∀ x ∈ closure Ω, m ≤ u x :=
  minimalGraphOp_comparison_principle hΩ_open hΩ_bdd contDiffOn_const hu continuousOn_const hc
    (fun x hx ↦ by rw [minimalGraphOp_const]; exact hsup x hx) hbdry
end SubSuperBounds
end ComparisonPrinciple

/-! ### 3. Dirichlet uniqueness and affine / constant boundary barriers -/

section DirichletAndBarriers
/-- **Dirichlet Uniqueness for Minimal Graphs**: two minimal graphs on a bounded open set `Ω ⊆ ℝ²`
that are continuous on `closure Ω` and agree on `frontier Ω` coincide on `closure Ω`. -/
theorem minimalGraph_eq_of_eq_on_frontier {Ω : Set ℝ²} {u₁ u₂ : ℝ² → ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hu₁ : IsMinimalGraphOn u₁ Ω) (hu₂ : IsMinimalGraphOn u₂ Ω)
    (hc₁ : ContinuousOn u₁ (closure Ω)) (hc₂ : ContinuousOn u₂ (closure Ω))
    (hbdry : ∀ x ∈ frontier Ω, u₁ x = u₂ x) : ∀ x ∈ closure Ω, u₁ x = u₂ x := fun x hx ↦
  le_antisymm
    (minimalGraph_comparison_principle hΩ_bdd hu₁ hu₂ hc₁ hc₂ (fun y hy ↦ (hbdry y hy).le) x hx)
    (minimalGraph_comparison_principle hΩ_bdd hu₂ hu₁ hc₂ hc₁ (fun y hy ↦ (hbdry y hy).ge) x hx)

private theorem continuousOn_of_isAffineGraphFunOn {s : Set ℝ²} {v : ℝ² → ℝ}
    (hv : TauCeti.IsAffineGraphFunOn s v) : ContinuousOn v s := by
  rcases TauCeti.isAffineGraphFunOn_iff.mp hv with ⟨a, c, heq⟩
  exact (continuous_const.add (continuous_const.inner continuous_id)).continuousOn.congr heq

private theorem continuous_affine (a b c : ℝ) :
    Continuous (fun x : ℝ² ↦ a * x 0 + b * x 1 + c) :=
  ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
    (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).add continuous_const

section SingleGraphBarriers
variable {Ω : Set ℝ²} {u : ℝ² → ℝ}
  (hΩ_bdd : Bornology.IsBounded Ω) (hu : IsMinimalGraphOn u Ω)
  (hc : ContinuousOn u (closure Ω))
include hΩ_bdd hu hc
/-- Upper affine barrier for `TauCeti.IsAffineGraphFunOn (closure Ω) v`. -/
theorem minimalGraph_le_of_isAffineGraphFunOn {v : ℝ² → ℝ}
    (hv : TauCeti.IsAffineGraphFunOn (closure Ω) v) (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x :=
  minimalGraph_comparison_principle hΩ_bdd hu
    (isMinimalGraphOn_of_isAffineGraphFunOn hu.isOpen_domain (hv.mono_set subset_closure))
    hc (continuousOn_of_isAffineGraphFunOn hv) hbdry

/-- Lower affine barrier for `TauCeti.IsAffineGraphFunOn (closure Ω) v`. -/
theorem isAffineGraphFunOn_le_minimalGraph {v : ℝ² → ℝ}
    (hv : TauCeti.IsAffineGraphFunOn (closure Ω) v) (hbdry : ∀ x ∈ frontier Ω, v x ≤ u x) :
    ∀ x ∈ closure Ω, v x ≤ u x :=
  minimalGraph_comparison_principle hΩ_bdd
    (isMinimalGraphOn_of_isAffineGraphFunOn hu.isOpen_domain (hv.mono_set subset_closure))
    hu (continuousOn_of_isAffineGraphFunOn hv) hc hbdry

/-- Minimal graph agreeing on `frontier Ω` with an affine function `v` coincides with `v`. -/
theorem minimalGraph_eq_of_isAffineGraphFunOn {v : ℝ² → ℝ}
    (hv : TauCeti.IsAffineGraphFunOn (closure Ω) v) (hbdry : ∀ x ∈ frontier Ω, u x = v x) :
    ∀ x ∈ closure Ω, u x = v x :=
  minimalGraph_eq_of_eq_on_frontier hΩ_bdd hu
    (isMinimalGraphOn_of_isAffineGraphFunOn hu.isOpen_domain (hv.mono_set subset_closure))
    hc (continuousOn_of_isAffineGraphFunOn hv) hbdry

/-- Upper affine-plane barrier bound for a globally affine function `TauCeti.IsAffineGraphFun v`. -/
theorem minimalGraph_le_of_isAffineGraphFun {v : ℝ² → ℝ}
    (hv : TauCeti.IsAffineGraphFun v) (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x :=
  minimalGraph_le_of_isAffineGraphFunOn hΩ_bdd hu hc (hv.isAffineGraphFunOn (closure Ω)) hbdry

/-- Lower affine-plane barrier bound for a globally affine function `TauCeti.IsAffineGraphFun v`. -/
theorem isAffineGraphFun_le_minimalGraph {v : ℝ² → ℝ}
    (hv : TauCeti.IsAffineGraphFun v) (hbdry : ∀ x ∈ frontier Ω, v x ≤ u x) :
    ∀ x ∈ closure Ω, v x ≤ u x :=
  isAffineGraphFunOn_le_minimalGraph hΩ_bdd hu hc (hv.isAffineGraphFunOn (closure Ω)) hbdry

/-- Upper tilted-plane barrier: `u x ≤ a * x 0 + b * x 1 + c` extends to `closure Ω`. -/
theorem minimalGraph_le_affine_of_frontier_le {a b c : ℝ}
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ a * x 0 + b * x 1 + c) :
    ∀ x ∈ closure Ω, u x ≤ a * x 0 + b * x 1 + c :=
  minimalGraph_comparison_principle hΩ_bdd hu (isMinimalGraphOn_affine a b c Ω hu.isOpen_domain)
    hc (continuous_affine a b c).continuousOn hbdry

/-- Lower tilted-plane barrier: `a * x 0 + b * x 1 + c ≤ u x` extends to `closure Ω`. -/
theorem affine_le_minimalGraph_of_le_frontier {a b c : ℝ}
    (hbdry : ∀ x ∈ frontier Ω, a * x 0 + b * x 1 + c ≤ u x) :
    ∀ x ∈ closure Ω, a * x 0 + b * x 1 + c ≤ u x :=
  minimalGraph_comparison_principle hΩ_bdd (isMinimalGraphOn_affine a b c Ω hu.isOpen_domain) hu
    (continuous_affine a b c).continuousOn hc hbdry

/-- Tilted-plane uniqueness: if `u x = a * x 0 + b * x 1 + c` on `frontier Ω`, then
`u x = a * x 0 + b * x 1 + c` on `closure Ω`. -/
theorem minimalGraph_eq_affine_of_eq_on_frontier {a b c : ℝ}
    (hbdry : ∀ x ∈ frontier Ω, u x = a * x 0 + b * x 1 + c) :
    ∀ x ∈ closure Ω, u x = a * x 0 + b * x 1 + c :=
  minimalGraph_eq_of_eq_on_frontier hΩ_bdd hu (isMinimalGraphOn_affine a b c Ω hu.isOpen_domain)
    hc (continuous_affine a b c).continuousOn hbdry

/-- **Boundary Maximum Principle**: if `u ≤ M` on `frontier Ω`, then `u ≤ M` on `closure Ω`. -/
theorem minimalGraph_le_of_frontier_le {M : ℝ} (hbdry : ∀ x ∈ frontier Ω, u x ≤ M) :
    ∀ x ∈ closure Ω, u x ≤ M :=
  subsolution_le_of_frontier_le hu.isOpen_domain hΩ_bdd hu.contDiffOn hc
    (fun x hx ↦ (hu.minimal_pde x hx).ge) hbdry

/-- **Boundary Minimum Principle**: if `m ≤ u` on `frontier Ω`, then `m ≤ u` on `closure Ω`. -/
theorem le_minimalGraph_of_le_frontier {m : ℝ} (hbdry : ∀ x ∈ frontier Ω, m ≤ u x) :
    ∀ x ∈ closure Ω, m ≤ u x :=
  le_supersolution_of_le_frontier hu.isOpen_domain hΩ_bdd hu.contDiffOn hc
    (fun x hx ↦ (hu.minimal_pde x hx).le) hbdry

/-- Two-sided boundary slab enclosure: `u x ∈ Set.Icc m M` extends to `closure Ω`. -/
theorem minimalGraph_mem_Icc_of_frontier_mem_Icc {m M : ℝ}
    (hbdry : ∀ x ∈ frontier Ω, u x ∈ Set.Icc m M) :
    ∀ x ∈ closure Ω, u x ∈ Set.Icc m M := fun x hx ↦
  ⟨le_minimalGraph_of_le_frontier hΩ_bdd hu hc (fun y hy ↦ (hbdry y hy).1) x hx,
    minimalGraph_le_of_frontier_le hΩ_bdd hu hc (fun y hy ↦ (hbdry y hy).2) x hx⟩

/-- Symmetric boundary supremum bound: `|u x| ≤ M` extends to `closure Ω` (for all `M : ℝ`). -/
theorem minimalGraph_abs_le_of_frontier_abs_le {M : ℝ} (hbdry : ∀ x ∈ frontier Ω, |u x| ≤ M) :
    ∀ x ∈ closure Ω, |u x| ≤ M := fun x hx ↦
  abs_le.mpr
    ⟨le_minimalGraph_of_le_frontier hΩ_bdd hu hc (fun y hy ↦ (abs_le.mp (hbdry y hy)).1) x hx,
      minimalGraph_le_of_frontier_le hΩ_bdd hu hc (fun y hy ↦ (abs_le.mp (hbdry y hy)).2) x hx⟩

end SingleGraphBarriers
end DirichletAndBarriers

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses
/-- **Sharpness witness for the second-derivative test (Scherk saddle point)**: at `0`,
`TauCeti.scherkSurfaceFun` is critical with `normalGraphCurvatureSq = 2`, yet neither a local
minimum (`partialXX = -1 < 0`) nor a local maximum (`partialYY = 1 > 0`). -/
theorem witness_scherk_saddle_at_zero :
    partialX TauCeti.scherkSurfaceFun 0 = 0 ∧ partialY TauCeti.scherkSurfaceFun 0 = 0 ∧
      normalGraphCurvatureSq TauCeti.scherkSurfaceFun 0 = 2 ∧
      ¬ IsLocalMin TauCeti.scherkSurfaceFun 0 ∧ ¬ IsLocalMax TauCeti.scherkSurfaceFun 0 := by
  obtain ⟨_, hpx, hpy, hpxx, _, hpyy, hcurv⟩ := scherkSurfaceFun_curved_at_zero
  have hc2 : ContDiffAt ℝ 2 TauCeti.scherkSurfaceFun 0 :=
    TauCeti.contDiffAt_scherkSurfaceFun TauCeti.zero_mem_scherkSquare
  exact ⟨hpx, hpy, hcurv, fun hmin ↦ by linarith [isLocalMin_partialXX_nonneg hc2 hmin],
    fun hmax ↦ by linarith [isLocalMax_partialYY_nonpos hc2 hmax]⟩

/-- **Positive witness for `isLocalMin_hessian_nonneg`**: the paraboloid `v(x) = x₀² + x₁²`
attains a global (hence local) minimum at `0` with vanishing gradient and Hessian `diag(2, 2)`. -/
theorem witness_paraboloid_localMin :
    let v : ℝ² → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
    IsLocalMin v 0 ∧ partialX v 0 = 0 ∧ partialY v 0 = 0 ∧
      partialXX v 0 = 2 ∧ partialXY v 0 = 0 ∧ partialYY v 0 = 2 := by
  intro v
  have hmin : IsLocalMin v 0 := Filter.Eventually.of_forall fun x ↦ by
    change (0 : ℝ²) 0 ^ 2 + (0 : ℝ²) 1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    positivity
  exact ⟨hmin, by dsimp only [v]; rw [partialX_paraboloid]; simp,
    by dsimp only [v]; rw [partialY_paraboloid]; simp,
    partialXX_paraboloid 0, partialXY_paraboloid 0, partialYY_paraboloid 0⟩

private theorem coord_le_pi_div_four {x : ℝ²}
    (hx : x ∈ Metric.closedBall (0 : ℝ²) (Real.pi / 4)) (i : Fin 2) : |x i| ≤ Real.pi / 4 :=
  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

private theorem closedBall_pi_div_four_scherk {x : ℝ²}
    (hx : x ∈ Metric.closedBall (0 : ℝ²) (Real.pi / 4)) :
    x ∈ TauCeti.scherkSquare ∧
      |TauCeti.scherkSurfaceFun x| ≤ -Real.log (Real.cos (Real.pi / 4)) := by
  have hc0 := abs_le.mp (coord_le_pi_div_four hx 0)
  have hc1 := abs_le.mp (coord_le_pi_div_four hx 1)
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlog : ∀ i : Fin 2, Real.log (Real.cos (Real.pi / 4)) ≤ Real.log (Real.cos (x i)) ∧
      Real.log (Real.cos (x i)) ≤ 0 := fun i ↦ by
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (x i) := by
      rw [← Real.cos_abs (x i)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) (coord_le_pi_div_four hx i)
    exact ⟨Real.log_le_log hcos_pos hcos_ge,
      (Real.log_le_log (hcos_pos.trans_le hcos_ge) (Real.cos_le_one _)).trans (by simp)⟩
  refine ⟨?_, ?_⟩
  · rw [TauCeti.mem_scherkSquare_iff, TauCeti.mem_scherkInterval_iff,
      TauCeti.mem_scherkInterval_iff]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  · rw [TauCeti.scherkSurfaceFun_apply, abs_le]
    constructor <;> linarith [(hlog 0).1, (hlog 0).2, (hlog 1).1, (hlog 1).2]

/-- **Positive non-vacuity witness (Scherk's curved minimal graph on a compact disk)**: on
`Ω = Metric.ball (0 : ℝ²) (Real.pi / 4) ⊆ TauCeti.scherkSquare`, `TauCeti.scherkSurfaceFun` and
its unit shift satisfy all hypotheses of `minimalGraph_comparison_principle` with curvature
`normalGraphCurvatureSq = 2`, and `|u₁ x| ≤ -Real.log (Real.cos (Real.pi / 4))` on `closure Ω`. -/
theorem witness_comparison_scherk_ball :
    let Ω : Set ℝ² := Metric.ball (0 : ℝ²) (Real.pi / 4)
    let u₁ : ℝ² → ℝ := TauCeti.scherkSurfaceFun
    let u₂ : ℝ² → ℝ := fun x ↦ TauCeti.scherkSurfaceFun x + 1
    Bornology.IsBounded Ω ∧ IsMinimalGraphOn u₁ Ω ∧ IsMinimalGraphOn u₂ Ω ∧
      ContinuousOn u₁ (closure Ω) ∧ ContinuousOn u₂ (closure Ω) ∧
      normalGraphCurvatureSq u₁ 0 = 2 ∧ (∀ x ∈ closure Ω, u₁ x ≤ u₂ x) ∧
      (∀ x ∈ closure Ω, |u₁ x| ≤ -Real.log (Real.cos (Real.pi / 4))) := by
  intro Ω u₁ u₂
  have hcl_sub : closure Ω ⊆ TauCeti.scherkSquare :=
    fun _ hx ↦ (closedBall_pi_div_four_scherk (Metric.closure_ball_subset_closedBall hx)).1
  have hu₁ : IsMinimalGraphOn u₁ Ω :=
    isMinimalGraphOn_scherkSurfaceFun.mono (subset_closure.trans hcl_sub) Metric.isOpen_ball
  have hc₁ : ContinuousOn u₁ (closure Ω) :=
    TauCeti.contDiffOn_scherkSurfaceFun.continuousOn.mono hcl_sub
  exact ⟨Metric.isBounded_ball, hu₁, hu₁.add_const 1, hc₁, hc₁.add continuousOn_const,
    scherkSurfaceFun_curved_at_zero.2.2.2.2.2.2,
    minimalGraph_comparison_principle Metric.isBounded_ball hu₁ (hu₁.add_const 1) hc₁
      (hc₁.add continuousOn_const) (fun x _ ↦ by dsimp only [u₁, u₂]; linarith),
    minimalGraph_abs_le_of_frontier_abs_le Metric.isBounded_ball hu₁ hc₁ fun x hx ↦
      (closedBall_pi_div_four_scherk
        (Metric.closure_ball_subset_closedBall (frontier_subset_closure hx))).2⟩

/-- **Sharpness witness (boundedness cannot be dropped)**: on the unbounded open upper half-plane
`Ω = {x : ℝ² | 0 < x 1}`, the affine minimal graphs `u₁(x) = x 1` and `u₂(x) = 0` are continuous
on `closure Ω` and agree on `frontier Ω`, yet `u₁ (0, 1) = 1 > 0 = u₂ (0, 1)`. -/
theorem witness_comparison_fails_unbounded :
    let Ω : Set ℝ² := {x : ℝ² | 0 < x 1}
    let u₁ : ℝ² → ℝ := fun x ↦ x 1
    let u₂ : ℝ² → ℝ := fun _ ↦ 0
    IsOpen Ω ∧ ¬ Bornology.IsBounded Ω ∧ IsMinimalGraphOn u₁ Ω ∧ IsMinimalGraphOn u₂ Ω ∧
      ContinuousOn u₁ (closure Ω) ∧ ContinuousOn u₂ (closure Ω) ∧
      (∀ x ∈ frontier Ω, u₁ x = u₂ x) ∧ ∃ x ∈ closure Ω, u₂ x < u₁ x := by
  intro Ω u₁ u₂
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have hnot_bdd : ¬ Bornology.IsBounded Ω := fun hb ↦ by
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℝ²)
    let p : ℝ² := EuclideanSpace.single 1 (max R 0 + 1)
    have hpΩ : p ∈ Ω := by
      change 0 < p 1; simp only [p, PiLp.single_apply, ↓reduceIte]; linarith [le_max_right R 0]
    have hdist : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hpΩ
    have hnorm : ‖p‖ = |max R 0 + 1| := by simp [p, PiLp.norm_single]
    rw [hnorm, abs_of_nonneg (by linarith [le_max_right R 0])] at hdist; linarith [le_max_left R 0]
  have hbdry : ∀ x ∈ frontier Ω, u₁ x = u₂ x := fun x hx ↦ by
    rw [hΩ_open.frontier_eq] at hx
    have hcl_sub : closure Ω ⊆ {y : ℝ² | 0 ≤ y 1} := closure_minimal
      (fun y (hy : 0 < y 1) ↦ hy.le) (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1))
    exact le_antisymm (not_lt.mp hx.2) (hcl_sub hx.1)
  have he1 : (0 : ℝ) < (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ²) 1 := by simp
  exact ⟨hΩ_open, hnot_bdd, (isMinimalGraphOn_affine 0 1 0 Ω hΩ_open).congr fun x _ ↦ by ring,
    (isMinimalGraphOn_affine 0 0 0 Ω hΩ_open).congr fun x _ ↦ by ring,
    (PiLp.continuous_apply 2 _ 1).continuousOn, continuousOn_const, hbdry,
    EuclideanSpace.single 1 1, subset_closure he1, he1⟩

/-- **Sharpness witness (minimality PDE cannot be dropped)**: on the bounded open unit ball
`Ω = Metric.ball (0 : ℝ²) 1`, the inverted paraboloid `u₁(x) = 1 - (x₀² + x₁²)` has
`minimalGraphOp u₁ 0 = -4` (hence `¬ IsMinimalGraphOn u₁ Ω`) and agrees with `u₂(x) = 0` on
`frontier Ω`, yet `u₁ 0 = 1 > 0 = u₂ 0`. -/
theorem witness_comparison_fails_nonminimal :
    let Ω : Set ℝ² := Metric.ball (0 : ℝ²) 1
    let u₁ : ℝ² → ℝ := fun x ↦ 1 - (x 0 ^ 2 + x 1 ^ 2)
    let u₂ : ℝ² → ℝ := fun _ ↦ 0
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ¬ IsMinimalGraphOn u₁ Ω ∧ IsMinimalGraphOn u₂ Ω ∧
      minimalGraphOp u₁ 0 = -4 ∧ ContinuousOn u₁ (closure Ω) ∧ ContinuousOn u₂ (closure Ω) ∧
      (∀ x ∈ frontier Ω, u₁ x = u₂ x) ∧ ∃ x ∈ closure Ω, u₂ x < u₁ x := by
  intro Ω u₁ u₂
  have hop : minimalGraphOp u₁ 0 = -4 := by
    have heq : u₁ = fun y : ℝ² ↦ (-(fun z : ℝ² ↦ z 0 ^ 2 + z 1 ^ 2)) y + 1 := by
      ext y; dsimp only [u₁]; simp only [Pi.neg_apply]; ring
    rw [heq, minimalGraphOp_add_const, minimalGraphOp_neg, minimalGraphOp_paraboloid_zero]
  have hbdry : ∀ x ∈ frontier Ω, u₁ x = u₂ x := fun x hx ↦ by
    rw [Metric.isOpen_ball.frontier_eq] at hx
    have hle : ‖x‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        Metric.closure_ball_subset_closedBall hx.1
    have hge : 1 ≤ ‖x‖ := not_lt.mp (by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx.2)
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_two, le_antisymm hle hge, one_pow] at h
    dsimp only [u₁, u₂]; linarith
  exact ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    fun h ↦ by linarith [h.minimal_pde 0 (Metric.mem_ball_self zero_lt_one)],
    (isMinimalGraphOn_affine 0 0 0 Ω Metric.isOpen_ball).congr fun x _ ↦ by ring, hop,
    (continuous_const.sub (((PiLp.continuous_apply 2 _ 0).pow 2).add
      ((PiLp.continuous_apply 2 _ 1).pow 2))).continuousOn,
    continuousOn_const, hbdry, 0, subset_closure (Metric.mem_ball_self zero_lt_one),
    by dsimp only [u₁, u₂]; norm_num⟩

end Witnesses
end MinimalSurface
