module

public import PaperLib.Geometry.WaveFront.AdaptedChartExistence

import PaperLib.Analysis.Calculus.WhitneyEven.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cuspidal-Edge Recognition (`WaveFront.CuspidalRecognition`) (under standard Lean axioms)

100% proof (under standard Lean axioms) (using only `propext`, `Classical.choice`, `Quot.sound`) of
the sufficiency
direction and two-sided characterization of cuspidal-edge singularities on smooth wave fronts:

1. **Cuspidal-edge sufficiency & two-sided equivalence**:
   - `WaveFront.IsFrontOn.isCuspidalEdgeAt_of_isFirstKindNonDegenerateAt`: every smooth wave front
     `(f, ν)` on `dom` with a first-kind non-degenerate singular point `p ∈ dom` is locally
     $C^\infty$ $\mathcal{A}$-equivalent to `cuspidalEdgeModel` `(u, v) ↦ (u, v^2, v^3)`.
   - `WaveFront.IsFrontOn.isCuspidalEdgeAt_iff`: two-sided equivalence
     `IsCuspidalEdgeAt f p ↔ IsFirstKindNonDegenerateAt f ν p` for smooth wave fronts.
2. **Swallowtail coordinate convention & witnesses**:
   - `WaveFront.isSwallowtailFrontAt_permModel`: the permuted coordinate normal form
     `(u, v) ↦ (3 u^4 + u^2 v, 4 u^3 + 2 u v, v)` is locally $C^\infty$ $\mathcal{A}$-equivalent to
     `swallowtailFrontModel`.
   - `WaveFront.isCuspidalEdgeAt_standardCuspidalEdge` and non-front / degenerate witnesses.

## Main declarations

* `WaveFront.IsFrontOn.isCuspidalEdgeAt_of_isFirstKindNonDegenerateAt`
* `WaveFront.IsFrontOn.isCuspidalEdgeAt_iff`
* `WaveFront.isSwallowtailFrontAt_permModel`
* `WaveFront.isCuspidalEdgeAt_standardCuspidalEdge`
-/

public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Local 3D inverse function theorem & shared helpers -/

/-- Construct a smooth `OpenPartialHomeomorph ℝ³ ℝ³` at `p` from any smooth map `Φ : ℝ³ → ℝ³`
with injective differential at `p`. -/
private theorem exists_openPartialHomeomorph3_of_ker_eq_bot {Φ : ℝ³ → ℝ³} {p : ℝ³}
    (hΦc : ContDiffAt ℝ ∞ Φ p) (hker : LinearMap.ker (fderiv ℝ Φ p : ℝ³ →ₗ[ℝ] ℝ³) = ⊥) :
    ∃ φ : OpenPartialHomeomorph ℝ³ ℝ³,
      (φ : ℝ³ → ℝ³) = Φ ∧ p ∈ φ.source ∧ ContDiffAt ℝ ∞ φ p ∧ ContDiffAt ℝ ∞ φ.symm (Φ p) := by
  set A := fderiv ℝ Φ p
  have hrange : LinearMap.range (A : ℝ³ →ₗ[ℝ] ℝ³) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker))
  let e : ℝ³ ≃L[ℝ] ℝ³ := ContinuousLinearEquiv.ofBijective A hker hrange
  have hΦ_fd : HasFDerivAt Φ (e : ℝ³ →L[ℝ] ℝ³) p := (hΦc.differentiableAt (by simp)).hasFDerivAt
  let φ := hΦc.toOpenPartialHomeomorph Φ hΦ_fd (by simp)
  have hcoe : (φ : ℝ³ → ℝ³) = Φ := hΦc.toOpenPartialHomeomorph_coe hΦ_fd (by simp)
  have hmem : p ∈ φ.source := hΦc.mem_toOpenPartialHomeomorph_source hΦ_fd (by simp)
  have htgt : Φ p ∈ φ.target := hΦc.image_mem_toOpenPartialHomeomorph_target hΦ_fd (by simp)
  have hsp : φ.symm (Φ p) = p := by
    have hfp : φ p = Φ p := congrFun hcoe p
    rw [← hfp]; exact φ.left_inv hmem
  exact ⟨φ, hcoe, hmem, hcoe ▸ hΦc, φ.contDiffAt_symm htgt (hsp.symm ▸ hΦ_fd) (hsp.symm ▸ hΦc)⟩

private theorem eventually_differentiableAt_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hy ↦
    hy.differentiableAt (by simp)

private theorem contDiffAt_toLp2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) :
    ContDiffAt ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z := by
  have heq : (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) =
      fun q ↦ a q • EuclideanSpace.single 0 (1 : ℝ) +
        b q • EuclideanSpace.single 1 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp
  rw [heq]; exact (ha.smul contDiffAt_const).add (hb.smul contDiff_const.contDiffAt)

private theorem contDiffAt_toLp3 {a b c : ℝ² → ℝ} {z : ℝ²}
    (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) (hc : ContDiffAt ℝ ∞ c z) :
    ContDiffAt ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![a q, b q, c q] : ℝ³)) z := by
  have heq : (fun q : ℝ² ↦ (toLp 2 ![a q, b q, c q] : ℝ³)) =
      fun q ↦ a q • EuclideanSpace.single 0 (1 : ℝ) +
        b q • EuclideanSpace.single 1 (1 : ℝ) + c q • EuclideanSpace.single 2 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp
  rw [heq]
  exact ((ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)).add (hc.smul contDiffAt_const)

private theorem contDiffAt_toLp3_3 {a b c : ℝ³ → ℝ} {z : ℝ³}
    (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) (hc : ContDiffAt ℝ ∞ c z) :
    ContDiffAt ℝ ∞ (fun X : ℝ³ ↦ (toLp 2 ![a X, b X, c X] : ℝ³)) z := by
  have heq : (fun X : ℝ³ ↦ (toLp 2 ![a X, b X, c X] : ℝ³)) =
      fun X ↦ a X • EuclideanSpace.single 0 (1 : ℝ) +
        b X • EuclideanSpace.single 1 (1 : ℝ) + c X • EuclideanSpace.single 2 (1 : ℝ) := by
    funext X; ext i; fin_cases i <;> simp
  rw [heq]
  exact ((ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)).add (hc.smul contDiffAt_const)

/-- Double vertical Hadamard factorization at `0`: if `W` is $C^\infty$ at `0`, vanishes on
`q 1 = 0` near `0`, and `∂_v W q = q 1 * g q` near `0`, then `W q = q 1 ^ 2 * W₂ q` near `0`
with `W₂` smooth at `0` and `2 * W₂ 0 = g 0`. -/
private theorem double_verticalFactor_at_zero {W g : ℝ² → ℝ}
    (hWc : ContDiffAt ℝ ∞ W 0) (hgc : ContDiffAt ℝ ∞ g 0)
    (hW_line : ∀ᶠ q in 𝓝 (0 : ℝ²), q 1 = 0 → W q = 0)
    (hWv_eq : ∀ᶠ q in 𝓝 (0 : ℝ²), partialV W q = q 1 * g q) :
    ∃ W₂ : ℝ² → ℝ, ContDiffAt ℝ ∞ W₂ 0 ∧
      (∀ᶠ q in 𝓝 (0 : ℝ²), W q = q 1 ^ 2 * W₂ q) ∧
      2 * W₂ 0 = g 0 := by
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let W₁ : ℝ² → ℝ := verticalFactor W 0
  have hW₁_c : ContDiffAt ℝ ∞ W₁ 0 := contDiffAt_verticalFactor_of_contDiffAt hWc
  let W₂ : ℝ² → ℝ := verticalFactor W₁ 0
  have hW₂_c : ContDiffAt ℝ ∞ W₂ 0 := contDiffAt_verticalFactor_of_contDiffAt hW₁_c
  have hW_fac1 : W =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ q 1 * W₁ q := by
    obtain ⟨U₁, hU₁_nhds, hU₁_c1⟩ := (hWc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
      (m := 1) le_rfl (by simp)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁_nhds hW_line)
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)] with q hq
    simpa [W₁, smul_eq_mul] using verticalFactor_mul_eq (hU₁_c1.mono fun z hz ↦ (hr₁_sub hz).1)
      (fun z hz hz0 ↦ (hr₁_sub hz).2 (by simpa using hz0)) hq
  have hW₁_fac : W₁ =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ q 1 * W₂ q := by
    obtain ⟨U₂, hU₂_nhds, hU₂_c1⟩ := (hW₁_c.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
      (m := 1) le_rfl (by simp)
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₂_nhds hWv_eq)
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos)] with q hq
    refine (verticalFactor_mul_eq (hU₂_c1.mono fun z hz ↦ (hr₂_sub hz).1) (fun z hz hz0 ↦ ?_)
      hq).trans (by simp [W₂, smul_eq_mul])
    have hz0' : z 1 = (0 : ℝ²) 1 := hz0
    rw [show W₁ z = verticalFactor W 0 z from rfl, verticalFactor_on_line W hz0',
      (hr₂_sub hz).2, show z 1 = 0 from hz0', zero_mul]
  have hW_sq : W =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ q 1 ^ 2 * W₂ q := by
    filter_upwards [hW_fac1, hW₁_fac] with q h1 h2; rw [h1, h2]; ring
  have hW₂0 : 2 * W₂ 0 = g 0 := by
    have hvv_g : partialV (partialV W) 0 = g 0 := by
      have hWv_eq' : partialV W =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ q 1 * g q := hWv_eq
      rw [partialV_def, hWv_eq'.fderiv_eq, ← partialV_def]
      change partialV (fun q : ℝ² ↦ P1 q * g q) 0 = g 0
      rw [partialV_mul P1.differentiableAt (hgc.differentiableAt (by simp))]
      have hP1v : partialV P1 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
      rw [hP1v]; simp [P1]
    have hpv_sq : partialV W =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ 2 * q 1 * W₂ q + q 1 ^ 2 * partialV W₂ q := by
      have hW₂_ev := eventually_differentiableAt_of_contDiffAt hW₂_c
      filter_upwards [hW_sq.eventually_nhds, hW₂_ev] with
        q (hsq : W =ᶠ[𝓝 q] fun r ↦ r 1 ^ 2 * W₂ r) hW₂q
      rw [partialV_def, hsq.fderiv_eq, ← partialV_def]
      have hd_sq : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 ^ 2) q := P1.differentiableAt.fun_pow 2
      have hpv_r1 : partialV (fun r : ℝ² ↦ r 1 ^ 2) q = 2 * q 1 := by
        rw [partialV_eq_deriv hd_sq]
        have h1 : (fun t : ℝ ↦ (toLp 2 ![q 0, t] : ℝ²) 1 ^ 2) = fun t ↦ t ^ 2 := by
          funext t; simp
        rw [h1]; exact (hasDerivAt_pow 2 (q 1)).deriv.trans (by ring)
      simpa [hpv_r1, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using partialV_mul hd_sq hW₂q
    have hvv_W₂ : partialV (partialV W) 0 = 2 * W₂ 0 := by
      rw [partialV_def, hpv_sq.fderiv_eq, ← partialV_def]
      have hW₂v_c : ContDiffAt ℝ ∞ (partialV W₂) 0 := hW₂_c.partialV (m := ∞) (by simp)
      have hd21 : DifferentiableAt ℝ (fun q : ℝ² ↦ 2 * q 1) 0 :=
        (differentiableAt_const (2 : ℝ)).fun_mul P1.differentiableAt
      have hd_sq : DifferentiableAt ℝ (fun q : ℝ² ↦ q 1 ^ 2) 0 := P1.differentiableAt.fun_pow 2
      have h1_v : partialV (fun q : ℝ² ↦ 2 * q 1 * W₂ q) 0 = 2 * W₂ 0 := by
        have hpv21 : partialV (fun q : ℝ² ↦ 2 * q 1) 0 = 2 := by
          rw [partialV_eq_deriv hd21]
          have h1 : (fun t : ℝ ↦ 2 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1) = fun t ↦ 2 * t := by
            funext t; simp
          have h01 : (0 : ℝ²) 1 = 0 := rfl
          rw [h1, h01, deriv_const_mul_field, deriv_id'']; ring
        rw [partialV_mul hd21 (hW₂_c.differentiableAt (by simp)), hpv21]
        simp
      have h2_v : partialV (fun q : ℝ² ↦ q 1 ^ 2 * partialV W₂ q) 0 = 0 := by
        have hpv_sq0 : partialV (fun q : ℝ² ↦ q 1 ^ 2) 0 = 0 := by
          rw [partialV_eq_deriv hd_sq]
          have h1 : (fun t : ℝ ↦ (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1 ^ 2) = fun t ↦ t ^ 2 := by
            funext t; simp
          rw [h1]; simp [(hasDerivAt_pow 2 (0 : ℝ)).deriv]
        rw [partialV_mul hd_sq (hW₂v_c.differentiableAt (by simp)), hpv_sq0]
        simp
      rw [partialV_add (hd21.fun_mul (hW₂_c.differentiableAt (by simp)))
          (hd_sq.fun_mul (hW₂v_c.differentiableAt (by simp))), h1_v, h2_v, add_zero]
    linarith
  exact ⟨W₂, hW₂_c, hW_sq, hW₂0⟩

/-- Target affine normalization for a first-kind adapted system at `0`: sends `0 ↦ 0`,
`partialU f 0 ↦ e₀`, `h 0 ↦ e₁`, and `ν 0 ↦ e₂`, preserving `(T.symm y) 2 = ⟨y, ν 0⟩`. -/
private theorem firstKind_affine_normalize {f ν h : ℝ² → ℝ³} {U : Set ℝ²}
    (ha : IsFirstKindAdapted f ν h U 0) :
    ∃ (f₁ h₁ : ℝ² → ℝ³),
      IsSurfaceAEquivAt f f₁ 0 0 ∧
      ContDiffAt ℝ ∞ f₁ 0 ∧ ContDiffAt ℝ ∞ h₁ 0 ∧
      f₁ 0 = 0 ∧ partialU f₁ 0 = EuclideanSpace.single 0 1 ∧
      h₁ 0 = EuclideanSpace.single 1 1 ∧
      (∀ᶠ q in 𝓝 (0 : ℝ²), partialV f₁ q = q 1 • h₁ q) ∧
      partialV (fun q ↦ h₁ q 2) 0 ≠ 0 := by
  let v0 := partialU f 0
  let v1 := h 0
  let v2 := ν 0
  have htp_pos : 0 < tripleProduct3 v0 v1 v2 := ha.tripleProduct3_pos ha.mem_domain
  have hν1 : ‖v2‖ = 1 := ha.norm_normal_eq_one ha.mem_domain
  have hv0ν : inner ℝ v0 v2 = 0 := ha.isFrontOn.isFrontalOn.inner_partialU_normal ha.mem_domain
  have hv1ν : inner ℝ v1 v2 = 0 := ha.inner_h_normal ha.mem_domain
  let T_lm : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun w ↦ w 0 • v0 + w 1 • v1 + w 2 • v2
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; module
      map_smul' := fun c x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hT_ker : LinearMap.ker T_lm = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    have hTw : w 0 • v0 + w 1 • v1 + w 2 • v2 = 0 := hw
    have hinner : inner ℝ (w 0 • v0 + w 1 • v1 + w 2 • v2) v2 = 0 := by rw [hTw, inner_zero_left]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hv0ν, hv1ν, real_inner_self_eq_norm_sq, hν1] at hinner
    have hw2 : w 2 = 0 := by linarith
    have ht0 : tripleProduct3 (w 0 • v0 + w 1 • v1 + w 2 • v2) v1 v2 = 0 := by
      rw [hTw]; simp [tripleProduct3_def]
    rw [tripleProduct3_add_left, tripleProduct3_add_left, tripleProduct3_smul_left,
      tripleProduct3_smul_left, tripleProduct3_smul_left, tripleProduct3_self_left,
      tripleProduct3_self_outer] at ht0
    have hw0 : w 0 = 0 := by
      have : w 0 * tripleProduct3 v0 v1 v2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right htp_pos.ne'
    have ht1 : tripleProduct3 v0 (w 0 • v0 + w 1 • v1 + w 2 • v2) v2 = 0 := by
      rw [hTw]; simp [tripleProduct3_def]
    rw [tripleProduct3_add_mid, tripleProduct3_add_mid, tripleProduct3_smul_mid,
      tripleProduct3_smul_mid, tripleProduct3_smul_mid, tripleProduct3_self_left,
      tripleProduct3_self_right] at ht1
    have hw1 : w 1 = 0 := by
      have : w 1 * tripleProduct3 v0 v1 v2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right htp_pos.ne'
    ext i; fin_cases i <;> assumption
  have hT_range : LinearMap.range T_lm = ⊤ :=
    LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hT_ker))
  let T_clm : ℝ³ →L[ℝ] ℝ³ := T_lm.toContinuousLinearMap
  let T : ℝ³ ≃L[ℝ] ℝ³ := ContinuousLinearEquiv.ofBijective T_clm hT_ker hT_range
  let Θ_inv : ℝ³ ≃L[ℝ] ℝ³ := T.symm
  have hcoord2 : ∀ y : ℝ³, Θ_inv y 2 = inner ℝ y v2 := fun y ↦ by
    have hrec : T (Θ_inv y) = y := T.apply_symm_apply y
    have hT_eq : T (Θ_inv y) =
        Θ_inv y 0 • v0 + Θ_inv y 1 • v1 + Θ_inv y 2 • v2 := rfl
    have hin := congrArg (fun z : ℝ³ ↦ inner ℝ z v2) hrec
    rw [hT_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hv0ν, hv1ν, real_inner_self_eq_norm_sq, hν1] at hin
    linarith
  let Θ_hom : Homeomorph ℝ³ ℝ³ :=
    (Homeomorph.subRight (f 0)).trans Θ_inv.toHomeomorph
  have hΘ_c : ContDiff ℝ ∞ Θ_hom := Θ_inv.contDiff.comp (contDiff_id.sub contDiff_const)
  have hΘs_c : ContDiff ℝ ∞ Θ_hom.symm := T.contDiff.add contDiff_const
  let f₁ : ℝ² → ℝ³ := fun q ↦ Θ_inv (f q - f 0)
  let h₁ : ℝ² → ℝ³ := fun q ↦ Θ_inv (h q)
  have haeq : IsSurfaceAEquivAt f f₁ 0 0 := by
    refine ⟨OpenPartialHomeomorph.refl ℝ², Θ_hom.toOpenPartialHomeomorph,
      mem_univ 0, rfl, contDiffAt_id, contDiffAt_id,
      mem_univ (f 0), rfl, hΘ_c.contDiffAt, hΘs_c.contDiffAt,
      Eventually.of_forall fun q ↦ ⟨mem_univ _, rfl⟩⟩
  have hf_c : ContDiffAt ℝ ∞ f 0 :=
    ha.contDiffOn_front.contDiffAt (ha.isOpen.mem_nhds ha.mem_domain)
  have hh_c : ContDiffAt ℝ ∞ h 0 := ha.contDiffOn_h.contDiffAt (ha.isOpen.mem_nhds ha.mem_domain)
  have hν_c : ContDiffAt ℝ ∞ ν 0 :=
    ha.contDiffOn_normal.contDiffAt (ha.isOpen.mem_nhds ha.mem_domain)
  have hf₁_c : ContDiffAt ℝ ∞ f₁ 0 :=
    Θ_inv.contDiff.contDiffAt.comp 0 (hf_c.sub contDiffAt_const)
  have hh₁_c : ContDiffAt ℝ ∞ h₁ 0 := Θ_inv.contDiff.contDiffAt.comp 0 hh_c
  have hf₁0 : f₁ 0 = 0 := by simp [f₁]
  have hTe0 : T (EuclideanSpace.single 0 1) = v0 := by
    change (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) 0 • v0 +
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) 1 • v1 +
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) 2 • v2 = v0
    simp
  have hTe1 : T (EuclideanSpace.single 1 1) = v1 := by
    change (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) 0 • v0 +
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) 1 • v1 +
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) 2 • v2 = v1
    simp
  have hf₁_u0 : partialU f₁ 0 = EuclideanSpace.single 0 1 := by
    rw [partialU_def]
    have hcomp : f₁ = (Θ_inv : ℝ³ →L[ℝ] ℝ³) ∘ fun q ↦ f q - f 0 := rfl
    rw [hcomp, fderiv_comp 0 Θ_inv.toContinuousLinearMap.differentiableAt
        ((hf_c.differentiableAt (by simp)).fun_sub (differentiableAt_const _)),
      ContinuousLinearMap.comp_apply, Θ_inv.toContinuousLinearMap.fderiv]
    have hsub : fderiv ℝ (fun q ↦ f q - f 0) 0 = fderiv ℝ f 0 := by
      simpa using ((hf_c.differentiableAt (by simp)).hasFDerivAt.sub_const (f 0)).fderiv
    rw [hsub, ← partialU_def]
    exact T.symm_apply_eq.mpr hTe0.symm
  have hh₁0 : h₁ 0 = EuclideanSpace.single 1 1 := T.symm_apply_eq.mpr hTe1.symm
  have hf₁_v : ∀ᶠ q in 𝓝 (0 : ℝ²), partialV f₁ q = q 1 • h₁ q := by
    have hfd := eventually_differentiableAt_of_contDiffAt hf_c
    filter_upwards [ha.isOpen.mem_nhds ha.mem_domain, hfd] with q hq hfq
    rw [partialV_def]
    have hcomp : f₁ = (Θ_inv : ℝ³ →L[ℝ] ℝ³) ∘ fun r ↦ f r - f 0 := rfl
    rw [hcomp, fderiv_comp q Θ_inv.toContinuousLinearMap.differentiableAt
        (hfq.fun_sub (differentiableAt_const _)),
      ContinuousLinearMap.comp_apply, Θ_inv.toContinuousLinearMap.fderiv]
    have hsub : fderiv ℝ (fun r ↦ f r - f 0) q = fderiv ℝ f q := by
      simpa using (hfq.hasFDerivAt.sub_const (f 0)).fderiv
    rw [hsub, ← partialV_def, ha.partialV_eq hq]
    simp [h₁, sub_zero, map_smul]
  have hh₁2_v : partialV (fun q ↦ h₁ q 2) 0 ≠ 0 := by
    have hfun : (fun q ↦ h₁ q 2) = fun q ↦ inner ℝ (h q) v2 := funext fun q ↦ hcoord2 (h q)
    rw [hfun, partialV_inner (hh_c.differentiableAt (by simp)) (differentiableAt_const _),
      partialV_const, inner_zero_right, add_zero]
    have hhν_ev : (fun q ↦ inner ℝ (h q) (ν q)) =ᶠ[𝓝 (0 : ℝ²)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (ha.isOpen.mem_nhds ha.mem_domain) fun q hq ↦ ha.inner_h_normal hq
    have hsum0 : partialV (fun q ↦ inner ℝ (h q) (ν q)) 0 = 0 := by
      rw [partialV_def, hhν_ev.fderiv_eq]; simp
    rw [partialV_inner (hh_c.differentiableAt (by simp)) (hν_c.differentiableAt (by simp))] at hsum0
    have hN0 : ceN h ν 0 ≠ 0 := ha.ceN_ne_zero_on_axis ha.mem_domain rfl
    rw [ceN_def] at hN0
    intro h0
    apply hN0
    change -inner ℝ v1 (partialV ν 0) = 0
    change inner ℝ (partialV h 0) v2 = 0 at h0
    linarith
  exact ⟨f₁, h₁, haeq, hf₁_c, hh₁_c, hf₁0, hf₁_u0, hh₁0, hf₁_v, hh₁2_v⟩

/-- Normal-form reduction once `f₄(u, w) = (u, w^2, w^2 * r(u, w))` with `r 0 = 0` and
`∂_w r 0 ≠ 0`: removes `w^2 * r(u, 0)` and absorbs even/odd decomposition of `b(u, w)` into
a final target diffeomorphism `Θ₃`. -/
private theorem isCuspidalEdgeAt_of_vsq_mul {r : ℝ² → ℝ}
    (hr_c : ContDiffAt ℝ ∞ r 0) (hr0 : r 0 = 0) (hrv0 : partialV r 0 ≠ 0) :
    IsCuspidalEdgeAt (fun q : ℝ² ↦ (toLp 2 ![q 0, q 1 ^ 2, q 1 ^ 2 * r q] : ℝ³)) 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let Q0 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0
  let Q1 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1
  let Q2 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2
  let f₄ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, q 1 ^ 2, q 1 ^ 2 * r q]
  have hf₄_c : ContDiffAt ℝ ∞ f₄ 0 :=
    contDiffAt_toLp3 P0.contDiff.contDiffAt (P1.contDiff.pow 2).contDiffAt
      ((P1.contDiff.pow 2).contDiffAt.mul hr_c)
  have hf₄0 : f₄ 0 = 0 := by ext i; fin_cases i <;> simp [f₄]
  -- Kill `w^2 * r(u, 0)` via target diffeomorphism `Θ₂(X, Y, Z) = (X, Y, Z - r(X, 0) * Y)`.
  let j₃ : ℝ³ → ℝ² := fun X ↦ toLp 2 ![X 0, 0]
  have hj₃_c : ContDiff ℝ ∞ j₃ := by
    have heq : j₃ = fun X ↦ Q0 X • EuclideanSpace.single 0 (1 : ℝ) := by
      funext X; ext i; fin_cases i <;> simp [j₃, Q0]
    rw [heq]; exact Q0.contDiff.smul contDiff_const
  have hj₃0 : j₃ 0 = 0 := by ext i; fin_cases i <;> simp [j₃]
  let r_line : ℝ³ → ℝ := fun X ↦ r (j₃ X)
  have hrl_c : ContDiffAt ℝ ∞ r_line 0 := (hj₃0.symm ▸ hr_c).comp 0 hj₃_c.contDiffAt
  have hrl0 : r_line 0 = 0 := by dsimp [r_line]; rw [hj₃0, hr0]
  let Ξ₂ : ℝ³ → ℝ³ := fun X ↦ toLp 2 ![X 0, X 1, X 2 - r_line X * X 1]
  have hΞ₂_c : ContDiffAt ℝ ∞ Ξ₂ 0 :=
    contDiffAt_toLp3_3 Q0.contDiff.contDiffAt Q1.contDiff.contDiffAt
      (Q2.contDiff.contDiffAt.sub (hrl_c.mul Q1.contDiff.contDiffAt))
  have hΞ₂0 : Ξ₂ 0 = 0 := by ext i; fin_cases i <;> simp [Ξ₂]
  have hΞ₂_ker : LinearMap.ker (fderiv ℝ Ξ₂ 0 : ℝ³ →ₗ[ℝ] ℝ³) = ⊥ := by
    have hmul0 : HasFDerivAt (fun X : ℝ³ ↦ r_line X * Q1 X) (0 : ℝ³ →L[ℝ] ℝ) 0 := by
      have h := (hrl_c.differentiableAt (by simp)).hasFDerivAt.fun_mul Q1.hasFDerivAt
      simpa [hrl0] using h
    have hfd_eq : fderiv ℝ Ξ₂ 0 = ContinuousLinearMap.id ℝ ℝ³ := by
      have hcomp : Ξ₂ = fun X ↦ Q0 X • EuclideanSpace.single 0 (1 : ℝ) +
          Q1 X • EuclideanSpace.single 1 (1 : ℝ) +
          (Q2 X - r_line X * Q1 X) • EuclideanSpace.single 2 (1 : ℝ) := by
        funext X; ext i; fin_cases i <;> simp [Ξ₂, Q0, Q1, Q2]
      have hfd2 : HasFDerivAt (fun X ↦ Q2 X - r_line X * Q1 X) (Q2 : ℝ³ →L[ℝ] ℝ) 0 := by
        simpa using Q2.hasFDerivAt.fun_sub hmul0
      have hfd_all : HasFDerivAt Ξ₂
          ((Q0 : ℝ³ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
            (Q1 : ℝ³ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1) +
            (Q2 : ℝ³ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)) 0 := by
        rw [hcomp]
        exact ((Q0.hasFDerivAt.smul_const _).add (Q1.hasFDerivAt.smul_const _)).add
          (hfd2.smul_const _)
      rw [hfd_all.fderiv]
      ext X i; fin_cases i <;> simp [Q0, Q1, Q2]
    rw [hfd_eq]; exact LinearMap.ker_id
  obtain ⟨Θ₂, hΘ₂_coe, h0_Θ₂, hΘ₂_c, hΘ₂s_c⟩ :=
    exists_openPartialHomeomorph3_of_ker_eq_bot hΞ₂_c hΞ₂_ker
  rw [hΞ₂0] at hΘ₂s_c
  -- Vertical Hadamard factorization on `diff q = r q - r (q 0, 0)`.
  let j₂ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, 0]
  have hj₂_c : ContDiff ℝ ∞ j₂ := by
    have heq : j₂ = fun q ↦ P0 q • EuclideanSpace.single 0 (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp [j₂, P0]
    rw [heq]; exact P0.contDiff.smul contDiff_const
  have hj₂0 : j₂ 0 = 0 := by ext i; fin_cases i <;> simp [j₂]
  let diff : ℝ² → ℝ := fun q ↦ r q - r (j₂ q)
  have hdiff_c : ContDiffAt ℝ ∞ diff 0 := hr_c.sub ((hj₂0.symm ▸ hr_c).comp 0 hj₂_c.contDiffAt)
  let b : ℝ² → ℝ := verticalFactor diff 0
  have hb_c : ContDiffAt ℝ ∞ b 0 := contDiffAt_verticalFactor_of_contDiffAt hdiff_c
  have hdiff_fac : diff =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ q 1 * b q := by
    obtain ⟨U₁, hU₁_nhds, hU₁_c1⟩ := (hdiff_c.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
      (m := 1) le_rfl (by simp)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU₁_nhds
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)] with q hq
    refine (verticalFactor_mul_eq (hU₁_c1.mono hr₁_sub) (fun z _ hz ↦ ?_) hq).trans
      (by simp [b, smul_eq_mul])
    have hz1 : z 1 = 0 := by simpa using hz
    have hzj : j₂ z = z := by ext i; fin_cases i <;> simp [j₂, hz1]
    simp [diff, hzj]
  have hb0_ne : b 0 ≠ 0 := by
    rw [show b 0 = verticalFactor diff 0 0 from rfl, verticalFactor_on_line diff rfl]
    have hpv_rj0 : partialV (fun q ↦ r (j₂ q)) 0 = 0 := by
      rw [partialV_eq_deriv
        (((hj₂0.symm ▸ hr_c).comp 0 hj₂_c.contDiffAt).differentiableAt (by simp))]
      have hconst : (fun t : ℝ ↦ r (j₂ (toLp 2 ![(0 : ℝ²) 0, t]))) = fun _ ↦ r 0 := by
        funext t; congr 1
      rw [hconst]; simp
    have hdiff_v : partialV diff 0 = partialV r 0 := by
      change partialV (fun q ↦ r q - r (j₂ q)) 0 = partialV r 0
      rw [partialV_sub (hr_c.differentiableAt (by simp))
          (((hj₂0.symm ▸ hr_c).comp 0 hj₂_c.contDiffAt).differentiableAt (by simp)),
        hpv_rj0, sub_zero]
    rwa [hdiff_v]
  let f₅ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, q 1 ^ 2, q 1 ^ 3 * b q]
  have hf₅_c : ContDiffAt ℝ ∞ f₅ 0 :=
    contDiffAt_toLp3 P0.contDiff.contDiffAt (P1.contDiff.pow 2).contDiffAt
      ((P1.contDiff.pow 3).contDiffAt.mul hb_c)
  have hf₅0 : f₅ 0 = 0 := by ext i; fin_cases i <;> simp [f₅]
  have haeq₁ : IsSurfaceAEquivAt f₄ f₅ 0 0 := by
    refine ⟨OpenPartialHomeomorph.refl ℝ², Θ₂, mem_univ 0, rfl, contDiffAt_id, contDiffAt_id,
      by rw [hf₄0]; exact h0_Θ₂, by rw [hf₄0, hΘ₂_coe, hΞ₂0, hf₅0],
      by rw [hf₄0]; exact hΘ₂_c, by rw [hf₅0]; exact hΘ₂s_c, ?_⟩
    have hmem_Θ₂ := hf₄_c.continuousAt.tendsto.eventually
      (hf₄0.symm ▸ Θ₂.open_source.mem_nhds h0_Θ₂)
    filter_upwards [hmem_Θ₂, hdiff_fac] with q hq hfac
    refine ⟨hq, ?_⟩
    rw [hΘ₂_coe]
    ext i; fin_cases i
    · simp [Ξ₂, f₄, f₅]
    · simp [Ξ₂, f₄, f₅]
    · change q 1 ^ 2 * r q - r (toLp 2 ![q 0, 0]) * q 1 ^ 2 = q 1 ^ 3 * b q
      have hsub : q 1 ^ 2 * r q - r (toLp 2 ![q 0, 0]) * q 1 ^ 2 = q 1 ^ 2 * diff q := by
        dsimp [diff, j₂]; ring
      rw [hsub, hfac]; ring
  -- Apply Whitney's even/odd smooth decomposition to `g (w, u) = b (u, w)`.
  let g_even : ℝ × ℝ → ℝ := fun p ↦ b (toLp 2 ![p.2, p.1])
  have hg_even_c : ContDiffAt ℝ ∞ g_even (0, 0) := by
    let sw : ℝ × ℝ → ℝ² := fun p ↦ p.2 • EuclideanSpace.single 0 (1 : ℝ) +
      p.1 • EuclideanSpace.single 1 (1 : ℝ)
    have hsw_c : ContDiff ℝ ∞ sw :=
      (contDiff_snd.smul contDiff_const).add (contDiff_fst.smul contDiff_const)
    have hsw0 : sw (0, 0) = 0 := by simp [sw]
    have heq : g_even = b ∘ sw := by
      funext p; dsimp [g_even, Function.comp_def, sw]; congr 1
      ext i; fin_cases i <;> simp
    rw [heq]; exact (hsw0.symm ▸ hb_c).comp (0, 0) hsw_c.contDiffAt
  obtain ⟨α₀, β₀, hα₀_c, hβ₀_c, hdecomp⟩ := exists_contDiffAt_even_odd_decomp hg_even_c
  have hα₀_0 : α₀ (0, 0) = b 0 := by
    have h0 := hdecomp.self_of_nhds
    simp [g_even] at h0; exact h0.symm
  have hα₀_ne : α₀ (0, 0) ≠ 0 := by rw [hα₀_0]; exact hb0_ne
  let proj10 : ℝ³ → ℝ × ℝ := fun X ↦ (X 1, X 0)
  have hproj10_c : ContDiff ℝ ∞ proj10 := Q1.contDiff.prodMk Q0.contDiff
  have hproj10_0 : proj10 0 = (0, 0) := rfl
  let α₃ : ℝ³ → ℝ := fun X ↦ α₀ (proj10 X)
  let β₃ : ℝ³ → ℝ := fun X ↦ β₀ (proj10 X)
  have hα₃_c : ContDiffAt ℝ ∞ α₃ 0 := (hproj10_0.symm ▸ hα₀_c).comp 0 hproj10_c.contDiffAt
  have hβ₃_c : ContDiffAt ℝ ∞ β₃ 0 := (hproj10_0.symm ▸ hβ₀_c).comp 0 hproj10_c.contDiffAt
  have hα₃0 : α₃ 0 ≠ 0 := hα₀_ne
  let Ξ₃ : ℝ³ → ℝ³ := fun X ↦ toLp 2 ![X 0, X 1, (X 2 - X 1 ^ 2 * β₃ X) / α₃ X]
  have hΞ₃_c : ContDiffAt ℝ ∞ Ξ₃ 0 :=
    contDiffAt_toLp3_3 Q0.contDiff.contDiffAt Q1.contDiff.contDiffAt
      ((Q2.contDiff.contDiffAt.sub ((Q1.contDiff.pow 2).contDiffAt.mul hβ₃_c)).div hα₃_c hα₃0)
  have hΞ₃0 : Ξ₃ 0 = 0 := by ext i; fin_cases i <;> simp [Ξ₃]
  have hΞ₃_ker : LinearMap.ker (fderiv ℝ Ξ₃ 0 : ℝ³ →ₗ[ℝ] ℝ³) = ⊥ := by
    have hsq_fd : HasFDerivAt (fun X : ℝ³ ↦ Q1 X ^ 2) (0 : ℝ³ →L[ℝ] ℝ) 0 := by
      simpa using (Q1.hasFDerivAt (x := (0 : ℝ³))).pow 2
    have hmul0 : HasFDerivAt (fun X : ℝ³ ↦ Q1 X ^ 2 * β₃ X) (0 : ℝ³ →L[ℝ] ℝ) 0 := by
      have h := hsq_fd.fun_mul (hβ₃_c.differentiableAt (by simp)).hasFDerivAt
      simpa using h
    have hnum0 : HasFDerivAt (fun X : ℝ³ ↦ Q2 X - Q1 X ^ 2 * β₃ X) (Q2 : ℝ³ →L[ℝ] ℝ) 0 := by
      simpa using Q2.hasFDerivAt.fun_sub hmul0
    have hdiv_fd : HasFDerivAt (fun X : ℝ³ ↦ (Q2 X - Q1 X ^ 2 * β₃ X) / α₃ X)
        ((α₃ 0)⁻¹ • (Q2 : ℝ³ →L[ℝ] ℝ)) 0 := by
      have h := hnum0.fun_mul ((hα₃_c.inv hα₃0).differentiableAt (by simp)).hasFDerivAt
      have heq_fn : (fun X : ℝ³ ↦ (Q2 X - Q1 X ^ 2 * β₃ X) * α₃⁻¹ X) =
          fun X ↦ (Q2 X - Q1 X ^ 2 * β₃ X) / α₃ X :=
        funext fun _ ↦ (div_eq_mul_inv _ _).symm
      rw [heq_fn] at h
      convert h using 1
      ext v
      simp [Q1, Q2, mul_comm]
    have hcomp : Ξ₃ = fun X ↦ Q0 X • EuclideanSpace.single 0 (1 : ℝ) +
        Q1 X • EuclideanSpace.single 1 (1 : ℝ) +
        ((Q2 X - Q1 X ^ 2 * β₃ X) / α₃ X) • EuclideanSpace.single 2 (1 : ℝ) := by
      funext X; ext i; fin_cases i <;> simp [Ξ₃, Q0, Q1, Q2]
    have hfd_all : HasFDerivAt Ξ₃
        ((Q0 : ℝ³ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
          (Q1 : ℝ³ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1) +
          (((α₃ 0)⁻¹ • (Q2 : ℝ³ →L[ℝ] ℝ)).smulRight (EuclideanSpace.single 2 1))) 0 := by
      rw [hcomp]
      exact ((Q0.hasFDerivAt.smul_const _).add (Q1.hasFDerivAt.smul_const _)).add
        (hdiv_fd.smul_const _)
    rw [Submodule.eq_bot_iff]; intro v hv
    have hv' : fderiv ℝ Ξ₃ 0 v = 0 := hv
    rw [hfd_all.fderiv] at hv'
    have h0 : v 0 = 0 := by simpa [Q0] using congrArg (fun z : ℝ³ ↦ z 0) hv'
    have h1 : v 1 = 0 := by simpa [Q1] using congrArg (fun z : ℝ³ ↦ z 1) hv'
    have h2' : (α₃ 0)⁻¹ * v 2 = 0 := by simpa [Q2] using congrArg (fun z : ℝ³ ↦ z 2) hv'
    have h2 : v 2 = 0 := (mul_eq_zero.mp h2').resolve_left (inv_ne_zero hα₃0)
    ext i; fin_cases i <;> assumption
  obtain ⟨Θ₃, hΘ₃_coe, h0_Θ₃, hΘ₃_c, hΘ₃s_c⟩ :=
    exists_openPartialHomeomorph3_of_ker_eq_bot hΞ₃_c hΞ₃_ker
  rw [hΞ₃0] at hΘ₃s_c
  have hce0 : cuspidalEdgeModel 0 = 0 := by ext i; fin_cases i <;> simp
  have haeq₂ : IsSurfaceAEquivAt f₅ cuspidalEdgeModel 0 0 := by
    refine ⟨OpenPartialHomeomorph.refl ℝ², Θ₃, mem_univ 0, rfl, contDiffAt_id, contDiffAt_id,
      by rw [hf₅0]; exact h0_Θ₃, by rw [hf₅0, hΘ₃_coe, hΞ₃0, hce0],
      by rw [hf₅0]; exact hΘ₃_c, by rw [hce0]; exact hΘ₃s_c, ?_⟩
    let rev : ℝ² → ℝ × ℝ := fun q ↦ (q 1, q 0)
    have hrev_c : Continuous rev := P1.continuous.prodMk P0.continuous
    have hrev0 : rev 0 = (0, 0) := rfl
    have hdecomp_q : ∀ᶠ q in 𝓝 (0 : ℝ²),
        b q = α₀ (q 1 ^ 2, q 0) + q 1 * β₀ (q 1 ^ 2, q 0) := by
      filter_upwards [(hrev0 ▸ hrev_c.continuousAt.tendsto).eventually hdecomp] with q hq
      have hqid : (toLp 2 ![q 0, q 1] : ℝ²) = q := by ext i; fin_cases i <;> simp
      simpa [g_even, rev, hqid] using hq
    have hmem_Θ₃ := hf₅_c.continuousAt.tendsto.eventually
      (hf₅0.symm ▸ Θ₃.open_source.mem_nhds h0_Θ₃)
    have hα_f₅ : ∀ᶠ q in 𝓝 (0 : ℝ²), α₃ (f₅ q) ≠ 0 :=
      (hf₅0.symm ▸ hf₅_c.continuousAt.tendsto).eventually
        (hα₃_c.continuousAt.eventually_ne hα₃0)
    filter_upwards [hmem_Θ₃, hdecomp_q, hα_f₅] with q hq hbq hαq
    refine ⟨hq, ?_⟩
    rw [hΘ₃_coe]
    ext i; fin_cases i
    · simp [Ξ₃, f₅]
    · simp [Ξ₃, f₅]
    · have hαq' : α₀ (q 1 ^ 2, q 0) ≠ 0 := by simpa [α₃, proj10, f₅] using hαq
      change (q 1 ^ 3 * b q - (q 1 ^ 2) ^ 2 * β₀ (q 1 ^ 2, q 0)) / α₀ (q 1 ^ 2, q 0) = q 1 ^ 3
      have hnum : q 1 ^ 3 * (α₀ (q 1 ^ 2, q 0) + q 1 * β₀ (q 1 ^ 2, q 0)) -
          (q 1 ^ 2) ^ 2 * β₀ (q 1 ^ 2, q 0) = q 1 ^ 3 * α₀ (q 1 ^ 2, q 0) := by ring
      rw [hbq, hnum, mul_div_cancel_right₀ _ hαq']
  exact haeq₁.trans haeq₂

/-- Standard Lean axioms cuspidal-edge normal form once the first coordinate is straightened and `q
  1 = 0`
values are killed (`f₃(u, v) = (u, y₃(u, v), z₃(u, v))` with `y₃(u, 0) = z₃(u, 0) = 0`,
`∂_v f₃(q) = q 1 • h₂(q)`, `h₂(0) = (·, 1, 0)`, `∂_v (h₂ · 2)(0) ≠ 0`). -/
private theorem isCuspidalEdgeAt_of_straightened {y₃ z₃ : ℝ² → ℝ} {h₂ : ℝ² → ℝ³}
    (hy₃_c : ContDiffAt ℝ ∞ y₃ 0) (hz₃_c : ContDiffAt ℝ ∞ z₃ 0) (hh₂_c : ContDiffAt ℝ ∞ h₂ 0)
    (hy₃_line : ∀ᶠ q in 𝓝 (0 : ℝ²), q 1 = 0 → y₃ q = 0)
    (hz₃_line : ∀ᶠ q in 𝓝 (0 : ℝ²), q 1 = 0 → z₃ q = 0)
    (hy₃_v : ∀ᶠ q in 𝓝 (0 : ℝ²), partialV y₃ q = q 1 * h₂ q 1)
    (hz₃_v : ∀ᶠ q in 𝓝 (0 : ℝ²), partialV z₃ q = q 1 * h₂ q 2)
    (hh₂1_0 : h₂ 0 1 = 1) (hh₂2_0 : h₂ 0 2 = 0)
    (hh₂2_v0 : partialV (fun q ↦ h₂ q 2) 0 ≠ 0) :
    IsCuspidalEdgeAt (fun q : ℝ² ↦ (toLp 2 ![q 0, y₃ q, z₃ q] : ℝ³)) 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let Q1 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1
  let Q2 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2
  have hh₂1_c : ContDiffAt ℝ ∞ (fun q ↦ h₂ q 1) 0 := Q1.contDiff.contDiffAt.comp 0 hh₂_c
  have hh₂2_c : ContDiffAt ℝ ∞ (fun q ↦ h₂ q 2) 0 := Q2.contDiff.contDiffAt.comp 0 hh₂_c
  obtain ⟨Y₂, hY₂_c, hy₃_sq, hY₂0_eq⟩ :=
    double_verticalFactor_at_zero hy₃_c hh₂1_c hy₃_line hy₃_v
  obtain ⟨Z₂, hZ₂_c, hz₃_sq, hZ₂0_eq⟩ :=
    double_verticalFactor_at_zero hz₃_c hh₂2_c hz₃_line hz₃_v
  have hY₂0 : Y₂ 0 = 1 / 2 := by rw [hh₂1_0] at hY₂0_eq; linarith
  have hZ₂0 : Z₂ 0 = 0 := by rw [hh₂2_0] at hZ₂0_eq; linarith
  -- Deduce `partialV Z₂ 0 ≠ 0` by differentiating `z₃(0, t) = t^2 * Z₂(0, t)` once.
  have hZ₂_v0 : partialV Z₂ 0 ≠ 0 := by
    let ι₁ : ℝ → ℝ² := fun t ↦ toLp 2 ![0, t]
    have hι₁_eq : ι₁ = fun t : ℝ ↦ t • EuclideanSpace.single 1 (1 : ℝ) := by
      funext t; ext i; fin_cases i <;> simp [ι₁]
    have hι₁_c : ContDiff ℝ ∞ ι₁ := by rw [hι₁_eq]; exact contDiff_id.smul contDiff_const
    have hι₁0 : ι₁ 0 = 0 := by ext i; fin_cases i <;> simp [ι₁]
    have hι₁_d : ∀ t : ℝ, HasDerivAt ι₁ (EuclideanSpace.single 1 1) t := fun t ↦ by
      rw [hι₁_eq]; simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 2) 1)
    let k : ℝ → ℝ := fun t ↦ h₂ (ι₁ t) 2
    let g : ℝ → ℝ := fun t ↦ Z₂ (ι₁ t)
    have hk_c : ContDiffAt ℝ ∞ k 0 := (hι₁0.symm ▸ hh₂2_c).comp 0 hι₁_c.contDiffAt
    have hg_c : ContDiffAt ℝ ∞ g 0 := (hι₁0.symm ▸ hZ₂_c).comp 0 hι₁_c.contDiffAt
    have hdg_c : ContDiffAt ℝ ∞ (deriv g) 0 := hg_c.derivWithin (by simp)
    have ht_ev_z : (fun t ↦ z₃ (ι₁ t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t ^ 2 * g t := by
      filter_upwards [(hι₁0.symm ▸ hι₁_c.continuous.continuousAt.tendsto).eventually hz₃_sq]
        with t ht
      simpa [ι₁, g] using ht
    have ht_ev_zv : (fun t ↦ partialV z₃ (ι₁ t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t * k t := by
      filter_upwards [(hι₁0.symm ▸ hι₁_c.continuous.continuousAt.tendsto).eventually hz₃_v]
        with t ht
      simpa [ι₁, k] using ht
    have hz₃_tend :=
      (hι₁0.symm ▸ hι₁_c.continuous.continuousAt.tendsto).eventually
        (eventually_differentiableAt_of_contDiffAt hz₃_c)
    have hg_ev := eventually_differentiableAt_of_contDiffAt hg_c
    have hmul_ev : ∀ᶠ t in 𝓝 (0 : ℝ), t * k t = t * (2 * g t + t * deriv g t) := by
      filter_upwards [ht_ev_z.eventually_nhds, ht_ev_zv, hz₃_tend, hg_ev]
        with t hzt hzv hz₃t hgt
      have hzt' : (fun s ↦ z₃ (ι₁ s)) =ᶠ[𝓝 t] fun s ↦ s ^ 2 * g s := hzt
      have hderiv_l : deriv (fun s ↦ z₃ (ι₁ s)) t = t * k t := by
        change deriv (z₃ ∘ ι₁) t = t * k t
        rw [← hzv, partialV_def, ← (hz₃t.hasFDerivAt.comp_hasDerivAt t (hι₁_d t)).deriv]
      have hderiv_r : deriv (fun s ↦ s ^ 2 * g s) t = 2 * t * g t + t ^ 2 * deriv g t := by
        have hd := (hasDerivAt_pow 2 t).fun_mul hgt.hasDerivAt
        simpa [two_mul, mul_comm, mul_left_comm, mul_assoc] using hd.deriv
      have heq := hderiv_l.symm.trans (hzt'.deriv_eq.trans hderiv_r)
      linarith
    have hrel : k =ᶠ[𝓝 (0 : ℝ)] fun t ↦ 2 * g t + t * deriv g t := by
      filter_upwards [hmul_ev] with t hmul
      by_cases ht : t = 0
      · subst ht; simp [k, g, hι₁0, hh₂2_0, hZ₂0]
      · exact mul_left_cancel₀ ht hmul
    have hk_d0 : deriv k 0 = partialV (fun q ↦ h₂ q 2) 0 := by
      have hd := ((hι₁0.symm ▸ hh₂2_c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        (hι₁_d 0)).deriv
      rw [hι₁0, ← partialV_def] at hd
      exact hd
    have hg_d0 : deriv g 0 = partialV Z₂ 0 := by
      have hd := ((hι₁0.symm ▸ hZ₂_c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        (hι₁_d 0)).deriv
      rw [hι₁0, ← partialV_def] at hd
      exact hd
    have hrhs_d0 : deriv (fun t ↦ 2 * g t + t * deriv g t) 0 = 3 * deriv g 0 := by
      have h1 : HasDerivAt (fun t ↦ 2 * g t) (2 * deriv g 0) 0 :=
        (hg_c.differentiableAt (by simp)).hasDerivAt.const_mul 2
      have h2 : HasDerivAt (fun t ↦ t * deriv g t)
          (1 * deriv g 0 + (0 : ℝ) * deriv (deriv g) 0) 0 :=
        (hasDerivAt_id 0).fun_mul (hdg_c.differentiableAt (by simp)).hasDerivAt
      have hd := (h1.fun_add h2).deriv
      linarith
    have h3 : partialV (fun q ↦ h₂ q 2) 0 = 3 * partialV Z₂ 0 := by
      rw [← hk_d0, hrel.deriv_eq, hrhs_d0, hg_d0]
    intro h0
    apply hh₂2_v0
    rw [h3, h0, mul_zero]
  have hY₂_pos0 : 0 < Y₂ 0 := by linarith
  have hY₂0_ne : Y₂ 0 ≠ 0 := hY₂_pos0.ne'
  let Φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 * Real.sqrt (Y₂ q)]
  have hΦ_c : ContDiffAt ℝ ∞ Φ 0 :=
    contDiffAt_toLp2 P0.contDiff.contDiffAt
      (P1.contDiff.contDiffAt.mul (hY₂_c.sqrt hY₂0_ne))
  have hΦ0 : Φ 0 = 0 := by ext i; fin_cases i <;> simp [Φ]
  have hΦ_u0 : partialU Φ 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [partialU_eq_deriv (hΦ_c.differentiableAt (by simp))]
    have hline : (fun t : ℝ ↦ Φ (toLp 2 ![t, (0 : ℝ²) 1])) =
        fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ) := by
      funext t; ext i; fin_cases i <;> simp [Φ]
    rw [hline]
    simpa using ((hasDerivAt_id ((0 : ℝ²) 0)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).deriv
  have hΦ_v0 : partialV Φ 0 = Real.sqrt (Y₂ 0) • EuclideanSpace.single 1 (1 : ℝ) := by
    rw [partialV_eq_deriv (hΦ_c.differentiableAt (by simp))]
    let ι₁ : ℝ → ℝ² := fun t ↦ toLp 2 ![(0 : ℝ²) 0, t]
    have hι₁_eq : ι₁ = fun t : ℝ ↦ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext t; ext i; fin_cases i <;> simp [ι₁]
    have hι₁_c : ContDiff ℝ ∞ ι₁ := by rw [hι₁_eq]; exact contDiff_id.smul contDiff_const
    have hι₁0 : ι₁ 0 = 0 := by ext i; fin_cases i <;> simp [ι₁]
    let s_fn : ℝ → ℝ := fun t ↦ Real.sqrt (Y₂ (ι₁ t))
    have hs_c : ContDiffAt ℝ ∞ s_fn 0 := (hι₁0.symm ▸ hY₂_c.sqrt hY₂0_ne).comp 0 hι₁_c.contDiffAt
    have hline : (fun t : ℝ ↦ Φ (toLp 2 ![(0 : ℝ²) 0, t])) =
        fun t ↦ (t * s_fn t) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ²) := by
      funext t; ext i; fin_cases i <;> simp [Φ, s_fn, ι₁]
    rw [hline]
    have hd : HasDerivAt (fun t ↦ (t * s_fn t) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ²))
        ((1 * s_fn 0 + (0 : ℝ) * deriv s_fn 0) •
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ²)) 0 :=
      ((hasDerivAt_id 0).fun_mul (hs_c.differentiableAt (by simp)).hasDerivAt).smul_const _
    have h01 : (0 : ℝ²) 1 = 0 := rfl
    rw [h01, hd.deriv]
    simp [s_fn, hι₁0]
  have hdet_Φ : planarJacDet Φ 0 ≠ 0 := by
    rw [planarJacDet_def, hΦ_u0, hΦ_v0]
    simp [(Real.sqrt_pos.mpr hY₂_pos0).ne']
  obtain ⟨φ, hφ_coe, h0_φ, hφ_c, hφs_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΦ_c hdet_Φ
  rw [hΦ0] at hφs_c
  have hφ0 : φ 0 = 0 := by rw [hφ_coe, hΦ0]
  have hφs0 : φ.symm 0 = 0 := by conv_lhs => rw [← hφ0]; exact φ.left_inv h0_φ
  let r : ℝ² → ℝ := fun w ↦ Z₂ (φ.symm w) / Y₂ (φ.symm w)
  have hr_c : ContDiffAt ℝ ∞ r 0 :=
    ((hφs0.symm ▸ hZ₂_c).comp 0 hφs_c).div
      ((hφs0.symm ▸ hY₂_c).comp 0 hφs_c) (by rw [hφs0]; exact hY₂0_ne)
  have hr0 : r 0 = 0 := by simp [r, hφs0, hZ₂0]
  have hrv0 : partialV r 0 ≠ 0 := by
    have hcomp_ev : (r ∘ Φ) =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ Z₂ q / Y₂ q := by
      filter_upwards [φ.open_source.mem_nhds h0_φ] with q hq
      have hφq : Φ q = φ q := (congrFun hφ_coe q).symm
      dsimp only [Function.comp_def, r]
      rw [hφq, φ.left_inv hq]
    have hrhs_v : partialV (fun q ↦ Z₂ q / Y₂ q) 0 ≠ 0 := by
      have hdiv_d : HasFDerivAt (fun q ↦ Z₂ q / Y₂ q)
          ((Y₂ 0)⁻¹ • fderiv ℝ Z₂ 0) 0 := by
        have h := (hZ₂_c.differentiableAt (by simp)).hasFDerivAt.fun_mul
          ((hY₂_c.inv hY₂0_ne).differentiableAt (by simp)).hasFDerivAt
        have heq_fn : (fun q ↦ Z₂ q * Y₂⁻¹ q) = fun q ↦ Z₂ q / Y₂ q :=
          funext fun _ ↦ (div_eq_mul_inv _ _).symm
        rw [heq_fn] at h
        convert h using 1
        ext v
        simp [hZ₂0]
      rw [partialV_def, hdiv_d.fderiv, smul_apply, ← partialV_def, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hY₂0_ne) hZ₂_v0
    have hlhs_v : partialV (r ∘ Φ) 0 = Real.sqrt (Y₂ 0) * partialV r 0 := by
      rw [partialV_def, fderiv_comp 0 (hΦ0.symm ▸ hr_c.differentiableAt (by simp))
          (hΦ_c.differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, ← partialV_def, hΦ_v0, hΦ0, map_smul, ← partialV_def,
        smul_eq_mul]
    have heq_v : partialV (r ∘ Φ) 0 = partialV (fun q ↦ Z₂ q / Y₂ q) 0 := by
      rw [partialV_def, hcomp_ev.fderiv_eq, ← partialV_def]
    intro h0
    apply hrhs_v
    rw [← heq_v, hlhs_v, h0, mul_zero]
  let f₃ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, y₃ q, z₃ q]
  let f₄ : ℝ² → ℝ³ := fun w ↦ toLp 2 ![w 0, w 1 ^ 2, w 1 ^ 2 * r w]
  have hf₃0 : f₃ 0 = 0 := by
    have hy₃0 : y₃ 0 = 0 := hy₃_line.self_of_nhds rfl
    have hz₃0 : z₃ 0 = 0 := hz₃_line.self_of_nhds rfl
    ext i; fin_cases i <;> simp [f₃, hy₃0, hz₃0]
  have hf₄0 : f₄ 0 = 0 := by ext i; fin_cases i <;> simp [f₄]
  have haeq : IsSurfaceAEquivAt f₃ f₄ 0 0 := by
    refine ⟨φ, OpenPartialHomeomorph.refl ℝ³, h0_φ, hφ0, hφ_c, hφs_c,
      mem_univ (f₃ 0), by simp [hf₃0, hf₄0], contDiffAt_id, contDiffAt_id, ?_⟩
    have hY₂_pos_ev : ∀ᶠ q in 𝓝 (0 : ℝ²), 0 ≤ Y₂ q :=
      (hY₂_c.continuousAt.eventually (Ioi_mem_nhds hY₂_pos0)).mono fun _ hq ↦ hq.le
    have hY₂_ne_ev : ∀ᶠ q in 𝓝 (0 : ℝ²), Y₂ q ≠ 0 := hY₂_c.continuousAt.eventually_ne hY₂0_ne
    filter_upwards [φ.open_source.mem_nhds h0_φ, hy₃_sq, hz₃_sq, hY₂_pos_ev, hY₂_ne_ev]
      with q hq_src hyq hzq hYnn hYne
    refine ⟨mem_univ _, ?_⟩
    have hsymm : φ.symm (φ q) = q := φ.left_inv hq_src
    have hφ_eq : φ q = Φ q := congrFun hφ_coe q
    ext i; fin_cases i
    · simp [f₃, f₄, hφ_eq, Φ]
    · simp [f₃, f₄, hφ_eq, Φ, hyq, mul_pow, Real.sq_sqrt hYnn]
    · change (f₃ q) 2 = (f₄ (φ q)) 2
      have h2 : (f₄ (φ q)) 2 = (φ q 1) ^ 2 * (Z₂ (φ.symm (φ q)) / Y₂ (φ.symm (φ q))) := by
        simp [f₄, r]
      rw [h2, hsymm, hφ_eq]
      have hΦ1 : Φ q 1 = q 1 * Real.sqrt (Y₂ q) := by simp [Φ]
      rw [hΦ1, mul_pow, Real.sq_sqrt hYnn, mul_assoc, mul_div_cancel₀ _ hYne]
      simp [f₃, hzq]
  exact haeq.trans (isCuspidalEdgeAt_of_vsq_mul hr_c hr0 hrv0)

/-- Every first-kind adapted wave front at `0` (`IsFirstKindAdapted f ν h U 0`) is locally
$C^\infty$ $\mathcal{A}$-equivalent to `cuspidalEdgeModel` at `0`. -/
private theorem isCuspidalEdgeAt_of_firstKindAdapted_zero {f ν h : ℝ² → ℝ³} {U : Set ℝ²}
    (ha : IsFirstKindAdapted f ν h U 0) : IsCuspidalEdgeAt f 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let Q0 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0
  let Q1 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1
  let Q2 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2
  obtain ⟨f₁, h₁, haeq₁, hf₁_c, hh₁_c, hf₁0, hf₁_u0, hh₁0, hf₁_v, hh₁2_v⟩ :=
    firstKind_affine_normalize ha
  -- Step A: straighten the first coordinate via `Φ₁(q) = (f₁ q 0, q 1)`.
  let x₁ : ℝ² → ℝ := fun q ↦ f₁ q 0
  have hx₁_c : ContDiffAt ℝ ∞ x₁ 0 := Q0.contDiff.contDiffAt.comp 0 hf₁_c
  have hx₁0 : x₁ 0 = 0 := by simp [x₁, hf₁0]
  have hx₁_u0 : partialU x₁ 0 = 1 := by
    rw [partialU_def]
    change fderiv ℝ (Q0 ∘ f₁) 0 (EuclideanSpace.single 0 1) = 1
    rw [fderiv_comp 0 Q0.differentiableAt (hf₁_c.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, Q0.fderiv, ← partialU_def, hf₁_u0]
    simp [Q0]
  have hx₁_v0 : partialV x₁ 0 = 0 := by
    rw [partialV_def]
    change fderiv ℝ (Q0 ∘ f₁) 0 (EuclideanSpace.single 1 1) = 0
    rw [fderiv_comp 0 Q0.differentiableAt (hf₁_c.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, Q0.fderiv, ← partialV_def, hf₁_v.self_of_nhds]
    simp [Q0]
  let Φ₁ : ℝ² → ℝ² := fun q ↦ toLp 2 ![x₁ q, q 1]
  have hΦ₁_c : ContDiffAt ℝ ∞ Φ₁ 0 := contDiffAt_toLp2 hx₁_c P1.contDiff.contDiffAt
  have hΦ₁0 : Φ₁ 0 = 0 := by ext i; fin_cases i <;> simp [Φ₁, hx₁0]
  have hdet_Φ₁ : planarJacDet Φ₁ 0 ≠ 0 := by
    have hcomp : Φ₁ = fun q ↦ x₁ q • EuclideanSpace.single 0 (1 : ℝ) +
        P1 q • EuclideanSpace.single 1 (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp [Φ₁, P1]
    have hx₁d := hx₁_c.differentiableAt (by simp)
    have hP1u : partialU P1 0 = 0 := by rw [partialU_def, P1.fderiv]; simp [P1]
    have hP1v : partialV P1 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
    have hu : partialU Φ₁ 0 = EuclideanSpace.single 0 (1 : ℝ) := by
      rw [hcomp, partialU_add (hx₁d.fun_smul (differentiableAt_const _))
        (P1.differentiableAt.fun_smul (differentiableAt_const _)),
        partialU_smul hx₁d (differentiableAt_const _),
        partialU_smul P1.differentiableAt (differentiableAt_const _),
        partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero,
        hx₁_u0, hP1u, one_smul, zero_smul, add_zero]
    have hv : partialV Φ₁ 0 = EuclideanSpace.single 1 (1 : ℝ) := by
      rw [hcomp, partialV_add (hx₁d.fun_smul (differentiableAt_const _))
        (P1.differentiableAt.fun_smul (differentiableAt_const _)),
        partialV_smul hx₁d (differentiableAt_const _),
        partialV_smul P1.differentiableAt (differentiableAt_const _),
        partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero,
        hx₁_v0, hP1v, zero_smul, one_smul, zero_add]
    rw [planarJacDet_def, hu, hv]; simp
  obtain ⟨φ₁, hφ₁_coe, h0_φ₁, hφ₁_c, hφ₁s_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΦ₁_c hdet_Φ₁
  rw [hΦ₁0] at hφ₁s_c
  have hφ₁0 : φ₁ 0 = 0 := by rw [hφ₁_coe, hΦ₁0]
  have hφ₁s0 : φ₁.symm 0 = 0 := by conv_lhs => rw [← hφ₁0]; exact φ₁.left_inv h0_φ₁
  let ψ₁ : ℝ² → ℝ² := φ₁.symm
  have hψ₁_c : ContDiffAt ℝ ∞ ψ₁ 0 := hφ₁s_c
  have hψ₁0 : ψ₁ 0 = 0 := hφ₁s0
  have hψ₁_id : ∀ᶠ w in 𝓝 (0 : ℝ²), x₁ (ψ₁ w) = w 0 ∧ ψ₁ w 1 = w 1 := by
    filter_upwards [φ₁.open_target.mem_nhds (hφ₁0 ▸ φ₁.map_source h0_φ₁)] with w hw
    have hrinv : Φ₁ (ψ₁ w) = w := by rw [← hφ₁_coe]; exact φ₁.right_inv hw
    exact ⟨by simpa [Φ₁] using congrArg (fun z : ℝ² ↦ z 0) hrinv,
      by simpa [Φ₁] using congrArg (fun z : ℝ² ↦ z 1) hrinv⟩
  let y₂ : ℝ² → ℝ := fun w ↦ f₁ (ψ₁ w) 1
  let z₂ : ℝ² → ℝ := fun w ↦ f₁ (ψ₁ w) 2
  have hy₂_c : ContDiffAt ℝ ∞ y₂ 0 :=
    Q1.contDiff.contDiffAt.comp 0 ((hψ₁0.symm ▸ hf₁_c).comp 0 hψ₁_c)
  have hz₂_c : ContDiffAt ℝ ∞ z₂ 0 :=
    Q2.contDiff.contDiffAt.comp 0 ((hψ₁0.symm ▸ hf₁_c).comp 0 hψ₁_c)
  have hy₂0 : y₂ 0 = 0 := by simp [y₂, hψ₁0, hf₁0]
  have hz₂0 : z₂ 0 = 0 := by simp [z₂, hψ₁0, hf₁0]
  let f₂ : ℝ² → ℝ³ := fun w ↦ toLp 2 ![w 0, y₂ w, z₂ w]
  have hf₂_c : ContDiffAt ℝ ∞ f₂ 0 := contDiffAt_toLp3 P0.contDiff.contDiffAt hy₂_c hz₂_c
  have hf₂0 : f₂ 0 = 0 := by ext i; fin_cases i <;> simp [f₂, hy₂0, hz₂0]
  have haeq₂ : IsSurfaceAEquivAt f₁ f₂ 0 0 := by
    refine ⟨φ₁, OpenPartialHomeomorph.refl ℝ³, h0_φ₁, hφ₁0, hφ₁_c, hφ₁s_c,
      mem_univ (f₁ 0), by simp [hf₁0, hf₂0], contDiffAt_id, contDiffAt_id, ?_⟩
    filter_upwards [φ₁.open_source.mem_nhds h0_φ₁] with q hq
    refine ⟨mem_univ _, ?_⟩
    have hlinv : ψ₁ (φ₁ q) = q := φ₁.left_inv hq
    have hφq : φ₁ q = Φ₁ q := congrFun hφ₁_coe q
    ext i; fin_cases i
    · simp [f₂, hφq, Φ₁, x₁]
    · simp [f₂, y₂, hlinv]
    · simp [f₂, z₂, hlinv]
  -- Compute `partialV y₂`, `partialV z₂`, and the smooth factor `h₂`.
  let denom : ℝ² → ℝ := fun w ↦ partialU x₁ (ψ₁ w)
  have hdenom_c : ContDiffAt ℝ ∞ denom 0 :=
    (hψ₁0.symm ▸ hx₁_c.partialU (m := ∞) (by simp)).comp 0 hψ₁_c
  have hdenom0 : denom 0 = 1 := by simp [denom, hψ₁0, hx₁_u0]
  let h₂ : ℝ² → ℝ³ := fun w ↦
    (-h₁ (ψ₁ w) 0 / denom w) • partialU f₁ (ψ₁ w) + h₁ (ψ₁ w)
  have hh₂_c : ContDiffAt ℝ ∞ h₂ 0 := by
    have hh₁_ψ : ContDiffAt ℝ ∞ (fun w ↦ h₁ (ψ₁ w)) 0 := (hψ₁0.symm ▸ hh₁_c).comp 0 hψ₁_c
    have hh₁0_ψ : ContDiffAt ℝ ∞ (fun w ↦ h₁ (ψ₁ w) 0) 0 := Q0.contDiff.contDiffAt.comp 0 hh₁_ψ
    have hfu_ψ : ContDiffAt ℝ ∞ (fun w ↦ partialU f₁ (ψ₁ w)) 0 :=
      (hψ₁0.symm ▸ hf₁_c.partialU (m := ∞) (by simp)).comp 0 hψ₁_c
    exact ((hh₁0_ψ.neg.div hdenom_c (by rw [hdenom0]; exact one_ne_zero)).smul hfu_ψ).add hh₁_ψ
  have hh₂0 : h₂ 0 = EuclideanSpace.single 1 1 := by
    simp [h₂, hψ₁0, hh₁0]
  have hh₂1_0 : h₂ 0 1 = 1 := by rw [hh₂0]; simp
  have hh₂2_0 : h₂ 0 2 = 0 := by rw [hh₂0]; simp
  have hψ₁_derivs : ∀ᶠ w in 𝓝 (0 : ℝ²),
      partialV (fun r ↦ ψ₁ r 1) w = 1 ∧
      partialV (fun r ↦ ψ₁ r 0) w = w 1 * (-h₁ (ψ₁ w) 0 / denom w) ∧
      partialV y₂ w = w 1 * h₂ w 1 ∧
      partialV z₂ w = w 1 * h₂ w 2 := by
    have hψ₁_tend : Tendsto ψ₁ (𝓝 (0 : ℝ²)) (𝓝 0) := by
      simpa [hψ₁0] using hψ₁_c.continuousAt.tendsto
    have hψ₁_d_ev := eventually_differentiableAt_of_contDiffAt hψ₁_c
    have hf₁_d_ev := hψ₁_tend.eventually (eventually_differentiableAt_of_contDiffAt hf₁_c)
    have hf₁v_ev := hψ₁_tend.eventually hf₁_v
    have hdenom_ne_ev : ∀ᶠ w in 𝓝 (0 : ℝ²), denom w ≠ 0 :=
      hdenom_c.continuousAt.eventually_ne (by rw [hdenom0]; exact one_ne_zero)
    filter_upwards [hψ₁_id.eventually_nhds, hψ₁_d_ev, hf₁_d_ev, hf₁v_ev, hdenom_ne_ev]
      with w hid hψd hf₁d hf₁vw hden_ne
    have hid0 : (fun r ↦ x₁ (ψ₁ r)) =ᶠ[𝓝 w] fun r ↦ r 0 := hid.mono fun _ h ↦ h.1
    have hid1 : (fun r ↦ ψ₁ r 1) =ᶠ[𝓝 w] fun r ↦ r 1 := hid.mono fun _ h ↦ h.2
    have hP0v : partialV P0 w = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
    have hP1v : partialV P1 w = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
    have hpv1 : partialV (fun r ↦ ψ₁ r 1) w = 1 := by
      rw [partialV_def, hid1.fderiv_eq, ← partialV_def]; exact hP1v
    have hpv_ψ : fderiv ℝ ψ₁ w (EuclideanSpace.single 1 1) =
        partialV (fun r ↦ ψ₁ r 0) w • EuclideanSpace.single 0 (1 : ℝ) +
          partialV (fun r ↦ ψ₁ r 1) w • EuclideanSpace.single 1 (1 : ℝ) := by
      have h0 : (fderiv ℝ ψ₁ w (EuclideanSpace.single 1 1)) 0 = partialV (fun r ↦ ψ₁ r 0) w := by
        rw [partialV_def]
        change (fderiv ℝ ψ₁ w (EuclideanSpace.single 1 1)) 0 =
          fderiv ℝ (P0 ∘ ψ₁) w (EuclideanSpace.single 1 1)
        rw [fderiv_comp w P0.differentiableAt hψd, ContinuousLinearMap.comp_apply, P0.fderiv]
        rfl
      have h1 : (fderiv ℝ ψ₁ w (EuclideanSpace.single 1 1)) 1 = partialV (fun r ↦ ψ₁ r 1) w := by
        rw [partialV_def]
        change (fderiv ℝ ψ₁ w (EuclideanSpace.single 1 1)) 1 =
          fderiv ℝ (P1 ∘ ψ₁) w (EuclideanSpace.single 1 1)
        rw [fderiv_comp w P1.differentiableAt hψd, ContinuousLinearMap.comp_apply, P1.fderiv]
        rfl
      ext i; fin_cases i <;> simp [h0, h1]
    have hchain_f₁ : partialV (f₁ ∘ ψ₁) w =
        partialV (fun r ↦ ψ₁ r 0) w • partialU f₁ (ψ₁ w) +
          w 1 • h₁ (ψ₁ w) := by
      rw [partialV_def, fderiv_comp w hf₁d hψd, ContinuousLinearMap.comp_apply, hpv_ψ, hpv1,
        map_add, map_smul, one_smul, ← partialU_def, ← partialV_def, hf₁vw, hid.self_of_nhds.2]
    have hpv0 : partialV (fun r ↦ ψ₁ r 0) w = w 1 * (-h₁ (ψ₁ w) 0 / denom w) := by
      have hx_zero : partialV (fun r ↦ x₁ (ψ₁ r)) w = 0 := by
        rw [partialV_def, hid0.fderiv_eq, ← partialV_def]; exact hP0v
      have hx_chain : partialV (fun r ↦ x₁ (ψ₁ r)) w = (partialV (f₁ ∘ ψ₁) w) 0 := by
        rw [partialV_def, partialV_def]
        change fderiv ℝ (Q0 ∘ (f₁ ∘ ψ₁)) w (EuclideanSpace.single 1 1) = _
        rw [fderiv_comp w Q0.differentiableAt (hf₁d.comp w hψd), ContinuousLinearMap.comp_apply,
          Q0.fderiv]
        rfl
      have h0_eq : partialV (fun r ↦ ψ₁ r 0) w * denom w + w 1 * h₁ (ψ₁ w) 0 = 0 := by
        have hc0 := congrArg (fun v : ℝ³ ↦ v 0) hchain_f₁
        have hpu_x : (partialU f₁ (ψ₁ w)) 0 = denom w := by
          dsimp [denom, x₁]
          rw [partialU_def, partialU_def]
          change _ = fderiv ℝ (Q0 ∘ f₁) (ψ₁ w) (EuclideanSpace.single 0 1)
          rw [fderiv_comp (ψ₁ w) Q0.differentiableAt hf₁d, ContinuousLinearMap.comp_apply,
            Q0.fderiv]
          rfl
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpu_x] at hc0
        linarith [hx_zero.symm.trans hx_chain]
      field_simp [hden_ne]
      linarith
    have hchain_h₂ : partialV (f₁ ∘ ψ₁) w = w 1 • h₂ w := by
      rw [hchain_f₁, hpv0]
      ext i; fin_cases i <;> (simp [h₂]; ring)
    have hy₂_w : partialV y₂ w = (partialV (f₁ ∘ ψ₁) w) 1 := by
      rw [partialV_def, partialV_def]
      change fderiv ℝ (Q1 ∘ (f₁ ∘ ψ₁)) w (EuclideanSpace.single 1 1) = _
      rw [fderiv_comp w Q1.differentiableAt (hf₁d.comp w hψd), ContinuousLinearMap.comp_apply,
        Q1.fderiv]
      rfl
    have hz₂_w : partialV z₂ w = (partialV (f₁ ∘ ψ₁) w) 2 := by
      rw [partialV_def, partialV_def]
      change fderiv ℝ (Q2 ∘ (f₁ ∘ ψ₁)) w (EuclideanSpace.single 1 1) = _
      rw [fderiv_comp w Q2.differentiableAt (hf₁d.comp w hψd), ContinuousLinearMap.comp_apply,
        Q2.fderiv]
      rfl
    exact ⟨hpv1, hpv0, by rw [hy₂_w, hchain_h₂]; simp, by rw [hz₂_w, hchain_h₂]; simp⟩
  have hh₂2_v0 : partialV (fun w ↦ h₂ w 2) 0 ≠ 0 := by
    let α_fn : ℝ² → ℝ := fun w ↦ -h₁ (ψ₁ w) 0 / denom w
    let β_fn : ℝ² → ℝ := fun w ↦ partialU f₁ (ψ₁ w) 2
    let γ_fn : ℝ² → ℝ := fun w ↦ h₁ (ψ₁ w) 2
    have hh₁_ψ : ContDiffAt ℝ ∞ (fun w ↦ h₁ (ψ₁ w)) 0 := (hψ₁0.symm ▸ hh₁_c).comp 0 hψ₁_c
    have hα_c : ContDiffAt ℝ ∞ α_fn 0 :=
      (Q0.contDiff.contDiffAt.comp 0 hh₁_ψ).neg.div hdenom_c (by rw [hdenom0]; exact one_ne_zero)
    have hβ_c : ContDiffAt ℝ ∞ β_fn 0 :=
      Q2.contDiff.contDiffAt.comp 0
        ((hψ₁0.symm ▸ hf₁_c.partialU (m := ∞) (by simp)).comp 0 hψ₁_c)
    have hγ_c : ContDiffAt ℝ ∞ γ_fn 0 := Q2.contDiff.contDiffAt.comp 0 hh₁_ψ
    have hα0 : α_fn 0 = 0 := by
      have : h₁ 0 0 = 0 := by simp [hh₁0]
      simp [α_fn, hψ₁0, this]
    have hβ0 : β_fn 0 = 0 := by simp [β_fn, hψ₁0, hf₁_u0]
    have hprod_v0 : partialV (fun w ↦ α_fn w * β_fn w) 0 = 0 := by
      rw [partialV_mul (hα_c.differentiableAt (by simp)) (hβ_c.differentiableAt (by simp)),
        hα0, hβ0]
      simp
    have hψ₁_v0 : partialV ψ₁ 0 = EuclideanSpace.single 1 1 := by
      obtain ⟨hpv1_0, hpv0_0, _, _⟩ := hψ₁_derivs.self_of_nhds
      have h0 : (partialV ψ₁ 0) 0 = 0 := by
        have hcomp : partialV (fun r ↦ ψ₁ r 0) 0 = (partialV ψ₁ 0) 0 := by
          rw [partialV_def, partialV_def]
          change fderiv ℝ (P0 ∘ ψ₁) 0 (EuclideanSpace.single 1 1) = _
          rw [fderiv_comp 0 P0.differentiableAt (hψ₁_c.differentiableAt (by simp)),
            ContinuousLinearMap.comp_apply, P0.fderiv]
          rfl
        rw [← hcomp, hpv0_0]; simp
      have h1 : (partialV ψ₁ 0) 1 = 1 := by
        have hcomp : partialV (fun r ↦ ψ₁ r 1) 0 = (partialV ψ₁ 0) 1 := by
          rw [partialV_def, partialV_def]
          change fderiv ℝ (P1 ∘ ψ₁) 0 (EuclideanSpace.single 1 1) = _
          rw [fderiv_comp 0 P1.differentiableAt (hψ₁_c.differentiableAt (by simp)),
            ContinuousLinearMap.comp_apply, P1.fderiv]
          rfl
        rw [← hcomp, hpv1_0]
      ext i; fin_cases i <;> simp [h0, h1]
    have hγ_v0 : partialV γ_fn 0 = partialV (fun q ↦ h₁ q 2) 0 := by
      have hh₁2_c : ContDiffAt ℝ ∞ (fun q ↦ h₁ q 2) 0 := Q2.contDiff.contDiffAt.comp 0 hh₁_c
      rw [partialV_def]
      change fderiv ℝ ((fun q ↦ h₁ q 2) ∘ ψ₁) 0 (EuclideanSpace.single 1 1) = _
      rw [fderiv_comp 0 (hψ₁0.symm ▸ hh₁2_c.differentiableAt (by simp))
          (hψ₁_c.differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, ← partialV_def, hψ₁_v0, hψ₁0, ← partialV_def]
    have hfun : (fun w ↦ h₂ w 2) = fun w ↦ α_fn w * β_fn w + γ_fn w := by
      funext w; simp [h₂, α_fn, β_fn, γ_fn]
    rw [hfun, partialV_add ((hα_c.differentiableAt (by simp)).fun_mul
        (hβ_c.differentiableAt (by simp))) (hγ_c.differentiableAt (by simp)),
      hprod_v0, zero_add, hγ_v0]
    exact hh₁2_v
  -- Step B: kill `y₂(w 0, 0)` and `z₂(w 0, 0)` via target shear `Ξ_s`.
  let j₃ : ℝ³ → ℝ² := fun X ↦ toLp 2 ![X 0, 0]
  have hj₃_c : ContDiff ℝ ∞ j₃ := by
    have heq : j₃ = fun X ↦ Q0 X • EuclideanSpace.single 0 (1 : ℝ) := by
      funext X; ext i; fin_cases i <;> simp [j₃, Q0]
    rw [heq]; exact Q0.contDiff.smul contDiff_const
  have hj₃0 : j₃ 0 = 0 := by ext i; fin_cases i <;> simp [j₃]
  let Ξ_s : ℝ³ → ℝ³ := fun X ↦ toLp 2 ![X 0, X 1 - y₂ (j₃ X), X 2 - z₂ (j₃ X)]
  have hΞs_c : ContDiffAt ℝ ∞ Ξ_s 0 :=
    contDiffAt_toLp3_3 Q0.contDiff.contDiffAt
      (Q1.contDiff.contDiffAt.sub ((hj₃0.symm ▸ hy₂_c).comp 0 hj₃_c.contDiffAt))
      (Q2.contDiff.contDiffAt.sub ((hj₃0.symm ▸ hz₂_c).comp 0 hj₃_c.contDiffAt))
  have hΞs0 : Ξ_s 0 = 0 := by ext i; fin_cases i <;> simp [Ξ_s, hj₃0, hy₂0, hz₂0]
  have hΞs_ker : LinearMap.ker (fderiv ℝ Ξ_s 0 : ℝ³ →ₗ[ℝ] ℝ³) = ⊥ := by
    let y_l : ℝ³ → ℝ := fun X ↦ y₂ (j₃ X)
    let z_l : ℝ³ → ℝ := fun X ↦ z₂ (j₃ X)
    have hyl_d : DifferentiableAt ℝ y_l 0 :=
      (((hj₃0.symm ▸ hy₂_c).comp 0 hj₃_c.contDiffAt).differentiableAt (by simp))
    have hzl_d : DifferentiableAt ℝ z_l 0 :=
      (((hj₃0.symm ▸ hz₂_c).comp 0 hj₃_c.contDiffAt).differentiableAt (by simp))
    have hyl_fact : y_l = (fun t : ℝ ↦ y₂ (toLp 2 ![t, 0])) ∘ Q0 := by
      funext X; simp [y_l, j₃, Q0]
    have hzl_fact : z_l = (fun t : ℝ ↦ z₂ (toLp 2 ![t, 0])) ∘ Q0 := by
      funext X; simp [z_l, j₃, Q0]
    let ι₀ : ℝ → ℝ² := fun t ↦ toLp 2 ![t, 0]
    have hι₀_c : ContDiff ℝ ∞ ι₀ := by
      have heq : ι₀ = fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ) := by
        funext t; ext i; fin_cases i <;> simp [ι₀]
      rw [heq]; exact contDiff_id.smul contDiff_const
    have hι₀0 : ι₀ 0 = 0 := by ext i; fin_cases i <;> simp [ι₀]
    have hyl_1d : DifferentiableAt ℝ (fun t : ℝ ↦ y₂ (ι₀ t)) 0 :=
      ((hι₀0.symm ▸ hy₂_c).comp 0 hι₀_c.contDiffAt).differentiableAt (by simp)
    have hzl_1d : DifferentiableAt ℝ (fun t : ℝ ↦ z₂ (ι₀ t)) 0 :=
      ((hι₀0.symm ▸ hz₂_c).comp 0 hι₀_c.contDiffAt).differentiableAt (by simp)
    have hcomp : Ξ_s = fun X ↦ Q0 X • EuclideanSpace.single 0 (1 : ℝ) +
        (Q1 X - y_l X) • EuclideanSpace.single 1 (1 : ℝ) +
        (Q2 X - z_l X) • EuclideanSpace.single 2 (1 : ℝ) := by
      funext X; ext i; fin_cases i <;> simp [Ξ_s, Q0, Q1, Q2, y_l, z_l]
    have hfd_all : HasFDerivAt Ξ_s
        ((Q0 : ℝ³ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
          (Q1 - fderiv ℝ y_l 0).smulRight (EuclideanSpace.single 1 1) +
          (Q2 - fderiv ℝ z_l 0).smulRight (EuclideanSpace.single 2 1)) 0 := by
      rw [hcomp]
      exact ((Q0.hasFDerivAt.smul_const _).add
        ((Q1.hasFDerivAt.sub hyl_d.hasFDerivAt).smul_const _)).add
        ((Q2.hasFDerivAt.sub hzl_d.hasFDerivAt).smul_const _)
    rw [Submodule.eq_bot_iff]; intro v hv
    have hv' : fderiv ℝ Ξ_s 0 v = 0 := hv
    rw [hfd_all.fderiv] at hv'
    have hv0 : v 0 = 0 := by simpa [Q0] using congrArg (fun z : ℝ³ ↦ z 0) hv'
    have hyl_v : fderiv ℝ y_l 0 v = 0 := by
      rw [hyl_fact, fderiv_comp 0 (by simpa [Q0] using hyl_1d) Q0.differentiableAt,
        ContinuousLinearMap.comp_apply, Q0.fderiv]
      have hQ0v : Q0 v = 0 := hv0
      rw [hQ0v, map_zero]
    have hzl_v : fderiv ℝ z_l 0 v = 0 := by
      rw [hzl_fact, fderiv_comp 0 (by simpa [Q0] using hzl_1d) Q0.differentiableAt,
        ContinuousLinearMap.comp_apply, Q0.fderiv]
      have hQ0v : Q0 v = 0 := hv0
      rw [hQ0v, map_zero]
    have hv1 : v 1 = 0 := by simpa [Q1, hyl_v] using congrArg (fun z : ℝ³ ↦ z 1) hv'
    have hv2 : v 2 = 0 := by simpa [Q2, hzl_v] using congrArg (fun z : ℝ³ ↦ z 2) hv'
    ext i; fin_cases i <;> assumption
  obtain ⟨Θ_s, hΘs_coe, h0_Θs, hΘs_c, hΘss_c⟩ :=
    exists_openPartialHomeomorph3_of_ker_eq_bot hΞs_c hΞs_ker
  rw [hΞs0] at hΘss_c
  let j₂ : ℝ² → ℝ² := fun w ↦ toLp 2 ![w 0, 0]
  have hj₂_c : ContDiff ℝ ∞ j₂ := by
    have heq : j₂ = fun w ↦ P0 w • EuclideanSpace.single 0 (1 : ℝ) := by
      funext w; ext i; fin_cases i <;> simp [j₂, P0]
    rw [heq]; exact P0.contDiff.smul contDiff_const
  have hj₂0 : j₂ 0 = 0 := by ext i; fin_cases i <;> simp [j₂]
  let y₃ : ℝ² → ℝ := fun w ↦ y₂ w - y₂ (j₂ w)
  let z₃ : ℝ² → ℝ := fun w ↦ z₂ w - z₂ (j₂ w)
  have hy₃_c : ContDiffAt ℝ ∞ y₃ 0 := hy₂_c.sub ((hj₂0.symm ▸ hy₂_c).comp 0 hj₂_c.contDiffAt)
  have hz₃_c : ContDiffAt ℝ ∞ z₃ 0 := hz₂_c.sub ((hj₂0.symm ▸ hz₂_c).comp 0 hj₂_c.contDiffAt)
  have hy₃_line : ∀ᶠ w in 𝓝 (0 : ℝ²), w 1 = 0 → y₃ w = 0 := by
    refine Eventually.of_forall fun w hw ↦ ?_
    have hwj : j₂ w = w := by ext i; fin_cases i <;> simp [j₂, hw]
    simp [y₃, hwj]
  have hz₃_line : ∀ᶠ w in 𝓝 (0 : ℝ²), w 1 = 0 → z₃ w = 0 := by
    refine Eventually.of_forall fun w hw ↦ ?_
    have hwj : j₂ w = w := by ext i; fin_cases i <;> simp [j₂, hw]
    simp [z₃, hwj]
  have hy₃_v : ∀ᶠ w in 𝓝 (0 : ℝ²), partialV y₃ w = w 1 * h₂ w 1 := by
    have hy₂_d := eventually_differentiableAt_of_contDiffAt hy₂_c
    have hy₂j_d := eventually_differentiableAt_of_contDiffAt
      ((hj₂0.symm ▸ hy₂_c).comp 0 hj₂_c.contDiffAt)
    filter_upwards [hψ₁_derivs, hy₂_d, hy₂j_d] with w hder hyd hyjd
    have hyjd' : DifferentiableAt ℝ (fun r ↦ y₂ (j₂ r)) w := hyjd
    have hpv_j : partialV (fun r ↦ y₂ (j₂ r)) w = 0 := by
      rw [partialV_eq_deriv hyjd']
      have hconst : (fun t : ℝ ↦ y₂ (j₂ (toLp 2 ![w 0, t]))) = fun _ ↦ y₂ (j₂ w) := by
        funext t; simp [j₂]
      rw [hconst]; simp
    rw [show y₃ = fun r ↦ y₂ r - y₂ (j₂ r) from rfl, partialV_sub hyd hyjd', hpv_j, sub_zero]
    exact hder.2.2.1
  have hz₃_v : ∀ᶠ w in 𝓝 (0 : ℝ²), partialV z₃ w = w 1 * h₂ w 2 := by
    have hz₂_d := eventually_differentiableAt_of_contDiffAt hz₂_c
    have hz₂j_d := eventually_differentiableAt_of_contDiffAt
      ((hj₂0.symm ▸ hz₂_c).comp 0 hj₂_c.contDiffAt)
    filter_upwards [hψ₁_derivs, hz₂_d, hz₂j_d] with w hder hzd hzjd
    have hzjd' : DifferentiableAt ℝ (fun r ↦ z₂ (j₂ r)) w := hzjd
    have hpv_j : partialV (fun r ↦ z₂ (j₂ r)) w = 0 := by
      rw [partialV_eq_deriv hzjd']
      have hconst : (fun t : ℝ ↦ z₂ (j₂ (toLp 2 ![w 0, t]))) = fun _ ↦ z₂ (j₂ w) := by
        funext t; simp [j₂]
      rw [hconst]; simp
    rw [show z₃ = fun r ↦ z₂ r - z₂ (j₂ r) from rfl, partialV_sub hzd hzjd', hpv_j, sub_zero]
    exact hder.2.2.2
  let f₃ : ℝ² → ℝ³ := fun w ↦ toLp 2 ![w 0, y₃ w, z₃ w]
  have hf₃0 : f₃ 0 = 0 := by ext i; fin_cases i <;> simp [f₃, y₃, z₃, hj₂0]
  have haeq₃ : IsSurfaceAEquivAt f₂ f₃ 0 0 := by
    refine ⟨OpenPartialHomeomorph.refl ℝ², Θ_s, mem_univ 0, rfl, contDiffAt_id, contDiffAt_id,
      by rw [hf₂0]; exact h0_Θs, by rw [hf₂0, hΘs_coe, hΞs0, hf₃0],
      by rw [hf₂0]; exact hΘs_c, by rw [hf₃0]; exact hΘss_c, ?_⟩
    filter_upwards [hf₂_c.continuousAt.tendsto.eventually
      (hf₂0.symm ▸ Θ_s.open_source.mem_nhds h0_Θs)] with w hw
    refine ⟨hw, ?_⟩
    rw [hΘs_coe]
    ext i; fin_cases i <;> simp [Ξ_s, f₂, f₃, y₃, z₃, j₃, j₂]
  exact ((haeq₁.trans haeq₂).trans haeq₃).trans
    (isCuspidalEdgeAt_of_straightened hy₃_c hz₃_c hh₂_c hy₃_line hz₃_line hy₃_v hz₃_v
      hh₂1_0 hh₂2_0 hh₂2_v0)

/-! ### 2. Public standard Lean axioms cuspidal-edge recognition & standard witnesses -/

/-- **Cuspidal-Edge Sufficiency (under standard Lean axioms)**: every smooth wave front `(f, ν)` on
  `dom` at a
first-kind non-degenerate singular point `p ∈ dom` is locally $C^\infty$ $\mathcal{A}$-equivalent
to `cuspidalEdgeModel` `(u, v) ↦ (u, v^2, v^3)`. -/
theorem IsFrontOn.isCuspidalEdgeAt_of_isFirstKindNonDegenerateAt {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (h1 : IsFirstKindNonDegenerateAt f ν p) :
    IsCuspidalEdgeAt f p := by
  obtain ⟨ψ, U, h, hU, h0U, hsrc, _, hψ0, hψ_on, hψs_c, _, ha⟩ :=
    hf.exists_orientedFirstKindAdaptedChart hp h1
  have hψ_c0 : ContDiffAt ℝ ∞ ψ 0 := hψ_on.contDiffAt (hU.mem_nhds h0U)
  have hp_tgt : p ∈ ψ.symm.source := hψ0 ▸ ψ.map_source (hsrc h0U)
  have hψs_p : ψ.symm p = 0 := hψ0 ▸ ψ.left_inv (hsrc h0U)
  have haeq : IsSurfaceAEquivAt f (f ∘ ψ) p 0 := by
    refine ⟨ψ.symm, OpenPartialHomeomorph.refl ℝ³, hp_tgt, hψs_p, hψs_c,
      by simpa [hψs_p] using hψ_c0, mem_univ (f p), by simp [hψ0], contDiffAt_id, contDiffAt_id, ?_⟩
    filter_upwards [ψ.open_target.mem_nhds hp_tgt] with q hq
    exact ⟨mem_univ _, by simp [ψ.right_inv hq]⟩
  exact haeq.trans (isCuspidalEdgeAt_of_firstKindAdapted_zero ha)

/-- **Two-Sided Cuspidal-Edge Recognition (under standard Lean axioms)**: for any smooth wave front
  `(f, ν)` on `dom`
and `p ∈ dom`, `IsCuspidalEdgeAt f p` holds if and only if `p` is a first-kind non-degenerate
singular point (`IsFirstKindNonDegenerateAt f ν p`). -/
theorem IsFrontOn.isCuspidalEdgeAt_iff {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) :
    IsCuspidalEdgeAt f p ↔ IsFirstKindNonDegenerateAt f ν p :=
  ⟨hf.isFrontalOn.isFirstKindNonDegenerateAt_of_isCuspidalEdgeAt hp,
    hf.isCuspidalEdgeAt_of_isFirstKindNonDegenerateAt hp⟩

/-- Alternative swallowtail front normal form `(u, v) ↦ (3 u^4 + u^2 v, 4 u^3 + 2 u v, v)` used in
parts of the singularity literature is locally $C^\infty$ $\mathcal{A}$-equivalent at `0` to
`swallowtailFrontModel` `(u, v) ↦ (u, 3 v^4 + u v^2, 4 v^3 + 2 u v)`. -/
theorem isSwallowtailFrontAt_permModel :
    IsSwallowtailFrontAt
      (fun q : ℝ² ↦ (toLp 2 ![3 * q 0 ^ 4 + q 0 ^ 2 * q 1,
        4 * q 0 ^ 3 + 2 * q 0 * q 1, q 1] : ℝ³)) 0 := by
  let f_perm : ℝ² → ℝ³ := fun q ↦ toLp 2 ![3 * q 0 ^ 4 + q 0 ^ 2 * q 1,
    4 * q 0 ^ 3 + 2 * q 0 * q 1, q 1]
  let p2 : Fin 2 → ℝ² →L[ℝ] ℝ := fun i ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i
  let p3 : Fin 3 → ℝ³ →L[ℝ] ℝ := fun i ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
  have hsw_cont : Continuous (fun q : ℝ² ↦ (toLp 2 ![q 1, q 0] : ℝ²)) := by
    have h : (fun q : ℝ² ↦ (toLp 2 ![q 1, q 0] : ℝ²)) =
        fun q ↦ p2 1 q • EuclideanSpace.single 0 (1 : ℝ) +
          p2 0 q • EuclideanSpace.single 1 (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp [p2]
    rw [h]; exact ((p2 1).continuous.smul continuous_const).add
      ((p2 0).continuous.smul continuous_const)
  let θ_hom : Homeomorph ℝ² ℝ² :=
    { toFun := fun q ↦ toLp 2 ![q 1, q 0]
      invFun := fun q ↦ toLp 2 ![q 1, q 0]
      left_inv := fun q ↦ by ext i; fin_cases i <;> simp
      right_inv := fun q ↦ by ext i; fin_cases i <;> simp
      continuous_toFun := hsw_cont
      continuous_invFun := hsw_cont }
  let Θ_hom : Homeomorph ℝ³ ℝ³ :=
    { toFun := fun X ↦ toLp 2 ![X 2, X 0, X 1]
      invFun := fun Y ↦ toLp 2 ![Y 1, Y 2, Y 0]
      left_inv := fun X ↦ by ext i; fin_cases i <;> simp
      right_inv := fun Y ↦ by ext i; fin_cases i <;> simp
      continuous_toFun := by
        have h : (fun X : ℝ³ ↦ (toLp 2 ![X 2, X 0, X 1] : ℝ³)) =
            fun X ↦ p3 2 X • EuclideanSpace.single 0 (1 : ℝ) +
              p3 0 X • EuclideanSpace.single 1 (1 : ℝ) +
              p3 1 X • EuclideanSpace.single 2 (1 : ℝ) := by
          funext X; ext i; fin_cases i <;> simp [p3]
        rw [h]; exact (((p3 2).continuous.smul continuous_const).add
          ((p3 0).continuous.smul continuous_const)).add ((p3 1).continuous.smul continuous_const)
      continuous_invFun := by
        have h : (fun Y : ℝ³ ↦ (toLp 2 ![Y 1, Y 2, Y 0] : ℝ³)) =
            fun Y ↦ p3 1 Y • EuclideanSpace.single 0 (1 : ℝ) +
              p3 2 Y • EuclideanSpace.single 1 (1 : ℝ) +
              p3 0 Y • EuclideanSpace.single 2 (1 : ℝ) := by
          funext Y; ext i; fin_cases i <;> simp [p3]
        rw [h]; exact (((p3 1).continuous.smul continuous_const).add
          ((p3 2).continuous.smul continuous_const)).add ((p3 0).continuous.smul continuous_const) }
  have hθ_c : ContDiffAt ℝ ∞ (θ_hom : ℝ² → ℝ²) 0 :=
    contDiffAt_toLp2 (p2 1).contDiff.contDiffAt (p2 0).contDiff.contDiffAt
  have hΘ_c : ContDiffAt ℝ ∞ (Θ_hom : ℝ³ → ℝ³) 0 :=
    contDiffAt_toLp3_3 (p3 2).contDiff.contDiffAt (p3 0).contDiff.contDiffAt
      (p3 1).contDiff.contDiffAt
  have hΘs_c : ContDiffAt ℝ ∞ (Θ_hom.symm : ℝ³ → ℝ³) 0 :=
    contDiffAt_toLp3_3 (p3 1).contDiff.contDiffAt (p3 2).contDiff.contDiffAt
      (p3 0).contDiff.contDiffAt
  have hf0 : f_perm 0 = 0 := by ext i; fin_cases i <;> simp [f_perm]
  have hsw0 : swallowtailFrontModel 0 = 0 := by ext i; fin_cases i <;> simp
  change IsSwallowtailFrontAt f_perm 0
  refine ⟨θ_hom.toOpenPartialHomeomorph, Θ_hom.toOpenPartialHomeomorph,
    mem_univ 0, by ext i; fin_cases i <;> simp [θ_hom], hθ_c, hθ_c,
    mem_univ _, by rw [hf0, hsw0]; ext i; fin_cases i <;> simp [Θ_hom],
    by rw [hf0]; exact hΘ_c, by rw [hsw0]; exact hΘs_c, ?_⟩
  refine Eventually.of_forall fun q ↦ ⟨mem_univ _, ?_⟩
  ext i; fin_cases i
  · simp [f_perm, θ_hom, Θ_hom, swallowtailFrontModel_apply]
  · simp [f_perm, θ_hom, Θ_hom, swallowtailFrontModel_apply]; ring
  · simp [f_perm, θ_hom, Θ_hom, swallowtailFrontModel_apply]; ring

/-- Non-trivial positive witness: the rescaled cuspidal-edge wave front
`f(u, v) = (u, (1/2) v^2, (1/3) v^3)` is a genuine cuspidal edge at `0` by the standard Lean axioms
`IsFrontOn.isCuspidalEdgeAt_of_isFirstKindNonDegenerateAt` theorem. -/
theorem isCuspidalEdgeAt_standardCuspidalEdge :
    IsCuspidalEdgeAt (fun q : ℝ² ↦ (toLp 2 ![q 0, (1 / 2 : ℝ) * q 1 ^ 2,
      (1 / 3 : ℝ) * q 1 ^ 3] : ℝ³)) 0 := by
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let y : ℝ² → ℝ := fun q ↦ (1 / 2 : ℝ) * q 1 ^ 2
  let z : ℝ² → ℝ := fun q ↦ (1 / 3 : ℝ) * q 1 ^ 3
  let h : ℝ² → ℝ³ := fun q ↦ toLp 2 ![0, 1, q 1]
  have hy_c : ContDiff ℝ ∞ y := contDiff_const.mul (P1.contDiff.pow 2)
  have hz_c : ContDiff ℝ ∞ z := contDiff_const.mul (P1.contDiff.pow 3)
  have hh_c : ContDiffAt ℝ ∞ h 0 :=
    contDiffAt_toLp3 contDiffAt_const contDiffAt_const P1.contDiff.contDiffAt
  have hh_v : partialV (fun q ↦ h q 2) 0 ≠ 0 := by
    have hP1v : partialV P1 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
    have hfun : (fun q ↦ h q 2) = P1 := by funext q; simp [h, P1]
    rw [hfun, hP1v]; exact one_ne_zero
  exact isCuspidalEdgeAt_of_straightened (y₃ := y) (z₃ := z)
    hy_c.contDiffAt hz_c.contDiffAt hh_c
    (Eventually.of_forall fun q hq ↦ by simp [y, hq])
    (Eventually.of_forall fun q hq ↦ by simp [z, hq])
    (Eventually.of_forall fun q ↦ by
      rw [partialV_eq_deriv (hy_c.differentiable (by simp) q)]
      have h1 : (fun t : ℝ ↦ y (toLp 2 ![q 0, t])) =
          fun t ↦ (1 / 2 : ℝ) * t ^ 2 := by funext t; simp [y]
      rw [h1, ((hasDerivAt_pow 2 (q 1)).const_mul (1 / 2 : ℝ)).deriv]; simp [h])
    (Eventually.of_forall fun q ↦ by
      rw [partialV_eq_deriv (hz_c.differentiable (by simp) q)]
      have h1 : (fun t : ℝ ↦ z (toLp 2 ![q 0, t])) =
          fun t ↦ (1 / 3 : ℝ) * t ^ 3 := by funext t; simp [z]
      rw [h1, ((hasDerivAt_pow 3 (q 1)).const_mul (1 / 3 : ℝ)).deriv]; simp [h, sq])
    (by simp [h]) (by simp [h]) hh_v

end

end WaveFront
