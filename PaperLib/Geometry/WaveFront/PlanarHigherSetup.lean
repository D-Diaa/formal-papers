module

public import PaperLib.Geometry.WaveFront.PlanarRecognition

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Corank-One Graph Reduction and Higher Planar Jet Normalizations

Smooth corank-`1` graph reduction and coordinate normalizations of higher-order jets for planar
map germs satisfying the intrinsic Whitney–Rieger–Saji differential criteria, proved under
standard Lean axioms:

1. **Corank-`1` graph reduction** (`WaveFront.exists_corankOne_graph_reduction`): every
   $C^\infty$ planar map germ `g : ℝ² → ℝ²` of corank `1` at `p` is locally $C^\infty$
   $\mathcal{A}$-equivalent at `(p, 0)` to a graph germ `(u, v) ↦ (u, h(u, v))` with `h 0 = 0` and
   `partialV h 0 = 0`.
2. **Cusp jet normalization** (`WaveFront.isPlanarCusp_normalized`): every smooth germ satisfying
   `SatisfiesPlanarCuspCriterionAt g p` reduces to `(u, v) ↦ (u, h(u, v))` with `h(u, 0) = 0`,
   `h_v(0) = h_{vv}(0) = 0`, `h_{vvv}(0) ≠ 0`, and `h_{uv}(0) ≠ 0`.
3. **Swallowtail jet normalization** (`WaveFront.isPlanarSwallowtail_normalized`): every smooth
   germ satisfying `SatisfiesPlanarSwallowtailCriterionAt g p` reduces to `(u, v) ↦ (u, h(u, v))`
   with `h(u, 0) = 0`, `h_v(u, 0) = u` near `0`, `h_{vv}(0) = h_{vvv}(0) = 0`, and
   `h_{vvvv}(0) = 24`.
4. **Lips and beaks jet normalizations** (`WaveFront.isPlanarLips_normalized`,
   `WaveFront.isPlanarBeaks_normalized`): every smooth germ satisfying
   `SatisfiesPlanarLipsCriterionAt g p` (resp. `SatisfiesPlanarBeaksCriterionAt g p`) reduces to
   `(u, v) ↦ (u, h(u, v))` with `h(u, 0) = 0`, `h_v(0) = h_{uv}(0) = h_{vv}(0) = h_{uvv}(0) = 0`,
   `h_{vvv}(0) = 6`, and `h_{uuv}(0) = 2` (resp. `h_{uuv}(0) = -2`).
5. **Non-vacuity witnesses** (`WaveFront.planarCuspModel_higherSetup_witness`,
   `WaveFront.planarSwallowtailModel_higherSetup_witness`,
   `WaveFront.planarLipsModel_higherSetup_witness`,
   `WaveFront.planarBeaksModel_higherSetup_witness`,
   `WaveFront.swappedCusp_higherSetup_witness`).

## Main declarations

* `WaveFront.exists_corankOne_graph_reduction`
* `WaveFront.isPlanarCusp_normalized`
* `WaveFront.isPlanarSwallowtail_normalized`
* `WaveFront.isPlanarLips_normalized`
* `WaveFront.isPlanarBeaks_normalized`
* `WaveFront.planarCuspModel_higherSetup_witness`,
  `WaveFront.planarSwallowtailModel_higherSetup_witness`,
  `WaveFront.planarLipsModel_higherSetup_witness`,
  `WaveFront.planarBeaksModel_higherSetup_witness`,
  `WaveFront.swappedCusp_higherSetup_witness`
-/

public section

open Filter Matrix Set Topology WithLp
open scoped ContDiff

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Private calculus and coordinate-change helpers -/

private lemma eventually_differentiableAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hy ↦
    hy.differentiableAt (by simp)

private lemma contDiffAt_vec2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) :
    ContDiffAt ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z := by
  have heq : (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) =
      fun q ↦ a q • EuclideanSpace.single 0 (1 : ℝ) +
        b q • EuclideanSpace.single 1 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp
  rw [heq]
  exact (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)

private lemma partialU_vec2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    partialU (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z =
      toLp 2 ![partialU a z, partialU b z] := by
  have heq : (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) =
      fun q ↦ a q • EuclideanSpace.single 0 (1 : ℝ) +
        b q • EuclideanSpace.single 1 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp
  rw [heq, partialU_add (ha.fun_smul (differentiableAt_const _))
      (hb.fun_smul (differentiableAt_const _)),
    partialU_smul ha (differentiableAt_const _),
    partialU_smul hb (differentiableAt_const _),
    partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero]
  ext i; fin_cases i <;> simp

private lemma partialV_vec2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    partialV (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z =
      toLp 2 ![partialV a z, partialV b z] := by
  have heq : (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) =
      fun q ↦ a q • EuclideanSpace.single 0 (1 : ℝ) +
        b q • EuclideanSpace.single 1 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp
  rw [heq, partialV_add (ha.fun_smul (differentiableAt_const _))
      (hb.fun_smul (differentiableAt_const _)),
    partialV_smul ha (differentiableAt_const _),
    partialV_smul hb (differentiableAt_const _),
    partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero]
  ext i; fin_cases i <;> simp

private lemma planarJacDet_vec2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    planarJacDet (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z =
      partialU a z * partialV b z - partialU b z * partialV a z := by
  rw [planarJacDet_def, partialU_vec2 ha hb, partialV_vec2 ha hb]; simp

private lemma partialU_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ² → E} {p : ℝ²} (h : f =ᶠ[𝓝 p] g) :
    partialU f =ᶠ[𝓝 p] partialU g :=
  h.eventually_nhds.mono fun _ (hq : f =ᶠ[𝓝 _] g) ↦ by simp only [partialU_def, hq.fderiv_eq]

private lemma partialV_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ² → E} {p : ℝ²} (h : f =ᶠ[𝓝 p] g) :
    partialV f =ᶠ[𝓝 p] partialV g :=
  h.eventually_nhds.mono fun _ (hq : f =ᶠ[𝓝 _] g) ↦ by simp only [partialV_def, hq.fderiv_eq]

private lemma partialV_const_mul_eventuallyEq {f : ℝ² → ℝ} {p : ℝ²} (a : ℝ)
    (hf : ContDiffAt ℝ ∞ f p) :
    partialV (fun q ↦ a * f q) =ᶠ[𝓝 p] fun q ↦ a * partialV f q := by
  filter_upwards [eventually_differentiableAt hf] with q hq
  rw [partialV_mul (differentiableAt_const a) hq, partialV_const, zero_mul, zero_add]

private lemma planarHessian_eventuallyEq {f g : ℝ² → ℝ} {p : ℝ²} (h : f =ᶠ[𝓝 p] g) :
    planarHessian f p = planarHessian g p := by
  ext i j
  simp only [planarHessian_apply]
  have hf : (fun q ↦ fderiv ℝ f q (EuclideanSpace.single j 1)) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ g q (EuclideanSpace.single j 1) :=
    h.eventually_nhds.mono fun _ (hq : f =ᶠ[𝓝 _] g) ↦ by dsimp only; rw [hq.fderiv_eq]
  rw [hf.fderiv_eq]

private lemma dirDeriv_e1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ² → E) :
    dirDeriv (fun _ : ℝ² ↦ EuclideanSpace.single 1 1) f = partialV f := by
  funext q; rw [dirDeriv_def, partialV_def]

private lemma partialV_of_indep_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ² → E} {q : ℝ²} (hF : DifferentiableAt ℝ F q)
    (hind : ∀ t : ℝ, F (toLp 2 ![q 0, t]) = F q) :
    partialV F q = 0 := by
  rw [partialV_eq_deriv hF,
    show (fun t : ℝ ↦ F (toLp 2 ![q 0, t])) = fun _ ↦ F q from funext hind]
  simp

private def swapEquiv : ℝ² ≃L[ℝ] ℝ² :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ toLp 2 ![q 1, q 0]
      invFun := fun q ↦ toLp 2 ![q 1, q 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }

private def shearEquiv (c : ℝ) : ℝ² ≃L[ℝ] ℝ² :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ toLp 2 ![q 0, q 1 + c * q 0]
      invFun := fun q ↦ toLp 2 ![q 0, q 1 - c * q 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp; ring
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }

private def scaleEquiv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : ℝ² ≃L[ℝ] ℝ² :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ toLp 2 ![a * q 0, b * q 1]
      invFun := fun q ↦ toLp 2 ![a⁻¹ * q 0, b⁻¹ * q 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp [ha, hb]
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp [ha, hb] }

private lemma graph_corankOne_identifier_null {h : ℝ² → ℝ}
    (hhc : ContDiffAt ℝ ∞ h 0) (hhv0 : partialV h 0 = 0) :
    let g₀ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, h q]
    ContDiffAt ℝ ∞ g₀ 0 ∧ IsPlanarCorankOneAt g₀ 0 ∧
      IsPlanarIdentifierAt g₀ (partialV h) 0 ∧
      IsPlanarNullFieldAt g₀ (partialV h) (fun _ ↦ EuclideanSpace.single 1 1) 0 := by
  intro g₀
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hg₀_c : ContDiffAt ℝ ∞ g₀ 0 := contDiffAt_vec2 P0.contDiff.contDiffAt hhc
  have hh_ev : ∀ᶠ q in 𝓝 (0 : ℝ²), DifferentiableAt ℝ h q := eventually_differentiableAt hhc
  have hjac_ev : planarJacDet g₀ =ᶠ[𝓝 (0 : ℝ²)] partialV h :=
    hh_ev.mono fun _ hhq ↦ planarJacDet_graph hhq
  have hcor : IsPlanarCorankOneAt g₀ 0 := by
    refine ⟨by rw [hjac_ev.self_of_nhds, hhv0], fun hz ↦ ?_⟩
    have hU : partialU g₀ 0 0 = 1 := by
      rw [show g₀ = fun q ↦ toLp 2 ![P0 q, h q] from rfl,
        partialU_vec2 P0.differentiableAt (hhc.differentiableAt (by simp))]
      have hP0u : partialU P0 0 = 1 := by rw [partialU_def, P0.fderiv]; simp [P0]
      simp [hP0u]
    have hU0 : partialU g₀ 0 0 = 0 := by simp [partialU_def, hz]
    linarith
  have hId : IsPlanarIdentifierAt g₀ (partialV h) 0 :=
    ⟨hhc.partialV (m := ∞) (by simp), fun _ ↦ 1, contDiffAt_const, one_ne_zero,
      hjac_ev.mono fun q hq ↦ by rw [hq, one_mul]⟩
  have hNull : IsPlanarNullFieldAt g₀ (partialV h) (fun _ ↦ EuclideanSpace.single 1 1) 0 := by
    refine ⟨contDiffAt_const, fun hz ↦ by
        have := congrArg (fun v : ℝ² ↦ v 1) hz; simp at this, ?_⟩
    filter_upwards [hh_ev] with q hhq hhvq
    rw [← partialV_def, show g₀ = fun r ↦ toLp 2 ![P0 r, h r] from rfl,
      partialV_vec2 P0.differentiableAt hhq]
    have hP0v : partialV P0 q = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
    ext i; fin_cases i <;> simp [hP0v, hhvq]
  exact ⟨hg₀_c, hcor, hId, hNull⟩

private lemma graph_sub_axis {h₀ : ℝ² → ℝ}
    (hh₀_c : ContDiffAt ℝ ∞ h₀ 0) (hh₀_0 : h₀ 0 = 0) :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧ (∀ u : ℝ, h (toLp 2 ![u, 0]) = 0) ∧
      partialV h =ᶠ[𝓝 (0 : ℝ²)] partialV h₀ ∧
      IsPlanarAEquivAt (fun q : ℝ² ↦ toLp 2 ![q 0, h₀ q])
        (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) 0 0 := by
  let h : ℝ² → ℝ := fun q ↦ h₀ q - h₀ (toLp 2 ![q 0, 0])
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let ι₀ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, 0]
  have hι₀_c : ContDiffAt ℝ ∞ ι₀ 0 := contDiffAt_vec2 P0.contDiff.contDiffAt contDiffAt_const
  have hι₀0 : ι₀ 0 = 0 := by ext i; fin_cases i <;> simp [ι₀]
  have h00 : (toLp 2 ![(0 : ℝ), 0] : ℝ²) = 0 := by ext i; fin_cases i <;> simp
  let b : ℝ² → ℝ := fun q ↦ h₀ (ι₀ q)
  have hb_c : ContDiffAt ℝ ∞ b 0 := (hι₀0.symm ▸ hh₀_c).comp 0 hι₀_c
  have hb0 : b 0 = 0 := by simp [b, hι₀0, hh₀_0]
  have hh_c : ContDiffAt ℝ ∞ h 0 := hh₀_c.sub hb_c
  have hh_axis : ∀ u : ℝ, h (toLp 2 ![u, 0]) = 0 := fun u ↦ by
    simp [h]
  have hpv_ev : partialV h =ᶠ[𝓝 (0 : ℝ²)] partialV h₀ := by
    filter_upwards [eventually_differentiableAt hh₀_c, eventually_differentiableAt hb_c]
      with q hhq hbq
    have hbv : partialV b q = 0 :=
      partialV_of_indep_snd hbq fun t ↦ by simp [b, ι₀]
    change partialV (fun r ↦ h₀ r - b r) q = partialV h₀ q
    rw [partialV_sub hhq hbq, hbv, sub_zero]
  let Θ_map : ℝ² → ℝ² := fun X ↦ toLp 2 ![X 0, X 1 - b X]
  have hΘ_c : ContDiffAt ℝ ∞ Θ_map 0 :=
    contDiffAt_vec2 P0.contDiff.contDiffAt (P1.contDiff.contDiffAt.sub hb_c)
  have hΘ0 : Θ_map 0 = 0 := by ext i; fin_cases i <;> simp [Θ_map, hb0]
  have hΘ_det : planarJacDet Θ_map 0 ≠ 0 := by
    have hd_sub : DifferentiableAt ℝ (fun X : ℝ² ↦ P1 X - b X) 0 :=
      P1.differentiableAt.fun_sub (hb_c.differentiableAt (by simp))
    rw [show Θ_map = fun X ↦ toLp 2 ![P0 X, P1 X - b X] from rfl,
      planarJacDet_vec2 P0.differentiableAt hd_sub]
    have hP0u : partialU P0 0 = 1 := by rw [partialU_def, P0.fderiv]; simp [P0]
    have hP0v : partialV P0 0 = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
    have hP1v : partialV P1 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
    have hbv0 : partialV b 0 = 0 :=
      partialV_of_indep_snd (hb_c.differentiableAt (by simp)) fun t ↦ by simp [b, ι₀]
    rw [partialV_sub P1.differentiableAt (hb_c.differentiableAt (by simp)),
      hP0u, hP0v, hP1v, hbv0]
    norm_num
  obtain ⟨Θ, hΘ_coe, h0_Θ, hΘ_cd, hΘs_cd⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΘ_c hΘ_det
  rw [hΘ0] at hΘs_cd
  let g₀ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, h₀ q]
  let g₁ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, h q]
  have hg₀0 : g₀ 0 = 0 := by ext i; fin_cases i <;> simp [g₀, hh₀_0]
  have hg₁0 : g₁ 0 = 0 := by ext i; fin_cases i <;> simp [g₁, h, h00, hh₀_0]
  have hg₀_c : ContDiffAt ℝ ∞ g₀ 0 := contDiffAt_vec2 P0.contDiff.contDiffAt hh₀_c
  have haeq : IsPlanarAEquivAt g₀ g₁ 0 0 := by
    refine ⟨OpenPartialHomeomorph.refl ℝ², Θ, mem_univ _, rfl, contDiffAt_id, contDiffAt_id,
      by rw [hg₀0]; exact h0_Θ, by rw [hg₀0, hΘ_coe, hΘ0, hg₁0],
      by rw [hg₀0]; exact hΘ_cd, by rw [hg₁0]; exact hΘs_cd, ?_⟩
    have hmem := hg₀_c.continuousAt.tendsto.eventually
      (hg₀0.symm ▸ Θ.open_source.mem_nhds h0_Θ)
    filter_upwards [hmem] with q hq
    refine ⟨hq, ?_⟩
    rw [hΘ_coe]
    have hb_g₀ : b (g₀ q) = b q := by simp [b, ι₀, g₀]
    ext i; fin_cases i <;> simp [Θ_map, g₀, g₁, h, hb_g₀, b, ι₀]
  exact ⟨h, hh_c, hh_axis, hpv_ev, haeq⟩

private lemma graph_scale_target {h₀ : ℝ² → ℝ} {a : ℝ} (ha : a ≠ 0) (hh₀_0 : h₀ 0 = 0) :
    let h : ℝ² → ℝ := fun q ↦ a * h₀ q
    IsPlanarAEquivAt (fun q : ℝ² ↦ toLp 2 ![q 0, h₀ q])
      (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) 0 0 := by
  intro h
  let Ξ := scaleEquiv 1 a one_ne_zero ha
  let g₀ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, h₀ q]
  let g₁ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, h q]
  have hg₀0 : g₀ 0 = 0 := by ext i; fin_cases i <;> simp [g₀, hh₀_0]
  have hg₁0 : g₁ 0 = 0 := by ext i; fin_cases i <;> simp [g₁, h, hh₀_0]
  refine ⟨OpenPartialHomeomorph.refl ℝ², Ξ.toHomeomorph.toOpenPartialHomeomorph,
    mem_univ _, rfl, contDiffAt_id, contDiffAt_id, mem_univ _, ?_,
    Ξ.contDiff.contDiffAt, Ξ.symm.contDiff.contDiffAt, ?_⟩
  · change Ξ (g₀ 0) = g₁ 0; rw [hg₀0, hg₁0, map_zero]
  · refine Eventually.of_forall fun q ↦ ⟨mem_univ _, ?_⟩
    change Ξ (g₀ q) = g₁ q
    ext i; fin_cases i <;> simp [Ξ, scaleEquiv, g₀, g₁, h]

private lemma fderiv_partialV_ne_zero_of_identifier {g : ℝ² → ℝ²} {Λ Λ' : ℝ² → ℝ} {p : ℝ²}
    (hcor : IsPlanarCorankOneAt g p)
    (hΛ : IsPlanarIdentifierAt g Λ p) (hΛ' : IsPlanarIdentifierAt g Λ' p)
    (hdΛ' : fderiv ℝ Λ' p ≠ 0) :
    fderiv ℝ Λ p ≠ 0 := by
  intro h0
  apply hdΛ'
  rw [hΛ'.fderiv_eq_zero_iff (hΛ'.eq_zero_iff.mpr hcor.1),
    ← hΛ.fderiv_eq_zero_iff (hΛ.eq_zero_iff.mpr hcor.1)]
  exact h0

/-! ### 2. Smooth corank-1 graph reduction -/

/-- **Smooth corank-`1` graph reduction (standard Lean axioms)**: every $C^\infty$ planar map germ
`g : ℝ² → ℝ²` of corank `1` at `p` is locally $C^\infty$ $\mathcal{A}$-equivalent at `(p, 0)` to
a smooth graph germ `(u, v) ↦ (u, h(u, v))` satisfying `h 0 = 0` and `partialV h 0 = 0`. -/
theorem exists_corankOne_graph_reduction {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hcor : IsPlanarCorankOneAt g p) :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧ h 0 = 0 ∧ partialV h 0 = 0 ∧
      IsPlanarAEquivAt g (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) p 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hne_uv : partialU g p ≠ 0 ∨ partialV g p ≠ 0 :=
    (fderiv_ne_zero_iff_partialU_or_partialV g p).mp hcor.2
  let e_src : Homeomorph ℝ² ℝ² :=
    if partialU g p = 0 then swapEquiv.toHomeomorph.trans (Homeomorph.addLeft p)
    else Homeomorph.addLeft p
  have he_src0 : e_src 0 = p := by
    dsimp [e_src]; split_ifs <;> simp [swapEquiv]
  have he_src_c : ContDiff ℝ ∞ e_src := by
    dsimp [e_src]; split_ifs
    · change ContDiff ℝ ∞ (fun q ↦ p + swapEquiv q)
      exact contDiff_const.add swapEquiv.contDiff
    · change ContDiff ℝ ∞ (fun q ↦ p + q)
      exact contDiff_const.add contDiff_id
  have he_srcs_c : ContDiff ℝ ∞ e_src.symm := by
    dsimp [e_src]; split_ifs
    · change ContDiff ℝ ∞ (fun q ↦ swapEquiv (-p + q))
      exact swapEquiv.contDiff.comp (contDiff_const.add contDiff_id)
    · change ContDiff ℝ ∞ (fun q ↦ -p + q)
      exact contDiff_const.add contDiff_id
  let g_a : ℝ² → ℝ² := g ∘ e_src
  have hg_a_c : ContDiffAt ℝ ∞ g_a 0 := (he_src0.symm ▸ hg).comp 0 he_src_c.contDiffAt
  have hpu_ga : partialU g_a 0 ≠ 0 := by
    dsimp [g_a, e_src]
    split_ifs with hpu
    · have hpv : partialV g p ≠ 0 := hne_uv.resolve_left (not_not.mpr hpu)
      have hfd : fderiv ℝ (fun q : ℝ² ↦ p + swapEquiv q) 0 = (swapEquiv : ℝ² →L[ℝ] ℝ²) := by
        simpa using (swapEquiv.hasFDerivAt.const_add p).fderiv
      have hp0 : p + swapEquiv 0 = p := by simp [swapEquiv]
      have hd_in : DifferentiableAt ℝ (fun q : ℝ² ↦ p + swapEquiv q) 0 :=
        (differentiableAt_const p).add swapEquiv.differentiableAt
      rw [partialU_def]
      change fderiv ℝ (g ∘ fun q ↦ p + swapEquiv q) 0 (EuclideanSpace.single 0 1) ≠ 0
      rw [fderiv_comp 0 (hp0.symm ▸ hg.differentiableAt (by simp)) hd_in, hfd, hp0]
      have hsw : swapEquiv (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [swapEquiv]
      simpa [ContinuousLinearMap.comp_apply, hsw, ← partialV_def] using hpv
    · have hfd : fderiv ℝ (fun q : ℝ² ↦ p + q) 0 = ContinuousLinearMap.id ℝ ℝ² := by
        simpa using ((hasFDerivAt_id (0 : ℝ²)).const_add p).fderiv
      have hp0 : p + (0 : ℝ²) = p := by simp
      have hd_in : DifferentiableAt ℝ (fun q : ℝ² ↦ p + q) 0 :=
        (differentiableAt_const p).add differentiableAt_id
      rw [partialU_def]
      change fderiv ℝ (g ∘ fun q ↦ p + q) 0 (EuclideanSpace.single 0 1) ≠ 0
      rw [fderiv_comp 0 (hp0.symm ▸ hg.differentiableAt (by simp)) hd_in, hfd, hp0]
      simpa [← partialU_def] using hpu
  have hcoord_ga : partialU g_a 0 0 ≠ 0 ∨ partialU g_a 0 1 ≠ 0 := by
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    exact hpu_ga (by ext i; fin_cases i <;> [exact hboth.1; exact hboth.2])
  let e_tgt : Homeomorph ℝ² ℝ² :=
    if partialU g_a 0 0 = 0 then (Homeomorph.subRight (g_a 0)).trans swapEquiv.toHomeomorph
    else Homeomorph.subRight (g_a 0)
  have he_tgt0 : e_tgt (g_a 0) = 0 := by
    dsimp [e_tgt]; split_ifs <;> simp [swapEquiv]
  have he_tgt_c : ContDiff ℝ ∞ e_tgt := by
    dsimp [e_tgt]; split_ifs
    · change ContDiff ℝ ∞ (fun q ↦ swapEquiv (q - g_a 0))
      exact swapEquiv.contDiff.comp (contDiff_id.sub contDiff_const)
    · change ContDiff ℝ ∞ (fun q ↦ q - g_a 0)
      exact contDiff_id.sub contDiff_const
  have he_tgts_c : ContDiff ℝ ∞ e_tgt.symm := by
    dsimp [e_tgt]; split_ifs
    · change ContDiff ℝ ∞ (fun q ↦ swapEquiv q + g_a 0)
      exact swapEquiv.contDiff.add contDiff_const
    · change ContDiff ℝ ∞ (fun q ↦ q + g_a 0)
      exact contDiff_id.add contDiff_const
  let g_b : ℝ² → ℝ² := e_tgt ∘ g_a
  have hg_b_c : ContDiffAt ℝ ∞ g_b 0 := he_tgt_c.contDiffAt.comp 0 hg_a_c
  have hg_b0 : g_b 0 = 0 := he_tgt0
  have haeq_gb : IsPlanarAEquivAt g g_b p 0 := by
    refine ⟨e_src.symm.toOpenPartialHomeomorph, e_tgt.toOpenPartialHomeomorph,
      mem_univ p, by change e_src.symm p = 0; rw [← he_src0, e_src.symm_apply_apply],
      he_srcs_c.contDiffAt, he_src_c.contDiffAt,
      mem_univ (g p), by change e_tgt (g p) = e_tgt (g (e_src 0)); rw [he_src0],
      he_tgt_c.contDiffAt, he_tgts_c.contDiffAt, ?_⟩
    exact Eventually.of_forall fun q ↦ ⟨mem_univ (g q), by
      change e_tgt (g q) = e_tgt (g (e_src (e_src.symm q)))
      rw [e_src.apply_symm_apply]⟩
  have hpu_gb0 : partialU (fun q ↦ g_b q 0) 0 ≠ 0 := by
    have hp0_u : partialU (fun q ↦ g_b q 0) 0 = partialU g_b 0 0 := by
      change fderiv ℝ (P0 ∘ g_b) 0 (EuclideanSpace.single 0 1) = P0 (partialU g_b 0)
      rw [fderiv_comp 0 P0.differentiableAt (hg_b_c.differentiableAt (by simp)), P0.fderiv]
      simp [P0, partialU_def]
    rw [hp0_u]
    dsimp [g_b, e_tgt]
    split_ifs with hc0
    · have hc1 : partialU g_a 0 1 ≠ 0 := hcoord_ga.resolve_left (not_not.mpr hc0)
      have hfd : fderiv ℝ (fun y : ℝ² ↦ swapEquiv (y - g_a 0)) (g_a 0) =
          (swapEquiv : ℝ² →L[ℝ] ℝ²) :=
        (swapEquiv.hasFDerivAt.comp (g_a 0)
          ((hasFDerivAt_id (g_a 0)).sub_const (g_a 0))).fderiv
      rw [partialU_def]
      change fderiv ℝ ((fun y ↦ swapEquiv (y - g_a 0)) ∘ g_a) 0
        (EuclideanSpace.single 0 1) 0 ≠ 0
      have hd_sw : DifferentiableAt ℝ (fun y : ℝ² ↦ swapEquiv (y - g_a 0)) (g_a 0) :=
        swapEquiv.differentiableAt.comp (g_a 0)
          (differentiableAt_id.sub (differentiableAt_const (g_a 0)))
      rw [fderiv_comp 0 hd_sw (hg_a_c.differentiableAt (by simp)), hfd]
      simpa [ContinuousLinearMap.comp_apply, swapEquiv, ← partialU_def] using hc1
    · have hfd : fderiv ℝ (fun y : ℝ² ↦ y - g_a 0) (g_a 0) = ContinuousLinearMap.id ℝ ℝ² := by
        simpa using ((hasFDerivAt_id (g_a 0)).sub_const (g_a 0)).fderiv
      rw [partialU_def]
      change fderiv ℝ ((fun y ↦ y - g_a 0) ∘ g_a) 0 (EuclideanSpace.single 0 1) 0 ≠ 0
      have hd_sub : DifferentiableAt ℝ (fun y : ℝ² ↦ y - g_a 0) (g_a 0) :=
        differentiableAt_id.sub (differentiableAt_const (g_a 0))
      rw [fderiv_comp 0 hd_sub (hg_a_c.differentiableAt (by simp)), hfd]
      simpa [← partialU_def] using hc0
  let Φ_s : ℝ² → ℝ² := fun q ↦ toLp 2 ![g_b q 0, q 1]
  have hΦ_s_c : ContDiffAt ℝ ∞ Φ_s 0 :=
    contDiffAt_vec2 (P0.contDiff.contDiffAt.comp 0 hg_b_c) P1.contDiff.contDiffAt
  have hΦ_s0 : Φ_s 0 = 0 := by ext i; fin_cases i <;> simp [Φ_s, hg_b0]
  have hΦ_s_det : planarJacDet Φ_s 0 ≠ 0 := by
    have hd0 : DifferentiableAt ℝ (fun q ↦ P0 (g_b q)) 0 :=
      P0.differentiableAt.comp 0 (hg_b_c.differentiableAt (by simp))
    rw [show Φ_s = fun q ↦ toLp 2 ![P0 (g_b q), P1 q] from rfl,
      planarJacDet_vec2 hd0 P1.differentiableAt]
    have hP1u : partialU P1 0 = 0 := by rw [partialU_def, P1.fderiv]; simp [P1]
    have hP1v : partialV P1 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
    rw [hP1u, hP1v]
    simpa [P0] using hpu_gb0
  obtain ⟨φ_s, hφ_s_coe, h0_φ_s, hφ_s_c, hφ_ss_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΦ_s_c hΦ_s_det
  rw [hΦ_s0] at hφ_ss_c
  let h : ℝ² → ℝ := fun y ↦ g_b (φ_s.symm y) 1
  have hφ_ss0 : φ_s.symm 0 = 0 := by simpa [hφ_s_coe, hΦ_s0] using φ_s.left_inv h0_φ_s
  have hhc : ContDiffAt ℝ ∞ h 0 :=
    P1.contDiff.contDiffAt.comp 0 ((hφ_ss0.symm ▸ hg_b_c).comp 0 hφ_ss_c)
  have hh0 : h 0 = 0 := by simp [h, hφ_ss0, hg_b0]
  let g₀ : ℝ² → ℝ² := fun y ↦ toLp 2 ![y 0, h y]
  have hg₀0 : g₀ 0 = 0 := by ext i; fin_cases i <;> simp [g₀, hh0]
  have haeq_g₀ : IsPlanarAEquivAt g_b g₀ 0 0 := by
    refine ⟨φ_s, OpenPartialHomeomorph.refl ℝ², h0_φ_s, by rw [hφ_s_coe, hΦ_s0], hφ_s_c, hφ_ss_c,
      mem_univ _, by simp [hg_b0, hg₀0], contDiffAt_id, contDiffAt_id, ?_⟩
    filter_upwards [φ_s.open_source.mem_nhds h0_φ_s] with q hq
    refine ⟨mem_univ _, ?_⟩
    have hl := φ_s.left_inv hq
    ext i; fin_cases i
    · simp [g₀, hφ_s_coe, Φ_s]
    · simp [g₀, h, hl]
  have haeq_tot : IsPlanarAEquivAt g g₀ p 0 := haeq_gb.trans haeq_g₀
  have hcor_g₀ : IsPlanarCorankOneAt g₀ 0 := haeq_tot.symm.isPlanarCorankOneAt hg hcor
  have hhv0 : partialV h 0 = 0 := by
    rw [← planarJacDet_graph (hhc.differentiableAt (by simp))]
    exact hcor_g₀.1
  exact ⟨h, hhc, hh0, hhv0, haeq_tot⟩

/-! ### 3. Cusp and swallowtail jet normalizations -/

/-- **Planar cusp jet normalization (standard Lean axioms)**: every smooth planar map germ
satisfying `SatisfiesPlanarCuspCriterionAt g p` is locally $C^\infty$ $\mathcal{A}$-equivalent at
`(p, 0)` to a graph germ `(u, v) ↦ (u, h(u, v))` with `h(u, 0) = 0`, `partialV h 0 = 0`,
`partialV (partialV h) 0 = 0`, `partialV (partialV (partialV h)) 0 ≠ 0`, and
`partialU (partialV h) 0 ≠ 0`. -/
theorem isPlanarCusp_normalized {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hc : SatisfiesPlanarCuspCriterionAt g p) :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧
      (∀ u : ℝ, h (toLp 2 ![u, 0]) = 0) ∧
      partialV h 0 = 0 ∧
      partialV (partialV h) 0 = 0 ∧
      partialV (partialV (partialV h)) 0 ≠ 0 ∧
      partialU (partialV h) 0 ≠ 0 ∧
      IsPlanarAEquivAt g (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) p 0 := by
  have hcor : IsPlanarCorankOneAt g p := hc.choose_spec.choose_spec.1
  obtain ⟨h₀, hh₀_c, hh₀_0, hh₀_v0, haeq₀⟩ := exists_corankOne_graph_reduction hg hcor
  let g₀ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, h₀ q]
  obtain ⟨hg₀_c, hcor₀, hId₀, hNull₀⟩ := graph_corankOne_identifier_null hh₀_c hh₀_v0
  have hc₀ : SatisfiesPlanarCuspCriterionAt g₀ 0 :=
    haeq₀.symm.satisfiesPlanarCuspCriterionAt hg hc
  obtain ⟨Λ', _, _, hΛ', _, hdΛ', _⟩ := id hc₀
  have hdΛ₀ : fderiv ℝ (partialV h₀) 0 ≠ 0 :=
    fderiv_partialV_ne_zero_of_identifier hcor₀ hId₀ hΛ' hdΛ'
  have hcrit₀ :=
    (satisfiesPlanarCuspCriterionAt_iff_of_identifier_null hg₀_c hcor₀ hId₀ hdΛ₀ hNull₀).mp hc₀
  have hh₀_vv0 : partialV (partialV h₀) 0 = 0 := by
    simpa [dirDeriv_e1] using hcrit₀.1
  have hh₀_vvv0 : partialV (partialV (partialV h₀)) 0 ≠ 0 := by
    simpa [iterDirDeriv_two, dirDeriv_e1] using hcrit₀.2
  have hh₀_uv0 : partialU (partialV h₀) 0 ≠ 0 :=
    ((fderiv_ne_zero_iff_partialU_or_partialV (partialV h₀) 0).mp hdΛ₀).resolve_right
      (not_not.mpr hh₀_vv0)
  obtain ⟨h, hh_c, hh_axis, hpv_ev, haeq₁⟩ := graph_sub_axis hh₀_c hh₀_0
  have hpv2_ev := partialV_eventuallyEq hpv_ev
  have hpv3_ev := partialV_eventuallyEq hpv2_ev
  have hpu_pv_ev := partialU_eventuallyEq hpv_ev
  refine ⟨h, hh_c, hh_axis, ?_, ?_, ?_, ?_, haeq₀.trans haeq₁⟩
  · rw [hpv_ev.self_of_nhds, hh₀_v0]
  · rw [hpv2_ev.self_of_nhds, hh₀_vv0]
  · rw [hpv3_ev.self_of_nhds]; exact hh₀_vvv0
  · rw [hpu_pv_ev.self_of_nhds]; exact hh₀_uv0

/-- **Planar swallowtail jet normalization (standard Lean axioms)**: every smooth planar map germ
satisfying `SatisfiesPlanarSwallowtailCriterionAt g p` is locally $C^\infty$
$\mathcal{A}$-equivalent at `(p, 0)` to a graph germ `(u, v) ↦ (u, h(u, v))` with `h(u, 0) = 0`,
`partialV h (u, 0) = u` near `0`, `partialV^[2] h 0 = 0`, `partialV^[3] h 0 = 0`, and
`partialV^[4] h 0 = 24`. -/
theorem isPlanarSwallowtail_normalized {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hsw : SatisfiesPlanarSwallowtailCriterionAt g p) :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), h (toLp 2 ![u, 0]) = 0 ∧
        partialV h (toLp 2 ![u, 0]) = u) ∧
      partialV (partialV h) 0 = 0 ∧
      partialV (partialV (partialV h)) 0 = 0 ∧
      partialV (partialV (partialV (partialV h))) 0 = 24 ∧
      IsPlanarAEquivAt g (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) p 0 := by
  have hcor : IsPlanarCorankOneAt g p := hsw.choose_spec.choose_spec.1
  obtain ⟨h₀, hh₀_c, hh₀_0, hh₀_v0, haeq₀⟩ := exists_corankOne_graph_reduction hg hcor
  let g₀ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, h₀ q]
  obtain ⟨hg₀_c, hcor₀, hId₀, hNull₀⟩ := graph_corankOne_identifier_null hh₀_c hh₀_v0
  have hsw₀ : SatisfiesPlanarSwallowtailCriterionAt g₀ 0 :=
    haeq₀.symm.satisfiesPlanarSwallowtailCriterionAt hg hsw
  obtain ⟨Λ', _, _, hΛ', _, hdΛ', _⟩ := id hsw₀
  have hdΛ₀ : fderiv ℝ (partialV h₀) 0 ≠ 0 :=
    fderiv_partialV_ne_zero_of_identifier hcor₀ hId₀ hΛ' hdΛ'
  have hcrit₀ :=
    (satisfiesPlanarSwallowtailCriterionAt_iff_of_identifier_null hg₀_c hcor₀ hId₀ hdΛ₀ hNull₀).mp
      hsw₀
  have hh₀_vv0 : partialV (partialV h₀) 0 = 0 := by simpa [dirDeriv_e1] using hcrit₀.1
  have hh₀_vvv0 : partialV (partialV (partialV h₀)) 0 = 0 := by
    simpa [iterDirDeriv_two, dirDeriv_e1] using hcrit₀.2.1
  have hh₀_vvvv0 : partialV (partialV (partialV (partialV h₀))) 0 ≠ 0 := by
    simpa [iterDirDeriv_three, dirDeriv_e1] using hcrit₀.2.2
  have hh₀_uv0 : partialU (partialV h₀) 0 ≠ 0 :=
    ((fderiv_ne_zero_iff_partialU_or_partialV (partialV h₀) 0).mp hdΛ₀).resolve_right
      (not_not.mpr hh₀_vv0)
  -- Target shift `h₁` and rescaling `h₂`.
  have h00 : (toLp 2 ![(0 : ℝ), 0] : ℝ²) = 0 := by ext i; fin_cases i <;> simp
  obtain ⟨h₁, hh₁_c, hh₁_axis, hpv1_ev, haeq₁⟩ := graph_sub_axis hh₀_c hh₀_0
  have hh₁_0 : h₁ 0 = 0 := by simpa [h00] using hh₁_axis 0
  let c : ℝ := partialV (partialV (partialV (partialV h₀))) 0 / 24
  have hc_ne : c ≠ 0 := div_ne_zero hh₀_vvvv0 (by norm_num)
  let h₂ : ℝ² → ℝ := fun q ↦ c⁻¹ * h₁ q
  have hh₂_c : ContDiffAt ℝ ∞ h₂ 0 := contDiffAt_const.mul hh₁_c
  have hh₂_axis : ∀ u : ℝ, h₂ (toLp 2 ![u, 0]) = 0 := fun u ↦ by simp [h₂, hh₁_axis u]
  have hh₂_0 : h₂ 0 = 0 := by simpa [h00] using hh₂_axis 0
  have haeq₂ := graph_scale_target (inv_ne_zero hc_ne) hh₁_0
  have hpv2_ev : partialV h₂ =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ c⁻¹ * partialV h₀ q :=
    (partialV_const_mul_eventuallyEq c⁻¹ hh₁_c).trans
      (hpv1_ev.mono fun q hq ↦ by dsimp only; rw [hq])
  have hpv22_ev : partialV (partialV h₂) =ᶠ[𝓝 (0 : ℝ²)]
      fun q ↦ c⁻¹ * partialV (partialV h₀) q :=
    (partialV_eventuallyEq hpv2_ev).trans
      (partialV_const_mul_eventuallyEq c⁻¹ (hh₀_c.partialV (m := ∞) (by simp)))
  have hpv23_ev : partialV (partialV (partialV h₂)) =ᶠ[𝓝 (0 : ℝ²)]
      fun q ↦ c⁻¹ * partialV (partialV (partialV h₀)) q :=
    (partialV_eventuallyEq hpv22_ev).trans
      (partialV_const_mul_eventuallyEq c⁻¹
        ((hh₀_c.partialV (m := ∞) (by simp)).partialV (m := ∞) (by simp)))
  have hpv24_ev : partialV (partialV (partialV (partialV h₂))) =ᶠ[𝓝 (0 : ℝ²)]
      fun q ↦ c⁻¹ * partialV (partialV (partialV (partialV h₀))) q :=
    (partialV_eventuallyEq hpv23_ev).trans
      (partialV_const_mul_eventuallyEq c⁻¹
        (((hh₀_c.partialV (m := ∞) (by simp)).partialV (m := ∞) (by simp)).partialV
          (m := ∞) (by simp)))
  have hh₂_v0 : partialV h₂ 0 = 0 := by simpa [hh₀_v0] using hpv2_ev.self_of_nhds
  have hh₂_vv0 : partialV (partialV h₂) 0 = 0 := by simpa [hh₀_vv0] using hpv22_ev.self_of_nhds
  have hh₂_vvv0 : partialV (partialV (partialV h₂)) 0 = 0 := by
    simpa [hh₀_vvv0] using hpv23_ev.self_of_nhds
  have hh₂_vvvv0 : partialV (partialV (partialV (partialV h₂))) 0 = 24 := by
    rw [hpv24_ev.self_of_nhds]; dsimp only [c]; field_simp [hh₀_vvvv0]
  have hh₂_uv0 : partialU (partialV h₂) 0 ≠ 0 := by
    have hpu_ev : partialU (partialV h₂) =ᶠ[𝓝 (0 : ℝ²)]
        fun q ↦ partialU (fun r ↦ c⁻¹ * partialV h₀ r) q :=
      partialU_eventuallyEq hpv2_ev
    rw [hpu_ev.self_of_nhds]
    dsimp only
    have hd : DifferentiableAt ℝ (partialV h₀) 0 :=
      (hh₀_c.partialV (m := ∞) (by simp)).differentiableAt (by simp)
    rw [partialU_mul (differentiableAt_const c⁻¹) hd, partialU_const, zero_mul, zero_add]
    exact mul_ne_zero (inv_ne_zero hc_ne) hh₀_uv0
  -- 1D coordinate reparametrization along `u` via `α(u) := partialV h₂ (u, 0)`.
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let α : ℝ → ℝ := fun u ↦ partialV h₂ (toLp 2 ![u, 0])
  have hι_c : ContDiff ℝ ∞ (fun u : ℝ ↦ (toLp 2 ![u, 0] : ℝ²)) := by
    have heq : (fun u : ℝ ↦ (toLp 2 ![u, 0] : ℝ²)) =
        fun u ↦ u • EuclideanSpace.single 0 (1 : ℝ) := by
      funext u; ext i; fin_cases i <;> simp
    rw [heq]; exact contDiff_id.smul contDiff_const
  have hh₂v_c : ContDiffAt ℝ ∞ (partialV h₂) 0 := hh₂_c.partialV (m := ∞) (by simp)
  have hα_c : ContDiffAt ℝ ∞ α 0 := by
    change ContDiffAt ℝ ∞ (partialV h₂ ∘ fun u : ℝ ↦ (toLp 2 ![u, 0] : ℝ²)) 0
    exact (h00.symm ▸ hh₂v_c).comp 0 hι_c.contDiffAt
  have hα0 : α 0 = 0 := by simp [α, h00, hh₂_v0]
  have hdα0 : deriv α 0 ≠ 0 := by
    have heq : α = fun u ↦ partialV h₂ (toLp 2 ![u, (0 : ℝ²) 1]) := by funext u; simp [α]
    have hderiv_eq : deriv α 0 = partialU (partialV h₂) 0 := by
      rw [heq, ← show ((0 : ℝ²) 0) = 0 from rfl,
        partialU_eq_deriv (hh₂v_c.differentiableAt (by simp))]
    rw [hderiv_eq]; exact hh₂_uv0
  let Ψ : ℝ² → ℝ² := fun q ↦ toLp 2 ![α (q 0), q 1]
  have hΨ_c : ContDiffAt ℝ ∞ Ψ 0 :=
    contDiffAt_vec2 (hα_c.comp 0 P0.contDiff.contDiffAt) P1.contDiff.contDiffAt
  have hΨ0 : Ψ 0 = 0 := by ext i; fin_cases i <;> simp [Ψ, hα0]
  have hΨ_det : planarJacDet Ψ 0 ≠ 0 := by
    have hαP0_d : DifferentiableAt ℝ (α ∘ P0) 0 :=
      (hα_c.differentiableAt (by simp)).comp 0 P0.differentiableAt
    rw [show Ψ = fun q ↦ toLp 2 ![(α ∘ P0) q, P1 q] from rfl,
      planarJacDet_vec2 hαP0_d P1.differentiableAt]
    have hαP0_u : partialU (α ∘ P0) 0 = deriv α 0 := by
      rw [partialU_def, fderiv_comp 0 (hα_c.differentiableAt (by simp)) P0.differentiableAt,
        P0.fderiv, ContinuousLinearMap.comp_apply]
      have hP0u : P0 (EuclideanSpace.single 0 1) = 1 := by simp [P0]
      rw [hP0u, fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
      simp [P0]
    have hP1u : partialU P1 0 = 0 := by rw [partialU_def, P1.fderiv]; simp [P1]
    have hP1v : partialV P1 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
    rw [hαP0_u, hP1u, hP1v]
    simpa using hdα0
  obtain ⟨ψ, hψ_coe, h0_ψ, hψ_c, hψs_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΨ_c hΨ_det
  rw [hΨ0] at hψs_c
  have hψs0 : ψ.symm 0 = 0 := by simpa [hψ_coe, hΨ0] using ψ.left_inv h0_ψ
  have h0_ψt : (0 : ℝ²) ∈ ψ.target := by simpa [hψ_coe, hΨ0] using ψ.map_source h0_ψ
  let h : ℝ² → ℝ := fun z ↦ h₂ (ψ.symm z)
  have hhc : ContDiffAt ℝ ∞ h 0 := (hψs0.symm ▸ hh₂_c).comp 0 hψs_c
  let g₂ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, h₂ q]
  let g₃ : ℝ² → ℝ² := fun z ↦ toLp 2 ![z 0, h z]
  have hg₂0 : g₂ 0 = 0 := by ext i; fin_cases i <;> simp [g₂, hh₂_0]
  have hg₃0 : g₃ 0 = 0 := by ext i; fin_cases i <;> simp [g₃, h, hψs0, hh₂_0]
  have hg₂_c : ContDiffAt ℝ ∞ g₂ 0 := contDiffAt_vec2 P0.contDiff.contDiffAt hh₂_c
  have haeq₃ : IsPlanarAEquivAt g₂ g₃ 0 0 := by
    refine ⟨ψ, ψ, h0_ψ, by rw [hψ_coe, hΨ0], hψ_c, hψs_c,
      by rw [hg₂0]; exact h0_ψ, by rw [hg₂0, hψ_coe, hΨ0, hg₃0],
      by rw [hg₂0]; exact hψ_c, by rw [hg₃0]; exact hψs_c, ?_⟩
    have hmem_tgt := hg₂_c.continuousAt.tendsto.eventually
      (hg₂0.symm ▸ ψ.open_source.mem_nhds h0_ψ)
    filter_upwards [ψ.open_source.mem_nhds h0_ψ, hmem_tgt] with q hq hgq
    refine ⟨hgq, ?_⟩
    rw [hψ_coe]
    have hl : ψ.symm (Ψ q) = q := by rw [← hψ_coe]; exact ψ.left_inv hq
    ext i; fin_cases i
    · simp [Ψ, g₂, g₃]
    · simp [Ψ, g₂, g₃, h, hl]
  -- Compute `partialV ψ.symm =ᶠ[𝓝 0] e₁` and `partialV^[k] h =ᶠ[𝓝 0] (partialV^[k] h₂) ∘ ψ.symm`.
  have hψs_pv : partialV ψ.symm =ᶠ[𝓝 (0 : ℝ²)] fun _ ↦ EuclideanSpace.single 1 1 := by
    have hright_ev : ∀ᶠ z in 𝓝 (0 : ℝ²), Ψ (ψ.symm z) = z :=
      Filter.Eventually.mono (ψ.open_target.mem_nhds h0_ψt) fun z hz ↦ by
        have hr := ψ.right_inv hz; rwa [hψ_coe] at hr
    have h1_ev : (fun z : ℝ² ↦ ψ.symm z 1) =ᶠ[𝓝 (0 : ℝ²)] fun z : ℝ² ↦ z 1 :=
      hright_ev.mono fun z hz ↦ by
        have := congrArg (fun w : ℝ² ↦ w 1) hz; simpa [Ψ] using this
    have h0_ev : (fun z : ℝ² ↦ α (ψ.symm z 0)) =ᶠ[𝓝 (0 : ℝ²)] fun z : ℝ² ↦ z 0 :=
      hright_ev.mono fun z hz ↦ by
        have := congrArg (fun w : ℝ² ↦ w 0) hz; simpa [Ψ] using this
    have hpv1_ev := partialV_eventuallyEq h1_ev
    have hpv0_ev := partialV_eventuallyEq h0_ev
    have hψs_d_ev := eventually_differentiableAt hψs_c
    have hα_d_ev : ∀ᶠ z in 𝓝 (0 : ℝ²), DifferentiableAt ℝ α (ψ.symm z 0) :=
      (P0.continuous.continuousAt.comp hψs_c.continuousAt).tendsto.eventually
        (by simpa [P0, hψs0] using eventually_differentiableAt hα_c)
    have hdα_ne_ev : ∀ᶠ z in 𝓝 (0 : ℝ²), deriv α (ψ.symm z 0) ≠ 0 := by
      have hcont_dα : ContinuousAt (deriv α) 0 := by
        have heq : deriv α = fun y : ℝ ↦ fderiv ℝ α y (1 : ℝ) := by
          funext y; simp [fderiv_eq_smul_deriv]
        rw [heq]
        exact ((hα_c.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).continuousAt
      have hinner : ContinuousAt (fun z : ℝ² ↦ ψ.symm z 0) 0 :=
        P0.continuous.continuousAt.comp hψs_c.continuousAt
      have hcont_dα' : ContinuousAt (deriv α) ((fun z : ℝ² ↦ ψ.symm z 0) 0) := by
        simpa [hψs0] using hcont_dα
      have hcont : ContinuousAt (fun z : ℝ² ↦ deriv α (ψ.symm z 0)) 0 :=
        hcont_dα'.comp (f := fun z : ℝ² ↦ ψ.symm z 0) hinner
      exact hcont.eventually_ne (by simpa [hψs0] using hdα0)
    filter_upwards [hpv1_ev, hpv0_ev, hψs_d_ev, hα_d_ev, hdα_ne_ev]
      with z hz1 hz0 hψsd hαd hdαne
    have hP0d : DifferentiableAt ℝ (fun w : ℝ² ↦ ψ.symm w 0) z := P0.differentiableAt.comp z hψsd
    have hP1d : DifferentiableAt ℝ (fun w : ℝ² ↦ ψ.symm w 1) z := P1.differentiableAt.comp z hψsd
    have hv1 : partialV (fun w : ℝ² ↦ ψ.symm w 1) z = 1 := by
      rw [hz1]; change partialV P1 z = 1; rw [partialV_def, P1.fderiv]; simp [P1]
    have hv0_chain : partialV (fun w : ℝ² ↦ α (ψ.symm w 0)) z =
        deriv α (ψ.symm z 0) * partialV (fun w : ℝ² ↦ ψ.symm w 0) z := by
      rw [partialV_def,
        show (fun w : ℝ² ↦ α (ψ.symm w 0)) = α ∘ (fun w : ℝ² ↦ ψ.symm w 0) from rfl,
        fderiv_comp z hαd hP0d, ContinuousLinearMap.comp_apply,
        fderiv_eq_smul_deriv, smul_eq_mul, ← partialV_def, mul_comm]
    have hv0_zero : partialV (fun w : ℝ² ↦ α (ψ.symm w 0)) z = 0 := by
      rw [hz0]; change partialV P0 z = 0; rw [partialV_def, P0.fderiv]; simp [P0]
    have hv0 : partialV (fun w : ℝ² ↦ ψ.symm w 0) z = 0 :=
      (mul_eq_zero.mp (hv0_chain.symm.trans hv0_zero)).resolve_left hdαne
    have hz_eq : partialV ψ.symm z =
        toLp 2 ![partialV (fun w ↦ ψ.symm w 0) z, partialV (fun w ↦ ψ.symm w 1) z] := by
      ext i; fin_cases i
      · change P0 (partialV ψ.symm z) = _
        have hP0f : (P0 : ℝ² →L[ℝ] ℝ) = fderiv ℝ P0 (ψ.symm z) := P0.fderiv.symm
        rw [partialV_def, ← ContinuousLinearMap.comp_apply, hP0f,
          ← fderiv_comp z P0.differentiableAt hψsd]
        rfl
      · change P1 (partialV ψ.symm z) = _
        have hP1f : (P1 : ℝ² →L[ℝ] ℝ) = fderiv ℝ P1 (ψ.symm z) := P1.fderiv.symm
        rw [partialV_def, ← ContinuousLinearMap.comp_apply, hP1f,
          ← fderiv_comp z P1.differentiableAt hψsd]
        rfl
    rw [hz_eq, hv0, hv1]
    ext i; fin_cases i <;> simp
  have hcomp_pv : ∀ {F : ℝ² → ℝ} {G : ℝ² → ℝ}, ContDiffAt ℝ ∞ F 0 →
      G =ᶠ[𝓝 (0 : ℝ²)] F ∘ ψ.symm →
      partialV G =ᶠ[𝓝 (0 : ℝ²)] (partialV F) ∘ ψ.symm := by
    intro F G hFc hGF
    have h1 := partialV_eventuallyEq hGF
    have hF_ev : ∀ᶠ z in 𝓝 (0 : ℝ²), DifferentiableAt ℝ F (ψ.symm z) :=
      hψs_c.continuousAt.tendsto.eventually (hψs0.symm ▸ eventually_differentiableAt hFc)
    filter_upwards [h1, eventually_differentiableAt hψs_c, hF_ev, hψs_pv]
      with z hz hψsz hFz hpvz
    rw [hz, partialV_def, fderiv_comp z hFz hψsz, ContinuousLinearMap.comp_apply,
      ← partialV_def, hpvz, ← partialV_def, Function.comp_apply]
  have hpvh1 : partialV h =ᶠ[𝓝 (0 : ℝ²)] (partialV h₂) ∘ ψ.symm :=
    hcomp_pv hh₂_c (EventuallyEq.rfl)
  have hpvh2 : partialV (partialV h) =ᶠ[𝓝 (0 : ℝ²)] (partialV (partialV h₂)) ∘ ψ.symm :=
    hcomp_pv (hh₂_c.partialV (m := ∞) (by simp)) hpvh1
  have hpvh3 : partialV (partialV (partialV h)) =ᶠ[𝓝 (0 : ℝ²)]
      (partialV (partialV (partialV h₂))) ∘ ψ.symm :=
    hcomp_pv ((hh₂_c.partialV (m := ∞) (by simp)).partialV (m := ∞) (by simp)) hpvh2
  have hpvh4 : partialV (partialV (partialV (partialV h))) =ᶠ[𝓝 (0 : ℝ²)]
      (partialV (partialV (partialV (partialV h₂)))) ∘ ψ.symm :=
    hcomp_pv (((hh₂_c.partialV (m := ∞) (by simp)).partialV (m := ∞) (by simp)).partialV
      (m := ∞) (by simp)) hpvh3
  have haxis_ev : ∀ᶠ u in 𝓝 (0 : ℝ),
      h (toLp 2 ![u, 0]) = 0 ∧ partialV h (toLp 2 ![u, 0]) = u := by
    have hι_tend : Tendsto (fun u : ℝ ↦ (toLp 2 ![u, 0] : ℝ²)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ²)) := by
      simpa [h00] using (hι_c.continuous.continuousAt (x := (0 : ℝ))).tendsto
    have hpull_tgt : ∀ᶠ u in 𝓝 (0 : ℝ), (toLp 2 ![u, 0] : ℝ²) ∈ ψ.target :=
      hι_tend.eventually (ψ.open_target.mem_nhds h0_ψt)
    have hpull_pv : ∀ᶠ u in 𝓝 (0 : ℝ),
        partialV h (toLp 2 ![u, 0]) = partialV h₂ (ψ.symm (toLp 2 ![u, 0])) :=
      hι_tend.eventually hpvh1
    filter_upwards [hpull_tgt, hpull_pv] with u hu_tgt hu_pv
    have hr := ψ.right_inv hu_tgt
    rw [hψ_coe] at hr
    have hr0 : α (ψ.symm (toLp 2 ![u, 0]) 0) = u := by
      have := congrArg (fun w : ℝ² ↦ w 0) hr; simpa [Ψ] using this
    have hr1 : ψ.symm (toLp 2 ![u, 0]) 1 = 0 := by
      have := congrArg (fun w : ℝ² ↦ w 1) hr; simpa [Ψ] using this
    have hpt : ψ.symm (toLp 2 ![u, 0]) = toLp 2 ![ψ.symm (toLp 2 ![u, 0]) 0, 0] := by
      ext i; fin_cases i <;> simp [hr1]
    refine ⟨?_, ?_⟩
    · change h₂ (ψ.symm (toLp 2 ![u, 0])) = 0
      rw [hpt, hh₂_axis]
    · rw [hu_pv, hpt]; exact hr0
  refine ⟨h, hhc, haxis_ev, ?_, ?_, ?_, haeq₀.trans (haeq₁.trans (haeq₂.trans haeq₃))⟩
  · rw [hpvh2.self_of_nhds, Function.comp_apply, hψs0, hh₂_vv0]
  · rw [hpvh3.self_of_nhds, Function.comp_apply, hψs0, hh₂_vvv0]
  · rw [hpvh4.self_of_nhds, Function.comp_apply, hψs0, hh₂_vvvv0]

/-! ### 4. Lips and beaks jet normalizations -/

private lemma isPlanarLipsOrBeaks_graph_normalized {h₀ : ℝ² → ℝ} (s : ℝ)
    (hh₀_c : ContDiffAt ℝ ∞ h₀ 0) (hh₀_0 : h₀ 0 = 0) (hh₀_v0 : partialV h₀ 0 = 0)
    (hcrit : fderiv ℝ (partialV h₀) 0 = 0)
    (hdet : 0 < s * (planarHessian (partialV h₀) 0).det)
    (hvvv : partialV (partialV (partialV h₀)) 0 ≠ 0) :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧
      (∀ u : ℝ, h (toLp 2 ![u, 0]) = 0) ∧
      partialV h 0 = 0 ∧
      partialU (partialV h) 0 = 0 ∧
      partialV (partialV h) 0 = 0 ∧
      partialU (partialV (partialV h)) 0 = 0 ∧
      partialV (partialV (partialV h)) 0 = 6 ∧
      partialU (partialU (partialV h)) 0 = 2 * s ∧
      IsPlanarAEquivAt (fun q : ℝ² ↦ toLp 2 ![q 0, h₀ q])
        (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) 0 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let Λ₀ : ℝ² → ℝ := partialV h₀
  have hΛ₀_c : ContDiffAt ℝ ∞ Λ₀ 0 := hh₀_c.partialV (m := ∞) (by simp)
  -- Step 1: Shear `(u, w) ↦ (u, w + c * u)` to annihilate `h_{uvv}(0)`.
  let A₀ : ℝ := partialV (partialV Λ₀) 0
  have hA₀ : A₀ ≠ 0 := hvvv
  let c : ℝ := -partialU (partialV Λ₀) 0 / A₀
  let S := shearEquiv c
  let h₁ : ℝ² → ℝ := fun q ↦ h₀ (S q)
  have hS0 : S 0 = 0 := map_zero S
  have hh₁_c : ContDiffAt ℝ ∞ h₁ 0 := (hS0.symm ▸ hh₀_c).comp 0 S.contDiff.contDiffAt
  have hh₁_0 : h₁ 0 = 0 := by simp [h₁, hS0, hh₀_0]
  have haeq₁ : IsPlanarAEquivAt (fun q : ℝ² ↦ toLp 2 ![q 0, h₀ q])
      (fun q : ℝ² ↦ toLp 2 ![q 0, h₁ q]) 0 0 := by
    refine ⟨S.symm.toHomeomorph.toOpenPartialHomeomorph, OpenPartialHomeomorph.refl ℝ²,
      mem_univ _, by change S.symm 0 = 0; exact map_zero _,
      S.symm.contDiff.contDiffAt, S.contDiff.contDiffAt,
      mem_univ _, by simp [hh₀_0, hh₁_0], contDiffAt_id, contDiffAt_id, ?_⟩
    refine Eventually.of_forall fun q ↦ ⟨mem_univ _, ?_⟩
    have hl : S (S.symm q) = q := S.apply_symm_apply q
    ext i; fin_cases i
    · simp [S, shearEquiv]
    · simp [h₁, hl]
  have hSe1 : (S : ℝ² →L[ℝ] ℝ²) (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [S, shearEquiv]
  have hΛ₁_ev : partialV h₁ =ᶠ[𝓝 (0 : ℝ²)] Λ₀ ∘ S := by
    have hh₀_ev := S.continuous.continuousAt.tendsto.eventually
      (hS0.symm ▸ eventually_differentiableAt hh₀_c)
    filter_upwards [hh₀_ev] with q hhq
    rw [partialV_def, show h₁ = h₀ ∘ S from rfl, fderiv_comp q hhq S.differentiableAt,
      ContinuousLinearMap.comp_apply, S.hasFDerivAt.fderiv, hSe1,
      ← partialV_def, Function.comp_apply]
  let Λ₁ : ℝ² → ℝ := partialV h₁
  have hΛ₁_c : ContDiffAt ℝ ∞ Λ₁ 0 := hh₁_c.partialV (m := ∞) (by simp)
  have hΛ₁_0 : Λ₁ 0 = 0 := by
    change partialV h₁ 0 = 0
    rw [hΛ₁_ev.self_of_nhds, Function.comp_apply, hS0]
    exact hh₀_v0
  have hΛ₁_crit : fderiv ℝ Λ₁ 0 = 0 := by
    rw [hΛ₁_ev.fderiv_eq, fderiv_comp 0 (hS0.symm ▸ hΛ₀_c.differentiableAt (by simp))
      S.differentiableAt, hS0, hcrit, ContinuousLinearMap.zero_comp]
  have hS_jac : planarJacDet S 0 = 1 := by
    rw [show (S : ℝ² → ℝ²) = fun q ↦ toLp 2 ![q 0, q 1 + c * q 0] from rfl]
    let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    have hd1 : DifferentiableAt ℝ (fun q : ℝ² ↦ P1 q + c * P0 q) 0 :=
      P1.differentiableAt.fun_add ((differentiableAt_const c).fun_mul P0.differentiableAt)
    rw [show (fun q : ℝ² ↦ (toLp 2 ![q 0, q 1 + c * q 0] : ℝ²)) =
        fun q ↦ toLp 2 ![P0 q, P1 q + c * P0 q] from rfl,
      planarJacDet_vec2 P0.differentiableAt hd1]
    have hP0u : partialU P0 0 = 1 := by rw [partialU_def, P0.fderiv]; simp [P0]
    have hP0v : partialV P0 0 = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
    have hP1v : partialV P1 0 = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
    rw [partialV_add P1.differentiableAt ((differentiableAt_const c).fun_mul P0.differentiableAt),
      partialV_mul (differentiableAt_const c) P0.differentiableAt, partialV_const,
      hP0u, hP0v, hP1v]
    ring
  have hH₁_eq : planarHessian Λ₁ 0 = planarHessian (Λ₀ ∘ S) 0 :=
    planarHessian_eventuallyEq hΛ₁_ev
  have hH₁_comp := planarHessian_comp_of_critical (hS0.symm ▸ hΛ₀_c.of_le (by simp))
    S.contDiff.contDiffAt (by simpa [hS0] using hcrit)
  let JS := LinearMap.toMatrix b b (fderiv ℝ S 0 : ℝ² →ₗ[ℝ] ℝ²)
  have hfdS : fderiv ℝ S 0 = (S : ℝ² →L[ℝ] ℝ²) := S.hasFDerivAt.fderiv
  have hJS00 : JS 0 0 = 1 := by
    simp only [JS, LinearMap.toMatrix_apply, hfdS]
    simp [b, EuclideanSpace.basisFun_apply, S, shearEquiv]
  have hJS01 : JS 0 1 = 0 := by
    simp only [JS, LinearMap.toMatrix_apply, hfdS]
    simp [b, EuclideanSpace.basisFun_apply, S, shearEquiv]
  have hJS10 : JS 1 0 = c := by
    simp only [JS, LinearMap.toMatrix_apply, hfdS]
    simp [b, EuclideanSpace.basisFun_apply, S, shearEquiv]
  have hJS11 : JS 1 1 = 1 := by
    simp only [JS, LinearMap.toMatrix_apply, hfdS]
    simp [b, EuclideanSpace.basisFun_apply, S, shearEquiv]
  have hh₁_uvv : partialU (partialV Λ₁) 0 = 0 := by
    have h01 := congrFun (congrFun (hH₁_eq.trans hH₁_comp) 0) 1
    change planarHessian Λ₁ 0 0 1 = (JSᵀ * planarHessian Λ₀ (S 0) * JS) 0 1 at h01
    rw [planarHessian_apply, hS0] at h01
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      hJS00, hJS01, hJS10, hJS11, mul_zero, zero_add, one_mul, mul_one] at h01
    change partialU (partialV Λ₁) 0 = partialU (partialV Λ₀) 0 + c * A₀ at h01
    rw [h01]; dsimp only [c]; rw [neg_div, neg_mul, div_mul_cancel₀ _ hA₀, add_neg_cancel]
  have hh₁_vvv : partialV (partialV Λ₁) 0 = A₀ := by
    have h11 := congrFun (congrFun (hH₁_eq.trans hH₁_comp) 1) 1
    change planarHessian Λ₁ 0 1 1 = (JSᵀ * planarHessian Λ₀ (S 0) * JS) 1 1 at h11
    rw [planarHessian_apply, hS0] at h11
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      hJS01, hJS11, mul_zero, zero_mul, zero_add, one_mul, mul_one] at h11
    exact h11
  have hH₁_det : (planarHessian Λ₁ 0).det = (planarHessian Λ₀ 0).det := by
    rw [hH₁_eq, planarHessian_det_comp_of_critical (hS0.symm ▸ hΛ₀_c.of_le (by simp))
      S.contDiff.contDiffAt (by simpa [hS0] using hcrit), hS_jac, hS0, one_pow, one_mul]
  -- Step 2: Target subtraction `h₂(u, w) := h₁(u, w) - h₁(u, 0)`.
  obtain ⟨h₂, hh₂_c, hh₂_axis, hpv2_ev, haeq₂⟩ := graph_sub_axis hh₁_c hh₁_0
  let Λ₂ : ℝ² → ℝ := partialV h₂
  have hΛ₂_c : ContDiffAt ℝ ∞ Λ₂ 0 := hh₂_c.partialV (m := ∞) (by simp)
  have hΛ₂_0 : Λ₂ 0 = 0 := by
    change partialV h₂ 0 = 0
    rw [hpv2_ev.self_of_nhds]
    exact hΛ₁_0
  have hΛ₂_crit : fderiv ℝ Λ₂ 0 = 0 := by rw [hpv2_ev.fderiv_eq, hΛ₁_crit]
  have hH₂_eq : planarHessian Λ₂ 0 = planarHessian Λ₁ 0 := planarHessian_eventuallyEq hpv2_ev
  have hh₂_uvv : partialU (partialV Λ₂) 0 = 0 := by
    change planarHessian Λ₂ 0 0 1 = 0
    rw [hH₂_eq]; exact hh₁_uvv
  have hh₂_vuv : partialV (partialU Λ₂) 0 = 0 := by
    rw [← partialU_partialV_eq_partialV_partialU (hΛ₂_c.of_le (by simp))]
    exact hh₂_uvv
  have hh₂_vvv : partialV (partialV Λ₂) 0 = A₀ := by
    change planarHessian Λ₂ 0 1 1 = A₀
    rw [hH₂_eq]; exact hh₁_vvv
  let B : ℝ := partialU (partialU Λ₂) 0
  have hBA₀ : B * A₀ = (planarHessian Λ₀ 0).det := by
    have hd : (planarHessian Λ₂ 0).det = B * A₀ := by
      rw [planarHessian_det_eq]
      change B * partialV (partialV Λ₂) 0 -
          partialU (partialV Λ₂) 0 * partialV (partialU Λ₂) 0 = B * A₀
      rw [hh₂_vvv, hh₂_uvv, hh₂_vuv]; ring
    rw [← hd, hH₂_eq, hH₁_det]
  have hsBA₀_pos : 0 < s * (B * A₀) := by rwa [hBA₀]
  have hB_ne : B ≠ 0 := fun hB0 ↦ by
    rw [hB0, zero_mul, mul_zero] at hsBA₀_pos; exact lt_irrefl 0 hsBA₀_pos
  -- Step 3: Scale `(u, w) ↦ (α * u, w)` and target `Y ↦ γ * Y`.
  have hα_arg_pos : 0 < s * A₀ / (3 * B) := by
    have heq : s * A₀ / (3 * B) = (s * (B * A₀)) / (3 * B ^ 2) := by
      field_simp [hB_ne]
    rw [heq]
    exact div_pos hsBA₀_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hB_ne))
  let α : ℝ := Real.sqrt (s * A₀ / (3 * B))
  let γ : ℝ := 6 / A₀
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα_arg_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hγ_ne : γ ≠ 0 := div_ne_zero (by norm_num) hA₀
  let D := scaleEquiv α 1 hα_ne one_ne_zero
  let Ξ := scaleEquiv α⁻¹ γ (inv_ne_zero hα_ne) hγ_ne
  let h : ℝ² → ℝ := fun q ↦ γ * h₂ (D q)
  have hD0 : D 0 = 0 := map_zero D
  have hh_c : ContDiffAt ℝ ∞ h 0 :=
    contDiffAt_const.mul ((hD0.symm ▸ hh₂_c).comp 0 D.contDiff.contDiffAt)
  have hh_axis : ∀ u : ℝ, h (toLp 2 ![u, 0]) = 0 := fun u ↦ by
    have hDu : D (toLp 2 ![u, 0]) = toLp 2 ![α * u, 0] := by
      ext i; fin_cases i <;> simp [D, scaleEquiv]
    change γ * h₂ (D (toLp 2 ![u, 0])) = 0
    rw [hDu, hh₂_axis, mul_zero]
  have haeq₃ : IsPlanarAEquivAt (fun q : ℝ² ↦ toLp 2 ![q 0, h₂ q])
      (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) 0 0 := by
    have h00 : (toLp 2 ![(0 : ℝ), 0] : ℝ²) = 0 := by ext i; fin_cases i <;> simp
    have hh₂0 : h₂ 0 = 0 := by simpa [h00] using hh₂_axis 0
    have hh0 : h 0 = 0 := by simpa [h00] using hh_axis 0
    refine ⟨D.symm.toHomeomorph.toOpenPartialHomeomorph,
      Ξ.toHomeomorph.toOpenPartialHomeomorph,
      mem_univ _, by change D.symm 0 = 0; exact map_zero _,
      D.symm.contDiff.contDiffAt, D.contDiff.contDiffAt,
      mem_univ _, by change Ξ (toLp 2 ![0, h₂ 0]) = toLp 2 ![0, h 0]; simp [Ξ, scaleEquiv, hh₂0,
        hh0],
      Ξ.contDiff.contDiffAt, Ξ.symm.contDiff.contDiffAt, ?_⟩
    refine Eventually.of_forall fun q ↦ ⟨mem_univ _, ?_⟩
    have hl : D (D.symm q) = q := D.apply_symm_apply q
    ext i; fin_cases i
    · change α⁻¹ * q 0 = (D.symm q) 0
      simp [D, scaleEquiv]
    · change γ * h₂ q = γ * h₂ (D (D.symm q))
      rw [hl]
  have hDe1 : (D : ℝ² →L[ℝ] ℝ²) (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [D, scaleEquiv]
  have hΛ_ev : partialV h =ᶠ[𝓝 (0 : ℝ²)] fun q ↦ γ * (Λ₂ ∘ D) q := by
    have hh₂_ev := D.continuous.continuousAt.tendsto.eventually
      (hD0.symm ▸ eventually_differentiableAt hh₂_c)
    have hcomp_ev : ∀ᶠ q in 𝓝 (0 : ℝ²), partialV (h₂ ∘ D) q = Λ₂ (D q) := by
      filter_upwards [hh₂_ev] with q hhq
      rw [partialV_def, fderiv_comp q hhq D.differentiableAt, ContinuousLinearMap.comp_apply,
        D.hasFDerivAt.fderiv, hDe1, ← partialV_def]
    exact (partialV_const_mul_eventuallyEq γ
      ((hD0.symm ▸ hh₂_c).comp 0 D.contDiff.contDiffAt)).trans
      (hcomp_ev.mono fun q hq ↦ by
        change γ * partialV (h₂ ∘ D) q = γ * (Λ₂ ∘ D) q
        rw [hq]; rfl)
  have hΛ2D_c : ContDiffAt ℝ ∞ (Λ₂ ∘ D) 0 := (hD0.symm ▸ hΛ₂_c).comp 0 D.contDiff.contDiffAt
  have hΛ2D_0 : (Λ₂ ∘ D) 0 = 0 := by simp [hD0, hΛ₂_0]
  have hΛ2D_crit : fderiv ℝ (Λ₂ ∘ D) 0 = 0 := by
    rw [fderiv_comp 0 (hD0.symm ▸ hΛ₂_c.differentiableAt (by simp)) D.differentiableAt, hD0,
      hΛ₂_crit, ContinuousLinearMap.zero_comp]
  have hΛ_0 : partialV h 0 = 0 := by rw [hΛ_ev.self_of_nhds]; dsimp only; rw [hΛ2D_0, mul_zero]
  have hΛ_crit : fderiv ℝ (partialV h) 0 = 0 := by
    rw [hΛ_ev.fderiv_eq]
    have hd : DifferentiableAt ℝ (Λ₂ ∘ D) 0 := hΛ2D_c.differentiableAt (by simp)
    rw [fderiv_const_mul hd γ, hΛ2D_crit, smul_zero]
  have hΛ_u0 : partialU (partialV h) 0 = 0 := by simp [partialU_def, hΛ_crit]
  have hΛ_v0 : partialV (partialV h) 0 = 0 := by simp [partialV_def, hΛ_crit]
  have hH_mul : planarHessian (partialV h) 0 = γ • planarHessian (Λ₂ ∘ D) 0 := by
    rw [planarHessian_eventuallyEq hΛ_ev]
    exact planarHessian_mul_of_critical contDiffAt_const (hΛ2D_c.of_le (by simp)) hΛ2D_0
      hΛ2D_crit
  have hH_comp := planarHessian_comp_of_critical (hD0.symm ▸ hΛ₂_c.of_le (by simp))
    D.contDiff.contDiffAt (by simpa [hD0] using hΛ₂_crit)
  let JD := LinearMap.toMatrix b b (fderiv ℝ D 0 : ℝ² →ₗ[ℝ] ℝ²)
  have hfdD : fderiv ℝ D 0 = (D : ℝ² →L[ℝ] ℝ²) := D.hasFDerivAt.fderiv
  have hJD00 : JD 0 0 = α := by
    simp only [JD, LinearMap.toMatrix_apply, hfdD]
    simp [b, EuclideanSpace.basisFun_apply, D, scaleEquiv]
  have hJD01 : JD 0 1 = 0 := by
    simp only [JD, LinearMap.toMatrix_apply, hfdD]
    simp [b, EuclideanSpace.basisFun_apply, D, scaleEquiv]
  have hJD10 : JD 1 0 = 0 := by
    simp only [JD, LinearMap.toMatrix_apply, hfdD]
    simp [b, EuclideanSpace.basisFun_apply, D, scaleEquiv]
  have hJD11 : JD 1 1 = 1 := by
    simp only [JD, LinearMap.toMatrix_apply, hfdD]
    simp [b, EuclideanSpace.basisFun_apply, D, scaleEquiv]
  have hh_uvv : partialU (partialV (partialV h)) 0 = 0 := by
    have h01 := congrFun (congrFun (hH_mul.trans (congrArg (γ • ·) hH_comp)) 0) 1
    change planarHessian (partialV h) 0 0 1 =
        (γ • (JDᵀ * planarHessian Λ₂ (D 0) * JD)) 0 1 at h01
    rw [planarHessian_apply, hD0] at h01
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, hJD00, hJD01, hJD10, hJD11,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h01
    change partialU (partialV (partialV h)) 0 = γ * (α * partialU (partialV Λ₂) 0) at h01
    rw [h01, hh₂_uvv, mul_zero, mul_zero]
  have hh_vvv : partialV (partialV (partialV h)) 0 = 6 := by
    have h11 := congrFun (congrFun (hH_mul.trans (congrArg (γ • ·) hH_comp)) 1) 1
    change planarHessian (partialV h) 0 1 1 =
        (γ • (JDᵀ * planarHessian Λ₂ (D 0) * JD)) 1 1 at h11
    rw [planarHessian_apply, hD0] at h11
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, hJD01, hJD11,
      mul_zero, zero_mul, zero_add, one_mul, mul_one] at h11
    change partialV (partialV (partialV h)) 0 = γ * partialV (partialV Λ₂) 0 at h11
    rw [h11, hh₂_vvv]
    dsimp only [γ]; rw [div_mul_cancel₀ _ hA₀]
  have hh_uuv : partialU (partialU (partialV h)) 0 = 2 * s := by
    have h00 := congrFun (congrFun (hH_mul.trans (congrArg (γ • ·) hH_comp)) 0) 0
    change planarHessian (partialV h) 0 0 0 =
        (γ • (JDᵀ * planarHessian Λ₂ (D 0) * JD)) 0 0 at h00
    rw [planarHessian_apply, hD0] at h00
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, hJD00, hJD10,
      mul_zero, zero_mul, add_zero] at h00
    change partialU (partialU (partialV h)) 0 = γ * (α * B * α) at h00
    have hα2 : α ^ 2 = s * A₀ / (3 * B) := Real.sq_sqrt (le_of_lt hα_arg_pos)
    rw [h00, show α * B * α = α ^ 2 * B by ring, hα2]
    dsimp only [γ]
    field_simp [hA₀, hB_ne]
    ring
  exact ⟨h, hh_c, hh_axis, hΛ_0, hΛ_u0, hΛ_v0, hh_uvv, hh_vvv, hh_uuv,
    haeq₁.trans (haeq₂.trans haeq₃)⟩

/-- **Planar lips jet normalization (standard Lean axioms)**: every smooth planar map germ
satisfying `SatisfiesPlanarLipsCriterionAt g p` is locally $C^\infty$ $\mathcal{A}$-equivalent at
`(p, 0)` to a graph germ `(u, v) ↦ (u, h(u, v))` with `h(u, 0) = 0`, `partialV h 0 = 0`,
`partialU (partialV h) 0 = 0`, `partialV (partialV h) 0 = 0`,
`partialU (partialV (partialV h)) 0 = 0`, `partialV (partialV (partialV h)) 0 = 6`, and
`partialU (partialU (partialV h)) 0 = 2`. -/
theorem isPlanarLips_normalized {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hl : SatisfiesPlanarLipsCriterionAt g p) :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧
      (∀ u : ℝ, h (toLp 2 ![u, 0]) = 0) ∧
      partialV h 0 = 0 ∧
      partialU (partialV h) 0 = 0 ∧
      partialV (partialV h) 0 = 0 ∧
      partialU (partialV (partialV h)) 0 = 0 ∧
      partialV (partialV (partialV h)) 0 = 6 ∧
      partialU (partialU (partialV h)) 0 = 2 ∧
      IsPlanarAEquivAt g (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) p 0 := by
  have hcor : IsPlanarCorankOneAt g p := hl.choose_spec.1
  obtain ⟨h₀, hh₀_c, hh₀_0, hh₀_v0, haeq₀⟩ := exists_corankOne_graph_reduction hg hcor
  obtain ⟨_, hcor₀, hId₀, _⟩ := graph_corankOne_identifier_null hh₀_c hh₀_v0
  have hl₀ : SatisfiesPlanarLipsCriterionAt (fun q : ℝ² ↦ toLp 2 ![q 0, h₀ q]) 0 :=
    haeq₀.symm.satisfiesPlanarLipsCriterionAt hg hl
  obtain ⟨hcrit, hdet⟩ := (satisfiesPlanarLipsCriterionAt_iff_of_identifier hcor₀ hId₀).mp hl₀
  have hvvv : partialV (partialV (partialV h₀)) 0 ≠ 0 := by
    intro h0
    have hΛ₀_c : ContDiffAt ℝ ∞ (partialV h₀) 0 := hh₀_c.partialV (m := ∞) (by simp)
    have hsym := partialU_partialV_eq_partialV_partialU (hΛ₀_c.of_le (by simp))
    have hdet_le : (planarHessian (partialV h₀) 0).det ≤ 0 := by
      rw [planarHessian_det_eq, h0, mul_zero, zero_sub, hsym, ← sq]
      exact neg_nonpos.mpr (sq_nonneg _)
    exact not_le.mpr hdet hdet_le
  obtain ⟨h, hh_c, hh_axis, hv, huv, hvv, huvv, hvvv', huuv, haeq₁⟩ :=
    isPlanarLipsOrBeaks_graph_normalized 1 hh₀_c hh₀_0 hh₀_v0 hcrit
      (by simpa using hdet) hvvv
  exact ⟨h, hh_c, hh_axis, hv, huv, hvv, huvv, hvvv', by simpa using huuv, haeq₀.trans haeq₁⟩

/-- **Planar beaks jet normalization (standard Lean axioms)**: every smooth planar map germ
satisfying `SatisfiesPlanarBeaksCriterionAt g p` is locally $C^\infty$ $\mathcal{A}$-equivalent at
`(p, 0)` to a graph germ `(u, v) ↦ (u, h(u, v))` with `h(u, 0) = 0`, `partialV h 0 = 0`,
`partialU (partialV h) 0 = 0`, `partialV (partialV h) 0 = 0`,
`partialU (partialV (partialV h)) 0 = 0`, `partialV (partialV (partialV h)) 0 = 6`, and
`partialU (partialU (partialV h)) 0 = -2`. -/
theorem isPlanarBeaks_normalized {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hb : SatisfiesPlanarBeaksCriterionAt g p) :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧
      (∀ u : ℝ, h (toLp 2 ![u, 0]) = 0) ∧
      partialV h 0 = 0 ∧
      partialU (partialV h) 0 = 0 ∧
      partialV (partialV h) 0 = 0 ∧
      partialU (partialV (partialV h)) 0 = 0 ∧
      partialV (partialV (partialV h)) 0 = 6 ∧
      partialU (partialU (partialV h)) 0 = -2 ∧
      IsPlanarAEquivAt g (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) p 0 := by
  have hcor : IsPlanarCorankOneAt g p := hb.choose_spec.choose_spec.1
  obtain ⟨h₀, hh₀_c, hh₀_0, hh₀_v0, haeq₀⟩ := exists_corankOne_graph_reduction hg hcor
  obtain ⟨hg₀_c, hcor₀, hId₀, hNull₀⟩ := graph_corankOne_identifier_null hh₀_c hh₀_v0
  have hb₀ : SatisfiesPlanarBeaksCriterionAt (fun q : ℝ² ↦ toLp 2 ![q 0, h₀ q]) 0 :=
    haeq₀.symm.satisfiesPlanarBeaksCriterionAt hg hb
  obtain ⟨hcrit, hdet, h2⟩ :=
    (satisfiesPlanarBeaksCriterionAt_iff_of_identifier_null hcor₀ hId₀ hNull₀).mp hb₀
  have hvvv : partialV (partialV (partialV h₀)) 0 ≠ 0 := by
    simpa [iterDirDeriv_two, dirDeriv_e1] using h2
  obtain ⟨h, hh_c, hh_axis, hv, huv, hvv, huvv, hvvv', huuv, haeq₁⟩ :=
    isPlanarLipsOrBeaks_graph_normalized (-1) hh₀_c hh₀_0 hh₀_v0 hcrit
      (by linarith) hvvv
  exact ⟨h, hh_c, hh_axis, hv, huv, hvv, huvv, hvvv', by simpa using huuv, haeq₀.trans haeq₁⟩

/-! ### 5. Non-vacuity witnesses -/

/-- Non-vacuity witness: `planarCuspModel` satisfies `isPlanarCusp_normalized` at `0`. -/
theorem planarCuspModel_higherSetup_witness :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧
      (∀ u : ℝ, h (toLp 2 ![u, 0]) = 0) ∧
      partialV h 0 = 0 ∧
      partialV (partialV h) 0 = 0 ∧
      partialV (partialV (partialV h)) 0 ≠ 0 ∧
      partialU (partialV h) 0 ≠ 0 ∧
      IsPlanarAEquivAt planarCuspModel (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) 0 0 :=
  isPlanarCusp_normalized contDiff_planarCuspModel.contDiffAt
    satisfiesPlanarCuspCriterionAt_planarCuspModel_zero

/-- Non-vacuity witness: `planarSwallowtailModel` satisfies `isPlanarSwallowtail_normalized` at
`0`. -/
theorem planarSwallowtailModel_higherSetup_witness :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), h (toLp 2 ![u, 0]) = 0 ∧
        partialV h (toLp 2 ![u, 0]) = u) ∧
      partialV (partialV h) 0 = 0 ∧
      partialV (partialV (partialV h)) 0 = 0 ∧
      partialV (partialV (partialV (partialV h))) 0 = 24 ∧
      IsPlanarAEquivAt planarSwallowtailModel (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) 0 0 :=
  isPlanarSwallowtail_normalized contDiff_planarSwallowtailModel.contDiffAt
    satisfiesPlanarSwallowtailCriterionAt_planarSwallowtailModel_zero

/-- Non-vacuity witness: `planarLipsModel` satisfies `isPlanarLips_normalized` at `0`. -/
theorem planarLipsModel_higherSetup_witness :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧
      (∀ u : ℝ, h (toLp 2 ![u, 0]) = 0) ∧
      partialV h 0 = 0 ∧
      partialU (partialV h) 0 = 0 ∧
      partialV (partialV h) 0 = 0 ∧
      partialU (partialV (partialV h)) 0 = 0 ∧
      partialV (partialV (partialV h)) 0 = 6 ∧
      partialU (partialU (partialV h)) 0 = 2 ∧
      IsPlanarAEquivAt planarLipsModel (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) 0 0 :=
  isPlanarLips_normalized contDiff_planarLipsModel.contDiffAt
    satisfiesPlanarLipsCriterionAt_planarLipsModel_zero

/-- Non-vacuity witness: `planarBeaksModel` satisfies `isPlanarBeaks_normalized` at `0`. -/
theorem planarBeaksModel_higherSetup_witness :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧
      (∀ u : ℝ, h (toLp 2 ![u, 0]) = 0) ∧
      partialV h 0 = 0 ∧
      partialU (partialV h) 0 = 0 ∧
      partialV (partialV h) 0 = 0 ∧
      partialU (partialV (partialV h)) 0 = 0 ∧
      partialV (partialV (partialV h)) 0 = 6 ∧
      partialU (partialU (partialV h)) 0 = -2 ∧
      IsPlanarAEquivAt planarBeaksModel (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) 0 0 :=
  isPlanarBeaks_normalized contDiff_planarBeaksModel.contDiffAt
    satisfiesPlanarBeaksCriterionAt_planarBeaksModel_zero

/-- Non-graph witness: the coordinate-swapped cusp `(u, v) ↦ (v^3 + u v, u)` exercises both
coordinate permutation in `exists_corankOne_graph_reduction` and `isPlanarCusp_normalized`. -/
theorem swappedCusp_higherSetup_witness :
    ∃ h : ℝ² → ℝ,
      ContDiffAt ℝ ∞ h 0 ∧
      (∀ u : ℝ, h (toLp 2 ![u, 0]) = 0) ∧
      partialV h 0 = 0 ∧
      partialV (partialV h) 0 = 0 ∧
      partialV (partialV (partialV h)) 0 ≠ 0 ∧
      partialU (partialV h) 0 ≠ 0 ∧
      IsPlanarAEquivAt (fun q : ℝ² ↦ toLp 2 ![q 1 ^ 3 + q 0 * q 1, q 0])
        (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) 0 0 := by
  let g : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 1 ^ 3 + q 0 * q 1, q 0]
  have haeq : IsPlanarAEquivAt g planarCuspModel 0 0 := by
    refine ⟨OpenPartialHomeomorph.refl ℝ², swapEquiv.toHomeomorph.toOpenPartialHomeomorph,
      mem_univ _, rfl, contDiffAt_id, contDiffAt_id,
      mem_univ _, by ext i; fin_cases i <;> simp [g, swapEquiv],
      swapEquiv.contDiff.contDiffAt, swapEquiv.symm.contDiff.contDiffAt, ?_⟩
    refine Eventually.of_forall fun q ↦ ⟨mem_univ _, ?_⟩
    ext i; fin_cases i <;> simp [g, swapEquiv]
  exact isPlanarCusp_normalized (haeq.contDiffAt_left contDiff_planarCuspModel.contDiffAt)
    (haeq.satisfiesPlanarCuspCriterionAt contDiff_planarCuspModel.contDiffAt
      satisfiesPlanarCuspCriterionAt_planarCuspModel_zero)

end

end WaveFront
