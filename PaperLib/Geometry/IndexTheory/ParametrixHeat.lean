/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.FormParametrix

/-!
# Exact Heat Equation for the Middle-Degree Form Parametrix

Defines the middle-degree rough Hodge Laplacian `roughMidLaplacian` on `2k`-forms (`1 ≤ k`) and
proves the exact pointwise heat equation `(∂_t + Δ_x) parametrix C N = parametrixRemainder C N`
on a closed oriented smooth Riemannian `4k`-manifold:
- `TauCeti.roughMidLaplacian`: middle-degree `2k`-form rough Hodge Laplacian `Δ = d* d + d d*`
  together with linearity, locality, Hodge-star commutation, symmetry, nonnegativity, and frame
  Weitzenböck identification.
- `TauCeti.hasDerivAt_parametrix_add_roughMidLaplacian`: exact pointwise heat equation
  `(∂_t + Δ_x) parametrix C N t x y v_y = parametrixRemainder C N t x y v_y` for all `t > 0`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace TauCeti

open PaperLib (NormalFramePatch)

/-! ### 1. Middle-degree rough Hodge Laplacian -/

section RoughMidLaplacian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Rough Hodge Laplacian `Δ = d* d + d d*` on middle-degree `2k`-forms (`1 ≤ k`), avoiding casts
by matching on `k = k' + 1`. -/
def roughMidLaplacian {k : ℕ} (hk : 1 ≤ k) (o : Manifold.Orientation I M (Fin (4 * k)))
    (α : RoughForm I M ℝ (2 * k)) : RoughForm I M ℝ (2 * k) :=
  match k, hk with
  | k' + 1, _ =>
    roughHodgeLaplacian o (p := 2 * k' + 1) (l := 2 * k' + 1) (by omega) α

/-- Definitional unfolding of `roughMidLaplacian` at `k = k' + 1`. -/
theorem roughMidLaplacian_succ {k' : ℕ} (o : Manifold.Orientation I M (Fin (4 * (k' + 1))))
    (α : RoughForm I M ℝ (2 * (k' + 1))) :
    roughMidLaplacian (by omega : 1 ≤ k' + 1) o α =
      roughHodgeLaplacian o (p := 2 * k' + 1) (l := 2 * k' + 1) (by omega) α := by rfl

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

@[simp]
theorem roughMidLaplacian_coe_smoothForm {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (α : SmoothForm I M ℝ (2 * k)) :
    roughMidLaplacian hk o α.1 =
      (SmoothForm.hodgeLaplacian o (by omega : 2 * k + 2 * k = 4 * k) α).1 := by
  cases k with
  | zero => omega
  | succ k' =>
    exact roughHodgeLaplacian_coe_smoothForm o (p := 2 * k' + 1) (l := 2 * k' + 1) (by omega) α

theorem isSmoothForm_roughMidLaplacian {k : ℕ} (hk : 1 ≤ k) {n : ℕ∞}
    (o : Manifold.Orientation I M (Fin (4 * k))) {α : RoughForm I M ℝ (2 * k)}
    (hα : IsSmoothForm I ((n : WithTop ℕ∞) + 2) α) :
    IsSmoothForm I (n : WithTop ℕ∞) (roughMidLaplacian hk o α) := by
  cases k with
  | zero => omega
  | succ k' =>
    exact isSmoothForm_roughHodgeLaplacian (n := n) o
      (p := 2 * k' + 1) (l := 2 * k' + 1) (by omega) hα

theorem roughMidLaplacian_add {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin (4 * k))) {α₁ α₂ : RoughForm I M ℝ (2 * k)}
    (h₁ : IsSmoothForm I 2 α₁) (h₂ : IsSmoothForm I 2 α₂) :
    roughMidLaplacian hk o (α₁ + α₂) =
      roughMidLaplacian hk o α₁ + roughMidLaplacian hk o α₂ := by
  cases k with
  | zero => omega
  | succ k' =>
    exact roughHodgeLaplacian_add o (p := 2 * k' + 1) (l := 2 * k' + 1) (by omega) h₁ h₂

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem roughMidLaplacian_smul {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (c : ℝ) (α : RoughForm I M ℝ (2 * k)) :
    roughMidLaplacian hk o (c • α) = c • roughMidLaplacian hk o α := by
  cases k with
  | zero => omega
  | succ k' =>
    exact roughHodgeLaplacian_smul o (p := 2 * k' + 1) (l := 2 * k' + 1) (by omega) c α

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem roughMidLaplacian_zero {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin (4 * k))) :
    roughMidLaplacian hk o (0 : RoughForm I M ℝ (2 * k)) = 0 := by
  have h := roughMidLaplacian_smul hk o (0 : ℝ) (0 : RoughForm I M ℝ (2 * k))
  simpa using h

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem roughCodifferential_congr_of_eventuallyEq {m p l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hpl : p + 1 + l = m)
    {β₁ β₂ : RoughForm I M ℝ (p + 1)} {x : M} (h : ∀ᶠ z in 𝓝 x, β₁ z = β₂ z) :
    roughCodifferential o hpl β₁ x = roughCodifferential o hpl β₂ x := by
  have hstar : ∀ᶠ z in 𝓝 x,
      RoughForm.hodgeStar o hpl β₁ z = RoughForm.hodgeStar o hpl β₂ z := by
    filter_upwards [h] with y hy
    simp only [RoughForm.hodgeStar_apply, hy]
  have hd : mextDeriv (RoughForm.hodgeStar o hpl β₁) x =
      mextDeriv (RoughForm.hodgeStar o hpl β₂) x :=
    mextDeriv_congr_of_eventuallyEq hstar
  have hinv : ∀ β : RoughForm I M ℝ (p + 1),
      roughCodifferential o hpl β =
        ((-1 : ℝ) ^ (p * (l + 1) + (p + 1))) •
          RoughForm.hodgeStar o (by omega : l + 1 + p = m)
            (mextDeriv (RoughForm.hodgeStar o hpl β)) := fun β ↦ by
    have h1 := congrArg (RoughForm.hodgeStar o (by omega : l + 1 + p = m))
      (hodgeStar_roughCodifferential o hpl (by omega : p + (l + 1) = m) β)
    rw [RoughForm.hodgeStar_hodgeStar, map_smul] at h1
    have h2 := congrArg (fun γ ↦ ((-1 : ℝ) ^ (p * (l + 1))) • γ) h1
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
      smul_smul, ← pow_add] at h2
    exact h2
  rw [hinv β₁, hinv β₂]
  simp only [Pi.smul_apply, RoughForm.hodgeStar_apply, hd]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem roughMidLaplacian_congr_of_eventuallyEq {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin (4 * k))) {α₁ α₂ : RoughForm I M ℝ (2 * k)}
    {x : M} (h : ∀ᶠ z in 𝓝 x, α₁ z = α₂ z) :
    roughMidLaplacian hk o α₁ x = roughMidLaplacian hk o α₂ x := by
  cases k with
  | zero => omega
  | succ k' =>
    have hnhds : ∀ᶠ z in 𝓝 x, ∀ᶠ w in 𝓝 z, α₁ w = α₂ w :=
      eventually_eventually_nhds.mpr h
    have hd : ∀ᶠ z in 𝓝 x, mextDeriv α₁ z = mextDeriv α₂ z := by
      filter_upwards [hnhds] with z hz
      exact mextDeriv_congr_of_eventuallyEq hz
    have hδ : ∀ᶠ z in 𝓝 x,
        roughCodifferential o (p := 2 * k' + 1) (l := 2 * k' + 1 + 1) (by omega) α₁ z =
          roughCodifferential o (p := 2 * k' + 1) (l := 2 * k' + 1 + 1) (by omega) α₂ z := by
      filter_upwards [hnhds] with z hz
      exact roughCodifferential_congr_of_eventuallyEq o _ hz
    have h1 := roughCodifferential_congr_of_eventuallyEq o
      (p := 2 * k' + 1 + 1) (l := 2 * k' + 1) (by omega) hd
    have h2 : mextDeriv (roughCodifferential o (p := 2 * k' + 1) (l := 2 * k' + 1 + 1)
          (by omega) α₁) x =
        mextDeriv (roughCodifferential o (p := 2 * k' + 1) (l := 2 * k' + 1 + 1)
          (by omega) α₂) x :=
      mextDeriv_congr_of_eventuallyEq hδ
    dsimp only [roughMidLaplacian]
    rw [roughHodgeLaplacian_def, roughHodgeLaplacian_def, Pi.add_apply, Pi.add_apply, h1, h2]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem roughMidLaplacian_eq_zero_of_eventuallyEq_zero {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin (4 * k))) {α : RoughForm I M ℝ (2 * k)}
    {x : M} (h : ∀ᶠ z in 𝓝 x, α z = 0) :
    roughMidLaplacian hk o α x = 0 := by
  have h' : ∀ᶠ z in 𝓝 x, α z = (0 : RoughForm I M ℝ (2 * k)) z := h
  rw [roughMidLaplacian_congr_of_eventuallyEq hk o h', roughMidLaplacian_zero]; rfl

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem hodgeStar_roughMidLaplacian {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (α : RoughForm I M ℝ (2 * k)) :
    RoughForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) (roughMidLaplacian hk o α) =
      roughMidLaplacian hk o (RoughForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α) := by
  cases k with
  | zero => omega
  | succ k' =>
    simpa [roughMidLaplacian] using hodgeStar_roughHodgeLaplacian hk o α

theorem integral_inner_roughMidLaplacian_comm [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} (hk : 1 ≤ k) (o : Manifold.Orientation I M (Fin (4 * k)))
    {α β : RoughForm I M ℝ (2 * k)} (hα : IsSmoothForm I 2 α) (hβ : IsSmoothForm I 2 β) :
    ∫ x, alternatingFormInner (TangentSpace I x) (2 * k)
        (roughMidLaplacian hk o α x) (β x) ∂riemannianVolume I M =
      ∫ x, alternatingFormInner (TangentSpace I x) (2 * k)
        (α x) (roughMidLaplacian hk o β x) ∂riemannianVolume I M := by
  cases k with
  | zero => omega
  | succ k' =>
    exact integral_inner_roughHodgeLaplacian_comm o
      (p := 2 * k' + 1) (l := 2 * k' + 1) (by omega) hα hβ

theorem integral_inner_roughMidLaplacian_self_nonneg [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} (hk : 1 ≤ k) (o : Manifold.Orientation I M (Fin (4 * k)))
    {α : RoughForm I M ℝ (2 * k)} (hα : IsSmoothForm I 2 α) :
    0 ≤ ∫ x, alternatingFormInner (TangentSpace I x) (2 * k)
        (roughMidLaplacian hk o α x) (α x) ∂riemannianVolume I M := by
  cases k with
  | zero => omega
  | succ k' =>
    exact integral_inner_roughHodgeLaplacian_self_nonneg o
      (p := 2 * k' + 1) (l := 2 * k' + 1) (by omega) hα

theorem formToExtFrame_roughMidLaplacian [T2Space M] {k : ℕ} (hk : 1 ≤ k)
    {U : Set M} (hU : IsOpen U) (o : Manifold.Orientation I M (Fin (4 * k)))
    {F : Fin (4 * k) → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    (hvol : ∀ (x : M) (hx : x ∈ U),
      riemannianVolumeForm o x (frameOrthonormalBasis hF horth hx) = 1)
    {α : RoughForm I M ℝ (2 * k)} (hα : IsSmoothForm I ∞ α) {x : M} (hx : x ∈ U) :
    formToExtFrame F (2 * k) (roughMidLaplacian hk o α) x =
      frameHodgeLaplacian F (formToExtFrame F (2 * k) α) x := by
  let αs : SmoothForm I M ℝ (2 * k) := ⟨α, hα.mem_smoothBundleForms⟩
  have h1 : roughMidLaplacian hk o α =
      (SmoothForm.hodgeLaplacian o (by omega : 2 * k + 2 * k = 4 * k) αs).1 :=
    roughMidLaplacian_coe_smoothForm hk o αs
  rw [h1]
  exact formToExtFrame_hodgeLaplacian hU o hF horth hvol (by omega : 2 * k + 2 * k = 4 * k) αs hx

end RoughMidLaplacian

/-! ### 2. Exact heat equation `(∂_t + Δ_x) k_N = r_N` -/

section HeatEquation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

private theorem frameHodgeLaplacian_congr {n : ℕ}
    (F : Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x)
    {f g : M → ExteriorSpace n} {x : M} (h : f =ᶠ[𝓝 x] g) :
    frameHodgeLaplacian F f x = frameHodgeLaplacian F g x := by
  have hnhds : ∀ᶠ z in 𝓝 x, f =ᶠ[𝓝 z] g := eventually_eventually_nhds.mpr h
  have hcov : ∀ j : Fin n, frameExtCovDeriv F j f =ᶠ[𝓝 x] frameExtCovDeriv F j g :=
    fun j ↦ by
      filter_upwards [hnhds] with z hz
      exact frameExtCovDeriv_congr F j hz
  have hcov2 : ∀ i : Fin n, frameExtCovDeriv₂ F i i f x = frameExtCovDeriv₂ F i i g x :=
    fun i ↦ by
      rw [frameExtCovDeriv₂_def, frameExtCovDeriv₂_def, frameExtCovDeriv_congr F i (hcov i)]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [(hcov p).self_of_nhds]
  have hsum : ∑ i : Fin n, frameExtCovDeriv₂ F i i f x =
      ∑ i : Fin n, frameExtCovDeriv₂ F i i g x := Finset.sum_congr rfl fun i _ ↦ hcov2 i
  rw [frameHodgeLaplacian_def, frameHodgeLaplacian_def, frameRoughLaplacian_def,
    frameRoughLaplacian_def, h.self_of_nhds, hsum]

private theorem frameHodgeLaplacian_const_smul {n : ℕ} {U : Set M} (hU : IsOpen U)
    {F : Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ F U)
    {f : M → ExteriorSpace n} (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace n) ∞ f U)
    (c : ℝ) {x : M} (hx : x ∈ U) :
    frameHodgeLaplacian F (fun z ↦ c • f z) x = c • frameHodgeLaplacian F f x := by
  have hcov : ∀ j : Fin n, frameExtCovDeriv F j (fun z ↦ c • f z) =ᶠ[𝓝 x]
      fun z ↦ c • frameExtCovDeriv F j f z := fun j ↦ by
    filter_upwards [hU.mem_nhds hx] with z hz
    have hfmd := (hf.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
    rw [frameExtCovDeriv_smul F j ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp)) hfmd,
      mvfderiv_const, zero_apply, zero_smul, zero_add]
  have hcov2 : ∀ i : Fin n, frameExtCovDeriv₂ F i i (fun z ↦ c • f z) x =
      c • frameExtCovDeriv₂ F i i f x := fun i ↦ by
    have hdf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace n)
        (frameExtCovDeriv F i f) x :=
      ((contMDiffOn_frameExtCovDeriv hU hF hf i).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    rw [frameExtCovDeriv₂_def, frameExtCovDeriv₂_def, frameExtCovDeriv_congr F i (hcov i),
      frameExtCovDeriv_smul F i ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp)) hdf,
      mvfderiv_const, zero_apply, zero_smul, zero_add]
    simp_rw [(hcov _).self_of_nhds, smul_sub, Finset.smul_sum, smul_comm c]
  rw [frameHodgeLaplacian_def, frameHodgeLaplacian_def, frameRoughLaplacian_def,
    frameRoughLaplacian_def]
  simp_rw [hcov2, ← Finset.smul_sum, ← smul_neg, map_smul, smul_add, smul_comm c,
    Finset.smul_sum, smul_comm c]

private theorem frameHodgeLaplacian_add {n : ℕ} {U : Set M} (hU : IsOpen U)
    {F : Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ F U)
    {f₁ f₂ : M → ExteriorSpace n}
    (hf₁ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace n) ∞ f₁ U)
    (hf₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace n) ∞ f₂ U)
    {x : M} (hx : x ∈ U) :
    frameHodgeLaplacian F (fun z ↦ f₁ z + f₂ z) x =
      frameHodgeLaplacian F f₁ x + frameHodgeLaplacian F f₂ x := by
  have hcov : ∀ j : Fin n, frameExtCovDeriv F j (fun z ↦ f₁ z + f₂ z) =ᶠ[𝓝 x]
      fun z ↦ frameExtCovDeriv F j f₁ z + frameExtCovDeriv F j f₂ z := fun j ↦ by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact frameExtCovDeriv_add F j
      ((hf₁.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
      ((hf₂.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
  have hcov2 : ∀ i : Fin n, frameExtCovDeriv₂ F i i (fun z ↦ f₁ z + f₂ z) x =
      frameExtCovDeriv₂ F i i f₁ x + frameExtCovDeriv₂ F i i f₂ x := fun i ↦ by
    have hd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace n)
        (frameExtCovDeriv F i f₁) x :=
      ((contMDiffOn_frameExtCovDeriv hU hF hf₁ i).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace n)
        (frameExtCovDeriv F i f₂) x :=
      ((contMDiffOn_frameExtCovDeriv hU hF hf₂ i).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    rw [frameExtCovDeriv₂_def, frameExtCovDeriv₂_def, frameExtCovDeriv₂_def,
      frameExtCovDeriv_congr F i (hcov i), frameExtCovDeriv_add F i hd1 hd2]
    simp_rw [(hcov _).self_of_nhds, smul_add, Finset.sum_add_distrib]
    abel
  rw [frameHodgeLaplacian_def, frameHodgeLaplacian_def, frameHodgeLaplacian_def,
    frameRoughLaplacian_def, frameRoughLaplacian_def, frameRoughLaplacian_def]
  simp_rw [hcov2, Finset.sum_add_distrib, neg_add, smul_add, map_add, smul_add,
    Finset.sum_add_distrib, smul_add]
  abel

private theorem normalConjLaplacian_congr {n : ℕ} {p : M} {U : Set (TangentSpace 𝓘(ℝ, E) p)}
    (h : IsNormalDomain 𝓘(ℝ, E) M p U)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) p))
    {u₁ u₂ : TangentSpace 𝓘(ℝ, E) p → ExteriorSpace n}
    {v : TangentSpace 𝓘(ℝ, E) p} (hv : v ∈ U) (heq : u₁ =ᶠ[𝓝 v] u₂) :
    normalConjLaplacian h b u₁ v = normalConjLaplacian h b u₂ v := by
  rw [normalConjLaplacian_def, normalConjLaplacian_def]
  congr 1
  refine frameHodgeLaplacian_congr _ ?_
  have hcont : ContinuousAt (riemannianLog 𝓘(ℝ, E) M p U) (riemannianExp 𝓘(ℝ, E) M p v) :=
    (h.contMDiffOn_riemannianLog.continuousOn.continuousAt
      (h.isOpen_image.mem_nhds (mem_image_of_mem _ hv)))
  rw [← h.riemannianLog_riemannianExp hv] at heq
  filter_upwards [hcont.eventually heq] with q hq
  rw [hq]

private theorem normalConjLaplacian_const_smul {n : ℕ} {p : M}
    {U : Set (TangentSpace 𝓘(ℝ, E) p)} (h : IsNormalDomain 𝓘(ℝ, E) M p U)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) p))
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hsub : Metric.ball (0 : TangentSpace 𝓘(ℝ, E) p) r₁ ⊆ U)
    (hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ (radialParallelFrame h b)
      (riemannianExp 𝓘(ℝ, E) M p '' Metric.ball 0 r₁))
    {u : TangentSpace 𝓘(ℝ, E) p → ExteriorSpace n}
    (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 r₁)) (c : ℝ)
    {v : TangentSpace 𝓘(ℝ, E) p} (hv : v ∈ Metric.ball 0 r₁) :
    normalConjLaplacian h b (fun z ↦ c • u z) v = c • normalConjLaplacian h b u v := by
  let V := riemannianExp 𝓘(ℝ, E) M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  have hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (normalVolInvSqrt p U b) V :=
    (contMDiffOn_normalVolInvSqrt h b).mono (image_mono hsub)
  have hmaps : MapsTo (riemannianLog 𝓘(ℝ, E) M p U) V (Metric.ball 0 r₁) := fun q hq ↦ by
    rcases hq with ⟨z, hz, rfl⟩
    rwa [h.riemannianLog_riemannianExp (hsub hz)]
  have huV : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace n) ∞
      (fun q ↦ normalVolInvSqrt p U b q • u (riemannianLog 𝓘(ℝ, E) M p U q)) V :=
    hψ.smul ((contMDiffOn_iff_contDiffOn.mpr hu).comp
      (h.contMDiffOn_riemannianLog.mono (image_mono hsub)) hmaps)
  rw [normalConjLaplacian_def, normalConjLaplacian_def]
  have hEq :
      (fun q ↦ normalVolInvSqrt p U b q • (c • u (riemannianLog 𝓘(ℝ, E) M p U q))) =
        fun q ↦ c • (normalVolInvSqrt p U b q • u (riemannianLog 𝓘(ℝ, E) M p U q)) :=
    funext fun q ↦ smul_comm _ _ _
  rw [hEq, frameHodgeLaplacian_const_smul hVopen hF huV c (mem_image_of_mem _ hv), smul_comm]

private theorem normalConjLaplacian_add {n : ℕ} {p : M}
    {U : Set (TangentSpace 𝓘(ℝ, E) p)} (h : IsNormalDomain 𝓘(ℝ, E) M p U)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) p))
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hsub : Metric.ball (0 : TangentSpace 𝓘(ℝ, E) p) r₁ ⊆ U)
    (hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ (radialParallelFrame h b)
      (riemannianExp 𝓘(ℝ, E) M p '' Metric.ball 0 r₁))
    {u₁ u₂ : TangentSpace 𝓘(ℝ, E) p → ExteriorSpace n}
    (hu₁ : ContDiffOn ℝ ∞ u₁ (Metric.ball 0 r₁))
    (hu₂ : ContDiffOn ℝ ∞ u₂ (Metric.ball 0 r₁))
    {v : TangentSpace 𝓘(ℝ, E) p} (hv : v ∈ Metric.ball 0 r₁) :
    normalConjLaplacian h b (fun z ↦ u₁ z + u₂ z) v =
      normalConjLaplacian h b u₁ v + normalConjLaplacian h b u₂ v := by
  let V := riemannianExp 𝓘(ℝ, E) M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  have hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (normalVolInvSqrt p U b) V :=
    (contMDiffOn_normalVolInvSqrt h b).mono (image_mono hsub)
  have hmaps : MapsTo (riemannianLog 𝓘(ℝ, E) M p U) V (Metric.ball 0 r₁) := fun q hq ↦ by
    rcases hq with ⟨z, hz, rfl⟩
    rwa [h.riemannianLog_riemannianExp (hsub hz)]
  have hf₁ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace n) ∞
      (fun q ↦ normalVolInvSqrt p U b q • u₁ (riemannianLog 𝓘(ℝ, E) M p U q)) V :=
    hψ.smul ((contMDiffOn_iff_contDiffOn.mpr hu₁).comp
      (h.contMDiffOn_riemannianLog.mono (image_mono hsub)) hmaps)
  have hf₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace n) ∞
      (fun q ↦ normalVolInvSqrt p U b q • u₂ (riemannianLog 𝓘(ℝ, E) M p U q)) V :=
    hψ.smul ((contMDiffOn_iff_contDiffOn.mpr hu₂).comp
      (h.contMDiffOn_riemannianLog.mono (image_mono hsub)) hmaps)
  rw [normalConjLaplacian_def, normalConjLaplacian_def, normalConjLaplacian_def]
  have hEq : (fun q ↦ normalVolInvSqrt p U b q •
        (u₁ (riemannianLog 𝓘(ℝ, E) M p U q) + u₂ (riemannianLog 𝓘(ℝ, E) M p U q))) =
      fun q ↦ normalVolInvSqrt p U b q • u₁ (riemannianLog 𝓘(ℝ, E) M p U q) +
        normalVolInvSqrt p U b q • u₂ (riemannianLog 𝓘(ℝ, E) M p U q) :=
    funext fun q ↦ smul_add _ _ _
  rw [hEq, frameHodgeLaplacian_add hVopen hF hf₁ hf₂ (mem_image_of_mem _ hv), smul_add]

private theorem normalConjLaplacian_sum {ι : Type*} {n : ℕ} {p : M}
    {U : Set (TangentSpace 𝓘(ℝ, E) p)} (h : IsNormalDomain 𝓘(ℝ, E) M p U)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) p))
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hsub : Metric.ball (0 : TangentSpace 𝓘(ℝ, E) p) r₁ ⊆ U)
    (hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ (radialParallelFrame h b)
      (riemannianExp 𝓘(ℝ, E) M p '' Metric.ball 0 r₁))
    (s : Finset ι) (u : ι → TangentSpace 𝓘(ℝ, E) p → ExteriorSpace n)
    (hu : ∀ j ∈ s, ContDiffOn ℝ ∞ (u j) (Metric.ball 0 r₁))
    {v : TangentSpace 𝓘(ℝ, E) p} (hv : v ∈ Metric.ball 0 r₁) :
    normalConjLaplacian h b (fun z ↦ ∑ j ∈ s, u j z) v =
      ∑ j ∈ s, normalConjLaplacian h b (u j) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := normalConjLaplacian_const_smul h b hr₁ hsub hF
      (contDiffOn_const (c := (0 : ExteriorSpace n))) 0 hv
    simpa using h0
  | insert a s ha ih =>
    have hEq : (fun z ↦ ∑ j ∈ insert a s, u j z) = fun z ↦ u a z + ∑ j ∈ s, u j z :=
      funext fun z ↦ Finset.sum_insert ha
    have hsum_cd : ContDiffOn ℝ ∞ (fun z ↦ ∑ j ∈ s, u j z) (Metric.ball 0 r₁) :=
      ContDiffOn.sum fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    rw [hEq, Finset.sum_insert ha,
      normalConjLaplacian_add h b hr₁ hsub hF (hu a (Finset.mem_insert_self a s)) hsum_cd hv,
      ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)]

/-- **Exact heat equation for each local parametrix term**:
`(∂_t + Δ_x) parametrixTerm C i N t x y v_y = parametrixRemainderTerm C i N t x y v_y` for all
`t > 0`, `x, y : M`, and `v_y`. -/
theorem hasDerivAt_parametrixTerm_add_roughMidLaplacian [CompactSpace M] {k : ℕ} (hk : 1 ≤ k)
    {hdim : Module.finrank ℝ E = 4 * k} {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    {t : ℝ} (ht : 0 < t) (x y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    ∃ dt : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ,
      HasDerivAt (fun s ↦ parametrixTerm C i N s x y v_y) dt t ∧
      dt + roughMidLaplacian hk o (fun z ↦ parametrixTerm C i N t z y v_y) x =
        parametrixRemainderTerm C i N t x y v_y := by
  classical
  by_cases hmem : (x, y) ∈ C.paramSupport i
  · let P := C.patch i
    have hdom : (y, x) ∈ P.dom := C.paramSupport_subset_swap_dom i hmem
    have hy : y ∈ P.baseSet := ((P.mem_dom_iff (y, x)).mp hdom).1
    let h := P.normalDomain y hy
    let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
    let U : Set (TangentSpace 𝓘(ℝ, E) y) := Metric.ball 0 P.radius
    let V : Set M := riemannianExp 𝓘(ℝ, E) M y '' U
    let F := radialParallelFrame h e_y
    have hF : IsLocalFrameOn 𝓘(ℝ, E) E ∞ F V := P.isLocalFrameOn_radialParallelFrame hy
    have horth : ∀ z ∈ V, Orthonormal ℝ (fun a ↦ F a z) :=
      fun z hz ↦ orthonormal_radialParallelFrame h e_y hz
    have hVopen : IsOpen V := h.isOpen_image
    rcases ((P.mem_dom_iff (y, x)).mp hdom).2 with ⟨v, hv, hxv⟩
    change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
    have hxV : x ∈ V := hxv ▸ mem_image_of_mem _ hv
    let e_rad := frameOrthonormalBasis hF horth hxV
    have hvol : ∀ (z : M) (hz : z ∈ V),
        riemannianVolumeForm o z (frameOrthonormalBasis hF horth hz) = 1 := fun z hz ↦
      riemannianVolumeForm_radialParallelFrame_eq_one h o e_y
        (P.posOriented_frameBasisAt (P.baseSet_subset_frameSet hy))
        P.radius_pos Subset.rfl hF hz
    let w₀ : ExteriorSpace (4 * k) := formToExt e_y (2 * k) v_y
    let χ_v : TangentSpace 𝓘(ℝ, E) y → ℝ := fun z ↦ C.cutoff i (e_y.repr z)
    let S : ℕ → TangentSpace 𝓘(ℝ, E) y → ExteriorSpace (4 * k) :=
      fun m z ↦ transportCoeff h e_y m z w₀
    let u : ℝ → TangentSpace 𝓘(ℝ, E) y → ExteriorSpace (4 * k) :=
      fun s z ↦ χ_v z • ∑ m ∈ Finset.range (N + 1), (s ^ m) • S m z
    have hχ_cd : ContDiff ℝ ∞ χ_v := (C.cutoff i).contDiff.comp e_y.repr.contDiff
    have hS_cd : ∀ m : ℕ, ContDiffOn ℝ ∞ (S m) U := fun m ↦
      (contDiffOn_transportCoeff h e_y P.radius_pos Subset.rfl hF m).clm_apply contDiffOn_const
    have hu_space : ContDiffOn ℝ ∞ (u t) U :=
      hχ_cd.contDiffOn.smul (ContDiffOn.sum fun m _ ↦
        (contDiffOn_const (c := t ^ m)).smul (hS_cd m))
    -- Pure-degree property of `u s z`, so `extDegProj` acts as identity on `u s z`.
    have hu_deg : ∀ s : ℝ, ∀ z ∈ U, extDegProj (4 * k) (2 * k) (u s z) = u s z := by
      intro s z hz
      have hSm_deg : ∀ m : ℕ, extDegProj (4 * k) (2 * k) (S m z) = S m z := fun m ↦ by
        have hzero : ∀ T : Finset (Fin (4 * k)), T.card ≠ 2 * k → S m z T = 0 := fun T hT ↦ by
          have hw₀ : w₀ = ∑ R : Finset (Fin (4 * k)), w₀ R • extBasis R := by
            ext A; simp_rw [← inner_extBasis_left, inner_sum, real_inner_smul_right, inner_extBasis]
            rw [Finset.sum_eq_single A (fun R _ hne ↦ by simp [hne.symm])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            simp
          rw [← inner_extBasis_left]
          change ⟪extBasis T, transportCoeff h e_y m z w₀⟫_ℝ = 0
          rw [hw₀, map_sum, inner_sum]
          refine Finset.sum_eq_zero fun R _ ↦ ?_
          rw [map_smul, real_inner_smul_right]
          by_cases hR : R.card = 2 * k
          · rw [transportCoeff_preserves_degree h e_y P.radius_pos Subset.rfl hF m z hz R T
              (by omega), mul_zero]
          · have hzR : w₀ R = 0 := by
              simp only [w₀, formToExt_apply_coord, dite_eq_right_iff]
              intro hc; exact False.elim (hR hc)
            rw [hzR, zero_mul]
        have hexp : S m z = ∑ T : Finset (Fin (4 * k)), S m z T • extBasis T := by
          ext A; simp_rw [← inner_extBasis_left, inner_sum, real_inner_smul_right, inner_extBasis]
          rw [Finset.sum_eq_single A (fun R _ hne ↦ by simp [hne.symm])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
        conv_lhs => rw [hexp]
        conv_rhs => rw [hexp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [map_smul, extDegProj_apply_extBasis]
        split_ifs with hT
        · rfl
        · simp [hzero T hT]
      simp only [u, map_smul, map_sum, hSm_deg]
    -- Time derivative `u'` of `s ↦ u s v` at `t`.
    let u' : ExteriorSpace (4 * k) :=
      χ_v v • ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) • (t ^ m) • S (m + 1) v
    have hu_time : HasDerivAt (fun s ↦ u s v) u' t := by
      have hsum : HasDerivAt (fun s : ℝ ↦ ∑ m ∈ Finset.range (N + 1), (s ^ m) • S m v)
          (∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) • (t ^ m) • S (m + 1) v) t := by
        have h1 := HasDerivAt.fun_sum (u := Finset.range (N + 1))
          (A := fun m s ↦ (s ^ m) • S m v)
          (A' := fun m ↦ ((m : ℝ) * t ^ (m - 1)) • S m v)
          fun m _ ↦ (hasDerivAt_pow m t).smul_const (S m v)
        refine h1.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_smul]
      exact hsum.const_smul (χ_v v)
    -- Apply `frameHodgeLaplacian_gaussian_mul` at `v`!
    obtain ⟨hdt_ext, hpde_ext⟩ := frameHodgeLaplacian_gaussian_mul h e_y P.radius_pos Subset.rfl
      hF ht hv hu_space hu_time
    rw [hxv] at hdt_ext hpde_ext
    set dt_ext : ExteriorSpace (4 * k) :=
      (normalHeatGaussian k y U t x *
          (-(2 * (k : ℝ)) / t + normalDistSq y U x / (4 * t ^ 2))) •
        (normalVolInvSqrt y U e_y x • u t v) +
      normalHeatGaussian k y U t x • (normalVolInvSqrt y U e_y x • u')
    -- Relate `formToExtFrame F (2 * k) (parametrixTerm ...)` to `normalHeatGaussian * u`.
    have hframe_eq : ∀ s : ℝ, 0 < s → ∀ z ∈ V,
        formToExtFrame F (2 * k) (fun z' ↦ parametrixTerm C i N s z' y v_y) z =
          C.pou i y • (normalHeatGaussian k y U s z • normalVolInvSqrt y U e_y z •
            u s (riemannianLog 𝓘(ℝ, E) M y U z)) := by
      intro s hs z hz
      have hdom_z : (y, z) ∈ P.dom := by
        rcases hz with ⟨vz, hvz, rfl⟩
        exact (P.mem_dom_iff (y, riemannianExp 𝓘(ℝ, E) M y vz)).mpr ⟨hy, vz, hvz, rfl⟩
      have hrad := parametrixTerm_eq_radial C i N hs hdom_z
      dsimp only at hrad
      rw [formToExtFrame_eq_formToExt hF horth (2 * k) _ hz, hrad]
      have hrlog_mem : riemannianLog 𝓘(ℝ, E) M y U z ∈ U := by
        rcases hz with ⟨vz, hvz, rfl⟩
        rwa [h.riemannianLog_riemannianExp hvz]
      have hlog_eq : (C.patch i).logMap (y, z) = e_y.repr (riemannianLog 𝓘(ℝ, E) M y U z) := by
        rcases hz with ⟨vz, hvz, rfl⟩
        rw [h.riemannianLog_riemannianExp hvz, P.logMap_eq y hy vz hvz]
        ext a
        rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
          frameOrthonormalBasis_apply, NormalFramePatch.frameBasisAt_apply]
      rw [smul_apply, map_smul, extEndToFormKernel_apply, formToExt_extToForm, hlog_eq]
      have hu_app : (C.cutoff i (e_y.repr (riemannianLog 𝓘(ℝ, E) M y U z)) •
          ∑ m ∈ Finset.range (N + 1),
            (s ^ m) • transportCoeff h e_y m (riemannianLog 𝓘(ℝ, E) M y U z)) w₀ =
          u s (riemannianLog 𝓘(ℝ, E) M y U z) := by
        simp only [u, χ_v, S, smul_apply, Finset.sum_apply, FunLike.coe_sum]
      rw [hu_app, hu_deg s _ hrlog_mem]
      dsimp only [u, U, e_y, P]
      simp only [smul_smul, mul_assoc]
    -- Compute `u' + t⁻¹ • fderiv ℝ (u t) v v + normalConjLaplacian h e_y (u t) v`.
    have hfd_u : fderiv ℝ (u t) v v =
        fderiv ℝ χ_v v v • (∑ m ∈ Finset.range (N + 1), (t ^ m) • S m v) +
        χ_v v • ∑ m ∈ Finset.range N, (t ^ (m + 1)) • fderiv ℝ (S (m + 1)) v v := by
      have hχd : HasFDerivAt χ_v (fderiv ℝ χ_v v) v :=
        (hχ_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hSmd : ∀ m : ℕ, HasFDerivAt (S m) (fderiv ℝ (S m) v) v := fun m ↦
        (((hS_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt
          (by simp)).hasFDerivAt
      have hsumd : HasFDerivAt (fun z ↦ ∑ m ∈ Finset.range (N + 1), (t ^ m) • S m z)
          (∑ m ∈ Finset.range (N + 1), (t ^ m) • fderiv ℝ (S m) v) v :=
        HasFDerivAt.fun_sum fun m _ ↦ (hSmd m).const_smul (t ^ m)
      have hprod := hχd.smul hsumd
      rw [show u t = χ_v • fun z ↦ ∑ m ∈ Finset.range (N + 1), (t ^ m) • S m z from rfl,
        hprod.fderiv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, FunLike.coe_sum, Finset.sum_apply]
      rw [add_comm]
      congr 1; congr 1
      rw [Finset.sum_range_succ']
      have hS0 : fderiv ℝ (S 0) v = 0 := by
        have hEq : S 0 = fun _ ↦ w₀ := funext fun z ↦ by simp [S]
        simp [hEq]
      simp [hS0]
    have ht_inv_fd : t⁻¹ • fderiv ℝ (u t) v v =
        (t⁻¹ * fderiv ℝ χ_v v v) • (∑ m ∈ Finset.range (N + 1), (t ^ m) • S m v) +
        χ_v v • ∑ m ∈ Finset.range N, (t ^ m) • fderiv ℝ (S (m + 1)) v v := by
      rw [hfd_u, smul_add, smul_smul, smul_comm t⁻¹ (χ_v v)]
      congr 2
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_smul, pow_succ', ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    have hL_u : normalConjLaplacian h e_y (u t) v =
        χ_v v • ∑ m ∈ Finset.range N, (t ^ m) • normalConjLaplacian h e_y (S m) v +
        (t ^ N * χ_v v) • normalConjLaplacian h e_y (S N) v +
        ∑ m ∈ Finset.range (N + 1), (t ^ m) •
          (normalConjLaplacian h e_y (fun z ↦ χ_v z • S m z) v -
            χ_v v • normalConjLaplacian h e_y (S m) v) := by
      have hu_rew :
          u t = fun z ↦ ∑ m ∈ Finset.range (N + 1), (t ^ m) • (χ_v z • S m z) :=
        funext fun z ↦ by
          simp only [u, Finset.smul_sum, smul_comm (χ_v z)]
      have hcd_m : ∀ m ∈ Finset.range (N + 1),
          ContDiffOn ℝ ∞ (fun z ↦ (t ^ m) • (χ_v z • S m z)) U := fun m _ ↦
        (contDiffOn_const (c := t ^ m)).smul (hχ_cd.contDiffOn.smul (hS_cd m))
      rw [hu_rew, normalConjLaplacian_sum h e_y P.radius_pos Subset.rfl hF (Finset.range (N + 1))
        (fun m z ↦ (t ^ m) • (χ_v z • S m z)) hcd_m hv]
      have hlin : ∀ m ∈ Finset.range (N + 1),
          normalConjLaplacian h e_y (fun z ↦ (t ^ m) • (χ_v z • S m z)) v =
            (t ^ m) • normalConjLaplacian h e_y (fun z ↦ χ_v z • S m z) v := fun m _ ↦
        normalConjLaplacian_const_smul h e_y P.radius_pos Subset.rfl hF
          (hχ_cd.contDiffOn.smul (hS_cd m)) (t ^ m) hv
      rw [Finset.sum_congr rfl hlin]
      have hsplit : ∑ m ∈ Finset.range (N + 1),
            (t ^ m) • normalConjLaplacian h e_y (fun z ↦ χ_v z • S m z) v =
          ∑ m ∈ Finset.range (N + 1),
            ((t ^ m) • (χ_v v • normalConjLaplacian h e_y (S m) v) +
              (t ^ m) • (normalConjLaplacian h e_y (fun z ↦ χ_v z • S m z) v -
                χ_v v • normalConjLaplacian h e_y (S m) v)) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [← smul_add, add_sub_cancel]
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_range_succ]
      simp only [Finset.smul_sum, smul_comm (χ_v v), smul_smul]
    have htele : ∀ m ∈ Finset.range N,
        ((m + 1 : ℕ) : ℝ) • S (m + 1) v + fderiv ℝ (S (m + 1)) v v +
          normalConjLaplacian h e_y (S m) v = 0 := fun m _ ↦ by
      have hpde := transportCoeff_pde h e_y P.radius_pos Subset.rfl hF m hv
      have hT_cd := contDiffOn_transportCoeff h e_y P.radius_pos Subset.rfl hF (m + 1)
      have hT_diff : DifferentiableAt ℝ (transportCoeff h e_y (m + 1)) v :=
        (hT_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
      have hfd_S : fderiv ℝ (S (m + 1)) v v =
          (fderiv ℝ (transportCoeff h e_y (m + 1)) v v) w₀ := by
        let ev : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
            ExteriorSpace (4 * k) :=
          ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) w₀
        have hev : S (m + 1) = ev ∘ transportCoeff h e_y (m + 1) := rfl
        rw [hev, (ev.hasFDerivAt.comp v hT_diff.hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply]
        rfl
      have hL_S : normalConjLaplacian h e_y (S m) v =
          normalConjLaplacianEnd h e_y (transportCoeff h e_y m) v w₀ :=
        (normalConjLaplacianEnd_apply h e_y P.radius_pos Subset.rfl hF
          (contDiffOn_transportCoeff h e_y P.radius_pos Subset.rfl hF m) hv w₀).symm
      have happ := congrArg
        (fun T : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) ↦ T w₀) hpde
      simp only [add_apply, smul_apply, neg_apply] at happ
      rw [hfd_S, hL_S]
      change ((m + 1 : ℕ) : ℝ) • transportCoeff h e_y (m + 1) v w₀ +
        (fderiv ℝ (transportCoeff h e_y (m + 1)) v v) w₀ +
        normalConjLaplacianEnd h e_y (transportCoeff h e_y m) v w₀ = 0
      rw [happ, neg_add_cancel]
    -- Identify the surviving remainder with `localRemainderPoly C i N t (P.chartToV y, ξ) w₀`.
    let ξ : EuclideanSpace ℝ (Fin (4 * k)) := e_y.repr v
    have hξ : ξ ∈ Metric.ball 0 P.radius := by
      rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [U, Metric.mem_ball, dist_zero_right] using hv
    have hrem_poly :
        u' + t⁻¹ • fderiv ℝ (u t) v v + normalConjLaplacian h e_y (u t) v =
          localRemainderPoly C i N t (P.chartToV y, ξ) w₀ := by
      have hcancel : u' + t⁻¹ • fderiv ℝ (u t) v v + normalConjLaplacian h e_y (u t) v =
          (t ^ N * χ_v v) • normalConjLaplacian h e_y (S N) v +
          (t⁻¹ * fderiv ℝ χ_v v v) • (∑ m ∈ Finset.range (N + 1), (t ^ m) • S m v) +
          ∑ m ∈ Finset.range (N + 1), (t ^ m) •
            (normalConjLaplacian h e_y (fun z ↦ χ_v z • S m z) v -
              χ_v v • normalConjLaplacian h e_y (S m) v) := by
        rw [ht_inv_fd, hL_u]
        have hzero :
            χ_v v • ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) • (t ^ m) • S (m + 1) v +
              χ_v v • ∑ m ∈ Finset.range N, (t ^ m) • fderiv ℝ (S (m + 1)) v v +
              χ_v v • ∑ m ∈ Finset.range N, (t ^ m) • normalConjLaplacian h e_y (S m) v =
              0 := by
          rw [← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          have h0 : ∑ m ∈ Finset.range N,
              (((m + 1 : ℕ) : ℝ) • (t ^ m) • S (m + 1) v +
                (t ^ m) • fderiv ℝ (S (m + 1)) v v +
                (t ^ m) • normalConjLaplacian h e_y (S m) v) = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by
              rw [smul_comm ((m + 1 : ℕ) : ℝ) (t ^ m), ← smul_add, ← smul_add, htele m hm,
                smul_zero]
          rw [h0, smul_zero]
        have hu'_def : u' = χ_v v • ∑ m ∈ Finset.range N,
            ((m + 1 : ℕ) : ℝ) • (t ^ m) • S (m + 1) v := rfl
        rw [hu'_def]
        calc _ =
              (χ_v v • ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) • (t ^ m) •
                  S (m + 1) v +
                χ_v v • ∑ m ∈ Finset.range N, (t ^ m) • fderiv ℝ (S (m + 1)) v v +
                χ_v v • ∑ m ∈ Finset.range N, (t ^ m) •
                  normalConjLaplacian h e_y (S m) v) +
              ((t ^ N * χ_v v) • normalConjLaplacian h e_y (S N) v +
                (t⁻¹ * fderiv ℝ χ_v v v) •
                  (∑ m ∈ Finset.range (N + 1), (t ^ m) • S m v) +
                ∑ m ∈ Finset.range (N + 1), (t ^ m) •
                  (normalConjLaplacian h e_y (fun z ↦ χ_v z • S m z) v -
                    χ_v v • normalConjLaplacian h e_y (S m) v)) := by abel
          _ = _ := by rw [hzero, zero_add]
      rw [hcancel]
      have hcoord_T : ∀ m : ℕ, P.transportCoeffCoord m (P.chartToV y, ξ) w₀ = S m v :=
        fun m ↦ by
          have hEq := P.transportCoeffCoord_eq m hy hξ
          simp only [ξ, e_y, LinearIsometryEquiv.symm_apply_apply] at hEq
          exact congrArg (fun T ↦ T w₀) hEq
      have hcoord_L : ∀ m : ℕ,
          P.normalConjLaplacianCoord (P.transportCoeffCoord m) (P.chartToV y, ξ) w₀ =
            normalConjLaplacian h e_y (S m) v := fun m ↦ by
        rw [P.normalConjLaplacianCoord_eq (P.contDiffOn_transportCoeffCoord m) hy hξ]
        have hT_ball : ContDiffOn ℝ ∞
            (fun z ↦ P.transportCoeffCoord m (P.chartToV y, e_y.repr z)) U :=
          (P.contDiffOn_transportCoeffCoord m).comp
            (contDiffOn_const.prodMk e_y.repr.contDiff.contDiffOn) fun z hz ↦ by
              refine ⟨P.chartToV_mem_baseCoord hy, ?_⟩
              rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
              simpa [U, Metric.mem_ball, dist_zero_right] using hz
        have hrepr : e_y.repr.symm ξ = v := LinearIsometryEquiv.symm_apply_apply e_y.repr v
        rw [hrepr, normalConjLaplacianEnd_apply h e_y P.radius_pos Subset.rfl hF hT_ball hv w₀]
        refine normalConjLaplacian_congr h e_y hv ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with z hz
        have hξz : e_y.repr z ∈ Metric.ball 0 P.radius := by
          rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
          simpa [U, Metric.mem_ball, dist_zero_right] using hz
        have hEq := P.transportCoeffCoord_eq m hy hξz
        simp only [e_y, LinearIsometryEquiv.symm_apply_apply] at hEq
        exact congrArg (fun T ↦ T w₀) hEq
      have hcoord_Lχ : ∀ m : ℕ,
          P.normalConjLaplacianCoord
              (fun q ↦ C.cutoff i q.2 • P.transportCoeffCoord m q) (P.chartToV y, ξ) w₀ =
            normalConjLaplacian h e_y (fun z ↦ χ_v z • S m z) v := fun m ↦ by
        have hcd_q : ContDiffOn ℝ ∞ (fun q ↦ C.cutoff i q.2 • P.transportCoeffCoord m q)
            P.paramDom :=
          ((C.cutoff i).contDiff.comp contDiff_snd).contDiffOn.smul
            (P.contDiffOn_transportCoeffCoord m)
        rw [P.normalConjLaplacianCoord_eq hcd_q hy hξ]
        have hT_ball : ContDiffOn ℝ ∞
            (fun z ↦ C.cutoff i (e_y.repr z) •
              P.transportCoeffCoord m (P.chartToV y, e_y.repr z)) U :=
          hχ_cd.contDiffOn.smul ((P.contDiffOn_transportCoeffCoord m).comp
            (contDiffOn_const.prodMk e_y.repr.contDiff.contDiffOn) fun z hz ↦ by
              refine ⟨P.chartToV_mem_baseCoord hy, ?_⟩
              rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
              simpa [U, Metric.mem_ball, dist_zero_right] using hz)
        have hrepr : e_y.repr.symm ξ = v := LinearIsometryEquiv.symm_apply_apply e_y.repr v
        rw [hrepr, normalConjLaplacianEnd_apply h e_y P.radius_pos Subset.rfl hF hT_ball hv w₀]
        refine normalConjLaplacian_congr h e_y hv ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with z hz
        have hξz : e_y.repr z ∈ Metric.ball 0 P.radius := by
          rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
          simpa [U, Metric.mem_ball, dist_zero_right] using hz
        have hEq := P.transportCoeffCoord_eq m hy hξz
        simp only [e_y, LinearIsometryEquiv.symm_apply_apply] at hEq
        change (C.cutoff i (e_y.repr z) •
          P.transportCoeffCoord m (P.chartToV y, e_y.repr z)) w₀ = _
        rw [hEq]; rfl
      have hfd_χ : fderiv ℝ χ_v v v =
          fderiv ℝ (fun ξ' ↦ (C.cutoff i : EuclideanSpace ℝ (Fin (4 * k)) → ℝ) ξ')
            ξ ξ := by
        let χf : EuclideanSpace ℝ (Fin (4 * k)) → ℝ := fun ξ' ↦ C.cutoff i ξ'
        have hcd1 : HasFDerivAt χf (fderiv ℝ χf ξ) (e_y.repr v) :=
          (((C.cutoff i).contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
            one_ne_zero ξ).hasFDerivAt
        have hcomp := hcd1.comp v e_y.repr.toContinuousLinearMap.hasFDerivAt
        rw [show χ_v = χf ∘ e_y.repr from rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply]
        rfl
      dsimp only [P, χ_v] at hcoord_T hcoord_L hcoord_Lχ hfd_χ ⊢
      rw [localRemainderPoly_def]
      simp only [add_apply, smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
        hcoord_T, hcoord_L, hcoord_Lχ, hfd_χ]
      rfl
    -- Push the exterior-space heat identity to `Λ^{2k}(T_x M)` via `C.pou i y • extToForm`.
    let Lx : ExteriorSpace (4 * k) →L[ℝ]
        (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
      C.pou i y • (extToForm e_rad (2 * k)).toContinuousLinearMap
    refine ⟨Lx dt_ext, ?_, ?_⟩
    · have h1 := (Lx.hasFDerivAt.comp_hasDerivAt t hdt_ext)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hfr := hframe_eq s hs x hxV
      rw [formToExtFrame_eq_formToExt hF horth (2 * k) _ hxV] at hfr
      have hinv := congrArg (extToForm e_rad (2 * k)) hfr
      have hlog_x : riemannianLog 𝓘(ℝ, E) M y U x = v := by
        rw [← hxv]; exact h.riemannianLog_riemannianExp hv
      rw [extToForm_formToExt, hlog_x] at hinv
      simpa [Lx, U] using hinv
    · have hlap_frame : formToExtFrame F (2 * k)
          (roughMidLaplacian hk o (fun z ↦ parametrixTerm C i N t z y v_y)) x =
          C.pou i y • frameHodgeLaplacian F
            (fun z ↦ normalHeatGaussian k y U t z • normalVolInvSqrt y U e_y z •
              u t (riemannianLog 𝓘(ℝ, E) M y U z)) x := by
        rw [formToExtFrame_roughMidLaplacian hk hVopen o hF horth hvol
          (isSmoothForm_parametrixTerm C i N t y v_y) hxV]
        have hev : formToExtFrame F (2 * k) (fun z ↦ parametrixTerm C i N t z y v_y) =ᶠ[𝓝 x]
            fun z ↦ C.pou i y • (normalHeatGaussian k y U t z • normalVolInvSqrt y U e_y z •
              u t (riemannianLog 𝓘(ℝ, E) M y U z)) :=
          Filter.eventually_of_mem (hVopen.mem_nhds hxV) (hframe_eq t ht)
        rw [frameHodgeLaplacian_congr F hev]
        have hg_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) ∞
            (fun z ↦ normalHeatGaussian k y U t z • normalVolInvSqrt y U e_y z •
              u t (riemannianLog 𝓘(ℝ, E) M y U z)) V :=
          (contMDiffOn_normalHeatGaussian k h t).smul
            ((contMDiffOn_normalVolInvSqrt h e_y).smul
              ((contMDiffOn_iff_contDiffOn.mpr hu_space).comp h.contMDiffOn_riemannianLog
                fun q hq ↦ by
                  rcases hq with ⟨z, hz, rfl⟩
                  change riemannianLog 𝓘(ℝ, E) M y U (riemannianExp 𝓘(ℝ, E) M y z) ∈ U
                  rwa [h.riemannianLog_riemannianExp hz]))
        exact frameHodgeLaplacian_const_smul hVopen hF hg_cd (C.pou i y) hxV
      have hlap_form : roughMidLaplacian hk o (fun z ↦ parametrixTerm C i N t z y v_y) x =
          Lx (frameHodgeLaplacian F
            (fun z ↦ normalHeatGaussian k y U t z • normalVolInvSqrt y U e_y z •
              u t (riemannianLog 𝓘(ℝ, E) M y U z)) x) := by
        rw [formToExtFrame_eq_formToExt hF horth (2 * k) _ hxV] at hlap_frame
        have hinv := congrArg (extToForm e_rad (2 * k)) hlap_frame
        rw [extToForm_formToExt, map_smul] at hinv
        exact hinv
      rw [hlap_form, ← map_add, hpde_ext, hrem_poly]
      -- Match with `parametrixRemainderTerm C i N t x y v_y`.
      have hlog : P.logMap (y, x) = ξ := by
        rw [← hxv, P.logMap_eq y hy v hv]
        ext a
        rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
          frameOrthonormalBasis_apply, NormalFramePatch.frameBasisAt_apply]
      have hdist : normalDistSq y U x = ‖ξ‖ ^ 2 := by
        rw [normalDistSq_def, ← hxv, h.riemannianLog_riemannianExp hv,
          ← LinearIsometryEquiv.norm_map e_y.repr v]
      have hgauss : ((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ =
          normalHeatGaussian k y U t x := by
        rw [normalHeatGaussian_def, scaledGaussian_eq_exp (4 * k) ht ξ, hdist]
      have hjac : P.jacobianCoord (P.chartToV y, ξ) = normalVolDensity y U e_y x := by
        rw [P.jacobianCoord_eq hy hξ, normalVolDensity_def, ← hxv,
          h.riemannianLog_riemannianExp hv, LinearIsometryEquiv.symm_apply_apply]
      have hvol_eq : (Real.sqrt (P.jacobianCoord (P.chartToV y, ξ)))⁻¹ =
          normalVolInvSqrt y U e_y x := by
        rw [hjac, normalVolInvSqrt_def]
      have hmat : P.radialMat (P.chartToV y, ξ) =
          fun b a ↦ ⟪P.frameBasisAt (P.snd_mem_frameSet_of_mem_dom hdom) b, e_rad a⟫_ℝ := by
        funext b a
        have hm := P.radialMat_eq y hy ξ hξ b a
        dsimp only at hm
        change P.radialMat (P.chartToV y, ξ) b a = _ at hm
        have hfb : frameOrthonormalBasis P.isLocalFrame P.orthonormal
            (P.baseSet_subset_frameSet hy) = e_y := by
          change OrthonormalBasis.ofRepr _ = OrthonormalBasis.ofRepr _
          congr 1; ext w c
          rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
            frameOrthonormalBasis_apply, NormalFramePatch.frameBasisAt_apply]
        rw [hfb] at hm
        have hrepr : e_y.repr.symm ξ = v := LinearIsometryEquiv.symm_apply_apply e_y.repr v
        rw [hrepr, hxv] at hm
        simpa only [NormalFramePatch.frameBasisAt_apply, e_rad,
          frameOrthonormalBasis_apply] using hm
      rw [parametrixRemainderTerm_of_mem_dom C i N t hdom]
      change _ = ((C.pou i y) • extEndToFormKernel
        (P.frameBasisAt (P.snd_mem_frameSet_of_mem_dom hdom)) e_y (2 * k)
        (localRemainderFrameEnd C i N t (P.chartToV y, P.logMap (y, x)))) v_y
      rw [localRemainderFrameEnd_def, hlog, hgauss, hvol_eq, hmat, extEndToFormKernel_smul,
        ← extEndToFormKernel_eq_extMatrixAction_left e_rad
          (P.frameBasisAt (P.snd_mem_frameSet_of_mem_dom hdom)) e_y (2 * k)]
      simp only [Lx, smul_apply, LinearMap.coe_toContinuousLinearMap',
        map_smul, extEndToFormKernel_apply, w₀, smul_smul]
      congr 1; dsimp only [U]; ring
  · refine ⟨0, ?_, ?_⟩
    · have h0 : (fun s ↦ parametrixTerm C i N s x y v_y) = fun _ ↦ 0 := funext fun s ↦ by
        rw [parametrixTerm_eq_zero_of_not_mem_paramSupport C i N s hmem, zero_apply]
      rw [h0]; exact hasDerivAt_const t 0
    · have hopen : IsOpen {z : M | (z, y) ∉ C.paramSupport i} :=
        (C.isClosed_paramSupport i).isOpen_compl.preimage (continuous_id.prodMk continuous_const)
      have hev : ∀ᶠ z in 𝓝 x, parametrixTerm C i N t z y v_y = 0 := by
        filter_upwards [hopen.mem_nhds hmem] with z hz
        rw [parametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hz, zero_apply]
      rw [zero_add, roughMidLaplacian_eq_zero_of_eventuallyEq_zero hk o hev,
        parametrixRemainderTerm_eq_zero_of_not_mem_paramSupport C i N t hmem, zero_apply]

/-- **Global exact heat equation for the order-`N` parametrix**:
`(∂_t + Δ_x) parametrix C N t x y v_y = parametrixRemainder C N t x y v_y` for all `t > 0`,
`x, y : M`, and `v_y`. -/
theorem hasDerivAt_parametrix_add_roughMidLaplacian [CompactSpace M] {k : ℕ} (hk : 1 ≤ k)
    {hdim : Module.finrank ℝ E = 4 * k} {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}
    (C : NormalFrameCover hdim o) (N : ℕ) {t : ℝ} (ht : 0 < t) (x y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    ∃ dt : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ,
      HasDerivAt (fun s ↦ parametrix C N s x y v_y) dt t ∧
      dt + roughMidLaplacian hk o (fun z ↦ parametrix C N t z y v_y) x =
        parametrixRemainder C N t x y v_y := by
  classical
  choose dt_i hdt_i hpde_i using fun i : Fin C.numPatches ↦
    hasDerivAt_parametrixTerm_add_roughMidLaplacian hk C i N ht x y v_y
  refine ⟨∑ i : Fin C.numPatches, dt_i i, ?_, ?_⟩
  · have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s ↦ parametrixTerm C i N s x y v_y) (A' := dt_i) fun i _ ↦ hdt_i i
    have hEq : (fun s ↦ ∑ i : Fin C.numPatches, parametrixTerm C i N s x y v_y) =
        fun s ↦ parametrix C N s x y v_y := funext fun s ↦ by
      rw [parametrix_def, FunLike.coe_sum, Finset.sum_apply]
    rwa [hEq] at hsum
  · have hsm_finset : ∀ s : Finset (Fin C.numPatches),
        IsSmoothForm 𝓘(ℝ, E) 2 (fun z ↦ ∑ i ∈ s, parametrixTerm C i N t z y v_y) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : (fun z : M ↦ ∑ i ∈ (∅ : Finset (Fin C.numPatches)),
            parametrixTerm C i N t z y v_y) =
            (0 : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)) := funext fun _ ↦ by
          simp only [Finset.sum_empty]; rfl
        rw [h0]
        exact ((0 : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k)).isSmoothForm).of_le (by simp)
      | insert b s' hb ih' =>
        have hEq' : (fun z ↦ ∑ i ∈ insert b s', parametrixTerm C i N t z y v_y) =
            (fun z ↦ parametrixTerm C b N t z y v_y) +
            (fun z ↦ ∑ i ∈ s', parametrixTerm C i N t z y v_y) :=
          funext fun z ↦ Finset.sum_insert hb
        rw [hEq']
        exact ((isSmoothForm_parametrixTerm C b N t y v_y).of_le (by simp)).add ih'
    have hlap_sum : ∀ s : Finset (Fin C.numPatches),
        roughMidLaplacian hk o (fun z ↦ ∑ i ∈ s, parametrixTerm C i N t z y v_y) x =
          ∑ i ∈ s, roughMidLaplacian hk o (fun z ↦ parametrixTerm C i N t z y v_y) x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : (fun z : M ↦ ∑ i ∈ (∅ : Finset (Fin C.numPatches)),
            parametrixTerm C i N t z y v_y) = 0 := funext fun _ ↦ by
          simp only [Finset.sum_empty]; rfl
        rw [h0, roughMidLaplacian_zero, Finset.sum_empty]; rfl
      | insert a s ha ih =>
        have hEq : (fun z ↦ ∑ i ∈ insert a s, parametrixTerm C i N t z y v_y) =
            (fun z ↦ parametrixTerm C a N t z y v_y) +
            (fun z ↦ ∑ i ∈ s, parametrixTerm C i N t z y v_y) :=
          funext fun z ↦ Finset.sum_insert ha
        have hsm_a : IsSmoothForm 𝓘(ℝ, E) 2 (fun z ↦ parametrixTerm C a N t z y v_y) :=
          (isSmoothForm_parametrixTerm C a N t y v_y).of_le (by simp)
        rw [hEq, roughMidLaplacian_add hk o hsm_a (hsm_finset s), Pi.add_apply, ih,
          Finset.sum_insert ha]
    have hfun : (fun z ↦ parametrix C N t z y v_y) =
        fun z ↦ ∑ i : Fin C.numPatches, parametrixTerm C i N t z y v_y :=
      funext fun z ↦ by rw [parametrix_def, FunLike.coe_sum, Finset.sum_apply]
    rw [hfun, hlap_sum Finset.univ, ← Finset.sum_add_distrib]
    simp_rw [hpde_i]
    rw [parametrixRemainder_def, FunLike.coe_sum, Finset.sum_apply]

end HeatEquation

end TauCeti
