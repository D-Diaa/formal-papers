/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.ExteriorWeitzenbock
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Frame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Local Orthonormal Frame Weitzenböck Formula for the Hodge Laplacian

Given a smooth positively oriented local orthonormal frame `F : Fin (4 * k) → (x : M) → T_x M`
on an open set `U ⊆ M` of a `4k`-dimensional smooth Riemannian manifold, we identify smooth
`r`-forms on `U` with `ExteriorSpace (4 * k)`-valued functions via `formToExtFrame F r`, express
`d`, `d*`, and `D = d + d*` in terms of `frameExtCovDeriv`, and prove the
**Weitzenböck–Lichnerowicz formula**:
`Δ = ∇*∇ + (1/4) (∑ R_{ijij}) • 1 + (1/8) ∑ R_{ijpq} c_i c_j ĉ_p ĉ_q`
on `ExteriorSpace (4 * k)`, together with its product rule against scalar functions.

## Main declarations

- `TauCeti.frameConn`, `TauCeti.frameCurv`: connection 1-form and curvature components in a local
  orthonormal frame.
- `TauCeti.frameExtCovDeriv`, `TauCeti.frameRoughLaplacian`, `TauCeti.frameHodgeLaplacian`:
  frame covariant derivative, rough Laplacian, and Weitzenböck Hodge Laplacian on
  `ExteriorSpace (4 * k)`-valued functions.
- `TauCeti.formToExtFrame_mextDeriv`, `TauCeti.formToExtFrame_codifferential`,
  `TauCeti.formToExtFrame_hodgeLaplacian`: identification of `d`, `d*`, and `Δ` in a smooth
  positively oriented local orthonormal frame.
- `TauCeti.frameHodgeLaplacian_smul`: product rule for `Δ(g s)` against a scalar function `g`.
-/

public section

noncomputable section

open Bundle Finset Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### 1. Local orthonormal frame differential operators -/

section LocalFrameWeitzenbock

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffOn_finset_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Finset ι} {f : ι → M → F} {U : Set M} {m : ℕ∞ω}
    (hf : ∀ i ∈ s, ContMDiffOn I 𝓘(ℝ, F) m (f i) U) :
    ContMDiffOn I 𝓘(ℝ, F) m (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffOn_const (c := (0 : F))
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact sum_insert ha
    rw [hsum]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private theorem strictMono_eq_of_range_eq {r n : ℕ} {f g : Fin r → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) (hrg : Set.range f = Set.range g) : f = g := by
  by_contra hne
  let D : Finset (Fin r) := Finset.univ.filter fun i ↦ f i ≠ g i
  have hne_pt : D.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := D.min' hne_pt
  have hi_ne : f i ≠ g i := (mem_filter.mp (D.min'_mem hne_pt)).2
  have hlt_eq : ∀ j : Fin r, j < i → f j = g j := by
    intro j hj
    by_contra hfj
    exact not_le_of_gt hj (D.min'_le j (mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩))
  have hk_mem : f i ∈ Set.range g := hrg ▸ Set.mem_range_self i
  obtain ⟨k, hk⟩ := hk_mem
  have hik : i ≤ k := by
    by_contra hki; push Not at hki
    exact (ne_of_lt hki).symm (hf.injective (hk.symm.trans (hlt_eq k hki).symm))
  have hm_mem : g i ∈ Set.range f := hrg.symm ▸ Set.mem_range_self i
  obtain ⟨m, hm⟩ := hm_mem
  have him : i ≤ m := by
    by_contra hmi; push Not at hmi
    exact (ne_of_lt hmi).symm (hg.injective (hm.symm.trans (hlt_eq m hmi)))
  exact hi_ne (le_antisymm (hm ▸ hf.monotone him) (hk ▸ hg.monotone hik))

private theorem card_filter_lt_ofFinEmbEquiv {r n : ℕ} {S : Finset (Fin n)} (hS : S.card = r)
    (a : Fin r) :
    let u := Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hS⟩
    (S.filter (· < u a)).card = a.val := by
  intro u
  have hu_mem : ∀ b : Fin r, u b ∈ S := fun b ↦
    (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S, hS⟩ (u b)).mp (mem_range_self b)
  have hsub : S.filter (· < u a) = Finset.image u (Finset.univ.filter (· < a)) := by
    ext j
    simp only [mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hjS, hlt⟩ ↦ ?_, fun ⟨b, hba, hbu⟩ ↦ ?_⟩
    · obtain ⟨b, rfl⟩ : ∃ b, u b = j :=
        (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S, hS⟩ j).mpr hjS
      exact ⟨b, u.lt_iff_lt.mp hlt, rfl⟩
    · subst hbu
      exact ⟨hu_mem b, u.strictMono hba⟩
  rw [hsub, Finset.card_image_of_injective _ u.injective]
  trans (Finset.range a.val).card
  · refine card_bij (fun b _ ↦ b.val)
      (fun b hb ↦ mem_range.mpr (mem_filter.mp hb).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_trans (mem_range.mp hm) a.2⟩,
        mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (mem_range.mp hm)⟩, rfl⟩)
  · exact card_range a.val

/-- Orthonormal basis at `x ∈ U` associated to a smooth local orthonormal frame `F` on `U`. -/
def frameOrthonormalBasis {n : ℕ} {U : Set M} {F : Fin n → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    {x : M} (hx : x ∈ U) : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) :=
  (hF.toBasisAt hx).toOrthonormalBasis (by
    have hcoe : (⇑(hF.toBasisAt hx) : Fin n → TangentSpace I x) = fun i ↦ F i x :=
      funext (hF.toBasisAt_coe hx)
    rw [hcoe]; exact horth x hx)

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem frameOrthonormalBasis_apply {n : ℕ} {U : Set M}
    {F : Fin n → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    {x : M} (hx : x ∈ U) (i : Fin n) :
    frameOrthonormalBasis hF horth hx i = F i x := by
  simp [frameOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis, IsLocalFrameOn.toBasisAt_coe]

/-- Connection 1-form coefficients `ω_{i, p, q}(x) = ⟪∇_{F_i} F_q, F_p⟫_ℝ` in frame `F`. -/
def frameConn {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (i p q : Fin n) (x : M) :
    ℝ :=
  ⟪CovariantDerivative.leviCivitaConnection I M (F q) x (F i x), F p x⟫_ℝ

theorem frameConn_def {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (i p q : Fin n)
    (x : M) :
    frameConn F i p q x =
      ⟪CovariantDerivative.leviCivitaConnection I M (F q) x (F i x), F p x⟫_ℝ := by rfl

/-- Curvature components `R_{i, j, p, q}(x) = ⟪R(F_i, F_j) F_q, F_p⟫_ℝ` in frame `F`. -/
def frameCurv [T2Space M] {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x)
    (i j p q : Fin n) (x : M) : ℝ :=
  (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor x
    (F i x) (F j x) (F q x) (F p x)

theorem frameCurv_def [T2Space M] {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x)
    (i j p q : Fin n) (x : M) :
    frameCurv F i j p q x =
      (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor x
        (F i x) (F j x) (F q x) (F p x) := by rfl

/-- Frame covariant derivative on `ExteriorSpace n`-valued functions:
`∇_{F_i} f = F_i(f) + ∑_{p, q} ω_{i, p, q} ε_p ι_q f`. -/
def frameExtCovDeriv {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (i : Fin n)
    (f : M → ExteriorSpace n) (x : M) : ExteriorSpace n :=
  mvfderiv I f x (F i x) + soAction (fun p q ↦ frameConn F i p q x) (f x)

theorem frameExtCovDeriv_def {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (i : Fin n)
    (f : M → ExteriorSpace n) (x : M) :
    frameExtCovDeriv F i f x =
      mvfderiv I f x (F i x) + soAction (fun p q ↦ frameConn F i p q x) (f x) := by rfl

/-- Second covariant derivative: `∇²_{F_i, F_j} f = ∇_{F_i}(∇_{F_j} f) - ∇_{∇_{F_i} F_j} f`. -/
def frameExtCovDeriv₂ {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (i j : Fin n)
    (f : M → ExteriorSpace n) (x : M) : ExteriorSpace n :=
  frameExtCovDeriv F i (frameExtCovDeriv F j f) x -
    ∑ p : Fin n, frameConn F i p j x • frameExtCovDeriv F p f x

theorem frameExtCovDeriv₂_def {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (i j : Fin n)
    (f : M → ExteriorSpace n) (x : M) :
    frameExtCovDeriv₂ F i j f x =
      frameExtCovDeriv F i (frameExtCovDeriv F j f) x -
        ∑ p : Fin n, frameConn F i p j x • frameExtCovDeriv F p f x := by rfl

/-- Frame exterior derivative `∑_i ε_i ∇_{F_i} f`. -/
def frameExtDeriv {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x)
    (f : M → ExteriorSpace n) (x : M) : ExteriorSpace n :=
  ∑ i : Fin n, extWedge i (frameExtCovDeriv F i f x)

/-- Frame codifferential `- ∑_i ι_i ∇_{F_i} f`. -/
def frameCodiff {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x)
    (f : M → ExteriorSpace n) (x : M) : ExteriorSpace n :=
  -(∑ i : Fin n, extContract i (frameExtCovDeriv F i f x))

/-- Frame Dirac operator `D f = ∑_i c_i ∇_{F_i} f = d f + d* f`. -/
def frameDirac {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x)
    (f : M → ExteriorSpace n) (x : M) : ExteriorSpace n :=
  ∑ i : Fin n, cliffL i (frameExtCovDeriv F i f x)

theorem frameDirac_eq_add {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x)
    (f : M → ExteriorSpace n) (x : M) :
    frameDirac F f x = frameExtDeriv F f x + frameCodiff F f x := by
  simp only [frameDirac, frameExtDeriv, frameCodiff, cliffL_eq_sub, LinearMap.sub_apply,
    sum_sub_distrib]
  rw [sub_eq_add_neg]

/-- Frame rough Laplacian `∇*∇ f = - ∑_i ∇²_{F_i, F_i} f`. -/
def frameRoughLaplacian {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x)
    (f : M → ExteriorSpace n) (x : M) : ExteriorSpace n :=
  -(∑ i : Fin n, frameExtCovDeriv₂ F i i f x)

theorem frameRoughLaplacian_def {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x)
    (f : M → ExteriorSpace n) (x : M) :
    frameRoughLaplacian F f x = -(∑ i : Fin n, frameExtCovDeriv₂ F i i f x) := by rfl

/-- Frame Weitzenböck Hodge Laplacian on `ExteriorSpace n`-valued functions:
`Δ f = ∇*∇ f + (1/4)(∑ R_{ijij}) f + (1/8) ∑ R_{ijpq} c_i c_j ĉ_p ĉ_q f`. -/
def frameHodgeLaplacian [T2Space M] {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x)
    (f : M → ExteriorSpace n) (x : M) : ExteriorSpace n :=
  frameRoughLaplacian F f x +
    ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, frameCurv F i j i j x) • f x +
    (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      frameCurv F i j p q x • ((cliffL i * cliffL j * cliffR p * cliffR q) (f x))

theorem frameHodgeLaplacian_def [T2Space M] {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x)
    (f : M → ExteriorSpace n) (x : M) :
    frameHodgeLaplacian F f x =
      frameRoughLaplacian F f x +
        ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, frameCurv F i j i j x) • f x +
        (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          frameCurv F i j p q x • ((cliffL i * cliffL j * cliffR p * cliffR q) (f x)) := by rfl

/-- Embed a rough `r`-form into `ExteriorSpace n` using the local frame `F` directly (with no
domain restriction in the carrier type). -/
def formToExtFrame {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (r : ℕ)
    (α : RoughForm I M ℝ r) (x : M) : ExteriorSpace n :=
  ∑ s : Set.powersetCard (Fin n) r,
    α x (fun i ↦ F (Set.powersetCard.ofFinEmbEquiv.symm s i) x) • extBasis s.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem formToExtFrame_apply_coord {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (r : ℕ)
    (α : RoughForm I M ℝ r) (x : M) (S : Finset (Fin n)) :
    formToExtFrame F r α x S =
      if hS : S.card = r then
        α x (fun i ↦ F (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hS⟩ i) x)
      else 0 := by
  simp only [formToExtFrame]
  rw [← inner_extBasis_left, inner_sum]
  simp_rw [real_inner_smul_right, inner_extBasis]
  split_ifs with hS
  · rw [sum_eq_single ⟨S, hS⟩]
    · simp
    · intro s _ hne
      have : S ≠ s.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [this]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine sum_eq_zero fun s _ ↦ ?_
    have : S ≠ s.1 := fun h ↦ hS (h.symm ▸ s.2)
    simp [this]

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem formToExtFrame_eq_formToExt {n : ℕ} {U : Set M}
    {F : Fin n → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    (r : ℕ) (α : RoughForm I M ℝ r) {x : M} (hx : x ∈ U) :
    formToExtFrame F r α x = formToExt (frameOrthonormalBasis hF horth hx) r (α x) := by
  ext S; rw [formToExtFrame_apply_coord, formToExt_apply_coord]
  split_ifs <;> simp [Function.comp_def]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Smoothness of `formToExtFrame F r α` on an open set `U` where `F` is smooth. -/
theorem contMDiffOn_formToExtFrame {n : ℕ} {U : Set M}
    {F : Fin n → (x : M) → TangentSpace I x}
    (hF : ∀ i, ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (F i y)) U)
    (r : ℕ) (α : SmoothForm I M ℝ r) :
    ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞ (formToExtFrame F r α.1) U := by
  refine contMDiffOn_finset_sum fun s _ ↦ ?_
  have hconst : ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞ (fun _ : M ↦ extBasis s.1) U :=
    contMDiffOn_const
  have hcoeff : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ α.1 y (fun i ↦ F (powersetCard.ofFinEmbEquiv.symm s i) y)) U := by
    let Ealt := fun x : M ↦ TangentSpace I x [⋀^Fin r]→L[ℝ] (Bundle.Trivial M ℝ x)
    have hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin r]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin r]→L[ℝ] ℝ) (E := Ealt) y (α.1 y)) U :=
      ((isSmoothBundleForm_def ∞ α.1).mp α.isSmoothBundleForm).contMDiffOn
    have happly := ContMDiffOn.continuousAlternatingMap_bundle_apply
      (b := id) (v := fun i y ↦ F (powersetCard.ofFinEmbEquiv.symm s i) y) hα
      (fun i ↦ hF (powersetCard.ofFinEmbEquiv.symm s i))
    exact fun y hy ↦ (contMDiffWithinAt_totalSpace_iff.1 (happly y hy)).2
  exact hcoeff.smul hconst

/-- Skew-symmetry of connection 1-form coefficients in an orthonormal frame. -/
theorem frameConn_skew {n : ℕ} {U : Set M} (hU : IsOpen U)
    {F : Fin n → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    {x : M} (hx : x ∈ U) (i p q : Fin n) :
    frameConn F i p q x = -frameConn F i q p x := by
  have hmd : ∀ a : Fin n,
      MDifferentiableAt I I.tangent (fun y ↦ TotalSpace.mk' E y (F a y)) x := fun a ↦
    ((hF.contMDiffOn a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hmetric := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (F i) (hmd q) (hmd p)
  have hconst : (fun y ↦ ⟪F q y, F p y⟫_ℝ) =ᶠ[𝓝 x]
      fun _ ↦ (if q = p then (1 : ℝ) else 0) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa [orthonormal_iff_ite] using (orthonormal_iff_ite.mp (horth y hy)) q p
  rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hmetric
  dsimp only at hmetric; simp only [frameConn]
  rw [real_inner_comm _ (F q x)] at hmetric; linarith

/-- Smoothness of connection coefficients `frameConn F i p q` on `U`. -/
theorem contMDiffOn_frameConn {n : ℕ} {U : Set M} (hU : IsOpen U)
    {F : Fin n → (x : M) → TangentSpace I x} (hF : IsLocalFrameOn I E ∞ F U) (i p q : Fin n) :
    ContMDiffOn I 𝓘(ℝ) ∞ (frameConn F i p q) U := by
  have hcov := CovariantDerivative.contMDiffOn_leviCivitaConnection
    (I := I) (n := ∞) (m := ∞) (k := ∞) hU (by simp) (by simp)
    (by simpa using hF.contMDiffOn q)
  exact ContMDiffOn.inner_bundle (IB := I) (F := E)
    (E := fun y : M ↦ TangentSpace I y) (b := id)
    (hcov.clm_bundle_apply (hF.contMDiffOn i)) (hF.contMDiffOn p)

/-- Smoothness of `frameExtCovDeriv F i f` on an open set `U`. -/
theorem contMDiffOn_frameExtCovDeriv {n : ℕ} {U : Set M} (hU : IsOpen U)
    {F : Fin n → (x : M) → TangentSpace I x} (hF : IsLocalFrameOn I E ∞ F U)
    {f : M → ExteriorSpace n} (hf : ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞ f U)
    (i : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞ (frameExtCovDeriv F i f) U := by
  refine (hf.contMDiffOn_mvfderiv_apply hU (hF.contMDiffOn i) (by simp)).add ?_
  simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply]
  refine contMDiffOn_finset_sum fun p _ ↦ contMDiffOn_finset_sum fun q _ ↦ ?_
  exact (contMDiffOn_frameConn hU hF i p q).smul
    ((LinearMap.toContinuousLinearMap (extWedge p * extContract q)).contMDiff.comp_contMDiffOn hf)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_soAction_apply {n : ℕ} {A : Fin n → Fin n → M → ℝ}
    {f : M → ExteriorSpace n} {x : M} (v : TangentSpace I x)
    (hA : ∀ p q, MDifferentiableAt I 𝓘(ℝ) (A p q) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) f x) :
    mvfderiv I (fun y ↦ soAction (fun p q ↦ A p q y) (f y)) x v =
      soAction (fun p q ↦ mvfderiv I (A p q) x v) (f x) +
      soAction (fun p q ↦ A p q x) (mvfderiv I f x v) := by
  let L : Fin n → Fin n → ExteriorSpace n →L[ℝ] ExteriorSpace n :=
    fun p q ↦ LinearMap.toContinuousLinearMap (extWedge p * extContract q)
  have hLf : ∀ p q : Fin n,
      MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) (fun y ↦ L p q (f y)) x := fun p q ↦
    ((L p q).differentiableAt.mdifferentiableAt).comp x hf
  have hsum_md : ∀ (s : Finset (Fin n)) (g : Fin n → M → ExteriorSpace n),
      (∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) (g i) x) →
      MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) (fun y ↦ ∑ i ∈ s, g i y) x := by
    intro s g hg
    induction s using Finset.cons_induction with
    | empty =>
      simpa using mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, ExteriorSpace n))
        (c := (0 : ExteriorSpace n)) (x := x)
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hg a (Finset.mem_cons_self _ _)).add
        (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))
  have hfun : (fun y ↦ soAction (fun p q ↦ A p q y) (f y)) =
      fun y ↦ ∑ p : Fin n, ∑ q : Fin n, A p q y • L p q (f y) := by
    funext y; simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, L]; rfl
  have hterm : ∀ p q : Fin n,
      MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) (fun y ↦ A p q y • L p q (f y)) x :=
    fun p q ↦ (hA p q).smul (hLf p q)
  have houter : ∀ p : Fin n, MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n)
      (fun y ↦ ∑ q : Fin n, A p q y • L p q (f y)) x :=
    fun p ↦ hsum_md Finset.univ _ fun q _ ↦ hterm p q
  rw [hfun, mvfderiv_fun_sum (fun p _ ↦ houter p), sum_apply]
  simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mvfderiv_fun_sum (fun q _ ↦ hterm p q), sum_apply]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [mvfderiv_fun_smul (hA p q) (hLf p q), add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply]
  have hcomp : (fun y ↦ L p q (f y)) = (⇑(L p q) ∘ f) := rfl
  rw [hcomp, (L p q).mvfderiv_comp_apply hf]; exact add_comm _ _

/-- Congruence of `frameExtCovDeriv` for locally equal functions. -/
theorem frameExtCovDeriv_congr {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (i : Fin n)
    {f g : M → ExteriorSpace n} {x : M} (h : f =ᶠ[𝓝 x] g) :
    frameExtCovDeriv F i f x = frameExtCovDeriv F i g x := by
  simp only [frameExtCovDeriv, h.mvfderiv_eq, h.self_of_nhds]

/-- Linearity of `frameExtCovDeriv` with respect to addition. -/
theorem frameExtCovDeriv_add {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (i : Fin n)
    {f g : M → ExteriorSpace n} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) g x) :
    frameExtCovDeriv F i (fun y ↦ f y + g y) x =
      frameExtCovDeriv F i f x + frameExtCovDeriv F i g x := by
  simp only [frameExtCovDeriv, mvfderiv_fun_add hf hg, add_apply, map_add]; abel

/-- Leibniz rule for `frameExtCovDeriv` with a scalar function `g : M → ℝ`. -/
theorem frameExtCovDeriv_smul {n : ℕ} (F : Fin n → (x : M) → TangentSpace I x) (i : Fin n)
    {g : M → ℝ} {s : M → ExteriorSpace n} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hs : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) s x) :
    frameExtCovDeriv F i (fun y ↦ g y • s y) x =
      mvfderiv I g x (F i x) • s x + g x • frameExtCovDeriv F i s x := by
  simp only [frameExtCovDeriv, mvfderiv_fun_smul hg hs, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, map_smul, smul_add]; abel

/-- Product rule for `frameRoughLaplacian` against a smooth scalar function `g : M → ℝ`. -/
theorem frameRoughLaplacian_smul {n : ℕ} {U : Set M} (hU : IsOpen U)
    {F : Fin n → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    {g : M → ℝ} {s : M → ExteriorSpace n}
    (hg : ContMDiffOn I 𝓘(ℝ) ∞ g U) (hs : ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞ s U)
    {x : M} (hx : x ∈ U) :
    frameRoughLaplacian F (fun y ↦ g y • s y) x =
      g x • frameRoughLaplacian F s x -
        (2 : ℝ) • ∑ i : Fin n, mvfderiv I g x (F i x) • frameExtCovDeriv F i s x -
        TauCeti.Manifold.laplaceBeltrami I g x • s x := by
  have hgx : ContMDiffAt I 𝓘(ℝ) 2 g x := (hg.contMDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hFmd : ∀ i : Fin n,
      MDifferentiableAt I I.tangent (fun y ↦ TotalSpace.mk' E y (F i y)) x := fun i ↦
    ((hF.contMDiffOn i).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdg : ∀ i : Fin n,
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I g y (F i y)) x := fun i ↦
    ((hg.contMDiffOn_mvfderiv_apply hU (hF.contMDiffOn i) (by simp)).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hds : ∀ i : Fin n,
      MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) (frameExtCovDeriv F i s) x := fun i ↦
    ((contMDiffOn_frameExtCovDeriv hU hF hs i).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hgm : MDifferentiableAt I 𝓘(ℝ) g x := hgx.mdifferentiableAt (by simp)
  have hsm : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) s x :=
    (hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hstep : ∀ i : Fin n,
      frameExtCovDeriv₂ F i i (fun y ↦ g y • s y) x =
        g x • frameExtCovDeriv₂ F i i s x +
          (2 : ℝ) • (mvfderiv I g x (F i x) • frameExtCovDeriv F i s x) +
          TauCeti.Manifold.hessian I g x (F i x) (F i x) • s x := by
    intro i
    have hev : frameExtCovDeriv F i (fun y ↦ g y • s y) =ᶠ[𝓝 x]
        fun y ↦ mvfderiv I g y (F i y) • s y + g y • frameExtCovDeriv F i s y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact frameExtCovDeriv_smul F i
        ((hg.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
        ((hs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    have h1 : frameExtCovDeriv F i (frameExtCovDeriv F i (fun y ↦ g y • s y)) x =
        mvfderiv I (fun y ↦ mvfderiv I g y (F i y)) x (F i x) • s x +
        (2 : ℝ) • (mvfderiv I g x (F i x) • frameExtCovDeriv F i s x) +
        g x • frameExtCovDeriv F i (frameExtCovDeriv F i s) x := by
      have hmd1 : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n)
          (fun y ↦ mvfderiv I g y (F i y) • s y) x := (hdg i).smul hsm
      have hmd2 : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n)
          (fun y ↦ g y • frameExtCovDeriv F i s y) x := hgm.smul (hds i)
      rw [frameExtCovDeriv_congr F i hev,
        frameExtCovDeriv_add F i hmd1 hmd2,
        frameExtCovDeriv_smul F i (hdg i) hsm,
        frameExtCovDeriv_smul F i hgm (hds i)]
      module
    have hconn_vec : ∑ p : Fin n, frameConn F i p i x • F p x =
        CovariantDerivative.leviCivitaConnection I M (F i) x (F i x) := by
      let b := frameOrthonormalBasis hF horth hx
      simpa [b, frameConn, real_inner_comm] using
        b.sum_repr' (CovariantDerivative.leviCivitaConnection I M (F i) x (F i x))
    have hhess : TauCeti.Manifold.hessian I g x (F i x) (F i x) =
        mvfderiv I (fun y ↦ mvfderiv I g y (F i y)) x (F i x) -
          ∑ p : Fin n, frameConn F i p i x * mvfderiv I g x (F p x) := by
      rw [TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x hgx (F i) (F i) (hFmd i),
        ← hconn_vec, map_sum]
      simp only [map_smul]
      rfl
    simp only [frameExtCovDeriv₂, h1, frameExtCovDeriv_smul F _ hgm hsm, smul_add,
      sum_add_distrib, hhess, sub_smul, sum_smul, smul_smul, smul_sub, smul_sum, mul_comm _ (g x)]
    abel
  have hlb : TauCeti.Manifold.laplaceBeltrami I g x =
      ∑ i : Fin n, TauCeti.Manifold.hessian I g x (F i x) (F i x) := by
    let b := frameOrthonormalBasis hF horth hx
    rw [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.divergence_def,
      LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis, TauCeti.Manifold.hessian_def, b, frameOrthonormalBasis_apply]
    exact real_inner_comm _ _
  simp only [frameRoughLaplacian, hstep, sum_add_distrib, ← smul_sum, ← sum_smul, ← hlb,
    smul_neg, sub_eq_add_neg, neg_add]

/-- Product rule for `frameHodgeLaplacian` against a smooth scalar function `g : M → ℝ`. -/
theorem frameHodgeLaplacian_smul [T2Space M] {n : ℕ} {U : Set M} (hU : IsOpen U)
    {F : Fin n → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    {g : M → ℝ} {s : M → ExteriorSpace n}
    (hg : ContMDiffOn I 𝓘(ℝ) ∞ g U) (hs : ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞ s U)
    {x : M} (hx : x ∈ U) :
    frameHodgeLaplacian F (fun y ↦ g y • s y) x =
      g x • frameHodgeLaplacian F s x -
        (2 : ℝ) • ∑ i : Fin n, mvfderiv I g x (F i x) • frameExtCovDeriv F i s x -
        TauCeti.Manifold.laplaceBeltrami I g x • s x := by
  simp only [frameHodgeLaplacian, frameRoughLaplacian_smul hU hF horth hg hs hx, map_smul,
    smul_comm _ (g x), ← smul_sum, smul_add]
  abel

/-- Curvature commutator identity for the second frame covariant derivative:
`∇²_{F_i, F_j} f - ∇²_{F_j, F_i} f = soAction (R_{i j}) f`. -/
theorem frameExtCovDeriv₂_sub_swap [T2Space M] {n : ℕ} {U : Set M} (hU : IsOpen U)
    {F : Fin n → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    {f : M → ExteriorSpace n} (hf : ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞ f U)
    {x : M} (hx : x ∈ U) (i j : Fin n) :
    frameExtCovDeriv₂ F i j f x - frameExtCovDeriv₂ F j i f x =
      soAction (fun p q ↦ frameCurv F i j p q x) (f x) := by
  have hFmd : ∀ a : Fin n,
      MDifferentiableAt I I.tangent (fun y ↦ TotalSpace.mk' E y (F a y)) x := fun a ↦
    ((hF.contMDiffOn a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hfx : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) f x :=
    (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hfx2 : ContMDiffAt I 𝓘(ℝ, ExteriorSpace n) (minSmoothness ℝ 2) f x := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (hf.contMDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hconn_md : ∀ a p q : Fin n, MDiffAt (frameConn F a p q) x := fun a p q ↦
    ((contMDiffOn_frameConn hU hF a p q).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hA_diff : ∀ a b : Fin n,
      mvfderiv I (fun y ↦ soAction (fun p q ↦ frameConn F a p q y) (f y)) x (F b x) =
        soAction (fun p q ↦ mvfderiv I (frameConn F a p q) x (F b x)) (f x) +
        soAction (fun p q ↦ frameConn F a p q x) (mvfderiv I f x (F b x)) :=
    fun a b ↦ mvfderiv_soAction_apply (F b x) (fun p q ↦ hconn_md a p q) hfx
  have hcoeff_eq : ∀ (y : M) (hy : y ∈ U) (p : Fin n) (v : TangentSpace I y),
      hF.coeff p y v = ⟪v, F p y⟫_ℝ := by
    intro y hy p v; let b := frameOrthonormalBasis hF horth hy
    simp only [IsLocalFrameOn.coeff, hy, ↓reduceDIte]
    change (hF.toBasisAt hy).repr v p = ⟪v, F p y⟫_ℝ
    have hb : b.toBasis = hF.toBasisAt hy := by ext a; simp [b]
    rw [← hb, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      real_inner_comm]; simp [b]
  have hbracket_coeff : ∀ m : Fin n,
      frameConn F i m j x - frameConn F j m i x =
        hF.coeff m x (VectorField.mlieBracket I (F i) (F j) x) := by
    intro m
    have ht : (CovariantDerivative.leviCivitaConnection I M).IsTorsionFree :=
      (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
        (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I).torsion
    rw [hcoeff_eq x hx m,
      ← (CovariantDerivative.isTorsionFree_iff _).mp ht (hFmd i) (hFmd j), inner_sub_left]; rfl
  have hbracket_vec : ∑ m : Fin n, (frameConn F i m j x - frameConn F j m i x) • F m x =
      VectorField.mlieBracket I (F i) (F j) x := by
    simp_rw [hbracket_coeff]
    exact (hF.coeff_sum_eq (VectorField.mlieBracket I (F i) (F j)) hx).symm
  have hmvf_bracket :
      mvfderiv I (fun y ↦ mvfderiv I f y (F j y)) x (F i x) -
        mvfderiv I (fun y ↦ mvfderiv I f y (F i y)) x (F j x) -
        ∑ m : Fin n, (frameConn F i m j x - frameConn F j m i x) •
          mvfderiv I f x (F m x) = 0 := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    rw [← mvfderiv_mlieBracket hfx2 le_rfl (hFmd i) (hFmd j), ← hbracket_vec, map_sum]
    simp [map_smul]
  have hcurv_frame : ∀ p q : Fin n,
      frameCurv F i j p q x =
        mvfderiv I (frameConn F j p q) x (F i x) - mvfderiv I (frameConn F i p q) x (F j x) +
        ∑ m : Fin n, (frameConn F i p m x * frameConn F j m q x -
          frameConn F j p m x * frameConn F i m q x) -
        ∑ m : Fin n, (frameConn F i m j x - frameConn F j m i x) * frameConn F m p q x := by
    intro p q
    let hF2 : IsLocalFrameOn I E 2 F U :=
      ⟨hF.linearIndependent, hF.generating, fun a ↦ (hF.contMDiffOn a).of_le (by simp)⟩
    let _ : ContMDiffCovariantDerivativeOn E 1
        (CovariantDerivative.leviCivitaConnection I M).toFun U :=
      CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
        (I := I) (n := 1) (m := ∞) (k := ∞) hU (by simp) (by simp)
    have hcf := hF2.coeff_curvatureOperator_frame hU
      (CovariantDerivative.leviCivitaConnection I M) hx i j q p
    have hcurv_op :
        hF2.coeff p x ((CovariantDerivative.leviCivitaConnection I M).curvatureOperator
          (F i) (F j) (F q) x) = frameCurv F i j p q x := by
      have hce : hF2.coeff p x = hF.coeff p x := by
        ext v; simp [IsLocalFrameOn.coeff, IsLocalFrameOn.toBasisAt]
      rw [hce, hcoeff_eq x hx p, frameCurv_def,
        CovariantDerivative.riemannCurvatureTensor_apply,
        (CovariantDerivative.leviCivitaConnection I M).curvatureTensor_apply_of_contMDiffOn
          x hU hx (hF.contMDiffOn i) (hF.contMDiffOn j) (hF.contMDiffOn q)]
    rw [← hcurv_op, hcf]
    have hΓ : ∀ a b c : Fin n,
        (fun y ↦ hF2.coeff c y (CovariantDerivative.leviCivitaConnection I M (F b) y
          (F a y))) =ᶠ[𝓝 x] frameConn F a c b := by
      intro a b c
      filter_upwards [hU.mem_nhds hx] with y hy
      have hce : hF2.coeff c y = hF.coeff c y := by
        ext v; simp [IsLocalFrameOn.coeff, IsLocalFrameOn.toBasisAt]
      rw [hce, hcoeff_eq y hy c, frameConn_def]
    have hΓx : ∀ a b c : Fin n,
        hF2.coeff c x (CovariantDerivative.leviCivitaConnection I M (F b) x (F a x)) =
          frameConn F a c b x := fun a b c ↦ (hΓ a b c).self_of_nhds
    have hce_m : ∀ m : Fin n,
        hF2.coeff m x (VectorField.mlieBracket I (F i) (F j) x) =
          frameConn F i m j x - frameConn F j m i x := fun m ↦ by
      have hce : hF2.coeff m x = hF.coeff m x := by
        ext v; simp [IsLocalFrameOn.coeff, IsLocalFrameOn.toBasisAt]
      rw [hce, ← hbracket_coeff m]
    rw [(hΓ j q p).mvfderiv_eq, (hΓ i q p).mvfderiv_eq]
    simp_rw [hΓx, hce_m]
    congr 1; congr 1
    refine sum_congr rfl fun m _ ↦ by ring
  have hcov_step : ∀ a b : Fin n,
      frameExtCovDeriv F a (frameExtCovDeriv F b f) x =
      mvfderiv I (fun y ↦ mvfderiv I f y (F b y)) x (F a x) +
      soAction (fun p q ↦ mvfderiv I (frameConn F b p q) x (F a x)) (f x) +
      soAction (fun p q ↦ frameConn F b p q x) (mvfderiv I f x (F a x)) +
      soAction (fun p q ↦ frameConn F a p q x) (mvfderiv I f x (F b x)) +
      (soAction (fun p q ↦ frameConn F a p q x) *
        soAction (fun p q ↦ frameConn F b p q x)) (f x) := by
    intro a b
    have hmd1 : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n)
        (fun y ↦ mvfderiv I f y (F b y)) x :=
      ((hf.contMDiffOn_mvfderiv_apply hU (hF.contMDiffOn b) (by simp)).contMDiffAt
        (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n)
        (fun y ↦ soAction (fun p q ↦ frameConn F b p q y) (f y)) x := by
      have hsm2 : ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞
          (fun y ↦ soAction (fun p q ↦ frameConn F b p q y) (f y)) U := by
        simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply]
        exact contMDiffOn_finset_sum fun p _ ↦ contMDiffOn_finset_sum fun q _ ↦
          (contMDiffOn_frameConn hU hF b p q).smul
            ((LinearMap.toContinuousLinearMap
              (extWedge p * extContract q)).contMDiff.comp_contMDiffOn hf)
      exact (hsm2.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hdef : frameExtCovDeriv F b f =
        fun y ↦ mvfderiv I f y (F b y) + soAction (fun p q ↦ frameConn F b p q y) (f y) := rfl
    rw [frameExtCovDeriv, hdef, mvfderiv_fun_add hmd1 hmd2, add_apply, hA_diff b a,
      map_add, mul_apply_eq_comp]
    abel
  have h1 := hcov_step i j
  have h2 := hcov_step j i
  have hsub_conn :
      (∑ m : Fin n, frameConn F i m j x • frameExtCovDeriv F m f x) -
        (∑ m : Fin n, frameConn F j m i x • frameExtCovDeriv F m f x) =
      (∑ m : Fin n, (frameConn F i m j x - frameConn F j m i x) • mvfderiv I f x (F m x)) +
      soAction (fun p q ↦ ∑ m : Fin n,
        (frameConn F i m j x - frameConn F j m i x) * frameConn F m p q x) (f x) := by
    rw [← sum_sub_distrib]
    simp_rw [← sub_smul, frameExtCovDeriv, smul_add, sum_add_distrib]
    congr 1
    simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum, sum_smul,
      smul_smul]
    rw [sum_comm]; refine sum_congr rfl fun p _ ↦ ?_; rw [sum_comm]
  have hso_rhs : soAction (fun p q ↦ frameCurv F i j p q x) (f x) =
      soAction (fun p q ↦ mvfderiv I (frameConn F j p q) x (F i x)) (f x) -
      soAction (fun p q ↦ mvfderiv I (frameConn F i p q) x (F j x)) (f x) +
      (soAction (fun p q ↦ frameConn F i p q x) * soAction (fun p q ↦ frameConn F j p q x) -
        soAction (fun p q ↦ frameConn F j p q x) *
          soAction (fun p q ↦ frameConn F i p q x)) (f x) -
      soAction (fun p q ↦ ∑ m : Fin n,
        (frameConn F i m j x - frameConn F j m i x) * frameConn F m p q x) (f x) := by
    rw [soAction_bracket]
    simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, hcurv_frame, sub_smul, add_smul, sum_sub_distrib, sum_add_distrib]
  simp only [frameExtCovDeriv₂]
  have hrearr :
      (frameExtCovDeriv F i (frameExtCovDeriv F j f) x -
          ∑ p : Fin n, frameConn F i p j x • frameExtCovDeriv F p f x) -
        (frameExtCovDeriv F j (frameExtCovDeriv F i f) x -
          ∑ p : Fin n, frameConn F j p i x • frameExtCovDeriv F p f x) =
      (frameExtCovDeriv F i (frameExtCovDeriv F j f) x -
          frameExtCovDeriv F j (frameExtCovDeriv F i f) x) -
        ((∑ p : Fin n, frameConn F i p j x • frameExtCovDeriv F p f x) -
          (∑ p : Fin n, frameConn F j p i x • frameExtCovDeriv F p f x)) := by abel
  rw [hrearr, h1, h2, hsub_conn, hso_rhs]
  simp only [LinearMap.sub_apply]
  have hcomb :
      (mvfderiv I (fun y ↦ mvfderiv I f y (F j y)) x (F i x) +
          soAction (fun p q ↦ mvfderiv I (frameConn F j p q) x (F i x)) (f x) +
          soAction (fun p q ↦ frameConn F j p q x) (mvfderiv I f x (F i x)) +
          soAction (fun p q ↦ frameConn F i p q x) (mvfderiv I f x (F j x)) +
          (soAction (fun p q ↦ frameConn F i p q x) *
            soAction (fun p q ↦ frameConn F j p q x)) (f x) -
        (mvfderiv I (fun y ↦ mvfderiv I f y (F i y)) x (F j x) +
          soAction (fun p q ↦ mvfderiv I (frameConn F i p q) x (F j x)) (f x) +
          soAction (fun p q ↦ frameConn F i p q x) (mvfderiv I f x (F j x)) +
          soAction (fun p q ↦ frameConn F j p q x) (mvfderiv I f x (F i x)) +
          (soAction (fun p q ↦ frameConn F j p q x) *
            soAction (fun p q ↦ frameConn F i p q x)) (f x))) -
      ((∑ m : Fin n, (frameConn F i m j x - frameConn F j m i x) • mvfderiv I f x (F m x)) +
        soAction (fun p q ↦
          ∑ m : Fin n, (frameConn F i m j x - frameConn F j m i x) *
            frameConn F m p q x) (f x)) =
      (mvfderiv I (fun y ↦ mvfderiv I f y (F j y)) x (F i x) -
        mvfderiv I (fun y ↦ mvfderiv I f y (F i y)) x (F j x) -
        ∑ m : Fin n, (frameConn F i m j x - frameConn F j m i x) • mvfderiv I f x (F m x)) +
      (soAction (fun p q ↦ mvfderiv I (frameConn F j p q) x (F i x)) (f x) -
        soAction (fun p q ↦ mvfderiv I (frameConn F i p q) x (F j x)) (f x) +
        ((soAction (fun p q ↦ frameConn F i p q x) *
            soAction (fun p q ↦ frameConn F j p q x)) (f x) -
          (soAction (fun p q ↦ frameConn F j p q x) *
            soAction (fun p q ↦ frameConn F i p q x)) (f x)) -
        soAction (fun p q ↦
          ∑ m : Fin n, (frameConn F i m j x - frameConn F j m i x) *
            frameConn F m p q x) (f x)) := by abel
  rw [hcomb, hmvf_bracket, zero_add]

/-- **Weitzenböck–Lichnerowicz identity in a local orthonormal frame**:
`D² f = ∇*∇ f + (1/4)(∑ R_{ijij}) f + (1/8) ∑ R_{ijpq} c_i c_j ĉ_p ĉ_q f`. -/
theorem frameDirac_frameDirac_eq_frameHodgeLaplacian [T2Space M] {n : ℕ} {U : Set M}
    (hU : IsOpen U) {F : Fin n → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    {f : M → ExteriorSpace n} (hf : ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞ f U)
    {x : M} (hx : x ∈ U) :
    frameDirac F (frameDirac F f) x = frameHodgeLaplacian F f x := by
  have hds : ∀ j : Fin n,
      MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) (frameExtCovDeriv F j f) x :=
    fun j ↦ ((contMDiffOn_frameExtCovDeriv hU hF hf j).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdirac_step : frameDirac F (frameDirac F f) x =
      ∑ i : Fin n, ∑ j : Fin n, (cliffL i * cliffL j) (frameExtCovDeriv₂ F i j f x) := by
    have h1 : ∀ i : Fin n,
        frameExtCovDeriv F i (frameDirac F f) x =
          ∑ j : Fin n, cliffL j (frameExtCovDeriv F i (frameExtCovDeriv F j f) x) +
          ∑ j : Fin n, ∑ p : Fin n,
            frameConn F i p j x • cliffL p (frameExtCovDeriv F j f x) := by
      intro i
      let L : Fin n → ExteriorSpace n →L[ℝ] ExteriorSpace n :=
        fun j ↦ LinearMap.toContinuousLinearMap (cliffL j)
      have hLmd : ∀ j : Fin n, MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n)
          (fun y ↦ L j (frameExtCovDeriv F j f y)) x :=
        fun j ↦ (L j).differentiableAt.mdifferentiableAt.comp x (hds j)
      have hfd : frameDirac F f =
          fun y ↦ ∑ j : Fin n, L j (frameExtCovDeriv F j f y) := by funext y; rfl
      rw [frameExtCovDeriv, hfd, mvfderiv_fun_sum (fun j _ ↦ hLmd j),
        sum_apply, map_sum, ← sum_add_distrib]
      have hterm : ∀ j : Fin n,
          mvfderiv I (fun y ↦ L j (frameExtCovDeriv F j f y)) x (F i x) +
            soAction (fun p q ↦ frameConn F i p q x) (L j (frameExtCovDeriv F j f x)) =
          cliffL j (frameExtCovDeriv F i (frameExtCovDeriv F j f) x) +
            ∑ p : Fin n, frameConn F i p j x • cliffL p (frameExtCovDeriv F j f x) := by
        intro j
        have hcomp : (fun y ↦ L j (frameExtCovDeriv F j f y)) =
            (⇑(L j) ∘ frameExtCovDeriv F j f) := rfl
        rw [hcomp, (L j).mvfderiv_comp_apply (hds j)]
        have hcomm := congrArg (fun T : Module.End ℝ (ExteriorSpace n) ↦
          T (frameExtCovDeriv F j f x))
          (soAction_comm_cliffL (fun p q ↦ frameConn F i p q x)
            (frameConn_skew hU hF horth hx i) j)
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.sum_apply,
          LinearMap.smul_apply] at hcomm
        have hmove : soAction (fun p q ↦ frameConn F i p q x)
              (cliffL j (frameExtCovDeriv F j f x)) =
            cliffL j (soAction (fun p q ↦ frameConn F i p q x) (frameExtCovDeriv F j f x)) +
              ∑ p : Fin n, frameConn F i p j x • cliffL p (frameExtCovDeriv F j f x) :=
          eq_add_of_sub_eq' hcomm
        have houter : cliffL j (frameExtCovDeriv F i (frameExtCovDeriv F j f) x) =
            cliffL j (mvfderiv I (frameExtCovDeriv F j f) x (F i x)) +
              cliffL j (soAction (fun p q ↦ frameConn F i p q x)
                (frameExtCovDeriv F j f x)) := by
          rw [frameExtCovDeriv, map_add]
        change cliffL j (mvfderiv I (frameExtCovDeriv F j f) x (F i x)) +
          soAction (fun p q ↦ frameConn F i p q x) (cliffL j (frameExtCovDeriv F j f x)) = _
        rw [hmove, houter]; abel
      simp_rw [hterm, sum_add_distrib]
    simp only [frameDirac, h1, map_add, map_sum, map_smul, sum_add_distrib]
    have hreidx :
        (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
          frameConn F i p j x • cliffL i (cliffL p (frameExtCovDeriv F j f x))) =
        -(∑ i : Fin n, ∑ j : Fin n, (cliffL i * cliffL j)
          (∑ p : Fin n, frameConn F i p j x • frameExtCovDeriv F p f x)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, mul_apply_eq_comp, frameConn_skew hU hF horth hx i j p, neg_smul]
    rw [hreidx]
    simp_rw [frameExtCovDeriv₂, map_sub, sum_sub_distrib, mul_apply_eq_comp, sub_eq_add_neg]
  rw [hdirac_step]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n,
        (cliffL i * cliffL j) (frameExtCovDeriv₂ F i j f x)) =
      frameRoughLaplacian F f x +
        (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, (cliffL i * cliffL j)
          (frameExtCovDeriv₂ F i j f x - frameExtCovDeriv₂ F j i f x) := by
    have hdouble : (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n,
          (cliffL i * cliffL j) (frameExtCovDeriv₂ F i j f x)) =
        (2 : ℝ) • frameRoughLaplacian F f x +
        ∑ i : Fin n, ∑ j : Fin n, (cliffL i * cliffL j)
          (frameExtCovDeriv₂ F i j f x - frameExtCovDeriv₂ F j i f x) := by
      have hsym : (∑ i : Fin n, ∑ j : Fin n,
            (cliffL i * cliffL j + cliffL j * cliffL i) (frameExtCovDeriv₂ F i j f x)) =
          (2 : ℝ) • frameRoughLaplacian F f x := by
        simp_rw [cliffL_anticomm, LinearMap.smul_apply, one_apply_eq_self]
        have hcol : ∀ i : Fin n,
            (∑ j : Fin n, (if i = j then (-2 : ℝ) else 0) • frameExtCovDeriv₂ F i j f x) =
            (-2 : ℝ) • frameExtCovDeriv₂ F i i f x := fun i ↦ by
          rw [sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact False.elim (h (Finset.mem_univ i))
        simp_rw [hcol, ← smul_sum, frameRoughLaplacian, smul_neg, neg_smul]
      rw [← hsym, two_smul]
      have hswap : (∑ i : Fin n, ∑ j : Fin n,
            (cliffL j * cliffL i) (frameExtCovDeriv₂ F i j f x)) =
          ∑ i : Fin n, ∑ j : Fin n, (cliffL i * cliffL j) (frameExtCovDeriv₂ F j i f x) :=
        sum_comm
      simp_rw [LinearMap.add_apply, map_sub, sum_add_distrib, sum_sub_distrib, hswap]
      abel
    apply smul_right_injective (M := ExteriorSpace n) (r := (2 : ℝ)) two_ne_zero
    dsimp only
    rw [smul_add, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
    exact hdouble
  rw [hsplit]
  simp_rw [frameExtCovDeriv₂_sub_swap hU hF horth hf hx]
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := I)
    (M := M)).torsion
  have hR_skew1 : ∀ i j p q : Fin n, frameCurv F i j p q x = -frameCurv F j i p q x :=
    fun i j p q ↦ cov.riemannCurvatureTensor_antisymm_first x (F i x) (F j x) (F q x) (F p x)
  have hR_skew2 : ∀ i j p q : Fin n, frameCurv F i j p q x = -frameCurv F i j q p x :=
    fun i j p q ↦ CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (cov := cov) hmc x (F i x) (F j x) (F q x) (F p x)
  have hR_pair : ∀ i j p q : Fin n, frameCurv F i j p q x = frameCurv F p q i j x := by
    intro i j p q
    have h := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs
      (cov := cov) hmc htor x (F i x) (F j x) (F q x) (F p x)
    have h1 := cov.riemannCurvatureTensor_antisymm_first x (F q x) (F p x) (F i x) (F j x)
    have h2 := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (cov := cov) hmc x (F p x) (F q x) (F i x) (F j x)
    simp only [frameCurv_def]
    linarith
  have hR_bianchi : ∀ i j p q : Fin n,
      frameCurv F i j p q x + frameCurv F j p i q x + frameCurv F p i j q x = 0 := by
    intro i j p q
    have h := cov.riemannCurvatureTensor_cyclic_eq_zero htor x (F i x) (F j x) (F p x) (F q x)
    rw [frameCurv_def, frameCurv_def, frameCurv_def,
      CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
        (cov := cov) hmc x (F i x) (F j x) (F q x) (F p x),
      CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
        (cov := cov) hmc x (F j x) (F p x) (F q x) (F i x),
      CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
        (cov := cov) hmc x (F p x) (F i x) (F q x) (F j x)]
    linarith
  have hcurv_alg :
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
        (cliffL i * cliffL j) (soAction (fun p q ↦ frameCurv F i j p q x) (f x)) =
      ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, frameCurv F i j i j x) • f x +
      (1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        frameCurv F i j p q x • ((cliffL i * cliffL j * cliffR p * cliffR q) (f x)) := by
    have hlich := congrArg (fun L : Module.End ℝ (ExteriorSpace n) ↦ L (f x))
      (lichnerowicz_quartic_eq_scalar (fun i j p q ↦ frameCurv F i j p q x)
        hR_skew1 hR_pair hR_bianchi)
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, one_apply_eq_self] at hlich
    have hso : ∀ i j : Fin n,
        (cliffL i * cliffL j) (soAction (fun p q ↦ frameCurv F i j p q x) (f x)) =
        (1 / 4 : ℝ) • ∑ p : Fin n, ∑ q : Fin n,
          frameCurv F i j p q x •
            ((cliffL i * cliffL j * cliffR p * cliffR q) (f x) -
              (cliffL i * cliffL j * cliffL p * cliffL q) (f x)) := by
      intro i j
      rw [← mul_apply_eq_comp, soAction_def, soAction_eq_clifford _ (hR_skew2 i j),
        mul_smul_comm]
      simp only [LinearMap.smul_apply, mul_sum, mul_smul_comm, mul_sub, mul_assoc,
        LinearMap.sum_apply, LinearMap.sub_apply]
    simp_rw [hso, ← smul_sum, smul_smul, smul_sub, sum_sub_distrib]
    rw [show (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 8 by norm_num, smul_sub]
    have hneg_lich :
        -((1 / 8 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          frameCurv F i j p q x • (cliffL i * cliffL j * cliffL p * cliffL q) (f x)) =
        ((1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, frameCurv F i j i j x) • f x := by
      rw [← neg_smul]
      exact hlich
    rw [sub_eq_add_neg, hneg_lich, add_comm]
  rw [hcurv_alg, frameHodgeLaplacian, add_assoc]

/-! ### 3. Identification of `d`, `d*`, and `Δ` in a local orthonormal frame -/

private theorem ofFinEmbEquiv_erase_eq_removeNth {r n : ℕ} {S : Finset (Fin n)}
    (hS : S.card = r + 1) (a : Fin (r + 1)) :
    let u := Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hS⟩
    have hcard' : (S.erase (u a)).card = r := by
      have hmem : u a ∈ S :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S, hS⟩ (u a)).mp
          (Set.mem_range_self a)
      rw [card_erase_of_mem hmem, hS]; omega
    (Set.powersetCard.ofFinEmbEquiv.symm ⟨S.erase (u a), hcard'⟩ : Fin r → Fin n) =
      a.removeNth u := by
  intro u hcard'
  let w := Set.powersetCard.ofFinEmbEquiv.symm ⟨S.erase (u a), hcard'⟩
  have hu_mem : ∀ c : Fin (r + 1), u c ∈ S := fun c ↦
    (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S, hS⟩ (u c)).mp (mem_range_self c)
  have hmono : StrictMono (a.removeNth u) := u.strictMono.comp (Fin.strictMono_succAbove a)
  have hrg : Set.range (a.removeNth u) = Set.range w := by
    ext j
    rw [show (j ∈ Set.range w ↔ j ∈ S.erase (u a)) from
      powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S.erase (u a), hcard'⟩ j]
    simp only [Set.mem_range, Fin.removeNth, mem_erase]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨hne, hjS⟩ ↦ ?_⟩
    · subst hb; exact ⟨u.injective.ne (Fin.succAbove_ne a b), hu_mem _⟩
    · obtain ⟨c, rfl⟩ : ∃ c, u c = j :=
        (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S, hS⟩ j).mpr hjS
      have hca : c ≠ a := fun h ↦ hne (h ▸ rfl)
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hca
      exact ⟨b, rfl⟩
  exact (strictMono_eq_of_range_eq hmono w.strictMono hrg).symm

/-- Exterior derivative in a smooth local orthonormal frame:
`formToExtFrame F (r + 1) (mextDeriv α) x = frameExtDeriv F (formToExtFrame F r α) x`. -/
theorem formToExtFrame_mextDeriv {n : ℕ} {U : Set M} (hU : IsOpen U)
    {F : Fin n → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    (r : ℕ) (α : SmoothForm I M ℝ r) {x : M} (hx : x ∈ U) :
    formToExtFrame F (r + 1) (mextDeriv α.1) x =
      frameExtDeriv F (formToExtFrame F r α.1) x := by
  have hFmd : ∀ a : Fin n,
      MDifferentiableAt I I.tangent (fun y ↦ TotalSpace.mk' E y (F a y)) x := fun a ↦
    ((hF.contMDiffOn a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hf_sm : ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞ (formToExtFrame F r α.1) U :=
    contMDiffOn_formToExtFrame (fun i ↦ hF.contMDiffOn i) r α
  have hfx : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n) (formToExtFrame F r α.1) x :=
    (hf_sm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hinner_wedge_right : ∀ (T : Finset (Fin n)) (i : Fin n) (y : ExteriorSpace n),
      ⟪extBasis T, extWedge i y⟫_ℝ = ⟪extContract i (extBasis T), y⟫_ℝ := by
    intro T i y; rw [real_inner_comm, inner_extWedge_eq_inner_extContract, real_inner_comm]
  ext S; rw [formToExtFrame_apply_coord, ← inner_extBasis_left (S := S)]
  simp only [frameExtDeriv, inner_sum, hinner_wedge_right, extContract_extBasis]
  split_ifs with hS
  · let u := powersetCard.ofFinEmbEquiv.symm ⟨S, hS⟩
    have hu_mem : ∀ a : Fin (r + 1), u a ∈ S := fun a ↦
      (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S, hS⟩ (u a)).mp (mem_range_self a)
    have hpos_u : ∀ a : Fin (r + 1), (S.filter (· < u a)).card = a.val :=
      fun a ↦ card_filter_lt_ofFinEmbEquiv hS a
    have hcard_erase : ∀ a : Fin (r + 1), (S.erase (u a)).card = r := fun a ↦ by
      rw [card_erase_of_mem (hu_mem a), hS]; omega
    have herase_emb : ∀ a : Fin (r + 1),
        (Set.powersetCard.ofFinEmbEquiv.symm ⟨S.erase (u a), hcard_erase a⟩ : Fin r → Fin n) =
        a.removeNth u := fun a ↦ ofFinEmbEquiv_erase_eq_removeNth hS a
    have hsum_in_S : (∑ i : Fin n,
        ⟪if i ∈ S then koszulSign S i • extBasis (S.erase i) else 0,
          frameExtCovDeriv F i (formToExtFrame F r α.1) x⟫_ℝ) =
        ∑ a : Fin (r + 1), (-1 : ℝ) ^ a.val *
          ⟪extBasis (S.erase (u a)),
            frameExtCovDeriv F (u a) (formToExtFrame F r α.1) x⟫_ℝ := by
      rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i ∈ S)]
      have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ S),
          ⟪if i ∈ S then koszulSign S i • extBasis (S.erase i) else 0,
            frameExtCovDeriv F i (formToExtFrame F r α.1) x⟫_ℝ) = 0 :=
        sum_eq_zero fun i hi ↦ by simp [(mem_filter.mp hi).2]
      rw [hzero, add_zero]
      refine (sum_bij (fun a _ ↦ u a)
        (fun a _ ↦ mem_filter.mpr ⟨Finset.mem_univ _, hu_mem a⟩)
        (fun _ _ _ _ h ↦ u.injective h)
        (fun i hi ↦ by
          obtain ⟨a, ha⟩ : ∃ a, u a = i :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S, hS⟩ i).mpr
              (mem_filter.mp hi).2
          exact ⟨a, Finset.mem_univ _, ha⟩)
        (fun a _ ↦ by
          simp only [hu_mem a, ↓reduceIte, real_inner_smul_left, koszulSign_def, hpos_u a])).symm
    rw [hsum_in_S]
    simp_rw [frameExtCovDeriv, inner_add_right, mul_add, sum_add_distrib]
    have hderiv_part : (∑ a : Fin (r + 1), (-1 : ℝ) ^ a.val *
          ⟪extBasis (S.erase (u a)), mvfderiv I (formToExtFrame F r α.1) x (F (u a) x)⟫_ℝ) =
        ∑ a : Fin (r + 1), (-1 : ℤ) ^ a.val •
          mvfderiv I (fun y ↦ α.1 y (a.removeNth (fun i ↦ F (u i) y))) x (F (u a) x) := by
      refine sum_congr rfl fun a _ ↦ ?_
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      congr 1
      let L : ExteriorSpace n →L[ℝ] ℝ := innerSL ℝ (extBasis (S.erase (u a)))
      have hL := L.mvfderiv_comp_apply (v := F (u a) x) hfx
      have hcoord : (⇑L ∘ formToExtFrame F r α.1) =
          fun y ↦ α.1 y (a.removeNth (fun i ↦ F (u i) y)) := by
        funext y
        simp only [Function.comp_apply, L, innerSL_apply_apply, inner_extBasis_left,
          formToExtFrame_apply_coord, hcard_erase a, ↓reduceDIte, herase_emb a]
        rfl
      rw [← hcoord]
      exact hL.symm
    cases r with
    | zero =>
      have hso_zero : (∑ a : Fin 1, (-1 : ℝ) ^ a.val *
          ⟪extBasis (S.erase (u a)), soAction (fun p q ↦ frameConn F (u a) p q x)
            (formToExtFrame F 0 α.1 x)⟫_ℝ) = 0 := by
        refine sum_eq_zero fun a _ ↦ ?_
        rw [card_eq_zero.mp (hcard_erase a)]
        simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
          real_inner_smul_right, mul_apply_eq_comp, hinner_wedge_right, extContract_extBasis]
        simp
      rw [hderiv_part, hso_zero, add_zero, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
      have h0 := mextDeriv_ofFunction_apply (I := I) (fun y ↦ α.1 y 0) x (F (u 0) x)
      rw [← RoughForm.eq_ofFunction (I := I) (F := ℝ) α.1] at h0
      have hv : (fun i : Fin 1 ↦ F (u i) x) = ![F (u 0) x] := funext fun i ↦ by fin_cases i; rfl
      have hrem : (fun y ↦ α.1 y (Fin.removeNth 0 (fun i ↦ F (u i) y))) = fun y ↦ α.1 y 0 :=
        funext fun y ↦ congrArg (α.1 y) (Subsingleton.elim _ _)
      rw [hv, hrem, mvfderiv_apply_eq_mfderiv_apply]; exact h0
    | succ m =>
      rw [SmoothForm.mextDeriv_apply_vectorField (V := fun a y ↦ F (u a) y)
        (fun a ↦ hFmd (u a)), hderiv_part, sub_eq_add_neg]
      refine congrArg (_ + ·) ?_
      have hso_term : ∀ a : Fin (m + 1 + 1),
          ⟪extBasis (S.erase (u a)), soAction (fun p q ↦ frameConn F (u a) p q x)
            (formToExtFrame F (m + 1) α.1 x)⟫_ℝ =
          -(∑ b : Fin (m + 1), (-1 : ℝ) ^ b.val *
            α.1 x (Matrix.vecCons
              (CovariantDerivative.leviCivitaConnection I M (F (a.removeNth u b)) x (F (u a) x))
              (b.removeNth (a.removeNth (fun i ↦ F (u i) x))))) := by
        intro a
        have hSa : (S.erase (u a)).card = m + 1 := hcard_erase a
        let ua := Set.powersetCard.ofFinEmbEquiv.symm ⟨S.erase (u a), hSa⟩
        have hua_eq : (ua : Fin (m + 1) → Fin n) = a.removeNth u := herase_emb a
        have hua_mem : ∀ b : Fin (m + 1), ua b ∈ S.erase (u a) := fun b ↦
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S.erase (u a), hSa⟩ (ua b)).mp
            (Set.mem_range_self b)
        simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
          real_inner_smul_right, mul_apply_eq_comp, hinner_wedge_right, extContract_extBasis]
        rw [← sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n ↦ p ∈ S.erase (u a))]
        have hzero : (∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p ∉ S.erase (u a)),
            ∑ q : Fin n, frameConn F (u a) p q x *
              ⟪if p ∈ S.erase (u a) then koszulSign (S.erase (u a)) p •
                  extBasis ((S.erase (u a)).erase p) else 0,
                extContract q (formToExtFrame F (m + 1) α.1 x)⟫_ℝ) = 0 :=
          sum_eq_zero fun p hp ↦ sum_eq_zero fun q _ ↦ by simp [(mem_filter.mp hp).2]
        rw [hzero, add_zero, ← sum_neg_distrib]
        refine (sum_bij (fun b _ ↦ ua b)
          (fun b _ ↦ mem_filter.mpr ⟨Finset.mem_univ _, hua_mem b⟩)
          (fun _ _ _ _ h ↦ ua.injective h)
          (fun p hp ↦ by
            obtain ⟨b, hb⟩ : ∃ b, ua b = p :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S.erase (u a), hSa⟩ p).mpr
                (mem_filter.mp hp).2
            exact ⟨b, Finset.mem_univ _, hb⟩)
          (fun b _ ↦ ?_)).symm
        have hmem : ua b ∈ S.erase (u a) := hua_mem b
        have hSab : ((S.erase (u a)).erase (ua b)).card = m := by
          rw [card_erase_of_mem hmem, hSa]; omega
        have hpos_b : ((S.erase (u a)).filter (· < ua b)).card = b.val :=
          card_filter_lt_ofFinEmbEquiv hSa b
        have hrem_ab :
            (Set.powersetCard.ofFinEmbEquiv.symm ⟨(S.erase (u a)).erase (ua b), hSab⟩ :
              Fin m → Fin n) = b.removeNth ua := ofFinEmbEquiv_erase_eq_removeNth hSa b
        let eB := frameOrthonormalBasis hF horth hx
        have hvec_exp :
            CovariantDerivative.leviCivitaConnection I M (F (ua b)) x (F (u a) x) =
              ∑ q : Fin n, frameConn F (u a) q (ua b) x • F q x := by
          simpa [eB, frameConn, real_inner_comm] using
            (eB.sum_repr'
              (CovariantDerivative.leviCivitaConnection I M (F (ua b)) x (F (u a) x))).symm
        have hcons_sum :
            α.1 x (Matrix.vecCons
              (CovariantDerivative.leviCivitaConnection I M (F (a.removeNth u b)) x (F (u a) x))
              (b.removeNth (a.removeNth (fun i ↦ F (u i) x)))) =
            ∑ q : Fin n, frameConn F (u a) q (ua b) x *
              α.1 x (Matrix.vecCons (eB q) (eB ∘ Set.powersetCard.ofFinEmbEquiv.symm
                ⟨(S.erase (u a)).erase (ua b), hSab⟩)) := by
          have h1 : a.removeNth u b = ua b := (congrFun hua_eq b).symm
          have h2 : b.removeNth (a.removeNth (fun i ↦ F (u i) x)) =
              eB ∘ powersetCard.ofFinEmbEquiv.symm ⟨(S.erase (u a)).erase (ua b), hSab⟩ := by
            funext c
            rw [Function.comp_apply, hrem_ab, frameOrthonormalBasis_apply]
            simp only [Fin.removeNth, hua_eq]
          rw [h1, h2, hvec_exp]
          let tail := eB ∘ powersetCard.ofFinEmbEquiv.symm
            ⟨(S.erase (u a)).erase (ua b), hSab⟩
          have hlin : (α.1 x).toAlternatingMap.toMultilinearMap
              (Function.update (Matrix.vecCons (0 : TangentSpace I x) tail) 0
                (∑ q : Fin n, frameConn F (u a) q (ua b) x • F q x)) =
              ∑ q : Fin n, (α.1 x).toAlternatingMap.toMultilinearMap
                (Function.update (Matrix.vecCons (0 : TangentSpace I x) tail) 0
                  (frameConn F (u a) q (ua b) x • F q x)) :=
            MultilinearMap.map_update_sum _ Finset.univ 0 _ _
          have hupd0 : Function.update (Matrix.vecCons (0 : TangentSpace I x) tail) 0
                (∑ q : Fin n, frameConn F (u a) q (ua b) x • F q x) =
              Matrix.vecCons (∑ q : Fin n, frameConn F (u a) q (ua b) x • F q x) tail := by
            funext c; cases c using Fin.cases <;> simp
          rw [← hupd0]
          change (α.1 x).toAlternatingMap.toMultilinearMap _ = _
          rw [hlin]
          refine sum_congr rfl fun q _ ↦ ?_
          have hupdq : Function.update (Matrix.vecCons (0 : TangentSpace I x) tail) 0
                (frameConn F (u a) q (ua b) x • F q x) =
              Function.update (Matrix.vecCons (eB q) tail) 0
                (frameConn F (u a) q (ua b) x • eB q) := by
            funext c; cases c using Fin.cases <;> simp [eB]
          rw [hupdq, MultilinearMap.map_update_smul]
          have hupdq' : Function.update (Matrix.vecCons (eB q) tail) 0 (eB q) =
              Matrix.vecCons (eB q) tail := by
            funext c; cases c using Fin.cases <;> simp
          rw [hupdq']; rfl
        rw [hcons_sum, mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun q _ ↦ ?_
        simp only [hmem, ↓reduceIte]
        rw [real_inner_smul_left, ← inner_extWedge_eq_inner_extContract,
          formToExtFrame_eq_formToExt hF horth (m + 1) α.1 hx,
          inner_extWedge_formToExt eB (α.1 x) ((S.erase (u a)).erase (ua b)) hSab q,
          koszulSign_def, hpos_b, frameConn_skew hU hF horth hx (u a) (ua b) q]
        ring
      have hrhs : (∑ a : Fin (m + 1 + 1), (-1 : ℝ) ^ a.val *
            ⟪extBasis (S.erase (u a)), soAction (fun p q ↦ frameConn F (u a) p q x)
              (formToExtFrame F (m + 1) α.1 x)⟫_ℝ) =
          -(∑ a : Fin (m + 1 + 1), ∑ b : Fin (m + 1), (-1 : ℝ) ^ a.val * ((-1 : ℝ) ^ b.val *
            α.1 x (Matrix.vecCons
              (CovariantDerivative.leviCivitaConnection I M (F (a.removeNth u b)) x (F (u a) x))
              (b.removeNth (a.removeNth (fun i ↦ F (u i) x)))))) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [hso_term a, mul_neg, mul_sum]
      rw [hrhs]
      congr 1
      have ht : (CovariantDerivative.leviCivitaConnection I M).IsTorsionFree :=
        (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
          (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I).torsion
      have hsplit_pair :
          (∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
            α.1 x (Matrix.vecCons (VectorField.mlieBracket I (F (u i.castSucc)) (F (u j.succ)) x)
              (j.removeNth (i.castSucc.removeNth (fun c ↦ F (u c) x))))) =
          (∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℝ) ^ (i + j : ℕ) *
            α.1 x (Matrix.vecCons
              (CovariantDerivative.leviCivitaConnection I M (F (u j.succ)) x (F (u i.castSucc) x))
              (j.removeNth (i.castSucc.removeNth (fun c ↦ F (u c) x))))) -
          (∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℝ) ^ (i + j : ℕ) *
            α.1 x (Matrix.vecCons
              (CovariantDerivative.leviCivitaConnection I M (F (u i.castSucc)) x (F (u j.succ) x))
              (j.removeNth (i.castSucc.removeNth (fun c ↦ F (u c) x))))) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_sub]
        congr 1
        rw [← (CovariantDerivative.isTorsionFree_iff _).mp ht
          (hFmd (u i.castSucc)) (hFmd (u j.succ))]
        let tail := j.removeNth (i.castSucc.removeNth (fun c ↦ F (u c) x))
        let v1 :=
          CovariantDerivative.leviCivitaConnection I M (F (u j.succ)) x (F (u i.castSucc) x)
        let v2 :=
          CovariantDerivative.leviCivitaConnection I M (F (u i.castSucc)) x (F (u j.succ) x)
        have hsub : Matrix.vecCons (v1 - v2) tail =
            Function.update (Matrix.vecCons v1 tail) 0 (v1 - v2) := by
          funext c; cases c using Fin.cases <;> simp
        rw [hsub]
        change (α.1 x).toAlternatingMap.toMultilinearMap
          (Function.update (Matrix.vecCons v1 tail) 0 (v1 - v2)) = _
        rw [MultilinearMap.map_update_sub]
        have h1 : Function.update (Matrix.vecCons v1 tail) 0 v1 = Matrix.vecCons v1 tail := by
          funext c; cases c using Fin.cases <;> simp
        have h2 : Function.update (Matrix.vecCons v1 tail) 0 v2 = Matrix.vecCons v2 tail := by
          funext c; cases c using Fin.cases <;> simp
        rw [h1, h2]
        rfl
      rw [hsplit_pair]
      have hpair_split :
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 1),
            (-1 : ℝ) ^ a.val * ((-1 : ℝ) ^ b.val *
              α.1 x (Matrix.vecCons
                (CovariantDerivative.leviCivitaConnection I M (F (a.removeNth u b)) x (F (u a) x))
                (b.removeNth (a.removeNth (fun i ↦ F (u i) x)))))) =
          (∑ a : Fin (m + 2), ∑ b ∈ univ.filter (fun b : Fin (m + 1) ↦ a.val ≤ b.val),
            (-1 : ℝ) ^ (a.val + b.val) *
              α.1 x (Matrix.vecCons
                (CovariantDerivative.leviCivitaConnection I M (F (a.removeNth u b)) x (F (u a) x))
                (b.removeNth (a.removeNth (fun i ↦ F (u i) x))))) +
          (∑ a : Fin (m + 2), ∑ b ∈ univ.filter (fun b : Fin (m + 1) ↦ b.val < a.val),
            (-1 : ℝ) ^ (a.val + b.val) *
              α.1 x (Matrix.vecCons
                (CovariantDerivative.leviCivitaConnection I M (F (a.removeNth u b)) x (F (u a) x))
                (b.removeNth (a.removeNth (fun i ↦ F (u i) x))))) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun a _ ↦ ?_
        rw [← sum_filter_add_sum_filter_not univ (fun b : Fin (m + 1) ↦ a.val ≤ b.val)]
        congr 1
        · exact sum_congr rfl fun b _ ↦ by rw [← mul_assoc, ← pow_add]
        · exact sum_congr (by ext b; simp [not_le]) fun b _ ↦ by rw [← mul_assoc, ← pow_add]
      rw [hpair_split, sub_eq_add_neg]
      congr 1
      · conv_rhs => rw [Fin.sum_univ_castSucc]
        have hlast :
            (∑ b ∈ univ.filter (fun b : Fin (m + 1) ↦ (Fin.last (m + 1)).val ≤ b.val),
              (-1 : ℝ) ^ ((Fin.last (m + 1)).val + b.val) *
                α.1 x (Matrix.vecCons
                  (CovariantDerivative.leviCivitaConnection I M
                    (F ((Fin.last (m + 1)).removeNth u b)) x (F (u (Fin.last (m + 1))) x))
                  (b.removeNth ((Fin.last (m + 1)).removeNth (fun i ↦ F (u i) x))))) = 0 :=
          sum_eq_zero fun b hb ↦ by
            have := (mem_filter.mp hb).2; simp only [Fin.val_last] at this; omega
        rw [hlast, add_zero]
        refine sum_congr rfl fun i _ ↦ ?_
        refine sum_congr (by
          ext j
          simp only [Finset.mem_Ici, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.val_castSucc, Fin.le_iff_val_le_val]) fun j hj ↦ ?_
        have hij : i ≤ j := Fin.le_def.mpr (by
          simpa [Fin.val_castSucc] using (mem_filter.mp hj).2)
        have hrem : i.castSucc.removeNth u j = u j.succ := by
          simp only [Fin.removeNth]
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hij)]
        rw [hrem]
        simp [Fin.val_castSucc]
      · rw [← sum_neg_distrib]
        conv_rhs => rw [Fin.sum_univ_succ]
        have hfirst :
            (∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) ↦ b.val < (0 : Fin (m + 2)).val),
              (-1 : ℝ) ^ ((0 : Fin (m + 2)).val + b.val) *
                α.1 x (Matrix.vecCons
                  (CovariantDerivative.leviCivitaConnection I M
                    (F ((0 : Fin (m + 2)).removeNth u b)) x (F (u 0) x))
                  (b.removeNth ((0 : Fin (m + 2)).removeNth (fun i ↦ F (u i) x))))) = 0 :=
          sum_eq_zero fun b hb ↦ by
            have := (mem_filter.mp hb).2; simp at this
        rw [hfirst, zero_add]
        have hswap_sum :
            (∑ j : Fin (m + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ j),
              (-1 : ℝ) ^ (j.succ.val + i.val) *
                α.1 x (Matrix.vecCons
                  (CovariantDerivative.leviCivitaConnection I M
                    (F (j.succ.removeNth u i)) x (F (u j.succ) x))
                  (i.removeNth (j.succ.removeNth (fun c ↦ F (u c) x))))) =
            ∑ i : Fin (m + 1), -(∑ j ≥ i, (-1 : ℝ) ^ (i + j : ℕ) *
              α.1 x (Matrix.vecCons
                (CovariantDerivative.leviCivitaConnection I M (F (u i.castSucc)) x (F (u j.succ) x))
                (j.removeNth (i.castSucc.removeNth (fun c ↦ F (u c) x))))) := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [← sum_neg_distrib]
          simp_rw [← sum_filter]
          refine sum_congr (by ext j; simp [Finset.mem_Ici]) fun j hj ↦ ?_
          have hij : i ≤ j := Finset.mem_Ici.mp hj
          have hrem : j.succ.removeNth u i = u i.castSucc := by
            simp only [Fin.removeNth]
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by
              simp only [Fin.val_castSucc, Fin.val_succ]; exact Nat.lt_succ_of_le hij))]
          have hrem2 : i.removeNth (j.succ.removeNth (fun c ↦ F (u c) x)) =
              j.removeNth (i.castSucc.removeNth (fun c ↦ F (u c) x)) := by
            funext c
            simp only [Fin.removeNth]
            refine congrArg (fun a ↦ F (u a) x) ?_
            apply Fin.ext
            simp only [Fin.succAbove]
            have hijv : i.val ≤ j.val := hij
            split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
          rw [hrem, hrem2, Fin.val_succ]
          have hpow : (-1 : ℝ) ^ (j.val + 1 + i.val) = -((-1 : ℝ) ^ (i.val + j.val)) := by
            rw [show j.val + 1 + i.val = (i.val + j.val) + 1 by omega, pow_succ]; ring
          rw [hpow, neg_mul]
        refine hswap_sum.symm.trans (sum_congr rfl fun j _ ↦ sum_congr ?_ fun _ _ ↦ rfl)
        ext i
        simp only [mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Nat.lt_succ_iff,
          Fin.le_iff_val_le_val]
  · refine (sum_eq_zero fun i _ ↦ ?_).symm
    split_ifs with hi
    · rw [real_inner_smul_left, frameExtCovDeriv, inner_add_right]
      have hcard_ne : (S.erase i).card ≠ r := by
        intro hc
        apply hS
        have := card_erase_add_one hi
        omega
      have hmvf :
          ⟪extBasis (S.erase i), mvfderiv I (formToExtFrame F r α.1) x (F i x)⟫_ℝ = 0 := by
        let L : ExteriorSpace n →L[ℝ] ℝ := innerSL ℝ (extBasis (S.erase i))
        have hL := L.mvfderiv_comp_apply (v := F i x) hfx
        have hzero_fn : (⇑L ∘ formToExtFrame F r α.1) = fun _ ↦ (0 : ℝ) := by
          funext y
          simp only [Function.comp_apply, L, innerSL_apply_apply, inner_extBasis_left,
            formToExtFrame_apply_coord, hcard_ne, ↓reduceDIte]
        rw [hzero_fn, mvfderiv_const, zero_apply] at hL
        exact hL.symm
      have hso : ⟪extBasis (S.erase i),
          soAction (fun p q ↦ frameConn F i p q x) (formToExtFrame F r α.1 x)⟫_ℝ = 0 := by
        simp only [formToExtFrame, map_sum, map_smul, inner_sum, real_inner_smul_right]
        refine sum_eq_zero fun s _ ↦ ?_
        rw [soAction_preserves_degree _ s.1 (S.erase i) (by rw [s.2]; exact Ne.symm hcard_ne),
          mul_zero]
      rw [hmvf, hso, add_zero, mul_zero]
    · simp

/-- Codifferential in a smooth positively oriented local orthonormal frame on a `4k`-manifold:
`formToExtFrame F r (d* β) x = frameCodiff F (formToExtFrame F (r + 1) β) x`. -/
theorem formToExtFrame_codifferential {k r l : ℕ} {U : Set M} (hU : IsOpen U)
    (o : Manifold.Orientation I M (Fin (4 * k)))
    {F : Fin (4 * k) → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    (hvol : ∀ (x : M) (hx : x ∈ U),
      riemannianVolumeForm o x (frameOrthonormalBasis hF horth hx) = 1)
    (hrl : r + 1 + l = 4 * k) (β : SmoothForm I M ℝ (r + 1)) {x : M} (hx : x ∈ U) :
    formToExtFrame F r (SmoothForm.codifferential o hrl β).1 x =
      frameCodiff F (formToExtFrame F (r + 1) β.1) x := by
  have hlr : l + 1 + r = 4 * k := by omega
  rw [SmoothForm.codifferential_apply o hrl hlr]
  have hodd : (-1 : ℝ) ^ (4 * k * (r + 2) + 1) = -1 := by
    rw [pow_succ, show 4 * k * (r + 2) = 2 * (2 * k * (r + 2)) by ring,
      (even_two_mul _).neg_one_pow]; ring
  have hsmul : ∀ (c : ℝ) (γ : SmoothForm I M ℝ r),
      formToExtFrame F r (c • γ).1 x = c • formToExtFrame F r γ.1 x := fun c γ ↦ by
    simp only [formToExtFrame, smul_sum, smul_smul]; rfl
  rw [hsmul, hodd, neg_one_smul]
  have hstar_frame : ∀ (p q : ℕ) (hpq : p + q = 4 * k) (γ : SmoothForm I M ℝ p)
      (y : M) (hy : y ∈ U),
      formToExtFrame F q (SmoothForm.hodgeStar o hpq γ).1 y =
        hodgeStarExt (4 * k) (formToExtFrame F p γ.1 y) := by
    intro p q hpq γ y hy
    let _ := o.fact_finrank_tangentSpace y
    have hvol_y : (o.orientationAt y).volumeForm (frameOrthonormalBasis hF horth hy) = 1 := by
      have hv := hvol y hy
      rwa [riemannianVolumeForm_apply] at hv
    rw [formToExtFrame_eq_formToExt hF horth q _ hy,
      formToExtFrame_eq_formToExt hF horth p _ hy, SmoothForm.coe_hodgeStar,
      RoughForm.hodgeStar_apply]
    exact formToExt_formHodgeStar_general (o.orientationAt y)
      (frameOrthonormalBasis hF horth hy) hvol_y
      (hpq.trans (o.fact_finrank_tangentSpace y).out.symm) (γ.1 y)
  rw [hstar_frame (l + 1) r hlr _ x hx, mextDerivₗ_apply,
    formToExtFrame_mextDeriv hU hF horth l (SmoothForm.hodgeStar o hrl β) hx]
  let Lstar : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
    LinearMap.toContinuousLinearMap (hodgeStarExt (4 * k))
  have hev : formToExtFrame F l (SmoothForm.hodgeStar o hrl β).1 =ᶠ[𝓝 x]
      (⇑Lstar ∘ formToExtFrame F (r + 1) β.1) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hstar_frame (r + 1) l hrl β y hy
  have hf_md : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace (4 * k))
      (formToExtFrame F (r + 1) β.1) x :=
    ((contMDiffOn_formToExtFrame (fun i ↦ hF.contMDiffOn i) (r + 1) β).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcov_comm : ∀ i : Fin (4 * k),
      frameExtCovDeriv F i (formToExtFrame F l (SmoothForm.hodgeStar o hrl β).1) x =
        hodgeStarExt (4 * k) (frameExtCovDeriv F i (formToExtFrame F (r + 1) β.1) x) := by
    intro i
    rw [frameExtCovDeriv_congr F i hev, frameExtCovDeriv, frameExtCovDeriv, map_add,
      Lstar.mvfderiv_comp_apply hf_md]
    congr 1
    exact (hodgeStarExt_comm_soAction (fun p q ↦ frameConn F i p q x)
      (frameConn_skew hU hF horth hx i) (formToExtFrame F (r + 1) β.1 x)).symm
  simp only [frameExtDeriv, frameCodiff, map_sum, hcov_comm, hodgeStarExt_extWedge_hodgeStarExt]

/-- **Local orthonormal frame Weitzenböck theorem**: on a `4k`-dimensional smooth oriented
Riemannian manifold, for any smooth `r`-form `α` (`r + l = 4 * k`) and any `x ∈ U`,
`formToExtFrame F r (Δ α) x = frameHodgeLaplacian F (formToExtFrame F r α) x`. -/
theorem formToExtFrame_hodgeLaplacian [T2Space M] {k r l : ℕ} {U : Set M} (hU : IsOpen U)
    (o : Manifold.Orientation I M (Fin (4 * k)))
    {F : Fin (4 * k) → (x : M) → TangentSpace I x}
    (hF : IsLocalFrameOn I E ∞ F U) (horth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ F i x))
    (hvol : ∀ (x : M) (hx : x ∈ U),
      riemannianVolumeForm o x (frameOrthonormalBasis hF horth hx) = 1)
    (hrl : r + l = 4 * k) (α : SmoothForm I M ℝ r) {x : M} (hx : x ∈ U) :
    formToExtFrame F r (SmoothForm.hodgeLaplacian o hrl α).1 x =
      frameHodgeLaplacian F (formToExtFrame F r α.1) x := by
  have hf_sm : ContMDiffOn I 𝓘(ℝ, ExteriorSpace (4 * k)) ∞ (formToExtFrame F r α.1) U :=
    contMDiffOn_formToExtFrame (fun i ↦ hF.contMDiffOn i) r α
  rw [← frameDirac_frameDirac_eq_frameHodgeLaplacian hU hF horth hf_sm hx]
  have hcodiff_zero_deg : ∀ γ : SmoothForm I M ℝ 0, ∀ y ∈ U,
      frameCodiff F (formToExtFrame F 0 γ.1) y = 0 := by
    intro γ y hy
    have hγ_sm := contMDiffOn_formToExtFrame (fun i ↦ hF.contMDiffOn i) 0 γ
    have hγ_md : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace (4 * k))
        (formToExtFrame F 0 γ.1) y :=
      (hγ_sm.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    simp only [frameCodiff, neg_eq_zero]
    refine sum_eq_zero fun i _ ↦ ?_
    ext S
    rw [← inner_extBasis_left, ← inner_extWedge_eq_inner_extContract, extWedge_extBasis]
    split_ifs with hi
    · simp
    · rw [real_inner_smul_left, frameExtCovDeriv, inner_add_right]
      have hcard_ne : (insert i S).card ≠ 0 := by simp
      have h1 :
          ⟪extBasis (insert i S), mvfderiv I (formToExtFrame F 0 γ.1) y (F i y)⟫_ℝ = 0 := by
        let L : ExteriorSpace (4 * k) →L[ℝ] ℝ := innerSL ℝ (extBasis (insert i S))
        have hL := L.mvfderiv_comp_apply (v := F i y) hγ_md
        have hz : (⇑L ∘ formToExtFrame F 0 γ.1) = fun _ ↦ (0 : ℝ) := by
          funext z
          simp only [Function.comp_apply, L, innerSL_apply_apply, inner_extBasis_left,
            formToExtFrame_apply_coord, hcard_ne, ↓reduceDIte]
        rw [hz, mvfderiv_const, zero_apply] at hL
        exact hL.symm
      have h2 : ⟪extBasis (insert i S),
          soAction (fun p q ↦ frameConn F i p q y) (formToExtFrame F 0 γ.1 y)⟫_ℝ = 0 := by
        simp only [formToExtFrame, map_sum, map_smul, inner_sum, real_inner_smul_right]
        exact sum_eq_zero fun s _ ↦ by
          rw [soAction_preserves_degree _ s.1 (insert i S) (by rw [s.2]; exact Ne.symm hcard_ne),
            mul_zero]
      rw [h1, h2, add_zero, mul_zero]; rfl
  have hext_top_deg : ∀ {d : ℕ} (hd : d = 4 * k) (γ : SmoothForm I M ℝ d), ∀ y ∈ U,
      frameExtDeriv F (formToExtFrame F d γ.1) y = 0 := by
    intro d hd γ y hy
    rw [← formToExtFrame_mextDeriv hU hF horth d γ hy]
    ext S
    have hcard_ne : S.card ≠ d + 1 := by
      have : S.card ≤ 4 * k := by simpa using card_le_univ S
      omega
    simp only [formToExtFrame_apply_coord, hcard_ne, ↓reduceDIte]; rfl
  have hdd_zero : ∀ (p : ℕ) (γ : SmoothForm I M ℝ p),
      frameExtDeriv F (formToExtFrame F (p + 1) (mextDerivₗ I p γ).1) x = 0 := by
    intro p γ
    rw [← formToExtFrame_mextDeriv hU hF horth (p + 1) (mextDerivₗ I p γ) hx]
    have h0 : mextDeriv (mextDerivₗ I p γ).1 = 0 := by
      rw [mextDerivₗ_apply]
      exact SmoothForm.mextDeriv_mextDeriv γ
    rw [h0]
    ext S; rw [formToExtFrame_apply_coord]; split_ifs <;> rfl
  cases r with
  | zero =>
    cases l with
    | zero =>
      rw [SmoothForm.hodgeLaplacian_zero_zero]
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.mul_zero, frameDirac, Finset.univ_eq_empty, sum_empty]
      ext S; rw [formToExtFrame_apply_coord]; split_ifs <;> rfl
    | succ l' =>
      rw [SmoothForm.hodgeLaplacian_zero_add_one o hrl (by omega)]
      have hev : frameDirac F (formToExtFrame F 0 α.1) =ᶠ[𝓝 x]
          formToExtFrame F 1 (mextDerivₗ I 0 α).1 := by
        filter_upwards [hU.mem_nhds hx] with y hy
        rw [frameDirac_eq_add, hcodiff_zero_deg α y hy, add_zero, mextDerivₗ_apply,
          formToExtFrame_mextDeriv hU hF horth 0 α hy]
      have hcongr : frameDirac F (frameDirac F (formToExtFrame F 0 α.1)) x =
          frameDirac F (formToExtFrame F 1 (mextDerivₗ I 0 α).1) x := by
        simp only [frameDirac]
        exact sum_congr rfl fun i _ ↦ by rw [frameExtCovDeriv_congr F i hev]
      rw [hcongr, frameDirac_eq_add, hdd_zero 0 α]
      conv_rhs => rw [zero_add]
      exact formToExtFrame_codifferential hU o hF horth hvol
        (show 0 + 1 + l' = 4 * k by omega) (mextDerivₗ I 0 α) hx
  | succ r' =>
    cases l with
    | zero =>
      rw [SmoothForm.hodgeLaplacian_add_one_zero]
      have hr4k : r' + 1 = 4 * k := by omega
      have hev : frameDirac F (formToExtFrame F (r' + 1) α.1) =ᶠ[𝓝 x]
          formToExtFrame F r' (SmoothForm.codifferential o hrl α).1 := by
        filter_upwards [hU.mem_nhds hx] with y hy
        rw [frameDirac_eq_add, ← formToExtFrame_codifferential hU o hF horth hvol hrl α hy,
          hext_top_deg hr4k α y hy, zero_add]
      have hcongr : frameDirac F (frameDirac F (formToExtFrame F (r' + 1) α.1)) x =
          frameDirac F (formToExtFrame F r' (SmoothForm.codifferential o hrl α).1) x := by
        simp only [frameDirac]
        exact sum_congr rfl fun i _ ↦ by rw [frameExtCovDeriv_congr F i hev]
      rw [hcongr, frameDirac_eq_add]
      have hcc :
          frameCodiff F (formToExtFrame F r' (SmoothForm.codifferential o hrl α).1) x = 0 := by
        cases r' with
        | zero => exact hcodiff_zero_deg _ x hx
        | succ r'' =>
          rw [← formToExtFrame_codifferential hU o hF horth hvol (l := 1)
            (show r'' + 1 + 1 = 4 * k by omega) (SmoothForm.codifferential o hrl α) hx,
            SmoothForm.codifferential_codifferential]
          ext S; rw [formToExtFrame_apply_coord]; split_ifs <;> rfl
      rw [hcc, add_zero, ← formToExtFrame_mextDeriv hU hF horth r' _ hx, mextDerivₗ_apply]
    | succ l' =>
      rw [SmoothForm.hodgeLaplacian_add_one_add_one o hrl (by omega)]
      let dα := mextDerivₗ I (r' + 1) α
      let dstarα := SmoothForm.codifferential o (show r' + 1 + (l' + 1) = 4 * k by omega) α
      have hev : frameDirac F (formToExtFrame F (r' + 1) α.1) =ᶠ[𝓝 x]
          fun y ↦ formToExtFrame F (r' + 2) dα.1 y + formToExtFrame F r' dstarα.1 y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        rw [frameDirac_eq_add,
          ← formToExtFrame_mextDeriv hU hF horth (r' + 1) α hy, ← mextDerivₗ_apply,
          ← formToExtFrame_codifferential hU o hF horth hvol
            (show r' + 1 + (l' + 1) = 4 * k by omega) α hy]
      have hmd1 : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace (4 * k))
          (formToExtFrame F (r' + 2) dα.1) x :=
        ((contMDiffOn_formToExtFrame (fun i ↦ hF.contMDiffOn i) (r' + 2) dα).contMDiffAt
          (hU.mem_nhds hx)).mdifferentiableAt (by simp)
      have hmd2 : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace (4 * k))
          (formToExtFrame F r' dstarα.1) x :=
        ((contMDiffOn_formToExtFrame (fun i ↦ hF.contMDiffOn i) r' dstarα).contMDiffAt
          (hU.mem_nhds hx)).mdifferentiableAt (by simp)
      have hcongr : frameDirac F (frameDirac F (formToExtFrame F (r' + 1) α.1)) x =
          frameDirac F (formToExtFrame F (r' + 2) dα.1) x +
            frameDirac F (formToExtFrame F r' dstarα.1) x := by
        simp only [frameDirac]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [frameExtCovDeriv_congr F i hev, frameExtCovDeriv_add F i hmd1 hmd2, map_add]
      rw [hcongr, frameDirac_eq_add, frameDirac_eq_add, hdd_zero (r' + 1) α, zero_add]
      have hcc : frameCodiff F (formToExtFrame F r' dstarα.1) x = 0 := by
        cases r' with
        | zero => exact hcodiff_zero_deg dstarα x hx
        | succ r'' =>
          rw [← formToExtFrame_codifferential hU o hF horth hvol (l := l' + 2)
            (show r'' + 1 + (l' + 2) = 4 * k by omega) dstarα hx,
            SmoothForm.codifferential_codifferential]
          ext S; rw [formToExtFrame_apply_coord]; split_ifs <;> rfl
      rw [hcc, add_zero,
        ← formToExtFrame_codifferential hU o hF horth hvol (l := l')
          (show r' + 1 + 1 + l' = 4 * k by omega) dα hx,
        ← formToExtFrame_mextDeriv hU hF horth r' dstarα hx, ← mextDerivₗ_apply]
      ext S
      simp only [PiLp.add_apply, formToExtFrame_apply_coord]
      split_ifs <;> simp [dα, dstarα]

end LocalFrameWeitzenbock

end TauCeti
