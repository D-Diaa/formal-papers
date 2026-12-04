/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.MixtureFrankWolfe.Minimax

import PaperLib.Optimization.FirstOrder.FrankWolfeVanishing

/-!
# Quadratic Regularization for Mixture Frank–Wolfe Minimax and Non-Hilbert Sharpness

Quadratic regularization without strong convexity on bounded closed convex subsets of real
Hilbert spaces, plus non-Hilbert `(ℝ², ‖·‖_∞)` sharpness witnesses:

1. **Quadratic regularization (`PaperLib.Optimization.quadraticRegObj`)**:
   `StrongConvexOn (2 * ε / B_x ^ 2)` in `x`, transfer of `ContinuousOn`, `IsConcaveOnMix`,
   `HasMixtureDerivAt`, `mixtureDeriv`, and `HasGSmoothOn`, automatic lower boundedness
   `PaperLib.Optimization.bddBelow_of_convexOn_bounded`, envelope comparison
   `PaperLib.Optimization.minimaxInfEnvelope_quadraticRegObj_bounds`, exact `ε`-tolerance transfer
   `PaperLib.Optimization.isEpsSaddleOn_of_quadraticReg`, explicit `O(1 / ε ^ 2)` complexity
   (`PaperLib.Optimization.twoRegimeHorizon_quadraticReg_le`),
   `PaperLib.Optimization.exists_epsSaddleOn_of_quadraticReg`, and strong minimax duality
   (`PaperLib.Optimization.maximinValEReal_eq_minimaxValEReal_of_convex_bounded`,
   `PaperLib.Optimization.maximinValue_eq_minimaxValue_of_convex_bounded`).
2. **Non-Hilbert sharpness witnesses**: failure of `StrictConvexOn`/`StrongConvexOn` for `‖·‖ ^ 2`
   on `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` (`PaperLib.Optimization.not_strictConvexOn_norm_sq_piLp_top`,
   `PaperLib.Optimization.not_strongConvexOn_norm_sq_piLp_top`).

## Main definitions

* `PaperLib.Optimization.quadraticRegObj`.

## Main results

* `PaperLib.Optimization.quadraticRegObj_def`, `PaperLib.Optimization.quadraticRegObj_apply`,
  `PaperLib.Optimization.quadraticRegObj_zero_eps`,
  `PaperLib.Optimization.quadraticRegObj_zero_point`.
* `PaperLib.Optimization.strongConvexOn_norm_sq_innerProduct`,
  `PaperLib.Optimization.strongConvexOn_quadraticRegObj`,
  `PaperLib.Optimization.continuousOn_quadraticRegObj`,
  `PaperLib.Optimization.isConcaveOnMix_quadraticRegObj`,
  `PaperLib.Optimization.hasMixtureDerivAt_quadraticRegObj`,
  `PaperLib.Optimization.mixtureDeriv_quadraticRegObj`,
  `PaperLib.Optimization.hasGSmoothOn_quadraticRegObj`.
* `PaperLib.Optimization.bddBelow_of_convexOn_bounded`,
  `PaperLib.Optimization.minimaxInfEnvelope_quadraticRegObj_bounds`,
  `PaperLib.Optimization.isEpsSaddleOn_of_quadraticReg`,
  `PaperLib.Optimization.danskinSmoothConst_two_mul_div_sq`,
  `PaperLib.Optimization.twoRegimeHorizon_quadraticReg_le`,
  `PaperLib.Optimization.exists_epsSaddleOn_of_quadraticReg`,
  `PaperLib.Optimization.maximinValEReal_eq_minimaxValEReal_of_convex_bounded`,
  `PaperLib.Optimization.maximinValue_eq_minimaxValue_of_convex_bounded`.
* `PaperLib.Optimization.not_strictConvexOn_norm_sq_piLp_top`,
  `PaperLib.Optimization.not_strongConvexOn_norm_sq_piLp_top`.

## References

- Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Springer, Cham (2017), DOI `10.1007/978-3-319-48311-5`.
- Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Springer, Boston (2004),
  DOI `10.1007/978-1-4419-8853-9`.
- Marguerite Frank and Philip Wolfe, *An algorithm for quadratic programming*, Naval Research
  Logistics Quarterly (1956), DOI `10.1002/nav.3800030109`.
- John M. Danskin, *The Theory of Max-Min, with Applications*, SIAM Journal on Applied
  Mathematics (1966), DOI `10.1137/0114053`.
-/

public section

noncomputable section

open Filter Set BigOperators
open scoped ENNReal Topology

open Optimization

namespace PaperLib.Optimization

/-! ### Quadratic regularization without strong convexity -/

section QuadraticRegularization

/-- Quadratically regularized minimax objective
`quadraticRegObj B_x ε F x P := F x P + (ε / B_x ^ 2) * ‖x‖ ^ 2`. -/
@[expose]
def quadraticRegObj {H M : Type*} [SeminormedAddCommGroup H] (B_x ε : ℝ)
    (F : H → M → ℝ) (x : H) (P : M) : ℝ :=
  F x P + (ε / B_x ^ 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `quadraticRegObj`. -/
theorem quadraticRegObj_def {H M : Type*} [SeminormedAddCommGroup H] (B_x ε : ℝ)
    (F : H → M → ℝ) (x : H) (P : M) :
    quadraticRegObj B_x ε F x P = F x P + (ε / B_x ^ 2) * ‖x‖ ^ 2 := rfl

/-- Pointwise evaluation of `quadraticRegObj`. -/
@[grind =]
theorem quadraticRegObj_apply {H M : Type*} [SeminormedAddCommGroup H] (B_x ε : ℝ)
    (F : H → M → ℝ) (x : H) (P : M) :
    quadraticRegObj B_x ε F x P = F x P + (ε / B_x ^ 2) * ‖x‖ ^ 2 := rfl

/-- Zero regularization parameter leaves `F` unchanged. -/
theorem quadraticRegObj_zero_eps {H M : Type*} [SeminormedAddCommGroup H] (B_x : ℝ)
    (F : H → M → ℝ) (x : H) (P : M) :
    quadraticRegObj B_x 0 F x P = F x P := by
  simp [quadraticRegObj_apply]

/-- Evaluation of `quadraticRegObj` at `x = 0` matches `F 0 P`. -/
theorem quadraticRegObj_zero_point {H M : Type*} [SeminormedAddCommGroup H] (B_x ε : ℝ)
    (F : H → M → ℝ) (P : M) :
    quadraticRegObj B_x ε F 0 P = F 0 P := by
  simp [quadraticRegObj_apply]

/-- On any real inner product space, `x ↦ ‖x‖ ^ 2` is `2`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_norm_sq_innerProduct {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    StrongConvexOn (univ : Set H) (2 : ℝ) (fun x : H ↦ ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hzero : (fun x : H ↦ ‖x‖ ^ 2 - (2 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext x; ring
  rw [hzero]
  exact convexOn_const (0 : ℝ) convex_univ

/-- Adding `(ε / B_x ^ 2) * ‖x‖ ^ 2` turns a convex function on `X ⊆ H` into a
`(2 * ε / B_x ^ 2)`-strongly convex function. -/
theorem strongConvexOn_quadraticRegObj {H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : Set H} {B_x ε : ℝ} {F : H → M → ℝ} {P : M}
    (hconv : ConvexOn ℝ X (fun x ↦ F x P)) :
    StrongConvexOn X (2 * ε / B_x ^ 2) (fun x ↦ quadraticRegObj B_x ε F x P) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x ↦ quadraticRegObj B_x ε F x P - 2 * ε / B_x ^ 2 / 2 * ‖x‖ ^ 2) =
      fun x ↦ F x P := by
    ext x; simp only [quadraticRegObj_apply]; ring
  rwa [heq]

/-- Continuity in `x` transfers to `quadraticRegObj B_x ε F`. -/
theorem continuousOn_quadraticRegObj {H M : Type*} [SeminormedAddCommGroup H]
    {X : Set H} {B_x ε : ℝ} {F : H → M → ℝ} {P : M}
    (hcont : ContinuousOn (fun x ↦ F x P) X) :
    ContinuousOn (fun x ↦ quadraticRegObj B_x ε F x P) X := by
  simp only [quadraticRegObj_def]
  exact ContinuousOn.add hcont (by fun_prop)

/-- Mixture-concavity in `P` transfers verbatim to `quadraticRegObj B_x ε F`. -/
theorem isConcaveOnMix_quadraticRegObj {H M : Type*} [SeminormedAddCommGroup H]
    {mix : M → M → ℝ → M} {amb : Set M} {B_x ε : ℝ} {F : H → M → ℝ} {x : H}
    (hconc : IsConcaveOnMix mix amb (fun P ↦ F x P)) :
    IsConcaveOnMix mix amb (fun P ↦ quadraticRegObj B_x ε F x P) := by
  intro P hP Q hQ t ht
  simp only [quadraticRegObj_apply]
  linarith [hconc P hP Q hQ t ht]

/-- `HasMixtureDerivAt` in `P` transfers verbatim to `quadraticRegObj B_x ε F`. -/
theorem hasMixtureDerivAt_quadraticRegObj {H M : Type*} [SeminormedAddCommGroup H]
    {mix : M → M → ℝ → M} {B_x ε : ℝ} {F : H → M → ℝ} {x : H} {P Q : M} {d : ℝ}
    (h : HasMixtureDerivAt mix (fun R' ↦ F x R') P Q d) :
    HasMixtureDerivAt mix (fun R' ↦ quadraticRegObj B_x ε F x R') P Q d := by
  have heq : (fun R' ↦ quadraticRegObj B_x ε F x R') =
      fun R' ↦ (ε / B_x ^ 2) * ‖x‖ ^ 2 + F x R' := by
    ext R'; simp only [quadraticRegObj_apply]; ring
  rw [heq]
  exact h.const_add ((ε / B_x ^ 2) * ‖x‖ ^ 2)

/-- `mixtureDeriv` in `P` of `quadraticRegObj B_x ε F` equals that of `F`. -/
theorem mixtureDeriv_quadraticRegObj {H M : Type*} [SeminormedAddCommGroup H]
    {mix : M → M → ℝ → M} {B_x ε : ℝ} {F : H → M → ℝ} {x : H} {P Q : M} :
    mixtureDeriv mix (fun R' ↦ quadraticRegObj B_x ε F x R') P Q =
      mixtureDeriv mix (fun R' ↦ F x R') P Q := by
  rw [mixtureDeriv_def, mixtureDeriv_def]
  simp only [quadraticRegObj_apply, add_sub_add_right_eq_sub]

/-- `HasGSmoothOn` in `P` transfers with the same constant `C₂` to `quadraticRegObj B_x ε F`. -/
theorem hasGSmoothOn_quadraticRegObj {H M : Type*} [SeminormedAddCommGroup H]
    {mix : M → M → ℝ → M} {amb : Set M} {B_x ε C₂ : ℝ} {F : H → M → ℝ} {x : H}
    (hG : HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) :
    HasGSmoothOn mix amb C₂ (fun P ↦ quadraticRegObj B_x ε F x P) := by
  refine ⟨hG.nonneg, fun P hP Q hQ ↦ ?_, fun P hP Q hQ γ hγ ↦ ?_⟩
  · exact ⟨_, hasMixtureDerivAt_quadraticRegObj (hG.hasMixtureDerivAt hP hQ)⟩
  · simpa only [mixtureDeriv_quadraticRegObj] using hG.spec hP hQ hγ

/-- On any real inner product space, a continuous convex function on a bounded set `X`
(`∀ x ∈ X, ‖x‖ ≤ B_x`) is automatically bounded below on `X`. -/
theorem bddBelow_of_convexOn_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set H} {B_x : ℝ} {f : H → ℝ} (hbound : ∀ x ∈ X, ‖x‖ ≤ B_x)
    (hcont : ContinuousOn f X) (hconv : ConvexOn ℝ X f) :
    BddBelow (f '' X) := by
  have hstrong : StrongConvexOn X (2 : ℝ) (fun x ↦ f x + ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun x ↦ f x + ‖x‖ ^ 2 - 2 / 2 * ‖x‖ ^ 2) = f := by ext x; ring
    rwa [heq]
  obtain ⟨m, hm⟩ := bddBelow_image_of_strongConvexOn
    (hcont.add (continuous_norm.pow 2).continuousOn) hstrong zero_lt_two
  refine ⟨m - B_x ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : m ≤ f x + ‖x‖ ^ 2 := hm ⟨x, hx, rfl⟩
  have h2 : ‖x‖ ^ 2 ≤ B_x ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg x, hbound x hx]) (hbound x hx)
  linarith

/-- Comparison between the unregularized and quadratically regularized minimax envelopes on a
`B_x`-bounded set `X`: `R P ≤ R_ε P ≤ R P + ε`. -/
theorem minimaxInfEnvelope_quadraticRegObj_bounds {H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : Set H} {F : H → M → ℝ} {B_x ε : ℝ} {P : M}
    (hXne : X.Nonempty) (hBx : 0 < B_x) (hε : 0 ≤ ε) (hbound : ∀ x ∈ X, ‖x‖ ≤ B_x)
    (hcont : ContinuousOn (fun x ↦ F x P) X) (hconv : ConvexOn ℝ X (fun x ↦ F x P)) :
    minimaxInfEnvelope X F P ≤ minimaxInfEnvelope X (quadraticRegObj B_x ε F) P ∧
      minimaxInfEnvelope X (quadraticRegObj B_x ε F) P ≤ minimaxInfEnvelope X F P + ε := by
  have hbdd_F := bddBelow_of_convexOn_bounded hbound hcont hconv
  have hbdd_reg : BddBelow ((fun x ↦ quadraticRegObj B_x ε F x P) '' X) := by
    obtain ⟨m, hm⟩ := hbdd_F
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have h1 : m ≤ F x P := hm ⟨x, hx, rfl⟩
    have hreg : 0 ≤ (ε / B_x ^ 2) * ‖x‖ ^ 2 := by positivity
    rw [quadraticRegObj_apply]
    linarith
  have hle1 : minimaxInfEnvelope X F P ≤ minimaxInfEnvelope X (quadraticRegObj B_x ε F) P := by
    refine le_csInf (Set.Nonempty.image _ hXne) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hreg : 0 ≤ (ε / B_x ^ 2) * ‖x‖ ^ 2 := by positivity
    rw [quadraticRegObj_apply]
    exact (minimaxInfEnvelope_le_of_mem hbdd_F hx).trans (by linarith)
  have hle2 : minimaxInfEnvelope X (quadraticRegObj B_x ε F) P ≤ minimaxInfEnvelope X F P + ε := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (Set.Nonempty.image _ hXne) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hnorm_sq : ‖x‖ ^ 2 ≤ B_x ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg x, hbound x hx]) (hbound x hx)
    have hreg_le : (ε / B_x ^ 2) * ‖x‖ ^ 2 ≤ ε := by
      calc (ε / B_x ^ 2) * ‖x‖ ^ 2 ≤ (ε / B_x ^ 2) * B_x ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
        _ = ε := div_mul_cancel₀ ε (pow_ne_zero 2 hBx.ne')
    have hup := minimaxInfEnvelope_le_of_mem hbdd_reg hx
    rw [quadraticRegObj_apply] at hup
    linarith
  exact ⟨hle1, hle2⟩

/-- Exact `x`-minimization of `quadraticRegObj B_x ε F · P'` together with `ε`-slack in `P`
yields `IsEpsSaddleOn X amb F ε x' P'` (with tolerance `ε`, not `2 * ε`). -/
theorem isEpsSaddleOn_of_quadraticReg {H M : Type*} [NormedAddCommGroup H]
    {X : Set H} {amb : Set M} {F : H → M → ℝ} {B_x ε : ℝ} {x' : H} {P' : M}
    (hBx : 0 < B_x) (hε : 0 ≤ ε) (hbound : ∀ x ∈ X, ‖x‖ ≤ B_x)
    (hx' : x' ∈ X) (hmin : IsMinOn (fun x ↦ quadraticRegObj B_x ε F x P') X x')
    (hP' : P' ∈ amb)
    (hsup : ∀ Q ∈ amb,
      quadraticRegObj B_x ε F x' Q ≤ quadraticRegObj B_x ε F x' P' + ε) :
    IsEpsSaddleOn X amb F ε x' P' := by
  refine isEpsSaddleOn_iff_forall.mpr ⟨hε, hx', hP', fun Q hQ ↦ ?_, fun x hx ↦ ?_⟩
  · have hq := hsup Q hQ
    simp only [quadraticRegObj_apply] at hq
    linarith
  · have hq : quadraticRegObj B_x ε F x' P' ≤ quadraticRegObj B_x ε F x P' := hmin hx
    simp only [quadraticRegObj_apply] at hq
    have h0 : 0 ≤ (ε / B_x ^ 2) * ‖x'‖ ^ 2 := by positivity
    have hnorm_sq : ‖x‖ ^ 2 ≤ B_x ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg x, hbound x hx]) (hbound x hx)
    have hreg_le : (ε / B_x ^ 2) * ‖x‖ ^ 2 ≤ ε := by
      calc (ε / B_x ^ 2) * ‖x‖ ^ 2 ≤ (ε / B_x ^ 2) * B_x ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
        _ = ε := div_mul_cancel₀ ε (pow_ne_zero 2 hBx.ne')
    linarith

/-- Explicit algebraic rewriting of `danskinSmoothConst (2 * ε / B_x ^ 2) C₁ C₂`. -/
theorem danskinSmoothConst_two_mul_div_sq {B_x ε C₁ C₂ : ℝ} (hBx : B_x ≠ 0) :
    danskinSmoothConst (2 * ε / B_x ^ 2) C₁ C₂ =
      C₂ + C₁ * B_x ^ 2 / (4 * ε) *
        (C₁ + Real.sqrt (C₁ ^ 2 + 8 * ε / B_x ^ 2 * C₂)) := by
  rw [danskinSmoothConst_def]
  have h1 : C₁ / (2 * (2 * ε / B_x ^ 2)) = C₁ * B_x ^ 2 / (4 * ε) := by field_simp; ring
  have h2 : 4 * (2 * ε / B_x ^ 2) * C₂ = 8 * ε / B_x ^ 2 * C₂ := by ring
  rw [h1, h2]

/-- Explicit `O(1 / ε ^ 2)` upper bound on `twoRegimeHorizon` for quadratic regularization when
`0 < ε ≤ 1`. -/
theorem twoRegimeHorizon_quadraticReg_le {B_x ε C₁ C₂ δ : ℝ}
    (hBx : 0 < B_x) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ : 0 ≤ δ) :
    let Cε := danskinSmoothConst (2 * ε / B_x ^ 2) C₁ C₂
    (twoRegimeHorizon (max Cε 1) δ ε : ℝ) ≤
      (2 * (C₂ + C₁ * B_x ^ 2 / 4 * (C₁ + Real.sqrt (C₁ ^ 2 + 8 / B_x ^ 2 * C₂)) + 1) *
        (2 + 3 * δ)) / ε ^ 2 + 1 := by
  intro Cε
  set S0 : ℝ := C₁ * B_x ^ 2 / 4 * (C₁ + Real.sqrt (C₁ ^ 2 + 8 / B_x ^ 2 * C₂))
  have hS0 : 0 ≤ S0 := by positivity
  have hCε_le : Cε ≤ C₂ + S0 / ε := by
    rw [show Cε = danskinSmoothConst (2 * ε / B_x ^ 2) C₁ C₂ from rfl,
      danskinSmoothConst_two_mul_div_sq hBx.ne']
    have hsqrt : Real.sqrt (C₁ ^ 2 + 8 * ε / B_x ^ 2 * C₂) ≤
        Real.sqrt (C₁ ^ 2 + 8 / B_x ^ 2 * C₂) := by
      refine Real.sqrt_le_sqrt ?_
      have : 8 * ε / B_x ^ 2 * C₂ ≤ 8 * 1 / B_x ^ 2 * C₂ := by gcongr
      linarith
    have hmul : C₁ * B_x ^ 2 / (4 * ε) *
        (C₁ + Real.sqrt (C₁ ^ 2 + 8 * ε / B_x ^ 2 * C₂)) ≤ S0 / ε := by
      rw [show C₁ * B_x ^ 2 / (4 * ε) = C₁ * B_x ^ 2 / 4 / ε by ring, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsqrt) (by positivity)) hε.le
    linarith
  set M : ℝ := C₂ + S0 + 1
  have hmax_le : max Cε 1 ≤ M / ε := by
    refine max_le ?_ ?_
    · have hC₂_le : C₂ ≤ C₂ / ε := le_div_self hC₂ hε hε1
      have h1_le : (0 : ℝ) ≤ 1 / ε := by positivity
      calc Cε ≤ C₂ + S0 / ε := hCε_le
        _ ≤ C₂ / ε + S0 / ε + 1 / ε := by linarith
        _ = M / ε := by dsimp [M]; ring
    · rw [one_le_div hε]
      dsimp [M]; linarith
  have harg : 2 * max Cε 1 * (2 + 3 * δ) / ε ≤ 2 * M * (2 + 3 * δ) / ε ^ 2 := by
    have hmul : 2 * max Cε 1 * (2 + 3 * δ) ≤ 2 * (M / ε) * (2 + 3 * δ) := by gcongr
    exact (div_le_div_of_nonneg_right hmul hε.le).trans_eq (by ring)
  rw [twoRegimeHorizon_def]
  have hceil : (Nat.ceil (2 * max Cε 1 * (2 + 3 * δ) / ε) : ℝ) <
      2 * max Cε 1 * (2 + 3 * δ) / ε + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rcases le_or_gt 1 (Nat.ceil (2 * max Cε 1 * (2 + 3 * δ) / ε) - 2) with h1 | h1
  · rw [max_eq_right h1]
    have hsub : ((Nat.ceil (2 * max Cε 1 * (2 + 3 * δ) / ε) - 2 : ℕ) : ℝ) ≤
        (Nat.ceil (2 * max Cε 1 * (2 + 3 * δ) / ε) : ℝ) :=
      (Nat.cast_le (α := ℝ)).2 (Nat.sub_le _ 2)
    linarith
  · rw [max_eq_left (by omega : Nat.ceil (2 * max Cε 1 * (2 + 3 * δ) / ε) - 2 ≤ 1)]
    simp only [Nat.cast_one]
    have hnonneg : 0 ≤ 2 * M * (2 + 3 * δ) / ε ^ 2 := by positivity
    linarith

/-- **Quadratic regularization in `O(1 / ε ^ 2)` iterations**: on a Hilbert space `H` over a
nonempty closed convex `B_x`-bounded set `X`, applying two-regime mixture Frank–Wolfe to
`quadraticRegObj B_x ε F` computes an `ε`-saddle point of the original unregularized objective `F`
with exact tolerance `ε` in `O(1 / ε ^ 2)` iterations. -/
theorem exists_epsSaddleOn_of_quadraticReg {H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {mix : M → M → ℝ → M}
    {X : Set H} {amb : Set M} {F : H → M → ℝ} {B_x C₁ C₂ ε δ Ctilde : ℝ}
    (hmix : IsConvexMixOn mix amb) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hamb_ne : amb.Nonempty) (hBx : 0 < B_x) (hbound : ∀ x ∈ X, ‖x‖ ≤ B_x)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hconv : ∀ P ∈ amb, ConvexOn ℝ X (fun x ↦ F x P))
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    (hbdd : BddAbove (minimaxInfEnvelope X F '' amb)) (hε : 0 < ε) (hδ : 0 < δ)
    (hC_le : danskinSmoothConst (2 * ε / B_x ^ 2) C₁ C₂ ≤ Ctilde) (hC_pos : 0 < Ctilde) :
    ∃ P Q : ℕ → M,
      IsInexactMixtureFWSeqOn mix amb (minimaxInfEnvelope X (quadraticRegObj B_x ε F)) Ctilde δ
        (twoRegimeStepSize (twoRegimeHorizon Ctilde δ ε)) P Q ∧
      ∃ k ∈ Finset.Icc (twoRegimeHorizon Ctilde δ ε) (2 * twoRegimeHorizon Ctilde δ ε + 1),
        let xk := minimaxArgmin X (quadraticRegObj B_x ε F) (P k)
        mixtureDeriv mix (fun R' ↦ F xk R') (P k) (Q k) ≤ ε * (2 + 2 * δ) / (2 + 3 * δ) ∧
          IsEpsSaddleOn X amb F ε xk (P k) := by
  have hα : 0 < 2 * ε / B_x ^ 2 := by positivity
  have hcont_reg : ∀ P ∈ amb, ContinuousOn (fun x ↦ quadraticRegObj B_x ε F x P) X :=
    fun P hP ↦ continuousOn_quadraticRegObj (hcont P hP)
  have hstrong_reg : ∀ P ∈ amb,
      StrongConvexOn X (2 * ε / B_x ^ 2) (fun x ↦ quadraticRegObj B_x ε F x P) :=
    fun P hP ↦ strongConvexOn_quadraticRegObj (hconv P hP)
  have hconc_reg : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ quadraticRegObj B_x ε F x P) :=
    fun x hx ↦ isConcaveOnMix_quadraticRegObj (hconc x hx)
  have hG_reg : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ quadraticRegObj B_x ε F x P) :=
    fun x hx ↦ hasGSmoothOn_quadraticRegObj (hG x hx)
  have hLip_reg : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ quadraticRegObj B_x ε F x R') P Q -
        mixtureDeriv mix (fun R' ↦ quadraticRegObj B_x ε F y R') P Q ≤ C₁ * ‖x - y‖ := by
    intro x hx y hy P hP Q hQ
    simp only [mixtureDeriv_quadraticRegObj]
    exact hLip x hx y hy P hP Q hQ
  have hbdd_reg : BddAbove (minimaxInfEnvelope X (quadraticRegObj B_x ε F) '' amb) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B + ε, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have hbd := (minimaxInfEnvelope_quadraticRegObj_bounds hXne hBx hε.le hbound (hcont P hP)
      (hconv P hP)).2
    linarith [hB ⟨P, hP, rfl⟩]
  obtain ⟨P₀, hP₀⟩ := hamb_ne
  obtain ⟨P, Q, _, hseq⟩ := exists_inexactMixtureFWSeqOn_minimaxInfEnvelope hmix hXne hXclosed
    hcont_reg hstrong_reg hα hconc_reg hG_reg hC₁ hLip_reg hC_le hC_pos hδ hbdd_reg hP₀
    fun k ↦ twoRegimeStepSize_mem_Ioc (twoRegimeHorizon Ctilde δ ε) k
  obtain ⟨k, hk_mem, hk_obs, hsad_reg⟩ := exists_epsSaddleOn_of_twoRegimeHorizon hmix hXne
    hXclosed hcont_reg hstrong_reg hα hconc_reg hG_reg hC₁ hLip_reg hC_le hε hseq hbdd_reg
  have hsad_reg_all := isEpsSaddleOn_iff_forall.mp hsad_reg
  obtain ⟨hxk, hmink, _, _⟩ := minimaxArgmin_spec hXne hXclosed
    (hcont_reg (P k) (hseq.mem_P k)) (hstrong_reg (P k) (hseq.mem_P k)) hα
  have hsad_orig := isEpsSaddleOn_of_quadraticReg hBx hε.le hbound hxk hmink (hseq.mem_P k)
    hsad_reg_all.2.2.2.1
  have hk_obs' : mixtureDeriv mix
      (fun R' ↦ F (minimaxArgmin X (quadraticRegObj B_x ε F) (P k)) R') (P k) (Q k) ≤
      ε * (2 + 2 * δ) / (2 + 3 * δ) := by
    simpa only [mixtureDeriv_quadraticRegObj] using hk_obs
  exact ⟨P, Q, hseq, k, hk_mem, hk_obs', hsad_orig⟩

/-- **Unconditional strong minimax duality in `EReal`** without strong convexity on a bounded
closed convex subset `X` of a real Hilbert space. -/
theorem maximinValEReal_eq_minimaxValEReal_of_convex_bounded {H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {mix : M → M → ℝ → M}
    {X : Set H} {amb : Set M} {F : H → M → ℝ} {B_x C₁ C₂ : ℝ}
    (hmix : IsConvexMixOn mix amb) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hamb_ne : amb.Nonempty) (hBx : 0 < B_x) (hbound : ∀ x ∈ X, ‖x‖ ≤ B_x)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hconv : ∀ P ∈ amb, ConvexOn ℝ X (fun x ↦ F x P))
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖) :
    maximinValEReal X amb F = minimaxValEReal X amb F := by
  refine maximinValEReal_eq_minimaxValEReal_of_forall_eps ?_
  by_cases hbdd : BddAbove (minimaxInfEnvelope X F '' amb)
  · refine Or.inl fun ε hε ↦ ?_
    obtain ⟨P, _, _, k, _, _, hsad⟩ := exists_epsSaddleOn_of_quadraticReg hmix hXne hXclosed
      hamb_ne hBx hbound hcont hconv hconc hG hC₁ hLip hbdd hε zero_lt_one
      (le_max_left _ _) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    exact ⟨_, hsad.mem_fst, P k, hsad.mem_snd, hsad⟩
  · refine Or.inr fun r ↦ ?_
    rw [not_bddAbove_iff] at hbdd
    obtain ⟨_, ⟨P, hP, rfl⟩, hr⟩ := hbdd r
    have hbddP := bddBelow_of_convexOn_bounded hbound (hcont P hP) (hconv P hP)
    exact ⟨P, hP, (EReal.coe_lt_coe_iff.mpr hr).trans_eq
      (coe_minimaxInfEnvelope_eq_iInf hXne hbddP)⟩

/-- Guarded real-valued `GameTheory` strong minimax equality without strong convexity on a
bounded closed convex subset `X` of a real Hilbert space. -/
theorem maximinValue_eq_minimaxValue_of_convex_bounded {H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {mix : M → M → ℝ → M}
    {X : Set H} {amb : Set M} {F : H → M → ℝ} {B_x C₁ C₂ : ℝ}
    (hmix : IsConvexMixOn mix amb) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hamb_ne : amb.Nonempty) (hBx : 0 < B_x) (hbound : ∀ x ∈ X, ‖x‖ ≤ B_x)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hconv : ∀ P ∈ amb, ConvexOn ℝ X (fun x ↦ F x P))
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun P ↦ F x P) '' amb)) :
    GameTheory.maximinValue X amb F = GameTheory.minimaxValue X amb F := by
  have hbdd_below : ∀ P ∈ amb, BddBelow ((fun x ↦ F x P) '' X) :=
    fun P hP ↦ bddBelow_of_convexOn_bounded hbound (hcont P hP) (hconv P hP)
  obtain ⟨hmM, hmm⟩ := coe_maximin_minimaxValue_eq_ereal hXne hamb_ne hbdd_below hbdd_above
  exact EReal.coe_eq_coe_iff.mp (hmM.trans
    ((maximinValEReal_eq_minimaxValEReal_of_convex_bounded hmix hXne hXclosed hamb_ne
      hBx hbound hcont hconv hconc hG hC₁ hLip).trans hmm.symm))

end QuadraticRegularization

/-! ### Noncompact Danskin, linear regularization, and non-Hilbert sharpness witnesses -/

section Witnesses

/-- Non-vacuity positive witness on a noncompact domain: for `X = Set.univ : Set ℝ`,
`amb = Set.Icc (0 : ℝ) 1`, and `F x P = x ^ 2 / 2 - x * P`, `X` is noncompact,
`minimaxArgmin X F P = P`, `minimaxInfEnvelope X F P = -(P ^ 2) / 2` is `lineMix`-concave and
`1`-`G`-smooth (`danskinSmoothConst 1 1 0 = 1`), `maximinValEReal = minimaxValEReal = 0`, and
every `ε > 0` admits an `ε`-saddle point computed by `twoRegimeHorizon`. -/
private theorem danskin_minimax_noncompact_witness :
    let X : Set ℝ := Set.univ
    let amb : Set ℝ := Set.Icc (0 : ℝ) 1
    let F : ℝ → ℝ → ℝ := fun x P ↦ x ^ 2 / 2 - x * P
    ¬ IsCompact X ∧
      (∀ P, minimaxArgmin X F P = P) ∧
      (∀ P, minimaxInfEnvelope X F P = -(P ^ 2) / 2) ∧
      IsConcaveOnMix lineMix amb (minimaxInfEnvelope X F) ∧
      HasGSmoothOn lineMix amb 1 (minimaxInfEnvelope X F) ∧
      maximinValEReal X amb F = 0 ∧
      minimaxValEReal X amb F = 0 ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ xε ∈ X, ∃ Pε ∈ amb, IsEpsSaddleOn X amb F ε xε Pε := by
  intro X amb F
  have hnot_comp : ¬ IsCompact X := by
    intro hc
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
    have hmem : R + 1 ∈ Metric.closedBall (0 : ℝ) R := hR (mem_univ _)
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_abs_self (R + 1)]
  have hmix : IsConvexMixOn lineMix amb := isConvexMixOn_lineMix_of_convex (convex_Icc 0 1)
  have hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X := fun P _ ↦ by fun_prop
  have hstrong : ∀ P ∈ amb, StrongConvexOn X (1 : ℝ) (fun x ↦ F x P) := by
    intro P _
    rw [strongConvexOn_iff_convex]
    have heq : (fun x : ℝ ↦ F x P - 1 / 2 * ‖x‖ ^ 2) = fun x ↦ (-P) * x := by
      ext x; simp only [F, Real.norm_eq_abs, sq_abs]; ring
    rw [heq]
    exact (LinearMap.mul ℝ ℝ (-P)).convexOn convex_univ
  have hconc : ∀ x ∈ X, IsConcaveOnMix lineMix amb (fun P ↦ F x P) := by
    intro x _ P _ Q _ t _
    rw [lineMix_apply, smul_eq_mul, smul_eq_mul]
    simp only [F]
    linarith
  have hd_val : ∀ x P Q : ℝ,
      HasMixtureDerivAt lineMix (fun R' ↦ F x R') P Q (-x * (Q - P)) := by
    intro x P Q
    rw [hasMixtureDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
    have hγ0 := hγ.1.ne'
    rw [lineMix_apply, smul_eq_mul, smul_eq_mul]
    simp only [F]
    field_simp; ring
  have hG : ∀ x ∈ X, HasGSmoothOn lineMix amb 0 (fun P ↦ F x P) := by
    intro x _
    refine ⟨le_rfl, fun P _ Q _ ↦ ⟨_, hd_val x P Q⟩, fun P _ Q _ γ _ ↦ ?_⟩
    rw [(hd_val x _ _).mixtureDeriv_eq, (hd_val x _ _).mixtureDeriv_eq,
      lineMix_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv lineMix (fun R' ↦ F x R') P Q -
        mixtureDeriv lineMix (fun R' ↦ F y R') P Q ≤ 1 * ‖x - y‖ := by
    intro x _ y _ P hP Q hQ
    rw [(hd_val x P Q).mixtureDeriv_eq, (hd_val y P Q).mixtureDeriv_eq, Real.norm_eq_abs,
      one_mul]
    have hsub : -x * (Q - P) - -y * (Q - P) = (y - x) * (Q - P) := by ring
    have hQP : |Q - P| ≤ 1 := abs_le.2 ⟨by linarith [hP.2, hQ.1], by linarith [hP.1, hQ.2]⟩
    rw [hsub, abs_sub_comm]
    calc (y - x) * (Q - P) ≤ |(y - x) * (Q - P)| := le_abs_self _
      _ = |y - x| * |Q - P| := abs_mul _ _
      _ ≤ |y - x| * 1 := mul_le_mul_of_nonneg_left hQP (abs_nonneg _)
      _ = |y - x| := mul_one _
  have hmin_P : ∀ P : ℝ, IsMinOn (fun x ↦ F x P) X P := by
    intro P x _
    change P ^ 2 / 2 - P * P ≤ x ^ 2 / 2 - x * P
    linarith [sq_nonneg (x - P)]
  have hstrong_all : ∀ P : ℝ, StrongConvexOn X (1 : ℝ) (fun x ↦ F x P) := by
    intro P
    rw [strongConvexOn_iff_convex]
    have heq : (fun x : ℝ ↦ F x P - 1 / 2 * ‖x‖ ^ 2) = fun x ↦ (-P) * x := by
      ext x; simp only [F, Real.norm_eq_abs, sq_abs]; ring
    rw [heq]
    exact (LinearMap.mul ℝ ℝ (-P)).convexOn convex_univ
  have hargmin : ∀ P : ℝ, minimaxArgmin X F P = P := by
    intro P
    exact minimaxArgmin_eq_of_isMinOn
      (existsUnique_isMinOn_of_strongConvexOn univ_nonempty isClosed_univ (by fun_prop)
        (hstrong_all P) zero_lt_one)
      (mem_univ P) (hmin_P P)
  have henv : ∀ P : ℝ, minimaxInfEnvelope X F P = -(P ^ 2) / 2 := by
    intro P
    rw [minimaxInfEnvelope_eq_eval (mem_univ P) (hmin_P P)]
    simp only [F]; ring
  have hR_conc := isConcaveOnMix_minimaxInfEnvelope hmix univ_nonempty isClosed_univ hcont hstrong
    zero_lt_one hconc
  have hR_G := hasGSmoothOn_minimaxInfEnvelope hmix univ_nonempty isClosed_univ hcont hstrong
    zero_lt_one hconc hG zero_le_one hLip
  rw [danskinSmoothConst_zero_right zero_lt_one zero_le_one, one_pow, div_one] at hR_G
  have hbdd : BddAbove (minimaxInfEnvelope X F '' amb) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, _, rfl⟩
    rw [henv P]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg P)) zero_le_two
  have hmM_eq := maximinValEReal_eq_minimaxValEReal_of_danskin hmix univ_nonempty isClosed_univ
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hcont hstrong zero_lt_one hconc hG zero_le_one hLip
  have hmM_zero : maximinValEReal X amb F = 0 := by
    refine le_antisymm ?_ ?_
    · rw [hmM_eq]
      refine (iInf₂_le (0 : ℝ) (mem_univ 0)).trans ?_
      simp [F]
    · exact le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, zero_le_one⟩
        (le_iInf₂ fun x _ ↦ EReal.coe_le_coe_iff.mpr (by
          simp only [F, mul_zero, sub_zero]
          exact div_nonneg (sq_nonneg x) zero_le_two))
  exact ⟨hnot_comp, hargmin, henv, hR_conc, hR_G, hmM_zero, hmM_eq.symm.trans hmM_zero,
    fun hε ↦ exists_epsSaddleOn_of_danskin hmix univ_nonempty isClosed_univ
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hcont hstrong zero_lt_one hconc hG zero_le_one hLip hbdd hε⟩

/-- Non-vacuity witness for quadratic regularization on a linear game `F x P = x * P` over
`[-1, 1] × [-1, 1]`: `F` fails `StrongConvexOn` for every `α > 0`, `quadraticRegObj 1 ε F` is
`(2 * ε)`-strongly convex, `maximinValEReal = minimaxValEReal = 0`, and
`exists_epsSaddleOn_of_quadraticReg` computes an `ε`-saddle point for every `ε > 0`. -/
private theorem quadraticRegObj_linear_witness :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let amb : Set ℝ := Set.Icc (-1 : ℝ) 1
    let F : ℝ → ℝ → ℝ := fun x P ↦ x * P
    (∀ {α : ℝ}, 0 < α → ¬ StrongConvexOn X α (fun x ↦ F x 1)) ∧
      (∀ {ε : ℝ}, 0 < ε → StrongConvexOn X (2 * ε) (fun x ↦ quadraticRegObj 1 ε F x 1)) ∧
      maximinValEReal X amb F = 0 ∧
      minimaxValEReal X amb F = 0 ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ xε ∈ X, ∃ Pε ∈ amb, IsEpsSaddleOn X amb F ε xε Pε := by
  intro X amb F
  have hnot : ∀ {α : ℝ}, 0 < α → ¬ StrongConvexOn X α (fun x ↦ F x 1) := by
    intro α hα h
    have h2 := h.2 (⟨by norm_num, by norm_num⟩ : (-1 : ℝ) ∈ X)
      (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ X) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [F, smul_eq_mul, mul_one, Real.norm_eq_abs] at h2
    norm_num at h2
    linarith
  have hreg : ∀ {ε : ℝ}, 0 < ε →
      StrongConvexOn X (2 * ε) (fun x ↦ quadraticRegObj 1 ε F x 1) := by
    intro ε _
    simpa only [one_pow, div_one] using strongConvexOn_quadraticRegObj (X := X) (B_x := 1)
      (F := F) (P := (1 : ℝ)) ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn (convex_Icc (-1) 1) |>.congr
        fun x _ ↦ by simp [F])
  have hmix : IsConvexMixOn lineMix amb := isConvexMixOn_lineMix_of_convex (convex_Icc (-1) 1)
  have hbound : ∀ x ∈ X, ‖x‖ ≤ (1 : ℝ) := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact hx
  have hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X := fun P _ ↦ by fun_prop
  have hconv : ∀ P ∈ amb, ConvexOn ℝ X (fun x ↦ F x P) := fun P _ ↦
    ((LinearMap.mul ℝ ℝ P).convexOn (convex_Icc (-1) 1)).congr fun x _ ↦ by simp [F, mul_comm]
  have hconc : ∀ x ∈ X, IsConcaveOnMix lineMix amb (fun P ↦ F x P) := by
    intro x _ P _ Q _ t _
    rw [lineMix_apply, smul_eq_mul, smul_eq_mul]; simp only [F]; linarith
  have hd_val : ∀ x P Q : ℝ,
      HasMixtureDerivAt lineMix (fun R' ↦ F x R') P Q (x * (Q - P)) := by
    intro x P Q
    rw [hasMixtureDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
    have hγ0 := hγ.1.ne'
    rw [lineMix_apply, smul_eq_mul, smul_eq_mul]; simp only [F]; field_simp; ring
  have hG : ∀ x ∈ X, HasGSmoothOn lineMix amb 0 (fun P ↦ F x P) := by
    intro x _
    refine ⟨le_rfl, fun P _ Q _ ↦ ⟨_, hd_val x P Q⟩, fun P _ Q _ γ _ ↦ ?_⟩
    rw [(hd_val x _ _).mixtureDeriv_eq, (hd_val x _ _).mixtureDeriv_eq,
      lineMix_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv lineMix (fun R' ↦ F x R') P Q -
        mixtureDeriv lineMix (fun R' ↦ F y R') P Q ≤ 2 * ‖x - y‖ := by
    intro x _ y _ P hP Q hQ
    rw [(hd_val x P Q).mixtureDeriv_eq, (hd_val y P Q).mixtureDeriv_eq, Real.norm_eq_abs]
    have hsub : x * (Q - P) - y * (Q - P) = (x - y) * (Q - P) := by ring
    have hQP : |Q - P| ≤ 2 := abs_le.2 ⟨by linarith [hP.2, hQ.1], by linarith [hP.1, hQ.2]⟩
    rw [hsub]
    calc (x - y) * (Q - P) ≤ |(x - y) * (Q - P)| := le_abs_self _
      _ = |x - y| * |Q - P| := abs_mul _ _
      _ ≤ |x - y| * 2 := mul_le_mul_of_nonneg_left hQP (abs_nonneg _)
      _ = 2 * |x - y| := by ring
  have h0X : (0 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have h0amb : (0 : ℝ) ∈ amb := ⟨by norm_num, by norm_num⟩
  have hmM_eq := maximinValEReal_eq_minimaxValEReal_of_convex_bounded hmix ⟨0, h0X⟩
    isClosed_Icc ⟨0, h0amb⟩ zero_lt_one hbound hcont hconv hconc hG (by norm_num) hLip
  have hmM_zero : maximinValEReal X amb F = 0 := by
    refine le_antisymm ?_ ?_
    · rw [hmM_eq]
      exact (iInf₂_le (0 : ℝ) h0X).trans (iSup₂_le fun P _ ↦ by simp [F])
    · exact le_iSup₂_of_le (0 : ℝ) h0amb (le_iInf₂ fun x _ ↦ by simp [F])
  have hbdd : BddAbove (minimaxInfEnvelope X F '' amb) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (minimaxInfEnvelope_le_of_mem
      (bddBelow_of_convexOn_bounded hbound (hcont P hP) (hconv P hP)) h0X).trans_eq
      (by simp [F])
  refine ⟨hnot, hreg, hmM_zero, hmM_eq.symm.trans hmM_zero, fun hε ↦ ?_⟩
  obtain ⟨P, _, _, k, _, _, hsad⟩ := exists_epsSaddleOn_of_quadraticReg hmix ⟨0, h0X⟩
    isClosed_Icc ⟨0, h0amb⟩ zero_lt_one hbound hcont hconv hconc hG (by norm_num) hLip hbdd
    hε zero_lt_one (le_max_left _ _) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  exact ⟨_, hsad.mem_fst, P k, hsad.mem_snd, hsad⟩

/-- **Hilbert-geometry sharpness**: on the `ℓ^∞` Banach space `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`,
`z ↦ ‖z‖ ^ 2` fails `StrictConvexOn ℝ Set.univ` (and hence fails `StrongConvexOn Set.univ α`
for every `α > 0`), as witnessed by `(1, 1)` and `(1, -1)`. -/
theorem not_strictConvexOn_norm_sq_piLp_top :
    ¬ StrictConvexOn ℝ (univ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) (fun z ↦ ‖z‖ ^ 2) ∧
      ∀ {α : ℝ}, 0 < α →
        ¬ StrongConvexOn (univ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) α (fun z ↦ ‖z‖ ^ 2) := by
  have hnot : ¬ StrictConvexOn ℝ (univ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) (fun z ↦ ‖z‖ ^ 2) := by
    intro h
    let x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![1, 1]
    let y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![1, -1]
    have hxy : x ≠ y := by
      intro heq
      have h1 : x 1 = y 1 := congrArg (fun z : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ z 1) heq
      norm_num [x, y] at h1
    have hx_norm : ‖x‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
      · fin_cases i <;> norm_num [x]
      · simpa [x] using le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ ‖x i‖)) 0
    have hy_norm : ‖y‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
      · fin_cases i <;> norm_num [y]
      · simpa [y] using le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ ‖y i‖)) 0
    have hmid_norm : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
      · fin_cases i <;> norm_num [x, y]
      · have h0 := le_ciSup
          (Finite.bddAbove_range (fun i : Fin 2 ↦ ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i‖)) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, x, y] at h0
        norm_num at h0
        exact h0
    have hlt := h.2 (mem_univ x) (mem_univ y) hxy
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp only at hlt
    rw [hmid_norm, hx_norm, hy_norm] at hlt
    norm_num at hlt
  exact ⟨hnot, fun hα hs ↦ hnot (hs.strictConvexOn hα)⟩

/-- Direct strong-convexity failure of `z ↦ ‖z‖ ^ 2` on `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` for
every `α > 0`. -/
theorem not_strongConvexOn_norm_sq_piLp_top {α : ℝ} (hα : 0 < α) :
    ¬ StrongConvexOn (univ : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) α (fun z ↦ ‖z‖ ^ 2) :=
  not_strictConvexOn_norm_sq_piLp_top.2 hα

end Witnesses

end PaperLib.Optimization

end
