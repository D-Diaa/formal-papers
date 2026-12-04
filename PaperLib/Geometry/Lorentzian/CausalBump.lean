/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LocalConeChart
public import PaperLib.Geometry.Lorentzian.WidenedMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Local Lorentzian Causal Bump (Hup) Functions

Given a smooth Lorentzian manifold `X` equipped with a metric `(g, τ)` strictly dominated in cone
angle by a widened Lorentzian metric `(g̃, τ̃)`, this module constructs the local hyperboloid
causal bump ("hup") functions of Bernal and Sánchez (2005) together with the Lorentzian
Cauchy--Schwarz domination lemma used to absorb compact cutoff caps:

* **Covector-to-gradient temporal criterion**:
  `Lorentzian.isFutureTimelikeVector_neg_lorentzGrad_of_forall_futureCausal_pos` shows via Riesz
  duality in Minkowski-orthonormal tangent coordinates that if `df_x(v) > 0` for every
  future-pointing `g`-causal vector `v`, then `-∇_g f(x)` is future-pointing `g`-timelike.
* **Lorentzian Cauchy--Schwarz domination on compact caps**:
  `Lorentzian.exists_const_dom_mvfderiv_on_compact` shows by orthogonal projection onto
  `(∇_g Φ)⊥` that if `Φ` has `dΦ_y(v) > 0` along future `g`-causal cones on a compact set `K`
  and `φ` is smooth, there exists `C > 0` with `C * dΦ_y(v) + dφ_y(v) > 0` on `K`.
* **Quadratic cone domination of widened metrics**:
  `Lorentzian.widenedMetric_quad_dom` records the exact rank-one quadratic cone margin of
  `Lorentzian.widenedMetric`.
* **Local future-cone hup functions**:
  `Lorentzian.exists_local_future_hup` constructs inside any neighborhood `U_target` of `z : X`
  a smooth nonnegative compactly supported function `φ` positive at `z` whose differential is
  strictly positive on future `g`-causal cones wherever `φ > 0` outside a compact cutoff cap
  `K_bad ⊆ {y | ChronoLt τ̃ z y}`.

## Main declarations

* `Lorentzian.isFutureTimelikeVector_neg_lorentzGrad_of_forall_futureCausal_pos`
* `Lorentzian.exists_const_dom_mvfderiv_on_compact`
* `Lorentzian.widenedMetric_quad_dom`
* `Lorentzian.exists_local_future_hup`
* `Lorentzian.causalBump_minkowski2_witness`

## References

* A. N. Bernal and M. Sánchez, *Smoothness of time functions and the metric splitting of globally
  hyperbolic spacetimes*, Commun. Math. Phys. **257** (2005), 43--50, Lemma 3.2.
-/

public section

open Bundle FiberBundle Filter Function Manifold Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Lorentzian

/-! ### 1. Covector Criterion and Lorentzian Cauchy--Schwarz Domination -/

section CovectorAndDomination

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **Covector-to-gradient temporal criterion**: if `df_x(v) > 0` for every future-pointing
`g`-causal vector `v` at `x`, then `-∇_g f(x)` is future-pointing `g`-timelike. -/
theorem isFutureTimelikeVector_neg_lorentzGrad_of_forall_futureCausal_pos {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {f : X → ℝ} {x : X}
    (hpos : ∀ v : TangentSpace I x, IsFutureCausalVector τ x v → 0 < mvfderiv I f x v) :
    IsFutureTimelikeVector τ x (-lorentzGrad g f x) := by
  obtain ⟨A, -, hAg, hAv₀⟩ := exists_minkowskiLinearEquiv hg x (τ.isFutureTimelikeVector_self x)
  let df_x : TangentSpace I x →L[ℝ] ℝ := mvfderiv I f x
  let L_F : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ := df_x.comp A.symm.toContinuousLinearMap
  let a_t : ℝ := L_F (0, 1)
  let L_x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    L_F.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
  let a_x : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm L_x
  have hLx_apply : ∀ u : EuclideanSpace ℝ (Fin n), L_x u = inner ℝ a_x u := fun u ↦ by
    change L_x u = (InnerProductSpace.toDual ℝ _ a_x) u
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hLF_apply : ∀ w : EuclideanSpace ℝ (Fin n) × ℝ,
      df_x (A.symm w) = inner ℝ a_x w.1 + a_t * w.2 := fun w ↦ by
    have hw_decomp : w = (w.1, (0 : ℝ)) + w.2 • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
      ext <;> simp
    have h1 : L_F w = L_x w.1 + w.2 * a_t := by
      conv_lhs => rw [hw_decomp]
      rw [map_add, map_smul, smul_eq_mul]
      rfl
    change L_F w = _
    rw [h1, hLx_apply, mul_comm]
  let S_x : EuclideanSpace ℝ (Fin n) × ℝ → TangentSpace I x := fun w ↦ A.symm w
  have hfc_model : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 →
      IsFutureCausalVector τ x (S_x (u, 1)) := fun u hu ↦ by
    rw [isFutureCausalVector_iff]
    refine ⟨?_, ?_⟩
    · change g x (A.symm (u, 1)) (A.symm (u, 1)) ≤ 0
      rw [hAg (A.symm (u, 1)) (A.symm (u, 1)), A.apply_symm_apply, real_inner_self_eq_norm_sq]
      dsimp only
      have hsq : ‖u‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
      linarith
    · change g x (τ x) (A.symm (u, 1)) < 0
      rw [hAv₀ (A.symm (u, 1)), A.apply_symm_apply]
      dsimp only
      have hpos_sq : 0 < Real.sqrt (-g x (τ x) (τ x)) :=
        Real.sqrt_pos.mpr (neg_pos.mpr (τ.timelike x))
      linarith
  have hat_pos : 0 < a_t := by
    have h0 := hpos (S_x (0, 1)) (hfc_model 0 (by simp))
    change 0 < df_x (A.symm (0, 1)) at h0
    rw [hLF_apply] at h0
    simpa using h0
  have hnorm_lt : ‖a_x‖ < a_t := by
    by_cases hax0 : a_x = 0
    · simp [hax0, hat_pos]
    · have hn_pos : 0 < ‖a_x‖ := norm_pos_iff.mpr hax0
      let u : EuclideanSpace ℝ (Fin n) := -(‖a_x‖⁻¹ • a_x)
      have hu_norm : ‖u‖ ≤ 1 := by
        simp only [u, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hn_pos.ne', le_rfl]
      have hu_pos := hpos (S_x (u, 1)) (hfc_model u hu_norm)
      change 0 < df_x (A.symm (u, 1)) at hu_pos
      rw [hLF_apply] at hu_pos
      have hinn : inner ℝ a_x u = -‖a_x‖ := by
        simp only [u, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hn_pos.ne']
      dsimp only at hu_pos
      linarith
  have hneg_grad_eq : -lorentzGrad g f x = S_x (-a_x, a_t) := by
    refine sub_eq_zero.mp
      ((g.nondegenerate x).1 (-lorentzGrad g f x - S_x (-a_x, a_t)) fun w ↦ ?_)
    change g x (-lorentzGrad g f x - S_x (-a_x, a_t)) w = 0
    simp only [map_sub, map_neg, sub_apply, neg_apply, apply_lorentzGrad_apply]
    have hw_eq : (w : E) = A.symm (A w) := (A.symm_apply_apply w).symm
    have h1 : mvfderiv I f x w = inner ℝ a_x (A w).1 + a_t * (A w).2 := by
      change df_x w = _
      have hw_t : w = S_x (A w) := hw_eq
      conv_lhs => rw [hw_t]
      exact hLF_apply (A w)
    have h2 : g x (S_x (-a_x, a_t)) w = -inner ℝ a_x (A w).1 - a_t * (A w).2 := by
      change g x (A.symm (-a_x, a_t)) w = _
      rw [hAg (A.symm (-a_x, a_t)) w, A.apply_symm_apply]
      simp only [inner_neg_left]
    linarith
  rw [isFutureTimelikeVector_iff, hneg_grad_eq]
  have h1 := hAg (A.symm (-a_x, a_t)) (A.symm (-a_x, a_t))
  rw [A.apply_symm_apply, real_inner_self_eq_norm_sq, norm_neg] at h1
  have h2 := hAv₀ (A.symm (-a_x, a_t))
  rw [A.apply_symm_apply] at h2
  have hsqrt_pos : 0 < Real.sqrt (-g x (τ x) (τ x)) :=
    Real.sqrt_pos.mpr (neg_pos.mpr (τ.timelike x))
  refine ⟨?_, ?_⟩
  · change g x (A.symm (-a_x, a_t)) (A.symm (-a_x, a_t)) < 0
    rw [h1]; dsimp only
    have hsq : ‖a_x‖ ^ 2 < a_t ^ 2 := pow_lt_pow_left₀ hnorm_lt (norm_nonneg a_x) (by omega)
    nlinarith [norm_nonneg a_x]
  · change g x (τ x) (A.symm (-a_x, a_t)) < 0
    rw [h2]; dsimp only
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hsqrt_pos) hat_pos

/-- **Lorentzian Cauchy--Schwarz domination on compact sets**: if `Φ` and `φ` are smooth scalar
functions on `X`, `K ⊆ X` is compact, and `dΦ_y(v) > 0` for all `y ∈ K` and all future-pointing
`g`-causal `v`, then there exists `C > 0` such that `C * dΦ_y(v) + dφ_y(v) > 0` for all `y ∈ K`
and all future-pointing `g`-causal `v`. -/
theorem exists_const_dom_mvfderiv_on_compact {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {Φ φ : X → ℝ}
    (hΦ_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ Φ) (hφ_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    {K : Set X} (hK : IsCompact K)
    (hΦ_pos : ∀ y ∈ K, ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
      0 < mvfderiv I Φ y v) :
    ∃ C > (0 : ℝ), ∀ y ∈ K, ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
      0 < C * mvfderiv I Φ y v + mvfderiv I φ y v := by
  by_cases hKne : K.Nonempty
  · let W : Π x : X, TangentSpace I x := fun x ↦ -lorentzGrad g Φ x
    let Z : Π x : X, TangentSpace I x := fun x ↦ lorentzGrad g φ x
    have hW_sm : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (W x)) :=
      (contMDiff_lorentzGrad g hΦ_sm).neg_section
    have hZ_sm : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (Z x)) :=
      contMDiff_lorentzGrad g hφ_sm
    have hWW_cont : Continuous (fun y : X ↦ g y (W y) (W y)) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (contMDiffAt_totalSpace_iff.mp
          ((g.contMDiff.clm_bundle_apply₂ hW_sm hW_sm) y)).2.continuousAt
    have hWZ_cont : Continuous (fun y : X ↦ g y (W y) (Z y)) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (contMDiffAt_totalSpace_iff.mp
          ((g.contMDiff.clm_bundle_apply₂ hW_sm hZ_sm) y)).2.continuousAt
    have hZZ_cont : Continuous (fun y : X ↦ g y (Z y) (Z y)) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (contMDiffAt_totalSpace_iff.mp
          ((g.contMDiff.clm_bundle_apply₂ hZ_sm hZ_sm) y)).2.continuousAt
    have hW_tl : ∀ y ∈ K, g y (W y) (W y) < 0 := fun y hy ↦
      ((isFutureTimelikeVector_iff _ _ _).mp
        (isFutureTimelikeVector_neg_lorentzGrad_of_forall_futureCausal_pos hg (hΦ_pos y hy))).1
    let α : X → ℝ := fun y ↦ (-g y (W y) (W y))⁻¹
    have hα_contOn : ContinuousOn α K :=
      hWW_cont.neg.continuousOn.inv₀ fun y hy ↦ (neg_pos.mpr (hW_tl y hy)).ne'
    let M_fn : X → ℝ := fun y ↦
      Real.sqrt (max 0 ((g y (Z y) (Z y) + α y * (g y (W y) (Z y)) ^ 2) * α y)) +
        |α y * g y (W y) (Z y)|
    have hM_contOn : ContinuousOn M_fn K := by
      have h1 : ContinuousOn
          (fun y ↦ (g y (Z y) (Z y) + α y * (g y (W y) (Z y)) ^ 2) * α y) K :=
        (hZZ_cont.continuousOn.add (hα_contOn.mul (hWZ_cont.pow 2).continuousOn)).mul hα_contOn
      exact (Real.continuous_sqrt.comp_continuousOn (ContinuousOn.sup continuousOn_const h1)).add
        (hα_contOn.mul hWZ_cont.continuousOn).abs
    obtain ⟨y_max, -, hy_max⟩ := hK.exists_isMaxOn hKne hM_contOn
    set C : ℝ := max 1 (M_fn y_max + 1)
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC_pos, fun y hy v hv ↦ ?_⟩
    have hW_neg : g y (W y) (W y) < 0 := hW_tl y hy
    have hα_pos : 0 < α y := inv_pos.mpr (neg_pos.mpr hW_neg)
    have hα_mul : α y * g y (W y) (W y) = -1 := by
      dsimp only [α]
      have hne : g y (W y) (W y) ≠ 0 := hW_neg.ne
      field_simp [hne]
    have hdΦ_pos : 0 < mvfderiv I Φ y v := hΦ_pos y hy v hv
    have hWv : g y (W y) v = -mvfderiv I Φ y v := by
      simp only [W, map_neg, neg_apply, apply_lorentzGrad_apply]
    have hZv : g y (Z y) v = mvfderiv I φ y v := apply_lorentzGrad_apply g φ y v
    let u : TangentSpace I y := v + (α y * g y (W y) v) • W y
    let z_ort : TangentSpace I y := Z y + (α y * g y (W y) (Z y)) • W y
    have hu_ort : g y (W y) u = 0 := by
      simp only [u, map_add, map_smul, smul_eq_mul]
      calc g y (W y) v + α y * g y (W y) v * g y (W y) (W y)
          = g y (W y) v * (1 + α y * g y (W y) (W y)) := by ring
        _ = 0 := by rw [hα_mul]; ring
    have hz_ort : g y (W y) z_ort = 0 := by
      simp only [z_ort, map_add, map_smul, smul_eq_mul]
      calc g y (W y) (Z y) + α y * g y (W y) (Z y) * g y (W y) (W y)
          = g y (W y) (Z y) * (1 + α y * g y (W y) (W y)) := by ring
        _ = 0 := by rw [hα_mul]; ring
    have huu_le : g y u u ≤ α y * (mvfderiv I Φ y v) ^ 2 := by
      have hexp : g y u u = g y v v + α y * (mvfderiv I Φ y v) ^ 2 := by
        simp only [u, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          g.apply_comm y v (W y), hWv]
        have hring : g y v v + α y * -mvfderiv I Φ y v * -mvfderiv I Φ y v +
            α y * -mvfderiv I Φ y v *
              (-mvfderiv I Φ y v + α y * -mvfderiv I Φ y v * g y (W y) (W y)) =
            g y v v + (mvfderiv I Φ y v) ^ 2 * α y * (2 + α y * g y (W y) (W y)) := by ring
        rw [hring, hα_mul]; ring
      rw [hexp]
      linarith [((isFutureCausalVector_iff τ y v).mp hv).1]
    have hzz_eq : g y z_ort z_ort = g y (Z y) (Z y) + α y * (g y (W y) (Z y)) ^ 2 := by
      simp only [z_ort, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        g.apply_comm y (Z y) (W y)]
      have hring : g y (Z y) (Z y) + α y * g y (W y) (Z y) * g y (W y) (Z y) +
          α y * g y (W y) (Z y) *
            (g y (W y) (Z y) + α y * g y (W y) (Z y) * g y (W y) (W y)) =
          g y (Z y) (Z y) + (g y (W y) (Z y)) ^ 2 * α y * (2 + α y * g y (W y) (W y)) := by ring
      rw [hring, hα_mul]; ring
    have hzu_nn : 0 ≤ g y z_ort z_ort := hg.nonneg_of_ortho_timelike hW_neg hz_ort
    have huu_nn : 0 ≤ g y u u := hg.nonneg_of_ortho_timelike hW_neg hu_ort
    have hcs_sq : (g y z_ort u) ^ 2 ≤ g y z_ort z_ort * g y u u := by
      by_cases hu0 : g y u u = 0
      · have hlin : ∀ t : ℝ, 0 ≤ g y z_ort z_ort + 2 * t * g y z_ort u := fun t ↦ by
          have h1 : g y (W y) (z_ort + t • u) = 0 := by
            simp only [map_add, map_smul, smul_eq_mul, hz_ort, hu_ort, mul_zero, add_zero]
          have h2 := hg.nonneg_of_ortho_timelike hW_neg h1
          have hexp : g y (z_ort + t • u) (z_ort + t • u) =
              g y z_ort z_ort + 2 * t * g y z_ort u + t ^ 2 * g y u u := by
            simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
              g.apply_comm y u z_ort]
            ring
          rw [hexp, hu0, mul_zero, add_zero] at h2
          exact h2
        have hzu0 : g y z_ort u = 0 := by
          by_contra hne
          have ht := hlin (-(g y z_ort z_ort + 1) / (2 * g y z_ort u))
          have hcancel : 2 * (-(g y z_ort z_ort + 1) / (2 * g y z_ort u)) * g y z_ort u =
              -(g y z_ort z_ort + 1) := by field_simp [hne]
          linarith
        rw [hzu0, hu0]; norm_num
      · have hu_pos : 0 < g y u u := lt_of_le_of_ne huu_nn (Ne.symm hu0)
        set t₀ : ℝ := -(g y z_ort u / g y u u)
        have h1 : g y (W y) (z_ort + t₀ • u) = 0 := by
          simp only [map_add, map_smul, smul_eq_mul, hz_ort, hu_ort, mul_zero, add_zero]
        have h2 := hg.nonneg_of_ortho_timelike hW_neg h1
        have hexp : g y (z_ort + t₀ • u) (z_ort + t₀ • u) =
            g y z_ort z_ort + 2 * t₀ * g y z_ort u + t₀ ^ 2 * g y u u := by
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
            g.apply_comm y u z_ort]
          ring
        rw [hexp] at h2
        have hmul := mul_le_mul_of_nonneg_right h2 hu_pos.le
        dsimp only [t₀] at hmul
        have hsimp : (g y z_ort z_ort + 2 * -(g y z_ort u / g y u u) * g y z_ort u +
            (-(g y z_ort u / g y u u)) ^ 2 * g y u u) * g y u u =
            g y z_ort z_ort * g y u u - (g y z_ort u) ^ 2 := by
          field_simp [hu_pos.ne']; ring
        linarith
    have hzu_abs : |g y z_ort u| ≤
        Real.sqrt (max 0 ((g y (Z y) (Z y) + α y * (g y (W y) (Z y)) ^ 2) * α y)) *
          mvfderiv I Φ y v := by
      have hprod_le : (g y z_ort u) ^ 2 ≤
          max 0 ((g y (Z y) (Z y) + α y * (g y (W y) (Z y)) ^ 2) * α y) *
            (mvfderiv I Φ y v) ^ 2 := by
        calc (g y z_ort u) ^ 2
            ≤ g y z_ort z_ort * g y u u := hcs_sq
          _ ≤ g y z_ort z_ort * (α y * (mvfderiv I Φ y v) ^ 2) :=
              mul_le_mul_of_nonneg_left huu_le hzu_nn
          _ = ((g y (Z y) (Z y) + α y * (g y (W y) (Z y)) ^ 2) * α y) *
                (mvfderiv I Φ y v) ^ 2 := by rw [hzz_eq]; ring
          _ ≤ max 0 ((g y (Z y) (Z y) + α y * (g y (W y) (Z y)) ^ 2) * α y) *
                (mvfderiv I Φ y v) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      have hsq_rhs : (Real.sqrt (max 0 ((g y (Z y) (Z y) + α y * (g y (W y) (Z y)) ^ 2) * α y)) *
          mvfderiv I Φ y v) ^ 2 =
          max 0 ((g y (Z y) (Z y) + α y * (g y (W y) (Z y)) ^ 2) * α y) *
            (mvfderiv I Φ y v) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_max_left _ _)]
      rw [← hsq_rhs, ← sq_abs (g y z_ort u)] at hprod_le
      exact le_of_sq_le_sq hprod_le (mul_nonneg (Real.sqrt_nonneg _) hdΦ_pos.le)
    have hdecomp_φ : mvfderiv I φ y v =
        g y z_ort u + (α y * g y (W y) (Z y)) * mvfderiv I Φ y v := by
      have h1 : g y z_ort u = g y (Z y) u := by
        simp only [z_ort, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          hu_ort, mul_zero, add_zero]
      rw [h1]
      simp only [u, map_add, map_smul, smul_eq_mul, g.apply_comm y (Z y) (W y), hWv, hZv]
      ring
    have habs_φ : |mvfderiv I φ y v| ≤ M_fn y * mvfderiv I Φ y v := by
      rw [hdecomp_φ]
      calc |g y z_ort u + (α y * g y (W y) (Z y)) * mvfderiv I Φ y v|
          ≤ |g y z_ort u| + |(α y * g y (W y) (Z y)) * mvfderiv I Φ y v| := abs_add_le _ _
        _ = |g y z_ort u| + |α y * g y (W y) (Z y)| * mvfderiv I Φ y v := by
            rw [abs_mul, abs_of_pos hdΦ_pos]
        _ ≤ Real.sqrt (max 0 ((g y (Z y) (Z y) + α y * (g y (W y) (Z y)) ^ 2) * α y)) *
              mvfderiv I Φ y v + |α y * g y (W y) (Z y)| * mvfderiv I Φ y v := by
            linarith [hzu_abs]
        _ = M_fn y * mvfderiv I Φ y v := by dsimp only [M_fn]; ring
    have hle_max : M_fn y ≤ M_fn y_max := hy_max hy
    have h1_max : M_fn y_max + 1 ≤ C := le_max_right 1 (M_fn y_max + 1)
    have hC_gt : M_fn y + 1 ≤ C := by linarith
    have hneg_φ : -(M_fn y * mvfderiv I Φ y v) ≤ mvfderiv I φ y v := (abs_le.mp habs_φ).1
    have hmul_C : (M_fn y + 1) * mvfderiv I Φ y v ≤ C * mvfderiv I Φ y v :=
      mul_le_mul_of_nonneg_right hC_gt hdΦ_pos.le
    linarith
  · exact ⟨1, zero_lt_one, fun y hy ↦ (hKne ⟨y, hy⟩).elim⟩

omit [FiniteDimensional ℝ E] in
/-- **Quadratic cone domination of widened metrics**: for `g̃ = widenedMetric g τ λ` and
`τ̃ = widenedTimeOrientation g τ λ`, at every `x : X` the factor `κ = λ(x) / (1 + λ(x)) ∈ (0, 1)`
satisfies `g̃_x(v, v) ≤ g_x(v, v) - κ (-g̃_x(τ̃ x, τ̃ x))⁻¹ (g̃_x(τ̃ x, v))^2`. -/
theorem widenedMetric_quad_dom (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) (lam : X → ℝ) (hlam_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam)
    (hlam_pos : ∀ x, 0 < lam x) (x : X) :
    let g_w := widenedMetric g τ lam hlam_sm hlam_pos
    let τ_w := widenedTimeOrientation g τ lam hlam_sm hlam_pos
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I x,
      g_w x v v ≤ g x v v - κ * (-g_w x (τ_w x) (τ_w x))⁻¹ * (g_w x (τ_w x) v) ^ 2 := by
  intro g_w τ_w
  refine ⟨lam x / (1 + lam x),
    ⟨div_pos (hlam_pos x) (by linarith [hlam_pos x]),
      (div_lt_one (by linarith [hlam_pos x])).mpr (by linarith)⟩,
    fun v ↦ ?_⟩
  have hT_ne : g x (τ x) (τ x) ≠ 0 := (τ.timelike x).ne
  have h1_ne : 1 + lam x ≠ 0 := by linarith [hlam_pos x]
  simp only [g_w, τ_w, widenedTimeOrientation_apply, widenedMetric_apply]
  have heq : g x v v - lam x * (-g x (τ x) (τ x))⁻¹ * g x (τ x) v * g x (τ x) v =
      g x v v - lam x / (1 + lam x) *
        (-(g x (τ x) (τ x) - lam x * (-g x (τ x) (τ x))⁻¹ * g x (τ x) (τ x) * g x (τ x) (τ x)))⁻¹ *
        (g x (τ x) v - lam x * (-g x (τ x) (τ x))⁻¹ * g x (τ x) (τ x) * g x (τ x) v) ^ 2 := by
    field_simp [hT_ne, h1_ne]
    ring
  exact heq.le

end CovectorAndDomination

/-! ### 2. Model-Space Hyperboloid Hup Factor -/

section ModelHup

private def modelConeGlue (n : ℕ) (θ₂ δ_t : ℝ) (w : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  expNegInvGlue (w.2 + δ_t) *
    expNegInvGlue (θ₂ ^ 2 * (w.2 + δ_t) ^ 2 - inner ℝ w.1 w.1)

private theorem contDiff_modelConeGlue (n : ℕ) (θ₂ δ_t : ℝ) :
    ContDiff ℝ ∞ (modelConeGlue n θ₂ δ_t) := by
  unfold modelConeGlue
  have h1 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ w.2 + δ_t) :=
    contDiff_snd.add contDiff_const
  have h2 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      θ₂ ^ 2 * (w.2 + δ_t) ^ 2 - inner ℝ w.1 w.1) :=
    (contDiff_const.mul (h1.pow 2)).sub (contDiff_fst.inner ℝ contDiff_fst)
  exact (expNegInvGlue.contDiff.comp h1).mul (expNegInvGlue.contDiff.comp h2)

private theorem modelConeGlue_nonneg (n : ℕ) (θ₂ δ_t : ℝ) (w : EuclideanSpace ℝ (Fin n) × ℝ) :
    0 ≤ modelConeGlue n θ₂ δ_t w :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private theorem modelConeGlue_pos_iff {n : ℕ} {θ₂ δ_t : ℝ} (hθ₂ : 0 < θ₂)
    (w : EuclideanSpace ℝ (Fin n) × ℝ) :
    0 < modelConeGlue n θ₂ δ_t w ↔ 0 < w.2 + δ_t ∧ ‖w.1‖ < θ₂ * (w.2 + δ_t) := by
  unfold modelConeGlue
  have h1_nn := expNegInvGlue.nonneg (w.2 + δ_t)
  have h2_nn := expNegInvGlue.nonneg (θ₂ ^ 2 * (w.2 + δ_t) ^ 2 - inner ℝ w.1 w.1)
  have hexp_pos : ∀ s : ℝ, 0 < expNegInvGlue s ↔ 0 < s := fun s ↦
    ⟨fun h ↦ not_le.mp fun hle ↦ (expNegInvGlue.zero_of_nonpos hle ▸ h).false,
      expNegInvGlue.pos_of_pos⟩
  constructor
  · intro hpos
    have ha : 0 < expNegInvGlue (w.2 + δ_t) :=
      lt_of_le_of_ne h1_nn fun h0 ↦ by rw [← h0, zero_mul] at hpos; exact hpos.false
    have hb : 0 < expNegInvGlue (θ₂ ^ 2 * (w.2 + δ_t) ^ 2 - inner ℝ w.1 w.1) :=
      lt_of_le_of_ne h2_nn fun h0 ↦ by rw [← h0, mul_zero] at hpos; exact hpos.false
    have hA : 0 < w.2 + δ_t := (hexp_pos _).mp ha
    have hB : 0 < θ₂ ^ 2 * (w.2 + δ_t) ^ 2 - ‖w.1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; exact (hexp_pos _).mp hb
    have hsq : ‖w.1‖ ^ 2 < (θ₂ * (w.2 + δ_t)) ^ 2 := by nlinarith
    refine ⟨hA, ?_⟩
    by_contra hge
    have hle : θ₂ * (w.2 + δ_t) ≤ ‖w.1‖ := not_lt.mp hge
    have hsq_ge : (θ₂ * (w.2 + δ_t)) ^ 2 ≤ ‖w.1‖ ^ 2 :=
      pow_le_pow_left₀ (mul_pos hθ₂ hA).le hle 2
    linarith
  · rintro ⟨hA, hnorm⟩
    have hsq : ‖w.1‖ ^ 2 < (θ₂ * (w.2 + δ_t)) ^ 2 :=
      pow_lt_pow_left₀ hnorm (norm_nonneg _) (by omega)
    have hB : 0 < θ₂ ^ 2 * (w.2 + δ_t) ^ 2 - inner ℝ w.1 w.1 := by
      rw [real_inner_self_eq_norm_sq]; nlinarith
    exact mul_pos (expNegInvGlue.pos_of_pos hA) (expNegInvGlue.pos_of_pos hB)

private theorem fderiv_modelConeGlue_apply (n : ℕ) (θ₂ δ_t : ℝ)
    (w u : EuclideanSpace ℝ (Fin n) × ℝ) :
    let A := w.2 + δ_t
    let B := θ₂ ^ 2 * A ^ 2 - inner ℝ w.1 w.1
    fderiv ℝ (modelConeGlue n θ₂ δ_t) w u =
      (A⁻¹ ^ 2 * expNegInvGlue A) * expNegInvGlue B * u.2 +
        expNegInvGlue A * (B⁻¹ ^ 2 * expNegInvGlue B) *
          (2 * θ₂ ^ 2 * A * u.2 - 2 * inner ℝ w.1 u.1) := by
  intro A B
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hdA : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ z.2 + δ_t) sndL w :=
    sndL.hasFDerivAt.add_const δ_t
  have hd_sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (z.2 + δ_t) ^ 2)
      ((2 * A) • sndL) w := by
    have h := hdA.pow 2
    have heq : (2 • (w.2 + δ_t) ^ (2 - 1)) • sndL = (2 * A) • sndL :=
      ContinuousLinearMap.ext fun v ↦ by
        change (2 • (w.2 + δ_t) ^ 1) * v.2 = (2 * (w.2 + δ_t)) * v.2
        rw [nsmul_eq_mul, pow_one]
        ring
    rwa [heq] at h
  have hd_inn : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ inner ℝ z.1 z.1)
      ((fderivInnerCLM ℝ (w.1, w.1)).comp (fstL.prod fstL)) w :=
    fstL.hasFDerivAt.inner ℝ fstL.hasFDerivAt
  have hdB : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      θ₂ ^ 2 * (z.2 + δ_t) ^ 2 - inner ℝ z.1 z.1)
      ((θ₂ ^ 2) • ((2 * A) • sndL) -
        (fderivInnerCLM ℝ (w.1, w.1)).comp (fstL.prod fstL)) w :=
    (hd_sq.const_smul (θ₂ ^ 2)).sub hd_inn
  have hd_gA := (expNegInvGlue.hasDerivAt A).comp_hasFDerivAt w hdA
  have hd_gB := (expNegInvGlue.hasDerivAt B).comp_hasFDerivAt w hdB
  have hd_prod : HasFDerivAt (modelConeGlue n θ₂ δ_t) _ w := hd_gA.mul hd_gB
  rw [hd_prod.fderiv]
  have hsnd : sndL u = u.2 := rfl
  have hfst : fstL u = u.1 := rfl
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.prod_apply, hsnd, hfst, fderivInnerCLM_apply,
    real_inner_comm u.1 w.1, smul_eq_mul]
  dsimp only [A, B]
  ring

private theorem fderiv_modelConeGlue_eq_zero_of_eq_zero (n : ℕ) (θ₂ δ_t : ℝ)
    {w : EuclideanSpace ℝ (Fin n) × ℝ} (hw : modelConeGlue n θ₂ δ_t w = 0)
    (u : EuclideanSpace ℝ (Fin n) × ℝ) :
    fderiv ℝ (modelConeGlue n θ₂ δ_t) w u = 0 := by
  rw [fderiv_modelConeGlue_apply]
  rcases mul_eq_zero.mp hw with hA0 | hB0
  · rw [hA0]; ring
  · rw [hB0]; ring

private theorem fderiv_modelConeGlue_pos_of_pos {n : ℕ} {θ₁ θ₂ δ_t : ℝ}
    (hθ₁_pos : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    {w u : EuclideanSpace ℝ (Fin n) × ℝ} (hw : 0 < modelConeGlue n θ₂ δ_t w)
    (hut : 0 < u.2) (hunorm : ‖u.1‖ ≤ θ₁ * u.2) :
    0 < fderiv ℝ (modelConeGlue n θ₂ δ_t) w u := by
  have hθ₂_pos : 0 < θ₂ := hθ₁_pos.trans hθ₁₂
  obtain ⟨hA_pos, hw_norm⟩ := (modelConeGlue_pos_iff hθ₂_pos w).mp hw
  set A := w.2 + δ_t
  set B := θ₂ ^ 2 * A ^ 2 - inner ℝ w.1 w.1
  have hB_pos : 0 < B := by
    dsimp only [B]
    rw [real_inner_self_eq_norm_sq]
    have hsq : ‖w.1‖ ^ 2 < (θ₂ * A) ^ 2 := pow_lt_pow_left₀ hw_norm (norm_nonneg _) (by omega)
    nlinarith
  have hgA_pos : 0 < expNegInvGlue A := expNegInvGlue.pos_of_pos hA_pos
  have hgB_pos : 0 < expNegInvGlue B := expNegInvGlue.pos_of_pos hB_pos
  have hinn_lt : inner ℝ w.1 u.1 < θ₂ ^ 2 * A * u.2 := by
    calc inner ℝ w.1 u.1
        ≤ |inner ℝ w.1 u.1| := le_abs_self _
      _ ≤ ‖w.1‖ * ‖u.1‖ := abs_real_inner_le_norm w.1 u.1
      _ ≤ (θ₂ * A) * (θ₁ * u.2) :=
          mul_le_mul hw_norm.le hunorm (norm_nonneg _) (mul_pos hθ₂_pos hA_pos).le
      _ < (θ₂ * A) * (θ₂ * u.2) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hθ₁₂ hut) (mul_pos hθ₂_pos hA_pos)
      _ = θ₂ ^ 2 * A * u.2 := by ring
  rw [fderiv_modelConeGlue_apply]
  have hdA_pos : 0 < A⁻¹ ^ 2 * expNegInvGlue A :=
    mul_pos (pow_pos (inv_pos.mpr hA_pos) 2) hgA_pos
  have hdB_pos : 0 < B⁻¹ ^ 2 * expNegInvGlue B :=
    mul_pos (pow_pos (inv_pos.mpr hB_pos) 2) hgB_pos
  have ht1 : 0 < (A⁻¹ ^ 2 * expNegInvGlue A) * expNegInvGlue B * u.2 :=
    mul_pos (mul_pos hdA_pos hgB_pos) hut
  have ht2 : 0 < expNegInvGlue A * (B⁻¹ ^ 2 * expNegInvGlue B) *
      (2 * θ₂ ^ 2 * A * u.2 - 2 * inner ℝ w.1 u.1) :=
    mul_pos (mul_pos hgA_pos hdB_pos) (by linarith)
  linarith

end ModelHup

/-! ### 3. Local Future-Cone Hup Functions on Manifolds -/

section LocalHup

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **Local future-cone hup function**: given Lorentzian metrics `(g, τ)` and `(g̃, τ̃)` with
strict quadratic cone domination, any `z : X` and open neighborhood `U_target` of `z` admit a
smooth nonnegative function `φ` supported in `U_target`, strictly positive at `z`, whose
differential is `≥ 0` (and strictly `> 0` where `φ > 0`) along all future `g`-causal vectors
outside a compact cap `K_bad ⊆ {y | ChronoLt τ̃ z y}`. -/
theorem exists_local_future_hup [T2Space X] [I.Boundaryless] {n : ℕ}
    {g g_w : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg_w : IsLorentzianMetric n g_w)
    {τ : TimeOrientation g} {τ_w : TimeOrientation g_w}
    (hdom : ∀ (y : X) (v : TangentSpace I y),
      IsFutureCausalVector τ y v → IsFutureTimelikeVector τ_w y v)
    (hquad : ∀ x : X, ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I x,
      g_w x v v ≤ g x v v - κ * (-g_w x (τ_w x) (τ_w x))⁻¹ * (g_w x (τ_w x) v) ^ 2)
    (z : X) {U_target : Set X} (hU_open : IsOpen U_target) (hz_U : z ∈ U_target) :
    ∃ (φ : X → ℝ) (K_supp K_bad : Set X),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ φ ∧
      IsCompact K_supp ∧ K_supp ⊆ U_target ∧ (∀ y ∉ K_supp, φ y = 0) ∧
      IsCompact K_bad ∧ (∀ y ∈ K_bad, ChronoLt τ_w z y) ∧
      (∀ y : X, 0 ≤ φ y) ∧ 0 < φ z ∧
      (∀ y ∉ K_bad, ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
        0 ≤ mvfderiv I φ y v) ∧
      (∀ y ∉ K_bad, 0 < φ y → ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
        0 < mvfderiv I φ y v) := by
  obtain ⟨κ, ⟨hκ_pos, hκ_lt⟩, hκ_ineq⟩ := hquad z
  set θ₁ : ℝ := Real.sqrt (1 - κ / 2)
  have hθ₁_pos : 0 < θ₁ := Real.sqrt_pos.mpr (by linarith)
  have hθ₁_lt : θ₁ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  set θ₂ : ℝ := (1 + θ₁) / 2
  have hθ₁₂ : θ₁ < θ₂ := by dsimp [θ₂]; linarith
  have hθ₂_lt : θ₂ < 1 := by dsimp [θ₂]; linarith
  set c_in : ℝ := (1 + θ₂) / 2
  have hc_in_pos : 0 < c_in := by dsimp [c_in]; linarith
  have hc_in_lt : c_in < 1 := by dsimp [c_in]; linarith
  have hθ₂_cin : θ₂ < c_in := by dsimp [c_in]; linarith
  obtain ⟨C, -, hAg, hAv₀⟩ := exists_flatConeChart hg_w τ_w z hc_in_pos hc_in_lt one_lt_two
  let F_prod := EuclideanSpace ℝ (Fin n) × ℝ
  let e := trivializationAt E (TangentSpace I) z
  have hz_base : z ∈ e.baseSet := by simp [e]
  have hG_cont : ContinuousAt (g.inCoordinates z) z :=
    (g.contMDiffAt_inCoordinates z hz_base).continuousAt
  let A_symm : F_prod →L[ℝ] E := C.A.symm.toContinuousLinearMap
  let Q_g : X → (F_prod →L[ℝ] F_prod →L[ℝ] ℝ) := fun y ↦
    (((g.inCoordinates z y).comp A_symm).flip.comp A_symm).flip
  have hQg_apply : ∀ (y : X) (u₁ u₂ : F_prod),
      Q_g y u₁ u₂ = g.inCoordinates z y (C.A.symm u₁) (C.A.symm u₂) := fun _ _ _ ↦ rfl
  have hQg_cont : ContinuousAt Q_g z := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    set C_A : ℝ := ‖A_symm‖ * ‖A_symm‖ + 1
    have hCA_pos : 0 < C_A := by dsimp [C_A]; positivity
    filter_upwards [Metric.tendsto_nhds.mp hG_cont.tendsto (ε / C_A) (div_pos hε hCA_pos)]
      with y hy
    have hG_lt : ‖g.inCoordinates z y - g.inCoordinates z z‖ < ε / C_A := by
      simpa only [dist_eq_norm] using hy
    rw [dist_eq_norm]
    have hQ_norm :
        ‖Q_g y - Q_g z‖ ≤ ‖g.inCoordinates z y - g.inCoordinates z z‖ * (‖A_symm‖ * ‖A_symm‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₁ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ ?_
      change ‖(g.inCoordinates z y - g.inCoordinates z z) (A_symm w₁) (A_symm w₂)‖ ≤ _
      have h1 := ((g.inCoordinates z y - g.inCoordinates z z) (A_symm w₁)).le_opNorm (A_symm w₂)
      have h2 := (g.inCoordinates z y - g.inCoordinates z z).le_opNorm (A_symm w₁)
      have h3 := A_symm.le_opNorm w₁
      have h4 := A_symm.le_opNorm w₂
      calc ‖(g.inCoordinates z y - g.inCoordinates z z) (A_symm w₁) (A_symm w₂)‖
          ≤ ‖(g.inCoordinates z y - g.inCoordinates z z) (A_symm w₁)‖ * ‖A_symm w₂‖ := h1
        _ ≤ (‖g.inCoordinates z y - g.inCoordinates z z‖ * ‖A_symm w₁‖) * (‖A_symm‖ * ‖w₂‖) :=
            mul_le_mul h2 h4 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (‖g.inCoordinates z y - g.inCoordinates z z‖ * (‖A_symm‖ * ‖w₁‖)) *
              (‖A_symm‖ * ‖w₂‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖g.inCoordinates z y - g.inCoordinates z z‖ * (‖A_symm‖ * ‖A_symm‖) *
              ‖w₁‖ * ‖w₂‖ := by ring
    have hle_CA : ‖A_symm‖ * ‖A_symm‖ ≤ C_A := by dsimp [C_A]; linarith
    calc ‖Q_g y - Q_g z‖
        ≤ ‖g.inCoordinates z y - g.inCoordinates z z‖ * C_A :=
          hQ_norm.trans (mul_le_mul_of_nonneg_left hle_CA (norm_nonneg _))
      _ < (ε / C_A) * C_A := mul_lt_mul_of_pos_right hG_lt hCA_pos
      _ = ε := div_mul_cancel₀ ε hCA_pos.ne'
  have hQg_z_ge : ∀ u : F_prod, ‖u.1‖ ^ 2 - (1 - κ) * u.2 ^ 2 ≤ Q_g z u u := fun u ↦ by
    rw [hQg_apply, g.inCoordinates_apply z hz_base]
    have he_id : ∀ v : E, e.symm z v = v := fun v ↦ by
      have h1 : e.continuousLinearMapAt ℝ z (v : TangentSpace I z) = v :=
        continuousLinearMapAt_trivializationAt_self (I := I) z v
      have h2 := Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hz_base
        (v : TangentSpace I z)
      rw [h1, Trivialization.symmL_apply (R := ℝ) e hz_base] at h2
      exact h2
    rw [he_id]
    have hgw_u : g_w z (C.A.symm u) (C.A.symm u) = ‖u.1‖ ^ 2 - u.2 ^ 2 := by
      have h1 := hAg (C.A.symm u) (C.A.symm u)
      rw [C.A.apply_symm_apply, real_inner_self_eq_norm_sq, ← sq] at h1
      exact h1
    have hgw_τ : (g_w z (τ_w z) (C.A.symm u)) ^ 2 = (-g_w z (τ_w z) (τ_w z)) * u.2 ^ 2 := by
      have h2 := hAv₀ (C.A.symm u)
      rw [C.A.apply_symm_apply] at h2
      have ha_nn : 0 ≤ -g_w z (τ_w z) (τ_w z) := (neg_pos.mpr (τ_w.timelike z)).le
      calc (g_w z (τ_w z) (C.A.symm u)) ^ 2
          = (-Real.sqrt (-g_w z (τ_w z) (τ_w z)) * u.2) ^ 2 := by rw [h2]
        _ = (Real.sqrt (-g_w z (τ_w z) (τ_w z))) ^ 2 * u.2 ^ 2 := by ring
        _ = (-g_w z (τ_w z) (τ_w z)) * u.2 ^ 2 := by rw [Real.sq_sqrt ha_nn]
    have hineq := hκ_ineq (C.A.symm u)
    have hg_ne : g_w z (τ_w z) (τ_w z) ≠ 0 := (τ_w.timelike z).ne
    have hterm : κ * (-g_w z (τ_w z) (τ_w z))⁻¹ * (g_w z (τ_w z) (C.A.symm u)) ^ 2 =
        κ * u.2 ^ 2 := by
      rw [hgw_τ]; field_simp [hg_ne]
    change _ ≤ g z (C.A.symm u) (C.A.symm u)
    linarith
  set η_Q : ℝ := κ / 8
  have hηQ_pos : 0 < η_Q := by dsimp [η_Q]; positivity
  have hev_Q : ∀ᶠ y in 𝓝 z, ‖Q_g y - Q_g z‖ < η_Q :=
    (Metric.tendsto_nhds.mp hQg_cont.tendsto η_Q hηQ_pos).mono fun y hy ↦ by
      simpa only [dist_eq_norm] using hy
  let U_cone : Set X := C.dom ∩ U_target ∩ {y : X | ‖Q_g y - Q_g z‖ < η_Q}
  have hU_cone_nhds : U_cone ∈ 𝓝 z :=
    inter_mem (inter_mem (C.isOpen_dom.mem_nhds C.mem_dom_self) (hU_open.mem_nhds hz_U)) hev_Q
  have hinv_contAt0 : ContinuousAt C.invCoord (0, 0) :=
    C.contMDiffOn_invCoord.continuousOn.continuousAt
      (prod_mem_nhds (Metric.closedBall_mem_nhds 0 (by linarith [C.r₀_pos]))
        (Icc_mem_nhds (by linarith [C.r₀_pos]) (by linarith [C.r₀_pos])))
  have hpre_nhds : C.invCoord ⁻¹' U_cone ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) :=
    hinv_contAt0.preimage_mem_nhds (C.invCoord_zero.symm ▸ hU_cone_nhds)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  set M_sl : ℝ := (θ₂ + c_in) / (c_in - θ₂) + 1
  have hM_gt_one : 1 < M_sl := by
    dsimp [M_sl]
    have h1 : 0 < (θ₂ + c_in) / (c_in - θ₂) := div_pos (by linarith) (by linarith)
    linarith
  have hM3_pos : 0 < M_sl + 3 := by linarith
  set δ_t : ℝ := min (r₁ / (2 * (M_sl + 3))) (C.r₀ / (M_sl + 3))
  have hδ_pos : 0 < δ_t :=
    lt_min (div_pos hr₁_pos (mul_pos zero_lt_two hM3_pos)) (div_pos C.r₀_pos hM3_pos)
  have hδ_r₁ : (M_sl + 2) * δ_t < r₁ := by
    have hle : δ_t ≤ r₁ / (2 * (M_sl + 3)) := min_le_left _ _
    have h1 : (M_sl + 2) * δ_t ≤ (M_sl + 2) * (r₁ / (2 * (M_sl + 3))) :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    have h2 : (M_sl + 2) * (r₁ / (2 * (M_sl + 3))) < r₁ := by
      rw [mul_div_assoc', div_lt_iff₀ (mul_pos zero_lt_two hM3_pos)]; nlinarith
    exact h1.trans_lt h2
  have hδ_r₀ : (M_sl + 2) * δ_t < 4 * C.r₀ := by
    have hle : δ_t ≤ C.r₀ / (M_sl + 3) := min_le_right _ _
    have h1 : (M_sl + 2) * δ_t ≤ (M_sl + 2) * (C.r₀ / (M_sl + 3)) :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    have h2 : (M_sl + 2) * (C.r₀ / (M_sl + 3)) < 4 * C.r₀ := by
      rw [mul_div_assoc', div_lt_iff₀ hM3_pos]; nlinarith [C.r₀_pos]
    exact h1.trans_lt h2
  have h3δ_r₀ : 3 * δ_t < 4 * C.r₀ :=
    (mul_lt_mul_of_pos_right (by linarith : (3 : ℝ) < M_sl + 2) hδ_pos).trans hδ_r₀
  let cut_t : F_prod → ℝ := fun w ↦ Real.smoothTransition ((M_sl + 1) - w.2 / δ_t)
  let h_E : F_prod → ℝ := fun w ↦ cut_t w * modelConeGlue n θ₂ δ_t w
  have hcut_cd : ContDiff ℝ ∞ cut_t :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_snd.div_const δ_t))
  have hhE_cd : ContDiff ℝ ∞ h_E := hcut_cd.mul (contDiff_modelConeGlue n θ₂ δ_t)
  let box_E : Set F_prod :=
    Metric.closedBall 0 ((M_sl + 2) * δ_t) ×ˢ Icc (-δ_t) ((M_sl + 1) * δ_t)
  have hbox_comp : IsCompact box_E := (isCompact_closedBall _ _).prod isCompact_Icc
  have hbox_in_cyl4 : box_E ⊆ Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀) :=
    fun w hw ↦ by
      have hw1 : ‖w.1‖ ≤ (M_sl + 2) * δ_t := by
        simpa [dist_zero_right] using Metric.mem_closedBall.mp hw.1
      refine ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hw1.trans_lt hδ_r₀), ?_, ?_⟩
      · linarith [hw.2.1, h3δ_r₀, hδ_pos]
      · linarith [hw.2.2, hδ_r₀, hδ_pos]
  have hbox_in_ball_r₁ : box_E ⊆ Metric.ball (0, 0) r₁ := fun w hw ↦ by
    rw [Metric.mem_ball, Prod.dist_eq]
    dsimp only
    rw [dist_zero_right, Real.dist_eq, sub_zero]
    have hw1 : ‖w.1‖ ≤ (M_sl + 2) * δ_t := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp hw.1
    have hw2 : |w.2| ≤ (M_sl + 2) * δ_t := by
      have h3_le : 3 * δ_t ≤ (M_sl + 2) * δ_t :=
        mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      exact abs_le.mpr ⟨by linarith [hw.2.1, h3_le, hδ_pos], by linarith [hw.2.2, hδ_pos]⟩
    exact max_lt (hw1.trans_lt hδ_r₁) (hw2.trans_lt hδ_r₁)
  have hhE_zero_out : ∀ w ∉ box_E, h_E w = 0 := fun w hw_not ↦ by
    by_cases ht_lo : w.2 < -δ_t
    · have hq0 : modelConeGlue n θ₂ δ_t w = 0 := by
        unfold modelConeGlue
        rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]
      simp [h_E, hq0]
    by_cases ht_hi : (M_sl + 1) * δ_t < w.2
    · have hc0 : cut_t w = 0 := by
        dsimp [cut_t]
        refine Real.smoothTransition.zero_of_nonpos ?_
        have h1 : M_sl + 1 < w.2 / δ_t := (lt_div_iff₀ hδ_pos).mpr ht_hi
        linarith
      simp [h_E, hc0]
    have hnorm_gt : (M_sl + 2) * δ_t < ‖w.1‖ := by
      by_contra hle
      exact hw_not ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact not_lt.mp hle),
        not_lt.mp ht_lo, not_lt.mp ht_hi⟩
    have hq0 : modelConeGlue n θ₂ δ_t w = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (modelConeGlue_nonneg n θ₂ δ_t w) (Ne.symm hne)
      obtain ⟨_, hwn⟩ := (modelConeGlue_pos_iff (hθ₁_pos.trans hθ₁₂) w).mp hpos
      have hle_t : θ₂ * (w.2 + δ_t) < (M_sl + 2) * δ_t := by
        have h1 : w.2 + δ_t ≤ (M_sl + 2) * δ_t := by linarith [not_lt.mp ht_hi]
        calc θ₂ * (w.2 + δ_t) ≤ θ₂ * ((M_sl + 2) * δ_t) :=
              mul_le_mul_of_nonneg_left h1 (hθ₁_pos.trans hθ₁₂).le
          _ < 1 * ((M_sl + 2) * δ_t) :=
              mul_lt_mul_of_pos_right hθ₂_lt (by positivity)
          _ = (M_sl + 2) * δ_t := one_mul _
      linarith
    simp [h_E, hq0]
  let K_supp : Set X := C.invCoord '' box_E
  have hK_supp_comp : IsCompact K_supp :=
    hbox_comp.image_of_continuousOn (C.contMDiffOn_invCoord.continuousOn.mono fun w hw ↦
      ⟨Metric.ball_subset_closedBall (hbox_in_cyl4 hw).1,
        Ioo_subset_Icc_self (hbox_in_cyl4 hw).2⟩)
  have hK_supp_U : K_supp ⊆ U_cone := by
    rintro _ ⟨w, hw, rfl⟩
    exact hr₁_sub (hbox_in_ball_r₁ hw)
  classical
  let φ : X → ℝ := fun y ↦ if y ∈ C.dom then h_E (C.coord y) else 0
  have hφ_out : ∀ y ∉ K_supp, φ y = 0 := fun y hy_not ↦ by
    by_cases hy_dom : y ∈ C.dom
    · simp only [φ, hy_dom, ↓reduceIte]
      refine hhE_zero_out (C.coord y) fun hmem ↦ hy_not ?_
      exact ⟨C.coord y, hmem, C.left_inv y hy_dom⟩
    · simp only [φ, hy_dom, ↓reduceIte]
  have hφ_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ := fun y₀ ↦ by
    by_cases hy₀ : y₀ ∈ C.dom
    · have hev : φ =ᶠ[𝓝 y₀] h_E ∘ C.coord :=
        eventuallyEq_of_mem (C.isOpen_dom.mem_nhds hy₀) fun y hy ↦ by
          simp only [φ, hy, ↓reduceIte, Function.comp_apply]
      exact ((hhE_cd.contMDiff.comp_contMDiffOn C.contMDiffOn_coord).contMDiffAt
        (C.isOpen_dom.mem_nhds hy₀)).congr_of_eventuallyEq hev
    · have hy₀_not : y₀ ∉ K_supp := fun hmem ↦ hy₀ (hK_supp_U hmem).1.1
      have hev : φ =ᶠ[𝓝 y₀] 0 :=
        eventuallyEq_of_mem (hK_supp_comp.isClosed.isOpen_compl.mem_nhds hy₀_not)
          fun y hy ↦ hφ_out y hy
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  let K_bad_E : Set F_prod :=
    {w : F_prod | M_sl * δ_t ≤ w.2 ∧ w.2 ≤ (M_sl + 1) * δ_t ∧ ‖w.1‖ ≤ θ₂ * (w.2 + δ_t)}
  have hKbadE_sub : K_bad_E ⊆ box_E := fun w ⟨ht1, ht2, hwn⟩ ↦ by
    have hw2_nn : 0 ≤ w.2 :=
      (mul_nonneg (zero_lt_one.trans hM_gt_one).le hδ_pos.le).trans ht1
    refine ⟨Metric.mem_closedBall.mpr ?_, by linarith, ht2⟩
    rw [dist_zero_right]
    have h1 : w.2 + δ_t ≤ (M_sl + 2) * δ_t := by linarith
    calc ‖w.1‖ ≤ θ₂ * (w.2 + δ_t) := hwn
      _ ≤ 1 * ((M_sl + 2) * δ_t) :=
          mul_le_mul hθ₂_lt.le h1 (by linarith) zero_le_one
      _ = (M_sl + 2) * δ_t := one_mul _
  have hKbadE_closed : IsClosed K_bad_E := by
    have h1 : IsClosed {w : F_prod | M_sl * δ_t ≤ w.2} :=
      isClosed_le continuous_const continuous_snd
    have h2 : IsClosed {w : F_prod | w.2 ≤ (M_sl + 1) * δ_t} :=
      isClosed_le continuous_snd continuous_const
    have h3 : IsClosed {w : F_prod | ‖w.1‖ ≤ θ₂ * (w.2 + δ_t)} :=
      isClosed_le (continuous_norm.comp continuous_fst)
        (continuous_const.mul (continuous_snd.add continuous_const))
    exact h1.inter (h2.inter h3)
  have hKbadE_comp : IsCompact K_bad_E := hbox_comp.of_isClosed_subset hKbadE_closed hKbadE_sub
  let K_bad : Set X := C.invCoord '' K_bad_E
  have hKbad_comp : IsCompact K_bad :=
    hKbadE_comp.image_of_continuousOn (C.contMDiffOn_invCoord.continuousOn.mono fun w hw ↦
      ⟨Metric.ball_subset_closedBall (hbox_in_cyl4 (hKbadE_sub hw)).1,
        Ioo_subset_Icc_self (hbox_in_cyl4 (hKbadE_sub hw)).2⟩)
  have hKbad_chrono : ∀ y ∈ K_bad, ChronoLt τ_w z y := by
    rintro _ ⟨w, hw, rfl⟩
    have ht1 : M_sl * δ_t ≤ w.2 := hw.1
    have hwn : ‖w.1‖ ≤ θ₂ * (w.2 + δ_t) := hw.2.2
    have h0_mem : ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈
        Metric.ball 0 (4 * C.r₀) ×ˢ Ioo (-4 * C.r₀) (4 * C.r₀) :=
      ⟨Metric.mem_ball_self (mul_pos (by norm_num) C.r₀_pos),
        by linarith [C.r₀_pos], by linarith [C.r₀_pos]⟩
    have hw_mem := hbox_in_cyl4 (hKbadE_sub hw)
    have ht_pos : (0 : ℝ) < w.2 := lt_of_lt_of_le (mul_pos (zero_lt_one.trans hM_gt_one) hδ_pos) ht1
    have hcone : ‖w.1 - 0‖ ≤ c_in * (w.2 - 0) := by
      rw [sub_zero, sub_zero]
      have hdiff_pos : 0 < c_in - θ₂ := sub_pos.mpr hθ₂_cin
      have hM_ge : θ₂ / (c_in - θ₂) ≤ M_sl := by
        dsimp [M_sl]
        have h1 : θ₂ / (c_in - θ₂) ≤ (θ₂ + c_in) / (c_in - θ₂) :=
          div_le_div_of_nonneg_right (by linarith) hdiff_pos.le
        linarith
      have hmul : θ₂ * δ_t ≤ (c_in - θ₂) * w.2 := by
        have h1 : (θ₂ / (c_in - θ₂)) * δ_t ≤ w.2 :=
          (mul_le_mul_of_nonneg_right hM_ge hδ_pos.le).trans ht1
        have h2 := mul_le_mul_of_nonneg_left h1 hdiff_pos.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hdiff_pos.ne'] at h2
      linarith
    have hch := C.chronoLt_of_mem_cone h0_mem hw_mem ht_pos hcone
    rwa [C.invCoord_zero] at hch
  have hcone_θ₁ : ∀ y ∈ U_cone, ∀ v : TangentSpace I y, IsFutureCausalVector τ y v →
      let u : F_prod := mfderiv I 𝓘(ℝ, F_prod) C.coord y v
      0 < u.2 ∧ ‖u.1‖ ≤ θ₁ * u.2 := fun y hy_cone v hv ↦ by
    have hv_w : IsFutureTimelikeVector τ_w y v := hdom y v hv
    obtain ⟨hut, hu_2⟩ := C.outer_cone y hy_cone.1.1 v hv_w.isFutureCausalVector
    let u : F_prod := mfderiv I 𝓘(ℝ, F_prod) C.coord y v
    change 0 < u.2 ∧ ‖u.1‖ ≤ θ₁ * u.2
    refine ⟨hut, ?_⟩
    have hy_src : y ∈ (extChartAt I z).source := C.dom_subset_source hy_cone.1.1
    have hy_base : y ∈ e.baseSet := by simpa [e] using hy_src
    have hu_symm : e.symm y (C.A.symm u) = v := by
      have hcd_sub : HasFDerivAt (fun x : E ↦ C.A (x - extChartAt I z z))
          C.A.toContinuousLinearMap (extChartAt I z y) :=
        C.A.toContinuousLinearMap.hasFDerivAt.comp (extChartAt I z y)
          ((hasFDerivAt_id (extChartAt I z y)).sub_const (extChartAt I z z))
      have hmfd_coord : HasMFDerivAt I 𝓘(ℝ, F_prod) C.coord y
          (C.A.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I z) y)) := by
        have heq_c : C.coord = fun x ↦ C.A (extChartAt I z x - extChartAt I z z) :=
          funext C.coord_eq
        rw [heq_c]
        exact (hasMFDerivAt_iff_hasFDerivAt.mpr hcd_sub).comp y
          (mdifferentiableAt_extChartAt (by simpa using hy_src)).hasMFDerivAt
      have hu_eq : u = C.A (mfderiv I 𝓘(ℝ, E) (extChartAt I z) y v) := by
        dsimp only [u]; rw [hmfd_coord.mfderiv]; rfl
      have hcancel : C.A.symm (C.A (mfderiv I 𝓘(ℝ, E) (extChartAt I z) y v)) =
          mfderiv I 𝓘(ℝ, E) (extChartAt I z) y v :=
        C.A.symm_apply_apply _
      rw [hu_eq, hcancel]
      have hw_eq : e.continuousLinearMapAt ℝ y v = mfderiv I 𝓘(ℝ, E) (extChartAt I z) y v :=
        DFunLike.congr_fun
          (TangentBundle.continuousLinearMapAt_trivializationAt (I := I)
            (by simpa using hy_src)) v
      rw [← hw_eq, ← Trivialization.symmL_apply (R := ℝ) e hy_base]
      exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base v
    have hQ_le_zero : Q_g y u u ≤ 0 := by
      rw [hQg_apply, g.inCoordinates_apply z hy_base, hu_symm]
      exact ((isFutureCausalVector_iff τ y v).mp hv).1
    have hnorm_u : ‖u‖ ≤ 2 * u.2 := by
      change max ‖u.1‖ ‖u.2‖ ≤ 2 * u.2
      rw [Real.norm_eq_abs, abs_of_pos hut]
      exact max_le hu_2.le (by linarith)
    have hdiff_le : |Q_g y u u - Q_g z u u| ≤ η_Q * (2 * u.2) ^ 2 := by
      have h1 : ‖(Q_g y - Q_g z) u u‖ ≤ ‖Q_g y - Q_g z‖ * ‖u‖ * ‖u‖ := by
        calc ‖(Q_g y - Q_g z) u u‖
            ≤ ‖(Q_g y - Q_g z) u‖ * ‖u‖ := ((Q_g y - Q_g z) u).le_opNorm u
          _ ≤ (‖Q_g y - Q_g z‖ * ‖u‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right ((Q_g y - Q_g z).le_opNorm u) (norm_nonneg u)
      have h2 : |Q_g y u u - Q_g z u u| = ‖(Q_g y - Q_g z) u u‖ := by
        rw [Real.norm_eq_abs]; rfl
      rw [h2]
      calc ‖(Q_g y - Q_g z) u u‖
          ≤ ‖Q_g y - Q_g z‖ * (‖u‖ * ‖u‖) := by linarith
        _ ≤ η_Q * ((2 * u.2) * (2 * u.2)) :=
            mul_le_mul hy_cone.2.le
              (mul_le_mul hnorm_u hnorm_u (norm_nonneg u) (by linarith))
              (mul_nonneg (norm_nonneg u) (norm_nonneg u)) hηQ_pos.le
        _ = η_Q * (2 * u.2) ^ 2 := by ring
    have hQz := hQg_z_ge u
    have hsq_le : ‖u.1‖ ^ 2 ≤ (θ₁ * u.2) ^ 2 := by
      have hθ₁_sq : θ₁ ^ 2 = 1 - κ / 2 := Real.sq_sqrt (by linarith)
      have hη_eq : 4 * η_Q = κ / 2 := by dsimp [η_Q]; ring
      have h1 : Q_g z u u ≤ 4 * η_Q * u.2 ^ 2 := by
        linarith [(abs_le.mp hdiff_le).1]
      calc ‖u.1‖ ^ 2
          ≤ (1 - κ) * u.2 ^ 2 + 4 * η_Q * u.2 ^ 2 := by linarith
        _ = (1 - κ / 2) * u.2 ^ 2 := by rw [hη_eq]; ring
        _ = (θ₁ * u.2) ^ 2 := by rw [mul_pow, hθ₁_sq]
    exact le_of_sq_le_sq hsq_le (mul_nonneg hθ₁_pos.le hut.le)
  have hφ_nonneg : ∀ y : X, 0 ≤ φ y := fun y ↦ by
    by_cases hy : y ∈ C.dom
    · simp only [φ, hy, ↓reduceIte]
      exact mul_nonneg (Real.smoothTransition.nonneg _) (modelConeGlue_nonneg n θ₂ δ_t _)
    · simp only [φ, hy, ↓reduceIte, le_rfl]
  have hφ_z_pos : 0 < φ z := by
    simp only [φ, C.mem_dom_self, ↓reduceIte, C.coord_self, h_E, cut_t]
    have hc1 : Real.smoothTransition ((M_sl + 1) - (0 : ℝ) / δ_t) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [zero_div]; linarith)
    rw [hc1, one_mul]
    exact (modelConeGlue_pos_iff (hθ₁_pos.trans hθ₁₂) (0, 0)).mpr
      ⟨by simp [hδ_pos], by
        simp only [norm_zero, zero_add]
        exact mul_pos (hθ₁_pos.trans hθ₁₂) hδ_pos⟩
  have hφ_deriv : ∀ y ∉ K_bad,
      (∀ v : TangentSpace I y, IsFutureCausalVector τ y v → 0 ≤ mvfderiv I φ y v) ∧
      (0 < φ y → ∀ v : TangentSpace I y, IsFutureCausalVector τ y v → 0 < mvfderiv I φ y v) :=
    fun y hy_nbad ↦ by
      by_cases hy_supp : y ∈ K_supp
      · have hy_cone : y ∈ U_cone := hK_supp_U hy_supp
        have hy_dom : y ∈ C.dom := hy_cone.1.1
        set w := C.coord y
        have hw_nbad : w ∉ K_bad_E := fun hmem ↦
          hy_nbad ⟨w, hmem, C.left_inv y hy_dom⟩
        have hev_φ : φ =ᶠ[𝓝 y] h_E ∘ C.coord :=
          eventuallyEq_of_mem (C.isOpen_dom.mem_nhds hy_dom) fun x hx ↦ by
            simp only [φ, hx, ↓reduceIte, Function.comp_apply]
        have hmd_coord : MDifferentiableAt I 𝓘(ℝ, F_prod) C.coord y :=
          (C.contMDiffOn_coord.contMDiffAt
            (C.isOpen_dom.mem_nhds hy_dom)).mdifferentiableAt (by simp)
        by_cases ht_lt : w.2 < M_sl * δ_t
        · have hev_cut : h_E =ᶠ[𝓝 w] modelConeGlue n θ₂ δ_t := by
            have hopen : IsOpen {z' : F_prod | z'.2 < M_sl * δ_t} :=
              isOpen_lt continuous_snd continuous_const
            refine eventuallyEq_of_mem (hopen.mem_nhds ht_lt) fun z' hz' ↦ ?_
            have hlt_z : z'.2 / δ_t < M_sl := (div_lt_iff₀ hδ_pos).mpr hz'
            have hc1 : cut_t z' = 1 :=
              Real.smoothTransition.one_of_one_le (by linarith)
            simp only [h_E, hc1, one_mul]
          have hmv_eq : ∀ v : TangentSpace I y,
              mvfderiv I φ y v =
                fderiv ℝ (modelConeGlue n θ₂ δ_t) w (mfderiv I 𝓘(ℝ, F_prod) C.coord y v) :=
            fun v ↦ by
              rw [hev_φ.mvfderiv_eq,
                mvfderiv_comp_apply y (hhE_cd.contMDiff.mdifferentiableAt (by simp)) hmd_coord v,
                hev_cut.mvfderiv_eq, TauCeti.mvfderiv_eq_fderiv_apply]
          refine ⟨fun v hv ↦ ?_, fun hpos v hv ↦ ?_⟩
          · rw [hmv_eq v]
            rcases (modelConeGlue_nonneg n θ₂ δ_t w).eq_or_lt with hq0 | hq_pos
            · have hfd0 :
                  fderiv ℝ (modelConeGlue n θ₂ δ_t) w (mfderiv I 𝓘(ℝ, F_prod) C.coord y v) = 0 :=
                fderiv_modelConeGlue_eq_zero_of_eq_zero n θ₂ δ_t hq0.symm _
              rw [hfd0]
            · obtain ⟨hut, hun⟩ := hcone_θ₁ y hy_cone v hv
              exact (fderiv_modelConeGlue_pos_of_pos hθ₁_pos hθ₁₂ hq_pos hut hun).le
          · rw [hmv_eq v]
            have hφ_eq : φ y = modelConeGlue n θ₂ δ_t w := by
              simp only [φ, hy_dom, ↓reduceIte]
              exact hev_cut.eq_of_nhds
            rw [hφ_eq] at hpos
            obtain ⟨hut, hun⟩ := hcone_θ₁ y hy_cone v hv
            exact fderiv_modelConeGlue_pos_of_pos hθ₁_pos hθ₁₂ hpos hut hun
        · have ht_ge : M_sl * δ_t ≤ w.2 := not_lt.mp ht_lt
          have hq0 : modelConeGlue n θ₂ δ_t w = 0 := by
            by_contra hne
            have hq_pos := lt_of_le_of_ne (modelConeGlue_nonneg n θ₂ δ_t w) (Ne.symm hne)
            obtain ⟨-, hwn⟩ := (modelConeGlue_pos_iff (hθ₁_pos.trans hθ₁₂) w).mp hq_pos
            by_cases ht_hi : w.2 ≤ (M_sl + 1) * δ_t
            · exact hw_nbad ⟨ht_ge, ht_hi, hwn.le⟩
            · obtain ⟨w', hw'_box, hw'_eq⟩ := hy_supp
              have hcw' : C.coord (C.invCoord w') = w' :=
                (C.right_inv w' (hbox_in_cyl4 hw'_box)).2
              have hw_eq : w = w' := by dsimp [w]; rw [← hw'_eq, hcw']
              exact ht_hi (hw_eq ▸ hw'_box.2.2)
          have hφ_zero : φ y = 0 := by
            simp only [φ, hy_dom, ↓reduceIte, h_E, w, hq0, mul_zero]
          have hfderiv_hE_zero : fderiv ℝ h_E w = 0 := by
            have hd1 := (hcut_cd.differentiable (by simp) w).hasFDerivAt
            have hd2 :=
              ((contDiff_modelConeGlue n θ₂ δ_t).differentiable (by simp) w).hasFDerivAt
            change fderiv ℝ (cut_t * modelConeGlue n θ₂ δ_t) w = 0
            rw [(hd1.mul hd2).fderiv]
            refine ContinuousLinearMap.ext fun u ↦ ?_
            simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, hq0, zero_mul]
            rw [fderiv_modelConeGlue_eq_zero_of_eq_zero n θ₂ δ_t hq0 u, mul_zero, add_zero]
          have hmv0 : ∀ v : TangentSpace I y, mvfderiv I φ y v = 0 := fun v ↦ by
            rw [hev_φ.mvfderiv_eq,
              mvfderiv_comp_apply y (hhE_cd.contMDiff.mdifferentiableAt (by simp)) hmd_coord v,
              TauCeti.mvfderiv_eq_fderiv_apply, hfderiv_hE_zero]
            rfl
          exact ⟨fun v _ ↦ by rw [hmv0 v], fun hpos ↦ (hpos.ne' hφ_zero).elim⟩
      · have hev0 : φ =ᶠ[𝓝 y] 0 :=
          eventuallyEq_of_mem (hK_supp_comp.isClosed.isOpen_compl.mem_nhds hy_supp)
            fun x hx ↦ hφ_out x hx
        have hmv0 : ∀ v : TangentSpace I y, mvfderiv I φ y v = 0 := fun v ↦ by
          rw [hev0.mvfderiv_eq, mvfderiv_zero, zero_apply]
        exact ⟨fun v _ ↦ by rw [hmv0 v], fun hpos ↦ (hpos.ne' (hφ_out y hy_supp)).elim⟩
  exact ⟨φ, K_supp, K_bad, hφ_sm, hK_supp_comp,
    fun y hy ↦ (hK_supp_U hy).1.2, hφ_out, hKbad_comp, hKbad_chrono, hφ_nonneg, hφ_z_pos,
    fun y hy ↦ (hφ_deriv y hy).1, fun y hy ↦ (hφ_deriv y hy).2⟩

end LocalHup

/-! ### 4. Non-Vacuity Witness on Minkowski Space -/

section Witness

/-- Non-vacuity witness: `2`-dimensional Minkowski space admits a compactly supported smooth local
causal hup function at the origin inside the unit open ball. -/
theorem causalBump_minkowski2_witness :
    ∃ (φ : ℝ × ℝ → ℝ) (K_supp K_bad : Set (ℝ × ℝ)),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ φ ∧
      IsCompact K_supp ∧ K_supp ⊆ Metric.ball (0, 0) 1 ∧ (∀ y ∉ K_supp, φ y = 0) ∧
      IsCompact K_bad ∧ 0 < φ (0, 0) ∧
      ∀ y ∉ K_bad, 0 < φ y →
        ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) y,
          IsFutureCausalVector minkowskiTimeOrientation2 y v →
            0 < mvfderiv 𝓘(ℝ, ℝ × ℝ) φ y v := by
  obtain ⟨φ, K_supp, K_bad, hφ_sm, hKs_c, hKs_U, hφ_out, hKb_c, -, -, hφ0, -, hφ_gt⟩ :=
    exists_local_future_hup widenedMetric_minkowski2_witness.1
      widenedMetric_minkowski2_witness.2
      (widenedMetric_quad_dom minkowskiMetric2 minkowskiTimeOrientation2
        (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_pos))
      (0, 0) isOpen_ball (Metric.mem_ball_self zero_lt_one)
  exact ⟨φ, K_supp, K_bad, hφ_sm, hKs_c, hKs_U, hφ_out, hKb_c, hφ0, hφ_gt⟩

end Witness

end Lorentzian

end
