module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.MongeAmpere.Basic
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Domain Geometry, Defining Function Barriers, and Global `C^{0,1}` Monge–Ampère Bounds

Under standard Lean axioms, geometric and barrier infrastructure on bounded uniformly convex `C³`
domains
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`):

* Ray-to-frontier lemma for bounded open convex domains.
* Classical-to-Aleksandrov Monge–Ampère measure bridge for `C²` convex functions.
* Quantitative defining-function bounds: quadratic separation on `closure Ω`, two-sided linear
  equivalence between `-ρ` and `infDist · (frontier Ω)`, and boundary cap diameter `O(√r)` and
  volume `O(r^{(n+1)/2})` bounds.
* Global lower barrier `w_low = φ_u + A ρ` via Monge–Ampère comparison yielding uniform `L∞`
  and gradient (`C^{0,1}`) bounds `|u| ≤ C₀`, `‖∇u‖ ≤ C₀` depending only on `Ω`, `Lam`, `Mφ`.

## Main declarations

* `TauCeti.PDE.frontier_nonempty_and_infDist_of_uniformlyConvex`
* `TauCeti.PDE.exists_ray_mem_frontier`
* `TauCeti.PDE.ln_maMeas_bds_of_det_bds`
* `TauCeti.PDE.exists_uniformlyConvex_domain_geometry`
* `TauCeti.PDE.mongeAmpere_global_c01_bounds`
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  dotProduct_mongeAmpereHessian_mulVec isUniformlyConvexDomainOfClass_def mongeAmpereDet
  mongeAmpereDet_apply mongeAmpereHessian mongeAmpereHessian_isSymm
  not_isUniformlyConvexDomainOfClass_univ)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

section Helpers

/-- Householder orthogonal reflection mapping a unit vector `u` to a unit vector `w`. -/
private lemma householder_map_unit {n : ℕ}
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), R u = w := by
  by_cases huw : u = w
  · exact ⟨LinearIsometryEquiv.refl ℝ _, huw⟩
  let a := u - w
  have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huw)
  let fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fn
      map_add' := fun x y ↦ by
        simp only [fn, inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [fn, RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]
        congr 2; ring }
  have hfx : ∀ x, f x = fn x := fun _ ↦ rfl
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    have hinner : ⟪a, fn x⟫_ℝ = -⟪a, x⟫_ℝ := by
      simp only [fn, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ha_ne]; ring
    rw [hfx, hfx]
    simp only [fn, hinner]
    rw [show 2 * -⟪a, x⟫_ℝ / ‖a‖ ^ 2 = -(2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) by ring,
      neg_smul, sub_neg_eq_add]
    exact sub_add_cancel x _
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖fn x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [fn]
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x a, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ha_ne]; ring
    rw [hfx]
    nlinarith [norm_nonneg (fn x), norm_nonneg x]
  refine ⟨LinearIsometryEquiv.mk
    { toLinearMap := f, invFun := f, left_inv := hinv, right_inv := hinv } hnorm, ?_⟩
  change fn u = w
  have hnum : 2 * ⟪a, u⟫_ℝ = ‖a‖ ^ 2 := by
    dsimp only [a]
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hu, hw, real_inner_comm w u]
    ring
  simp only [fn, hnum, div_self (pow_ne_zero 2 ha_ne), one_smul]
  dsimp only [a]; abel

/-- Directional derivative along a line `s ↦ x₀ + s • d` in terms of `∇ f`. -/
private lemma hasDerivAt_comp_line {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ d : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x₀ + t • d)) :
    HasDerivAt (fun s : ℝ ↦ f (x₀ + s • d)) ⟪∇ f (x₀ + t • d), d⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x₀
  have hcomp := hf.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  simpa [Function.comp_def] using hcomp

/-- Gradient regularity: if `f` is `C²` on an open set `W`, then `∇ f` is `C¹` on `W`. -/
private lemma contDiffOn_gradient_of_contDiffOn_two {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f W) :
    ContDiffOn ℝ 1 (∇ f) W := by
  have hfd := hf.fderiv_of_isOpen hW (m := 1) (by norm_num)
  have heq : ∇ f =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ f :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
    hfd

/-- Gradient of `f + c * g` at a point of differentiability. -/
private lemma gradient_add_const_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y + c * g y) x = ∇ f x + c • ∇ g x := by
  have hfd : fderiv ℝ (fun y ↦ f y + c * g y) x = fderiv ℝ f x + c • fderiv ℝ g x :=
    (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul c)).fderiv
  simp only [gradient, hfd, map_add, map_smul]

/-- Convexity extends from an open set `Ω` to `closure Ω` when `u` is continuous on `closure Ω`.
-/
private lemma convexOn_closure_of_continuousOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_c : ContinuousOn u (closure Ω)) :
    ConvexOn ℝ (closure Ω) u := by
  refine ⟨hu_conv.1.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨sx, hsx_mem, hsx_lim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨sy, hsy_mem, hsy_lim⟩ := mem_closure_iff_seq_limit.mp hy
  have hcomb_mem : ∀ k, a • sx k + b • sy k ∈ Ω := fun k ↦
    hu_conv.1 (hsx_mem k) (hsy_mem k) ha hb hab
  have hcomb_lim : Tendsto (fun k ↦ a • sx k + b • sy k) atTop (nhds (a • x + b • y)) :=
    (hsx_lim.const_smul a).add (hsy_lim.const_smul b)
  have hzu : Tendsto (fun k ↦ u (a • sx k + b • sy k)) atTop (nhds (u (a • x + b • y))) :=
    (hu_c.continuousWithinAt (hu_conv.1.closure hx hy ha hb hab)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcomb_lim
        (Eventually.of_forall fun k ↦ subset_closure (hcomb_mem k)))
  have hxu : Tendsto (fun k ↦ u (sx k)) atTop (nhds (u x)) :=
    (hu_c.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx_lim
        (Eventually.of_forall fun k ↦ subset_closure (hsx_mem k)))
  have hyu : Tendsto (fun k ↦ u (sy k)) atTop (nhds (u y)) :=
    (hu_c.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy_lim
        (Eventually.of_forall fun k ↦ subset_closure (hsy_mem k)))
  exact le_of_tendsto_of_tendsto hzu ((hxu.const_mul a).add (hyu.const_mul b))
    (Eventually.of_forall fun k ↦ hu_conv.2 (hsx_mem k) (hsy_mem k) ha hb hab)

/-- Nonemptiness of `frontier Ω` and positivity/diameter bounds on `infDist · (frontier Ω)`. -/
theorem frontier_nonempty_and_infDist_of_uniformlyConvex {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) :
    (frontier Ω).Nonempty ∧ (∀ x ∈ Ω, 0 < infDist x (frontier Ω)) ∧
      (∀ x ∈ Ω, infDist x (frontier Ω) ≤ diam Ω) := by
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hemp
    rcases hemp with h0 | huniv
    · exact hΩ.nonempty.ne_empty h0
    · rw [huniv] at hΩ; exact not_isUniformlyConvexDomainOfClass_univ k hΩ
  refine ⟨hfr_ne, fun x hx ↦ (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp
      fun hmem ↦ hmem.2 (hΩ.isOpen.interior_eq.symm ▸ hx), fun x hx ↦ ?_⟩
  obtain ⟨w, hw, hdw⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
  rw [hdw, ← diam_closure]
  exact dist_le_diam_of_mem hΩ.isBounded.closure (subset_closure hx) (frontier_subset_closure hw)

/-- From any point `x ∈ Ω` in a bounded open convex domain and any nonzero direction `v`, the
ray `t ↦ x + t • v` exits `Ω` at a unique time `t > 0` with `x + t • v ∈ frontier Ω`. -/
theorem exists_ray_mem_frontier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ frontier Ω ∧
      ∀ s ∈ Ico (0 : ℝ) t, x + s • v ∈ Ω := by
  set S : Set ℝ := {s : ℝ | 0 ≤ s ∧ x + s • v ∈ Ω}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hx⟩
  have hSbdd : BddAbove S := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall x
    refine ⟨max 0 (R / ‖v‖), fun s hs ↦ ?_⟩
    have hdist : ‖s • v‖ ≤ R := by
      have hm := hR hs.2
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hm
      exact hm
    rw [norm_smul, Real.norm_of_nonneg hs.1] at hdist
    exact ((le_div_iff₀ (norm_pos_iff.mpr hv)).mpr hdist).trans (le_max_right _ _)
  set t : ℝ := sSup S
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have ht_pos : 0 < t := by
    have hmem : ε / (2 * ‖v‖) ∈ S := by
      refine ⟨by positivity, hball ?_⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [show ε / (2 * ‖v‖) * ‖v‖ = ε / 2 by field_simp [hv_pos.ne']]
      linarith
    exact lt_of_lt_of_le (by positivity) (le_csSup hSbdd hmem)
  have hIco : ∀ s ∈ Ico (0 : ℝ) t, x + s • v ∈ Ω := by
    intro s hs
    obtain ⟨r, hrS, hsr⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hs.2
    have hr_pos : 0 < r := hs.1.trans_lt hsr
    have hlin : x + s • v = (1 - s / r) • x + (s / r) • (x + r • v) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ s hr_pos.ne', ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
    rw [hlin]
    exact hΩc hx hrS.2 (sub_nonneg.mpr ((div_le_one hr_pos).mpr hsr.le))
      (div_nonneg hs.1 hr_pos.le) (sub_add_cancel _ _)
  have hnot : x + t • v ∉ Ω := by
    intro hmem
    obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hΩ _ hmem
    have hgt : t + δ / (2 * ‖v‖) ∈ S := by
      refine ⟨by positivity, hδball ?_⟩
      rw [mem_ball, dist_eq_norm,
        show x + (t + δ / (2 * ‖v‖)) • v - (x + t • v) = (δ / (2 * ‖v‖)) • v by
          rw [add_smul]; abel,
        norm_smul, Real.norm_of_nonneg (by positivity)]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [show δ / (2 * ‖v‖) * ‖v‖ = δ / 2 by field_simp [hv_pos.ne']]
      linarith
    have hle := le_csSup hSbdd hgt
    have : 0 < δ / (2 * ‖v‖) := by positivity
    linarith
  have hcl : x + t • v ∈ closure Ω := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k : ℕ ↦ x + (t * (1 - (k + 2 : ℝ)⁻¹)) • v, fun k ↦ hIco _ ?_, ?_⟩
    · have hk2 : (2 : ℝ) ≤ (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv_pos : 0 < (k + 2 : ℝ)⁻¹ := inv_pos.mpr (by linarith)
      have hinv_le : (k + 2 : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk2
      exact ⟨mul_nonneg ht_pos.le (by linarith), by nlinarith⟩
    · have h1 : Tendsto (fun k : ℕ ↦ t * (1 - ((k : ℝ) + 2)⁻¹))
          atTop (nhds (t * (1 - 0))) := by
        refine (tendsto_const_nhds.sub ?_).const_mul t
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rw [sub_zero, mul_one] at h1
      exact tendsto_const_nhds.add (h1.smul_const v)
  refine ⟨t, ht_pos, ?_, hIco⟩
  rw [frontier, hΩ.interior_eq]
  exact ⟨hcl, hnot⟩

/-- Second-order Taylor lower bound along a segment for a `C²` function whose Hessian satisfies
`c * ‖v‖^2 ≤ ⟪fderiv ℝ (∇ ρ) z v, v⟫`. -/
private lemma second_order_lower_bound_on_segment {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    {c : ℝ} (hhess : ∀ z ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) z v, v⟫_ℝ)
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ x₀ x ⊆ W) :
    ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (c / 2) * ‖x - x₀‖ ^ 2 ≤ ρ x := by
  set d := x - x₀
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W := fun t ht ↦ hseg (by
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
    simp only [γ, d, smul_sub, sub_smul, one_smul]; abel)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦ by
    have h := ((hasDerivAt_id t).smul_const d).const_add x₀
    simpa [γ] using h
  have hgrad_cd : ContDiffOn ℝ 1 (∇ ρ) W := contDiffOn_gradient_of_contDiffOn_two hW hρ2
  set g : ℝ → ℝ := fun t ↦
    ρ (γ t) - (ρ x₀ + t * ⟪∇ ρ x₀, d⟫_ℝ + (c / 2) * t ^ 2 * ‖d‖ ^ 2)
  set g' : ℝ → ℝ := fun t ↦
    ⟪∇ ρ (γ t), d⟫_ℝ - ⟪∇ ρ x₀, d⟫_ℝ - c * t * ‖d‖ ^ 2
  have hg_has : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hdiff : DifferentiableAt ℝ ρ (γ t) :=
      (hρ2.contDiffAt (hW.mem_nhds (hγ_mem t ht))).differentiableAt two_ne_zero
    have h1 : HasDerivAt (fun s ↦ ρ (γ s)) ⟪∇ ρ (γ t), d⟫_ℝ t :=
      hasDerivAt_comp_line hdiff
    have h2 : HasDerivAt
        (fun s : ℝ ↦ ρ x₀ + s * ⟪∇ ρ x₀, d⟫_ℝ + (c / 2) * s ^ 2 * ‖d‖ ^ 2)
        (⟪∇ ρ x₀, d⟫_ℝ + c * t * ‖d‖ ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ ρ x₀ + s * ⟪∇ ρ x₀, d⟫_ℝ)
          ⟪∇ ρ x₀, d⟫_ℝ t := by
        simpa using ((hasDerivAt_id t).mul_const ⟪∇ ρ x₀, d⟫_ℝ).const_add (ρ x₀)
      have hb : HasDerivAt (fun s : ℝ ↦ (c / 2) * s ^ 2 * ‖d‖ ^ 2)
          (c * t * ‖d‖ ^ 2) t := by
        have hp := (((hasDerivAt_pow 2 t).const_mul (c / 2)).mul_const (‖d‖ ^ 2))
        convert hp using 1; ring
      exact ha.add hb
    convert h1.sub h2 using 1; simp only [g']; ring
  have hg'_has : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g' (⟪fderiv ℝ (∇ ρ) (γ t) d, d⟫_ℝ - c * ‖d‖ ^ 2) t := by
    intro t ht
    have hgrad_diff : DifferentiableAt ℝ (∇ ρ) (γ t) :=
      (hgrad_cd.contDiffAt (hW.mem_nhds (hγ_mem t ht))).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun s ↦ ∇ ρ (γ s)) (fderiv ℝ (∇ ρ) (γ t) d) t := by
      simpa [Function.comp_def] using hgrad_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h1 : HasDerivAt (fun s ↦ ⟪∇ ρ (γ s), d⟫_ℝ)
        ⟪fderiv ℝ (∇ ρ) (γ t) d, d⟫_ℝ t := by
      have hlin := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hcomp
      simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hlin
    have h2 : HasDerivAt (fun s : ℝ ↦ ⟪∇ ρ x₀, d⟫_ℝ + c * s * ‖d‖ ^ 2)
        (c * ‖d‖ ^ 2) t := by
      have h := (((hasDerivAt_id t).const_mul c).mul_const (‖d‖ ^ 2)).const_add
        ⟪∇ ρ x₀, d⟫_ℝ
      simpa using h
    have hsub : g' = fun s ↦
        ⟪∇ ρ (γ s), d⟫_ℝ - (⟪∇ ρ x₀, d⟫_ℝ + c * s * ‖d‖ ^ 2) := by
      ext s; simp only [g']; ring
    rw [hsub]
    exact h1.sub h2
  have hg'_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g' t := fun t ht ↦ by
    have hmono : MonotoneOn g' (Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s hs ↦ (hg'_has s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hg'_has s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hg'_has s (interior_subset hs)).deriv]
          linarith [hhess (γ s) (hγ_mem s (interior_subset hs)) d])
    have h0 : g' 0 = 0 := by simp [g', γ]
    rw [← h0]
    exact hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hg_has s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_has s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hg_has s (interior_subset hs)).deriv]
        exact hg'_nonneg s (interior_subset hs))
  have hle := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hγ1 : γ 1 = x := by simp [γ, d]
  have hγ0 : γ 0 = x₀ := by simp [γ]
  simp only [g, hγ1, hγ0, one_mul, one_pow, zero_mul, add_zero] at hle
  linarith

/-- Uniform `C^{1,1}`-style gradient and Hessian norm bounds for a `C²` function on a compact set
inside an open domain. -/
private lemma exists_grad_and_hess_bounds_on_compact {n : ℕ}
    {W K : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W) :
    ∃ (g_max C_ρ : ℝ), 0 < g_max ∧ 0 < C_ρ ∧
      (∀ x ∈ K, ‖∇ ρ x‖ ≤ g_max) ∧
      (∀ x ∈ K, ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ) := by
  have hgrad_cd : ContDiffOn ℝ 1 (∇ ρ) W := contDiffOn_gradient_of_contDiffOn_two hW hρ2
  have hgrad_cont : ContinuousOn (fun x ↦ ‖∇ ρ x‖) K :=
    (hgrad_cd.continuousOn.mono hKW).norm
  have hhess_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ (∇ ρ) x‖) K :=
    ((hgrad_cd.fderiv_of_isOpen hW (m := 0) (by norm_num)).continuousOn.mono hKW).norm
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hgrad_cont
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hhess_cont
  refine ⟨max 1 M₁, max 1 M₂, by positivity, by positivity, ?_, ?_⟩
  · intro x hx
    have h := hM₁ x hx; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_right _ _)
  · intro x hx
    have h := hM₂ x hx; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_right _ _)

/-- Volume of a slab `{x ∈ ℝⁿ | 0 ≤ ⟪ν, x - x₀⟫ < r ∧ ‖x - x₀‖ ≤ R}` is bounded by
`r * (2 R)^{n - 1}` for any unit vector `ν` (`n ≥ 1`). -/
private lemma volume_slab_le {n : ℕ} (hn : 0 < n)
    (x₀ ν : EuclideanSpace ℝ (Fin n)) (hν : ‖ν‖ = 1)
    {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    volume {x : EuclideanSpace ℝ (Fin n) |
        0 ≤ ⟪ν, x - x₀⟫_ℝ ∧ ⟪ν, x - x₀⟫_ℝ < r ∧ ‖x - x₀‖ ≤ R} ≤
      ENNReal.ofReal (r * (2 * R) ^ (n - 1)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have he₀ : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  obtain ⟨Q, hQ⟩ := householder_map_unit hν he₀
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | 0 ≤ ⟪ν, x - x₀⟫_ℝ ∧ ⟪ν, x - x₀⟫_ℝ < r ∧ ‖x - x₀‖ ≤ R}
  let box : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ if i = i₀ then Icc 0 r else Icc (-R) R
  have hsub : (fun x ↦ (Q (x - x₀)).ofLp) '' S ⊆ box := by
    rintro y ⟨x, hx, rfl⟩ i _
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true, mem_Icc]
      have hcoord : (Q (x - x₀)).ofLp i₀ = ⟪ν, x - x₀⟫_ℝ := by
        have h1 : ⟪EuclideanSpace.single i₀ (1 : ℝ), Q (x - x₀)⟫_ℝ =
            (Q (x - x₀)).ofLp i₀ := by
          simp [EuclideanSpace.inner_single_left]
        rw [← h1, ← hQ, Q.inner_map_map]
      rw [hcoord]
      exact ⟨hx.1, hx.2.1.le⟩
    · simp only [hi, ite_false, mem_Icc]
      have hnorm : |(Q (x - x₀)).ofLp i| ≤ ‖Q (x - x₀)‖ :=
        PiLp.norm_apply_le (Q (x - x₀)) i
      rw [Q.norm_map] at hnorm
      exact abs_le.mp (hnorm.trans hx.2.2)
  have hmp_trans : MeasurePreserving (fun x ↦ x - x₀) volume volume :=
    measurePreserving_sub_right volume x₀
  have hmp_Q : MeasurePreserving Q volume volume := Q.measurePreserving
  have hmp_ofLp : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  have hmp : MeasurePreserving (fun x ↦ (Q (x - x₀)).ofLp) volume volume :=
    (hmp_ofLp.comp hmp_Q).comp hmp_trans
  have hinj : Function.Injective (fun x ↦ (Q (x - x₀)).ofLp) := by
    intro a b hab
    have h1 : Q (a - x₀) = Q (b - x₀) := by ext i; exact congrFun hab i
    exact sub_left_inj.mp (Q.injective h1)
  have hvol_eq : volume S = volume ((fun x ↦ (Q (x - x₀)).ofLp) '' S) := by
    have hmeas : MeasurableEmbedding (fun x ↦ (Q (x - x₀)).ofLp) := by
      have h1 : MeasurableEmbedding (fun x ↦ x - x₀) :=
        (Homeomorph.subRight x₀).measurableEmbedding
      have h2 : MeasurableEmbedding Q := Q.toHomeomorph.measurableEmbedding
      have h3 : MeasurableEmbedding (@WithLp.ofLp 2 (Fin n → ℝ)) :=
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
      exact (h3.comp h2).comp h1
    rw [← hmp.measure_preimage_emb hmeas, preimage_image_eq _ hinj]
  rw [hvol_eq]
  refine (measure_mono hsub).trans ?_
  rw [volume_pi_pi]
  have hprod : ∏ i : Fin n, volume (if i = i₀ then Icc (0 : ℝ) r else Icc (-R) R) =
      ENNReal.ofReal r * (ENNReal.ofReal (2 * R)) ^ (n - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [ite_true, Real.volume_Icc, sub_zero]
    congr 1
    have hrem : ∀ i ∈ Finset.univ.erase i₀,
        volume (if i = i₀ then Icc (0 : ℝ) r else Icc (-R) R) = ENNReal.ofReal (2 * R) := by
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [hne, Real.volume_Icc, show R - -R = 2 * R by ring]
    rw [Finset.prod_congr rfl hrem, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  rw [hprod, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hr.le]

end Helpers

section ClassicalToAleksandrov

/-- Classical-to-Aleksandrov Monge–Ampère measure bridge: if `u ∈ C²(Ω)` is convex on an open
set `Ω` with `lam ≤ mongeAmpereDet u x ≤ Lam`, then the Aleksandrov Monge–Ampère measure of `u`
extended by `⊤` off `Ω` lies between `lam • volume.restrict Ω` and
`Lam • volume.restrict Ω`. -/
theorem ln_maMeas_bds_of_det_bds {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u)
    {lam Lam : ℝ} (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hdet : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) :
    (lam.toNNReal : ℝ≥0∞) • volume.restrict Ω ≤
        TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ∧
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
        (Lam.toNNReal : ℝ≥0∞) • volume.restrict Ω := by
  have hd : DifferentiableOn ℝ u Ω := hu_cd.differentiableOn two_ne_zero
  have hd₂ : DifferentiableOn ℝ (∇ u) Ω :=
    (contDiffOn_gradient_of_contDiffOn_two hΩ hu_cd).differentiableOn one_ne_zero
  rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ hu_conv hd hd₂]
  constructor
  · rw [← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal lam hlam, ← mongeAmpereDet_apply]
    exact ENNReal.ofReal_le_ofReal (hdet x hx).1
  · rw [← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal Lam hLam, ← mongeAmpereDet_apply]
    exact ENNReal.ofReal_le_ofReal (hdet x hx).2

end ClassicalToAleksandrov

section DomainGeometry

/-- Quantitative defining-function geometry on a bounded uniformly convex `C³` domain `Ω`:
quadratic boundary separation, two-sided linear equivalence between `-ρ` and
`infDist · (frontier Ω)`, and boundary cap diameter `O(√r)` and volume `O(r^{(n+1)/2})`. -/
theorem exists_uniformlyConvex_domain_geometry {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
      (c_ρ C_ρ g_min g_max c_d C_cap C_vol : ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 3 ρ W ∧
      0 < c_ρ ∧ 0 < C_ρ ∧ 0 < g_min ∧ g_min ≤ g_max ∧
      0 < c_d ∧ 0 < C_cap ∧ 0 < C_vol ∧
      (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
      (∀ x ∈ closure Ω, ρ x ≤ 0) ∧
      (∀ x ∈ frontier Ω,
        ρ x = 0 ∧ g_min ≤ ‖∇ ρ x‖ ∧ ‖∇ ρ x‖ ≤ g_max) ∧
      (∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ g_max ∧ ‖fderiv ℝ (∇ ρ) x‖ ≤ C_ρ) ∧
      (∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) ∧
      (∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω,
        ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (c_ρ / 2) * ‖x - x₀‖ ^ 2 ≤ ρ x) ∧
      (∀ x ∈ closure Ω,
        c_d * infDist x (frontier Ω) ≤ -ρ x ∧ -ρ x ≤ g_max * infDist x (frontier Ω)) ∧
      (∀ x₀ ∈ frontier Ω, ∀ r : ℝ, 0 < r →
        let ν := -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)
        let D := {x ∈ Ω | ⟪ν, x - x₀⟫_ℝ < r}
        (∀ x ∈ D, 0 ≤ ⟪ν, x - x₀⟫_ℝ ∧ ‖x - x₀‖ ≤ C_cap * Real.sqrt r) ∧
        volume D ≤ ENNReal.ofReal (C_vol * r ^ (((n : ℝ) + 1) / 2))) := by
  have hΩ_orig := hΩ
  rw [isUniformlyConvexDomainOfClass_def] at hΩ
  obtain ⟨hn, hΩo, hΩb, hΩne, hΩc, W, ρ, c_ρ,
    hWo, hclW, hρ2, hρ3, hc_ρ, hmem, hfr, hhess⟩ := hΩ
  obtain ⟨hfr_ne, -, hdiam_fr⟩ := frontier_nonempty_and_infDist_of_uniformlyConvex hΩ_orig
  obtain ⟨g_max, C_ρ, hg_max, hC_ρ, hgrad_le, hhess_le⟩ :=
    exists_grad_and_hess_bounds_on_compact hWo hΩb.isCompact_closure hclW hρ2
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hgrad_cont_fr : ContinuousOn (fun x ↦ ‖∇ ρ x‖) (frontier Ω) :=
    ((contDiffOn_gradient_of_contDiffOn_two hWo hρ2).continuousOn.mono
      (frontier_subset_closure.trans hclW)).norm
  obtain ⟨z_min, hz_min, hmin_le⟩ := hfr_comp.exists_isMinOn hfr_ne hgrad_cont_fr
  set g_min : ℝ := ‖∇ ρ z_min‖
  have hg_min_pos : 0 < g_min := norm_pos_iff.mpr (hfr z_min hz_min).2
  have hg_min_le : g_min ≤ g_max := hgrad_le z_min (frontier_subset_closure hz_min)
  have hρ_le0 : ∀ x ∈ closure Ω, ρ x ≤ 0 := fun x hx ↦ by
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hx
    have hcont : ContinuousAt ρ x := hρ2.continuousOn.continuousAt (hWo.mem_nhds (hclW hx))
    exact le_of_tendsto (hcont.tendsto.comp hseq_lim)
      (Eventually.of_forall fun k ↦ ((hmem _ (hclW (subset_closure (hseq_mem k)))).mp
        (hseq_mem k)).le)
  have hquad : ∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω,
      ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (c_ρ / 2) * ‖x - x₀‖ ^ 2 ≤ ρ x := by
    intro x₀ hx₀ x hx
    have hseg : segment ℝ x₀ x ⊆ W :=
      (hΩc.closure.segment_subset hx₀ hx).trans hclW
    exact second_order_lower_bound_on_segment hWo hρ2 hhess hseg
  obtain ⟨x_in, hx_in⟩ := hΩne
  have hm₀_pos : 0 < -ρ x_in := neg_pos.mpr ((hmem x_in (hclW (subset_closure hx_in))).mp hx_in)
  set D_Ω : ℝ := max 1 (diam Ω)
  have hD_Ω_pos : 0 < D_Ω := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set c_d : ℝ := -ρ x_in / D_Ω
  have hc_d_pos : 0 < c_d := div_pos hm₀_pos hD_Ω_pos
  have hρ_conv : ConvexOn ℝ (closure Ω) ρ := by
    refine ⟨hΩc.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z := a • x + b • y
    have hz : z ∈ closure Ω := hΩc.closure hx hy ha hb hab
    have h1 := hquad z hz x hx
    have h2 := hquad z hz y hy
    have hlin : a • (x - z) + b • (y - z) = 0 := by
      have hxz : x - z = b • (x - y) := by
        calc x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
          _ = b • (x - y) := by rw [add_smul, smul_sub]; abel
      have hyz : y - z = -(a • (x - y)) := by
        calc y - (a • x + b • y) = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
          _ = -(a • (x - y)) := by rw [add_smul, smul_sub]; abel
      rw [hxz, hyz, smul_neg, smul_smul, smul_smul, mul_comm a b, add_neg_cancel]
    have hinner0 : a * ⟪∇ ρ z, x - z⟫_ℝ + b * ⟪∇ ρ z, y - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin,
        inner_zero_right]
    have h1' : ρ z + ⟪∇ ρ z, x - z⟫_ℝ ≤ ρ x := by
      nlinarith [show 0 ≤ (c_ρ / 2) * ‖x - z‖ ^ 2 by positivity]
    have h2' : ρ z + ⟪∇ ρ z, y - z⟫_ℝ ≤ ρ y := by
      nlinarith [show 0 ≤ (c_ρ / 2) * ‖y - z‖ ^ 2 by positivity]
    have ha1 := mul_le_mul_of_nonneg_left h1' ha
    have hb2 := mul_le_mul_of_nonneg_left h2' hb
    have hsum_z : a * ρ z + b * ρ z = ρ z := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]
    linarith
  have hdist_bounds : ∀ x ∈ closure Ω,
      c_d * infDist x (frontier Ω) ≤ -ρ x ∧ -ρ x ≤ g_max * infDist x (frontier Ω) := by
    intro x hx
    constructor
    · by_cases hxΩ : x ∈ Ω
      · by_cases hxeq : x = x_in
        · subst hxeq
          have hle : infDist x (frontier Ω) ≤ D_Ω :=
            (hdiam_fr x hxΩ).trans (le_max_right _ _)
          have := mul_le_mul_of_nonneg_left hle hc_d_pos.le
          rwa [show c_d * D_Ω = -ρ x by simp only [c_d]; field_simp [hD_Ω_pos.ne']] at this
        · obtain ⟨t, ht_pos, hz_fr, -⟩ :=
            exists_ray_mem_frontier hΩo hΩb hΩc hxΩ (sub_ne_zero.mpr hxeq)
          set z := x + t • (x - x_in)
          have hzx : z - x = t • (x - x_in) := by simp [z]
          have hzxin : z - x_in = (1 + t) • (x - x_in) := by
            simp only [z, add_smul, one_smul]; abel
          have hx_comb : x = (1 / (1 + t)) • z + (t / (1 + t)) • x_in := by
            have h1t : (1 + t : ℝ) ≠ 0 := by positivity
            have : (1 + t) • x = z + t • x_in := by
              simp only [z, add_smul, one_smul, smul_sub]; abel
            calc x = (1 + t)⁻¹ • ((1 + t) • x) := by rw [inv_smul_smul₀ h1t]
              _ = (1 + t)⁻¹ • (z + t • x_in) := by rw [this]
              _ = (1 / (1 + t)) • z + (t / (1 + t)) • x_in := by
                  rw [smul_add, smul_smul, one_div, div_eq_inv_mul, mul_comm]
          have hconv_val := hρ_conv.2 (frontier_subset_closure hz_fr) (subset_closure hx_in)
            (by positivity : 0 ≤ 1 / (1 + t)) (by positivity : 0 ≤ t / (1 + t))
            (by field_simp [show (1 + t : ℝ) ≠ 0 by positivity])
          rw [← hx_comb, (hfr z hz_fr).1, smul_eq_mul, smul_eq_mul, mul_zero,
            zero_add] at hconv_val
          have hnorm_zx : ‖z - x‖ = t * ‖x - x_in‖ := by
            rw [hzx, norm_smul, Real.norm_of_nonneg ht_pos.le]
          have hnorm_zxin : ‖z - x_in‖ = (1 + t) * ‖x - x_in‖ := by
            rw [hzxin, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hnorm_le_D : ‖z - x_in‖ ≤ D_Ω := by
            rw [← dist_eq_norm]
            exact (dist_le_diam_of_mem hΩb.closure (frontier_subset_closure hz_fr)
              (subset_closure hx_in)).trans (by rw [diam_closure]; exact le_max_right _ _)
          have hinf_le : infDist x (frontier Ω) ≤ ‖z - x‖ := by
            rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem hz_fr
          have hratio : infDist x (frontier Ω) / D_Ω ≤ t / (1 + t) := by
            have hxx_pos : 0 < ‖x - x_in‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxeq)
            have hzxin_pos : 0 < ‖z - x_in‖ := by rw [hnorm_zxin]; positivity
            have h1 : t / (1 + t) = ‖z - x‖ / ‖z - x_in‖ := by
              rw [hnorm_zx, hnorm_zxin]; field_simp [hxx_pos.ne']
            rw [h1]
            exact (div_le_div_of_nonneg_right hinf_le hD_Ω_pos.le).trans
              (div_le_div_of_nonneg_left (norm_nonneg _) hzxin_pos hnorm_le_D)
          have hmul := mul_le_mul_of_nonneg_left hratio hm₀_pos.le
          have hmul_eq :
              -ρ x_in * (infDist x (frontier Ω) / D_Ω) = c_d * infDist x (frontier Ω) := by
            simp only [c_d]; ring
          linarith
      · have hx_fr : x ∈ frontier Ω := by rw [frontier, hΩo.interior_eq]; exact ⟨hx, hxΩ⟩
        rw [infDist_zero_of_mem hx_fr, (hfr x hx_fr).1]; simp
    · obtain ⟨z, hz_fr, hdz⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
      have hmvt : ‖ρ x - ρ z‖ ≤ g_max * ‖x - z‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := ρ)
          (f' := fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (∇ ρ y))
          (s := closure Ω) (C := g_max) ?_ ?_ hΩc.closure (frontier_subset_closure hz_fr) hx
        · intro y hy
          have hdiff : DifferentiableAt ℝ ρ y :=
            (hρ2.contDiffAt (hWo.mem_nhds (hclW hy))).differentiableAt two_ne_zero
          exact hdiff.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
        · intro y hy
          rw [LinearIsometryEquiv.norm_map]
          exact hgrad_le y hy
      rw [(hfr z hz_fr).1, sub_zero, Real.norm_eq_abs, abs_of_nonpos (hρ_le0 x hx),
        ← dist_eq_norm, ← hdz] at hmvt
      exact hmvt
  set C_cap : ℝ := Real.sqrt (2 * g_max / c_ρ)
  have hC_cap_pos : 0 < C_cap := Real.sqrt_pos.mpr (by positivity)
  set C_vol : ℝ := (2 * C_cap) ^ (n - 1)
  have hC_vol_pos : 0 < C_vol := by positivity
  refine ⟨W, ρ, c_ρ, C_ρ, g_min, g_max, c_d, C_cap, C_vol, hWo, hclW, hρ3,
    hc_ρ, hC_ρ, hg_min_pos, hg_min_le, hc_d_pos, hC_cap_pos, hC_vol_pos,
    hmem, hρ_le0,
    fun x hx ↦ ⟨(hfr x hx).1, hmin_le hx, hgrad_le x (frontier_subset_closure hx)⟩,
    fun x hx ↦ ⟨hgrad_le x hx, hhess_le x hx⟩, hhess, hquad, hdist_bounds, ?_⟩
  intro x₀ hx₀ r hr
  dsimp only
  set ν := -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)
  set D := {x ∈ Ω | ⟪ν, x - x₀⟫_ℝ < r}
  have hg₀_pos : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.mpr (hfr x₀ hx₀).2
  have hg₀_le : ‖∇ ρ x₀‖ ≤ g_max := hgrad_le x₀ (frontier_subset_closure hx₀)
  have hν_norm : ‖ν‖ = 1 := by
    simp [ν, norm_smul, inv_mul_cancel₀ hg₀_pos.ne']
  have hsep : ∀ x ∈ closure Ω,
      (c_ρ / (2 * g_max)) * ‖x - x₀‖ ^ 2 ≤ ⟪ν, x - x₀⟫_ℝ := fun x hx ↦ by
    have hq := hquad x₀ (frontier_subset_closure hx₀) x hx
    rw [(hfr x₀ hx₀).1, zero_add] at hq
    have hneg : (c_ρ / 2) * ‖x - x₀‖ ^ 2 ≤ ⟪-(∇ ρ x₀), x - x₀⟫_ℝ := by
      rw [inner_neg_left]; linarith [hρ_le0 x hx]
    have hν_eq : ⟪ν, x - x₀⟫_ℝ =
        ‖∇ ρ x₀‖⁻¹ * ⟪-(∇ ρ x₀), x - x₀⟫_ℝ := by
      simp only [ν, inner_neg_left, real_inner_smul_left]; ring
    rw [hν_eq]
    have h1 : g_max⁻¹ ≤ ‖∇ ρ x₀‖⁻¹ := (inv_le_inv₀ hg_max hg₀_pos).mpr hg₀_le
    calc (c_ρ / (2 * g_max)) * ‖x - x₀‖ ^ 2
        = g_max⁻¹ * ((c_ρ / 2) * ‖x - x₀‖ ^ 2) := by ring
      _ ≤ ‖∇ ρ x₀‖⁻¹ * ((c_ρ / 2) * ‖x - x₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ‖∇ ρ x₀‖⁻¹ * ⟪-(∇ ρ x₀), x - x₀⟫_ℝ :=
          mul_le_mul_of_nonneg_left hneg (inv_nonneg.mpr hg₀_pos.le)
  have hD_props : ∀ x ∈ D,
      0 ≤ ⟪ν, x - x₀⟫_ℝ ∧ ‖x - x₀‖ ≤ C_cap * Real.sqrt r := fun x hx ↦ by
    have hs := hsep x (subset_closure hx.1)
    have hnn : 0 ≤ ⟪ν, x - x₀⟫_ℝ := le_trans (by positivity) hs
    have hsq : ‖x - x₀‖ ^ 2 ≤ (2 * g_max / c_ρ) * r := by
      have hlt : (c_ρ / (2 * g_max)) * ‖x - x₀‖ ^ 2 ≤ r := hs.trans hx.2.le
      have hmul := mul_le_mul_of_nonneg_left hlt (show 0 ≤ 2 * g_max / c_ρ by positivity)
      rwa [show 2 * g_max / c_ρ * (c_ρ / (2 * g_max) * ‖x - x₀‖ ^ 2) = ‖x - x₀‖ ^ 2 by
        field_simp [hc_ρ.ne', hg_max.ne']] at hmul
    have hnorm : ‖x - x₀‖ ≤ C_cap * Real.sqrt r := by
      rw [← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_mul (by positivity : 0 ≤ 2 * g_max / c_ρ)]
      exact Real.sqrt_le_sqrt hsq
    exact ⟨hnn, hnorm⟩
  refine ⟨hD_props, ?_⟩
  have hD_sub : D ⊆ {x | 0 ≤ ⟪ν, x - x₀⟫_ℝ ∧ ⟪ν, x - x₀⟫_ℝ < r ∧
      ‖x - x₀‖ ≤ C_cap * Real.sqrt r} :=
    fun x hx ↦ ⟨(hD_props x hx).1, hx.2, (hD_props x hx).2⟩
  refine (measure_mono hD_sub).trans ?_
  refine (volume_slab_le hn x₀ ν hν_norm hr (by positivity)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hrpow : r * (2 * (C_cap * Real.sqrt r)) ^ (n - 1) =
      C_vol * r ^ (((n : ℝ) + 1) / 2) := by
    have hsqrt_pow : (Real.sqrt r) ^ (n - 1) = r ^ (((n - 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      congr 1; ring
    rw [show 2 * (C_cap * Real.sqrt r) = (2 * C_cap) * Real.sqrt r by ring,
      mul_pow, hsqrt_pow]
    calc r * ((2 * C_cap) ^ (n - 1) * r ^ (((n - 1 : ℕ) : ℝ) / 2))
        = C_vol * (r ^ (1 : ℝ) * r ^ (((n - 1 : ℕ) : ℝ) / 2)) := by
            rw [Real.rpow_one]; simp only [C_vol]; ring
      _ = C_vol * r ^ (1 + ((n - 1 : ℕ) : ℝ) / 2) := by rw [← Real.rpow_add hr]
      _ = C_vol * r ^ (((n : ℝ) + 1) / 2) := by
            congr 2; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [hrpow]

end DomainGeometry

section GlobalC01Bounds

/-- Symmetry and determinant lower bound for a `C²` function with
`μ ‖v‖^2 ≤ ⟪fderiv ℝ (∇ w) x v, v⟫`. -/
private lemma mongeAmpereDet_ge_pow_of_hess_lower {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw2 : ContDiffOn ℝ 2 w W)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hhess : ∀ x ∈ W, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W) :
    μ ^ n ≤ mongeAmpereDet w x := by
  have hcd : ContDiffAt ℝ 2 w x := hw2.contDiffAt (hW.mem_nhds hx)
  have hsym : (mongeAmpereHessian w x).IsSymm := mongeAmpereHessian_isSymm hcd
  have hA_herm : (μ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_one]
  have hA_psd : (μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA_herm, fun v ↦ ?_⟩
    simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hμ (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
  have hdiff_psd :
      (mongeAmpereHessian w x - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH_herm : (mongeAmpereHessian w x).IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsym.eq
    refine ⟨hH_herm.sub hA_herm, fun v ↦ ?_⟩
    set e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hdot : dotProduct v ((mongeAmpereHessian w x).mulVec v) =
        ⟪fderiv ℝ (∇ w) x e, e⟫_ℝ := by
      rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
      exact dotProduct_mongeAmpereHessian_mulVec w x e e
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot]
    have hnorm : dotProduct v v = ‖e‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, e, sq]
    rw [hnorm]
    linarith [hhess x hx e]
  have hdet := hA_psd.det_le_det_add hdiff_psd
  rw [add_sub_cancel, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    det_mongeAmpereHessian w x] at hdet
  exact hdet

/-- **Global `C^{0,1}` (`L∞` and gradient) bounds for Monge–Ampère solutions** with `C²`
boundary datum on a bounded uniformly convex `C³` domain `Ω`. -/
theorem mongeAmpere_global_c01_bounds {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {Lam Mφ : ℝ} (hLam : 0 < Lam) (hMφ : 0 ≤ Mφ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {u φ_u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ_u (closure Ω) → ContDiffOn ℝ 3 φ_u Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ) →
        Set.EqOn u φ_u (frontier Ω) →
        (∀ x ∈ closure Ω, |u x| ≤ C₀) ∧ (∀ x ∈ Ω, ‖∇ u x‖ ≤ C₀) := by
  obtain ⟨W, ρ, c_ρ, C_ρ, g_min, g_max, c_d, C_cap, C_vol, hWo, hclW, hρ3,
    hc_ρ, -, -, -, -, -, -, hmem, hρ_le0, hfr, hgrad_le, hhess, -, -, -⟩ :=
    exists_uniformlyConvex_domain_geometry hΩ
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  set μ : ℝ := Lam ^ (n : ℝ)⁻¹ + 1
  have hμ_pos : 0 < μ := by positivity
  set A : ℝ := (Mφ + μ) / c_ρ
  have hA_pos : 0 < A := by positivity
  have hρ_bdd : ∃ R_ρ : ℝ, 0 ≤ R_ρ ∧ ∀ x ∈ closure Ω, |ρ x| ≤ R_ρ := by
    obtain ⟨R, hR⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      ((hρ2.continuousOn.mono hclW).abs)
    refine ⟨max 0 R, le_max_left _ _, fun x hx ↦ ?_⟩
    have h := hR x hx
    rw [Real.norm_of_nonneg (abs_nonneg _)] at h
    exact h.trans (le_max_right _ _)
  obtain ⟨R_ρ, hR_ρ, hρ_abs⟩ := hρ_bdd
  set C₀ : ℝ := max (Mφ + A * R_ρ + 1) (Mφ + A * g_max + 1)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun {u φ_u} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  have hφ2_on : ContDiffOn ℝ 2 φ_u Ω := hφ_cd.of_le (by norm_num)
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ_u x + A * ρ x
  have hw_c : ContinuousOn w (closure Ω) := hφ_c.add ((hρ2.continuousOn.mono hclW).const_mul A)
  have hw_cd : ContDiffOn ℝ 2 w Ω :=
    hφ2_on.add (contDiffOn_const.mul (hρ2.mono (subset_closure.trans hclW)))
  have hw_fr : ∀ z ∈ frontier Ω, w z = u z := fun z hz ↦ by
    simp only [w, (hfr z hz).1, mul_zero, add_zero, hbdry hz]
  have hφ_hess_bd : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      |⟪fderiv ℝ (∇ φ_u) x v, v⟫_ℝ| ≤ Mφ * ‖v‖ ^ 2 := fun x hx v ↦ by
    have h2eq : fderiv ℝ (fderiv ℝ φ_u) x v v = iteratedFDeriv ℝ 2 φ_u x ![v, v] := by
      simp [iteratedFDeriv_two_apply]
    rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left, h2eq]
    calc |iteratedFDeriv ℝ 2 φ_u x ![v, v]|
        = ‖iteratedFDeriv ℝ 2 φ_u x ![v, v]‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ 2 φ_u x‖ * ∏ i : Fin 2, ‖(![v, v] : Fin 2 → _) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 φ_u x‖ * ‖v‖ ^ 2 := by
          simp [Fin.prod_univ_two, sq]
      _ ≤ Mφ * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hφ_b 2 (by norm_num) x hx) (sq_nonneg _)
  have hgrad_φ_cd : ContDiffOn ℝ 1 (∇ φ_u) Ω :=
    contDiffOn_gradient_of_contDiffOn_two hΩ.isOpen hφ2_on
  have hgrad_ρ_cd : ContDiffOn ℝ 1 (∇ ρ) W := contDiffOn_gradient_of_contDiffOn_two hWo hρ2
  have hw_hess : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ w) x v, v⟫_ℝ := fun x hx v ↦ by
    have hgrad_add : ∇ w =ᶠ[𝓝 x] fun y ↦ ∇ φ_u y + A • ∇ ρ y := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      have h1 : DifferentiableAt ℝ φ_u y :=
        (hφ2_on.contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt two_ne_zero
      have h2 : DifferentiableAt ℝ ρ y :=
        (hρ2.contDiffAt (hWo.mem_nhds (hclW (subset_closure hy)))).differentiableAt two_ne_zero
      exact gradient_add_const_mul h1 h2
    have hdiff_gφ : DifferentiableAt ℝ (∇ φ_u) x :=
      (hgrad_φ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    have hdiff_gρ : DifferentiableAt ℝ (∇ ρ) x :=
      (hgrad_ρ_cd.contDiffAt
        (hWo.mem_nhds (hclW (subset_closure hx)))).differentiableAt one_ne_zero
    have hfd_w : fderiv ℝ (∇ w) x = fderiv ℝ (∇ φ_u) x + A • fderiv ℝ (∇ ρ) x := by
      rw [hgrad_add.fderiv_eq]
      exact (hdiff_gφ.hasFDerivAt.add (hdiff_gρ.hasFDerivAt.const_smul A)).fderiv
    rw [hfd_w]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      inner_add_left, real_inner_smul_left]
    have h1 := (abs_le.mp (hφ_hess_bd x hx v)).1
    have h2 := mul_le_mul_of_nonneg_left (hhess x (hclW (subset_closure hx)) v) hA_pos.le
    have hAc : A * c_ρ = Mφ + μ := div_mul_cancel₀ _ hc_ρ.ne'
    nlinarith
  have hw_conv : ConvexOn ℝ Ω w := by
    refine ⟨hΩ.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z := a • x + b • y
    have hz : z ∈ Ω := hΩ.convex hx hy ha hb hab
    have h1 := second_order_lower_bound_on_segment hΩ.isOpen hw_cd hw_hess
      (hΩ.convex.segment_subset hz hx)
    have h2 := second_order_lower_bound_on_segment hΩ.isOpen hw_cd hw_hess
      (hΩ.convex.segment_subset hz hy)
    have hlin : a • (x - z) + b • (y - z) = 0 := by
      have hxz : x - z = b • (x - y) := by
        calc x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
          _ = b • (x - y) := by rw [add_smul, smul_sub]; abel
      have hyz : y - z = -(a • (x - y)) := by
        calc y - (a • x + b • y) = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
          _ = -(a • (x - y)) := by rw [add_smul, smul_sub]; abel
      rw [hxz, hyz, smul_neg, smul_smul, smul_smul, mul_comm a b, add_neg_cancel]
    have hinner0 : a * ⟪∇ w z, x - z⟫_ℝ + b * ⟪∇ w z, y - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin,
        inner_zero_right]
    have h1' : w z + ⟪∇ w z, x - z⟫_ℝ ≤ w x := by
      nlinarith [show 0 ≤ (μ / 2) * ‖x - z‖ ^ 2 by positivity]
    have h2' : w z + ⟪∇ w z, y - z⟫_ℝ ≤ w y := by
      nlinarith [show 0 ≤ (μ / 2) * ‖y - z‖ ^ 2 by positivity]
    have ha1 := mul_le_mul_of_nonneg_left h1' ha
    have hb2 := mul_le_mul_of_nonneg_left h2' hb
    have hsum_z : a * w z + b * w z = w z := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]
    linarith
  have hw_det : ∀ x ∈ Ω, Lam ≤ mongeAmpereDet w x := fun x hx ↦ by
    have hpow := mongeAmpereDet_ge_pow_of_hess_lower hΩ.isOpen hw_cd hμ_pos.le hw_hess hx
    have hLam_le : Lam ≤ μ ^ n := by
      have h1 : Lam ^ (n : ℝ)⁻¹ ≤ μ := by linarith
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hLam.le _) h1 n
      rwa [Real.rpow_inv_natCast_pow hLam.le hΩ.dim_pos.ne'] at h2
    exact hLam_le.trans hpow
  -- Monge–Ampère comparison: `w ≤ u` on `Ω` (and hence on `closure Ω`).
  have hw_le_u : ∀ x ∈ Ω, w x ≤ u x := fun x hx ↦ by
    classical
    have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hΩ.dim_pos)
    have hu_hd : DifferentiableOn ℝ u Ω := hu_cd.differentiableOn two_ne_zero
    have hu_hd2 : DifferentiableOn ℝ (∇ u) Ω :=
      (contDiffOn_gradient_of_contDiffOn_two hΩ.isOpen hu_cd).differentiableOn one_ne_zero
    have hw_hd : DifferentiableOn ℝ w Ω := hw_cd.differentiableOn two_ne_zero
    have hw_hd2 : DifferentiableOn ℝ (∇ w) Ω :=
      (contDiffOn_gradient_of_contDiffOn_two hΩ.isOpen hw_cd).differentiableOn one_ne_zero
    have hMA :
        TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) ≤
        TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (w y : EReal) else ⊤) := by
      rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ.isOpen hu_conv hu_hd hu_hd2,
        TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ.isOpen hw_conv hw_hd hw_hd2]
      refine withDensity_mono ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
      rw [← mongeAmpereDet_apply u y, ← mongeAmpereDet_apply w y]
      exact ENNReal.ofReal_le_ofReal ((hdet y hy).trans (hw_det y hy))
    exact TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier volume hΩ.isOpen hΩ.isBounded
      hu_conv hw_conv hu_c hw_c hMA (fun z hz ↦ (hw_fr z hz).le) hx
  have hφ_abs_cl : ∀ x ∈ closure Ω, |φ_u x| ≤ Mφ := fun x hx ↦ by
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hx
    have hlim : Tendsto (fun k ↦ |φ_u (seq k)|) atTop (nhds |φ_u x|) :=
      ((hφ_c.continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Eventually.of_forall fun k ↦ subset_closure (hseq_mem k)))).abs
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have h0 := hφ_b 0 (by norm_num) (seq k) (hseq_mem k)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  have hu_le_Mφ : ∀ x ∈ closure Ω, u x ≤ Mφ := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hΩ.dim_pos⟩ 1
      have he₀_ne : e₀ ≠ 0 := by
        intro h; have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hΩ.dim_pos⟩) h
        simp [e₀] at this
      obtain ⟨t₁, ht₁, hz₁, -⟩ :=
        exists_ray_mem_frontier hΩ.isOpen hΩ.isBounded hΩ.convex hxΩ he₀_ne
      obtain ⟨t₂, ht₂, hz₂, -⟩ :=
        exists_ray_mem_frontier hΩ.isOpen hΩ.isBounded hΩ.convex hxΩ (neg_ne_zero.mpr he₀_ne)
      set z₁ := x + t₁ • e₀
      set z₂ := x + t₂ • (-e₀)
      set a₁ : ℝ := t₂ / (t₁ + t₂)
      set a₂ : ℝ := t₁ / (t₁ + t₂)
      have h12 : t₁ + t₂ ≠ 0 := by positivity
      have ha_sum : a₁ + a₂ = 1 := by
        simp only [a₁, a₂]; rw [← add_div, add_comm t₂ t₁, div_self h12]
      have hx_comb : x = a₁ • z₁ + a₂ • z₂ := by
        have hcancel : (a₁ * t₁) • e₀ + -((a₂ * t₂) • e₀) = 0 := by
          rw [show a₁ * t₁ = a₂ * t₂ by simp only [a₁, a₂]; ring, add_neg_cancel]
        calc x = (a₁ + a₂) • x := by rw [ha_sum, one_smul]
          _ = a₁ • x + a₂ • x + 0 := by rw [add_smul, add_zero]
          _ = a₁ • x + a₂ • x + ((a₁ * t₁) • e₀ + -((a₂ * t₂) • e₀)) := by
              rw [hcancel]
          _ = a₁ • (x + t₁ • e₀) + a₂ • (x + t₂ • (-e₀)) := by
              rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg]; abel
      have hu_conv_cl : ConvexOn ℝ (closure Ω) u := convexOn_closure_of_continuousOn hu_conv hu_c
      have hcv := hu_conv_cl.2 (frontier_subset_closure hz₁) (frontier_subset_closure hz₂)
        (by positivity : 0 ≤ a₁) (by positivity : 0 ≤ a₂) ha_sum
      rw [← hx_comb, smul_eq_mul, smul_eq_mul] at hcv
      have hu1 : u z₁ ≤ Mφ := by
        rw [hbdry hz₁]
        exact (le_abs_self _).trans (hφ_abs_cl z₁ (frontier_subset_closure hz₁))
      have hu2 : u z₂ ≤ Mφ := by
        rw [hbdry hz₂]
        exact (le_abs_self _).trans (hφ_abs_cl z₂ (frontier_subset_closure hz₂))
      have h1 : a₁ * u z₁ ≤ a₁ * Mφ := mul_le_mul_of_nonneg_left hu1 (by positivity)
      have h2 : a₂ * u z₂ ≤ a₂ * Mφ := mul_le_mul_of_nonneg_left hu2 (by positivity)
      have hsum : a₁ * Mφ + a₂ * Mφ = Mφ := by rw [← add_mul, ha_sum, one_mul]
      linarith
    · have hx_fr : x ∈ frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx, hxΩ⟩
      rw [hbdry hx_fr]; exact (le_abs_self _).trans (hφ_abs_cl x hx)
  have hw_le_u_cl : ∀ x ∈ closure Ω, w x ≤ u x := fun x hx ↦ by
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hx
    have hlim_w : Tendsto (fun k ↦ w (seq k)) atTop (nhds (w x)) :=
      (hw_c.continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Eventually.of_forall fun k ↦ subset_closure (hseq_mem k)))
    have hlim_u : Tendsto (fun k ↦ u (seq k)) atTop (nhds (u x)) :=
      (hu_c.continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Eventually.of_forall fun k ↦ subset_closure (hseq_mem k)))
    exact le_of_tendsto_of_tendsto hlim_w hlim_u
      (Eventually.of_forall fun k ↦ hw_le_u (seq k) (hseq_mem k))
  have hgrad_w_le : ∀ x ∈ Ω, ‖∇ w x‖ ≤ Mφ + A * g_max := fun x hx ↦ by
    have h1 : DifferentiableAt ℝ φ_u x :=
      (hφ2_on.contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt two_ne_zero
    have h2 : DifferentiableAt ℝ ρ x :=
      (hρ2.contDiffAt (hWo.mem_nhds (hclW (subset_closure hx)))).differentiableAt two_ne_zero
    have hge : ∇ w x = ∇ φ_u x + A • ∇ ρ x := gradient_add_const_mul h1 h2
    rw [hge]
    have hφ_g : ‖∇ φ_u x‖ ≤ Mφ := by
      have h0 := hφ_b 1 (by norm_num) x hx
      rw [norm_iteratedFDeriv_one] at h0
      have heq : ‖∇ φ_u x‖ = ‖fderiv ℝ φ_u x‖ := by
        change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (fderiv ℝ φ_u x)‖ = _
        exact LinearIsometryEquiv.norm_map _ _
      rwa [heq]
    calc ‖∇ φ_u x + A • ∇ ρ x‖
        ≤ ‖∇ φ_u x‖ + ‖A • ∇ ρ x‖ := norm_add_le _ _
      _ = ‖∇ φ_u x‖ + A * ‖∇ ρ x‖ := by rw [norm_smul, Real.norm_of_nonneg hA_pos.le]
      _ ≤ Mφ + A * g_max :=
          add_le_add hφ_g (mul_le_mul_of_nonneg_left (hgrad_le x (subset_closure hx)).1 hA_pos.le)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hlo : -(Mφ + A * R_ρ) ≤ u x := by
      have h1 := hw_le_u_cl x hx
      have h2 := (abs_le.mp (hφ_abs_cl x hx)).1
      have h3 := (abs_le.mp (hρ_abs x hx)).1
      nlinarith
    have hhi : u x ≤ Mφ := hu_le_Mφ x hx
    have hC₁ : Mφ + A * R_ρ ≤ C₀ := by
      linarith [le_max_left (Mφ + A * R_ρ + 1) (Mφ + A * g_max + 1)]
    exact abs_le.mpr ⟨by linarith, by linarith [mul_nonneg hA_pos.le hR_ρ]⟩
  · by_cases hg0 : ∇ u x = 0
    · rw [hg0, norm_zero]; exact hC₀_pos.le
    · set v := ‖∇ u x‖⁻¹ • ∇ u x
      have hv_ne : v ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hg0)) hg0
      have hv_norm : ‖v‖ = 1 := by
        simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
      obtain ⟨t, ht_pos, hz_fr, hIco⟩ :=
        exists_ray_mem_frontier hΩ.isOpen hΩ.isBounded hΩ.convex hx hv_ne
      set z := x + t • v
      have hsubgrad : t * ⟪∇ u x, v⟫_ℝ ≤ u z - u x := by
        have hdiff_u : DifferentiableAt ℝ u x :=
          (hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt two_ne_zero
        have hpos : ∀ s ∈ Ioo (0 : ℝ) t,
            t * ⟪∇ u x, v⟫_ℝ ≤ (t / s) * (u (x + s • v) - u x) := by
          intro s hs
          have hcv : ∀ r ∈ Ioo (0 : ℝ) s,
              (u (x + r • v) - u x) / r ≤ (u (x + s • v) - u x) / s := by
            intro r hr
            have hcomb : x + r • v = (1 - r / s) • x + (r / s) • (x + s • v) := by
              symm
              calc (1 - r / s) • x + (r / s) • (x + s • v)
                  = (1 - r / s + r / s) • x + ((r / s) * s) • v := by
                      rw [smul_add, smul_smul, ← add_assoc, ← add_smul]
                _ = x + r • v := by
                      rw [sub_add_cancel, one_smul, div_mul_cancel₀ r hs.1.ne']
            have hle := hu_conv.2 hx (hIco s ⟨hs.1.le, hs.2⟩)
              (sub_nonneg.mpr ((div_le_one hs.1).mpr hr.2.le)) (div_nonneg hr.1.le hs.1.le)
              (sub_add_cancel _ _)
            rw [← hcomb, smul_eq_mul, smul_eq_mul] at hle
            have hsub : u (x + r • v) - u x ≤ (r / s) * (u (x + s • v) - u x) := by linarith
            rw [div_le_iff₀ hr.1]
            linarith [show (u (x + s • v) - u x) / s * r =
              (r / s) * (u (x + s • v) - u x) by ring]
          have hderiv : HasDerivAt (fun r : ℝ ↦ u (x + r • v)) ⟪∇ u x, v⟫_ℝ 0 := by
            have h := hasDerivAt_comp_line (f := u) (x₀ := x) (d := v) (t := 0)
              (by simpa using hdiff_u)
            simpa using h
          have hlim : Tendsto (fun r : ℝ ↦ (u (x + r • v) - u x) / r) (𝓝[>] 0)
              (nhds ⟪∇ u x, v⟫_ℝ) := by
            have hd := hderiv.tendsto_slope_zero_right
            simpa [slope_def_field, div_eq_inv_mul] using hd
          have hslope_le : ⟪∇ u x, v⟫_ℝ ≤ (u (x + s • v) - u x) / s := by
            refine le_of_tendsto hlim ?_
            filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr
            exact hcv r hr
          have hmul := mul_le_mul_of_nonneg_left hslope_le ht_pos.le
          rwa [show t * ((u (x + s • v) - u x) / s) = (t / s) * (u (x + s • v) - u x) by ring]
            at hmul
        have hlim_z : Tendsto (fun s : ℝ ↦ (t / s) * (u (x + s • v) - u x)) (𝓝[<] t)
            (nhds (u z - u x)) := by
          have h1 : Tendsto (fun s : ℝ ↦ t / s) (𝓝[<] t) (nhds 1) := by
            have hdiv : Tendsto (fun s : ℝ ↦ t / s) (𝓝 t) (nhds (t / t)) :=
              tendsto_const_nhds.div tendsto_id ht_pos.ne'
            rw [div_self ht_pos.ne'] at hdiv
            exact hdiv.mono_left nhdsWithin_le_nhds
          have h2 : Tendsto (fun s : ℝ ↦ u (x + s • v) - u x) (𝓝[<] t)
              (nhds (u z - u x)) := by
            have hmap : Tendsto (fun s : ℝ ↦ x + s • v) (𝓝[<] t) (𝓝[closure Ω] z) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
              · exact (tendsto_const_nhds.add (tendsto_id.smul_const v)).mono_left
                  nhdsWithin_le_nhds
              · filter_upwards [Ioo_mem_nhdsLT ht_pos] with s hs
                exact subset_closure (hIco s ⟨hs.1.le, hs.2⟩)
            exact ((hu_c.continuousWithinAt (frontier_subset_closure hz_fr)).tendsto.comp
              hmap).sub tendsto_const_nhds
          simpa using h1.mul h2
        refine ge_of_tendsto hlim_z ?_
        filter_upwards [Ioo_mem_nhdsLT ht_pos] with s hs
        exact hpos s hs
      have hw_diff : w z - w x ≤ (Mφ + A * g_max) * t := by
        have hcont_seg : ContinuousOn (fun s : ℝ ↦ w (x + s • v)) (Icc 0 t) := by
          refine hw_c.comp (by fun_prop) fun s hs ↦ ?_
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · exact frontier_subset_closure hz_fr
          · exact subset_closure (hIco s ⟨hs.1, hlt⟩)
        have hderiv_seg : ∀ s ∈ Ioo (0 : ℝ) t,
            HasDerivAt (fun r : ℝ ↦ w (x + r • v)) ⟪∇ w (x + s • v), v⟫_ℝ s := by
          intro s hs
          exact hasDerivAt_comp_line
            ((hw_cd.contDiffAt (hΩ.isOpen.mem_nhds (hIco s ⟨hs.1.le, hs.2⟩))).differentiableAt
              two_ne_zero)
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ w (x + s • v))
          (fun s ↦ ⟪∇ w (x + s • v), v⟫_ℝ) ht_pos hcont_seg hderiv_seg
        have hweq : w z - w x = ⟪∇ w (x + ξ • v), v⟫_ℝ * t := by
          have hwx : w (x + (0 : ℝ) • v) = w x := by simp
          rw [← hwx, show w z - w (x + (0 : ℝ) • v) =
            ((w (x + t • v) - w (x + (0 : ℝ) • v)) / (t - 0)) * t by
              simp only [z, sub_zero, div_mul_cancel₀ _ ht_pos.ne'], ← hslope]
        rw [hweq]
        have hcs : ⟪∇ w (x + ξ • v), v⟫_ℝ ≤ Mφ + A * g_max := by
          calc ⟪∇ w (x + ξ • v), v⟫_ℝ
              ≤ |⟪∇ w (x + ξ • v), v⟫_ℝ| := le_abs_self _
            _ ≤ ‖∇ w (x + ξ • v)‖ * ‖v‖ := abs_real_inner_le_norm _ _
            _ = ‖∇ w (x + ξ • v)‖ := by rw [hv_norm, mul_one]
            _ ≤ Mφ + A * g_max := hgrad_w_le _ (hIco ξ ⟨hξ.1.le, hξ.2⟩)
        exact mul_le_mul_of_nonneg_right hcs ht_pos.le
      have hinner_v : ⟪∇ u x, v⟫_ℝ = ‖∇ u x‖ := by
        simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hg0]
      have hbound : t * ‖∇ u x‖ ≤ (Mφ + A * g_max) * t := by
        rw [← hinner_v]
        linarith [hsubgrad, hw_le_u x hx, hw_fr z hz_fr, hw_diff]
      have hnorm_le : ‖∇ u x‖ ≤ Mφ + A * g_max := by nlinarith
      exact hnorm_le.trans (by linarith [le_max_right (Mφ + A * R_ρ + 1) (Mφ + A * g_max + 1)])

end GlobalC01Bounds

end TauCeti.PDE
