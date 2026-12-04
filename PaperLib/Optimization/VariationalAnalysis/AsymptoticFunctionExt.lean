module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Asymptotic Functions, Coercivity, and Variational Existence

Extended-real asymptotic (horizon) functions on real topological and normed vector spaces,
calculus rules for positive rescaling, sums, continuous linear compositions, bounded-set
indicators, and shifted quadratic norms, finite-dimensional sublevel boundedness and Weierstrass
minimizer attainment (including constrained residual and Tikhonov-regularized variational
problems), convex epigraph recession monotonicity, uniqueness-based triviality of the asymptotic
kernel intersection, and concrete norm and truncated-norm sharpness witnesses. All results are
proved unconditionally under standard Lean axioms.

## Main declarations

- `VariationalAnalysis.asymptoticFun`, `VariationalAnalysis.asymptoticFun_def`: asymptotic
  (horizon) function `J_∞(w) = liminf_{(t, u) → (∞, w)} t⁻¹ J(t • u)`.
- `VariationalAnalysis.asymptoticFun_mono`, `VariationalAnalysis.asymptoticFun_nonneg`,
  `VariationalAnalysis.asymptoticFun_zero`, `VariationalAnalysis.asymptoticFun_smul_of_pos`,
  `VariationalAnalysis.asymptoticFun_smul_fun_of_pos`,
  `VariationalAnalysis.le_asymptoticFun_of_tendsto`,
  `VariationalAnalysis.le_asymptoticFun_of_tendsto_norm`,
  `VariationalAnalysis.asymptoticFun_add_le`, `VariationalAnalysis.asymptoticFun_comp_le`:
  monotonicity, nonnegativity, zero-direction value, positive homogeneity, sequential lower
  bounds, superadditivity, and continuous linear pullback inequality.
- `VariationalAnalysis.asymptoticFun_erealIndicator_of_isBounded`,
  `VariationalAnalysis.asymptoticFun_erealIndicator_singleton_zero`,
  `VariationalAnalysis.asymptoticFun_half_norm_sub_sq`: exact evaluations on bounded-set
  extended-real indicators and shifted squared-norm functionals.
- `VariationalAnalysis.isBounded_sublevel_of_asymptoticFun_pos`,
  `VariationalAnalysis.isBounded_sublevel_of_ker_asymptoticFun_eq_zero`,
  `VariationalAnalysis.exists_isMin_of_lsc_of_asymptoticFun_pos`,
  `VariationalAnalysis.exists_isMin_of_lsc_of_ker_asymptoticFun_eq_zero`,
  `VariationalAnalysis.exists_constrained_minimizer_of_ker_inter`,
  `VariationalAnalysis.exists_tikhonov_minimizer_of_ker_inter`: finite-dimensional sublevel
  boundedness and compact nonempty attainment of global, discrepancy-constrained, and
  Tikhonov-regularized minimizers.
- `VariationalAnalysis.apply_add_smul_le_of_asymptoticFun_eq_zero`,
  `VariationalAnalysis.ker_asymptoticFun_inter_ker_eq_zero_of_unique_min`: convex epigraph
  recession descent along zero-asymptotic rays and uniqueness-implies-kernel-triviality.
- `VariationalAnalysis.asymptoticFun_norm`,
  `VariationalAnalysis.ker_asymptoticFun_norm_eq_zero_iff`,
  `VariationalAnalysis.asymptoticFun_min_abs_one`,
  `VariationalAnalysis.sublevel_min_abs_one_eq_univ`,
  `VariationalAnalysis.not_isBounded_sublevel_min_abs_one`,
  `VariationalAnalysis.asymptoticFun_inv_one_add_abs`,
  `VariationalAnalysis.not_nonempty_isMin_inv_one_add_abs`: norm witness and non-coercive
  sharpness witnesses on `ℝ`.

Cited
(following A. Auslender and M. Teboulle, *Asymptotic Cones and Functions in Optimization and
Variational Inequalities*, Springer, 2003, Chapters 2–3, and R. T. Rockafellar and R. J.-B.
Wets, *Variational Analysis*, Springer, 1998, Chapter 3):
- `\label{sec:asymptotic_function}`: chapter overview of asymptotic functions and coercivity.
- `\label{def:asymptotic_function}`: `VariationalAnalysis.asymptoticFun`,
  `VariationalAnalysis.asymptoticFun_def`.
- `\label{prop:asymptotic_function_calculus}`: `VariationalAnalysis.asymptoticFun_mono`,
  `VariationalAnalysis.asymptoticFun_nonneg`, `VariationalAnalysis.le_asymptoticFun_of_tendsto`,
  `VariationalAnalysis.le_asymptoticFun_of_tendsto_norm`,
  `VariationalAnalysis.asymptoticFun_zero`, `VariationalAnalysis.asymptoticFun_smul_of_pos`,
  `VariationalAnalysis.asymptoticFun_smul_fun_of_pos`,
  `VariationalAnalysis.asymptoticFun_add_le`, `VariationalAnalysis.asymptoticFun_comp_le`.
- `\label{prop:asymptotic_indicator_quadratic}`:
  `VariationalAnalysis.asymptoticFun_erealIndicator_of_isBounded`,
  `VariationalAnalysis.asymptoticFun_erealIndicator_singleton_zero`,
  `VariationalAnalysis.asymptoticFun_half_norm_sub_sq`.
- `\label{thm:asymptotic_coercivity_weierstrass}`:
  `VariationalAnalysis.isBounded_sublevel_of_ker_asymptoticFun_eq_zero`,
  `VariationalAnalysis.exists_isMin_of_lsc_of_ker_asymptoticFun_eq_zero`.
- `\label{cor:asymptotic_constrained_tikhonov}`:
  `VariationalAnalysis.exists_constrained_minimizer_of_ker_inter`,
  `VariationalAnalysis.exists_tikhonov_minimizer_of_ker_inter`.
- `\label{thm:asymptotic_convex_recession_uniqueness}`:
  `VariationalAnalysis.apply_add_smul_le_of_asymptoticFun_eq_zero`,
  `VariationalAnalysis.ker_asymptoticFun_inter_ker_eq_zero_of_unique_min`.
- `\label{prop:asymptotic_function_witnesses}`: `VariationalAnalysis.asymptoticFun_norm`,
  `VariationalAnalysis.ker_asymptoticFun_norm_eq_zero_iff`,
  `VariationalAnalysis.asymptoticFun_min_abs_one`,
  `VariationalAnalysis.sublevel_min_abs_one_eq_univ`,
  `VariationalAnalysis.not_isBounded_sublevel_min_abs_one`,
  `VariationalAnalysis.asymptoticFun_inv_one_add_abs`,
  `VariationalAnalysis.not_nonempty_isMin_inv_one_add_abs`.
-/

public section

open Filter Set Topology

namespace VariationalAnalysis

/-! ### Private Extended-Real & Topological Helpers -/

private lemma liminf_comp_tendsto_le {α β : Type*} {l₁ : Filter α} {l₂ : Filter β} {φ : α → β}
    (hφ : Tendsto φ l₁ l₂) (g : β → EReal) :
    Filter.liminf g l₂ ≤ Filter.liminf (fun x ↦ g (φ x)) l₁ := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun b hb ↦ (hb.comap φ).filter_mono (tendsto_iff_comap.mp hφ)

private lemma ereal_coe_mul_left_comm_of_pos {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) (z : EReal) :
    (r : EReal) * ((μ : EReal) * z) = (μ : EReal) * ((r : EReal) * z) := by
  induction z with
  | bot => rw [EReal.coe_mul_bot_of_pos hμ, EReal.coe_mul_bot_of_pos hr,
      EReal.coe_mul_bot_of_pos hμ]
  | coe s => rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
      mul_left_comm]
  | top => rw [EReal.coe_mul_top_of_pos hμ, EReal.coe_mul_top_of_pos hr,
      EReal.coe_mul_top_of_pos hμ]

private lemma ereal_coe_mul_add_of_pos_of_nonneg {r : ℝ} (hr : 0 < r) {a b : EReal}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (r : EReal) * (a + b) = (r : EReal) * a + (r : EReal) * b := by
  induction a with
  | bot => exact absurd ha (not_le_of_gt EReal.bot_lt_zero)
  | coe x =>
    induction b with
    | bot => exact absurd hb (not_le_of_gt EReal.bot_lt_zero)
    | coe y => rw [← EReal.coe_add, ← EReal.coe_mul, mul_add, EReal.coe_add,
        EReal.coe_mul, EReal.coe_mul]
    | top => rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hr, ← EReal.coe_mul,
        EReal.coe_add_top]
  | top =>
    have hb_bot : b ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hb
    have hrb_bot : (r : EReal) * b ≠ ⊥ :=
      ne_bot_of_le_ne_bot EReal.zero_ne_bot (mul_nonneg (EReal.coe_nonneg.mpr hr.le) hb)
    rw [EReal.top_add_of_ne_bot hb_bot, EReal.coe_mul_top_of_pos hr,
      EReal.top_add_of_ne_bot hrb_bot]

private lemma ereal_add_eq_zero_iff_of_nonneg {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha0, hb0⟩ ↦ by simp [ha0, hb0]⟩
  have ha0 : a ≤ 0 := (add_zero a).symm.trans_le ((add_le_add_right hb a).trans_eq h)
  have hb0 : b ≤ 0 := (zero_add b).symm.trans_le ((add_le_add_left ha b).trans_eq h)
  exact ⟨le_antisymm ha0 ha, le_antisymm hb0 hb⟩

private lemma ereal_coe_mul_eq_zero_iff_of_pos {μ : ℝ} (hμ : 0 < μ) {a : EReal} :
    (μ : EReal) * a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ by simp [ha]⟩
  induction a with
  | bot => rw [EReal.coe_mul_bot_of_pos hμ] at h; exact absurd h EReal.bot_ne_zero
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_eq_zero] at h
    exact EReal.coe_eq_zero.mpr ((mul_eq_zero.mp h).resolve_left hμ.ne')
  | top => rw [EReal.coe_mul_top_of_pos hμ] at h; exact absurd h EReal.top_ne_zero

private lemma lsc_add_of_ne_bot {X : Type*} [TopologicalSpace X] {f g : X → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) :=
  hf.add' hg fun x ↦ EReal.continuousAt_add (.inr (hgb x)) (.inl (hfb x))

private lemma lsc_const_mul_of_pos {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) {μ : ℝ} (hμ : 0 < μ) :
    LowerSemicontinuous (fun x ↦ (μ : EReal) * f x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  induction y with
  | bot =>
    have hpre : (fun x ↦ (μ : EReal) * f x) ⁻¹' Iic ⊥ = f ⁻¹' Iic ⊥ := by
      ext x; simp only [mem_preimage, mem_Iic, le_bot_iff]
      induction f x with
      | bot => simp [EReal.coe_mul_bot_of_pos hμ]
      | coe r => rw [← EReal.coe_mul]; exact ⟨fun h ↦ absurd h (EReal.coe_ne_bot _),
          fun h ↦ absurd h (EReal.coe_ne_bot _)⟩
      | top => simp [EReal.coe_mul_top_of_pos hμ]
    rw [hpre]; exact hf.isClosed_preimage ⊥
  | coe r =>
    have hpre : (fun x ↦ (μ : EReal) * f x) ⁻¹' Iic (r : EReal) =
        f ⁻¹' Iic ((r / μ : ℝ) : EReal) := by
      ext x; simp only [mem_preimage, mem_Iic]
      induction f x with
      | bot => simp [EReal.coe_mul_bot_of_pos hμ]
      | coe s => rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
          mul_comm, le_div_iff₀ hμ]
      | top => simp [EReal.coe_mul_top_of_pos hμ]
    rw [hpre]; exact hf.isClosed_preimage _
  | top =>
    have hpre : (fun x ↦ (μ : EReal) * f x) ⁻¹' Iic ⊤ = univ := by ext x; simp
    rw [hpre]; exact isClosed_univ

private lemma lowerSemicontinuous_erealIndicator {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsClosed C) : LowerSemicontinuous (Optimization.erealIndicator C) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · have hpre : Optimization.erealIndicator C ⁻¹' Iic ⊤ = univ := by ext x; simp
    rw [hpre]; exact isClosed_univ
  · by_cases hy0 : (0 : EReal) ≤ y
    · have hpre : Optimization.erealIndicator C ⁻¹' Iic y = C := by
        ext x; by_cases hx : x ∈ C <;> simp [hx, hy0, hy_top.lt_top.not_ge]
      rw [hpre]; exact hC
    · have hpre : Optimization.erealIndicator C ⁻¹' Iic y = ∅ := by
        ext x; by_cases hx : x ∈ C <;> simp [hx, hy0, hy_top]
      rw [hpre]; exact isClosed_empty

private lemma erealIndicator_nonneg {X : Type*} (C : Set X) (x : X) :
    0 ≤ Optimization.erealIndicator C x := by
  by_cases hx : x ∈ C <;> simp [hx]

private lemma le_coe_of_lsc_tendsto {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hlsc : LowerSemicontinuous f) {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x))
    {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) (hle : ∀ n, f (u n) ≤ (a n : EReal)) :
    f x ≤ (L : EReal) := by
  by_contra! hgt
  obtain ⟨r, hLr, hrf⟩ : ∃ r : ℝ, L < r ∧ (r : EReal) < f x := by
    induction hfx : f x with
    | bot => rw [hfx] at hgt; exact absurd hgt not_lt_bot
    | top => exact ⟨L + 1, lt_add_one L, EReal.coe_lt_top _⟩
    | coe s => rw [hfx, EReal.coe_lt_coe_iff] at hgt
               exact ⟨(L + s) / 2, by linarith, by rw [EReal.coe_lt_coe_iff]; linarith⟩
  obtain ⟨n, hn₁, hn₂⟩ :=
    ((hu.eventually (hlsc x r hrf)).and ((tendsto_order.mp ha).2 r hLr)).exists
  exact not_le_of_gt hn₁ ((hle n).trans (EReal.coe_le_coe_iff.mpr hn₂.le))

private lemma tendsto_nat_add_one_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private lemma tendsto_inv_nat_add_one_zero :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  tendsto_inv_atTop_zero.comp tendsto_nat_add_one_atTop

/-! ### 1. Asymptotic (Horizon) Function & Calculus -/

section AsymptoticCalculus

/-- Asymptotic (horizon) function of an extended-real functional `J : E → EReal` at direction
`w : E`, defined as `liminf_{(t, u) → (∞, w)} t⁻¹ * J (t • u)`. -/
noncomputable def asymptoticFun {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    (J : E → EReal) (w : E) : EReal :=
  Filter.liminf (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * J (p.1 • p.2)) (Filter.atTop ×ˢ 𝓝 w)

/-- Definitional characterization of `VariationalAnalysis.asymptoticFun`. -/
theorem asymptoticFun_def {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    (J : E → EReal) (w : E) :
    asymptoticFun J w =
      Filter.liminf (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * J (p.1 • p.2))
        (Filter.atTop ×ˢ 𝓝 w) := by rfl

/-- Pointwise order monotonicity of `VariationalAnalysis.asymptoticFun`. -/
theorem asymptoticFun_mono {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    {J₁ J₂ : E → EReal} (h : ∀ x, J₁ x ≤ J₂ x) (w : E) :
    asymptoticFun J₁ w ≤ asymptoticFun J₂ w := by
  rw [asymptoticFun_def, asymptoticFun_def]; refine Filter.liminf_le_liminf ?_
  filter_upwards [(Filter.eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 w)] with p hp
  exact mul_le_mul_of_nonneg_left (h (p.1 • p.2)) (EReal.coe_nonneg.mpr (inv_nonneg.mpr hp.le))

/-- Nonnegativity of `VariationalAnalysis.asymptoticFun` for nonnegative functionals. -/
theorem asymptoticFun_nonneg {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    {J : E → EReal} (hJ : ∀ x, 0 ≤ J x) (w : E) :
    0 ≤ asymptoticFun J w := by
  rw [asymptoticFun_def]; refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [(Filter.eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 w)] with p hp
  exact mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr hp.le)) (hJ (p.1 • p.2))

/-- Sequential lower bound for `VariationalAnalysis.asymptoticFun` along any sequence `(t_k, u_k)`
with `t_k → ∞` and `u_k → w`. -/
theorem le_asymptoticFun_of_tendsto {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    {J : E → EReal} {w : E} {t : ℕ → ℝ} {u : ℕ → E}
    (ht : Tendsto t atTop atTop) (hu : Tendsto u atTop (𝓝 w)) :
    asymptoticFun J w ≤
      Filter.liminf (fun k ↦ (((t k)⁻¹ : ℝ) : EReal) * J (t k • u k)) atTop := by
  rw [asymptoticFun_def]; exact liminf_comp_tendsto_le (ht.prodMk hu) _

/-- Sequential lower bound for `VariationalAnalysis.asymptoticFun` along an unbounded sequence
`x_k` with `‖x_k‖ → ∞` and normalized directions `‖x_k‖⁻¹ • x_k → w`. -/
theorem le_asymptoticFun_of_tendsto_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → EReal} {w : E} {x : ℕ → E}
    (hnorm : Tendsto (fun k ↦ ‖x k‖) atTop atTop)
    (hdir : Tendsto (fun k ↦ ‖x k‖⁻¹ • x k) atTop (𝓝 w)) :
    asymptoticFun J w ≤
      Filter.liminf (fun k ↦ ((‖x k‖⁻¹ : ℝ) : EReal) * J (x k)) atTop := by
  refine (le_asymptoticFun_of_tendsto hnorm hdir).trans_eq (Filter.liminf_congr ?_)
  filter_upwards [hnorm.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with k hk
  rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]

/-- At the zero direction, the asymptotic function of a proper nonnegative functional vanishes. -/
theorem asymptoticFun_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → EReal} (hJ : ∀ x, 0 ≤ J x) (hdom : ∃ x₀, J x₀ ≠ ⊤) :
    asymptoticFun J 0 = 0 := by
  refine le_antisymm ?_ (asymptoticFun_nonneg hJ 0)
  obtain ⟨x₀, hx₀_top⟩ := hdom
  have hx₀_bot : J x₀ ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hJ x₀)
  set r : ℝ := (J x₀).toReal
  have hr : J x₀ = (r : EReal) := (EReal.coe_toReal hx₀_top hx₀_bot).symm
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let u : ℕ → E := fun k ↦ (t k)⁻¹ • x₀
  have hu : Tendsto u atTop (𝓝 (0 : E)) := by
    simpa [u] using tendsto_inv_nat_add_one_zero.smul_const x₀
  refine (le_asymptoticFun_of_tendsto tendsto_nat_add_one_atTop hu).trans ?_
  have heq : (fun k : ℕ ↦ (((t k)⁻¹ : ℝ) : EReal) * J (t k • u k)) =
      fun k : ℕ ↦ (((t k)⁻¹ * r : ℝ) : EReal) := by
    ext k; have htk : (t k) ≠ 0 := by dsimp [t]; positivity
    rw [smul_smul, mul_inv_cancel₀ htk, one_smul, hr, ← EReal.coe_mul]
  rw [heq]
  have hlim : Tendsto (fun k : ℕ ↦ (((t k)⁻¹ * r : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
    rw [← EReal.coe_zero, EReal.tendsto_coe]
    simpa using tendsto_inv_nat_add_one_zero.mul_const r
  exact hlim.liminf_eq.le

private lemma asymptoticFun_smul_le_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → EReal) (w : E) {c : ℝ} (hc : 0 < c) :
    asymptoticFun J (c • w) ≤ (c : EReal) * asymptoticFun J w := by
  rw [asymptoticFun_def, asymptoticFun_def]
  have hφ : Tendsto (fun p : ℝ × E ↦ (c⁻¹ * p.1, c • p.2))
      (Filter.atTop ×ˢ 𝓝 w) (Filter.atTop ×ˢ 𝓝 (c • w)) :=
    ((Tendsto.const_mul_atTop (inv_pos.mpr hc) tendsto_id).comp tendsto_fst).prodMk
      (((continuous_const_smul c).tendsto w).comp tendsto_snd)
  refine (liminf_comp_tendsto_le hφ _).trans ?_
  have heq : (fun p : ℝ × E ↦ (((c⁻¹ * p.1)⁻¹ : ℝ) : EReal) * J ((c⁻¹ * p.1) • (c • p.2))) =
      fun p : ℝ × E ↦ (c : EReal) * (((p.1⁻¹ : ℝ) : EReal) * J (p.1 • p.2)) := by
    ext p
    have h1 : (c⁻¹ * p.1)⁻¹ = c * p.1⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
    have h2 : (c⁻¹ * p.1) • (c • p.2) = p.1 • p.2 := by
      rw [smul_smul, mul_comm c⁻¹ p.1, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
    rw [h1, h2, EReal.coe_mul, mul_assoc]
  rw [heq, EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le)
    (EReal.coe_ne_top c)]

/-- Positive homogeneity of `VariationalAnalysis.asymptoticFun` in the direction argument. -/
theorem asymptoticFun_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → EReal) (w : E) {c : ℝ} (hc : 0 < c) :
    asymptoticFun J (c • w) = (c : EReal) * asymptoticFun J w := by
  refine le_antisymm (asymptoticFun_smul_le_of_pos J w hc) ?_
  have hinv := asymptoticFun_smul_le_of_pos J (c • w) (inv_pos.mpr hc)
  rw [inv_smul_smul₀ hc.ne'] at hinv
  calc (c : EReal) * asymptoticFun J w
      ≤ (c : EReal) * (((c⁻¹ : ℝ) : EReal) * asymptoticFun J (c • w)) :=
        mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hc.le)
    _ = asymptoticFun J (c • w) := by
        induction asymptoticFun J (c • w) with
        | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hc), EReal.coe_mul_bot_of_pos hc]
        | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne',
            one_mul]
        | top => rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hc), EReal.coe_mul_top_of_pos hc]

/-- Positive scalar scaling of a functional commutes with `VariationalAnalysis.asymptoticFun`. -/
theorem asymptoticFun_smul_fun_of_pos {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    (J : E → EReal) (w : E) {μ : ℝ} (hμ : 0 < μ) :
    asymptoticFun (fun x ↦ (μ : EReal) * J x) w = (μ : EReal) * asymptoticFun J w := by
  rw [asymptoticFun_def, asymptoticFun_def]
  have hcongr : (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * ((μ : EReal) * J (p.1 • p.2))) =ᶠ[
      Filter.atTop ×ˢ 𝓝 w]
      fun p : ℝ × E ↦ (μ : EReal) * (((p.1⁻¹ : ℝ) : EReal) * J (p.1 • p.2)) := by
    filter_upwards [(Filter.eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 w)] with p hp
    exact ereal_coe_mul_left_comm_of_pos (inv_pos.mpr hp) hμ (J (p.1 • p.2))
  rw [Filter.liminf_congr hcongr,
    EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hμ.le) (EReal.coe_ne_top μ)]

/-- Superadditivity of `VariationalAnalysis.asymptoticFun` for nonnegative extended-real
functionals. -/
theorem asymptoticFun_add_le {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    {J g : E → EReal} (hJ : ∀ x, 0 ≤ J x) (hg : ∀ x, 0 ≤ g x) (w : E) :
    asymptoticFun J w + asymptoticFun g w ≤ asymptoticFun (J + g) w := by
  rw [asymptoticFun_def, asymptoticFun_def, asymptoticFun_def]
  refine EReal.le_liminf_add.trans_eq (Filter.liminf_congr ?_)
  filter_upwards [(Filter.eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 w)] with p hp
  exact (ereal_coe_mul_add_of_pos_of_nonneg (inv_pos.mpr hp) (hJ (p.1 • p.2))
    (hg (p.1 • p.2))).symm

/-- Continuous linear composition lower bound for `VariationalAnalysis.asymptoticFun`. -/
theorem asymptoticFun_comp_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : F → EReal) (Φ : E →L[ℝ] F) (w : E) :
    asymptoticFun g (Φ w) ≤ asymptoticFun (fun x ↦ g (Φ x)) w := by
  rw [asymptoticFun_def, asymptoticFun_def]
  have hφ : Tendsto (fun p : ℝ × E ↦ (p.1, Φ p.2))
      (Filter.atTop ×ˢ 𝓝 w) (Filter.atTop ×ˢ 𝓝 (Φ w)) :=
    tendsto_fst.prodMk ((Φ.continuous.tendsto w).comp tendsto_snd)
  refine (liminf_comp_tendsto_le hφ _).trans_eq ?_
  congr 1; ext p; rw [Φ.map_smul]

/-- The asymptotic function of the extended-real indicator of any nonempty bounded set `B` is the
extended-real indicator of `{0}`. -/
theorem asymptoticFun_erealIndicator_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : Set E} (hB : Bornology.IsBounded B) (hne : B.Nonempty) (w : E) :
    asymptoticFun (Optimization.erealIndicator B) w =
      Optimization.erealIndicator ({0} : Set E) w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [Optimization.erealIndicator_of_mem (mem_singleton 0)]
    obtain ⟨x₀, hx₀⟩ := hne
    exact asymptoticFun_zero (erealIndicator_nonneg B)
      ⟨x₀, by simp [Optimization.erealIndicator_of_mem hx₀]⟩
  · rw [Optimization.erealIndicator_of_notMem (mem_singleton_iff.not.mpr hw), asymptoticFun_def]
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
    set R' : ℝ := max R 0 + 1
    have hR'_pos : 0 < R' := by positivity
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hev : (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) *
        Optimization.erealIndicator B (p.1 • p.2)) =ᶠ[Filter.atTop ×ˢ 𝓝 w]
        fun _ ↦ (⊤ : EReal) := by
      filter_upwards [Filter.prod_mem_prod (Filter.eventually_gt_atTop (2 * R' / ‖w‖))
        (Metric.ball_mem_nhds w (half_pos hwn))] with p ⟨ht, hu⟩
      have ht_pos : 0 < p.1 := (div_pos (mul_pos zero_lt_two hR'_pos) hwn).trans ht
      have hu_dist : ‖w - p.2‖ < ‖w‖ / 2 := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hu
      have hu_norm : ‖w‖ / 2 < ‖p.2‖ := by linarith [norm_sub_norm_le w p.2]
      have hprod : R' < ‖p.1 • p.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have h1 : (2 * R' / ‖w‖) * (‖w‖ / 2) = R' := by field_simp
        nlinarith [mul_lt_mul'' ht hu_norm (by positivity) (by positivity)]
      have hnotMem : p.1 • p.2 ∉ B := fun hmem ↦ by
        linarith [hR _ hmem, lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)]
      rw [Optimization.erealIndicator_of_notMem hnotMem,
        EReal.coe_mul_top_of_pos (inv_pos.mpr ht_pos)]
    rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- Fixed-point property of the singleton-zero indicator under
`VariationalAnalysis.asymptoticFun`. -/
@[simp, grind =]
theorem asymptoticFun_erealIndicator_singleton_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : E) :
    asymptoticFun (Optimization.erealIndicator ({0} : Set E)) w =
      Optimization.erealIndicator ({0} : Set E) w :=
  asymptoticFun_erealIndicator_of_isBounded Bornology.isBounded_singleton (singleton_nonempty 0) w

/-- The asymptotic function of the shifted quadratic functional `z ↦ (1 / 2) * ‖z - y‖ ^ 2`
equals the extended-real indicator of `{0}`. -/
theorem asymptoticFun_half_norm_sub_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y u : F) :
    asymptoticFun (fun z : F ↦ (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)) u =
      Optimization.erealIndicator ({0} : Set F) u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [Optimization.erealIndicator_of_mem (mem_singleton 0)]
    exact asymptoticFun_zero (fun z ↦ EReal.coe_nonneg.mpr (by positivity))
      ⟨y, EReal.coe_ne_top _⟩
  · rw [Optimization.erealIndicator_of_notMem (mem_singleton_iff.not.mpr hu), asymptoticFun_def]
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hc_pos : 0 < ‖u‖ ^ 2 / 32 := by positivity
    have htend : Tendsto (fun p : ℝ × F ↦ ((p.1⁻¹ : ℝ) : EReal) *
        (((1 / 2 : ℝ) * ‖p.1 • p.2 - y‖ ^ 2 : ℝ) : EReal))
        (Filter.atTop ×ˢ 𝓝 u) (𝓝 ⊤) := by
      rw [EReal.tendsto_nhds_top_iff_real]; intro M
      set T : ℝ := max (4 * ‖y‖ / ‖u‖ + 1) ((max M 0 + 1) / (‖u‖ ^ 2 / 32))
      filter_upwards [Filter.prod_mem_prod (Filter.eventually_gt_atTop T)
        (Metric.ball_mem_nhds u (half_pos hun))] with p ⟨ht, hp2⟩
      have hT1 : 4 * ‖y‖ / ‖u‖ + 1 < p.1 := (le_max_left _ _).trans_lt ht
      have hT2 : (max M 0 + 1) / (‖u‖ ^ 2 / 32) < p.1 := (le_max_right _ _).trans_lt ht
      have ht_pos : 0 < p.1 := (by positivity : 0 < 4 * ‖y‖ / ‖u‖ + 1).trans hT1
      have hp2_dist : ‖u - p.2‖ < ‖u‖ / 2 := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hp2
      have hp2_norm : ‖u‖ / 2 < ‖p.2‖ := by linarith [norm_sub_norm_le u p.2]
      have hy_lt : ‖y‖ < p.1 * (‖u‖ / 4) := by
        have := (div_lt_iff₀ hun).mp (by linarith : 4 * ‖y‖ / ‖u‖ < p.1); linarith
      have hdiff : p.1 * (‖u‖ / 4) ≤ ‖p.1 • p.2 - y‖ := by
        have htri := norm_sub_norm_le (p.1 • p.2) y
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
        linarith [mul_lt_mul_of_pos_left hp2_norm ht_pos]
      have hsq : (p.1 * (‖u‖ / 4)) ^ 2 ≤ ‖p.1 • p.2 - y‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff 2
      have hlow : p.1 * (‖u‖ ^ 2 / 32) ≤ p.1⁻¹ * ((1 / 2 : ℝ) * ‖p.1 • p.2 - y‖ ^ 2) :=
        calc p.1 * (‖u‖ ^ 2 / 32)
            = p.1⁻¹ * ((1 / 2 : ℝ) * (p.1 * (‖u‖ / 4)) ^ 2) := by field_simp [ht_pos.ne']; ring
          _ ≤ p.1⁻¹ * ((1 / 2 : ℝ) * ‖p.1 • p.2 - y‖ ^ 2) := by gcongr
      rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
      linarith [(div_lt_iff₀ hc_pos).mp hT2, le_max_left M 0]
    exact htend.liminf_eq

end AsymptoticCalculus

/-! ### 2. Coercivity, Compact Sublevels & Weierstrass Existence -/

section CoercivityAndExistence

/-- In finite dimension, if a nonnegative functional `J` has trivial asymptotic zero-kernel
(`w ≠ 0 → asymptoticFun J w ≠ 0`), then every sublevel set `{x | J x ≤ M}` is bounded. -/
theorem isBounded_sublevel_of_ker_asymptoticFun_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : E → EReal}
    (hJ : ∀ x, 0 ≤ J x) (hker : ∀ w, w ≠ 0 → asymptoticFun J w ≠ 0) (M : ℝ) :
    Bornology.IsBounded {x : E | J x ≤ (M : EReal)} := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  by_contra h_unbdd
  have hex : ∀ k : ℕ, ∃ x : E, J x ≤ (M : EReal) ∧ (k : ℝ) + 1 < ‖x‖ := fun k ↦ by
    rw [isBounded_iff_forall_norm_le] at h_unbdd; push Not at h_unbdd
    exact h_unbdd ((k : ℝ) + 1)
  choose x hx_le hx_norm using hex
  have hx_pos : ∀ k, 0 < ‖x k‖ := fun k ↦ (by positivity : 0 < (k : ℝ) + 1).trans (hx_norm k)
  have hnorm_top : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hx_norm k).le) tendsto_nat_add_one_atTop
  have hu_sphere : ∀ k, ‖x k‖⁻¹ • x k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hx_pos k).le), inv_mul_cancel₀ (hx_pos k).ne']
  obtain ⟨w, hw_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu_sphere
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, Metric.mem_sphere, dist_self] at hw_mem; exact zero_ne_one hw_mem
  have hynorm : Tendsto (fun j ↦ ‖x (φ j)‖) atTop atTop := hnorm_top.comp hφ_mono.tendsto_atTop
  have hasymp_le : asymptoticFun J w ≤ 0 := by
    refine (le_asymptoticFun_of_tendsto_norm hynorm hφ_lim).trans ?_
    have hdom : ∀ j, ((‖x (φ j)‖⁻¹ : ℝ) : EReal) * J (x (φ j)) ≤
        ((‖x (φ j)‖⁻¹ * M : ℝ) : EReal) := fun j ↦ by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (hx_le (φ j))
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr (hx_pos (φ j)).le))
    refine (Filter.liminf_le_liminf (Filter.Eventually.of_forall hdom)).trans ?_
    have hzero : Tendsto (fun j ↦ ((‖x (φ j)‖⁻¹ * M : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
      rw [← EReal.coe_zero, EReal.tendsto_coe]
      simpa using (tendsto_inv_atTop_zero.comp hynorm).mul_const M
    exact hzero.liminf_eq.le
  exact hker w hw_ne (le_antisymm hasymp_le (asymptoticFun_nonneg hJ w))

/-- Weierstrass existence and compactness of the global minimizer set in finite dimension for
proper nonnegative lower semicontinuous functionals with trivial asymptotic zero-kernel. -/
theorem exists_isMin_of_lsc_of_ker_asymptoticFun_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : E → EReal}
    (hlsc : LowerSemicontinuous J) (hJ : ∀ x, 0 ≤ J x) (hdom : ∃ x₀, J x₀ ≠ ⊤)
    (hker : ∀ w, w ≠ 0 → asymptoticFun J w ≠ 0) :
    IsCompact {x : E | J x ≠ ⊤ ∧ ∀ z : E, J x ≤ J z} ∧
      {x : E | J x ≠ ⊤ ∧ ∀ z : E, J x ≤ J z}.Nonempty := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨x₀, hx₀_top⟩ := hdom
  have hx₀_bot : J x₀ ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hJ x₀)
  set M : ℝ := (J x₀).toReal
  have hM : J x₀ = (M : EReal) := (EReal.coe_toReal hx₀_top hx₀_bot).symm
  let S : Set E := {x : E | J x ≤ (M : EReal)}
  have hx₀_S : x₀ ∈ S := by simp [S, hM]
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded (hlsc.isClosed_preimage (M : EReal))
      (isBounded_sublevel_of_ker_asymptoticFun_eq_zero hJ hker M)
  obtain ⟨xstar, hxstar_S, hxstar_min⟩ :=
    (hlsc.lowerSemicontinuousOn S).exists_isMinOn ⟨x₀, hx₀_S⟩ hS_compact
  have hxstar_top : J xstar ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hxstar_S
  have hxstar_bot : J xstar ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hJ xstar)
  have hxstar_glob : ∀ z : E, J xstar ≤ J z := fun z ↦ by
    by_cases hz : z ∈ S; · exact hxstar_min hz
    · exact hxstar_S.trans (not_le.mp hz).le
  set mstar : ℝ := (J xstar).toReal
  have hmstar : J xstar = (mstar : EReal) := (EReal.coe_toReal hxstar_top hxstar_bot).symm
  have hset_eq : {x : E | J x ≠ ⊤ ∧ ∀ z : E, J x ≤ J z} =
      {x : E | J x ≤ (mstar : EReal)} := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hmin⟩ ↦ hmstar ▸ hmin xstar, fun hle ↦
      ⟨ne_top_of_le_ne_top (EReal.coe_ne_top mstar) hle,
       fun z ↦ (hmstar ▸ hle).trans (hxstar_glob z)⟩⟩
  refine ⟨?_, ⟨xstar, hxstar_top, hxstar_glob⟩⟩
  rw [hset_eq]
  exact Metric.isCompact_of_isClosed_isBounded (hlsc.isClosed_preimage (mstar : EReal))
    (isBounded_sublevel_of_ker_asymptoticFun_eq_zero hJ hker mstar)

/-- Existence and compactness of the minimizer set for constrained variational problems
`min {J x | ‖y - Φ x‖ ≤ δ}` under triviality of `{w | asymptoticFun J w = 0} ∩ ker Φ`. -/
theorem exists_constrained_minimizer_of_ker_inter {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : E → EReal} (hlsc : LowerSemicontinuous J) (hJ : ∀ x, 0 ≤ J x)
    (Φ : E →L[ℝ] F) (y : F) {δ : ℝ} {x₀ : E}
    (hfeas : ‖y - Φ x₀‖ ≤ δ) (hx₀_top : J x₀ ≠ ⊤)
    (hker : ∀ w, asymptoticFun J w = 0 → Φ w = 0 → w = 0) :
    IsCompact {x : E | ‖y - Φ x‖ ≤ δ ∧ ∀ z, ‖y - Φ z‖ ≤ δ → J x ≤ J z} ∧
      {x : E | ‖y - Φ x‖ ≤ δ ∧ ∀ z, ‖y - Φ z‖ ≤ δ → J x ≤ J z}.Nonempty := by
  let C : Set E := {z : E | ‖y - Φ z‖ ≤ δ}
  let B : Set F := Metric.closedBall y δ
  have hCB : ∀ x, Optimization.erealIndicator C x = Optimization.erealIndicator B (Φ x) := by
    intro x
    have hmem : x ∈ C ↔ Φ x ∈ B := by
      simp [C, B, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_cases hx : x ∈ C
    · rw [Optimization.erealIndicator_of_mem hx,
        Optimization.erealIndicator_of_mem (hmem.mp hx)]
    · rw [Optimization.erealIndicator_of_notMem hx,
        Optimization.erealIndicator_of_notMem (hmem.not.mp hx)]
  have hC_closed : IsClosed C := isClosed_Iic.preimage (continuous_const.sub Φ.continuous).norm
  let F_obj : E → EReal := J + Optimization.erealIndicator C
  have hF_lsc : LowerSemicontinuous F_obj :=
    lsc_add_of_ne_bot hlsc (lowerSemicontinuous_erealIndicator hC_closed)
      (fun x ↦ ne_bot_of_le_ne_bot EReal.zero_ne_bot (hJ x))
      (Optimization.erealIndicator_ne_bot C)
  have hF_nonneg : ∀ x, 0 ≤ F_obj x := fun x ↦ add_nonneg (hJ x) (erealIndicator_nonneg C x)
  have hF_dom : ∃ x₁, F_obj x₁ ≠ ⊤ := ⟨x₀, by simp [F_obj, C, hfeas, hx₀_top]⟩
  have hB_ne : B.Nonempty :=
    ⟨Φ x₀, by simpa [B, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hfeas⟩
  have hF_ker : ∀ w, w ≠ 0 → asymptoticFun F_obj w ≠ 0 := by
    intro w hw hFw0
    have hsum := asymptoticFun_add_le hJ (erealIndicator_nonneg C) w
    rw [show J + Optimization.erealIndicator C = F_obj from rfl, hFw0] at hsum
    have hboth := (ereal_add_eq_zero_iff_of_nonneg (asymptoticFun_nonneg hJ w)
      (asymptoticFun_nonneg (erealIndicator_nonneg C) w)).mp
      (le_antisymm hsum (add_nonneg (asymptoticFun_nonneg hJ w)
        (asymptoticFun_nonneg (erealIndicator_nonneg C) w)))
    have hind_le : Optimization.erealIndicator ({0} : Set F) (Φ w) ≤
        asymptoticFun (Optimization.erealIndicator C) w := by
      rw [← asymptoticFun_erealIndicator_of_isBounded Metric.isBounded_closedBall hB_ne (Φ w)]
      simpa only [funext hCB] using asymptoticFun_comp_le (Optimization.erealIndicator B) Φ w
    rw [hboth.2] at hind_le
    have hΦw0 : Φ w = 0 := mem_singleton_iff.mp (Optimization.erealIndicator_eq_zero_iff.mp
      (le_antisymm hind_le (erealIndicator_nonneg ({0} : Set F) (Φ w))))
    exact hw (hker w hboth.1 hΦw0)
  have hset_eq : {x : E | F_obj x ≠ ⊤ ∧ ∀ z : E, F_obj x ≤ F_obj z} =
      {x : E | ‖y - Φ x‖ ≤ δ ∧ ∀ z, ‖y - Φ z‖ ≤ δ → J x ≤ J z} := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx_top, hmin⟩ ↦ ?_, fun ⟨hx_feas, hmin⟩ ↦ ?_⟩
    · have hxC : x ∈ C := by
        by_contra hxC; apply hx_top
        simp [F_obj, Optimization.erealIndicator_of_notMem hxC,
          EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hJ x))]
      refine ⟨hxC, fun z hzC ↦ ?_⟩
      have h := hmin z
      have hzC' : z ∈ C := hzC
      simpa [F_obj, Optimization.erealIndicator_of_mem hxC,
        Optimization.erealIndicator_of_mem hzC'] using h
    · have hx_top : J x ≠ ⊤ := ne_top_of_le_ne_top hx₀_top (hmin x₀ hfeas)
      have hxC : x ∈ C := hx_feas
      have hFx : F_obj x = J x := by simp [F_obj, Optimization.erealIndicator_of_mem hxC]
      refine ⟨hFx ▸ hx_top, fun z ↦ ?_⟩
      by_cases hzC : z ∈ C
      · simpa [F_obj, Optimization.erealIndicator_of_mem hzC, hFx] using hmin z hzC
      · rw [hFx, show F_obj z = ⊤ by simp [F_obj, Optimization.erealIndicator_of_notMem hzC,
          EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hJ z))]]
        exact le_top
  have hres := exists_isMin_of_lsc_of_ker_asymptoticFun_eq_zero hF_lsc hF_nonneg hF_dom hF_ker
  rwa [hset_eq] at hres

/-- Existence and compactness of the minimizer set for Tikhonov-regularized variational problems
`min_x (1 / 2) * ‖Φ x - y‖ ^ 2 + μ * J x` (`μ > 0`) under triviality of
`{w | asymptoticFun J w = 0} ∩ ker Φ`. -/
theorem exists_tikhonov_minimizer_of_ker_inter {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : E → EReal} (hlsc : LowerSemicontinuous J) (hJ : ∀ x, 0 ≤ J x)
    (hdom : ∃ x₀, J x₀ ≠ ⊤) (Φ : E →L[ℝ] F) (y : F) {μ : ℝ} (hμ : 0 < μ)
    (hker : ∀ w, asymptoticFun J w = 0 → Φ w = 0 → w = 0) :
    IsCompact {x : E | ∀ z : E,
        (((1 / 2 : ℝ) * ‖Φ x - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * J x ≤
          (((1 / 2 : ℝ) * ‖Φ z - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * J z} ∧
      {x : E | ∀ z : E,
        (((1 / 2 : ℝ) * ‖Φ x - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * J x ≤
          (((1 / 2 : ℝ) * ‖Φ z - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * J z}.Nonempty := by
  let qF : F → EReal := fun v ↦ (((1 / 2 : ℝ) * ‖v - y‖ ^ 2 : ℝ) : EReal)
  let qE : E → EReal := fun x ↦ qF (Φ x)
  let mJ : E → EReal := fun x ↦ (μ : EReal) * J x
  let T : E → EReal := qE + mJ
  have hqE_cont : Continuous qE :=
    continuous_coe_real_ereal.comp
      (continuous_const.mul (((Φ.continuous.sub continuous_const).norm).pow 2))
  have hqE_nonneg : ∀ x, 0 ≤ qE x := fun x ↦ EReal.coe_nonneg.mpr (by positivity)
  have hmJ_nonneg : ∀ x, 0 ≤ mJ x := fun x ↦ mul_nonneg (EReal.coe_nonneg.mpr hμ.le) (hJ x)
  have hT_lsc : LowerSemicontinuous T :=
    lsc_add_of_ne_bot hqE_cont.lowerSemicontinuous (lsc_const_mul_of_pos hlsc hμ)
      (fun _ ↦ EReal.coe_ne_bot _)
      (fun x ↦ ne_bot_of_le_ne_bot EReal.zero_ne_bot (hmJ_nonneg x))
  have hT_nonneg : ∀ x, 0 ≤ T x := fun x ↦ add_nonneg (hqE_nonneg x) (hmJ_nonneg x)
  obtain ⟨x₀, hx₀_top⟩ := hdom
  have hx₀_bot : J x₀ ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hJ x₀)
  have hTx₀_top : T x₀ ≠ ⊤ := by
    change (((1 / 2 : ℝ) * ‖Φ x₀ - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * J x₀ ≠ ⊤
    induction hJ0 : J x₀ with
    | bot => exact absurd hJ0 hx₀_bot
    | top => exact absurd hJ0 hx₀_top
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_ne_top _
  have hT_ker : ∀ w, w ≠ 0 → asymptoticFun T w ≠ 0 := by
    intro w hw hTw0
    have hsum := asymptoticFun_add_le hqE_nonneg hmJ_nonneg w
    rw [show qE + mJ = T from rfl, hTw0] at hsum
    have hboth := (ereal_add_eq_zero_iff_of_nonneg (asymptoticFun_nonneg hqE_nonneg w)
      (asymptoticFun_nonneg hmJ_nonneg w)).mp
      (le_antisymm hsum (add_nonneg (asymptoticFun_nonneg hqE_nonneg w)
        (asymptoticFun_nonneg hmJ_nonneg w)))
    have hq_le : Optimization.erealIndicator ({0} : Set F) (Φ w) ≤ asymptoticFun qE w := by
      rw [← asymptoticFun_half_norm_sub_sq y (Φ w)]; exact asymptoticFun_comp_le qF Φ w
    rw [hboth.1] at hq_le
    have hΦw0 : Φ w = 0 := mem_singleton_iff.mp (Optimization.erealIndicator_eq_zero_iff.mp
      (le_antisymm hq_le (erealIndicator_nonneg ({0} : Set F) (Φ w))))
    have hJw0 : asymptoticFun J w = 0 := by
      have hmJ_eq := asymptoticFun_smul_fun_of_pos J w hμ
      rw [hmJ_eq] at hboth
      exact (ereal_coe_mul_eq_zero_iff_of_pos hμ).mp hboth.2
    exact hw (hker w hJw0 hΦw0)
  have hset_eq : {x : E | T x ≠ ⊤ ∧ ∀ z : E, T x ≤ T z} = {x : E | ∀ z : E, T x ≤ T z} := by
    ext x; simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun hmin ↦ ne_top_of_le_ne_top hTx₀_top (hmin x₀)
  have hres := exists_isMin_of_lsc_of_ker_asymptoticFun_eq_zero hT_lsc hT_nonneg
    ⟨x₀, hTx₀_top⟩ hT_ker
  rw [hset_eq] at hres
  exact hres

end CoercivityAndExistence

/-! ### 3. Convex Recession Link, Uniqueness Criterion & Sharpness Witnesses -/

section ConvexRecessionAndWitnesses

/-- For a nonnegative lower semicontinuous functional `J` with convex epigraph, any direction `w`
with `asymptoticFun J w = 0` is a non-increasing recession direction from every proper point `x₀`.
-/
theorem apply_add_smul_le_of_asymptoticFun_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous J) (hJ : ∀ x, 0 ≤ J x)
    {x₀ w : E} (hx₀ : J x₀ ≠ ⊤) (hw : asymptoticFun J w = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    J (x₀ + s • w) ≤ J x₀ := by
  rcases hs.eq_or_lt with rfl | hs_pos; · simp
  have hx₀_bot : J x₀ ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hJ x₀)
  set r₀ : ℝ := (J x₀).toReal
  have hr₀ : J x₀ = (r₀ : EReal) := (EReal.coe_toReal hx₀ hx₀_bot).symm
  have hx₀_epi : (x₀, r₀) ∈ {p : E × ℝ | J p.1 ≤ (p.2 : EReal)} := by simp [hr₀]
  have hex : ∀ k : ℕ, ∃ p : ℝ × E,
      max (s + 1) ((k : ℝ) + 1) ≤ p.1 ∧ dist p.2 w < ((k : ℝ) + 1)⁻¹ ∧
      ((p.1⁻¹ : ℝ) : EReal) * J (p.1 • p.2) < (((k : ℝ) + 1)⁻¹ : EReal) := fun k ↦ by
    have hε : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hlt : asymptoticFun J w < (((k : ℝ) + 1)⁻¹ : EReal) := by
      rw [hw]; exact EReal.coe_pos.mpr hε
    rw [asymptoticFun_def] at hlt
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hev : ∀ᶠ p : ℝ × E in Filter.atTop ×ˢ 𝓝 w,
        max (s + 1) ((k : ℝ) + 1) ≤ p.1 ∧ dist p.2 w < ((k : ℝ) + 1)⁻¹ := by
      filter_upwards [Filter.prod_mem_prod
        (Filter.eventually_ge_atTop (max (s + 1) ((k : ℝ) + 1)))
        (Metric.ball_mem_nhds w hε)] with p ⟨hp1, hp2⟩
      exact ⟨hp1, Metric.mem_ball.mp hp2⟩
    obtain ⟨p, hp_lt, hp1, hp2⟩ := (hfreq.and_eventually hev).exists
    exact ⟨p, hp1, hp2, hp_lt⟩
  choose p hp_ge hp_dist hp_val using hex
  let t : ℕ → ℝ := fun k ↦ (p k).1
  let u : ℕ → E := fun k ↦ (p k).2
  have ht_gt_s : ∀ k, s < t k := fun k ↦
    (lt_add_one s).trans_le ((le_max_left _ _).trans (hp_ge k))
  have ht_pos : ∀ k, 0 < t k := fun k ↦ hs_pos.trans (ht_gt_s k)
  have ht_atTop : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_max_right _ _).trans (hp_ge k)) tendsto_nat_add_one_atTop
  have hu_lim : Tendsto u atTop (𝓝 w) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [tendsto_inv_nat_add_one_zero.eventually (gt_mem_nhds hε)] with k hk
    exact (hp_dist k).trans hk
  let z : ℕ → E := fun k ↦ (1 - s / t k) • x₀ + s • u k
  let a : ℕ → ℝ := fun k ↦ (1 - s / t k) * r₀ + s * ((k : ℝ) + 1)⁻¹
  have hJz_le : ∀ k, J (z k) ≤ (a k : EReal) := fun k ↦ by
    set εk : ℝ := ((k : ℝ) + 1)⁻¹
    have hJk_top : J (t k • u k) ≠ ⊤ := fun htop ↦ by
      have hbad := hp_val k; dsimp [t, u] at htop
      rw [htop, EReal.coe_mul_top_of_pos (inv_pos.mpr (ht_pos k))] at hbad
      exact not_top_lt hbad
    have hJk_bot : J (t k • u k) ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hJ _)
    set vk : ℝ := (J (t k • u k)).toReal
    have hvk_eq : J (t k • u k) = (vk : EReal) := (EReal.coe_toReal hJk_top hJk_bot).symm
    have hvk_le : vk ≤ t k * εk := by
      have hlt := hp_val k
      change (((t k)⁻¹ : ℝ) : EReal) * J (t k • u k) < (εk : EReal) at hlt
      rw [hvk_eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff, inv_mul_lt_iff₀ (ht_pos k)] at hlt
      exact hlt.le
    have hu_epi : (t k • u k, t k * εk) ∈ {q : E × ℝ | J q.1 ≤ (q.2 : EReal)} := by
      simp only [Set.mem_ofPred_eq, hvk_eq, EReal.coe_le_coe_iff]; exact hvk_le
    have hlam0 : 0 ≤ s / t k := div_nonneg hs_pos.le (ht_pos k).le
    have hlam1 : 0 ≤ 1 - s / t k := sub_nonneg.mpr ((div_le_one (ht_pos k)).mpr (ht_gt_s k).le)
    have hcomb := hconv hx₀_epi hu_epi hlam1 hlam0 (sub_add_cancel 1 (s / t k))
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_ofPred_eq] at hcomb
    have hz_eq : (1 - s / t k) • x₀ + (s / t k) • (t k • u k) = z k := by
      dsimp [z]; rw [smul_smul, div_mul_cancel₀ s (ht_pos k).ne']
    have ha_eq : (1 - s / t k) * r₀ + (s / t k) * (t k * εk) = a k := by
      dsimp [a, εk]; field_simp [(ht_pos k).ne']
    rwa [hz_eq, ha_eq] at hcomb
  have hdiv_zero : Tendsto (fun k ↦ s / t k) atTop (𝓝 (0 : ℝ)) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht_atTop).const_mul s
  have hz_lim : Tendsto z atTop (𝓝 (x₀ + s • w)) := by
    simpa [z] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_zero).smul_const x₀).add
        (hu_lim.const_smul s)
  have ha_lim : Tendsto a atTop (𝓝 r₀) := by
    simpa [a] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_zero).mul_const r₀).add
        (tendsto_inv_nat_add_one_zero.const_mul s)
  rw [hr₀]; exact le_coe_of_lsc_tendsto hlsc hz_lim ha_lim hJz_le

/-- Strict uniqueness of `x₀` among points in the affine fiber `Φ x = Φ x₀` implies triviality of
the asymptotic kernel intersection `{w | asymptoticFun J w = 0} ∩ ker Φ = {0}` for convex lower
semicontinuous nonnegative functionals. -/
theorem ker_asymptoticFun_inter_ker_eq_zero_of_unique_min {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : E → EReal} (hconv : Convex ℝ {p : E × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous J) (hJ : ∀ x, 0 ≤ J x)
    {x₀ : E} (hx₀ : J x₀ ≠ ⊤) (Φ : E →L[ℝ] F)
    (huniq : ∀ x, Φ x = Φ x₀ → x ≠ x₀ → J x₀ < J x)
    (w : E) (hw : asymptoticFun J w = 0) (hΦw : Φ w = 0) :
    w = 0 := by
  by_contra hw_ne
  have hΦ_add : Φ (x₀ + w) = Φ x₀ := by rw [map_add, hΦw, add_zero]
  have hlt : J x₀ < J (x₀ + w) := huniq (x₀ + w) hΦ_add (by simpa using hw_ne)
  have hle := apply_add_smul_le_of_asymptoticFun_eq_zero hconv hlsc hJ hx₀ hw zero_le_one
  rw [one_smul] at hle; exact not_le_of_gt hlt hle

/-- The asymptotic function of the norm `x ↦ (‖x‖ : EReal)` is the norm itself. -/
@[simp, grind =]
theorem asymptoticFun_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) :
    asymptoticFun (fun x : E ↦ (‖x‖ : EReal)) w = (‖w‖ : EReal) := by
  rw [asymptoticFun_def]
  have hev : (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * (‖p.1 • p.2‖ : EReal)) =ᶠ[
      Filter.atTop ×ˢ 𝓝 w] fun p : ℝ × E ↦ (‖p.2‖ : EReal) := by
    filter_upwards [(Filter.eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 w)] with p hp
    rw [norm_smul, Real.norm_of_nonneg hp.le, ← EReal.coe_mul, inv_mul_cancel_left₀ hp.ne']
  rw [Filter.liminf_congr hev]
  exact (EReal.tendsto_coe.mpr ((continuous_norm.tendsto w).comp tendsto_snd)).liminf_eq

/-- Non-vacuity witness: the norm functional `x ↦ (‖x‖ : EReal)` has trivial asymptotic
zero-kernel on every real normed space. -/
theorem ker_asymptoticFun_norm_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : E) :
    asymptoticFun (fun x : E ↦ (‖x‖ : EReal)) w = 0 ↔ w = 0 := by
  rw [asymptoticFun_norm, EReal.coe_eq_zero, norm_eq_zero]

/-- Sharpness witness: the truncated absolute value `x ↦ min |x| 1` on `ℝ` has identically zero
asymptotic function despite attaining its unique global minimum at `0`. -/
theorem asymptoticFun_min_abs_one (w : ℝ) :
    asymptoticFun (fun x : ℝ ↦ ((min |x| 1 : ℝ) : EReal)) w = 0 := by
  refine le_antisymm ?_
    (asymptoticFun_nonneg (fun x ↦ EReal.coe_nonneg.mpr (le_min (abs_nonneg x) zero_le_one)) w)
  rw [asymptoticFun_def]
  have hle : ∀ᶠ p : ℝ × ℝ in Filter.atTop ×ˢ 𝓝 w,
      ((p.1⁻¹ : ℝ) : EReal) * ((min |p.1 • p.2| 1 : ℝ) : EReal) ≤ ((p.1⁻¹ : ℝ) : EReal) := by
    filter_upwards [(Filter.eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 w)] with p hp
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hp.le) (min_le_right _ _)
  refine (Filter.liminf_le_liminf hle).trans ?_
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ ((p.1⁻¹ : ℝ) : EReal))
      (Filter.atTop ×ˢ 𝓝 w) (𝓝 (0 : EReal)) := by
    rw [← EReal.coe_zero, EReal.tendsto_coe]; exact tendsto_inv_atTop_zero.comp tendsto_fst
  exact hlim.liminf_eq.le

/-- Sharpness witness: the `1`-sublevel set of `x ↦ min |x| 1` on `ℝ` is all of `ℝ`. -/
theorem sublevel_min_abs_one_eq_univ :
    {x : ℝ | (((min |x| 1 : ℝ) : EReal)) ≤ (1 : EReal)} = univ := by
  ext x; simp [← EReal.coe_one, EReal.coe_le_coe_iff]

/-- Sharpness witness: without the trivial-asymptotic-kernel hypothesis, sublevel sets of a
continuous nonnegative proper functional on `ℝ` can fail to be bounded. -/
theorem not_isBounded_sublevel_min_abs_one :
    ¬ Bornology.IsBounded {x : ℝ | (((min |x| 1 : ℝ) : EReal)) ≤ (1 : EReal)} := by
  rw [sublevel_min_abs_one_eq_univ]; intro hbdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hle := hC (max C 0 + 1) (mem_univ _)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  linarith [le_max_left C 0]

/-- Sharpness witness: the strictly positive decaying functional `x ↦ (1 + |x|)⁻¹` on `ℝ` has
identically zero asymptotic function. -/
theorem asymptoticFun_inv_one_add_abs (w : ℝ) :
    asymptoticFun (fun x : ℝ ↦ (((1 + |x|)⁻¹ : ℝ) : EReal)) w = 0 := by
  refine le_antisymm ?_
    (asymptoticFun_nonneg (fun x ↦ EReal.coe_nonneg.mpr (by positivity)) w)
  rw [asymptoticFun_def]
  have hle : ∀ᶠ p : ℝ × ℝ in Filter.atTop ×ˢ 𝓝 w,
      ((p.1⁻¹ : ℝ) : EReal) * ((((1 + |p.1 • p.2|)⁻¹ : ℝ) : EReal)) ≤ ((p.1⁻¹ : ℝ) : EReal) := by
    filter_upwards [(Filter.eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 w)] with p hp
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hinv_le : (1 + |p.1 • p.2|)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [abs_nonneg (p.1 • p.2)])
    exact mul_le_of_le_one_right (inv_nonneg.mpr hp.le) hinv_le
  refine (Filter.liminf_le_liminf hle).trans ?_
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ ((p.1⁻¹ : ℝ) : EReal))
      (Filter.atTop ×ˢ 𝓝 w) (𝓝 (0 : EReal)) := by
    rw [← EReal.coe_zero, EReal.tendsto_coe]; exact tendsto_inv_atTop_zero.comp tendsto_fst
  exact hlim.liminf_eq.le

/-- Sharpness witness: without triviality of the asymptotic zero-kernel, a continuous nonnegative
proper functional on `ℝ` can have an empty global minimizer set. -/
theorem not_nonempty_isMin_inv_one_add_abs :
    ¬ {x : ℝ | (((1 + |x|)⁻¹ : ℝ) : EReal) ≠ ⊤ ∧
        ∀ z : ℝ, (((1 + |x|)⁻¹ : ℝ) : EReal) ≤ (((1 + |z|)⁻¹ : ℝ) : EReal)}.Nonempty := by
  rintro ⟨x, _, hmin⟩
  set y : ℝ := |x| + 1
  have hy_pos : 0 < y := by positivity
  have hle := hmin y
  rw [EReal.coe_le_coe_iff, abs_of_pos hy_pos] at hle
  have hlt : (1 + y)⁻¹ < (1 + |x|)⁻¹ := inv_strictAnti₀ (by positivity) (by dsimp [y]; linarith)
  exact not_le_of_gt hlt hle

end ConvexRecessionAndWitnesses

end VariationalAnalysis
