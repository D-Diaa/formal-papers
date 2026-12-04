/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.BallAutomorphism
public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliMax

import PaperLib.Analysis.ComplexHessian.GardingCone
import PaperLib.Analysis.ComplexHessian.Minkowski
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.LeviForm

/-!
# Local Midpoint Convexity, Smooth Regularized Maximum, and Ball Variations

Standard Lean axioms for continuous local midpoint convexity, smooth regularized maximum with
complex Monge–Ampère lower-bound preservation, unit-ball Möbius conjugation variations
`Complex.ballVar` and their Jacobian squared determinants `Complex.ballVarDetSq`, joint
`C^∞` regularity, and uniform parametric second-order mean-value bounds on
`EuclideanSpace ℂ (Fin n)`.

## Main declarations

* **Continuous local midpoint convexity**: `Complex.convexOn_of_continuousOn_of_local_midpoint`.
* **Smooth regularized maximum**: `Complex.smoothMaxRaw`, `Complex.smoothMax`, pointwise bounds,
  `ContDiffAt` / `ContDiffOn` smoothness, `IsPlurisubharmonicOn` preservation, and
  `Complex.le_complexHessianOp_smoothMaxRaw` / `Complex.le_complexHessianOp_smoothMax`.
* **Unit ball variations**: `Complex.ballVar`, `Complex.ballVarDetSq`, ball/closed-ball/sphere
  invariance, `Complex.normSq_fderiv_ballVar_det`, and `Complex.complexHessianOp_comp_ballVar`.
* **Joint smoothness & uniform parametric MVT bounds**:
  `Complex.contDiffOn_ballVar_and_ballVarDetSq`, `Complex.norm_sub_zero_le_of_contDiffOn`,
  `Complex.norm_add_neg_sub_two_smul_le_of_contDiffOn`, and
  `Complex.exists_ballVar_uniform_bounds`.
-/

public section

noncomputable section

open ComplexConjugate Filter Function Matrix Metric Set
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Real Topology

namespace Complex

/-! ### Continuous Local Midpoint Convexity -/

section LocalMidpointConvexity

/-- A continuous function on a convex set `s` in a real normed vector space that satisfies a
local midpoint convexity inequality at every point of `s` is convex on `s`. -/
theorem convexOn_of_continuousOn_of_local_midpoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) {φ : E → ℝ} (hφ_cont : ContinuousOn φ s)
    (hmid : ∀ z ∈ s, ∃ δ > 0, ∀ b : E, ‖b‖ < δ → z + b ∈ s → z - b ∈ s →
      φ z ≤ (φ (z + b) + φ (z - b)) / 2) :
    ConvexOn ℝ s φ := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let ψ : ℝ → ℝ := fun t ↦ φ (γ t) - ((1 - t) * φ x + t * φ y)
  simp only [smul_eq_mul]
  rw [← sub_nonpos]
  change ψ b ≤ 0
  by_contra! hpos
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦
    hs hx hy (by linarith [ht.1, ht.2]) ht.1 (by ring)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
    (hφ_cont.comp hγ_cont.continuousOn fun t ht ↦ hγ_mem t ht).sub
      (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (continuousOn_id.mul continuousOn_const))
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨b, hb_mem⟩ hψ_cont
  let M : ℝ := ψ t_max
  have hM_pos : 0 < M := hpos.trans_le (ht_max hb_mem)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ψ t = M}
  have hS_closed : IsClosed S :=
    hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_comp : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hS_closed fun _ ht ↦ ht.1
  have hS_ne : S.Nonempty := ⟨t_max, ht_max_mem, rfl⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_comp.exists_isGreatest hS_ne
  have hψ0 : ψ 0 = 0 := by simp [ψ, γ]
  have hψ1 : ψ 1 = 0 := by simp [ψ, γ]
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h ↦ by
    have : ψ 0 = M := h ▸ ht₀_mem.2
    linarith
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by
    have : ψ 1 = M := h ▸ ht₀_mem.2
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hmid (γ t₀) (hγ_mem t₀ ht₀_mem.1)
  let h : ℝ := min (min t₀ (1 - t₀)) (δ / (2 * (‖y - x‖ + 1)))
  have hh_pos : 0 < h :=
    lt_min (lt_min ht₀_pos (sub_pos.mpr ht₀_lt))
      (div_pos hδ_pos (by positivity))
  have hh_le_t₀ : h ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hh_le_sub : h ≤ 1 - t₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hh_norm : ‖h • (y - x)‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
    have h1 : h ≤ δ / (2 * (‖y - x‖ + 1)) := min_le_right _ _
    have h2 : h * (‖y - x‖ + 1) ≤ δ / 2 := by
      have hp : (0 : ℝ) < ‖y - x‖ + 1 := by positivity
      calc h * (‖y - x‖ + 1)
          ≤ (δ / (2 * (‖y - x‖ + 1))) * (‖y - x‖ + 1) :=
            mul_le_mul_of_nonneg_right h1 hp.le
        _ = δ / 2 := by field_simp [hp.ne']
    nlinarith
  have hplus_mem : t₀ + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hminus_mem : t₀ - h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hγ_plus : γ t₀ + h • (y - x) = γ (t₀ + h) := by
    simp only [γ, smul_sub, sub_smul, one_smul]
    module
  have hγ_minus : γ t₀ - h • (y - x) = γ (t₀ - h) := by
    simp only [γ, smul_sub, sub_smul, one_smul]
    module
  have hmid_t₀ := hδ (h • (y - x)) hh_norm
    (hγ_plus ▸ hγ_mem (t₀ + h) hplus_mem)
    (hγ_minus ▸ hγ_mem (t₀ - h) hminus_mem)
  rw [hγ_plus, hγ_minus] at hmid_t₀
  have hψ_mid : ψ t₀ ≤ (ψ (t₀ + h) + ψ (t₀ - h)) / 2 := by
    dsimp only [ψ] at hmid_t₀ ⊢
    linarith
  have hψ_plus_le : ψ (t₀ + h) ≤ M := ht_max hplus_mem
  have hψ_minus_le : ψ (t₀ - h) ≤ M := ht_max hminus_mem
  have hψ_plus_eq : ψ (t₀ + h) = M := by
    have : ψ t₀ = M := ht₀_mem.2
    linarith
  have hle_t₀ : t₀ + h ≤ t₀ := ht₀_max ⟨hplus_mem, hψ_plus_eq⟩
  linarith

end LocalMidpointConvexity

/-! ### Smooth Regularized Maximum -/

section SmoothMax

/-- Unshifted `C^∞` regularized maximum of `a` and `b` with smoothing scale `γ`,
defined via `Complex.perspMax γ a b (fun _ ↦ 1)`. -/
def smoothMaxRaw {E : Type*} (γ : ℝ) (a b : E → ℝ) (z : E) : ℝ :=
  perspMax γ a b (fun _ ↦ 1) z

/-- Explicit unfolding of `Complex.smoothMaxRaw`. -/
theorem smoothMaxRaw_def {E : Type*} (γ : ℝ) (a b : E → ℝ) :
    smoothMaxRaw γ a b = fun z ↦ perspMax γ a b (fun _ ↦ 1) z := by rfl

/-- Pointwise evaluation of `Complex.smoothMaxRaw`. -/
@[simp]
theorem smoothMaxRaw_apply {E : Type*} (γ : ℝ) (a b : E → ℝ) (z : E) :
    smoothMaxRaw γ a b z = perspMax γ a b (fun _ ↦ 1) z := by rfl

/-- Centered `C^∞` regularized maximum of `a` and `b` with smoothing scale `γ`,
satisfying `max (a z) (b z) - γ / 2 ≤ smoothMax γ a b z ≤ max (a z) (b z)`. -/
def smoothMax {E : Type*} (γ : ℝ) (a b : E → ℝ) (z : E) : ℝ :=
  smoothMaxRaw γ a b z - γ / 2

/-- Explicit unfolding of `Complex.smoothMax`. -/
theorem smoothMax_def {E : Type*} (γ : ℝ) (a b : E → ℝ) :
    smoothMax γ a b = fun z ↦ smoothMaxRaw γ a b z - γ / 2 := by rfl

/-- Pointwise evaluation of `Complex.smoothMax`. -/
@[simp]
theorem smoothMax_apply {E : Type*} (γ : ℝ) (a b : E → ℝ) (z : E) :
    smoothMax γ a b z = perspMax γ a b (fun _ ↦ 1) z - γ / 2 := by rfl

/-- Relationship between `Complex.smoothMax` and `Complex.smoothMaxRaw`. -/
theorem smoothMax_eq_smoothMaxRaw_sub {E : Type*} (γ : ℝ) (a b : E → ℝ) (z : E) :
    smoothMax γ a b z = smoothMaxRaw γ a b z - γ / 2 := by rfl

/-- Lower bound `max (a z) (b z) ≤ smoothMaxRaw γ a b z`. -/
theorem max_le_smoothMaxRaw {E : Type*} {γ : ℝ} (hγ : 0 < γ) {a b : E → ℝ} (z : E) :
    max (a z) (b z) ≤ smoothMaxRaw γ a b z :=
  max_le_perspMax (by simpa using hγ)

/-- Upper bound `smoothMaxRaw γ a b z ≤ max (a z) (b z) + γ / 2`. -/
theorem smoothMaxRaw_le_max_add {E : Type*} {γ : ℝ} (hγ : 0 < γ) {a b : E → ℝ} (z : E) :
    smoothMaxRaw γ a b z ≤ max (a z) (b z) + γ / 2 := by
  have h := perspMax_le_max_add (E := E) (η := γ) (a := a) (b := b)
    (s := fun _ ↦ (1 : ℝ)) (z := z) (by simpa using hγ)
  simpa only [smoothMaxRaw_apply, mul_one, one_div] using by linarith

/-- Exact left-branch agreement for `smoothMaxRaw` when `γ ≤ a z - b z`. -/
theorem smoothMaxRaw_eq_left {E : Type*} {γ : ℝ} (hγ : 0 < γ) {a b : E → ℝ} {z : E}
    (h : γ ≤ a z - b z) : smoothMaxRaw γ a b z = a z :=
  perspMax_eq_left (by simpa using hγ) (by simpa using h)

/-- Exact right-branch agreement for `smoothMaxRaw` when `a z - b z ≤ -γ`. -/
theorem smoothMaxRaw_eq_right {E : Type*} {γ : ℝ} (hγ : 0 < γ) {a b : E → ℝ} {z : E}
    (h : a z - b z ≤ -γ) : smoothMaxRaw γ a b z = b z :=
  perspMax_eq_right (by simpa using hγ) (by simpa using h)

/-- Pointwise `ContDiffAt` regularity of `smoothMaxRaw`. -/
theorem contDiffAt_smoothMaxRaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (hm : m ≤ ∞) {γ : ℝ} (hγ : γ ≠ 0) {a b : E → ℝ} {z : E}
    (ha : ContDiffAt ℝ m a z) (hb : ContDiffAt ℝ m b z) :
    ContDiffAt ℝ m (smoothMaxRaw γ a b) z :=
  contDiffAt_perspMax hm ha hb contDiffAt_const (by simpa using hγ)

/-- Set `ContDiffOn` regularity of `smoothMaxRaw`. -/
theorem contDiffOn_smoothMaxRaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (hm : m ≤ ∞) {γ : ℝ} (hγ : γ ≠ 0) {a b : E → ℝ} {U : Set E}
    (ha : ContDiffOn ℝ m a U) (hb : ContDiffOn ℝ m b U) :
    ContDiffOn ℝ m (smoothMaxRaw γ a b) U :=
  contDiffOn_perspMax hm ha hb contDiffOn_const fun _ _ ↦ by simpa using hγ

/-- Lower bound `max (a z) (b z) - γ / 2 ≤ smoothMax γ a b z`. -/
theorem max_sub_half_le_smoothMax {E : Type*} {γ : ℝ} (hγ : 0 < γ) {a b : E → ℝ} (z : E) :
    max (a z) (b z) - γ / 2 ≤ smoothMax γ a b z := by
  rw [smoothMax_eq_smoothMaxRaw_sub]
  linarith [max_le_smoothMaxRaw hγ (a := a) (b := b) z]

/-- Upper bound `smoothMax γ a b z ≤ max (a z) (b z)`. -/
theorem smoothMax_le_max {E : Type*} {γ : ℝ} (hγ : 0 < γ) {a b : E → ℝ} (z : E) :
    smoothMax γ a b z ≤ max (a z) (b z) := by
  rw [smoothMax_eq_smoothMaxRaw_sub]
  linarith [smoothMaxRaw_le_max_add hγ (a := a) (b := b) z]

/-- Exact left-branch value of `smoothMax` when `γ ≤ a z - b z`. -/
theorem smoothMax_eq_left_sub {E : Type*} {γ : ℝ} (hγ : 0 < γ) {a b : E → ℝ} {z : E}
    (h : γ ≤ a z - b z) : smoothMax γ a b z = a z - γ / 2 := by
  rw [smoothMax_eq_smoothMaxRaw_sub, smoothMaxRaw_eq_left hγ h]

/-- Exact right-branch value of `smoothMax` when `a z - b z ≤ -γ`. -/
theorem smoothMax_eq_right_sub {E : Type*} {γ : ℝ} (hγ : 0 < γ) {a b : E → ℝ} {z : E}
    (h : a z - b z ≤ -γ) : smoothMax γ a b z = b z - γ / 2 := by
  rw [smoothMax_eq_smoothMaxRaw_sub, smoothMaxRaw_eq_right hγ h]

/-- Pointwise `ContDiffAt` regularity of `smoothMax`. -/
theorem contDiffAt_smoothMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (hm : m ≤ ∞) {γ : ℝ} (hγ : γ ≠ 0) {a b : E → ℝ} {z : E}
    (ha : ContDiffAt ℝ m a z) (hb : ContDiffAt ℝ m b z) :
    ContDiffAt ℝ m (smoothMax γ a b) z :=
  (contDiffAt_smoothMaxRaw hm hγ ha hb).sub contDiffAt_const

/-- Set `ContDiffOn` regularity of `smoothMax`. -/
theorem contDiffOn_smoothMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (hm : m ≤ ∞) {γ : ℝ} (hγ : γ ≠ 0) {a b : E → ℝ} {U : Set E}
    (ha : ContDiffOn ℝ m a U) (hb : ContDiffOn ℝ m b U) :
    ContDiffOn ℝ m (smoothMax γ a b) U :=
  (contDiffOn_smoothMaxRaw hm hγ ha hb).sub contDiffOn_const

private lemma re_leviForm_const_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℝ) (z v : V) :
    (TauCeti.leviForm (fun _ : V ↦ c) z v v).re = 0 := by
  have hf : fderiv ℝ (fun _ : V ↦ c) = 0 := by ext x; simp
  simp [TauCeti.re_leviForm_apply, hf]

/-- Plurisubharmonicity of `smoothMaxRaw γ a b` on open sets for `C²` plurisubharmonic inputs. -/
theorem isPlurisubharmonicOn_smoothMaxRaw
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {γ : ℝ} (hγ : 0 < γ) {a b : V → ℝ} {U : Set V} (hU : IsOpen U)
    (ha_c2 : ContDiffOn ℝ 2 a U) (hb_c2 : ContDiffOn ℝ 2 b U)
    (ha_psh : IsPlurisubharmonicOn (fun z ↦ (a z : EReal)) U)
    (hb_psh : IsPlurisubharmonicOn (fun z ↦ (b z : EReal)) U) :
    IsPlurisubharmonicOn (fun z ↦ (smoothMaxRaw γ a b z : EReal)) U := by
  have hsm_c2 : ContDiffOn ℝ 2 (smoothMaxRaw γ a b) U :=
    contDiffOn_smoothMaxRaw (by simp) hγ.ne' ha_c2 hb_c2
  rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hsm_c2]
  have ha_levi := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU ha_c2).1 ha_psh
  have hb_levi := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hb_c2).1 hb_psh
  intro z hz v
  change 0 ≤ (TauCeti.leviForm (perspMax γ a b (fun _ ↦ 1)) z v v).re
  exact re_leviForm_perspMax_nonneg (ha_c2.contDiffAt (hU.mem_nhds hz))
    (hb_c2.contDiffAt (hU.mem_nhds hz)) contDiffAt_const hγ zero_lt_one v
    (ha_levi z hz v) (hb_levi z hz v) (by rw [re_leviForm_const_eq_zero])

/-- Plurisubharmonicity of `smoothMax γ a b` on open sets for `C²` plurisubharmonic inputs. -/
theorem isPlurisubharmonicOn_smoothMax
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {γ : ℝ} (hγ : 0 < γ) {a b : V → ℝ} {U : Set V} (hU : IsOpen U)
    (ha_c2 : ContDiffOn ℝ 2 a U) (hb_c2 : ContDiffOn ℝ 2 b U)
    (ha_psh : IsPlurisubharmonicOn (fun z ↦ (a z : EReal)) U)
    (hb_psh : IsPlurisubharmonicOn (fun z ↦ (b z : EReal)) U) :
    IsPlurisubharmonicOn (fun z ↦ (smoothMax γ a b z : EReal)) U := by
  have hsm_c2 : ContDiffOn ℝ 2 (smoothMax γ a b) U :=
    contDiffOn_smoothMax (by simp) hγ.ne' ha_c2 hb_c2
  have hraw_psh := isPlurisubharmonicOn_smoothMaxRaw hγ hU ha_c2 hb_c2 ha_psh hb_psh
  have hraw_c2 : ContDiffOn ℝ 2 (smoothMaxRaw γ a b) U :=
    contDiffOn_smoothMaxRaw (by simp) hγ.ne' ha_c2 hb_c2
  have hraw_levi := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hraw_c2).1 hraw_psh
  rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hsm_c2]
  intro z hz v
  have hf : fderiv ℝ (smoothMax γ a b) = fderiv ℝ (smoothMaxRaw γ a b) := by
    ext w
    rw [smoothMax_def]
    simp only [sub_eq_add_neg, fderiv_add_const]
  simpa only [TauCeti.re_leviForm_apply, hf] using hraw_levi z hz v

/-- **Complex Monge–Ampère lower bound for `smoothMaxRaw`**: at any point `z` where `a, b` are
`C²` with positive semidefinite Levi matrices and `c ≤ H_n[a](z)`, `c ≤ H_n[b](z)` (`1 ≤ n`),
one has `c ≤ H_n[smoothMaxRaw γ a b](z)`. -/
theorem le_complexHessianOp_smoothMaxRaw {n : ℕ} (hn : 1 ≤ n) {γ c : ℝ} (hγ : 0 < γ)
    {a b : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (hPa : (leviMatrix a z).PosSemidef) (hPb : (leviMatrix b z).PosSemidef)
    (hca : c ≤ complexHessianOp n a z) (hcb : c ≤ complexHessianOp n b z) :
    c ≤ complexHessianOp n (smoothMaxRaw γ a b) z := by
  let u : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ (a w - b w) / (γ * 1)
  let θ : ℝ := smoothPosSlope (u z)
  have hθ0 : 0 ≤ θ := smoothPosSlope_nonneg _
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr (smoothPosSlope_le_one _)
  let A : Matrix (Fin n) (Fin n) ℂ :=
    ((1 - θ : ℝ) : ℂ) • leviMatrix b z + (θ : ℂ) • leviMatrix a z
  let R : Matrix (Fin n) (Fin n) ℂ := leviMatrix (smoothMaxRaw γ a b) z - A
  have h1θ_C : (0 : ℂ) ≤ ((1 - θ : ℝ) : ℂ) :=
    Complex.le_def.mpr ⟨by simpa using hθ1, by simp⟩
  have hθ_C : (0 : ℂ) ≤ (θ : ℂ) :=
    Complex.le_def.mpr ⟨by simpa using hθ0, by simp⟩
  have hA_psd : A.PosSemidef := (hPb.smul h1θ_C).add (hPa.smul hθ_C)
  have hsm_c2 : ContDiffAt ℝ 2 (smoothMaxRaw γ a b) z :=
    contDiffAt_smoothMaxRaw (by simp) hγ.ne' ha hb
  have hR_herm : R.IsHermitian := (isHermitian_leviMatrix hsm_c2).sub hA_psd.isHermitian
  have hR_psd : R.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hR_herm, fun v ↦ ?_⟩
    let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
    have hdot : star v ⬝ᵥ (R *ᵥ v) =
        TauCeti.leviForm (smoothMaxRaw γ a b) z w w -
          ((1 - θ : ℝ) : ℂ) * TauCeti.leviForm b z w w -
          (θ : ℂ) * TauCeti.leviForm a z w w := by
      simp only [R, A, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_leviMatrix_mulVec]
      ring
    have hre_R : (star v ⬝ᵥ (R *ᵥ v)).re =
        (TauCeti.leviForm (smoothMaxRaw γ a b) z w w).re -
          (1 - θ) * (TauCeti.leviForm b z w w).re -
          θ * (TauCeti.leviForm a z w w).re := by
      rw [hdot]
      simp [Complex.sub_re]
    have him_R : (star v ⬝ᵥ (R *ᵥ v)).im = 0 := by
      have h1 : (TauCeti.leviForm (smoothMaxRaw γ a b) z w w).im = 0 := by
        rw [TauCeti.leviForm_apply_self hsm_c2 w]; simp
      have h2 : (TauCeti.leviForm b z w w).im = 0 := by
        rw [TauCeti.leviForm_apply_self hb w]; simp
      have h3 : (TauCeti.leviForm a z w w).im = 0 := by
        rw [TauCeti.leviForm_apply_self ha w]; simp
      rw [hdot]
      simp [Complex.sub_im, h1, h2, h3]
    have hre_persp := re_leviForm_perspMax ha hb (contDiffAt_const (c := (1 : ℝ)))
      (by simpa using hγ) w
    have hre_nonneg : 0 ≤ (star v ⬝ᵥ (R *ᵥ v)).re := by
      rw [hre_R]
      change 0 ≤ (TauCeti.leviForm (perspMax γ a b (fun _ ↦ 1)) z w w).re -
        (1 - θ) * (TauCeti.leviForm b z w w).re - θ * (TauCeti.leviForm a z w w).re
      rw [hre_persp, re_leviForm_const_eq_zero, mul_zero, add_zero]
      dsimp only [θ, u]
      have hnn : 0 ≤ (1 / 4 : ℝ) * (γ * 1) * deriv smoothPosSlope (u z) *
          ((fderiv ℝ u z w) ^ 2 + (fderiv ℝ u z (Complex.I • w)) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
          (deriv_smoothPosSlope_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
    rw [Complex.le_def]
    exact ⟨hre_nonneg, him_R.symm⟩
  have hsum : A + R = leviMatrix (smoothMaxRaw γ a b) z := by
    simp only [R, add_sub_cancel]
  rcases le_or_gt c 0 with hc | hc
  · have hpos_det : 0 ≤ complexHessianOp n (smoothMaxRaw γ a b) z := by
      rw [complexHessianOp_def, hermitianElemSymm_self, ← hsum]
      exact det_re_nonneg_of_posSemidef (hA_psd.add hR_psd)
    exact hc.trans hpos_det
  · have hmono_det : A.det.re ≤ complexHessianOp n (smoothMaxRaw γ a b) z := by
      rw [complexHessianOp_def, ← hsum, hermitianElemSymm_self]
      have hle := hermitianElemSymm_le_add_posSemidef hn le_rfl le_rfl
        (isHermitianGarding_of_posSemidef n hA_psd) hR_psd
      simpa only [hermitianElemSymm_self] using hle
    have hconc := (concaveOn_rpow_det_re n).2 hPb hPa hθ1 hθ0 (by ring)
    have hA_eq : (1 - θ) • leviMatrix b z + θ • leviMatrix a z = A := by
      ext i j
      simp [A, Complex.real_smul]
    rw [hA_eq] at hconc
    have hca' : c ≤ (leviMatrix a z).det.re := by
      simpa only [complexHessianOp_def, hermitianElemSymm_self] using hca
    have hcb' : c ≤ (leviMatrix b z).det.re := by
      simpa only [complexHessianOp_def, hermitianElemSymm_self] using hcb
    have hr_nn : 0 ≤ (1 / (n : ℝ)) := by positivity
    have hrc_a : c ^ (1 / (n : ℝ)) ≤ (leviMatrix a z).det.re ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow hc.le hca' hr_nn
    have hrc_b : c ^ (1 / (n : ℝ)) ≤ (leviMatrix b z).det.re ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow hc.le hcb' hr_nn
    have hrc_A : c ^ (1 / (n : ℝ)) ≤ A.det.re ^ (1 / (n : ℝ)) := by
      have h1 : (1 - θ) * c ^ (1 / (n : ℝ)) ≤
          (1 - θ) * (leviMatrix b z).det.re ^ (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hrc_b hθ1
      have h2 : θ * c ^ (1 / (n : ℝ)) ≤ θ * (leviMatrix a z).det.re ^ (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hrc_a hθ0
      simp only [smul_eq_mul] at hconc
      linarith
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hc.le _) hrc_A n
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hexp : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hn0]
    have hA_nn : 0 ≤ A.det.re := det_re_nonneg_of_posSemidef hA_psd
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, hexp, Real.rpow_one,
      ← Real.rpow_natCast, ← Real.rpow_mul hA_nn, hexp, Real.rpow_one] at hpow
    exact hpow.trans hmono_det

/-- **Complex Monge–Ampère lower bound for `smoothMax`**: at any point `z` where `a, b` are
`C²` with positive semidefinite Levi matrices and `c ≤ H_n[a](z)`, `c ≤ H_n[b](z)` (`1 ≤ n`),
one has `c ≤ H_n[smoothMax γ a b](z)`. -/
theorem le_complexHessianOp_smoothMax {n : ℕ} (hn : 1 ≤ n) {γ c : ℝ} (hγ : 0 < γ)
    {a b : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (hPa : (leviMatrix a z).PosSemidef) (hPb : (leviMatrix b z).PosSemidef)
    (hca : c ≤ complexHessianOp n a z) (hcb : c ≤ complexHessianOp n b z) :
    c ≤ complexHessianOp n (smoothMax γ a b) z := by
  have heq : smoothMax γ a b = fun w ↦ smoothMaxRaw γ a b w + (-γ / 2) := by
    ext w; rw [smoothMax_eq_smoothMaxRaw_sub]; ring
  rw [heq, complexHessianOp_add_const]
  exact le_complexHessianOp_smoothMaxRaw hn hγ ha hb hPa hPb hca hcb

/-- Open-set `IsPlurisubharmonicOn` version of `Complex.le_complexHessianOp_smoothMaxRaw`. -/
theorem le_complexHessianOp_smoothMaxRaw_of_isPlurisubharmonicOn
    {n : ℕ} (hn : 1 ≤ n) {γ c : ℝ} (hγ : 0 < γ)
    {a b : EuclideanSpace ℂ (Fin n) → ℝ} {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) (ha_c2 : ContDiffOn ℝ 2 a U) (hb_c2 : ContDiffOn ℝ 2 b U)
    (ha_psh : IsPlurisubharmonicOn (fun w ↦ (a w : EReal)) U)
    (hb_psh : IsPlurisubharmonicOn (fun w ↦ (b w : EReal)) U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U)
    (hca : c ≤ complexHessianOp n a z) (hcb : c ≤ complexHessianOp n b z) :
    c ≤ complexHessianOp n (smoothMaxRaw γ a b) z :=
  le_complexHessianOp_smoothMaxRaw hn hγ
    (ha_c2.contDiffAt (hU.mem_nhds hz)) (hb_c2.contDiffAt (hU.mem_nhds hz))
    (posSemidef_leviMatrix_of_isPlurisubharmonicOn hU ha_c2 ha_psh hz)
    (posSemidef_leviMatrix_of_isPlurisubharmonicOn hU hb_c2 hb_psh hz)
    hca hcb

/-- Open-set `IsPlurisubharmonicOn` version of `Complex.le_complexHessianOp_smoothMax`. -/
theorem le_complexHessianOp_smoothMax_of_isPlurisubharmonicOn
    {n : ℕ} (hn : 1 ≤ n) {γ c : ℝ} (hγ : 0 < γ)
    {a b : EuclideanSpace ℂ (Fin n) → ℝ} {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) (ha_c2 : ContDiffOn ℝ 2 a U) (hb_c2 : ContDiffOn ℝ 2 b U)
    (ha_psh : IsPlurisubharmonicOn (fun w ↦ (a w : EReal)) U)
    (hb_psh : IsPlurisubharmonicOn (fun w ↦ (b w : EReal)) U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U)
    (hca : c ≤ complexHessianOp n a z) (hcb : c ≤ complexHessianOp n b z) :
    c ≤ complexHessianOp n (smoothMax γ a b) z :=
  le_complexHessianOp_smoothMax hn hγ
    (ha_c2.contDiffAt (hU.mem_nhds hz)) (hb_c2.contDiffAt (hU.mem_nhds hz))
    (posSemidef_leviMatrix_of_isPlurisubharmonicOn hU ha_c2 ha_psh hz)
    (posSemidef_leviMatrix_of_isPlurisubharmonicOn hU hb_c2 hb_psh hz)
    hca hcb

end SmoothMax

/-! ### Unit Ball Variations and Monge–Ampère Chain Rule -/

section BallVariation

variable {n : ℕ}

/-- The unit ball Möbius conjugation variation
`Φ_{z₁} ∘ Φ_b ∘ Φ_{-z₁}` sending `z₁` to `Φ_{z₁}(b)` and fixing `b = 0` on `closedBall 0 1`. -/
def ballVar (z₁ b z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  ballMoebius z₁ (ballMoebius b (ballMoebius (-z₁) z))

/-- Explicit unfolding of `Complex.ballVar`. -/
theorem ballVar_def (z₁ b : EuclideanSpace ℂ (Fin n)) :
    ballVar z₁ b = fun z ↦ ballMoebius z₁ (ballMoebius b (ballMoebius (-z₁) z)) := by rfl

/-- Pointwise evaluation of `Complex.ballVar`. -/
@[simp]
theorem ballVar_apply (z₁ b z : EuclideanSpace ℂ (Fin n)) :
    ballVar z₁ b z = ballMoebius z₁ (ballMoebius b (ballMoebius (-z₁) z)) := by rfl

/-- Squared modulus of the complex Jacobian determinant of `Complex.ballVar z₁ b` at `z`. -/
def ballVarDetSq (z₁ b z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  let w₁ := ballMoebius (-z₁) z
  let w₂ := ballMoebius b w₁
  (((1 - ‖z₁‖ ^ 2) / ‖1 + ⟪z₁, w₂⟫_ℂ‖ ^ 2) *
    ((1 - ‖b‖ ^ 2) / ‖1 + ⟪b, w₁⟫_ℂ‖ ^ 2) *
    ((1 - ‖-z₁‖ ^ 2) / ‖1 + ⟪-z₁, z⟫_ℂ‖ ^ 2)) ^ (n + 1)

/-- Explicit unfolding of `Complex.ballVarDetSq`. -/
theorem ballVarDetSq_def (z₁ b : EuclideanSpace ℂ (Fin n)) :
    ballVarDetSq z₁ b = fun z ↦
      let w₁ := ballMoebius (-z₁) z
      let w₂ := ballMoebius b w₁
      (((1 - ‖z₁‖ ^ 2) / ‖1 + ⟪z₁, w₂⟫_ℂ‖ ^ 2) *
        ((1 - ‖b‖ ^ 2) / ‖1 + ⟪b, w₁⟫_ℂ‖ ^ 2) *
        ((1 - ‖-z₁‖ ^ 2) / ‖1 + ⟪-z₁, z⟫_ℂ‖ ^ 2)) ^ (n + 1) := by rfl

/-- Pointwise evaluation of `Complex.ballVarDetSq`. -/
@[simp]
theorem ballVarDetSq_apply (z₁ b z : EuclideanSpace ℂ (Fin n)) :
    ballVarDetSq z₁ b z =
      let w₁ := ballMoebius (-z₁) z
      let w₂ := ballMoebius b w₁
      (((1 - ‖z₁‖ ^ 2) / ‖1 + ⟪z₁, w₂⟫_ℂ‖ ^ 2) *
        ((1 - ‖b‖ ^ 2) / ‖1 + ⟪b, w₁⟫_ℂ‖ ^ 2) *
        ((1 - ‖z₁‖ ^ 2) / ‖1 - ⟪z₁, z⟫_ℂ‖ ^ 2)) ^ (n + 1) := by
  simp [ballVarDetSq_def, sub_eq_add_neg]

/-- At `b = 0`, `ballVar z₁ 0` is the identity on `closedBall 0 1` whenever `z₁ ∈ ball 0 1`. -/
theorem ballVar_zero {z₁ z : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ballVar z₁ 0 z = z := by
  rw [ballVar_apply, ballMoebius_zero_left, ballMoebius_apply_neg_apply hz₁ hz]

/-- At `z₁ = 0`, `ballVar 0 b` reduces to `ballMoebius b`. -/
theorem ballVar_zero_left {b z : EuclideanSpace ℂ (Fin n)}
    (_hz : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ballVar 0 b z = ballMoebius b z := by
  simp [ballVar_apply]

/-- For `z₁, b ∈ ball 0 1`, `ballVar z₁ b` maps `ball 0 1` into `ball 0 1`. -/
theorem mapsTo_ballVar_ball {z₁ b : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    MapsTo (ballVar z₁ b) (ball (0 : EuclideanSpace ℂ (Fin n)) 1)
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have hnz₁ : -z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    simpa only [mem_ball_zero_iff, norm_neg] using hz₁
  exact (mapsTo_ballMoebius_ball hz₁).comp
    ((mapsTo_ballMoebius_ball hb).comp (mapsTo_ballMoebius_ball hnz₁))

/-- For `z₁, b ∈ ball 0 1`, `ballVar z₁ b` maps `closedBall 0 1` into `closedBall 0 1`. -/
theorem mapsTo_ballVar_closedBall {z₁ b : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    MapsTo (ballVar z₁ b) (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1)
      (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have hnz₁ : -z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    simpa only [mem_ball_zero_iff, norm_neg] using hz₁
  exact (mapsTo_ballMoebius_closedBall hz₁).comp
    ((mapsTo_ballMoebius_closedBall hb).comp (mapsTo_ballMoebius_closedBall hnz₁))

/-- For `z₁, b ∈ ball 0 1`, `ballVar z₁ b` maps `sphere 0 1` into `sphere 0 1`. -/
theorem mapsTo_ballVar_sphere {z₁ b : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    MapsTo (ballVar z₁ b) (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
      (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have hnz₁ : -z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    simpa only [mem_ball_zero_iff, norm_neg] using hz₁
  exact (mapsTo_ballMoebius_sphere hz₁).comp
    ((mapsTo_ballMoebius_sphere hb).comp (mapsTo_ballMoebius_sphere hnz₁))

/-- Nonnegativity of `ballVarDetSq` whenever `‖z₁‖ ≤ 1` and `‖b‖ ≤ 1`. -/
theorem ballVarDetSq_nonneg {z₁ b z : EuclideanSpace ℂ (Fin n)}
    (hz₁ : ‖z₁‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    0 ≤ ballVarDetSq z₁ b z := by
  rw [ballVarDetSq_apply]
  have h1z₁ : 0 ≤ 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
  have h1b : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  positivity

private lemma one_add_inner_ballMoebius_neg {z₁ z : EuclideanSpace ℂ (Fin n)}
    (hz₁ : ‖z₁‖ < 1) (hd : 1 + ⟪-z₁, z⟫_ℂ ≠ 0) :
    1 + ⟪z₁, ballMoebius (-z₁) z⟫_ℂ =
      ((1 - ‖z₁‖ ^ 2 : ℝ) : ℂ) / (1 + ⟪-z₁, z⟫_ℂ) := by
  have h1a : 0 < 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
  set s : ℝ := Real.sqrt (1 - ‖z₁‖ ^ 2)
  have hs1 : (1 : ℂ) + (s : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [Real.sqrt_nonneg (1 - ‖z₁‖ ^ 2)] : (0 : ℝ) < 1 + s).ne'
  have hs2 : (s : ℂ) ^ 2 = (1 : ℂ) - ((‖z₁‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt h1a.le
  rw [ballMoebius_apply (-z₁)]
  dsimp only
  rw [norm_neg]
  change 1 + ⟪z₁, (1 + ⟪-z₁, z⟫_ℂ)⁻¹ •
      (-z₁ + (s : ℂ) • z + (((1 + s)⁻¹ : ℝ) : ℂ) • (⟪-z₁, z⟫_ℂ • (-z₁)))⟫_ℂ =
    ((1 - ‖z₁‖ ^ 2 : ℝ) : ℂ) / (1 + ⟪-z₁, z⟫_ℂ)
  have hinner : ⟪z₁, -z₁⟫_ℂ = -((‖z₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_neg_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [inner_smul_right, inner_add_right, inner_add_right, hinner,
    inner_smul_right, inner_smul_right, inner_smul_right, hinner]
  have hiz : ⟪z₁, z⟫_ℂ = -⟪-z₁, z⟫_ℂ := by rw [inner_neg_left, neg_neg]
  rw [hiz, Complex.ofReal_sub, Complex.ofReal_one,
    show ((‖z₁‖ ^ 2 : ℝ) : ℂ) = 1 - (s : ℂ) ^ 2 by rw [hs2]; ring]
  push_cast
  field_simp [hd, hs1]
  ring

/-- At `b = 0`, `ballVarDetSq z₁ 0 z = 1` whenever `‖z₁‖ < 1` and `1 + ⟪-z₁, z⟫_ℂ ≠ 0`. -/
theorem ballVarDetSq_zero {z₁ z : EuclideanSpace ℂ (Fin n)}
    (hz₁ : ‖z₁‖ < 1) (hd : 1 + ⟪-z₁, z⟫_ℂ ≠ 0) :
    ballVarDetSq z₁ 0 z = 1 := by
  have hden := one_add_inner_ballMoebius_neg hz₁ hd
  have h1a : 0 < 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
  have hnorm_den : ‖1 + ⟪z₁, ballMoebius (-z₁) z⟫_ℂ‖ ^ 2 =
      (1 - ‖z₁‖ ^ 2) ^ 2 / ‖1 + ⟪-z₁, z⟫_ℂ‖ ^ 2 := by
    rw [hden, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg h1a.le]
  rw [ballVarDetSq_def]
  dsimp only
  rw [ballMoebius_zero_left, hnorm_den]
  have hnd : ‖1 + ⟪-z₁, z⟫_ℂ‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hfac : ((1 - ‖z₁‖ ^ 2) / ((1 - ‖z₁‖ ^ 2) ^ 2 / ‖1 + ⟪-z₁, z⟫_ℂ‖ ^ 2)) *
      ((1 - ‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 2) /
        ‖1 + ⟪(0 : EuclideanSpace ℂ (Fin n)), ballMoebius (-z₁) z⟫_ℂ‖ ^ 2) *
      ((1 - ‖-z₁‖ ^ 2) / ‖1 + ⟪-z₁, z⟫_ℂ‖ ^ 2) = 1 := by
    rw [norm_zero, zero_pow two_ne_zero, sub_zero, inner_zero_left, add_zero, norm_one,
      one_pow, div_one, norm_neg]
    field_simp [h1a.ne', hnd]
  rw [hfac, one_pow]

/-- Complex smoothness (`ContDiffAt ℂ ⊤`) of `ballVar z₁ b` on `ball 0 1`. -/
theorem contDiffAt_ballVar {z₁ b z : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ContDiffAt ℂ ⊤ (ballVar z₁ b) z := by
  have hnz₁ : -z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    simpa only [mem_ball_zero_iff, norm_neg] using hz₁
  have hw₁ : ballMoebius (-z₁) z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    mapsTo_ballMoebius_ball hnz₁ hz
  have hw₂ : ballMoebius b (ballMoebius (-z₁) z) ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    mapsTo_ballMoebius_ball hb hw₁
  rw [mem_ball_zero_iff] at hz₁ hb hz hnz₁ hw₁ hw₂
  have hd1 : 1 + ⟪-z₁, z⟫_ℂ ≠ 0 :=
    one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hnz₁ hz.le
  have hd2 : 1 + ⟪b, ballMoebius (-z₁) z⟫_ℂ ≠ 0 :=
    one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hb hw₁.le
  have hd3 : 1 + ⟪z₁, ballMoebius b (ballMoebius (-z₁) z)⟫_ℂ ≠ 0 :=
    one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hz₁ hw₂.le
  rw [ballVar_def]
  exact ((contDiffAt_ballMoebius hz₁ hd3).comp _ (contDiffAt_ballMoebius hb hd2)).comp z
    (contDiffAt_ballMoebius hnz₁ hd1)

/-- Squared modulus of the complex Jacobian determinant of `ballVar z₁ b` at `z ∈ ball 0 1`. -/
theorem normSq_fderiv_ballVar_det {z₁ b z : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Complex.normSq (fderiv ℂ (ballVar z₁ b) z).det = ballVarDetSq z₁ b z := by
  have hnz₁ : -z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    simpa only [mem_ball_zero_iff, norm_neg] using hz₁
  let w₁ := ballMoebius (-z₁) z
  let w₂ := ballMoebius b w₁
  have hw₁ : w₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    mapsTo_ballMoebius_ball hnz₁ hz
  have hw₂ : w₂ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    mapsTo_ballMoebius_ball hb hw₁
  have hz₁' : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hb' : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnz₁' : ‖-z₁‖ < 1 := mem_ball_zero_iff.mp hnz₁
  have hw₁' : ‖w₁‖ < 1 := mem_ball_zero_iff.mp hw₁
  have hw₂' : ‖w₂‖ < 1 := mem_ball_zero_iff.mp hw₂
  have hd1 : 1 + ⟪-z₁, z⟫_ℂ ≠ 0 :=
    one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hnz₁' hz'.le
  have hd2 : 1 + ⟪b, w₁⟫_ℂ ≠ 0 :=
    one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hb' hw₁'.le
  have hd3 : 1 + ⟪z₁, w₂⟫_ℂ ≠ 0 :=
    one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hz₁' hw₂'.le
  have h1 : DifferentiableAt ℂ (ballMoebius (-z₁)) z :=
    (contDiffAt_ballMoebius hnz₁' hd1).differentiableAt (by simp)
  have h2 : DifferentiableAt ℂ (ballMoebius b) w₁ :=
    (contDiffAt_ballMoebius hb' hd2).differentiableAt (by simp)
  have h3 : DifferentiableAt ℂ (ballMoebius z₁) w₂ :=
    (contDiffAt_ballMoebius hz₁' hd3).differentiableAt (by simp)
  have hfd : fderiv ℂ (ballVar z₁ b) z =
      (fderiv ℂ (ballMoebius z₁) w₂).comp
        ((fderiv ℂ (ballMoebius b) w₁).comp (fderiv ℂ (ballMoebius (-z₁)) z)) := by
    rw [ballVar_def]
    change fderiv ℂ (ballMoebius z₁ ∘ (ballMoebius b ∘ ballMoebius (-z₁))) z = _
    rw [fderiv_comp z h3 (h2.comp z h1), fderiv_comp z h2 h1]
    rfl
  have hdet : (fderiv ℂ (ballVar z₁ b) z).det =
      (fderiv ℂ (ballMoebius z₁) w₂).det *
        (fderiv ℂ (ballMoebius b) w₁).det * (fderiv ℂ (ballMoebius (-z₁)) z).det := by
    rw [hfd]
    change LinearMap.det ((fderiv ℂ (ballMoebius z₁) w₂).toLinearMap.comp
      ((fderiv ℂ (ballMoebius b) w₁).toLinearMap.comp
        (fderiv ℂ (ballMoebius (-z₁)) z).toLinearMap)) = _
    rw [LinearMap.det_comp, LinearMap.det_comp]
    change (fderiv ℂ (ballMoebius z₁) w₂).det *
        ((fderiv ℂ (ballMoebius b) w₁).det * (fderiv ℂ (ballMoebius (-z₁)) z).det) = _
    ring
  rw [hdet, map_mul, map_mul, normSq_fderiv_ballMoebius_det hz₁ hd3,
    normSq_fderiv_ballMoebius_det hb hd2, normSq_fderiv_ballMoebius_det hnz₁ hd1,
    ← mul_pow, ← mul_pow, ballVarDetSq_def]

/-- **Complex Monge–Ampère chain rule for `ballVar`**: for `z₁, b, z ∈ ball 0 1` and
`v` of class `C²` at `ballVar z₁ b z`,
`H_n[v ∘ ballVar z₁ b](z) = ballVarDetSq z₁ b z * H_n[v](ballVar z₁ b z)`. -/
theorem complexHessianOp_comp_ballVar {z₁ b z : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hb : b ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {v : EuclideanSpace ℂ (Fin n) → ℝ} (hv : ContDiffAt ℝ 2 v (ballVar z₁ b z)) :
    complexHessianOp n (fun w ↦ v (ballVar z₁ b w)) z =
      ballVarDetSq z₁ b z * complexHessianOp n v (ballVar z₁ b z) := by
  have hcd : ContDiffAt ℂ 2 (ballVar z₁ b) z :=
    (contDiffAt_ballVar hz₁ hb hz).of_le (by simp)
  rw [complexHessianOp_comp_contDiffAt hv hcd, normSq_fderiv_ballVar_det hz₁ hb hz]

end BallVariation

/-! ### Joint Smoothness and Parametric Mean-Value Bounds -/

section UniformBounds

private lemma contDiffAt_ballMoebius_prod {n : ℕ} {a z : EuclideanSpace ℂ (Fin n)}
    (ha : ‖a‖ < 1) (hd : 1 + ⟪a, z⟫_ℂ ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      ballMoebius p.1 p.2) (a, z) := by
  have h1a : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
  have hp1 : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      p.1) (a, z) := contDiff_fst.contDiffAt
  have hp2 : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      p.2) (a, z) := contDiff_snd.contDiffAt
  have hnorm_sq : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      ‖p.1‖ ^ 2) (a, z) :=
    ((contDiff_norm_sq ℂ).comp contDiff_fst).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      Real.sqrt (1 - ‖p.1‖ ^ 2)) (a, z) :=
    (Real.contDiffAt_sqrt h1a).comp (a, z) (contDiffAt_const.sub hnorm_sq)
  have hs_C : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      (Real.sqrt (1 - ‖p.1‖ ^ 2) : ℂ)) (a, z) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (a, z) hs
  have hs1 : 1 + Real.sqrt (1 - ‖a‖ ^ 2) ≠ 0 := by
    linarith [Real.sqrt_nonneg (1 - ‖a‖ ^ 2)]
  have hc_R : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      (1 + Real.sqrt (1 - ‖p.1‖ ^ 2))⁻¹) (a, z) :=
    (contDiffAt_const.add hs).inv hs1
  have hc_C : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      (((1 + Real.sqrt (1 - ‖p.1‖ ^ 2))⁻¹ : ℝ) : ℂ)) (a, z) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (a, z) hc_R
  have hinner : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      ⟪p.1, p.2⟫_ℂ) (a, z) :=
    (contDiff_fst.inner ℂ contDiff_snd).contDiffAt
  have hden : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      (1 + ⟪p.1, p.2⟫_ℂ)⁻¹) (a, z) :=
    (contDiffAt_const.add hinner).inv hd
  have hnum : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      p.1 + (Real.sqrt (1 - ‖p.1‖ ^ 2) : ℂ) • p.2 +
        (((1 + Real.sqrt (1 - ‖p.1‖ ^ 2))⁻¹ : ℝ) : ℂ) • (⟪p.1, p.2⟫_ℂ • p.1)) (a, z) :=
    (hp1.add (hs_C.smul hp2)).add (hc_C.smul (hinner.smul hp1))
  exact (hden.smul hnum).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
    dsimp only
    rw [ballMoebius_apply]
    dsimp only
    rfl)

private lemma norm_one_add_inner_ge {n : ℕ} (a z : EuclideanSpace ℂ (Fin n)) :
    1 - ‖a‖ * ‖z‖ ≤ ‖1 + ⟪a, z⟫_ℂ‖ := by
  have hcs : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  have hrev : ‖(1 : ℂ)‖ - ‖⟪a, z⟫_ℂ‖ ≤ ‖(1 : ℂ) + ⟪a, z⟫_ℂ‖ := by
    simpa [sub_eq_add_neg] using norm_sub_le_norm_add (1 : ℂ) (⟪a, z⟫_ℂ)
  rw [norm_one] at hrev
  linarith

private lemma ballMoebius_norm_sq_sub_one_le {n : ℕ} {a z : EuclideanSpace ℂ (Fin n)}
    {M D : ℝ} (ha : ‖a‖ < 1) (hd : 1 + ⟪a, z⟫_ℂ ≠ 0)
    (hD_pos : 0 < D) (hD_le : D ≤ ‖1 + ⟪a, z⟫_ℂ‖)
    (hM_nn : 0 ≤ M) (hz_le : ‖z‖ ^ 2 - 1 ≤ M) :
    ‖ballMoebius a z‖ ^ 2 - 1 ≤ M / D ^ 2 := by
  have hid := one_sub_norm_sq_ballMoebius ha hd
  have heq : ‖ballMoebius a z‖ ^ 2 - 1 =
      (1 - ‖a‖ ^ 2) * (‖z‖ ^ 2 - 1) / ‖1 + ⟪a, z⟫_ℂ‖ ^ 2 := by
    have hid' : 1 - ‖ballMoebius a z‖ ^ 2 =
        -((1 - ‖a‖ ^ 2) * (‖z‖ ^ 2 - 1) / ‖1 + ⟪a, z⟫_ℂ‖ ^ 2) := by
      rw [hid]; ring
    linarith
  rw [heq]
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hnum : (1 - ‖a‖ ^ 2) * (‖z‖ ^ 2 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by nlinarith [norm_nonneg a])
        (by nlinarith [norm_nonneg z])
    exact (div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)).trans (by positivity)
  · have hnum1 : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    have hnum2 : 0 ≤ ‖z‖ ^ 2 - 1 := by nlinarith [norm_nonneg z]
    have hnum_le : (1 - ‖a‖ ^ 2) * (‖z‖ ^ 2 - 1) ≤ 1 * M :=
      mul_le_mul hnum1 hz_le hnum2 zero_le_one
    rw [one_mul] at hnum_le
    have hden_ge : D ^ 2 ≤ ‖1 + ⟪a, z⟫_ℂ‖ ^ 2 :=
      pow_le_pow_left₀ hD_pos.le hD_le 2
    exact div_le_div₀ hM_nn hnum_le (sq_pos_of_pos hD_pos) hden_ge

/-- Joint `C^∞` smoothness and positivity of `ballVar` and `ballVarDetSq` on an open product
neighborhood of `closedBall 0 R₁ × {0} × closedBall 0 1`. -/
theorem contDiffOn_ballVar_and_ballVarDetSq {n : ℕ} {R₁ : ℝ}
    (hR₀ : 0 ≤ R₁) (hR₁ : R₁ < 1) :
    ∃ r₁ δ₁ r_out : ℝ, R₁ < r₁ ∧ r₁ < 1 ∧ 0 < δ₁ ∧ δ₁ < 1 ∧ 1 < r_out ∧
      let W := ball (0 : EuclideanSpace ℂ (Fin n)) r₁ ×ˢ
        ball (0 : EuclideanSpace ℂ (Fin n)) δ₁ ×ˢ
        ball (0 : EuclideanSpace ℂ (Fin n)) r_out
      ContDiffOn ℝ ∞ (fun p ↦ ballVar p.1 p.2.1 p.2.2) W ∧
      ContDiffOn ℝ ∞ (fun p ↦ ballVarDetSq p.1 p.2.1 p.2.2) W ∧
      (∀ p ∈ W, 0 < ballVarDetSq p.1 p.2.1 p.2.2) := by
  let r₁ : ℝ := (R₁ + 1) / 2
  let d₁ : ℝ := (1 - r₁) / 2
  let B : ℝ := 1 + d₁
  let δ₁ : ℝ := 1 / 4
  let ε_sq : ℝ := (B ^ 2 - 1) * d₁ ^ 2 / 8
  let r_out : ℝ := min B (Real.sqrt (1 + ε_sq))
  have hr₁_gt : R₁ < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
  have hr₁_ge : 1 / 2 ≤ r₁ := by dsimp [r₁]; linarith
  have hd₁_pos : 0 < d₁ := by dsimp [d₁]; linarith
  have hd₁_le : d₁ ≤ 1 / 4 := by dsimp [d₁]; linarith
  have hB_gt : 1 < B := by dsimp [B]; linarith
  have hB_le : B ≤ 5 / 4 := by dsimp [B]; linarith
  have hε_pos : 0 < ε_sq := by
    have hB2 : 0 < B ^ 2 - 1 := by nlinarith
    have hd2 : 0 < d₁ ^ 2 := sq_pos_of_pos hd₁_pos
    dsimp [ε_sq]
    positivity
  have hrout_gt : 1 < r_out :=
    lt_min hB_gt ((Real.lt_sqrt (by linarith)).2 (by linarith))
  have hrout_le_B : r_out ≤ B := min_le_left _ _
  have hrout_sq_le : r_out ^ 2 ≤ 1 + ε_sq := by
    have h1 : r_out ≤ Real.sqrt (1 + ε_sq) := min_le_right _ _
    have hnn : 0 ≤ r_out := by linarith
    calc r_out ^ 2 ≤ (Real.sqrt (1 + ε_sq)) ^ 2 := pow_le_pow_left₀ hnn h1 2
      _ = 1 + ε_sq := Real.sq_sqrt (by linarith)
  have hr₁B : d₁ < 1 - r₁ * B := by
    have : 1 - r₁ * B - d₁ = d₁ * (1 - r₁) := by dsimp [B, d₁]; ring
    nlinarith
  have hδ₁B : 1 / 2 < 1 - δ₁ * B := by dsimp [δ₁]; nlinarith
  refine ⟨r₁, δ₁, r_out, hr₁_gt, hr₁_lt, by norm_num, by norm_num, hrout_gt, ?_⟩
  dsimp only
  let W := ball (0 : EuclideanSpace ℂ (Fin n)) r₁ ×ˢ
    ball (0 : EuclideanSpace ℂ (Fin n)) δ₁ ×ˢ
    ball (0 : EuclideanSpace ℂ (Fin n)) r_out
  have hW_mem : ∀ p ∈ W,
      let z₁ := p.1
      let b := p.2.1
      let z := p.2.2
      let w₁ := ballMoebius (-z₁) z
      let w₂ := ballMoebius b w₁
      ‖z₁‖ < r₁ ∧ ‖b‖ < δ₁ ∧ ‖z‖ < r_out ∧
      1 + ⟪-z₁, z⟫_ℂ ≠ 0 ∧ ‖w₁‖ < B ∧
      1 + ⟪b, w₁⟫_ℂ ≠ 0 ∧ ‖w₂‖ < B ∧
      1 + ⟪z₁, w₂⟫_ℂ ≠ 0 := by
    intro p hp
    rcases hp with ⟨hz₁_m, hb_m, hz_m⟩
    rw [mem_ball_zero_iff] at hz₁_m hb_m hz_m
    let z₁ := p.1
    let b := p.2.1
    let z := p.2.2
    let w₁ := ballMoebius (-z₁) z
    let w₂ := ballMoebius b w₁
    have hden1_ge : d₁ < ‖1 + ⟪-z₁, z⟫_ℂ‖ := by
      have h1 := norm_one_add_inner_ge (-z₁) z
      rw [norm_neg] at h1
      have hmul : ‖z₁‖ * ‖z‖ ≤ r₁ * B :=
        mul_le_mul hz₁_m.le (hz_m.le.trans hrout_le_B) (norm_nonneg z) (by linarith)
      calc d₁ < 1 - r₁ * B := hr₁B
        _ ≤ 1 - ‖z₁‖ * ‖z‖ := by linarith [hmul]
        _ ≤ ‖1 + ⟪-z₁, z⟫_ℂ‖ := h1
    have hd1 : 1 + ⟪-z₁, z⟫_ℂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hnz₁ : ‖-z₁‖ < 1 := by rw [norm_neg]; exact hz₁_m.trans hr₁_lt
    have hw₁_sq : ‖w₁‖ ^ 2 - 1 ≤ (B ^ 2 - 1) / 8 := by
      have hz_sq : ‖z‖ ^ 2 - 1 ≤ ε_sq := by
        have : ‖z‖ ^ 2 ≤ r_out ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_m.le 2
        linarith
      have hle := ballMoebius_norm_sq_sub_one_le hnz₁ hd1 hd₁_pos hden1_ge.le hε_pos.le hz_sq
      have hε_eq : ε_sq / d₁ ^ 2 = (B ^ 2 - 1) / 8 := by
        dsimp [ε_sq]
        field_simp [hd₁_pos.ne']
      exact hle.trans_eq hε_eq
    have hw₁_B : ‖w₁‖ < B := by
      have hB2 : 0 < B ^ 2 - 1 := by nlinarith
      have hsq : ‖w₁‖ ^ 2 < B ^ 2 := by linarith
      nlinarith [norm_nonneg w₁]
    have hden2_ge : 1 / 2 < ‖1 + ⟪b, w₁⟫_ℂ‖ := by
      have h1 := norm_one_add_inner_ge b w₁
      have hmul : ‖b‖ * ‖w₁‖ ≤ δ₁ * B :=
        mul_le_mul hb_m.le hw₁_B.le (norm_nonneg w₁) (by norm_num [δ₁])
      calc 1 / 2 < 1 - δ₁ * B := hδ₁B
        _ ≤ 1 - ‖b‖ * ‖w₁‖ := by linarith [hmul]
        _ ≤ ‖1 + ⟪b, w₁⟫_ℂ‖ := h1
    have hd2 : 1 + ⟪b, w₁⟫_ℂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hb_lt1 : ‖b‖ < 1 := hb_m.trans (by norm_num [δ₁])
    have hw₂_sq : ‖w₂‖ ^ 2 - 1 ≤ (B ^ 2 - 1) / 2 := by
      have hB2 : 0 ≤ (B ^ 2 - 1) / 8 := by nlinarith
      have hle := ballMoebius_norm_sq_sub_one_le hb_lt1 hd2 (by norm_num) hden2_ge.le hB2 hw₁_sq
      have hdiv : ((B ^ 2 - 1) / 8) / (1 / 2 : ℝ) ^ 2 = (B ^ 2 - 1) / 2 := by ring
      exact hle.trans_eq hdiv
    have hw₂_B : ‖w₂‖ < B := by
      have hB2 : 0 < B ^ 2 - 1 := by nlinarith
      have hsq : ‖w₂‖ ^ 2 < B ^ 2 := by linarith
      nlinarith [norm_nonneg w₂]
    have hden3_ge : d₁ < ‖1 + ⟪z₁, w₂⟫_ℂ‖ := by
      have h1 := norm_one_add_inner_ge z₁ w₂
      have hmul : ‖z₁‖ * ‖w₂‖ ≤ r₁ * B :=
        mul_le_mul hz₁_m.le hw₂_B.le (norm_nonneg w₂) (by linarith)
      calc d₁ < 1 - r₁ * B := hr₁B
        _ ≤ 1 - ‖z₁‖ * ‖w₂‖ := by linarith [hmul]
        _ ≤ ‖1 + ⟪z₁, w₂⟫_ℂ‖ := h1
    have hd3 : 1 + ⟪z₁, w₂⟫_ℂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact ⟨hz₁_m, hb_m, hz_m, hd1, hw₁_B, hd2, hw₂_B, hd3⟩
  let E := EuclideanSpace ℂ (Fin n)
  have hw₁_cd : ∀ p ∈ W, ContDiffAt ℝ ∞ (fun q : E × E × E ↦ ballMoebius (-q.1) q.2.2) p := by
    intro p hp
    obtain ⟨hz₁_m, _, _, hd1, _⟩ := hW_mem p hp
    have hnz₁ : ‖-p.1‖ < 1 := by rw [norm_neg]; exact hz₁_m.trans hr₁_lt
    have harg : ContDiff ℝ ∞ (fun q : E × E × E ↦ (-q.1, q.2.2)) :=
      (contDiff_fst.neg).prodMk (contDiff_snd.comp contDiff_snd)
    exact (contDiffAt_ballMoebius_prod hnz₁ hd1).comp p harg.contDiffAt
  have hw₂_cd : ∀ p ∈ W, ContDiffAt ℝ ∞
      (fun q : E × E × E ↦ ballMoebius q.2.1 (ballMoebius (-q.1) q.2.2)) p := by
    intro p hp
    obtain ⟨_, hb_m, _, _, _, hd2, _⟩ := hW_mem p hp
    have hb1 : ‖p.2.1‖ < 1 := hb_m.trans (by norm_num [δ₁])
    have harg : ContDiffAt ℝ ∞ (fun q : E × E × E ↦
        (q.2.1, ballMoebius (-q.1) q.2.2)) p :=
      (contDiff_fst.comp contDiff_snd).contDiffAt.prodMk (hw₁_cd p hp)
    exact (contDiffAt_ballMoebius_prod hb1 hd2).comp p harg
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨hz₁_m, _, _, _, _, _, _, hd3⟩ := hW_mem p hp
    have harg : ContDiffAt ℝ ∞ (fun q : E × E × E ↦
        (q.1, ballMoebius q.2.1 (ballMoebius (-q.1) q.2.2))) p :=
      contDiff_fst.contDiffAt.prodMk (hw₂_cd p hp)
    have hcd := (contDiffAt_ballMoebius_prod (hz₁_m.trans hr₁_lt) hd3).comp p harg
    exact hcd.contDiffWithinAt
  · obtain ⟨_, _, _, hd1, _, hd2, _, hd3⟩ := hW_mem p hp
    have hfac : ∀ {f g : E × E × E → E},
        ContDiffAt ℝ ∞ f p → ContDiffAt ℝ ∞ g p → 1 + ⟪f p, g p⟫_ℂ ≠ 0 →
        ContDiffAt ℝ ∞ (fun q ↦ (1 - ‖f q‖ ^ 2) / ‖1 + ⟪f q, g q⟫_ℂ‖ ^ 2) p := by
      intro f g hf hg hfg
      have hnum : ContDiffAt ℝ ∞ (fun q ↦ 1 - ‖f q‖ ^ 2) p :=
        contDiffAt_const.sub ((contDiff_norm_sq ℂ).contDiffAt.comp p hf)
      have hin : ContDiffAt ℝ ∞ (fun q ↦ ⟪f q, g q⟫_ℂ) p :=
        (contDiff_fst.inner ℂ contDiff_snd).contDiffAt.comp p (hf.prodMk hg)
      have hden : ContDiffAt ℝ ∞ (fun q ↦ ‖1 + ⟪f q, g q⟫_ℂ‖ ^ 2) p :=
        (contDiff_norm_sq ℂ).contDiffAt.comp _ (contDiffAt_const.add hin)
      have hden_ne : ‖1 + ⟪f p, g p⟫_ℂ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hfg)
      exact hnum.div hden hden_ne
    have hf1 := hfac contDiff_fst.contDiffAt (hw₂_cd p hp) hd3
    have hf2 := hfac (contDiff_fst.comp contDiff_snd).contDiffAt (hw₁_cd p hp) hd2
    have hf3 := hfac contDiff_fst.neg.contDiffAt
      (contDiff_snd.comp contDiff_snd).contDiffAt hd1
    have hdet_cd : ContDiffAt ℝ ∞ (fun q : E × E × E ↦ ballVarDetSq q.1 q.2.1 q.2.2) p := by
      change ContDiffAt ℝ ∞ (fun q : E × E × E ↦
        (((1 - ‖q.1‖ ^ 2) / ‖1 + ⟪q.1, ballMoebius q.2.1 (ballMoebius (-q.1) q.2.2)⟫_ℂ‖ ^ 2) *
          ((1 - ‖q.2.1‖ ^ 2) / ‖1 + ⟪q.2.1, ballMoebius (-q.1) q.2.2⟫_ℂ‖ ^ 2) *
          ((1 - ‖-q.1‖ ^ 2) / ‖1 + ⟪-q.1, q.2.2⟫_ℂ‖ ^ 2)) ^ (n + 1)) p
      exact ((hf1.mul hf2).mul hf3).pow (n + 1)
    exact hdet_cd.contDiffWithinAt
  · obtain ⟨hz₁_m, hb_m, _, hd1, _, hd2, _, hd3⟩ := hW_mem p hp
    have h1a : 0 < 1 - ‖p.1‖ ^ 2 := by
      have : ‖p.1‖ < 1 := hz₁_m.trans hr₁_lt
      nlinarith [norm_nonneg p.1]
    have h1na : 0 < 1 - ‖-p.1‖ ^ 2 := by rw [norm_neg]; exact h1a
    have h1b : 0 < 1 - ‖p.2.1‖ ^ 2 := by
      have : ‖p.2.1‖ < 1 := hb_m.trans (by norm_num [δ₁])
      nlinarith [norm_nonneg p.2.1]
    have hden1 : 0 < ‖1 + ⟪-p.1, p.2.2⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd1)
    have hden2 : 0 < ‖1 + ⟪p.2.1, ballMoebius (-p.1) p.2.2⟫_ℂ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hd2)
    have hden3 : 0 < ‖1 + ⟪p.1, ballMoebius p.2.1 (ballMoebius (-p.1) p.2.2)⟫_ℂ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hd3)
    rw [ballVarDetSq_def]
    dsimp only
    positivity

private lemma norm_inr_le_one (P F : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖ContinuousLinearMap.inr ℝ P F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp

/-- First-order parametric mean-value bound: if `H : P × F → G` is `C¹` on an open neighborhood
`W` of `K ×ˢ closedBall 0 δ` with `K` compact and `F` finite-dimensional, then
`‖H (p, b) - H (p, 0)‖ ≤ L * ‖b‖` uniformly on `K ×ˢ closedBall 0 δ`. -/
theorem norm_sub_zero_le_of_contDiffOn
    {P F G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set P} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    {W : Set (P × F)} (hW : IsOpen W) (hKW : K ×ˢ closedBall (0 : F) δ ⊆ W)
    {H : P × F → G} (hH : ContDiffOn ℝ 1 H W) :
    ∃ L ≥ 0, ∀ p ∈ K, ∀ b ∈ closedBall (0 : F) δ, ‖H (p, b) - H (p, 0)‖ ≤ L * ‖b‖ := by
  by_cases hKne : K.Nonempty
  · have hC_comp : IsCompact (K ×ˢ closedBall (0 : F) δ) :=
      hK.prod (isCompact_closedBall (0 : F) δ)
    have h0_mem : (0 : F) ∈ closedBall (0 : F) δ := mem_closedBall_self hδ.le
    obtain ⟨p₀, hp₀⟩ := hKne
    have hC_ne : (K ×ˢ closedBall (0 : F) δ).Nonempty := ⟨(p₀, 0), hp₀, h0_mem⟩
    have hfd_cont : ContinuousOn (fun q : P × F ↦ ‖fderiv ℝ H q‖) (K ×ˢ closedBall (0 : F) δ) :=
      (hH.continuousOn_fderiv_of_isOpen hW le_rfl).norm.mono hKW
    obtain ⟨q_max, _, hq_max⟩ := hC_comp.exists_isMaxOn hC_ne hfd_cont
    refine ⟨‖fderiv ℝ H q_max‖, norm_nonneg _, fun p hp b hb ↦ ?_⟩
    let f : F → G := fun w ↦ H (p, w)
    have hf_diff : ∀ w ∈ closedBall (0 : F) δ, DifferentiableAt ℝ f w := fun w hw ↦ by
      have hHat : DifferentiableAt ℝ H (p, w) :=
        ((hH.contDiffAt (hW.mem_nhds (hKW ⟨hp, hw⟩))).differentiableAt one_ne_zero)
      exact hHat.comp w ((differentiableAt_const p).prodMk differentiableAt_id)
    have hf_bd : ∀ w ∈ closedBall (0 : F) δ, ‖fderiv ℝ f w‖ ≤ ‖fderiv ℝ H q_max‖ := by
      intro w hw
      have hHat : HasFDerivAt H (fderiv ℝ H (p, w)) (p, w) :=
        (((hH.contDiffAt (hW.mem_nhds (hKW ⟨hp, hw⟩))).differentiableAt
          one_ne_zero)).hasFDerivAt
      have harg : HasFDerivAt (fun x : F ↦ (p, x)) (ContinuousLinearMap.inr ℝ P F) w :=
        (hasFDerivAt_const p w).prodMk (hasFDerivAt_id w)
      have hcomp := hHat.comp w harg
      change ‖fderiv ℝ (H ∘ Prod.mk p) w‖ ≤ ‖fderiv ℝ H q_max‖
      rw [hcomp.fderiv]
      calc ‖(fderiv ℝ H (p, w)).comp (ContinuousLinearMap.inr ℝ P F)‖
          ≤ ‖fderiv ℝ H (p, w)‖ * ‖ContinuousLinearMap.inr ℝ P F‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ H (p, w)‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_inr_le_one P F) (norm_nonneg _)
        _ = ‖fderiv ℝ H (p, w)‖ := mul_one _
        _ ≤ ‖fderiv ℝ H q_max‖ := hq_max ⟨hp, hw⟩
    have hmvt := (convex_closedBall (0 : F) δ).norm_image_sub_le_of_norm_fderiv_le
      hf_diff hf_bd h0_mem hb
    simpa only [f, sub_zero] using hmvt
  · refine ⟨0, le_rfl, fun p hp ↦ (hKne ⟨p, hp⟩).elim⟩

/-- Second-order parametric symmetric difference bound: if `H : P × F → G` is `C²` on an open
neighborhood `W` of `K ×ˢ closedBall 0 δ` with `K` compact and `F` finite-dimensional, then
`‖H (p, b) + H (p, -b) - (2 : ℝ) • H (p, 0)‖ ≤ C * ‖b‖ ^ 2` uniformly on
`K ×ˢ closedBall 0 δ`. -/
theorem norm_add_neg_sub_two_smul_le_of_contDiffOn
    {P F G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set P} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    {W : Set (P × F)} (hW : IsOpen W) (hKW : K ×ˢ closedBall (0 : F) δ ⊆ W)
    {H : P × F → G} (hH : ContDiffOn ℝ 2 H W) :
    ∃ C ≥ 0, ∀ p ∈ K, ∀ b ∈ closedBall (0 : F) δ,
      ‖H (p, b) + H (p, -b) - (2 : ℝ) • H (p, 0)‖ ≤ C * ‖b‖ ^ 2 := by
  by_cases hKne : K.Nonempty
  · have hC_comp : IsCompact (K ×ˢ closedBall (0 : F) δ) :=
      hK.prod (isCompact_closedBall (0 : F) δ)
    have h0_mem : (0 : F) ∈ closedBall (0 : F) δ := mem_closedBall_self hδ.le
    obtain ⟨p₀, hp₀⟩ := hKne
    have hC_ne : (K ×ˢ closedBall (0 : F) δ).Nonempty := ⟨(p₀, 0), hp₀, h0_mem⟩
    let D₂H : P × F → F →L[ℝ] G :=
      fun q ↦ (fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ P F)
    have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ H) W :=
      hH.fderiv_of_isOpen hW (by norm_num)
    let postInr : ((P × F) →L[ℝ] G) →L[ℝ] (F →L[ℝ] G) :=
      (ContinuousLinearMap.compL ℝ F (P × F) G).flip (ContinuousLinearMap.inr ℝ P F)
    have hD₂H_c1 : ContDiffOn ℝ 1 D₂H W :=
      postInr.contDiff.comp_contDiffOn hfd_c1
    have hD₂H_cont : ContinuousOn (fun q : P × F ↦ ‖fderiv ℝ D₂H q‖)
        (K ×ˢ closedBall (0 : F) δ) :=
      (hD₂H_c1.continuousOn_fderiv_of_isOpen hW le_rfl).norm.mono hKW
    obtain ⟨q_max, _, hq_max⟩ := hC_comp.exists_isMaxOn hC_ne hD₂H_cont
    let C₁ : ℝ := ‖fderiv ℝ D₂H q_max‖
    have hD₂H_lip : ∀ p ∈ K, ∀ w₁ ∈ closedBall (0 : F) δ, ∀ w₂ ∈ closedBall (0 : F) δ,
        ‖D₂H (p, w₁) - D₂H (p, w₂)‖ ≤ C₁ * ‖w₁ - w₂‖ := by
      intro p hp w₁ hw₁ w₂ hw₂
      let g : F → (F →L[ℝ] G) := fun w ↦ D₂H (p, w)
      have hg_diff : ∀ w ∈ closedBall (0 : F) δ, DifferentiableAt ℝ g w := fun w hw ↦
        ((hD₂H_c1.contDiffAt (hW.mem_nhds (hKW ⟨hp, hw⟩))).differentiableAt
          one_ne_zero).comp w ((differentiableAt_const p).prodMk differentiableAt_id)
      have hg_bd : ∀ w ∈ closedBall (0 : F) δ, ‖fderiv ℝ g w‖ ≤ C₁ := fun w hw ↦ by
        have hDat : HasFDerivAt D₂H (fderiv ℝ D₂H (p, w)) (p, w) :=
          (((hD₂H_c1.contDiffAt (hW.mem_nhds (hKW ⟨hp, hw⟩))).differentiableAt
            one_ne_zero)).hasFDerivAt
        have harg : HasFDerivAt (fun x : F ↦ (p, x)) (ContinuousLinearMap.inr ℝ P F) w :=
          (hasFDerivAt_const p w).prodMk (hasFDerivAt_id w)
        change ‖fderiv ℝ (D₂H ∘ Prod.mk p) w‖ ≤ C₁
        rw [(hDat.comp w harg).fderiv]
        calc ‖(fderiv ℝ D₂H (p, w)).comp (ContinuousLinearMap.inr ℝ P F)‖
            ≤ ‖fderiv ℝ D₂H (p, w)‖ * ‖ContinuousLinearMap.inr ℝ P F‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ D₂H (p, w)‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_inr_le_one P F) (norm_nonneg _)
          _ = ‖fderiv ℝ D₂H (p, w)‖ := mul_one _
          _ ≤ C₁ := hq_max ⟨hp, hw⟩
      exact (convex_closedBall (0 : F) δ).norm_image_sub_le_of_norm_fderiv_le
        hg_diff hg_bd hw₂ hw₁
    refine ⟨2 * C₁, by positivity, fun p hp b hb ↦ ?_⟩
    let φ : ℝ → G := fun t ↦ H (p, t • b) + H (p, (-t) • b) - (2 : ℝ) • H (p, 0)
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ ((D₂H (p, t • b) - D₂H (p, (-t) • b)) b) (Icc (0 : ℝ) 1) t := by
      intro t ht
      have htb : t • b ∈ closedBall (0 : F) δ := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
        have hmul := mul_le_mul ht.2 (mem_closedBall_zero_iff.mp hb)
          (norm_nonneg b) zero_le_one
        linarith
      have hntb : (-t) • b ∈ closedBall (0 : F) δ := by
        rw [mem_closedBall_zero_iff, neg_smul, norm_neg]
        exact mem_closedBall_zero_iff.mp htb
      have hH_plus : HasFDerivAt H (fderiv ℝ H (p, t • b)) (p, t • b) :=
        (((hH.contDiffAt (hW.mem_nhds (hKW ⟨hp, htb⟩))).differentiableAt
          (by norm_num)).hasFDerivAt)
      have hH_minus : HasFDerivAt H (fderiv ℝ H (p, (-t) • b)) (p, (-t) • b) :=
        (((hH.contDiffAt (hW.mem_nhds (hKW ⟨hp, hntb⟩))).differentiableAt
          (by norm_num)).hasFDerivAt)
      have harg_plus : HasDerivAt (fun s : ℝ ↦ (p, s • b)) (0, b) t := by
        have h1 : HasDerivAt (fun _ : ℝ ↦ p) (0 : P) t := hasDerivAt_const t p
        have h2 : HasDerivAt (fun s : ℝ ↦ s • b) b t := by
          simpa using (hasDerivAt_id t).smul_const b
        exact h1.prodMk h2
      have harg_minus : HasDerivAt (fun s : ℝ ↦ (p, (-s) • b)) (0, -b) t := by
        have h1 : HasDerivAt (fun _ : ℝ ↦ p) (0 : P) t := hasDerivAt_const t p
        have h2 : HasDerivAt (fun s : ℝ ↦ (-s) • b) (-b) t := by
          simpa using (hasDerivAt_id t).neg.smul_const b
        exact h1.prodMk h2
      have hd_plus : HasDerivAt (fun s : ℝ ↦ H (p, s • b)) (D₂H (p, t • b) b) t := by
        have hc : HasDerivAt (fun s : ℝ ↦ H (p, s • b))
            ((fderiv ℝ H (p, t • b)) (0, b)) t := hH_plus.comp_hasDerivAt t harg_plus
        simpa only [D₂H, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hc
      have hd_minus : HasDerivAt (fun s : ℝ ↦ H (p, (-s) • b)) (-D₂H (p, (-t) • b) b) t := by
        have hc : HasDerivAt (fun s : ℝ ↦ H (p, (-s) • b))
            ((fderiv ℝ H (p, (-t) • b)) (0, -b)) t := hH_minus.comp_hasDerivAt t harg_minus
        have hneg : ((0 : P), -b) = -((0 : P), b) := by simp
        rw [hneg, map_neg] at hc
        simpa only [D₂H, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hc
      have hcomb := (hd_plus.add hd_minus).sub_const ((2 : ℝ) • H (p, 0))
      have h_eq : D₂H (p, t • b) b + -D₂H (p, (-t) • b) b =
          (D₂H (p, t • b) - D₂H (p, (-t) • b)) b := by
        simp [sub_eq_add_neg]
      rw [h_eq] at hcomb
      exact hcomb.hasDerivWithinAt
    have hφ_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(D₂H (p, t • b) - D₂H (p, (-t) • b)) b‖ ≤ 2 * C₁ * ‖b‖ ^ 2 := by
      intro t ht
      have htb : t • b ∈ closedBall (0 : F) δ := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
        have hmul := mul_le_mul ht.2 (mem_closedBall_zero_iff.mp hb)
          (norm_nonneg b) zero_le_one
        linarith
      have hntb : (-t) • b ∈ closedBall (0 : F) δ := by
        rw [mem_closedBall_zero_iff, neg_smul, norm_neg]
        exact mem_closedBall_zero_iff.mp htb
      have hnorm_diff : ‖t • b - (-t) • b‖ = 2 * t * ‖b‖ := by
        have : t • b - (-t) • b = (2 * t) • b := by module
        rw [this, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      calc ‖(D₂H (p, t • b) - D₂H (p, (-t) • b)) b‖
          ≤ ‖D₂H (p, t • b) - D₂H (p, (-t) • b)‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C₁ * ‖t • b - (-t) • b‖) * ‖b‖ :=
            mul_le_mul_of_nonneg_right (hD₂H_lip p hp (t • b) htb ((-t) • b) hntb)
              (norm_nonneg b)
        _ = (2 * C₁ * t) * ‖b‖ ^ 2 := by rw [hnorm_diff]; ring
        _ ≤ (2 * C₁ * 1) * ‖b‖ ^ 2 := by
            have hC₁ : 0 ≤ C₁ := norm_nonneg _
            gcongr; exact ht.2
        _ = 2 * C₁ * ‖b‖ ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_bd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hφ0 : φ 0 = 0 := by
      simp only [φ, neg_zero, zero_smul, two_smul, sub_self]
    have hφ1 : φ 1 = H (p, b) + H (p, -b) - (2 : ℝ) • H (p, 0) := by
      simp only [φ, one_smul, neg_smul]
    rw [hφ0, hφ1, sub_zero, sub_zero, norm_one, mul_one] at hmvt
    exact hmvt
  · refine ⟨0, le_rfl, fun p hp ↦ (hKne ⟨p, hp⟩).elim⟩

private lemma norm_sub_diag_le_of_contDiffOn
    {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set P} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    {W : Set (P × P)} (hW : IsOpen W) (hKW : K ×ˢ K ⊆ W)
    {H : P × P → G} (hH : ContDiffOn ℝ 1 H W) :
    ∃ L ≥ 0, ∀ p₁ ∈ K, ∀ p₂ ∈ K, ‖H (p₁, p₂) - H (p₁, p₁)‖ ≤ L * ‖p₂ - p₁‖ := by
  by_cases hKne : K.Nonempty
  · have hC_comp : IsCompact (K ×ˢ K) := hK.prod hK
    obtain ⟨p₀, hp₀⟩ := hKne
    have hC_ne : (K ×ˢ K).Nonempty := ⟨(p₀, p₀), hp₀, hp₀⟩
    have hfd_cont : ContinuousOn (fun q : P × P ↦ ‖fderiv ℝ H q‖) (K ×ˢ K) :=
      (hH.continuousOn_fderiv_of_isOpen hW le_rfl).norm.mono hKW
    obtain ⟨q_max, _, hq_max⟩ := hC_comp.exists_isMaxOn hC_ne hfd_cont
    refine ⟨‖fderiv ℝ H q_max‖, norm_nonneg _, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    let f : P → G := fun w ↦ H (p₁, w)
    have hf_diff : ∀ w ∈ K, DifferentiableAt ℝ f w := fun w hw ↦
      ((hH.contDiffAt (hW.mem_nhds (hKW ⟨hp₁, hw⟩))).differentiableAt one_ne_zero).comp w
        ((differentiableAt_const p₁).prodMk differentiableAt_id)
    have hf_bd : ∀ w ∈ K, ‖fderiv ℝ f w‖ ≤ ‖fderiv ℝ H q_max‖ := fun w hw ↦ by
      have hHat : HasFDerivAt H (fderiv ℝ H (p₁, w)) (p₁, w) :=
        ((hH.contDiffAt (hW.mem_nhds (hKW ⟨hp₁, hw⟩))).differentiableAt
          one_ne_zero).hasFDerivAt
      have harg : HasFDerivAt (fun x : P ↦ (p₁, x)) (ContinuousLinearMap.inr ℝ P P) w :=
        (hasFDerivAt_const p₁ w).prodMk (hasFDerivAt_id w)
      have hcomp := hHat.comp w harg
      change ‖fderiv ℝ (H ∘ Prod.mk p₁) w‖ ≤ ‖fderiv ℝ H q_max‖
      rw [hcomp.fderiv]
      calc ‖(fderiv ℝ H (p₁, w)).comp (ContinuousLinearMap.inr ℝ P P)‖
          ≤ ‖fderiv ℝ H (p₁, w)‖ * ‖ContinuousLinearMap.inr ℝ P P‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ H (p₁, w)‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_inr_le_one P P) (norm_nonneg _)
        _ = ‖fderiv ℝ H (p₁, w)‖ := mul_one _
        _ ≤ ‖fderiv ℝ H q_max‖ := hq_max ⟨hp₁, hw⟩
    exact hK_conv.norm_image_sub_le_of_norm_fderiv_le hf_diff hf_bd hp₁ hp₂
  · refine ⟨0, le_rfl, fun p₁ hp₁ ↦ (hKne ⟨p₁, hp₁⟩).elim⟩

private lemma exists_ballMoebius_neg_lip {n : ℕ} {R₁ : ℝ} (hR₁ : R₁ < 1) :
    ∃ L_m ≥ 0, ∀ z₁ ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ∀ z₂ ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
        ‖ballMoebius (-z₁) z₂‖ ≤ L_m * ‖z₂ - z₁‖ := by
  let E := EuclideanSpace ℂ (Fin n)
  let r₁ : ℝ := (R₁ + 1) / 2
  have hr₁_gt : R₁ < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
  let W_m : Set (E × E) := ball (0 : E) r₁ ×ˢ ball (0 : E) r₁
  have hW_m_open : IsOpen W_m := isOpen_ball.prod isOpen_ball
  let K_m : Set E := closedBall (0 : E) R₁
  have hK_m_comp : IsCompact K_m := isCompact_closedBall (0 : E) R₁
  have hK_m_conv : Convex ℝ K_m := convex_closedBall (0 : E) R₁
  have hK_m_sub : K_m ×ˢ K_m ⊆ W_m := fun p hp ↦
    ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.1).trans_lt hr₁_gt),
     mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hr₁_gt)⟩
  let H_m : E × E → E := fun p ↦ ballMoebius (-p.1) p.2
  have hH_m_cd : ContDiffOn ℝ 1 H_m W_m := by
    intro p hp
    have hnz₁ : ‖-p.1‖ < 1 := by
      rw [norm_neg]; exact (mem_ball_zero_iff.mp hp.1).trans hr₁_lt
    have hz₂ : ‖p.2‖ ≤ 1 := ((mem_ball_zero_iff.mp hp.2).trans hr₁_lt).le
    have hd : 1 + ⟪-p.1, p.2⟫_ℂ ≠ 0 :=
      one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hnz₁ hz₂
    have harg : ContDiff ℝ ∞ (fun q : E × E ↦ (-q.1, q.2)) :=
      contDiff_fst.neg.prodMk contDiff_snd
    have hcd := (contDiffAt_ballMoebius_prod hnz₁ hd).comp p harg.contDiffAt
    exact (hcd.of_le (by norm_num)).contDiffWithinAt
  obtain ⟨L_m, hL_m, hbd⟩ := norm_sub_diag_le_of_contDiffOn
    hK_m_comp hK_m_conv hW_m_open hK_m_sub hH_m_cd
  refine ⟨L_m, hL_m, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hnz₁_lt : ‖-z₁‖ < 1 := by
    rw [norm_neg]
    exact (mem_closedBall_zero_iff.mp hz₁).trans_lt hR₁
  have hself : ballMoebius (-z₁) z₁ = 0 := by
    simpa only [neg_neg] using ballMoebius_neg_self hnz₁_lt
  have h0 := hbd z₁ hz₁ z₂ hz₂
  dsimp only [H_m] at h0
  rw [hself, sub_zero] at h0
  exact h0

/-- Uniform first- and second-order parametric bounds for `ballVar`, `ballVarDetSq`, and
`ballMoebius` on `closedBall 0 R₁ × closedBall 0 δ₁ × closedBall 0 1`. -/
theorem exists_ballVar_uniform_bounds {n : ℕ} {R₁ : ℝ} (hR₀ : 0 ≤ R₁) (hR₁ : R₁ < 1) :
    ∃ δ₁ ∈ Ioo (0 : ℝ) 1, ∃ L_var ≥ 0, ∃ C_var ≥ 0, ∃ L_det ≥ 0, ∃ C_det ≥ 0,
      ∃ C_m ≥ 0, ∃ L_m ≥ 0,
      ∀ z₁ ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ∀ b ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) δ₁,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ z₂ ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
        ‖ballVar z₁ b z - z‖ ≤ L_var * ‖b‖ ∧
        ‖ballVar z₁ b z + ballVar z₁ (-b) z - (2 : ℝ) • z‖ ≤ C_var * ‖b‖ ^ 2 ∧
        |ballVarDetSq z₁ b z - 1| ≤ L_det * ‖b‖ ∧
        |ballVarDetSq z₁ b z + ballVarDetSq z₁ (-b) z - 2| ≤ C_det * ‖b‖ ^ 2 ∧
        0 < ballVarDetSq z₁ b z ∧
        ‖ballMoebius z₁ b + ballMoebius z₁ (-b) - (2 : ℝ) • z₁‖ ≤ C_m * ‖b‖ ^ 2 ∧
        ‖ballMoebius (-z₁) z₂‖ ≤ L_m * ‖z₂ - z₁‖ := by
  obtain ⟨r₁, δ₀, r_out, hr₁_gt, hr₁_lt, hδ₀_pos, hδ₀_lt, hrout_gt, hvar_cd, hdet_cd, hdet_pos⟩ :=
    contDiffOn_ballVar_and_ballVarDetSq (n := n) hR₀ hR₁
  let E := EuclideanSpace ℂ (Fin n)
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁_mem : δ₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [δ₁]; linarith, by dsimp [δ₁]; linarith⟩
  let W₀ := ball (0 : E) r₁ ×ˢ ball (0 : E) δ₀ ×ˢ ball (0 : E) r_out
  let W₁ : Set ((E × E) × E) :=
    {q | (q.1.1, q.2, q.1.2) ∈ W₀}
  let swap : (E × E) × E → E × E × E := fun q ↦ (q.1.1, q.2, q.1.2)
  have hswap_cd : ContDiff ℝ ∞ swap :=
    (contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have hW₀_open : IsOpen W₀ := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  have hW₁_open : IsOpen W₁ := hW₀_open.preimage hswap_cd.continuous
  let K₁ : Set (E × E) := closedBall (0 : E) R₁ ×ˢ closedBall (0 : E) 1
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_closedBall (0 : E) R₁).prod (isCompact_closedBall (0 : E) 1)
  have hKW₁ : K₁ ×ˢ closedBall (0 : E) δ₁ ⊆ W₁ := by
    rintro ⟨⟨z₁, z⟩, b⟩ ⟨⟨hz₁, hz⟩, hb⟩
    rw [mem_closedBall_zero_iff] at hz₁ hz hb
    refine ⟨mem_ball_zero_iff.mpr (hz₁.trans_lt hr₁_gt),
      mem_ball_zero_iff.mpr (by dsimp [δ₁] at hb; linarith),
      mem_ball_zero_iff.mpr (hz.trans_lt hrout_gt)⟩
  let H_var : (E × E) × E → E := fun q ↦ ballVar q.1.1 q.2 q.1.2
  have hH_var_cd : ContDiffOn ℝ 2 H_var W₁ :=
    (hvar_cd.comp hswap_cd.contDiffOn fun _ hq ↦ hq).of_le (by norm_num)
  let H_det : (E × E) × E → ℝ := fun q ↦ ballVarDetSq q.1.1 q.2 q.1.2
  have hH_det_cd : ContDiffOn ℝ 2 H_det W₁ :=
    (hdet_cd.comp hswap_cd.contDiffOn fun _ hq ↦ hq).of_le (by norm_num)
  obtain ⟨L_var, hL_var, hbd_var1⟩ := norm_sub_zero_le_of_contDiffOn
    hK₁_comp hδ₁_mem.1 hW₁_open hKW₁ (hH_var_cd.of_le (by norm_num))
  obtain ⟨C_var, hC_var, hbd_var2⟩ := norm_add_neg_sub_two_smul_le_of_contDiffOn
    hK₁_comp hδ₁_mem.1 hW₁_open hKW₁ hH_var_cd
  obtain ⟨L_det, hL_det, hbd_det1⟩ := norm_sub_zero_le_of_contDiffOn
    hK₁_comp hδ₁_mem.1 hW₁_open hKW₁ (hH_det_cd.of_le (by norm_num))
  obtain ⟨C_det, hC_det, hbd_det2⟩ := norm_add_neg_sub_two_smul_le_of_contDiffOn
    hK₁_comp hδ₁_mem.1 hW₁_open hKW₁ hH_det_cd
  obtain ⟨L_m, hL_m, hbd_m⟩ := exists_ballMoebius_neg_lip (n := n) hR₁
  refine ⟨δ₁, hδ₁_mem, L_var, hL_var, C_var, hC_var, L_det, hL_det, C_det, hC_det,
    C_var, hC_var, L_m, hL_m, fun z₁ hz₁ b hb z hz z₂ hz₂ ↦ ?_⟩
  have hz₁_b : z₁ ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hz₁).trans_lt (hr₁_gt.trans hr₁_lt))
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁_b
  have hnz₁_lt : ‖-z₁‖ < 1 := by rw [norm_neg]; exact hz₁_lt
  have hd_z : 1 + ⟪-z₁, z⟫_ℂ ≠ 0 :=
    one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one hnz₁_lt
      (mem_closedBall_zero_iff.mp hz)
  have hb_w : (z₁, b, z) ∈ W₀ :=
    ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz₁).trans_lt hr₁_gt),
     mem_ball_zero_iff.mpr (by
       have hb' := mem_closedBall_zero_iff.mp hb
       dsimp [δ₁] at hb'
       linarith),
     mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hrout_gt)⟩
  have hvar0 : ballVar z₁ 0 z = z := ballVar_zero hz₁_b hz
  have hdet0 : ballVarDetSq z₁ 0 z = 1 := ballVarDetSq_zero hz₁_lt hd_z
  have h1 : ‖ballVar z₁ b z - z‖ ≤ L_var * ‖b‖ := by
    have hraw := hbd_var1 (z₁, z) ⟨hz₁, hz⟩ b hb
    dsimp only [H_var] at hraw
    rw [hvar0] at hraw
    exact hraw
  have h2 : ‖ballVar z₁ b z + ballVar z₁ (-b) z - (2 : ℝ) • z‖ ≤ C_var * ‖b‖ ^ 2 := by
    have hraw := hbd_var2 (z₁, z) ⟨hz₁, hz⟩ b hb
    dsimp only [H_var] at hraw
    rw [hvar0] at hraw
    exact hraw
  have h3 : |ballVarDetSq z₁ b z - 1| ≤ L_det * ‖b‖ := by
    have hraw := hbd_det1 (z₁, z) ⟨hz₁, hz⟩ b hb
    dsimp only [H_det] at hraw
    rw [hdet0, Real.norm_eq_abs] at hraw
    exact hraw
  have h4 : |ballVarDetSq z₁ b z + ballVarDetSq z₁ (-b) z - 2| ≤ C_det * ‖b‖ ^ 2 := by
    have hraw := hbd_det2 (z₁, z) ⟨hz₁, hz⟩ b hb
    dsimp only [H_det] at hraw
    rw [hdet0, smul_eq_mul, mul_one, Real.norm_eq_abs] at hraw
    exact hraw
  have h5 : 0 < ballVarDetSq z₁ b z := hdet_pos (z₁, b, z) hb_w
  have h6 : ‖ballMoebius z₁ b + ballMoebius z₁ (-b) - (2 : ℝ) • z₁‖ ≤ C_var * ‖b‖ ^ 2 := by
    have hz₁_cb : z₁ ∈ closedBall (0 : E) 1 := ball_subset_closedBall hz₁_b
    have hself : ballMoebius (-z₁) z₁ = 0 := by
      simpa only [neg_neg] using ballMoebius_neg_self hnz₁_lt
    have hvar_self : ∀ w : E, ballVar z₁ w z₁ = ballMoebius z₁ w := fun w ↦ by
      rw [ballVar_apply, hself, ballMoebius_zero]
    have hraw := hbd_var2 (z₁, z₁) ⟨hz₁, hz₁_cb⟩ b hb
    dsimp only [H_var] at hraw
    rw [ballVar_zero hz₁_b hz₁_cb, hvar_self b, hvar_self (-b)] at hraw
    exact hraw
  have h7 : ‖ballMoebius (-z₁) z₂‖ ≤ L_m * ‖z₂ - z₁‖ := hbd_m z₁ hz₁ z₂ hz₂
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end UniformBounds

end Complex
