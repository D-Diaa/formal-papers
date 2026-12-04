module

public import PaperLib.Analysis.AnalyticOMinimality.RexpCalculus

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Transferred First-Order Calculus and Power Bounds in `Th(ℝ_rexp)`

This module transfers real-analytic calculus theorems (monotonicity, constancy, inverse-function
differentiation, power-quotient logarithmic differentiation, second-derivative power-integral
upper and lower bounds, and bounded definable infima/suprema) to arbitrary models
`P ⊨ Th(ℝ_rexp)` via first-order elementary equivalence.
-/

open scoped Topology
open FirstOrder FirstOrder.Language

namespace Real

private noncomputable abbrev Lr : Language := realExpansion rexpFunctionFamily

private lemma snoc1_0 {α : Type*} (xs : Fin 0 → α) (x0 : α) :
    (Fin.snoc xs x0 : Fin 1 → α) 0 = x0 := rfl

private lemma snoc2_0 {α : Type*} (xs : Fin 0 → α) (x0 x1 : α) :
    (Fin.snoc (Fin.snoc xs x0) x1 : Fin 2 → α) 0 = x0 := rfl

private lemma snoc2_1 {α : Type*} (xs : Fin 0 → α) (x0 x1 : α) :
    (Fin.snoc (Fin.snoc xs x0) x1 : Fin 2 → α) 1 = x1 := rfl

private lemma snoc3_0 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2 : Fin 3 → α) 0 = x0 := rfl

private lemma snoc3_1 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2 : Fin 3 → α) 1 = x1 := rfl

private lemma snoc3_2 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2 : Fin 3 → α) 2 = x2 := rfl

private lemma snoc4_0 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 x3 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2) x3 : Fin 4 → α) 0 = x0 := rfl

private lemma snoc4_1 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 x3 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2) x3 : Fin 4 → α) 1 = x1 := rfl

private lemma snoc4_2 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 x3 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2) x3 : Fin 4 → α) 2 = x2 := rfl

private lemma snoc4_3 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 x3 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2) x3 : Fin 4 → α) 3 = x3 := rfl

private noncomputable def p4g {k n : ℕ} : Fin k → Lr.Term (Fin (k + 4) ⊕ Fin n) :=
  fun i ↦ Term.var (Sum.inl i.castSucc.castSucc.castSucc.castSucc)

private noncomputable def p4v0 {k n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) :=
  Term.var (Sum.inl (Fin.last k).castSucc.castSucc.castSucc)

private noncomputable def p4v1 {k n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) :=
  Term.var (Sum.inl (Fin.last (k + 1)).castSucc.castSucc)

private noncomputable def p4v2 {k n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) :=
  Term.var (Sum.inl (Fin.last (k + 2)).castSucc)

private noncomputable def p4v3 {k n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) :=
  Term.var (Sum.inl (Fin.last (k + 3)))

private noncomputable def p3g {k n : ℕ} : Fin k → Lr.Term (Fin (k + 3) ⊕ Fin n) :=
  fun i ↦ Term.var (Sum.inl i.castSucc.castSucc.castSucc)

private noncomputable def p3v0 {k n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
  Term.var (Sum.inl (Fin.last k).castSucc.castSucc)

private noncomputable def p3v1 {k n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
  Term.var (Sum.inl (Fin.last (k + 1)).castSucc)

private noncomputable def p3v2 {k n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
  Term.var (Sum.inl (Fin.last (k + 2)))

/-! ### Section 1: Real-Analytic Calculus Helpers -/

section RealHelpers

private lemma real_hasDeriv1_of_isDiff2 {k : ℕ} (ψ : Lr.Formula (Fin (k + 2)))
    (a : Fin k → ℝ) {t : ℝ} (h : (isDiff2AtForm ψ).Realize (Fin.snoc a t)) :
    HasDerivAt (evalTot ψ a) (derivTot ψ a t) t := by
  have hd := (realize_isDiffAtForm_real ψ a t).mp ((realize_isDiff2AtForm_iff ψ _).mp h).1
  rw [derivTot_eq_deriv_real ψ a hd]
  exact hd.hasDerivAt

private lemma real_hasDeriv2_of_isDiff2 {k : ℕ} (ψ : Lr.Formula (Fin (k + 2)))
    (a : Fin k → ℝ) {t : ℝ} (h : (isDiff2AtForm ψ).Realize (Fin.snoc a t)) :
    HasDerivAt (derivTot ψ a) (deriv2Tot ψ a t) t := by
  have hd := (realize_isDiffAtForm_real (hasDerivAtForm ψ) a t).mp
    ((realize_isDiff2AtForm_iff ψ _).mp h).2
  rw [evalTot_hasDerivAtForm_fun] at hd
  rw [deriv2Tot_eq_deriv_real ψ a hd]
  exact hd.hasDerivAt

private lemma real_strictMono_of_deriv_pos {f : ℝ → ℝ} {u v : ℝ}
    (hdiff : ∀ s ∈ Set.Ioo u v, DifferentiableAt ℝ f s)
    (hpos : ∀ s ∈ Set.Ioo u v, 0 < deriv f s) :
    StrictMonoOn f (Set.Ioo u v) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo u v)
    (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Ioo] at hs
  exact hpos s hs

private lemma real_const_of_deriv_zero {f : ℝ → ℝ} {u v : ℝ}
    (hdiff : ∀ s ∈ Set.Ioo u v, DifferentiableAt ℝ f s)
    (hzero : ∀ s ∈ Set.Ioo u v, deriv f s = 0) :
    ∀ x ∈ Set.Ioo u v, ∀ y ∈ Set.Ioo u v, f x = f y := by
  have hmono : MonotoneOn f (Set.Ioo u v) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo u v)
      (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hdiff s (interior_subset hs)).differentiableWithinAt)
      (fun s hs ↦ by rw [hzero s (interior_subset hs)])
  have hanti : AntitoneOn f (Set.Ioo u v) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo u v)
      (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hdiff s (interior_subset hs)).differentiableWithinAt)
      (fun s hs ↦ by rw [hzero s (interior_subset hs)])
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
  · exact le_antisymm (hanti hy hx hyx) (hmono hy hx hyx)

private lemma real_invOpen_hasDerivAt {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (a : Fin k → ℝ) {cLo u cHi v x : ℝ}
    (hx : (cLo ≤ 0 ∨ u < x) ∧ (cHi ≤ 0 ∨ x < v))
    (hdiff : ∀ s : ℝ, (cLo ≤ 0 ∨ u < s) ∧ (cHi ≤ 0 ∨ s < v) →
      DifferentiableAt ℝ (evalTot ψ a) s)
    (hpos : ∀ s : ℝ, (cLo ≤ 0 ∨ u < s) ∧ (cHi ≤ 0 ∨ s < v) →
      0 < deriv (evalTot ψ a) s) :
    let ap : Fin (k + 4) → ℝ := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a cLo) u) cHi) v
    let g := evalTot (invOnOpenForm ψ) ap
    g (evalTot ψ a x) = x ∧ HasDerivAt g (deriv (evalTot ψ a) x)⁻¹ (evalTot ψ a x) := by
  let J : Set ℝ := {s : ℝ | (cLo ≤ 0 ∨ u < s) ∧ (cHi ≤ 0 ∨ s < v)}
  let f := evalTot ψ a
  let ap : Fin (k + 4) → ℝ := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a cLo) u) cHi) v
  let g := evalTot (invOnOpenForm ψ) ap
  have hJ_open : IsOpen J := by
    have h1 : IsOpen {s : ℝ | cLo ≤ 0 ∨ u < s} := by
      by_cases h : cLo ≤ 0
      · simp only [h, true_or]; exact isOpen_univ
      · simp only [h, false_or]; exact isOpen_Ioi
    have h2 : IsOpen {s : ℝ | cHi ≤ 0 ∨ s < v} := by
      by_cases h : cHi ≤ 0
      · simp only [h, true_or]; exact isOpen_univ
      · simp only [h, false_or]; exact isOpen_Iio
    exact h1.inter h2
  have hJ_conv : Convex ℝ J := by
    have hord : J.OrdConnected := ⟨fun s₁ hs₁ s₂ hs₂ s hs ↦
      ⟨hs₁.1.imp_right fun hlt ↦ hlt.trans_le hs.1,
       hs₂.2.imp_right fun hlt ↦ hs.2.trans_lt hlt⟩⟩
    exact hord.convex
  have hmono : StrictMonoOn f J :=
    strictMonoOn_of_deriv_pos hJ_conv
      (fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hpos s (interior_subset hs))
  have hcont : ContinuousOn f J :=
    fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  have hg_left : ∀ s ∈ J, g (f s) = s := fun s hs ↦ by
    refine evalTot_eq_of_unique (invOnOpenForm ψ) ap (f s) s ?_ fun z hz ↦ ?_
    · exact (realize_invOnOpenForm_real ψ a cLo u cHi v (f s) s).mpr ⟨hs, rfl⟩
    · obtain ⟨hzJ, hfz⟩ := (realize_invOnOpenForm_real ψ a cLo u cHi v (f s) z).mp hz
      exact hmono.injOn hzJ hs hfz
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hJ_open x hx
  have hIoo_sub : Set.Ioo (x - δ) (x + δ) ⊆ J := fun s hs ↦ by
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub_iv : ∀ x₁ x₂ : ℝ, x - δ < x₁ → x₁ < x → x < x₂ → x₂ < x + δ →
      ∀ y ∈ Set.Ioo (f x₁) (f x₂), ∃ s ∈ Set.Icc x₁ x₂, f s = y := by
    intro x₁ x₂ hx₁ h1 h2 hx₂ y hy
    have hIcc_sub : Set.Icc x₁ x₂ ⊆ J :=
      fun s hs ↦ hIoo_sub ⟨hx₁.trans_le hs.1, hs.2.trans_lt hx₂⟩
    exact intermediate_value_Icc (h1.trans h2).le (hcont.mono hIcc_sub) ⟨hy.1.le, hy.2.le⟩
  have hfg : ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
    set x₁ := x - δ / 2 with hx₁_def
    set x₂ := x + δ / 2 with hx₂_def
    have hfx : f x ∈ Set.Ioo (f x₁) (f x₂) :=
      ⟨hmono (hIoo_sub ⟨by linarith, by linarith⟩) hx (by linarith),
       hmono hx (hIoo_sub ⟨by linarith, by linarith⟩) (by linarith)⟩
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hfx) fun y hy ↦ ?_
    obtain ⟨s, hs, rfl⟩ :=
      hsub_iv x₁ x₂ (by linarith) (by linarith) (by linarith) (by linarith) y hy
    change f (g (f s)) = f s
    rw [hg_left s (hIoo_sub ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
  have hg_cont : ContinuousAt g (f x) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let r := min (δ / 2) (ε / 2)
    have hr : 0 < r := lt_min (half_pos hδ_pos) (half_pos hε)
    have hr_d : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hr_e : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    set x₁ := x - r with hx₁_def
    set x₂ := x + r with hx₂_def
    have hfx1 : f x₁ < f x := hmono (hIoo_sub ⟨by linarith, by linarith⟩) hx (by linarith)
    have hfx2 : f x < f x₂ := hmono hx (hIoo_sub ⟨by linarith, by linarith⟩) (by linarith)
    refine ⟨min (f x - f x₁) (f x₂ - f x), lt_min (sub_pos.mpr hfx1) (sub_pos.mpr hfx2),
      fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hyI : y ∈ Set.Ioo (f x₁) (f x₂) :=
      ⟨by linarith [(abs_lt.mp (hy.trans_le (min_le_left _ _))).1],
       by linarith [(abs_lt.mp (hy.trans_le (min_le_right _ _))).2]⟩
    obtain ⟨s, hs, rfl⟩ :=
      hsub_iv x₁ x₂ (by linarith) (by linarith) (by linarith) (by linarith) y hyI
    rw [hg_left s (hIoo_sub ⟨by linarith [hs.1], by linarith [hs.2]⟩), hg_left x hx, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨hg_left x hx, ?_⟩
  have hfx_deriv : HasDerivAt f (deriv f x) (g (f x)) := by
    rw [hg_left x hx]; exact (hdiff x hx).hasDerivAt
  exact hfx_deriv.of_local_left_inverse hg_cont (hpos x hx).ne' hfg

private lemma real_power_upper_pos {g g' g'' : ℝ → ℝ} {α u v w : ℝ}
    (hα : 0 < α) (hu : 0 ≤ u) (huv : u < v) (hvw : v < w)
    (hg : ∀ s ∈ Set.Ioo u w, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Set.Ioo u w, HasDerivAt g' (g'' s) s)
    (hpos : ∀ s ∈ Set.Ioo u w, 0 < g' s)
    (hineq : ∀ s ∈ Set.Ioo u w, (α - 1) * g' s < s * g'' s) :
    ∀ s ∈ Set.Ioo u v, 0 < g v - g s ∧ g v - g s ≤ α⁻¹ * v * g' v := by
  have hv_pos : 0 < v := hu.trans_lt huv
  have hmono_g : StrictMonoOn g (Set.Ioo u w) :=
    real_strictMono_of_deriv_pos (fun s hs ↦ (hg s hs).differentiableAt)
      (fun s hs ↦ (hg s hs).deriv.symm ▸ hpos s hs)
  let k : ℝ → ℝ := fun s ↦ g' s * s ^ (1 - α)
  have hk_deriv : ∀ s ∈ Set.Ioo u w,
      HasDerivAt k ((s * g'' s - (α - 1) * g' s) * s ^ (-α)) s := fun s hs ↦ by
    have hs_pos : 0 < s := hu.trans_lt hs.1
    have h1 := (hg' s hs).mul (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne') (p := 1 - α))
    refine h1.congr_deriv ?_
    have hpow2 : s ^ (1 - α - 1) = s ^ (-α) := by ring_nf
    have hpow3 : s ^ (1 - α) = s ^ (1 : ℝ) * s ^ (-α) := by
      rw [← Real.rpow_add hs_pos]; ring_nf
    rw [Real.rpow_one] at hpow3
    rw [hpow2, hpow3]
    ring
  have hk_mono : StrictMonoOn k (Set.Ioo u w) :=
    real_strictMono_of_deriv_pos (fun s hs ↦ (hk_deriv s hs).differentiableAt) fun s hs ↦ by
      rw [(hk_deriv s hs).deriv]
      exact mul_pos (sub_pos.mpr (hineq s hs)) (Real.rpow_pos_of_pos (hu.trans_lt hs.1) (-α))
  let C : ℝ := g' v * v ^ (1 - α)
  let h : ℝ → ℝ := fun s ↦ g s - α⁻¹ * C * s ^ α
  have hhd : ∀ s ∈ Set.Ioo u v, HasDerivAt h (g' s - C * s ^ (α - 1)) s := fun s hs ↦ by
    have hd := (hg s ⟨hs.1, hs.2.trans hvw⟩).sub ((Real.hasDerivAt_rpow_const
      (Or.inl (hu.trans_lt hs.1).ne') (p := α)).const_mul (α⁻¹ * C))
    refine hd.congr_deriv ?_
    field_simp [hα.ne']
  have hh_anti : AntitoneOn h (Set.Ioo u v) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo u v)
      (fun s hs ↦ (hhd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hhd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    have hsI : s ∈ Set.Ioo u w := ⟨hs'.1, hs'.2.trans hvw⟩
    have hs_pos : 0 < s := hu.trans_lt hs'.1
    rw [(hhd s hs').deriv, sub_nonpos]
    have hk_le : k s ≤ k v := (hk_mono hsI ⟨huv, hvw⟩ hs'.2).le
    have hpow : s ^ (1 - α) * s ^ (α - 1) = 1 := by rw [← Real.rpow_add hs_pos]; simp
    have hmul := mul_le_mul_of_nonneg_right hk_le (Real.rpow_pos_of_pos hs_pos (α - 1)).le
    dsimp only [k, C] at hmul ⊢
    rw [mul_assoc, hpow, mul_one] at hmul
    exact hmul
  intro s hs
  refine ⟨sub_pos.mpr (hmono_g ⟨hs.1, hs.2.trans hvw⟩ ⟨huv, hvw⟩ hs.2), ?_⟩
  have hh_cont_v : ContinuousAt h v :=
    ((hg v ⟨huv, hvw⟩).sub ((Real.hasDerivAt_rpow_const
      (Or.inl hv_pos.ne') (p := α)).const_mul (α⁻¹ * C))).continuousAt
  have hle : h v ≤ h s := by
    refine le_of_tendsto (hh_cont_v.continuousWithinAt (s := Set.Iio v)) ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with y hy
    exact hh_anti hs ⟨hs.1.trans hy.1, hy.2⟩ hy.1.le
  have hCv : C * v ^ α = v * g' v := by
    dsimp only [C]
    rw [mul_assoc, ← Real.rpow_add hv_pos, sub_add_cancel, Real.rpow_one, mul_comm]
  have hCpos : 0 < C := mul_pos (hpos v ⟨huv, hvw⟩) (Real.rpow_pos_of_pos hv_pos _)
  have hs_pow : 0 ≤ α⁻¹ * C * s ^ α := by
    have := Real.rpow_pos_of_pos (hu.trans_lt hs.1) α
    positivity
  dsimp only [h] at hle
  linarith [show α⁻¹ * C * v ^ α = α⁻¹ * v * g' v by rw [mul_assoc, hCv]; ring]

private lemma real_power_upper_neg {g g' g'' : ℝ → ℝ} {α u v w : ℝ}
    (hα : 0 < α) (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hg : ∀ s ∈ Set.Ioo u w, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Set.Ioo u w, HasDerivAt g' (g'' s) s)
    (hpos : ∀ s ∈ Set.Ioo u w, 0 < g' s)
    (hineq : ∀ s ∈ Set.Ioo u w, s * g'' s < (-α - 1) * g' s) :
    ∀ s ∈ Set.Ioo v w, 0 < g s - g v ∧ g s - g v ≤ α⁻¹ * v * g' v := by
  have hv_pos : 0 < v := hu.trans huv
  have hmono_g : StrictMonoOn g (Set.Ioo u w) :=
    real_strictMono_of_deriv_pos (fun s hs ↦ (hg s hs).differentiableAt)
      (fun s hs ↦ (hg s hs).deriv.symm ▸ hpos s hs)
  let k : ℝ → ℝ := fun s ↦ g' s * s ^ (1 + α)
  have hk_deriv : ∀ s ∈ Set.Ioo u w,
      HasDerivAt k ((s * g'' s - (-α - 1) * g' s) * s ^ α) s := fun s hs ↦ by
    have hs_pos : 0 < s := hu.trans hs.1
    have h1 := (hg' s hs).mul (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne') (p := 1 + α))
    refine h1.congr_deriv ?_
    have hpow2 : s ^ (1 + α - 1) = s ^ α := by ring_nf
    have hpow3 : s ^ (1 + α) = s ^ (1 : ℝ) * s ^ α := by rw [← Real.rpow_add hs_pos]
    rw [Real.rpow_one] at hpow3
    rw [hpow2, hpow3]
    ring
  have hk_anti : StrictAntiOn k (Set.Ioo u w) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo u w)
      (fun s hs ↦ (hk_deriv s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    rw [(hk_deriv s hs).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (hineq s hs))
      (Real.rpow_pos_of_pos (hu.trans hs.1) α)
  let C : ℝ := g' v * v ^ (1 + α)
  let h : ℝ → ℝ := fun s ↦ g s + α⁻¹ * C * s ^ (-α)
  have hh_anti : AntitoneOn h (Set.Ioo v w) := by
    have hhd : ∀ s ∈ Set.Ioo v w, HasDerivAt h (g' s - C * s ^ (-α - 1)) s := fun s hs ↦ by
      have hd := (hg s ⟨huv.trans hs.1, hs.2⟩).add ((Real.hasDerivAt_rpow_const
        (Or.inl (hv_pos.trans hs.1).ne') (p := -α)).const_mul (α⁻¹ * C))
      refine hd.congr_deriv ?_
      field_simp [hα.ne']
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Ioo v w)
      (fun s hs ↦ (hhd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hhd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    have hs_pos : 0 < s := hv_pos.trans hs'.1
    rw [(hhd s hs').deriv, sub_nonpos]
    have hk_le : k s ≤ k v := (hk_anti ⟨huv, hvw⟩ ⟨huv.trans hs'.1, hs'.2⟩ hs'.1).le
    have hpow : s ^ (1 + α) * s ^ (-α - 1) = 1 := by
      rw [← Real.rpow_add hs_pos]; ring_nf; simp
    have hmul := mul_le_mul_of_nonneg_right hk_le (Real.rpow_pos_of_pos hs_pos (-α - 1)).le
    dsimp only [k, C] at hmul ⊢
    rw [mul_assoc, hpow, mul_one] at hmul
    exact hmul
  intro s hs
  refine ⟨sub_pos.mpr (hmono_g ⟨huv, hvw⟩ ⟨huv.trans hs.1, hs.2⟩ hs.1), ?_⟩
  have hh_cont_v : ContinuousAt h v :=
    ((hg v ⟨huv, hvw⟩).add ((Real.hasDerivAt_rpow_const
      (Or.inl hv_pos.ne') (p := -α)).const_mul (α⁻¹ * C))).continuousAt
  have hle : h s ≤ h v := by
    refine ge_of_tendsto (hh_cont_v.continuousWithinAt (s := Set.Ioi v)) ?_
    filter_upwards [Ioo_mem_nhdsGT hs.1] with y hy
    exact hh_anti ⟨hy.1, hy.2.trans hs.2⟩ hs hy.2.le
  have hCv : C * v ^ (-α) = v * g' v := by
    dsimp only [C]
    rw [mul_assoc, ← Real.rpow_add hv_pos, add_neg_cancel_right, Real.rpow_one, mul_comm]
  have hCpos : 0 < C := mul_pos (hpos v ⟨huv, hvw⟩) (Real.rpow_pos_of_pos hv_pos _)
  have hs_pow : 0 ≤ α⁻¹ * C * s ^ (-α) := by
    have := Real.rpow_pos_of_pos (hv_pos.trans hs.1) (-α)
    positivity
  dsimp only [h] at hle
  linarith [show α⁻¹ * C * v ^ (-α) = α⁻¹ * v * g' v by rw [mul_assoc, hCv]; ring]

private lemma real_lower_left {g g' g'' : ℝ → ℝ} {B u v w : ℝ}
    (hB : 0 < B) (hu : 0 < u) (huv2 : u < v / 2) (hvw : v < w)
    (hg : ∀ s ∈ Set.Ioo u w, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Set.Ioo u w, HasDerivAt g' (g'' s) s)
    (hpos : ∀ s ∈ Set.Ioo u w, 0 < g' s)
    (habs : ∀ s ∈ Set.Ioo u w, |s * g'' s| ≤ B * g' s) :
    2⁻¹ * (2 : ℝ) ^ (-B) * v * g' v ≤ g v - g (v / 2) := by
  have hv_pos : 0 < v := by linarith
  have hsub : Set.Icc (v / 2) v ⊆ Set.Ioo u w :=
    fun s hs ↦ ⟨huv2.trans_le hs.1, hs.2.trans_lt hvw⟩
  let k : ℝ → ℝ := fun s ↦ g' s * s ^ (-B)
  have hk_deriv : ∀ s ∈ Set.Icc (v / 2) v,
      HasDerivAt k ((s * g'' s - B * g' s) * s ^ (-B - 1)) s := fun s hs ↦ by
    have hs_pos : 0 < s := hu.trans (hsub hs).1
    have h1 := (hg' s (hsub hs)).mul (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne') (p := -B))
    refine h1.congr_deriv ?_
    have hpow : s ^ (-B) = s ^ (1 : ℝ) * s ^ (-B - 1) := by
      rw [← Real.rpow_add hs_pos]; ring_nf
    rw [Real.rpow_one] at hpow
    rw [hpow]; ring
  have hk_anti : AntitoneOn k (Set.Icc (v / 2) v) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs ↦ (hk_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hk_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(hk_deriv s hs').deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_abs_le (habs s (hsub hs'))))
      (Real.rpow_pos_of_pos (hu.trans (hsub hs').1) _).le
  have hhalf_lt : v / 2 < v := by linarith
  obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope g g' hhalf_lt
    (fun s hs ↦ (hg s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg s (hsub ⟨hs.1.le, hs.2.le⟩))
  have hc_pos : 0 < c := hu.trans (hsub ⟨hc.1.le, hc.2.le⟩).1
  have hkc : k v ≤ k c := hk_anti ⟨hc.1.le, hc.2.le⟩ ⟨hhalf_lt.le, le_rfl⟩ hc.2.le
  have hgc : (2 : ℝ) ^ (-B) * g' v ≤ g' c := by
    have h1 : g' v * (c / v) ^ B ≤ g' c := by
      have hmul := mul_le_mul_of_nonneg_right hkc (Real.rpow_pos_of_pos hc_pos B).le
      dsimp only [k] at hmul
      have hpc : c ^ (-B) * c ^ B = 1 := by rw [← Real.rpow_add hc_pos]; simp
      rw [mul_assoc (g' c), hpc, mul_one, mul_assoc] at hmul
      have hdiv : v ^ (-B) * c ^ B = (c / v) ^ B := by
        rw [Real.div_rpow hc_pos.le hv_pos.le, Real.rpow_neg hv_pos.le, div_eq_mul_inv, mul_comm]
      rwa [hdiv] at hmul
    have h2 : (2 : ℝ) ^ (-B) ≤ (c / v) ^ B := by
      have hcv : (2 : ℝ)⁻¹ ≤ c / v := by rw [le_div_iff₀ hv_pos]; linarith [hc.1]
      calc (2 : ℝ) ^ (-B) = ((2 : ℝ)⁻¹) ^ B := by
            rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
        _ ≤ (c / v) ^ B := Real.rpow_le_rpow (by norm_num) hcv hB.le
    calc (2 : ℝ) ^ (-B) * g' v = g' v * (2 : ℝ) ^ (-B) := mul_comm _ _
      _ ≤ g' v * (c / v) ^ B :=
          mul_le_mul_of_nonneg_left h2 (hpos v ⟨huv2.trans hhalf_lt, hvw⟩).le
      _ ≤ g' c := h1
  have hdiff_eq : g v - g (v / 2) = g' c * (v / 2) := by
    have := (eq_div_iff (show v - v / 2 ≠ 0 by linarith)).mp hmvt
    linarith
  rw [hdiff_eq]
  nlinarith

private lemma real_lower_right {g g' g'' : ℝ → ℝ} {B u v w : ℝ}
    (hB : 0 < B) (hu : 0 < u) (huv : u < v) (h2vw : 2 * v < w)
    (hg : ∀ s ∈ Set.Ioo u w, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Set.Ioo u w, HasDerivAt g' (g'' s) s)
    (hpos : ∀ s ∈ Set.Ioo u w, 0 < g' s)
    (habs : ∀ s ∈ Set.Ioo u w, |s * g'' s| ≤ B * g' s) :
    (2 : ℝ) ^ (-B) * v * g' v ≤ g (2 * v) - g v := by
  have hv_pos : 0 < v := hu.trans huv
  have hsub : Set.Icc v (2 * v) ⊆ Set.Ioo u w :=
    fun s hs ↦ ⟨huv.trans_le hs.1, hs.2.trans_lt h2vw⟩
  let k : ℝ → ℝ := fun s ↦ g' s * s ^ B
  have hk_deriv : ∀ s ∈ Set.Icc v (2 * v),
      HasDerivAt k ((s * g'' s + B * g' s) * s ^ (B - 1)) s := fun s hs ↦ by
    have hs_pos : 0 < s := hu.trans (hsub hs).1
    have h1 := (hg' s (hsub hs)).mul (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne') (p := B))
    refine h1.congr_deriv ?_
    have hpow : s ^ B = s ^ (1 : ℝ) * s ^ (B - 1) := by
      rw [← Real.rpow_add hs_pos]; ring_nf
    rw [Real.rpow_one] at hpow
    rw [hpow]; ring
  have hk_mono : MonotoneOn k (Set.Icc v (2 * v)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs ↦ (hk_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hk_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(hk_deriv s hs').deriv]
    have h1 := (abs_le.mp (habs s (hsub hs'))).1
    exact mul_nonneg (by linarith) (Real.rpow_pos_of_pos (hu.trans (hsub hs').1) _).le
  have hv2v : v < 2 * v := by linarith
  obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope g g' hv2v
    (fun s hs ↦ (hg s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg s (hsub ⟨hs.1.le, hs.2.le⟩))
  have hc_pos : 0 < c := hv_pos.trans hc.1
  have hkc : k v ≤ k c := hk_mono ⟨le_rfl, hv2v.le⟩ ⟨hc.1.le, hc.2.le⟩ hc.1.le
  have hgc : (2 : ℝ) ^ (-B) * g' v ≤ g' c := by
    have h1 : g' v * (v / c) ^ B ≤ g' c := by
      have hmul := mul_le_mul_of_nonneg_right hkc (Real.rpow_pos_of_pos hc_pos (-B)).le
      dsimp only [k] at hmul
      have hpc : c ^ B * c ^ (-B) = 1 := by rw [← Real.rpow_add hc_pos]; simp
      rw [mul_assoc (g' c), hpc, mul_one, mul_assoc] at hmul
      have hdiv : v ^ B * c ^ (-B) = (v / c) ^ B := by
        rw [Real.div_rpow hv_pos.le hc_pos.le, Real.rpow_neg hc_pos.le, div_eq_mul_inv]
      rwa [hdiv] at hmul
    have h2 : (2 : ℝ) ^ (-B) ≤ (v / c) ^ B := by
      have hvc : (2 : ℝ)⁻¹ ≤ v / c := by rw [le_div_iff₀ hc_pos]; linarith [hc.2]
      calc (2 : ℝ) ^ (-B) = ((2 : ℝ)⁻¹) ^ B := by
            rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
        _ ≤ (v / c) ^ B := Real.rpow_le_rpow (by norm_num) hvc hB.le
    calc (2 : ℝ) ^ (-B) * g' v = g' v * (2 : ℝ) ^ (-B) := mul_comm _ _
      _ ≤ g' v * (v / c) ^ B :=
          mul_le_mul_of_nonneg_left h2 (hpos v ⟨huv, hv2v.trans h2vw⟩).le
      _ ≤ g' c := h1
  have hdiff_eq : g (2 * v) - g v = g' c * v := by
    have := (eq_div_iff (show 2 * v - v ≠ 0 by linarith)).mp hmvt
    linarith
  rw [hdiff_eq]
  nlinarith

end RealHelpers

/-! ### Section 2: Transferred Calculus Rules in Models of `Th(ℝ_rexp)` -/

section TransferredCalculus

public section

/-- **Zero-Derivative Constancy Transfer**: in any model `P ⊨ Th(ℝ_rexp)`, if `evalTot ψ a` is
differentiable with zero derivative on `(u, v)`, then it is constant on `(u, v)`. -/
theorem evalTot_eq_const_of_derivTot_eq_zero {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {u v x y : RexpCarrier P}
    (hx : x ∈ Set.Ioo u v) (hy : y ∈ Set.Ioo u v)
    (hdiff : ∀ s ∈ Set.Ioo u v, (isDiffAtForm ψ).Realize (Fin.snoc a s))
    (hzero : ∀ s ∈ Set.Ioo u v, derivTot ψ a s = 0) :
    evalTot ψ a x = evalTot ψ a y := by
  let c0 {n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) := reConstTerm rexpFunctionFamily 0
  let vs : Lr.Term (Fin (k + 4) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let hyp : Lr.Formula (Fin (k + 4)) :=
    reLtForm rexpFunctionFamily p4v0 p4v2 ⊓ reLtForm rexpFunctionFamily p4v2 p4v1 ⊓
    reLtForm rexpFunctionFamily p4v0 p4v3 ⊓ reLtForm rexpFunctionFamily p4v3 p4v1 ⊓
    ((reLtForm rexpFunctionFamily p4v0 vs ⊓ reLtForm rexpFunctionFamily vs p4v1 ⟹
      substLastFormula (isDiffAtForm ψ) p4g vs ⊓
        substLast2Formula (totGraphForm (hasDerivAtForm ψ)) p4g vs c0).all)
  let concl : Lr.Formula (Fin (k + 4)) :=
    (substLast2Formula (totGraphForm ψ) p4g p4v2 (Term.var (Sum.inr 0)) ⊓
      substLast2Formula (totGraphForm ψ) p4g p4v3 (Term.var (Sum.inr 0))).ex
  let χ : Lr.Formula (Fin (k + 4)) := hyp ⟹ concl
  have hreal : ∀ z : Fin (k + 4) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm,
      realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, real_funMap_const, real_relMap_le, not_le,
      p4g, p4v0, p4v1, p4v2, p4v3, c0, vs, snoc1_0, realize_isDiffAtForm_real,
      ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun]
    rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hall⟩
    have heq := real_const_of_deriv_zero (fun s hs ↦ (hall s hs).1)
      (fun s hs ↦ by
        have hhd := (hall s hs).1
        have hdz := (hall s hs).2
        rwa [derivTot_eq_deriv_real ψ _ hhd] at hdz)
      _ ⟨h1, h2⟩ _ ⟨h3, h4⟩
    exact ⟨evalTot ψ _ _, rfl, heq.symm⟩
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a u) v) x) y)
  rw [Formula.Realize] at hP
  simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm,
    realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    rc_funMap_const, map_zero, rc_relMap_le, not_le, p4g, p4v0, p4v1, p4v2, p4v3, c0, vs,
    snoc1_0, ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun] at hP
  obtain ⟨w, hw1, hw2⟩ := hP ⟨⟨⟨⟨hx.1, hx.2⟩, hy.1⟩, hy.2⟩, fun s hs ↦
    ⟨hdiff s hs, hzero s hs⟩⟩
  exact hw1.trans hw2.symm

/-- Constancy of a differentiable definable function with zero derivative on any `M`-open
interval `I`. -/
theorem evalTot_eq_const_on_I {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {e : M ↪[realExpansion rexpFunctionFamily] K} {I : Set (RexpCarrier K)}
    (hI : IsMOpenInterval e I) {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier K) {x y : RexpCarrier K} (hx : x ∈ I) (hy : y ∈ I)
    (hdiff : ∀ s ∈ I, (isDiffAtForm ψ).Realize (Fin.snoc a s))
    (hzero : ∀ s ∈ I, derivTot ψ a s = 0) :
    evalTot ψ a x = evalTot ψ a y := by
  obtain ⟨u, v, hxI, hyI, hsub⟩ := hI.exists_Ioo_subset_two hx hy
  exact evalTot_eq_const_of_derivTot_eq_zero ψ a hxI hyI
    (fun s hs ↦ hdiff s (hsub hs)) (fun s hs ↦ hzero s (hsub hs))

/-- **Positive-Derivative Strict Monotonicity Transfer**: in any model `P ⊨ Th(ℝ_rexp)`, if
`evalTot ψ a` is differentiable with strictly positive derivative on `(u, v)`, then it is strictly
increasing on `(u, v)`. -/
theorem evalTot_strictMonoOn_of_derivTot_pos {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {u v x y : RexpCarrier P}
    (hx : x ∈ Set.Ioo u v) (hy : y ∈ Set.Ioo u v) (hxy : x < y)
    (hdiff : ∀ s ∈ Set.Ioo u v, (isDiffAtForm ψ).Realize (Fin.snoc a s))
    (hpos : ∀ s ∈ Set.Ioo u v, 0 < derivTot ψ a s) :
    evalTot ψ a x < evalTot ψ a y := by
  let c0 {n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) := reConstTerm rexpFunctionFamily 0
  let vs : Lr.Term (Fin (k + 4) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let vs2 : Lr.Term (Fin (k + 4) ⊕ Fin 2) := Term.var (Sum.inr 0)
  let vd2 : Lr.Term (Fin (k + 4) ⊕ Fin 2) := Term.var (Sum.inr 1)
  let hyp : Lr.Formula (Fin (k + 4)) :=
    reLtForm rexpFunctionFamily p4v0 p4v2 ⊓ reLtForm rexpFunctionFamily p4v2 p4v3 ⊓
    reLtForm rexpFunctionFamily p4v3 p4v1 ⊓
    ((reLtForm rexpFunctionFamily p4v0 vs ⊓ reLtForm rexpFunctionFamily vs p4v1 ⟹
      substLastFormula (isDiffAtForm ψ) p4g vs ⊓
        ((substLast2Formula (totGraphForm (hasDerivAtForm ψ)) p4g vs2 vd2 ⊓
          reLtForm rexpFunctionFamily c0 vd2).ex)).all)
  let concl : Lr.Formula (Fin (k + 4)) :=
    ((substLast2Formula (totGraphForm ψ) p4g p4v2 (Term.var (Sum.inr 0)) ⊓
      substLast2Formula (totGraphForm ψ) p4g p4v3 (Term.var (Sum.inr 1)) ⊓
      reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).ex).ex
  let χ : Lr.Formula (Fin (k + 4)) := hyp ⟹ concl
  have hreal : ∀ z : Fin (k + 4) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm,
      realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, real_funMap_const, real_relMap_le, not_le,
      p4g, p4v0, p4v1, p4v2, p4v3, c0, vs, vs2, vd2, snoc1_0, snoc2_0, snoc2_1,
      realize_isDiffAtForm_real, ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun]
    rintro ⟨⟨⟨h1, h2⟩, h3⟩, hall⟩
    have hmono := real_strictMono_of_deriv_pos (fun s hs ↦ (hall s hs).1)
      (fun s hs ↦ by
        obtain ⟨hd, d, hdeq, hdpos⟩ := hall s hs
        rw [derivTot_eq_deriv_real ψ _ hd] at hdeq
        rwa [hdeq])
    exact ⟨evalTot ψ _ _, evalTot ψ _ _, ⟨rfl, rfl⟩,
      hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2⟩
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a u) v) x) y)
  rw [Formula.Realize] at hP
  simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm,
    realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    rc_funMap_const, map_zero, rc_relMap_le, not_le, p4g, p4v0, p4v1, p4v2, p4v3, c0, vs,
    vs2, vd2, snoc1_0, snoc2_0, snoc2_1, ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun] at hP
  obtain ⟨_, _, ⟨rfl, rfl⟩, hlt⟩ := hP ⟨⟨⟨hx.1, hxy⟩, hy.2⟩,
    fun s hs ↦ ⟨hdiff s hs, derivTot ψ a s, rfl, hpos s hs⟩⟩
  exact hlt

/-- Strict monotonicity of a definable function with positive derivative on any `M`-open
interval `I`. -/
theorem evalTot_strictMonoOn_I {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {e : M ↪[realExpansion rexpFunctionFamily] K} {I : Set (RexpCarrier K)}
    (hI : IsMOpenInterval e I) {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier K) {x y : RexpCarrier K} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    (hdiff : ∀ s ∈ I, (isDiffAtForm ψ).Realize (Fin.snoc a s))
    (hpos : ∀ s ∈ I, 0 < derivTot ψ a s) :
    evalTot ψ a x < evalTot ψ a y := by
  obtain ⟨u, v, hxI, hyI, hsub⟩ := hI.exists_Ioo_subset_two hx hy
  exact evalTot_strictMonoOn_of_derivTot_pos ψ a hxI hyI hxy
    (fun s hs ↦ hdiff s (hsub hs)) (fun s hs ↦ hpos s (hsub hs))

/-- **Negation Derivative Rule Transfer**: in any model `P ⊨ Th(ℝ_rexp)`, if `evalTot ψ a` is
differentiable at `x`, then `negFuncForm ψ` is differentiable at `x` with derivative
`-(derivTot ψ a x)`. -/
theorem derivTot_negFuncForm_rc {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {x : RexpCarrier P}
    (hd : (isDiffAtForm ψ).Realize (Fin.snoc a x)) :
    (isDiffAtForm (negFuncForm ψ)).Realize (Fin.snoc a x) ∧
      derivTot (negFuncForm ψ) a x = -(derivTot ψ a x) := by
  let g {n : ℕ} : Fin k → Lr.Term (Fin (k + 1) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc)
  let vx {n : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n) := Term.var (Sum.inl (Fin.last k))
  let vd : Lr.Term (Fin (k + 1) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let χ : Lr.Formula (Fin (k + 1)) :=
    substLastFormula (isDiffAtForm ψ) g vx ⟹
      (substLast2Formula (totGraphForm (hasDerivAtForm ψ)) g vx vd ⊓
        substLast2Formula (hasDerivAtForm (negFuncForm ψ)) g vx (reNegTerm vd)).ex
  have hreal : ∀ z : Fin (k + 1) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_substLastFormula, realize_substLast2Formula,
      realize_reNegTerm_real, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      g, vx, vd, snoc1_0, realize_isDiffAtForm_real, realize_hasDerivAtForm_real,
      ← derivTot_eq_iff]
    intro hdiff
    let ar := fun i : Fin k ↦ z i.castSucc
    refine ⟨deriv (evalTot ψ ar) (z (Fin.last k)), derivTot_eq_deriv_real ψ ar hdiff, ?_⟩
    have hfun : evalTot (negFuncForm ψ) ar = fun s ↦ -(evalTot ψ ar s) :=
      funext (evalTot_negFuncForm_real ψ ar)
    rw [hfun]
    exact hdiff.hasDerivAt.neg
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc a x)
  rw [Formula.Realize] at hP
  simp only [χ, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_substLastFormula, realize_substLast2Formula,
    realize_reNegTerm_rc, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, g, vx, vd, snoc1_0, ← derivTot_eq_iff] at hP
  obtain ⟨d, rfl, hneg_d⟩ := hP hd
  exact ⟨(realize_isDiffAtForm_iff (negFuncForm ψ) a x).mpr ⟨_, hneg_d⟩,
    derivTot_eq_of_hasDerivAtForm (negFuncForm ψ) a x _ hneg_d⟩

/-- **Scaling Derivative Rule Transfer**: in any model `P ⊨ Th(ℝ_rexp)`, if `evalTot ψ a` is
differentiable at `x`, then `scaleFuncForm ψ` with scale `c` is differentiable at `x` with
derivative `c * derivTot ψ a x`. -/
theorem derivTot_scaleFuncForm_rc {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) (c : RexpCarrier P) {x : RexpCarrier P}
    (hd : (isDiffAtForm ψ).Realize (Fin.snoc a x)) :
    (isDiffAtForm (scaleFuncForm ψ)).Realize (Fin.snoc (Fin.snoc a c) x) ∧
      derivTot (scaleFuncForm ψ) (Fin.snoc a c) x = c * derivTot ψ a x := by
  let g {n : ℕ} : Fin k → Lr.Term (Fin (k + 2) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc)
  let vc {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inl (Fin.last k).castSucc)
  let vx {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inl (Fin.last (k + 1)))
  let gac : Fin (k + 1) → Lr.Term (Fin (k + 2) ⊕ Fin 1) :=
    Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (k + 2) ⊕ Fin 1)) vc g
  let vd : Lr.Term (Fin (k + 2) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let χ : Lr.Formula (Fin (k + 2)) :=
    substLastFormula (isDiffAtForm ψ) g vx ⟹
      (substLast2Formula (totGraphForm (hasDerivAtForm ψ)) g vx vd ⊓
        substLast2Formula (hasDerivAtForm (scaleFuncForm ψ)) gac vx
          (reMulTerm rexpFunctionFamily vc vd)).ex
  have hreal : ∀ z : Fin (k + 2) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_substLastFormula, realize_substLast2Formula,
      realize_reMulTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr, real_funMap_mul,
      g, vc, vx, vd, snoc1_0, realize_isDiffAtForm_real, realize_hasDerivAtForm_real,
      ← derivTot_eq_iff]
    intro hdiff
    let ar := fun i : Fin k ↦ z i.castSucc.castSucc
    let cr := z (Fin.last k).castSucc
    refine ⟨deriv (evalTot ψ ar) (z (Fin.last (k + 1))),
      derivTot_eq_deriv_real ψ ar hdiff, ?_⟩
    have hgac_r : (fun i : Fin (k + 1) ↦ (gac i).realize
        (Sum.elim z (Fin.snoc default (deriv (evalTot ψ ar) (z (Fin.last (k + 1))))))) =
        Fin.snoc ar cr := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [gac, vc, cr]
      | cast i => simp [gac, g, ar]
    change HasDerivAt (evalTot (scaleFuncForm ψ) fun i : Fin (k + 1) ↦
        (gac i).realize (Sum.elim z
          (Fin.snoc default (deriv (evalTot ψ ar) (z (Fin.last (k + 1)))))))
      (cr * deriv (evalTot ψ ar) (z (Fin.last (k + 1)))) (z (Fin.last (k + 1)))
    rw [hgac_r]
    have hfun : evalTot (scaleFuncForm ψ) (Fin.snoc ar cr) = fun s ↦ cr * evalTot ψ ar s :=
      funext (evalTot_scaleFuncForm_real ψ ar cr)
    rw [hfun]
    exact hdiff.hasDerivAt.const_mul cr
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc (Fin.snoc a c) x)
  rw [Formula.Realize] at hP
  simp only [χ, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_substLastFormula, realize_substLast2Formula,
    realize_reMulTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr, rc_funMap_mul,
    g, vc, vx, vd, snoc1_0, Fin.snoc_last, Fin.snoc_castSucc, ← derivTot_eq_iff] at hP
  obtain ⟨d, rfl, hsc_d⟩ := hP hd
  have hgac_P : (fun i : Fin (k + 1) ↦ (gac i).realize
      (Sum.elim (Fin.snoc (Fin.snoc a c) x) (Fin.snoc default (derivTot ψ (fun i ↦ a i) x)))) =
      Fin.snoc a c := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [gac, vc]
    | cast i => simp [gac, g]
  rw [hgac_P] at hsc_d
  exact ⟨(realize_isDiffAtForm_iff (scaleFuncForm ψ) (Fin.snoc a c) x).mpr ⟨_, hsc_d⟩,
    derivTot_eq_of_hasDerivAtForm (scaleFuncForm ψ) (Fin.snoc a c) x _ hsc_d⟩

/-- **Inverse Function Derivative Rule Transfer (General Open Interval)**: if `evalTot ψ a` is
differentiable with `derivTot ψ a > 0` on `{s | (cLo ≤ 0 ∨ u < s) ∧ (cHi ≤ 0 ∨ s < v)}`,
then `g := evalTot (invOnOpenForm ψ) (a, cLo, u, cHi, v)` satisfies `g (f x) = x`, is
differentiable at `f x`, and `derivTot g (f x) = (derivTot f x)⁻¹`. -/
theorem derivTot_invOnOpen_of_derivTot_pos {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {cLo u cHi v x : RexpCarrier P}
    (hx : (cLo ≤ 0 ∨ u < x) ∧ (cHi ≤ 0 ∨ x < v))
    (hdiff : ∀ s : RexpCarrier P, (cLo ≤ 0 ∨ u < s) ∧ (cHi ≤ 0 ∨ s < v) →
      (isDiffAtForm ψ).Realize (Fin.snoc a s))
    (hpos : ∀ s : RexpCarrier P, (cLo ≤ 0 ∨ u < s) ∧ (cHi ≤ 0 ∨ s < v) →
      0 < derivTot ψ a s) :
    let ap := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a cLo) u) cHi) v
    let fx := evalTot ψ a x
    evalTot (invOnOpenForm ψ) ap fx = x ∧
      (isDiffAtForm (invOnOpenForm ψ)).Realize (Fin.snoc ap fx) ∧
      derivTot (invOnOpenForm ψ) ap fx = (derivTot ψ a x)⁻¹ := by
  let g {n : ℕ} : Fin k → Lr.Term (Fin (k + 5) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc.castSucc.castSucc.castSucc)
  let vcLo {n : ℕ} : Lr.Term (Fin (k + 5) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last k).castSucc.castSucc.castSucc.castSucc)
  let vu {n : ℕ} : Lr.Term (Fin (k + 5) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last (k + 1)).castSucc.castSucc.castSucc)
  let vcHi {n : ℕ} : Lr.Term (Fin (k + 5) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last (k + 2)).castSucc.castSucc)
  let vv {n : ℕ} : Lr.Term (Fin (k + 5) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last (k + 3)).castSucc)
  let vx {n : ℕ} : Lr.Term (Fin (k + 5) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last (k + 4)))
  let gap : Fin (k + 4) → Lr.Term (Fin (k + 5) ⊕ Fin 3) :=
    Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (k + 5) ⊕ Fin 3)) vv
      (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (k + 5) ⊕ Fin 3)) vcHi
        (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (k + 5) ⊕ Fin 3)) vu
          (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (k + 5) ⊕ Fin 3)) vcLo g)))
  let c0 {n : ℕ} : Lr.Term (Fin (k + 5) ⊕ Fin n) := reConstTerm rexpFunctionFamily 0
  let c1 {n : ℕ} : Lr.Term (Fin (k + 5) ⊕ Fin n) := reConstTerm rexpFunctionFamily 1
  let inJ {n : ℕ} (t : Lr.Term (Fin (k + 5) ⊕ Fin n)) : Lr.BoundedFormula (Fin (k + 5)) n :=
    (reLeForm rexpFunctionFamily vcLo c0 ⊔ reLtForm rexpFunctionFamily vu t) ⊓
      (reLeForm rexpFunctionFamily vcHi c0 ⊔ reLtForm rexpFunctionFamily t vv)
  let vs : Lr.Term (Fin (k + 5) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let vs2 : Lr.Term (Fin (k + 5) ⊕ Fin 2) := Term.var (Sum.inr 0)
  let vd2 : Lr.Term (Fin (k + 5) ⊕ Fin 2) := Term.var (Sum.inr 1)
  let hyp : Lr.Formula (Fin (k + 5)) :=
    inJ vx ⊓
    ((inJ vs ⟹ substLastFormula (isDiffAtForm ψ) g vs ⊓
      ((substLast2Formula (totGraphForm (hasDerivAtForm ψ)) g vs2 vd2 ⊓
        reLtForm rexpFunctionFamily c0 vd2).ex)).all)
  let vfx : Lr.Term (Fin (k + 5) ⊕ Fin 3) := Term.var (Sum.inr 0)
  let vd : Lr.Term (Fin (k + 5) ⊕ Fin 3) := Term.var (Sum.inr 1)
  let vdi : Lr.Term (Fin (k + 5) ⊕ Fin 3) := Term.var (Sum.inr 2)
  let concl : Lr.Formula (Fin (k + 5)) :=
    (((substLast2Formula (totGraphForm ψ) g vx vfx ⊓
      substLast2Formula (totGraphForm (hasDerivAtForm ψ)) g vx vd ⊓
      substLast2Formula (totGraphForm (invOnOpenForm ψ)) gap vfx vx ⊓
      substLast2Formula (hasDerivAtForm (invOnOpenForm ψ)) gap vfx vdi ⊓
      (reMulTerm rexpFunctionFamily vd vdi).bdEqual c1).ex).ex).ex
  let χ : Lr.Formula (Fin (k + 5)) := hyp ⟹ concl
  have hreal : ∀ z : Fin (k + 5) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, hyp, concl, inJ, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup, BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_bdEqual, realize_reLtForm, realize_reLeForm,
      realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
      realize_reMulTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      real_funMap_const, real_funMap_mul, real_relMap_le, not_le,
      g, vcLo, vu, vcHi, vv, vx, c0, c1, vs, vs2, vd2, vfx, vd, vdi,
      snoc1_0, snoc2_0, snoc2_1, snoc3_0, snoc3_1, snoc3_2,
      realize_isDiffAtForm_real, realize_hasDerivAtForm_real,
      ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun]
    rintro ⟨hx_r, hall⟩
    let ar := fun i : Fin k ↦ z i.castSucc.castSucc.castSucc.castSucc.castSucc
    have hdiff_r : ∀ s, (z (Fin.last k).castSucc.castSucc.castSucc.castSucc ≤ 0 ∨
        z (Fin.last (k + 1)).castSucc.castSucc.castSucc < s) ∧
        (z (Fin.last (k + 2)).castSucc.castSucc ≤ 0 ∨ s < z (Fin.last (k + 3)).castSucc) →
        DifferentiableAt ℝ (evalTot ψ ar) s := fun s hs ↦ (hall s hs).1
    have hpos_r : ∀ s, (z (Fin.last k).castSucc.castSucc.castSucc.castSucc ≤ 0 ∨
        z (Fin.last (k + 1)).castSucc.castSucc.castSucc < s) ∧
        (z (Fin.last (k + 2)).castSucc.castSucc ≤ 0 ∨ s < z (Fin.last (k + 3)).castSucc) →
        0 < deriv (evalTot ψ ar) s := fun s hs ↦ by
      obtain ⟨hd, d, hdeq, hdpos⟩ := hall s hs
      rw [derivTot_eq_deriv_real ψ ar hd] at hdeq
      rwa [hdeq]
    have hinv := real_invOpen_hasDerivAt ψ ar hx_r hdiff_r hpos_r
    let d0 := deriv (evalTot ψ ar) (z (Fin.last (k + 4)))
    have hd0_pos : 0 < d0 := hpos_r _ hx_r
    have hgap_r : ∀ xs : Fin 3 → ℝ,
        (fun i : Fin (k + 4) ↦ (gap i).realize (Sum.elim z xs)) =
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ar
          (z (Fin.last k).castSucc.castSucc.castSucc.castSucc))
          (z (Fin.last (k + 1)).castSucc.castSucc.castSucc))
          (z (Fin.last (k + 2)).castSucc.castSucc))
          (z (Fin.last (k + 3)).castSucc) := fun xs ↦ by
      ext j
      cases j using Fin.lastCases with
      | last => simp [gap, vv]
      | cast j1 =>
        cases j1 using Fin.lastCases with
        | last => simp [gap, vcHi]
        | cast j2 =>
          cases j2 using Fin.lastCases with
          | last => simp [gap, vu]
          | cast j3 =>
            cases j3 using Fin.lastCases with
            | last => simp [gap, vcLo]
            | cast i => simp [gap, g, ar]
    refine ⟨evalTot ψ ar (z (Fin.last (k + 4))), d0, d0⁻¹, ?_⟩
    rw [hgap_r]
    exact ⟨⟨⟨⟨rfl, derivTot_eq_deriv_real ψ ar (hdiff_r _ hx_r)⟩, hinv.1⟩, hinv.2⟩,
      mul_inv_cancel₀ hd0_pos.ne'⟩
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a cLo) u) cHi) v) x)
  rw [Formula.Realize] at hP
  simp only [χ, hyp, concl, inJ, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, realize_reLtForm, realize_reLeForm,
    realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
    realize_reMulTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    rc_funMap_const, rc_funMap_mul, map_zero, map_one, rc_relMap_le, not_le,
    g, vcLo, vu, vcHi, vv, vx, c0, c1, vs, vs2, vd2, vfx, vd, vdi,
    snoc1_0, snoc2_0, snoc2_1, snoc3_0, snoc3_1, snoc3_2,
    Fin.snoc_last, Fin.snoc_castSucc, ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun] at hP
  obtain ⟨fx', d', di', ⟨⟨⟨⟨rfl, rfl⟩, hinv_eq⟩, hderiv_di'⟩, hmul1⟩⟩ :=
    hP ⟨hx, fun s hs ↦ ⟨hdiff s hs, derivTot ψ a s, rfl, hpos s hs⟩⟩
  have hgap_P : ∀ xs : Fin 3 → RexpCarrier P,
      (fun i : Fin (k + 4) ↦ (gap i).realize
        (Sum.elim (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a cLo) u) cHi) v) x) xs)) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a cLo) u) cHi) v := fun xs ↦ by
    ext j
    cases j using Fin.lastCases with
    | last => simp [gap, vv]
    | cast j1 =>
      cases j1 using Fin.lastCases with
      | last => simp [gap, vcHi]
      | cast j2 =>
        cases j2 using Fin.lastCases with
        | last => simp [gap, vu]
        | cast j3 =>
          cases j3 using Fin.lastCases with
          | last => simp [gap, vcLo]
          | cast i => simp [gap, g]
  rw [hgap_P] at hinv_eq hderiv_di'
  have hdi'_eq : di' = (derivTot ψ a x)⁻¹ := eq_inv_of_mul_eq_one_right hmul1
  refine ⟨hinv_eq,
    (realize_isDiffAtForm_iff (invOnOpenForm ψ) _ _).mpr ⟨di', hderiv_di'⟩, ?_⟩
  rw [← hdi'_eq]
  exact derivTot_eq_of_hasDerivAtForm (invOnOpenForm ψ) _ _ di' hderiv_di'

/-- **Power-Quotient Derivative Rule Transfer**: for `d : ℕ`, `n : ℤ`, if `x > 0`,
`evalTot ψ a x > 0`, and `evalTot ψ a` is differentiable at `x`, then
`W := evalTot (powDivForm ψ d n) a` is differentiable at `x` and
`x * W'(x) / W(x) = d * (x * f'(x) / f(x)) - n`. -/
theorem derivTot_powDivForm_rc {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) (d : ℕ) (n : ℤ)
    (a : Fin k → RexpCarrier P) {x : RexpCarrier P} (hx : 0 < x)
    (hfx : 0 < evalTot ψ a x) (hdiff : (isDiffAtForm ψ).Realize (Fin.snoc a x)) :
    (isDiffAtForm (powDivForm ψ d n)).Realize (Fin.snoc a x) ∧
      x * derivTot (powDivForm ψ d n) a x / evalTot (powDivForm ψ d n) a x =
        rexpRealHom P (d : ℝ) * (x * derivTot ψ a x / evalTot ψ a x) -
          rexpRealHom P (n : ℝ) := by
  let g {n' : ℕ} : Fin k → Lr.Term (Fin (k + 1) ⊕ Fin n') :=
    fun i ↦ Term.var (Sum.inl i.castSucc)
  let vx {n' : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n') := Term.var (Sum.inl (Fin.last k))
  let c0 {n' : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n') := reConstTerm rexpFunctionFamily 0
  let cd {n' : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n') := reConstTerm rexpFunctionFamily (d : ℝ)
  let cn {n' : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n') := reConstTerm rexpFunctionFamily (n : ℝ)
  let vfx : Lr.Term (Fin (k + 1) ⊕ Fin 4) := Term.var (Sum.inr 0)
  let vfp : Lr.Term (Fin (k + 1) ⊕ Fin 4) := Term.var (Sum.inr 1)
  let vwx : Lr.Term (Fin (k + 1) ⊕ Fin 4) := Term.var (Sum.inr 2)
  let vwp : Lr.Term (Fin (k + 1) ⊕ Fin 4) := Term.var (Sum.inr 3)
  let hyp : Lr.Formula (Fin (k + 1)) :=
    reLtForm rexpFunctionFamily c0 vx ⊓
    substLastFormula (isDiffAtForm ψ) g vx ⊓
    ((substLast2Formula (totGraphForm ψ) g vx (Term.var (Sum.inr 0)) ⊓
      reLtForm rexpFunctionFamily c0 (Term.var (Sum.inr 0))).ex)
  let lhs4 : Lr.Term (Fin (k + 1) ⊕ Fin 4) :=
    reMulTerm rexpFunctionFamily (reMulTerm rexpFunctionFamily vx vwp) vfx
  let rhs4 : Lr.Term (Fin (k + 1) ⊕ Fin 4) :=
    reMulTerm rexpFunctionFamily vwx
      (reDiffTerm (reMulTerm rexpFunctionFamily cd (reMulTerm rexpFunctionFamily vx vfp))
        (reMulTerm rexpFunctionFamily cn vfx))
  let concl : Lr.Formula (Fin (k + 1)) :=
    ((((substLast2Formula (totGraphForm ψ) g vx vfx ⊓
      substLast2Formula (totGraphForm (hasDerivAtForm ψ)) g vx vfp ⊓
      substLast2Formula (totGraphForm (powDivForm ψ d n)) g vx vwx ⊓
      substLast2Formula (hasDerivAtForm (powDivForm ψ d n)) g vx vwp ⊓
      lhs4.bdEqual rhs4).ex).ex).ex).ex
  let χ : Lr.Formula (Fin (k + 1)) := hyp ⟹ concl
  have hreal : ∀ z : Fin (k + 1) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_reLtForm,
      realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
      realize_reMulTerm, realize_reDiffTerm_real, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      real_funMap_const, real_funMap_mul, real_relMap_le, not_le,
      g, vx, c0, cd, cn, vfx, vfp, vwx, vwp, lhs4, rhs4,
      snoc1_0, snoc4_0, snoc4_1, snoc4_2, snoc4_3,
      realize_isDiffAtForm_real, realize_hasDerivAtForm_real,
      ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun]
    rintro ⟨⟨hx_r, hd_r⟩, y, rfl, hfy_r⟩
    let ar := fun i : Fin k ↦ z i.castSucc
    let xr := z (Fin.last k)
    let fr := evalTot ψ ar
    let fpr := deriv fr xr
    have hpow_d : HasDerivAt (fun s ↦ fr s ^ d / s ^ n)
        (((d : ℝ) * fr xr ^ (d - 1) * fpr * xr ^ n -
          fr xr ^ d * ((n : ℝ) * xr ^ (n - 1))) / (xr ^ n) ^ 2) xr :=
      ((hasDerivAt_pow d (fr xr)).comp xr hd_r.hasDerivAt).div
        (hasDerivAt_zpow n xr (Or.inl hx_r.ne')) (zpow_ne_zero n hx_r.ne')
    have hW_ev : evalTot (powDivForm ψ d n) ar =ᶠ[𝓝 xr] fun s ↦ fr s ^ d / s ^ n := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_r] with s hs
      exact evalTot_powDivForm_real ψ d n ar hs
    refine ⟨fr xr, fpr, fr xr ^ d / xr ^ n,
      ((d : ℝ) * fr xr ^ (d - 1) * fpr * xr ^ n -
        fr xr ^ d * ((n : ℝ) * xr ^ (n - 1))) / (xr ^ n) ^ 2,
      ⟨⟨⟨⟨rfl, derivTot_eq_deriv_real ψ ar hd_r⟩,
        evalTot_powDivForm_real ψ d n ar hx_r⟩, hpow_d.congr_of_eventuallyEq hW_ev⟩, ?_⟩⟩
    have hxn : xr ^ n ≠ 0 := zpow_ne_zero n hx_r.ne'
    have hxn1 : xr * xr ^ (n - 1) = xr ^ n := by
      rw [← zpow_one_add₀ hx_r.ne', add_sub_cancel]
    have hfd : (d : ℝ) * fr xr ^ (d - 1) * fr xr = (d : ℝ) * fr xr ^ d := by
      cases d with
      | zero => simp
      | succ d' => simp [pow_succ]; ring
    field_simp [hxn]
    change xr * ((d : ℝ) * fr xr ^ (d - 1) * fpr * xr ^ n -
        fr xr ^ d * (n : ℝ) * xr ^ (n - 1)) * fr xr =
      xr ^ n * fr xr ^ d * (xr * (d : ℝ) * fpr - (n : ℝ) * fr xr)
    calc xr * ((d : ℝ) * fr xr ^ (d - 1) * fpr * xr ^ n -
            fr xr ^ d * (n : ℝ) * xr ^ (n - 1)) * fr xr
        = xr * ((d : ℝ) * fr xr ^ (d - 1) * fr xr) * fpr * xr ^ n -
            fr xr ^ d * (n : ℝ) * (xr * xr ^ (n - 1)) * fr xr := by ring
      _ = xr * ((d : ℝ) * fr xr ^ d) * fpr * xr ^ n -
            fr xr ^ d * (n : ℝ) * xr ^ n * fr xr := by rw [hfd, hxn1]
      _ = xr ^ n * fr xr ^ d * (xr * (d : ℝ) * fpr - (n : ℝ) * fr xr) := by ring
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc a x)
  rw [Formula.Realize] at hP
  simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_reLtForm,
    realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
    realize_reMulTerm, realize_reDiffTerm_rc, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_const, rc_funMap_mul, map_zero,
    rc_relMap_le, not_le, g, vx, c0, cd, cn, vfx, vfp, vwx, vwp, lhs4, rhs4,
    snoc1_0, snoc4_0, snoc4_1, snoc4_2, snoc4_3,
    ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun] at hP
  obtain ⟨fx', fp', wx', wp', ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hwp_d⟩, hid⟩⟩ :=
    hP ⟨⟨hx, hdiff⟩, evalTot ψ a x, rfl, hfx⟩
  have hwp_eq : derivTot (powDivForm ψ d n) a x = wp' :=
    derivTot_eq_of_hasDerivAtForm (powDivForm ψ d n) a x wp' hwp_d
  have hW_pos : 0 < evalTot (powDivForm ψ d n) a x := by
    rw [evalTot_powDivForm_rc ψ d n a hx]
    exact div_pos (pow_pos hfx d) (zpow_pos hx n)
  refine ⟨(realize_isDiffAtForm_iff (powDivForm ψ d n) a x).mpr ⟨wp', hwp_d⟩, ?_⟩
  rw [hwp_eq]
  field_simp [hW_pos.ne', hfx.ne']
  linear_combination hid

end

private lemma unpack_isDiff2_hyp {k : ℕ} (ψ : Lr.Formula (Fin (k + 2))) (ar : Fin k → ℝ)
    {u w : ℝ} {Q : ℝ → ℝ → ℝ → Prop}
    (hall : ∀ t, u < t ∧ t < w →
      (isDiff2AtForm ψ).Realize (Fin.snoc ar t) ∧
        ∃ d1 d2, ((derivTot ψ ar t = d1 ∧ deriv2Tot ψ ar t = d2) ∧ 0 < d1) ∧ Q t d1 d2) :
    (∀ t ∈ Set.Ioo u w, HasDerivAt (evalTot ψ ar) (derivTot ψ ar t) t) ∧
    (∀ t ∈ Set.Ioo u w, HasDerivAt (derivTot ψ ar) (deriv2Tot ψ ar t) t) ∧
    (∀ t ∈ Set.Ioo u w, 0 < derivTot ψ ar t) ∧
    (∀ t ∈ Set.Ioo u w, Q t (derivTot ψ ar t) (deriv2Tot ψ ar t)) :=
  ⟨fun t ht ↦ real_hasDeriv1_of_isDiff2 ψ ar (hall t ht).1,
   fun t ht ↦ real_hasDeriv2_of_isDiff2 ψ ar (hall t ht).1,
   fun t ht ↦ by obtain ⟨_, _, _, ⟨⟨⟨rfl, rfl⟩, hp⟩, _⟩⟩ := hall t ht; exact hp,
   fun t ht ↦ by obtain ⟨_, _, _, ⟨⟨⟨rfl, rfl⟩, _⟩, hq⟩⟩ := hall t ht; exact hq⟩

public section

/-- **Power-Integral Upper Bound (`p > 0`)**: transferred from `ℝ` to `RexpCarrier P`. -/
theorem evalTot_sub_le_of_secondDeriv_gt_pos {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {α : ℝ} (hα : 0 < α) {u v w s : RexpCarrier P}
    (hu : 0 ≤ u) (hvw : v < w) (hs : s ∈ Set.Ioo u v)
    (hdiff2 : ∀ t ∈ Set.Ioo u w, (isDiff2AtForm ψ).Realize (Fin.snoc a t))
    (hpos : ∀ t ∈ Set.Ioo u w, 0 < derivTot ψ a t)
    (hineq : ∀ t ∈ Set.Ioo u w,
      rexpRealHom P (α - 1) * derivTot ψ a t < t * deriv2Tot ψ a t) :
    0 < evalTot ψ a v - evalTot ψ a s ∧
      evalTot ψ a v - evalTot ψ a s ≤ rexpRealHom P α⁻¹ * v * derivTot ψ a v := by
  let c0 {n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) := reConstTerm rexpFunctionFamily 0
  let ca1 {n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) := reConstTerm rexpFunctionFamily (α - 1)
  let cai {n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) := reConstTerm rexpFunctionFamily α⁻¹
  let vt1 : Lr.Term (Fin (k + 4) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let vt3 : Lr.Term (Fin (k + 4) ⊕ Fin 3) := Term.var (Sum.inr 0)
  let vd1 : Lr.Term (Fin (k + 4) ⊕ Fin 3) := Term.var (Sum.inr 1)
  let vd2 : Lr.Term (Fin (k + 4) ⊕ Fin 3) := Term.var (Sum.inr 2)
  let hyp : Lr.Formula (Fin (k + 4)) :=
    reLeForm rexpFunctionFamily c0 p4v0 ⊓ reLtForm rexpFunctionFamily p4v0 p4v3 ⊓
    reLtForm rexpFunctionFamily p4v3 p4v1 ⊓ reLtForm rexpFunctionFamily p4v1 p4v2 ⊓
    ((reLtForm rexpFunctionFamily p4v0 vt1 ⊓ reLtForm rexpFunctionFamily vt1 p4v2 ⟹
      substLastFormula (isDiff2AtForm ψ) p4g vt1 ⊓
        (((substLast2Formula (totGraphForm (hasDerivAtForm ψ)) p4g vt3 vd1 ⊓
          substLast2Formula (totGraphForm (hasDerivAtForm (hasDerivAtForm ψ))) p4g vt3 vd2 ⊓
          reLtForm rexpFunctionFamily c0 vd1 ⊓
          reLtForm rexpFunctionFamily (reMulTerm rexpFunctionFamily ca1 vd1)
            (reMulTerm rexpFunctionFamily vt3 vd2)).ex).ex)).all)
  let concl : Lr.Formula (Fin (k + 4)) :=
    (((substLast2Formula (totGraphForm ψ) p4g p4v1 vt3 ⊓
      substLast2Formula (totGraphForm ψ) p4g p4v3 vd1 ⊓
      substLast2Formula (totGraphForm (hasDerivAtForm ψ)) p4g p4v1 vd2 ⊓
      reLtForm rexpFunctionFamily c0 (reDiffTerm vt3 vd1) ⊓
      reLeForm rexpFunctionFamily (reDiffTerm vt3 vd1)
        (reMulTerm rexpFunctionFamily (reMulTerm rexpFunctionFamily cai p4v1) vd2)).ex).ex).ex
  let χ : Lr.Formula (Fin (k + 4)) := hyp ⟹ concl
  have hreal : ∀ z : Fin (k + 4) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
      realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
      realize_reMulTerm, realize_reDiffTerm_real, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      real_funMap_const, real_funMap_mul, real_relMap_le, not_le,
      p4g, p4v0, p4v1, p4v2, p4v3, c0, ca1, cai, vt1, vt3, vd1, vd2,
      snoc1_0, snoc3_0, snoc3_1, snoc3_2,
      ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun, derivTot_hasDerivAtForm_fun]
    rintro ⟨⟨⟨⟨hu0, hus⟩, hsv⟩, hvw'⟩, hall⟩
    let ar := fun i : Fin k ↦ z i.castSucc.castSucc.castSucc.castSucc
    obtain ⟨hd1, hd2, hp, hi⟩ := unpack_isDiff2_hyp ψ ar hall
    have hres := real_power_upper_pos hα hu0 (hus.trans hsv) hvw' hd1 hd2 hp hi _ ⟨hus, hsv⟩
    exact ⟨evalTot ψ ar _, evalTot ψ ar _, derivTot ψ ar _,
      ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hres.1⟩, hres.2⟩⟩
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a u) v) w) s)
  rw [Formula.Realize] at hP
  simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
    realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
    realize_reMulTerm, realize_reDiffTerm_rc, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_const, rc_funMap_mul, map_zero,
    rc_relMap_le, not_le, p4g, p4v0, p4v1, p4v2, p4v3, c0, ca1, cai, vt1, vt3, vd1, vd2,
    snoc1_0, snoc3_0, snoc3_1, snoc3_2,
    ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun, derivTot_hasDerivAtForm_fun] at hP
  obtain ⟨_, _, _, ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩⟩ :=
    hP ⟨⟨⟨⟨hu, hs.1⟩, hs.2⟩, hvw⟩, fun t ht ↦
      ⟨hdiff2 t ht, derivTot ψ a t, deriv2Tot ψ a t,
        ⟨⟨⟨rfl, rfl⟩, hpos t ht⟩, hineq t ht⟩⟩⟩
  exact ⟨h1, h2⟩

/-- **Power-Integral Upper Bound (`p < 0`)**: transferred from `ℝ` to `RexpCarrier P`. -/
theorem evalTot_sub_le_of_secondDeriv_lt_neg {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {α : ℝ} (hα : 0 < α) {u v w s : RexpCarrier P}
    (hu : 0 < u) (huv : u < v) (hs : s ∈ Set.Ioo v w)
    (hdiff2 : ∀ t ∈ Set.Ioo u w, (isDiff2AtForm ψ).Realize (Fin.snoc a t))
    (hpos : ∀ t ∈ Set.Ioo u w, 0 < derivTot ψ a t)
    (hineq : ∀ t ∈ Set.Ioo u w,
      t * deriv2Tot ψ a t < rexpRealHom P (-α - 1) * derivTot ψ a t) :
    0 < evalTot ψ a s - evalTot ψ a v ∧
      evalTot ψ a s - evalTot ψ a v ≤ rexpRealHom P α⁻¹ * v * derivTot ψ a v := by
  let c0 {n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) := reConstTerm rexpFunctionFamily 0
  let ca1 {n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) := reConstTerm rexpFunctionFamily (-α - 1)
  let cai {n : ℕ} : Lr.Term (Fin (k + 4) ⊕ Fin n) := reConstTerm rexpFunctionFamily α⁻¹
  let vt1 : Lr.Term (Fin (k + 4) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let vt3 : Lr.Term (Fin (k + 4) ⊕ Fin 3) := Term.var (Sum.inr 0)
  let vd1 : Lr.Term (Fin (k + 4) ⊕ Fin 3) := Term.var (Sum.inr 1)
  let vd2 : Lr.Term (Fin (k + 4) ⊕ Fin 3) := Term.var (Sum.inr 2)
  let hyp : Lr.Formula (Fin (k + 4)) :=
    reLtForm rexpFunctionFamily c0 p4v0 ⊓ reLtForm rexpFunctionFamily p4v0 p4v1 ⊓
    reLtForm rexpFunctionFamily p4v1 p4v3 ⊓ reLtForm rexpFunctionFamily p4v3 p4v2 ⊓
    ((reLtForm rexpFunctionFamily p4v0 vt1 ⊓ reLtForm rexpFunctionFamily vt1 p4v2 ⟹
      substLastFormula (isDiff2AtForm ψ) p4g vt1 ⊓
        (((substLast2Formula (totGraphForm (hasDerivAtForm ψ)) p4g vt3 vd1 ⊓
          substLast2Formula (totGraphForm (hasDerivAtForm (hasDerivAtForm ψ))) p4g vt3 vd2 ⊓
          reLtForm rexpFunctionFamily c0 vd1 ⊓
          reLtForm rexpFunctionFamily (reMulTerm rexpFunctionFamily vt3 vd2)
            (reMulTerm rexpFunctionFamily ca1 vd1)).ex).ex)).all)
  let concl : Lr.Formula (Fin (k + 4)) :=
    (((substLast2Formula (totGraphForm ψ) p4g p4v3 vt3 ⊓
      substLast2Formula (totGraphForm ψ) p4g p4v1 vd1 ⊓
      substLast2Formula (totGraphForm (hasDerivAtForm ψ)) p4g p4v1 vd2 ⊓
      reLtForm rexpFunctionFamily c0 (reDiffTerm vt3 vd1) ⊓
      reLeForm rexpFunctionFamily (reDiffTerm vt3 vd1)
        (reMulTerm rexpFunctionFamily (reMulTerm rexpFunctionFamily cai p4v1) vd2)).ex).ex).ex
  let χ : Lr.Formula (Fin (k + 4)) := hyp ⟹ concl
  have hreal : ∀ z : Fin (k + 4) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
      realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
      realize_reMulTerm, realize_reDiffTerm_real, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      real_funMap_const, real_funMap_mul, real_relMap_le, not_le,
      p4g, p4v0, p4v1, p4v2, p4v3, c0, ca1, cai, vt1, vt3, vd1, vd2,
      snoc1_0, snoc3_0, snoc3_1, snoc3_2,
      ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun, derivTot_hasDerivAtForm_fun]
    rintro ⟨⟨⟨⟨hu0, huv'⟩, hvs⟩, hsw⟩, hall⟩
    let ar := fun i : Fin k ↦ z i.castSucc.castSucc.castSucc.castSucc
    obtain ⟨hd1, hd2, hp, hi⟩ := unpack_isDiff2_hyp ψ ar hall
    have hres := real_power_upper_neg hα hu0 huv' (hvs.trans hsw) hd1 hd2 hp hi _ ⟨hvs, hsw⟩
    exact ⟨evalTot ψ ar _, evalTot ψ ar _, derivTot ψ ar _,
      ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hres.1⟩, hres.2⟩⟩
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a u) v) w) s)
  rw [Formula.Realize] at hP
  simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
    realize_substLastFormula, realize_substLast2Formula, realize_reConstTerm,
    realize_reMulTerm, realize_reDiffTerm_rc, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_const, rc_funMap_mul, map_zero,
    rc_relMap_le, not_le, p4g, p4v0, p4v1, p4v2, p4v3, c0, ca1, cai, vt1, vt3, vd1, vd2,
    snoc1_0, snoc3_0, snoc3_1, snoc3_2,
    ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun, derivTot_hasDerivAtForm_fun] at hP
  obtain ⟨_, _, _, ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩⟩ :=
    hP ⟨⟨⟨⟨hu, huv⟩, hs.1⟩, hs.2⟩, fun t ht ↦
      ⟨hdiff2 t ht, derivTot ψ a t, deriv2Tot ψ a t,
        ⟨⟨⟨rfl, rfl⟩, hpos t ht⟩, hineq t ht⟩⟩⟩
  exact ⟨h1, h2⟩

/-- **Lower Bound on `[v/2, v]`**: transferred from `ℝ` to `RexpCarrier P`. -/
theorem evalTot_sub_ge_left_rc {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {B : ℝ} (hB : 0 < B) {u v w : RexpCarrier P}
    (hu : 0 < u) (huv2 : u < v / 2) (hvw : v < w)
    (hdiff2 : ∀ t ∈ Set.Ioo u w, (isDiff2AtForm ψ).Realize (Fin.snoc a t))
    (hpos : ∀ t ∈ Set.Ioo u w, 0 < derivTot ψ a t)
    (habs : ∀ t ∈ Set.Ioo u w, |t * deriv2Tot ψ a t| ≤ rexpRealHom P B * derivTot ψ a t) :
    rexpRealHom P (2⁻¹ * (2 : ℝ) ^ (-B)) * v * derivTot ψ a v ≤
      evalTot ψ a v - evalTot ψ a (v / 2) := by
  let c0 {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) := reConstTerm rexpFunctionFamily 0
  let ch {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) := reConstTerm rexpFunctionFamily (2⁻¹)
  let cB {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) := reConstTerm rexpFunctionFamily B
  let cC {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    reConstTerm rexpFunctionFamily (2⁻¹ * (2 : ℝ) ^ (-B))
  let vt1 : Lr.Term (Fin (k + 3) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let vt3 : Lr.Term (Fin (k + 3) ⊕ Fin 3) := Term.var (Sum.inr 0)
  let vd1 : Lr.Term (Fin (k + 3) ⊕ Fin 3) := Term.var (Sum.inr 1)
  let vd2 : Lr.Term (Fin (k + 3) ⊕ Fin 3) := Term.var (Sum.inr 2)
  let hyp : Lr.Formula (Fin (k + 3)) :=
    reLtForm rexpFunctionFamily c0 p3v0 ⊓
    reLtForm rexpFunctionFamily p3v0 (reMulTerm rexpFunctionFamily ch p3v1) ⊓
    reLtForm rexpFunctionFamily p3v1 p3v2 ⊓
    ((reLtForm rexpFunctionFamily p3v0 vt1 ⊓ reLtForm rexpFunctionFamily vt1 p3v2 ⟹
      substLastFormula (isDiff2AtForm ψ) p3g vt1 ⊓
        (((substLast2Formula (totGraphForm (hasDerivAtForm ψ)) p3g vt3 vd1 ⊓
          substLast2Formula (totGraphForm (hasDerivAtForm (hasDerivAtForm ψ))) p3g vt3 vd2 ⊓
          reLtForm rexpFunctionFamily c0 vd1 ⊓
          reAbsLeForm (reMulTerm rexpFunctionFamily vt3 vd2)
            (reMulTerm rexpFunctionFamily cB vd1)).ex).ex)).all)
  let concl : Lr.Formula (Fin (k + 3)) :=
    (((substLast2Formula (totGraphForm ψ) p3g p3v1 vt3 ⊓
      substLast2Formula (totGraphForm ψ) p3g (reMulTerm rexpFunctionFamily ch p3v1) vd1 ⊓
      substLast2Formula (totGraphForm (hasDerivAtForm ψ)) p3g p3v1 vd2 ⊓
      reLeForm rexpFunctionFamily
        (reMulTerm rexpFunctionFamily (reMulTerm rexpFunctionFamily cC p3v1) vd2)
        (reDiffTerm vt3 vd1)).ex).ex).ex
  let χ : Lr.Formula (Fin (k + 3)) := hyp ⟹ concl
  have hreal : ∀ z : Fin (k + 3) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
      realize_reAbsLeForm_real, realize_substLastFormula, realize_substLast2Formula,
      realize_reConstTerm, realize_reMulTerm, realize_reDiffTerm_real, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, real_funMap_const, real_funMap_mul, real_relMap_le, not_le,
      p3g, p3v0, p3v1, p3v2, c0, ch, cB, cC, vt1, vt3, vd1, vd2,
      snoc1_0, snoc3_0, snoc3_1, snoc3_2,
      ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun, derivTot_hasDerivAtForm_fun]
    rintro ⟨⟨⟨hu0, huv'⟩, hvw'⟩, hall⟩
    let ar := fun i : Fin k ↦ z i.castSucc.castSucc.castSucc
    obtain ⟨hd1, hd2, hp, ha⟩ := unpack_isDiff2_hyp ψ ar hall
    have hres := real_lower_left hB hu0 (by linarith) hvw' hd1 hd2 hp ha
    have hhalf : (2 : ℝ)⁻¹ * z (Fin.last (k + 1)).castSucc =
        z (Fin.last (k + 1)).castSucc / 2 := by ring
    rw [hhalf]
    exact ⟨evalTot ψ ar _, evalTot ψ ar _, derivTot ψ ar _,
      ⟨⟨⟨rfl, rfl⟩, rfl⟩, hres⟩⟩
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc (Fin.snoc (Fin.snoc a u) v) w)
  rw [Formula.Realize] at hP
  simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
    realize_reAbsLeForm_rc, realize_substLastFormula, realize_substLast2Formula,
    realize_reConstTerm, realize_reMulTerm, realize_reDiffTerm_rc, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_const, rc_funMap_mul,
    map_zero, rc_relMap_le, not_le, p3g, p3v0, p3v1, p3v2, c0, ch, cB, cC, vt1, vt3, vd1, vd2,
    snoc1_0, snoc3_0, snoc3_1, snoc3_2,
    ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun, derivTot_hasDerivAtForm_fun] at hP
  have hhalfP : rexpRealHom P (2⁻¹ : ℝ) * v = v / 2 := by
    rw [map_inv₀, map_ofNat, inv_mul_eq_div]
  rw [hhalfP] at hP
  obtain ⟨_, _, _, ⟨⟨⟨rfl, rfl⟩, rfl⟩, hle⟩⟩ :=
    hP ⟨⟨⟨hu, huv2⟩, hvw⟩, fun t ht ↦
      ⟨hdiff2 t ht, derivTot ψ a t, deriv2Tot ψ a t,
        ⟨⟨⟨rfl, rfl⟩, hpos t ht⟩, habs t ht⟩⟩⟩
  exact hle

/-- **Lower Bound on `[v, 2v]`**: transferred from `ℝ` to `RexpCarrier P`. -/
theorem evalTot_sub_ge_right_rc {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {B : ℝ} (hB : 0 < B) {u v w : RexpCarrier P}
    (hu : 0 < u) (huv : u < v) (h2vw : 2 * v < w)
    (hdiff2 : ∀ t ∈ Set.Ioo u w, (isDiff2AtForm ψ).Realize (Fin.snoc a t))
    (hpos : ∀ t ∈ Set.Ioo u w, 0 < derivTot ψ a t)
    (habs : ∀ t ∈ Set.Ioo u w, |t * deriv2Tot ψ a t| ≤ rexpRealHom P B * derivTot ψ a t) :
    rexpRealHom P ((2 : ℝ) ^ (-B)) * v * derivTot ψ a v ≤
      evalTot ψ a (2 * v) - evalTot ψ a v := by
  let c0 {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) := reConstTerm rexpFunctionFamily 0
  let c2 {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) := reConstTerm rexpFunctionFamily 2
  let cB {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) := reConstTerm rexpFunctionFamily B
  let cC {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    reConstTerm rexpFunctionFamily ((2 : ℝ) ^ (-B))
  let vt1 : Lr.Term (Fin (k + 3) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let vt3 : Lr.Term (Fin (k + 3) ⊕ Fin 3) := Term.var (Sum.inr 0)
  let vd1 : Lr.Term (Fin (k + 3) ⊕ Fin 3) := Term.var (Sum.inr 1)
  let vd2 : Lr.Term (Fin (k + 3) ⊕ Fin 3) := Term.var (Sum.inr 2)
  let hyp : Lr.Formula (Fin (k + 3)) :=
    reLtForm rexpFunctionFamily c0 p3v0 ⊓
    reLtForm rexpFunctionFamily p3v0 p3v1 ⊓
    reLtForm rexpFunctionFamily (reMulTerm rexpFunctionFamily c2 p3v1) p3v2 ⊓
    ((reLtForm rexpFunctionFamily p3v0 vt1 ⊓ reLtForm rexpFunctionFamily vt1 p3v2 ⟹
      substLastFormula (isDiff2AtForm ψ) p3g vt1 ⊓
        (((substLast2Formula (totGraphForm (hasDerivAtForm ψ)) p3g vt3 vd1 ⊓
          substLast2Formula (totGraphForm (hasDerivAtForm (hasDerivAtForm ψ))) p3g vt3 vd2 ⊓
          reLtForm rexpFunctionFamily c0 vd1 ⊓
          reAbsLeForm (reMulTerm rexpFunctionFamily vt3 vd2)
            (reMulTerm rexpFunctionFamily cB vd1)).ex).ex)).all)
  let concl : Lr.Formula (Fin (k + 3)) :=
    (((substLast2Formula (totGraphForm ψ) p3g (reMulTerm rexpFunctionFamily c2 p3v1) vt3 ⊓
      substLast2Formula (totGraphForm ψ) p3g p3v1 vd1 ⊓
      substLast2Formula (totGraphForm (hasDerivAtForm ψ)) p3g p3v1 vd2 ⊓
      reLeForm rexpFunctionFamily
        (reMulTerm rexpFunctionFamily (reMulTerm rexpFunctionFamily cC p3v1) vd2)
        (reDiffTerm vt3 vd1)).ex).ex).ex
  let χ : Lr.Formula (Fin (k + 3)) := hyp ⟹ concl
  have hreal : ∀ z : Fin (k + 3) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
      realize_reAbsLeForm_real, realize_substLastFormula, realize_substLast2Formula,
      realize_reConstTerm, realize_reMulTerm, realize_reDiffTerm_real, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, real_funMap_const, real_funMap_mul, real_relMap_le, not_le,
      p3g, p3v0, p3v1, p3v2, c0, c2, cB, cC, vt1, vt3, vd1, vd2,
      snoc1_0, snoc3_0, snoc3_1, snoc3_2,
      ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun, derivTot_hasDerivAtForm_fun]
    rintro ⟨⟨⟨hu0, huv'⟩, h2vw'⟩, hall⟩
    let ar := fun i : Fin k ↦ z i.castSucc.castSucc.castSucc
    obtain ⟨hd1, hd2, hp, ha⟩ := unpack_isDiff2_hyp ψ ar hall
    have hres := real_lower_right hB hu0 huv' h2vw' hd1 hd2 hp ha
    exact ⟨evalTot ψ ar _, evalTot ψ ar _, derivTot ψ ar _,
      ⟨⟨⟨rfl, rfl⟩, rfl⟩, hres⟩⟩
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc (Fin.snoc (Fin.snoc a u) v) w)
  rw [Formula.Realize] at hP
  simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
    realize_reAbsLeForm_rc, realize_substLastFormula, realize_substLast2Formula,
    realize_reConstTerm, realize_reMulTerm, realize_reDiffTerm_rc, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_const, rc_funMap_mul,
    map_zero, map_ofNat, rc_relMap_le, not_le, p3g, p3v0, p3v1, p3v2, c0, c2, cB, cC, vt1, vt3,
    vd1, vd2, snoc1_0, snoc3_0, snoc3_1, snoc3_2,
    ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun, derivTot_hasDerivAtForm_fun] at hP
  obtain ⟨_, _, _, ⟨⟨⟨rfl, rfl⟩, rfl⟩, hle⟩⟩ :=
    hP ⟨⟨⟨hu, huv⟩, h2vw⟩, fun t ht ↦
      ⟨hdiff2 t ht, derivTot ψ a t, deriv2Tot ψ a t,
        ⟨⟨⟨rfl, rfl⟩, hpos t ht⟩, habs t ht⟩⟩⟩
  exact hle

/-- **Existence of Infimum on `(u, w)`**: in any model `P ⊨ Th(ℝ_rexp)`, if `evalTot ψ a` is
bounded below on `(u, w)` (`u < w`), then its infimum exists in `RexpCarrier P`. -/
theorem exists_inf_on_Ioo_rc {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {u w : RexpCarrier P} (huw : u < w)
    (hbdd : ∃ B : RexpCarrier P, ∀ s ∈ Set.Ioo u w, B ≤ evalTot ψ a s) :
    ∃ a₀ : RexpCarrier P, (∀ s ∈ Set.Ioo u w, a₀ ≤ evalTot ψ a s) ∧
      ∀ y : RexpCarrier P, a₀ < y → ∃ s ∈ Set.Ioo u w, evalTot ψ a s < y := by
  let g {n : ℕ} : Fin k → Lr.Term (Fin (k + 2) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc)
  let vu {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inl (Fin.last k).castSucc)
  let vw {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inl (Fin.last (k + 1)))
  let vB : Lr.Term (Fin (k + 2) ⊕ Fin 3) := Term.var (Sum.inr 0)
  let vs3 : Lr.Term (Fin (k + 2) ⊕ Fin 3) := Term.var (Sum.inr 1)
  let vy3 : Lr.Term (Fin (k + 2) ⊕ Fin 3) := Term.var (Sum.inr 2)
  let hyp : Lr.Formula (Fin (k + 2)) :=
    reLtForm rexpFunctionFamily vu vw ⊓
    ((((reLtForm rexpFunctionFamily vu vs3 ⊓ reLtForm rexpFunctionFamily vs3 vw ⊓
      substLast2Formula (totGraphForm ψ) g vs3 vy3) ⟹
        reLeForm rexpFunctionFamily vB vy3).all).all).ex
  let va0 {n : ℕ} (h : 0 < n) : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inr ⟨0, h⟩)
  let concl : Lr.Formula (Fin (k + 2)) :=
    ((((reLtForm rexpFunctionFamily vu vs3 ⊓ reLtForm rexpFunctionFamily vs3 vw ⊓
        substLast2Formula (totGraphForm ψ) g vs3 vy3) ⟹
          reLeForm rexpFunctionFamily (va0 (by omega)) vy3).all).all ⊓
      ((reLtForm rexpFunctionFamily (va0 (by omega)) (Term.var (Sum.inr 1)) ⟹
        (((reLtForm rexpFunctionFamily vu (Term.var (Sum.inr 2)) ⊓
          reLtForm rexpFunctionFamily (Term.var (Sum.inr 2)) vw ⊓
          substLast2Formula (totGraphForm ψ) g (Term.var (Sum.inr 2)) (Term.var (Sum.inr 3)) ⊓
          reLtForm rexpFunctionFamily (Term.var (Sum.inr 3))
            (Term.var (Sum.inr 1))).ex).ex)).all)).ex
  let χ : Lr.Formula (Fin (k + 2)) := hyp ⟹ concl
  have hreal : ∀ z : Fin (k + 2) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
      realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      real_relMap_le, not_le, g, vu, vw, vB, vs3, vy3, va0,
      snoc2_1, snoc3_0, snoc3_1, snoc3_2, snoc4_1, snoc4_2, snoc4_3, ← evalTot_eq_iff]
    rintro ⟨huw', B, hB⟩
    let ar := fun i : Fin k ↦ z i.castSucc.castSucc
    let ur := z (Fin.last k).castSucc
    let wr := z (Fin.last (k + 1))
    let S : Set ℝ := evalTot ψ ar '' Set.Ioo ur wr
    have hSne : S.Nonempty := ⟨evalTot ψ ar ((ur + wr) / 2), (ur + wr) / 2,
      ⟨by linarith, by linarith⟩, rfl⟩
    have hSbdd : BddBelow S := ⟨B, by rintro _ ⟨s, hs, rfl⟩; exact hB s _ ⟨hs, rfl⟩⟩
    refine ⟨sInf S, fun s y ⟨hs, hy⟩ ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← hy]; exact csInf_le hSbdd ⟨s, hs, rfl⟩
    · obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSne hy
      exact ⟨s, evalTot ψ ar s, ⟨⟨hs, rfl⟩, hlt⟩⟩
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc (Fin.snoc a u) w)
  rw [Formula.Realize] at hP
  simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
    realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, rc_relMap_le, not_le, g, vu, vw, vB, vs3, vy3, va0,
    snoc2_1, snoc3_0, snoc3_1, snoc3_2, snoc4_1, snoc4_2, snoc4_3, ← evalTot_eq_iff]
    at hP
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨a₀, ha₀_le, ha₀_lt⟩ := hP ⟨huw, B, fun s y ⟨hs, hy⟩ ↦ hy ▸ hB s hs⟩
  refine ⟨a₀, fun s hs ↦ ha₀_le s _ ⟨hs, rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨s, fs, ⟨hs, rfl⟩, hlt⟩ := ha₀_lt y hy
  exact ⟨s, hs, hlt⟩

/-- **Existence of Supremum on `(u, w)`**: derived by negating `evalTot ψ a` and applying
`exists_inf_on_Ioo_rc`. -/
theorem exists_sup_on_Ioo_rc {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {u w : RexpCarrier P} (huw : u < w)
    (hbdd : ∃ B : RexpCarrier P, ∀ s ∈ Set.Ioo u w, evalTot ψ a s ≤ B) :
    ∃ a₀ : RexpCarrier P, (∀ s ∈ Set.Ioo u w, evalTot ψ a s ≤ a₀) ∧
      ∀ y : RexpCarrier P, y < a₀ → ∃ s ∈ Set.Ioo u w, y < evalTot ψ a s := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨b₀, hb₀_le, hb₀_lt⟩ := exists_inf_on_Ioo_rc (negFuncForm ψ) a huw
    ⟨-B, fun s hs ↦ by rw [evalTot_negFuncForm_rc]; exact neg_le_neg (hB s hs)⟩
  refine ⟨-b₀, fun s hs ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hb₀_le s hs; rw [evalTot_negFuncForm_rc] at h; linarith
  · obtain ⟨s, hs, hlt⟩ := hb₀_lt (-y) (by linarith)
    rw [evalTot_negFuncForm_rc] at hlt
    exact ⟨s, hs, by linarith⟩

/-- **Existence of Supremum on `(u, +∞)`**: in any model `P ⊨ Th(ℝ_rexp)`, if `evalTot ψ a`
is bounded above on `(u, +∞)`, then its supremum exists in `RexpCarrier P`. -/
theorem exists_sup_on_Ioi_rc {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) (u : RexpCarrier P)
    (hbdd : ∃ B : RexpCarrier P, ∀ s > u, evalTot ψ a s ≤ B) :
    ∃ a₀ : RexpCarrier P, (∀ s > u, evalTot ψ a s ≤ a₀) ∧
      ∀ y : RexpCarrier P, y < a₀ → ∃ s > u, y < evalTot ψ a s := by
  let g {n : ℕ} : Fin k → Lr.Term (Fin (k + 1) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc)
  let vu {n : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n) := Term.var (Sum.inl (Fin.last k))
  let vB : Lr.Term (Fin (k + 1) ⊕ Fin 3) := Term.var (Sum.inr 0)
  let vs3 : Lr.Term (Fin (k + 1) ⊕ Fin 3) := Term.var (Sum.inr 1)
  let vy3 : Lr.Term (Fin (k + 1) ⊕ Fin 3) := Term.var (Sum.inr 2)
  let hyp : Lr.Formula (Fin (k + 1)) :=
    ((((reLtForm rexpFunctionFamily vu vs3 ⊓
      substLast2Formula (totGraphForm ψ) g vs3 vy3) ⟹
        reLeForm rexpFunctionFamily vy3 vB).all).all).ex
  let va0 {n : ℕ} (h : 0 < n) : Lr.Term (Fin (k + 1) ⊕ Fin n) := Term.var (Sum.inr ⟨0, h⟩)
  let concl : Lr.Formula (Fin (k + 1)) :=
    ((((reLtForm rexpFunctionFamily vu vs3 ⊓
        substLast2Formula (totGraphForm ψ) g vs3 vy3) ⟹
          reLeForm rexpFunctionFamily vy3 (va0 (by omega))).all).all ⊓
      ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 1)) (va0 (by omega)) ⟹
        (((reLtForm rexpFunctionFamily vu (Term.var (Sum.inr 2)) ⊓
          substLast2Formula (totGraphForm ψ) g (Term.var (Sum.inr 2)) (Term.var (Sum.inr 3)) ⊓
          reLtForm rexpFunctionFamily (Term.var (Sum.inr 1))
            (Term.var (Sum.inr 3))).ex).ex)).all)).ex
  let χ : Lr.Formula (Fin (k + 1)) := hyp ⟹ concl
  have hreal : ∀ z : Fin (k + 1) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
      realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      real_relMap_le, not_le, g, vu, vB, vs3, vy3, va0,
      snoc2_1, snoc3_0, snoc3_1, snoc3_2, snoc4_1, snoc4_2, snoc4_3, ← evalTot_eq_iff]
    rintro ⟨B, hB⟩
    let ar := fun i : Fin k ↦ z i.castSucc
    let ur := z (Fin.last k)
    let S : Set ℝ := evalTot ψ ar '' Set.Ioi ur
    have hSne : S.Nonempty := ⟨evalTot ψ ar (ur + 1), ur + 1, lt_add_one ur, rfl⟩
    have hSbdd : BddAbove S := ⟨B, by rintro _ ⟨s, hs, rfl⟩; exact hB s _ ⟨hs, rfl⟩⟩
    refine ⟨sSup S, fun s y ⟨hs, hy⟩ ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← hy]; exact le_csSup hSbdd ⟨s, hs, rfl⟩
    · obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hSne hy
      exact ⟨s, evalTot ψ ar s, ⟨⟨hs, rfl⟩, hlt⟩⟩
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc a u)
  rw [Formula.Realize] at hP
  simp only [χ, hyp, concl, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, realize_reLtForm, realize_reLeForm,
    realize_substLast2Formula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, rc_relMap_le, not_le, g, vu, vB, vs3, vy3, va0,
    snoc2_1, snoc3_0, snoc3_1, snoc3_2, snoc4_1, snoc4_2, snoc4_3, ← evalTot_eq_iff]
    at hP
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨a₀, ha₀_le, ha₀_lt⟩ := hP ⟨B, fun s y ⟨hs, hy⟩ ↦ hy ▸ hB s hs⟩
  refine ⟨a₀, fun s hs ↦ ha₀_le s _ ⟨hs, rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨s, fs, ⟨hs, rfl⟩, hlt⟩ := ha₀_lt y hy
  exact ⟨s, hs, hlt⟩

end

end TransferredCalculus

end Real
