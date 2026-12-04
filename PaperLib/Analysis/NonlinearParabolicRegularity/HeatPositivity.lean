module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylComparison

import PaperLib.Analysis.NonlinearParabolicRegularity.BallChainHeat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Quantitative Parabolic Positivity Propagation on Smooth Cylinders

Under standard Lean axioms, quantitative Harnack-type positivity propagation for nonnegative heat
supersolutions
`∂_t W - Δ W ≥ 0` on bounded axial slabs of a smooth connected cylinder `D(Ω) = ℝ × Ω` with
nonpositive inward lateral normal derivative `⟪∇ W, cylLiftNormal ν'⟫ ≤ 0`.

Combining interior ball-chain propagation and time-holding from `BallChainHeat` with a smooth
collar subsolution via `cyl_collar_comparison` yields a uniform positive lower bound on the entire
compact slab `[a - R_fix, a + R_fix] × closure Ω` at time `T + τ` with `τ ∈ (1, 2)`.

## Main declarations

* `TauCeti.PDE.cyl_heat_positivity`: quantitative parabolic positivity propagation up to the
  Neumann lateral boundary on compact axial slabs of a smooth connected cylinder.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### Cylindrical heat positivity up to the Neumann boundary -/

section CylHeatPositivity

variable {n : ℕ}

/-- Collar-barrier step for `cyl_heat_positivity`: propagates an interior lower bound `b₁ * a₀`
on `K₀ × [a - R_fix - 1, a + R_fix + 1]` across `[T + t₂', T + t₂' + 1]` up to the Neumann
lateral boundary `∂Ω`. -/
private lemma cyl_heat_collar_step (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothConnectedDomain Ω)
    {R_fix : ℝ} (hR : 0 < R_fix)
    {d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {W₀ : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {C_Δ c₁ ρ m₀ A : ℝ}
    (hd_cd : ContDiff ℝ ∞ d) (hc₁_pos : 0 < c₁) (hρ_pos : 0 < ρ)
    (hd_Δ : ∀ y, |Laplacian.laplacian d y| ≤ C_Δ)
    (hd_fr : ∀ y ∈ frontier Ω, d y = 0 ∧
      ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)), HasInwardUnitNormalAt Ω ν' y →
        0 < inner ℝ (gradient d y) ν')
    (hρ_sub : closure (thickening ρ (frontier Ω)) ⊆ W₀)
    (hW₀_grad : ∀ y ∈ W₀, c₁ / 2 ≤ ‖gradient d y‖)
    (hW₀_pos : ∀ y ∈ W₀ ∩ Ω, 0 < d y)
    (hd_wall : ∀ y ∈ closure Ω ∩ frontier (thickening ρ (frontier Ω)), m₀ ≤ d y)
    (hA_pos : 0 < A) (hδ₀_lt : 1 / A < m₀)
    (hA_pde : (Real.pi / (2 * (R_fix + 1))) ^ 2 + Real.log (4 * Real.exp 1) * Real.exp 1 ≤
      A ^ 2 * (c₁ / 2) ^ 2 - A * C_Δ)
    {T t₂' a a₀ b₁ : ℝ} {W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ht₂'_pos : 0 < t₂') (ha₀ : 0 < a₀) (hb₁_pos : 0 < b₁)
    (hcont : ContinuousOn (Function.uncurry W)
      (Icc T (T + (t₂' + 1)) ×ˢ
        {x ∈ closure (cylDomain Ω) | axialCoord x ∈ Icc (a - R_fix - 2) (a + R_fix + 2)}))
    (hnonneg : ∀ t ∈ Icc T (T + (t₂' + 1)), ∀ x ∈ closure (cylDomain Ω),
      axialCoord x ∈ Icc (a - R_fix - 2) (a + R_fix + 2) → 0 ≤ W t x)
    (hreg : ∀ t ∈ Ioo T (T + (t₂' + 1)), ∀ x ∈ cylDomain Ω,
      axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2) →
      DifferentiableAt ℝ (fun s ↦ W s x) t ∧ ContDiffAt ℝ 2 (W t) x ∧
      0 ≤ deriv (fun s ↦ W s x) t - Laplacian.laplacian (W t) x)
    (hlat : ∀ t ∈ Ioo T (T + (t₂' + 1)), ∀ x ∈ cylLateralBoundary Ω,
      axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2) →
      ContDiffAt ℝ 1 (W t) x ∧
      ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)), HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (W t) x) (cylLiftNormal ν') ≤ 0)
    (hint_bound : ∀ t ∈ Icc (T + t₂') (T + (t₂' + 1)), ∀ x ∈ closure (cylDomain Ω),
      axialCoord x ∈ Icc (a - R_fix - 1) (a + R_fix + 1) →
      cylCrossProj x ∈ closure Ω \ (thickening ρ (frontier Ω) ∩ {y | d y < 1 / A}) →
      b₁ * a₀ ≤ W t x) :
    ∀ x ∈ closure (cylDomain Ω), axialCoord x ∈ Icc (a - R_fix) (a + R_fix) →
      ((b₁ / (4 * Real.exp 1)) * Real.cos (Real.pi / 2 * (R_fix / (R_fix + 1)))) * a₀ ≤
        W (T + (t₂' + 1)) x := by
  have hn_pos : 0 < n := by omega
  let δ₀ : ℝ := 1 / A
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  let ω₀ : ℝ := Real.pi / (2 * (R_fix + 1))
  have hω₀_pos : 0 < ω₀ := by dsimp [ω₀]; positivity
  let κ : ℝ := Real.log (4 * Real.exp 1)
  have hκ_pos : 0 < κ := Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
  let B_req : ℝ := ω₀ ^ 2 + κ * Real.exp 1
  let K₀ : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
    closure Ω \ (thickening ρ (frontier Ω) ∩ {y | d y < δ₀})
  let cos_min : ℝ := Real.cos (Real.pi / 2 * (R_fix / (R_fix + 1)))
  have hcos_min_pos : 0 < cos_min := by
    apply Real.cos_pos_of_mem_Ioo
    have hfrac_lt : R_fix / (R_fix + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hfrac_pos : 0 < R_fix / (R_fix + 1) := by positivity
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let κ_heat : ℝ := (b₁ / (4 * Real.exp 1)) * cos_min
  have hκ_heat_le_b₁ : κ_heat ≤ b₁ := by
    have hcos_le1 : cos_min ≤ 1 := Real.cos_le_one _
    have hexp_ge1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hdiv_le : b₁ / (4 * Real.exp 1) ≤ b₁ := div_le_self hb₁_pos.le (by linarith)
    calc κ_heat ≤ (b₁ / (4 * Real.exp 1)) * 1 :=
          mul_le_mul_of_nonneg_left hcos_le1 (by positivity)
      _ ≤ b₁ := by linarith
  let C₀ : ℝ := b₁ * a₀ / Real.exp 1
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let c_ax : ℝ → ℝ := fun s ↦ Real.cos (ω₀ * (s - a))
  let g_col : ℝ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t y ↦
    Real.exp (A * d y) - 1 / 2 - Real.exp 1 * Real.exp (-κ * (t - (T + t₂')))
  let Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
    C₀ * c_ax (axialCoord x) * g_col t (cylCrossProj x)
  have hc_ax_cd : ContDiff ℝ 2 c_ax :=
    Real.contDiff_cos.of_le le_top |>.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hc_ax_nonneg : ∀ s ∈ Icc (a - (R_fix + 1)) (a + (R_fix + 1)), 0 ≤ c_ax s := fun s hs ↦ by
    apply Real.cos_nonneg_of_mem_Icc
    have hR1_ne : R_fix + 1 ≠ 0 := by linarith
    have hmul_lo : ω₀ * -(R_fix + 1) = -(Real.pi / 2) := by
      dsimp only [ω₀]; field_simp [hR1_ne]
    have hmul_hi : ω₀ * (R_fix + 1) = Real.pi / 2 := by
      dsimp only [ω₀]; field_simp [hR1_ne]
    exact ⟨hmul_lo ▸ mul_le_mul_of_nonneg_left (by linarith [hs.1]) hω₀_pos.le,
      hmul_hi ▸ mul_le_mul_of_nonneg_left (by linarith [hs.2]) hω₀_pos.le⟩
  have hc_ax_pos : ∀ s ∈ Ioo (a - (R_fix + 1)) (a + (R_fix + 1)), 0 < c_ax s := fun s hs ↦ by
    apply Real.cos_pos_of_mem_Ioo
    have hR1_ne : R_fix + 1 ≠ 0 := by linarith
    have hmul_lo : ω₀ * -(R_fix + 1) = -(Real.pi / 2) := by
      dsimp only [ω₀]; field_simp [hR1_ne]
    have hmul_hi : ω₀ * (R_fix + 1) = Real.pi / 2 := by
      dsimp only [ω₀]; field_simp [hR1_ne]
    exact ⟨hmul_lo ▸ mul_lt_mul_of_pos_left (by linarith [hs.1]) hω₀_pos,
      hmul_hi ▸ mul_lt_mul_of_pos_left (by linarith [hs.2]) hω₀_pos⟩
  have hΨ_cd_x : ∀ t : ℝ, ContDiff ℝ 2 (Ψ t) := fun t ↦ by
    let L0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn_pos⟩
    have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ c_ax (axialCoord x)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ c_ax (axialCoord x)) = c_ax ∘ L0 :=
        funext fun x ↦ by simp [L0, hn_pos]
      rw [heq]; exact hc_ax_cd.comp L0.contDiff
    have h2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ g_col t (cylCrossProj x)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ g_col t (cylCrossProj x)) =
          (g_col t) ∘ cylCrossProjCLM hn_pos :=
        funext fun x ↦ congrArg (g_col t) (cylCrossProjCLM_apply hn_pos x).symm
      rw [heq]
      have hg_cd : ContDiff ℝ 2 (g_col t) :=
        ((Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul (hd_cd.of_le (by simp)))).sub
          contDiff_const |>.sub contDiff_const
      exact hg_cd.comp (cylCrossProjCLM hn_pos).contDiff
    exact (contDiff_const.mul h1).mul h2
  have hΨ_le_W : ∀ t ∈ Icc (T + t₂') (T + (t₂' + 1)), ∀ x ∈ closure (cylDomain Ω),
      axialCoord x ∈ Icc (a - (R_fix + 1)) (a + (R_fix + 1)) →
      cylCrossProj x ∈ closure (thickening ρ (frontier Ω)) → d (cylCrossProj x) ≤ δ₀ →
      Ψ t x - W t x ≤ 0 := by
    refine cyl_collar_comparison hn hΩ hd_cd.continuous hρ_pos hδ₀_pos hδ₀_lt
      (by linarith) (fun y hy ↦ (hd_fr y hy).1) hd_wall
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- Joint continuity of `Ψ - W`.
      have hΨ_cont : Continuous (Function.uncurry Ψ) := by
        have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            c_ax (axialCoord p.2)) := hc_ax_cd.continuous.comp (continuous_axialCoord.comp
          continuous_snd)
        have hc2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            g_col p.1 (cylCrossProj p.2)) := by
          have ha1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
              Real.exp (A * d (cylCrossProj p.2))) :=
            Real.continuous_exp.comp (continuous_const.mul
              (hd_cd.continuous.comp (continuous_cylCrossProj.comp continuous_snd)))
          have ha2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
              Real.exp 1 * Real.exp (-κ * (p.1 - (T + t₂')))) :=
            continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_fst.sub continuous_const)))
          exact (ha1.sub continuous_const).sub ha2
        exact (continuous_const.mul hc1).mul hc2
      refine hΨ_cont.continuousOn.sub (hcont.mono (prod_mono
        (Icc_subset_Icc_left (by linarith)) fun x hx ↦ ⟨hx.1, by linarith [hx.2.1.1],
          by linarith [hx.2.1.2]⟩))
    · -- Time differentiability.
      intro t ht x hx hax _ _
      have hΨ_dt : DifferentiableAt ℝ (fun s ↦ Ψ s x) t := by
        have h1 : HasDerivAt (fun s ↦ Real.exp (-κ * (s - (T + t₂'))))
            (Real.exp (-κ * (t - (T + t₂'))) * (-κ)) t := by
          have hin : HasDerivAt (fun s ↦ -κ * (s - (T + t₂'))) (-κ) t := by
            simpa using ((hasDerivAt_id t).sub_const (T + t₂')).const_mul (-κ)
          exact hin.exp
        exact ((((hasDerivAt_const t (Real.exp (A * d (cylCrossProj x)) - 1 / 2)).sub
          (h1.const_mul (Real.exp 1))).const_mul (C₀ * c_ax (axialCoord x)))).differentiableAt
      exact hΨ_dt.sub (hreg t ⟨by linarith [ht.1], ht.2⟩ x hx
        ⟨by linarith [hax.1], by linarith [hax.2]⟩).1
    · -- Spatial `C¹` on lateral boundary.
      intro t ht x hx hax
      exact ((hΨ_cd_x t).of_le one_le_two).contDiffAt.sub
        (hlat t ⟨by linarith [ht.1], ht.2⟩ x hx ⟨by linarith [hax.1], by linarith [hax.2]⟩).1
    · -- Spatial `C²` in interior.
      intro t ht x hx hax _ _
      exact (hΨ_cd_x t).contDiffAt.sub
        (hreg t ⟨by linarith [ht.1], ht.2⟩ x hx ⟨by linarith [hax.1], by linarith [hax.2]⟩).2.1
    · -- Initial condition at `t = T + t₂'`.
      intro x hx hax _ hd_le
      have hW_nn := hnonneg (T + t₂') ⟨by linarith, by linarith⟩ x hx
        ⟨by linarith [hax.1], by linarith [hax.2]⟩
      have hg_neg : g_col (T + t₂') (cylCrossProj x) ≤ 0 := by
        dsimp only [g_col]
        rw [sub_self, mul_zero, Real.exp_zero, mul_one]
        have hAd : A * d (cylCrossProj x) ≤ 1 := by
          have : d (cylCrossProj x) ≤ 1 / A := hd_le
          have := (le_div_iff₀ hA_pos).mp this
          linarith
        have hexp : Real.exp (A * d (cylCrossProj x)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hAd
        linarith
      have hΨ_np : Ψ (T + t₂') x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hC₀_pos.le (hc_ax_nonneg (axialCoord x) hax)) hg_neg
      linarith
    · -- Axial caps `axialCoord x = a ± (R_fix + 1)`.
      intro t ht x hx hcap _ _
      have hW_nn := hnonneg t ⟨by linarith [ht.1], ht.2⟩ x hx (by
        rcases hcap with h1 | h2 <;> exact ⟨by linarith, by linarith⟩)
      have hc0 : c_ax (axialCoord x) = 0 := by
        dsimp only [c_ax, ω₀]
        rcases hcap with h1 | h2
        · rw [h1, show a - (R_fix + 1) - a = -(R_fix + 1) by ring]
          have : Real.pi / (2 * (R_fix + 1)) * -(R_fix + 1) = -(Real.pi / 2) := by
            field_simp [show R_fix + 1 ≠ 0 by linarith]
          rw [this, Real.cos_neg, Real.cos_pi_div_two]
        · rw [h2, show a + (R_fix + 1) - a = R_fix + 1 by ring]
          have : Real.pi / (2 * (R_fix + 1)) * (R_fix + 1) = Real.pi / 2 := by
            field_simp [show R_fix + 1 ≠ 0 by linarith]
          rw [this, Real.cos_pi_div_two]
      dsimp only [Ψ]; rw [hc0, mul_zero, zero_mul]; linarith
    · -- Inner collar wall `d(cylCrossProj x) = δ₀`.
      intro t ht x hx hax _ hd_eq
      have hx_K₀ : cylCrossProj x ∈ K₀ :=
        ⟨by rwa [closure_cylDomain hn_pos] at hx, fun h ↦ (lt_irrefl δ₀) (hd_eq ▸ h.2)⟩
      have hW_ge := hint_bound t ht x hx ⟨by linarith [hax.1], by linarith [hax.2]⟩ hx_K₀
      have hg_le : g_col t (cylCrossProj x) ≤ Real.exp 1 := by
        dsimp only [g_col]
        have hAd : A * d (cylCrossProj x) = 1 := by
          rw [hd_eq]; dsimp [δ₀]; field_simp [hA_pos.ne']
        rw [hAd]
        linarith [mul_pos (Real.exp_pos 1) (Real.exp_pos (-κ * (t - (T + t₂'))))]
      have hΨ_le : Ψ t x ≤ b₁ * a₀ := by
        have hc_le1 : c_ax (axialCoord x) ≤ 1 := Real.cos_le_one _
        have hc_nn : 0 ≤ c_ax (axialCoord x) := hc_ax_nonneg (axialCoord x) hax
        calc Ψ t x ≤ C₀ * c_ax (axialCoord x) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left hg_le (mul_nonneg hC₀_pos.le hc_nn)
          _ ≤ C₀ * 1 * Real.exp 1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le1 hC₀_pos.le)
                (Real.exp_pos 1).le
          _ = b₁ * a₀ := by dsimp [C₀]; field_simp [(Real.exp_pos 1).ne']
      linarith
    · -- Strict inward normal derivative on the lateral boundary.
      intro t ht x hx hax ν' hν'
      have hlat_W := hlat t ⟨by linarith [ht.1], ht.2⟩ x hx
        ⟨by linarith [hax.1], by linarith [hax.2]⟩
      have hdΨ : DifferentiableAt ℝ (Ψ t) x := (hΨ_cd_x t).differentiable (by decide) x
      have hdW : DifferentiableAt ℝ (W t) x := hlat_W.1.differentiableAt one_ne_zero
      have hgrad_sub : gradient (fun y ↦ Ψ t y - W t y) x =
          gradient (Ψ t) x - gradient (W t) x := TauCeti.gradient_sub hdΨ hdW
      rw [hgrad_sub, inner_sub_left]
      have hW_np : inner ℝ (gradient (W t) x) (cylLiftNormal ν') ≤ 0 := hlat_W.2 ν' hν'
      have hΨ_pos_norm : 0 < inner ℝ (gradient (Ψ t) x) (cylLiftNormal ν') := by
        let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ C₀ * c_ax (axialCoord z)
        let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ g_col t (cylCrossProj z)
        have hf₁_d : DifferentiableAt ℝ f₁ x :=
          (((hc_ax_cd.differentiable (by decide) _).comp x
            (EuclideanSpace.proj ⟨0, hn_pos⟩).differentiableAt).const_mul C₀).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z ↦ by simp [f₁, hn_pos])
        have hf₂_d : DifferentiableAt ℝ f₂ x := by
          have hg_d : DifferentiableAt ℝ (g_col t) (cylCrossProjCLM hn_pos x) := by
            rw [cylCrossProjCLM_apply]
            exact ((Real.differentiable_exp _).comp (cylCrossProj x)
              ((hd_cd.differentiable (by simp) _).const_mul A)).sub_const _ |>.sub_const _
          have heq : f₂ = (g_col t) ∘ cylCrossProjCLM hn_pos :=
            funext fun z ↦ congrArg (g_col t) (cylCrossProjCLM_apply hn_pos z).symm
          rw [heq]
          exact hg_d.comp x (cylCrossProjCLM hn_pos).differentiableAt
        have hfd : HasFDerivAt (Ψ t) (f₁ x • fderiv ℝ f₂ x + f₂ x • fderiv ℝ f₁ x) x :=
          hf₁_d.hasFDerivAt.mul hf₂_d.hasFDerivAt
        have hinner_eq : inner ℝ (gradient (Ψ t) x) (cylLiftNormal ν') =
            f₁ x * inner ℝ (gradient f₂ x) (cylLiftNormal ν') +
              f₂ x * inner ℝ (gradient f₁ x) (cylLiftNormal ν') := by
          rw [gradient, hfd.fderiv, map_add, map_smul, map_smul,
            inner_add_left, inner_smul_left, inner_smul_left]
          simp [gradient]
        have hgrad_f₁ : gradient f₁ x =
            deriv (fun r ↦ C₀ * c_ax r) (axialCoord x) •
              EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ) :=
          gradient_comp_axialCoord hn_pos
            ((hc_ax_cd.differentiable (by decide) _).const_mul C₀)
        have hinner_f₁ : inner ℝ (gradient f₁ x) (cylLiftNormal ν') = 0 := by
          rw [hgrad_f₁, inner_smul_left, EuclideanSpace.inner_single_left]
          have h0 : (cylLiftNormal ν') ⟨0, hn_pos⟩ = 0 := by
            rw [← axialCoord_of_pos hn_pos, axialCoord_cylLiftNormal]
          simp [h0]
        have hgrad_g : gradient (g_col t) (cylCrossProj x) =
            (A * Real.exp (A * d (cylCrossProj x))) • gradient d (cylCrossProj x) := by
          have hg_fderiv : HasFDerivAt (g_col t)
              ((A * Real.exp (A * d (cylCrossProj x))) • fderiv ℝ d (cylCrossProj x))
              (cylCrossProj x) := by
            have hd_at := (hd_cd.differentiable (by simp) (cylCrossProj x)).hasFDerivAt
            have h1 := ((Real.hasDerivAt_exp (A * d (cylCrossProj x))).comp_hasFDerivAt
              (cylCrossProj x) (hd_at.const_mul A)).sub_const (1 / 2 : ℝ) |>.sub_const
              (Real.exp 1 * Real.exp (-κ * (t - (T + t₂'))))
            refine h1.congr_fderiv ?_
            ext v; simp; ring
          rw [gradient, hg_fderiv.fderiv, map_smul, ← gradient]
        have hgrad_f₂ : gradient f₂ x =
            cylLiftNormal (gradient (g_col t) (cylCrossProj x)) :=
          gradient_comp_cylCrossProj hn_pos
            (((Real.differentiable_exp _).comp (cylCrossProj x)
              ((hd_cd.differentiable (by simp) _).const_mul A)).sub_const _ |>.sub_const _)
        have hinner_f₂ : inner ℝ (gradient f₂ x) (cylLiftNormal ν') =
            A * Real.exp (A * d (cylCrossProj x)) * inner ℝ (gradient d (cylCrossProj x)) ν' := by
          rw [hgrad_f₂, hgrad_g, cylLiftNormal_def, cylLiftNormal_def,
            inner_cylCoordInsert hn_pos, mul_zero, add_zero, inner_smul_left]
          simp only [RCLike.conj_to_real]
        rw [hinner_eq, hinner_f₁, mul_zero, add_zero, hinner_f₂]
        have hfr_y : cylCrossProj x ∈ frontier Ω := (mem_cylLateralBoundary_iff.mp hx).2
        have hd_pos := (hd_fr (cylCrossProj x) hfr_y).2 ν' hν'
        have hf₁_pos : 0 < f₁ x := mul_pos hC₀_pos (hc_ax_pos (axialCoord x) hax)
        exact mul_pos hf₁_pos (mul_pos (mul_pos hA_pos (Real.exp_pos _)) hd_pos)
      linarith
    · -- PDE inequality `∂_t (Ψ - W) - Δ (Ψ - W) ≤ 0` in collar interior.
      intro t ht x hx hax hy_th _
      have hreg_W := hreg t ⟨by linarith [ht.1], ht.2⟩ x hx
        ⟨by linarith [hax.1], by linarith [hax.2]⟩
      have hΨ_dt : HasDerivAt (fun s ↦ Ψ s x)
          (C₀ * c_ax (axialCoord x) *
            (κ * Real.exp 1 * Real.exp (-κ * (t - (T + t₂'))))) t := by
        have hin : HasDerivAt (fun s ↦ -κ * (s - (T + t₂'))) (-κ) t := by
          simpa using ((hasDerivAt_id t).sub_const (T + t₂')).const_mul (-κ)
        have h1 := ((hasDerivAt_const t (Real.exp (A * d (cylCrossProj x)) - 1 / 2)).sub
          (hin.exp.const_mul (Real.exp 1))).const_mul (C₀ * c_ax (axialCoord x))
        exact h1.congr_deriv (by ring)
      let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ C₀ * c_ax (axialCoord z)
      let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ g_col t (cylCrossProj z)
      have hf₁_c2 : ContDiff ℝ 2 f₁ := by
        let L0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn_pos⟩
        have heq : f₁ = (fun r ↦ C₀ * c_ax r) ∘ L0 := funext fun z ↦ by simp [f₁, L0, hn_pos]
        rw [heq]; exact (contDiff_const.mul hc_ax_cd).comp L0.contDiff
      have hg_c2 : ContDiff ℝ 2 (g_col t) :=
        (((Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul (hd_cd.of_le (by simp)))).sub
          contDiff_const).sub contDiff_const
      have hf₂_c2 : ContDiff ℝ 2 f₂ := by
        have heq : f₂ = (g_col t) ∘ cylCrossProjCLM hn_pos :=
          funext fun z ↦ congrArg (g_col t) (cylCrossProjCLM_apply hn_pos z).symm
        rw [heq]; exact hg_c2.comp (cylCrossProjCLM hn_pos).contDiff
      have hlap_mul : Laplacian.laplacian (Ψ t) x =
          f₁ x * Laplacian.laplacian f₂ x +
            2 * inner ℝ (gradient f₁ x) (gradient f₂ x) +
            f₂ x * Laplacian.laplacian f₁ x :=
        hf₁_c2.contDiffAt.laplacian_fun_mul hf₂_c2.contDiffAt
      have hcross_zero : inner ℝ (gradient f₁ x) (gradient f₂ x) = 0 := by
        have hg1 : gradient f₁ x = deriv (fun r ↦ C₀ * c_ax r) (axialCoord x) •
            EuclideanSpace.single (⟨0, hn_pos⟩ : Fin n) (1 : ℝ) :=
          gradient_comp_axialCoord hn_pos ((hc_ax_cd.differentiable (by decide) _).const_mul C₀)
        have hg2 : gradient f₂ x = cylLiftNormal (gradient (g_col t) (cylCrossProj x)) :=
          gradient_comp_cylCrossProj hn_pos (hg_c2.differentiable (by decide) _)
        rw [hg1, hg2, inner_smul_left, EuclideanSpace.inner_single_left]
        have h0 : (cylLiftNormal (gradient (g_col t) (cylCrossProj x))) ⟨0, hn_pos⟩ = 0 := by
          rw [← axialCoord_of_pos hn_pos, axialCoord_cylLiftNormal]
        simp [h0]
      have hlap_f₁ : Laplacian.laplacian f₁ x = -(ω₀ ^ 2) * f₁ x := by
        rw [laplacian_comp_axialCoord hn_pos (g := fun r ↦ C₀ * c_ax r)
          (contDiff_const.mul hc_ax_cd)]
        have hd1 : deriv (fun r ↦ C₀ * c_ax r) = fun r ↦ -C₀ * ω₀ * Real.sin (ω₀ * (r - a)) := by
          funext r
          have hlin : HasDerivAt (fun s ↦ ω₀ * (s - a)) ω₀ r := by
            simpa using ((hasDerivAt_id r).sub_const a).const_mul ω₀
          have hd := ((Real.hasDerivAt_cos (ω₀ * (r - a))).comp r hlin |>.const_mul C₀).deriv
          dsimp only [Function.comp_def] at hd
          dsimp only [c_ax]; rw [hd]; ring
        rw [hd1]
        have hlin : HasDerivAt (fun s ↦ ω₀ * (s - a)) ω₀ (axialCoord x) := by
          simpa using ((hasDerivAt_id (axialCoord x)).sub_const a).const_mul ω₀
        have hd2 :=
          ((Real.hasDerivAt_sin (ω₀ * (axialCoord x - a))).comp (axialCoord x) hlin
            |>.const_mul (-C₀ * ω₀)).deriv
        dsimp only [Function.comp_def] at hd2
        rw [hd2]; dsimp only [f₁, c_ax]; ring
      have hlap_f₂ : Laplacian.laplacian f₂ x =
          Real.exp (A * d (cylCrossProj x)) *
            (A ^ 2 * ‖gradient d (cylCrossProj x)‖ ^ 2 +
              A * Laplacian.laplacian d (cylCrossProj x)) := by
        rw [laplacian_comp_cylCrossProj hn_pos hg_c2 x]
        let F_exp : ℝ → ℝ := fun u ↦
          Real.exp (A * u) - 1 / 2 - Real.exp 1 * Real.exp (-κ * (t - (T + t₂')))
        have hF_c2 : ContDiff ℝ 2 F_exp :=
          (((Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul contDiff_id)).sub
            contDiff_const).sub contDiff_const
        have hg_eq : g_col t = F_exp ∘ d := rfl
        rw [hg_eq, hF_c2.contDiffAt.laplacian_comp ((hd_cd.of_le (by simp)).contDiffAt)]
        have hF1 : deriv F_exp = fun u ↦ A * Real.exp (A * u) := funext fun u ↦ by
          have hlin : HasDerivAt (fun s ↦ A * s) A u := by
            simpa using (hasDerivAt_id u).const_mul A
          exact ((((hlin.exp).sub_const (1 / 2 : ℝ)).sub_const _).congr_deriv (by ring)).deriv
        have hF2 : deriv (deriv F_exp) (d (cylCrossProj x)) =
            A ^ 2 * Real.exp (A * d (cylCrossProj x)) := by
          rw [hF1]
          have hlin : HasDerivAt (fun s ↦ A * s) A (d (cylCrossProj x)) := by
            simpa using (hasDerivAt_id (d (cylCrossProj x))).const_mul A
          exact ((hlin.exp.const_mul A).congr_deriv (by ring)).deriv
        rw [hF2, hF1]; ring
      have hlap_Ψ : Laplacian.laplacian (Ψ t) x =
          f₁ x * (Real.exp (A * d (cylCrossProj x)) *
            (A ^ 2 * ‖gradient d (cylCrossProj x)‖ ^ 2 +
              A * Laplacian.laplacian d (cylCrossProj x)) - ω₀ ^ 2 * f₂ x) := by
        rw [hlap_mul, hcross_zero, mul_zero, add_zero, hlap_f₁, hlap_f₂]; ring
      have hy_W₀ : cylCrossProj x ∈ W₀ := hρ_sub (subset_closure hy_th)
      have hy_Ω : cylCrossProj x ∈ Ω := (mem_cylDomain_iff.mp hx).2
      have hd_pos_x : 0 < d (cylCrossProj x) := hW₀_pos _ ⟨hy_W₀, hy_Ω⟩
      have hexp_ge1 : 1 ≤ Real.exp (A * d (cylCrossProj x)) :=
        Real.one_le_exp (mul_nonneg hA_pos.le hd_pos_x.le)
      have hgn_ge : c₁ / 2 ≤ ‖gradient d (cylCrossProj x)‖ := hW₀_grad _ hy_W₀
      have hgn_sq : (c₁ / 2) ^ 2 ≤ ‖gradient d (cylCrossProj x)‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) hgn_ge 2
      have hΔ_ge : -C_Δ ≤ Laplacian.laplacian d (cylCrossProj x) :=
        (abs_le.mp (hd_Δ (cylCrossProj x))).1
      have hbracket : B_req ≤ A ^ 2 * ‖gradient d (cylCrossProj x)‖ ^ 2 +
          A * Laplacian.laplacian d (cylCrossProj x) := by
        have h1 : A ^ 2 * (c₁ / 2) ^ 2 ≤ A ^ 2 * ‖gradient d (cylCrossProj x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hgn_sq (sq_nonneg A)
        have h2 : -(A * C_Δ) ≤ A * Laplacian.laplacian d (cylCrossProj x) := by
          have := mul_le_mul_of_nonneg_left hΔ_ge hA_pos.le; linarith
        linarith [show B_req ≤ A ^ 2 * (c₁ / 2) ^ 2 - A * C_Δ from hA_pde]
      have hf₂_le : f₂ x ≤ Real.exp (A * d (cylCrossProj x)) := by
        dsimp only [f₂, g_col]
        linarith [mul_pos (Real.exp_pos 1) (Real.exp_pos (-κ * (t - (T + t₂'))))]
      have hκ_exp_le : κ * Real.exp 1 * Real.exp (-κ * (t - (T + t₂'))) ≤
          κ * Real.exp 1 * Real.exp (A * d (cylCrossProj x)) := by
        have he1 : Real.exp (-κ * (t - (T + t₂'))) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [ht.1]))
        exact mul_le_mul_of_nonneg_left (he1.trans hexp_ge1)
          (mul_nonneg hκ_pos.le (Real.exp_pos 1).le)
      have hf₁_pos : 0 < f₁ x := mul_pos hC₀_pos (hc_ax_pos (axialCoord x) hax)
      have hΨ_sub_le : deriv (fun s ↦ Ψ s x) t - Laplacian.laplacian (Ψ t) x ≤ 0 := by
        rw [hΨ_dt.deriv, hlap_Ψ]
        change f₁ x * (κ * Real.exp 1 * Real.exp (-κ * (t - (T + t₂')))) -
          f₁ x * (Real.exp (A * d (cylCrossProj x)) *
            (A ^ 2 * ‖gradient d (cylCrossProj x)‖ ^ 2 +
              A * Laplacian.laplacian d (cylCrossProj x)) - ω₀ ^ 2 * f₂ x) ≤ 0
        have hωf : ω₀ ^ 2 * f₂ x ≤ ω₀ ^ 2 * Real.exp (A * d (cylCrossProj x)) :=
          mul_le_mul_of_nonneg_left hf₂_le (sq_nonneg ω₀)
        have h1 : κ * Real.exp 1 * Real.exp (-κ * (t - (T + t₂'))) + ω₀ ^ 2 * f₂ x ≤
            B_req * Real.exp (A * d (cylCrossProj x)) := by
          dsimp only [B_req]; linarith
        have h2 : B_req * Real.exp (A * d (cylCrossProj x)) ≤
            Real.exp (A * d (cylCrossProj x)) *
              (A ^ 2 * ‖gradient d (cylCrossProj x)‖ ^ 2 +
                A * Laplacian.laplacian d (cylCrossProj x)) := by
          rw [mul_comm B_req]
          exact mul_le_mul_of_nonneg_left hbracket (Real.exp_pos _).le
        have hdiff : κ * Real.exp 1 * Real.exp (-κ * (t - (T + t₂'))) -
            (Real.exp (A * d (cylCrossProj x)) *
              (A ^ 2 * ‖gradient d (cylCrossProj x)‖ ^ 2 +
                A * Laplacian.laplacian d (cylCrossProj x)) - ω₀ ^ 2 * f₂ x) ≤ 0 := by linarith
        have hmul := mul_nonpos_of_nonneg_of_nonpos hf₁_pos.le hdiff
        linarith
      have hdt_sub : deriv (fun s ↦ Ψ s x - W s x) t =
          deriv (fun s ↦ Ψ s x) t - deriv (fun s ↦ W s x) t :=
        deriv_fun_sub hΨ_dt.differentiableAt hreg_W.1
      have hlap_sub : Laplacian.laplacian (fun y ↦ Ψ t y - W t y) x =
          Laplacian.laplacian (Ψ t) x - Laplacian.laplacian (W t) x := by
        have heq : (fun y ↦ Ψ t y - W t y) = Ψ t - W t := rfl
        rw [heq]
        exact (hΨ_cd_x t).contDiffAt.laplacian_sub hreg_W.2.1
      rw [hdt_sub, hlap_sub]
      linarith [hreg_W.2.2]
  -- Conclude on `[a - R_fix, a + R_fix] × closure Ω` at `t = T + (t₂' + 1)`.
  intro x hx_cl hax
  by_cases hyK₀ : cylCrossProj x ∈ K₀
  · have hge := hint_bound (T + (t₂' + 1)) ⟨by linarith, le_rfl⟩ x hx_cl
      ⟨by linarith [hax.1], by linarith [hax.2]⟩ hyK₀
    exact (mul_le_mul_of_nonneg_right hκ_heat_le_b₁ ha₀.le).trans hge
  · have hy_cl : cylCrossProj x ∈ closure Ω := by rwa [closure_cylDomain hn_pos] at hx_cl
    have hy_col : cylCrossProj x ∈ thickening ρ (frontier Ω) ∧ d (cylCrossProj x) < δ₀ := by
      by_contra hnot
      exact hyK₀ ⟨hy_cl, hnot⟩
    have hcmp := hΨ_le_W (T + (t₂' + 1)) ⟨by linarith, le_rfl⟩ x hx_cl
      ⟨by linarith [hax.1], by linarith [hax.2]⟩ (subset_closure hy_col.1) hy_col.2.le
    have hd_nn : 0 ≤ d (cylCrossProj x) := by
      by_cases hfr : cylCrossProj x ∈ frontier Ω
      · rw [(hd_fr _ hfr).1]
      · have hyΩ : cylCrossProj x ∈ Ω := by
          have h1 : cylCrossProj x ∈ closure Ω \ frontier Ω := ⟨hy_cl, hfr⟩
          rwa [closure_sdiff_frontier, hΩ.isOpen.interior_eq] at h1
        exact (hW₀_pos _ ⟨hρ_sub (subset_closure hy_col.1), hyΩ⟩).le
    have hg_ge : (1 / 4 : ℝ) ≤ g_col (T + (t₂' + 1)) (cylCrossProj x) := by
      dsimp only [g_col]
      have hsub_t : T + (t₂' + 1) - (T + t₂') = 1 := by ring
      rw [hsub_t, mul_one, Real.exp_neg]
      dsimp only [κ]
      rw [Real.exp_log (by positivity : (0 : ℝ) < 4 * Real.exp 1)]
      have hterm : Real.exp 1 * (4 * Real.exp 1)⁻¹ = 1 / 4 := by
        field_simp [(Real.exp_pos 1).ne']
      have hexp_ge : 1 ≤ Real.exp (A * d (cylCrossProj x)) :=
        Real.one_le_exp (mul_nonneg hA_pos.le hd_nn)
      linarith
    have hc_ge : cos_min ≤ c_ax (axialCoord x) := by
      dsimp only [cos_min, c_ax, ω₀]
      have habs : |Real.pi / (2 * (R_fix + 1)) * (axialCoord x - a)| ≤
          Real.pi / 2 * (R_fix / (R_fix + 1)) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have h1 : |axialCoord x - a| ≤ R_fix := abs_le.mpr ⟨by linarith [hax.1],
          by linarith [hax.2]⟩
        have h2 : Real.pi / (2 * (R_fix + 1)) * R_fix = Real.pi / 2 * (R_fix / (R_fix + 1)) := by
          field_simp
        have h3 := mul_le_mul_of_nonneg_left h1
          (by positivity : (0 : ℝ) ≤ Real.pi / (2 * (R_fix + 1)))
        linarith
      rw [← Real.cos_abs (Real.pi / (2 * (R_fix + 1)) * (axialCoord x - a))]
      have hfrac_le1 : R_fix / (R_fix + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hpi_le : Real.pi / 2 * (R_fix / (R_fix + 1)) ≤ Real.pi := by
        have h1 := mul_le_mul_of_nonneg_left hfrac_le1 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        linarith [Real.pi_pos]
      refine Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans hpi_le⟩ ⟨by positivity, hpi_le⟩ habs
    have hΨ_ge : κ_heat * a₀ ≤ Ψ (T + (t₂' + 1)) x := by
      calc κ_heat * a₀ = C₀ * cos_min * (1 / 4) := by dsimp [κ_heat, C₀]; ring
        _ ≤ C₀ * c_ax (axialCoord x) * g_col (T + (t₂' + 1)) (cylCrossProj x) := by
          have h1 : C₀ * cos_min ≤ C₀ * c_ax (axialCoord x) :=
            mul_le_mul_of_nonneg_left hc_ge hC₀_pos.le
          exact mul_le_mul h1 hg_ge (by positivity) (mul_nonneg hC₀_pos.le (by linarith))
    linarith

/-- **Quantitative cylindrical positivity propagation up to the lateral boundary.**
For ambient dimension `n ≥ 2`, any smooth connected cross-section `Ω`, and fixed slab half-width
`R_fix > 0`, there exist an interior cross-section point `y₀ ∈ Ω`, a ball radius `r_ball > 0`, a
waiting time `τ ∈ (1, 2)`, and a uniform positivity constant `κ_heat > 0` (independent of `T`,
`a`, `a₀`, `W`, and `E`) such that for every `a : ℝ`, `closedBall (cylCoordInsert y₀ a) r_ball`
lies in `{x ∈ cylDomain Ω | axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2)}`, and any
nonnegative jointly continuous function `W` on
`Icc T (T + τ) ×ˢ {x ∈ closure (cylDomain Ω) | axialCoord x ∈ Icc (a - R_fix - 2) (a + R_fix + 2)}`
that is time-differentiable and spatially `C²` with `∂_t W - Δ W ≥ 0` on the interior slab
`Ioo T (T + τ) ×ˢ {x ∈ cylDomain Ω | axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2)}`, is
spatially `C¹` with nonpositive inward lateral normal derivative `⟪∇ (W t) x, cylLiftNormal ν'⟫ ≤ 0`
for `t ∈ Ioo T (T + τ)` and `x ∈ cylLateralBoundary Ω` with
`axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2)`, and satisfies `W T x ≥ a₀ > 0` on a measurable
subset `E ⊆ ball (cylCoordInsert y₀ a) r_ball` with
`volume (ball (cylCoordInsert y₀ a) r_ball) ≤ 2 * volume E`, obeys `W (T + τ) x ≥ κ_heat * a₀` for
all `x ∈ closure (cylDomain Ω)` with `axialCoord x ∈ Icc (a - R_fix) (a + R_fix)`. -/
theorem cyl_heat_positivity (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothConnectedDomain Ω)
    {R_fix : ℝ} (hR : 0 < R_fix) :
    ∃ (y₀ : EuclideanSpace ℝ (Fin (n - 1))) (r_ball τ κ_heat : ℝ),
      y₀ ∈ Ω ∧ 0 < r_ball ∧ 1 < τ ∧ τ < 2 ∧ 0 < κ_heat ∧
      (∀ a : ℝ, closedBall (cylCoordInsert y₀ a) r_ball ⊆
        {x ∈ cylDomain Ω | axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2)}) ∧
      ∀ (T a a₀ : ℝ) (W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
        (E : Set (EuclideanSpace ℝ (Fin n))),
        0 < a₀ →
        MeasurableSet E →
        E ⊆ ball (cylCoordInsert y₀ a) r_ball →
        volume (ball (cylCoordInsert y₀ a) r_ball) ≤ 2 * volume E →
        ContinuousOn (Function.uncurry W)
          (Icc T (T + τ) ×ˢ
            {x ∈ closure (cylDomain Ω) | axialCoord x ∈ Icc (a - R_fix - 2) (a + R_fix + 2)}) →
        (∀ t ∈ Icc T (T + τ), ∀ x ∈ closure (cylDomain Ω),
          axialCoord x ∈ Icc (a - R_fix - 2) (a + R_fix + 2) → 0 ≤ W t x) →
        (∀ t ∈ Ioo T (T + τ), ∀ x ∈ cylDomain Ω,
          axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2) →
          DifferentiableAt ℝ (fun s ↦ W s x) t ∧ ContDiffAt ℝ 2 (W t) x ∧
          0 ≤ deriv (fun s ↦ W s x) t - Laplacian.laplacian (W t) x) →
        (∀ t ∈ Ioo T (T + τ), ∀ x ∈ cylLateralBoundary Ω,
          axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2) →
          ContDiffAt ℝ 1 (W t) x ∧
          ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)), HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
            inner ℝ (gradient (W t) x) (cylLiftNormal ν') ≤ 0) →
        (∀ x ∈ E, a₀ ≤ W T x) →
        ∀ x ∈ closure (cylDomain Ω), axialCoord x ∈ Icc (a - R_fix) (a + R_fix) →
          κ_heat * a₀ ≤ W (T + τ) x := by
  have hn_pos : 0 < n := by omega
  obtain ⟨y₀, hy₀⟩ := hΩ.nonempty
  obtain ⟨d, W₀, C_d, C_g, C_Δ, c₁, ρ, m₀, hd_cd, _, _, hC_Δ, hc₁_pos, hρ_pos, hm₀_pos,
    hd_bounds, hd_fr, hW₀_open, _, hρ_sub, hW₀_grad, hW₀_pos, hd_wall⟩ :=
    exists_smooth_collar_function hΩ.isSmoothBoundedDomain
  -- Collar parameters `ω₀`, `κ`, `A`, `δ₀ = 1 / A`.
  let ω₀ : ℝ := Real.pi / (2 * (R_fix + 1))
  have hω₀_pos : 0 < ω₀ := by dsimp [ω₀]; positivity
  let κ : ℝ := Real.log (4 * Real.exp 1)
  have hκ_pos : 0 < κ := Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
  let B_req : ℝ := ω₀ ^ 2 + κ * Real.exp 1
  have hB_pos : 0 < B_req := by positivity
  let A : ℝ := max (2 / m₀) (max (8 * C_Δ / c₁ ^ 2) (4 * (√B_req + 1) / c₁))
  have hA_pos : 0 < A := by
    have hpos3 : 0 < 4 * (√B_req + 1) / c₁ := by positivity
    exact lt_of_lt_of_le hpos3 ((le_max_right _ _).trans (le_max_right _ _))
  have hA_m₀ : 2 / m₀ ≤ A := le_max_left _ _
  have hδ₀_pos : 0 < 1 / A := by positivity
  have hδ₀_lt : 1 / A < m₀ := by
    rw [div_lt_iff₀ hA_pos]
    have hmul : 2 ≤ A * m₀ := (div_le_iff₀ hm₀_pos).mp hA_m₀
    linarith
  have hA_pde : B_req ≤ A ^ 2 * (c₁ / 2) ^ 2 - A * C_Δ := by
    have hA_c1 : 8 * C_Δ / c₁ ^ 2 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have hA_b : 4 * (√B_req + 1) / c₁ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    have hmul1 : 8 * C_Δ ≤ A * c₁ ^ 2 := (div_le_iff₀ (by positivity)).mp hA_c1
    have hmul2 : 4 * (√B_req + 1) ≤ A * c₁ := (div_le_iff₀ hc₁_pos).mp hA_b
    have hsq2 : 16 * B_req ≤ (A * c₁) ^ 2 := by
      have h1 : 4 * √B_req ≤ A * c₁ := by linarith
      nlinarith [Real.sq_sqrt hB_pos.le, Real.sqrt_nonneg B_req]
    nlinarith [hA_pos, sq_nonneg c₁]
  let δ₀ : ℝ := 1 / A
  -- Interior compact set `K₀ ⊆ Ω` and unshifted interior slab `K_int₀ ⊆ G₀`.
  let K₀ : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
    closure Ω \ (thickening ρ (frontier Ω) ∩ {y | d y < δ₀})
  have hK₀_comp : IsCompact K₀ :=
    hΩ.isSmoothBoundedDomain.isCompact_closure.of_isClosed_subset
      (isClosed_closure.sdiff
        (isOpen_thickening.inter (isOpen_lt hd_cd.continuous continuous_const)))
      sdiff_subset
  have hK₀_sub_Ω : K₀ ⊆ Ω := fun y hy ↦ by
    have hnot_fr : y ∉ frontier Ω := fun hfr ↦
      hy.2 ⟨self_subset_thickening hρ_pos _ hfr, by
        change d y < δ₀; rw [(hd_fr y hfr).1]; exact hδ₀_pos⟩
    have h1 : y ∈ closure Ω \ frontier Ω := ⟨hy.1, hnot_fr⟩
    rwa [closure_sdiff_frontier, hΩ.isOpen.interior_eq] at h1
  let G₀ : Set (EuclideanSpace ℝ (Fin n)) := cylSlice Ω (Ioo (-R_fix - 2) (R_fix + 2))
  have hG₀_open : IsOpen G₀ := isOpen_cylSlice hΩ.isOpen isOpen_Ioo
  have hG₀_conn : IsConnected G₀ :=
    isConnected_cylSlice hn_pos hΩ.isConnected (isConnected_Ioo (by linarith))
  let K_int₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    (cylSplitEquiv hn_pos).symm '' (K₀ ×ˢ Icc (-R_fix - 1) (R_fix + 1))
  have hK_int₀_comp : IsCompact K_int₀ :=
    (hK₀_comp.prod isCompact_Icc).image (cylSplitEquiv hn_pos).symm.continuous
  have hK_int₀_sub : K_int₀ ⊆ G₀ := by
    rintro _ ⟨⟨y, s⟩, ⟨hyK₀, hs⟩, rfl⟩
    rw [cylSplitEquiv_symm_apply]
    exact mem_cylSlice_iff.mpr ⟨mem_cylDomain_iff.mpr ⟨hn_pos, by
      rw [cylCrossProj_cylCoordInsert hn_pos]; exact hK₀_sub_Ω hyK₀⟩, by
      rw [axialCoord_cylCoordInsert hn_pos]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  let p₀ : EuclideanSpace ℝ (Fin n) := cylCoordInsert y₀ 0
  have hp₀_G₀ : p₀ ∈ G₀ :=
    mem_cylSlice_iff.mpr ⟨mem_cylDomain_iff.mpr ⟨hn_pos, by
      rw [cylCrossProj_cylCoordInsert hn_pos]; exact hy₀⟩, by
      rw [axialCoord_cylCoordInsert hn_pos]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, N, hr_pos, hp₀_cb, hchain⟩ :=
    exists_uniform_ball_chain_of_isCompact hG₀_open hG₀_conn hK_int₀_comp hK_int₀_sub hp₀_G₀
  -- Pick `M : ℕ` so `s₁ = 1 / (2 * M)` satisfies both the heat step bound and `t₂' ≤ 1 / 2`.
  let M : ℕ := max (max 1 (N + 2)) (Nat.ceil ((n : ℝ) / (15 * r / 16) ^ 2) + 1)
  have hM_ge1 : 1 ≤ M := le_trans (le_max_left 1 (N + 2)) (le_max_left _ _)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_N : N + 2 ≤ M := le_trans (le_max_right 1 (N + 2)) (le_max_left _ _)
  let s₁ : ℝ := 1 / (2 * (M : ℝ))
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; positivity
  have hs₁_le : s₁ ≤ (15 * r / 16) ^ 2 / (2 * (n : ℝ)) := by
    have hceil : (n : ℝ) / (15 * r / 16) ^ 2 ≤ M := by
      have h1 : (n : ℝ) / (15 * r / 16) ^ 2 ≤ Nat.ceil ((n : ℝ) / (15 * r / 16) ^ 2) :=
        Nat.le_ceil _
      have h2 : Nat.ceil ((n : ℝ) / (15 * r / 16) ^ 2) + 1 ≤ M := le_max_right _ _
      have h3 : (Nat.ceil ((n : ℝ) / (15 * r / 16) ^ 2) : ℝ) ≤ M := by exact_mod_cast (by omega :
        Nat.ceil ((n : ℝ) / (15 * r / 16) ^ 2) ≤ M)
      linarith
    dsimp only [s₁]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (15 * r / 16) ^ 2)).mp hceil
    nlinarith
  let t₂' : ℝ := ((N + 2 : ℕ) : ℝ) * (s₁ / 2)
  have ht₂'_pos : 0 < t₂' := by dsimp [t₂']; positivity
  have ht₂'_le : t₂' ≤ 1 / 2 := by
    have hNM : ((N + 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_N
    dsimp only [t₂', s₁]
    have h1 : ((N + 2 : ℕ) : ℝ) * (1 / (2 * (M : ℝ)) / 2) =
        ((N + 2 : ℕ) : ℝ) / (4 * (M : ℝ)) := by ring
    rw [h1, div_le_iff₀ (by positivity)]
    linarith
  let τ : ℝ := t₂' + 1
  have hτ_gt1 : 1 < τ := by dsimp [τ]; linarith
  have hτ_lt2 : τ < 2 := by dsimp [τ]; linarith
  let c' : ℝ := min (heatBallStepConst n r s₁) 1
  have hc'_pos : 0 < c' := lt_min (heatBallStepConst_pos hn_pos hr_pos hs₁_pos) zero_lt_one
  let K_hold : ℕ := 4 * M - 1
  let b₁ : ℝ := c' ^ (K_hold + 1) * c' ^ (N + 1)
  have hb₁_pos : 0 < b₁ := mul_pos (pow_pos hc'_pos _) (pow_pos hc'_pos _)
  let cos_min : ℝ := Real.cos (Real.pi / 2 * (R_fix / (R_fix + 1)))
  have hcos_min_pos : 0 < cos_min := by
    apply Real.cos_pos_of_mem_Ioo
    have hfrac_lt : R_fix / (R_fix + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hfrac_pos : 0 < R_fix / (R_fix + 1) := by positivity
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let κ_heat : ℝ := (b₁ / (4 * Real.exp 1)) * cos_min
  have hκ_heat_pos : 0 < κ_heat := by dsimp [κ_heat]; positivity
  refine ⟨y₀, r / 32, τ, κ_heat, hy₀, by positivity, hτ_gt1, hτ_lt2, hκ_heat_pos, ?_, ?_⟩
  · -- Ball around `cylCoordInsert y₀ a` lies in the shifted slab.
    intro a x hx
    let svec : EuclideanSpace ℝ (Fin n) := cylCoordInsert 0 a
    have hx0 : x - svec ∈ closedBall p₀ r := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub : x - svec - p₀ = x - cylCoordInsert y₀ a := by
        dsimp only [svec, p₀]
        have hadd : cylCoordInsert y₀ 0 + cylCoordInsert 0 a = cylCoordInsert y₀ a := by
          rw [← cylCoordInsert_add, add_zero, zero_add]
        rw [← hadd]; abel
      rw [hsub, ← dist_eq_norm]
      exact (mem_closedBall.mp hx).trans (by linarith)
    have hmem0 := mem_cylSlice_iff.mp (hp₀_cb hx0)
    have hcross : cylCrossProj (x - svec) = cylCrossProj x := by
      rw [sub_eq_add_neg, cylCrossProj_add, ← neg_one_smul ℝ svec, cylCrossProj_smul,
        cylCrossProj_cylCoordInsert hn_pos, smul_zero, add_zero]
    have hax : axialCoord (x - svec) = axialCoord x - a := by
      rw [sub_eq_add_neg, axialCoord_add, ← neg_one_smul ℝ svec, axialCoord_smul,
        axialCoord_cylCoordInsert hn_pos]
      ring
    refine ⟨mem_cylDomain_iff.mpr ⟨hn_pos, ?_⟩, ?_⟩
    · rw [← hcross]; exact (mem_cylDomain_iff.mp hmem0.1).2
    · rw [hax] at hmem0; exact ⟨by linarith [hmem0.2.1], by linarith [hmem0.2.2]⟩
  · -- Main propagation proof for arbitrary `T, a, a₀, W, E`.
    intro T a a₀ W E ha₀ hE_meas hE_sub hE_vol hcont hnonneg hreg hlat hinit
    let svec : EuclideanSpace ℝ (Fin n) := cylCoordInsert 0 a
    have hcross_shift : ∀ z : EuclideanSpace ℝ (Fin n),
        cylCrossProj (z + svec) = cylCrossProj z := fun z ↦ by
      rw [cylCrossProj_add, cylCrossProj_cylCoordInsert hn_pos, add_zero]
    have hax_shift : ∀ z : EuclideanSpace ℝ (Fin n),
        axialCoord (z + svec) = axialCoord z + a := fun z ↦ by
      rw [axialCoord_add, axialCoord_cylCoordInsert hn_pos]
    have hp₀_shift : p₀ + svec = cylCoordInsert y₀ a := by
      dsimp only [p₀, svec]; rw [← cylCoordInsert_add, add_zero, zero_add]
    let G_a : Set (EuclideanSpace ℝ (Fin n)) :=
      {x ∈ cylDomain Ω | axialCoord x ∈ Ioo (a - R_fix - 2) (a + R_fix + 2)}
    have hG_shift : ∀ z ∈ G₀, z + svec ∈ G_a := fun z hz ↦ by
      have hz' := mem_cylSlice_iff.mp hz
      refine ⟨mem_cylDomain_iff.mpr ⟨hn_pos, ?_⟩, ?_⟩
      · rw [hcross_shift]; exact (mem_cylDomain_iff.mp hz'.1).2
      · rw [hax_shift]; exact ⟨by linarith [hz'.2.1], by linarith [hz'.2.2]⟩
    -- Step 1: interior lower bound `b₁ * a₀ ≤ W t x` on
    -- `[T + t₂', T + τ] × (K₀ × [a - R_fix - 1, a + R_fix + 1])`.
    have hint_bound : ∀ t ∈ Icc (T + t₂') (T + τ), ∀ x ∈ closure (cylDomain Ω),
        axialCoord x ∈ Icc (a - R_fix - 1) (a + R_fix + 1) →
        cylCrossProj x ∈ K₀ → b₁ * a₀ ≤ W t x := by
      intro t ht x hx_cl hax hx_K₀
      let x₀_pt : EuclideanSpace ℝ (Fin n) := x - svec
      have hx₀_K : x₀_pt ∈ K_int₀ := by
        refine ⟨(cylCrossProj x, axialCoord x - a),
          ⟨hx_K₀, by linarith [hax.1], by linarith [hax.2]⟩, ?_⟩
        rw [cylSplitEquiv_symm_apply]
        apply (cylSplitEquiv hn_pos).injective
        rw [cylSplitEquiv_apply, cylSplitEquiv_apply, cylCrossProj_cylCoordInsert hn_pos,
          axialCoord_cylCoordInsert hn_pos]
        refine Prod.ext ?_ ?_
        · symm; dsimp only [x₀_pt]
          rw [sub_eq_add_neg, cylCrossProj_add, ← neg_one_smul ℝ svec, cylCrossProj_smul,
            cylCrossProj_cylCoordInsert hn_pos, smul_zero, add_zero]
        · symm; dsimp only [x₀_pt]
          rw [sub_eq_add_neg, axialCoord_add, ← neg_one_smul ℝ svec, axialCoord_smul,
            axialCoord_cylCoordInsert hn_pos]; ring
      obtain ⟨pts₀, hp0, hpl, hpG, hps⟩ := hchain x₀_pt hx₀_K
      let pts : Fin (N + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ pts₀ i + svec
      have hpts0 : pts 0 = cylCoordInsert y₀ a := by dsimp [pts]; rw [hp0, hp₀_shift]
      have hptsl : pts (Fin.last N) = x := by dsimp [pts]; rw [hpl]; dsimp [x₀_pt]; abel
      have hptsG : ∀ i, closedBall (pts i) r ⊆ G_a := fun i w hw ↦ by
        have hw0 : w - svec ∈ closedBall (pts₀ i) r := by
          rw [mem_closedBall, dist_eq_norm]
          have : w - svec - pts₀ i = w - pts i := by dsimp [pts]; abel
          rw [this, ← dist_eq_norm]; exact mem_closedBall.mp hw
        simpa using hG_shift (w - svec) (hpG i hw0)
      have hptss : ∀ i : Fin N, dist (pts i.succ) (pts i.castSucc) ≤ r / 8 := fun i ↦ by
        simpa [pts, dist_add_right] using hps i
      have hG_sub_cl : G_a ⊆ {z ∈ closure (cylDomain Ω) |
          axialCoord z ∈ Icc (a - R_fix - 2) (a + R_fix + 2)} := fun z hz ↦
        ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
      have hchain_ge := heat_ball_chain_prop hn_pos (G := G_a) hr_pos hs₁_pos hs₁_le ha₀
        (by dsimp [τ, t₂']; linarith) hptsG hptss hE_meas (by rwa [hpts0])
        (by rwa [hpts0]) (hcont.mono (prod_mono Subset.rfl hG_sub_cl))
        (fun s hs z hz ↦ hnonneg s hs z (subset_closure hz.1) ⟨hz.2.1.le, hz.2.2.le⟩)
        (fun s hs z hz ↦ hreg s hs z hz.1 hz.2) hinit
      rw [hptsl] at hchain_ge
      let t₁ : ℝ := T + ((N + 1 : ℕ) : ℝ) * (s₁ / 2)
      have ht₁_ge : T ≤ t₁ := by
        dsimp only [t₁]
        linarith [show (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (s₁ / 2) by positivity]
      have ht_end_eq : t₁ + ((K_hold + 2 : ℕ) : ℝ) * (s₁ / 2) = T + τ := by
        have hK1 : K_hold + 1 = 4 * M := Nat.sub_add_cancel (by omega : 1 ≤ 4 * M)
        dsimp only [t₁, τ, t₂', s₁]
        have hcast : ((K_hold + 2 : ℕ) : ℝ) = (4 * (M : ℝ)) + 1 := by
          have : K_hold + 2 = 4 * M + 1 := by omega
          rw [this]; push_cast; ring
        rw [hcast]; push_cast; field_simp [hM_pos.ne']; ring
      have ht_lo_eq : t₁ + s₁ / 2 = T + t₂' := by
        dsimp only [t₁, t₂']; push_cast; ring
      have hsub_t : Icc t₁ (t₁ + ((K_hold + 2 : ℕ) : ℝ) * (s₁ / 2)) ⊆ Icc T (T + τ) := by
        rw [ht_end_eq]; exact Icc_subset_Icc_left ht₁_ge
      have hcb_x : closedBall x r ⊆ G_a := by rw [← hptsl]; exact hptsG (Fin.last N)
      have hhold_ge := heat_ball_hold hn_pos hr_pos hs₁_pos hs₁_le
        (mul_pos (pow_pos hc'_pos (N + 1)) ha₀) K_hold
        (hcont.mono (prod_mono hsub_t (hcb_x.trans hG_sub_cl)))
        (fun s hs z hz ↦ hnonneg s (hsub_t hs) z (subset_closure (hcb_x hz).1)
          ⟨(hcb_x hz).2.1.le, (hcb_x hz).2.2.le⟩)
        (fun s hs z hz ↦ hreg s ⟨lt_of_le_of_lt ht₁_ge hs.1,
          by have h2 := hs.2; rwa [ht_end_eq] at h2⟩ z
          (hcb_x (ball_subset_closedBall hz)).1 (hcb_x (ball_subset_closedBall hz)).2)
        hchain_ge t ⟨by rw [ht_lo_eq]; exact ht.1, by rw [ht_end_eq]; exact ht.2⟩
        x (mem_closedBall_self (by positivity))
      simpa [b₁, mul_assoc] using hhold_ge
    -- Steps 2 & 3: collar barrier up to `∂Ω` via `cyl_heat_collar_step`.
    exact cyl_heat_collar_step hn hΩ hR hd_cd hc₁_pos hρ_pos
      (fun y ↦ (hd_bounds y).2.2) hd_fr hρ_sub hW₀_grad hW₀_pos hd_wall
      hA_pos hδ₀_lt hA_pde ht₂'_pos ha₀ hb₁_pos hcont hnonneg hreg hlat hint_bound

end CylHeatPositivity

end TauCeti.PDE

end
