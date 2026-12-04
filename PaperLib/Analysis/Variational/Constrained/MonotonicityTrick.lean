module

public import PaperLib.Analysis.Variational.Constrained.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

import PaperLib.Analysis.Variational.Constrained.Spray
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Order.UpperLower

/-!
# Mountain-Pass Path Space and Jeanjean Monotonicity Trick on $S_\mu$

Domain-general mountain-pass path geometry and Jeanjean's monotonicity trick on Hilbert-sphere
constraint manifolds $S_\mu = \{u \in E \mid \|\iota u\|_H^2 = \mu\}$ induced by
$\iota : E \to_L H$:

1. **Mountain-pass path space and homotopy stability**: constrained path space `mountainPassPaths`,
   minimax level `mountainPassLevel`, endpoint bounds, path-connectedness of $S_\mu$ when
   $2 \le \mathrm{rank}_\mathbb{R}(E)$, and identification with a $1$-dim `HomotopyStableFamily`.
2. **$S_\mu$-restricted coercivity and monotonicity trick**: coercivity characterization on subsets
   `tendsto_norm_atTop_inf_principal_iff_sublevel_bounded`, antitonicity and a.e. differentiability
   of $\rho \mapsto c(A - \rho B)$, and bounded-top minimizing path sequences under
   $S_\mu$-restricted coercivity.

## Main declarations

- `ConstrainedVariational.mountainPassPaths`, `ConstrainedVariational.mountainPassPaths_def`,
  `ConstrainedVariational.mem_mountainPassPaths_iff`, `ConstrainedVariational.mountainPassLevel`,
  `ConstrainedVariational.mountainPassLevel_def`,
  `ConstrainedVariational.max_le_sSup_range_of_mem_mountainPassPaths`,
  `ConstrainedVariational.bddBelow_mountainPass_sup`,
  `ConstrainedVariational.max_le_mountainPassLevel`,
  `ConstrainedVariational.nonempty_mountainPassPaths`,
  `ConstrainedVariational.nonempty_mountainPassPaths_of_not_finiteDimensional`,
  `ConstrainedVariational.mountainPassPaths_homotopyStableFamily`,
  `ConstrainedVariational.mountainPassLevel_eq_homotopyStable_inf`.
- `ConstrainedVariational.tendsto_norm_atTop_inf_principal_iff_sublevel_bounded`,
  `ConstrainedVariational.tendsto_norm_atTop_inf_principal_of_tendsto`,
  `ConstrainedVariational.antitoneOn_mountainPassLevel`,
  `ConstrainedVariational.ae_differentiableAt_mountainPassLevel`,
  `ConstrainedVariational.deriv_mountainPassLevel_nonpos`,
  `ConstrainedVariational.exists_boundedTop_mountainPassPaths_of_map`,
  `ConstrainedVariational.exists_boundedTop_mountainPassPaths`.
-/

public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace Topology

open PaperLib.ConstrainedVariational

namespace ConstrainedVariational

/-! ### Mountain-pass path space and homotopy stability -/

section MountainPassPaths

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- The mountain-pass path space
$\Gamma = \{\gamma \in C([0, 1], S_\mu) \mid \gamma(0) = w_1,\; \gamma(1) = w_2\}$
joining $w_1$ and $w_2$ inside the constraint manifold $S_\mu$. -/
def mountainPassPaths (ι : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E) : Set C(Set.Icc (0 : ℝ) 1, E) :=
  {γ | (∀ t, γ t ∈ constraintManifold ι μ) ∧
    γ ⟨0, by norm_num⟩ = w₁ ∧ γ ⟨1, by norm_num⟩ = w₂}

/-- Definitional equality expanding `ConstrainedVariational.mountainPassPaths`. -/
theorem mountainPassPaths_def (ι : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E) :
    mountainPassPaths ι μ w₁ w₂ =
      {γ | (∀ t, γ t ∈ constraintManifold ι μ) ∧
        γ ⟨0, by norm_num⟩ = w₁ ∧ γ ⟨1, by norm_num⟩ = w₂} := by
  rfl

/-- Membership characterization for `ConstrainedVariational.mountainPassPaths`. -/
@[simp, grind =]
theorem mem_mountainPassPaths_iff (ι : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E)
    (γ : C(Set.Icc (0 : ℝ) 1, E)) :
    γ ∈ mountainPassPaths ι μ w₁ w₂ ↔
      (∀ t, γ t ∈ constraintManifold ι μ) ∧
        γ ⟨0, by norm_num⟩ = w₁ ∧ γ ⟨1, by norm_num⟩ = w₂ := by
  exact Iff.rfl

/-- The mountain-pass minimax level
$c(\Phi) = \inf_{\gamma \in \Gamma} \sup_{t \in [0, 1]} \Phi(\gamma(t))$
over paths joining $w_1$ and $w_2$ in $S_\mu$. -/
noncomputable def mountainPassLevel (ι : E →L[ℝ] H) (μ : ℝ) (Φ : E → ℝ) (w₁ w₂ : E) : ℝ :=
  sInf {m | ∃ γ ∈ mountainPassPaths ι μ w₁ w₂, m = sSup (Set.range (Φ ∘ γ))}

/-- Definitional equality expanding `ConstrainedVariational.mountainPassLevel`. -/
theorem mountainPassLevel_def (ι : E →L[ℝ] H) (μ : ℝ) (Φ : E → ℝ) (w₁ w₂ : E) :
    mountainPassLevel ι μ Φ w₁ w₂ =
      sInf {m | ∃ γ ∈ mountainPassPaths ι μ w₁ w₂, m = sSup (Set.range (Φ ∘ γ))} := by
  rfl

private lemma bddAbove_range_comp_of_mem_mountainPassPaths {ι : E →L[ℝ] H} {μ : ℝ} {Φ : E → ℝ}
    {w₁ w₂ : E} (hΦ : ContinuousOn Φ (constraintManifold ι μ))
    {γ : C(Set.Icc (0 : ℝ) 1, E)} (hγ : γ ∈ mountainPassPaths ι μ w₁ w₂) :
    BddAbove (Set.range (Φ ∘ γ)) := by
  have hcont : Continuous (Φ ∘ γ) :=
    hΦ.comp_continuous γ.continuous ((mem_mountainPassPaths_iff ι μ w₁ w₂ γ).mp hγ).1
  exact (isCompact_range hcont).bddAbove

/-- For any functional $\Phi$ continuous on $S_\mu$ and any path $\gamma \in \Gamma$, the path
supremum $\sup_{t \in [0, 1]} \Phi(\gamma(t))$ dominates $\max(\Phi(w_1), \Phi(w_2))$. -/
theorem max_le_sSup_range_of_mem_mountainPassPaths {ι : E →L[ℝ] H} {μ : ℝ} {Φ : E → ℝ}
    {w₁ w₂ : E} (hΦ : ContinuousOn Φ (constraintManifold ι μ))
    {γ : C(Set.Icc (0 : ℝ) 1, E)} (hγ : γ ∈ mountainPassPaths ι μ w₁ w₂) :
    max (Φ w₁) (Φ w₂) ≤ sSup (Set.range (Φ ∘ γ)) := by
  have hbdd := bddAbove_range_comp_of_mem_mountainPassPaths hΦ hγ
  obtain ⟨_, hw₁, hw₂⟩ := (mem_mountainPassPaths_iff ι μ w₁ w₂ γ).mp hγ
  refine max_le ?_ ?_
  · rw [← hw₁]; exact le_csSup hbdd ⟨⟨0, by norm_num⟩, rfl⟩
  · rw [← hw₂]; exact le_csSup hbdd ⟨⟨1, by norm_num⟩, rfl⟩

/-- The set of path suprema defining `ConstrainedVariational.mountainPassLevel` is bounded below
by $\max(\Phi(w_1), \Phi(w_2))$ whenever $\Phi$ is continuous on $S_\mu$. -/
theorem bddBelow_mountainPass_sup (ι : E →L[ℝ] H) (μ : ℝ) {Φ : E → ℝ} (w₁ w₂ : E)
    (hΦ : ContinuousOn Φ (constraintManifold ι μ)) :
    BddBelow {m | ∃ γ ∈ mountainPassPaths ι μ w₁ w₂, m = sSup (Set.range (Φ ∘ γ))} := by
  refine ⟨max (Φ w₁) (Φ w₂), ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact max_le_sSup_range_of_mem_mountainPassPaths hΦ hγ

/-- Whenever $\Gamma$ is nonempty and $\Phi$ is continuous on $S_\mu$,
$\max(\Phi(w_1), \Phi(w_2)) \le c(\Phi)$. -/
theorem max_le_mountainPassLevel {ι : E →L[ℝ] H} {μ : ℝ} {Φ : E → ℝ} {w₁ w₂ : E}
    (hΦ : ContinuousOn Φ (constraintManifold ι μ))
    (hΓ : (mountainPassPaths ι μ w₁ w₂).Nonempty) :
    max (Φ w₁) (Φ w₂) ≤ mountainPassLevel ι μ Φ w₁ w₂ := by
  rw [mountainPassLevel_def]
  obtain ⟨γ₀, hγ₀⟩ := hΓ
  refine le_csInf ⟨sSup (Set.range (Φ ∘ γ₀)), γ₀, hγ₀, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact max_le_sSup_range_of_mem_mountainPassPaths hΦ hγ

private noncomputable def euclidFinOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)

/-- The family of image sets $\{\gamma([0, 1]) \mid \gamma \in \Gamma\}$ is a $1$-dimensional
homotopy-stable family in $S_\mu$ with boundary $\{w_1, w_2\}$. -/
theorem mountainPassPaths_homotopyStableFamily (ι : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E) :
    HomotopyStableFamily ι μ 1 {w₁, w₂}
      {A : Set E | ∃ γ ∈ mountainPassPaths ι μ w₁ w₂, Set.range γ = A} := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  let D₀ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 = 0 ∨ x 0 = 1}
  have hsub : D₀ ⊆ D := fun x hx ↦ by rcases hx with h0 | h1 <;> simp [D, *]
  let η₀ : D₀ → E := fun x ↦ if x.1 0 < 1 / 2 then w₁ else w₂
  have hD_comp : IsCompact D :=
    euclidFinOneEquivReal.isCompact_preimage.mpr isCompact_Icc
  have hD₀_closed : IsClosed D₀ := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    exact (isClosed_eq hc continuous_const).union (isClosed_eq hc continuous_const)
  have hη₀_cont : Continuous η₀ := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hcoord : Continuous (fun y : D₀ ↦ y.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val
    rcases x.2 with hx0 | hx1
    · have hlt : x.1 0 < 1 / 2 := by linarith
      have hev : ∀ᶠ y in 𝓝 x, η₀ y = w₁ := by
        filter_upwards [(isOpen_Iio.preimage hcoord).mem_nhds hlt] with y hy
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
      exact (continuousAt_const (y := w₁)).congr (Filter.Eventually.mono hev fun _ h ↦ h.symm)
    · have hhalf : 1 / 2 < x.1 0 := by linarith
      have hev : ∀ᶠ y in 𝓝 x, η₀ y = w₂ := by
        filter_upwards [(isOpen_Ioi.preimage hcoord).mem_nhds hhalf] with y hy
        exact ite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt_of_gt h)
      exact (continuousAt_const (y := w₂)).congr (Filter.Eventually.mono hev fun _ h ↦ h.symm)
  have hrange : Set.range η₀ = {w₁, w₂} := by
    ext z; constructor
    · rintro ⟨x, rfl⟩; dsimp only [η₀]; split_ifs <;> simp
    · rintro (rfl | rfl)
      · refine ⟨⟨euclidFinOneEquivReal.symm 0, Or.inl rfl⟩, ?_⟩
        simp [η₀, euclidFinOneEquivReal]
      · refine ⟨⟨euclidFinOneEquivReal.symm 1, Or.inr rfl⟩, ?_⟩
        dsimp only [η₀, euclidFinOneEquivReal]
        split_ifs with h
        · norm_num at h
        · rfl
  refine ⟨D, D₀, η₀, hD_comp, hD₀_closed, hsub, hη₀_cont, hrange, ?_⟩
  ext A; constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨hγ_mem, hγ0, hγ1⟩ := (mem_mountainPassPaths_iff ι μ w₁ w₂ γ).mp hγ
    refine ⟨?_, fun (x : D) ↦ γ ⟨x.1 0, x.2⟩, ?_, fun (x : D) ↦ hγ_mem ⟨x.1 0, x.2⟩,
        fun (x : D₀) ↦ ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩; exact hγ_mem t
    · exact γ.continuous.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          continuous_subtype_val).subtype_mk fun (x : D) ↦ x.2)
    · rcases x.2 with hx0 | hx1
      · have hlt : x.1 0 < 1 / 2 := by linarith
        simp only [η₀, hlt, ↓reduceIte]
        rw [show (⟨x.1 0, hsub x.2⟩ : Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ from Subtype.ext hx0,
          hγ0]
      · have hnot : ¬ x.1 0 < 1 / 2 := by linarith
        simp only [η₀, hnot, ↓reduceIte]
        rw [show (⟨x.1 0, hsub x.2⟩ : Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ from Subtype.ext hx1,
          hγ1]
    · ext z; constructor
      · rintro ⟨x, rfl⟩; exact ⟨⟨x.1 0, x.2⟩, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨⟨euclidFinOneEquivReal.symm t.1, t.2⟩, rfl⟩
  · rintro ⟨_, f, hf_cont, hf_mem, hf_bdry, rfl⟩
    let toD : Set.Icc (0 : ℝ) 1 → D := fun t ↦ ⟨euclidFinOneEquivReal.symm t.1, t.2⟩
    have htoD : Continuous toD :=
      (euclidFinOneEquivReal.symm.continuous.comp continuous_subtype_val).subtype_mk _
    let γ : C(Set.Icc (0 : ℝ) 1, E) := ⟨fun t ↦ f (toD t), hf_cont.comp htoD⟩
    refine ⟨γ, (mem_mountainPassPaths_iff ι μ w₁ w₂ γ).mpr ⟨fun t ↦ hf_mem (toD t), ?_, ?_⟩, ?_⟩
    · have h0 := hf_bdry ⟨euclidFinOneEquivReal.symm 0, Or.inl rfl⟩
      simpa [γ, toD, η₀, euclidFinOneEquivReal] using h0
    · have h1 := hf_bdry ⟨euclidFinOneEquivReal.symm 1, Or.inr rfl⟩
      change f (toD ⟨1, by norm_num⟩) = w₂
      have htoD1 :
          toD ⟨1, by norm_num⟩ = ⟨euclidFinOneEquivReal.symm 1, hsub (Or.inr rfl)⟩ := rfl
      rw [htoD1, h1]
      exact ite_eq_right_iff.mpr fun h ↦ by norm_num [euclidFinOneEquivReal] at h
    · ext z; constructor
      · rintro ⟨t, rfl⟩; exact ⟨toD t, rfl⟩
      · rintro ⟨x, rfl⟩
        refine ⟨⟨x.1 0, x.2⟩, ?_⟩
        exact congrArg f (Subtype.ext (euclidFinOneEquivReal.symm_apply_apply x.1))

/-- Identification of `ConstrainedVariational.mountainPassLevel` with the minimax value over
the homotopy-stable family of path images. -/
theorem mountainPassLevel_eq_homotopyStable_inf (ι : E →L[ℝ] H) (μ : ℝ) (Φ : E → ℝ)
    (w₁ w₂ : E) :
    mountainPassLevel ι μ Φ w₁ w₂ =
      sInf {m | ∃ A ∈ {A : Set E | ∃ γ ∈ mountainPassPaths ι μ w₁ w₂, Set.range γ = A},
        m = sSup (Φ '' A)} := by
  rw [mountainPassLevel_def]
  congr 1
  ext m
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨Set.range γ, ⟨γ, hγ, rfl⟩, by rw [← Set.range_comp]⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, by rw [Set.range_comp]⟩

end MountainPassPaths

section PathConnectedness

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_nonzero_mem_tangentSubspace (ι : E →L[ℝ] H)
    (h_rank : (2 : Cardinal) ≤ Module.rank ℝ E) (w₁ : E) :
    ∃ v ∈ tangentSubspace ι w₁, v ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hker : LinearMap.ker ((innerSL ℝ (ι w₁)).comp ι).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact hnone v ((mem_tangentSubspace_iff ι w₁ v).mp hv)
  have hinj : Function.Injective ((innerSL ℝ (ι w₁)).comp ι).toLinearMap :=
    LinearMap.ker_eq_bot.mp hker
  have hle := LinearMap.lift_rank_le_of_injective _ hinj
  rw [Module.rank_self, Cardinal.lift_one] at hle
  have h2_lift : (2 : Cardinal) ≤ Cardinal.lift.{0} (Module.rank ℝ E) := by
    simpa using Cardinal.lift_le.{0}.mpr h_rank
  have h21 : (2 : Cardinal) ≤ 1 := h2_lift.trans hle
  norm_num at h21

/-- Path-connectedness of $S_\mu$: whenever $\mathrm{rank}_\mathbb{R}(E) \ge 2$,
$\iota : E \to_L H$ is injective, $\mu > 0$, and $w_1, w_2 \in S_\mu$, the mountain-pass path
space $\Gamma$ joining $w_1$ to $w_2$ in $S_\mu$ is nonempty. -/
theorem nonempty_mountainPassPaths {ι : E →L[ℝ] H} (h_rank : (2 : Cardinal) ≤ Module.rank ℝ E)
    (hι_inj : Function.Injective ι) {μ : ℝ} (hμ : 0 < μ) {w₁ w₂ : E}
    (hw₁ : w₁ ∈ constraintManifold ι μ) (hw₂ : w₂ ∈ constraintManifold ι μ) :
    (mountainPassPaths ι μ w₁ w₂).Nonempty := by
  by_cases hne : w₂ ≠ -w₁
  · let γ : C(Set.Icc (0 : ℝ) 1, E) :=
      ⟨fun t ↦ geodesic ι μ t.1 w₁ (expInv ι μ w₁ w₂),
        (contDiff_geodesic_time ι μ w₁ (expInv ι μ w₁ w₂)).continuous.comp continuous_subtype_val⟩
    refine ⟨γ, (mem_mountainPassPaths_iff ι μ w₁ w₂ γ).mpr ⟨fun t ↦ ?_, ?_, ?_⟩⟩
    · exact geodesic_mem_constraintManifold hμ hw₁ (expInv_mem_tangentSubspace hμ hw₁ w₂) t.1
    · change geodesic ι μ 0 w₁ (expInv ι μ w₁ w₂) = w₁
      exact geodesic_zero ι μ w₁ _
    · change geodesic ι μ 1 w₁ (expInv ι μ w₁ w₂) = w₂
      rw [← expMap_def]
      exact expMap_expInv hι_inj hμ hw₁ hw₂ hne
  · push Not at hne
    obtain ⟨v, hv_tan, hv0⟩ := exists_nonzero_mem_tangentSubspace ι h_rank w₁
    have hiv0 : ι v ≠ 0 := fun h0 ↦ hv0 (hι_inj (h0.trans (map_zero ι).symm))
    have hnorm_iv : 0 < ‖ι v‖ := norm_pos_iff.mpr hiv0
    let v' : E := (Real.sqrt μ / ‖ι v‖) • v
    have hv'_tan : v' ∈ tangentSubspace ι w₁ := Submodule.smul_mem _ _ hv_tan
    have hv'_norm : ‖ι v'‖ ^ 2 = μ := by
      simp only [v', map_smul, norm_smul, Real.norm_eq_abs, mul_pow]
      rw [abs_of_pos (div_pos (Real.sqrt_pos.mpr hμ) hnorm_iv), div_pow, Real.sq_sqrt hμ.le,
        div_mul_cancel₀ _ (pow_ne_zero 2 hnorm_iv.ne')]
    let γ : C(Set.Icc (0 : ℝ) 1, E) :=
      ⟨fun t ↦ Real.cos (Real.pi * t.1) • w₁ + Real.sin (Real.pi * t.1) • v', by
        have harg : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ Real.pi * t.1) :=
          continuous_const.mul continuous_subtype_val
        exact ((Real.continuous_cos.comp harg).smul continuous_const).add
          ((Real.continuous_sin.comp harg).smul continuous_const)⟩
    refine ⟨γ, (mem_mountainPassPaths_iff ι μ w₁ w₂ γ).mpr ⟨fun t ↦ ?_, ?_, ?_⟩⟩
    · rw [mem_constraintManifold_iff]
      change ‖ι (Real.cos (Real.pi * t.1) • w₁ + Real.sin (Real.pi * t.1) • v')‖ ^ 2 = μ
      have horth : ⟪Real.cos (Real.pi * t.1) • ι w₁,
          Real.sin (Real.pi * t.1) • ι v'⟫_ℝ = 0 := by
        rw [inner_smul_left, inner_smul_right, (mem_tangentSubspace_iff ι w₁ v').mp hv'_tan]
        simp
      rw [map_add, map_smul, map_smul, norm_add_sq_real, horth, mul_zero, add_zero,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
        sq_abs, (mem_constraintManifold_iff ι μ w₁).mp hw₁, hv'_norm]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t.1)]
    · change Real.cos (Real.pi * 0) • w₁ + Real.sin (Real.pi * 0) • v' = w₁
      simp
    · change Real.cos (Real.pi * 1) • w₁ + Real.sin (Real.pi * 1) • v' = w₂
      simp [hne]

/-- Path-connectedness of $S_\mu$ when $E$ is an infinite-dimensional real normed space and $H$ is
a real inner product space. -/
theorem nonempty_mountainPassPaths_of_not_finiteDimensional {ι : E →L[ℝ] H}
    (h_inf : ¬ FiniteDimensional ℝ E) (hι_inj : Function.Injective ι) {μ : ℝ} (hμ : 0 < μ)
    {w₁ w₂ : E} (hw₁ : w₁ ∈ constraintManifold ι μ) (hw₂ : w₂ ∈ constraintManifold ι μ) :
    (mountainPassPaths ι μ w₁ w₂).Nonempty := by
  have h_rank : (2 : Cardinal) ≤ Module.rank ℝ E := by
    by_contra hlt
    push Not at hlt
    have hfin : Module.rank ℝ E < Cardinal.aleph0 := lt_trans hlt (by simp)
    exact h_inf (Module.rank_lt_aleph0_iff.mp hfin)
  exact nonempty_mountainPassPaths h_rank hι_inj hμ hw₁ hw₂

end PathConnectedness

/-! ### $S_\mu$-restricted coercivity and Jeanjean's monotonicity trick -/

section CoercivityFilters

/-- Characterization of coercivity of $f : E \to \mathbb{R}$ restricted to a subset
$S \subseteq E$: $f(u) \to +\infty$ as $\|u\| \to \infty$ along $u \in S$ if and only if every
sublevel set $\{u \in S \mid f(u) \le M\}$ is norm-bounded. -/
theorem tendsto_norm_atTop_inf_principal_iff_sublevel_bounded {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (f : E → ℝ) :
    Filter.Tendsto f (Filter.comap norm Filter.atTop ⊓ Filter.principal S) Filter.atTop ↔
      ∀ M : ℝ, ∃ K > 0, ∀ u ∈ S, f u ≤ M → ‖u‖ ≤ K := by
  rw [Filter.tendsto_atTop]
  constructor
  · intro h M
    have hev := Filter.eventually_comap.mp (Filter.eventually_inf_principal.mp (h (M + 1)))
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun u huS hu ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hR_le : R ≤ ‖u‖ := (le_max_left R 1).trans hlt.le
    have hM1 : M + 1 ≤ f u := hR ‖u‖ hR_le u rfl huS
    linarith
  · intro h M
    obtain ⟨K, _, hK⟩ := h M
    rw [Filter.eventually_inf_principal, Filter.eventually_comap]
    refine Filter.eventually_atTop.mpr ⟨K + 1, fun r hr u hu huS ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hle : ‖u‖ ≤ K := hK u huS hlt.le
    linarith

/-- Global coercivity on $E$ implies restricted coercivity on any subset $S \subseteq E$. -/
theorem tendsto_norm_atTop_inf_principal_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {S : Set E} {f : E → ℝ} (h : Filter.Tendsto f (Filter.comap norm Filter.atTop) Filter.atTop) :
    Filter.Tendsto f (Filter.comap norm Filter.atTop ⊓ Filter.principal S) Filter.atTop :=
  h.mono_left inf_le_left

end CoercivityFilters

section MonotonicityLevel

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

private lemma antitone_mountainPassLevel {ι : E →L[ℝ] H} {μ : ℝ} {w₁ w₂ : E}
    {A B : E → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hB_nonneg : ∀ u, 0 ≤ B u) (hΓ : (mountainPassPaths ι μ w₁ w₂).Nonempty) :
    Antitone (fun ρ : ℝ ↦ mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂) := by
  intro ρ₁ ρ₂ hρ
  dsimp only
  rw [mountainPassLevel_def, mountainPassLevel_def]
  have hΦ₂ : Continuous (fun u ↦ A u - ρ₂ * B u) := hA_cont.sub (continuous_const.mul hB_cont)
  have hΦ₁ : Continuous (fun u ↦ A u - ρ₁ * B u) := hA_cont.sub (continuous_const.mul hB_cont)
  obtain ⟨γ₀, hγ₀⟩ := hΓ
  refine le_csInf ⟨sSup (Set.range ((fun u ↦ A u - ρ₁ * B u) ∘ γ₀)), γ₀, hγ₀, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  refine le_trans (csInf_le (bddBelow_mountainPass_sup ι μ w₁ w₂ hΦ₂.continuousOn)
    ⟨γ, hγ, rfl⟩) ?_
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  have hle : A (γ t) - ρ₂ * B (γ t) ≤ A (γ t) - ρ₁ * B (γ t) := by
    have := mul_le_mul_of_nonneg_right hρ (hB_nonneg (γ t))
    linarith
  exact hle.trans (le_csSup (bddAbove_range_comp_of_mem_mountainPassPaths hΦ₁.continuousOn hγ)
    ⟨t, rfl⟩)

/-- Antitonicity of the mountain-pass level $\rho \mapsto c_\rho = c(A - \rho B)$ on any set
$I \subseteq \mathbb{R}$. -/
theorem antitoneOn_mountainPassLevel (ι : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E)
    {A B : E → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hB_nonneg : ∀ u, 0 ≤ B u) (hΓ : (mountainPassPaths ι μ w₁ w₂).Nonempty) (I : Set ℝ) :
    AntitoneOn (fun ρ : ℝ ↦ mountainPassLevel ι μ (fun u ↦ A u - ρ * B u) w₁ w₂) I :=
  (antitone_mountainPassLevel hA_cont hB_cont hB_nonneg hΓ).antitoneOn I

private lemma ordConnected_diff_interior_countable {I : Set ℝ} (hI : I.OrdConnected) :
    (I \ interior I).Countable := by
  have hsub : I \ interior I ⊆ {x | IsLeast I x} ∪ {x | IsGreatest I x} := by
    intro x ⟨hxI, hxint⟩
    by_cases hleast : IsLeast I x
    · exact Or.inl hleast
    · by_cases hgreat : IsGreatest I x
      · exact Or.inr hgreat
      · exfalso
        have ha : ∃ a ∈ I, a < x := by
          by_contra hnone
          push Not at hnone
          exact hleast ⟨hxI, fun y hy ↦ hnone y hy⟩
        have hb : ∃ b ∈ I, x < b := by
          by_contra hnone
          push Not at hnone
          exact hgreat ⟨hxI, fun y hy ↦ hnone y hy⟩
        obtain ⟨a, haI, hax⟩ := ha
        obtain ⟨b, hbI, hxb⟩ := hb
        have hIoo : Set.Ioo a b ⊆ I :=
          Set.Ioo_subset_Icc_self.trans (hI.out haI hbI)
        exact hxint (mem_interior.mpr ⟨Set.Ioo a b, hIoo, isOpen_Ioo, hax, hxb⟩)
  have h1 : {x : ℝ | IsLeast I x}.Subsingleton := fun x hx y hy ↦ hx.unique hy
  have h2 : {x : ℝ | IsGreatest I x}.Subsingleton := fun x hx y hy ↦ hx.unique hy
  exact (h1.countable.union h2.countable).mono hsub

/-- Almost-everywhere differentiability of $\rho \mapsto c_\rho$ on any interval
$I \subseteq \mathbb{R}$ (`Set.OrdConnected`), with $\rho \in I^\circ$ for Lebesgue-almost every
$\rho \in I$. -/
theorem ae_differentiableAt_mountainPassLevel (ι : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E)
    {A B : E → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hB_nonneg : ∀ u, 0 ≤ B u) (hΓ : (mountainPassPaths ι μ w₁ w₂).Nonempty)
    {I : Set ℝ} (hI : I.OrdConnected) :
    ∀ᵐ ρ ∂(volume.restrict I),
      ρ ∈ interior I ∧
        DifferentiableAt ℝ (fun r ↦ mountainPassLevel ι μ (fun u ↦ A u - r * B u) w₁ w₂) ρ := by
  let c : ℝ → ℝ := fun r ↦ mountainPassLevel ι μ (fun u ↦ A u - r * B u) w₁ w₂
  have hmono : Monotone (-c) :=
    (antitone_mountainPassLevel hA_cont hB_cont hB_nonneg hΓ).neg
  have hdiff_ae : ∀ᵐ ρ ∂volume, DifferentiableAt ℝ c ρ := by
    filter_upwards [hmono.ae_differentiableAt] with ρ hρ
    simpa [c] using hρ.neg
  have hfrontier : volume (I \ interior I) = 0 :=
    (ordConnected_diff_interior_countable hI).measure_zero volume
  have hnot_mem : ∀ᵐ ρ ∂(volume.restrict I), ρ ∉ I \ interior I := by
    rw [ae_restrict_iff' hI.measurableSet]
    have h0 : volume (I ∩ (I \ interior I)) = 0 :=
      measure_mono_null Set.inter_subset_right hfrontier
    filter_upwards [compl_mem_ae_iff.mpr h0] with ρ hρ hρI
    intro hdiff
    exact hρ ⟨hρI, hdiff⟩
  have hdiff_restrict : ∀ᵐ ρ ∂(volume.restrict I), DifferentiableAt ℝ c ρ :=
    ae_restrict_of_ae hdiff_ae
  have hmem_I : ∀ᵐ ρ ∂(volume.restrict I), ρ ∈ I := ae_restrict_mem hI.measurableSet
  filter_upwards [hmem_I, hnot_mem, hdiff_restrict] with ρ hρI hρnot hρdiff
  refine ⟨?_, hρdiff⟩
  by_contra hnot_int
  exact hρnot ⟨hρI, hnot_int⟩

/-- Nonpositivity of the derivative $c'(\rho) \le 0$ at any $\rho \in \mathbb{R}$. -/
theorem deriv_mountainPassLevel_nonpos (ι : E →L[ℝ] H) (μ : ℝ) (w₁ w₂ : E)
    {A B : E → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hB_nonneg : ∀ u, 0 ≤ B u) (hΓ : (mountainPassPaths ι μ w₁ w₂).Nonempty) (ρ : ℝ) :
    deriv (fun r ↦ mountainPassLevel ι μ (fun u ↦ A u - r * B u) w₁ w₂) ρ ≤ 0 :=
  (antitone_mountainPassLevel hA_cont hB_cont hB_nonneg hΓ).deriv_nonpos

end MonotonicityLevel

section BoundedTopPaths

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Jeanjean monotonicity trick (map-invariant form): given continuous functionals
$A, B : E \to \mathbb{R}$ with $B \ge 0$ and either $A$ or $B$ coercive on $S_\mu$, a nonempty
mountain-pass family $\Gamma$, an interior differentiability point $\rho \in I^\circ$ of
$c_\rho = c(A - \rho B)$, and a continuous map `absMap` preserving $S_\mu$, fixing $w_1, w_2$, and
preserving $A$ and $B$ on $S_\mu$, there exist $K > 0$, a strictly increasing sequence
$\rho_n \in I$ with $\rho_n < \rho$ and $\rho_n \to \rho$, and paths $\gamma_n \in \Gamma$ taking
values in the range of `absMap` whose tops stay in $\overline{B}(0, K)$ and whose path values
exceed $c_\rho$ by at most $(2 - c'(\rho))(\rho - \rho_n)$. -/
theorem exists_boundedTop_mountainPassPaths_of_map {ι : E →L[ℝ] H} {μ : ℝ} {w₁ w₂ : E}
    {I : Set ℝ} {A B : E → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hB_nonneg : ∀ u, 0 ≤ B u)
    (hcoer :
      Filter.Tendsto A (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop ∨
      Filter.Tendsto B (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop)
    (hΓ : (mountainPassPaths ι μ w₁ w₂).Nonempty)
    {ρ : ℝ} (hρ_int : ρ ∈ interior I)
    (hρ_diff : DifferentiableAt ℝ
      (fun r ↦ mountainPassLevel ι μ (fun u ↦ A u - r * B u) w₁ w₂) ρ)
    (absMap : E → E) (habs_cont : Continuous absMap)
    (habs_mem : ∀ u ∈ constraintManifold ι μ, absMap u ∈ constraintManifold ι μ)
    (habs_w₁ : absMap w₁ = w₁) (habs_w₂ : absMap w₂ = w₂)
    (habs_eq : ∀ u ∈ constraintManifold ι μ, A (absMap u) = A u ∧ B (absMap u) = B u) :
    let c_fun : ℝ → ℝ := fun r ↦ mountainPassLevel ι μ (fun u ↦ A u - r * B u) w₁ w₂
    let c' : ℝ := deriv c_fun ρ
    c' ≤ 0 ∧
      ∃ K > 0, ∃ (ρ_seq : ℕ → ℝ) (γ : ℕ → C(Set.Icc (0 : ℝ) 1, E)),
        StrictMono ρ_seq ∧
        (∀ n, ρ_seq n ∈ I ∧ ρ_seq n < ρ) ∧
        Filter.Tendsto ρ_seq Filter.atTop (𝓝 ρ) ∧
        (∀ n, γ n ∈ mountainPassPaths ι μ w₁ w₂) ∧
        (∀ n t, γ n t ∈ Set.range absMap) ∧
        (∀ n, 0 < (2 - c') * (ρ - ρ_seq n)) ∧
        Filter.Tendsto (fun n ↦ (2 - c') * (ρ - ρ_seq n)) Filter.atTop (𝓝 0) ∧
        (∀ n t, c_fun ρ - (2 - c') * (ρ - ρ_seq n) ≤ A (γ n t) - ρ * B (γ n t) →
          ‖γ n t‖ ≤ K) ∧
        (∀ n t, A (γ n t) - ρ * B (γ n t) ≤ c_fun ρ + (2 - c') * (ρ - ρ_seq n)) := by
  let c_fun : ℝ → ℝ := fun r ↦ mountainPassLevel ι μ (fun u ↦ A u - r * B u) w₁ w₂
  let c' : ℝ := deriv c_fun ρ
  have hc'_le : c' ≤ 0 := deriv_mountainPassLevel_nonpos ι μ w₁ w₂ hA_cont hB_cont hB_nonneg hΓ ρ
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ρ hρ_int
  let r_raw : ℕ → ℝ := fun n ↦ ρ - (δ / 2) / ((n : ℝ) + 1)
  have hr_raw_lt : ∀ n, r_raw n < ρ := fun n ↦ sub_lt_self _ (by positivity)
  have hr_raw_mem : ∀ n, r_raw n ∈ I := fun n ↦ by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hr_raw_lt n])]
    have hle : (δ / 2) / ((n : ℝ) + 1) ≤ δ / 2 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [r_raw]; linarith
  have hr_raw_strictMono : StrictMono r_raw := fun m n hmn ↦ by
    have hdiv : (δ / 2) / ((n : ℝ) + 1) < (δ / 2) / ((m : ℝ) + 1) :=
      div_lt_div_of_pos_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.succ_lt_succ hmn)
    dsimp only [r_raw]; linarith
  have hr_raw_tendsto : Filter.Tendsto r_raw Filter.atTop (𝓝 ρ) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (δ / 2) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [r_raw] using tendsto_const_nhds.sub h0
  have hslope : Filter.Tendsto (fun n ↦ (c_fun (r_raw n) - c_fun ρ) / (r_raw n - ρ))
      Filter.atTop (𝓝 c') := by
    have hderiv := hasDerivAt_iff_tendsto_slope.mp hρ_diff.hasDerivAt
    have hne : Filter.Tendsto r_raw Filter.atTop (𝓝[≠] ρ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_raw_tendsto
        (Eventually.of_forall fun n ↦ (hr_raw_lt n).ne)
    exact (hderiv.comp hne).congr fun n ↦ by simp [c_fun, slope_fun_def_field]
  have hev_slope : ∀ᶠ n in Filter.atTop,
      c' - 1 ≤ (c_fun (r_raw n) - c_fun ρ) / (r_raw n - ρ) :=
    hslope.eventually (le_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_slope
  let ρ_seq : ℕ → ℝ := fun n ↦ r_raw (n + N₀)
  have hρ_strictMono : StrictMono ρ_seq :=
    fun m n hmn ↦ hr_raw_strictMono (Nat.add_lt_add_right hmn N₀)
  have hρ_mem_lt : ∀ n, ρ_seq n ∈ I ∧ ρ_seq n < ρ := fun n ↦
    ⟨hr_raw_mem (n + N₀), hr_raw_lt (n + N₀)⟩
  have hρ_tendsto : Filter.Tendsto ρ_seq Filter.atTop (𝓝 ρ) :=
    hr_raw_tendsto.comp (tendsto_add_atTop_nat N₀)
  have hc_upper : ∀ n, c_fun (ρ_seq n) ≤ c_fun ρ + (1 - c') * (ρ - ρ_seq n) := fun n ↦ by
    have hsn := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hneg : ρ_seq n - ρ < 0 := sub_neg.mpr (hρ_mem_lt n).2
    have hmul := mul_le_mul_of_nonpos_right hsn hneg.le
    rw [div_mul_cancel₀ _ hneg.ne] at hmul
    linarith
  have hex_path : ∀ n, ∃ γ₀ ∈ mountainPassPaths ι μ w₁ w₂,
      sSup (Set.range ((fun u ↦ A u - ρ_seq n * B u) ∘ γ₀)) ≤
        c_fun ρ + (2 - c') * (ρ - ρ_seq n) := fun n ↦ by
    have hpos : 0 < ρ - ρ_seq n := sub_pos.mpr (hρ_mem_lt n).2
    have hΦn : Continuous (fun u ↦ A u - ρ_seq n * B u) :=
      hA_cont.sub (continuous_const.mul hB_cont)
    have hS_ne : {m | ∃ γ ∈ mountainPassPaths ι μ w₁ w₂,
        m = sSup (Set.range ((fun u ↦ A u - ρ_seq n * B u) ∘ γ))}.Nonempty := by
      obtain ⟨γ₀, hγ₀⟩ := hΓ
      exact ⟨_, γ₀, hγ₀, rfl⟩
    have hlt : c_fun (ρ_seq n) < c_fun (ρ_seq n) + (ρ - ρ_seq n) := by linarith
    obtain ⟨m, ⟨γ₀, hγ₀, rfl⟩, hm_lt⟩ :=
      (csInf_lt_iff (bddBelow_mountainPass_sup ι μ w₁ w₂ hΦn.continuousOn) hS_ne).mp hlt
    refine ⟨γ₀, hγ₀, ?_⟩
    have h1 := hc_upper n
    linarith
  choose γ_raw hγ_raw_mem hγ_raw_sup using hex_path
  let γ : ℕ → C(Set.Icc (0 : ℝ) 1, E) :=
    fun n ↦ ⟨fun t ↦ absMap (γ_raw n t), habs_cont.comp (γ_raw n).continuous⟩
  have hγ_mem : ∀ n, γ n ∈ mountainPassPaths ι μ w₁ w₂ := fun n ↦ by
    obtain ⟨h1, h2, h3⟩ := (mem_mountainPassPaths_iff ι μ w₁ w₂ (γ_raw n)).mp (hγ_raw_mem n)
    refine (mem_mountainPassPaths_iff ι μ w₁ w₂ (γ n)).mpr ⟨fun t ↦ habs_mem _ (h1 t), ?_, ?_⟩
    · change absMap (γ_raw n ⟨0, _⟩) = w₁
      rw [h2, habs_w₁]
    · change absMap (γ_raw n ⟨1, _⟩) = w₂
      rw [h3, habs_w₂]
  have hγ_range : ∀ n t, γ n t ∈ Set.range absMap := fun n t ↦ ⟨γ_raw n t, rfl⟩
  have hε_pos : ∀ n, 0 < (2 - c') * (ρ - ρ_seq n) := fun n ↦
    mul_pos (by linarith) (sub_pos.mpr (hρ_mem_lt n).2)
  have hε_tendsto : Filter.Tendsto (fun n ↦ (2 - c') * (ρ - ρ_seq n)) Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun n ↦ ρ - ρ_seq n) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ρ)).sub hρ_tendsto
    simpa using tendsto_const_nhds.mul h0
  have hγ_sup_le : ∀ n t,
      A (γ n t) - ρ_seq n * B (γ n t) ≤ c_fun ρ + (2 - c') * (ρ - ρ_seq n) := fun n t ↦ by
    have hΦn : Continuous (fun u ↦ A u - ρ_seq n * B u) :=
      hA_cont.sub (continuous_const.mul hB_cont)
    have hraw_mem : γ_raw n t ∈ constraintManifold ι μ :=
      ((mem_mountainPassPaths_iff ι μ w₁ w₂ (γ_raw n)).mp (hγ_raw_mem n)).1 t
    have heq :
        A (γ n t) - ρ_seq n * B (γ n t) = A (γ_raw n t) - ρ_seq n * B (γ_raw n t) := by
      have hab := habs_eq (γ_raw n t) hraw_mem
      change A (absMap (γ_raw n t)) - ρ_seq n * B (absMap (γ_raw n t)) = _
      rw [hab.1, hab.2]
    rw [heq]
    have hle := le_csSup (bddAbove_range_comp_of_mem_mountainPassPaths hΦn.continuousOn
      (hγ_raw_mem n)) ⟨t, rfl⟩
    exact hle.trans (hγ_raw_sup n)
  have hγ_top_le : ∀ n t, A (γ n t) - ρ * B (γ n t) ≤ c_fun ρ + (2 - c') * (ρ - ρ_seq n) :=
    fun n t ↦ by
      have hle : A (γ n t) - ρ * B (γ n t) ≤ A (γ n t) - ρ_seq n * B (γ n t) := by
        have := mul_le_mul_of_nonneg_right (hρ_mem_lt n).2.le (hB_nonneg (γ n t))
        linarith
      exact hle.trans (hγ_sup_le n t)
  have hB_bound : ∀ n t,
      c_fun ρ - (2 - c') * (ρ - ρ_seq n) ≤ A (γ n t) - ρ * B (γ n t) →
        B (γ n t) ≤ 2 * (2 - c') := fun n t hlow ↦ by
    have hpos : 0 < ρ - ρ_seq n := sub_pos.mpr (hρ_mem_lt n).2
    have hmul : (ρ - ρ_seq n) * B (γ n t) ≤ (ρ - ρ_seq n) * (2 * (2 - c')) := by
      have hup := hγ_sup_le n t
      linarith
    exact le_of_mul_le_mul_left hmul hpos
  let M_B : ℝ := 2 * (2 - c')
  let M_A : ℝ := c_fun ρ + (2 - c') * (ρ - ρ_seq 0) + max ρ 0 * M_B
  have hA_bound : ∀ n t,
      c_fun ρ - (2 - c') * (ρ - ρ_seq n) ≤ A (γ n t) - ρ * B (γ n t) →
        A (γ n t) ≤ M_A := fun n t hlow ↦ by
    have hB_le : B (γ n t) ≤ M_B := hB_bound n t hlow
    have hε_le : (2 - c') * (ρ - ρ_seq n) ≤ (2 - c') * (ρ - ρ_seq 0) := by
      have hle0 : ρ_seq 0 ≤ ρ_seq n := hρ_strictMono.monotone (Nat.zero_le n)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hρB : ρ * B (γ n t) ≤ max ρ 0 * M_B := by
      rcases le_or_gt 0 ρ with hρ0 | hρ0
      · rw [max_eq_left hρ0]
        exact mul_le_mul_of_nonneg_left hB_le hρ0
      · rw [max_eq_right hρ0.le, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hρ0.le (hB_nonneg (γ n t))
    linarith [hγ_top_le n t]
  obtain ⟨K, hK_pos, hK_bound⟩ : ∃ K > 0, ∀ n t,
      c_fun ρ - (2 - c') * (ρ - ρ_seq n) ≤ A (γ n t) - ρ * B (γ n t) → ‖γ n t‖ ≤ K := by
    have hγ_manifold : ∀ n t, γ n t ∈ constraintManifold ι μ := fun n t ↦
      ((mem_mountainPassPaths_iff ι μ w₁ w₂ (γ n)).mp (hγ_mem n)).1 t
    rcases hcoer with hA_coer | hB_coer
    · obtain ⟨K, hK_pos, hKA⟩ :=
        (tendsto_norm_atTop_inf_principal_iff_sublevel_bounded
          (constraintManifold ι μ) A).mp hA_coer M_A
      exact ⟨K, hK_pos, fun n t hlow ↦ hKA (γ n t) (hγ_manifold n t) (hA_bound n t hlow)⟩
    · obtain ⟨K, hK_pos, hKB⟩ :=
        (tendsto_norm_atTop_inf_principal_iff_sublevel_bounded
          (constraintManifold ι μ) B).mp hB_coer M_B
      exact ⟨K, hK_pos, fun n t hlow ↦ hKB (γ n t) (hγ_manifold n t) (hB_bound n t hlow)⟩
  exact ⟨hc'_le, K, hK_pos, ρ_seq, γ, hρ_strictMono, hρ_mem_lt, hρ_tendsto,
    hγ_mem, hγ_range, hε_pos, hε_tendsto, hK_bound, hγ_top_le⟩

/-- Jeanjean monotonicity trick: given continuous functionals $A, B : E \to \mathbb{R}$ with
$B \ge 0$ and either $A$ or $B$ coercive on $S_\mu$, a nonempty mountain-pass family $\Gamma$, and
an interior differentiability point $\rho \in I^\circ$ of $c_\rho = c(A - \rho B)$, there exist
$K > 0$, a strictly increasing sequence $\rho_n \in I$ with $\rho_n < \rho$ and $\rho_n \to \rho$,
and paths $\gamma_n \in \Gamma$ whose tops stay in $\overline{B}(0, K)$ and whose path values
exceed $c_\rho$ by at most $(2 - c'(\rho))(\rho - \rho_n)$. -/
theorem exists_boundedTop_mountainPassPaths {ι : E →L[ℝ] H} {μ : ℝ} {w₁ w₂ : E}
    {I : Set ℝ} {A B : E → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hB_nonneg : ∀ u, 0 ≤ B u)
    (hcoer :
      Filter.Tendsto A (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop ∨
      Filter.Tendsto B (Filter.comap norm Filter.atTop ⊓ Filter.principal (constraintManifold ι μ))
        Filter.atTop)
    (hΓ : (mountainPassPaths ι μ w₁ w₂).Nonempty)
    {ρ : ℝ} (hρ_int : ρ ∈ interior I)
    (hρ_diff : DifferentiableAt ℝ
      (fun r ↦ mountainPassLevel ι μ (fun u ↦ A u - r * B u) w₁ w₂) ρ) :
    let c_fun : ℝ → ℝ := fun r ↦ mountainPassLevel ι μ (fun u ↦ A u - r * B u) w₁ w₂
    let c' : ℝ := deriv c_fun ρ
    c' ≤ 0 ∧
      ∃ K > 0, ∃ (ρ_seq : ℕ → ℝ) (γ : ℕ → C(Set.Icc (0 : ℝ) 1, E)),
        StrictMono ρ_seq ∧
        (∀ n, ρ_seq n ∈ I ∧ ρ_seq n < ρ) ∧
        Filter.Tendsto ρ_seq Filter.atTop (𝓝 ρ) ∧
        (∀ n, γ n ∈ mountainPassPaths ι μ w₁ w₂) ∧
        (∀ n, 0 < (2 - c') * (ρ - ρ_seq n)) ∧
        Filter.Tendsto (fun n ↦ (2 - c') * (ρ - ρ_seq n)) Filter.atTop (𝓝 0) ∧
        (∀ n t, c_fun ρ - (2 - c') * (ρ - ρ_seq n) ≤ A (γ n t) - ρ * B (γ n t) →
          ‖γ n t‖ ≤ K) ∧
        (∀ n t, A (γ n t) - ρ * B (γ n t) ≤ c_fun ρ + (2 - c') * (ρ - ρ_seq n)) := by
  obtain ⟨hc', K, hK, ρ_seq, γ, hmono, hmem, hlim, hγ, _, hε_pos, hε_lim, hK_bdd, htop⟩ :=
    exists_boundedTop_mountainPassPaths_of_map hA_cont hB_cont hB_nonneg hcoer hΓ hρ_int hρ_diff
      id continuous_id (fun _ hu ↦ hu) rfl rfl (fun _ _ ↦ ⟨rfl, rfl⟩)
  exact ⟨hc', K, hK, ρ_seq, γ, hmono, hmem, hlim, hγ, hε_pos, hε_lim, hK_bdd, htop⟩

end BoundedTopPaths

end ConstrainedVariational
