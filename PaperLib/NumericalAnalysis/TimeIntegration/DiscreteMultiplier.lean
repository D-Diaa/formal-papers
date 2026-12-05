module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Discrete Multiplier Method and Conservation Law Multipliers for ODEs

Banach-space and finite-dimensional theory of conserved quantities, conservation law multipliers,
and conservative one-step numerical methods via the Discrete Multiplier Method (DMM), following
Wan, Bihlo, and Nave (2017):

1. Local ODE solutions (`IsLocalODESolOn`), conserved quantities (`IsConservedQuantityOn`) with
   constancy on preconnected domains, and local Picard–Lindelöf existence on open product
   domains `I ×ˢ U` (`exists_isLocalODESolOn_of_continuousOn_locallyLipschitz`).
2. Velocity-dependent and state-dependent conservation law multipliers
   (`IsGenConservationLawMultiplier`, `IsConservationLawMultiplier`,
   `IsConservationLawMultiplierOn`) and the Wan–Bihlo–Nave characterization (Theorem 4 of
   Wan–Bihlo–Nave 2017): equivalence between existence of a unique continuous multiplier
   `Λ(t, x) = D_x ψ(t, x)` with `Λ(t, x) f(t, x) = -∂_t ψ(t, x)` and `ψ` being a conserved
   quantity, plus the autonomous specialization.
3. One-step DMM difference operators (`discreteStateDiff`, `discreteTimeDiff`,
   `discretePartialTimeDiff`), consistency in the `C^2` supremum norm (`c2Norm`,
   `IsConsistentOneStepMap`), the Wan–Bihlo–Nave discrete multiplier conservation theorem
   (Theorem 17 of Wan–Bihlo–Nave 2017: `isConservativeOneStepMethodOn_of_discreteMultiplier`),
   multi-step inductive conservation, and conservative vs. Lipschitz invariant error bounds.
4. Finite-dimensional coordinate and Euclidean matrix bridges (`matrixToCLM`,
   `rectJacobianMatrix`, `euclideanMatrixToCLM`, `euclideanJacobianMatrix`) and concrete
   non-vacuity and sharpness witnesses (planar harmonic oscillator midpoint DMM vs. Forward Euler,
   non-autonomous quadratic ODE, and coordinate matrix multiplier).

## Main declarations
- `NumericalAnalysis.IsLocalODESolOn`, `NumericalAnalysis.IsConservedQuantityOn`,
  `NumericalAnalysis.IsConservedQuantityOn.eq_const`,
  `NumericalAnalysis.exists_isLocalODESolOn_of_continuousOn_locallyLipschitz`.
- `NumericalAnalysis.IsGenConservationLawMultiplier`,
  `NumericalAnalysis.IsConservationLawMultiplier`,
  `NumericalAnalysis.IsConservationLawMultiplierOn`,
  `NumericalAnalysis.isConservationLawMultiplier_of_fderiv`,
  `NumericalAnalysis.eq_fderiv_and_apply_eq_neg_deriv_of_isConservationLawMultiplier`,
  `NumericalAnalysis.existsUnique_isConservationLawMultiplier_iff_isConservedQuantityOn`,
  `NumericalAnalysis.isConservedQuantityOn_autonomous_iff`.
- `NumericalAnalysis.discreteStateDiff`, `NumericalAnalysis.discreteTimeDiff`,
  `NumericalAnalysis.discretePartialTimeDiff`, `NumericalAnalysis.IsConservativeOneStepMethodOn`,
  `NumericalAnalysis.IsConservativeOneStepMethod`, `NumericalAnalysis.c2Norm`,
  `NumericalAnalysis.IsConsistentOneStepMap`,
  `NumericalAnalysis.isConservativeOneStepMethodOn_of_discreteMultiplier`,
  `NumericalAnalysis.eq_of_isConservativeOneStepMethodOn_iterate`.
- `NumericalAnalysis.norm_psi_step_sub_exact_le_of_lipschitz`,
  `NumericalAnalysis.norm_psi_step_sub_exact_le_of_conservative`.
- `NumericalAnalysis.matrixToCLM`, `NumericalAnalysis.rectJacobianMatrix`,
  `NumericalAnalysis.euclideanMatrixToCLM`, `NumericalAnalysis.euclideanJacobianMatrix`,
  `NumericalAnalysis.exists_harmonicOscillator_dmm_vs_euler_witness`.
-/

@[expose] public section

namespace NumericalAnalysis

open Function Metric Set
open scoped Matrix Topology NNReal

/-! ### 1. Local ODE Solutions and Conserved Quantities -/

section LocalODESolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A curve `x : ℝ → E` is a local solution to `x'(t) = f t (x t)` on an open subset `J ⊆ I`
taking values in `U` when `IsOpen J`, `J ⊆ I`, and `x t ∈ U` with `HasDerivAt x (f t (x t)) t`
for every `t ∈ J`. -/
def IsLocalODESolOn (f : ℝ → E → E) (I : Set ℝ) (U : Set E) (J : Set ℝ) (x : ℝ → E) : Prop :=
  IsOpen J ∧ J ⊆ I ∧ ∀ t ∈ J, x t ∈ U ∧ HasDerivAt x (f t (x t)) t

lemma isLocalODESolOn_def (f : ℝ → E → E) (I : Set ℝ) (U : Set E) (J : Set ℝ) (x : ℝ → E) :
    IsLocalODESolOn f I U J x =
      (IsOpen J ∧ J ⊆ I ∧ ∀ t ∈ J, x t ∈ U ∧ HasDerivAt x (f t (x t)) t) := rfl

@[simp, grind =] lemma isLocalODESolOn_iff {f : ℝ → E → E} {I : Set ℝ} {U : Set E} {J : Set ℝ}
    {x : ℝ → E} : IsLocalODESolOn f I U J x ↔
      IsOpen J ∧ J ⊆ I ∧ ∀ t ∈ J, x t ∈ U ∧ HasDerivAt x (f t (x t)) t := Iff.rfl

theorem IsLocalODESolOn.isOpen {f : ℝ → E → E} {I : Set ℝ} {U : Set E} {J : Set ℝ} {x : ℝ → E}
    (hx : IsLocalODESolOn f I U J x) : IsOpen J := hx.1

theorem IsLocalODESolOn.subset {f : ℝ → E → E} {I : Set ℝ} {U : Set E} {J : Set ℝ} {x : ℝ → E}
    (hx : IsLocalODESolOn f I U J x) : J ⊆ I := hx.2.1

theorem IsLocalODESolOn.mem {f : ℝ → E → E} {I : Set ℝ} {U : Set E} {J : Set ℝ} {x : ℝ → E}
    (hx : IsLocalODESolOn f I U J x) {t : ℝ} (ht : t ∈ J) : x t ∈ U := (hx.2.2 t ht).1

theorem IsLocalODESolOn.hasDerivAt {f : ℝ → E → E} {I : Set ℝ} {U : Set E} {J : Set ℝ}
    {x : ℝ → E} (hx : IsLocalODESolOn f I U J x) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt x (f t (x t)) t := (hx.2.2 t ht).2

theorem IsLocalODESolOn.mono {f : ℝ → E → E} {I : Set ℝ} {U : Set E} {J J' : Set ℝ} {x : ℝ → E}
    (hx : IsLocalODESolOn f I U J x) (hJ' : IsOpen J') (hsub : J' ⊆ J) :
    IsLocalODESolOn f I U J' x := ⟨hJ', hsub.trans hx.subset, fun t ht ↦ hx.2.2 t (hsub ht)⟩
end LocalODESolution

section ConservedQuantity
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- A map `ψ : ℝ → E → W` is a conserved quantity (first integral) of `x' = f t x` on
`I ×ˢ U` when `uncurry ψ` is `C¹` on `I ×ˢ U` and `s ↦ ψ s (x s)` has zero derivative along
every local ODE solution `IsLocalODESolOn f I U J x`. -/
def IsConservedQuantityOn (f : ℝ → E → E) (I : Set ℝ) (U : Set E) (ψ : ℝ → E → W) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U) ∧
    ∀ J x, IsLocalODESolOn f I U J x → ∀ t ∈ J, HasDerivAt (fun s ↦ ψ s (x s)) 0 t

lemma isConservedQuantityOn_def (f : ℝ → E → E) (I : Set ℝ) (U : Set E) (ψ : ℝ → E → W) :
    IsConservedQuantityOn f I U ψ = (ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U) ∧
      ∀ J x, IsLocalODESolOn f I U J x → ∀ t ∈ J, HasDerivAt (fun s ↦ ψ s (x s)) 0 t) := rfl

@[simp, grind =] lemma isConservedQuantityOn_iff {f : ℝ → E → E} {I : Set ℝ} {U : Set E}
    {ψ : ℝ → E → W} : IsConservedQuantityOn f I U ψ ↔
      ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U) ∧
        ∀ J x, IsLocalODESolOn f I U J x → ∀ t ∈ J, HasDerivAt (fun s ↦ ψ s (x s)) 0 t := Iff.rfl

theorem IsConservedQuantityOn.contDiffOn {f : ℝ → E → E} {I : Set ℝ} {U : Set E}
    {ψ : ℝ → E → W} (hψ : IsConservedQuantityOn f I U ψ) :
    ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U) := hψ.1

theorem IsConservedQuantityOn.hasDerivAt {f : ℝ → E → E} {I : Set ℝ} {U : Set E}
    {ψ : ℝ → E → W} (hψ : IsConservedQuantityOn f I U ψ) {J : Set ℝ} {x : ℝ → E}
    (hx : IsLocalODESolOn f I U J x) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s ↦ ψ s (x s)) 0 t := hψ.2 J x hx t ht

/-- A conserved quantity `ψ` is constant along every local ODE solution on any preconnected open
time set `J`. -/
theorem IsConservedQuantityOn.eq_const {f : ℝ → E → E} {I : Set ℝ} {U : Set E} {ψ : ℝ → E → W}
    (hψ : IsConservedQuantityOn f I U ψ) {J : Set ℝ} {x : ℝ → E}
    (hx : IsLocalODESolOn f I U J x) (hJ : IsPreconnected J) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) : ψ t₁ (x t₁) = ψ t₂ (x t₂) :=
  hx.isOpen.is_const_of_deriv_eq_zero hJ
    (fun _ ht ↦ (hψ.hasDerivAt hx ht).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (hψ.hasDerivAt hx ht).deriv) ht₁ ht₂
end ConservedQuantity

/-! ### 2. Picard–Lindelöf Local Existence on Open Product Domains -/

section PicardLindelofExistence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Local Picard–Lindelöf Existence**: on a real Banach space `E`, if `I` and `U` are open,
`f` is jointly continuous on `I ×ˢ U`, and `f` is locally Lipschitz in its state argument near
every `(t, x) ∈ I ×ˢ U`, then every `(t₀, x₀) ∈ I ×ˢ U` lies on a local ODE solution
`IsLocalODESolOn f I U J x` with `t₀ ∈ J` and `x t₀ = x₀`. -/
theorem exists_isLocalODESolOn_of_continuousOn_locallyLipschitz
    {f : ℝ → E → E} {I : Set ℝ} {U : Set E} (hI : IsOpen I) (hU : IsOpen U)
    (hf_cont : ContinuousOn (Function.uncurry f) (I ×ˢ U))
    (hf_lip : ∀ t ∈ I, ∀ x ∈ U,
      ∃ K : ℝ≥0, ∃ J ∈ 𝓝 t, ∃ V ∈ 𝓝 x, ∀ s ∈ J, LipschitzOnWith K (f s) V)
    {t₀ : ℝ} {x₀ : E} (ht₀ : t₀ ∈ I) (hx₀ : x₀ ∈ U) :
    ∃ J x, IsLocalODESolOn f I U J x ∧ t₀ ∈ J ∧ x t₀ = x₀ := by
  have hcont_at : ContinuousAt (Function.uncurry f) (t₀, x₀) :=
    hf_cont.continuousAt ((hI.prod hU).mem_nhds ⟨ht₀, hx₀⟩)
  have hnorm_nhds : {p : ℝ × E | ‖Function.uncurry f p‖ < ‖f t₀ x₀‖ + 1} ∈ 𝓝 (t₀, x₀) :=
    hcont_at.norm.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnorm_nhds
  obtain ⟨J₁, hJ₁, V₁, hV₁, hJV₁⟩ := hnorm_nhds
  obtain ⟨K, J_lip, hJ_lip, V_lip, hV_lip, hlip⟩ := hf_lip t₀ ht₀ x₀ hx₀
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hI.mem_nhds ht₀) (Filter.inter_mem hJ₁ hJ_lip))
  obtain ⟨a, ha_pos, ha⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hx₀) (Filter.inter_mem hV₁ hV_lip))
  let r : ℝ := a / 2
  have hr_pos : 0 < r := half_pos ha_pos
  let L : ℝ≥0 := ⟨‖f t₀ x₀‖ + 1, by positivity⟩
  let δ : ℝ := min (δ₀ / 2) (r / ((L : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by positivity)
  let rnn : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hIcc_ball : Icc (t₀ - δ) (t₀ + δ) ⊆ ball t₀ δ₀ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ ≤ δ₀ / 2 := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  have hclosed_ball : closedBall x₀ r ⊆ ball x₀ a := closedBall_subset_ball (half_lt_self ha_pos)
  have hL_mul : (L : ℝ) * δ ≤ r := calc
    (L : ℝ) * δ ≤ (L : ℝ) * (r / ((L : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) L.2
    _ = (L : ℝ) / ((L : ℝ) + 1) * r := by ring
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)) hr_pos.le
    _ = r := one_mul r
  let t₀_sub : Icc (t₀ - δ) (t₀ + δ) := ⟨t₀, ⟨by linarith, by linarith⟩⟩
  have hPL : IsPicardLindelof f t₀_sub x₀ rnn 0 L K :=
    { lipschitzOnWith := fun t ht ↦
        (hlip t (hδ₀ (hIcc_ball ht)).2.2).mono (fun _ hy ↦ (ha (hclosed_ball hy)).2.2)
      continuousOn := fun x hx ↦
        hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨(hδ₀ (hIcc_ball ht)).1, (ha (hclosed_ball hx)).1⟩
      norm_le := fun t ht x hx ↦ le_of_lt
        (hJV₁ (mk_mem_prod (hδ₀ (hIcc_ball ht)).2.1 (ha (hclosed_ball hx)).2.1))
      mul_max_le := by
        change (L : ℝ) * max (t₀ + δ - t₀) (t₀ - (t₀ - δ)) ≤ r - 0
        simpa using hL_mul }
  obtain ⟨x, hx₀_eq, hx_ode⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hx_open : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt x (f t (x t)) t := fun t ht ↦
    (hx_ode t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hx_pre : x ⁻¹' U ∈ 𝓝 t₀ :=
    (hx_open t₀ ⟨by linarith, by linarith⟩).continuousAt.preimage_mem_nhds
      (hx₀_eq ▸ hU.mem_nhds hx₀)
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Ioo_mem_nhds (by linarith : t₀ - δ < t₀) (by linarith : t₀ < t₀ + δ))
      hx_pre)
  refine ⟨ball t₀ δ', x, ⟨isOpen_ball, fun t ht ↦ ?_, fun t ht ↦ ?_⟩, mem_ball_self hδ'_pos,
    hx₀_eq⟩
  · exact (hδ₀ (hIcc_ball (Ioo_subset_Icc_self (hδ' ht).1))).1
  · exact ⟨(hδ' ht).2, hx_open t (hδ' ht).1⟩

/-- `ContDiffOn ℝ 1` corollary of local Picard–Lindelöf existence on open product domains. -/
theorem exists_isLocalODESolOn_of_contDiffOn
    {f : ℝ → E → E} {I : Set ℝ} {U : Set E} (hI : IsOpen I) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ U))
    {t₀ : ℝ} {x₀ : E} (ht₀ : t₀ ∈ I) (hx₀ : x₀ ∈ U) :
    ∃ J x, IsLocalODESolOn f I U J x ∧ t₀ ∈ J ∧ x t₀ = x₀ := by
  refine exists_isLocalODESolOn_of_continuousOn_locallyLipschitz hI hU hf.continuousOn ?_
    ht₀ hx₀
  intro t ht x hx
  obtain ⟨K, W, hW, hlip⟩ :=
    (hf.contDiffAt ((hI.prod hU).mem_nhds (mk_mem_prod ht hx))).exists_lipschitzOnWith
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
  obtain ⟨J, hJ, V, hV, hJV⟩ := hW
  exact ⟨K, J, hJ, V, hV, fun s hs u hu v hv ↦ by
    simpa [Function.uncurry, Prod.edist_eq, edist_self] using
      hlip (hJV (mk_mem_prod hs hu)) (hJV (mk_mem_prod hs hv))⟩

/-- Autonomous `LocallyLipschitzOn` corollary of local Picard–Lindelöf existence. -/
theorem exists_isLocalODESolOn_autonomous_of_locallyLipschitzOn
    {f : E → E} {I : Set ℝ} {U : Set E} (hI : IsOpen I) (hU : IsOpen U)
    (hf : LocallyLipschitzOn U f) {t₀ : ℝ} {x₀ : E} (ht₀ : t₀ ∈ I) (hx₀ : x₀ ∈ U) :
    ∃ J x, IsLocalODESolOn (fun _ ↦ f) I U J x ∧ t₀ ∈ J ∧ x t₀ = x₀ := by
  have hf_cont : ContinuousOn (Function.uncurry (fun _ : ℝ ↦ f)) (I ×ˢ U) :=
    hf.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
  refine exists_isLocalODESolOn_of_continuousOn_locallyLipschitz hI hU hf_cont ?_ ht₀ hx₀
  intro _ _ x hx
  obtain ⟨K, V, hV, hlip⟩ := hf hx
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hV
  exact ⟨K, univ, Filter.univ_mem, V, hV, fun _ _ ↦ hlip⟩
end PicardLindelofExistence

/-! ### 3. Conservation Law Multipliers and Wan–Bihlo–Nave Characterization -/

section ConservationLawMultipliers
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Velocity-dependent conservation law multiplier `Λ(t, x, ẋ)` on `I ×ˢ U ×ˢ U1` associated
with `ψ : ℝ → E → W` and ODE `x' = f t x`. -/
def IsGenConservationLawMultiplier (f : ℝ → E → E) (I : Set ℝ) (U U1 : Set E)
    (ψ : ℝ → E → W) (Λ : ℝ → E → E → (E →L[ℝ] W)) : Prop :=
  ContinuousOn (fun p : ℝ × E × E ↦ Λ p.1 p.2.1 p.2.2) (I ×ˢ U ×ˢ U1) ∧
    ∀ J x, IsOpen J → J ⊆ I → ContDiffOn ℝ 1 x J → (∀ t ∈ J, x t ∈ U ∧ deriv x t ∈ U1) →
      ∀ t₀ ∈ J, HasDerivAt (fun s ↦ ψ s (x s))
        (Λ t₀ (x t₀) (deriv x t₀) (deriv x t₀ - f t₀ (x t₀))) t₀

lemma isGenConservationLawMultiplier_def (f : ℝ → E → E) (I : Set ℝ) (U U1 : Set E)
    (ψ : ℝ → E → W) (Λ : ℝ → E → E → (E →L[ℝ] W)) :
    IsGenConservationLawMultiplier f I U U1 ψ Λ =
      (ContinuousOn (fun p : ℝ × E × E ↦ Λ p.1 p.2.1 p.2.2) (I ×ˢ U ×ˢ U1) ∧
        ∀ J x, IsOpen J → J ⊆ I → ContDiffOn ℝ 1 x J → (∀ t ∈ J, x t ∈ U ∧ deriv x t ∈ U1) →
          ∀ t₀ ∈ J, HasDerivAt (fun s ↦ ψ s (x s))
            (Λ t₀ (x t₀) (deriv x t₀) (deriv x t₀ - f t₀ (x t₀))) t₀) := rfl

@[simp, grind =] lemma isGenConservationLawMultiplier_iff {f : ℝ → E → E} {I : Set ℝ}
    {U U1 : Set E} {ψ : ℝ → E → W} {Λ : ℝ → E → E → (E →L[ℝ] W)} :
    IsGenConservationLawMultiplier f I U U1 ψ Λ ↔
      ContinuousOn (fun p : ℝ × E × E ↦ Λ p.1 p.2.1 p.2.2) (I ×ˢ U ×ˢ U1) ∧
        ∀ J x, IsOpen J → J ⊆ I → ContDiffOn ℝ 1 x J → (∀ t ∈ J, x t ∈ U ∧ deriv x t ∈ U1) →
          ∀ t₀ ∈ J, HasDerivAt (fun s ↦ ψ s (x s))
            (Λ t₀ (x t₀) (deriv x t₀) (deriv x t₀ - f t₀ (x t₀))) t₀ := Iff.rfl

/-- State-dependent conservation law multiplier `Λ(t, x)` on `I ×ˢ U` tested along arbitrary
`C¹` curves on open subsets `J ⊆ I` taking values in `U`. -/
def IsConservationLawMultiplier (f : ℝ → E → E) (I : Set ℝ) (U : Set E)
    (ψ : ℝ → E → W) (Λ : ℝ → E → (E →L[ℝ] W)) : Prop :=
  ContinuousOn (Function.uncurry Λ) (I ×ˢ U) ∧
    ∀ J x, IsOpen J → J ⊆ I → ContDiffOn ℝ 1 x J → (∀ t ∈ J, x t ∈ U) →
      ∀ t₀ ∈ J, HasDerivAt (fun s ↦ ψ s (x s))
        (Λ t₀ (x t₀) (deriv x t₀ - f t₀ (x t₀))) t₀

lemma isConservationLawMultiplier_def (f : ℝ → E → E) (I : Set ℝ) (U : Set E)
    (ψ : ℝ → E → W) (Λ : ℝ → E → (E →L[ℝ] W)) :
    IsConservationLawMultiplier f I U ψ Λ =
      (ContinuousOn (Function.uncurry Λ) (I ×ˢ U) ∧
        ∀ J x, IsOpen J → J ⊆ I → ContDiffOn ℝ 1 x J → (∀ t ∈ J, x t ∈ U) →
          ∀ t₀ ∈ J, HasDerivAt (fun s ↦ ψ s (x s))
            (Λ t₀ (x t₀) (deriv x t₀ - f t₀ (x t₀))) t₀) := rfl

@[simp, grind =] lemma isConservationLawMultiplier_iff {f : ℝ → E → E} {I : Set ℝ} {U : Set E}
    {ψ : ℝ → E → W} {Λ : ℝ → E → (E →L[ℝ] W)} :
    IsConservationLawMultiplier f I U ψ Λ ↔
      ContinuousOn (Function.uncurry Λ) (I ×ˢ U) ∧
        ∀ J x, IsOpen J → J ⊆ I → ContDiffOn ℝ 1 x J → (∀ t ∈ J, x t ∈ U) →
          ∀ t₀ ∈ J, HasDerivAt (fun s ↦ ψ s (x s))
            (Λ t₀ (x t₀) (deriv x t₀ - f t₀ (x t₀))) t₀ := Iff.rfl

/-- Global-on-`I` variant of a state-dependent conservation law multiplier `Λ(t, x)`, tested on
all `C¹` curves `x` defined on all of `I` into `U`. -/
def IsConservationLawMultiplierOn (f : ℝ → E → E) (I : Set ℝ) (U : Set E)
    (ψ : ℝ → E → W) (Λ : ℝ → E → (E →L[ℝ] W)) : Prop :=
  ContinuousOn (Function.uncurry Λ) (I ×ˢ U) ∧
    ∀ x, ContDiffOn ℝ 1 x I → (∀ t ∈ I, x t ∈ U) →
      ∀ t₀ ∈ I, HasDerivAt (fun s ↦ ψ s (x s))
        (Λ t₀ (x t₀) (deriv x t₀ - f t₀ (x t₀))) t₀

lemma isConservationLawMultiplierOn_def (f : ℝ → E → E) (I : Set ℝ) (U : Set E)
    (ψ : ℝ → E → W) (Λ : ℝ → E → (E →L[ℝ] W)) :
    IsConservationLawMultiplierOn f I U ψ Λ =
      (ContinuousOn (Function.uncurry Λ) (I ×ˢ U) ∧
        ∀ x, ContDiffOn ℝ 1 x I → (∀ t ∈ I, x t ∈ U) →
          ∀ t₀ ∈ I, HasDerivAt (fun s ↦ ψ s (x s))
            (Λ t₀ (x t₀) (deriv x t₀ - f t₀ (x t₀))) t₀) := rfl

@[simp, grind =] lemma isConservationLawMultiplierOn_iff {f : ℝ → E → E} {I : Set ℝ} {U : Set E}
    {ψ : ℝ → E → W} {Λ : ℝ → E → (E →L[ℝ] W)} :
    IsConservationLawMultiplierOn f I U ψ Λ ↔
      ContinuousOn (Function.uncurry Λ) (I ×ˢ U) ∧
        ∀ x, ContDiffOn ℝ 1 x I → (∀ t ∈ I, x t ∈ U) →
          ∀ t₀ ∈ I, HasDerivAt (fun s ↦ ψ s (x s))
            (Λ t₀ (x t₀) (deriv x t₀ - f t₀ (x t₀))) t₀ := Iff.rfl

/-- Every state-dependent conservation law multiplier lifts to a velocity-dependent conservation
law multiplier independent of `ẋ` on any velocity subset `U1`. -/
theorem IsConservationLawMultiplier.isGenConservationLawMultiplier {f : ℝ → E → E}
    {I : Set ℝ} {U U1 : Set E} {ψ : ℝ → E → W} {Λ : ℝ → E → (E →L[ℝ] W)}
    (hΛ : IsConservationLawMultiplier f I U ψ Λ) :
    IsGenConservationLawMultiplier f I U U1 ψ (fun t x _ ↦ Λ t x) :=
  ⟨hΛ.1.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun J x hJ hJI hx hxU t₀ ht₀ ↦
    hΛ.2 J x hJ hJI hx (fun t ht ↦ (hxU t ht).1) t₀ ht₀⟩

/-- When `I` is open, `IsConservationLawMultiplier` implies `IsConservationLawMultiplierOn`. -/
theorem IsConservationLawMultiplier.isConservationLawMultiplierOn {f : ℝ → E → E}
    {I : Set ℝ} {U : Set E} {ψ : ℝ → E → W} {Λ : ℝ → E → (E →L[ℝ] W)}
    (hI : IsOpen I) (hΛ : IsConservationLawMultiplier f I U ψ Λ) :
    IsConservationLawMultiplierOn f I U ψ Λ :=
  ⟨hΛ.1, fun x hx hxU t₀ ht₀ ↦ hΛ.2 I x hI Subset.rfl hx hxU t₀ ht₀⟩

/-- Total-derivative decomposition along a differentiable curve `x : ℝ → E` for a `C¹` function
`ψ : ℝ → E → W` on an open product `I ×ˢ U`:
`d/ds [ψ(s, x(s))]|_{s = t₀} = ∂_t ψ(t₀, x(t₀)) + D_x ψ(t₀, x(t₀))(x'(t₀))`. -/
theorem hasDerivAt_comp_uncurry_of_contDiffOn {I : Set ℝ} {U : Set E} {ψ : ℝ → E → W}
    (hI : IsOpen I) (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U))
    {x : ℝ → E} {v : E} {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hx₀ : x t₀ ∈ U) (hx : HasDerivAt x v t₀) :
    HasDerivAt (fun s ↦ ψ s (x s))
      (deriv (fun s ↦ ψ s (x t₀)) t₀ + fderiv ℝ (fun y ↦ ψ t₀ y) (x t₀) v) t₀ := by
  have hF : HasFDerivAt (Function.uncurry ψ)
      (fderiv ℝ (Function.uncurry ψ) (t₀, x t₀)) (t₀, x t₀) :=
    ((hψ.contDiffAt ((hI.prod hU).mem_nhds ⟨ht₀, hx₀⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ ψ s (x s))
      (fderiv ℝ (Function.uncurry ψ) (t₀, x t₀) (1, v)) t₀ := by
    simpa [Function.comp_def] using hF.comp_hasDerivAt t₀ ((hasDerivAt_id' t₀).prodMk hx)
  have ht_comp : HasDerivAt (fun s ↦ ψ s (x t₀))
      (fderiv ℝ (Function.uncurry ψ) (t₀, x t₀) (1, 0)) t₀ := by
    simpa [Function.comp_def] using
      hF.comp_hasDerivAt t₀ ((hasDerivAt_id' t₀).prodMk (hasDerivAt_const t₀ (x t₀)))
  have hx_fderiv : fderiv ℝ (fun y ↦ ψ t₀ y) (x t₀) v =
      fderiv ℝ (Function.uncurry ψ) (t₀, x t₀) (0, v) := by
    have hy : HasFDerivAt (fun y : E ↦ ψ t₀ y)
        ((fderiv ℝ (Function.uncurry ψ) (t₀, x t₀)).comp
          ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) (x t₀) := by
      simpa [Function.comp_def] using
        hF.comp (x t₀) ((hasFDerivAt_const t₀ (x t₀)).prodMk (hasFDerivAt_id (x t₀)))
    simpa using DFunLike.congr_fun hy.fderiv v
  have hsplit : ((1 : ℝ), v) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), v) := by ext <;> simp
  rw [ht_comp.deriv, hx_fderiv, ← map_add, ← hsplit]
  exact hcomp

private noncomputable def arctanProbe (x₀ v : E) (t₀ ε t : ℝ) : E :=
  let c := ε / (2 * (‖v‖ + 1))
  x₀ + (c * Real.arctan (c⁻¹ * (t - t₀))) • v

private lemma arctanProbe_mem_ball {x₀ v : E} {t₀ ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    arctanProbe x₀ v t₀ ε t ∈ ball x₀ ε := by
  let c : ℝ := ε / (2 * (‖v‖ + 1))
  have hc : 0 < c := by positivity
  have hpi : |Real.arctan (c⁻¹ * (t - t₀))| ≤ 2 := by
    have hlt := Real.arctan_mem_Ioo (c⁻¹ * (t - t₀))
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    rw [abs_le]; constructor <;> linarith [hlt.1, hlt.2]
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖x₀ + (c * Real.arctan (c⁻¹ * (t - t₀))) • v - x₀‖ < ε
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  calc c * |Real.arctan (c⁻¹ * (t - t₀))| * ‖v‖
      ≤ c * 2 * ‖v‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi hc.le)
        (norm_nonneg v)
    _ = ε * (‖v‖ / (‖v‖ + 1)) := by dsimp [c]; field_simp
    _ < ε := mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).mpr (lt_add_one ‖v‖))

private lemma arctanProbe_contDiff (x₀ v : E) (t₀ ε : ℝ) :
    ContDiff ℝ 1 (arctanProbe x₀ v t₀ ε) := by
  unfold arctanProbe
  exact contDiff_const.add ((contDiff_const.mul
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).arctan)).smul contDiff_const)

private lemma arctanProbe_self (x₀ v : E) (t₀ ε : ℝ) : arctanProbe x₀ v t₀ ε t₀ = x₀ := by
  simp [arctanProbe, Real.arctan_zero]

private lemma arctanProbe_hasDerivAt {x₀ v : E} {t₀ ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (arctanProbe x₀ v t₀ ε) v t₀ := by
  let c : ℝ := ε / (2 * (‖v‖ + 1))
  have hc : c ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t ↦ c⁻¹ * (t - t₀)) c⁻¹ t₀ := by
    simpa using ((hasDerivAt_id t₀).sub_const t₀).const_mul c⁻¹
  have h2 : HasDerivAt (fun t ↦ Real.arctan (c⁻¹ * (t - t₀))) c⁻¹ t₀ := by simpa using h1.arctan
  have h3 : HasDerivAt (fun t ↦ c * Real.arctan (c⁻¹ * (t - t₀))) 1 t₀ := by
    simpa [mul_inv_cancel₀ hc] using h2.const_mul c
  have h4 : HasDerivAt (fun t ↦ x₀ + (c * Real.arctan (c⁻¹ * (t - t₀))) • v) v t₀ := by
    simpa only [zero_add, one_smul] using (hasDerivAt_const t₀ x₀).fun_add (h3.smul_const v)
  exact h4

/-- A velocity-dependent conservation law multiplier on open `I ×ˢ U ×ˢ U1` implies that `ψ` is
a conserved quantity on `I ×ˢ U` whenever `f` maps `I ×ˢ U` into `U1`. -/
theorem IsGenConservationLawMultiplier.isConservedQuantityOn {f : ℝ → E → E}
    {I : Set ℝ} {U U1 : Set E} {ψ : ℝ → E → W} {Λ : ℝ → E → E → (E →L[ℝ] W)}
    (hI : IsOpen I) (hU : IsOpen U) (hU1 : IsOpen U1)
    (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U))
    (hfU1 : ∀ t ∈ I, ∀ x ∈ U, f t x ∈ U1)
    (hΛ : IsGenConservationLawMultiplier f I U U1 ψ Λ) :
    IsConservedQuantityOn f I U ψ := by
  refine ⟨hψ, fun J x hx t₀ ht₀ ↦ ?_⟩
  let x₀ := x t₀
  let v₀ := f t₀ x₀
  have hx₀ : x₀ ∈ U := hx.mem ht₀
  have hv₀ : v₀ ∈ U1 := hfU1 t₀ (hx.subset ht₀) x₀ hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let γ := arctanProbe x₀ v₀ t₀ ε
  have hγ_deriv : HasDerivAt γ v₀ t₀ := arctanProbe_hasDerivAt hε
  have hv₀' : deriv γ t₀ ∈ U1 := by simpa [hγ_deriv.deriv] using hv₀
  have hγ_pre : deriv γ ⁻¹' U1 ∈ 𝓝 t₀ :=
    ((arctanProbe_contDiff x₀ v₀ t₀ ε).continuous_deriv (le_refl 1)).continuousAt.preimage_mem_nhds
      (hU1.mem_nhds hv₀')
  obtain ⟨J', hJ'_sub, hJ'_open, hJ'_mem⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem (hx.isOpen.mem_nhds ht₀) hγ_pre)
  have hΛγ := hΛ.2 J' γ hJ'_open (fun t ht ↦ hx.subset (hJ'_sub ht).1)
    ((arctanProbe_contDiff x₀ v₀ t₀ ε).contDiffOn)
    (fun t ht ↦ ⟨hball (arctanProbe_mem_ball hε t), (hJ'_sub ht).2⟩) t₀ hJ'_mem
  dsimp [γ] at hΛγ
  rw [arctanProbe_self, show deriv (arctanProbe x₀ v₀ t₀ ε) t₀ = v₀ from hγ_deriv.deriv,
    sub_self, map_zero] at hΛγ
  have hchain_γ := hasDerivAt_comp_uncurry_of_contDiffOn hI hU hψ (hx.subset ht₀)
    (by simpa [γ, arctanProbe_self] using hx₀) hγ_deriv
  dsimp [γ] at hchain_γ
  rw [arctanProbe_self] at hchain_γ
  have hsum0 : deriv (fun s ↦ ψ s x₀) t₀ + fderiv ℝ (fun y ↦ ψ t₀ y) x₀ v₀ = 0 :=
    hchain_γ.unique hΛγ
  simpa [x₀, v₀, hsum0] using hasDerivAt_comp_uncurry_of_contDiffOn hI hU hψ (hx.subset ht₀) hx₀
    (hx.hasDerivAt ht₀)

/-- Sufficient first-order partial-derivative criterion: if `ψ ∈ C¹(I ×ˢ U)`,
`Λ t x = D_x ψ(t, x)`, and `Λ t x (f t x) = -∂_t ψ(t, x)` on open `I ×ˢ U`, then `Λ` is a
conservation law multiplier (in both local and global-on-`I` senses) and `ψ` is a conserved
quantity on `I ×ˢ U`. -/
theorem isConservationLawMultiplier_of_fderiv {f : ℝ → E → E} {I : Set ℝ} {U : Set E}
    {ψ : ℝ → E → W} {Λ : ℝ → E → (E →L[ℝ] W)}
    (hI : IsOpen I) (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U))
    (hΛ_eq : ∀ t ∈ I, ∀ x ∈ U, Λ t x = fderiv ℝ (fun y ↦ ψ t y) x)
    (hΛ_f : ∀ t ∈ I, ∀ x ∈ U, Λ t x (f t x) = -deriv (fun s ↦ ψ s x) t) :
    IsConservationLawMultiplier f I U ψ Λ ∧
      IsConservationLawMultiplierOn f I U ψ Λ ∧
      IsConservedQuantityOn f I U ψ := by
  have hcont : ContinuousOn (Function.uncurry Λ) (I ×ˢ U) :=
    (hψ.fderiv_right hU (n := 0)).continuousOn.congr fun p hp ↦ hΛ_eq p.1 hp.1 p.2 hp.2
  have hmult : IsConservationLawMultiplier f I U ψ Λ := by
    refine ⟨hcont, fun J x hJ hJI hx hxU t₀ ht₀ ↦ ?_⟩
    have hchain := hasDerivAt_comp_uncurry_of_contDiffOn hI hU hψ (hJI ht₀) (hxU t₀ ht₀)
      ((hx.differentiableOn one_ne_zero).differentiableAt (hJ.mem_nhds ht₀)).hasDerivAt
    have hid : deriv (fun s ↦ ψ s (x t₀)) t₀ + fderiv ℝ (fun y ↦ ψ t₀ y) (x t₀) (deriv x t₀) =
        Λ t₀ (x t₀) (deriv x t₀ - f t₀ (x t₀)) := by
      rw [map_sub, ← hΛ_eq t₀ (hJI ht₀) (x t₀) (hxU t₀ ht₀),
        hΛ_f t₀ (hJI ht₀) (x t₀) (hxU t₀ ht₀)]
      abel
    exact hid ▸ hchain
  have hcons : IsConservedQuantityOn f I U ψ := by
    refine ⟨hψ, fun J x hx t₀ ht₀ ↦ ?_⟩
    have hchain := hasDerivAt_comp_uncurry_of_contDiffOn hI hU hψ (hx.subset ht₀) (hx.mem ht₀)
      (hx.hasDerivAt ht₀)
    have hzero : deriv (fun s ↦ ψ s (x t₀)) t₀ +
        fderiv ℝ (fun y ↦ ψ t₀ y) (x t₀) (f t₀ (x t₀)) = 0 := by
      rw [← hΛ_eq t₀ (hx.subset ht₀) (x t₀) (hx.mem ht₀),
        hΛ_f t₀ (hx.subset ht₀) (x t₀) (hx.mem ht₀), add_neg_cancel]
    exact hzero ▸ hchain
  exact ⟨hmult, hmult.isConservationLawMultiplierOn hI, hcons⟩

/-- Necessity for a global-on-`I` state-dependent conservation law multiplier `Λ`: for
`ψ ∈ C¹(I ×ˢ U)`, `Λ t₀ x₀ = D_x ψ(t₀, x₀)` and `Λ t₀ x₀ (f t₀ x₀) = -∂_t ψ(t₀, x₀)` on open
`I ×ˢ U`, and `ψ` is conserved on `I ×ˢ U`. -/
theorem eq_fderiv_and_apply_eq_neg_deriv_of_isConservationLawMultiplierOn {f : ℝ → E → E}
    {I : Set ℝ} {U : Set E} {ψ : ℝ → E → W} {Λ : ℝ → E → (E →L[ℝ] W)}
    (hI : IsOpen I) (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U))
    (hΛ : IsConservationLawMultiplierOn f I U ψ Λ) :
    (∀ t₀ ∈ I, ∀ x₀ ∈ U, Λ t₀ x₀ = fderiv ℝ (fun y ↦ ψ t₀ y) x₀) ∧
      (∀ t₀ ∈ I, ∀ x₀ ∈ U, Λ t₀ x₀ (f t₀ x₀) = -deriv (fun s ↦ ψ s x₀) t₀) ∧
      IsConservedQuantityOn f I U ψ := by
  have hΛ_f : ∀ t₀ ∈ I, ∀ x₀ ∈ U, Λ t₀ x₀ (f t₀ x₀) = -deriv (fun s ↦ ψ s x₀) t₀ := by
    intro t₀ ht₀ x₀ hx₀
    have hc := hΛ.2 (fun _ ↦ x₀) contDiffOn_const (fun _ _ ↦ hx₀) t₀ ht₀
    simp only [deriv_const', zero_sub, map_neg] at hc
    exact neg_eq_iff_eq_neg.mp hc.deriv.symm
  have hΛ_eq : ∀ t₀ ∈ I, ∀ x₀ ∈ U, Λ t₀ x₀ = fderiv ℝ (fun y ↦ ψ t₀ y) x₀ := by
    intro t₀ ht₀ x₀ hx₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    ext v
    let γ := arctanProbe x₀ v t₀ ε
    have hγ_deriv : HasDerivAt γ v t₀ := arctanProbe_hasDerivAt hε
    have hΛγ := hΛ.2 γ ((arctanProbe_contDiff x₀ v t₀ ε).contDiffOn)
      (fun t _ ↦ hball (arctanProbe_mem_ball hε t)) t₀ ht₀
    dsimp [γ] at hΛγ
    rw [arctanProbe_self, show deriv (arctanProbe x₀ v t₀ ε) t₀ = v from hγ_deriv.deriv] at hΛγ
    have hchain := hasDerivAt_comp_uncurry_of_contDiffOn hI hU hψ ht₀
      (by simpa [γ, arctanProbe_self] using hx₀) hγ_deriv
    dsimp [γ] at hchain
    rw [arctanProbe_self] at hchain
    have heq := hΛγ.unique hchain
    rw [map_sub, hΛ_f t₀ ht₀ x₀ hx₀] at heq
    exact sub_eq_iff_eq_add.mp heq |>.trans (by abel)
  exact ⟨hΛ_eq, hΛ_f, (isConservationLawMultiplier_of_fderiv hI hU hψ hΛ_eq hΛ_f).2.2⟩

/-- Necessity for a state-dependent conservation law multiplier `Λ`: for `ψ ∈ C¹(I ×ˢ U)`,
`Λ t₀ x₀ = D_x ψ(t₀, x₀)` and `Λ t₀ x₀ (f t₀ x₀) = -∂_t ψ(t₀, x₀)` on open `I ×ˢ U`, and `ψ` is
conserved on `I ×ˢ U`. -/
theorem eq_fderiv_and_apply_eq_neg_deriv_of_isConservationLawMultiplier {f : ℝ → E → E}
    {I : Set ℝ} {U : Set E} {ψ : ℝ → E → W} {Λ : ℝ → E → (E →L[ℝ] W)}
    (hI : IsOpen I) (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U))
    (hΛ : IsConservationLawMultiplier f I U ψ Λ) :
    (∀ t₀ ∈ I, ∀ x₀ ∈ U, Λ t₀ x₀ = fderiv ℝ (fun y ↦ ψ t₀ y) x₀) ∧
      (∀ t₀ ∈ I, ∀ x₀ ∈ U, Λ t₀ x₀ (f t₀ x₀) = -deriv (fun s ↦ ψ s x₀) t₀) ∧
      IsConservedQuantityOn f I U ψ :=
  eq_fderiv_and_apply_eq_neg_deriv_of_isConservationLawMultiplierOn hI hU hψ
    (hΛ.isConservationLawMultiplierOn hI)

/-- On open `I ×ˢ U` with `ψ ∈ C¹(I ×ˢ U)`, the local-`J ⊆ I` and global-on-`I` definitions of
state-dependent conservation law multiplier coincide. -/
theorem isConservationLawMultiplier_iff_isConservationLawMultiplierOn {f : ℝ → E → E}
    {I : Set ℝ} {U : Set E} {ψ : ℝ → E → W} {Λ : ℝ → E → (E →L[ℝ] W)}
    (hI : IsOpen I) (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U)) :
    IsConservationLawMultiplier f I U ψ Λ ↔ IsConservationLawMultiplierOn f I U ψ Λ :=
  ⟨fun h ↦ h.isConservationLawMultiplierOn hI, fun h ↦
    let ⟨h_eq, h_f, _⟩ := eq_fderiv_and_apply_eq_neg_deriv_of_isConservationLawMultiplierOn
      hI hU hψ h
    (isConservationLawMultiplier_of_fderiv hI hU hψ h_eq h_f).1⟩

/-- Uniqueness of a continuous state-dependent conservation law multiplier on `I ×ˢ U`. -/
theorem IsConservationLawMultiplier.eqOn_fderiv {f : ℝ → E → E} {I : Set ℝ} {U : Set E}
    {ψ : ℝ → E → W} {Λ : ℝ → E → (E →L[ℝ] W)}
    (hI : IsOpen I) (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U))
    (hΛ : IsConservationLawMultiplier f I U ψ Λ) :
    ∀ t ∈ I, ∀ x ∈ U, Λ t x = fderiv ℝ (fun y ↦ ψ t y) x :=
  (eq_fderiv_and_apply_eq_neg_deriv_of_isConservationLawMultiplier hI hU hψ hΛ).1

/-- Multiplier–conservation equivalence: under local ODE solvability on open `I ×ˢ U`, a function
`ψ ∈ C¹(I ×ˢ U)` is a conserved quantity if and only if there exists a state-dependent
conservation law multiplier `Λ`, and any such `Λ` is uniquely determined on `I ×ˢ U` as
`D_x ψ`. -/
theorem existsUnique_isConservationLawMultiplier_iff_isConservedQuantityOn {f : ℝ → E → E}
    {I : Set ℝ} {U : Set E} {ψ : ℝ → E → W}
    (hI : IsOpen I) (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U))
    (hsol : ∀ t₀ ∈ I, ∀ x₀ ∈ U, ∃ J x, IsLocalODESolOn f I U J x ∧ t₀ ∈ J ∧ x t₀ = x₀) :
    (∃ Λ : ℝ → E → (E →L[ℝ] W), IsConservationLawMultiplier f I U ψ Λ ∧
      ∀ Λ', IsConservationLawMultiplier f I U ψ Λ' → ∀ t ∈ I, ∀ x ∈ U, Λ' t x = Λ t x) ↔
      IsConservedQuantityOn f I U ψ := by
  constructor
  · rintro ⟨Λ, hΛ, _⟩
    exact (eq_fderiv_and_apply_eq_neg_deriv_of_isConservationLawMultiplier hI hU hψ hΛ).2.2
  · intro hcons
    let Λ : ℝ → E → (E →L[ℝ] W) := fun t x ↦ fderiv ℝ (fun y ↦ ψ t y) x
    have hΛ_f : ∀ t₀ ∈ I, ∀ x₀ ∈ U, Λ t₀ x₀ (f t₀ x₀) = -deriv (fun s ↦ ψ s x₀) t₀ := by
      intro t₀ ht₀ x₀ hx₀
      obtain ⟨J, x, hx, ht₀J, hx₀_eq⟩ := hsol t₀ ht₀ x₀ hx₀
      have h0 := hcons.hasDerivAt hx ht₀J
      have hchain := hasDerivAt_comp_uncurry_of_contDiffOn hI hU hψ ht₀ (hx₀_eq ▸ hx₀)
        (hx.hasDerivAt ht₀J)
      rw [hx₀_eq] at hchain
      exact eq_neg_iff_add_eq_zero.mpr (by simpa [Λ, add_comm] using (h0.unique hchain).symm)
    exact ⟨Λ, (isConservationLawMultiplier_of_fderiv hI hU hψ (fun _ _ _ _ ↦ rfl) hΛ_f).1,
      fun Λ' hΛ' t ht x hx ↦ hΛ'.eqOn_fderiv hI hU hψ t ht x hx⟩

/-- Global `∃!` specialization of the multiplier–conservation equivalence on
`Set.univ ×ˢ Set.univ`. -/
theorem existsUnique_isConservationLawMultiplier_univ_iff {f : ℝ → E → E} {ψ : ℝ → E → W}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hsol : ∀ (t₀ : ℝ) (x₀ : E), ∃ J x, IsLocalODESolOn f univ univ J x ∧ t₀ ∈ J ∧ x t₀ = x₀) :
    (∃! Λ : ℝ → E → (E →L[ℝ] W), IsConservationLawMultiplier f univ univ ψ Λ) ↔
      IsConservedQuantityOn f univ univ ψ := by
  have hiff := existsUnique_isConservationLawMultiplier_iff_isConservedQuantityOn
    isOpen_univ isOpen_univ hψ.contDiffOn (fun t₀ _ x₀ _ ↦ hsol t₀ x₀)
  constructor
  · rintro ⟨Λ, hΛ, _⟩
    exact hiff.mp ⟨Λ, hΛ, fun Λ' hΛ' t _ x _ ↦
      (hΛ'.eqOn_fderiv isOpen_univ isOpen_univ hψ.contDiffOn t trivial x trivial).trans
        (hΛ.eqOn_fderiv isOpen_univ isOpen_univ hψ.contDiffOn t trivial x trivial).symm⟩
  · intro hcons
    obtain ⟨Λ, hΛ, huniq⟩ := hiff.mpr hcons
    exact ⟨Λ, hΛ, fun Λ' hΛ' ↦ funext fun t ↦ funext fun x ↦ huniq Λ' hΛ' t trivial x trivial⟩

/-- Banach-space Picard–Lindelöf corollary of the multiplier–conservation equivalence. -/
theorem existsUnique_isConservationLawMultiplier_iff_of_continuousOn_locallyLipschitz
    [CompleteSpace E] {f : ℝ → E → E} {I : Set ℝ} {U : Set E} {ψ : ℝ → E → W}
    (hI : IsOpen I) (hU : IsOpen U)
    (hf_cont : ContinuousOn (Function.uncurry f) (I ×ˢ U))
    (hf_lip : ∀ t ∈ I, ∀ x ∈ U,
      ∃ K : ℝ≥0, ∃ J ∈ 𝓝 t, ∃ V ∈ 𝓝 x, ∀ s ∈ J, LipschitzOnWith K (f s) V)
    (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U)) :
    (∃ Λ : ℝ → E → (E →L[ℝ] W), IsConservationLawMultiplier f I U ψ Λ ∧
      ∀ Λ', IsConservationLawMultiplier f I U ψ Λ' → ∀ t ∈ I, ∀ x ∈ U, Λ' t x = Λ t x) ↔
      IsConservedQuantityOn f I U ψ :=
  existsUnique_isConservationLawMultiplier_iff_isConservedQuantityOn hI hU hψ
    (fun _ ht₀ _ hx₀ ↦ exists_isLocalODESolOn_of_continuousOn_locallyLipschitz
      hI hU hf_cont hf_lip ht₀ hx₀)

/-- Autonomous specialization: when `f` and `ψ` are independent of `t`, `ψ` is a conserved
quantity on nonempty open `I` and open `U` (under local solvability) iff `Dψ x (f x) = 0` for
every `x ∈ U`, with unique conservation law multiplier `Λ _ x = fderiv ℝ ψ x`. -/
theorem isConservedQuantityOn_autonomous_iff {f : E → E} {I : Set ℝ} {U : Set E} {ψ : E → W}
    (hI : IsOpen I) (hIne : I.Nonempty) (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hsol : ∀ t₀ ∈ I, ∀ x₀ ∈ U,
      ∃ J x, IsLocalODESolOn (fun _ ↦ f) I U J x ∧ t₀ ∈ J ∧ x t₀ = x₀) :
    IsConservedQuantityOn (fun _ ↦ f) I U (fun _ ↦ ψ) ↔
      ∀ x ∈ U, fderiv ℝ ψ x (f x) = 0 := by
  have hψ_prod : ContDiffOn ℝ 1 (Function.uncurry (fun _ : ℝ ↦ ψ)) (I ×ˢ U) :=
    hψ.comp contDiffOn_snd fun _ hp ↦ hp.2
  constructor
  · intro hcons x hx
    obtain ⟨t₀, ht₀⟩ := hIne
    obtain ⟨J, γ, hγ, ht₀J, hγ₀⟩ := hsol t₀ ht₀ x hx
    have h0 := hcons.hasDerivAt hγ ht₀J
    have hchain := hasDerivAt_comp_uncurry_of_contDiffOn hI hU hψ_prod ht₀ (hγ₀ ▸ hx)
      (hγ.hasDerivAt ht₀J)
    simp only [deriv_const', zero_add, hγ₀] at hchain
    exact hchain.unique h0
  · intro hzero
    refine (isConservationLawMultiplier_of_fderiv hI hU hψ_prod
      (Λ := fun _ x ↦ fderiv ℝ ψ x) (fun _ _ _ _ ↦ rfl) fun t _ x hx ↦ ?_).2.2
    simp only [deriv_const', neg_zero]
    exact hzero x hx

/-- Autonomous Banach-space Picard–Lindelöf corollary: when `f` is locally Lipschitz on open `U`,
`ψ ∈ C¹(U)` is conserved on `I ×ˢ U` (`I` open and nonempty) iff `Dψ x (f x) = 0` on `U`. -/
theorem isConservedQuantityOn_autonomous_iff_of_locallyLipschitzOn [CompleteSpace E]
    {f : E → E} {I : Set ℝ} {U : Set E} {ψ : E → W}
    (hI : IsOpen I) (hIne : I.Nonempty) (hU : IsOpen U)
    (hf : LocallyLipschitzOn U f) (hψ : ContDiffOn ℝ 1 ψ U) :
    IsConservedQuantityOn (fun _ ↦ f) I U (fun _ ↦ ψ) ↔
      ∀ x ∈ U, fderiv ℝ ψ x (f x) = 0 :=
  isConservedQuantityOn_autonomous_iff hI hIne hU hψ
    (fun _ ht₀ _ hx₀ ↦ exists_isLocalODESolOn_autonomous_of_locallyLipschitzOn
      hI hU hf ht₀ hx₀)
end ConservationLawMultipliers

/-! ### 4. One-Step DMM Operators, Consistency, and Conservative Schemes -/

section DiscreteStateOperators
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Discrete forward state difference quotient `D_t^τ x = τ⁻¹ • (x₁ - x₀)`. -/
noncomputable def discreteStateDiff (τ : ℝ) (x₁ x₀ : E) : E := τ⁻¹ • (x₁ - x₀)

lemma discreteStateDiff_def (τ : ℝ) (x₁ x₀ : E) :
    discreteStateDiff τ x₁ x₀ = τ⁻¹ • (x₁ - x₀) := rfl

@[simp, grind =] lemma discreteStateDiff_apply (τ : ℝ) (x₁ x₀ : E) :
    discreteStateDiff τ x₁ x₀ = τ⁻¹ • (x₁ - x₀) := rfl

lemma discreteStateDiff_self (τ : ℝ) (x₀ : E) :
    discreteStateDiff τ x₀ x₀ = 0 := by simp [discreteStateDiff]

lemma smul_discreteStateDiff {τ : ℝ} (hτ : τ ≠ 0) (x₁ x₀ : E) :
    τ • discreteStateDiff τ x₁ x₀ = x₁ - x₀ := by
  rw [discreteStateDiff_apply, smul_smul, mul_inv_cancel₀ hτ, one_smul]

lemma discreteStateDiff_eq_zero_iff {τ : ℝ} (hτ : τ ≠ 0) (x₁ x₀ : E) :
    discreteStateDiff τ x₁ x₀ = 0 ↔ x₁ = x₀ := by
  rw [discreteStateDiff_apply, smul_eq_zero, inv_eq_zero, sub_eq_zero, or_iff_right hτ]
end DiscreteStateOperators

section DiscreteTimeOperators
variable {E W : Type*} [AddCommGroup W] [Module ℝ W]
/-- Discrete total time difference quotient
`D_t^τ ψ(t, x₁, x₀) = τ⁻¹ • (ψ (t + τ) x₁ - ψ t x₀)`. -/
noncomputable def discreteTimeDiff (τ : ℝ) (ψ : ℝ → E → W) (t : ℝ) (x₁ x₀ : E) : W :=
  τ⁻¹ • (ψ (t + τ) x₁ - ψ t x₀)

lemma discreteTimeDiff_def (τ : ℝ) (ψ : ℝ → E → W) (t : ℝ) (x₁ x₀ : E) :
    discreteTimeDiff τ ψ t x₁ x₀ = τ⁻¹ • (ψ (t + τ) x₁ - ψ t x₀) := rfl

@[simp, grind =] lemma discreteTimeDiff_apply (τ : ℝ) (ψ : ℝ → E → W) (t : ℝ) (x₁ x₀ : E) :
    discreteTimeDiff τ ψ t x₁ x₀ = τ⁻¹ • (ψ (t + τ) x₁ - ψ t x₀) := rfl

/-- Discrete partial time difference quotient
`∂_t^τ ψ(t, x₀) = τ⁻¹ • (ψ (t + τ) x₀ - ψ t x₀)`. -/
noncomputable def discretePartialTimeDiff (τ : ℝ) (ψ : ℝ → E → W) (t : ℝ) (x₀ : E) : W :=
  τ⁻¹ • (ψ (t + τ) x₀ - ψ t x₀)

lemma discretePartialTimeDiff_def (τ : ℝ) (ψ : ℝ → E → W) (t : ℝ) (x₀ : E) :
    discretePartialTimeDiff τ ψ t x₀ = τ⁻¹ • (ψ (t + τ) x₀ - ψ t x₀) := rfl

@[simp, grind =] lemma discretePartialTimeDiff_apply (τ : ℝ) (ψ : ℝ → E → W) (t : ℝ) (x₀ : E) :
    discretePartialTimeDiff τ ψ t x₀ = τ⁻¹ • (ψ (t + τ) x₀ - ψ t x₀) := rfl

lemma discretePartialTimeDiff_autonomous (τ : ℝ) (ψ : E → W) (t : ℝ) (x₀ : E) :
    discretePartialTimeDiff τ (fun _ ↦ ψ) t x₀ = 0 := by simp [discretePartialTimeDiff]

@[simp, grind =] lemma discreteTimeDiff_self (τ : ℝ) (ψ : ℝ → E → W) (t : ℝ) (x₀ : E) :
    discreteTimeDiff τ ψ t x₀ x₀ = discretePartialTimeDiff τ ψ t x₀ := rfl

lemma discreteTimeDiff_sub_discretePartialTimeDiff (τ : ℝ) (ψ : ℝ → E → W) (t : ℝ) (x₁ x₀ : E) :
    discreteTimeDiff τ ψ t x₁ x₀ - discretePartialTimeDiff τ ψ t x₀ =
      τ⁻¹ • (ψ (t + τ) x₁ - ψ (t + τ) x₀) := by
  simp only [discreteTimeDiff_apply, discretePartialTimeDiff_apply, ← smul_sub]
  congr 1; abel
end DiscreteTimeOperators

section ConservativeOneStepMethods
variable {E W : Type*} [AddCommGroup E] [Module ℝ E]
/-- A one-step method `D_t^τ x = fTau τ t x₁ x₀` is conservative in `ψ` on `I ×ˢ U` when
every step `(t, x₀) ↦ (t + τ, x₁)` inside `I ×ˢ U` (`τ ≠ 0`) solving the discrete equation
preserves `ψ (t + τ) x₁ = ψ t x₀`. -/
def IsConservativeOneStepMethodOn (I : Set ℝ) (U : Set E)
    (fTau : ℝ → ℝ → E → E → E) (ψ : ℝ → E → W) : Prop :=
  ∀ τ t x₁ x₀, τ ≠ 0 → t ∈ I → t + τ ∈ I → x₀ ∈ U → x₁ ∈ U →
    discreteStateDiff τ x₁ x₀ = fTau τ t x₁ x₀ → ψ (t + τ) x₁ = ψ t x₀

lemma isConservativeOneStepMethodOn_def (I : Set ℝ) (U : Set E)
    (fTau : ℝ → ℝ → E → E → E) (ψ : ℝ → E → W) :
    IsConservativeOneStepMethodOn I U fTau ψ =
      (∀ τ t x₁ x₀, τ ≠ 0 → t ∈ I → t + τ ∈ I → x₀ ∈ U → x₁ ∈ U →
        discreteStateDiff τ x₁ x₀ = fTau τ t x₁ x₀ → ψ (t + τ) x₁ = ψ t x₀) := rfl

@[simp, grind =] lemma isConservativeOneStepMethodOn_iff {I : Set ℝ} {U : Set E}
    {fTau : ℝ → ℝ → E → E → E} {ψ : ℝ → E → W} :
    IsConservativeOneStepMethodOn I U fTau ψ ↔
      ∀ τ t x₁ x₀, τ ≠ 0 → t ∈ I → t + τ ∈ I → x₀ ∈ U → x₁ ∈ U →
        discreteStateDiff τ x₁ x₀ = fTau τ t x₁ x₀ → ψ (t + τ) x₁ = ψ t x₀ := Iff.rfl

/-- Monotonicity of `IsConservativeOneStepMethodOn` under shrinking time and state domains. -/
theorem IsConservativeOneStepMethodOn.mono {I I' : Set ℝ} {U U' : Set E}
    {fTau : ℝ → ℝ → E → E → E} {ψ : ℝ → E → W}
    (h : IsConservativeOneStepMethodOn I U fTau ψ) (hI : I' ⊆ I) (hU : U' ⊆ U) :
    IsConservativeOneStepMethodOn I' U' fTau ψ :=
  fun τ t x₁ x₀ hτ ht htτ hx₀ hx₁ hstep ↦
    h τ t x₁ x₀ hτ (hI ht) (hI htτ) (hU hx₀) (hU hx₁) hstep

/-- Global variant of `IsConservativeOneStepMethodOn` over `ℝ × E`. -/
def IsConservativeOneStepMethod (fTau : ℝ → ℝ → E → E → E) (ψ : ℝ → E → W) : Prop :=
  ∀ τ t x₁ x₀, τ ≠ 0 → discreteStateDiff τ x₁ x₀ = fTau τ t x₁ x₀ → ψ (t + τ) x₁ = ψ t x₀

lemma isConservativeOneStepMethod_def (fTau : ℝ → ℝ → E → E → E) (ψ : ℝ → E → W) :
    IsConservativeOneStepMethod fTau ψ =
      (∀ τ t x₁ x₀, τ ≠ 0 → discreteStateDiff τ x₁ x₀ = fTau τ t x₁ x₀ →
        ψ (t + τ) x₁ = ψ t x₀) := rfl

@[simp, grind =] lemma isConservativeOneStepMethod_iff {fTau : ℝ → ℝ → E → E → E}
    {ψ : ℝ → E → W} : IsConservativeOneStepMethod fTau ψ ↔
      ∀ τ t x₁ x₀, τ ≠ 0 → discreteStateDiff τ x₁ x₀ = fTau τ t x₁ x₀ →
        ψ (t + τ) x₁ = ψ t x₀ := Iff.rfl

theorem isConservativeOneStepMethodOn_univ_iff
    {fTau : ℝ → ℝ → E → E → E} {ψ : ℝ → E → W} :
    IsConservativeOneStepMethodOn univ univ fTau ψ ↔ IsConservativeOneStepMethod fTau ψ := by
  simp

/-- A globally conservative one-step method is conservative on every subdomain `I ×ˢ U`. -/
theorem IsConservativeOneStepMethod.isConservativeOneStepMethodOn {I : Set ℝ} {U : Set E}
    {fTau : ℝ → ℝ → E → E → E} {ψ : ℝ → E → W} (h : IsConservativeOneStepMethod fTau ψ) :
    IsConservativeOneStepMethodOn I U fTau ψ :=
  fun τ t x₁ x₀ hτ _ _ _ _ hstep ↦ h τ t x₁ x₀ hτ hstep

/-- Multi-step inductive conservation along any trajectory of a conservative one-step method on
`I ×ˢ U`. -/
theorem eq_of_isConservativeOneStepMethodOn_iterate {I : Set ℝ} {U : Set E}
    {fTau : ℝ → ℝ → E → E → E} {ψ : ℝ → E → W}
    (hcons : IsConservativeOneStepMethodOn I U fTau ψ) {τ t₀ : ℝ} (hτ : τ ≠ 0) (n : ℕ)
    {x : ℕ → E} (htI : ∀ k ≤ n, t₀ + (k : ℝ) * τ ∈ I) (hxU : ∀ k ≤ n, x k ∈ U)
    (hstep : ∀ k < n, discreteStateDiff τ (x (k + 1)) (x k) =
      fTau τ (t₀ + (k : ℝ) * τ) (x (k + 1)) (x k)) :
    ∀ k ≤ n, ψ (t₀ + (k : ℝ) * τ) (x k) = ψ t₀ (x 0) := by
  intro k hk
  induction k with
  | zero => simp
  | succ m ih =>
    have hm_le : m ≤ n := Nat.le_of_succ_le hk
    have hadd : t₀ + ((m + 1 : ℕ) : ℝ) * τ = (t₀ + (m : ℝ) * τ) + τ := by push_cast; ring
    have hstep_m := hcons τ (t₀ + (m : ℝ) * τ) (x (m + 1)) (x m) hτ
      (htI m hm_le) (hadd ▸ htI (m + 1) hk) (hxU m hm_le) (hxU (m + 1) hk) (hstep m hk)
    rw [hadd, hstep_m, ih hm_le]

/-- Global multi-step inductive conservation along any trajectory of
`IsConservativeOneStepMethod`. -/
theorem eq_of_isConservativeOneStepMethod_iterate {fTau : ℝ → ℝ → E → E → E} {ψ : ℝ → E → W}
    (hcons : IsConservativeOneStepMethod fTau ψ) {τ t₀ : ℝ} (hτ : τ ≠ 0) (n : ℕ)
    {x : ℕ → E} (hstep : ∀ k < n, discreteStateDiff τ (x (k + 1)) (x k) =
      fTau τ (t₀ + (k : ℝ) * τ) (x (k + 1)) (x k)) :
    ∀ k ≤ n, ψ (t₀ + (k : ℝ) * τ) (x k) = ψ t₀ (x 0) :=
  eq_of_isConservativeOneStepMethodOn_iterate hcons.isConservativeOneStepMethodOn hτ n
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hstep
end ConservativeOneStepMethods

section DiscreteMultiplierTheorem
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Discrete multiplier conservation criterion on `I ×ˢ U`: if a discrete multiplier map `ΛTau`
satisfies `ΛTau τ t x₁ x₀ (discreteStateDiff τ x₁ x₀) = D_t^τ ψ - ∂_t^τ ψ` and
`ΛTau τ t x₁ x₀ (fTau τ t x₁ x₀) = -∂_t^τ ψ`, then `D_t^τ x = fTau` is conservative in `ψ`. -/
theorem isConservativeOneStepMethodOn_of_discreteMultiplier {I : Set ℝ} {U : Set E}
    {fTau : ℝ → ℝ → E → E → E} {ψ : ℝ → E → W}
    {ΛTau : ℝ → ℝ → E → E → (E →L[ℝ] W)}
    (h1 : ∀ τ t x₁ x₀, τ ≠ 0 → t ∈ I → t + τ ∈ I → x₀ ∈ U → x₁ ∈ U →
      ΛTau τ t x₁ x₀ (discreteStateDiff τ x₁ x₀) =
        discreteTimeDiff τ ψ t x₁ x₀ - discretePartialTimeDiff τ ψ t x₀)
    (h2 : ∀ τ t x₁ x₀, τ ≠ 0 → t ∈ I → t + τ ∈ I → x₀ ∈ U → x₁ ∈ U →
      ΛTau τ t x₁ x₀ (fTau τ t x₁ x₀) = -discretePartialTimeDiff τ ψ t x₀) :
    IsConservativeOneStepMethodOn I U fTau ψ := by
  intro τ t x₁ x₀ hτ ht htτ hx₀ hx₁ hstep
  have heq : discreteTimeDiff τ ψ t x₁ x₀ - discretePartialTimeDiff τ ψ t x₀ =
      -discretePartialTimeDiff τ ψ t x₀ := by
    rw [← h1 τ t x₁ x₀ hτ ht htτ hx₀ hx₁, hstep, h2 τ t x₁ x₀ hτ ht htτ hx₀ hx₁]
  have hdt0 : discreteTimeDiff τ ψ t x₁ x₀ = 0 := sub_eq_neg_self.mp heq
  rw [discreteTimeDiff_apply, smul_eq_zero, inv_eq_zero] at hdt0
  exact sub_eq_zero.mp (hdt0.resolve_left hτ)

/-- Global discrete multiplier conservation criterion over `ℝ × E`. -/
theorem isConservativeOneStepMethod_of_discreteMultiplier {fTau : ℝ → ℝ → E → E → E}
    {ψ : ℝ → E → W} {ΛTau : ℝ → ℝ → E → E → (E →L[ℝ] W)}
    (h1 : ∀ τ t x₁ x₀, τ ≠ 0 →
      ΛTau τ t x₁ x₀ (discreteStateDiff τ x₁ x₀) =
        discreteTimeDiff τ ψ t x₁ x₀ - discretePartialTimeDiff τ ψ t x₀)
    (h2 : ∀ τ t x₁ x₀, τ ≠ 0 →
      ΛTau τ t x₁ x₀ (fTau τ t x₁ x₀) = -discretePartialTimeDiff τ ψ t x₀) :
    IsConservativeOneStepMethod fTau ψ :=
  isConservativeOneStepMethodOn_univ_iff.mp <|
    isConservativeOneStepMethodOn_of_discreteMultiplier
      (fun τ t x₁ x₀ hτ _ _ _ _ ↦ h1 τ t x₁ x₀ hτ)
      (fun τ t x₁ x₀ hτ _ _ _ _ ↦ h2 τ t x₁ x₀ hτ)
end DiscreteMultiplierTheorem

private lemma norm_le_sSup_Icc {E : Type*} [NormedAddCommGroup E] {y : ℝ → E} {a b t : ℝ}
    (ht : t ∈ Icc a b) (hy : ContinuousOn y (Icc a b)) :
    ‖y t‖ ≤ sSup ((fun s ↦ ‖y s‖) '' Icc a b) :=
  le_csSup (isCompact_Icc.image_of_continuousOn hy.norm).bddAbove ⟨t, ht, rfl⟩

section C2NormAndConsistency
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The `C^2([a, b])` supremum norm
`‖x‖_{C^2([a, b])} = max (sup_{[a,b]} ‖x‖, sup_{[a,b]} ‖x'‖, sup_{[a,b]} ‖x''‖)`
(`0` when `a > b`). -/
noncomputable def c2Norm (x : ℝ → E) (a b : ℝ) : ℝ :=
  max (sSup ((fun t ↦ ‖x t‖) '' Icc a b))
    (max (sSup ((fun t ↦ ‖deriv x t‖) '' Icc a b))
      (sSup ((fun t ↦ ‖iteratedDeriv 2 x t‖) '' Icc a b)))

lemma c2Norm_def (x : ℝ → E) (a b : ℝ) :
    c2Norm x a b = max (sSup ((fun t ↦ ‖x t‖) '' Icc a b))
      (max (sSup ((fun t ↦ ‖deriv x t‖) '' Icc a b))
        (sSup ((fun t ↦ ‖iteratedDeriv 2 x t‖) '' Icc a b))) := rfl

/-- Non-negativity of `c2Norm x a b`. -/
theorem c2Norm_nonneg (x : ℝ → E) (a b : ℝ) : 0 ≤ c2Norm x a b :=
  le_max_of_le_left (Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact norm_nonneg _))

/-- Pointwise bound `‖x t‖ ≤ c2Norm x a b` for continuous `x` on `[a, b]`. -/
theorem norm_le_c2Norm {x : ℝ → E} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hx : ContinuousOn x (Icc a b)) : ‖x t‖ ≤ c2Norm x a b :=
  le_max_of_le_left (norm_le_sSup_Icc ht hx)

/-- Pointwise derivative bound `‖deriv x t‖ ≤ c2Norm x a b` on `[a, b]`. -/
theorem norm_deriv_le_c2Norm {x : ℝ → E} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hx' : ContinuousOn (deriv x) (Icc a b)) : ‖deriv x t‖ ≤ c2Norm x a b :=
  le_max_of_le_right (le_max_of_le_left (norm_le_sSup_Icc ht hx'))

/-- Pointwise second-derivative bound `‖iteratedDeriv 2 x t‖ ≤ c2Norm x a b` on `[a, b]`. -/
theorem norm_iteratedDeriv_two_le_c2Norm {x : ℝ → E} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hx'' : ContinuousOn (iteratedDeriv 2 x) (Icc a b)) :
    ‖iteratedDeriv 2 x t‖ ≤ c2Norm x a b :=
  le_max_of_le_right (le_max_of_le_right (norm_le_sSup_Icc ht hx''))

section ConsistencyMap
variable {W : Type*} [NormedAddCommGroup W]
/-- A one-step map `gTau : ℝ → ℝ → E → E → W` is first-order consistent with `g : ℝ → E → E → W`
on `(I, U, U1)` when for every `C²` curve `x` on `I` taking values in `U` with `deriv x` in `U1`,
there is `C > 0` independent of `(t, τ)` such that
`‖g t (x t) (deriv x t) - gTau τ t (x (t + τ)) (x t)‖ ≤ C * c2Norm x t (t + τ) * τ`
whenever `0 < τ` and `[t, t + τ] ⊆ I`. -/
def IsConsistentOneStepMap (I : Set ℝ) (U U1 : Set E) (g : ℝ → E → E → W)
    (gTau : ℝ → ℝ → E → E → W) : Prop :=
  ∀ x : ℝ → E, ContDiffOn ℝ 2 x I → (∀ t ∈ I, x t ∈ U ∧ deriv x t ∈ U1) →
    ∃ C > 0, ∀ t τ : ℝ, 0 < τ → Icc t (t + τ) ⊆ I →
      ‖g t (x t) (deriv x t) - gTau τ t (x (t + τ)) (x t)‖ ≤ C * c2Norm x t (t + τ) * τ

lemma isConsistentOneStepMap_def (I : Set ℝ) (U U1 : Set E) (g : ℝ → E → E → W)
    (gTau : ℝ → ℝ → E → E → W) : IsConsistentOneStepMap I U U1 g gTau =
      (∀ x : ℝ → E, ContDiffOn ℝ 2 x I → (∀ t ∈ I, x t ∈ U ∧ deriv x t ∈ U1) →
        ∃ C > 0, ∀ t τ : ℝ, 0 < τ → Icc t (t + τ) ⊆ I →
          ‖g t (x t) (deriv x t) - gTau τ t (x (t + τ)) (x t)‖ ≤ C * c2Norm x t (t + τ) * τ) := rfl

@[simp, grind =] lemma isConsistentOneStepMap_iff {I : Set ℝ} {U U1 : Set E}
    {g : ℝ → E → E → W} {gTau : ℝ → ℝ → E → E → W} : IsConsistentOneStepMap I U U1 g gTau ↔
      ∀ x : ℝ → E, ContDiffOn ℝ 2 x I → (∀ t ∈ I, x t ∈ U ∧ deriv x t ∈ U1) →
        ∃ C > 0, ∀ t τ : ℝ, 0 < τ → Icc t (t + τ) ⊆ I →
          ‖g t (x t) (deriv x t) - gTau τ t (x (t + τ)) (x t)‖ ≤ C * c2Norm x t (t + τ) * τ :=
  Iff.rfl
end ConsistencyMap

/-- `discreteStateDiff` is first-order consistent with the velocity projection `(t, x, v) ↦ v`
on any open time set `I`. -/
theorem isConsistentOneStepMap_discreteStateDiff {I : Set ℝ} {U U1 : Set E} (hI : IsOpen I) :
    IsConsistentOneStepMap I U U1 (fun _ _ v ↦ v) (fun τ _ x₁ x₀ ↦ discreteStateDiff τ x₁ x₀) := by
  intro x hx _
  refine ⟨1, zero_lt_one, fun t τ hτ hsub ↦ ?_⟩
  have hx1 : ContDiffOn ℝ 1 x I := hx.of_le (by norm_num)
  have hdx_cd : ContDiffOn ℝ 1 (deriv x) I := hx.deriv_of_isOpen hI (m := 1) (by norm_num)
  have hx_diff : ∀ s ∈ Icc t (t + τ), HasDerivAt x (deriv x s) s := fun s hs ↦
    ((hx1.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds (hsub hs))).hasDerivAt
  have hdx_diff : ∀ s ∈ Icc t (t + τ), HasDerivAt (deriv x) (iteratedDeriv 2 x s) s :=
    fun s hs ↦ by
      have hd := ((hdx_cd.differentiableOn one_ne_zero).differentiableAt
        (hI.mem_nhds (hsub hs))).hasDerivAt
      rwa [iteratedDeriv_succ, iteratedDeriv_one]
  have hdx_cont : ContinuousOn (iteratedDeriv 2 x) (Icc t (t + τ)) := by
    have hcont : ContinuousOn (deriv (deriv x)) I :=
      hdx_cd.continuousOn_deriv_of_isOpen hI (le_refl 1)
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ'] at hcont
    exact hcont.mono hsub
  let M : ℝ := c2Norm x t (t + τ)
  have hdx_bound : ∀ s ∈ Icc t (t + τ), ‖deriv x s - deriv x t‖ ≤ M * τ := fun s hs ↦ by
    have hmv := (convex_Icc t (t + τ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hdx_diff u hu).hasDerivWithinAt)
      (fun u hu ↦ norm_iteratedDeriv_two_le_c2Norm hu hdx_cont) ⟨le_rfl, by linarith⟩ hs
    calc ‖deriv x s - deriv x t‖ ≤ M * ‖s - t‖ := hmv
      _ ≤ M * τ := mul_le_mul_of_nonneg_left (by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
          (c2Norm_nonneg x t (t + τ))
  let φ : ℝ → E := fun s ↦ x s - s • deriv x t
  have hφ_deriv : ∀ s ∈ Icc t (t + τ), HasDerivWithinAt φ (deriv x s - deriv x t)
      (Icc t (t + τ)) s := fun s hs ↦ by
    simpa only [one_smul] using
      ((hx_diff s hs).fun_sub ((hasDerivAt_id' s).smul_const (deriv x t))).hasDerivWithinAt
  have hφ_mv := (convex_Icc t (t + τ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hφ_deriv hdx_bound ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hφ_eq : φ (t + τ) - φ t = x (t + τ) - x t - τ • deriv x t := by
    simp only [φ, add_smul]; abel
  have hnorm_diff : ‖x (t + τ) - x t - τ • deriv x t‖ ≤ M * τ * τ := by
    rw [← hφ_eq]
    exact hφ_mv.trans_eq (by rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hτ])
  have hscale : deriv x t - discreteStateDiff τ (x (t + τ)) (x t) =
      (-τ⁻¹) • (x (t + τ) - x t - τ • deriv x t) := by
    rw [discreteStateDiff_apply, neg_smul, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne',
      one_smul]
    module
  rw [hscale, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hτ)]
  calc τ⁻¹ * ‖x (t + τ) - x t - τ • deriv x t‖
      ≤ τ⁻¹ * (M * τ * τ) := mul_le_mul_of_nonneg_left hnorm_diff (inv_nonneg.mpr hτ.le)
    _ = 1 * M * τ := by have hτne : τ ≠ 0 := hτ.ne'; field_simp
end C2NormAndConsistency

/-! ### 5. Conservative Convergence and Invariant Error Bounds -/

section ConvergenceBounds
variable {E W : Type*}

/-- Invariant error bound for a general (possibly non-conservative) method: if `ψ tN` satisfies
`‖ψ tN xN - ψ tN xExact‖ ≤ L * ‖xN - xExact‖` and the exact trajectory from `(t₀, x₀)`
preserves `ψ tN xExact = ψ t₀ x₀`, then
`‖ψ tN xN - ψExact‖ ≤ ‖ψ t₀ x₀ - ψExact‖ + L * ‖xN - xExact‖`. -/
theorem norm_psi_step_sub_exact_le_of_lipschitz [NormedAddCommGroup E] [NormedAddCommGroup W]
    {ψ : ℝ → E → W} {t₀ tN : ℝ} {x₀ xN xExact : E} {ψExact : W} {L : ℝ}
    (hlip : ‖ψ tN xN - ψ tN xExact‖ ≤ L * ‖xN - xExact‖)
    (hexact : ψ tN xExact = ψ t₀ x₀) :
    ‖ψ tN xN - ψExact‖ ≤ ‖ψ t₀ x₀ - ψExact‖ + L * ‖xN - xExact‖ := by
  have hsplit : ψ tN xN - ψExact = (ψ t₀ x₀ - ψExact) + (ψ tN xN - ψ tN xExact) := by
    rw [hexact]; abel
  calc ‖ψ tN xN - ψExact‖
      ≤ ‖ψ t₀ x₀ - ψExact‖ + ‖ψ tN xN - ψ tN xExact‖ := hsplit ▸ norm_add_le _ _
    _ ≤ ‖ψ t₀ x₀ - ψExact‖ + L * ‖xN - xExact‖ := add_le_add le_rfl hlip

/-- Conservative invariant error collapse: for any conservative one-step method on `I ×ˢ U`,
the invariant error at step `N` collapses identically to `‖ψ t₀ (x 0) - ψExact‖`,
independently of any state error `‖x N - xExact‖`. -/
theorem norm_psi_step_sub_exact_le_of_conservative [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup W] {I : Set ℝ} {U : Set E}
    {fTau : ℝ → ℝ → E → E → E} {ψ : ℝ → E → W}
    (hcons : IsConservativeOneStepMethodOn I U fTau ψ) {τ t₀ : ℝ} (hτ : τ ≠ 0) (N : ℕ)
    {x : ℕ → E} (ψExact : W)
    (htI : ∀ k ≤ N, t₀ + (k : ℝ) * τ ∈ I) (hxU : ∀ k ≤ N, x k ∈ U)
    (hstep : ∀ k < N, discreteStateDiff τ (x (k + 1)) (x k) =
      fTau τ (t₀ + (k : ℝ) * τ) (x (k + 1)) (x k)) :
    ‖ψ (t₀ + (N : ℝ) * τ) (x N) - ψExact‖ = ‖ψ t₀ (x 0) - ψExact‖ := by
  rw [eq_of_isConservativeOneStepMethodOn_iterate hcons hτ N htI hxU hstep N le_rfl]

/-- Combined ODE conservation + Lipschitz convergence bound along a conserved quantity `ψ`. -/
theorem norm_psi_iterate_sub_exact_le_of_isConservedQuantityOn [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → E → E}
    {I : Set ℝ} {U : Set E} {ψ : ℝ → E → W}
    (hψ : IsConservedQuantityOn f I U ψ) {J : Set ℝ} {xExact : ℝ → E}
    (hxExact : IsLocalODESolOn f I U J xExact) (hJ : IsPreconnected J)
    {t₀ tN : ℝ} (ht₀ : t₀ ∈ J) (htN : tN ∈ J) {xN : E} {ψExact : W} {L : ℝ}
    (hlip : ‖ψ tN xN - ψ tN (xExact tN)‖ ≤ L * ‖xN - xExact tN‖) :
    ‖ψ tN xN - ψExact‖ ≤ ‖ψ t₀ (xExact t₀) - ψExact‖ + L * ‖xN - xExact tN‖ :=
  norm_psi_step_sub_exact_le_of_lipschitz hlip (hψ.eq_const hxExact hJ htN ht₀)
end ConvergenceBounds

/-! ### 6. Finite-Dimensional Coordinate and Euclidean Matrix Bridges -/

section CoordinateMatrixBridge

section PiMatrices
variable {m n : Type*} [Fintype n]
/-- Continuous linear map `(n → ℝ) →L[ℝ] (m → ℝ)` induced by a rectangular matrix
`A : Matrix m n ℝ` via `A *ᵥ v`. -/
noncomputable def matrixToCLM (A : Matrix m n ℝ) : (n → ℝ) →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)

lemma matrixToCLM_def (A : Matrix m n ℝ) :
    matrixToCLM A = LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) := rfl

@[simp, grind =] lemma matrixToCLM_apply (A : Matrix m n ℝ) (v : n → ℝ) :
    matrixToCLM A v = A *ᵥ v := rfl

@[simp, grind =] theorem matrixToCLM_add (A B : Matrix m n ℝ) :
    matrixToCLM (A + B) = matrixToCLM A + matrixToCLM B := by ext v i; simp [Matrix.add_mulVec]

@[simp, grind =] theorem matrixToCLM_smul (c : ℝ) (A : Matrix m n ℝ) :
    matrixToCLM (c • A) = c • matrixToCLM A := by ext v i; simp [Matrix.smul_mulVec]

@[simp, grind =] theorem matrixToCLM_one [DecidableEq n] :
    matrixToCLM (1 : Matrix n n ℝ) = ContinuousLinearMap.id ℝ (n → ℝ) := by ext v i; simp

@[simp, grind =] theorem matrixToCLM_mul {l : Type*} [Fintype l]
    (A : Matrix m l ℝ) (B : Matrix l n ℝ) :
    matrixToCLM (A * B) = (matrixToCLM A).comp (matrixToCLM B) := by
  ext v i; simp [Matrix.mulVec_mulVec]

/-- Continuity of `a ↦ matrixToCLM (A a)` on `s` is equivalent to entrywise continuity of `A`. -/
theorem continuousOn_matrixToCLM_iff [Finite m] {α : Type*} [TopologicalSpace α]
    (A : α → Matrix m n ℝ) (s : Set α) :
    ContinuousOn (fun a ↦ matrixToCLM (A a)) s ↔
      ∀ i j, ContinuousOn (fun a ↦ A a i j) s := by
  have := Fintype.ofFinite m
  let L : Matrix m n ℝ →ₗ[ℝ] ((n → ℝ) →L[ℝ] (m → ℝ)) :=
    { toFun := matrixToCLM, map_add' := matrixToCLM_add, map_smul' := matrixToCLM_smul }
  constructor
  · intro h i j; classical
    have heval : ContinuousOn (fun a ↦ matrixToCLM (A a) (Pi.single j 1) i) s :=
      (continuous_apply i).comp_continuousOn
        (((ContinuousLinearMap.apply ℝ (m → ℝ) (Pi.single j 1)).continuous).comp_continuousOn h)
    simpa [matrixToCLM_apply, Matrix.mulVec_single] using heval
  · intro h
    exact L.continuous_of_finiteDimensional.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr (h i))

variable [DecidableEq n]
/-- Rectangular coordinate Jacobian matrix `Matrix m n ℝ` representing `fderiv ℝ φ x` for
`φ : (n → ℝ) → (m → ℝ)`. -/
noncomputable def rectJacobianMatrix (φ : (n → ℝ) → (m → ℝ)) (x : n → ℝ) : Matrix m n ℝ :=
  LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap

lemma rectJacobianMatrix_def (φ : (n → ℝ) → (m → ℝ)) (x : n → ℝ) :
    rectJacobianMatrix φ x = LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap := rfl

@[simp, grind =] lemma rectJacobianMatrix_apply (φ : (n → ℝ) → (m → ℝ)) (x : n → ℝ)
    (i : m) (j : n) : rectJacobianMatrix φ x i j = fderiv ℝ φ x (Pi.single j 1) i := rfl

@[simp, grind =] theorem matrixToCLM_rectJacobianMatrix (φ : (n → ℝ) → (m → ℝ)) (x : n → ℝ) :
    matrixToCLM (rectJacobianMatrix φ x) = fderiv ℝ φ x := by
  ext v i; rw [matrixToCLM_apply, rectJacobianMatrix_def, LinearMap.toMatrix'_mulVec]; rfl

@[simp, grind =] theorem rectJacobianMatrix_mulVec (φ : (n → ℝ) → (m → ℝ)) (x v : n → ℝ) :
    rectJacobianMatrix φ x *ᵥ v = fderiv ℝ φ x v := by
  rw [← matrixToCLM_apply, matrixToCLM_rectJacobianMatrix]

/-- Identification of `rectJacobianMatrix φ x` from an explicit `HasFDerivAt φ (matrixToCLM A) x`.
-/
theorem rectJacobianMatrix_eq_of_hasFDerivAt {φ : (n → ℝ) → (m → ℝ)} {A : Matrix m n ℝ}
    {x : n → ℝ} (hφ : HasFDerivAt φ (matrixToCLM A) x) : rectJacobianMatrix φ x = A := by
  rw [rectJacobianMatrix_def, hφ.fderiv]; exact LinearMap.toMatrix'_toLin' A

/-- Matrix-coordinate characterization of state-dependent conservation law multipliers on
`ℝ × (n → ℝ) → (m → ℝ)`. -/
theorem isConservationLawMultiplier_matrixToCLM_iff [Fintype m]
    {f : ℝ → (n → ℝ) → (n → ℝ)} {I : Set ℝ} {U : Set (n → ℝ)}
    {ψ : ℝ → (n → ℝ) → (m → ℝ)} {A : ℝ → (n → ℝ) → Matrix m n ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U)) :
    IsConservationLawMultiplier f I U ψ (fun t x ↦ matrixToCLM (A t x)) ↔
      (∀ t ∈ I, ∀ x ∈ U, A t x = rectJacobianMatrix (ψ t) x) ∧
        (∀ t ∈ I, ∀ x ∈ U, A t x *ᵥ f t x = -deriv (fun s ↦ ψ s x) t) := by
  constructor
  · intro hΛ
    obtain ⟨h_eq, h_f, _⟩ :=
      eq_fderiv_and_apply_eq_neg_deriv_of_isConservationLawMultiplier hI hU hψ hΛ
    refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
    · ext i j
      simpa [matrixToCLM_apply, Matrix.mulVec_single] using
        congrFun (DFunLike.congr_fun (h_eq t ht x hx) (Pi.single j 1)) i
    · simpa [matrixToCLM_apply] using h_f t ht x hx
  · rintro ⟨hA_eq, hA_f⟩
    refine (isConservationLawMultiplier_of_fderiv hI hU hψ
      (fun t ht x hx ↦ ?_) (fun t ht x hx ↦ ?_)).1
    · rw [hA_eq t ht x hx, matrixToCLM_rectJacobianMatrix]
    · simpa [matrixToCLM_apply] using hA_f t ht x hx
end PiMatrices

section EuclideanMatrices
/-- Euclidean Jacobian matrix `Matrix m n ℝ` representing `fderiv ℝ φ x` for
`φ : EuclideanSpace ℝ n → EuclideanSpace ℝ m`. -/
noncomputable def euclideanJacobianMatrix {m n : Type*} [DecidableEq n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ φ x (WithLp.toLp 2 (Pi.single j 1))).ofLp i

lemma euclideanJacobianMatrix_def {m n : Type*} [DecidableEq n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    euclideanJacobianMatrix φ x =
      Matrix.of fun i j ↦ (fderiv ℝ φ x (WithLp.toLp 2 (Pi.single j 1))).ofLp i := rfl

@[simp, grind =] lemma euclideanJacobianMatrix_apply {m n : Type*} [DecidableEq n]
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (i : m) (j : n) :
    euclideanJacobianMatrix φ x i j =
      (fderiv ℝ φ x (WithLp.toLp 2 (Pi.single j 1))).ofLp i := rfl

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
/-- Continuous linear map `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m` induced by a matrix
`A : Matrix m n ℝ` via `Matrix.toEuclideanLin`. -/
noncomputable def euclideanMatrixToCLM (A : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

lemma euclideanMatrixToCLM_def (A : Matrix m n ℝ) :
    euclideanMatrixToCLM A = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) := rfl

@[simp, grind =] lemma ofLp_euclideanMatrixToCLM (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (euclideanMatrixToCLM A v).ofLp = A *ᵥ v.ofLp := rfl

@[simp, grind =] theorem euclideanMatrixToCLM_add (A B : Matrix m n ℝ) :
    euclideanMatrixToCLM (A + B) = euclideanMatrixToCLM A + euclideanMatrixToCLM B := by
  ext v i; simp [Matrix.add_mulVec]

@[simp, grind =] theorem euclideanMatrixToCLM_smul (c : ℝ) (A : Matrix m n ℝ) :
    euclideanMatrixToCLM (c • A) = c • euclideanMatrixToCLM A := by
  ext v i; simp [Matrix.smul_mulVec]

@[simp, grind =] theorem euclideanMatrixToCLM_euclideanJacobianMatrix
    (φ : EuclideanSpace ℝ n → EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    euclideanMatrixToCLM (euclideanJacobianMatrix φ x) = fderiv ℝ φ x := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = ∑ j : n, v.ofLp j • WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
    apply WithLp.ofLp_injective 2
    ext i; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  nth_rw 2 [hv]; rw [map_sum]
  apply WithLp.ofLp_injective 2
  ext i
  simp only [ofLp_euclideanMatrixToCLM, Matrix.mulVec, dotProduct, euclideanJacobianMatrix_apply,
    map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Matrix-coordinate characterization of state-dependent conservation law multipliers on
`EuclideanSpace`. -/
theorem isConservationLawMultiplier_euclideanMatrixToCLM_iff
    {f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ n)}
    {ψ : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    {A : ℝ → EuclideanSpace ℝ n → Matrix m n ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (I ×ˢ U)) :
    IsConservationLawMultiplier f I U ψ (fun t x ↦ euclideanMatrixToCLM (A t x)) ↔
      (∀ t ∈ I, ∀ x ∈ U, A t x = euclideanJacobianMatrix (ψ t) x) ∧
        (∀ t ∈ I, ∀ x ∈ U, A t x *ᵥ (f t x).ofLp = -(deriv (fun s ↦ ψ s x) t).ofLp) := by
  constructor
  · intro hΛ
    obtain ⟨h_eq, h_f, _⟩ :=
      eq_fderiv_and_apply_eq_neg_deriv_of_isConservationLawMultiplier hI hU hψ hΛ
    refine ⟨fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
    · ext i j
      simpa [Matrix.mulVec_single] using congrArg (fun w : EuclideanSpace ℝ m ↦ w.ofLp i)
        (DFunLike.congr_fun (h_eq t ht x hx) (WithLp.toLp 2 (Pi.single j 1)))
    · simpa using congrArg WithLp.ofLp (h_f t ht x hx)
  · rintro ⟨hA_eq, hA_f⟩
    refine (isConservationLawMultiplier_of_fderiv hI hU hψ
      (fun t ht x hx ↦ ?_) (fun t ht x hx ↦ ?_)).1
    · rw [hA_eq t ht x hx, euclideanMatrixToCLM_euclideanJacobianMatrix]
    · ext i; simpa using congrFun (hA_f t ht x hx) i
end EuclideanMatrices

end CoordinateMatrixBridge

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive continuous and discrete DMM witness vs. Forward Euler counterexample on the planar
harmonic oscillator `z' = (-y, x)` with invariant `ψ(x, y) = x^2 + y^2`. -/
theorem exists_harmonicOscillator_dmm_vs_euler_witness :
    let vf : ℝ × ℝ → ℝ × ℝ := fun z ↦ (-z.2, z.1)
    let energy : ℝ × ℝ → ℝ := fun z ↦ z.1 ^ 2 + z.2 ^ 2
    let mult : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun z ↦
      (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    let fMid : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ := fun _ _ z₁ z₀ ↦
      (-((z₁.2 + z₀.2) / 2), (z₁.1 + z₀.1) / 2)
    let fFE : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ := fun _ _ _ z₀ ↦ vf z₀
    IsConservedQuantityOn (fun _ ↦ vf) univ univ (fun _ ↦ energy) ∧
      IsConservationLawMultiplier (fun _ ↦ vf) univ univ (fun _ ↦ energy) (fun _ ↦ mult) ∧
      IsConservativeOneStepMethod fMid (fun _ ↦ energy) ∧
      ¬ IsConservativeOneStepMethod fFE (fun _ ↦ energy) := by
  intro vf energy mult fMid fFE
  let multTau : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun _ _ z₁ z₀ ↦
    (z₁.1 + z₀.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (z₁.2 + z₀.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hψ : ContDiffOn ℝ 1 (Function.uncurry fun _ : ℝ ↦ energy) (univ ×ˢ univ) :=
    (((contDiff_snd.fst).pow 2).add ((contDiff_snd.snd).pow 2)).contDiffOn
  have hth4 := isConservationLawMultiplier_of_fderiv isOpen_univ isOpen_univ hψ
    (f := fun _ ↦ vf) (Λ := fun _ ↦ mult)
    (fun _ _ z _ ↦ by
      have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 ^ 2)
          ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
        simpa [pow_two, smul_eq_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2
      have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 ^ 2)
          ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
        simpa [pow_two, smul_eq_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2
      exact (h1.add h2).fderiv.symm)
    (fun _ _ z _ ↦ by simp [mult, vf]; ring)
  have hmid : IsConservativeOneStepMethod fMid (fun _ ↦ energy) :=
    isConservativeOneStepMethod_of_discreteMultiplier (ΛTau := multTau)
      (fun τ t z₁ z₀ _ ↦ by
        simp only [multTau, discreteStateDiff_apply, discreteTimeDiff_apply,
          discretePartialTimeDiff_autonomous, sub_zero, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst,
          Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, energy]
        ring)
      (fun τ t z₁ z₀ _ ↦ by
        simp only [multTau, fMid, discretePartialTimeDiff_autonomous, neg_zero, add_apply,
          smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        ring)
  have hfe : ¬ IsConservativeOneStepMethod fFE (fun _ ↦ energy) := fun h ↦ by
    have hbad := h 1 0 (1, 1) (1, 0) one_ne_zero (by simp [discreteStateDiff_apply, fFE, vf])
    norm_num [energy] at hbad
  exact ⟨hth4.2.2, hth4.1, hmid, hfe⟩

/-- Sharpness witness for non-autonomous time-dependent conservation (`∂_t ψ ≠ 0`, `∂_t^τ ψ ≠ 0`)
on `f(t, x) = 2 * t` and `ψ(t, x) = x - t^2`, together with a non-conserved coordinate witness
for the planar harmonic oscillator. -/
theorem exists_nonauto_and_nonconserved_witness :
    IsConservedQuantityOn (fun t (_ : ℝ) ↦ 2 * t) univ univ (fun t x ↦ x - t ^ 2) ∧
      IsConservativeOneStepMethod (fun τ t (_ _ : ℝ) ↦ 2 * t + τ) (fun t x ↦ x - t ^ 2) ∧
      ¬ IsConservativeOneStepMethod (fun _ t (_ _ : ℝ) ↦ 2 * t) (fun t x ↦ x - t ^ 2) ∧
      ¬ IsConservedQuantityOn (fun _ (z : ℝ × ℝ) ↦ (-z.2, z.1)) univ univ
        (fun _ (z : ℝ × ℝ) ↦ z.1) := by
  have hψ : ContDiffOn ℝ 1 (Function.uncurry fun t (x : ℝ) ↦ x - t ^ 2) (univ ×ˢ univ) :=
    (contDiff_snd.sub (contDiff_fst.pow 2)).contDiffOn
  have hcons := (isConservationLawMultiplier_of_fderiv isOpen_univ isOpen_univ hψ
    (f := fun t _ ↦ 2 * t) (Λ := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (fun t _ x _ ↦ by
      simpa using ((hasFDerivAt_id x).sub_const (t ^ 2)).fderiv.symm)
    (fun t _ x _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ x - s ^ 2) (-(2 * t)) t := by
        simpa using ((hasDerivAt_id t).pow 2).const_sub x
      simp [hd.deriv])).2.2
  have hdmm : IsConservativeOneStepMethod (fun τ t (_ _ : ℝ) ↦ 2 * t + τ)
      (fun t x ↦ x - t ^ 2) :=
    isConservativeOneStepMethod_of_discreteMultiplier
      (ΛTau := fun _ _ _ _ ↦ ContinuousLinearMap.id ℝ ℝ)
      (fun τ t x₁ x₀ _ ↦ by
        simp only [ContinuousLinearMap.id_apply, discreteStateDiff_apply, discreteTimeDiff_apply,
          discretePartialTimeDiff_apply, smul_eq_mul]
        ring)
      (fun τ t x₁ x₀ hτ ↦ by
        simp only [ContinuousLinearMap.id_apply, discretePartialTimeDiff_apply, smul_eq_mul]
        have h1 : (t + τ) ^ 2 - t ^ 2 = τ * (2 * t + τ) := by ring
        rw [show -(τ⁻¹ * (x₀ - (t + τ) ^ 2 - (x₀ - t ^ 2))) = τ⁻¹ * ((t + τ) ^ 2 - t ^ 2) by ring,
          h1, ← mul_assoc, inv_mul_cancel₀ hτ, one_mul])
  have hfe : ¬ IsConservativeOneStepMethod (fun _ t (_ _ : ℝ) ↦ 2 * t)
      (fun t x ↦ x - t ^ 2) := fun h ↦ by
    have hbad := h 1 0 0 0 one_ne_zero (by simp [discreteStateDiff_apply])
    norm_num at hbad
  have hnot_fst : ¬ IsConservedQuantityOn (fun _ (z : ℝ × ℝ) ↦ (-z.2, z.1)) univ univ
      (fun _ (z : ℝ × ℝ) ↦ z.1) := fun h ↦ by
    let γ : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t)
    have hγ : IsLocalODESolOn (fun _ (z : ℝ × ℝ) ↦ (-z.2, z.1)) univ univ univ γ :=
      ⟨isOpen_univ, Subset.rfl, fun t _ ↦ ⟨trivial,
        (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)⟩⟩
    have heq := h.eq_const hγ isPreconnected_univ (t₁ := 0) (t₂ := Real.pi) trivial trivial
    norm_num [γ] at heq
  exact ⟨hcons, hdmm, hfe, hnot_fst⟩

/-- Coordinate/matrix witness on `Fin 2 → ℝ`: the planar harmonic oscillator vector field
`z ↦ J *ᵥ z` (`J = [[0, -1], [1, 0]]`) satisfies the matrix-multiplier condition for
`ψ(z) = z 0 ^ 2 + z 1 ^ 2` via `matrixToCLM` and `rectJacobianMatrix`. -/
theorem exists_finTwo_matrix_multiplier_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
    let ψ : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ z 0 ^ 2 + z 1 ^ 2
    let A : (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ := fun z ↦
      Matrix.of fun _ j ↦ 2 * z j
    IsConservationLawMultiplier (fun _ z ↦ J *ᵥ z) univ univ (fun _ ↦ ψ)
      (fun _ z ↦ matrixToCLM (A z)) ∧
      (∀ z : Fin 2 → ℝ, A z = rectJacobianMatrix ψ z) := by
  intro J ψ A
  have hψ : ContDiffOn ℝ 1 (Function.uncurry fun _ : ℝ ↦ ψ) (univ ×ˢ univ) := by
    have hproj : ∀ j : Fin 2, ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 j) := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).contDiff.comp contDiff_snd
    exact (contDiff_pi.mpr fun _ ↦ ((hproj 0).pow 2).add ((hproj 1).pow 2)).contDiffOn
  have hA : ∀ z : Fin 2 → ℝ, A z = rectJacobianMatrix ψ z := fun z ↦ by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 2) ((2 * z 0) • p0) z := by
      simpa [p0, pow_two, smul_eq_mul] using p0.hasFDerivAt.pow 2
    have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1 ^ 2) ((2 * z 1) • p1) z := by
      simpa [p1, pow_two, smul_eq_mul] using p1.hasFDerivAt.pow 2
    have hfd_pi : HasFDerivAt ψ
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (2 * z 0) • p0 + (2 * z 1) • p1) z :=
      hasFDerivAt_pi.mpr fun _ ↦ h0.add h1
    have hfd : HasFDerivAt ψ (matrixToCLM (A z)) z := hfd_pi.congr_fderiv (by
      ext v i; simp [A, p0, p1, matrixToCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    exact (rectJacobianMatrix_eq_of_hasFDerivAt hfd).symm
  have hmult := (isConservationLawMultiplier_matrixToCLM_iff
    (f := fun _ z ↦ J *ᵥ z) isOpen_univ isOpen_univ hψ).mpr
    ⟨fun _ _ z _ ↦ hA z, fun _ _ z _ ↦ by
      ext i
      simp [A, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring⟩
  exact ⟨hmult, hA⟩

end Witnesses

end NumericalAnalysis
