module

public import PaperLib.Dynamics.PeriodicPts.CircleOrbit
public import PaperLib.Meta.Megatheorem
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Epstein's Periodic Flow Theorem on Compact Three-Manifolds

This module formalizes D. B. A. Epstein's theorem (*Periodic flows on three-manifolds*, Ann. of
Math. (2) **95** (1972), 68–82) asserting that every smooth $\mathbb{R}$-flow on a compact
Hausdorff boundaryless $C^\infty$ $3$-manifold whose orbits are all periodic circles arises, up to
a strictly positive orbit-preserving smooth time reparametrization, from a smooth circle action
$\mathbb{R} / T_0 \mathbb{Z} \times M \to M$. Alongside the canonical missing-pillar
`megatheorem` declaration, this module develops:

1. **Smooth flow & circle-action interfaces and Epstein reparametrization (under standard Lean
   axioms)**:
   - `PaperLib.Dynamics.flowGenerator`: infinitesimal generator of a map
     $\psi : \mathbb{R} \to M \to M$ on a manifold modeled on $(E, H, I)$, with explicit `mfderiv`
     evaluation on `𝓘(ℝ, E)` and vanishing on stationary flows;
   - `PaperLib.Dynamics.circleActionFlow`: the $\mathbb{R}$-flow
     $(t, x) \mapsto [t] +_{\mathrm{v}} x$ induced by an `AddCircle T₀`-action, its group-action
     and periodicity laws, quotient-map descent to `ContinuousVAdd (AddCircle T₀) M`, and
     compactness of circle-action orbits;
   - `PaperLib.Dynamics.reparamAddAction` and `PaperLib.Dynamics.smooth_epstein_reparametrization`:
     standard Lean axioms smooth
     Epstein reparametrization packaging a smooth positive $\psi$-invariant period function
     $\tau : M \to (0, \infty)$ into a smooth `AddCircle T₀`-action with generator scaling
     $(\tau(x) / T_0) \cdot X_\psi(x)$, identical orbits, and proper stabilizers.
2. **Base-case (under standard Lean axioms) witness and hypothesis-sharpness counterexamples**:
   - private base-case witness on the $3$-dimensional compact connected
     Hausdorff boundaryless smooth manifold $S^2 \times (\mathbb{R} / T_0 \mathbb{Z})$ satisfying
     all hypotheses and the full conclusion of `PaperLib.Dynamics.epstein_periodic_flow_three`
     under standard Lean axioms;
   - `PaperLib.Dynamics.stationary_sphere_prod_addCircle_sharpness`: sharpness of
     `Dynamics.HasPeriodicOrbits` versus mere existence of positive periods
     ($\forall x, \exists T > 0, \psi_T(x) = x$) via the stationary flow on
     $S^2 \times (\mathbb{R} / \mathbb{Z})$;
   - `PaperLib.Dynamics.real_prod_sphere_translation_sharpness`: sharpness of periodicity / compact
     orbits via the fixed-point-free smooth translation flow on the boundaryless $3$-manifold
     $\mathbb{R} \times S^2$.
3. **Canonical `megatheorem` pillar and `@[megatheorem_corollary]` consequences**:
   - `PaperLib.Dynamics.epstein_periodic_flow_three`;
   - `PaperLib.Dynamics.epstein_periodic_flow_three_modelWithCornersSelf` and
     `PaperLib.Dynamics.epstein_periodic_flow_three_continuousVAdd`.

## Main declarations

- **Interfaces and smooth Epstein reparametrization (under standard Lean axioms)**:
  `PaperLib.Dynamics.flowGenerator`, `PaperLib.Dynamics.flowGenerator_def`,
  `PaperLib.Dynamics.flowGenerator_modelWithCornersSelf`, `PaperLib.Dynamics.flowGenerator_const`,
  `PaperLib.Dynamics.circleActionFlow`, `PaperLib.Dynamics.circleActionFlow_def`,
  `PaperLib.Dynamics.circleActionFlow_zero`,
  `PaperLib.Dynamics.circleActionFlow_add`, `PaperLib.Dynamics.circleActionFlow_add_period`,
  `PaperLib.Dynamics.circleActionFlow_period`,
  `PaperLib.Dynamics.setOf_exists_vadd_eq_flowOrbit_circleActionFlow`,
  `PaperLib.Dynamics.continuousVAdd_of_continuous_circleActionFlow`,
  `PaperLib.Dynamics.isCompact_orbit_of_continuous_circleActionFlow`,
  `PaperLib.Dynamics.stabilizer_ne_top_of_orbit_eq_of_hasMinimalPeriod`,
  `PaperLib.Dynamics.reparamAddAction`, `PaperLib.Dynamics.reparamAddAction_vadd_coe`,
  `PaperLib.Dynamics.circleActionFlow_reparamAddAction`,
  `PaperLib.Dynamics.contMDiff_circleActionFlow_reparamAddAction`,
  `PaperLib.Dynamics.flowGenerator_circleActionFlow_reparamAddAction`,
  `PaperLib.Dynamics.orbit_reparamAddAction_eq_flowOrbit`,
  `PaperLib.Dynamics.smooth_epstein_reparametrization`.
- **Base-case (under standard Lean axioms) witness and sharpness counterexamples**:
  `PaperLib.Dynamics.sphereCircleAddAction`, `PaperLib.Dynamics.sphereCircleFlow`,
  `PaperLib.Dynamics.stationary_sphere_prod_addCircle_sharpness`,
  `PaperLib.Dynamics.realSphereTranslationFlow`,
  `PaperLib.Dynamics.not_isCompact_flowOrbit_realSphereTranslationFlow`,
  `PaperLib.Dynamics.real_prod_sphere_translation_sharpness`.
- **Canonical `megatheorem` pillar**:
  `PaperLib.Dynamics.epstein_periodic_flow_three`.
- **Tagged `@[megatheorem_corollary]` consequences**:
  `PaperLib.Dynamics.epstein_periodic_flow_three_modelWithCornersSelf`,
  `PaperLib.Dynamics.epstein_periodic_flow_three_continuousVAdd`.
-/

public section

open Dynamics Metric Set Topology
open scoped ContDiff Manifold

namespace PaperLib.Dynamics

/-! ### 1. Infinitesimal Flow Generator, Circle-Action Flows, and Smooth Reparametrization -/

section FlowGenerator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- The infinitesimal generator $\left.\frac{d}{dt}\right|_{t=0} \psi_t(x) \in T_x M$ of a map
$\psi : \mathbb{R} \to M \to M$ at $x \in M$, defined as the curve velocity of $t \mapsto \psi_t(x)$
at $t = 0$ transported from $T_{\psi_0(x)} M$ to $T_x M$ via `tangentSpaceCast`. -/
noncomputable def flowGenerator (ψ : ℝ → M → M) (x : M) : TangentSpace I x :=
  tangentSpaceCast I (ψ 0 x) x (TauCeti.Manifold.curveVelocity I (fun t ↦ ψ t x) 0)

/-- Definitional formula for `PaperLib.Dynamics.flowGenerator`. -/
theorem flowGenerator_def (ψ : ℝ → M → M) (x : M) :
    flowGenerator I ψ x =
      tangentSpaceCast I (ψ 0 x) x (TauCeti.Manifold.curveVelocity I (fun t ↦ ψ t x) 0) :=
  (rfl)

/-- The infinitesimal generator of the stationary map $(t, y) \mapsto y$ vanishes identically. -/
@[simp]
theorem flowGenerator_const (x : M) :
    flowGenerator I (fun _ (y : M) ↦ y) x = 0 := by
  rw [flowGenerator_def, TauCeti.Manifold.curveVelocity_const, map_zero]

end FlowGenerator

section FlowGeneratorSelf

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- On a manifold modeled directly on a normed space $E$ (`I = 𝓘(ℝ, E)`),
`PaperLib.Dynamics.flowGenerator` agrees with the manifold differential `mfderiv` of
$t \mapsto \psi_t(x)$ at $0$ evaluated on the canonical unit tangent vector of $\mathbb{R}$. -/
theorem flowGenerator_modelWithCornersSelf (ψ : ℝ → M → M) (x : M) :
    flowGenerator 𝓘(ℝ, E) ψ x =
      tangentSpaceCast 𝓘(ℝ, E) (ψ 0 x) x
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ ψ t x) 0
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) := by
  rw [flowGenerator_def, TauCeti.Manifold.curveVelocity_apply]
  rfl

end FlowGeneratorSelf

section CircleActionFlow

/-- The $\mathbb{R}$-flow $(t, x) \mapsto [t] +_{\mathrm{v}} x$ associated to an additive action of
`AddCircle T₀` on $M$. -/
def circleActionFlow (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M] (t : ℝ) (x : M) : M :=
  (t : AddCircle T₀) +ᵥ x

/-- Definitional formula for `PaperLib.Dynamics.circleActionFlow`. -/
theorem circleActionFlow_def (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M]
    (t : ℝ) (x : M) :
    circleActionFlow T₀ t x = (t : AddCircle T₀) +ᵥ x :=
  (rfl)

/-- Zero-time identity for `PaperLib.Dynamics.circleActionFlow`. -/
@[simp, grind =]
theorem circleActionFlow_zero (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M] (x : M) :
    circleActionFlow T₀ 0 x = x := by
  rw [circleActionFlow_def, AddCircle.coe_zero, zero_vadd]

/-- Additive group-flow law for `PaperLib.Dynamics.circleActionFlow`. -/
@[grind =]
theorem circleActionFlow_add (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M]
    (s t : ℝ) (x : M) :
    circleActionFlow T₀ (s + t) x = circleActionFlow T₀ s (circleActionFlow T₀ t x) := by
  rw [circleActionFlow_def, circleActionFlow_def, circleActionFlow_def, AddCircle.coe_add, add_vadd]

/-- Period-shift invariance of `PaperLib.Dynamics.circleActionFlow` by $T_0$. -/
@[simp, grind =]
theorem circleActionFlow_add_period (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M]
    (t : ℝ) (x : M) :
    circleActionFlow T₀ (t + T₀) x = circleActionFlow T₀ t x := by
  rw [circleActionFlow_def, circleActionFlow_def, AddCircle.coe_add_period]

/-- Periodicity of `PaperLib.Dynamics.circleActionFlow` at time $T_0$. -/
theorem circleActionFlow_period (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M] (x : M) :
    circleActionFlow T₀ T₀ x = x := by
  rw [circleActionFlow_def, AddCircle.coe_period, zero_vadd]

/-- The `AddCircle T₀`-orbit of $x \in M$ coincides with `Dynamics.flowOrbit` of
`PaperLib.Dynamics.circleActionFlow T₀` at $x$. -/
theorem setOf_exists_vadd_eq_flowOrbit_circleActionFlow (T₀ : ℝ) {M : Type*}
    [AddAction (AddCircle T₀) M] (x : M) :
    {y : M | ∃ θ : AddCircle T₀, θ +ᵥ x = y} = flowOrbit (circleActionFlow T₀) x := by
  ext y
  simp only [Set.mem_ofPred_eq, mem_flowOrbit_iff, circleActionFlow_def]
  refine ⟨fun ⟨θ, hθ⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨(t : AddCircle T₀), ht⟩⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨t, hθ⟩

/-- Joint continuity of `Function.uncurry (circleActionFlow T₀)` descends along the open quotient
map $\mathbb{R} \times M \to (\mathbb{R} / T_0 \mathbb{Z}) \times M$ to `ContinuousVAdd`. -/
theorem continuousVAdd_of_continuous_circleActionFlow {T₀ : ℝ} {M : Type*} [TopologicalSpace M]
    [AddAction (AddCircle T₀) M]
    (hcont : Continuous (Function.uncurry (circleActionFlow T₀ (M := M)))) :
    ContinuousVAdd (AddCircle T₀) M := by
  have hq : IsOpenQuotientMap (Prod.map ((↑) : ℝ → AddCircle T₀) (id : M → M)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
  exact ⟨hq.isQuotientMap.continuous_iff.mpr hcont⟩

/-- When $0 < T_0$ and the trajectory $t \mapsto [t] +_{\mathrm{v}} x$ is continuous, the
`AddCircle T₀`-orbit of $x$ is compact. -/
theorem isCompact_orbit_of_continuous_circleActionFlow {T₀ : ℝ} {M : Type*} [TopologicalSpace M]
    [AddAction (AddCircle T₀) M] (hT₀ : 0 < T₀) {x : M}
    (hcont : Continuous (fun t : ℝ ↦ circleActionFlow T₀ t x)) :
    IsCompact {y : M | ∃ θ : AddCircle T₀, θ +ᵥ x = y} := by
  have _ : CompactSpace (AddCircle T₀) := compactSpace_addCircle_of_pos hT₀
  have hf : Continuous (fun θ : AddCircle T₀ ↦ θ +ᵥ x) :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hcont
  exact isCompact_range hf

/-- If the `AddCircle T₀`-orbit of $x$ coincides with `Dynamics.flowOrbit ψ x` and $x$ admits a
minimal positive period under $\psi$, then the stabilizer of $x$ in `AddCircle T₀` is a proper
subgroup ($\neq \top$). -/
theorem stabilizer_ne_top_of_orbit_eq_of_hasMinimalPeriod {T₀ : ℝ} {M : Type*}
    [AddAction (AddCircle T₀) M] {ψ : ℝ → M → M} {x : M}
    (horb : {y : M | ∃ θ : AddCircle T₀, θ +ᵥ x = y} = flowOrbit ψ x)
    (hmin : HasMinimalPeriod ψ x) :
    AddAction.stabilizer (AddCircle T₀) x ≠ ⊤ := by
  intro htop
  obtain ⟨T, hT⟩ := hasMinimalPeriod_iff.mp hmin
  rw [isMinimalPeriod_iff] at hT
  have hmem : ψ (T / 2) x ∈ {y : M | ∃ θ : AddCircle T₀, θ +ᵥ x = y} := by
    rw [horb, mem_flowOrbit_iff]
    exact ⟨T / 2, rfl⟩
  obtain ⟨θ, hθ⟩ := hmem
  have hfix : θ +ᵥ x = x :=
    AddAction.mem_stabilizer_iff.mp (htop.symm ▸ AddSubgroup.mem_top θ)
  exact hT.2.2 (T / 2) (half_pos hT.1) (half_lt_self hT.1) (hθ.symm.trans hfix)

end CircleActionFlow

section SmoothReparametrization

/-- The additive circle action `AddAction (AddCircle T₀) α` packaged from the Epstein
reparametrization `Dynamics.reparamCircleAct` for a flow $\psi$ and a $\psi$-invariant period
function $\tau : \alpha \to \mathbb{R}$ when $T_0 \neq 0$. -/
@[instance_reducible]
noncomputable def reparamAddAction {α : Type*} {ψ : ℝ → α → α}
    (hzero : ∀ x : α, ψ 0 x = x)
    (hadd : ∀ (s t : ℝ) (x : α), ψ (s + t) x = ψ s (ψ t x))
    {τ : α → ℝ} (hper : ∀ x : α, ψ (τ x) x = x)
    (hinv : ∀ (s : ℝ) (x : α), τ (ψ s x) = τ x)
    {T₀ : ℝ} (hT₀ : T₀ ≠ 0) : AddAction (AddCircle T₀) α where
  vadd := reparamCircleAct hadd hper hT₀
  zero_vadd x := reparamCircleAct_zero hadd hper hT₀ (hzero x)
  add_vadd θ₁ θ₂ x := reparamCircleAct_add hadd hper hT₀ (fun s ↦ hinv s x) θ₁ θ₂

/-- Evaluating `PaperLib.Dynamics.reparamAddAction` on a real coset
$[t] \in \mathbb{R} / T_0 \mathbb{Z}$ computes $\psi_{(t / T_0) \tau(x)}(x)$. -/
theorem reparamAddAction_vadd_coe {α : Type*} {ψ : ℝ → α → α}
    (hzero : ∀ x : α, ψ 0 x = x)
    (hadd : ∀ (s t : ℝ) (x : α), ψ (s + t) x = ψ s (ψ t x))
    {τ : α → ℝ} (hper : ∀ x : α, ψ (τ x) x = x)
    (hinv : ∀ (s : ℝ) (x : α), τ (ψ s x) = τ x)
    {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (t : ℝ) (x : α) :
    @VAdd.vadd (AddCircle T₀) α (reparamAddAction hzero hadd hper hinv hT₀).toVAdd
        (t : AddCircle T₀) x =
      ψ ((t / T₀) * τ x) x := by
  change reparamCircleAct hadd hper hT₀ (t : AddCircle T₀) x = ψ ((t / T₀) * τ x) x
  rw [reparamCircleAct_coe, reparamFlow_apply]

/-- The `PaperLib.Dynamics.circleActionFlow` of `PaperLib.Dynamics.reparamAddAction` is
$(t, x) \mapsto \psi_{(t / T_0) \tau(x)}(x)$. -/
theorem circleActionFlow_reparamAddAction {α : Type*} {ψ : ℝ → α → α}
    (hzero : ∀ x : α, ψ 0 x = x)
    (hadd : ∀ (s t : ℝ) (x : α), ψ (s + t) x = ψ s (ψ t x))
    {τ : α → ℝ} (hper : ∀ x : α, ψ (τ x) x = x)
    (hinv : ∀ (s : ℝ) (x : α), τ (ψ s x) = τ x)
    {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (t : ℝ) (x : α) :
    @circleActionFlow T₀ α (reparamAddAction hzero hadd hper hinv hT₀) t x =
      ψ ((t / T₀) * τ x) x :=
  reparamAddAction_vadd_coe hzero hadd hper hinv hT₀ t x

/-- When $\tau(x) > 0$ and $T_0 > 0$, the `AddCircle T₀`-orbit under
`PaperLib.Dynamics.reparamAddAction` coincides with `Dynamics.flowOrbit ψ x`. -/
theorem orbit_reparamAddAction_eq_flowOrbit {α : Type*} {ψ : ℝ → α → α}
    (hzero : ∀ x : α, ψ 0 x = x)
    (hadd : ∀ (s t : ℝ) (x : α), ψ (s + t) x = ψ s (ψ t x))
    {τ : α → ℝ} (hτ_pos : ∀ x : α, 0 < τ x) (hper : ∀ x : α, ψ (τ x) x = x)
    (hinv : ∀ (s : ℝ) (x : α), τ (ψ s x) = τ x)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (x : α) :
    {y : α | ∃ θ : AddCircle T₀,
        @VAdd.vadd (AddCircle T₀) α (reparamAddAction hzero hadd hper hinv hT₀.ne').toVAdd θ x =
          y} =
      flowOrbit ψ x := by
  ext y
  simp only [Set.mem_ofPred_eq, mem_flowOrbit_iff]
  refine ⟨fun ⟨θ, hθ⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨(((s / τ x) * T₀ : ℝ) : AddCircle T₀), ?_⟩⟩
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨(t / T₀) * τ x,
      (reparamAddAction_vadd_coe hzero hadd hper hinv hT₀.ne' t x).symm.trans hθ⟩
  · rw [reparamAddAction_vadd_coe, mul_div_cancel_right₀ _ hT₀.ne',
      div_mul_cancel₀ _ (hτ_pos x).ne', hs]

private lemma tangentSpaceCast_curveVelocity_congr {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
    [ChartedSpace H M] {γ₁ γ₂ : ℝ → M} (hγ : γ₁ = γ₂) {t₁ t₂ : ℝ} (ht : t₁ = t₂) :
    tangentSpaceCast I (γ₁ t₁) (γ₂ t₂) (TauCeti.Manifold.curveVelocity I γ₁ t₁) =
      TauCeti.Manifold.curveVelocity I γ₂ t₂ := by
  subst hγ ht
  rfl

/-- Joint $C^\infty$ regularity of `PaperLib.Dynamics.circleActionFlow` for
`PaperLib.Dynamics.reparamAddAction` when $\psi$ and $\tau$ are $C^\infty$. -/
theorem contMDiff_circleActionFlow_reparamAddAction
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {ψ : ℝ → M → M}
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry ψ))
    (hzero : ∀ x : M, ψ 0 x = x)
    (hadd : ∀ (s t : ℝ) (x : M), ψ (s + t) x = ψ s (ψ t x))
    {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ, ℝ) ∞ τ)
    (hper : ∀ x : M, ψ (τ x) x = x)
    (hinv : ∀ (s : ℝ) (x : M), τ (ψ s x) = τ x)
    {T₀ : ℝ} (hT₀ : T₀ ≠ 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (Function.uncurry
        (@circleActionFlow T₀ M (reparamAddAction hzero hadd hper hinv hT₀))) := by
  have heq :
      Function.uncurry (@circleActionFlow T₀ M (reparamAddAction hzero hadd hper hinv hT₀)) =
        Function.uncurry ψ ∘ fun p : ℝ × M ↦ ((p.1 / T₀) • τ p.2, p.2) :=
    funext fun ⟨t, x⟩ ↦ circleActionFlow_reparamAddAction hzero hadd hper hinv hT₀ t x
  rw [heq]
  have hdiv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M ↦ p.1 / T₀) :=
    (contDiff_id.div_const T₀).contMDiff.comp contMDiff_fst
  have hτ_snd : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M ↦ τ p.2) :=
    hτ.comp contMDiff_snd
  exact hsm.comp ((hdiv.smul hτ_snd).prodMk contMDiff_snd)

/-- Infinitesimal generator scaling for `PaperLib.Dynamics.reparamAddAction`: the generator of the
reparametrized circle-action flow at $x$ equals $(\tau(x) / T_0) \cdot X_\psi(x)$. -/
theorem flowGenerator_circleActionFlow_reparamAddAction
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {ψ : ℝ → M → M}
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry ψ))
    (hzero : ∀ x : M, ψ 0 x = x)
    (hadd : ∀ (s t : ℝ) (x : M), ψ (s + t) x = ψ s (ψ t x))
    {τ : M → ℝ} (hper : ∀ x : M, ψ (τ x) x = x)
    (hinv : ∀ (s : ℝ) (x : M), τ (ψ s x) = τ x)
    {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (x : M) :
    flowGenerator I (@circleActionFlow T₀ M (reparamAddAction hzero hadd hper hinv hT₀)) x =
      (τ x / T₀) • flowGenerator I ψ x := by
  let inst : AddAction (AddCircle T₀) M := reparamAddAction hzero hadd hper hinv hT₀
  let γ : ℝ → M := fun s ↦ ψ s x
  let φ : ℝ → ℝ := fun t ↦ (t / T₀) * τ x
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hcurve : (fun t : ℝ ↦ @circleActionFlow T₀ M inst t x) = γ ∘ φ :=
    funext fun t ↦ circleActionFlow_reparamAddAction hzero hadd hper hinv hT₀ t x
  have hφ_deriv : HasDerivAt φ (τ x / T₀) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ ((1 : ℝ →L[ℝ] ℝ).smulRight (τ x / T₀)) t) (τ x / T₀) 0 :=
      hasDerivAt_iff_hasFDerivAt.mpr ((1 : ℝ →L[ℝ] ℝ).smulRight (τ x / T₀)).hasFDerivAt
    exact hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        change (t / T₀) * τ x = t * (τ x / T₀)
        ring)
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ 0) :=
    ((hsm.comp (contMDiff_id.prodMk contMDiff_const)) (φ 0)).mdifferentiableAt (by simp)
  have hcomp := TauCeti.Manifold.curveVelocity_comp (I := I) hφ_deriv hγ_md
  have h1 := tangentSpaceCast_curveVelocity_congr I hcurve (rfl : (0 : ℝ) = 0)
  have h2 := tangentSpaceCast_curveVelocity_congr I (rfl : γ = γ) hφ0
  rw [flowGenerator_def, flowGenerator_def]
  change tangentSpaceCast I (ψ 0 x) x
      (tangentSpaceCast I (γ (φ 0)) (ψ 0 x)
        (tangentSpaceCast I (@circleActionFlow T₀ M inst 0 x) ((γ ∘ φ) 0)
          (TauCeti.Manifold.curveVelocity I (fun t ↦ @circleActionFlow T₀ M inst t x) 0))) =
    (τ x / T₀) • tangentSpaceCast I (ψ 0 x) x (TauCeti.Manifold.curveVelocity I γ 0)
  rw [h1, hcomp, map_smul, h2, map_smul]

/-- **Smooth Epstein reparametrization theorem (under standard Lean axioms)**: if a smooth
  $\mathbb{R}$-flow $\psi$ on
a charted manifold $M$ admits a smooth strictly positive $\psi$-invariant period function
$\tau : M \to \mathbb{R}$, then for every $T_0 > 0$ the packaged `AddCircle T₀`-action
`PaperLib.Dynamics.reparamAddAction` has jointly $C^\infty$ `PaperLib.Dynamics.circleActionFlow`,
scales the infinitesimal generator by $\tau(x) / T_0 > 0$, shares the exact orbits of $\psi$, and
(whenever $\psi$ has periodic orbits) has proper stabilizer at every point. -/
theorem smooth_epstein_reparametrization
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (ψ : ℝ → M → M)
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry ψ))
    (hzero : ∀ x : M, ψ 0 x = x)
    (hadd : ∀ (s t : ℝ) (x : M), ψ (s + t) x = ψ s (ψ t x))
    {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ, ℝ) ∞ τ)
    (hτ_pos : ∀ x : M, 0 < τ x)
    (hper : ∀ x : M, ψ (τ x) x = x)
    (hinv : ∀ (s : ℝ) (x : M), τ (ψ s x) = τ x)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    let inst : AddAction (AddCircle T₀) M := reparamAddAction hzero hadd hper hinv hT₀.ne'
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (Function.uncurry (@circleActionFlow T₀ M inst)) ∧
      (∀ x : M, 0 < τ x / T₀ ∧
        flowGenerator I (@circleActionFlow T₀ M inst) x =
          (τ x / T₀) • flowGenerator I ψ x) ∧
      (∀ x : M,
        {y : M | ∃ θ : AddCircle T₀, @VAdd.vadd (AddCircle T₀) M inst.toVAdd θ x = y} =
          flowOrbit ψ x) ∧
      (HasPeriodicOrbits ψ →
        ∀ x : M, @AddAction.stabilizer (AddCircle T₀) M _ inst x ≠ ⊤) := by
  dsimp only
  refine ⟨contMDiff_circleActionFlow_reparamAddAction hsm hzero hadd hτ hper hinv hT₀.ne',
    fun x ↦ ⟨div_pos (hτ_pos x) hT₀,
      flowGenerator_circleActionFlow_reparamAddAction hsm hzero hadd hper hinv hT₀.ne' x⟩,
    orbit_reparamAddAction_eq_flowOrbit hzero hadd hτ_pos hper hinv hT₀,
    fun hper_orb x ↦ @stabilizer_ne_top_of_orbit_eq_of_hasMinimalPeriod T₀ M
      (reparamAddAction hzero hadd hper hinv hT₀.ne') ψ x
      (orbit_reparamAddAction_eq_flowOrbit hzero hadd hτ_pos hper hinv hT₀ x)
      (hper_orb.hasMinimalPeriod x)⟩

end SmoothReparametrization

/-! ### 2. Base-Case (under standard Lean axioms) Witness and Hypothesis-Sharpness Counterexamples
-/

section WitnessesAndSharpness

/-- Additive circle action of `AddCircle T₀` on $S^2 \times (\mathbb{R} / T_0 \mathbb{Z})$ acting
trivially on $S^2$ and by translation on $\mathbb{R} / T_0 \mathbb{Z}$. -/
@[instance_reducible]
def sphereCircleAddAction (T₀ : ℝ) :
    AddAction (AddCircle T₀)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) where
  vadd θ x := (x.1, θ + x.2)
  zero_vadd x := Prod.ext rfl (zero_add x.2)
  add_vadd θ₁ θ₂ x := Prod.ext rfl (add_assoc θ₁ θ₂ x.2)

/-- The smooth periodic rotation flow $\psi_t(p, \theta) = (p, [t] + \theta)$ on the compact
connected $3$-manifold $S^2 \times (\mathbb{R} / T_0 \mathbb{Z})$. -/
def sphereCircleFlow (T₀ : ℝ) (t : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀ :=
  (x.1, (t : AddCircle T₀) + x.2)

/-- **$3$-manifold base-case witness (under standard Lean axioms)** ($S^2 \times (\mathbb{R} / T_0
  \mathbb{Z})$): for
every $T_0 > 0$, the product manifold $S^2 \times (\mathbb{R} / T_0 \mathbb{Z})$ is a compact,
connected, Hausdorff, boundaryless smooth manifold of model dimension $3$, on which
`PaperLib.Dynamics.sphereCircleFlow T₀` satisfies all hypotheses of Epstein's periodic flow theorem
and unconditionally fulfills its complete existential conclusion under standard Lean axioms. -/
private theorem sphere_prod_addCircle_epstein_witness (T₀ : ℝ) [Fact (0 < T₀)] :
    let M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀
    let I := (𝓡 2).prod 𝓘(ℝ, ℝ)
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 ∧
      CompactSpace M ∧
      ConnectedSpace M ∧
      T2Space M ∧
      IsManifold I ∞ M ∧
      BoundarylessManifold I M ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry (sphereCircleFlow T₀)) ∧
      (∀ x : M, sphereCircleFlow T₀ 0 x = x) ∧
      (∀ (s t : ℝ) (x : M),
        sphereCircleFlow T₀ (s + t) x = sphereCircleFlow T₀ s (sphereCircleFlow T₀ t x)) ∧
      HasPeriodicOrbits (sphereCircleFlow T₀) ∧
      (∃ (T₁ : ℝ) (inst : AddAction (AddCircle T₁) M),
        0 < T₁ ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
          (Function.uncurry (@circleActionFlow T₁ M inst)) ∧
        (∀ x : M, @AddAction.stabilizer (AddCircle T₁) M _ inst x ≠ ⊤) ∧
        (∀ x : M, ∃ c : ℝ, 0 < c ∧
          flowGenerator I (@circleActionFlow T₁ M inst) x =
            c • flowGenerator I (sphereCircleFlow T₀) x) ∧
        (∀ x : M,
          {y : M | ∃ θ : AddCircle T₁, @VAdd.vadd (AddCircle T₁) M inst.toVAdd θ x = y} =
            flowOrbit (sphereCircleFlow T₀) x)) := by
  dsimp only
  have hT₀ : 0 < T₀ := Fact.out
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
  have _ : ConnectedSpace (AddCircle T₀) :=
    QuotientAddGroup.mk_surjective.connectedSpace continuous_quotient_mk'
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Function.uncurry (sphereCircleFlow T₀)) := by
    have hfst : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 2) ∞
        (fun q : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ↦ q.2.1) :=
      contMDiff_fst.comp contMDiff_snd
    have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ↦
          (q.1 : AddCircle T₀) + q.2.2) :=
      ((AddCircle.contMDiff_coe T₀ ∞).comp contMDiff_fst).add (contMDiff_snd.comp contMDiff_snd)
    exact hfst.prodMk hsnd
  have hzero : ∀ x, sphereCircleFlow T₀ 0 x = x := fun x ↦ by
    simp [sphereCircleFlow]
  have hadd : ∀ s t x,
      sphereCircleFlow T₀ (s + t) x = sphereCircleFlow T₀ s (sphereCircleFlow T₀ t x) :=
    fun s t x ↦ by simp [sphereCircleFlow, add_assoc]
  have hper : HasPeriodicOrbits (sphereCircleFlow T₀) := by
    rw [hasPeriodicOrbits_iff]
    intro x
    refine ⟨T₀, isMinimalPeriod_iff.mpr ⟨hT₀, ?_, fun t ht₀ htT hfix ↦ ?_⟩⟩
    · simp [sphereCircleFlow, AddCircle.coe_period]
    · have hmin_θ := isMinimalPeriod_addCircleTranslationFlow hT₀ x.2
      rw [isMinimalPeriod_iff] at hmin_θ
      exact hmin_θ.2.2 t ht₀ htT (by simpa [sphereCircleFlow] using congrArg Prod.snd hfix)
  let inst : AddAction (AddCircle T₀)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) :=
    sphereCircleAddAction T₀
  have hflow_eq : @circleActionFlow T₀ _ inst = sphereCircleFlow T₀ := rfl
  refine ⟨hdim, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hsm, hzero, hadd, hper, T₀, inst, hT₀, hflow_eq ▸ hsm, ?_, ?_, ?_⟩
  · intro x
    exact @stabilizer_ne_top_of_orbit_eq_of_hasMinimalPeriod T₀ _ inst (sphereCircleFlow T₀) x
      (@setOf_exists_vadd_eq_flowOrbit_circleActionFlow T₀ _ inst x) (hper.hasMinimalPeriod x)
  · intro x
    exact ⟨1, one_pos, (one_smul ℝ _).symm⟩
  · intro x
    exact @setOf_exists_vadd_eq_flowOrbit_circleActionFlow T₀ _ inst x

/-- **Hypothesis-sharpness 1** (`HasPeriodicOrbits` vs mere existence of positive flow periods): on
the compact smooth $3$-manifold $S^2 \times (\mathbb{R} / \mathbb{Z})$, the stationary flow
$\psi_t(x) = x$ is smooth and satisfies $\forall x, \exists T > 0, \psi_T(x) = x$ ($T = 1$), yet
fails `Dynamics.HasPeriodicOrbits`, has identically zero generator, and admits no `AddCircle T₀`
action ($T_0 > 0$) with proper stabilizers sharing its orbits. -/
theorem stationary_sphere_prod_addCircle_sharpness :
    let M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)
    let I := (𝓡 2).prod 𝓘(ℝ, ℝ)
    let ψ : ℝ → M → M := fun _ x ↦ x
    have _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry ψ) ∧
      (∀ x : M, ∃ T : ℝ, 0 < T ∧ ψ T x = x) ∧
      ¬ HasPeriodicOrbits ψ ∧
      (∀ x : M, flowGenerator I ψ x = 0) ∧
      ¬ ∃ (T₀ : ℝ) (inst : AddAction (AddCircle T₀) M),
          0 < T₀ ∧
          (∀ x : M, @AddAction.stabilizer (AddCircle T₀) M _ inst x ≠ ⊤) ∧
          (∀ x : M,
            {y : M | ∃ θ : AddCircle T₀, @VAdd.vadd (AddCircle T₀) M inst.toVAdd θ x = y} =
              flowOrbit ψ x) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  dsimp only
  obtain ⟨p₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ) := (p₀, 0)
  refine ⟨contMDiff_snd, fun _ ↦ ⟨1, one_pos, rfl⟩, fun hper ↦ ?_,
    flowGenerator_const ((𝓡 2).prod 𝓘(ℝ, ℝ)), ?_⟩
  · obtain ⟨T, hT⟩ := hasPeriodicOrbits_iff.mp hper x₀
    rw [isMinimalPeriod_iff] at hT
    exact hT.2.2 (T / 2) (half_pos hT.1) (half_lt_self hT.1) rfl
  · rintro ⟨T₀, inst, -, hstab, horb⟩
    let _ : AddAction (AddCircle T₀)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) := inst
    refine hstab x₀ (eq_top_iff.mpr fun θ _ ↦ AddAction.mem_stabilizer_iff.mpr ?_)
    have hmem : θ +ᵥ x₀ ∈ flowOrbit (fun _ x ↦ x) x₀ := by
      rw [← horb x₀]
      exact ⟨θ, rfl⟩
    obtain ⟨_, ht⟩ := mem_flowOrbit_iff.mp hmem
    exact ht.symm

/-- The smooth fixed-point-free translation flow $\psi_t(s, p) = (s + t, p)$ on the non-compact
boundaryless $3$-manifold $\mathbb{R} \times S^2$. -/
def realSphereTranslationFlow (t : ℝ)
    (x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (x.1 + t, x.2)

/-- Every orbit of `PaperLib.Dynamics.realSphereTranslationFlow` on $\mathbb{R} \times S^2$ is
non-compact. -/
theorem not_isCompact_flowOrbit_realSphereTranslationFlow
    (x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsCompact (flowOrbit realSphereTranslationFlow x) := by
  intro hK
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  have hmem : max R 0 + 1 ∈ Prod.fst '' flowOrbit realSphereTranslationFlow x :=
    ⟨(max R 0 + 1, x.2), mem_flowOrbit_iff.mpr ⟨max R 0 + 1 - x.1, by
      simp [realSphereTranslationFlow]⟩, rfl⟩
  have hle : |max R 0 + 1| ≤ R := by
    simpa [Real.dist_eq] using hR hmem
  linarith [le_abs_self (max R 0 + 1), le_max_left R 0]

/-- **Hypothesis-sharpness 2** (periodicity / compactness sharpness on $\mathbb{R} \times S^2$): on
the Hausdorff boundaryless smooth $3$-manifold $\mathbb{R} \times S^2$, the translation flow
`PaperLib.Dynamics.realSphereTranslationFlow` is smooth, satisfies the flow group laws, and has no
fixed points, yet fails `Dynamics.HasPeriodicOrbits` and admits no continuous `AddCircle T₀`-action
($T_0 > 0$) sharing its orbits. -/
theorem real_prod_sphere_translation_sharpness :
    let N := ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let I := 𝓘(ℝ, ℝ).prod (𝓡 2)
    Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 ∧
      T2Space N ∧
      IsManifold I ∞ N ∧
      BoundarylessManifold I N ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry realSphereTranslationFlow) ∧
      (∀ x : N, realSphereTranslationFlow 0 x = x) ∧
      (∀ (s t : ℝ) (x : N),
        realSphereTranslationFlow (s + t) x =
          realSphereTranslationFlow s (realSphereTranslationFlow t x)) ∧
      (∀ x : N, ¬ ∀ t : ℝ, realSphereTranslationFlow t x = x) ∧
      ¬ HasPeriodicOrbits realSphereTranslationFlow ∧
      ¬ ∃ (T₀ : ℝ) (inst : AddAction (AddCircle T₀) N),
          0 < T₀ ∧
          @ContinuousVAdd (AddCircle T₀) N inst.toVAdd _ _ ∧
          (∀ x : N,
            {y : N | ∃ θ : AddCircle T₀, @VAdd.vadd (AddCircle T₀) N inst.toVAdd θ x = y} =
              flowOrbit realSphereTranslationFlow x) := by
  dsimp only
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Function.uncurry realSphereTranslationFlow) :=
    ((contMDiff_fst.comp contMDiff_snd).add contMDiff_fst).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hzero : ∀ x, realSphereTranslationFlow 0 x = x := fun x ↦ by
    simp [realSphereTranslationFlow]
  have hadd : ∀ s t x, realSphereTranslationFlow (s + t) x =
      realSphereTranslationFlow s (realSphereTranslationFlow t x) :=
    fun _ _ _ ↦ Prod.ext (by dsimp [realSphereTranslationFlow]; ring) rfl
  have hnofix : ∀ x, ¬ ∀ t : ℝ, realSphereTranslationFlow t x = x := fun x hfix ↦ by
    have h1 : x.1 + 1 = x.1 := congrArg Prod.fst (hfix 1)
    linarith
  obtain ⟨p₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  have hnot_per : ¬ HasPeriodicOrbits realSphereTranslationFlow := fun hper ↦ by
    obtain ⟨T, hT⟩ := hasPeriodicOrbits_iff.mp hper (0, p₀)
    rw [isMinimalPeriod_iff] at hT
    have hT0 : (0 : ℝ) + T = 0 := congrArg Prod.fst hT.2.1
    linarith [hT.1]
  refine ⟨hdim, inferInstance, inferInstance, inferInstance,
    hsm, hzero, hadd, hnofix, hnot_per, ?_⟩
  rintro ⟨T₀, inst, hT₀, hcont_vadd, horb⟩
  let _ : AddAction (AddCircle T₀) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inst
  have _ : ContinuousVAdd (AddCircle T₀) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    hcont_vadd
  have hcont_traj : Continuous (fun t : ℝ ↦ circleActionFlow T₀ t ((0 : ℝ), p₀)) := by
    simp only [circleActionFlow_def]
    exact continuous_quotient_mk'.vadd continuous_const
  have hK : IsCompact (flowOrbit realSphereTranslationFlow ((0 : ℝ), p₀)) := by
    rw [← horb ((0 : ℝ), p₀)]
    exact isCompact_orbit_of_continuous_circleActionFlow hT₀ hcont_traj
  exact not_isCompact_flowOrbit_realSphereTranslationFlow ((0 : ℝ), p₀) hK

end WitnessesAndSharpness

/-! ### 3. Canonical Epstein Periodic Flow Megatheorem -/

section Megatheorem

/-- **Epstein's periodic flow theorem on compact three-manifolds** (D. B. A. Epstein, *Periodic
flows on three-manifolds*, Ann. of Math. (2) **95** (1972), 68–82, Theorem on p. 68 and §6): every
smooth $\mathbb{R}$-flow $\psi$ on a compact Hausdorff boundaryless $C^\infty$ $3$-manifold $M$
whose orbits all admit minimal positive periods (`Dynamics.HasPeriodicOrbits ψ`) admits a smooth
additive circle action of `AddCircle T₀` ($T_0 > 0$) with no fixed points (`stabilizer x ≠ ⊤`),
positively proportional infinitesimal generator at every point, and identical orbits. -/
megatheorem epstein_periodic_flow_three
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (ψ : ℝ → M → M)
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry ψ))
    (hzero : ∀ x : M, ψ 0 x = x)
    (hadd : ∀ (s t : ℝ) (x : M), ψ (s + t) x = ψ s (ψ t x))
    (hper : HasPeriodicOrbits ψ) :
    ∃ (T₀ : ℝ) (inst : AddAction (AddCircle T₀) M),
      0 < T₀ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (Function.uncurry (@circleActionFlow T₀ M inst)) ∧
      (∀ x : M, @AddAction.stabilizer (AddCircle T₀) M _ inst x ≠ ⊤) ∧
      (∀ x : M, ∃ c : ℝ, 0 < c ∧
        flowGenerator I (@circleActionFlow T₀ M inst) x = c • flowGenerator I ψ x) ∧
      (∀ x : M,
        {y : M | ∃ θ : AddCircle T₀, @VAdd.vadd (AddCircle T₀) M inst.toVAdd θ x = y} =
          flowOrbit ψ x)

end Megatheorem

/-! ### 4. Corollaries of Epstein's Periodic Flow Megatheorem -/

section Corollaries

/-- Specialization of `PaperLib.Dynamics.epstein_periodic_flow_three` to a compact Hausdorff
$C^\infty$ $3$-manifold modeled directly on a $3$-dimensional real normed space $E$
(`I = 𝓘(ℝ, E)`), where `BoundarylessManifold 𝓘(ℝ, E) M` holds automatically. -/
@[megatheorem_corollary]
theorem epstein_periodic_flow_three_modelWithCornersSelf
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (ψ : ℝ → M → M)
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry ψ))
    (hzero : ∀ x : M, ψ 0 x = x)
    (hadd : ∀ (s t : ℝ) (x : M), ψ (s + t) x = ψ s (ψ t x))
    (hper : HasPeriodicOrbits ψ) :
    ∃ (T₀ : ℝ) (inst : AddAction (AddCircle T₀) M),
      0 < T₀ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (Function.uncurry (@circleActionFlow T₀ M inst)) ∧
      (∀ x : M, @AddAction.stabilizer (AddCircle T₀) M _ inst x ≠ ⊤) ∧
      (∀ x : M, ∃ c : ℝ, 0 < c ∧
        flowGenerator 𝓘(ℝ, E) (@circleActionFlow T₀ M inst) x =
          c • flowGenerator 𝓘(ℝ, E) ψ x) ∧
      (∀ x : M,
        {y : M | ∃ θ : AddCircle T₀, @VAdd.vadd (AddCircle T₀) M inst.toVAdd θ x = y} =
          flowOrbit ψ x) :=
  epstein_periodic_flow_three hdim ψ hsm hzero hadd hper

/-- Jointly continuous and smooth circle-action consequence of
`PaperLib.Dynamics.epstein_periodic_flow_three`, deducing `ContinuousVAdd (AddCircle T₀) M`
alongside joint smoothness of `PaperLib.Dynamics.circleActionFlow`, proper stabilizers, generator
proportionality, and orbit equality. -/
@[megatheorem_corollary]
theorem epstein_periodic_flow_three_continuousVAdd
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (ψ : ℝ → M → M)
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry ψ))
    (hzero : ∀ x : M, ψ 0 x = x)
    (hadd : ∀ (s t : ℝ) (x : M), ψ (s + t) x = ψ s (ψ t x))
    (hper : HasPeriodicOrbits ψ) :
    ∃ (T₀ : ℝ) (inst : AddAction (AddCircle T₀) M),
      0 < T₀ ∧
      @ContinuousVAdd (AddCircle T₀) M inst.toVAdd _ _ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (Function.uncurry (@circleActionFlow T₀ M inst)) ∧
      (∀ x : M, @AddAction.stabilizer (AddCircle T₀) M _ inst x ≠ ⊤) ∧
      (∀ x : M, ∃ c : ℝ, 0 < c ∧
        flowGenerator I (@circleActionFlow T₀ M inst) x = c • flowGenerator I ψ x) ∧
      (∀ x : M,
        {y : M | ∃ θ : AddCircle T₀, @VAdd.vadd (AddCircle T₀) M inst.toVAdd θ x = y} =
          flowOrbit ψ x) := by
  obtain ⟨T₀, inst, hT₀, hsm_act, hstab, hgen, horb⟩ :=
    epstein_periodic_flow_three hdim ψ hsm hzero hadd hper
  exact ⟨T₀, inst, hT₀,
    @continuousVAdd_of_continuous_circleActionFlow T₀ M _ inst hsm_act.continuous,
    hsm_act, hstab, hgen, horb⟩

end Corollaries

end PaperLib.Dynamics
