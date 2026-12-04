module

public import PaperLib.Dynamics.HybridSystem.TimeDomain
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Dynamics.Flow.LevelCrossing

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Transverse Guard Crossings, Hybrid Poincaré Maps, and Impulsive Limit Cycles

Topological impact-map and hybrid Poincaré return-map theory for impulsive dynamical systems
with codimension-one guard surfaces $\{x \in X \mid h(x) = c\}$ and instantaneous reset maps
$\Delta : X \to X$ (Grizzle–Plestan–Sinnet, Haddad–Chellaboina–Nersesov), built directly on
`Flow.levelCrossingTime` from `TauCeti.Dynamics.Flow.LevelCrossing` and event-schedule theory from
`PaperLib.Dynamics.HybridSystem.TimeDomain`:

1. **Strict-crossing locus, first-crossing impact maps, reset maps, and Poincaré return maps**:
   `Dynamics.HasStrictCrossing` and `Dynamics.strictCrossingSet` isolate initial states whose
   forward or backward flow orbit under $\phi$ decreases strictly in $h$ and crosses level $c$.
   `Dynamics.impactMap`, `Dynamics.postImpactResetMap`, `Dynamics.hybridPoincareMap`, and
   `Dynamics.IsPeriodicImpulsiveGuardPt` formalize $\pi_{h, c}$, $R_\Delta$, $P_\Delta$, and
   periodic impulsive guard points without proxy system structures.
2. **Topological continuity without smoothness**: strict monotonicity of $t \mapsto h(\phi_t(x))$
   alone yields `ContinuousOn (Flow.levelCrossingTime φ h c) U` on arbitrary subsets $U \subseteq X$
   (`Dynamics.continuousOn_levelCrossingTime_of_strictAnti`, generalizing `TauCeti`'s connecting-set
   theorem), whence `Dynamics.continuousOn_impactMap`, `Dynamics.continuousOn_postImpactResetMap`,
   and `Dynamics.continuousOn_hybridPoincareMap` follow on topological spaces without
   differentiability.
3. **Intertwining semiconjugacy and periodic impulsive orbits**: $R_\Delta \circ \Delta =
   \Delta \circ P_\Delta$ and $P_\Delta \circ \pi_{h, c} = \pi_{h, c} \circ R_\Delta$ hold together
   with their $k$-fold iterates and fixed-point transfers; every periodic impulsive guard point
   enjoys strict superlevel confinement $h(\phi_t(\Delta(z^*))) > c$ on $[0, T)$ and generates a
   complete, non-Zeno periodic event schedule `Dynamics.periodicSchedule` with uniform dwell time
   $T > 0$.
4. **Banach contraction stability of hybrid limit cycles**: if $P_\Delta$ maps a nonempty closed
   guard subset $S \subseteq \{h = c\}$ into itself and is $K$-Lipschitz on $S$ with $K < 1$, there
   exists a unique fixed point $z^* \in S$ with geometric convergence $d(P_\Delta^j(z_0), z^*) \le
   K^j d(z_0, z^*)$ and convergent inter-impact flight times $T_{h, c}(\Delta(P_\Delta^j(z_0))) \to
   T_{h, c}(\Delta(z^*))$.
5. **Affine integrate-and-fire relaxation oscillator**: `Dynamics.unitDriftFlow` and
   `Dynamics.integrateAndFireReset` on $\mathbb{R}$ provide closed-form evaluations and explicit
   `[Nontrivial]` positive (`z = 0`) and negative (`z = 1`) periodic guard-point witnesses.

## Main declarations

- `Dynamics.HasStrictCrossing`, `Dynamics.strictCrossingSet`: strict-decrease level-crossing
  predicate and subset for $(\phi, h, c)$.
- `Dynamics.impactMap`, `Dynamics.postImpactResetMap`, `Dynamics.hybridPoincareMap`,
  `Dynamics.IsPeriodicImpulsiveGuardPt`: first-crossing impact map $\pi_{h, c}$, post-impact reset
  map $R_\Delta$, pre-reset hybrid Poincaré return map $P_\Delta$, and periodic impulsive guard
  points.
- `Dynamics.continuousOn_levelCrossingTime_of_continuousOn`,
  `Dynamics.continuousOn_levelCrossingTime_of_strictAnti`, `Dynamics.continuousOn_impactMap`,
  `Dynamics.continuousOn_postImpactResetMap`, `Dynamics.continuousOn_hybridPoincareMap`: subset
  continuity of crossing times, impact maps, post-impact reset maps, and Poincaré return maps.
- `Dynamics.postImpactResetMap_comp_reset`, `Dynamics.hybridPoincareMap_comp_impactMap`,
  `Dynamics.iterate_postImpactResetMap_comp_reset`,
  `Dynamics.iterate_hybridPoincareMap_comp_impactMap`, `Dynamics.periodicSchedule`,
  `Dynamics.IsPeriodicImpulsiveGuardPt.lt_apply_flow_of_mem_Ico`,
  `Dynamics.IsPeriodicImpulsiveGuardPt.hasDwellTime_periodicSchedule`: semiconjugacy identities,
  superlevel confinement, and uniform dwell-time non-Zeno periodicity.
- `Dynamics.limitCycleGuardPt`, `Dynamics.existsUnique_fixedPt_hybridPoincareMap`,
  `Dynamics.exists_fixedPt_hybridPoincareMap_tendsto`,
  `Dynamics.tendsto_levelCrossingTime_iterate_hybridPoincareMap`: Banach contraction existence,
  uniqueness, geometric rate, and flight-time convergence for hybrid limit cycles.
- `Dynamics.unitDriftFlow`, `Dynamics.integrateAndFireReset`,
  `Dynamics.isPeriodicImpulsiveGuardPt_unitDriftFlow_iff`: affine integrate-and-fire oscillator and
  explicit positive and negative witnesses on $\mathbb{R}$.
-/

open Filter Function Set Topology
open scoped NNReal

namespace Dynamics

open PaperLib.Dynamics

@[expose] public section

/-! ### First-crossing impact maps, reset maps, and hybrid Poincaré return maps -/

section Definitions

variable {X : Type*} [TopologicalSpace X]

/-- Strict guard-crossing condition at $x \in X$: the scalar functional $t \mapsto h(\phi_t(x))$ is
strictly decreasing on $\mathbb{R}$ and attains the switching threshold $c$ at some time $t \in
\mathbb{R}$. -/
def HasStrictCrossing (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (x : X) : Prop :=
  (StrictAnti fun t ↦ h (φ t x)) ∧ ∃ t : ℝ, h (φ t x) = c

lemma hasStrictCrossing_def (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (x : X) :
    HasStrictCrossing φ h c x = ((StrictAnti fun t ↦ h (φ t x)) ∧ ∃ t : ℝ, h (φ t x) = c) := rfl

@[simp, grind =] lemma hasStrictCrossing_iff {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X} :
    HasStrictCrossing φ h c x ↔ (StrictAnti fun t ↦ h (φ t x)) ∧ ∃ t : ℝ, h (φ t x) = c := Iff.rfl

/-- Strict decrease of $t \mapsto h(\phi_t(x))$ from `HasStrictCrossing`. -/
lemma HasStrictCrossing.strictAnti {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X}
    (hx : HasStrictCrossing φ h c x) : StrictAnti fun t ↦ h (φ t x) := hx.1

/-- Existence of a level-crossing instant from `HasStrictCrossing`. -/
lemma HasStrictCrossing.exists_eq {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X}
    (hx : HasStrictCrossing φ h c x) : ∃ t : ℝ, h (φ t x) = c := hx.2

/-- Unique level-crossing existence $\exists! t \in \mathbb{R},\, h(\phi_t(x)) = c$ under
`HasStrictCrossing`. -/
lemma HasStrictCrossing.existsUnique_eq {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X}
    (hx : HasStrictCrossing φ h c x) : ∃! t : ℝ, h (φ t x) = c := by
  refine ⟨Flow.levelCrossingTime φ h c x, Flow.apply_flow_levelCrossingTime hx.exists_eq, ?_⟩
  intro t ht
  exact (Flow.eq_levelCrossingTime_iff hx.strictAnti hx.exists_eq).mpr ht

/-- `HasStrictCrossing` is invariant along every flow orbit $x \mapsto \phi_s(x)$. -/
lemma HasStrictCrossing.flow {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X}
    (hx : HasStrictCrossing φ h c x) (s : ℝ) : HasStrictCrossing φ h c (φ s x) := by
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · simpa only [← φ.map_add] using hx.strictAnti (add_lt_add_left hab s)
  · obtain ⟨t, ht⟩ := hx.exists_eq
    exact ⟨t - s, by rwa [← φ.map_add, sub_add_cancel]⟩

/-- The strict-crossing subset $\{x \in X \mid \mathrm{HasStrictCrossing}(\phi, h, c, x)\}$. -/
def strictCrossingSet (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) : Set X :=
  {x : X | HasStrictCrossing φ h c x}

lemma strictCrossingSet_def (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) :
    strictCrossingSet φ h c = {x : X | HasStrictCrossing φ h c x} := rfl

@[simp, grind =] lemma mem_strictCrossingSet_iff {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X} :
    x ∈ strictCrossingSet φ h c ↔ HasStrictCrossing φ h c x := Iff.rfl

/-- `strictCrossingSet φ h c` is invariant under the continuous flow `φ`. -/
lemma isInvariant_strictCrossingSet (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) :
    IsInvariant φ (strictCrossingSet φ h c) :=
  fun s _ hx ↦ hx.flow s

/-- The *first-crossing impact map* $\pi_{h, c}(x) = \phi_{T_{h, c}(x)}(x)$ projecting $x \in X$
along the flow $\phi$ at `Flow.levelCrossingTime φ h c x`. -/
noncomputable def impactMap (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (x : X) : X :=
  φ (Flow.levelCrossingTime φ h c x) x

@[simp, grind =] lemma impactMap_apply (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (x : X) :
    impactMap φ h c x = φ (Flow.levelCrossingTime φ h c x) x := rfl

/-- Whenever the orbit of $x$ attains level $c$ of $h$, its impact image $\pi_{h, c}(x)$ lies on
the guard surface $\{x \in X \mid h(x) = c\}$. -/
lemma apply_impactMap {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X}
    (hex : ∃ t : ℝ, h (φ t x) = c) : h (impactMap φ h c x) = c :=
  Flow.apply_flow_levelCrossingTime hex

/-- If the orbit of $x$ never attains level $c$, `impactMap` fixes $x$ via the zero convention of
`Flow.levelCrossingTime`. -/
lemma impactMap_of_forall_ne {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X}
    (hne : ∀ t : ℝ, h (φ t x) ≠ c) : impactMap φ h c x = x := by
  rw [impactMap_apply, Flow.levelCrossingTime_of_forall_ne hne, φ.map_zero_apply]

/-- Every point $x$ already on the guard $\{h = c\}$ whose orbit strictly decreases in $h$ is fixed
by `impactMap`. -/
lemma impactMap_of_eq {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X}
    (hanti : StrictAnti fun t ↦ h (φ t x)) (hx : h x = c) :
    impactMap φ h c x = x := by
  have hex : ∃ t : ℝ, h (φ t x) = c := ⟨0, by simpa using hx⟩
  rw [impactMap_apply, (Flow.levelCrossingTime_eq_zero_iff hanti hex).mpr hx, φ.map_zero_apply]

/-- Along an orbit on which $h$ is strictly decreasing and attains $c$, `impactMap` is constant
across all flow translates $\phi_t(x)$. -/
lemma impactMap_flow {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X}
    (hanti : StrictAnti fun t ↦ h (φ t x)) (hex : ∃ t : ℝ, h (φ t x) = c) (t : ℝ) :
    impactMap φ h c (φ t x) = impactMap φ h c x := by
  rw [impactMap_apply, impactMap_apply]
  exact Flow.flow_levelCrossingTime_flow hanti (Flow.apply_flow_levelCrossingTime hex) t

/-- `impactMap` is idempotent along any strictly decreasing crossing orbit. -/
lemma impactMap_impactMap {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {x : X}
    (hanti : StrictAnti fun t ↦ h (φ t x)) (hex : ∃ t : ℝ, h (φ t x) = c) :
    impactMap φ h c (impactMap φ h c x) = impactMap φ h c x := by
  have hx : HasStrictCrossing φ h c x := ⟨hanti, hex⟩
  exact impactMap_of_eq (hx.flow (Flow.levelCrossingTime φ h c x)).strictAnti (apply_impactMap hex)

/-- The *post-impact reset map* $R_\Delta(x) = \Delta(\pi_{h, c}(x))$ applying the reset $\Delta$
immediately upon guard impact. -/
noncomputable def postImpactResetMap (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) (x : X) : X :=
  Δ (impactMap φ h c x)

lemma postImpactResetMap_def (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) (x : X) :
    postImpactResetMap φ h c Δ x = Δ (impactMap φ h c x) := rfl

@[simp, grind =]
lemma postImpactResetMap_apply (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) (x : X) :
    postImpactResetMap φ h c Δ x = Δ (φ (Flow.levelCrossingTime φ h c x) x) := rfl

/-- Functional composition identity $R_\Delta = \Delta \circ \pi_{h, c}$. -/
lemma postImpactResetMap_eq_comp (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) :
    postImpactResetMap φ h c Δ = Δ ∘ impactMap φ h c := rfl

/-- The *pre-reset hybrid Poincaré return map* $P_\Delta(z) = \pi_{h, c}(\Delta(z))$ resetting a
guard state $z$ via $\Delta$ and flowing to the next guard crossing. -/
noncomputable def hybridPoincareMap (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) (z : X) : X :=
  impactMap φ h c (Δ z)

lemma hybridPoincareMap_def (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) (z : X) :
    hybridPoincareMap φ h c Δ z = impactMap φ h c (Δ z) := rfl

@[simp, grind =]
lemma hybridPoincareMap_apply (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) (z : X) :
    hybridPoincareMap φ h c Δ z = φ (Flow.levelCrossingTime φ h c (Δ z)) (Δ z) := rfl

/-- Functional composition identity $P_\Delta = \pi_{h, c} \circ \Delta$. -/
lemma hybridPoincareMap_eq_comp (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) :
    hybridPoincareMap φ h c Δ = impactMap φ h c ∘ Δ := rfl

/-- Whenever the post-reset orbit of $\Delta(z)$ attains level $c$, the hybrid Poincaré return image
$P_\Delta(z)$ lies on the guard surface $\{h = c\}$. -/
lemma apply_hybridPoincareMap {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {Δ : X → X} {z : X}
    (hex : ∃ t : ℝ, h (φ t (Δ z)) = c) : h (hybridPoincareMap φ h c Δ z) = c :=
  apply_impactMap hex

/-- A point $z \in X$ is a *periodic impulsive guard point* for $(\phi, h, c, \Delta)$ if
$h(z) = c$, $T_{h, c}(\Delta(z)) > 0$, the map $t \mapsto h(\phi_t(\Delta(z)))$ is strictly
decreasing on $\mathbb{R}$ and attains $c$, and $P_\Delta(z) = z$. -/
def IsPeriodicImpulsiveGuardPt (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) (z : X) : Prop :=
  h z = c ∧ 0 < Flow.levelCrossingTime φ h c (Δ z) ∧
    (StrictAnti fun t ↦ h (φ t (Δ z))) ∧ (∃ t : ℝ, h (φ t (Δ z)) = c) ∧
    hybridPoincareMap φ h c Δ z = z

lemma isPeriodicImpulsiveGuardPt_def (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) (z : X) :
    IsPeriodicImpulsiveGuardPt φ h c Δ z =
      (h z = c ∧ 0 < Flow.levelCrossingTime φ h c (Δ z) ∧
        (StrictAnti fun t ↦ h (φ t (Δ z))) ∧ (∃ t : ℝ, h (φ t (Δ z)) = c) ∧
        hybridPoincareMap φ h c Δ z = z) := rfl

@[simp, grind =] lemma isPeriodicImpulsiveGuardPt_iff {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ}
    {Δ : X → X} {z : X} :
    IsPeriodicImpulsiveGuardPt φ h c Δ z ↔
      h z = c ∧ 0 < Flow.levelCrossingTime φ h c (Δ z) ∧
        (StrictAnti fun t ↦ h (φ t (Δ z))) ∧ (∃ t : ℝ, h (φ t (Δ z)) = c) ∧
        hybridPoincareMap φ h c Δ z = z := Iff.rfl

/-- A periodic impulsive guard point lies on the switching guard $\{h = c\}$. -/
lemma IsPeriodicImpulsiveGuardPt.apply_eq {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {Δ : X → X} {z : X}
    (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) : h z = c := hz.1

/-- A periodic impulsive guard point has strictly positive flight period $T_{h, c}(\Delta(z)) > 0$.
-/
lemma IsPeriodicImpulsiveGuardPt.levelCrossingTime_pos {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ}
    {Δ : X → X} {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) :
    0 < Flow.levelCrossingTime φ h c (Δ z) := hz.2.1

/-- Strict decrease of $t \mapsto h(\phi_t(\Delta(z)))$ for a periodic impulsive guard point. -/
lemma IsPeriodicImpulsiveGuardPt.strictAnti {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {Δ : X → X} {z : X}
    (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) : StrictAnti fun t ↦ h (φ t (Δ z)) := hz.2.2.1

/-- Level attainment of $t \mapsto h(\phi_t(\Delta(z)))$ for a periodic impulsive guard point. -/
lemma IsPeriodicImpulsiveGuardPt.exists_eq {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {Δ : X → X} {z : X}
    (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) : ∃ t : ℝ, h (φ t (Δ z)) = c := hz.2.2.2.1

/-- The post-reset state $\Delta(z)$ of a periodic impulsive guard point satisfies
`HasStrictCrossing`. -/
lemma IsPeriodicImpulsiveGuardPt.hasStrictCrossing_reset {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ}
    {Δ : X → X} {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) :
    HasStrictCrossing φ h c (Δ z) := ⟨hz.strictAnti, hz.exists_eq⟩

/-- Every periodic impulsive guard point is a fixed point of `hybridPoincareMap`. -/
lemma IsPeriodicImpulsiveGuardPt.isFixedPt {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {Δ : X → X} {z : X}
    (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) : IsFixedPt (hybridPoincareMap φ h c Δ) z :=
  hz.2.2.2.2

end Definitions

/-! ### Continuity of crossing times, impact maps, and hybrid Poincaré maps -/

section Continuity

variable {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {U S : Set X}
  {Δ : X → X}

/-- General subset continuity of `Flow.levelCrossingTime`: if for every fixed $u \in \mathbb{R}$ the
evaluation $x \mapsto h(\phi_u(x))$ is continuous on $U$, and for every $x \in U$ the orbit map
$t \mapsto h(\phi_t(x))$ is strictly decreasing and attains $c$, then `Flow.levelCrossingTime φ h c`
is continuous on $U$. -/
theorem continuousOn_levelCrossingTime_of_continuousOn
    (hcont : ∀ u : ℝ, ContinuousOn (fun x ↦ h (φ u x)) U)
    (hanti : ∀ x ∈ U, StrictAnti fun t ↦ h (φ t x))
    (hex : ∀ x ∈ U, ∃ t : ℝ, h (φ t x) = c) :
    ContinuousOn (Flow.levelCrossingTime φ h c) U := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro x
  have hvalue (u : ℝ) : Continuous fun y : U ↦ h (φ u y.1) :=
    continuousOn_iff_continuous_domRestrict.mp (hcont u)
  have ht (y : U) : h (φ (Flow.levelCrossingTime φ h c y.1) y.1) = c :=
    Flow.apply_flow_levelCrossingTime (hex y.1 y.2)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hval : c < h (φ a x.1) := ht x ▸ hanti x.1 x.2 ha
    filter_upwards [(hvalue a).continuousAt.eventually (eventually_gt_nhds hval)] with y hy
    by_contra hle
    exact ((hanti y.1 y.2).antitone (not_lt.1 hle)).trans_eq (ht y) |>.not_gt hy
  · have hval : h (φ b x.1) < c := ht x ▸ hanti x.1 x.2 hb
    filter_upwards [(hvalue b).continuousAt.eventually (eventually_lt_nhds hval)] with y hy
    by_contra hle
    exact (ht y).symm.trans_le ((hanti y.1 y.2).antitone (not_lt.1 hle)) |>.not_gt hy

/-- Continuity of `Flow.levelCrossingTime φ h c` on any subset $U \subseteq X$ along whose orbits a
continuous guard functional $h : X \to \mathbb{R}$ is strictly decreasing and attains $c$. -/
theorem continuousOn_levelCrossingTime_of_strictAnti (hh : Continuous h)
    (hanti : ∀ x ∈ U, StrictAnti fun t ↦ h (φ t x))
    (hex : ∀ x ∈ U, ∃ t : ℝ, h (φ t x) = c) :
    ContinuousOn (Flow.levelCrossingTime φ h c) U :=
  continuousOn_levelCrossingTime_of_continuousOn
    (fun _ ↦ (hh.comp (φ.continuous continuous_const continuous_id)).continuousOn) hanti hex

/-- Continuity of the first-crossing impact map $\pi_{h, c}$ on any subset $U \subseteq X$ along
whose orbits a continuous guard functional $h : X \to \mathbb{R}$ is strictly decreasing and attains
$c$. -/
theorem continuousOn_impactMap (hh : Continuous h)
    (hanti : ∀ x ∈ U, StrictAnti fun t ↦ h (φ t x))
    (hex : ∀ x ∈ U, ∃ t : ℝ, h (φ t x) = c) :
    ContinuousOn (impactMap φ h c) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hT : Continuous (U.domRestrict (Flow.levelCrossingTime φ h c)) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_levelCrossingTime_of_strictAnti hh hanti hex)
  exact φ.continuous hT continuous_subtype_val

/-- Continuity of the post-impact reset map $R_\Delta = \Delta \circ \pi_{h, c}$ on $U$ when
$\Delta$ is continuous on $\pi_{h, c}(U)$. -/
theorem continuousOn_postImpactResetMap (hh : Continuous h)
    (hanti : ∀ x ∈ U, StrictAnti fun t ↦ h (φ t x))
    (hex : ∀ x ∈ U, ∃ t : ℝ, h (φ t x) = c)
    (hΔ : ContinuousOn Δ (impactMap φ h c '' U)) :
    ContinuousOn (postImpactResetMap φ h c Δ) U :=
  hΔ.comp (continuousOn_impactMap hh hanti hex) (mapsTo_image (impactMap φ h c) U)

/-- Continuity of the hybrid Poincaré return map $P_\Delta = \pi_{h, c} \circ \Delta$ on a subset
$S \subseteq X$ whenever $\Delta$ is continuous on $S$ and maps $S$ into a strict-crossing subset
$U$. -/
theorem continuousOn_hybridPoincareMap (hh : Continuous h)
    (hanti : ∀ x ∈ U, StrictAnti fun t ↦ h (φ t x))
    (hex : ∀ x ∈ U, ∃ t : ℝ, h (φ t x) = c)
    (hΔ : ContinuousOn Δ S) (hSU : MapsTo Δ S U) :
    ContinuousOn (hybridPoincareMap φ h c Δ) S :=
  (continuousOn_impactMap hh hanti hex).comp hΔ hSU

end Continuity

/-! ### Semiconjugacy and periodic impulsive orbit correspondence -/

section SemiconjugacyAndPeriodicity

variable {X : Type*} [TopologicalSpace X]

/-- Exact intertwining semiconjugacy $R_\Delta \circ \Delta = \Delta \circ P_\Delta$ between the
post-impact reset map and the pre-reset hybrid Poincaré map via $\Delta$. -/
theorem postImpactResetMap_comp_reset (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) :
    postImpactResetMap φ h c Δ ∘ Δ = Δ ∘ hybridPoincareMap φ h c Δ := rfl

/-- Pointwise semiconjugacy $R_\Delta(\Delta(z)) = \Delta(P_\Delta(z))$. -/
lemma postImpactResetMap_apply_reset (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) (z : X) :
    postImpactResetMap φ h c Δ (Δ z) = Δ (hybridPoincareMap φ h c Δ z) := rfl

/-- Exact intertwining semiconjugacy $P_\Delta \circ \pi_{h, c} = \pi_{h, c} \circ R_\Delta$ between
the hybrid Poincaré map and the post-impact reset map via $\pi_{h, c}$. -/
theorem hybridPoincareMap_comp_impactMap (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) :
    hybridPoincareMap φ h c Δ ∘ impactMap φ h c = impactMap φ h c ∘ postImpactResetMap φ h c Δ :=
  rfl

/-- Pointwise semiconjugacy $P_\Delta(\pi_{h, c}(x)) = \pi_{h, c}(R_\Delta(x))$. -/
lemma hybridPoincareMap_apply_impactMap (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X) (x : X) :
    hybridPoincareMap φ h c Δ (impactMap φ h c x) =
      impactMap φ h c (postImpactResetMap φ h c Δ x) := rfl

/-- Iterated intertwining semiconjugacy $R_\Delta^{[k]} \circ \Delta = \Delta \circ P_\Delta^{[k]}$
for all $k \in \mathbb{N}$. -/
theorem iterate_postImpactResetMap_comp_reset (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X)
    (k : ℕ) : (postImpactResetMap φ h c Δ)^[k] ∘ Δ = Δ ∘ (hybridPoincareMap φ h c Δ)^[k] := by
  have hsc : Semiconj Δ (hybridPoincareMap φ h c Δ) (postImpactResetMap φ h c Δ) := fun _ ↦ rfl
  exact funext fun z ↦ (hsc.iterate_right k z).symm

/-- Pointwise iterated semiconjugacy $R_\Delta^{[k]}(\Delta(z)) = \Delta(P_\Delta^{[k]}(z))$. -/
lemma iterate_postImpactResetMap_apply_reset (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X)
    (k : ℕ) (z : X) :
    (postImpactResetMap φ h c Δ)^[k] (Δ z) = Δ ((hybridPoincareMap φ h c Δ)^[k] z) :=
  congrFun (iterate_postImpactResetMap_comp_reset φ h c Δ k) z

/-- Iterated intertwining semiconjugacy $P_\Delta^{[k]} \circ \pi_{h, c} = \pi_{h, c} \circ
R_\Delta^{[k]}$ for all $k \in \mathbb{N}$. -/
theorem iterate_hybridPoincareMap_comp_impactMap (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X)
    (k : ℕ) :
    (hybridPoincareMap φ h c Δ)^[k] ∘ impactMap φ h c =
      impactMap φ h c ∘ (postImpactResetMap φ h c Δ)^[k] := by
  have hsc : Semiconj (impactMap φ h c) (postImpactResetMap φ h c Δ)
      (hybridPoincareMap φ h c Δ) := fun _ ↦ rfl
  exact funext fun x ↦ (hsc.iterate_right k x).symm

/-- Pointwise iterated semiconjugacy
$P_\Delta^{[k]}(\pi_{h, c}(x)) = \pi_{h, c}(R_\Delta^{[k]}(x))$. -/
lemma iterate_hybridPoincareMap_apply_impactMap (φ : Flow ℝ X) (h : X → ℝ) (c : ℝ) (Δ : X → X)
    (k : ℕ) (x : X) :
    (hybridPoincareMap φ h c Δ)^[k] (impactMap φ h c x) =
      impactMap φ h c ((postImpactResetMap φ h c Δ)^[k] x) :=
  congrFun (iterate_hybridPoincareMap_comp_impactMap φ h c Δ k) x

/-- Fixed-point transfer from $P_\Delta$ to $R_\Delta$: if $P_\Delta(z) = z$, then
$R_\Delta(\Delta(z)) = \Delta(z)$. -/
theorem isFixedPt_postImpactResetMap_reset {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {Δ : X → X} {z : X}
    (hz : IsFixedPt (hybridPoincareMap φ h c Δ) z) :
    IsFixedPt (postImpactResetMap φ h c Δ) (Δ z) :=
  hz.map fun _ ↦ rfl

/-- Fixed-point transfer from $R_\Delta$ to $P_\Delta$: if $R_\Delta(w) = w$, then
$P_\Delta(\pi_{h, c}(w)) = \pi_{h, c}(w)$. -/
theorem isFixedPt_hybridPoincareMap_impactMap {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {Δ : X → X}
    {w : X} (hw : IsFixedPt (postImpactResetMap φ h c Δ) w) :
    IsFixedPt (hybridPoincareMap φ h c Δ) (impactMap φ h c w) :=
  hw.map fun _ ↦ rfl

/-- At the flight period $T = T_{h, c}(\Delta(z))$, the post-reset flow trajectory returns to $z$.
-/
theorem IsPeriodicImpulsiveGuardPt.flow_levelCrossingTime_reset {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ}
    {Δ : X → X} {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) :
    φ (Flow.levelCrossingTime φ h c (Δ z)) (Δ z) = z :=
  hz.isFixedPt

/-- At the flight period $T = T_{h, c}(\Delta(z))$, the post-reset flow trajectory hits level $c$.
-/
theorem IsPeriodicImpulsiveGuardPt.apply_flow_levelCrossingTime_reset {φ : Flow ℝ X} {h : X → ℝ}
    {c : ℝ} {Δ : X → X} {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) :
    h (φ (Flow.levelCrossingTime φ h c (Δ z)) (Δ z)) = c :=
  Flow.apply_flow_levelCrossingTime hz.exists_eq

/-- Strict superlevel confinement: for a periodic impulsive guard point $z$ with period
$T = T_{h, c}(\Delta(z)) > 0$, every $t \in [0, T)$ satisfies $h(\phi_t(\Delta(z))) > c$. -/
theorem IsPeriodicImpulsiveGuardPt.lt_apply_flow_of_mem_Ico {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ}
    {Δ : X → X} {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) {t : ℝ}
    (ht : t ∈ Ico 0 (Flow.levelCrossingTime φ h c (Δ z))) :
    c < h (φ t (Δ z)) :=
  hz.apply_flow_levelCrossingTime_reset ▸ hz.strictAnti ht.2

/-- Strict superlevel jump: for a periodic impulsive guard point $z$, the reset image $\Delta(z)$
lies strictly inside the superlevel region $\{h > c\}$. -/
theorem IsPeriodicImpulsiveGuardPt.lt_apply_reset {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {Δ : X → X}
    {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) : c < h (Δ z) := by
  simpa using hz.lt_apply_flow_of_mem_Ico ⟨le_rfl, hz.levelCrossingTime_pos⟩

/-- The periodic event schedule $\tau_j = j T$ ($j \in \mathbb{N}$) with constant inter-event period
$T \in \mathbb{R}$. -/
def periodicSchedule (T : ℝ) (j : ℕ) : ℝ := (j : ℝ) * T

@[simp, grind =] lemma periodicSchedule_apply (T : ℝ) (j : ℕ) :
    periodicSchedule T j = (j : ℝ) * T := rfl

lemma periodicSchedule_zero (T : ℝ) : periodicSchedule T 0 = 0 := by simp

lemma periodicSchedule_succ (T : ℝ) (j : ℕ) :
    periodicSchedule T (j + 1) = periodicSchedule T j + T := by simp [add_mul]

/-- Whenever $T \ge 0$, `periodicSchedule T` is an event schedule. -/
lemma isEventSchedule_periodicSchedule {T : ℝ} (hT : 0 ≤ T) :
    IsEventSchedule (periodicSchedule T) := by
  rw [isEventSchedule_iff]
  refine ⟨periodicSchedule_zero T, fun i j hij ↦ ?_⟩
  simp only [periodicSchedule_apply]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT

/-- Whenever $T > 0$, `periodicSchedule T` has uniform dwell time $T$. -/
lemma hasDwellTime_periodicSchedule {T : ℝ} (hT : 0 < T) :
    HasDwellTime (periodicSchedule T) T := by
  rw [hasDwellTime_iff]
  refine ⟨isEventSchedule_periodicSchedule hT.le, hT, fun j ↦ ?_⟩
  rw [periodicSchedule_succ, add_sub_cancel_left]

/-- For a periodic impulsive guard point $z$, the periodic schedule with period
$T = T_{h, c}(\Delta(z))$ is an event schedule. -/
theorem IsPeriodicImpulsiveGuardPt.isEventSchedule_periodicSchedule {φ : Flow ℝ X} {h : X → ℝ}
    {c : ℝ} {Δ : X → X} {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) :
    IsEventSchedule (periodicSchedule (Flow.levelCrossingTime φ h c (Δ z))) :=
  Dynamics.isEventSchedule_periodicSchedule hz.levelCrossingTime_pos.le

/-- For a periodic impulsive guard point $z$, the periodic schedule with period
$T = T_{h, c}(\Delta(z)) > 0$ has uniform dwell time $T$. -/
theorem IsPeriodicImpulsiveGuardPt.hasDwellTime_periodicSchedule {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ}
    {Δ : X → X} {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) :
    HasDwellTime (periodicSchedule (Flow.levelCrossingTime φ h c (Δ z)))
      (Flow.levelCrossingTime φ h c (Δ z)) :=
  Dynamics.hasDwellTime_periodicSchedule hz.levelCrossingTime_pos

/-- For a periodic impulsive guard point $z$, the hybrid time domain generated by its periodic
schedule is complete. -/
theorem IsPeriodicImpulsiveGuardPt.isCompleteHybridTimeDomain_periodicSchedule {φ : Flow ℝ X}
    {h : X → ℝ} {c : ℝ} {Δ : X → X} {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) :
    IsCompleteHybridTimeDomain
      (eventTimeDomain (periodicSchedule (Flow.levelCrossingTime φ h c (Δ z)))) :=
  hz.isEventSchedule_periodicSchedule.isCompleteHybridTimeDomain_eventTimeDomain

/-- For a periodic impulsive guard point $z$, its periodic event schedule diverges to $+\infty$. -/
theorem IsPeriodicImpulsiveGuardPt.tendsto_periodicSchedule_atTop {φ : Flow ℝ X} {h : X → ℝ}
    {c : ℝ} {Δ : X → X} {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) :
    Tendsto (periodicSchedule (Flow.levelCrossingTime φ h c (Δ z))) atTop atTop :=
  hz.hasDwellTime_periodicSchedule.tendsto_atTop

/-- For a periodic impulsive guard point $z$, its periodic event schedule is non-Zeno. -/
theorem IsPeriodicImpulsiveGuardPt.not_isZenoSchedule_periodicSchedule {φ : Flow ℝ X} {h : X → ℝ}
    {c : ℝ} {Δ : X → X} {z : X} (hz : IsPeriodicImpulsiveGuardPt φ h c Δ z) :
    ¬ IsZenoSchedule (periodicSchedule (Flow.levelCrossingTime φ h c (Δ z))) :=
  hz.hasDwellTime_periodicSchedule.not_isZenoSchedule

end SemiconjugacyAndPeriodicity

end

/-! ### Banach contraction stability of hybrid limit cycles -/

public section

section ContractionHelper

variable {X : Type*} [MetricSpace X] {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ} {Δ : X → X}
  {S : Set X} {K : ℝ≥0}

private lemma contractingWith_restrict_hybridPoincareMap
    (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) :
    ContractingWith K (hmaps.restrict (hybridPoincareMap φ h c Δ) S S) :=
  ⟨hK, hlip.mapsToRestrict hmaps⟩

end ContractionHelper

section ContractionLimitCycle

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : Flow ℝ X} {h : X → ℝ} {c : ℝ}
  {Δ : X → X} {S U : Set X} {K : ℝ≥0}

/-- The unique fixed point $z^* \in S$ of a $K$-contractive hybrid Poincaré return map $P_\Delta$
on a nonempty closed forward-invariant subset $S \subseteq X$ of a complete metric space. -/
noncomputable def limitCycleGuardPt (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) : X :=
  ContractingWith.efixedPoint' (hybridPoincareMap φ h c Δ) hS_closed.isComplete hmaps
    (contractingWith_restrict_hybridPoincareMap hmaps hlip hK) hS_ne.some hS_ne.some_mem
    (edist_ne_top _ _)

/-- `limitCycleGuardPt` belongs to $S$. -/
theorem limitCycleGuardPt_mem (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) :
    limitCycleGuardPt hS_ne hS_closed hmaps hlip hK ∈ S :=
  ContractingWith.efixedPoint_mem' hS_closed.isComplete hmaps
    (contractingWith_restrict_hybridPoincareMap hmaps hlip hK) hS_ne.some_mem (edist_ne_top _ _)

/-- `limitCycleGuardPt` is a fixed point of `hybridPoincareMap`. -/
@[simp high]
theorem hybridPoincareMap_limitCycleGuardPt (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) :
    hybridPoincareMap φ h c Δ (limitCycleGuardPt hS_ne hS_closed hmaps hlip hK) =
      limitCycleGuardPt hS_ne hS_closed hmaps hlip hK :=
  ContractingWith.efixedPoint_isFixedPt' hS_closed.isComplete hmaps
    (contractingWith_restrict_hybridPoincareMap hmaps hlip hK) hS_ne.some_mem (edist_ne_top _ _)

/-- Whenever $S \subseteq \{x \in X \mid h(x) = c\}$, `limitCycleGuardPt` lies on the guard
$\{h = c\}$. -/
theorem apply_limitCycleGuardPt (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_guard : S ⊆ {x : X | h x = c}) (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) :
    h (limitCycleGuardPt hS_ne hS_closed hmaps hlip hK) = c :=
  hS_guard (limitCycleGuardPt_mem hS_ne hS_closed hmaps hlip hK)

/-- Uniqueness of `limitCycleGuardPt` among fixed points of `hybridPoincareMap` in $S$. -/
theorem eq_limitCycleGuardPt_of_isFixedPt (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) {z : X} (hzS : z ∈ S)
    (hz : hybridPoincareMap φ h c Δ z = z) :
    z = limitCycleGuardPt hS_ne hS_closed hmaps hlip hK := by
  have hcontr := contractingWith_restrict_hybridPoincareMap hmaps hlip hK
  have hfix₁ : IsFixedPt (hmaps.restrict (hybridPoincareMap φ h c Δ) S S) ⟨z, hzS⟩ :=
    Subtype.ext hz
  have hfix₂ : IsFixedPt (hmaps.restrict (hybridPoincareMap φ h c Δ) S S)
      ⟨limitCycleGuardPt hS_ne hS_closed hmaps hlip hK,
        limitCycleGuardPt_mem hS_ne hS_closed hmaps hlip hK⟩ :=
    Subtype.ext (hybridPoincareMap_limitCycleGuardPt hS_ne hS_closed hmaps hlip hK)
  exact congrArg Subtype.val (hcontr.fixedPoint_unique' hfix₁ hfix₂)

/-- Geometric contraction bound $d(P_\Delta^{[j]}(z_0), z^*) \le K^j d(z_0, z^*)$ for every initial
guard state $z_0 \in S$ and jump count $j \in \mathbb{N}$. -/
theorem dist_iterate_hybridPoincareMap_limitCycleGuardPt_le (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) {z₀ : X} (hz₀ : z₀ ∈ S)
    (j : ℕ) :
    dist ((hybridPoincareMap φ h c Δ)^[j] z₀)
        (limitCycleGuardPt hS_ne hS_closed hmaps hlip hK) ≤
      (K : ℝ) ^ j * dist z₀ (limitCycleGuardPt hS_ne hS_closed hmaps hlip hK) := by
  set z_star := limitCycleGuardPt hS_ne hS_closed hmaps hlip hK
  have hz_mem : z_star ∈ S := limitCycleGuardPt_mem hS_ne hS_closed hmaps hlip hK
  have hz_fix : hybridPoincareMap φ h c Δ z_star = z_star :=
    hybridPoincareMap_limitCycleGuardPt hS_ne hS_closed hmaps hlip hK
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    calc
      dist (hybridPoincareMap φ h c Δ ((hybridPoincareMap φ h c Δ)^[k] z₀)) z_star
        = dist (hybridPoincareMap φ h c Δ ((hybridPoincareMap φ h c Δ)^[k] z₀))
            (hybridPoincareMap φ h c Δ z_star) := by rw [hz_fix]
      _ ≤ (K : ℝ) * dist ((hybridPoincareMap φ h c Δ)^[k] z₀) z_star :=
            hlip.dist_le_mul _ ((hmaps.iterate k) hz₀) _ hz_mem
      _ ≤ (K : ℝ) * ((K : ℝ) ^ k * dist z₀ z_star) :=
            mul_le_mul_of_nonneg_left ih K.coe_nonneg

/-- Convergence $\lim_{j \to \infty} P_\Delta^{[j]}(z_0) = z^*$ of hybrid Poincaré iterates from any
initial state $z_0 \in S$. -/
theorem tendsto_iterate_hybridPoincareMap_limitCycleGuardPt (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) {z₀ : X} (hz₀ : z₀ ∈ S) :
    Tendsto (fun j ↦ (hybridPoincareMap φ h c Δ)^[j] z₀) atTop
      (nhds (limitCycleGuardPt hS_ne hS_closed hmaps hlip hK)) := by
  have hcontr := contractingWith_restrict_hybridPoincareMap hmaps hlip hK
  have hfin : edist z₀ (hybridPoincareMap φ h c Δ z₀) ≠ ⊤ := edist_ne_top _ _
  have hmem : ContractingWith.efixedPoint' (hybridPoincareMap φ h c Δ) hS_closed.isComplete
      hmaps hcontr z₀ hz₀ hfin ∈ S :=
    ContractingWith.efixedPoint_mem' hS_closed.isComplete hmaps hcontr hz₀ hfin
  have hfix : IsFixedPt (hybridPoincareMap φ h c Δ)
      (ContractingWith.efixedPoint' (hybridPoincareMap φ h c Δ) hS_closed.isComplete
        hmaps hcontr z₀ hz₀ hfin) :=
    ContractingWith.efixedPoint_isFixedPt' hS_closed.isComplete hmaps hcontr hz₀ hfin
  have heq := eq_limitCycleGuardPt_of_isFixedPt hS_ne hS_closed hmaps hlip hK hmem hfix
  exact heq ▸ ContractingWith.tendsto_iterate_efixedPoint' hS_closed.isComplete hmaps hcontr
    hz₀ hfin

/-- Existence and uniqueness of a fixed point $z^* \in S$ of a $K$-contractive hybrid Poincaré
return map $P_\Delta$ ($K < 1$) on a nonempty closed forward-invariant subset $S \subseteq X$ of a
complete metric space. -/
theorem existsUnique_fixedPt_hybridPoincareMap (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) :
    ∃! z_star : X, z_star ∈ S ∧ hybridPoincareMap φ h c Δ z_star = z_star := by
  refine ⟨limitCycleGuardPt hS_ne hS_closed hmaps hlip hK,
    ⟨limitCycleGuardPt_mem hS_ne hS_closed hmaps hlip hK,
      hybridPoincareMap_limitCycleGuardPt hS_ne hS_closed hmaps hlip hK⟩, ?_⟩
  rintro z ⟨hzS, hz_fix⟩
  exact eq_limitCycleGuardPt_of_isFixedPt hS_ne hS_closed hmaps hlip hK hzS hz_fix

/-- Banach contraction stability of hybrid limit cycles: if $S \subseteq \{x \in X \mid h(x) = c\}$
is nonempty, closed, and forward-invariant under $P_\Delta$, and $P_\Delta$ is $K$-Lipschitz on $S$
with $K < 1$, then there exists a fixed point $z^* \in S$ of $P_\Delta$ on the guard $\{h = c\}$,
unique among all fixed points of $P_\Delta$ in $S$, towards which all iterates $P_\Delta^{[j]}(z_0)$
($z_0 \in S$) converge geometrically. -/
theorem exists_fixedPt_hybridPoincareMap_tendsto (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_guard : S ⊆ {x : X | h x = c}) (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) :
    ∃ z_star ∈ S, hybridPoincareMap φ h c Δ z_star = z_star ∧ h z_star = c ∧
      (∀ z ∈ S, hybridPoincareMap φ h c Δ z = z → z = z_star) ∧
      ∀ z₀ ∈ S,
        (∀ j : ℕ, dist ((hybridPoincareMap φ h c Δ)^[j] z₀) z_star ≤
          (K : ℝ) ^ j * dist z₀ z_star) ∧
        Tendsto (fun j ↦ (hybridPoincareMap φ h c Δ)^[j] z₀) atTop (nhds z_star) :=
  ⟨limitCycleGuardPt hS_ne hS_closed hmaps hlip hK,
    limitCycleGuardPt_mem hS_ne hS_closed hmaps hlip hK,
    hybridPoincareMap_limitCycleGuardPt hS_ne hS_closed hmaps hlip hK,
    apply_limitCycleGuardPt hS_ne hS_closed hS_guard hmaps hlip hK,
    fun _ hzS hz ↦ eq_limitCycleGuardPt_of_isFixedPt hS_ne hS_closed hmaps hlip hK hzS hz,
    fun _ hz₀ ↦ ⟨dist_iterate_hybridPoincareMap_limitCycleGuardPt_le hS_ne hS_closed hmaps
      hlip hK hz₀,
      tendsto_iterate_hybridPoincareMap_limitCycleGuardPt hS_ne hS_closed hmaps hlip hK hz₀⟩⟩

/-- Convergence of inter-impact flight times
$\lim_{j \to \infty} T_{h, c}(\Delta(P_\Delta^{[j]}(z_0))) = T_{h, c}(\Delta(z^*))$ along
converging hybrid Poincaré iterates when $h$ is continuous, $\Delta$ is continuous on $S$, and
$\Delta(S) \subseteq U$ for a strict-crossing subset $U$. -/
theorem tendsto_levelCrossingTime_iterate_hybridPoincareMap (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hmaps : MapsTo (hybridPoincareMap φ h c Δ) S S)
    (hlip : LipschitzOnWith K (hybridPoincareMap φ h c Δ) S) (hK : K < 1) (hh : Continuous h)
    (hanti : ∀ x ∈ U, StrictAnti fun t ↦ h (φ t x))
    (hex : ∀ x ∈ U, ∃ t : ℝ, h (φ t x) = c)
    (hΔ : ContinuousOn Δ S) (hSU : MapsTo Δ S U) {z₀ : X} (hz₀ : z₀ ∈ S) :
    Tendsto (fun j ↦ Flow.levelCrossingTime φ h c (Δ ((hybridPoincareMap φ h c Δ)^[j] z₀))) atTop
      (nhds (Flow.levelCrossingTime φ h c
        (Δ (limitCycleGuardPt hS_ne hS_closed hmaps hlip hK)))) := by
  have hTΔ : ContinuousOn (fun z ↦ Flow.levelCrossingTime φ h c (Δ z)) S :=
    (continuousOn_levelCrossingTime_of_strictAnti hh hanti hex).comp hΔ hSU
  have hwithin : Tendsto (fun j ↦ (hybridPoincareMap φ h c Δ)^[j] z₀) atTop
      (nhdsWithin (limitCycleGuardPt hS_ne hS_closed hmaps hlip hK) S) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_iterate_hybridPoincareMap_limitCycleGuardPt hS_ne hS_closed hmaps hlip hK hz₀)
      (Eventually.of_forall fun j ↦ (hmaps.iterate j) hz₀)
  exact (hTΔ.continuousWithinAt (limitCycleGuardPt_mem hS_ne hS_closed hmaps hlip hK)).tendsto.comp
    hwithin

end ContractionLimitCycle

end

/-! ### Affine integrate-and-fire relaxation oscillator and non-vacuity witnesses -/

@[expose] public section

section IntegrateAndFire

/-- The continuous unit-drift flow $\phi_t(x) = x - t$ on $\mathbb{R}$. -/
def unitDriftFlow : Flow ℝ ℝ where
  toFun t x := x - t
  cont' := continuous_snd.sub continuous_fst
  map_add' t₁ t₂ x := by ring
  map_zero' x := sub_zero x

@[simp, grind =] lemma unitDriftFlow_apply (t x : ℝ) : unitDriftFlow t x = x - t := rfl

/-- The affine integrate-and-fire reset map $\Delta(x) = 1 + \frac{1}{2} x$ on $\mathbb{R}$. -/
noncomputable def integrateAndFireReset (x : ℝ) : ℝ := 1 + (1 / 2 : ℝ) * x

@[simp, grind =] lemma integrateAndFireReset_apply (x : ℝ) :
    integrateAndFireReset x = 1 + (1 / 2 : ℝ) * x := rfl

/-- Every $x \in \mathbb{R}$ satisfies `HasStrictCrossing` for `(unitDriftFlow, id, 0)`. -/
theorem hasStrictCrossing_unitDriftFlow (x : ℝ) : HasStrictCrossing unitDriftFlow id 0 x :=
  ⟨fun _ _ hab ↦ sub_lt_sub_left hab x, ⟨x, sub_self x⟩⟩

/-- Negative `[Nontrivial]` witness on $\mathbb{R}$: a constant guard functional fails
`HasStrictCrossing`. -/
theorem not_hasStrictCrossing_const (a c x : ℝ) :
    ¬ HasStrictCrossing unitDriftFlow (fun _ ↦ a) c x := by
  intro hx
  exact lt_irrefl a (hx.strictAnti zero_lt_one)

/-- Exact level-crossing time $T_{\mathrm{id}, 0}(x) = x$ for `unitDriftFlow`. -/
@[simp] theorem levelCrossingTime_unitDriftFlow (x : ℝ) :
    Flow.levelCrossingTime unitDriftFlow id 0 x = x := by
  have hx := hasStrictCrossing_unitDriftFlow x
  exact ((Flow.eq_levelCrossingTime_iff hx.strictAnti hx.exists_eq).mpr (sub_self x)).symm

/-- Constant first-crossing impact point $\pi_{\mathrm{id}, 0}(x) = 0$ for `unitDriftFlow`. -/
theorem impactMap_unitDriftFlow (x : ℝ) : impactMap unitDriftFlow id 0 x = 0 := by simp

/-- Constant post-impact reset $R_\Delta(x) = 1$ for the affine integrate-and-fire oscillator. -/
theorem postImpactResetMap_unitDriftFlow (x : ℝ) :
    postImpactResetMap unitDriftFlow id 0 integrateAndFireReset x = 1 := by simp

/-- Constant contractive hybrid Poincaré return map $P_\Delta(z) = 0$ for the affine
integrate-and-fire oscillator. -/
theorem hybridPoincareMap_unitDriftFlow (z : ℝ) :
    hybridPoincareMap unitDriftFlow id 0 integrateAndFireReset z = 0 := by simp

/-- The hybrid Poincaré return map of the affine integrate-and-fire oscillator is $0$-Lipschitz on
$\mathbb{R}$. -/
theorem lipschitzWith_zero_hybridPoincareMap_unitDriftFlow :
    LipschitzWith 0 (hybridPoincareMap unitDriftFlow id 0 integrateAndFireReset) := by
  have heq : hybridPoincareMap unitDriftFlow id 0 integrateAndFireReset = fun _ ↦ (0 : ℝ) :=
    funext hybridPoincareMap_unitDriftFlow
  rw [heq]
  exact LipschitzWith.const 0

/-- Characterization of periodic impulsive guard points for the affine integrate-and-fire
oscillator: $z \in \mathbb{R}$ is a periodic impulsive guard point if and only if $z = 0$. -/
theorem isPeriodicImpulsiveGuardPt_unitDriftFlow_iff {z : ℝ} :
    IsPeriodicImpulsiveGuardPt unitDriftFlow id 0 integrateAndFireReset z ↔ z = 0 := by
  rw [isPeriodicImpulsiveGuardPt_iff]
  constructor
  · rintro ⟨hz, _, _, _, _⟩
    exact hz
  · rintro rfl
    have hx := hasStrictCrossing_unitDriftFlow (integrateAndFireReset 0)
    refine ⟨rfl, ?_, hx.strictAnti, hx.exists_eq, hybridPoincareMap_unitDriftFlow 0⟩
    rw [levelCrossingTime_unitDriftFlow, integrateAndFireReset_apply]
    norm_num

/-- Positive `[Nontrivial]` witness on $\mathbb{R}$: $0$ is a periodic impulsive guard point for the
affine integrate-and-fire oscillator (with period $1$). -/
theorem isPeriodicImpulsiveGuardPt_unitDriftFlow_zero :
    IsPeriodicImpulsiveGuardPt unitDriftFlow id 0 integrateAndFireReset 0 :=
  isPeriodicImpulsiveGuardPt_unitDriftFlow_iff.mpr rfl

/-- Exact period $T_{\mathrm{id}, 0}(\Delta(0)) = 1$ of the affine integrate-and-fire relaxation
oscillator at $z^* = 0$. -/
theorem levelCrossingTime_integrateAndFireReset_zero :
    Flow.levelCrossingTime unitDriftFlow id 0 (integrateAndFireReset 0) = 1 := by simp

/-- Negative `[Nontrivial]` witness on $\mathbb{R}$: $1$ is not a periodic impulsive guard point for
the affine integrate-and-fire oscillator. -/
theorem not_isPeriodicImpulsiveGuardPt_unitDriftFlow_one :
    ¬ IsPeriodicImpulsiveGuardPt unitDriftFlow id 0 integrateAndFireReset 1 := by
  rw [isPeriodicImpulsiveGuardPt_unitDriftFlow_iff]
  exact one_ne_zero

end IntegrateAndFire

end

end Dynamics
