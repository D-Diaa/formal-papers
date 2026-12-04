module

public import PaperLib.Topology.Algebra.Group.UniversalBohrCompactification
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Universal Bohr Almost-Periodic Functions and `C₀` Group Interoperability

Bridges `UniversalBohrCompactification` (`AddUniversalBohrCompactification`), discrete group
wrappers (`TopologicalGroup.DiscreteGroup` / `TopologicalAddGroup.DiscreteAddGroup`), and spaces
of continuous functions vanishing at infinity `C₀(G, E)`.

## Main declarations

* `discreteGroupPullback`, `discreteGroupHomeomorph`, `discreteGroupC0Equiv`,
  `discreteGroup_equiv_continuousPullback` (and additive counterparts): pullback along
  `DiscreteGroup.equiv G` on `C(G, E)` and isometric bijection on `C₀` for discrete `G`.
* `leftTranslateCLIE`, `rightTranslateCLIE`, `continuous_leftTranslate`,
  `continuous_rightTranslate`, `continuous_uncurry_leftTranslate`,
  `continuous_uncurry_rightTranslate` (and additive counterparts): strong and joint continuity
  of left/right translations on `C₀(G, E)` for arbitrary topological groups `G`.
* `compactGroup_c0_eq_allContinuous`, `compactGroupC0Equiv` (and additive counterparts): collapse
  `C₀(G, E) = C(G, E)` for compact topological groups, commuting with translations and matching
  `ContinuousMap.liftZeroAtInftyStarAlgEquiv`.
* `IsBohrAlmostPeriodic`, `bohrPullbackLinearIsometry`, `IsLeftSyndeticAlmostPeriodic`,
  `IsBohrAlmostPeriodic.isLeftSyndeticAlmostPeriodic`, `bohrPeriodic_inter_c0_eq_zero_noncompact`,
  `bohrPeriodic_inter_c0_eq_zero_discreteGroup`, `isBohrAlmostPeriodic_iff_continuous_of_compact`
  (and additive counterparts): Bohr almost-periodicity, syndeticity, `AP(G) ∩ C₀(G, E) = {0}` on
  noncompact groups (including infinite discrete groups), compact Hausdorff collapse
  `AP(G) = C(G) = C₀(G)`, and concrete examples on `Circle`,
  `TopologicalGroup.DiscreteGroup (Multiplicative ℤ)`, and `ℤ`.
-/

public section

noncomputable section

universe u v w

open Filter Function Set Topology PaperLib

open scoped ZeroAtInfty BoundedContinuousFunction

namespace Topology.ZeroAtInftyStoneCechInterop

/-! ### Section 1: Discrete Group Pullback and `C₀` Interoperability -/

section DiscretePullback

private def discreteGroupIncl (G : Type*) [TopologicalSpace G] :
    C(TopologicalGroup.DiscreteGroup G, G) :=
  ⟨TopologicalGroup.DiscreteGroup.equiv G, continuous_of_discreteTopology⟩

private def discreteAddGroupIncl (G : Type*) [TopologicalSpace G] :
    C(TopologicalAddGroup.DiscreteAddGroup G, G) :=
  ⟨TopologicalAddGroup.DiscreteAddGroup.equiv G, continuous_of_discreteTopology⟩

section PullbackCore

variable (G E : Type*) [TopologicalSpace G] [TopologicalSpace E]

/-- Pullback of continuous functions `C(G, E)` along `DiscreteGroup.equiv G`. -/
def discreteGroupPullback : C(G, E) → C(TopologicalGroup.DiscreteGroup G, E) :=
  fun f ↦ f.comp (discreteGroupIncl G)

/-- Pullback of continuous functions `C(G, E)` along `DiscreteAddGroup.equiv G`. -/
def discreteAddGroupPullback : C(G, E) → C(TopologicalAddGroup.DiscreteAddGroup G, E) :=
  fun f ↦ f.comp (discreteAddGroupIncl G)

theorem discreteGroupPullback_def (f : C(G, E)) :
    discreteGroupPullback G E f =
      f.comp ⟨TopologicalGroup.DiscreteGroup.equiv G, continuous_of_discreteTopology⟩ := by rfl

theorem discreteAddGroupPullback_def (f : C(G, E)) :
    discreteAddGroupPullback G E f =
      f.comp ⟨TopologicalAddGroup.DiscreteAddGroup.equiv G,
        continuous_of_discreteTopology⟩ := by rfl

@[simp]
theorem discreteGroupPullback_apply (f : C(G, E)) (x : TopologicalGroup.DiscreteGroup G) :
    discreteGroupPullback G E f x = f (TopologicalGroup.DiscreteGroup.equiv G x) := by rfl

@[simp]
theorem discreteAddGroupPullback_apply (f : C(G, E)) (x : TopologicalAddGroup.DiscreteAddGroup G) :
    discreteAddGroupPullback G E f x = f (TopologicalAddGroup.DiscreteAddGroup.equiv G x) := by rfl

theorem continuous_discreteGroupPullback : Continuous (discreteGroupPullback G E) :=
  ContinuousMap.continuous_precomp (discreteGroupIncl G)

theorem continuous_discreteAddGroupPullback : Continuous (discreteAddGroupPullback G E) :=
  ContinuousMap.continuous_precomp (discreteAddGroupIncl G)

theorem injective_discreteGroupPullback : Function.Injective (discreteGroupPullback G E) :=
  fun _ _ h ↦ (ContinuousMap.cancel_right (TopologicalGroup.DiscreteGroup.equiv G).surjective).mp h

theorem injective_discreteAddGroupPullback : Function.Injective (discreteAddGroupPullback G E) :=
  fun _ _ h ↦
    (ContinuousMap.cancel_right (TopologicalAddGroup.DiscreteAddGroup.equiv G).surjective).mp h

/-- Pullback along `TopologicalGroup.DiscreteGroup.equiv G` is continuous and injective on
`C(G, E)` for any topological space `G`. -/
theorem discreteGroup_equiv_continuousPullback :
    Continuous (discreteGroupPullback G E) ∧ Function.Injective (discreteGroupPullback G E) :=
  ⟨continuous_discreteGroupPullback G E, injective_discreteGroupPullback G E⟩

/-- Pullback along `TopologicalAddGroup.DiscreteAddGroup.equiv G` is continuous and injective on
`C(G, E)` for any topological space `G`. -/
theorem discreteAddGroup_equiv_continuousPullback :
    Continuous (discreteAddGroupPullback G E) ∧
      Function.Injective (discreteAddGroupPullback G E) :=
  ⟨continuous_discreteAddGroupPullback G E, injective_discreteAddGroupPullback G E⟩

end PullbackCore

/-- Functorial lift of a map `G → H` to discrete group wrappers. -/
def discreteGroupMap {G H : Type*} (φ : G → H) :
    C(TopologicalGroup.DiscreteGroup G, TopologicalGroup.DiscreteGroup H) :=
  ⟨fun x ↦ (TopologicalGroup.DiscreteGroup.equiv H).symm
      (φ (TopologicalGroup.DiscreteGroup.equiv G x)),
    continuous_of_discreteTopology⟩

/-- Functorial lift of a map `G → H` to discrete additive group wrappers. -/
def discreteAddGroupMap {G H : Type*} (φ : G → H) :
    C(TopologicalAddGroup.DiscreteAddGroup G, TopologicalAddGroup.DiscreteAddGroup H) :=
  ⟨fun x ↦ (TopologicalAddGroup.DiscreteAddGroup.equiv H).symm
      (φ (TopologicalAddGroup.DiscreteAddGroup.equiv G x)),
    continuous_of_discreteTopology⟩

@[simp] theorem discreteGroupMap_apply {G H : Type*} (φ : G → H)
    (x : TopologicalGroup.DiscreteGroup G) :
    discreteGroupMap φ x =
      (TopologicalGroup.DiscreteGroup.equiv H).symm
        (φ (TopologicalGroup.DiscreteGroup.equiv G x)) := by rfl

@[simp] theorem discreteAddGroupMap_apply {G H : Type*} (φ : G → H)
    (x : TopologicalAddGroup.DiscreteAddGroup G) :
    discreteAddGroupMap φ x =
      (TopologicalAddGroup.DiscreteAddGroup.equiv H).symm
        (φ (TopologicalAddGroup.DiscreteAddGroup.equiv G x)) := by rfl

theorem discreteGroupPullback_comp_left {G E F : Type*} [TopologicalSpace G]
    [TopologicalSpace E] [TopologicalSpace F] (h : C(E, F)) (f : C(G, E)) :
    discreteGroupPullback G F (h.comp f) = h.comp (discreteGroupPullback G E f) := by rfl

theorem discreteAddGroupPullback_comp_left {G E F : Type*} [TopologicalSpace G]
    [TopologicalSpace E] [TopologicalSpace F] (h : C(E, F)) (f : C(G, E)) :
    discreteAddGroupPullback G F (h.comp f) = h.comp (discreteAddGroupPullback G E f) := by rfl

theorem discreteGroupPullback_comp_right {G H E : Type*} [TopologicalSpace G]
    [TopologicalSpace H] [TopologicalSpace E] (f : C(H, E)) (φ : C(G, H)) :
    discreteGroupPullback G E (f.comp φ) =
      (discreteGroupPullback H E f).comp (discreteGroupMap φ) := ContinuousMap.ext fun _ ↦ rfl

theorem discreteAddGroupPullback_comp_right {G H E : Type*} [TopologicalSpace G]
    [TopologicalSpace H] [TopologicalSpace E] (f : C(H, E)) (φ : C(G, H)) :
    discreteAddGroupPullback G E (f.comp φ) =
      (discreteAddGroupPullback H E f).comp (discreteAddGroupMap φ) := ContinuousMap.ext fun _ ↦ rfl

theorem discreteGroupPullback_eq_comp_toHom {M E : Type*} [Monoid M] [TopologicalSpace M]
    [TopologicalSpace E] (f : C(M, E)) :
    discreteGroupPullback M E f =
      f.comp (TopologicalGroup.DiscreteGroup.toHom M :
        C(TopologicalGroup.DiscreteGroup M, M)) := by rfl

theorem discreteAddGroupPullback_eq_comp_toAddHom {M E : Type*} [AddMonoid M]
    [TopologicalSpace M] [TopologicalSpace E] (f : C(M, E)) :
    discreteAddGroupPullback M E f =
      f.comp (TopologicalAddGroup.DiscreteAddGroup.toAddHom M :
        C(TopologicalAddGroup.DiscreteAddGroup M, M)) := by rfl

section DiscreteHomeomorph

variable (G E : Type*) [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace E]

/-- Canonical homeomorphism `DiscreteGroup G ≃ₜ G` when `G` carries the discrete topology. -/
def discreteGroupHomeomorph : TopologicalGroup.DiscreteGroup G ≃ₜ G where
  toEquiv := TopologicalGroup.DiscreteGroup.equiv G
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Canonical homeomorphism `DiscreteAddGroup G ≃ₜ G` when `G` carries the discrete topology. -/
def discreteAddGroupHomeomorph : TopologicalAddGroup.DiscreteAddGroup G ≃ₜ G where
  toEquiv := TopologicalAddGroup.DiscreteAddGroup.equiv G
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp] theorem discreteGroupHomeomorph_apply (x : TopologicalGroup.DiscreteGroup G) :
    discreteGroupHomeomorph G x = TopologicalGroup.DiscreteGroup.equiv G x := by rfl

@[simp] theorem discreteGroupHomeomorph_symm_apply (g : G) :
    (discreteGroupHomeomorph G).symm g = (TopologicalGroup.DiscreteGroup.equiv G).symm g := by rfl

@[simp] theorem discreteAddGroupHomeomorph_apply (x : TopologicalAddGroup.DiscreteAddGroup G) :
    discreteAddGroupHomeomorph G x = TopologicalAddGroup.DiscreteAddGroup.equiv G x := by rfl

@[simp] theorem discreteAddGroupHomeomorph_symm_apply (g : G) :
    (discreteAddGroupHomeomorph G).symm g =
      (TopologicalAddGroup.DiscreteAddGroup.equiv G).symm g := by rfl

/-- Canonical homeomorphism `C(DiscreteGroup G, E) ≃ₜ C(G, E)` for discrete `G`. -/
def discreteGroupContinuousMapHomeomorph : C(TopologicalGroup.DiscreteGroup G, E) ≃ₜ C(G, E) :=
  Homeomorph.arrowCongr (discreteGroupHomeomorph G) (Homeomorph.refl E)

/-- Canonical homeomorphism `C(DiscreteAddGroup G, E) ≃ₜ C(G, E)` for discrete `G`. -/
def discreteAddGroupContinuousMapHomeomorph :
    C(TopologicalAddGroup.DiscreteAddGroup G, E) ≃ₜ C(G, E) :=
  Homeomorph.arrowCongr (discreteAddGroupHomeomorph G) (Homeomorph.refl E)

end DiscreteHomeomorph

section DiscreteC0

variable (R G E : Type*) [TopologicalSpace G] [DiscreteTopology G]
  [SeminormedAddCommGroup E] [Semiring R] [Module R E] [ContinuousConstSMul R E]

/-- Isometric linear equivalence `C₀(G, E) ≃ₗᵢ[R] C₀(DiscreteGroup G, E)` when `G` is
discrete. -/
def discreteGroupC0Equiv : C₀(G, E) ≃ₗᵢ[R] C₀(TopologicalGroup.DiscreteGroup G, E) :=
  ZeroAtInftyContinuousMap.congrLeft R E (discreteGroupHomeomorph G).symm

/-- Isometric linear equivalence `C₀(G, E) ≃ₗᵢ[R] C₀(DiscreteAddGroup G, E)` when `G` is
discrete. -/
def discreteAddGroupC0Equiv : C₀(G, E) ≃ₗᵢ[R] C₀(TopologicalAddGroup.DiscreteAddGroup G, E) :=
  ZeroAtInftyContinuousMap.congrLeft R E (discreteAddGroupHomeomorph G).symm

@[simp] theorem discreteGroupC0Equiv_apply (f : C₀(G, E))
    (x : TopologicalGroup.DiscreteGroup G) :
    discreteGroupC0Equiv R G E f x = f (TopologicalGroup.DiscreteGroup.equiv G x) := by
  rw [discreteGroupC0Equiv, ZeroAtInftyContinuousMap.congrLeft_apply, Homeomorph.symm_symm,
    discreteGroupHomeomorph_apply]

@[simp] theorem discreteGroupC0Equiv_symm_apply (g : C₀(TopologicalGroup.DiscreteGroup G, E))
    (y : G) :
    (discreteGroupC0Equiv R G E).symm g y =
      g ((TopologicalGroup.DiscreteGroup.equiv G).symm y) := by
  rw [discreteGroupC0Equiv, ZeroAtInftyContinuousMap.congrLeft_symm, Homeomorph.symm_symm,
    ZeroAtInftyContinuousMap.congrLeft_apply, discreteGroupHomeomorph_symm_apply]

@[simp] theorem discreteAddGroupC0Equiv_apply (f : C₀(G, E))
    (x : TopologicalAddGroup.DiscreteAddGroup G) :
    discreteAddGroupC0Equiv R G E f x = f (TopologicalAddGroup.DiscreteAddGroup.equiv G x) := by
  rw [discreteAddGroupC0Equiv, ZeroAtInftyContinuousMap.congrLeft_apply, Homeomorph.symm_symm,
    discreteAddGroupHomeomorph_apply]

@[simp] theorem discreteAddGroupC0Equiv_symm_apply
    (g : C₀(TopologicalAddGroup.DiscreteAddGroup G, E)) (y : G) :
    (discreteAddGroupC0Equiv R G E).symm g y =
      g ((TopologicalAddGroup.DiscreteAddGroup.equiv G).symm y) := by
  rw [discreteAddGroupC0Equiv, ZeroAtInftyContinuousMap.congrLeft_symm, Homeomorph.symm_symm,
    ZeroAtInftyContinuousMap.congrLeft_apply, discreteAddGroupHomeomorph_symm_apply]

theorem discreteGroupC0Equiv_toContinuousMap (f : C₀(G, E)) :
    (discreteGroupC0Equiv R G E f : C(TopologicalGroup.DiscreteGroup G, E)) =
      discreteGroupPullback G E (f : C(G, E)) := by ext x; simp

theorem discreteAddGroupC0Equiv_toContinuousMap (f : C₀(G, E)) :
    (discreteAddGroupC0Equiv R G E f : C(TopologicalAddGroup.DiscreteAddGroup G, E)) =
      discreteAddGroupPullback G E (f : C(G, E)) := by ext x; simp

theorem norm_discreteGroupC0Equiv (f : C₀(G, E)) :
    ‖discreteGroupC0Equiv R G E f‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ f

theorem norm_discreteAddGroupC0Equiv (f : C₀(G, E)) :
    ‖discreteAddGroupC0Equiv R G E f‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ f

theorem bijective_discreteGroupC0Equiv : Function.Bijective (discreteGroupC0Equiv R G E) :=
  (discreteGroupC0Equiv R G E).bijective

theorem bijective_discreteAddGroupC0Equiv : Function.Bijective (discreteAddGroupC0Equiv R G E) :=
  (discreteAddGroupC0Equiv R G E).bijective

/-- When `G` has the discrete topology, `discreteGroupPullback G E` is a homeomorphism and
`discreteGroupC0Equiv R G E` is a surjective linear isometry on `C₀`. -/
theorem discreteGroup_equiv_continuousPullback_discrete :
    IsHomeomorph (discreteGroupPullback G E) ∧
      Function.Bijective (discreteGroupC0Equiv R G E) ∧ Isometry (discreteGroupC0Equiv R G E) :=
  ⟨(discreteGroupContinuousMapHomeomorph G E).symm.isHomeomorph,
    bijective_discreteGroupC0Equiv R G E, (discreteGroupC0Equiv R G E).isometry⟩

/-- Additive counterpart of `discreteGroup_equiv_continuousPullback_discrete`. -/
theorem discreteAddGroup_equiv_continuousPullback_discrete :
    IsHomeomorph (discreteAddGroupPullback G E) ∧
      Function.Bijective (discreteAddGroupC0Equiv R G E) ∧
      Isometry (discreteAddGroupC0Equiv R G E) :=
  ⟨(discreteAddGroupContinuousMapHomeomorph G E).symm.isHomeomorph,
    bijective_discreteAddGroupC0Equiv R G E, (discreteAddGroupC0Equiv R G E).isometry⟩

end DiscreteC0

end DiscretePullback

/-! ### Section 2: Strong and Joint Continuity of Left and Right Translations on `C₀(G, E)` -/

section TranslationContinuity

private lemma tendsto_c0_congrLeft_at_id {G E R : Type*} [TopologicalSpace G]
    [SeminormedAddCommGroup E] [Semiring R] [Module R E] [ContinuousConstSMul R E]
    (e : G) (invOp : G → G) (hinv_cont : ContinuousAt invOp e) (hinv_e : invOp e = e)
    (Φ : G → (G ≃ₜ G)) (hΦ_e : ∀ y, Φ e y = y) (hΦ_symm : ∀ g y, (Φ g).symm y = Φ (invOp g) y)
    (hΦ_cont : Continuous (fun p : G × G ↦ Φ p.1 p.2)) (f : C₀(G, E)) :
    Tendsto (fun g ↦ ZeroAtInftyContinuousMap.congrLeft R E (Φ g).symm f) (𝓝 e) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨K, hK_comp, hK_out⟩ := Filter.mem_cocompact.mp
    (f.zero_at_infty' (Metric.ball_mem_nhds (0 : E) hε3))
  have hcont_diff : Continuous (fun p : G × G ↦ ‖f (Φ p.1 p.2) - f p.2‖) :=
    (((map_continuous f).comp hΦ_cont).sub ((map_continuous f).comp continuous_snd)).norm
  have hev_K : ∀ᶠ g in 𝓝 e, ∀ y ∈ K, ‖f (Φ g y) - f y‖ < ε / 3 := by
    refine hK_comp.eventually_forall_of_forall_eventually fun y _ ↦ ?_
    have h0 : ‖f (Φ e y) - f y‖ < ε / 3 := by simp [hΦ_e, hε3]
    exact hcont_diff.continuousAt.eventually_lt continuousAt_const h0
  obtain ⟨U₀, hU₀_mem, hU₀_prop⟩ := Filter.eventually_iff_exists_mem.mp hev_K
  have hU₀_inv : invOp ⁻¹' U₀ ∈ 𝓝 e := hinv_cont.preimage_mem_nhds (by rwa [hinv_e])
  refine Filter.eventually_iff_exists_mem.mpr ⟨U₀ ∩ invOp ⁻¹' U₀, Filter.inter_mem hU₀_mem hU₀_inv,
    fun g ⟨hgU₀, hginvU₀⟩ ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖ZeroAtInftyContinuousMap.congrLeft R E (Φ g).symm f - f‖ ≤ 2 * (ε / 3) := by
    rw [ZeroAtInftyContinuousMap.norm_le (by positivity)]
    intro y
    rw [sub_apply, ZeroAtInftyContinuousMap.congrLeft_apply, Homeomorph.symm_symm]
    by_cases hyK : y ∈ K
    · exact (hU₀_prop g hgU₀ y hyK).le.trans (by linarith)
    · by_cases hgyK : Φ g y ∈ K
      · have h1 := hU₀_prop (invOp g) hginvU₀ (Φ g y) hgyK
        have hid : Φ (invOp g) (Φ g y) = y := by rw [← hΦ_symm, Homeomorph.symm_apply_apply]
        rw [hid, norm_sub_rev] at h1
        exact h1.le.trans (by linarith)
      · have hy_out : ‖f y‖ < ε / 3 := by
          simpa [Metric.mem_ball, dist_zero_right] using hK_out hyK
        have hgy_out : ‖f (Φ g y)‖ < ε / 3 := by
          simpa [Metric.mem_ball, dist_zero_right] using hK_out hgyK
        calc
          ‖f (Φ g y) - f y‖ ≤ ‖f (Φ g y)‖ + ‖f y‖ := norm_sub_le _ _
          _ ≤ ε / 3 + ε / 3 := add_le_add hgy_out.le hy_out.le
          _ = 2 * (ε / 3) := by ring
  linarith

private lemma continuous_uncurry_of_isometry {X M : Type*} [TopologicalSpace X]
    [PseudoMetricSpace M] (Φ : X → (M ≃ᵢ M))
    (hstrong : ∀ m : M, Continuous (fun x ↦ Φ x m)) :
    Continuous (fun p : X × M ↦ Φ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, m₀⟩
  dsimp only [ContinuousAt]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hx : ∀ᶠ x in 𝓝 x₀, dist (Φ x m₀) (Φ x₀ m₀) < ε / 2 :=
    Metric.tendsto_nhds.mp (hstrong m₀).continuousAt.tendsto (ε / 2) hε2
  have hm : ∀ᶠ m in 𝓝 m₀, dist m m₀ < ε / 2 := Metric.ball_mem_nhds m₀ hε2
  rw [nhds_prod_eq]
  filter_upwards [hx.prod_mk hm] with p ⟨hpx, hpm⟩
  calc
    dist (Φ p.1 p.2) (Φ x₀ m₀)
      ≤ dist (Φ p.1 p.2) (Φ p.1 m₀) + dist (Φ p.1 m₀) (Φ x₀ m₀) := dist_triangle _ _ _
    _ = dist p.2 m₀ + dist (Φ p.1 m₀) (Φ x₀ m₀) := by rw [(Φ p.1).dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hpm hpx
    _ = ε := add_halves ε

private lemma continuous_of_shift {G M : Type*} [TopologicalSpace G] [PseudoMetricSpace M]
    (e : G) (op : G → G → G) (invOp : G → G)
    (hop : Continuous (fun p : G × G ↦ op p.1 p.2))
    (hinv_cancel : ∀ g : G, op (invOp g) g = e)
    (hcancel_left : ∀ g₀ g : G, op g₀ (op (invOp g₀) g) = g)
    (T : G → (M ≃ᵢ M)) (hT : ∀ g₁ g₂ m, T g₁ (T g₂ m) = T (op g₁ g₂) m)
    {m : M} (he : Tendsto (fun h : G ↦ T h m) (𝓝 e) (𝓝 m)) :
    Continuous (fun g : G ↦ T g m) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  dsimp only [ContinuousAt]
  have hshift : Tendsto (fun g : G ↦ op (invOp g₀) g) (𝓝 g₀) (𝓝 e) := by
    have h : Tendsto (fun g : G ↦ op (invOp g₀) g) (𝓝 g₀) (𝓝 (op (invOp g₀) g₀)) :=
      (hop.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto
    rwa [hinv_cancel] at h
  have hcomp := (T g₀).continuous.continuousAt.tendsto.comp (he.comp hshift)
  refine hcomp.congr' (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hT, hcancel_left]

private lemma continuous_of_mul_shift {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PseudoMetricSpace M] (T : G → (M ≃ᵢ M))
    (hmul : ∀ g₁ g₂ m, T g₁ (T g₂ m) = T (g₁ * g₂) m)
    {m : M} (h1 : Tendsto (fun h : G ↦ T h m) (𝓝 1) (𝓝 m)) :
    Continuous (fun g : G ↦ T g m) :=
  continuous_of_shift (1 : G) (· * ·) Inv.inv (continuous_fst.mul continuous_snd)
    inv_mul_cancel mul_inv_cancel_left T hmul h1

private lemma continuous_of_add_shift {A M : Type*} [AddGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [PseudoMetricSpace M] (T : A → (M ≃ᵢ M))
    (hadd : ∀ a₁ a₂ m, T a₁ (T a₂ m) = T (a₁ + a₂) m)
    {m : M} (h0 : Tendsto (fun h : A ↦ T h m) (𝓝 0) (𝓝 m)) :
    Continuous (fun a : A ↦ T a m) :=
  continuous_of_shift (0 : A) (· + ·) Neg.neg (continuous_fst.add continuous_snd)
    neg_add_cancel add_neg_cancel_left T hadd h0

section MultiplicativeTranslations

variable (R : Type*) {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SeminormedAddCommGroup E] [Semiring R] [Module R E] [ContinuousConstSMul R E]

/-- Left translation `f ↦ (x ↦ f (g⁻¹ * x))` as a linear isometry equivalence of `C₀(G, E)`. -/
def leftTranslateCLIE (g : G) : C₀(G, E) ≃ₗᵢ[R] C₀(G, E) :=
  ZeroAtInftyContinuousMap.congrLeft R E (Homeomorph.mulLeft g)

/-- Right translation `f ↦ (x ↦ f (x * g))` as a linear isometry equivalence of `C₀(G, E)`. -/
def rightTranslateCLIE (g : G) : C₀(G, E) ≃ₗᵢ[R] C₀(G, E) :=
  ZeroAtInftyContinuousMap.congrLeft R E (Homeomorph.mulRight g⁻¹)

@[simp] theorem leftTranslateCLIE_apply (g : G) (f : C₀(G, E)) (x : G) :
    leftTranslateCLIE R g f x = f (g⁻¹ * x) := by
  rw [leftTranslateCLIE, ZeroAtInftyContinuousMap.congrLeft_apply, Homeomorph.mulLeft_symm,
    Homeomorph.coe_mulLeft]

@[simp] theorem rightTranslateCLIE_apply (g : G) (f : C₀(G, E)) (x : G) :
    rightTranslateCLIE R g f x = f (x * g) := by
  rw [rightTranslateCLIE, ZeroAtInftyContinuousMap.congrLeft_apply, Homeomorph.mulRight_symm,
    inv_inv, Homeomorph.coe_mulRight]

@[simp] theorem leftTranslateCLIE_one :
    (leftTranslateCLIE R (1 : G) : C₀(G, E) ≃ₗᵢ[R] C₀(G, E)) = LinearIsometryEquiv.refl R _ := by
  ext f x; simp

@[simp] theorem rightTranslateCLIE_one :
    (rightTranslateCLIE R (1 : G) : C₀(G, E) ≃ₗᵢ[R] C₀(G, E)) = LinearIsometryEquiv.refl R _ := by
  ext f x; simp

@[simp] theorem leftTranslateCLIE_mul (g₁ g₂ : G) (f : C₀(G, E)) :
    leftTranslateCLIE R g₁ (leftTranslateCLIE R g₂ f) = leftTranslateCLIE R (g₁ * g₂) f := by
  ext x; simp [mul_assoc]

@[simp] theorem rightTranslateCLIE_mul (g₁ g₂ : G) (f : C₀(G, E)) :
    rightTranslateCLIE R g₁ (rightTranslateCLIE R g₂ f) = rightTranslateCLIE R (g₁ * g₂) f := by
  ext x; simp [mul_assoc]

@[simp] theorem leftTranslateCLIE_symm (g : G) :
    (leftTranslateCLIE R g : C₀(G, E) ≃ₗᵢ[R] C₀(G, E)).symm = leftTranslateCLIE R g⁻¹ :=
  LinearIsometryEquiv.ext fun f ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq, leftTranslateCLIE_mul, mul_inv_cancel,
      leftTranslateCLIE_one]
    rfl

@[simp] theorem rightTranslateCLIE_symm (g : G) :
    (rightTranslateCLIE R g : C₀(G, E) ≃ₗᵢ[R] C₀(G, E)).symm = rightTranslateCLIE R g⁻¹ :=
  LinearIsometryEquiv.ext fun f ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq, rightTranslateCLIE_mul, mul_inv_cancel,
      rightTranslateCLIE_one]
    rfl

theorem norm_leftTranslateCLIE (g : G) (f : C₀(G, E)) : ‖leftTranslateCLIE R g f‖ = ‖f‖ :=
  LinearIsometryEquiv.norm_map _ f

theorem norm_rightTranslateCLIE (g : G) (f : C₀(G, E)) : ‖rightTranslateCLIE R g f‖ = ‖f‖ :=
  LinearIsometryEquiv.norm_map _ f

/-- Strong continuity of left translations on `C₀(G, E)` for any topological group `G`. -/
theorem continuous_leftTranslate (f : C₀(G, E)) :
    Continuous (fun g : G ↦ leftTranslateCLIE R g f) := by
  refine continuous_of_mul_shift (fun g ↦ (leftTranslateCLIE R g).toIsometryEquiv)
    (fun g₁ g₂ k ↦ leftTranslateCLIE_mul R g₁ g₂ k) ?_
  refine (tendsto_c0_congrLeft_at_id (R := R) (1 : G) Inv.inv continuous_inv.continuousAt
    inv_one (fun g ↦ Homeomorph.mulLeft g⁻¹) (fun y ↦ by simp)
    (fun g y ↦ by simp [Homeomorph.mulLeft_symm])
    ((continuous_fst.inv).mul continuous_snd) f).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
  change ZeroAtInftyContinuousMap.congrLeft R E (Homeomorph.mulLeft h⁻¹).symm f =
    leftTranslateCLIE R h f
  rw [leftTranslateCLIE, Homeomorph.mulLeft_symm, inv_inv]

/-- Strong continuity of right translations on `C₀(G, E)` for any topological group `G`. -/
theorem continuous_rightTranslate (f : C₀(G, E)) :
    Continuous (fun g : G ↦ rightTranslateCLIE R g f) := by
  refine continuous_of_mul_shift (fun g ↦ (rightTranslateCLIE R g).toIsometryEquiv)
    (fun g₁ g₂ k ↦ rightTranslateCLIE_mul R g₁ g₂ k) ?_
  refine (tendsto_c0_congrLeft_at_id (R := R) (1 : G) Inv.inv continuous_inv.continuousAt
    inv_one (fun g ↦ Homeomorph.mulRight g) (fun y ↦ mul_one y)
    (fun g y ↦ by simp [Homeomorph.mulRight_symm])
    (continuous_snd.mul continuous_fst) f).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
  change ZeroAtInftyContinuousMap.congrLeft R E (Homeomorph.mulRight h).symm f =
    rightTranslateCLIE R h f
  rw [rightTranslateCLIE, Homeomorph.mulRight_symm]

/-- Joint continuity of left translation `(g, f) ↦ leftTranslateCLIE R g f` on `G × C₀(G, E)`. -/
theorem continuous_uncurry_leftTranslate :
    Continuous (fun p : G × C₀(G, E) ↦ leftTranslateCLIE R p.1 p.2) :=
  continuous_uncurry_of_isometry (fun g ↦ (leftTranslateCLIE R g).toIsometryEquiv)
    (continuous_leftTranslate R)

/-- Joint continuity of right translation `(g, f) ↦ rightTranslateCLIE R g f` on
`G × C₀(G, E)`. -/
theorem continuous_uncurry_rightTranslate :
    Continuous (fun p : G × C₀(G, E) ↦ rightTranslateCLIE R p.1 p.2) :=
  continuous_uncurry_of_isometry (fun g ↦ (rightTranslateCLIE R g).toIsometryEquiv)
    (continuous_rightTranslate R)

end MultiplicativeTranslations

section AdditiveTranslations

variable (R : Type*) {A E : Type*} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [SeminormedAddCommGroup E] [Semiring R] [Module R E] [ContinuousConstSMul R E]

/-- Additive left translation `f ↦ (x ↦ f (-a + x))` as a linear isometry equivalence of
`C₀(A, E)`. -/
def addLeftTranslateCLIE (a : A) : C₀(A, E) ≃ₗᵢ[R] C₀(A, E) :=
  ZeroAtInftyContinuousMap.congrLeft R E (Homeomorph.addLeft a)

/-- Additive right translation `f ↦ (x ↦ f (x + a))` as a linear isometry equivalence of
`C₀(A, E)`. -/
def addRightTranslateCLIE (a : A) : C₀(A, E) ≃ₗᵢ[R] C₀(A, E) :=
  ZeroAtInftyContinuousMap.congrLeft R E (Homeomorph.addRight (-a))

@[simp] theorem addLeftTranslateCLIE_apply (a : A) (f : C₀(A, E)) (x : A) :
    addLeftTranslateCLIE R a f x = f (-a + x) := by
  rw [addLeftTranslateCLIE, ZeroAtInftyContinuousMap.congrLeft_apply, Homeomorph.addLeft_symm,
    Homeomorph.coe_addLeft]

@[simp] theorem addRightTranslateCLIE_apply (a : A) (f : C₀(A, E)) (x : A) :
    addRightTranslateCLIE R a f x = f (x + a) := by
  rw [addRightTranslateCLIE, ZeroAtInftyContinuousMap.congrLeft_apply, Homeomorph.addRight_symm,
    neg_neg, Homeomorph.coe_addRight]

@[simp] theorem addLeftTranslateCLIE_zero :
    (addLeftTranslateCLIE R (0 : A) : C₀(A, E) ≃ₗᵢ[R] C₀(A, E)) =
      LinearIsometryEquiv.refl R _ := by ext f x; simp

@[simp] theorem addRightTranslateCLIE_zero :
    (addRightTranslateCLIE R (0 : A) : C₀(A, E) ≃ₗᵢ[R] C₀(A, E)) =
      LinearIsometryEquiv.refl R _ := by ext f x; simp

@[simp] theorem addLeftTranslateCLIE_add (a₁ a₂ : A) (f : C₀(A, E)) :
    addLeftTranslateCLIE R a₁ (addLeftTranslateCLIE R a₂ f) =
      addLeftTranslateCLIE R (a₁ + a₂) f := by ext x; simp [add_assoc]

@[simp] theorem addRightTranslateCLIE_add (a₁ a₂ : A) (f : C₀(A, E)) :
    addRightTranslateCLIE R a₁ (addRightTranslateCLIE R a₂ f) =
      addRightTranslateCLIE R (a₁ + a₂) f := by ext x; simp [add_assoc]

@[simp] theorem addLeftTranslateCLIE_symm (a : A) :
    (addLeftTranslateCLIE R a : C₀(A, E) ≃ₗᵢ[R] C₀(A, E)).symm =
      addLeftTranslateCLIE R (-a) :=
  LinearIsometryEquiv.ext fun f ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq, addLeftTranslateCLIE_add, add_neg_cancel,
      addLeftTranslateCLIE_zero]
    rfl

@[simp] theorem addRightTranslateCLIE_symm (a : A) :
    (addRightTranslateCLIE R a : C₀(A, E) ≃ₗᵢ[R] C₀(A, E)).symm =
      addRightTranslateCLIE R (-a) :=
  LinearIsometryEquiv.ext fun f ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq, addRightTranslateCLIE_add, add_neg_cancel,
      addRightTranslateCLIE_zero]
    rfl

theorem norm_addLeftTranslateCLIE (a : A) (f : C₀(A, E)) :
    ‖addLeftTranslateCLIE R a f‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ f

theorem norm_addRightTranslateCLIE (a : A) (f : C₀(A, E)) :
    ‖addRightTranslateCLIE R a f‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ f

/-- Strong continuity of additive left translations on `C₀(A, E)`. -/
theorem continuous_addLeftTranslate (f : C₀(A, E)) :
    Continuous (fun a : A ↦ addLeftTranslateCLIE R a f) := by
  refine continuous_of_add_shift (fun a ↦ (addLeftTranslateCLIE R a).toIsometryEquiv)
    (fun a₁ a₂ k ↦ addLeftTranslateCLIE_add R a₁ a₂ k) ?_
  refine (tendsto_c0_congrLeft_at_id (R := R) (0 : A) Neg.neg continuous_neg.continuousAt
    neg_zero (fun a ↦ Homeomorph.addLeft (-a)) (fun y ↦ by simp)
    (fun a y ↦ by simp [Homeomorph.addLeft_symm])
    ((continuous_fst.neg).add continuous_snd) f).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
  change ZeroAtInftyContinuousMap.congrLeft R E (Homeomorph.addLeft (-h)).symm f =
    addLeftTranslateCLIE R h f
  rw [addLeftTranslateCLIE, Homeomorph.addLeft_symm, neg_neg]

/-- Strong continuity of additive right translations on `C₀(A, E)`. -/
theorem continuous_addRightTranslate (f : C₀(A, E)) :
    Continuous (fun a : A ↦ addRightTranslateCLIE R a f) := by
  refine continuous_of_add_shift (fun a ↦ (addRightTranslateCLIE R a).toIsometryEquiv)
    (fun a₁ a₂ k ↦ addRightTranslateCLIE_add R a₁ a₂ k) ?_
  refine (tendsto_c0_congrLeft_at_id (R := R) (0 : A) Neg.neg continuous_neg.continuousAt
    neg_zero (fun a ↦ Homeomorph.addRight a) (fun y ↦ add_zero y)
    (fun a y ↦ by simp [Homeomorph.addRight_symm])
    (continuous_snd.add continuous_fst) f).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
  change ZeroAtInftyContinuousMap.congrLeft R E (Homeomorph.addRight h).symm f =
    addRightTranslateCLIE R h f
  rw [addRightTranslateCLIE, Homeomorph.addRight_symm]

/-- Joint continuity of additive left translation `(a, f) ↦ addLeftTranslateCLIE R a f` on
`A × C₀(A, E)`. -/
theorem continuous_uncurry_addLeftTranslate :
    Continuous (fun p : A × C₀(A, E) ↦ addLeftTranslateCLIE R p.1 p.2) :=
  continuous_uncurry_of_isometry (fun a ↦ (addLeftTranslateCLIE R a).toIsometryEquiv)
    (continuous_addLeftTranslate R)

/-- Joint continuity of additive right translation `(a, f) ↦ addRightTranslateCLIE R a f` on
`A × C₀(A, E)`. -/
theorem continuous_uncurry_addRightTranslate :
    Continuous (fun p : A × C₀(A, E) ↦ addRightTranslateCLIE R p.1 p.2) :=
  continuous_uncurry_of_isometry (fun a ↦ (addRightTranslateCLIE R a).toIsometryEquiv)
    (continuous_addRightTranslate R)

end AdditiveTranslations

end TranslationContinuity

/-! ### Section 3: Compact Topological Group Collapse `C₀(G, E) = C(G, E)` -/

section CompactCollapse

/-- For any compact space (in particular any compact topological group) `G`, the forgetful
inclusion `C₀(G, E) → C(G, E)` is bijective with full range `Set.univ`. -/
theorem compactGroup_c0_eq_allContinuous (G E : Type*) [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace E] [Zero E] :
    Function.Bijective (ZeroAtInftyContinuousMap.toContinuousMap : C₀(G, E) → C(G, E)) ∧
      Set.range (ZeroAtInftyContinuousMap.toContinuousMap : C₀(G, E) → C(G, E)) = Set.univ := by
  have hbij : Function.Bijective (ZeroAtInftyContinuousMap.toContinuousMap : C₀(G, E) → C(G, E)) :=
    ⟨fun _ _ h ↦ ZeroAtInftyContinuousMap.ext fun x ↦ by
        simpa using congrArg (fun k : C(G, E) ↦ k x) h,
      fun f ↦ ⟨ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f, rfl⟩⟩
  exact ⟨hbij, hbij.surjective.range_eq⟩

/-- Additive counterpart of `compactGroup_c0_eq_allContinuous`. -/
theorem compactAddGroup_c0_eq_allContinuous (A E : Type*) [TopologicalSpace A]
    [CompactSpace A] [TopologicalSpace E] [Zero E] :
    Function.Bijective (ZeroAtInftyContinuousMap.toContinuousMap : C₀(A, E) → C(A, E)) ∧
      Set.range (ZeroAtInftyContinuousMap.toContinuousMap : C₀(A, E) → C(A, E)) = Set.univ :=
  compactGroup_c0_eq_allContinuous A E

section CompactEquiv

variable (𝕜 G E : Type*) [TopologicalSpace G] [CompactSpace G]
  [SeminormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Isometric linear equivalence `C(G, E) ≃ₗᵢ[𝕜] C₀(G, E)` for a compact space (in particular, any
compact topological group) `G`. -/
def compactGroupC0Equiv : C(G, E) ≃ₗᵢ[𝕜] C₀(G, E) where
  toEquiv := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := ContinuousMap.norm_liftZeroAtInfty

@[simp]
theorem compactGroupC0Equiv_apply (f : C(G, E)) (x : G) :
    compactGroupC0Equiv 𝕜 G E f x = f x := by rfl

@[simp]
theorem compactGroupC0Equiv_symm_apply (f : C₀(G, E)) :
    (compactGroupC0Equiv 𝕜 G E).symm f = f.toContinuousMap := by rfl

theorem compactGroupC0Equiv_leftTranslate [Group G] [IsTopologicalGroup G] (g : G)
    (f : C(G, E)) :
    compactGroupC0Equiv 𝕜 G E (f.comp (Homeomorph.mulLeft g⁻¹ : C(G, G))) =
      leftTranslateCLIE 𝕜 g (compactGroupC0Equiv 𝕜 G E f) := by ext x; simp

theorem compactGroupC0Equiv_rightTranslate [Group G] [IsTopologicalGroup G] (g : G)
    (f : C(G, E)) :
    compactGroupC0Equiv 𝕜 G E (f.comp (Homeomorph.mulRight g : C(G, G))) =
      rightTranslateCLIE 𝕜 g (compactGroupC0Equiv 𝕜 G E f) := by ext x; simp

end CompactEquiv

section CompactAddEquiv

variable (𝕜 A E : Type*) [TopologicalSpace A] [CompactSpace A]
  [SeminormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Isometric linear equivalence `C(A, E) ≃ₗᵢ[𝕜] C₀(A, E)` for a compact space (in particular, any
compact additive topological group) `A`. -/
def compactAddGroupC0Equiv : C(A, E) ≃ₗᵢ[𝕜] C₀(A, E) :=
  compactGroupC0Equiv 𝕜 A E

@[simp]
theorem compactAddGroupC0Equiv_apply (f : C(A, E)) (x : A) :
    compactAddGroupC0Equiv 𝕜 A E f x = f x := by rfl

@[simp]
theorem compactAddGroupC0Equiv_symm_apply (f : C₀(A, E)) :
    (compactAddGroupC0Equiv 𝕜 A E).symm f = f.toContinuousMap := by rfl

theorem compactAddGroupC0Equiv_addLeftTranslate [AddGroup A] [IsTopologicalAddGroup A] (a : A)
    (f : C(A, E)) :
    compactAddGroupC0Equiv 𝕜 A E (f.comp (Homeomorph.addLeft (-a) : C(A, A))) =
      addLeftTranslateCLIE 𝕜 a (compactAddGroupC0Equiv 𝕜 A E f) := by ext x; simp

theorem compactAddGroupC0Equiv_addRightTranslate [AddGroup A] [IsTopologicalAddGroup A] (a : A)
    (f : C(A, E)) :
    compactAddGroupC0Equiv 𝕜 A E (f.comp (Homeomorph.addRight a : C(A, A))) =
      addRightTranslateCLIE 𝕜 a (compactAddGroupC0Equiv 𝕜 A E f) := by ext x; simp

end CompactAddEquiv

theorem compactGroupC0Equiv_eq_liftZeroAtInftyStarAlgEquiv (𝕜 G A : Type*) [TopologicalSpace G]
    [CompactSpace G] [NonUnitalSeminormedRing A] [StarAddMonoid A] [ContinuousStar A]
    [NormedRing 𝕜] [Module 𝕜 A] [IsBoundedSMul 𝕜 A] (f : C(G, A)) :
    compactGroupC0Equiv 𝕜 G A f = ContinuousMap.liftZeroAtInftyStarAlgEquiv 𝕜 G A f := by
  ext x; simp [ContinuousMap.coe_liftZeroAtInftyStarAlgEquiv]

theorem compactAddGroupC0Equiv_eq_liftZeroAtInftyStarAlgEquiv (𝕜 B A : Type*) [TopologicalSpace B]
    [CompactSpace B] [NonUnitalSeminormedRing A] [StarAddMonoid A] [ContinuousStar A]
    [NormedRing 𝕜] [Module 𝕜 A] [IsBoundedSMul 𝕜 A] (f : C(B, A)) :
    compactAddGroupC0Equiv 𝕜 B A f = ContinuousMap.liftZeroAtInftyStarAlgEquiv 𝕜 B A f := by
  ext x; simp [ContinuousMap.coe_liftZeroAtInftyStarAlgEquiv]

end CompactCollapse

/-! ### Section 4: Universal Bohr Almost-Periodic Functions and Noncompact Disjointness -/

section BohrAlmostPeriodic

/-- A function `f : G → E` is **Bohr almost-periodic** if it factors through
`toUniversalBohrCompactification G : G →ₜ* UniversalBohrCompactification G` via a continuous map
`F : C(UniversalBohrCompactification G, E)`. -/
def IsBohrAlmostPeriodic {G : Type u} {E : Type v} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] (f : G → E) : Prop :=
  ∃ F : C(UniversalBohrCompactification G, E),
    ∀ g : G, f g = F (toUniversalBohrCompactification G g)

/-- A function `f : A → E` on an additive group is **Bohr almost-periodic** if it factors through
`toAddUniversalBohrCompactification A : A →ₜ+ AddUniversalBohrCompactification A` via a continuous
map `F : C(AddUniversalBohrCompactification A, E)`. -/
def IsAddBohrAlmostPeriodic {A : Type u} {E : Type v} [AddGroup A] [TopologicalSpace A]
    [TopologicalSpace E] (f : A → E) : Prop :=
  ∃ F : C(AddUniversalBohrCompactification A, E),
    ∀ a : A, f a = F (toAddUniversalBohrCompactification A a)

section BohrClosure

variable {G : Type u} {A : Type u} {E : Type v} [Group G] [TopologicalSpace G]
  [AddGroup A] [TopologicalSpace A] [TopologicalSpace E]

theorem isBohrAlmostPeriodic_def (f : G → E) :
    IsBohrAlmostPeriodic f ↔
      ∃ F : C(UniversalBohrCompactification G, E),
        ∀ g : G, f g = F (toUniversalBohrCompactification G g) := Iff.rfl

theorem isAddBohrAlmostPeriodic_def (f : A → E) :
    IsAddBohrAlmostPeriodic f ↔
      ∃ F : C(AddUniversalBohrCompactification A, E),
        ∀ a : A, f a = F (toAddUniversalBohrCompactification A a) := Iff.rfl

@[simp] theorem isBohrAlmostPeriodic_const (c : E) : IsBohrAlmostPeriodic (fun _ : G ↦ c) :=
  ⟨ContinuousMap.const _ c, fun _ ↦ rfl⟩

@[simp] theorem isAddBohrAlmostPeriodic_const (c : E) : IsAddBohrAlmostPeriodic (fun _ : A ↦ c) :=
  ⟨ContinuousMap.const _ c, fun _ ↦ rfl⟩

@[simp] theorem isBohrAlmostPeriodic_zero [Zero E] : IsBohrAlmostPeriodic (0 : G → E) :=
  isBohrAlmostPeriodic_const 0

@[simp] theorem isAddBohrAlmostPeriodic_zero [Zero E] : IsAddBohrAlmostPeriodic (0 : A → E) :=
  isAddBohrAlmostPeriodic_const 0

@[simp] theorem isBohrAlmostPeriodic_one [One E] : IsBohrAlmostPeriodic (1 : G → E) :=
  isBohrAlmostPeriodic_const 1

@[simp] theorem isAddBohrAlmostPeriodic_one [One E] : IsAddBohrAlmostPeriodic (1 : A → E) :=
  isAddBohrAlmostPeriodic_const 1

theorem IsBohrAlmostPeriodic.add [Add E] [ContinuousAdd E] {f₁ f₂ : G → E}
    (hf₁ : IsBohrAlmostPeriodic f₁) (hf₂ : IsBohrAlmostPeriodic f₂) :
    IsBohrAlmostPeriodic (f₁ + f₂) := by
  rcases hf₁ with ⟨F₁, hF₁⟩; rcases hf₂ with ⟨F₂, hF₂⟩
  exact ⟨⟨fun x ↦ F₁ x + F₂ x, (map_continuous F₁).add (map_continuous F₂)⟩,
    fun g ↦ by simp [hF₁ g, hF₂ g]⟩

theorem IsAddBohrAlmostPeriodic.add [Add E] [ContinuousAdd E] {f₁ f₂ : A → E}
    (hf₁ : IsAddBohrAlmostPeriodic f₁) (hf₂ : IsAddBohrAlmostPeriodic f₂) :
    IsAddBohrAlmostPeriodic (f₁ + f₂) := by
  rcases hf₁ with ⟨F₁, hF₁⟩; rcases hf₂ with ⟨F₂, hF₂⟩
  exact ⟨⟨fun x ↦ F₁ x + F₂ x, (map_continuous F₁).add (map_continuous F₂)⟩,
    fun a ↦ by simp [hF₁ a, hF₂ a]⟩

theorem IsBohrAlmostPeriodic.neg [Neg E] [ContinuousNeg E] {f : G → E}
    (hf : IsBohrAlmostPeriodic f) : IsBohrAlmostPeriodic (-f) :=
  let ⟨F, hF⟩ := hf
  ⟨⟨fun x ↦ -F x, (map_continuous F).neg⟩, fun g ↦ by simp [hF g]⟩

theorem IsAddBohrAlmostPeriodic.neg [Neg E] [ContinuousNeg E] {f : A → E}
    (hf : IsAddBohrAlmostPeriodic f) : IsAddBohrAlmostPeriodic (-f) :=
  let ⟨F, hF⟩ := hf
  ⟨⟨fun x ↦ -F x, (map_continuous F).neg⟩, fun a ↦ by simp [hF a]⟩

theorem IsBohrAlmostPeriodic.sub [Sub E] [ContinuousSub E] {f₁ f₂ : G → E}
    (hf₁ : IsBohrAlmostPeriodic f₁) (hf₂ : IsBohrAlmostPeriodic f₂) :
    IsBohrAlmostPeriodic (f₁ - f₂) := by
  rcases hf₁ with ⟨F₁, hF₁⟩; rcases hf₂ with ⟨F₂, hF₂⟩
  exact ⟨⟨fun x ↦ F₁ x - F₂ x, (map_continuous F₁).sub (map_continuous F₂)⟩,
    fun g ↦ by simp [hF₁ g, hF₂ g]⟩

theorem IsAddBohrAlmostPeriodic.sub [Sub E] [ContinuousSub E] {f₁ f₂ : A → E}
    (hf₁ : IsAddBohrAlmostPeriodic f₁) (hf₂ : IsAddBohrAlmostPeriodic f₂) :
    IsAddBohrAlmostPeriodic (f₁ - f₂) := by
  rcases hf₁ with ⟨F₁, hF₁⟩; rcases hf₂ with ⟨F₂, hF₂⟩
  exact ⟨⟨fun x ↦ F₁ x - F₂ x, (map_continuous F₁).sub (map_continuous F₂)⟩,
    fun a ↦ by simp [hF₁ a, hF₂ a]⟩

theorem IsBohrAlmostPeriodic.smul {R : Type*} [SMul R E] [ContinuousConstSMul R E] (r : R)
    {f : G → E} (hf : IsBohrAlmostPeriodic f) : IsBohrAlmostPeriodic (r • f) :=
  let ⟨F, hF⟩ := hf
  ⟨⟨fun x ↦ r • F x, (map_continuous F).const_smul r⟩, fun g ↦ by simp [hF g]⟩

theorem IsAddBohrAlmostPeriodic.smul {R : Type*} [SMul R E] [ContinuousConstSMul R E] (r : R)
    {f : A → E} (hf : IsAddBohrAlmostPeriodic f) : IsAddBohrAlmostPeriodic (r • f) :=
  let ⟨F, hF⟩ := hf
  ⟨⟨fun x ↦ r • F x, (map_continuous F).const_smul r⟩, fun a ↦ by simp [hF a]⟩

theorem IsBohrAlmostPeriodic.mul [Mul E] [ContinuousMul E] {f₁ f₂ : G → E}
    (hf₁ : IsBohrAlmostPeriodic f₁) (hf₂ : IsBohrAlmostPeriodic f₂) :
    IsBohrAlmostPeriodic (f₁ * f₂) := by
  rcases hf₁ with ⟨F₁, hF₁⟩; rcases hf₂ with ⟨F₂, hF₂⟩
  exact ⟨⟨fun x ↦ F₁ x * F₂ x, (map_continuous F₁).mul (map_continuous F₂)⟩,
    fun g ↦ by simp [hF₁ g, hF₂ g]⟩

theorem IsAddBohrAlmostPeriodic.mul [Mul E] [ContinuousMul E] {f₁ f₂ : A → E}
    (hf₁ : IsAddBohrAlmostPeriodic f₁) (hf₂ : IsAddBohrAlmostPeriodic f₂) :
    IsAddBohrAlmostPeriodic (f₁ * f₂) := by
  rcases hf₁ with ⟨F₁, hF₁⟩; rcases hf₂ with ⟨F₂, hF₂⟩
  exact ⟨⟨fun x ↦ F₁ x * F₂ x, (map_continuous F₁).mul (map_continuous F₂)⟩,
    fun a ↦ by simp [hF₁ a, hF₂ a]⟩

theorem IsBohrAlmostPeriodic.leftTranslate {f : G → E} (hf : IsBohrAlmostPeriodic f) (g : G) :
    IsBohrAlmostPeriodic (fun x ↦ f (g⁻¹ * x)) :=
  let ⟨F, hF⟩ := hf
  ⟨F.comp (Homeomorph.mulLeft (toUniversalBohrCompactification G g⁻¹) :
      C(UniversalBohrCompactification G, UniversalBohrCompactification G)),
    fun x ↦ by simp [hF (g⁻¹ * x), map_mul, map_inv]⟩

theorem IsBohrAlmostPeriodic.rightTranslate {f : G → E} (hf : IsBohrAlmostPeriodic f) (g : G) :
    IsBohrAlmostPeriodic (fun x ↦ f (x * g)) :=
  let ⟨F, hF⟩ := hf
  ⟨F.comp (Homeomorph.mulRight (toUniversalBohrCompactification G g) :
      C(UniversalBohrCompactification G, UniversalBohrCompactification G)),
    fun x ↦ by simp [hF (x * g), map_mul]⟩

theorem IsAddBohrAlmostPeriodic.addLeftTranslate {f : A → E} (hf : IsAddBohrAlmostPeriodic f)
    (a : A) : IsAddBohrAlmostPeriodic (fun x ↦ f (-a + x)) :=
  let ⟨F, hF⟩ := hf
  ⟨F.comp (Homeomorph.addLeft (toAddUniversalBohrCompactification A (-a)) :
      C(AddUniversalBohrCompactification A, AddUniversalBohrCompactification A)),
    fun x ↦ by simp [hF (-a + x), map_add, map_neg]⟩

theorem IsAddBohrAlmostPeriodic.addRightTranslate {f : A → E} (hf : IsAddBohrAlmostPeriodic f)
    (a : A) : IsAddBohrAlmostPeriodic (fun x ↦ f (x + a)) :=
  let ⟨F, hF⟩ := hf
  ⟨F.comp (Homeomorph.addRight (toAddUniversalBohrCompactification A a) :
      C(AddUniversalBohrCompactification A, AddUniversalBohrCompactification A)),
    fun x ↦ by simp [hF (x + a), map_add]⟩

theorem IsBohrAlmostPeriodic.comp_hom {H : Type w} [Group H] [TopologicalSpace H]
    (φ : H →ₜ* G) {f : G → E} (hf : IsBohrAlmostPeriodic f) : IsBohrAlmostPeriodic (f ∘ φ) :=
  let ⟨F, hF⟩ := hf
  ⟨F.comp ⟨UniversalBohrCompactification.map φ, map_continuous _⟩,
    fun h ↦ by simp [hF (φ h)]⟩

theorem IsAddBohrAlmostPeriodic.comp_hom {B : Type w} [AddGroup B] [TopologicalSpace B]
    (φ : B →ₜ+ A) {f : A → E} (hf : IsAddBohrAlmostPeriodic f) :
    IsAddBohrAlmostPeriodic (f ∘ φ) :=
  let ⟨F, hF⟩ := hf
  ⟨F.comp ⟨AddUniversalBohrCompactification.map φ, map_continuous _⟩,
    fun b ↦ by simp [hF (φ b)]⟩

theorem bohrPullback_unique [T2Space E] {F₁ F₂ : C(UniversalBohrCompactification G, E)}
    (h : ∀ g : G,
      F₁ (toUniversalBohrCompactification G g) = F₂ (toUniversalBohrCompactification G g)) :
    F₁ = F₂ :=
  ContinuousMap.ext <| congr_fun <| (map_continuous F₁).ext_on
    (denseRange_toUniversalBohrCompactification G) (map_continuous F₂) <| by
      rintro _ ⟨g, rfl⟩; exact h g

theorem addBohrPullback_unique [T2Space E] {F₁ F₂ : C(AddUniversalBohrCompactification A, E)}
    (h : ∀ a : A,
      F₁ (toAddUniversalBohrCompactification A a) = F₂ (toAddUniversalBohrCompactification A a)) :
    F₁ = F₂ :=
  ContinuousMap.ext <| congr_fun <| (map_continuous F₁).ext_on
    (denseRange_toAddUniversalBohrCompactification A) (map_continuous F₂) <| by
      rintro _ ⟨a, rfl⟩; exact h a

theorem IsBohrAlmostPeriodic.existsUnique [T2Space E] {f : G → E}
    (hf : IsBohrAlmostPeriodic f) :
    ∃! F : C(UniversalBohrCompactification G, E),
      ∀ g : G, f g = F (toUniversalBohrCompactification G g) :=
  let ⟨F, hF⟩ := hf
  ⟨F, hF, fun F' hF' ↦ bohrPullback_unique (F₁ := F') (F₂ := F)
    fun g ↦ (hF' g).symm.trans (hF g)⟩

theorem IsAddBohrAlmostPeriodic.existsUnique [T2Space E] {f : A → E}
    (hf : IsAddBohrAlmostPeriodic f) :
    ∃! F : C(AddUniversalBohrCompactification A, E),
      ∀ a : A, f a = F (toAddUniversalBohrCompactification A a) :=
  let ⟨F, hF⟩ := hf
  ⟨F, hF, fun F' hF' ↦ addBohrPullback_unique (F₁ := F') (F₂ := F)
    fun a ↦ (hF' a).symm.trans (hF a)⟩

end BohrClosure

private lemma denseRange_norm_eq {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [SeminormedAddCommGroup E] {ι : C(X, Y)}
    (hι : DenseRange ι) (F : C(Y, E)) :
    ‖(BoundedContinuousFunction.mkOfCompact F).compContinuous ι‖ = ‖F‖ := by
  apply le_antisymm
  · rw [← BoundedContinuousFunction.norm_mkOfCompact F]
    exact (BoundedContinuousFunction.mkOfCompact F).norm_compContinuous_le ι
  · rw [F.norm_le (norm_nonneg _)]
    intro y
    have hclosed : IsClosed {z : Y |
        ‖F z‖ ≤ ‖(BoundedContinuousFunction.mkOfCompact F).compContinuous ι‖} :=
      isClosed_le (map_continuous F).norm continuous_const
    have hsub : Set.range ι ⊆ {z : Y |
        ‖F z‖ ≤ ‖(BoundedContinuousFunction.mkOfCompact F).compContinuous ι‖} := by
      rintro _ ⟨x, rfl⟩
      exact ((BoundedContinuousFunction.mkOfCompact F).compContinuous ι).norm_coe_le_norm x
    exact (hι.closure_eq ▸ closure_minimal hsub hclosed) (Set.mem_univ y)

section PullbackIsometry

/-- Isometric linear embedding of `C(UniversalBohrCompactification G, E)` into `(G →ᵇ E)` by
pullback along `toUniversalBohrCompactification G`. -/
def bohrPullbackLinearIsometry (𝕜 : Type*) (G : Type u) (E : Type v) [Group G]
    [TopologicalSpace G] [SeminormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] :
    C(UniversalBohrCompactification G, E) →ₗᵢ[𝕜] (G →ᵇ E) where
  toFun F := (BoundedContinuousFunction.mkOfCompact F).compContinuous
    ⟨toUniversalBohrCompactification G, map_continuous _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' F := denseRange_norm_eq (denseRange_toUniversalBohrCompactification G) F

/-- Isometric linear embedding of `C(AddUniversalBohrCompactification A, E)` into `(A →ᵇ E)` by
pullback along `toAddUniversalBohrCompactification A`. -/
def addBohrPullbackLinearIsometry (𝕜 : Type*) (A : Type u) (E : Type v) [AddGroup A]
    [TopologicalSpace A] [SeminormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] :
    C(AddUniversalBohrCompactification A, E) →ₗᵢ[𝕜] (A →ᵇ E) where
  toFun F := (BoundedContinuousFunction.mkOfCompact F).compContinuous
    ⟨toAddUniversalBohrCompactification A, map_continuous _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' F := denseRange_norm_eq (denseRange_toAddUniversalBohrCompactification A) F

variable (𝕜 : Type*) {G : Type u} {A : Type u} {E : Type v} [Group G] [TopologicalSpace G]
  [AddGroup A] [TopologicalSpace A] [SeminormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E]

@[simp]
theorem bohrPullbackLinearIsometry_apply (F : C(UniversalBohrCompactification G, E)) (g : G) :
    bohrPullbackLinearIsometry 𝕜 G E F g = F (toUniversalBohrCompactification G g) := by rfl

@[simp]
theorem addBohrPullbackLinearIsometry_apply (F : C(AddUniversalBohrCompactification A, E))
    (a : A) :
    addBohrPullbackLinearIsometry 𝕜 A E F a = F (toAddUniversalBohrCompactification A a) := by rfl

theorem isBohrAlmostPeriodic_bohrPullbackLinearIsometry
    (F : C(UniversalBohrCompactification G, E)) :
    IsBohrAlmostPeriodic (bohrPullbackLinearIsometry 𝕜 G E F : G → E) := ⟨F, fun _ ↦ rfl⟩

theorem isAddBohrAlmostPeriodic_addBohrPullbackLinearIsometry
    (F : C(AddUniversalBohrCompactification A, E)) :
    IsAddBohrAlmostPeriodic (addBohrPullbackLinearIsometry 𝕜 A E F : A → E) := ⟨F, fun _ ↦ rfl⟩

end PullbackIsometry

/-- Left-syndetic almost-periodicity: for every `ε > 0`, there is a finite set `S ⊆ G` whose
left translates cover `G` up to uniform `ε`-almost-periods `s⁻¹ * g` on all right translates. -/
def IsLeftSyndeticAlmostPeriodic {G : Type u} {E : Type v} [Group G]
    [SeminormedAddCommGroup E] (f : G → E) : Prop :=
  ∀ ε > 0, ∃ S : Finset G, ∀ g : G, ∃ s ∈ S, ∀ x : G, ‖f ((s⁻¹ * g) * x) - f x‖ < ε

/-- Additive left-syndetic almost-periodicity. -/
def IsAddLeftSyndeticAlmostPeriodic {A : Type u} {E : Type v} [AddGroup A]
    [SeminormedAddCommGroup E] (f : A → E) : Prop :=
  ∀ ε > 0, ∃ S : Finset A, ∀ g : A, ∃ s ∈ S, ∀ x : A, ‖f ((-s + g) + x) - f x‖ < ε

private lemma syndetic_of_dense_compact_group {X B E : Type*} [TopologicalSpace B]
    [CompactSpace B] [SeminormedAddCommGroup E] (ι : X → B) (hι : DenseRange ι)
    (opX : X → X → X) (invX : X → X) (opB : B → B → B) (invB : B → B) (eB : B)
    (hopB : Continuous (fun p : B × B ↦ opB p.1 p.2)) (hinvB : Continuous invB)
    (hop_e : ∀ y, opB eB y = y) (hinv_e : invB eB = eB)
    (hinv_self : ∀ x, opB (invB x) x = eB)
    (hinv_inv : ∀ y, invB (invB y) = y)
    (hinv_rev : ∀ a b, invB (opB (invB a) b) = opB (invB b) a)
    (hι_op : ∀ x y, ι (opX x y) = opB (ι x) (ι y)) (hι_inv : ∀ x, ι (invX x) = invB (ι x))
    {f : X → E} (F : C(B, E)) (hF : ∀ x, f x = F (ι x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset X, ∀ g : X, ∃ s ∈ S, ∀ x : X,
      ‖f (opX (opX (invX s) g) x) - f x‖ < ε := by
  have hcont : Continuous (fun p : B × B ↦ ‖F (opB p.1 p.2) - F p.2‖) :=
    (((map_continuous F).comp hopB).sub ((map_continuous F).comp continuous_snd)).norm
  have hev : ∀ᶠ u in 𝓝 eB, ∀ y : B, ‖F (opB u y) - F y‖ < ε := by
    have hev_univ : ∀ᶠ u in 𝓝 eB, ∀ y ∈ (Set.univ : Set B), ‖F (opB u y) - F y‖ < ε := by
      have hcomp : IsCompact (Set.univ : Set B) := isCompact_univ
      refine hcomp.eventually_forall_of_forall_eventually (x₀ := eB) fun y _ ↦ ?_
      have h0 : ‖F (opB eB y) - F y‖ < ε := by rw [hop_e, sub_self, norm_zero]; exact hε
      exact hcont.continuousAt.eventually_lt continuousAt_const h0
    exact hev_univ.mono fun u hu y ↦ hu y (Set.mem_univ y)
  obtain ⟨V, hV_mem, hV_prop⟩ := Filter.eventually_iff_exists_mem.mp hev
  obtain ⟨U₀, hU₀_sub, hU₀_open, hU₀_e⟩ := mem_nhds_iff.mp hV_mem
  let W : Set B := U₀ ∩ invB ⁻¹' U₀
  have hW_open : IsOpen W := hU₀_open.inter (hU₀_open.preimage hinvB)
  have hW_e : eB ∈ W := ⟨hU₀_e, by change invB eB ∈ U₀; rw [hinv_e]; exact hU₀_e⟩
  let U : X → Set B := fun s ↦ (fun z : B ↦ opB (invB (ι s)) z) ⁻¹' W
  have hU_open : ∀ s : X, IsOpen (U s) := fun s ↦
    hW_open.preimage (hopB.comp (continuous_const.prodMk continuous_id))
  have hcov : (Set.univ : Set B) ⊆ ⋃ s : X, U s := by
    intro x _
    let Nx : Set B := (fun z : B ↦ opB (invB x) z) ⁻¹' W
    have hNx_open : IsOpen Nx := hW_open.preimage
      (hopB.comp (continuous_const.prodMk continuous_id))
    obtain ⟨s, hs⟩ := hι.exists_mem_open hNx_open
      ⟨x, by change opB (invB x) x ∈ W; rw [hinv_self]; exact hW_e⟩
    refine Set.mem_iUnion.mpr ⟨s, ?_⟩
    have hinv : invB (opB (invB x) (ι s)) ∈ W :=
      ⟨hs.2, by change invB (invB (opB (invB x) (ι s))) ∈ U₀; rw [hinv_inv]; exact hs.1⟩
    change opB (invB (ι s)) x ∈ W
    rw [← hinv_rev]
    exact hinv
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  refine ⟨S, fun g ↦ ?_⟩
  obtain ⟨s, hsS, hsU⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (ι g)))
  refine ⟨s, hsS, fun x ↦ ?_⟩
  have hmemV : ι (opX (invX s) g) ∈ V := by
    rw [hι_op, hι_inv]
    exact hU₀_sub hsU.1
  have hbound := hV_prop (ι (opX (invX s) g)) hmemV (ι x)
  rw [hF (opX (opX (invX s) g) x), hF x, hι_op]
  exact hbound

/-- Every Bohr almost-periodic function is left-syndetically almost-periodic. -/
theorem IsBohrAlmostPeriodic.isLeftSyndeticAlmostPeriodic {G : Type u} {E : Type v} [Group G]
    [TopologicalSpace G] [SeminormedAddCommGroup E] {f : G → E}
    (hf : IsBohrAlmostPeriodic f) : IsLeftSyndeticAlmostPeriodic f := by
  rcases hf with ⟨F, hF⟩
  intro ε hε
  exact syndetic_of_dense_compact_group (toUniversalBohrCompactification G)
    (denseRange_toUniversalBohrCompactification G) (· * ·) Inv.inv (· * ·) Inv.inv 1
    (continuous_fst.mul continuous_snd) continuous_inv one_mul inv_one inv_mul_cancel inv_inv
    (fun a b ↦ by simp [mul_inv_rev]) (fun x y ↦ map_mul _ x y) (fun x ↦ map_inv _ x)
    F hF hε

/-- Additive counterpart of `IsBohrAlmostPeriodic.isLeftSyndeticAlmostPeriodic`. -/
theorem IsAddBohrAlmostPeriodic.isAddLeftSyndeticAlmostPeriodic {A : Type u} {E : Type v}
    [AddGroup A] [TopologicalSpace A] [SeminormedAddCommGroup E] {f : A → E}
    (hf : IsAddBohrAlmostPeriodic f) : IsAddLeftSyndeticAlmostPeriodic f := by
  rcases hf with ⟨F, hF⟩
  intro ε hε
  exact syndetic_of_dense_compact_group (toAddUniversalBohrCompactification A)
    (denseRange_toAddUniversalBohrCompactification A) (· + ·) Neg.neg (· + ·) Neg.neg 0
    (continuous_fst.add continuous_snd) continuous_neg zero_add neg_zero neg_add_cancel neg_neg
    (fun a b ↦ by simp [neg_add_rev]) (fun x y ↦ map_add _ x y) (fun x ↦ map_neg _ x)
    F hF hε

private lemma eq_zero_of_c0_of_syndetic_aux {X E : Type*} [TopologicalSpace X] [NoncompactSpace X]
    [NormedAddCommGroup E] (op : X → X → X) (inv : X → X)
    (hop : Continuous (fun p : X × X ↦ op p.1 p.2))
    (h_cancel : ∀ s g x : X, op s (op (op (op (inv s) g) x) (inv x)) = g) (f : C₀(X, E))
    (hsyn : ∀ ε > 0, ∃ S : Finset X, ∀ g : X, ∃ s ∈ S, ∀ x : X,
      ‖f (op (op (inv s) g) x) - f x‖ < ε) : f = 0 := by
  refine ZeroAtInftyContinuousMap.ext fun x ↦ ?_
  rw [zero_apply, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨S, hS⟩ := hsyn (ε / 2) hε2
  obtain ⟨K, hK_comp, hK_out⟩ := Filter.mem_cocompact.mp
    (f.zero_at_infty' (Metric.ball_mem_nhds (0 : E) hε2))
  let K' : Set X := ⋃ s ∈ S, (fun k : X ↦ op s (op k (inv x))) '' K
  have hK'_comp : IsCompact K' := S.isCompact_biUnion fun s _ ↦ hK_comp.image
    (hop.comp (continuous_const.prodMk (hop.comp (continuous_id.prodMk continuous_const))))
  obtain ⟨g, hg⟩ : ∃ g : X, g ∉ K' := by
    by_contra h
    exact hK'_comp.ne_univ (Set.eq_univ_iff_forall.mpr fun z ↦ not_not.mp fun hz ↦ h ⟨z, hz⟩)
  obtain ⟨s, hsS, hs_bound⟩ := hS g
  have hnotK : op (op (inv s) g) x ∉ K := fun hmem ↦ hg <| Set.mem_iUnion₂.mpr
    ⟨s, hsS, op (op (inv s) g) x, hmem, h_cancel s g x⟩
  have h1 : ‖f (op (op (inv s) g) x)‖ < ε / 2 := by
    simpa [Metric.mem_ball, dist_zero_right] using hK_out hnotK
  calc
    ‖f x‖ = ‖f (op (op (inv s) g) x) - (f (op (op (inv s) g) x) - f x)‖ := by simp
    _ ≤ ‖f (op (op (inv s) g) x)‖ + ‖f (op (op (inv s) g) x) - f x‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1.le (hs_bound x).le
    _ = ε := add_halves ε

/-- Every `C₀(G, E)` function on a noncompact topological group that is left-syndetically
almost-periodic vanishes identically. -/
theorem eq_zero_of_c0_of_isLeftSyndeticAlmostPeriodic {G : Type u} {E : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [NoncompactSpace G] [NormedAddCommGroup E]
    (f : C₀(G, E)) (hsyn : IsLeftSyndeticAlmostPeriodic (f : G → E)) : f = 0 :=
  eq_zero_of_c0_of_syndetic_aux (· * ·) Inv.inv (continuous_fst.mul continuous_snd)
    (fun s g x ↦ by rw [mul_inv_cancel_right, mul_inv_cancel_left]) f hsyn

/-- Additive counterpart of `eq_zero_of_c0_of_isLeftSyndeticAlmostPeriodic`. -/
theorem eq_zero_of_c0_of_isAddLeftSyndeticAlmostPeriodic {A : Type u} {E : Type v} [AddGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [NoncompactSpace A] [NormedAddCommGroup E]
    (f : C₀(A, E)) (hsyn : IsAddLeftSyndeticAlmostPeriodic (f : A → E)) : f = 0 :=
  eq_zero_of_c0_of_syndetic_aux (· + ·) Neg.neg (continuous_fst.add continuous_snd)
    (fun s g x ↦ by rw [add_neg_cancel_right, add_neg_cancel_left]) f hsyn

section NoncompactAndCompact

variable {G : Type u} {A : Type u} {E : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- On every noncompact topological group `G`, any function in `C₀(G, E)` that is Bohr
almost-periodic vanishes identically. -/
theorem bohrPeriodic_inter_c0_eq_zero_noncompact [NoncompactSpace G] [NormedAddCommGroup E]
    (f : C₀(G, E)) (hf : IsBohrAlmostPeriodic (f : G → E)) : f = 0 :=
  eq_zero_of_c0_of_isLeftSyndeticAlmostPeriodic f hf.isLeftSyndeticAlmostPeriodic

/-- Set-intersection form of `bohrPeriodic_inter_c0_eq_zero_noncompact`. -/
theorem bohrPeriodic_inter_c0_set_eq_singleton_zero_noncompact [NoncompactSpace G]
    [NormedAddCommGroup E] :
    {f : C₀(G, E) | IsBohrAlmostPeriodic (f : G → E)} = {0} := by
  ext f
  refine ⟨fun hf ↦ bohrPeriodic_inter_c0_eq_zero_noncompact f hf, fun hf ↦ ?_⟩
  subst hf; exact isBohrAlmostPeriodic_zero

/-- Additive counterpart of `bohrPeriodic_inter_c0_eq_zero_noncompact`. -/
theorem addBohrPeriodic_inter_c0_eq_zero_noncompact [NoncompactSpace A] [NormedAddCommGroup E]
    (f : C₀(A, E)) (hf : IsAddBohrAlmostPeriodic (f : A → E)) : f = 0 :=
  eq_zero_of_c0_of_isAddLeftSyndeticAlmostPeriodic f hf.isAddLeftSyndeticAlmostPeriodic

/-- Set-intersection form of `addBohrPeriodic_inter_c0_eq_zero_noncompact`. -/
theorem addBohrPeriodic_inter_c0_set_eq_singleton_zero_noncompact [NoncompactSpace A]
    [NormedAddCommGroup E] :
    {f : C₀(A, E) | IsAddBohrAlmostPeriodic (f : A → E)} = {0} := by
  ext f
  refine ⟨fun hf ↦ addBohrPeriodic_inter_c0_eq_zero_noncompact f hf, fun hf ↦ ?_⟩
  subst hf; exact isAddBohrAlmostPeriodic_zero

/-- Corollary for every infinite discrete group `G`: `AP(G) ∩ C₀(G, E) = {0}`. -/
theorem bohrPeriodic_inter_c0_eq_zero_discrete_infinite [DiscreteTopology G] [Infinite G]
    [NormedAddCommGroup E] (f : C₀(G, E)) (hf : IsBohrAlmostPeriodic (f : G → E)) : f = 0 :=
  have _ : NoncompactSpace G := not_compactSpace_iff.mp fun _ ↦ by
    have _ : Finite G := finite_of_compact_of_discrete
    exact not_finite G
  bohrPeriodic_inter_c0_eq_zero_noncompact f hf

/-- Additive corollary for every infinite discrete additive group `A`. -/
theorem addBohrPeriodic_inter_c0_eq_zero_discrete_infinite [DiscreteTopology A] [Infinite A]
    [NormedAddCommGroup E] (f : C₀(A, E)) (hf : IsAddBohrAlmostPeriodic (f : A → E)) : f = 0 :=
  have _ : NoncompactSpace A := not_compactSpace_iff.mp fun _ ↦ by
    have _ : Finite A := finite_of_compact_of_discrete
    exact not_finite A
  addBohrPeriodic_inter_c0_eq_zero_noncompact f hf

/-- Compact Hausdorff contrast: on a compact Hausdorff topological group `G`, Bohr
almost-periodicity coincides with continuity. -/
theorem isBohrAlmostPeriodic_iff_continuous_of_compact [CompactSpace G] [T2Space G]
    [TopologicalSpace E] (f : G → E) : IsBohrAlmostPeriodic f ↔ Continuous f := by
  constructor
  · rintro ⟨F, hF⟩
    have heq : f = F ∘ toUniversalBohrCompactification G := funext hF
    rw [heq]; exact (map_continuous F).comp (map_continuous (toUniversalBohrCompactification G))
  · intro hf
    let e := UniversalBohrCompactification.equivOfCompact G
    refine ⟨⟨f ∘ e, hf.comp e.continuous⟩, fun g ↦ ?_⟩
    exact congrArg f
      (UniversalBohrCompactification.equivOfCompact_toUniversalBohrCompactification g).symm

/-- Additive compact Hausdorff contrast: on a compact Hausdorff topological additive group `A`,
additive Bohr almost-periodicity coincides with continuity. -/
theorem isAddBohrAlmostPeriodic_iff_continuous_of_compact [CompactSpace A] [T2Space A]
    [TopologicalSpace E] (f : A → E) : IsAddBohrAlmostPeriodic f ↔ Continuous f := by
  constructor
  · rintro ⟨F, hF⟩
    have heq : f = F ∘ toAddUniversalBohrCompactification A := funext hF
    rw [heq]; exact (map_continuous F).comp (map_continuous (toAddUniversalBohrCompactification A))
  · intro hf
    let e := AddUniversalBohrCompactification.equivOfCompact A
    refine ⟨⟨f ∘ e, hf.comp e.continuous⟩, fun a ↦ ?_⟩
    exact congrArg f
      (AddUniversalBohrCompactification.equivOfCompact_toAddUniversalBohrCompactification a).symm

/-- Compact Hausdorff collapse `AP(G) = C(G) = C₀(G)`. -/
theorem compactGroup_bohrPeriodic_eq_continuous_eq_c0 [CompactSpace G] [T2Space G]
    [TopologicalSpace E] [Zero E] :
    {f : G → E | IsBohrAlmostPeriodic f} = {f : G → E | Continuous f} ∧
      {f : G → E | Continuous f} = Set.range (fun f : C₀(G, E) ↦ (f : G → E)) := by
  refine ⟨Set.ext isBohrAlmostPeriodic_iff_continuous_of_compact, Set.ext fun f ↦ ?_⟩
  exact ⟨fun hf ↦ ⟨ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty ⟨f, hf⟩, rfl⟩,
    fun ⟨g, hg⟩ ↦ hg ▸ map_continuous g⟩

/-- Additive compact Hausdorff collapse `AP(A) = C(A) = C₀(A)`. -/
theorem compactAddGroup_bohrPeriodic_eq_continuous_eq_c0 [CompactSpace A] [T2Space A]
    [TopologicalSpace E] [Zero E] :
    {f : A → E | IsAddBohrAlmostPeriodic f} = {f : A → E | Continuous f} ∧
      {f : A → E | Continuous f} = Set.range (fun f : C₀(A, E) ↦ (f : A → E)) := by
  refine ⟨Set.ext isAddBohrAlmostPeriodic_iff_continuous_of_compact, Set.ext fun f ↦ ?_⟩
  exact ⟨fun hf ↦ ⟨ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty ⟨f, hf⟩, rfl⟩,
    fun ⟨g, hg⟩ ↦ hg ▸ map_continuous g⟩

end NoncompactAndCompact

/-- Corollary for `TopologicalGroup.DiscreteGroup G` with `[Infinite G]`. -/
theorem bohrPeriodic_inter_c0_eq_zero_discreteGroup {G : Type u} {E : Type v} [Group G]
    [Infinite G] [NormedAddCommGroup E] (f : C₀(TopologicalGroup.DiscreteGroup G, E))
    (hf : IsBohrAlmostPeriodic (f : TopologicalGroup.DiscreteGroup G → E)) : f = 0 :=
  bohrPeriodic_inter_c0_eq_zero_discrete_infinite f hf

/-- Additive corollary for `TopologicalAddGroup.DiscreteAddGroup A` with `[Infinite A]`. -/
theorem addBohrPeriodic_inter_c0_eq_zero_discreteAddGroup {A : Type u} {E : Type v} [AddGroup A]
    [Infinite A] [NormedAddCommGroup E] (f : C₀(TopologicalAddGroup.DiscreteAddGroup A, E))
    (hf : IsAddBohrAlmostPeriodic (f : TopologicalAddGroup.DiscreteAddGroup A → E)) : f = 0 :=
  addBohrPeriodic_inter_c0_eq_zero_discrete_infinite f hf

end BohrAlmostPeriodic

/-! ### Section 5: Concrete Positive and Negative Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Positive witness on `Circle`: the inclusion `z ↦ (z : ℂ)` is a nonzero element of
`C₀(Circle, ℂ)` that is simultaneously Bohr almost-periodic. -/
theorem circle_exists_nonzero_c0_bohrPeriodic :
    ∃ f : C₀(Circle, ℂ), f ≠ 0 ∧ IsBohrAlmostPeriodic (f : Circle → ℂ) := by
  let f : C₀(Circle, ℂ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
    ⟨fun z : Circle ↦ (z : ℂ), continuous_subtype_val⟩
  refine ⟨f, ?_,
    (isBohrAlmostPeriodic_iff_continuous_of_compact (f : Circle → ℂ)).mpr (map_continuous f)⟩
  intro h0
  have h1 : f 1 = 0 := congrArg (fun g : C₀(Circle, ℂ) ↦ g 1) h0
  change ((1 : Circle) : ℂ) = 0 at h1
  exact Circle.coe_ne_zero 1 h1

/-- Witness on `DiscreteGroup (Multiplicative ℤ)`: a nonzero `C₀` function (the delta at `1`) that
is not Bohr almost-periodic. -/
theorem discreteGroupInt_exists_nonzero_c0_not_bohrPeriodic :
    ∃ f : C₀(TopologicalGroup.DiscreteGroup (Multiplicative ℤ), ℂ),
      f ≠ 0 ∧
        ¬ IsBohrAlmostPeriodic (f : TopologicalGroup.DiscreteGroup (Multiplicative ℤ) → ℂ) := by
  classical
  let δ : C₀(TopologicalGroup.DiscreteGroup (Multiplicative ℤ), ℂ) :=
    ZeroAtInftyContinuousMap.single 1 1
  refine ⟨δ, ?_, fun hbohr ↦ ?_⟩
  · intro h0
    have h1 : δ 1 = 0 := congrArg (fun g : C₀(_, ℂ) ↦ g 1) h0
    dsimp [δ] at h1
    rw [ZeroAtInftyContinuousMap.single_eq_same] at h1
    exact one_ne_zero h1
  · have h0 := bohrPeriodic_inter_c0_eq_zero_discreteGroup δ hbohr
    have h1 : δ 1 = 0 := congrArg (fun g : C₀(_, ℂ) ↦ g 1) h0
    dsimp [δ] at h1
    rw [ZeroAtInftyContinuousMap.single_eq_same] at h1
    exact one_ne_zero h1

/-- Witness on `DiscreteGroup (Multiplicative ℤ)`: a nonzero Bohr almost-periodic function that is
not in `C₀`. -/
theorem discreteGroupInt_exists_nonzero_bohrPeriodic_not_c0 :
    ∃ f : TopologicalGroup.DiscreteGroup (Multiplicative ℤ) → ℂ,
      f ≠ 0 ∧ IsBohrAlmostPeriodic f ∧
        ¬ ∃ g : C₀(TopologicalGroup.DiscreteGroup (Multiplicative ℤ), ℂ), (g : _ → ℂ) = f := by
  let f : TopologicalGroup.DiscreteGroup (Multiplicative ℤ) → ℂ := Function.const _ (1 : ℂ)
  refine ⟨f, ?_, isBohrAlmostPeriodic_const 1, ?_⟩
  · intro h0
    exact one_ne_zero (congrFun h0 1)
  · rintro ⟨g, hg⟩
    have hg_bohr : IsBohrAlmostPeriodic (g : _ → ℂ) := by
      rw [hg]
      exact isBohrAlmostPeriodic_const 1
    have h0 := bohrPeriodic_inter_c0_eq_zero_discreteGroup g hg_bohr
    have h1 : g 1 = 0 := congrArg (fun k : C₀(_, ℂ) ↦ k 1) h0
    have h1' : f 1 = 0 := by rw [← hg]; exact h1
    exact one_ne_zero h1'

/-- Trivial intersection witness on `DiscreteGroup (Multiplicative ℤ)`. -/
theorem discreteGroupInt_bohrPeriodic_inter_c0_eq_singleton_zero :
    {f : C₀(TopologicalGroup.DiscreteGroup (Multiplicative ℤ), ℂ) |
      IsBohrAlmostPeriodic (f : _ → ℂ)} = {0} := by
  ext f
  refine ⟨fun hf ↦ bohrPeriodic_inter_c0_eq_zero_discreteGroup f hf, fun hf ↦ ?_⟩
  subst hf; exact isBohrAlmostPeriodic_zero

/-- Witness on additive `ℤ`: a nonzero `C₀(ℤ, ℂ)` function (the delta at `0`) that is not Bohr
almost-periodic. -/
theorem int_exists_nonzero_c0_not_addBohrPeriodic :
    ∃ f : C₀(ℤ, ℂ), f ≠ 0 ∧ ¬ IsAddBohrAlmostPeriodic (f : ℤ → ℂ) := by
  let δ : C₀(ℤ, ℂ) := ZeroAtInftyContinuousMap.single (0 : ℤ) (1 : ℂ)
  refine ⟨δ, ?_, fun hbohr ↦ ?_⟩
  · intro h0
    have h1 : δ 0 = 0 := congrArg (fun g : C₀(ℤ, ℂ) ↦ g 0) h0
    dsimp [δ] at h1
    rw [ZeroAtInftyContinuousMap.single_eq_same] at h1
    exact one_ne_zero h1
  · have h0 := addBohrPeriodic_inter_c0_eq_zero_discrete_infinite δ hbohr
    have h1 : δ 0 = 0 := congrArg (fun g : C₀(ℤ, ℂ) ↦ g 0) h0
    dsimp [δ] at h1
    rw [ZeroAtInftyContinuousMap.single_eq_same] at h1
    exact one_ne_zero h1

/-- Witness on additive `ℤ`: a nonzero non-constant Bohr almost-periodic character
`n ↦ Circle.exp (n : ℝ)` of unit modulus that is not in `C₀(ℤ, ℂ)`. -/
theorem int_exists_nonzero_addBohrPeriodic_not_c0 :
    ∃ f : ℤ → ℂ, f ≠ 0 ∧ IsAddBohrAlmostPeriodic f ∧
      ¬ ∃ g : C₀(ℤ, ℂ), (g : ℤ → ℂ) = f := by
  let χ : ℤ →ₜ+ Additive Circle :=
    { toFun := fun n ↦ Additive.ofMul (Circle.exp (n : ℝ))
      map_zero' := by simp [Circle.exp_zero]
      map_add' := fun m n ↦ by
        change Additive.ofMul (Circle.exp ((m + n : ℤ) : ℝ)) =
          Additive.ofMul (Circle.exp (m : ℝ)) + Additive.ofMul (Circle.exp (n : ℝ))
        push_cast; rw [Circle.exp_add]; rfl
      continuous_toFun := continuous_of_discreteTopology }
  let χb := AddUniversalBohrCompactification.lift χ
  let f : ℤ → ℂ := fun n ↦ ((Circle.exp (n : ℝ) : Circle) : ℂ)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro h0
    have h1 : f 0 = 0 := congrFun h0 0
    change ((Circle.exp ((0 : ℤ) : ℝ) : Circle) : ℂ) = 0 at h1
    rw [Int.cast_zero, Circle.exp_zero] at h1
    exact Circle.coe_ne_zero 1 h1
  · refine ⟨⟨fun x ↦ ((Additive.toMul (χb x) : Circle) : ℂ),
      continuous_subtype_val.comp (continuous_toMul.comp (map_continuous χb))⟩, fun n ↦ ?_⟩
    change f n = ((Additive.toMul (χb (toAddUniversalBohrCompactification ℤ n)) : Circle) : ℂ)
    rw [AddUniversalBohrCompactification.lift_toAddUniversalBohrCompactification]
    rfl
  · rintro ⟨g, hg⟩
    have hlim : Tendsto (fun n : ℤ ↦ ‖f n‖) (cocompact ℤ) (𝓝 0) := by
      simpa [hg] using (g.zero_at_infty').norm
    have hconst : (fun n : ℤ ↦ ‖f n‖) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ Circle.norm_coe (Circle.exp (n : ℝ))
    rw [hconst] at hlim
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim
    norm_num at h10

/-- Trivial intersection witness on additive `ℤ`. -/
theorem int_addBohrPeriodic_inter_c0_eq_singleton_zero :
    {f : C₀(ℤ, ℂ) | IsAddBohrAlmostPeriodic (f : ℤ → ℂ)} = {0} :=
  addBohrPeriodic_inter_c0_set_eq_singleton_zero_noncompact

/-- Trivial intersection witness on `TopologicalAddGroup.DiscreteAddGroup ℤ`. -/
theorem discreteAddGroupInt_addBohrPeriodic_inter_c0_eq_singleton_zero :
    {f : C₀(TopologicalAddGroup.DiscreteAddGroup ℤ, ℂ) |
      IsAddBohrAlmostPeriodic (f : _ → ℂ)} = {0} := by
  ext f
  refine ⟨fun hf ↦ addBohrPeriodic_inter_c0_eq_zero_discreteAddGroup f hf, fun hf ↦ ?_⟩
  subst hf; exact isAddBohrAlmostPeriodic_zero

end ConcreteWitnesses

end Topology.ZeroAtInftyStoneCechInterop

end
