module

public import PaperLib.Dynamics.Minimal.Equicontinuous.Basic
public import PaperLib.Dynamics.Minimal.Factor
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Dynamics.Transitive
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Prolongation Relations, Dynamical Cubes, and Regionally Proximal Relations

This module develops prolongation relations, $2$-dimensional dynamical cubes, fiber dynamical
cubes, cube slices, and cube-theoretic and classical uniform regionally proximal relations for
multiplicative and additive group actions:
1. Prolongation relations (`MulAction.prolongationRel`, `AddAction.prolongationRel`), closedness,
   monotonicity, diagonal invariance, subtype actions, and transitive saturation.
2. Dynamical $2$-cubes (`MulAction.dynamicalCubes`, `AddAction.dynamicalCubes`), swap symmetry
   (`Dynamics.cubeSwap`, `MulAction.image_cubeSwap_dynamicalCubes`), iterated prolongation
   (`Dynamics.cubePairHomeomorph`, `MulAction.dynamicalCubes_eq_image_prolongationRel`,
   `MulAction.dynamicalCubes_eq_subtype_prolongationRel`), congruence, and transitive saturation.
3. Fiber dynamical cubes (`MulAction.dynamicalCubeFiber`), cube slices
   (`MulAction.dynamicalCubeSlice`), and generic coincidence on a dense $G_\delta$ set
   (`MulAction.isGδ_and_dense_setOf_dynamicalCubeFiber_eq_slice`).
4. Cube and classical regional proximality (`MulAction.RegionallyProximal`,
   `MulAction.regionallyProximalRel`, `MulAction.IsClassicalRP`, `MulAction.classicalRPRel`),
   compact minimal equivalence (`MulAction.regionallyProximal_top_iff_isClassicalRP`),
   equicontinuous rigidity (`MulAction.IsUniformEquicontinuous.eq_of_isClassicalRP`,
   `MulAction.IsUniformEquicontinuous.eq_of_regionallyProximal_top`), and singleton-fiber factor
   lifting (`MulAction.exists_isClassicalRP_lift_of_exists_unique_fiber`,
   `MulAction.exists_regionallyProximal_lift_of_exists_unique_fiber`).
5. Concrete and `[Nontrivial]` separation and sharpness witnesses on `ZMod 2` and $[0, 1]$.

## Main declarations

- `Dynamics.cubeSwap`, `Dynamics.cubeSwapHomeomorph`, `Dynamics.cubePairHomeomorph`.
- `MulAction.prolongationRel`, `AddAction.prolongationRel`,
  `MulAction.prolongationRel_eq_univ_of_dense_orbit`,
  `MulAction.prolongationRel_eq_univ_of_isTopologicallyTransitive`.
- `MulAction.dynamicalCubes`, `AddAction.dynamicalCubes`,
  `MulAction.image_cubeSwap_dynamicalCubes`, `MulAction.dynamicalCubes_eq_image_prolongationRel`,
  `MulAction.dynamicalCubes_eq_subtype_prolongationRel`, `MulAction.dynamicalCubes_congr_left`,
  `MulAction.dynamicalCubes_congr_right`,
  `MulAction.dynamicalCubes_eq_top_left_of_prolongationRel_eq_univ`,
  `MulAction.dynamicalCubes_eq_top_top_of_prolongationRel_eq_univ`.
- `MulAction.dynamicalCubeFiber`, `MulAction.dynamicalCubeSlice`,
  `MulAction.dynamicalCubeFiber_subset_dynamicalCubeSlice`,
  `MulAction.isGδ_and_dense_setOf_dynamicalCubeFiber_eq_slice`.
- `MulAction.RegionallyProximal`, `MulAction.regionallyProximalRel`, `MulAction.IsClassicalRP`,
  `MulAction.classicalRPRel`, `MulAction.RegionallyProximal.isClassicalRP`,
  `MulAction.IsClassicalRP.regionallyProximal_of_isMinimal`,
  `MulAction.regionallyProximal_top_iff_isClassicalRP`,
  `MulAction.IsUniformEquicontinuous.eq_of_isClassicalRP`,
  `MulAction.IsUniformEquicontinuous.eq_of_regionallyProximal_top`,
  `MulAction.exists_isClassicalRP_lift_of_exists_unique_fiber`,
  `MulAction.exists_regionallyProximal_lift_of_exists_unique_fiber`.
- `Dynamics.sqIccOneHomeomorph`, `AddAction.prolongationRel_top_zmodShift_two_eq_univ`,
  `AddAction.regionallyProximal_top_zmodShift_two_iff`,
  `AddAction.prolongationRel_top_refl_zmod_two_ne_univ`,
  `Dynamics.isClassicalRP_int_sqIccOne_zero_half`,
  `Dynamics.not_regionallyProximal_int_sqIccOne_zero_half`.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped Pointwise Topology Uniformity

/-! ### Section 1: Cube Coordinate Operations and Homeomorphisms -/

namespace Dynamics

/-- The coordinate-swap involution $(a, b, c, d) \mapsto (a, c, b, d)$ on $X^4$. -/
def cubeSwap {X : Type*} (q : X × X × X × X) : X × X × X × X := (q.1, q.2.2.1, q.2.1, q.2.2.2)

theorem cubeSwap_def {X : Type*} (q : X × X × X × X) :
    cubeSwap q = (q.1, q.2.2.1, q.2.1, q.2.2.2) := rfl

@[simp, grind =]
theorem cubeSwap_apply {X : Type*} (a b c d : X) : cubeSwap (a, b, c, d) = (a, c, b, d) := rfl

@[simp, grind =]
theorem cubeSwap_cubeSwap {X : Type*} (q : X × X × X × X) : cubeSwap (cubeSwap q) = q := rfl

/-- `Dynamics.cubeSwap` is involutive (`Function.Involutive`). -/
theorem involutive_cubeSwap (X : Type*) : Involutive (cubeSwap (X := X)) := cubeSwap_cubeSwap

@[continuity, fun_prop]
theorem continuous_cubeSwap {X : Type*} [TopologicalSpace X] : Continuous (cubeSwap (X := X)) := by
  unfold cubeSwap; fun_prop

/-- Self-inverse homeomorphism packaging `Dynamics.cubeSwap` on $X^4$. -/
def cubeSwapHomeomorph (X : Type*) [TopologicalSpace X] : (X × X × X × X) ≃ₜ (X × X × X × X) where
  toFun := cubeSwap
  invFun := cubeSwap
  left_inv := cubeSwap_cubeSwap
  right_inv := cubeSwap_cubeSwap

@[simp, grind =]
theorem cubeSwapHomeomorph_apply {X : Type*} [TopologicalSpace X] (q : X × X × X × X) :
    cubeSwapHomeomorph X q = cubeSwap q := rfl

@[simp, grind =]
theorem cubeSwapHomeomorph_symm_apply {X : Type*} [TopologicalSpace X] (q : X × X × X × X) :
    (cubeSwapHomeomorph X).symm q = cubeSwap q := rfl

/-- Canonical reindexing homeomorphism $((a, b), (c, d)) \mapsto (a, b, c, d)$ onto $X^4$. -/
def cubePairHomeomorph (X : Type*) [TopologicalSpace X] : (X × X) × (X × X) ≃ₜ X × X × X × X where
  toFun p := (p.1.1, p.1.2, p.2.1, p.2.2)
  invFun q := ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem cubePairHomeomorph_def {X : Type*} [TopologicalSpace X] (p : (X × X) × (X × X)) :
    cubePairHomeomorph X p = (p.1.1, p.1.2, p.2.1, p.2.2) := rfl

@[simp, grind =]
theorem cubePairHomeomorph_apply {X : Type*} [TopologicalSpace X] (p : (X × X) × (X × X)) :
    cubePairHomeomorph X p = (p.1.1, p.1.2, p.2.1, p.2.2) := rfl

@[simp, grind =]
theorem cubePairHomeomorph_symm_apply {X : Type*} [TopologicalSpace X] (q : X × X × X × X) :
    (cubePairHomeomorph X).symm q = ((q.1, q.2.1), (q.2.2.1, q.2.2.2)) := rfl

end Dynamics

/-! ### Section 2: Prolongation Relations -/

namespace MulAction

open Dynamics

section ProlongationGroup

variable {G : Type*} [Group G]

/-- The *prolongation relation* $\overline{\{(x, g \cdot x) \mid x \in X,\; g \in H\}}$ on $X^2$. -/
@[to_additive /-- The *prolongation relation* $\overline{\{(x, g +_v x) \mid x \in X,\; g \in H\}}$
on $X^2$. -/]
def prolongationRel (H : Subgroup G) (X : Type*) [TopologicalSpace X] [SMul G X] : Set (X × X) :=
  closure {p | ∃ g ∈ H, p.2 = g • p.1}

@[to_additive]
theorem prolongationRel_def (H : Subgroup G) (X : Type*) [TopologicalSpace X] [SMul G X] :
    prolongationRel H X = closure {p | ∃ g ∈ H, p.2 = g • p.1} := rfl

/-- `MulAction.prolongationRel H X` is closed in $X \times X$. -/
@[to_additive]
theorem isClosed_prolongationRel (H : Subgroup G) (X : Type*) [TopologicalSpace X] [SMul G X] :
    IsClosed (prolongationRel H X) := isClosed_closure

variable {X : Type*} [TopologicalSpace X]

@[to_additive]
theorem mem_prolongationRel_iff [SMul G X] {H : Subgroup G} {p : X × X} :
    p ∈ prolongationRel H X ↔ p ∈ closure {q | ∃ g ∈ H, q.2 = g • q.1} := Iff.rfl

@[to_additive]
theorem mem_prolongationRel_iff_nhds [SMul G X] {H : Subgroup G} {p : X × X} :
    p ∈ prolongationRel H X ↔ ∀ U ∈ 𝓝 p.1, ∀ V ∈ 𝓝 p.2, ∃ z ∈ U, ∃ g ∈ H, g • z ∈ V := by
  rw [mem_prolongationRel_iff, mem_closure_iff_nhds_basis ((𝓝 p.1).basis_sets.prod_nhds
    (𝓝 p.2).basis_sets)]
  exact ⟨fun h U hU V hV ↦
      let ⟨⟨z, _⟩, ⟨g, hgH, hgw⟩, hzU, hwV⟩ := h (U, V) ⟨hU, hV⟩; ⟨z, hzU, g, hgH, hgw ▸ hwV⟩,
    fun h ⟨U, V⟩ ⟨hU, hV⟩ ↦
      let ⟨z, hzU, g, hgH, hgzV⟩ := h U hU V hV; ⟨(z, g • z), ⟨g, hgH, rfl⟩, hzU, hgzV⟩⟩

@[to_additive]
theorem mem_prolongationRel_iff_isOpen [SMul G X] {H : Subgroup G} {p : X × X} :
    p ∈ prolongationRel H X ↔ ∀ U V : Set X, IsOpen U → p.1 ∈ U → IsOpen V → p.2 ∈ V →
      ∃ z ∈ U, ∃ g ∈ H, g • z ∈ V := by
  rw [mem_prolongationRel_iff_nhds]
  refine ⟨fun h U V hUo hpU hVo hpV ↦ h U (hUo.mem_nhds hpU) V (hVo.mem_nhds hpV),
    fun h U hU V hV ↦ ?_⟩
  obtain ⟨U', hU'sub, hU'o, hpU'⟩ := mem_nhds_iff.mp hU
  obtain ⟨V', hV'sub, hV'o, hpV'⟩ := mem_nhds_iff.mp hV
  obtain ⟨z, hzU', g, hgH, hgzV'⟩ := h U' V' hU'o hpU' hV'o hpV'
  exact ⟨z, hU'sub hzU', g, hgH, hV'sub hgzV'⟩

/-- Every orbit-graph pair $(x, g \cdot x)$ with $g \in H$ belongs to `prolongationRel H X`. -/
@[to_additive]
theorem smul_pair_mem_prolongationRel [SMul G X] {H : Subgroup G} {g : G} (hg : g ∈ H) (x : X) :
    (x, g • x) ∈ prolongationRel H X := subset_closure ⟨g, hg, rfl⟩

@[to_additive (attr := simp)]
theorem self_mem_prolongationRel [MulAction G X] (H : Subgroup G) (x : X) :
    (x, x) ∈ prolongationRel H X := by
  simpa only [one_smul] using smul_pair_mem_prolongationRel H.one_mem x

/-- The diagonal $\Delta_X$ is contained in `MulAction.prolongationRel H X`. -/
@[to_additive]
theorem diagonal_subset_prolongationRel [MulAction G X] (H : Subgroup G) :
    Set.diagonal X ⊆ prolongationRel H X := by
  rintro ⟨x, y⟩ hxy; exact (show x = y from hxy) ▸ self_mem_prolongationRel H x

/-- Subgroup monotonicity of `MulAction.prolongationRel`. -/
@[to_additive]
theorem prolongationRel_mono [SMul G X] {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    prolongationRel H₁ X ⊆ prolongationRel H₂ X := closure_mono fun _ ⟨g, hg, hp⟩ ↦ ⟨g, h hg, hp⟩

/-- If $X$ admits a point with dense $H$-orbit, then `prolongationRel H X = Set.univ`. -/
@[to_additive]
theorem prolongationRel_eq_univ_of_dense_orbit [MulAction G X] {H : Subgroup G}
    (hdense : ∃ x : X, Dense (MulAction.orbit H x)) : prolongationRel H X = Set.univ := by
  obtain ⟨x₀, hx₀⟩ := hdense
  refine eq_univ_of_forall fun p ↦ mem_prolongationRel_iff_isOpen.mpr fun U V hUo hpU hVo hpV ↦ ?_
  obtain ⟨_, hz₁U, h₁, rfl⟩ := hx₀.inter_open_nonempty U hUo ⟨p.1, hpU⟩
  obtain ⟨_, hz₂V, h₂, rfl⟩ := hx₀.inter_open_nonempty V hVo ⟨p.2, hpV⟩
  exact ⟨(h₁ : G) • x₀, hz₁U, (h₂ : G) * (h₁ : G)⁻¹, H.mul_mem h₂.2 (H.inv_mem h₁.2),
    by rw [mul_smul, inv_smul_smul]; exact hz₂V⟩

/-- If $H \le G$ acts topologically transitively on $X$, then `prolongationRel H X = Set.univ`. -/
@[to_additive]
theorem prolongationRel_eq_univ_of_isTopologicallyTransitive [MulAction G X] (H : Subgroup G)
    [IsTopologicallyTransitive H X] : prolongationRel H X = Set.univ :=
  eq_univ_of_forall fun p ↦ mem_prolongationRel_iff_isOpen.mpr fun _ _ hUo hpU hVo hpV ↦
    let ⟨h, _, ⟨z, hzU, rfl⟩, hhzV⟩ :=
      IsTopologicallyTransitive.exists_smul_inter (M := H) hUo ⟨p.1, hpU⟩ hVo ⟨p.2, hpV⟩
    ⟨z, hzU, (h : G), h.2, hhzV⟩

/-- If $G$ acts topologically transitively on $X$, then `prolongationRel ⊤ X = Set.univ`. -/
@[to_additive]
theorem prolongationRel_top_eq_univ_of_isTopologicallyTransitive [MulAction G X]
    [IsTopologicallyTransitive G X] : prolongationRel (⊤ : Subgroup G) X = Set.univ := by
  have _ : IsTopologicallyTransitive (⊤ : Subgroup G) X := ⟨fun hUo hUne hVo hVne ↦
    let ⟨g, hg⟩ := IsTopologicallyTransitive.exists_smul_inter (M := G) hUo hUne hVo hVne
    ⟨⟨g, Subgroup.mem_top g⟩, hg⟩⟩
  exact prolongationRel_eq_univ_of_isTopologicallyTransitive (⊤ : Subgroup G)

end ProlongationGroup

section ProlongationCommGroup

variable {G X : Type*} [CommGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Under a pointwise continuous commutative group action, `prolongationRel H X` is invariant under
simultaneous diagonal translation by every $g \in G$. -/
@[to_additive]
theorem smul_mem_prolongationRel {H : Subgroup G} (g : G) {p : X × X}
    (hp : p ∈ prolongationRel H X) : g • p ∈ prolongationRel H X := by
  refine closure_minimal ?_ ((isClosed_prolongationRel H X).preimage (continuous_const_smul g)) hp
  rintro ⟨x, y⟩ ⟨h, hhH, hy⟩
  dsimp only at hy; subst hy; change (g • x, g • (h • x)) ∈ prolongationRel H X
  rw [← mul_smul, mul_comm, mul_smul]; exact smul_pair_mem_prolongationRel hhH (g • x)

@[to_additive]
theorem smul_mem_prolongationRel_iff {H : Subgroup G} (g : G) {p : X × X} :
    g • p ∈ prolongationRel H X ↔ p ∈ prolongationRel H X :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using smul_mem_prolongationRel g⁻¹ h,
    smul_mem_prolongationRel g⟩

/-- Diagonal $G$-action on `prolongationRel H X` induced by commutativity of $G$. -/
@[to_additive /-- Diagonal additive $G$-action on `AddAction.prolongationRel H X`. -/]
instance instSMulProlongationRel (H : Subgroup G) : SMul G (prolongationRel H X) where
  smul g p := ⟨g • p.1, smul_mem_prolongationRel g p.2⟩

@[to_additive (attr := simp, grind =)]
theorem coe_smul_prolongationRel {H : Subgroup G} (g : G) (p : prolongationRel H X) :
    ((g • p : prolongationRel H X) : X × X) = g • (p : X × X) := rfl

/-- `MulAction G` instance on `prolongationRel H X`. -/
@[to_additive /-- `AddAction G` instance on `AddAction.prolongationRel H X`. -/]
instance instMulActionProlongationRel (H : Subgroup G) : MulAction G (prolongationRel H X) :=
  Subtype.val_injective.mulAction _ coe_smul_prolongationRel

/-- Pointwise continuity of the diagonal $G$-action on `prolongationRel H X`. -/
@[to_additive /-- Pointwise continuity of the diagonal action on `prolongationRel H X`. -/]
instance instContinuousConstSMulProlongationRel (H : Subgroup G) :
    ContinuousConstSMul G (prolongationRel H X) where
  continuous_const_smul g :=
    (continuous_const_smul g).subtype_map fun _ hp ↦ smul_mem_prolongationRel g hp

end ProlongationCommGroup

/-! ### Section 3: Two-Dimensional Dynamical Cubes and Iterated Prolongation -/

section DynamicalCubesGroup

variable {G : Type*} [Group G]

/-- The space of $(H_1, H_2)$-*dynamical $2$-cubes* $\overline{\{(x, g_1 \cdot x, g_2 \cdot x,
(g_1 g_2) \cdot x) \mid x \in X,\; g_1 \in H_1,\; g_2 \in H_2\}} \subseteq X^4$. -/
@[to_additive /-- The space of $(H_1, H_2)$-*dynamical $2$-cubes* $\overline{\{(x, g_1 +_v x,
g_2 +_v x, (g_1 + g_2) +_v x) \mid x \in X,\; g_1 \in H_1,\; g_2 \in H_2\}} \subseteq X^4$. -/]
def dynamicalCubes (H₁ H₂ : Subgroup G) (X : Type*) [TopologicalSpace X] [SMul G X] :
    Set (X × X × X × X) :=
  closure {q | ∃ (x : X) (g₁ g₂ : G), g₁ ∈ H₁ ∧ g₂ ∈ H₂ ∧ q = (x, g₁ • x, g₂ • x, (g₁ * g₂) • x)}

@[to_additive]
theorem dynamicalCubes_def (H₁ H₂ : Subgroup G) (X : Type*) [TopologicalSpace X] [SMul G X] :
    dynamicalCubes H₁ H₂ X = closure {q |
      ∃ (x : X) (g₁ g₂ : G), g₁ ∈ H₁ ∧ g₂ ∈ H₂ ∧ q = (x, g₁ • x, g₂ • x, (g₁ * g₂) • x)} := rfl

/-- `MulAction.dynamicalCubes H₁ H₂ X` is closed in $X^4$. -/
@[to_additive]
theorem isClosed_dynamicalCubes (H₁ H₂ : Subgroup G) (X : Type*) [TopologicalSpace X] [SMul G X] :
    IsClosed (dynamicalCubes H₁ H₂ X) := isClosed_closure

variable {X : Type*} [TopologicalSpace X]

@[to_additive]
theorem mem_dynamicalCubes_iff [SMul G X] {H₁ H₂ : Subgroup G} {q : X × X × X × X} :
    q ∈ dynamicalCubes H₁ H₂ X ↔ q ∈ closure {r |
      ∃ (x : X) (g₁ g₂ : G), g₁ ∈ H₁ ∧ g₂ ∈ H₂ ∧ r = (x, g₁ • x, g₂ • x, (g₁ * g₂) • x)} := Iff.rfl

/-- Every elementary orbit cube belongs to `dynamicalCubes H₁ H₂ X`. -/
@[to_additive]
theorem cube_mem_dynamicalCubes [SMul G X] {H₁ H₂ : Subgroup G} {g₁ g₂ : G}
    (hg₁ : g₁ ∈ H₁) (hg₂ : g₂ ∈ H₂) (x : X) :
    (x, g₁ • x, g₂ • x, (g₁ * g₂) • x) ∈ dynamicalCubes H₁ H₂ X :=
  subset_closure ⟨x, g₁, g₂, hg₁, hg₂, rfl⟩

@[to_additive (attr := simp)]
theorem self_mem_dynamicalCubes [MulAction G X] (H₁ H₂ : Subgroup G) (x : X) :
    (x, x, x, x) ∈ dynamicalCubes H₁ H₂ X := by
  simpa only [one_mul, one_smul] using cube_mem_dynamicalCubes H₁.one_mem H₂.one_mem x

/-- Joint subgroup monotonicity of `MulAction.dynamicalCubes`. -/
@[to_additive]
theorem dynamicalCubes_mono [SMul G X] {H₁ H₁' H₂ H₂' : Subgroup G}
    (h₁ : H₁' ≤ H₁) (h₂ : H₂' ≤ H₂) : dynamicalCubes H₁' H₂' X ⊆ dynamicalCubes H₁ H₂ X :=
  closure_mono fun _ ⟨x, g₁, g₂, hg₁, hg₂, hq⟩ ↦ ⟨x, g₁, g₂, h₁ hg₁, h₂ hg₂, hq⟩

end DynamicalCubesGroup

section DynamicalCubesCommGroupSwap

variable {G X : Type*} [CommGroup G] [TopologicalSpace X] [SMul G X]

/-- **Swap symmetry of dynamical $2$-cubes**: for a commutative group $G$, exchanging the middle
two coordinates maps $\mathbf{Q}_{H_1, H_2}(X)$ onto $\mathbf{Q}_{H_2, H_1}(X)$. -/
@[to_additive]
theorem image_cubeSwap_dynamicalCubes (H₁ H₂ : Subgroup G) :
    cubeSwap '' dynamicalCubes H₁ H₂ X = dynamicalCubes H₂ H₁ X := by
  change cubeSwapHomeomorph X '' closure _ = closure _
  rw [(cubeSwapHomeomorph X).image_closure]
  refine congrArg closure (Set.ext fun q ↦ ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, g₁, g₂, hg₁, hg₂, rfl⟩, rfl⟩
    exact ⟨x, g₂, g₁, hg₂, hg₁, by rw [cubeSwapHomeomorph_apply, cubeSwap_apply, mul_comm]⟩
  · rintro ⟨x, g₁, g₂, hg₁, hg₂, rfl⟩
    exact ⟨(x, g₂ • x, g₁ • x, (g₂ * g₁) • x), ⟨x, g₂, g₁, hg₂, hg₁, rfl⟩,
      by rw [cubeSwapHomeomorph_apply, cubeSwap_apply, mul_comm]⟩

@[to_additive]
theorem mem_dynamicalCubes_swap_iff {H₁ H₂ : Subgroup G} {q : X × X × X × X} :
    cubeSwap q ∈ dynamicalCubes H₁ H₂ X ↔ q ∈ dynamicalCubes H₂ H₁ X := by
  rw [← image_cubeSwap_dynamicalCubes H₂ H₁, (involutive_cubeSwap X).injective.mem_set_image]

end DynamicalCubesCommGroupSwap

section DynamicalCubesIteratedProlongation

variable {G X : Type*} [CommGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Diagonal $G$-invariance of `MulAction.dynamicalCubes H₁ H₂ X`. -/
@[to_additive]
theorem smul_mem_dynamicalCubes {H₁ H₂ : Subgroup G} (g : G) {q : X × X × X × X}
    (hq : q ∈ dynamicalCubes H₁ H₂ X) : g • q ∈ dynamicalCubes H₁ H₂ X := by
  refine closure_minimal ?_ ((isClosed_dynamicalCubes H₁ H₂ X).preimage (continuous_const_smul g))
    hq
  rintro _ ⟨x, g₁, g₂, hg₁, hg₂, rfl⟩
  change (g • x, g • (g₁ • x), g • (g₂ • x), g • ((g₁ * g₂) • x)) ∈ dynamicalCubes H₁ H₂ X
  have hcomm : ∀ k : G, g • (k • x) = k • (g • x) := fun k ↦ by rw [← mul_smul, mul_comm, mul_smul]
  rw [hcomm g₁, hcomm g₂, hcomm (g₁ * g₂)]; exact cube_mem_dynamicalCubes hg₁ hg₂ (g • x)

@[to_additive]
theorem smul_mem_dynamicalCubes_iff {H₁ H₂ : Subgroup G} (g : G) {q : X × X × X × X} :
    g • q ∈ dynamicalCubes H₁ H₂ X ↔ q ∈ dynamicalCubes H₁ H₂ X :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using smul_mem_dynamicalCubes g⁻¹ h,
    smul_mem_dynamicalCubes g⟩

/-- **Iterated prolongation decomposition of dynamical $2$-cubes**: $\mathbf{Q}_{H_1, H_2}(X)$ is
the image under `Dynamics.cubePairHomeomorph X` of the closure of the $H_2$-orbit graph over
`prolongationRel H₁ X`. -/
@[to_additive]
theorem dynamicalCubes_eq_image_prolongationRel (H₁ H₂ : Subgroup G) :
    dynamicalCubes H₁ H₂ X = cubePairHomeomorph X '' closure
      {p : (X × X) × (X × X) | p.1 ∈ prolongationRel H₁ X ∧ ∃ g₂ ∈ H₂, p.2 = g₂ • p.1} := by
  rw [(cubePairHomeomorph X).image_closure]
  refine Subset.antisymm (closure_mono ?_) (closure_minimal ?_ (isClosed_dynamicalCubes H₁ H₂ X))
  · rintro _ ⟨x, g₁, g₂, hg₁, hg₂, rfl⟩
    refine ⟨((x, g₁ • x), (g₂ • x, (g₁ * g₂) • x)), ⟨smul_pair_mem_prolongationRel hg₁ x,
      g₂, hg₂, ?_⟩, rfl⟩
    change (g₂ • x, (g₁ * g₂) • x) = (g₂ • x, g₂ • (g₁ • x)); rw [← mul_smul, mul_comm]
  · rintro _ ⟨⟨p₁, p₂⟩, ⟨hp₁, g₂, hg₂, hp₂⟩, rfl⟩
    dsimp only at hp₁ hp₂; subst hp₂
    have hφc : Continuous (fun r : X × X ↦ (r.1, r.2, g₂ • r.1, g₂ • r.2)) := by fun_prop
    refine closure_minimal ?_ ((isClosed_dynamicalCubes H₁ H₂ X).preimage hφc) hp₁
    rintro ⟨x, y⟩ ⟨g₁, hg₁, hy⟩
    dsimp only at hy; subst hy; change (x, g₁ • x, g₂ • x, g₂ • (g₁ • x)) ∈ dynamicalCubes H₁ H₂ X
    rw [← mul_smul, mul_comm g₂ g₁]; exact cube_mem_dynamicalCubes hg₁ hg₂ x

/-- **Subtype iterated prolongation decomposition**: `dynamicalCubes H₁ H₂ X` equals the image of
`prolongationRel H₂ (prolongationRel H₁ X)` under the canonical embedding into $X^4$. -/
@[to_additive]
theorem dynamicalCubes_eq_subtype_prolongationRel (H₁ H₂ : Subgroup G) :
    dynamicalCubes H₁ H₂ X = (cubePairHomeomorph X ∘ Prod.map Subtype.val Subtype.val) ''
      prolongationRel H₂ (prolongationRel H₁ X) := by
  rw [dynamicalCubes_eq_image_prolongationRel, image_comp]
  refine congrArg (cubePairHomeomorph X '' ·) ?_
  have hce := (isClosed_prolongationRel H₁ X).isClosedEmbedding_subtypeVal.prodMap
    (isClosed_prolongationRel H₁ X).isClosedEmbedding_subtypeVal
  rw [prolongationRel_def H₂, ← hce.closure_image_eq]
  refine congrArg closure (Set.ext fun ⟨p₁, p₂⟩ ↦ ⟨?_, ?_⟩)
  · rintro ⟨hp₁, g₂, hg₂, hp₂⟩
    dsimp only at hp₁ hp₂; subst hp₂; exact ⟨(⟨p₁, hp₁⟩, g₂ • ⟨p₁, hp₁⟩), ⟨g₂, hg₂, rfl⟩, rfl⟩
  · rintro ⟨⟨q₁, q₂⟩, ⟨g₂, hg₂, hq₂⟩, heq⟩
    dsimp only [Prod.map_apply] at hq₂ heq; subst hq₂
    injection heq with h1 h2; subst h1 h2; exact ⟨q₁.2, g₂, hg₂, rfl⟩

/-- Left prolongation congruence of dynamical cubes. -/
@[to_additive]
theorem dynamicalCubes_congr_left {H₁ H₁' : Subgroup G} (H₂ : Subgroup G)
    (h : prolongationRel H₁ X = prolongationRel H₁' X) :
    dynamicalCubes H₁ H₂ X = dynamicalCubes H₁' H₂ X := by
  simp_rw [dynamicalCubes_eq_image_prolongationRel, h]

/-- Right prolongation congruence of dynamical cubes. -/
@[to_additive]
theorem dynamicalCubes_congr_right (H₁ : Subgroup G) {H₂ H₂' : Subgroup G}
    (h : prolongationRel H₂ X = prolongationRel H₂' X) :
    dynamicalCubes H₁ H₂ X = dynamicalCubes H₁ H₂' X := by
  rw [← image_cubeSwap_dynamicalCubes H₂ H₁, ← image_cubeSwap_dynamicalCubes H₂' H₁,
    dynamicalCubes_congr_left H₁ h]

/-- If $\mathrm{RP}_H(X) = X \times X$, then $\mathbf{Q}_{H, K}(X) = \mathbf{Q}_{\top, K}(X)$. -/
@[to_additive]
theorem dynamicalCubes_eq_top_left_of_prolongationRel_eq_univ {H : Subgroup G}
    (h : prolongationRel H X = Set.univ) (K : Subgroup G) :
    dynamicalCubes H K X = dynamicalCubes ⊤ K X :=
  dynamicalCubes_congr_left K <| h.trans <| (eq_univ_iff_forall.mpr fun p ↦
    prolongationRel_mono (le_top : H ≤ ⊤) (h.symm ▸ mem_univ p)).symm

/-- If $\mathrm{RP}_K(X) = X \times X$, then $\mathbf{Q}_{H, K}(X) = \mathbf{Q}_{H, \top}(X)$. -/
@[to_additive]
theorem dynamicalCubes_eq_top_right_of_prolongationRel_eq_univ (H : Subgroup G) {K : Subgroup G}
    (h : prolongationRel K X = Set.univ) : dynamicalCubes H K X = dynamicalCubes H ⊤ X := by
  rw [← image_cubeSwap_dynamicalCubes K H, ← image_cubeSwap_dynamicalCubes ⊤ H,
    dynamicalCubes_eq_top_left_of_prolongationRel_eq_univ h H]

/-- If $\mathrm{RP}_H(X) = X \times X$, then $\mathbf{Q}_{H, H}(X) = \mathbf{Q}_{\top, \top}(X)$. -/
@[to_additive]
theorem dynamicalCubes_eq_top_top_of_prolongationRel_eq_univ {H : Subgroup G}
    (h : prolongationRel H X = Set.univ) :
    dynamicalCubes H H X = dynamicalCubes (⊤ : Subgroup G) ⊤ X :=
  (dynamicalCubes_eq_top_left_of_prolongationRel_eq_univ h H).trans
    (dynamicalCubes_eq_top_right_of_prolongationRel_eq_univ ⊤ h)

/-- If $H \le G$ acts topologically transitively on $X$, then
$\mathbf{Q}_{H, K}(X) = \mathbf{Q}_{\top, K}(X)$. -/
@[to_additive]
theorem dynamicalCubes_eq_top_left_of_isTopologicallyTransitive (H K : Subgroup G)
    [IsTopologicallyTransitive H X] : dynamicalCubes H K X = dynamicalCubes ⊤ K X :=
  dynamicalCubes_eq_top_left_of_prolongationRel_eq_univ
    (prolongationRel_eq_univ_of_isTopologicallyTransitive H) K

/-- If $H \le G$ acts topologically transitively on $X$, then
$\mathbf{Q}_{H, H}(X) = \mathbf{Q}_{\top, \top}(X)$. -/
@[to_additive]
theorem dynamicalCubes_eq_top_top_of_isTopologicallyTransitive (H : Subgroup G)
    [IsTopologicallyTransitive H X] :
    dynamicalCubes H H X = dynamicalCubes (⊤ : Subgroup G) ⊤ X :=
  dynamicalCubes_eq_top_top_of_prolongationRel_eq_univ
    (prolongationRel_eq_univ_of_isTopologicallyTransitive H)

end DynamicalCubesIteratedProlongation

/-! ### Section 4: Fiber Dynamical Cubes, Cube Slices, and Generic Coincidence -/

section FiberAndSlice

variable {G X : Type*} [Group G] [TopologicalSpace X]

/-- The *fiber dynamical cube* $\overline{\{(g_1 \cdot x, g_2 \cdot x, (g_1 g_2) \cdot x) \mid
g_1 \in H_1,\; g_2 \in H_2\}} \subseteq X^3$ rooted at $x \in X$. -/
@[to_additive /-- The *fiber dynamical cube* $\overline{\{(g_1 +_v x, g_2 +_v x, (g_1 + g_2) +_v x)
\mid g_1 \in H_1,\; g_2 \in H_2\}} \subseteq X^3$ rooted at $x \in X$. -/]
def dynamicalCubeFiber [SMul G X] (H₁ H₂ : Subgroup G) (x : X) : Set (X × X × X) :=
  closure {t | ∃ g₁ ∈ H₁, ∃ g₂ ∈ H₂, t = (g₁ • x, g₂ • x, (g₁ * g₂) • x)}

@[to_additive]
theorem dynamicalCubeFiber_def [SMul G X] (H₁ H₂ : Subgroup G) (x : X) :
    dynamicalCubeFiber H₁ H₂ x =
      closure {t | ∃ g₁ ∈ H₁, ∃ g₂ ∈ H₂, t = (g₁ • x, g₂ • x, (g₁ * g₂) • x)} := rfl

/-- `MulAction.dynamicalCubeFiber H₁ H₂ x` is closed in $X^3$. -/
@[to_additive]
theorem isClosed_dynamicalCubeFiber [SMul G X] (H₁ H₂ : Subgroup G) (x : X) :
    IsClosed (dynamicalCubeFiber H₁ H₂ x) := isClosed_closure

/-- Every elementary orbit triple belongs to `dynamicalCubeFiber H₁ H₂ x`. -/
@[to_additive]
theorem triple_mem_dynamicalCubeFiber [SMul G X] {H₁ H₂ : Subgroup G} {g₁ g₂ : G}
    (hg₁ : g₁ ∈ H₁) (hg₂ : g₂ ∈ H₂) (x : X) :
    (g₁ • x, g₂ • x, (g₁ * g₂) • x) ∈ dynamicalCubeFiber H₁ H₂ x :=
  subset_closure ⟨g₁, hg₁, g₂, hg₂, rfl⟩

@[to_additive (attr := simp)]
theorem self_mem_dynamicalCubeFiber [MulAction G X] (H₁ H₂ : Subgroup G) (x : X) :
    (x, x, x) ∈ dynamicalCubeFiber H₁ H₂ x := by
  simpa only [one_mul, one_smul] using triple_mem_dynamicalCubeFiber H₁.one_mem H₂.one_mem x

/-- Subgroup monotonicity of `MulAction.dynamicalCubeFiber`. -/
@[to_additive]
theorem dynamicalCubeFiber_mono [SMul G X] {H₁ H₁' H₂ H₂' : Subgroup G}
    (h₁ : H₁' ≤ H₁) (h₂ : H₂' ≤ H₂) (x : X) :
    dynamicalCubeFiber H₁' H₂' x ⊆ dynamicalCubeFiber H₁ H₂ x :=
  closure_mono fun _ ⟨g₁, hg₁, g₂, hg₂, ht⟩ ↦ ⟨g₁, h₁ hg₁, g₂, h₂ hg₂, ht⟩

/-- The *dynamical cube slice* $\{t \in X^3 \mid (x, t) \in \mathbf{Q}_{H_1, H_2}(X)\}$ over $x$. -/
@[to_additive /-- The *additive dynamical cube slice* over $x$. -/]
def dynamicalCubeSlice [SMul G X] (H₁ H₂ : Subgroup G) (x : X) : Set (X × X × X) :=
  {t | (x, t) ∈ dynamicalCubes H₁ H₂ X}

@[to_additive]
theorem dynamicalCubeSlice_def [SMul G X] (H₁ H₂ : Subgroup G) (x : X) :
    dynamicalCubeSlice H₁ H₂ x = {t | (x, t) ∈ dynamicalCubes H₁ H₂ X} := rfl

@[to_additive (attr := simp, grind =)]
theorem mem_dynamicalCubeSlice_iff [SMul G X] {H₁ H₂ : Subgroup G} {x : X} {t : X × X × X} :
    t ∈ dynamicalCubeSlice H₁ H₂ x ↔ (x, t) ∈ dynamicalCubes H₁ H₂ X := Iff.rfl

/-- `MulAction.dynamicalCubeSlice H₁ H₂ x` is closed in $X^3$. -/
@[to_additive]
theorem isClosed_dynamicalCubeSlice [SMul G X] (H₁ H₂ : Subgroup G) (x : X) :
    IsClosed (dynamicalCubeSlice H₁ H₂ x) :=
  (isClosed_dynamicalCubes H₁ H₂ X).preimage (Continuous.prodMk_right x)

/-- Subgroup monotonicity of `MulAction.dynamicalCubeSlice`. -/
@[to_additive]
theorem dynamicalCubeSlice_mono [SMul G X] {H₁ H₁' H₂ H₂' : Subgroup G}
    (h₁ : H₁' ≤ H₁) (h₂ : H₂' ≤ H₂) (x : X) :
    dynamicalCubeSlice H₁' H₂' x ⊆ dynamicalCubeSlice H₁ H₂ x :=
  fun _ ht ↦ dynamicalCubes_mono h₁ h₂ ht

/-- Every fiber dynamical cube at $x$ is contained in the dynamical cube slice at $x$. -/
@[to_additive]
theorem dynamicalCubeFiber_subset_dynamicalCubeSlice [SMul G X] (H₁ H₂ : Subgroup G) (x : X) :
    dynamicalCubeFiber H₁ H₂ x ⊆ dynamicalCubeSlice H₁ H₂ x :=
  closure_minimal (by rintro _ ⟨g₁, hg₁, g₂, hg₂, rfl⟩; exact cube_mem_dynamicalCubes hg₁ hg₂ x)
    (isClosed_dynamicalCubeSlice H₁ H₂ x)

end FiberAndSlice

section GenericFiberCubeCoincidence

variable {G X : Type*} [Group G] [TopologicalSpace X] [SMul G X]

@[to_additive]
private lemma isOpen_setOf_dynamicalCubeSlice_inter_eq_empty [CompactSpace X] [T2Space X]
    (H₁ H₂ : Subgroup G) {K : Set (X × X × X)} (hKc : IsClosed K) :
    IsOpen {x : X | dynamicalCubeSlice H₁ H₂ x ∩ K = ∅} := by
  rw [← isClosed_compl_iff]
  have hcompl : {x : X | dynamicalCubeSlice H₁ H₂ x ∩ K = ∅}ᶜ =
      Prod.fst '' (dynamicalCubes H₁ H₂ X ∩ Set.univ ×ˢ K) := Set.ext fun x ↦
    ⟨fun hx ↦
      let ⟨t, hxt, htK⟩ := nonempty_iff_ne_empty.mpr hx; ⟨(x, t), ⟨hxt, trivial, htK⟩, rfl⟩,
      by rintro ⟨⟨_, t⟩, ⟨hxt, -, htK⟩, rfl⟩; exact nonempty_iff_ne_empty.mp ⟨t, hxt, htK⟩⟩
  rw [hcompl]
  exact (((isClosed_dynamicalCubes H₁ H₂ X).inter (isClosed_univ.prod hKc)).isCompact.image
    continuous_fst).isClosed

variable [ContinuousConstSMul G X]

@[to_additive]
private lemma isOpen_setOf_dynamicalCubeFiber_inter_nonempty (H₁ H₂ : Subgroup G)
    {W : Set (X × X × X)} (hWo : IsOpen W) :
    IsOpen {x : X | (dynamicalCubeFiber H₁ H₂ x ∩ W).Nonempty} := by
  have heq : {x : X | (dynamicalCubeFiber H₁ H₂ x ∩ W).Nonempty} =
      ⋃ g₁ ∈ H₁, ⋃ g₂ ∈ H₂, (fun x : X ↦ (g₁ • x, g₂ • x, (g₁ * g₂) • x)) ⁻¹' W := by
    ext x; rw [mem_ofPred_eq, dynamicalCubeFiber_def, closure_inter_open_nonempty_iff hWo]
    simp only [mem_iUnion, mem_preimage, Set.Nonempty]
    exact ⟨fun ⟨_, ⟨g₁, hg₁, g₂, hg₂, rfl⟩, hwW⟩ ↦ ⟨g₁, hg₁, g₂, hg₂, hwW⟩,
      fun ⟨g₁, hg₁, g₂, hg₂, hwW⟩ ↦ ⟨_, ⟨g₁, hg₁, g₂, hg₂, rfl⟩, hwW⟩⟩
  rw [heq]; exact isOpen_biUnion fun g₁ _ ↦ isOpen_biUnion fun g₂ _ ↦ hWo.preimage (by fun_prop)

/-- On a compact Hausdorff second-countable space $X$ with a pointwise continuous $G$-action, the
locus $\{x \in X \mid \overline{\mathcal{F}_{H_1, H_2}}(x) = Q_x\}$ is a $G_\delta$ set. -/
@[to_additive]
theorem isGδ_setOf_dynamicalCubeFiber_eq_slice [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] (H₁ H₂ : Subgroup G) :
    IsGδ {x : X | dynamicalCubeFiber H₁ H₂ x = dynamicalCubeSlice H₁ H₂ x} := by
  obtain ⟨ℬ, hℬcnt, _, hℬbas⟩ := TopologicalSpace.exists_countable_basis (X × X × X)
  let P : Set (Set (X × X × X) × Set (X × X × X)) :=
    {p | p.1 ∈ ℬ ∧ p.2 ∈ ℬ ∧ closure p.1 ⊆ p.2}
  have hPcnt : P.Countable := (hℬcnt.prod hℬcnt).mono fun p hp ↦ (⟨hp.1, hp.2.1⟩ : p ∈ ℬ ×ˢ ℬ)
  have heq : {x : X | dynamicalCubeFiber H₁ H₂ x = dynamicalCubeSlice H₁ H₂ x} =
      ⋂ p ∈ P, ({x : X | (dynamicalCubeFiber H₁ H₂ x ∩ p.2).Nonempty} ∪
        {x : X | dynamicalCubeSlice H₁ H₂ x ∩ closure p.1 = ∅}) := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, mem_union]; refine ⟨?_, ?_⟩
    · intro hx ⟨W₁, W₂⟩ ⟨_, _, hcl⟩
      by_cases hemp : dynamicalCubeSlice H₁ H₂ x ∩ closure W₁ = ∅
      · exact Or.inr hemp
      · obtain ⟨t, htS, htW₁⟩ := nonempty_iff_ne_empty.mpr hemp
        exact Or.inl ⟨t, hx ▸ htS, hcl htW₁⟩
    · intro hx
      refine Subset.antisymm (dynamicalCubeFiber_subset_dynamicalCubeSlice H₁ H₂ x) fun t htS ↦ ?_
      by_contra hnotF
      obtain ⟨W₂, hW₂B, htW₂, hW₂sub⟩ :=
        hℬbas.isOpen_iff.mp (isClosed_dynamicalCubeFiber H₁ H₂ x).isOpen_compl t hnotF
      obtain ⟨N, ⟨hNnhds, hNclosed⟩, hNcl⟩ :=
        (closed_nhds_basis t).mem_iff.mp ((hℬbas.isOpen hW₂B).mem_nhds htW₂)
      obtain ⟨W₁, hW₁B, htW₁, hW₁N⟩ := hℬbas.mem_nhds_iff.mp hNnhds
      have hcl : closure W₁ ⊆ W₂ :=
        (closure_mono hW₁N).trans (hNclosed.closure_eq.trans_subset hNcl)
      rcases hx (W₁, W₂) ⟨hW₁B, hW₂B, hcl⟩ with ⟨u, huF, huW₂⟩ | hemp
      · exact hW₂sub huW₂ huF
      · exact eq_empty_iff_forall_notMem.mp hemp t ⟨htS, subset_closure htW₁⟩
  rw [heq]
  exact IsGδ.biInter hPcnt fun p hp ↦ IsOpen.isGδ <|
    (isOpen_setOf_dynamicalCubeFiber_inter_nonempty H₁ H₂ (hℬbas.isOpen hp.2.1)).union
      (isOpen_setOf_dynamicalCubeSlice_inter_eq_empty H₁ H₂ isClosed_closure)

/-- On a compact Hausdorff second-countable space $X$ with a pointwise continuous $G$-action, the
locus $\{x \in X \mid \overline{\mathcal{F}_{H_1, H_2}}(x) = Q_x\}$ is dense in $X$. -/
@[to_additive]
theorem dense_setOf_dynamicalCubeFiber_eq_slice [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] (H₁ H₂ : Subgroup G) :
    Dense {x : X | dynamicalCubeFiber H₁ H₂ x = dynamicalCubeSlice H₁ H₂ x} := by
  obtain ⟨ℬ, hℬcnt, _, hℬbas⟩ := TopologicalSpace.exists_countable_basis (X × X × X)
  let U : Set (X × X × X) → Set X := fun W ↦ {x : X | (dynamicalCubeFiber H₁ H₂ x ∩ W).Nonempty}
  let O : Set (X × X × X) → Set X := fun W ↦ U W ∪ (closure (U W))ᶜ
  have hOo : ∀ W ∈ ℬ, IsOpen (O W) := fun W hWB ↦
    (isOpen_setOf_dynamicalCubeFiber_inter_nonempty H₁ H₂ (hℬbas.isOpen hWB)).union
      isClosed_closure.isOpen_compl
  have hOd : ∀ W ∈ ℬ, Dense (O W) := fun W _ ↦ dense_iff_inter_open.mpr fun G' hGo ⟨x₀, hx₀G⟩ ↦ by
    by_cases hGU : (G' ∩ U W).Nonempty
    · obtain ⟨y, hyG, hyU⟩ := hGU; exact ⟨y, hyG, Or.inl hyU⟩
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hGU
      exact ⟨x₀, hx₀G, Or.inr (disjoint_left.mp (hGU.closure_right hGo) hx₀G)⟩
  refine (dense_biInter_of_isOpen hOo hℬcnt hOd).mono fun x hx ↦
    Subset.antisymm (dynamicalCubeFiber_subset_dynamicalCubeSlice H₁ H₂ x) fun t htS ↦ ?_
  by_contra hnotF
  obtain ⟨W, hWB, htW, hWsub⟩ :=
    hℬbas.isOpen_iff.mp (isClosed_dynamicalCubeFiber H₁ H₂ x).isOpen_compl t hnotF
  have hxcompl : x ∈ (closure (U W))ᶜ :=
    (mem_iInter₂.mp hx W hWB).resolve_left fun ⟨u, huF, huW⟩ ↦ hWsub huW huF
  obtain ⟨_, ⟨hzcompl, hWmem⟩, z, g₁, g₂, hg₁, hg₂, rfl⟩ :=
    mem_closure_iff.mp htS ((closure (U W))ᶜ ×ˢ W)
      (isClosed_closure.isOpen_compl.prod (hℬbas.isOpen hWB)) ⟨hxcompl, htW⟩
  exact hzcompl (subset_closure ⟨_, triple_mem_dynamicalCubeFiber hg₁ hg₂ z, hWmem⟩)

/-- **Generic fiber-cube coincidence**: on any compact Hausdorff second-countable space $X$ with a
pointwise continuous $G$-action, $\{x \mid \overline{\mathcal{F}_{H_1, H_2}}(x) = Q_x\}$ is both
$G_\delta$ and dense in $X$. -/
@[to_additive]
theorem isGδ_and_dense_setOf_dynamicalCubeFiber_eq_slice [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] (H₁ H₂ : Subgroup G) :
    IsGδ {x : X | dynamicalCubeFiber H₁ H₂ x = dynamicalCubeSlice H₁ H₂ x} ∧
      Dense {x : X | dynamicalCubeFiber H₁ H₂ x = dynamicalCubeSlice H₁ H₂ x} :=
  ⟨isGδ_setOf_dynamicalCubeFiber_eq_slice H₁ H₂, dense_setOf_dynamicalCubeFiber_eq_slice H₁ H₂⟩

end GenericFiberCubeCoincidence

/-! ### Section 5: Cube Regionally Proximal Relation -/

section RegionallyProximalBasic

variable {G : Type*} [Group G]

/-- Two points $x, y \in X$ are $(H_1, H_2)$-*regionally proximal* if
$(x, y, y, y) \in \mathbf{Q}_{H_1, H_2}(X)$. -/
@[to_additive /-- Two points $x, y \in X$ are $(H_1, H_2)$-*regionally proximal* (additive form) if
$(x, y, y, y) \in \mathbf{Q}_{H_1, H_2}(X)$. -/]
def RegionallyProximal {X : Type*} [TopologicalSpace X] [SMul G X] (H₁ H₂ : Subgroup G)
    (x y : X) : Prop := (x, y, y, y) ∈ dynamicalCubes H₁ H₂ X

@[to_additive]
theorem regionallyProximal_def {X : Type*} [TopologicalSpace X] [SMul G X] (H₁ H₂ : Subgroup G)
    (x y : X) : RegionallyProximal H₁ H₂ x y = ((x, y, y, y) ∈ dynamicalCubes H₁ H₂ X) := rfl

@[to_additive (attr := simp, grind =)]
theorem regionallyProximal_iff {X : Type*} [TopologicalSpace X] [SMul G X] {H₁ H₂ : Subgroup G}
    {x y : X} : RegionallyProximal H₁ H₂ x y ↔ (x, y, y, y) ∈ dynamicalCubes H₁ H₂ X := Iff.rfl

/-- The $(H_1, H_2)$-*regionally proximal relation*
$\{(x, y) \in X \times X \mid (x, y, y, y) \in \mathbf{Q}_{H_1, H_2}(X)\}$. -/
@[to_additive /-- The $(H_1, H_2)$-*regionally proximal relation* for additive subgroups. -/]
def regionallyProximalRel (H₁ H₂ : Subgroup G) (X : Type*) [TopologicalSpace X] [SMul G X] :
    Set (X × X) := {p | RegionallyProximal H₁ H₂ p.1 p.2}

@[to_additive]
theorem regionallyProximalRel_def (H₁ H₂ : Subgroup G) (X : Type*) [TopologicalSpace X]
    [SMul G X] : regionallyProximalRel H₁ H₂ X = {p | RegionallyProximal H₁ H₂ p.1 p.2} := rfl

/-- `MulAction.regionallyProximalRel H₁ H₂ X` is closed in $X \times X$. -/
@[to_additive]
theorem isClosed_regionallyProximalRel (H₁ H₂ : Subgroup G) (X : Type*) [TopologicalSpace X]
    [SMul G X] : IsClosed (regionallyProximalRel H₁ H₂ X) :=
  (isClosed_dynamicalCubes H₁ H₂ X).preimage (by fun_prop : Continuous fun p : X × X ↦
    (p.1, p.2, p.2, p.2))

variable {X : Type*} [TopologicalSpace X]

@[to_additive (attr := simp, grind =)]
theorem mem_regionallyProximalRel_iff [SMul G X] {H₁ H₂ : Subgroup G} {p : X × X} :
    p ∈ regionallyProximalRel H₁ H₂ X ↔ RegionallyProximal H₁ H₂ p.1 p.2 := Iff.rfl

/-- Reflexivity of `MulAction.RegionallyProximal`. -/
@[to_additive]
theorem regionallyProximal_refl [MulAction G X] (H₁ H₂ : Subgroup G) (x : X) :
    RegionallyProximal H₁ H₂ x x := self_mem_dynamicalCubes H₁ H₂ x

/-- The diagonal $\Delta_X$ is contained in `regionallyProximalRel H₁ H₂ X`. -/
@[to_additive]
theorem diagonal_subset_regionallyProximalRel [MulAction G X] (H₁ H₂ : Subgroup G) :
    Set.diagonal X ⊆ regionallyProximalRel H₁ H₂ X := by
  rintro ⟨x, y⟩ hxy; exact (show x = y from hxy) ▸ regionallyProximal_refl H₁ H₂ x

/-- Subgroup monotonicity of `MulAction.RegionallyProximal`. -/
@[to_additive]
theorem RegionallyProximal.mono [SMul G X] {H₁ H₁' H₂ H₂' : Subgroup G}
    (h₁ : H₁' ≤ H₁) (h₂ : H₂' ≤ H₂) {x y : X} (h : RegionallyProximal H₁' H₂' x y) :
    RegionallyProximal H₁ H₂ x y := dynamicalCubes_mono h₁ h₂ h

/-- Subgroup monotonicity of `MulAction.regionallyProximalRel`. -/
@[to_additive]
theorem regionallyProximalRel_mono [SMul G X] {H₁ H₁' H₂ H₂' : Subgroup G}
    (h₁ : H₁' ≤ H₁) (h₂ : H₂' ≤ H₂) :
    regionallyProximalRel H₁' H₂' X ⊆ regionallyProximalRel H₁ H₂ X := fun _ hp ↦ hp.mono h₁ h₂

end RegionallyProximalBasic

section RegionallyProximalCommGroup

variable {G X : Type*} [CommGroup G] [TopologicalSpace X]

/-- In a commutative group, `RegionallyProximal H₁ H₂ x y` is symmetric in $H_1$ and $H_2$. -/
@[to_additive]
theorem regionallyProximal_comm_subgroups [SMul G X] (H₁ H₂ : Subgroup G) {x y : X} :
    RegionallyProximal H₁ H₂ x y ↔ RegionallyProximal H₂ H₁ x y := by
  rw [regionallyProximal_iff, ← mem_dynamicalCubes_swap_iff, cubeSwap_apply,
    ← regionallyProximal_iff]

/-- Symmetry of `regionallyProximalRel H₁ H₂ X` in the subgroup arguments $H_1, H_2$. -/
@[to_additive]
theorem regionallyProximalRel_comm_subgroups [SMul G X] (H₁ H₂ : Subgroup G) :
    regionallyProximalRel H₁ H₂ X = regionallyProximalRel H₂ H₁ X := by
  ext ⟨x, y⟩; exact regionallyProximal_comm_subgroups H₁ H₂

/-- Diagonal translation invariance of `MulAction.RegionallyProximal`. -/
@[to_additive]
theorem regionallyProximal_smul [MulAction G X] [ContinuousConstSMul G X] {H₁ H₂ : Subgroup G}
    (g : G) {x y : X} (h : RegionallyProximal H₁ H₂ x y) :
    RegionallyProximal H₁ H₂ (g • x) (g • y) := smul_mem_dynamicalCubes g h

@[to_additive]
theorem regionallyProximal_smul_iff [MulAction G X] [ContinuousConstSMul G X] {H₁ H₂ : Subgroup G}
    (g : G) {x y : X} : RegionallyProximal H₁ H₂ (g • x) (g • y) ↔ RegionallyProximal H₁ H₂ x y :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using regionallyProximal_smul g⁻¹ h,
    regionallyProximal_smul g⟩

/-- If $\mathrm{RP}_H(X) = X \times X$, then $\mathrm{RP}_{H, H}(X) = \mathrm{RP}_{\top, \top}(X)$.
-/
@[to_additive]
theorem regionallyProximalRel_eq_top_of_prolongationRel_eq_univ [MulAction G X]
    [ContinuousConstSMul G X] {H : Subgroup G} (h : prolongationRel H X = Set.univ) :
    regionallyProximalRel H H X = regionallyProximalRel (⊤ : Subgroup G) ⊤ X := by
  ext ⟨x, y⟩
  simp only [mem_regionallyProximalRel_iff, regionallyProximal_iff,
    dynamicalCubes_eq_top_top_of_prolongationRel_eq_univ h]

/-- If $H \le G$ acts topologically transitively on $X$, then
$\mathrm{RP}_{H, H}(X) = \mathrm{RP}_{\top, \top}(X)$. -/
@[to_additive]
theorem regionallyProximalRel_eq_top_of_isTopologicallyTransitive [MulAction G X]
    [ContinuousConstSMul G X] (H : Subgroup G) [IsTopologicallyTransitive H X] :
    regionallyProximalRel H H X = regionallyProximalRel (⊤ : Subgroup G) ⊤ X :=
  regionallyProximalRel_eq_top_of_prolongationRel_eq_univ
    (prolongationRel_eq_univ_of_isTopologicallyTransitive H)

end RegionallyProximalCommGroup

/-! ### Section 6: Classical Uniform Regional Proximality, Equivalence, Rigidity, and Lifting -/

section ClassicalRPBasic

/-- Classical uniform regional proximality: for every entourage $U \in \mathcal{U}_X$ there exist
$x', y' \in X$ and $m \in M$ with $(x, x') \in U$, $(y, y') \in U$, and $(m \cdot x', m \cdot y')
\in U$. -/
@[to_additive /-- Classical uniform regional proximality (additive form). -/]
def IsClassicalRP (M : Type*) {X : Type*} [UniformSpace X] [SMul M X] (x y : X) : Prop :=
  ∀ U ∈ 𝓤 X, ∃ x' y' : X, ∃ m : M, (x, x') ∈ U ∧ (y, y') ∈ U ∧ (m • x', m • y') ∈ U

@[to_additive]
theorem isClassicalRP_def (M : Type*) {X : Type*} [UniformSpace X] [SMul M X] (x y : X) :
    IsClassicalRP M x y =
      (∀ U ∈ 𝓤 X, ∃ x' y' : X, ∃ m : M, (x, x') ∈ U ∧ (y, y') ∈ U ∧ (m • x', m • y') ∈ U) := rfl

@[to_additive (attr := simp, grind =)]
theorem isClassicalRP_iff {M X : Type*} [UniformSpace X] [SMul M X] {x y : X} :
    IsClassicalRP M x y ↔
      ∀ U ∈ 𝓤 X, ∃ x' y' : X, ∃ m : M, (x, x') ∈ U ∧ (y, y') ∈ U ∧ (m • x', m • y') ∈ U :=
  Iff.rfl

/-- The *classical uniform regionally proximal relation* $Q_M(X) \subseteq X \times X$. -/
@[to_additive /-- The *classical uniform regionally proximal relation* for an additive action. -/]
def classicalRPRel (M X : Type*) [UniformSpace X] [SMul M X] : Set (X × X) :=
  {p | IsClassicalRP M p.1 p.2}

@[to_additive]
theorem classicalRPRel_def (M X : Type*) [UniformSpace X] [SMul M X] :
    classicalRPRel M X = {p | IsClassicalRP M p.1 p.2} := rfl

@[to_additive (attr := simp, grind =)]
theorem mem_classicalRPRel_iff {M X : Type*} [UniformSpace X] [SMul M X] {p : X × X} :
    p ∈ classicalRPRel M X ↔ IsClassicalRP M p.1 p.2 := Iff.rfl

/-- `MulAction.classicalRPRel M X` is closed in $X \times X$ for every uniform space $X$. -/
@[to_additive]
theorem isClosed_classicalRPRel (M X : Type*) [UniformSpace X] [SMul M X] :
    IsClosed (classicalRPRel M X) := by
  rw [← closure_subset_iff_isClosed]; rintro ⟨x, y⟩ hcl U hU
  obtain ⟨V, hV, _, hVV⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, hRP₁⟩ :=
    mem_closure_iff_nhds.mp hcl _ (prod_mem_nhds (mem_nhds_left x hV) (mem_nhds_left y hV))
  obtain ⟨x', y', m, hx', hy', hm⟩ := hRP₁ V hV
  exact ⟨x', y', m, hVV ⟨x₁, hx₁, hx'⟩, hVV ⟨y₁, hy₁, hy'⟩,
    (subset_comp_self_of_mem_uniformity hV).trans hVV hm⟩

variable {M X : Type*} [UniformSpace X] [SMul M X]

/-- Reflexivity of `MulAction.IsClassicalRP` when $M$ is nonempty. -/
@[to_additive]
theorem isClassicalRP_refl [Nonempty M] (x : X) : IsClassicalRP M x x :=
  let ⟨m₀⟩ := ‹Nonempty M›
  fun _ hU ↦ ⟨x, x, m₀, refl_mem_uniformity hU, refl_mem_uniformity hU, refl_mem_uniformity hU⟩

/-- When $M$ is nonempty, $\Delta_X \subseteq Q_M(X)$. -/
@[to_additive]
theorem diagonal_subset_classicalRPRel [Nonempty M] : Set.diagonal X ⊆ classicalRPRel M X := by
  rintro ⟨x, y⟩ hxy; exact (show x = y from hxy) ▸ isClassicalRP_refl x

/-- Symmetry of `MulAction.IsClassicalRP`. -/
@[to_additive]
theorem IsClassicalRP.symm {x y : X} (h : IsClassicalRP M x y) : IsClassicalRP M y x := fun U hU ↦
  let ⟨x', y', m, ⟨hx', _⟩, ⟨hy', _⟩, ⟨_, hm⟩⟩ :=
    h (U ∩ Prod.swap ⁻¹' U) (inter_mem hU (symm_le_uniformity hU))
  ⟨y', x', m, hy', hx', hm⟩

@[to_additive]
theorem isClassicalRP_comm {x y : X} : IsClassicalRP M x y ↔ IsClassicalRP M y x :=
  ⟨IsClassicalRP.symm, IsClassicalRP.symm⟩

/-- Every proximal pair $(x, y) \in P_M(X)$ is classically regionally proximal. -/
@[to_additive]
theorem Proximal.isClassicalRP {x y : X} (h : Proximal M x y) : IsClassicalRP M x y :=
  fun U hU ↦ let ⟨m, hm⟩ := h U hU; ⟨x, y, m, refl_mem_uniformity hU, refl_mem_uniformity hU, hm⟩

/-- The proximal relation $P_M(X)$ is contained in $Q_M(X)$. -/
@[to_additive]
theorem proximalRel_subset_classicalRPRel : proximalRel M X ⊆ classicalRPRel M X :=
  fun _ hp ↦ hp.isClassicalRP

end ClassicalRPBasic

section ClassicalRPPseudoMetric

variable {M X : Type*} [PseudoMetricSpace X] [SMul M X]

@[to_additive]
theorem isClassicalRP_iff_forall_pos_exists_dist_lt {x y : X} :
    IsClassicalRP M x y ↔ ∀ ε > 0, ∃ x' y' : X, ∃ m : M,
      dist x x' < ε ∧ dist y y' < ε ∧ dist (m • x') (m • y') < ε := by
  refine ⟨fun h ε hε ↦ h {p | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε), fun h U hU ↦ ?_⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨x', y', m, hx', hy', hm⟩ := h ε hε; exact ⟨x', y', m, hsub hx', hsub hy', hsub hm⟩

end ClassicalRPPseudoMetric

section ClassicalRPGroup

variable {G X : Type*} [Group G] [UniformSpace X] [MulAction G X]

/-- Uniformly continuous $\varphi$-equivariant maps preserve `IsClassicalRP`. -/
@[to_additive]
theorem IsClassicalRP.map_of_uniformContinuous {M N Y : Type*} [UniformSpace Y] [SMul M X]
    [SMul N Y] {φ : M → N} {π : X → Y} (hπ : UniformContinuous π)
    (heq : ∀ m x, π (m • x) = φ m • π x) {x₁ x₂ : X} (hx : IsClassicalRP M x₁ x₂) :
    IsClassicalRP N (π x₁) (π x₂) := fun W hW ↦ by
  obtain ⟨x₁', x₂', m, h1, h2, hm⟩ := hx (Prod.map π π ⁻¹' W) (hπ hW)
  exact ⟨π x₁', π x₂', φ m, h1, h2, by simpa only [mem_preimage, Prod.map_apply, heq] using hm⟩

/-- If $x \mapsto g \cdot x$ is uniformly continuous, `IsClassicalRP G x y` implies
`IsClassicalRP G (g • x) (g • y)`. -/
@[to_additive]
theorem IsClassicalRP.smul_of_uniformContinuous {g : G} (hg : UniformContinuous (g • · : X → X))
    {x y : X} (h : IsClassicalRP G x y) : IsClassicalRP G (g • x) (g • y) := fun U hU ↦ by
  obtain ⟨x', y', m, ⟨hx', _⟩, ⟨hy', _⟩, ⟨_, hm⟩⟩ :=
    h (Prod.map (g • ·) (g • ·) ⁻¹' U ∩ U) (inter_mem (hg hU) hU)
  exact ⟨g • x', g • y', m * g⁻¹, hx', hy', by simpa only [mul_smul, inv_smul_smul] using hm⟩

/-- On a compact uniform space with a pointwise continuous group action, `IsClassicalRP G` is
invariant under simultaneous translation by every $g \in G$. -/
@[to_additive]
theorem IsClassicalRP.smul [CompactSpace X] [ContinuousConstSMul G X] (g : G) {x y : X}
    (h : IsClassicalRP G x y) : IsClassicalRP G (g • x) (g • y) :=
  h.smul_of_uniformContinuous
    (CompactSpace.uniformContinuous_of_continuous (continuous_const_smul g))

@[to_additive]
theorem isClassicalRP_smul_iff [CompactSpace X] [ContinuousConstSMul G X] (g : G) {x y : X} :
    IsClassicalRP G (g • x) (g • y) ↔ IsClassicalRP G x y :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using h.smul g⁻¹, IsClassicalRP.smul g⟩

/-- Every $(H_1, H_2)$-regionally proximal pair in a uniform space is classically regionally
proximal under $H_1$. -/
@[to_additive]
theorem RegionallyProximal.isClassicalRP_left {H₁ H₂ : Subgroup G} {x y : X}
    (h : RegionallyProximal H₁ H₂ x y) : IsClassicalRP H₁ x y := by
  intro U hU; obtain ⟨V, hV, hVsymm, hVV⟩ := comp_symm_mem_uniformity_sets hU
  have hVU : V ⊆ U := (subset_comp_self_of_mem_uniformity hV).trans hVV
  have hWy : {b : X | (y, b) ∈ V} ∈ 𝓝 y := mem_nhds_left y hV
  obtain ⟨_, ⟨hz, hg₁z, hg₂z, hg₁₂z⟩, z, g₁, g₂, hg₁H, _, rfl⟩ :=
    mem_closure_iff_nhds.mp h _
      (prod_mem_nhds (mem_nhds_left x hV) (prod_mem_nhds hWy (prod_mem_nhds hWy hWy)))
  refine ⟨z, g₂ • z, ⟨g₁, hg₁H⟩, hVU hz, hVU hg₂z, ?_⟩
  change (g₁ • z, g₁ • (g₂ • z)) ∈ U
  rw [← mul_smul]; exact hVV ⟨y, hVsymm.symm _ _ hg₁z, hg₁₂z⟩

/-- Every $(H, H)$-regionally proximal pair in a uniform space is classically regionally proximal
under $H$. -/
@[to_additive]
theorem RegionallyProximal.isClassicalRP {H : Subgroup G} {x y : X}
    (h : RegionallyProximal H H x y) : IsClassicalRP H x y := h.isClassicalRP_left

/-- Every $(\top, \top)$-regionally proximal pair in a uniform space is classically regionally
proximal under $G$. -/
@[to_additive]
theorem RegionallyProximal.isClassicalRP_top {x y : X}
    (h : RegionallyProximal (⊤ : Subgroup G) ⊤ x y) : IsClassicalRP G x y :=
  fun U hU ↦ let ⟨x', y', ⟨g, _⟩, hx', hy', hg⟩ := h.isClassicalRP U hU; ⟨x', y', g, hx', hy', hg⟩

@[to_additive]
private lemma IsClassicalRP.exists_smul_mem_target_entourage [CompactSpace X]
    [ContinuousConstSMul G X] [IsMinimal G X] {x y : X} (hRP : IsClassicalRP G x y)
    (y₀ : X) {U : Set (X × X)} (hU : U ∈ 𝓤 X) :
    ∃ x' y' : X, ∃ g : G,
      (x, x') ∈ U ∧ (y, y') ∈ U ∧ (y₀, g • x') ∈ U ∧ (y₀, g • y') ∈ U := by
  obtain ⟨V, hV, hVsymm, hVV⟩ := comp_symm_mem_uniformity_sets hU
  have hVU : V ⊆ U := (subset_comp_self_of_mem_uniformity hV).trans hVV
  let Oy : Set X := interior {b : X | (y₀, b) ∈ V}
  obtain ⟨I, hIcov⟩ := isCompact_univ.exists_finite_cover_smul G isOpen_interior
    ⟨y₀, (mem_interior_iff_mem_nhds.mpr (mem_nhds_left y₀ hV) : y₀ ∈ Oy)⟩
  have hW_mem : V ∩ (⋂ s ∈ I, Prod.map ((s : G)⁻¹ • ·) ((s : G)⁻¹ • ·) ⁻¹' V) ∈ 𝓤 X :=
    inter_mem hV ((biInter_finset_mem I).mpr fun s _ ↦
      (CompactSpace.uniformContinuous_of_continuous (continuous_const_smul s⁻¹)) hV)
  obtain ⟨x', y', g₀, ⟨hx'V, _⟩, ⟨hy'V, _⟩, ⟨_, hg₀I⟩⟩ := hRP _ hW_mem
  obtain ⟨s, hsI, b, hbO, hsb⟩ := mem_iUnion₂.mp (hIcov (mem_univ (g₀ • y')))
  have hy₀_gy : (s⁻¹ * g₀) • y' ∈ {b : X | (y₀, b) ∈ V} :=
    interior_subset (s := {b : X | (y₀, b) ∈ V}) (by rw [mul_smul, ← hsb, inv_smul_smul]; exact hbO)
  have hg_pair : ((s⁻¹ * g₀) • x', (s⁻¹ * g₀) • y') ∈ V := by
    simpa only [mul_smul, mem_preimage, Prod.map_apply] using mem_iInter₂.mp hg₀I s hsI
  exact ⟨x', y', s⁻¹ * g₀, hVU hx'V, hVU hy'V,
    hVV ⟨(s⁻¹ * g₀) • y', hy₀_gy, hVsymm.symm _ _ hg_pair⟩, hVU hy₀_gy⟩

/-- **Minimal compact bridge from classical to cube regional proximality**: on a compact uniform
space $X$ with a pointwise continuous minimal $G$-action, `IsClassicalRP G x y` implies
`RegionallyProximal ⊤ ⊤ x y`. -/
@[to_additive]
theorem IsClassicalRP.regionallyProximal_of_isMinimal [CompactSpace X] [ContinuousConstSMul G X]
    [IsMinimal G X] {x y : X} (hRP : IsClassicalRP G x y) :
    RegionallyProximal (⊤ : Subgroup G) ⊤ x y := by
  have hb := (nhds_basis_uniformity' (𝓤 X).basis_sets (x := x)).prod_nhds <|
    (nhds_basis_uniformity' (𝓤 X).basis_sets (x := y)).prod_nhds <|
      (nhds_basis_uniformity' (𝓤 X).basis_sets (x := y)).prod_nhds
        (nhds_basis_uniformity' (𝓤 X).basis_sets (x := y))
  rw [regionallyProximal_iff, dynamicalCubes_def, mem_closure_iff_nhds_basis hb]
  rintro ⟨Ux, Uy1, Uy2, Uy3⟩ ⟨hUx, hUy1, hUy2, hUy3⟩
  let U := Ux ∩ (Uy1 ∩ (Uy2 ∩ Uy3))
  obtain ⟨V, hV, _, hVV⟩ :=
    comp_symm_mem_uniformity_sets (inter_mem hUx (inter_mem hUy1 (inter_mem hUy2 hUy3)))
  have hVU : V ⊆ U := (subset_comp_self_of_mem_uniformity hV).trans hVV
  obtain ⟨x', y', g₁, hx'V, hy'V, hg₁x'V, hg₁y'V⟩ := hRP.exists_smul_mem_target_entourage y hV
  let N : Set X := interior ({w : X | (y', w) ∈ V} ∩ (g₁ • ·) ⁻¹' {b : X | (g₁ • y', b) ∈ V})
  have hy'N : y' ∈ N := mem_interior_iff_mem_nhds.mpr <| inter_mem (mem_nhds_left y' hV)
    ((continuous_const_smul g₁).continuousAt (mem_nhds_left (g₁ • y') hV))
  obtain ⟨g₂, hg₂N⟩ := isOpen_interior.exists_smul_mem G x' ⟨y', hy'N⟩
  obtain ⟨hg₂y', hg₁₂y'⟩ := interior_subset hg₂N
  have h4 : (y, (g₁ * g₂) • x') ∈ U := by rw [mul_smul]; exact hVV ⟨g₁ • y', hg₁y'V, hg₁₂y'⟩
  exact ⟨(x', g₁ • x', g₂ • x', (g₁ * g₂) • x'),
    ⟨x', g₁, g₂, Subgroup.mem_top g₁, Subgroup.mem_top g₂, rfl⟩,
    (hVU hx'V).1, (hVU hg₁x'V).2.1, (hVV ⟨y', hy'V, hg₂y'⟩).2.2.1, h4.2.2.2⟩

/-- **Equivalence of cube and classical regional proximality on minimal compact systems**. -/
@[to_additive]
theorem regionallyProximal_top_iff_isClassicalRP [CompactSpace X] [ContinuousConstSMul G X]
    [IsMinimal G X] {x y : X} :
    RegionallyProximal (⊤ : Subgroup G) ⊤ x y ↔ IsClassicalRP G x y :=
  ⟨RegionallyProximal.isClassicalRP_top, IsClassicalRP.regionallyProximal_of_isMinimal⟩

/-- Equality of `regionallyProximalRel ⊤ ⊤ X` and `classicalRPRel G X` on a compact minimal uniform
$G$-space. -/
@[to_additive]
theorem regionallyProximalRel_top_eq_classicalRPRel [CompactSpace X] [ContinuousConstSMul G X]
    [IsMinimal G X] : regionallyProximalRel (⊤ : Subgroup G) ⊤ X = classicalRPRel G X := by
  ext ⟨x, y⟩; exact regionallyProximal_top_iff_isClassicalRP

/-- On a compact minimal uniform $G$-space, every proximal pair is $(\top, \top)$-regionally
proximal. -/
@[to_additive]
theorem Proximal.regionallyProximal_top [CompactSpace X] [ContinuousConstSMul G X] [IsMinimal G X]
    {x y : X} (h : Proximal G x y) : RegionallyProximal (⊤ : Subgroup G) ⊤ x y :=
  h.isClassicalRP.regionallyProximal_of_isMinimal

/-- On a compact minimal uniform $G$-space, $P_G(X) \subseteq \mathrm{RP}_{\top, \top}(X)$. -/
@[to_additive]
theorem proximalRel_subset_regionallyProximalRel_top [CompactSpace X] [ContinuousConstSMul G X]
    [IsMinimal G X] : proximalRel G X ⊆ regionallyProximalRel (⊤ : Subgroup G) ⊤ X :=
  fun _ hp ↦ hp.regionallyProximal_top

/-- On a compact minimal uniform $G$-space, `RegionallyProximal ⊤ ⊤` is symmetric in $(x, y)$. -/
@[to_additive]
theorem RegionallyProximal.symm_of_isMinimal [CompactSpace X] [ContinuousConstSMul G X]
    [IsMinimal G X] {x y : X} (h : RegionallyProximal (⊤ : Subgroup G) ⊤ x y) :
    RegionallyProximal (⊤ : Subgroup G) ⊤ y x :=
  h.isClassicalRP_top.symm.regionallyProximal_of_isMinimal

@[to_additive]
theorem regionallyProximal_top_comm [CompactSpace X] [ContinuousConstSMul G X] [IsMinimal G X]
    {x y : X} :
    RegionallyProximal (⊤ : Subgroup G) ⊤ x y ↔ RegionallyProximal (⊤ : Subgroup G) ⊤ y x :=
  ⟨RegionallyProximal.symm_of_isMinimal, RegionallyProximal.symm_of_isMinimal⟩

/-- **Uniform equicontinuous rigidity of regional proximality**: under a uniformly equicontinuous
group action on a separated (`T0Space`) uniform space, classically regionally proximal points
coincide. -/
@[to_additive]
theorem IsUniformEquicontinuous.eq_of_isClassicalRP [T0Space X] [IsUniformEquicontinuous G X]
    {x y : X} (h : IsClassicalRP G x y) : x = y := by
  refine eq_of_uniformity fun {V} hV ↦ ?_
  obtain ⟨W, hW, hWsymm, hWWW⟩ := comp_comp_symm_mem_uniformity_sets hV
  obtain ⟨U, hU, hUW⟩ := isUniformEquicontinuous_iff_entourage.mp ‹_› W hW
  obtain ⟨x', y', g, ⟨_, hx'W⟩, ⟨_, hy'W⟩, ⟨hgU, _⟩⟩ := h (U ∩ W) (inter_mem hU hW)
  have hx'y' : (x', y') ∈ W := by simpa only [inv_smul_smul] using hUW hgU g⁻¹
  exact hWWW ⟨y', ⟨x', hx'W, hx'y'⟩, hWsymm.symm _ _ hy'W⟩

/-- For a uniformly equicontinuous group action on a separated uniform space,
`classicalRPRel G X = Set.diagonal X`. -/
@[to_additive]
theorem classicalRPRel_eq_diagonal_of_isUniformEquicontinuous [T0Space X]
    [IsUniformEquicontinuous G X] : classicalRPRel G X = Set.diagonal X :=
  Subset.antisymm (fun _ hp ↦ IsUniformEquicontinuous.eq_of_isClassicalRP hp)
    diagonal_subset_classicalRPRel

/-- Under a uniformly equicontinuous group action on a separated uniform space, any two
$(H_1, H_2)$-regionally proximal points coincide. -/
@[to_additive]
theorem RegionallyProximal.eq_of_isUniformEquicontinuous [T0Space X] [IsUniformEquicontinuous G X]
    {H₁ H₂ : Subgroup G} {x y : X} (h : RegionallyProximal H₁ H₂ x y) : x = y :=
  IsUniformEquicontinuous.eq_of_isClassicalRP
    ((h.mono (le_top : H₁ ≤ ⊤) (le_top : H₂ ≤ ⊤)).isClassicalRP_top)

/-- Under a uniformly equicontinuous group action on a separated uniform space, any two
$(\top, \top)$-regionally proximal points coincide. -/
@[to_additive]
theorem IsUniformEquicontinuous.eq_of_regionallyProximal_top [T0Space X]
    [IsUniformEquicontinuous G X] {x y : X}
    (h : RegionallyProximal (⊤ : Subgroup G) ⊤ x y) : x = y := h.eq_of_isUniformEquicontinuous

/-- For a uniformly equicontinuous group action on a separated uniform space,
`regionallyProximalRel H₁ H₂ X = Set.diagonal X`. -/
@[to_additive]
theorem regionallyProximalRel_eq_diagonal_of_isUniformEquicontinuous [T0Space X]
    [IsUniformEquicontinuous G X] (H₁ H₂ : Subgroup G) :
    regionallyProximalRel H₁ H₂ X = Set.diagonal X :=
  Subset.antisymm (fun _ hp ↦ hp.eq_of_isUniformEquicontinuous)
    (diagonal_subset_regionallyProximalRel H₁ H₂)

end ClassicalRPGroup

section FactorLiftRP

/-- **Factor lifting of classical regionally proximal pairs along an injective fiber**: let
$\sigma : X \to Y$ be a continuous surjective $G$-equivariant map from a compact uniform $G$-space
$X$ onto a compact Hausdorff minimal uniform $G$-space $Y$ with a pointwise continuous $G$-action.
If $\sigma$ admits a singleton fiber, then every classically regionally proximal pair $(y_1, y_2)$
in $Y$ lifts to a classically regionally proximal pair $(u_1, u_2)$ in $X$. -/
@[to_additive]
theorem exists_isClassicalRP_lift_of_exists_unique_fiber {G X Y : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [MulAction G X]
    [UniformSpace Y] [CompactSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y]
    [IsMinimal G Y] {σ : X → Y} (hσc : Continuous σ) (hσs : Surjective σ)
    (heq : ∀ g : G, ∀ x : X, σ (g • x) = g • σ x)
    (huniq : ∃ z : X, ∀ w : X, σ w = σ z → w = z)
    {y₁ y₂ : Y} (hy : IsClassicalRP G y₁ y₂) :
    ∃ u₁ u₂ : X, σ u₁ = y₁ ∧ σ u₂ = y₂ ∧ IsClassicalRP G u₁ u₂ := by
  classical
  obtain ⟨z, hz⟩ := huniq
  let ι := {U : Set (Y × Y) // U ∈ 𝓤 Y}
  let _ : Nonempty ι := ⟨⟨Set.univ, univ_mem⟩⟩
  let _ : IsCodirectedOrder ι :=
    ⟨fun U₁ U₂ ↦ ⟨⟨U₁.1 ∩ U₂.1, inter_mem U₁.2 U₂.2⟩, inter_subset_left, inter_subset_right⟩⟩
  have hchoice : ∀ U : ι, ∃ a b : X, ∃ g : G,
      (y₁, σ a) ∈ U.1 ∧ (y₂, σ b) ∈ U.1 ∧ (σ z, σ (g • a)) ∈ U.1 ∧ (σ z, σ (g • b)) ∈ U.1 := by
    intro U; obtain ⟨y₁', y₂', g, h1, h2, h3, h4⟩ := hy.exists_smul_mem_target_entourage (σ z) U.2
    obtain ⟨a, rfl⟩ := hσs y₁'; obtain ⟨b, rfl⟩ := hσs y₂'
    rw [← heq g a] at h3; rw [← heq g b] at h4; exact ⟨a, b, g, h1, h2, h3, h4⟩
  choose a b g h1 h2 h3 h4 using hchoice
  let 𝒰 : Ultrafilter ι := Ultrafilter.of atBot
  obtain ⟨⟨u₁, u₂, a', b'⟩, -, hΦ⟩ :=
    isCompact_univ.ultrafilter_le_nhds (𝒰.map fun U ↦ (a U, b U, g U • a U, g U • b U)) (by simp)
  rw [Ultrafilter.coe_map] at hΦ
  have ha : Tendsto a 𝒰 (𝓝 u₁) := (continuous_fst.tendsto _).comp hΦ
  have hb : Tendsto b 𝒰 (𝓝 u₂) := ((continuous_fst.comp continuous_snd).tendsto _).comp hΦ
  have hga : Tendsto (fun U ↦ g U • a U) 𝒰 (𝓝 a') :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hΦ
  have hgb : Tendsto (fun U ↦ g U • b U) 𝒰 (𝓝 b') :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hΦ
  have htend_y : ∀ {y₀ : Y} {f : ι → Y}, (∀ U : ι, (y₀, f U) ∈ U.1) → Tendsto f 𝒰 (𝓝 y₀) := by
    intro y₀ f hf; refine Tendsto.mono_left (tendsto_iff_forall_eventually_mem.mpr fun N hN ↦ ?_)
      (Ultrafilter.of_le atBot)
    obtain ⟨V, hV, hVsymm, hVN⟩ := UniformSpace.mem_nhds_iff_symm.mp hN
    exact mem_atBot_sets.mpr ⟨⟨V, hV⟩, fun U hUV ↦ hVN (hVsymm.symm _ _ (hUV (hf U)))⟩
  rw [hz a' (tendsto_nhds_unique ((hσc.tendsto a').comp hga) (htend_y h3))] at hga
  rw [hz b' (tendsto_nhds_unique ((hσc.tendsto b').comp hgb) (htend_y h4))] at hgb
  refine ⟨u₁, u₂, tendsto_nhds_unique ((hσc.tendsto u₁).comp ha) (htend_y h1),
    tendsto_nhds_unique ((hσc.tendsto u₂).comp hb) (htend_y h2), fun E hE ↦ ?_⟩
  obtain ⟨D, hD, hDsymm, hDD⟩ := comp_symm_mem_uniformity_sets hE
  have hDE : D ⊆ E := (subset_comp_self_of_mem_uniformity hD).trans hDD
  have hA : {U : ι | (u₁, a U) ∈ D ∧ (u₂, b U) ∈ D ∧ (z, g U • a U) ∈ D ∧ (z, g U • b U) ∈ D} ∈
      (𝒰 : Filter ι) :=
    (ha.eventually (mem_nhds_left u₁ hD)).and <| (hb.eventually (mem_nhds_left u₂ hD)).and <|
      (hga.eventually (mem_nhds_left z hD)).and (hgb.eventually (mem_nhds_left z hD))
  obtain ⟨U, hU1, hU2, hU3, hU4⟩ := Filter.nonempty_of_mem hA
  exact ⟨a U, b U, g U, hDE hU1, hDE hU2, hDD ⟨z, hDsymm.symm _ _ hU3, hU4⟩⟩

/-- **Factor lifting of cube regionally proximal pairs along an injective fiber**. -/
@[to_additive]
theorem exists_regionallyProximal_lift_of_exists_unique_fiber {G X Y : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] [IsMinimal G X]
    [UniformSpace Y] [CompactSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y]
    [IsMinimal G Y] {σ : X → Y} (hσc : Continuous σ) (hσs : Surjective σ)
    (heq : ∀ g : G, ∀ x : X, σ (g • x) = g • σ x)
    (huniq : ∃ z : X, ∀ w : X, σ w = σ z → w = z)
    {y₁ y₂ : Y} (hy : RegionallyProximal (⊤ : Subgroup G) ⊤ y₁ y₂) :
    ∃ u₁ u₂ : X, σ u₁ = y₁ ∧ σ u₂ = y₂ ∧ RegionallyProximal (⊤ : Subgroup G) ⊤ u₁ u₂ :=
  let ⟨u₁, u₂, hu₁, hu₂, hRP⟩ :=
    exists_isClassicalRP_lift_of_exists_unique_fiber hσc hσs heq huniq hy.isClassicalRP_top
  ⟨u₁, u₂, hu₁, hu₂, hRP.regionallyProximal_of_isMinimal⟩

end FactorLiftRP

end MulAction

/-! ### Section 7: Concrete and `[Nontrivial]` Separation Witnesses -/

namespace AddAction

/-- Under the minimal $\mathbb{Z}$-shift action on discrete $\mathrm{ZMod}\,2$, the prolongation
relation of $\top \le \mathbb{Z}$ equals `Set.univ`. -/
theorem prolongationRel_top_zmodShift_two_eq_univ :
    @AddAction.prolongationRel ℤ _ (⊤ : AddSubgroup ℤ) (ZMod 2) _
      (zmodShiftAddAction 2).toVAdd = Set.univ := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  have _ : AddAction.IsMinimal ℤ (ZMod 2) := isMinimal_int_zmod 2
  exact AddAction.prolongationRel_top_eq_univ_of_isTopologicallyTransitive

/-- Under the minimal $\mathbb{Z}$-shift action on discrete $\mathrm{ZMod}\,2$, two points $x, y$
are $(\top, \top)$-regionally proximal if and only if $x = y$. -/
theorem regionallyProximal_top_zmodShift_two_iff (x y : ZMod 2) :
    @AddAction.RegionallyProximal ℤ _ (ZMod 2) _ (zmodShiftAddAction 2).toVAdd
      (⊤ : AddSubgroup ℤ) ⊤ x y ↔ x = y := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ AddAction.regionallyProximal_refl ⊤ ⊤ x⟩
  rw [AddAction.regionallyProximal_iff, AddAction.dynamicalCubes_def,
    (isClosed_discrete _).closure_eq] at h
  obtain ⟨z, g₁, g₂, -, -, hq⟩ := h
  injection hq with hxz hrest; injection hrest with hy1 hrest2; injection hrest2 with hy2 hy12
  subst hxz
  change y = (g₁ : ZMod 2) + x at hy1; change y = (g₂ : ZMod 2) + x at hy2
  change y = ((g₁ + g₂ : ℤ) : ZMod 2) + x at hy12
  rw [Int.cast_add, eq_sub_of_add_eq hy1.symm, eq_sub_of_add_eq hy2.symm, add_assoc,
    sub_add_cancel] at hy12
  exact (sub_eq_zero.mp (by simpa only [sub_self, add_sub_cancel_right] using
    (congrArg (· - y) hy12).symm)).symm

/-- Under the trivial $\mathbb{Z}$-action on $\mathrm{ZMod}\,2$ generated by
`Homeomorph.refl (ZMod 2)`, the prolongation relation is strictly smaller than `Set.univ`. -/
theorem prolongationRel_top_refl_zmod_two_ne_univ :
    @AddAction.prolongationRel ℤ _ (⊤ : AddSubgroup ℤ) (ZMod 2) _
      (Homeomorph.refl (ZMod 2)).flow.toAddAction.toVAdd ≠ Set.univ := by
  let _ : AddAction ℤ (ZMod 2) := (Homeomorph.refl (ZMod 2)).flow.toAddAction
  intro huniv
  have hmem : ((0 : ZMod 2), (1 : ZMod 2)) ∈ AddAction.prolongationRel (⊤ : AddSubgroup ℤ)
      (ZMod 2) := huniv.symm ▸ mem_univ _
  rw [AddAction.prolongationRel_def, (isClosed_discrete _).closure_eq] at hmem
  obtain ⟨g, -, hg⟩ := hmem
  have hg' : (1 : ZMod 2) = ((1 : ZMod 2 ≃ₜ ZMod 2) ^ g) 0 := hg
  rw [one_zpow] at hg'; revert hg'; decide

end AddAction

namespace Dynamics

/-- The square-root self-map $x \mapsto \sqrt{x}$ on $[0, 1] \subseteq \mathbb{R}$. -/
noncomputable def sqrtIccOne (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨√x.1, ⟨Real.sqrt_nonneg x.1, Real.sqrt_le_one.mpr x.2.2⟩⟩

@[simp, grind =]
theorem coe_sqrtIccOne (x : Set.Icc (0 : ℝ) 1) : (sqrtIccOne x : ℝ) = √x.1 := rfl

@[continuity, fun_prop]
theorem continuous_sqrtIccOne : Continuous sqrtIccOne := by
  unfold sqrtIccOne; exact (Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _

/-- The squaring homeomorphism $x \mapsto x^2$ on $[0, 1] \subseteq \mathbb{R}$, with explicit
inverse $x \mapsto \sqrt{x}$. -/
noncomputable def sqIccOneHomeomorph : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun := sqIccOne
  invFun := sqrtIccOne
  left_inv x := Subtype.ext (Real.sqrt_sq x.2.1)
  right_inv x := Subtype.ext (Real.sq_sqrt x.2.1)

@[simp, grind =]
theorem sqIccOneHomeomorph_apply (x : Set.Icc (0 : ℝ) 1) :
    sqIccOneHomeomorph x = sqIccOne x := rfl

@[simp, grind =]
theorem sqIccOneHomeomorph_symm_apply (x : Set.Icc (0 : ℝ) 1) :
    sqIccOneHomeomorph.symm x = sqrtIccOne x := rfl

/-- Additive $\mathbb{Z}$-action on $[0, 1]$ generated by `Dynamics.sqIccOneHomeomorph`. -/
@[instance_reducible]
noncomputable def sqIccOneIntAddAction : AddAction ℤ (Set.Icc (0 : ℝ) 1) :=
  sqIccOneHomeomorph.flow.toAddAction

private lemma continuousConstVAdd_sqIccOneInt :
    @ContinuousConstVAdd ℤ (Set.Icc (0 : ℝ) 1) _ sqIccOneIntAddAction.toVAdd := by
  let _ : VAdd ℤ (Set.Icc (0 : ℝ) 1) := sqIccOneIntAddAction.toVAdd
  exact ⟨fun g ↦ (sqIccOneHomeomorph ^ g).continuous⟩

private lemma sqIccOneHomeomorph_pow_apply :
    ∀ (n : ℕ) (x : Set.Icc (0 : ℝ) 1), (sqIccOneHomeomorph ^ n) x = sqIccOne^[n] x
  | 0, _ => rfl
  | n + 1, x => by
    rw [pow_succ', Homeomorph.mul_apply, sqIccOneHomeomorph_pow_apply n x,
      sqIccOneHomeomorph_apply, Function.iterate_succ_apply']

private lemma sqIccOneHomeomorph_symm_pow_apply :
    ∀ (n : ℕ) (x : Set.Icc (0 : ℝ) 1), (sqIccOneHomeomorph⁻¹ ^ n) x = sqrtIccOne^[n] x
  | 0, _ => rfl
  | n + 1, x => by
    rw [pow_succ', Homeomorph.mul_apply, sqIccOneHomeomorph_symm_pow_apply n x,
      Function.iterate_succ_apply']; rfl

private lemma vadd_nat_sqIccOne (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    @HVAdd.hVAdd ℤ (Set.Icc (0 : ℝ) 1) _ (@instHVAdd _ _ sqIccOneIntAddAction.toVAdd) (n : ℤ) x =
      sqIccOne^[n] x := by
  change (sqIccOneHomeomorph ^ (n : ℤ)) x = sqIccOne^[n] x
  rw [zpow_natCast, sqIccOneHomeomorph_pow_apply]

private lemma coe_le_iterate_sqIccOne (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    ((sqIccOne^[n] x : Set.Icc (0 : ℝ) 1) : ℝ) ≤ x.1 := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_sqIccOne]
    nlinarith [(sqIccOne^[k] x).2.1, (sqIccOne^[k] x).2.2]

private lemma coe_le_iterate_sqrtIccOne (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    x.1 ≤ ((sqrtIccOne^[n] x : Set.Icc (0 : ℝ) 1) : ℝ) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_sqrtIccOne]
    exact ih.trans (Real.le_sqrt_of_sq_le (by nlinarith [(sqrtIccOne^[k] x).2.1,
      (sqrtIccOne^[k] x).2.2]))

/-- Under `Dynamics.sqIccOneHomeomorph` on $[0, 1]$, $0$ and $1 / 2$ are proximal. -/
theorem proximal_int_sqIccOne_zero_half :
    @AddAction.Proximal ℤ (Set.Icc (0 : ℝ) 1) _ sqIccOneIntAddAction.toVAdd
      ⟨0, by norm_num⟩ ⟨1 / 2, by norm_num⟩ := by
  let _ : AddAction ℤ (Set.Icc (0 : ℝ) 1) := sqIccOneIntAddAction
  rw [AddAction.proximal_iff_forall_pos_exists_dist_lt]; intro ε hε
  have hprox : AddAction.Proximal ℕ (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ⟨0, by norm_num⟩ :=
    proximal_nat_sqIccOne_zero (by norm_num)
  obtain ⟨n, hn⟩ := (AddAction.proximal_iff_forall_pos_exists_dist_lt.mp hprox.symm) ε hε
  exact ⟨(n : ℤ), by rwa [vadd_nat_sqIccOne, vadd_nat_sqIccOne]⟩

/-- Under `Dynamics.sqIccOneHomeomorph` on $[0, 1]$, $0$ and $1 / 2$ are classically regionally
proximal. -/
theorem isClassicalRP_int_sqIccOne_zero_half :
    @AddAction.IsClassicalRP ℤ (Set.Icc (0 : ℝ) 1) _ sqIccOneIntAddAction.toVAdd
      ⟨0, by norm_num⟩ ⟨1 / 2, by norm_num⟩ := by
  let _ : AddAction ℤ (Set.Icc (0 : ℝ) 1) := sqIccOneIntAddAction
  exact proximal_int_sqIccOne_zero_half.isClassicalRP

/-- Under `Dynamics.sqIccOneHomeomorph` on $[0, 1]$, $(1 / 2, 0)$ is
$(\top, \top)$-regionally proximal. -/
theorem regionallyProximal_int_sqIccOne_half_zero :
    @AddAction.RegionallyProximal ℤ _ (Set.Icc (0 : ℝ) 1) _ sqIccOneIntAddAction.toVAdd
      (⊤ : AddSubgroup ℤ) ⊤ ⟨1 / 2, by norm_num⟩ ⟨0, by norm_num⟩ := by
  let _ : AddAction ℤ (Set.Icc (0 : ℝ) 1) := sqIccOneIntAddAction
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  rw [AddAction.regionallyProximal_iff, AddAction.dynamicalCubes_def, Metric.mem_closure_iff]
  intro ε hε
  have hprox : AddAction.Proximal ℕ x₀ z₀ := proximal_nat_sqIccOne_zero (by norm_num)
  obtain ⟨n, hn⟩ := (AddAction.proximal_iff_forall_pos_exists_dist_lt.mp hprox) ε hε
  have hz₀_eq : sqIccOne^[n] z₀ = z₀ :=
    Subtype.ext <| (coe_iterate_sqIccOne n z₀).trans (zero_pow (pow_ne_zero n two_ne_zero))
  have hd1 : dist z₀ ((n : ℤ) +ᵥ x₀) < ε := by
    rw [dist_comm, vadd_nat_sqIccOne]; simpa only [vadd_sqIccOne_apply, hz₀_eq] using hn
  have hz₀_val : (z₀ : ℝ) = 0 := rfl
  have hd2 : dist z₀ (((n : ℤ) + (n : ℤ)) +ᵥ x₀) < ε := by
    rw [show ((n : ℤ) + (n : ℤ)) = ((n + n : ℕ) : ℤ) by push_cast; rfl, vadd_nat_sqIccOne,
      Subtype.dist_eq, Real.dist_eq, hz₀_val, zero_sub, abs_neg,
      abs_of_nonneg (sqIccOne^[n + n] x₀).2.1, Function.iterate_add_apply]
    rw [vadd_nat_sqIccOne, Subtype.dist_eq, Real.dist_eq, hz₀_val, zero_sub, abs_neg,
      abs_of_nonneg (sqIccOne^[n] x₀).2.1] at hd1
    exact (coe_le_iterate_sqIccOne n (sqIccOne^[n] x₀)).trans_lt hd1
  refine ⟨(x₀, (n : ℤ) +ᵥ x₀, (n : ℤ) +ᵥ x₀, ((n : ℤ) + (n : ℤ)) +ᵥ x₀),
    ⟨x₀, n, n, AddSubgroup.mem_top _, AddSubgroup.mem_top _, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_self, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
  exact ⟨hε, hd1, hd1, hd2⟩

/-- Hypothesis-sharpness witness: on non-minimal $[0, 1]$ under `Dynamics.sqIccOneHomeomorph`,
$(0, 1 / 2)$ is classically regionally proximal yet not $(\top, \top)$-regionally proximal, showing
that minimality cannot be omitted in `AddAction.IsClassicalRP.regionallyProximal_of_isMinimal` or
`AddAction.RegionallyProximal.symm_of_isMinimal`. -/
theorem not_regionallyProximal_int_sqIccOne_zero_half :
    ¬ @AddAction.RegionallyProximal ℤ _ (Set.Icc (0 : ℝ) 1) _ sqIccOneIntAddAction.toVAdd
      (⊤ : AddSubgroup ℤ) ⊤ ⟨0, by norm_num⟩ ⟨1 / 2, by norm_num⟩ := by
  let _ : AddAction ℤ (Set.Icc (0 : ℝ) 1) := sqIccOneIntAddAction
  intro hRP
  rw [AddAction.regionallyProximal_iff, AddAction.dynamicalCubes_def, Metric.mem_closure_iff] at hRP
  obtain ⟨_, ⟨z, g₁, g₂, -, -, rfl⟩, hdist⟩ := hRP (1 / 10) (by norm_num)
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
  rcases hdist with ⟨hdz, hdb, hdc, hdd⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hdz hdb hdc hdd
  have hz_lt : z.1 < 1 / 10 := by linarith [abs_lt.mp hdz]
  have hb_gt : 4 / 10 < (g₁ +ᵥ z : Set.Icc (0 : ℝ) 1).1 := by linarith [abs_lt.mp hdb]
  have hc_gt : 4 / 10 < (g₂ +ᵥ z : Set.Icc (0 : ℝ) 1).1 := by linarith [abs_lt.mp hdc]
  have hd_lt : ((g₁ + g₂) +ᵥ z : Set.Icc (0 : ℝ) 1).1 < 6 / 10 := by linarith [abs_lt.mp hdd]
  cases g₂ with
  | ofNat m =>
    have hle : (Int.ofNat m +ᵥ z : Set.Icc (0 : ℝ) 1).1 ≤ z.1 := by
      change ((m : ℤ) +ᵥ z : Set.Icc (0 : ℝ) 1).1 ≤ z.1
      rw [vadd_nat_sqIccOne]; exact coe_le_iterate_sqIccOne m z
    linarith
  | negSucc k =>
    have hd_eq : ((g₁ + Int.negSucc k) +ᵥ z) = sqrtIccOne^[k + 1] (g₁ +ᵥ z) := by
      rw [add_comm, add_vadd]
      change (sqIccOneHomeomorph ^ Int.negSucc k) (g₁ +ᵥ z) = sqrtIccOne^[k + 1] (g₁ +ᵥ z)
      rw [zpow_negSucc, ← inv_pow, sqIccOneHomeomorph_symm_pow_apply]
    have hsqrt_le : √(g₁ +ᵥ z : Set.Icc (0 : ℝ) 1).1 ≤ ((g₁ + Int.negSucc k) +ᵥ z).1 := by
      rw [hd_eq, Function.iterate_succ_apply]
      exact coe_le_iterate_sqrtIccOne k (sqrtIccOne (g₁ +ᵥ z))
    have hd_nonneg : 0 ≤ ((g₁ + Int.negSucc k) +ᵥ z : Set.Icc (0 : ℝ) 1).1 :=
      ((g₁ + Int.negSucc k) +ᵥ z).2.1
    nlinarith [Real.sq_sqrt (g₁ +ᵥ z).2.1, Real.sqrt_nonneg (g₁ +ᵥ z : Set.Icc (0 : ℝ) 1).1]

end Dynamics

section ExistentialWitnesses

open scoped Dynamics

private lemma continuousConstVAdd_refl_icc :
    @ContinuousConstVAdd ℤ (Set.Icc (0 : ℝ) 1) _
      (Homeomorph.refl (Set.Icc (0 : ℝ) 1)).flow.toAddAction.toVAdd := by
  let _ : VAdd ℤ (Set.Icc (0 : ℝ) 1) :=
    (Homeomorph.refl (Set.Icc (0 : ℝ) 1)).flow.toAddAction.toVAdd
  exact ⟨fun g ↦ ((Homeomorph.refl (Set.Icc (0 : ℝ) 1)) ^ g).continuous⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `AddAction.IsClassicalRP`. -/
theorem AddAction.exists_nontrivial_ne_and_isClassicalRP :
    ∃ (G X : Type) (_ : AddCommGroup G) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Nontrivial X) (_ : AddAction G X) (_ : ContinuousConstVAdd G X) (x y : X),
        x ≠ y ∧ AddAction.IsClassicalRP G x y :=
  ⟨ℤ, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Dynamics.sqIccOneIntAddAction, Dynamics.continuousConstVAdd_sqIccOneInt,
    ⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩,
    fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv,
    Dynamics.isClassicalRP_int_sqIccOne_zero_half⟩

/-- Negative `[Nontrivial]` separation witness for `AddAction.IsClassicalRP`. -/
theorem AddAction.exists_nontrivial_not_isClassicalRP :
    ∃ (G X : Type) (_ : AddCommGroup G) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Nontrivial X) (_ : AddAction G X) (_ : ContinuousConstVAdd G X) (x y : X),
        x ≠ y ∧ ¬ AddAction.IsClassicalRP G x y := by
  refine ⟨ℤ, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, (Homeomorph.refl (Set.Icc (0 : ℝ) 1)).flow.toAddAction,
    continuousConstVAdd_refl_icc, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩,
    fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv, ?_⟩
  let _ : AddAction ℤ (Set.Icc (0 : ℝ) 1) :=
    (Homeomorph.refl (Set.Icc (0 : ℝ) 1)).flow.toAddAction
  have _ : AddAction.IsUniformEquicontinuous ℤ (Set.Icc (0 : ℝ) 1) :=
    AddAction.isUniformEquicontinuous_of_lipschitz_one fun g x y ↦ by
      have hv : ∀ z : Set.Icc (0 : ℝ) 1, g +ᵥ z = z := fun z ↦ by
        change ((1 : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) ^ g) z = z; rw [one_zpow]; rfl
      rw [hv, hv]
  intro hRP
  have hv := congrArg Subtype.val (AddAction.IsUniformEquicontinuous.eq_of_isClassicalRP hRP)
  norm_num at hv

/-- Positive `[Nontrivial]` non-vacuity witness for `MulAction.IsClassicalRP`. -/
theorem MulAction.exists_nontrivial_ne_and_isClassicalRP :
    ∃ (G X : Type) (_ : CommGroup G) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Nontrivial X) (_ : MulAction G X) (_ : ContinuousConstSMul G X) (x y : X),
        x ≠ y ∧ MulAction.IsClassicalRP G x y := by
  obtain ⟨G, X, _, uX, cX, t2X, ntX, _, _, x, y, hne, hRP⟩ :=
    AddAction.exists_nontrivial_ne_and_isClassicalRP
  exact ⟨Multiplicative G, X, inferInstance, uX, cX, t2X, ntX, inferInstance,
    ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩, x, y, hne, fun U hU ↦
      let ⟨x', y', g, hx', hy', hg⟩ := hRP U hU; ⟨x', y', Multiplicative.ofAdd g, hx', hy', hg⟩⟩

/-- Negative `[Nontrivial]` separation witness for `MulAction.IsClassicalRP`. -/
theorem MulAction.exists_nontrivial_not_isClassicalRP :
    ∃ (G X : Type) (_ : CommGroup G) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Nontrivial X) (_ : MulAction G X) (_ : ContinuousConstSMul G X) (x y : X),
        x ≠ y ∧ ¬ MulAction.IsClassicalRP G x y := by
  obtain ⟨G, X, _, uX, cX, t2X, ntX, _, _, x, y, hne, hnRP⟩ :=
    AddAction.exists_nontrivial_not_isClassicalRP
  exact ⟨Multiplicative G, X, inferInstance, uX, cX, t2X, ntX, inferInstance,
    ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩, x, y, hne, fun hRP ↦ hnRP fun U hU ↦
      let ⟨x', y', g, hx', hy', hg⟩ := hRP U hU; ⟨x', y', Multiplicative.toAdd g, hx', hy', hg⟩⟩

end ExistentialWitnesses

end
