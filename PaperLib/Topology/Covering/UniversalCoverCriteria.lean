module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Basic
public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.HawaiianEarring
public import PaperLib.Dynamics.TopologicalAnosovRigidity.MonotoneCellUnion
public import PaperLib.Topology.Covering.Section

import Mathlib.Topology.CompactOpen
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Covering
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.HawaiianWinding
import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.Permanence

/-!
# Universal Covering Criteria, Covering-Theoretic Simple Connectivity, and Obstructions

This module develops foundational criteria for universal coverings and covering-theoretic simple
connectivity, all proved under standard Lean axioms.

## Main declarations

* `TopologicalSpace.CoveringIso`: isomorphism of covering maps over a common base space, together
  with reflexivity, symmetry, transitivity, extensionality, and the induced deck-group isomorphism
  `TopologicalSpace.CoveringIso.deckMulEquiv`.
* `TopologicalSpace.IsCoveringSimplyConnected`: covering-theoretic simple connectivity requiring
  connectedness, local connectedness, and that every surjective covering map from a connected,
  locally connected space be isomorphic over the base to the identity map, together with
  `TopologicalSpace.isGloballyTrivial_of_isUniversalCoveringMap_comp`,
  `TopologicalSpace.nonempty_coveringIso_id_of_isCoveringMap_of_simplyConnected`, and
  `TopologicalSpace.isCoveringSimplyConnected_of_simplyConnectedSpace`.
* `TopologicalSpace.isUniversalCoveringMap_universalCover_proj`,
  `TopologicalSpace.exists_isUniversalCoveringMap_of_semilocallySimplyConnected`,
  `TopologicalSpace.nonempty_coveringIso_of_isUniversalCoveringMap`,
  `TopologicalSpace.nonempty_deckMulEquiv_of_isUniversalCoveringMap`, and
  `TopologicalSpace.exists_isUniversalCoveringMap_iff_semilocallySimplyConnected`: existence,
  uniqueness up to covering isomorphism, deck-group invariance, and exact characterization of
  universal coverings via semilocal simple connectivity.
* `TopologicalSpace.semilocallySimplyConnectedSpace_of_isUniversalCoveringMap`,
  `TopologicalSpace.locallyPathConnectedSpace_pi`,
  `TopologicalSpace.not_exists_isUniversalCoveringMap_pi_circle`,
  `TopologicalSpace.not_exists_isUniversalCoveringMap_nat_pi_circle`,
  `TopologicalSpace.not_exists_isUniversalCoveringMap_nat_pi_circle_type`,
  `TopologicalSpace.nat_pi_circle_connected_and_no_universalCover`, and
  `TopologicalSpace.not_exists_isUniversalCoveringMap_hawaiianEarring`: necessity of semilocal
  simple connectivity and explicit obstructions on infinite products of circles (including
  `ℕ → Circle`, which is connected, locally connected, path-connected, and locally path-connected)
  and on the Hawaiian earring.
* `TopologicalSpace.simplyConnectedSpace_iff_forall_loop_homotopic_refl`,
  `TopologicalSpace.continuousMap_homotopic_const_of_path`, and
  `TopologicalSpace.circle_paths_freely_homotopic_const_and_not_simplyConnected`: characterization
  of simple connectivity via endpoint-fixing loop null-homotopies contrasted with the universal
  free null-homotopy of every path.
-/

public section

open Function Set Topology

universe u v w

namespace TopologicalSpace

/-! ### Isomorphisms of covering spaces -/

section CoveringIso

/-- An isomorphism between covering spaces `p₁ : E₁ → X` and `p₂ : E₂ → X` over a common base `X`
is a homeomorphism `toHomeomorph : E₁ ≃ₜ E₂` intertwining the base projections, i.e.,
`p₂ ∘ toHomeomorph = p₁`. -/
@[ext]
structure CoveringIso {E₁ E₂ X : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [TopologicalSpace X] (p₁ : E₁ → X) (p₂ : E₂ → X) where
  /-- The underlying homeomorphism between the total spaces. -/
  toHomeomorph : E₁ ≃ₜ E₂
  /-- Compatibility of the homeomorphism with the base projections. -/
  comp_eq : p₂ ∘ toHomeomorph = p₁

variable {E₁ E₂ E₃ X : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
  [TopologicalSpace E₃] [TopologicalSpace X]
variable {p₁ : E₁ → X} {p₂ : E₂ → X} {p₃ : E₃ → X}

/-- Pointwise projection compatibility for a `CoveringIso`. -/
lemma CoveringIso.comp_apply (e : CoveringIso p₁ p₂) (x : E₁) :
    p₂ (e.toHomeomorph x) = p₁ x :=
  congr_fun e.comp_eq x

/-- Pointwise projection compatibility for the inverse homeomorphism of a `CoveringIso`. -/
lemma CoveringIso.symm_comp_apply (e : CoveringIso p₁ p₂) (y : E₂) :
    p₁ (e.toHomeomorph.symm y) = p₂ y := by
  rw [← e.comp_apply, Homeomorph.apply_symm_apply]

/-- The identity isomorphism of a covering map `p : E → X` with itself. -/
def CoveringIso.refl (p : E₁ → X) : CoveringIso p p where
  toHomeomorph := Homeomorph.refl E₁
  comp_eq := rfl

/-- Definitional formula for `CoveringIso.refl`. -/
lemma CoveringIso.refl_def (p : E₁ → X) :
    CoveringIso.refl p = ⟨Homeomorph.refl E₁, rfl⟩ := by
  rfl

/-- The underlying homeomorphism of `CoveringIso.refl` is `Homeomorph.refl`. -/
@[simp, grind =]
lemma CoveringIso.refl_toHomeomorph (p : E₁ → X) :
    (CoveringIso.refl p).toHomeomorph = Homeomorph.refl E₁ := by
  rfl

/-- The inverse of a covering isomorphism `e : CoveringIso p₁ p₂`. -/
def CoveringIso.symm (e : CoveringIso p₁ p₂) : CoveringIso p₂ p₁ where
  toHomeomorph := e.toHomeomorph.symm
  comp_eq := funext fun y ↦ e.symm_comp_apply y

/-- Definitional formula for `CoveringIso.symm`. -/
lemma CoveringIso.symm_def (e : CoveringIso p₁ p₂) :
    e.symm = ⟨e.toHomeomorph.symm, funext fun y ↦ e.symm_comp_apply y⟩ := by
  rfl

/-- The underlying homeomorphism of `e.symm` is `e.toHomeomorph.symm`. -/
@[simp, grind =]
lemma CoveringIso.symm_toHomeomorph (e : CoveringIso p₁ p₂) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := by
  rfl

/-- Involution law for `CoveringIso.symm`. -/
@[simp, grind =]
lemma CoveringIso.symm_symm (e : CoveringIso p₁ p₂) : e.symm.symm = e := by
  ext x; rfl

/-- Composition of covering isomorphisms `e₁ : CoveringIso p₁ p₂` and `e₂ : CoveringIso p₂ p₃`. -/
def CoveringIso.trans (e₁ : CoveringIso p₁ p₂) (e₂ : CoveringIso p₂ p₃) :
    CoveringIso p₁ p₃ where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  comp_eq := funext fun x ↦ by
    change p₃ (e₂.toHomeomorph (e₁.toHomeomorph x)) = p₁ x
    rw [e₂.comp_apply, e₁.comp_apply]

/-- Definitional formula for `CoveringIso.trans`. -/
lemma CoveringIso.trans_def (e₁ : CoveringIso p₁ p₂) (e₂ : CoveringIso p₂ p₃) :
    e₁.trans e₂ = ⟨e₁.toHomeomorph.trans e₂.toHomeomorph, funext fun x ↦ by
      change p₃ (e₂.toHomeomorph (e₁.toHomeomorph x)) = p₁ x
      rw [e₂.comp_apply, e₁.comp_apply]⟩ := by
  rfl

/-- The underlying homeomorphism of `e₁.trans e₂` is the composition of the underlying
homeomorphisms. -/
@[simp, grind =]
lemma CoveringIso.trans_toHomeomorph (e₁ : CoveringIso p₁ p₂) (e₂ : CoveringIso p₂ p₃) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := by
  rfl

/-- Conjugation by a covering isomorphism `e : CoveringIso p₁ p₂` induces a group isomorphism
`deck p₁ ≃* deck p₂` between deck transformation groups. -/
def CoveringIso.deckMulEquiv (e : CoveringIso p₁ p₂) : deck p₁ ≃* deck p₂ where
  toFun g :=
    ⟨(e.toHomeomorph.symm.trans (g : E₁ ≃ₜ E₁)).trans e.toHomeomorph, by
      rw [deck.mem_iff]
      ext y
      change p₂ (e.toHomeomorph ((g : E₁ ≃ₜ E₁) (e.toHomeomorph.symm y))) = p₂ y
      have hg : p₁ ((g : E₁ ≃ₜ E₁) (e.toHomeomorph.symm y)) = p₁ (e.toHomeomorph.symm y) :=
        congr_fun (deck.comp_eq g) (e.toHomeomorph.symm y)
      rw [e.comp_apply, hg, e.symm_comp_apply]⟩
  invFun h :=
    ⟨(e.toHomeomorph.trans (h : E₂ ≃ₜ E₂)).trans e.toHomeomorph.symm, by
      rw [deck.mem_iff]
      ext x
      change p₁ (e.toHomeomorph.symm ((h : E₂ ≃ₜ E₂) (e.toHomeomorph x))) = p₁ x
      have hh : p₂ ((h : E₂ ≃ₜ E₂) (e.toHomeomorph x)) = p₂ (e.toHomeomorph x) :=
        congr_fun (deck.comp_eq h) (e.toHomeomorph x)
      rw [e.symm_comp_apply, hh, e.comp_apply]⟩
  left_inv g := by
    ext x
    change e.toHomeomorph.symm (e.toHomeomorph ((g : E₁ ≃ₜ E₁)
      (e.toHomeomorph.symm (e.toHomeomorph x)))) = (g : E₁ ≃ₜ E₁) x
    simp
  right_inv h := by
    ext y
    change e.toHomeomorph (e.toHomeomorph.symm ((h : E₂ ≃ₜ E₂)
      (e.toHomeomorph (e.toHomeomorph.symm y)))) = (h : E₂ ≃ₜ E₂) y
    simp
  map_mul' g₁ g₂ := by
    ext y
    change e.toHomeomorph ((g₁ : E₁ ≃ₜ E₁) ((g₂ : E₁ ≃ₜ E₁) (e.toHomeomorph.symm y))) =
      e.toHomeomorph ((g₁ : E₁ ≃ₜ E₁) (e.toHomeomorph.symm
        (e.toHomeomorph ((g₂ : E₁ ≃ₜ E₁) (e.toHomeomorph.symm y)))))
    simp

/-- Definitional formula for the forward action of `CoveringIso.deckMulEquiv`. -/
lemma CoveringIso.deckMulEquiv_def (e : CoveringIso p₁ p₂) (g : deck p₁) :
    ((e.deckMulEquiv g : deck p₂) : E₂ ≃ₜ E₂) =
      (e.toHomeomorph.symm.trans (g : E₁ ≃ₜ E₁)).trans e.toHomeomorph := by
  rfl

/-- Pointwise evaluation of `CoveringIso.deckMulEquiv`. -/
@[simp, grind =]
lemma CoveringIso.deckMulEquiv_apply_apply (e : CoveringIso p₁ p₂) (g : deck p₁) (y : E₂) :
    ((e.deckMulEquiv g : deck p₂) : E₂ ≃ₜ E₂) y =
      e.toHomeomorph ((g : E₁ ≃ₜ E₁) (e.toHomeomorph.symm y)) := by
  rfl

/-- Pointwise evaluation of the inverse of `CoveringIso.deckMulEquiv`. -/
@[simp, grind =]
lemma CoveringIso.deckMulEquiv_symm_apply_apply (e : CoveringIso p₁ p₂) (h : deck p₂) (x : E₁) :
    ((e.deckMulEquiv.symm h : deck p₁) : E₁ ≃ₜ E₁) x =
      e.toHomeomorph.symm ((h : E₂ ≃ₜ E₂) (e.toHomeomorph x)) := by
  rfl

end CoveringIso

/-! ### Covering-theoretic simple connectivity -/

section CoveringSimplyConnected

/-- A topological space `X : Type u` is **covering-theoretically simply connected** if it is
connected, locally connected, and every surjective covering map `p : E → X` from a connected,
locally connected space `E : Type u` is isomorphic over `X` to `id : X → X`. -/
def IsCoveringSimplyConnected (X : Type u) [TopologicalSpace X] : Prop :=
  ConnectedSpace X ∧ LocallyConnectedSpace X ∧
    ∀ (E : Type u) [TopologicalSpace E] [ConnectedSpace E] [LocallyConnectedSpace E]
      (p : E → X), IsCoveringMap p → Function.Surjective p → Nonempty (CoveringIso p id)

/-- Definitional unfolding of `TopologicalSpace.IsCoveringSimplyConnected`. -/
lemma isCoveringSimplyConnected_def (X : Type u) [TopologicalSpace X] :
    IsCoveringSimplyConnected X =
      (ConnectedSpace X ∧ LocallyConnectedSpace X ∧
        ∀ (E : Type u) [TopologicalSpace E] [ConnectedSpace E] [LocallyConnectedSpace E]
          (p : E → X), IsCoveringMap p → Function.Surjective p → Nonempty (CoveringIso p id)) := by
  rfl

/-- Characterization of `TopologicalSpace.IsCoveringSimplyConnected`. -/
@[simp, grind =]
lemma isCoveringSimplyConnected_iff {X : Type u} [TopologicalSpace X] :
    IsCoveringSimplyConnected X ↔
      ConnectedSpace X ∧ LocallyConnectedSpace X ∧
        ∀ (E : Type u) [TopologicalSpace E] [ConnectedSpace E] [LocallyConnectedSpace E]
          (p : E → X), IsCoveringMap p → Function.Surjective p → Nonempty (CoveringIso p id) := by
  rfl

/-- Every covering map `Q : F → E` over the total space `E` of a universal covering map
`P : E → M` is globally trivial. -/
theorem isGloballyTrivial_of_isUniversalCoveringMap_comp
    {F E M : Type*} [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace M]
    {P : E → M} (hP : IsUniversalCoveringMap P) {Q : F → E} (hQ : IsCoveringMap Q) :
    IsGloballyTrivial Q := by
  have ⟨_, hsc, hlpc, _⟩ := isUniversalCoveringMap_iff.mp hP
  exact hQ.isGloballyTrivial_of_simplyConnectedSpace

/-- Any surjective covering map `p : E → X` from a connected space `E` onto a simply connected,
locally path-connected space `X` is isomorphic over `X` to the identity map `id : X → X`. -/
theorem nonempty_coveringIso_id_of_isCoveringMap_of_simplyConnected
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ConnectedSpace E]
    {p : E → X} (hp : IsCoveringMap p) (hsurj : Function.Surjective p) :
    Nonempty (CoveringIso p id) := by
  have htriv : IsGloballyTrivial p := hp.isGloballyTrivial_of_simplyConnectedSpace
  obtain ⟨F, tF, hdisc, H, hH⟩ := isGloballyTrivial_iff.mp htriv
  let : TopologicalSpace F := tF
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨e₀, _⟩ := hsurj x₀
  let f₀ : F := (H e₀).2
  have hconnF : ConnectedSpace F := by
    have hsurj_snd : Function.Surjective (Prod.snd ∘ H : E → F) := fun f ↦
      ⟨H.symm (x₀, f), by simp⟩
    exact hsurj_snd.connectedSpace (continuous_snd.comp H.continuous)
  have hsubF : Subsingleton F := by
    refine ⟨fun f₁ f₂ ↦ ?_⟩
    have hclopen : IsClopen ({f₁} : Set F) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have huniv : ({f₁} : Set F) = Set.univ := hclopen.eq_univ ⟨f₁, rfl⟩
    have hmem : f₂ ∈ ({f₁} : Set F) := huniv.symm ▸ Set.mem_univ f₂
    exact (Set.mem_singleton_iff.mp hmem).symm
  let proj : X × F ≃ₜ X :=
    { toFun := Prod.fst
      invFun := fun x ↦ (x, f₀)
      left_inv := fun ⟨_, f⟩ ↦ Prod.ext rfl (hsubF.elim f₀ f)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prodMk continuous_const }
  refine ⟨⟨H.trans proj, ?_⟩⟩
  ext e
  exact congr_fun hH e

/-- Every simply connected, locally path-connected topological space is covering-theoretically
simply connected. -/
theorem isCoveringSimplyConnected_of_simplyConnectedSpace {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    IsCoveringSimplyConnected X := by
  rw [isCoveringSimplyConnected_iff]
  refine ⟨inferInstance, inferInstance, fun E _ _ _ p hp hsurj ↦ ?_⟩
  exact nonempty_coveringIso_id_of_isCoveringMap_of_simplyConnected hp hsurj

end CoveringSimplyConnected

/-! ### Existence, uniqueness, and deck group of universal coverings -/

section ExistenceUniqueness

/-- For a path-connected, locally path-connected, semilocally simply connected space `X` and
basepoint `x₀ : X`, the canonical projection `TauCeti.UniversalCover.proj : UniversalCover x₀ → X`
is a universal covering map. -/
theorem isUniversalCoveringMap_universalCover_proj {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [TauCeti.SemilocallySimplyConnectedSpace X] (x₀ : X) :
    IsUniversalCoveringMap (TauCeti.UniversalCover.proj (x₀ := x₀)) := by
  rw [isUniversalCoveringMap_iff]
  exact ⟨TauCeti.UniversalCover.isCoveringMap x₀,
    TauCeti.UniversalCover.simplyConnectedSpace x₀,
    TauCeti.UniversalCover.locallyPathConnectedSpace x₀,
    inferInstance⟩

/-- Every path-connected, locally path-connected, semilocally simply connected space `X : Type u`
admits a universal covering map `P : E → X` with `E : Type u`. -/
theorem exists_isUniversalCoveringMap_of_semilocallySimplyConnected {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [TauCeti.SemilocallySimplyConnectedSpace X] :
    ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → X), IsUniversalCoveringMap P := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  exact ⟨TauCeti.UniversalCover x₀, inferInstance, TauCeti.UniversalCover.proj,
    isUniversalCoveringMap_universalCover_proj x₀⟩

/-- Any two universal covering maps over the same base space `M` are isomorphic over `M`. -/
theorem nonempty_coveringIso_of_isUniversalCoveringMap
    {E₁ E₂ M : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace M]
    {P₁ : E₁ → M} {P₂ : E₂ → M}
    (hP₁ : IsUniversalCoveringMap P₁) (hP₂ : IsUniversalCoveringMap P₂) :
    Nonempty (CoveringIso P₁ P₂) := by
  obtain ⟨Φ, hΦ⟩ := hP₁.exists_homeomorph_comp_eq hP₂
  exact ⟨⟨Φ, hΦ⟩⟩

/-- Any two universal covering maps over the same base space `M` have isomorphic deck
transformation groups. -/
theorem nonempty_deckMulEquiv_of_isUniversalCoveringMap
    {E₁ E₂ M : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace M]
    {P₁ : E₁ → M} {P₂ : E₂ → M}
    (hP₁ : IsUniversalCoveringMap P₁) (hP₂ : IsUniversalCoveringMap P₂) :
    Nonempty (deck P₁ ≃* deck P₂) := by
  obtain ⟨e⟩ := nonempty_coveringIso_of_isUniversalCoveringMap hP₁ hP₂
  exact ⟨e.deckMulEquiv⟩

end ExistenceUniqueness

/-! ### Necessity of semilocal simple connectivity and counterexamples -/

section NecessityAndCounterexamples

/-- If a space `M` admits a universal covering map `P : E → M`, then `M` is semilocally simply
connected. -/
theorem semilocallySimplyConnectedSpace_of_isUniversalCoveringMap
    {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    {P : E → M} (hP : IsUniversalCoveringMap P) :
    TauCeti.SemilocallySimplyConnectedSpace M := by
  have ⟨hcov, hsc, _, _⟩ := isUniversalCoveringMap_iff.mp hP
  exact TauCeti.SemilocallySimplyConnectedSpace.of_isCoveringMap hcov hP.surjective

/-- A path-connected, locally path-connected space `X : Type u` admits a universal covering map
if and only if `X` is semilocally simply connected. -/
theorem exists_isUniversalCoveringMap_iff_semilocallySimplyConnected {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] :
    (∃ (E : Type u) (_ : TopologicalSpace E) (P : E → X), IsUniversalCoveringMap P) ↔
      TauCeti.SemilocallySimplyConnectedSpace X := by
  refine ⟨?_, fun _ ↦ exists_isUniversalCoveringMap_of_semilocallySimplyConnected⟩
  rintro ⟨E, tE, P, hP⟩
  let : TopologicalSpace E := tE
  exact semilocallySimplyConnectedSpace_of_isUniversalCoveringMap hP

/-- An arbitrary product of path-connected, locally path-connected spaces is locally
path-connected. -/
theorem locallyPathConnectedSpace_pi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, PathConnectedSpace (X i)]
    [∀ i, LocallyPathConnectedSpace (X i)] :
    LocallyPathConnectedSpace (∀ i, X i) := by
  refine ⟨fun x ↦ Filter.hasBasis_self.mpr fun U hU ↦ ?_⟩
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨s, hsfin, t, ht, hsub⟩ := hU
  have hV : ∀ i : ι, ∃ V : Set (X i), V ∈ 𝓝 (x i) ∧ IsPathConnected V ∧
      (i ∈ s → V ⊆ t i) := by
    intro i
    by_cases hi : i ∈ s
    · refine ⟨pathComponentIn (t i) (x i), pathComponentIn_mem_nhds (ht i),
        isPathConnected_pathComponentIn (mem_of_mem_nhds (ht i)),
        fun _ ↦ pathComponentIn_subset⟩
    · exact ⟨Set.univ, Filter.univ_mem, isPathConnected_univ, fun h ↦ (hi h).elim⟩
  choose V hVnhds hVpc hVsub using hV
  refine ⟨Set.pi s V, ?_, ?_, ?_⟩
  · rw [nhds_pi, Filter.mem_pi]
    exact ⟨s, hsfin, V, hVnhds, Set.Subset.rfl⟩
  · refine ⟨x, fun i _ ↦ mem_of_mem_nhds (hVnhds i), fun y hy ↦ ?_⟩
    have hjoin : ∀ i : ι, ∃ γ : Path (x i) (y i), i ∈ s → ∀ r, γ r ∈ V i := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨γ, hγ⟩ := (hVpc i).joinedIn (x i) (mem_of_mem_nhds (hVnhds i)) (y i) (hy i hi)
        exact ⟨γ, fun _ ↦ hγ⟩
      · obtain ⟨γ⟩ := PathConnectedSpace.joined (x i) (y i)
        exact ⟨γ, fun h ↦ (hi h).elim⟩
    choose γ hγ using hjoin
    refine ⟨{
      toFun := fun r i ↦ γ i r
      continuous_toFun := continuous_pi fun i ↦ (γ i).continuous
      source' := funext fun i ↦ (γ i).source
      target' := funext fun i ↦ (γ i).target
    }, fun r i hi ↦ hγ i hi r⟩
  · intro y hy
    exact hsub fun i hi ↦ hVsub i hi (hy i hi)

/-- For any infinite index type `ι`, the infinite torus `ι → Circle` admits no universal covering
map (with total space in any universe `u`). -/
theorem not_exists_isUniversalCoveringMap_pi_circle (ι : Type*) [Infinite ι] :
    ¬ ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → (ι → Circle)),
      IsUniversalCoveringMap P := by
  rintro ⟨E, tE, P, hP⟩
  let : TopologicalSpace E := tE
  exact TauCeti.not_semilocallySimplyConnectedSpace_pi_circle ι
    (semilocallySimplyConnectedSpace_of_isUniversalCoveringMap hP)

/-- The countable infinite torus `ℕ → Circle` admits no universal covering map (with total space in
any universe `u`). -/
theorem not_exists_isUniversalCoveringMap_nat_pi_circle :
    ¬ ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → (ℕ → Circle)),
      IsUniversalCoveringMap P :=
  not_exists_isUniversalCoveringMap_pi_circle ℕ

/-- Universe-0 specialization of `not_exists_isUniversalCoveringMap_nat_pi_circle`: there is no
universal covering map `P : E → (ℕ → Circle)` with `E : Type`. -/
theorem not_exists_isUniversalCoveringMap_nat_pi_circle_type :
    ¬ ∃ (E : Type) (_ : TopologicalSpace E) (P : E → (ℕ → Circle)),
      IsUniversalCoveringMap P :=
  not_exists_isUniversalCoveringMap_nat_pi_circle.{0}

/-- The countable infinite torus `ℕ → Circle` is connected, locally connected, path-connected, and
locally path-connected, yet admits no universal covering map. -/
theorem nat_pi_circle_connected_and_no_universalCover :
    ConnectedSpace (ℕ → Circle) ∧
      LocallyConnectedSpace (ℕ → Circle) ∧
      PathConnectedSpace (ℕ → Circle) ∧
      LocallyPathConnectedSpace (ℕ → Circle) ∧
      ¬ ∃ (E : Type) (_ : TopologicalSpace E) (P : E → (ℕ → Circle)),
        IsUniversalCoveringMap P := by
  have hlpc : LocallyPathConnectedSpace (ℕ → Circle) := locallyPathConnectedSpace_pi
  have hlc : LocallyConnectedSpace (ℕ → Circle) := inferInstance
  exact ⟨inferInstance, hlc, inferInstance, hlpc,
    not_exists_isUniversalCoveringMap_nat_pi_circle_type⟩

/-- The Hawaiian earring `TauCeti.HawaiianEarring` admits no universal covering map (with total
space in any universe `u`). -/
theorem not_exists_isUniversalCoveringMap_hawaiianEarring :
    ¬ ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → TauCeti.HawaiianEarring),
      IsUniversalCoveringMap P := by
  rintro ⟨E, tE, P, hP⟩
  let : TopologicalSpace E := tE
  exact TauCeti.HawaiianEarring.not_semilocallySimplyConnectedSpace
    (semilocallySimplyConnectedSpace_of_isUniversalCoveringMap hP)

/-- The Hawaiian earring is compact, connected, locally connected, path-connected, and locally
path-connected, yet admits no universal covering map. -/
theorem hawaiianEarring_connected_and_no_universalCover :
    CompactSpace TauCeti.HawaiianEarring ∧
      ConnectedSpace TauCeti.HawaiianEarring ∧
      LocallyConnectedSpace TauCeti.HawaiianEarring ∧
      PathConnectedSpace TauCeti.HawaiianEarring ∧
      LocallyPathConnectedSpace TauCeti.HawaiianEarring ∧
      ¬ ∃ (E : Type) (_ : TopologicalSpace E) (P : E → TauCeti.HawaiianEarring),
        IsUniversalCoveringMap P :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_exists_isUniversalCoveringMap_hawaiianEarring.{0}⟩

end NecessityAndCounterexamples

/-! ### Loop null-homotopy characterization vs. free path homotopy -/

section LoopVsFreeHomotopy

/-- A path-connected topological space `X` is simply connected if and only if every loop based at
every point `x₀ : X` is path-homotopic (relative to its endpoints) to the constant loop at `x₀`. -/
theorem simplyConnectedSpace_iff_forall_loop_homotopic_refl {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] :
    SimplyConnectedSpace X ↔ ∀ (x₀ : X) (γ : Path x₀ x₀), γ.Homotopic (Path.refl x₀) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  exact and_iff_right inferInstance

/-- Every path `γ : Path a b` in any topological space `X` is freely homotopic (as a continuous
map `unitInterval → X`, without fixing endpoints) to the constant map at its starting point `a`. -/
theorem continuousMap_homotopic_const_of_path {X : Type*} [TopologicalSpace X]
    {a b : X} (γ : Path a b) :
    ContinuousMap.Homotopic γ.toContinuousMap (ContinuousMap.const unitInterval a) := by
  refine ⟨{
    toFun := fun p ↦ γ (unitInterval.symm p.1 * p.2)
    continuous_toFun := γ.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).mul continuous_snd)
    map_zero_left := fun t ↦ by
      simp [unitInterval.symm_zero]
    map_one_left := fun t ↦ by
      simp [unitInterval.symm_one]
  }⟩

/-- Contrast witness on `Circle`: every path in `Circle` is freely homotopic to a constant map,
yet `Circle` is not simply connected (so endpoint-fixing homotopy cannot be weakened to free
homotopy in the loop characterization of simple connectivity). -/
theorem circle_paths_freely_homotopic_const_and_not_simplyConnected :
    (∀ {a b : Circle} (γ : Path a b),
      ContinuousMap.Homotopic γ.toContinuousMap (ContinuousMap.const unitInterval a)) ∧
      ¬ SimplyConnectedSpace Circle :=
  ⟨fun γ ↦ continuousMap_homotopic_const_of_path γ, Circle.not_simplyConnectedSpace⟩

end LoopVsFreeHomotopy

end TopologicalSpace
