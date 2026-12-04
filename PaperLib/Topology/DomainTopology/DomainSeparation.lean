module

public import PaperLib.Topology.DomainTopology.CoConsonance
public import PaperLib.Topology.DomainTopology.StablyCompact
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.GDelta.Basic

import PaperLib.Topology.Baire.BanachCategory
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Rat

/-!
# Domain Separation Classes: Monotone Convergence, Stably Locally Compact, Completely Baire,
# LCS-Complete, $\odot$-Consonant, and Lens Closure Spaces

This module develops seven domain-topological and descriptive separation, completeness, and
consonance properties on canonical `Mathlib` and `PaperLib` carriers, together with their
structural implications, homeomorphism invariance, and `[Nontrivial]` separating witnesses:

- `TopologicalSpace.IsMonotoneConvergenceSpace`: $T_0$ $d$-spaces (`T0Space X ∧ IsDSpace X`),
  their derivation from quasi-sobriety and Scott-topologized directed-complete posets, and the
  witness `Prop`.
- `TopologicalSpace.IsStablyLocallyCompactSpace`: $T_0$ locally compact coherent sober spaces
  (`T0Space X ∧ LocallyCompactSpace X ∧ IsCoherentSpace X ∧ QuasiSober X`), weak Hausdorffness
  and co-sobriety implications, and the witness `ℝ`.
- `TopologicalSpace.IsLocallyStronglySober`: coherent weakly Hausdorff sober ($T_0$ and quasi-sober)
  spaces (`T0Space X ∧ QuasiSober X ∧ IsCoherentSpace X ∧ WeaklyHausdorffSpace X`), encompassing
  both stably locally compact spaces and Hausdorff spaces.
- `TopologicalSpace.IsCompletelyBaire`: spaces every closed subspace of which is a Baire space
  (`∀ F : Set X, IsClosed F → BaireSpace F`), satisfied by `ℝ` and refuted by `ℚ`.
- `TopologicalSpace.IsLCSComplete`: spaces admitting a topological embedding as a $G_\delta$ subset
  of some locally compact sober ($T_0$ and quasi-sober) space in the same universe, satisfied by
  `ℝ`.
- `TopologicalSpace.IsOdotConsonant`: spaces $X$ for which every finite power `Fin n × X` is
  consonant, holding for all locally compact spaces (such as `ℝ`) and failing for
  `TopologicalSpace.SorgenfreyLine`.
- `TopologicalSpace.HasLensClosureProperty`: the lens closure property `(*)` requiring
  `C ⊆ closure (Q ∩ C)` whenever `Q` is compact saturated, `C` is closed, and
  `C ⊆ closure (U ∩ C)` for every open `U ⊇ Q`, holding for all weakly Hausdorff spaces (in
  particular `ℝ`).

## Main declarations

- `TopologicalSpace.IsMonotoneConvergenceSpace`,
  `TopologicalSpace.isMonotoneConvergenceSpace_def`,
  `TopologicalSpace.isMonotoneConvergenceSpace_iff`: monotone convergence ($T_0$ $d$-) spaces,
  extractors `t0Space` and `isDSpace`, constructors `of_quasiSober` and
  `of_withScott_isDirectedComplete`, and homeomorphism invariance.
- `TopologicalSpace.IsStablyLocallyCompactSpace`,
  `TopologicalSpace.isStablyLocallyCompactSpace_def`,
  `TopologicalSpace.isStablyLocallyCompactSpace_iff`: stably locally compact spaces, extractors,
  `of_isStablyCompactSpace`, `of_t2Space_locallyCompactSpace`, `weaklyHausdorffSpace`,
  `coSoberSpace`, and homeomorphism invariance.
- `TopologicalSpace.IsLocallyStronglySober`,
  `TopologicalSpace.isLocallyStronglySober_def`,
  `TopologicalSpace.isLocallyStronglySober_iff`: locally strongly sober spaces, extractors
  (`t0Space`, `quasiSober`, `isCoherentSpace`, `weaklyHausdorffSpace`),
  `of_isStablyLocallyCompactSpace`, `of_t2Space`, and homeomorphism invariance.
- `TopologicalSpace.IsCompletelyBaire`, `TopologicalSpace.isCompletelyBaire_def`,
  `TopologicalSpace.isCompletelyBaire_iff`: completely Baire spaces, `baireSpace`,
  `isClosed_subtype`, `of_t2Space_locallyCompactSpace`, and homeomorphism invariance.
- `TopologicalSpace.IsLCSComplete`, `TopologicalSpace.isLCSComplete_def`,
  `TopologicalSpace.isLCSComplete_iff`: LCS-complete spaces, `t0Space`,
  `of_locallyCompact_quasiSober`, and homeomorphism invariance.
- `TopologicalSpace.IsOdotConsonant`, `TopologicalSpace.isOdotConsonant_def`,
  `TopologicalSpace.isOdotConsonant_iff`: $\odot$-consonant spaces, `isConsonant`,
  `of_locallyCompactSpace`, and homeomorphism invariance.
- `TopologicalSpace.HasLensClosureProperty`, `TopologicalSpace.hasLensClosureProperty_def`,
  `TopologicalSpace.hasLensClosureProperty_iff`: lens closure property `(*)`,
  `of_weaklyHausdorffSpace`, and homeomorphism invariance.
- `TopologicalSpace.isMonotoneConvergenceSpace_prop`,
  `TopologicalSpace.isStablyLocallyCompactSpace_real`,
  `TopologicalSpace.isLocallyStronglySober_real`,
  `TopologicalSpace.isCompletelyBaire_real`, `TopologicalSpace.not_isCompletelyBaire_rat`,
  `TopologicalSpace.isOdotConsonant_real`, `TopologicalSpace.not_isOdotConsonant_sorgenfreyLine`,
  `TopologicalSpace.isLCSComplete_real`, `TopologicalSpace.hasLensClosureProperty_real`:
  positive and negative separating witnesses.
-/

public section

open Filter Set Topology

universe u

namespace TopologicalSpace

/-! ### 1. Monotone Convergence Spaces -/

section MonotoneConvergence

/-- A topological space $X$ is a *monotone convergence space* if it is a $T_0$ $d$-space. -/
@[expose] def IsMonotoneConvergenceSpace (X : Type*) [TopologicalSpace X] : Prop :=
  T0Space X ∧ IsDSpace X

/-- Definitional formula for `TopologicalSpace.IsMonotoneConvergenceSpace`. -/
theorem isMonotoneConvergenceSpace_def (X : Type*) [TopologicalSpace X] :
    IsMonotoneConvergenceSpace X = (T0Space X ∧ IsDSpace X) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsMonotoneConvergenceSpace`. -/
@[simp, grind =]
theorem isMonotoneConvergenceSpace_iff {X : Type*} [TopologicalSpace X] :
    IsMonotoneConvergenceSpace X ↔ T0Space X ∧ IsDSpace X :=
  Iff.rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every monotone convergence space is $T_0$. -/
theorem IsMonotoneConvergenceSpace.t0Space (hX : IsMonotoneConvergenceSpace X) : T0Space X :=
  hX.1

/-- Every monotone convergence space is a $d$-space. -/
theorem IsMonotoneConvergenceSpace.isDSpace (hX : IsMonotoneConvergenceSpace X) : IsDSpace X :=
  hX.2

/-- Every $T_0$ quasi-sober space is a monotone convergence space. -/
theorem IsMonotoneConvergenceSpace.of_quasiSober [T0Space X] [QuasiSober X] :
    IsMonotoneConvergenceSpace X :=
  ⟨inferInstance, @IsDSpace.of_isWellFilteredSpace X _ IsWellFilteredSpace.of_quasiSober⟩

/-- Every directed-complete partial order equipped with the Scott topology (`Topology.WithScott P`)
is a monotone convergence space. -/
theorem IsMonotoneConvergenceSpace.of_withScott_isDirectedComplete
    (P : Type*) [PartialOrder P] [Order.IsDirectedComplete P] :
    IsMonotoneConvergenceSpace (Topology.WithScott P) := by
  refine ⟨inferInstance, ⟨fun D hD ↦ ?_⟩⟩
  let S : Set P := Topology.WithScott.ofScott '' D
  have hSne : S.Nonempty := hD.nonempty.image _
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hD.directedOn a ha b hb
    have hca : Topology.WithScott.ofScott a ≤ Topology.WithScott.ofScott c := by
      have hmem : a ∈ closure ({c} : Set (Topology.WithScott P)) :=
        specializes_iff_mem_closure.mp hac
      rwa [Topology.IsScott.closure_singleton, mem_Iic] at hmem
    have hcb : Topology.WithScott.ofScott b ≤ Topology.WithScott.ofScott c := by
      have hmem : b ∈ closure ({c} : Set (Topology.WithScott P)) :=
        specializes_iff_mem_closure.mp hbc
      rwa [Topology.IsScott.closure_singleton, mem_Iic] at hmem
    exact ⟨Topology.WithScott.ofScott c, ⟨c, hc, rfl⟩, hca, hcb⟩
  obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB hSne hSdir
  let x : Topology.WithScott P := Topology.WithScott.toScott u
  refine ⟨x, Subset.antisymm ?_ ?_⟩
  · refine closure_minimal (singleton_subset_iff.mpr ?_) isClosed_closure
    by_contra hxcl
    have hUopen : IsOpen ((closure D)ᶜ : Set (Topology.WithScott P)) :=
      isClosed_closure.isOpen_compl
    have hxU : x ∈ (closure D)ᶜ := hxcl
    have hscott := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott P) (D := Set.univ) (s := (closure D)ᶜ)).mp hUopen
    rw [dirSupInaccOn_univ] at hscott
    have hDdir : DirectedOn (· ≤ ·) D := fun a ha b hb ↦ by
      obtain ⟨_, ⟨c, hc, rfl⟩, hca, hcb⟩ := hSdir _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨c, hc, hca, hcb⟩
    have hxLUB : IsLUB D x :=
      ⟨fun d hd ↦ hu.1 ⟨d, hd, rfl⟩,
        fun b hb ↦ hu.2 fun _ ⟨d, hd, hdeq⟩ ↦ hdeq ▸ hb hd⟩
    obtain ⟨d, hdD, hdnot⟩ := hscott.2 hD.nonempty hDdir hxLUB hxU
    exact hdnot (subset_closure hdD)
  · refine closure_minimal (fun d hd ↦ ?_) isClosed_closure
    rw [Topology.IsScott.closure_singleton, mem_Iic]
    exact hu.1 ⟨d, hd, rfl⟩

private lemma isDirectedSet_of_homeomorph {e : X ≃ₜ Y} {D : Set Y} (hD : IsDirectedSet D) :
    IsDirectedSet (e ⁻¹' D) := by
  have heq : e ⁻¹' D = e.symm '' D := by
    ext x
    simp [e.symm_apply_eq]
  rw [heq]
  exact hD.image e.symm.continuous

private lemma isDSpace_of_homeomorph (e : X ≃ₜ Y) (hX : IsDSpace X) : IsDSpace Y := by
  refine ⟨fun D hD ↦ ?_⟩
  have hD' : IsDirectedSet (e ⁻¹' D) := isDirectedSet_of_homeomorph hD
  obtain ⟨x, hx⟩ := hX.exists_isGenericPoint_of_isDirectedSet hD'
  refine ⟨e x, ?_⟩
  have himg : e '' (e ⁻¹' D) = D := e.surjective.image_preimage D
  have hcl : closure (e '' (e ⁻¹' D)) = e '' closure (e ⁻¹' D) :=
    (e.image_closure (e ⁻¹' D)).symm
  have hx' : IsGenericPoint (e x) (closure (e '' closure (e ⁻¹' D))) := hx.image e.continuous
  have hclosed : IsClosed (e '' closure (e ⁻¹' D)) :=
    e.isClosed_image.mpr isClosed_closure
  rwa [hclosed.closure_eq, ← hcl, himg] at hx'

/-- Homeomorphic spaces simultaneously satisfy or fail `IsMonotoneConvergenceSpace`. -/
theorem IsMonotoneConvergenceSpace.homeomorph_iff (e : X ≃ₜ Y) :
    IsMonotoneConvergenceSpace X ↔ IsMonotoneConvergenceSpace Y := by
  constructor
  · rintro ⟨hT0, hD⟩
    exact ⟨@Homeomorph.t0Space X Y _ _ hT0 e, isDSpace_of_homeomorph e hD⟩
  · rintro ⟨hT0, hD⟩
    exact ⟨@Homeomorph.t0Space Y X _ _ hT0 e.symm, isDSpace_of_homeomorph e.symm hD⟩

end MonotoneConvergence

/-! ### 2. Stably Locally Compact and Locally Strongly Sober Spaces -/

section StablyLocallyCompact

/-- A topological space $X$ is *stably locally compact* if it is $T_0$, locally compact, coherent,
and quasi-sober. -/
@[expose] def IsStablyLocallyCompactSpace (X : Type*) [TopologicalSpace X] : Prop :=
  T0Space X ∧ LocallyCompactSpace X ∧ IsCoherentSpace X ∧ QuasiSober X

/-- Definitional formula for `TopologicalSpace.IsStablyLocallyCompactSpace`. -/
theorem isStablyLocallyCompactSpace_def (X : Type*) [TopologicalSpace X] :
    IsStablyLocallyCompactSpace X =
      (T0Space X ∧ LocallyCompactSpace X ∧ IsCoherentSpace X ∧ QuasiSober X) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsStablyLocallyCompactSpace`. -/
@[simp, grind =]
theorem isStablyLocallyCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStablyLocallyCompactSpace X ↔
      T0Space X ∧ LocallyCompactSpace X ∧ IsCoherentSpace X ∧ QuasiSober X :=
  Iff.rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every stably locally compact space is $T_0$. -/
theorem IsStablyLocallyCompactSpace.t0Space (hX : IsStablyLocallyCompactSpace X) : T0Space X :=
  hX.1

/-- Every stably locally compact space is locally compact. -/
theorem IsStablyLocallyCompactSpace.locallyCompactSpace (hX : IsStablyLocallyCompactSpace X) :
    LocallyCompactSpace X :=
  hX.2.1

/-- Every stably locally compact space is coherent. -/
theorem IsStablyLocallyCompactSpace.isCoherentSpace (hX : IsStablyLocallyCompactSpace X) :
    IsCoherentSpace X :=
  hX.2.2.1

/-- Every stably locally compact space is quasi-sober. -/
theorem IsStablyLocallyCompactSpace.quasiSober (hX : IsStablyLocallyCompactSpace X) :
    QuasiSober X :=
  hX.2.2.2

/-- Every stably compact space is stably locally compact. -/
theorem IsStablyLocallyCompactSpace.of_isStablyCompactSpace [IsStablyCompactSpace X] :
    IsStablyLocallyCompactSpace X :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Every locally compact Hausdorff space is stably locally compact. -/
theorem IsStablyLocallyCompactSpace.of_t2Space_locallyCompactSpace
    [T2Space X] [LocallyCompactSpace X] : IsStablyLocallyCompactSpace X :=
  ⟨inferInstance, inferInstance, IsCoherentSpace.of_t2Space, inferInstance⟩

/-- Every stably locally compact space is weakly Hausdorff. -/
theorem IsStablyLocallyCompactSpace.weaklyHausdorffSpace (hX : IsStablyLocallyCompactSpace X) :
    WeaklyHausdorffSpace X :=
  @WeaklyHausdorffSpace.of_locallyCompact_coherent_sober X _
    hX.locallyCompactSpace hX.isCoherentSpace hX.quasiSober

/-- Every stably locally compact space is co-sober. -/
theorem IsStablyLocallyCompactSpace.coSoberSpace (hX : IsStablyLocallyCompactSpace X) :
    CoSoberSpace X :=
  @CoSoberSpace.of_locallyCompactSpace_isCoherentSpace X _
    hX.t0Space hX.locallyCompactSpace hX.isCoherentSpace

/-- Homeomorphic spaces simultaneously satisfy or fail `IsStablyLocallyCompactSpace`. -/
theorem IsStablyLocallyCompactSpace.homeomorph_iff (e : X ≃ₜ Y) :
    IsStablyLocallyCompactSpace X ↔ IsStablyLocallyCompactSpace Y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hT0, hLC, hCoh, hSob⟩
    exact ⟨@Homeomorph.t0Space X Y _ _ hT0 e,
      @Topology.IsClosedEmbedding.locallyCompactSpace Y X _ _ hLC e.symm e.symm.isClosedEmbedding,
      @IsCoherentSpace.homeomorph X Y _ _ hCoh e,
      @Topology.IsClosedEmbedding.quasiSober Y X _ _ e.symm e.symm.isClosedEmbedding hSob⟩
  · rintro ⟨hT0, hLC, hCoh, hSob⟩
    exact ⟨@Homeomorph.t0Space Y X _ _ hT0 e.symm,
      @Topology.IsClosedEmbedding.locallyCompactSpace X Y _ _ hLC e e.isClosedEmbedding,
      @IsCoherentSpace.homeomorph Y X _ _ hCoh e.symm,
      @Topology.IsClosedEmbedding.quasiSober X Y _ _ e e.isClosedEmbedding hSob⟩

end StablyLocallyCompact

section LocallyStronglySober

/-- A topological space $X$ is *locally strongly sober* if it is sober ($T_0$ and quasi-sober),
coherent, and weakly Hausdorff. -/
@[expose] def IsLocallyStronglySober (X : Type*) [TopologicalSpace X] : Prop :=
  T0Space X ∧ QuasiSober X ∧ IsCoherentSpace X ∧ WeaklyHausdorffSpace X

/-- Definitional formula for `TopologicalSpace.IsLocallyStronglySober`. -/
theorem isLocallyStronglySober_def (X : Type*) [TopologicalSpace X] :
    IsLocallyStronglySober X =
      (T0Space X ∧ QuasiSober X ∧ IsCoherentSpace X ∧ WeaklyHausdorffSpace X) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsLocallyStronglySober`. -/
@[simp, grind =]
theorem isLocallyStronglySober_iff {X : Type*} [TopologicalSpace X] :
    IsLocallyStronglySober X ↔
      T0Space X ∧ QuasiSober X ∧ IsCoherentSpace X ∧ WeaklyHausdorffSpace X :=
  Iff.rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every locally strongly sober space is $T_0$. -/
theorem IsLocallyStronglySober.t0Space (hX : IsLocallyStronglySober X) : T0Space X :=
  hX.1

/-- Every locally strongly sober space is quasi-sober. -/
theorem IsLocallyStronglySober.quasiSober (hX : IsLocallyStronglySober X) : QuasiSober X :=
  hX.2.1

/-- Every locally strongly sober space is coherent. -/
theorem IsLocallyStronglySober.isCoherentSpace (hX : IsLocallyStronglySober X) :
    IsCoherentSpace X :=
  hX.2.2.1

/-- Every locally strongly sober space is weakly Hausdorff. -/
theorem IsLocallyStronglySober.weaklyHausdorffSpace (hX : IsLocallyStronglySober X) :
    WeaklyHausdorffSpace X :=
  hX.2.2.2

/-- Every stably locally compact space is locally strongly sober. -/
theorem IsLocallyStronglySober.of_isStablyLocallyCompactSpace
    (hX : IsStablyLocallyCompactSpace X) : IsLocallyStronglySober X :=
  ⟨hX.t0Space, hX.quasiSober, hX.isCoherentSpace, hX.weaklyHausdorffSpace⟩

/-- Every Hausdorff space is locally strongly sober. -/
theorem IsLocallyStronglySober.of_t2Space [T2Space X] : IsLocallyStronglySober X :=
  ⟨inferInstance, inferInstance, IsCoherentSpace.of_t2Space, WeaklyHausdorffSpace.of_t2Space⟩

/-- Homeomorphic spaces simultaneously satisfy or fail `IsLocallyStronglySober`. -/
theorem IsLocallyStronglySober.homeomorph_iff (e : X ≃ₜ Y) :
    IsLocallyStronglySober X ↔ IsLocallyStronglySober Y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hT0, hSob, hCoh, hWH⟩
    exact ⟨@Homeomorph.t0Space X Y _ _ hT0 e,
      @Topology.IsClosedEmbedding.quasiSober Y X _ _ e.symm e.symm.isClosedEmbedding hSob,
      @IsCoherentSpace.homeomorph X Y _ _ hCoh e,
      @WeaklyHausdorffSpace.homeomorph X Y _ _ hWH e⟩
  · rintro ⟨hT0, hSob, hCoh, hWH⟩
    exact ⟨@Homeomorph.t0Space Y X _ _ hT0 e.symm,
      @Topology.IsClosedEmbedding.quasiSober X Y _ _ e e.isClosedEmbedding hSob,
      @IsCoherentSpace.homeomorph Y X _ _ hCoh e.symm,
      @WeaklyHausdorffSpace.homeomorph Y X _ _ hWH e.symm⟩

end LocallyStronglySober

/-! ### 3. Completely Baire and LCS-Complete Spaces -/

section CompletelyBaireAndLCSComplete

/-- A topological space $X$ is *completely Baire* if every closed subspace $F \subseteq X$ is a
Baire space. -/
@[expose] def IsCompletelyBaire (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, IsClosed F → BaireSpace F

/-- Definitional formula for `TopologicalSpace.IsCompletelyBaire`. -/
theorem isCompletelyBaire_def (X : Type*) [TopologicalSpace X] :
    IsCompletelyBaire X = (∀ F : Set X, IsClosed F → BaireSpace F) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsCompletelyBaire`. -/
@[simp, grind =]
theorem isCompletelyBaire_iff {X : Type*} [TopologicalSpace X] :
    IsCompletelyBaire X ↔ ∀ F : Set X, IsClosed F → BaireSpace F :=
  Iff.rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every completely Baire space is a Baire space. -/
theorem IsCompletelyBaire.baireSpace (hX : IsCompletelyBaire X) : BaireSpace X := by
  have hU : BaireSpace (Set.univ : Set X) := hX Set.univ isClosed_univ
  exact @Homeomorph.baireSpace (Set.univ : Set X) X _ _ hU (Homeomorph.Set.univ X)

/-- Every closed subspace of a completely Baire space is completely Baire. -/
theorem IsCompletelyBaire.isClosed_subtype (hX : IsCompletelyBaire X) {F : Set X}
    (hF : IsClosed F) : IsCompletelyBaire F := by
  intro K hK
  let i : F → X := (↑)
  have hi : Topology.IsClosedEmbedding i := hF.isClosedEmbedding_subtypeVal
  have hKcl : IsClosed (i '' K) := hi.isClosed_iff_image_isClosed.mp hK
  have hB : BaireSpace (i '' K : Set X) := hX (i '' K) hKcl
  have e : (i '' K : Set X) ≃ₜ K := (hi.isEmbedding.homeomorphImage K).symm
  exact @Homeomorph.baireSpace (i '' K : Set X) K _ _ hB e

/-- Every locally compact Hausdorff space is completely Baire. -/
theorem IsCompletelyBaire.of_t2Space_locallyCompactSpace [T2Space X] [LocallyCompactSpace X] :
    IsCompletelyBaire X := by
  intro F hF
  have hLC : LocallyCompactSpace F := hF.locallyCompactSpace
  exact @BaireSpace.of_t2Space_locallyCompactSpace F _ _ hLC

/-- Homeomorphic spaces simultaneously satisfy or fail `IsCompletelyBaire`. -/
theorem IsCompletelyBaire.homeomorph_iff (e : X ≃ₜ Y) :
    IsCompletelyBaire X ↔ IsCompletelyBaire Y := by
  constructor
  · intro hX F hF
    have hpre : IsClosed (e ⁻¹' F) := hF.preimage e.continuous
    have hB : BaireSpace (e ⁻¹' F : Set X) := hX (e ⁻¹' F) hpre
    have eF : (e ⁻¹' F : Set X) ≃ₜ F := e.sets rfl
    exact @Homeomorph.baireSpace (e ⁻¹' F : Set X) F _ _ hB eF
  · intro hY F hF
    have hpre : IsClosed (e.symm ⁻¹' F) := hF.preimage e.symm.continuous
    have hB : BaireSpace (e.symm ⁻¹' F : Set Y) := hY (e.symm ⁻¹' F) hpre
    have eF : (e.symm ⁻¹' F : Set Y) ≃ₜ F := e.symm.sets rfl
    exact @Homeomorph.baireSpace (e.symm ⁻¹' F : Set Y) F _ _ hB eF

end CompletelyBaireAndLCSComplete

section LCSComplete

/-- A topological space $X : \mathrm{Type}\,u$ is *LCS-complete* if it embeds as a $G_\delta$
subset of some locally compact sober ($T_0$ and quasi-sober) space $Y : \mathrm{Type}\,u$. -/
@[expose] def IsLCSComplete (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y),
    T0Space Y ∧ LocallyCompactSpace Y ∧ QuasiSober Y ∧
      ∃ f : X → Y, Topology.IsEmbedding f ∧ IsGδ (Set.range f)

/-- Definitional formula for `TopologicalSpace.IsLCSComplete`. -/
theorem isLCSComplete_def (X : Type u) [TopologicalSpace X] :
    IsLCSComplete X =
      (∃ (Y : Type u) (_ : TopologicalSpace Y),
        T0Space Y ∧ LocallyCompactSpace Y ∧ QuasiSober Y ∧
          ∃ f : X → Y, Topology.IsEmbedding f ∧ IsGδ (Set.range f)) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsLCSComplete`. -/
@[simp, grind =]
theorem isLCSComplete_iff {X : Type u} [TopologicalSpace X] :
    IsLCSComplete X ↔
      ∃ (Y : Type u) (_ : TopologicalSpace Y),
        T0Space Y ∧ LocallyCompactSpace Y ∧ QuasiSober Y ∧
          ∃ f : X → Y, Topology.IsEmbedding f ∧ IsGδ (Set.range f) :=
  Iff.rfl

/-- Every LCS-complete space is $T_0$ (as a subspace of a $T_0$ space). -/
theorem IsLCSComplete.t0Space {X : Type u} [TopologicalSpace X] (hX : IsLCSComplete X) :
    T0Space X := by
  rcases hX with ⟨Y, _, hT0, _, _, f, hf, _⟩
  exact @Topology.IsEmbedding.t0Space X Y _ _ hT0 f hf

/-- Every locally compact sober ($T_0$ and quasi-sober) space is LCS-complete. -/
theorem IsLCSComplete.of_locallyCompact_quasiSober (X : Type u) [TopologicalSpace X]
    [T0Space X] [LocallyCompactSpace X] [QuasiSober X] : IsLCSComplete X := by
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, id,
    Topology.IsEmbedding.id, ?_⟩
  rw [Set.range_id]
  exact IsGδ.univ

/-- Homeomorphic spaces in the same universe simultaneously satisfy or fail `IsLCSComplete`. -/
theorem IsLCSComplete.homeomorph_iff {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    IsLCSComplete A ↔ IsLCSComplete B := by
  constructor
  · rintro ⟨Y, tY, hT0, hLC, hSob, f, hf, hGδ⟩
    refine ⟨Y, tY, hT0, hLC, hSob, f ∘ e.symm, hf.comp e.symm.isEmbedding, ?_⟩
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    exact hGδ
  · rintro ⟨Y, tY, hT0, hLC, hSob, f, hf, hGδ⟩
    refine ⟨Y, tY, hT0, hLC, hSob, f ∘ e, hf.comp e.isEmbedding, ?_⟩
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    exact hGδ

end LCSComplete

/-! ### 4. $\odot$-Consonance and the Lens Closure Property `(*)` -/

section OdotConsonant

/-- A topological space $X$ is *$\odot$-consonant* if every finite power `Fin n × X` is
consonant. -/
@[expose] def IsOdotConsonant (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, IsConsonant (Fin n × X)

/-- Definitional formula for `TopologicalSpace.IsOdotConsonant`. -/
theorem isOdotConsonant_def (X : Type*) [TopologicalSpace X] :
    IsOdotConsonant X = (∀ n : ℕ, IsConsonant (Fin n × X)) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsOdotConsonant`. -/
@[simp, grind =]
theorem isOdotConsonant_iff {X : Type*} [TopologicalSpace X] :
    IsOdotConsonant X ↔ ∀ n : ℕ, IsConsonant (Fin n × X) :=
  Iff.rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every $\odot$-consonant space is consonant (taking `n = 1` via `Fin 1 × X ≃ₜ X`). -/
theorem IsOdotConsonant.isConsonant (hX : IsOdotConsonant X) : IsConsonant X := by
  have e : (Fin 1 × X) ≃ₜ X := Homeomorph.uniqueProd (Fin 1) X
  exact e.isConsonant (hX 1)

/-- Every locally compact space is $\odot$-consonant. -/
theorem IsOdotConsonant.of_locallyCompactSpace [LocallyCompactSpace X] : IsOdotConsonant X := by
  intro n
  exact IsConsonant.of_locallyCompactSpace (Fin n × X)

/-- Homeomorphic spaces simultaneously satisfy or fail `IsOdotConsonant`. -/
theorem IsOdotConsonant.homeomorph_iff (e : X ≃ₜ Y) :
    IsOdotConsonant X ↔ IsOdotConsonant Y := by
  constructor
  · intro hX n
    exact ((Homeomorph.refl (Fin n)).prodCongr e).isConsonant (hX n)
  · intro hY n
    exact ((Homeomorph.refl (Fin n)).prodCongr e.symm).isConsonant (hY n)

end OdotConsonant

section LensClosure

/-- A topological space $X$ satisfies the *lens closure property* `(*)` if whenever $Q \subseteq X$
is compact saturated, $C \subseteq X$ is closed, and $C \subseteq \overline{U \cap C}$ for
every open neighborhood $U \supseteq Q$, one has $C \subseteq \overline{Q \cap C}$. -/
@[expose] def HasLensClosureProperty (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃Q C : Set X⦄, IsCompactSaturated Q → IsClosed C →
    (∀ U : Set X, IsOpen U → Q ⊆ U → C ⊆ closure (U ∩ C)) →
    C ⊆ closure (Q ∩ C)

/-- Definitional formula for `TopologicalSpace.HasLensClosureProperty`. -/
theorem hasLensClosureProperty_def (X : Type*) [TopologicalSpace X] :
    HasLensClosureProperty X =
      (∀ ⦃Q C : Set X⦄, IsCompactSaturated Q → IsClosed C →
        (∀ U : Set X, IsOpen U → Q ⊆ U → C ⊆ closure (U ∩ C)) →
        C ⊆ closure (Q ∩ C)) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.HasLensClosureProperty`. -/
@[simp, grind =]
theorem hasLensClosureProperty_iff {X : Type*} [TopologicalSpace X] :
    HasLensClosureProperty X ↔
      ∀ ⦃Q C : Set X⦄, IsCompactSaturated Q → IsClosed C →
        (∀ U : Set X, IsOpen U → Q ⊆ U → C ⊆ closure (U ∩ C)) →
        C ⊆ closure (Q ∩ C) :=
  Iff.rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every weakly Hausdorff space satisfies the lens closure property `(*)`. -/
theorem HasLensClosureProperty.of_weaklyHausdorffSpace [WeaklyHausdorffSpace X] :
    HasLensClosureProperty X := by
  intro Q C hQ hC happrox x hxC
  by_contra hxcl
  obtain ⟨W, hWo, hxW, hWdisj⟩ : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ Disjoint W (Q ∩ C) := by
    refine ⟨(closure (Q ∩ C))ᶜ, isClosed_closure.isOpen_compl, hxcl, ?_⟩
    exact Set.disjoint_left.mpr fun z hzW hzQC ↦ hzW (subset_closure hzQC)
  have hQsub : Q ∩ nhdsKer ({x} : Set X) ⊆ Cᶜ := by
    rintro y ⟨hyQ, hyker⟩ hyC
    have hyx : y ⤳ x := mem_nhdsKer_singleton.mp hyker
    exact Set.disjoint_left.mp hWdisj (hyx.mem_open hWo hxW) ⟨hyQ, hyC⟩
  obtain ⟨U, V, hUo, hVo, hQU, hxV, hUV⟩ :=
    WeaklyHausdorffSpace.exists_open_superset_inter_subset hQ
      (isCompactSaturated_nhdsKer_singleton x) hC.isOpen_compl hQsub
  have hxV' : x ∈ V := hxV (subset_nhdsKer rfl)
  have hdisj : Disjoint V (U ∩ C) := by
    rw [Set.disjoint_left]
    rintro z hzV ⟨hzU, hzC⟩
    exact hUV ⟨hzU, hzV⟩ hzC
  have hmeet : (V ∩ (U ∩ C)).Nonempty :=
    mem_closure_iff.mp (happrox U hUo hQU hxC) V hVo hxV'
  exact Set.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj

/-- Homeomorphic spaces simultaneously satisfy or fail `HasLensClosureProperty`. -/
theorem HasLensClosureProperty.homeomorph_iff (e : X ≃ₜ Y) :
    HasLensClosureProperty X ↔ HasLensClosureProperty Y := by
  constructor
  · intro hX Q C hQ hC happrox
    have hpreQ : IsCompactSaturated (e ⁻¹' Q) := e.isCompactSaturated_preimage.mpr hQ
    have hpreC : IsClosed (e ⁻¹' C) := hC.preimage e.continuous
    have hsub : e ⁻¹' C ⊆ closure ((e ⁻¹' Q) ∩ (e ⁻¹' C)) := by
      refine hX hpreQ hpreC fun U hUo hQU ↦ ?_
      have heUo : IsOpen (e.symm ⁻¹' U) := hUo.preimage e.symm.continuous
      have hQsub : Q ⊆ e.symm ⁻¹' U := fun y hy ↦ hQU (by simpa using hy)
      intro x hx
      have hx' : e x ∈ closure ((e.symm ⁻¹' U) ∩ C) :=
        happrox (e.symm ⁻¹' U) heUo hQsub (by simpa using hx)
      have himg : e ⁻¹' closure ((e.symm ⁻¹' U) ∩ C) = closure (U ∩ (e ⁻¹' C)) := by
        rw [e.preimage_closure]
        congr 1
        ext z
        simp
      rwa [← himg, mem_preimage]
    intro y hy
    have hmem : e.symm y ∈ closure ((e ⁻¹' Q) ∩ (e ⁻¹' C)) := hsub (by simpa using hy)
    have himg : e '' closure ((e ⁻¹' Q) ∩ (e ⁻¹' C)) = closure (Q ∩ C) := by
      rw [e.image_closure, ← Set.preimage_inter, e.image_preimage]
    rw [← himg]
    exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩
  · intro hY Q C hQ hC happrox
    have hpreQ : IsCompactSaturated (e.symm ⁻¹' Q) := e.symm.isCompactSaturated_preimage.mpr hQ
    have hpreC : IsClosed (e.symm ⁻¹' C) := hC.preimage e.symm.continuous
    have hsub : e.symm ⁻¹' C ⊆ closure ((e.symm ⁻¹' Q) ∩ (e.symm ⁻¹' C)) := by
      refine hY hpreQ hpreC fun U hUo hQU ↦ ?_
      have heUo : IsOpen (e ⁻¹' U) := hUo.preimage e.continuous
      have hQsub : Q ⊆ e ⁻¹' U := fun y hy ↦ hQU (by simpa using hy)
      intro y hy
      have hy' : e.symm y ∈ closure ((e ⁻¹' U) ∩ C) :=
        happrox (e ⁻¹' U) heUo hQsub (by simpa using hy)
      have himg : e.symm ⁻¹' closure ((e ⁻¹' U) ∩ C) = closure (U ∩ (e.symm ⁻¹' C)) := by
        rw [e.symm.preimage_closure]
        congr 1
        ext z
        simp
      rwa [← himg, mem_preimage]
    intro x hx
    have hmem : e x ∈ closure ((e.symm ⁻¹' Q) ∩ (e.symm ⁻¹' C)) := hsub (by simpa using hx)
    have himg : e.symm '' closure ((e.symm ⁻¹' Q) ∩ (e.symm ⁻¹' C)) = closure (Q ∩ C) := by
      rw [e.symm.image_closure, ← Set.preimage_inter, e.symm.image_preimage]
    rw [← himg]
    exact ⟨e x, hmem, e.symm_apply_apply x⟩

end LensClosure

/-! ### 5. Positive and Negative `[Nontrivial]` Separating Witnesses -/

section Witnesses

/-- Positive witness: `Prop` is a monotone convergence space. -/
theorem isMonotoneConvergenceSpace_prop : IsMonotoneConvergenceSpace Prop :=
  @IsMonotoneConvergenceSpace.of_quasiSober Prop _ t0Space_prop quasiSober_prop

/-- Positive witness: `ℝ` is stably locally compact. -/
theorem isStablyLocallyCompactSpace_real : IsStablyLocallyCompactSpace ℝ :=
  IsStablyLocallyCompactSpace.of_t2Space_locallyCompactSpace

/-- Positive witness: `ℝ` is locally strongly sober. -/
theorem isLocallyStronglySober_real : IsLocallyStronglySober ℝ :=
  IsLocallyStronglySober.of_t2Space

/-- Positive witness: `ℝ` is completely Baire. -/
theorem isCompletelyBaire_real : IsCompletelyBaire ℝ :=
  IsCompletelyBaire.of_t2Space_locallyCompactSpace

/-- Negative witness: `ℚ` is not completely Baire (since `ℚ` is not a Baire space). -/
theorem not_isCompletelyBaire_rat : ¬ IsCompletelyBaire ℚ :=
  fun h ↦ not_baireSpace_rat h.baireSpace

/-- Positive witness: `ℝ` is $\odot$-consonant. -/
theorem isOdotConsonant_real : IsOdotConsonant ℝ :=
  IsOdotConsonant.of_locallyCompactSpace

/-- Negative witness: `TopologicalSpace.SorgenfreyLine` is not $\odot$-consonant. -/
theorem not_isOdotConsonant_sorgenfreyLine : ¬ IsOdotConsonant SorgenfreyLine :=
  fun h ↦ not_isConsonant_sorgenfreyLine h.isConsonant

/-- Positive witness: `ℝ` is LCS-complete. -/
theorem isLCSComplete_real : IsLCSComplete ℝ :=
  IsLCSComplete.of_locallyCompact_quasiSober ℝ

/-- Positive witness: `ℝ` satisfies the lens closure property `(*)`. -/
theorem hasLensClosureProperty_real : HasLensClosureProperty ℝ :=
  @HasLensClosureProperty.of_weaklyHausdorffSpace ℝ _ weaklyHausdorffSpace_real

end Witnesses

end TopologicalSpace
