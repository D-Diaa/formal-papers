module

public import PaperLib.Combinatorics.SimpleGraph.ColoredBipartite
public import PaperLib.Combinatorics.StructuralDecomposition.TrigraphTwinWidth
import Mathlib.Data.Set.Card

/-!
# Pure Bipartite Twin-Width and Structural Closure Operations

This module develops *pure bipartite twin-width* (`PaperLib.SimpleGraph.HasBipTwwLe`) for finite
colored bipartite graphs: weak partition contraction sequences on `X ⊕ Y` whose intermediate parts
never mix `X` and `Y` and whose final partition consists of the nonempty sides among `X` and `Y`.

Pure bipartite twin-width is invariant under isomorphism, side reversal (`swap`), and bipartite
complementation (`bipCompl`), vanishes when either side is empty, is preserved under twin
contraction, satisfies a unified `max d 2` closure lemma for homogeneous bipartite splits
(covering disconnected graphs, co-disconnected graphs, and bipartite 1-joins simultaneously), and
is at most `3` on all finite bipartite paths and even cycles.

## Main definitions

* `PaperLib.SimpleGraph.IsBipFinalPartition`: the canonical pure final partition of `X ⊕ Y` into
  the nonempty sides among `Set.range Sum.inl` and `Set.range Sum.inr`.
* `PaperLib.SimpleGraph.HasBipTwwLe`: existence of a pure weak partition `d`-sequence from
  `Trigraph.discretePartition (X ⊕ Y)` to `IsBipFinalPartition X Y`.

## Main results

* `PaperLib.SimpleGraph.HasBipTwwLe.hasTwinWidthLe`: `HasBipTwwLe G d` implies
  `SimpleGraph.HasTwinWidthLe G.toSimpleGraph d`.
* `PaperLib.SimpleGraph.HasBipTwwLe.bipCompl`, `PaperLib.SimpleGraph.HasBipTwwLe.swap`,
  `PaperLib.SimpleGraph.HasBipTwwLe.of_iso_equiv`: invariance under bipartite complementation,
  side swap, and colored bipartite isomorphism.
* `PaperLib.SimpleGraph.hasBipTwwLe_of_twin_left`: twin contraction preserves `HasBipTwwLe G d`.
* `PaperLib.SimpleGraph.hasBipTwwLe_of_homogeneous_split`: homogeneous bipartite splits (including
  disconnected, co-disconnected, and bipartite 1-join decompositions) preserve `HasBipTwwLe` with
  width `max d 2`.
* `PaperLib.SimpleGraph.hasBipTwwLe_bipPath_three`,
  `PaperLib.SimpleGraph.hasBipTwwLe_evenCycle_three`: every finite bipartite path and every even
  cycle has pure bipartite twin-width at most `3`.

## References

* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, `doi:10.1145/3486655`.
* V. V. Lozin and J. Volz, "The Clique-Width of Bipartite Graphs in Monogenic Classes",
  *Int. J. Found. Comput. Sci.* **19**:2 (2008), 477–489, `doi:10.1142/S0129054108005772`.
-/

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Pure Bipartite Partition Sequences -/

/-- Canonical final pure partition of `X ⊕ Y`: the nonempty sides among `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
@[expose]
def IsBipFinalPartition (X Y : Type*) (P : Set (Set (X ⊕ Y))) : Prop :=
  P = {S : Set (X ⊕ Y) | S.Nonempty ∧ (S = Set.range Sum.inl ∨ S = Set.range Sum.inr)}

/-- A colored bipartite graph `G` has *pure bipartite twin-width at most `d`* if `X ⊕ Y` admits a
weak partition `d`-sequence starting at `Trigraph.discretePartition (X ⊕ Y)`, staying pure (each
part contained in `Set.range Sum.inl` or `Set.range Sum.inr`), and ending at the canonical pure
final partition `IsBipFinalPartition X Y`. -/
@[expose]
def HasBipTwwLe {X Y : Type*} (G : ColoredBipartiteGraph X Y) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (P : Fin (m + 1) → Set (Set (X ⊕ Y))),
    P 0 = Trigraph.discretePartition (X ⊕ Y) ∧
    IsBipFinalPartition X Y (P (Fin.last m)) ∧
    (∀ i : Fin m, P i.succ = P i.castSucc ∨ Trigraph.IsMergeStep (P i.castSucc) (P i.succ)) ∧
    (∀ i : Fin (m + 1), ∀ A ∈ P i, A ⊆ Set.range Sum.inl ∨ A ⊆ Set.range Sum.inr) ∧
    (∀ i : Fin (m + 1), (G.toSimpleGraph.quotientTrigraph (P i)).IsRedDegBounded d)

private lemma isRedDegBounded_mono {V : Type*} {T : Trigraph V} {d d' : ℕ} (hle : d ≤ d')
    (h : T.IsRedDegBounded d) : T.IsRedDegBounded d' := by
  intro v
  rcases h v with ⟨hfin, hcard⟩
  exact ⟨hfin, le_trans hcard hle⟩

/-- Monotonicity of `HasBipTwwLe` in the width bound `d`. -/
theorem HasBipTwwLe.mono {X Y : Type*} {G : ColoredBipartiteGraph X Y} {d d' : ℕ}
    (hle : d ≤ d') (h : HasBipTwwLe G d) : HasBipTwwLe G d' := by
  obtain ⟨m, P, h0, hlast, hstep, hpure, hred⟩ := h
  exact ⟨m, P, h0, hlast, hstep, hpure, fun i ↦ isRedDegBounded_mono hle (hred i)⟩

/-- Helper: red-degree bound on a finite `Set (Set V)` from an explicit finite upper-bound set of
red neighbors of cardinality at most `d`. -/
private lemma quotient_isRedDegBounded_of_exists_finset {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} {P : Set (Set V)} {d : ℕ}
    (h : ∀ (A : Set V) (hA : A ∈ P), ∃ S : Set (Set V), S.Finite ∧ S.ncard ≤ d ∧
      ∀ (B : Set V) (hB : B ∈ P), (G.quotientTrigraph P).Red ⟨A, hA⟩ ⟨B, hB⟩ → B ∈ S) :
    (G.quotientTrigraph P).IsRedDegBounded d := by
  have : Finite P := Set.toFinite P
  rw [Trigraph.isRedDegBounded_iff_ncard_le]
  rintro ⟨A, hA⟩
  obtain ⟨S, hSf, hScard, hS⟩ := h A hA
  have hsub : Subtype.val '' ((G.quotientTrigraph P).redNeighborSet ⟨A, hA⟩) ⊆ S := by
    rintro _ ⟨⟨B, hB⟩, hred, rfl⟩
    rw [Trigraph.mem_redNeighborSet] at hred
    exact hS B hB hred
  calc ((G.quotientTrigraph P).redNeighborSet ⟨A, hA⟩).ncard
      = (Subtype.val '' ((G.quotientTrigraph P).redNeighborSet ⟨A, hA⟩)).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hsub hSf
    _ ≤ d := hScard

/-- Every `HasBipTwwLe G d` implies ordinary twin-width at most `d` for `G.toSimpleGraph`. -/
theorem HasBipTwwLe.hasTwinWidthLe {X Y : Type*} {G : ColoredBipartiteGraph X Y} {d : ℕ}
    (h : HasBipTwwLe G d) : _root_.SimpleGraph.HasTwinWidthLe G.toSimpleGraph d := by
  obtain ⟨m, P, h0, hlast, hstep, _, hred⟩ := h
  by_cases hX : Nonempty X
  · by_cases hY : Nonempty Y
    · let P' : Fin (m + 2) → Set (Set (X ⊕ Y)) :=
        Fin.snoc P {(Set.univ : Set (X ⊕ Y))}
      refine _root_.SimpleGraph.hasTwinWidthLe_of_isWeakPartitionDSequence (P := P')
        (_root_.SimpleGraph.isWeakPartitionDSequence_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
      · simpa [P', Fin.snoc_castSucc] using h0
      · simp [P', Fin.snoc_last]
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · right
          have hcast : P' (Fin.last m).castSucc = P (Fin.last m) := by
            simp [P', Fin.snoc_castSucc]
          have hsucc : P' (Fin.last m).succ = {(Set.univ : Set (X ⊕ Y))} := by
            simp [P', Fin.succ_last]
          rw [hcast, hsucc, hlast]
          obtain ⟨x₀⟩ := hX; obtain ⟨y₀⟩ := hY
          refine Trigraph.isMergeStep_iff.mpr ⟨Set.range Sum.inl,
            ⟨⟨Sum.inl x₀, x₀, rfl⟩, Or.inl rfl⟩,
            Set.range Sum.inr, ⟨⟨Sum.inr y₀, y₀, rfl⟩, Or.inr rfl⟩, ?_, ?_⟩
          · intro heq
            have : Sum.inl x₀ ∈ Set.range (Sum.inr : Y → X ⊕ Y) := heq ▸ ⟨x₀, rfl⟩
            rcases this with ⟨y, hy⟩; cases hy
          · ext S
            simp only [Trigraph.mem_mergeParts_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
            have hun : Set.range (Sum.inl : X → X ⊕ Y) ∪ Set.range Sum.inr = Set.univ := by
              ext (x | y) <;> simp
            rw [hun]
            constructor
            · rintro rfl; exact Or.inl rfl
            · rintro (rfl | ⟨⟨_, hS | hS⟩, h1, h2⟩)
              · rfl
              · exact (h1 hS).elim
              · exact (h2 hS).elim
        · have hj : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
          have h1 : P' j.castSucc.succ = P j.succ := by rw [hj]; exact Fin.snoc_castSucc _ _ _
          have h2 : P' j.castSucc.castSucc = P j.castSucc := Fin.snoc_castSucc _ _ _
          rw [h1, h2]; exact hstep j
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hsucc : P' (Fin.last (m + 1)) = {(Set.univ : Set (X ⊕ Y))} := Fin.snoc_last _ _
          rw [hsucc]
          have : Subsingleton ({(Set.univ : Set (X ⊕ Y))} : Set (Set (X ⊕ Y))) :=
            ⟨fun a b ↦ Subtype.ext (by
              simp [Set.mem_singleton_iff.mp a.2, Set.mem_singleton_iff.mp b.2])⟩
          exact Trigraph.isRedDegBounded_of_subsingleton _ d
        · have h1 : P' j.castSucc = P j := by simp [P', Fin.snoc_castSucc]
          rw [h1]; exact hred j
    · refine _root_.SimpleGraph.hasTwinWidthLe_of_isWeakPartitionDSequence (P := P)
        (_root_.SimpleGraph.isWeakPartitionDSequence_iff.mpr ⟨h0, ?_, hstep, hred⟩)
      rw [hlast]
      rintro A ⟨hAne, rfl | rfl⟩ B ⟨hBne, rfl | rfl⟩
      · rfl
      · rcases hBne with ⟨_, y, rfl⟩; exact (hY ⟨y⟩).elim
      · rcases hAne with ⟨_, y, rfl⟩; exact (hY ⟨y⟩).elim
      · rfl
  · refine _root_.SimpleGraph.hasTwinWidthLe_of_isWeakPartitionDSequence (P := P)
      (_root_.SimpleGraph.isWeakPartitionDSequence_iff.mpr ⟨h0, ?_, hstep, hred⟩)
    rw [hlast]
    rintro A ⟨hAne, rfl | rfl⟩ B ⟨hBne, rfl | rfl⟩
    · rfl
    · rcases hAne with ⟨_, x, rfl⟩; exact (hX ⟨x⟩).elim
    · rcases hBne with ⟨_, x, rfl⟩; exact (hX ⟨x⟩).elim
    · rfl

/-! ### 2. Transport Helpers and Symmetry Invariances -/

private lemma image_discretePartition {V₁ V₂ : Type*} (e : V₁ ≃ V₂) :
    (Set.image e) '' Trigraph.discretePartition V₁ = Trigraph.discretePartition V₂ := by
  ext S
  simp only [Set.mem_image, Trigraph.mem_discretePartition_iff]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, by simp⟩
  · rintro ⟨y, rfl⟩; exact ⟨{e.symm y}, ⟨e.symm y, rfl⟩, by simp⟩

private lemma isMergeStep_image_equiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) {P Q : Set (Set V₁)}
    (hm : Trigraph.IsMergeStep P Q) :
    Trigraph.IsMergeStep ((Set.image e) '' P) ((Set.image e) '' Q) := by
  obtain ⟨A, hA, B, hB, hne, rfl⟩ := Trigraph.isMergeStep_iff.mp hm
  have hinj : Function.Injective (Set.image e) := Set.image_injective.mpr e.injective
  refine Trigraph.isMergeStep_iff.mpr ⟨e '' A, ⟨A, hA, rfl⟩, e '' B, ⟨B, hB, rfl⟩,
    hinj.ne hne, ?_⟩
  ext S
  simp only [Set.mem_image, Trigraph.mem_mergeParts_iff]
  constructor
  · rintro ⟨R, rfl | ⟨hRP, hRA, hRB⟩, rfl⟩
    · exact Or.inl (Set.image_union e A B)
    · exact Or.inr ⟨⟨R, hRP, rfl⟩, hinj.ne hRA, hinj.ne hRB⟩
  · rintro (rfl | ⟨⟨R, hRP, rfl⟩, hRA, hRB⟩)
    · exact ⟨A ∪ B, Or.inl rfl, Set.image_union e A B⟩
    · exact ⟨R, Or.inr ⟨hRP, fun h ↦ hRA (h ▸ rfl), fun h ↦ hRB (h ▸ rfl)⟩, rfl⟩

private lemma isRedDegBounded_of_graphIso_image {V₁ V₂ : Type*}
    {G₁ : _root_.SimpleGraph V₁} {G₂ : _root_.SimpleGraph V₂}
    (e : G₁ ≃g G₂) {P : Set (Set V₁)} {d : ℕ}
    (h : (G₁.quotientTrigraph P).IsRedDegBounded d) :
    (G₂.quotientTrigraph ((Set.image e.toEquiv) '' P)).IsRedDegBounded d := by
  let Q := (Set.image e.toEquiv) '' P
  have hinj : Function.Injective (Set.image e.toEquiv) :=
    Set.image_injective.mpr e.toEquiv.injective
  rintro ⟨_, A, hA, rfl⟩
  obtain ⟨hfin, hcard⟩ := h ⟨A, hA⟩
  let f : P → Q := fun R ↦ ⟨e.toEquiv '' R.1, R.1, R.2, rfl⟩
  have hf_inj : Function.Injective f := fun R₁ R₂ hR ↦
    Subtype.ext (hinj (congrArg Subtype.val hR))
  have heq : (G₂.quotientTrigraph Q).redNeighborSet ⟨e.toEquiv '' A, A, hA, rfl⟩ =
      f '' ((G₁.quotientTrigraph P).redNeighborSet ⟨A, hA⟩) := by
    ext ⟨_, B, hB, rfl⟩
    simp only [Trigraph.mem_redNeighborSet, _root_.SimpleGraph.quotientTrigraph_red_iff,
      Set.mem_image]
    constructor
    · rintro ⟨hne, ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨v₁, hv₁, rfl⟩, hadj⟩,
        ⟨_, ⟨u₂, hu₂, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, hnadj⟩⟩
      refine ⟨⟨B, hB⟩, ⟨fun hAB ↦ hne (Subtype.ext (congrArg (Set.image e.toEquiv ∘ Subtype.val)
        hAB)), ⟨u₁, hu₁, v₁, hv₁, e.map_rel_iff.mp hadj⟩,
        ⟨u₂, hu₂, v₂, hv₂, mt e.map_rel_iff.mpr hnadj⟩⟩, rfl⟩
    · rintro ⟨⟨B', hB'⟩, ⟨hne, ⟨u₁, hu₁, v₁, hv₁, hadj⟩, ⟨u₂, hu₂, v₂, hv₂, hnadj⟩⟩, heqf⟩
      have hBB' : B' = B := hinj (congrArg Subtype.val heqf)
      subst hBB'
      refine ⟨fun hEq ↦ hne (Subtype.ext (hinj (congrArg Subtype.val hEq))),
        ⟨e u₁, ⟨u₁, hu₁, rfl⟩, e v₁, ⟨v₁, hv₁, rfl⟩, e.map_rel_iff.mpr hadj⟩,
        ⟨e u₂, ⟨u₂, hu₂, rfl⟩, e v₂, ⟨v₂, hv₂, rfl⟩, mt e.map_rel_iff.mp hnadj⟩⟩
  rw [heq]
  exact ⟨hfin.image f, (Set.ncard_image_of_injective _ hf_inj).trans_le hcard⟩

/-- Pure bipartite twin-width is invariant under colored bipartite isomorphism. -/
theorem HasBipTwwLe.of_iso_equiv {X₁ Y₁ X₂ Y₂ : Type*}
    {G₁ : ColoredBipartiteGraph X₁ Y₁} {G₂ : ColoredBipartiteGraph X₂ Y₂}
    (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (hrel : ∀ x y, G₂.Adj (eX x) (eY y) ↔ G₁.Adj x y)
    {d : ℕ} (h : HasBipTwwLe G₁ d) : HasBipTwwLe G₂ d := by
  obtain ⟨m, P, h0, hlast, hstep, hpure, hred⟩ := h
  let e : G₁.toSimpleGraph ≃g G₂.toSimpleGraph :=
    { toEquiv := Equiv.sumCongr eX eY
      map_rel_iff' := by
        rintro (x₁ | y₁) (x₂ | y₂)
        · simp
        · exact hrel x₁ y₂
        · exact hrel x₂ y₁
        · simp }
  have hrangeL : e.toEquiv '' Set.range Sum.inl = Set.range Sum.inl := by
    ext (x | y)
    · exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ ⟨Sum.inl (eX.symm x), ⟨eX.symm x, rfl⟩,
        by simp [e]⟩⟩
    · simp [e]
  have hrangeR : e.toEquiv '' Set.range Sum.inr = Set.range Sum.inr := by
    ext (x | y)
    · simp [e]
    · exact ⟨fun _ ↦ ⟨y, rfl⟩, fun _ ↦ ⟨Sum.inr (eY.symm y), ⟨eY.symm y, rfl⟩,
        by simp [e]⟩⟩
  refine ⟨m, fun i ↦ (Set.image e.toEquiv) '' (P i), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [h0]; exact image_discretePartition e.toEquiv
  · dsimp only; rw [IsBipFinalPartition, hlast]
    ext S; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, ⟨hAne, rfl | rfl⟩, rfl⟩
      · exact ⟨hAne.image _, Or.inl hrangeL⟩
      · exact ⟨hAne.image _, Or.inr hrangeR⟩
    · rintro ⟨hSne, rfl | rfl⟩
      · exact ⟨Set.range Sum.inl, ⟨by
          rcases hSne with ⟨_, x, rfl⟩; exact ⟨Sum.inl (eX.symm x), eX.symm x, rfl⟩, Or.inl rfl⟩,
          hrangeL⟩
      · exact ⟨Set.range Sum.inr, ⟨by
          rcases hSne with ⟨_, y, rfl⟩; exact ⟨Sum.inr (eY.symm y), eY.symm y, rfl⟩, Or.inr rfl⟩,
          hrangeR⟩
  · intro i
    rcases hstep i with hstut | hm
    · exact Or.inl (congrArg _ hstut)
    · exact Or.inr (isMergeStep_image_equiv e.toEquiv hm)
  · rintro i _ ⟨A, hA, rfl⟩
    rcases hpure i A hA with hL | hR
    · exact Or.inl ((Set.image_mono hL).trans hrangeL.le)
    · exact Or.inr ((Set.image_mono hR).trans hrangeR.le)
  · intro i; exact isRedDegBounded_of_graphIso_image e (hred i)

/-- Pure bipartite twin-width is invariant under side swap. -/
theorem HasBipTwwLe.swap {X Y : Type*} {G : ColoredBipartiteGraph X Y} {d : ℕ}
    (h : HasBipTwwLe G d) : HasBipTwwLe G.swap d := by
  obtain ⟨m, P, h0, hlast, hstep, hpure, hred⟩ := h
  let e : G.toSimpleGraph ≃g G.swap.toSimpleGraph :=
    { toEquiv := Equiv.sumComm X Y
      map_rel_iff' := by
        rintro (x₁ | y₁) (x₂ | y₂) <;> simp }
  have hrangeL : e.toEquiv '' Set.range Sum.inl = Set.range Sum.inr := by
    ext (y | x) <;> simp [e]
  have hrangeR : e.toEquiv '' Set.range Sum.inr = Set.range Sum.inl := by
    ext (y | x) <;> simp [e]
  refine ⟨m, fun i ↦ (Set.image e.toEquiv) '' (P i), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [h0]; exact image_discretePartition e.toEquiv
  · dsimp only; rw [IsBipFinalPartition, hlast]
    ext S; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, ⟨hAne, rfl | rfl⟩, rfl⟩
      · exact ⟨hAne.image _, Or.inr hrangeL⟩
      · exact ⟨hAne.image _, Or.inl hrangeR⟩
    · rintro ⟨hSne, rfl | rfl⟩
      · exact ⟨Set.range Sum.inr, ⟨by
          rcases hSne with ⟨_, y, rfl⟩; exact ⟨Sum.inr y, y, rfl⟩, Or.inr rfl⟩, hrangeR⟩
      · exact ⟨Set.range Sum.inl, ⟨by
          rcases hSne with ⟨_, x, rfl⟩; exact ⟨Sum.inl x, x, rfl⟩, Or.inl rfl⟩, hrangeL⟩
  · intro i
    rcases hstep i with hstut | hm
    · exact Or.inl (congrArg _ hstut)
    · exact Or.inr (isMergeStep_image_equiv e.toEquiv hm)
  · rintro i _ ⟨A, hA, rfl⟩
    rcases hpure i A hA with hL | hR
    · exact Or.inr ((Set.image_mono hL).trans hrangeL.le)
    · exact Or.inl ((Set.image_mono hR).trans hrangeR.le)
  · intro i; exact isRedDegBounded_of_graphIso_image e (hred i)

/-- Pure bipartite twin-width is invariant under bipartite complementation (`bipCompl`) via the
exact same contraction sequence. -/
theorem HasBipTwwLe.bipCompl {X Y : Type*} {G : ColoredBipartiteGraph X Y} {d : ℕ}
    (h : HasBipTwwLe G d) : HasBipTwwLe G.bipCompl d := by
  obtain ⟨m, P, h0, hlast, hstep, hpure, hred⟩ := h
  refine ⟨m, P, h0, hlast, hstep, hpure, fun i ↦ ?_⟩
  have hred_eq : ∀ A B : P i,
      (G.bipCompl.toSimpleGraph.quotientTrigraph (P i)).Red A B ↔
        (G.toSimpleGraph.quotientTrigraph (P i)).Red A B := by
    intro A B
    simp only [_root_.SimpleGraph.quotientTrigraph_red_iff]
    refine and_congr_right fun _ ↦ ?_
    rcases hpure i A.1 A.2 with hAL | hAR <;> rcases hpure i B.1 B.2 with hBL | hBR
    · constructor
      · rintro ⟨⟨u, hu, v, hv, hadj⟩, _⟩
        obtain ⟨x, rfl⟩ := hAL hu; obtain ⟨x', rfl⟩ := hBL hv; exact False.elim hadj
      · rintro ⟨⟨u, hu, v, hv, hadj⟩, _⟩
        obtain ⟨x, rfl⟩ := hAL hu; obtain ⟨x', rfl⟩ := hBL hv; exact False.elim hadj
    · constructor
      · rintro ⟨⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
        obtain ⟨x₁, rfl⟩ := hAL hu₁; obtain ⟨y₁, rfl⟩ := hBR hv₁
        obtain ⟨x₂, rfl⟩ := hAL hu₂; obtain ⟨y₂, rfl⟩ := hBR hv₂
        exact ⟨⟨Sum.inl x₂, hu₂, Sum.inr y₂, hv₂, not_not.mp h2⟩,
          ⟨Sum.inl x₁, hu₁, Sum.inr y₁, hv₁, h1⟩⟩
      · rintro ⟨⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
        obtain ⟨x₁, rfl⟩ := hAL hu₁; obtain ⟨y₁, rfl⟩ := hBR hv₁
        obtain ⟨x₂, rfl⟩ := hAL hu₂; obtain ⟨y₂, rfl⟩ := hBR hv₂
        exact ⟨⟨Sum.inl x₂, hu₂, Sum.inr y₂, hv₂, h2⟩,
          ⟨Sum.inl x₁, hu₁, Sum.inr y₁, hv₁, not_not.mpr h1⟩⟩
    · constructor
      · rintro ⟨⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
        obtain ⟨y₁, rfl⟩ := hAR hu₁; obtain ⟨x₁, rfl⟩ := hBL hv₁
        obtain ⟨y₂, rfl⟩ := hAR hu₂; obtain ⟨x₂, rfl⟩ := hBL hv₂
        exact ⟨⟨Sum.inr y₂, hu₂, Sum.inl x₂, hv₂, not_not.mp h2⟩,
          ⟨Sum.inr y₁, hu₁, Sum.inl x₁, hv₁, h1⟩⟩
      · rintro ⟨⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
        obtain ⟨y₁, rfl⟩ := hAR hu₁; obtain ⟨x₁, rfl⟩ := hBL hv₁
        obtain ⟨y₂, rfl⟩ := hAR hu₂; obtain ⟨x₂, rfl⟩ := hBL hv₂
        exact ⟨⟨Sum.inr y₂, hu₂, Sum.inl x₂, hv₂, h2⟩,
          ⟨Sum.inr y₁, hu₁, Sum.inl x₁, hv₁, not_not.mpr h1⟩⟩
    · constructor
      · rintro ⟨⟨u, hu, v, hv, hadj⟩, _⟩
        obtain ⟨y, rfl⟩ := hAR hu; obtain ⟨y', rfl⟩ := hBR hv; exact False.elim hadj
      · rintro ⟨⟨u, hu, v, hv, hadj⟩, _⟩
        obtain ⟨y, rfl⟩ := hAR hu; obtain ⟨y', rfl⟩ := hBR hv; exact False.elim hadj
  intro A
  have hset : (G.bipCompl.toSimpleGraph.quotientTrigraph (P i)).redNeighborSet A =
      (G.toSimpleGraph.quotientTrigraph (P i)).redNeighborSet A := by
    ext B; exact hred_eq A B
  rw [hset]; exact hred i A

/-! ### 3. Empty Side, Twin Contraction, and Homogeneous Split Closures -/

/-- Any finite colored bipartite graph with empty right side has pure bipartite twin-width `0`. -/
theorem hasBipTwwLe_of_isEmpty_right {X Y : Type*} [Finite X] [IsEmpty Y]
    (G : ColoredBipartiteGraph X Y) : HasBipTwwLe G 0 := by
  rcases isEmpty_or_nonempty X with hX | hXne
  · refine ⟨0, fun _ ↦ Trigraph.discretePartition (X ⊕ Y), rfl, ?_, fun i ↦ Fin.elim0 i,
      fun _ A hA ↦ ?_, fun _ ↦ ?_⟩
    · ext S; simp only [Trigraph.mem_discretePartition_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x | y, rfl⟩
        · exact hX.elim x
        · exact ‹IsEmpty Y›.elim y
      · rintro ⟨⟨x | y, _⟩, _⟩
        · exact hX.elim x
        · exact ‹IsEmpty Y›.elim y
    · rcases Trigraph.mem_discretePartition_iff.mp hA with ⟨x | y, _⟩
      · exact hX.elim x
      · exact ‹IsEmpty Y›.elim y
    · have : Subsingleton (Trigraph.discretePartition (X ⊕ Y)) :=
        ⟨fun A B ↦ Subtype.ext (by
          rcases Trigraph.mem_discretePartition_iff.mp A.2 with ⟨x | y, _⟩
          · exact hX.elim x
          · exact ‹IsEmpty Y›.elim y)⟩
      exact Trigraph.isRedDegBounded_of_subsingleton _ 0
  · obtain ⟨x₀⟩ := hXne
    obtain ⟨r, Q, hQ0, hQlast, hQstep⟩ := Trigraph.exists_mergeSeq_sUnion_of_subset
      (Trigraph.isPartition_discretePartition (X ⊕ Y))
      (U := Trigraph.discretePartition (X ⊕ Y)) Set.Subset.rfl
      (Set.toFinite _) ⟨{Sum.inl x₀}, Trigraph.mem_discretePartition_iff.mpr ⟨Sum.inl x₀, rfl⟩⟩
    have hunion : ⋃₀ Trigraph.discretePartition (X ⊕ Y) = Set.range Sum.inl := by
      ext (x | y)
      · exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦
          ⟨{Sum.inl x}, Trigraph.mem_discretePartition_iff.mpr ⟨Sum.inl x, rfl⟩, rfl⟩⟩
      · exact ‹IsEmpty Y›.elim y
    refine ⟨r, Q, hQ0, ?_, fun i ↦ Or.inr (hQstep.1 i), fun _ A _ ↦ Or.inl ?_, fun i ↦ ?_⟩
    · rw [IsBipFinalPartition, hQlast, Set.sdiff_self, hunion]
      ext S; simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; exact ⟨⟨Sum.inl x₀, x₀, rfl⟩, Or.inl rfl⟩
      · rintro ⟨⟨u, hu⟩, rfl | rfl⟩
        · rfl
        · rcases hu with ⟨y, _⟩; exact ‹IsEmpty Y›.elim y
    · rintro (x | y) _
      · exact ⟨x, rfl⟩
      · exact ‹IsEmpty Y›.elim y
    · intro A
      have hemp : (G.toSimpleGraph.quotientTrigraph (Q i)).redNeighborSet A = ∅ := by
        ext B; simp only [Trigraph.mem_redNeighborSet,
          _root_.SimpleGraph.quotientTrigraph_red_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, ⟨u, _, v, _, hadj⟩, _⟩
        rcases u with x | y <;> rcases v with x' | y'
        · exact hadj
        · exact ‹IsEmpty Y›.elim y'
        · exact ‹IsEmpty Y›.elim y
        · exact ‹IsEmpty Y›.elim y
      rw [hemp]; exact ⟨Set.finite_empty, by simp⟩

/-- Any finite colored bipartite graph with empty left side has pure bipartite twin-width `0`. -/
theorem hasBipTwwLe_of_isEmpty_left {X Y : Type*} [IsEmpty X] [Finite Y]
    (G : ColoredBipartiteGraph X Y) : HasBipTwwLe G 0 :=
  (hasBipTwwLe_of_isEmpty_right G.swap).swap

/-- Deleting one vertex of a twin pair on `X` preserves `HasBipTwwLe G d`. -/
theorem hasBipTwwLe_of_twin_left {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) (htwin : ∀ y : Y, G.Adj x₁ y ↔ G.Adj x₂ y) {d : ℕ}
    (h : HasBipTwwLe (G.induce ({x | x ≠ x₂} : Set X) Set.univ) d) :
    HasBipTwwLe G d := by
  classical
  obtain ⟨m, P, h0, hlast, hstep, hpure, hred⟩ := h
  let X' := ({x : X | x ≠ x₂} : Set X)
  let Y' := (Set.univ : Set Y)
  let emb : X' ⊕ Y' → X ⊕ Y := Sum.map Subtype.val Subtype.val
  have hemb_inj : Function.Injective emb :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  let x₁' : X' := ⟨x₁, hne⟩
  let liftSet (A : Set (X' ⊕ Y')) : Set (X ⊕ Y) :=
    emb '' A ∪ if Sum.inl x₁' ∈ A then {Sum.inl x₂} else ∅
  have hx2_not_emb : ∀ (u : X' ⊕ Y'), emb u ≠ Sum.inl x₂ := by
    rintro (⟨x, hx⟩ | y) heq
    · exact hx (Sum.inl.inj heq)
    · cases heq
  have hlift_pre : ∀ (A : Set (X' ⊕ Y')) (u : X' ⊕ Y'), emb u ∈ liftSet A ↔ u ∈ A := by
    intro A u
    simp only [liftSet, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨v, hv, heq⟩ | h2)
      · exact hemb_inj heq ▸ hv
      · split_ifs at h2 with hx1
        · exact (hx2_not_emb u (Set.mem_singleton_iff.mp h2)).elim
        · exact False.elim h2
    · intro hu; exact Or.inl ⟨u, hu, rfl⟩
  have hlift_inj : Function.Injective liftSet := fun A B hAB ↦ by
    ext u; rw [← hlift_pre A u, ← hlift_pre B u, hAB]
  have hlift_union : ∀ A B : Set (X' ⊕ Y'), liftSet (A ∪ B) = liftSet A ∪ liftSet B := by
    intro A B; ext u
    simp only [liftSet, Set.image_union, Set.mem_union]
    by_cases h1 : Sum.inl x₁' ∈ A <;> by_cases h2 : Sum.inl x₁' ∈ B
    · simp only [h1, h2, true_or, ↓reduceIte]; tauto
    · simp only [h1, h2, ↓reduceIte, Set.mem_empty_iff_false, or_false]; tauto
    · simp only [h1, h2, or_true, ↓reduceIte, Set.mem_empty_iff_false, or_false]; tauto
    · simp only [h1, h2, or_self, ↓reduceIte, Set.mem_empty_iff_false, or_false]
  let Q : Fin (m + 2) → Set (Set (X ⊕ Y)) :=
    Fin.cons (Trigraph.discretePartition (X ⊕ Y)) (fun i ↦ liftSet '' (P i))
  have hQ1 : liftSet '' (P 0) =
      Trigraph.mergeParts (Trigraph.discretePartition (X ⊕ Y)) {Sum.inl x₁} {Sum.inl x₂} := by
    rw [h0]; ext S
    simp only [Set.mem_image, Trigraph.mem_discretePartition_iff, Trigraph.mem_mergeParts_iff]
    constructor
    · rintro ⟨_, ⟨⟨x, hx⟩ | ⟨y, _⟩, rfl⟩, rfl⟩
      · by_cases hxx1 : x = x₁
        · subst hxx1; left
          have hmem : Sum.inl x₁' ∈ ({Sum.inl ⟨x, hx⟩} : Set (X' ⊕ Y')) := rfl
          ext u; simp [liftSet, emb, hmem]
        · right
          have hnm : Sum.inl x₁' ∉ ({Sum.inl ⟨x, hx⟩} : Set (X' ⊕ Y')) := fun hm ↦
            hxx1 (congrArg Subtype.val (Sum.inl.inj hm)).symm
          refine ⟨⟨Sum.inl x, by ext u; simp [liftSet, emb, hnm]⟩, ?_, ?_⟩
          · intro hEq
            have : Sum.inl x ∈ ({Sum.inl x₁} : Set (X ⊕ Y)) := by
              rw [← hEq]; simp [liftSet, emb, hnm]
            exact hxx1 (Sum.inl.inj (Set.mem_singleton_iff.mp this))
          · intro hEq
            have : Sum.inl x ∈ ({Sum.inl x₂} : Set (X ⊕ Y)) := by
              rw [← hEq]; simp [liftSet, emb, hnm]
            exact hx (Sum.inl.inj (Set.mem_singleton_iff.mp this))
      · right
        have hnm : Sum.inl x₁' ∉ ({Sum.inr ⟨y, trivial⟩} : Set (X' ⊕ Y')) := by simp
        refine ⟨⟨Sum.inr y, by ext u; simp [liftSet, emb, hnm]⟩, ?_, ?_⟩
        · intro hEq
          have : Sum.inr y ∈ ({Sum.inl x₁} : Set (X ⊕ Y)) := by
            rw [← hEq]; simp [liftSet, emb, hnm]
          cases Set.mem_singleton_iff.mp this
        · intro hEq
          have : Sum.inr y ∈ ({Sum.inl x₂} : Set (X ⊕ Y)) := by
            rw [← hEq]; simp [liftSet, emb, hnm]
          cases Set.mem_singleton_iff.mp this
    · rintro (rfl | ⟨⟨x | y, rfl⟩, hne1, hne2⟩)
      · refine ⟨{Sum.inl x₁'}, ⟨Sum.inl x₁', rfl⟩, ?_⟩
        ext u; simp [liftSet, emb, x₁', or_comm]
      · have hx2 : x ≠ x₂ := fun h ↦ hne2 (by subst h; rfl)
        have hx1 : x ≠ x₁ := fun h ↦ hne1 (by subst h; rfl)
        have hnm : Sum.inl x₁' ∉ ({Sum.inl ⟨x, hx2⟩} : Set (X' ⊕ Y')) := fun hm ↦
          hx1 (congrArg Subtype.val (Sum.inl.inj hm)).symm
        exact ⟨{Sum.inl ⟨x, hx2⟩}, ⟨Sum.inl ⟨x, hx2⟩, rfl⟩, by ext u; simp [liftSet, emb, hnm]⟩
      · have hnm : Sum.inl x₁' ∉ ({Sum.inr ⟨y, trivial⟩} : Set (X' ⊕ Y')) := by simp
        exact ⟨{Sum.inr ⟨y, trivial⟩}, ⟨Sum.inr ⟨y, trivial⟩, rfl⟩,
          by ext u; simp [liftSet, emb, hnm]⟩
  refine ⟨m + 1, Q, rfl, ?_, ?_, ?_, ?_⟩
  · -- Final partition
    change liftSet '' P (Fin.last m) = _
    rw [hlast]
    have hx1_inL : Sum.inl x₁' ∈ Set.range (Sum.inl : X' → X' ⊕ Y') := ⟨x₁', rfl⟩
    have hx1_notR : Sum.inl x₁' ∉ Set.range (Sum.inr : Y' → X' ⊕ Y') := by rintro ⟨y, h⟩; cases h
    have hL : liftSet (Set.range Sum.inl) = Set.range Sum.inl := by
      ext (x | y)
      · constructor
        · intro _; exact ⟨x, rfl⟩
        · intro _
          by_cases hx : x = x₂
          · exact Or.inr (by simp [hx1_inL, hx])
          · exact Or.inl ⟨Sum.inl ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      · simp [liftSet, emb, hx1_inL]
    have hR : liftSet (Set.range Sum.inr) = Set.range Sum.inr := by
      ext (x | y)
      · simp [liftSet, emb, hx1_notR]
      · constructor
        · intro _; exact ⟨y, rfl⟩
        · intro _; exact Or.inl ⟨Sum.inr ⟨y, trivial⟩, ⟨⟨y, trivial⟩, rfl⟩, rfl⟩
    ext S; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, ⟨hAne, rfl | rfl⟩, rfl⟩
      · exact ⟨⟨Sum.inl x₁, by rw [hL]; exact ⟨x₁, rfl⟩⟩, Or.inl hL⟩
      · refine ⟨?_, Or.inr hR⟩
        rcases hAne with ⟨_, ⟨y, _⟩, rfl⟩
        exact ⟨Sum.inr y, by rw [hR]; exact ⟨y, rfl⟩⟩
    · rintro ⟨hSne, rfl | rfl⟩
      · exact ⟨Set.range Sum.inl, ⟨⟨Sum.inl x₁', x₁', rfl⟩, Or.inl rfl⟩, hL⟩
      · rcases hSne with ⟨_, y, rfl⟩
        exact ⟨Set.range Sum.inr, ⟨⟨Sum.inr ⟨y, trivial⟩, ⟨y, trivial⟩, rfl⟩, Or.inr rfl⟩, hR⟩
  · -- Merge steps
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · right
      change Trigraph.IsMergeStep (Trigraph.discretePartition (X ⊕ Y)) (liftSet '' P 0)
      rw [hQ1]
      exact Trigraph.isMergeStep_iff.mpr
        ⟨{Sum.inl x₁}, Trigraph.mem_discretePartition_iff.mpr ⟨Sum.inl x₁, rfl⟩,
         {Sum.inl x₂}, Trigraph.mem_discretePartition_iff.mpr ⟨Sum.inl x₂, rfl⟩,
         fun hEq ↦ hne (Sum.inl.inj (Set.singleton_eq_singleton_iff.mp hEq)), rfl⟩
    · change liftSet '' P j.succ = liftSet '' P j.castSucc ∨
        Trigraph.IsMergeStep (liftSet '' P j.castSucc) (liftSet '' P j.succ)
      rcases hstep j with hstut | hm
      · exact Or.inl (congrArg _ hstut)
      · right
        obtain ⟨A, hA, B, hB, hneAB, hmem⟩ := Trigraph.isMergeStep_iff.mp hm
        refine Trigraph.isMergeStep_iff.mpr ⟨liftSet A, ⟨A, hA, rfl⟩, liftSet B, ⟨B, hB, rfl⟩,
          hlift_inj.ne hneAB, ?_⟩
        rw [hmem]; ext S; simp only [Set.mem_image, Trigraph.mem_mergeParts_iff]
        constructor
        · rintro ⟨R, rfl | ⟨hRP, hRA, hRB⟩, rfl⟩
          · exact Or.inl (hlift_union A B)
          · exact Or.inr ⟨⟨R, hRP, rfl⟩, hlift_inj.ne hRA, hlift_inj.ne hRB⟩
        · rintro (rfl | ⟨⟨R, hRP, rfl⟩, hRA, hRB⟩)
          · exact ⟨A ∪ B, Or.inl rfl, hlift_union A B⟩
          · exact ⟨R, Or.inr ⟨hRP, fun h ↦ hRA (h ▸ rfl), fun h ↦ hRB (h ▸ rfl)⟩, rfl⟩
  · -- Purity
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro A hA
      rcases Trigraph.mem_discretePartition_iff.mp hA with ⟨x | y, rfl⟩
      · exact Or.inl (by rintro _ rfl; exact ⟨x, rfl⟩)
      · exact Or.inr (by rintro _ rfl; exact ⟨y, rfl⟩)
    · rintro _ ⟨A, hA, rfl⟩
      rcases hpure j A hA with hL | hR
      · left; rintro u (⟨v, hv, rfl⟩ | h2)
        · obtain ⟨x, rfl⟩ := hL hv; exact ⟨x.1, rfl⟩
        · split_ifs at h2 with hx1
          · rw [Set.mem_singleton_iff.mp h2]; exact ⟨x₂, rfl⟩
          · exact False.elim h2
      · right
        have hnm : Sum.inl x₁' ∉ A := fun hm ↦ by rcases hR hm with ⟨y, hy⟩; cases hy
        rintro u (⟨v, hv, rfl⟩ | h2)
        · obtain ⟨y, rfl⟩ := hR hv; exact ⟨y.1, rfl⟩
        · simp [hnm] at h2
  · -- Red degree bound
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro A
      have hemp : (G.toSimpleGraph.quotientTrigraph (Q 0)).redNeighborSet A = ∅ := by
        ext B; simp only [Set.mem_empty_iff_false, iff_false]
        intro hredB
        rw [Trigraph.mem_redNeighborSet, _root_.SimpleGraph.quotientTrigraph_red_iff] at hredB
        obtain ⟨_, ⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩ := hredB
        obtain ⟨a, ha⟩ := Trigraph.mem_discretePartition_iff.mp A.2
        obtain ⟨b, hb⟩ := Trigraph.mem_discretePartition_iff.mp B.2
        rw [← ha] at hu₁ hu₂; rw [← hb] at hv₁ hv₂
        rw [Set.mem_singleton_iff.mp hu₁, Set.mem_singleton_iff.mp hv₁] at h1
        rw [Set.mem_singleton_iff.mp hu₂, Set.mem_singleton_iff.mp hv₂] at h2
        exact h2 h1
      rw [hemp]; exact ⟨Set.finite_empty, by simp⟩
    · have hadj_lift : ∀ (A B : Set (X' ⊕ Y')) (u : X ⊕ Y) (v : X ⊕ Y),
          u ∈ liftSet A → v ∈ liftSet B →
          ∃ u' ∈ A, ∃ v' ∈ B, (G.toSimpleGraph.Adj u v ↔
            (G.induce X' Y').toSimpleGraph.Adj u' v') := by
        intro A B u v hu hv
        have hmem_rep : ∀ (C : Set (X' ⊕ Y')) (w : X ⊕ Y), w ∈ liftSet C →
            (∃ w' ∈ C, emb w' = w) ∨ (Sum.inl x₁' ∈ C ∧ w = Sum.inl x₂) := by
          intro C w hw
          rcases hw with ⟨w', hw', rfl⟩ | h2
          · exact Or.inl ⟨w', hw', rfl⟩
          · split_ifs at h2 with hx1
            · exact Or.inr ⟨hx1, Set.mem_singleton_iff.mp h2⟩
            · exact False.elim h2
        rcases hmem_rep A u hu with ⟨u', hu', rfl⟩ | ⟨hx1A, rfl⟩ <;>
          rcases hmem_rep B v hv with ⟨v', hv', rfl⟩ | ⟨hx1B, rfl⟩
        · refine ⟨u', hu', v', hv', ?_⟩
          rcases u' with x | y <;> rcases v' with x' | y' <;> rfl
        · refine ⟨u', hu', Sum.inl x₁', hx1B, ?_⟩
          rcases u' with x | y
          · rfl
          · exact (htwin y.1).symm
        · refine ⟨Sum.inl x₁', hx1A, v', hv', ?_⟩
          rcases v' with x | y
          · rfl
          · exact (htwin y.1).symm
        · exact ⟨Sum.inl x₁', hx1A, Sum.inl x₁', hx1B, Iff.rfl⟩
      let Qj := liftSet '' P j
      let f : P j → Qj := fun R ↦ ⟨liftSet R.1, R.1, R.2, rfl⟩
      have hf_inj : Function.Injective f := fun R₁ R₂ hR ↦
        Subtype.ext (hlift_inj (congrArg Subtype.val hR))
      rintro ⟨_, A, hA, rfl⟩
      obtain ⟨hfin, hcard⟩ := hred j ⟨A, hA⟩
      have heq : (G.toSimpleGraph.quotientTrigraph Qj).redNeighborSet ⟨liftSet A, A, hA, rfl⟩ =
          f '' (((G.induce X' Y').toSimpleGraph.quotientTrigraph (P j)).redNeighborSet ⟨A,
            hA⟩) := by
        ext ⟨_, B, hB, rfl⟩
        simp only [Trigraph.mem_redNeighborSet, _root_.SimpleGraph.quotientTrigraph_red_iff,
          Set.mem_image]
        constructor
        · rintro ⟨hne, ⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
          obtain ⟨u₁', hu₁', v₁', hv₁', heq1⟩ := hadj_lift A B u₁ v₁ hu₁ hv₁
          obtain ⟨u₂', hu₂', v₂', hv₂', heq2⟩ := hadj_lift A B u₂ v₂ hu₂ hv₂
          exact ⟨⟨B, hB⟩, ⟨fun hAB ↦ hne (Subtype.ext (congrArg (liftSet ∘ Subtype.val) hAB)),
            ⟨u₁', hu₁', v₁', hv₁', heq1.mp h1⟩, ⟨u₂', hu₂', v₂', hv₂', mt heq2.mpr h2⟩⟩, rfl⟩
        · rintro ⟨⟨B', hB'⟩, ⟨hne, ⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩, heqf⟩
          have hBB' : B' = B := hlift_inj (congrArg Subtype.val heqf)
          subst hBB'
          refine ⟨fun hEq ↦ hne (Subtype.ext (hlift_inj (congrArg Subtype.val hEq))),
            ⟨emb u₁, Or.inl ⟨u₁, hu₁, rfl⟩, emb v₁, Or.inl ⟨v₁, hv₁, rfl⟩, ?_⟩,
            ⟨emb u₂, Or.inl ⟨u₂, hu₂, rfl⟩, emb v₂, Or.inl ⟨v₂, hv₂, rfl⟩, ?_⟩⟩
          · rcases u₁ with x | y <;> rcases v₁ with x' | y' <;> exact h1
          · rcases u₂ with x | y <;> rcases v₂ with x' | y' <;> exact h2
      change ((G.toSimpleGraph.quotientTrigraph Qj).redNeighborSet ⟨liftSet A, A, hA, rfl⟩).Finite ∧
        ((G.toSimpleGraph.quotientTrigraph Qj).redNeighborSet ⟨liftSet A, A, hA, rfl⟩).ncard ≤ d
      rw [heq]
      exact ⟨hfin.image f, (Set.ncard_image_of_injective _ hf_inj).trans_le hcard⟩

/-- Unified homogeneous split closure: if `(X₁, Y₁)` and `(X₁ᶜ, Y₁ᶜ)` have homogeneous cross
blocks `X₁ × Y₁ᶜ` and `X₁ᶜ × Y₁`, then `HasBipTwwLe` closes with width `max d 2`. This
simultaneously covers disconnected splits, co-disconnected splits, and bipartite 1-joins. -/
theorem hasBipTwwLe_of_homogeneous_split {X Y : Type*} [Finite X] [Finite Y]
    {G : ColoredBipartiteGraph X Y} {X₁ : Set X} {Y₁ : Set Y}
    (h12 : (∀ x ∈ X₁, ∀ y ∈ Y₁ᶜ, G.Adj x y) ∨ (∀ x ∈ X₁, ∀ y ∈ Y₁ᶜ, ¬G.Adj x y))
    (h21 : (∀ x ∈ X₁ᶜ, ∀ y ∈ Y₁, G.Adj x y) ∨ (∀ x ∈ X₁ᶜ, ∀ y ∈ Y₁, ¬G.Adj x y))
    {d : ℕ}
    (hG₁ : HasBipTwwLe (G.induce X₁ Y₁) d)
    (hG₂ : HasBipTwwLe (G.induce X₁ᶜ Y₁ᶜ) d) :
    HasBipTwwLe G (max d 2) := by
  classical
  obtain ⟨m₁, P₁, h0₁, hlast₁, hstep₁, hpure₁, hred₁⟩ := hG₁
  obtain ⟨m₂, P₂, h0₂, hlast₂, hstep₂, hpure₂, hred₂⟩ := hG₂
  let X₂ : Set X := X₁ᶜ
  let Y₂ : Set Y := Y₁ᶜ
  let e₁ : X₁ ⊕ Y₁ → X ⊕ Y := Sum.map Subtype.val Subtype.val
  let e₂ : X₂ ⊕ Y₂ → X ⊕ Y := Sum.map Subtype.val Subtype.val
  have he₁_inj : Function.Injective e₁ :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  have he₂_inj : Function.Injective e₂ :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  have hdisj_e : ∀ u v, e₁ u ≠ e₂ v := by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩) (⟨x', hx'⟩ | ⟨y', hy'⟩) h
    · have h' : x = x' := Sum.inl.inj h; exact hx' (h' ▸ hx)
    · cases h
    · cases h
    · have h' : y = y' := Sum.inr.inj h; exact hy' (h' ▸ hy)
  let lift₁ (Q : Set (Set (X₁ ⊕ Y₁))) : Set (Set (X ⊕ Y)) := (Set.image e₁) '' Q
  let lift₂ (Q : Set (Set (X₂ ⊕ Y₂))) : Set (Set (X ⊕ Y)) := (Set.image e₂) '' Q
  have hdisj_lift : ∀ Q₁ Q₂ (A : Set (X ⊕ Y)), A ∈ lift₁ Q₁ → A ∈ lift₂ Q₂ → A = ∅ := by
    rintro Q₁ Q₂ A ⟨S₁, _, rfl⟩ ⟨S₂, _, hEq⟩
    ext w; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, rfl⟩
    have : e₁ u ∈ e₂ '' S₂ := hEq ▸ ⟨u, hu, rfl⟩
    rcases this with ⟨v, _, hv⟩; exact hdisj_e u v hv.symm
  have hno_cross : ∀ {A : Set (X₁ ⊕ Y₁)} {B : Set (X₂ ⊕ Y₂)},
      (A ⊆ Set.range Sum.inl ∨ A ⊆ Set.range Sum.inr) →
      (B ⊆ Set.range Sum.inl ∨ B ⊆ Set.range Sum.inr) →
      ¬((∃ u ∈ e₁ '' A, ∃ v ∈ e₂ '' B, G.toSimpleGraph.Adj u v) ∧
        (∃ u ∈ e₁ '' A, ∃ v ∈ e₂ '' B, ¬G.toSimpleGraph.Adj u v)) := by
    rintro A B (hAL | hAR) (hBL | hBR) ⟨⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨v₁, hv₁, rfl⟩, h1⟩,
      ⟨_, ⟨u₂, hu₂, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, h2⟩⟩
    · obtain ⟨x₁, rfl⟩ := hAL hu₁; obtain ⟨x₂, rfl⟩ := hBL hv₁; exact h1
    · obtain ⟨⟨x₁, hx₁⟩, rfl⟩ := hAL hu₁; obtain ⟨⟨y₁, hy₁⟩, rfl⟩ := hBR hv₁
      obtain ⟨⟨x₂, hx₂⟩, rfl⟩ := hAL hu₂; obtain ⟨⟨y₂, hy₂⟩, rfl⟩ := hBR hv₂
      rcases h12 with hall | hnone
      · exact h2 (hall x₂ hx₂ y₂ hy₂)
      · exact hnone x₁ hx₁ y₁ hy₁ h1
    · obtain ⟨⟨y₁, hy₁⟩, rfl⟩ := hAR hu₁; obtain ⟨⟨x₁, hx₁⟩, rfl⟩ := hBL hv₁
      obtain ⟨⟨y₂, hy₂⟩, rfl⟩ := hAR hu₂; obtain ⟨⟨x₂, hx₂⟩, rfl⟩ := hBL hv₂
      rcases h21 with hall | hnone
      · exact h2 (hall x₂ hx₂ y₂ hy₂)
      · exact hnone x₁ hx₁ y₁ hy₁ h1
    · obtain ⟨y₁, rfl⟩ := hAR hu₁; obtain ⟨y₂, rfl⟩ := hBR hv₁; exact h1
  have hred_union : ∀ (i₁ : Fin (m₁ + 1)) (i₂ : Fin (m₂ + 1)),
      (G.toSimpleGraph.quotientTrigraph (lift₁ (P₁ i₁) ∪ lift₂ (P₂ i₂))).IsRedDegBounded d := by
    intro i₁ i₂
    refine quotient_isRedDegBounded_of_exists_finset fun S hS ↦ ?_
    rcases hS with ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩
    · obtain ⟨hfin, hcard⟩ := hred₁ i₁ ⟨A, hA⟩
      refine ⟨(fun R : P₁ i₁ ↦ e₁ '' R.1) ''
        (((G.induce X₁ Y₁).toSimpleGraph.quotientTrigraph (P₁ i₁)).redNeighborSet ⟨A, hA⟩),
        hfin.image _, (Set.ncard_image_le hfin).trans hcard, fun T hT hredT ↦ ?_⟩
      rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hredT
      rcases hT with ⟨A', hA', rfl⟩ | ⟨B', hB', rfl⟩
      · refine ⟨⟨A', hA'⟩, ?_, rfl⟩
        rw [Trigraph.mem_redNeighborSet, _root_.SimpleGraph.quotientTrigraph_red_iff]
        obtain ⟨hne, ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨v₁, hv₁, rfl⟩, h1⟩,
          ⟨_, ⟨u₂, hu₂, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, h2⟩⟩ := hredT
        refine ⟨fun hEq ↦ hne (Subtype.ext (congrArg (Set.image e₁ ∘ Subtype.val) hEq)),
          ⟨u₁, hu₁, v₁, hv₁, ?_⟩, ⟨u₂, hu₂, v₂, hv₂, ?_⟩⟩
        · rcases u₁ with x | y <;> rcases v₁ with x' | y' <;> exact h1
        · rcases u₂ with x | y <;> rcases v₂ with x' | y' <;> exact h2
      · exact (hno_cross (hpure₁ i₁ A hA) (hpure₂ i₂ B' hB') hredT.2).elim
    · obtain ⟨hfin, hcard⟩ := hred₂ i₂ ⟨B, hB⟩
      refine ⟨(fun R : P₂ i₂ ↦ e₂ '' R.1) ''
        (((G.induce X₂ Y₂).toSimpleGraph.quotientTrigraph (P₂ i₂)).redNeighborSet ⟨B, hB⟩),
        hfin.image _, (Set.ncard_image_le hfin).trans hcard, fun T hT hredT ↦ ?_⟩
      rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hredT
      rcases hT with ⟨A', hA', rfl⟩ | ⟨B', hB', rfl⟩
      · exfalso
        refine hno_cross (hpure₁ i₁ A' hA') (hpure₂ i₂ B hB) ?_
        obtain ⟨_, ⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩ := hredT
        exact ⟨⟨v₁, hv₁, u₁, hu₁, h1.symm⟩, ⟨v₂, hv₂, u₂, hu₂, fun h ↦ h2 h.symm⟩⟩
      · refine ⟨⟨B', hB'⟩, ?_, rfl⟩
        rw [Trigraph.mem_redNeighborSet, _root_.SimpleGraph.quotientTrigraph_red_iff]
        obtain ⟨hne, ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨v₁, hv₁, rfl⟩, h1⟩,
          ⟨_, ⟨u₂, hu₂, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, h2⟩⟩ := hredT
        refine ⟨fun hEq ↦ hne (Subtype.ext (congrArg (Set.image e₂ ∘ Subtype.val) hEq)),
          ⟨u₁, hu₁, v₁, hv₁, ?_⟩, ⟨u₂, hu₂, v₂, hv₂, ?_⟩⟩
        · rcases u₁ with x | y <;> rcases v₁ with x' | y' <;> exact h1
        · rcases u₂ with x | y <;> rcases v₂ with x' | y' <;> exact h2
  have hmerge_lift₁ : ∀ {Q Q' : Set (Set (X₁ ⊕ Y₁))} {R : Set (Set (X₂ ⊕ Y₂))},
      (∀ A ∈ Q, A.Nonempty) → (∀ B ∈ R, B.Nonempty) →
      Trigraph.IsMergeStep Q Q' →
      Trigraph.IsMergeStep (lift₁ Q ∪ lift₂ R) (lift₁ Q' ∪ lift₂ R) := by
    intro Q Q' R _ hRne hm
    obtain ⟨A, hA, B, hB, hne, rfl⟩ := Trigraph.isMergeStep_iff.mp hm
    have hinj := Set.image_injective.mpr he₁_inj
    refine Trigraph.isMergeStep_iff.mpr ⟨e₁ '' A, Or.inl ⟨A, hA, rfl⟩,
      e₁ '' B, Or.inl ⟨B, hB, rfl⟩, hinj.ne hne, ?_⟩
    ext S
    simp only [Set.mem_union, lift₁, lift₂, Set.mem_image, Trigraph.mem_mergeParts_iff]
    constructor
    · rintro (⟨T, rfl | ⟨hTQ, hTA, hTB⟩, rfl⟩ | ⟨T, hTR, rfl⟩)
      · exact Or.inl (Set.image_union e₁ A B)
      · exact Or.inr ⟨Or.inl ⟨T, hTQ, rfl⟩, hinj.ne hTA, hinj.ne hTB⟩
      · refine Or.inr ⟨Or.inr ⟨T, hTR, rfl⟩, ?_, ?_⟩
        · intro hEq
          exact ((hRne T hTR).image e₂).ne_empty
            (hdisj_lift Q R (e₂ '' T) (hEq ▸ ⟨A, hA, rfl⟩) ⟨T, hTR, rfl⟩)
        · intro hEq
          exact ((hRne T hTR).image e₂).ne_empty
            (hdisj_lift Q R (e₂ '' T) (hEq ▸ ⟨B, hB, rfl⟩) ⟨T, hTR, rfl⟩)
    · rintro (rfl | ⟨⟨T, hTQ, rfl⟩ | ⟨T, hTR, rfl⟩, hSA, hSB⟩)
      · exact Or.inl ⟨A ∪ B, Or.inl rfl, Set.image_union e₁ A B⟩
      · exact Or.inl ⟨T, Or.inr ⟨hTQ, fun h ↦ hSA (h ▸ rfl), fun h ↦ hSB (h ▸ rfl)⟩, rfl⟩
      · exact Or.inr ⟨T, hTR, rfl⟩
  have hmerge_lift₂ : ∀ {Q : Set (Set (X₁ ⊕ Y₁))} {R R' : Set (Set (X₂ ⊕ Y₂))},
      (∀ A ∈ Q, A.Nonempty) → (∀ B ∈ R, B.Nonempty) →
      Trigraph.IsMergeStep R R' →
      Trigraph.IsMergeStep (lift₁ Q ∪ lift₂ R) (lift₁ Q ∪ lift₂ R') := by
    intro Q R R' hQne _ hm
    obtain ⟨A, hA, B, hB, hne, rfl⟩ := Trigraph.isMergeStep_iff.mp hm
    have hinj := Set.image_injective.mpr he₂_inj
    refine Trigraph.isMergeStep_iff.mpr ⟨e₂ '' A, Or.inr ⟨A, hA, rfl⟩,
      e₂ '' B, Or.inr ⟨B, hB, rfl⟩, hinj.ne hne, ?_⟩
    ext S
    simp only [Set.mem_union, lift₁, lift₂, Set.mem_image, Trigraph.mem_mergeParts_iff]
    constructor
    · rintro (⟨T, hTQ, rfl⟩ | ⟨T, rfl | ⟨hTR, hTA, hTB⟩, rfl⟩)
      · refine Or.inr ⟨Or.inl ⟨T, hTQ, rfl⟩, ?_, ?_⟩
        · intro hEq
          exact ((hQne T hTQ).image e₁).ne_empty
            (hdisj_lift Q R (e₁ '' T) ⟨T, hTQ, rfl⟩ (hEq ▸ ⟨A, hA, rfl⟩))
        · intro hEq
          exact ((hQne T hTQ).image e₁).ne_empty
            (hdisj_lift Q R (e₁ '' T) ⟨T, hTQ, rfl⟩ (hEq ▸ ⟨B, hB, rfl⟩))
      · exact Or.inl (Set.image_union e₂ A B)
      · exact Or.inr ⟨Or.inr ⟨T, hTR, rfl⟩, hinj.ne hTA, hinj.ne hTB⟩
    · rintro (rfl | ⟨⟨T, hTQ, rfl⟩ | ⟨T, hTR, rfl⟩, hSA, hSB⟩)
      · exact Or.inr ⟨A ∪ B, Or.inl rfl, Set.image_union e₂ A B⟩
      · exact Or.inl ⟨T, hTQ, rfl⟩
      · exact Or.inr ⟨T, Or.inr ⟨hTR, fun h ↦ hSA (h ▸ rfl), fun h ↦ hSB (h ▸ rfl)⟩, rfl⟩
  let Pmid : Set (Set (X ⊕ Y)) :=
    {S : Set (X ⊕ Y) | S.Nonempty ∧
      (S = Set.range Sum.inl ∨ S = Sum.inr '' Y₁ ∨ S = Sum.inr '' Y₂)}
  let Pfin : Set (Set (X ⊕ Y)) :=
    {S : Set (X ⊕ Y) | S.Nonempty ∧ (S = Set.range Sum.inl ∨ S = Set.range Sum.inr)}
  let Pend : Set (Set (X ⊕ Y)) := lift₁ (P₁ (Fin.last m₁)) ∪ lift₂ (P₂ (Fin.last m₂))
  have hPend_eq : Pend =
      {S : Set (X ⊕ Y) | S.Nonempty ∧
        (S = Sum.inl '' X₁ ∨ S = Sum.inr '' Y₁ ∨ S = Sum.inl '' X₂ ∨ S = Sum.inr '' Y₂)} := by
    have hL1 : e₁ '' Set.range Sum.inl = Sum.inl '' X₁ := by ext (x | y) <;> simp [e₁]
    have hR1 : e₁ '' Set.range Sum.inr = Sum.inr '' Y₁ := by ext (x | y) <;> simp [e₁]
    have hL2 : e₂ '' Set.range Sum.inl = Sum.inl '' X₂ := by ext (x | y) <;> simp [e₂]
    have hR2 : e₂ '' Set.range Sum.inr = Sum.inr '' Y₂ := by ext (x | y) <;> simp [e₂]
    ext S
    rw [IsBipFinalPartition] at hlast₁ hlast₂
    simp only [Pend, Set.mem_union, lift₁, lift₂, Set.mem_image, hlast₁, hlast₂, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨A, ⟨hAne, rfl | rfl⟩, rfl⟩ | ⟨B, ⟨hBne, rfl | rfl⟩, rfl⟩)
      · exact ⟨hAne.image _, Or.inl hL1⟩
      · exact ⟨hAne.image _, Or.inr (Or.inl hR1)⟩
      · exact ⟨hBne.image _, Or.inr (Or.inr (Or.inl hL2))⟩
      · exact ⟨hBne.image _, Or.inr (Or.inr (Or.inr hR2))⟩
    · rintro ⟨hSne, rfl | rfl | rfl | rfl⟩
      · rcases hSne with ⟨_, x, hx, rfl⟩
        exact Or.inl ⟨Set.range Sum.inl, ⟨⟨Sum.inl ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩, Or.inl rfl⟩, hL1⟩
      · rcases hSne with ⟨_, y, hy, rfl⟩
        exact Or.inl ⟨Set.range Sum.inr, ⟨⟨Sum.inr ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, Or.inr rfl⟩, hR1⟩
      · rcases hSne with ⟨_, x, hx, rfl⟩
        exact Or.inr ⟨Set.range Sum.inl, ⟨⟨Sum.inl ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩, Or.inl rfl⟩, hL2⟩
      · rcases hSne with ⟨_, y, hy, rfl⟩
        exact Or.inr ⟨Set.range Sum.inr, ⟨⟨Sum.inr ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, Or.inr rfl⟩, hR2⟩
  let Q : Fin (m₁ + m₂ + 3) → Set (Set (X ⊕ Y)) := fun t ↦
    if h1 : t.1 ≤ m₁ then lift₁ (P₁ ⟨t.1, by omega⟩) ∪ lift₂ (P₂ 0)
    else if h2 : t.1 ≤ m₁ + m₂ then lift₁ (P₁ (Fin.last m₁)) ∪ lift₂ (P₂ ⟨t.1 - m₁, by omega⟩)
    else if t.1 = m₁ + m₂ + 1 then Pmid
    else Pfin
  have hP1_ne : ∀ i A, A ∈ P₁ i → A.Nonempty := fun i A hA ↦
    Trigraph.nonempty_of_mem_partition
      (Fin.induction (motive := fun k ↦ Setoid.IsPartition (P₁ k))
        (h0₁.symm ▸ Trigraph.isPartition_discretePartition _)
        (fun j ih ↦ (hstep₁ j).elim (fun h ↦ h.symm ▸ ih) (fun hm ↦ hm.isPartition ih)) i) hA
  have hP2_ne : ∀ i B, B ∈ P₂ i → B.Nonempty := fun i B hB ↦
    Trigraph.nonempty_of_mem_partition
      (Fin.induction (motive := fun k ↦ Setoid.IsPartition (P₂ k))
        (h0₂.symm ▸ Trigraph.isPartition_discretePartition _)
        (fun j ih ↦ (hstep₂ j).elim (fun h ↦ h.symm ▸ ih) (fun hm ↦ hm.isPartition ih)) i) hB
  refine ⟨m₁ + m₂ + 2, Q, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Q, Fin.val_zero, Nat.zero_le, ↓reduceDIte, Fin.zero_eta, h0₁, h0₂]
    ext S
    simp only [Set.mem_union, lift₁, lift₂, Set.mem_image, Trigraph.mem_discretePartition_iff]
    constructor
    · rintro (⟨_, ⟨u, rfl⟩, rfl⟩ | ⟨_, ⟨v, rfl⟩, rfl⟩)
      · exact ⟨e₁ u, by simp⟩
      · exact ⟨e₂ v, by simp⟩
    · rintro ⟨x | y, rfl⟩
      · by_cases hx : x ∈ X₁
        · exact Or.inl ⟨{Sum.inl ⟨x, hx⟩}, ⟨Sum.inl ⟨x, hx⟩, rfl⟩, by simp [e₁]⟩
        · exact Or.inr ⟨{Sum.inl ⟨x, hx⟩}, ⟨Sum.inl ⟨x, hx⟩, rfl⟩, by simp [e₂]⟩
      · by_cases hy : y ∈ Y₁
        · exact Or.inl ⟨{Sum.inr ⟨y, hy⟩}, ⟨Sum.inr ⟨y, hy⟩, rfl⟩, by simp [e₁]⟩
        · exact Or.inr ⟨{Sum.inr ⟨y, hy⟩}, ⟨Sum.inr ⟨y, hy⟩, rfl⟩, by simp [e₂]⟩
  · have hgt1 : ¬(m₁ + m₂ + 2 ≤ m₁) := by omega
    have hgt2 : ¬(m₁ + m₂ + 2 ≤ m₁ + m₂) := by omega
    simp [IsBipFinalPartition, Q, hgt1, hgt2, Pfin]
  · intro i
    by_cases h1 : i.1 < m₁
    · have hc1 : i.castSucc.1 ≤ m₁ := by simp; omega
      have hs1 : i.succ.1 ≤ m₁ := by simp; omega
      simp only [Q, hc1, hs1, ↓reduceDIte]
      rcases hstep₁ ⟨i.1, h1⟩ with hstut | hm
      · exact Or.inl (by simpa using congrArg (fun S ↦ lift₁ S ∪ lift₂ (P₂ 0)) hstut)
      · exact Or.inr (hmerge_lift₁ (hP1_ne _) (hP2_ne 0) hm)
    · by_cases h2 : i.1 < m₁ + m₂
      · have hle2 : i.succ.1 ≤ m₁ + m₂ := by simp; omega
        have hgt1s : ¬(i.succ.1 ≤ m₁) := by simp; omega
        by_cases heq1 : i.1 = m₁
        · have hc1 : i.castSucc.1 ≤ m₁ := by simp; omega
          simp only [Q, hc1, hgt1s, hle2, ↓reduceDIte]
          have hfin1 : (⟨i.castSucc.1, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ :=
            Fin.ext (by simp [heq1])
          rw [hfin1]
          have hidx : (⟨i.succ.1 - m₁, by omega⟩ : Fin (m₂ + 1)) = (⟨0, by omega⟩ : Fin m₂).succ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [hidx]
          rcases hstep₂ ⟨0, by omega⟩ with hstut | hm
          · exact Or.inl (by rw [hstut]; rfl)
          · exact Or.inr (hmerge_lift₂ (hP1_ne _) (hP2_ne 0) hm)
        · have hgt1c : ¬(i.castSucc.1 ≤ m₁) := by simp; omega
          have hc2 : i.castSucc.1 ≤ m₁ + m₂ := by simp; omega
          simp only [Q, hgt1c, hc2, hgt1s, hle2, ↓reduceDIte]
          have h1' : (⟨i.succ.1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
              (⟨i.1 - m₁, by omega⟩ : Fin m₂).succ := Fin.ext (by simp; omega)
          have h2' : (⟨i.castSucc.1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
              (⟨i.1 - m₁, by omega⟩ : Fin m₂).castSucc := Fin.ext (by simp)
          rcases hstep₂ ⟨i.1 - m₁, by omega⟩ with hstut | hm
          · left; rw [h1', h2', hstut]
          · right; rw [h1', h2']; exact hmerge_lift₂ (hP1_ne _) (hP2_ne _) hm
      · by_cases h3 : i.1 = m₁ + m₂
        · have hQc : Q i.castSucc = Pend := by
            by_cases hm2 : m₂ = 0
            · have hc1 : i.castSucc.1 ≤ m₁ := by simp; omega
              simp only [Q, hc1, ↓reduceDIte, Pend]
              have hf1 : (⟨i.castSucc.1, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ :=
                Fin.ext (by simp; omega)
              have hf2 : (0 : Fin (m₂ + 1)) = Fin.last m₂ := Fin.ext (by simp [hm2])
              rw [hf1, hf2]
            · have hgt1c : ¬(i.castSucc.1 ≤ m₁) := by simp; omega
              have hc2 : i.castSucc.1 ≤ m₁ + m₂ := by simp; omega
              simp only [Q, hgt1c, hc2, ↓reduceDIte, Pend]
              have hf2 : (⟨i.castSucc.1 - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ :=
                Fin.ext (by simp; omega)
              rw [hf2]
          have hQs : Q i.succ = Pmid := by
            dsimp only [Q]; rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega),
              ite_eq_left (by simp; omega)]
          rw [hQc, hQs, hPend_eq]
          by_cases hX1ne : X₁.Nonempty
          · by_cases hX2ne : X₂.Nonempty
            · right
              have hun : Sum.inl '' X₁ ∪ Sum.inl '' X₂ = Set.range (Sum.inl : X → X ⊕ Y) := by
                ext (x | y) <;> simp [X₂]
              refine Trigraph.isMergeStep_iff.mpr
                ⟨Sum.inl '' X₁, ⟨hX1ne.image _, Or.inl rfl⟩,
                 Sum.inl '' X₂, ⟨hX2ne.image _, Or.inr (Or.inr (Or.inl rfl))⟩, ?_, ?_⟩
              · intro hEq
                obtain ⟨x, hx⟩ := hX1ne
                have hmem : (Sum.inl x : X ⊕ Y) ∈ Sum.inl '' X₁ := ⟨x, hx, rfl⟩
                rw [hEq] at hmem
                rcases hmem with ⟨x', hx', heq⟩; exact hx' (Sum.inl.inj heq ▸ hx)
              · ext S; simp only [Pmid, Trigraph.mem_mergeParts_iff, Set.mem_ofPred_eq, hun]
                constructor
                · rintro ⟨hSne, rfl | rfl | rfl⟩
                  · exact Or.inl rfl
                  · refine Or.inr ⟨⟨hSne, Or.inr (Or.inl rfl)⟩, ?_, ?_⟩
                    · intro hEq; rcases hSne with ⟨_, y, hy, rfl⟩
                      have : Sum.inr y ∈ Sum.inl '' X₁ := hEq ▸ ⟨y, hy, rfl⟩
                      rcases this with ⟨x, _, hx⟩; cases hx
                    · intro hEq; rcases hSne with ⟨_, y, hy, rfl⟩
                      have : Sum.inr y ∈ Sum.inl '' X₂ := hEq ▸ ⟨y, hy, rfl⟩
                      rcases this with ⟨x, _, hx⟩; cases hx
                  · refine Or.inr ⟨⟨hSne, Or.inr (Or.inr (Or.inr rfl))⟩, ?_, ?_⟩
                    · intro hEq; rcases hSne with ⟨_, y, hy, rfl⟩
                      have : Sum.inr y ∈ Sum.inl '' X₁ := hEq ▸ ⟨y, hy, rfl⟩
                      rcases this with ⟨x, _, hx⟩; cases hx
                    · intro hEq; rcases hSne with ⟨_, y, hy, rfl⟩
                      have : Sum.inr y ∈ Sum.inl '' X₂ := hEq ▸ ⟨y, hy, rfl⟩
                      rcases this with ⟨x, _, hx⟩; cases hx
                · rintro (rfl | ⟨⟨hSne, rfl | rfl | rfl | rfl⟩, h1, h2⟩)
                  · exact ⟨(hX1ne.image Sum.inl).mono (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩),
                      Or.inl rfl⟩
                  · exact (h1 rfl).elim
                  · exact ⟨hSne, Or.inr (Or.inl rfl)⟩
                  · exact (h2 rfl).elim
                  · exact ⟨hSne, Or.inr (Or.inr rfl)⟩
            · left
              have hX2e : X₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hX2ne
              have hX1u : X₁ = Set.univ := by
                ext x; simp only [Set.mem_univ, iff_true]; by_contra hx; exact hX2ne ⟨x, hx⟩
              ext S; simp only [Pmid, hX1u, hX2e, Set.image_univ, Set.image_empty,
                Set.mem_ofPred_eq]
              constructor
              · rintro ⟨hne, h | h | h⟩
                · exact ⟨hne, Or.inl h⟩
                · exact ⟨hne, Or.inr (Or.inl h)⟩
                · exact ⟨hne, Or.inr (Or.inr (Or.inr h))⟩
              · rintro ⟨hne, h | h | h | h⟩
                · exact ⟨hne, Or.inl h⟩
                · exact ⟨hne, Or.inr (Or.inl h)⟩
                · exact (hne.ne_empty h).elim
                · exact ⟨hne, Or.inr (Or.inr h)⟩
          · left
            have hX1e : X₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hX1ne
            have hX2u : X₂ = Set.univ := by simp [X₂, hX1e]
            ext S; simp only [Pmid, hX1e, hX2u, Set.image_univ, Set.image_empty, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hne, h | h | h⟩
              · exact ⟨hne, Or.inr (Or.inr (Or.inl h))⟩
              · exact ⟨hne, Or.inr (Or.inl h)⟩
              · exact ⟨hne, Or.inr (Or.inr (Or.inr h))⟩
            · rintro ⟨hne, h | h | h | h⟩
              · exact (hne.ne_empty h).elim
              · exact ⟨hne, Or.inr (Or.inl h)⟩
              · exact ⟨hne, Or.inl h⟩
              · exact ⟨hne, Or.inr (Or.inr h)⟩
        · have hi_eq : i.1 = m₁ + m₂ + 1 := by omega
          have hQc : Q i.castSucc = Pmid := by
            dsimp only [Q]; rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega),
              ite_eq_left (by simp; omega)]
          have hQs : Q i.succ = Pfin := by
            have h1' : ¬(i.1 + 1 ≤ m₁) := by omega
            have h2' : ¬(i.1 + 1 ≤ m₁ + m₂) := by omega
            have h3' : i.1 + 1 ≠ m₁ + m₂ + 1 := by omega
            simp only [Q, Fin.val_succ, h1', h2', h3', ↓reduceDIte, ↓reduceIte]
          rw [hQc, hQs]
          by_cases hY1ne : Y₁.Nonempty
          · by_cases hY2ne : Y₂.Nonempty
            · right
              have hun : Sum.inr '' Y₁ ∪ Sum.inr '' Y₂ = Set.range (Sum.inr : Y → X ⊕ Y) := by
                ext (x | y) <;> simp [Y₂]
              refine Trigraph.isMergeStep_iff.mpr
                ⟨Sum.inr '' Y₁, ⟨hY1ne.image _, Or.inr (Or.inl rfl)⟩,
                 Sum.inr '' Y₂, ⟨hY2ne.image _, Or.inr (Or.inr rfl)⟩, ?_, ?_⟩
              · intro hEq
                obtain ⟨y, hy⟩ := hY1ne
                have hmem : (Sum.inr y : X ⊕ Y) ∈ Sum.inr '' Y₁ := ⟨y, hy, rfl⟩
                rw [hEq] at hmem
                rcases hmem with ⟨y', hy', heq⟩; exact hy' (Sum.inr.inj heq ▸ hy)
              · ext S; simp only [Pfin, Pmid, Trigraph.mem_mergeParts_iff, Set.mem_ofPred_eq, hun]
                constructor
                · rintro ⟨hSne, rfl | rfl⟩
                  · refine Or.inr ⟨⟨hSne, Or.inl rfl⟩, ?_, ?_⟩
                    · intro hEq; rcases hSne with ⟨_, x, rfl⟩
                      have : Sum.inl x ∈ Sum.inr '' Y₁ := hEq ▸ ⟨x, rfl⟩
                      rcases this with ⟨y, _, hy⟩; cases hy
                    · intro hEq; rcases hSne with ⟨_, x, rfl⟩
                      have : Sum.inl x ∈ Sum.inr '' Y₂ := hEq ▸ ⟨x, rfl⟩
                      rcases this with ⟨y, _, hy⟩; cases hy
                  · exact Or.inl rfl
                · rintro (rfl | ⟨⟨hSne, rfl | rfl | rfl⟩, h1, h2⟩)
                  · exact ⟨(hY1ne.image Sum.inr).mono (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩),
                      Or.inr rfl⟩
                  · exact ⟨hSne, Or.inl rfl⟩
                  · exact (h1 rfl).elim
                  · exact (h2 rfl).elim
            · left
              have hY2e : Y₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hY2ne
              have hY1u : Y₁ = Set.univ := by
                ext y; simp only [Set.mem_univ, iff_true]; by_contra hy; exact hY2ne ⟨y, hy⟩
              ext S; simp only [Pfin, Pmid, hY1u, hY2e, Set.image_univ, Set.image_empty,
                Set.mem_ofPred_eq]
              constructor
              · rintro ⟨hne, h | h⟩
                · exact ⟨hne, Or.inl h⟩
                · exact ⟨hne, Or.inr (Or.inl h)⟩
              · rintro ⟨hne, h | h | h⟩
                · exact ⟨hne, Or.inl h⟩
                · exact ⟨hne, Or.inr h⟩
                · exact (hne.ne_empty h).elim
          · left
            have hY1e : Y₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hY1ne
            have hY2u : Y₂ = Set.univ := by simp [Y₂, hY1e]
            ext S; simp only [Pfin, Pmid, hY1e, hY2u, Set.image_univ, Set.image_empty,
              Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hne, h | h⟩
              · exact ⟨hne, Or.inl h⟩
              · exact ⟨hne, Or.inr (Or.inr h)⟩
            · rintro ⟨hne, h | h | h⟩
              · exact ⟨hne, Or.inl h⟩
              · exact (hne.ne_empty h).elim
              · exact ⟨hne, Or.inr h⟩
  · intro t A hA
    dsimp [Q] at hA
    split_ifs at hA with h1 h2 h3
    · rcases hA with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · rcases hpure₁ ⟨t.1, by omega⟩ S hS with hL | hR
        · left; rintro _ ⟨u, hu, rfl⟩; obtain ⟨x, rfl⟩ := hL hu; exact ⟨x.1, rfl⟩
        · right; rintro _ ⟨u, hu, rfl⟩; obtain ⟨y, rfl⟩ := hR hu; exact ⟨y.1, rfl⟩
      · rcases hpure₂ 0 S hS with hL | hR
        · left; rintro _ ⟨u, hu, rfl⟩; obtain ⟨x, rfl⟩ := hL hu; exact ⟨x.1, rfl⟩
        · right; rintro _ ⟨u, hu, rfl⟩; obtain ⟨y, rfl⟩ := hR hu; exact ⟨y.1, rfl⟩
    · rcases hA with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · rcases hpure₁ (Fin.last m₁) S hS with hL | hR
        · left; rintro _ ⟨u, hu, rfl⟩; obtain ⟨x, rfl⟩ := hL hu; exact ⟨x.1, rfl⟩
        · right; rintro _ ⟨u, hu, rfl⟩; obtain ⟨y, rfl⟩ := hR hu; exact ⟨y.1, rfl⟩
      · rcases hpure₂ ⟨t.1 - m₁, by omega⟩ S hS with hL | hR
        · left; rintro _ ⟨u, hu, rfl⟩; obtain ⟨x, rfl⟩ := hL hu; exact ⟨x.1, rfl⟩
        · right; rintro _ ⟨u, hu, rfl⟩; obtain ⟨y, rfl⟩ := hR hu; exact ⟨y.1, rfl⟩
    · rcases hA.2 with rfl | rfl | rfl
      · exact Or.inl Set.Subset.rfl
      · exact Or.inr (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
      · exact Or.inr (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
    · rcases hA.2 with rfl | rfl
      · exact Or.inl Set.Subset.rfl
      · exact Or.inr Set.Subset.rfl
  · intro t
    by_cases h1 : t.1 ≤ m₁
    · rw [show Q t = lift₁ (P₁ ⟨t.1, by omega⟩) ∪ lift₂ (P₂ 0) by simp only [Q, h1, ↓reduceDIte]]
      exact isRedDegBounded_mono (le_max_left d 2) (hred_union ⟨t.1, by omega⟩ 0)
    · by_cases h2 : t.1 ≤ m₁ + m₂
      · rw [show Q t = lift₁ (P₁ (Fin.last m₁)) ∪ lift₂ (P₂ ⟨t.1 - m₁, by omega⟩) by
          simp only [Q, h1, h2, ↓reduceDIte]]
        exact isRedDegBounded_mono (le_max_left d 2)
          (hred_union (Fin.last m₁) ⟨t.1 - m₁, by omega⟩)
      · by_cases h3 : t.1 = m₁ + m₂ + 1
        · rw [show Q t = Pmid by
            dsimp only [Q]; rw [dite_eq_right h1, dite_eq_right h2, ite_eq_left h3]]
          refine isRedDegBounded_mono (le_max_right d 2) ?_
          refine quotient_isRedDegBounded_of_exists_finset fun A hA ↦ ?_
          rcases hA.2 with rfl | rfl | rfl
          · refine ⟨{Sum.inr '' Y₁, Sum.inr '' Y₂}, by simp,
              (Set.ncard_insert_le _ _).trans (by simp), fun B hB hredB ↦ ?_⟩
            rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hredB
            rcases hB.2 with hBL | hBR | hBR
            · exact (hredB.1 (Subtype.ext hBL.symm)).elim
            · exact Or.inl hBR
            · exact Or.inr hBR
          · refine ⟨{Set.range Sum.inl, Sum.inr '' Y₂}, by simp,
              (Set.ncard_insert_le _ _).trans (by simp), fun B hB hredB ↦ ?_⟩
            rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hredB
            rcases hB.2 with hBL | hBR | hBR
            · exact Or.inl hBL
            · exact (hredB.1 (Subtype.ext hBR.symm)).elim
            · exact Or.inr hBR
          · refine ⟨{Set.range Sum.inl, Sum.inr '' Y₁}, by simp,
              (Set.ncard_insert_le _ _).trans (by simp), fun B hB hredB ↦ ?_⟩
            rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hredB
            rcases hB.2 with hBL | hBR | hBR
            · exact Or.inl hBL
            · exact Or.inr hBR
            · exact (hredB.1 (Subtype.ext hBR.symm)).elim
        · rw [show Q t = Pfin by simp only [Q, h1, h2, h3, ↓reduceDIte, ↓reduceIte]]
          refine isRedDegBounded_mono (le_max_right d 2) ?_
          refine quotient_isRedDegBounded_of_exists_finset fun A _ ↦ ?_
          refine ⟨{Set.range Sum.inl, Set.range Sum.inr}, by simp,
            (Set.ncard_insert_le _ _).trans (by simp), fun B hB _ ↦ hB.2⟩

/-! ### 4. Base Cases: Bipartite Paths and Even Cycles Have Pure Twin-Width at Most `3` -/

private def prefL (a b r : ℕ) : Set (Fin a ⊕ Fin b) :=
  Sum.inl '' {i : Fin a | i.1 < r}

private def prefR (a b s : ℕ) : Set (Fin a ⊕ Fin b) :=
  Sum.inr '' {j : Fin b | j.1 < s}

private def prefPart (a b r s : ℕ) : Set (Set (Fin a ⊕ Fin b)) :=
  {S | S = prefL a b r ∨ S = prefR a b s ∨
    (∃ i : Fin a, r ≤ i.1 ∧ S = {Sum.inl i}) ∨
    (∃ j : Fin b, s ≤ j.1 ∧ S = {Sum.inr j})}

private lemma prefPart_one_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    prefPart a b 1 1 = Trigraph.discretePartition (Fin a ⊕ Fin b) := by
  ext S
  simp only [prefPart, Set.mem_ofPred_eq, Trigraph.mem_discretePartition_iff]
  constructor
  · rintro (rfl | rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩)
    · refine ⟨Sum.inl ⟨0, ha⟩, ?_⟩
      ext (i | j)
      · simp only [prefL, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq, Sum.inl.injEq,
          exists_eq_right]
        simp only [Fin.ext_iff]; omega
      · simp [prefL]
    · refine ⟨Sum.inr ⟨0, hb⟩, ?_⟩
      ext (i | j)
      · simp [prefR]
      · simp only [prefR, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq, Sum.inr.injEq,
          exists_eq_right]
        simp only [Fin.ext_iff]; omega
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩
  · rintro ⟨i | j, rfl⟩
    · by_cases hi : i.1 = 0
      · left; ext (i' | j')
        · simp only [prefL, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq, Sum.inl.injEq,
            exists_eq_right]
          simp only [Fin.ext_iff]; omega
        · simp [prefL]
      · exact Or.inr (Or.inr (Or.inl ⟨i, by omega, rfl⟩))
    · by_cases hj : j.1 = 0
      · right; left; ext (i' | j')
        · simp [prefR]
        · simp only [prefR, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq, Sum.inr.injEq,
            exists_eq_right]
          simp only [Fin.ext_iff]; omega
      · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))

private lemma prefPart_end (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsBipFinalPartition (Fin a) (Fin b) (prefPart a b a b) := by
  have hL : prefL a b a = Set.range Sum.inl := by
    ext (i | j)
    · simp [prefL]
    · simp [prefL]
  have hR : prefR a b b = Set.range Sum.inr := by
    ext (i | j)
    · simp [prefR]
    · simp [prefR]
  ext S
  simp only [prefPart, Set.mem_ofPred_eq, hL, hR]
  constructor
  · rintro (rfl | rfl | ⟨i, hi, _⟩ | ⟨j, hj, _⟩)
    · exact ⟨⟨Sum.inl ⟨0, ha⟩, ⟨0, ha⟩, rfl⟩, Or.inl rfl⟩
    · exact ⟨⟨Sum.inr ⟨0, hb⟩, ⟨0, hb⟩, rfl⟩, Or.inr rfl⟩
    · exact absurd hi (not_le_of_gt i.2)
    · exact absurd hj (not_le_of_gt j.2)
  · rintro ⟨_, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private lemma prefPart_step_left {a b r s : ℕ} (hr1 : 1 ≤ r) (hra : r < a) (hs1 : 1 ≤ s)
    (hsb : s ≤ b) :
    Trigraph.IsMergeStep (prefPart a b r s) (prefPart a b (r + 1) s) := by
  let ir : Fin a := ⟨r, hra⟩
  have hun : prefL a b r ∪ {Sum.inl ir} = prefL a b (r + 1) := by
    ext (i | j)
    · simp only [prefL, ir, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Sum.inl.injEq, exists_eq_right]
      simp only [Fin.ext_iff]; omega
    · simp [prefL]
  refine Trigraph.isMergeStep_iff.mpr ⟨prefL a b r, Or.inl rfl,
    {Sum.inl ir}, Or.inr (Or.inr (Or.inl ⟨ir, le_rfl, rfl⟩)), ?_, ?_⟩
  · intro hEq
    have : Sum.inl (⟨0, by omega⟩ : Fin a) ∈ ({Sum.inl ir} : Set (Fin a ⊕ Fin b)) :=
      hEq ▸ ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩
    have := congrArg Fin.val (Sum.inl.inj (Set.mem_singleton_iff.mp this))
    dsimp [ir] at this; omega
  · ext S
    simp only [prefPart, Trigraph.mem_mergeParts_iff, Set.mem_ofPred_eq, hun]
    constructor
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨Or.inr (Or.inl rfl), ?_, ?_⟩
        · intro hEq
          have : Sum.inr (⟨0, by omega⟩ : Fin b) ∈ prefL a b r :=
            hEq ▸ ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩
          rcases this with ⟨_, _, h⟩; cases h
        · intro hEq
          have : Sum.inr (⟨0, by omega⟩ : Fin b) ∈ ({Sum.inl ir} : Set (Fin a ⊕ Fin b)) :=
            hEq ▸ ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩
          cases Set.mem_singleton_iff.mp this
      · refine Or.inr ⟨Or.inr (Or.inr (Or.inl ⟨i, by omega, rfl⟩)), ?_, ?_⟩
        · intro hEq
          have : Sum.inl i ∈ prefL a b r := hEq ▸ rfl
          rcases this with ⟨i', hi', heq⟩
          have hi'_lt : i'.1 < r := hi'
          have := congrArg Fin.val (Sum.inl.inj heq); omega
        · intro hEq
          have := congrArg Fin.val (Sum.inl.inj (Set.singleton_eq_singleton_iff.mp hEq))
          dsimp [ir] at this; omega
      · refine Or.inr ⟨Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩)), ?_, ?_⟩
        · intro hEq
          have : Sum.inr j ∈ prefL a b r := hEq ▸ rfl
          rcases this with ⟨_, _, h⟩; cases h
        · intro hEq; cases Set.singleton_eq_singleton_iff.mp hEq
    · rintro (rfl | ⟨rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩, hne1, hne2⟩)
      · exact Or.inl rfl
      · exact (hne1 rfl).elim
      · exact Or.inr (Or.inl rfl)
      · have hir : i ≠ ir := fun h ↦ hne2 (by subst h; rfl)
        exact Or.inr (Or.inr (Or.inl ⟨i, by
          have : i.1 ≠ r := fun h ↦ hir (Fin.ext h); omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))

private lemma prefPart_step_right {a b r s : ℕ} (hr1 : 1 ≤ r) (hra : r ≤ a) (hs1 : 1 ≤ s)
    (hsb : s < b) :
    Trigraph.IsMergeStep (prefPart a b r s) (prefPart a b r (s + 1)) := by
  let js : Fin b := ⟨s, hsb⟩
  have hun : prefR a b s ∪ {Sum.inr js} = prefR a b (s + 1) := by
    ext (i | j)
    · simp [prefR]
    · simp only [prefR, js, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Sum.inr.injEq, exists_eq_right]
      simp only [Fin.ext_iff]; omega
  refine Trigraph.isMergeStep_iff.mpr ⟨prefR a b s, Or.inr (Or.inl rfl),
    {Sum.inr js}, Or.inr (Or.inr (Or.inr ⟨js, le_rfl, rfl⟩)), ?_, ?_⟩
  · intro hEq
    have : Sum.inr (⟨0, by omega⟩ : Fin b) ∈ ({Sum.inr js} : Set (Fin a ⊕ Fin b)) :=
      hEq ▸ ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩
    have := congrArg Fin.val (Sum.inr.inj (Set.mem_singleton_iff.mp this))
    dsimp [js] at this; omega
  · ext S
    simp only [prefPart, Trigraph.mem_mergeParts_iff, Set.mem_ofPred_eq, hun]
    constructor
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · refine Or.inr ⟨Or.inl rfl, ?_, ?_⟩
        · intro hEq
          have : Sum.inl (⟨0, by omega⟩ : Fin a) ∈ prefR a b s :=
            hEq ▸ ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩
          rcases this with ⟨_, _, h⟩; cases h
        · intro hEq
          have : Sum.inl (⟨0, by omega⟩ : Fin a) ∈ ({Sum.inr js} : Set (Fin a ⊕ Fin b)) :=
            hEq ▸ ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩
          cases Set.mem_singleton_iff.mp this
      · exact Or.inl rfl
      · refine Or.inr ⟨Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)), ?_, ?_⟩
        · intro hEq
          have : Sum.inl i ∈ prefR a b s := hEq ▸ rfl
          rcases this with ⟨_, _, h⟩; cases h
        · intro hEq; cases Set.singleton_eq_singleton_iff.mp hEq
      · refine Or.inr ⟨Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)), ?_, ?_⟩
        · intro hEq
          have : Sum.inr j ∈ prefR a b s := hEq ▸ rfl
          rcases this with ⟨j', hj', heq⟩
          have hj'_lt : j'.1 < s := hj'
          have := congrArg Fin.val (Sum.inr.inj heq); omega
        · intro hEq
          have := congrArg Fin.val (Sum.inr.inj (Set.singleton_eq_singleton_iff.mp hEq))
          dsimp [js] at this; omega
    · rintro (rfl | ⟨rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩, hne1, hne2⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact (hne1 rfl).elim
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
      · have hjs : j ≠ js := fun h ↦ hne2 (by subst h; rfl)
        exact Or.inr (Or.inr (Or.inr ⟨j, by
          have : j.1 ≠ s := fun h ↦ hjs (Fin.ext h); omega, rfl⟩))

/-- Unified prefix-contraction bound `HasBipTwwLe G 3` for any graph on `Fin a × Fin b` whose
adjacency satisfies `G.Adj i j → i.1 = j.1 ∨ i.1 = j.1 + 1 ∨ (i.1 = 0 ∧ j.1 + 1 = b)`. -/
private theorem hasBipTwwLe_of_banded_three {a b : ℕ} (hab : a = b ∨ a = b + 1)
    {G : ColoredBipartiteGraph (Fin a) (Fin b)}
    (hband : ∀ (i : Fin a) (j : Fin b),
      G.Adj i j → i.1 = j.1 ∨ i.1 = j.1 + 1 ∨ (i.1 = 0 ∧ j.1 + 1 = b)) :
    HasBipTwwLe G 3 := by
  by_cases ha : a = 0
  · subst ha; exact (hasBipTwwLe_of_isEmpty_left G).mono (Nat.zero_le 3)
  · by_cases hb : b = 0
    · subst hb; exact (hasBipTwwLe_of_isEmpty_right G).mono (Nat.zero_le 3)
    · have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      let rFn (t : ℕ) : ℕ := min (1 + (t + 1) / 2) a
      let sFn (t : ℕ) : ℕ := min (1 + t / 2) b
      let P : Fin (2 * b + 1) → Set (Set (Fin a ⊕ Fin b)) := fun t ↦
        prefPart a b (rFn t.1) (sFn t.1)
      refine ⟨2 * b, P, ?_, ?_, ?_, ?_, ?_⟩
      · simp [P, rFn, sFn, ha1, hb1, prefPart_one_one a b ha1 hb1]
      · have hr_end : rFn (2 * b) = a := by dsimp [rFn]; omega
        have hs_end : sFn (2 * b) = b := by dsimp [sFn]; omega
        simp [P, hr_end, hs_end, prefPart_end a b ha1 hb1]
      · intro t
        dsimp [P]
        by_cases heven : t.1 % 2 = 0
        · have hs_eq : sFn (t.1 + 1) = sFn t.1 := by dsimp [sFn]; omega
          rw [hs_eq]
          by_cases hrc : rFn t.1 < a
          · have hr_inc : rFn (t.1 + 1) = rFn t.1 + 1 := by dsimp [rFn] at hrc ⊢; omega
            rw [hr_inc]; right
            exact prefPart_step_left (by dsimp [rFn]; omega) hrc (by dsimp [sFn]; omega)
              (by dsimp [sFn]; omega)
          · have hr_eq : rFn (t.1 + 1) = rFn t.1 := by dsimp [rFn] at hrc ⊢; omega
            rw [hr_eq]; exact Or.inl rfl
        · have hr_eq : rFn (t.1 + 1) = rFn t.1 := by dsimp [rFn]; omega
          rw [hr_eq]
          by_cases hsc : sFn t.1 < b
          · have hs_inc : sFn (t.1 + 1) = sFn t.1 + 1 := by dsimp [sFn] at hsc ⊢; omega
            rw [hs_inc]; right
            exact prefPart_step_right (by dsimp [rFn]; omega) (by dsimp [rFn]; omega)
              (by dsimp [sFn]; omega) hsc
          · have hs_eq : sFn (t.1 + 1) = sFn t.1 := by dsimp [sFn] at hsc ⊢; omega
            rw [hs_eq]; exact Or.inl rfl
      · intro t A hA
        rcases hA with rfl | rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
        · exact Or.inl (by rintro _ ⟨i, _, rfl⟩; exact ⟨i, rfl⟩)
        · exact Or.inr (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)
        · exact Or.inl (by rintro _ rfl; exact ⟨i, rfl⟩)
        · exact Or.inr (by rintro _ rfl; exact ⟨j, rfl⟩)
      · intro t
        let r := rFn t.1
        let s := sFn t.1
        have hrs1 : s ≤ r := by dsimp [r, s, rFn, sFn]; omega
        have hrs2 : r ≤ s + 1 := by dsimp [r, s, rFn, sFn]; omega
        refine quotient_isRedDegBounded_of_exists_finset fun A hA ↦ ?_
        rcases hA with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · let S : Set (Set (Fin a ⊕ Fin b)) :=
            {prefR a b s} ∪
              {T | ∃ j : Fin b, j.1 = s ∧ T = {Sum.inr j}} ∪
              {T | ∃ j : Fin b, j.1 + 1 = b ∧ T = {Sum.inr j}}
          have hS1 : ({T : Set (Fin a ⊕ Fin b) | ∃ j : Fin b, j.1 = s ∧ T = {Sum.inr j}}).ncard ≤
              1 := Set.ncard_le_one_iff_subsingleton.mpr fun _ ⟨j₁, h1, h1'⟩ _ ⟨j₂, h2, h2'⟩ ↦ by
            rw [h1', h2', show j₁ = j₂ from Fin.ext (by omega)]
          have hS2 : ({T : Set (Fin a ⊕ Fin b) |
              ∃ j : Fin b, j.1 + 1 = b ∧ T = {Sum.inr j}}).ncard ≤ 1 :=
            Set.ncard_le_one_iff_subsingleton.mpr fun _ ⟨j₁, h1, h1'⟩ _ ⟨j₂, h2, h2'⟩ ↦ by
              rw [h1', h2', show j₁ = j₂ from Fin.ext (by omega)]
          have hScard : S.ncard ≤ 3 := by
            have h1 := Set.ncard_union_le
              ({prefR a b s} ∪
                {T : Set (Fin a ⊕ Fin b) | ∃ j : Fin b, j.1 = s ∧ T = {Sum.inr j}})
              {T : Set (Fin a ⊕ Fin b) | ∃ j : Fin b, j.1 + 1 = b ∧ T = {Sum.inr j}}
            have h2 := Set.ncard_union_le
              ({prefR a b s} : Set (Set (Fin a ⊕ Fin b)))
              {T : Set (Fin a ⊕ Fin b) | ∃ j : Fin b, j.1 = s ∧ T = {Sum.inr j}}
            rw [Set.ncard_singleton] at h2; dsimp only [S]; omega
          refine ⟨S, Set.toFinite S, hScard, fun B hB hredB ↦ ?_⟩
          rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hredB
          rcases hB with rfl | rfl | ⟨i', _, rfl⟩ | ⟨j', hj', rfl⟩
          · exact (hredB.1 rfl).elim
          · exact Or.inl (Or.inl rfl)
          · obtain ⟨_, ⟨_, ⟨i₁, _, rfl⟩, _, rfl, hadj⟩, _⟩ := hredB; exact False.elim hadj
          · obtain ⟨_, ⟨_, ⟨i₁, hi₁, rfl⟩, _, rfl, hadj⟩, _⟩ := hredB
            have hi₁_lt : i₁.1 < r := hi₁
            have hj'_ge : s ≤ j'.1 := hj'
            rcases hband i₁ j' hadj with heq | hsucc | ⟨_, hlast⟩
            · exact Or.inl (Or.inr ⟨j', by omega, rfl⟩)
            · omega
            · exact Or.inr ⟨j', hlast, rfl⟩
        · let S : Set (Set (Fin a ⊕ Fin b)) :=
            {prefL a b r} ∪ {T | ∃ i : Fin a, i.1 = r ∧ T = {Sum.inl i}}
          have hS1 : ({T : Set (Fin a ⊕ Fin b) | ∃ i : Fin a, i.1 = r ∧ T = {Sum.inl i}}).ncard ≤
              1 := Set.ncard_le_one_iff_subsingleton.mpr fun _ ⟨i₁, h1, h1'⟩ _ ⟨i₂, h2, h2'⟩ ↦ by
            rw [h1', h2', show i₁ = i₂ from Fin.ext (by omega)]
          have hScard : S.ncard ≤ 3 := by
            have h2 := Set.ncard_union_le
              ({prefL a b r} : Set (Set (Fin a ⊕ Fin b)))
              {T : Set (Fin a ⊕ Fin b) | ∃ i : Fin a, i.1 = r ∧ T = {Sum.inl i}}
            rw [Set.ncard_singleton] at h2; dsimp only [S]; omega
          refine ⟨S, Set.toFinite S, hScard, fun B hB hredB ↦ ?_⟩
          rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hredB
          rcases hB with rfl | rfl | ⟨i', hi', rfl⟩ | ⟨j', _, rfl⟩
          · exact Or.inl rfl
          · exact (hredB.1 rfl).elim
          · obtain ⟨_, ⟨_, ⟨j₁, hj₁, rfl⟩, _, rfl, hadj⟩, _⟩ := hredB
            have hj₁_lt : j₁.1 < s := hj₁
            have hi'_ge : r ≤ i'.1 := hi'
            rcases hband i' j₁ hadj with heq | hsucc | ⟨hi0, _⟩
            · omega
            · exact Or.inr ⟨i', by omega, rfl⟩
            · have : 1 ≤ r := by dsimp [r, rFn]; omega
              omega
          · obtain ⟨_, ⟨_, ⟨j₁, _, rfl⟩, _, rfl, hadj⟩, _⟩ := hredB; exact False.elim hadj
        · refine ⟨{prefR a b s}, Set.finite_singleton _, by simp, fun B hB hredB ↦ ?_⟩
          rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hredB
          rcases hB with rfl | rfl | ⟨i', _, rfl⟩ | ⟨j', _, rfl⟩
          · obtain ⟨_, ⟨_, rfl, _, ⟨_, _, rfl⟩, hadj⟩, _⟩ := hredB; exact False.elim hadj
          · rfl
          · obtain ⟨_, ⟨_, rfl, _, rfl, hadj⟩, _⟩ := hredB; exact False.elim hadj
          · obtain ⟨_, ⟨_, rfl, _, rfl, h1⟩, ⟨_, rfl, _, rfl, h2⟩⟩ := hredB; exact (h2 h1).elim
        · refine ⟨{prefL a b r}, Set.finite_singleton _, by simp, fun B hB hredB ↦ ?_⟩
          rw [_root_.SimpleGraph.quotientTrigraph_red_iff] at hredB
          rcases hB with rfl | rfl | ⟨i', _, rfl⟩ | ⟨j', _, rfl⟩
          · rfl
          · obtain ⟨_, ⟨_, rfl, _, ⟨_, _, rfl⟩, hadj⟩, _⟩ := hredB; exact False.elim hadj
          · obtain ⟨_, ⟨_, rfl, _, rfl, h1⟩, ⟨_, rfl, _, rfl, h2⟩⟩ := hredB; exact (h2 h1).elim
          · obtain ⟨_, ⟨_, rfl, _, rfl, hadj⟩, _⟩ := hredB; exact False.elim hadj

/-- Every finite bipartite path has pure bipartite twin-width at most `3`. -/
theorem hasBipTwwLe_bipPath_three {X Y : Type*} {a b : ℕ} (hab : a = b ∨ a = b + 1)
    {G : ColoredBipartiteGraph X Y} (eX : Fin a ≃ X) (eY : Fin b ≃ Y)
    (hrel : ∀ (i : Fin a) (j : Fin b), G.Adj (eX i) (eY j) ↔ i.1 = j.1 ∨ i.1 = j.1 + 1) :
    HasBipTwwLe G 3 := by
  let P0 : ColoredBipartiteGraph (Fin a) (Fin b) := ⟨{(i, j) | i.1 = j.1 ∨ i.1 = j.1 + 1}⟩
  have hP0 : HasBipTwwLe P0 3 := hasBipTwwLe_of_banded_three hab fun i j h ↦ by
    rcases h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  exact hP0.of_iso_equiv eX eY hrel

/-- Every even cycle $C_{2k}$ has pure bipartite twin-width at most `3`. -/
theorem hasBipTwwLe_evenCycle_three {X Y : Type*} {k : ℕ}
    {G : ColoredBipartiteGraph X Y} (eX : Fin k ≃ X) (eY : Fin k ≃ Y)
    (hrel : ∀ (i j : Fin k), G.Adj (eX i) (eY j) ↔ i.1 = j.1 ∨ i.1 = (j.1 + 1) % k) :
    HasBipTwwLe G 3 := by
  let C0 : ColoredBipartiteGraph (Fin k) (Fin k) := ⟨{(i, j) | i.1 = j.1 ∨ i.1 = (j.1 + 1) % k}⟩
  have hC0 : HasBipTwwLe C0 3 := hasBipTwwLe_of_banded_three (Or.inl rfl) fun i j h ↦ by
    rcases h with h1 | h2
    · exact Or.inl h1
    · by_cases hlt : j.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at h2; exact Or.inr (Or.inl h2)
      · have hlast : j.1 + 1 = k := by omega
        rw [hlast, Nat.mod_self] at h2
        exact Or.inr (Or.inr ⟨h2, hlast⟩)
  exact hC0.of_iso_equiv eX eY hrel

end PaperLib.SimpleGraph
