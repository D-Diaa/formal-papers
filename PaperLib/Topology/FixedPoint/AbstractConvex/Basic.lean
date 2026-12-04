module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Image
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Abstract Convex Spaces, Subspaces, Products, and Convex-Hull Instances

This module develops the foundational theory of Sehie Park's abstract convex spaces
$(X, D; \Gamma)$ together with $\Gamma$-convex hulls, relative and ambient $\Gamma$-convexity,
compactness, subspaces, arbitrary Cartesian products, domain pullbacks, canonical real vector-space
convex-hull instances, and concrete witnesses on $[0, 1]$, $\mathbb{R}$, and $[0, 2]^2$.
All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Topology.AbstractConvexSpace`: abstract convex spaces via nonempty-valued hulls on
  nonempty finite subsets.
- `PaperLib.Topology.AbstractConvexSpace.gamma`,
  `PaperLib.Topology.AbstractConvexSpace.gammaHull`: set-valued evaluation and the $\Gamma$-convex
  hull operator.
- `PaperLib.Topology.AbstractConvexSpace.IsGammaConvexRel`,
  `PaperLib.Topology.AbstractConvexSpace.IsGammaConvexOn`,
  `PaperLib.Topology.AbstractConvexSpace.IsGammaConvex`,
  `PaperLib.Topology.AbstractConvexSpace.IsCompact`: relative and intrinsic $\Gamma$-convexity
  and compactness.
- `PaperLib.Topology.AbstractConvexSpace.subspace`,
  `PaperLib.Topology.AbstractConvexSpace.subspaceUniv`,
  `PaperLib.Topology.AbstractConvexSpace.pi`,
  `PaperLib.Topology.AbstractConvexSpace.comapDom`: subspace restriction, ambient domain
  restriction, arbitrary Cartesian products, and domain pullbacks.
- `PaperLib.Topology.AbstractConvexSpace.ofConvex`,
  `PaperLib.Topology.AbstractConvexSpace.ofConvexSubset`: canonical real module and convex-subset
  abstract convex space instances.

## Main results

- `PaperLib.Topology.AbstractConvexSpace.ext_gamma`: extensionality on nonempty finite subsets.
- `PaperLib.Topology.AbstractConvexSpace.IsGammaConvexOn.sInter`,
  `PaperLib.Topology.AbstractConvexSpace.IsGammaConvex.sInter`: closure of $\Gamma$-convex sets
  under arbitrary intersections.
- `PaperLib.Topology.AbstractConvexSpace.IsCompact.pi`,
  `PaperLib.Topology.AbstractConvexSpace.IsGammaConvex.univ_pi`: product stability of compactness
  and $\Gamma$-convexity.
- `PaperLib.Topology.AbstractConvexSpace.isGammaConvex_ofConvex_iff`,
  `PaperLib.Topology.AbstractConvexSpace.isGammaConvex_ofConvexSubset_iff`: equivalence between
  $\Gamma$-convexity and real convexity on real vector spaces and their convex subsets.
- `PaperLib.Topology.AbstractConvexSpace.isCompact_ofConvexSubset_Icc_zero_one`,
  `PaperLib.Topology.AbstractConvexSpace.not_isCompact_ofConvex_real`,
  `PaperLib.Topology.AbstractConvexSpace.exists_isGammaConvex_and_not_isGammaConvex_real`,
  `PaperLib.Topology.AbstractConvexSpace.isCompact_pi_Icc_zero_two`,
  `PaperLib.Topology.AbstractConvexSpace.not_isGammaConvex_diag_pi_Icc_zero_two`: concrete
  compactness and separation witnesses on $[0, 1]$, $\mathbb{R}$, and $[0, 2]^2$.

## References

- Sehie Park, *Elements of the KKM theory on abstract convex spaces*, J. Korean Math. Soc.
  45 (2008), no. 1, 1–27, doi:10.4134/jkms.2008.45.1.001.
- Sehie Park, *The KKM principle in abstract convex spaces: Equivalent formulations and
  applications*, Nonlinear Analysis (2010), doi:10.1016/j.na.2010.04.029.
- Andrzej Granas and James Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, New York, 2003, doi:10.1007/978-0-387-21593-8.
- Ivan Singer, *Abstract Convex Analysis*, Wiley, 1997.

## Tags

abstract convex space, KKM theory, convexity, fixed point theory, product space
-/

public section

namespace PaperLib.Topology

open Set

/-- An *abstract convex space* $(X, D; \Gamma)$ equips a carrier $X$ and a domain type $D$ with a
nonempty-valued hull operation $\Gamma_A \subseteq X$ indexed by nonempty finite subsets
$A \subseteq D$. -/
@[ext]
structure AbstractConvexSpace (X D : Type*) where
  /-- The nonempty-valued abstract convex-hull operator on nonempty finite subsets of `D`. -/
  hull : {A : Finset D // A.Nonempty} → {s : Set X // s.Nonempty}

namespace AbstractConvexSpace

/-! ### Hull Operation and Basic API -/

section Basic

variable {X D : Type*}

/-- The set-valued evaluation $\Gamma_A \subseteq X$ of an abstract convex space on any finite
subset $A \subseteq D$, returning $\emptyset$ when $A = \emptyset$. -/
def gamma (S : AbstractConvexSpace X D) (A : Finset D) : Set X :=
  if hA : A.Nonempty then (S.hull ⟨A, hA⟩).1 else ∅

/-- Definitional unfolding of `AbstractConvexSpace.gamma`. -/
lemma gamma_def (S : AbstractConvexSpace X D) (A : Finset D) :
    S.gamma A = if hA : A.Nonempty then (S.hull ⟨A, hA⟩).1 else ∅ := by
  rw [gamma]

/-- Evaluation of `AbstractConvexSpace.gamma` on the empty finite set yields $\emptyset$. -/
@[simp, grind =]
lemma gamma_empty (S : AbstractConvexSpace X D) : S.gamma ∅ = ∅ := by
  simp [gamma_def]

/-- Evaluation of `AbstractConvexSpace.gamma` on a nonempty finite set recovers the underlying
hull set. -/
lemma gamma_of_nonempty (S : AbstractConvexSpace X D) {A : Finset D} (hA : A.Nonempty) :
    S.gamma A = (S.hull ⟨A, hA⟩).1 := by
  simp [gamma_def, hA]

/-- For every nonempty finite subset $A \subseteq D$, `S.gamma A` is nonempty. -/
lemma gamma_nonempty (S : AbstractConvexSpace X D) {A : Finset D} (hA : A.Nonempty) :
    (S.gamma A).Nonempty := by
  rw [S.gamma_of_nonempty hA]
  exact (S.hull ⟨A, hA⟩).2

/-- Two abstract convex spaces with the same carrier and domain types are equal whenever they agree
on all nonempty finite subsets of the domain. -/
theorem ext_gamma {S₁ S₂ : AbstractConvexSpace X D}
    (h : ∀ A : Finset D, A.Nonempty → S₁.gamma A = S₂.gamma A) : S₁ = S₂ := by
  apply AbstractConvexSpace.ext
  funext ⟨A, hA⟩
  apply Subtype.ext
  exact (S₁.gamma_of_nonempty hA).symm.trans ((h A hA).trans (S₂.gamma_of_nonempty hA))

/-- The $\Gamma$-convex hull $\mathrm{co}_\Gamma D' = \bigcup \{\Gamma_A : A \in \mathcal{F}(D')\}$
of a subset $D' \subseteq D$. -/
def gammaHull (S : AbstractConvexSpace X D) (D' : Set D) : Set X :=
  ⋃ (A : Finset D) (_ : (A : Set D) ⊆ D') (_ : A.Nonempty), S.gamma A

/-- Definitional unfolding of `AbstractConvexSpace.gammaHull`. -/
lemma gammaHull_def (S : AbstractConvexSpace X D) (D' : Set D) :
    S.gammaHull D' = ⋃ (A : Finset D) (_ : (A : Set D) ⊆ D') (_ : A.Nonempty), S.gamma A := by
  rw [gammaHull]

/-- Membership characterization for `AbstractConvexSpace.gammaHull`. -/
@[grind =]
lemma mem_gammaHull_iff {S : AbstractConvexSpace X D} {D' : Set D} {x : X} :
    x ∈ S.gammaHull D' ↔ ∃ A : Finset D, (A : Set D) ⊆ D' ∧ A.Nonempty ∧ x ∈ S.gamma A := by
  simp only [gammaHull_def, Set.mem_iUnion, exists_prop]

/-- The $\Gamma$-convex hull of the empty set is empty. -/
@[simp, grind =]
lemma gammaHull_empty (S : AbstractConvexSpace X D) : S.gammaHull ∅ = ∅ := by
  ext x
  simp [mem_gammaHull_iff, Finset.coe_eq_empty]

/-- Monotonicity of `AbstractConvexSpace.gammaHull` with respect to domain inclusion. -/
lemma gammaHull_mono {S : AbstractConvexSpace X D} {D₁ D₂ : Set D} (hD : D₁ ⊆ D₂) :
    S.gammaHull D₁ ⊆ S.gammaHull D₂ := by
  intro x hx
  rcases mem_gammaHull_iff.mp hx with ⟨A, hAD₁, hAne, hxA⟩
  exact mem_gammaHull_iff.mpr ⟨A, hAD₁.trans hD, hAne, hxA⟩

/-- Every finite subset $A \subseteq D'$ satisfies $\Gamma_A \subseteq \mathrm{co}_\Gamma D'$. -/
lemma gamma_subset_gammaHull {S : AbstractConvexSpace X D} {A : Finset D} {D' : Set D}
    (hAD : (A : Set D) ⊆ D') : S.gamma A ⊆ S.gammaHull D' := by
  intro x hx
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp at hx
  · exact mem_gammaHull_iff.mpr ⟨A, hAD, hAne, hx⟩

/-- The $\Gamma$-convex hull of any nonempty subset of $D$ is nonempty. -/
lemma gammaHull_nonempty {S : AbstractConvexSpace X D} {D' : Set D} (hD' : D'.Nonempty) :
    (S.gammaHull D').Nonempty := by
  rcases hD' with ⟨d, hd⟩
  have hsub : (({d} : Finset D) : Set D) ⊆ D' := by
    intro y hy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy
    exact hy ▸ hd
  exact (S.gamma_nonempty (Finset.singleton_nonempty d)).mono (S.gamma_subset_gammaHull hsub)

end Basic

/-! ### $\Gamma$-Convexity and Compactness -/

section Convexity

variable {X D : Type*}

/-- A subset $Y \subseteq X$ is *$\Gamma$-convex relative to $D' \subseteq D$* when $D'$ and $Y$
are nonempty and $\mathrm{co}_\Gamma D' \subseteq Y$. -/
def IsGammaConvexRel (S : AbstractConvexSpace X D) (Y : Set X) (D' : Set D) : Prop :=
  D'.Nonempty ∧ Y.Nonempty ∧ S.gammaHull D' ⊆ Y

/-- Definitional unfolding of `AbstractConvexSpace.IsGammaConvexRel`. -/
lemma isGammaConvexRel_def (S : AbstractConvexSpace X D) (Y : Set X) (D' : Set D) :
    S.IsGammaConvexRel Y D' = (D'.Nonempty ∧ Y.Nonempty ∧ S.gammaHull D' ⊆ Y) := by
  rw [IsGammaConvexRel]

/-- Unfolding equivalence for `AbstractConvexSpace.IsGammaConvexRel`. -/
@[grind =]
lemma isGammaConvexRel_iff {S : AbstractConvexSpace X D} {Y : Set X} {D' : Set D} :
    S.IsGammaConvexRel Y D' ↔ D'.Nonempty ∧ Y.Nonempty ∧ S.gammaHull D' ⊆ Y := Iff.rfl

/-- If $D'$ is nonempty and $\mathrm{co}_\Gamma D' \subseteq Y$, then $Y$ is automatically
nonempty and hence $\Gamma$-convex relative to $D'$. -/
lemma isGammaConvexRel_of_subset {S : AbstractConvexSpace X D} {Y : Set X} {D' : Set D}
    (hD' : D'.Nonempty) (hsub : S.gammaHull D' ⊆ Y) : S.IsGammaConvexRel Y D' :=
  ⟨hD', (S.gammaHull_nonempty hD').mono hsub, hsub⟩

/-- Finite-subset characterization of relative $\Gamma$-convexity. -/
lemma isGammaConvexRel_iff_forall_finset {S : AbstractConvexSpace X D} {Y : Set X} {D' : Set D} :
    S.IsGammaConvexRel Y D' ↔
      D'.Nonempty ∧ Y.Nonempty ∧
        ∀ A : Finset D, (A : Set D) ⊆ D' → A.Nonempty → S.gamma A ⊆ Y := by
  refine ⟨fun ⟨hD', hY, hsub⟩ ↦ ⟨hD', hY, fun A hA _ ↦ (S.gamma_subset_gammaHull hA).trans hsub⟩,
    fun ⟨hD', hY, hfor⟩ ↦ ⟨hD', hY, fun x hx ↦ ?_⟩⟩
  rcases mem_gammaHull_iff.mp hx with ⟨A, hA, hAne, hxA⟩
  exact hfor A hA hAne hxA

/-- Relative $\Gamma$-convexity of $Y$ with respect to $D'$ implies $\Gamma_A \subseteq Y$ for
every finite subset $A \subseteq D'$. -/
lemma IsGammaConvexRel.gamma_subset {S : AbstractConvexSpace X D} {Y : Set X} {D' : Set D}
    (hY : S.IsGammaConvexRel Y D') {A : Finset D} (hA : (A : Set D) ⊆ D') : S.gamma A ⊆ Y :=
  (S.gamma_subset_gammaHull hA).trans hY.2.2

/-- A subset $Y \subseteq X$ is *$\Gamma$-convex along $\iota : D \to X$* if
$\mathrm{co}_\Gamma(\iota^{-1}(Y)) \subseteq Y$. -/
def IsGammaConvexOn (S : AbstractConvexSpace X D) (ι : D → X) (Y : Set X) : Prop :=
  S.gammaHull (ι ⁻¹' Y) ⊆ Y

/-- Definitional unfolding of `AbstractConvexSpace.IsGammaConvexOn`. -/
lemma isGammaConvexOn_def (S : AbstractConvexSpace X D) (ι : D → X) (Y : Set X) :
    S.IsGammaConvexOn ι Y = (S.gammaHull (ι ⁻¹' Y) ⊆ Y) := by
  rw [IsGammaConvexOn]

/-- Unfolding equivalence for `AbstractConvexSpace.IsGammaConvexOn`. -/
@[simp, grind =]
lemma isGammaConvexOn_iff {S : AbstractConvexSpace X D} {ι : D → X} {Y : Set X} :
    S.IsGammaConvexOn ι Y ↔ S.gammaHull (ι ⁻¹' Y) ⊆ Y := Iff.rfl

/-- Finite-subset characterization of `AbstractConvexSpace.IsGammaConvexOn`. -/
lemma isGammaConvexOn_iff_forall_finset {S : AbstractConvexSpace X D} {ι : D → X} {Y : Set X} :
    S.IsGammaConvexOn ι Y ↔
      ∀ A : Finset D, (A : Set D) ⊆ ι ⁻¹' Y → A.Nonempty → S.gamma A ⊆ Y := by
  refine ⟨fun h A hA _ ↦ (S.gamma_subset_gammaHull hA).trans h, fun h x hx ↦ ?_⟩
  rcases mem_gammaHull_iff.mp hx with ⟨A, hA, hAne, hxA⟩
  exact h A hA hAne hxA

/-- Binary intersection preserves `AbstractConvexSpace.IsGammaConvexOn`. -/
lemma IsGammaConvexOn.inter {S : AbstractConvexSpace X D} {ι : D → X} {Y₁ Y₂ : Set X}
    (h₁ : S.IsGammaConvexOn ι Y₁) (h₂ : S.IsGammaConvexOn ι Y₂) :
    S.IsGammaConvexOn ι (Y₁ ∩ Y₂) := by
  rw [isGammaConvexOn_iff] at h₁ h₂ ⊢
  exact Set.subset_inter
    ((S.gammaHull_mono (Set.preimage_mono Set.inter_subset_left)).trans h₁)
    ((S.gammaHull_mono (Set.preimage_mono Set.inter_subset_right)).trans h₂)

/-- Arbitrary set-family intersections preserve `AbstractConvexSpace.IsGammaConvexOn`. -/
lemma IsGammaConvexOn.sInter {S : AbstractConvexSpace X D} {ι : D → X} {𝒞 : Set (Set X)}
    (h : ∀ Y ∈ 𝒞, S.IsGammaConvexOn ι Y) : S.IsGammaConvexOn ι (⋂₀ 𝒞) := by
  rw [isGammaConvexOn_iff]
  intro x hx Y hY
  exact (h Y hY) (S.gammaHull_mono (Set.preimage_mono (Set.sInter_subset_of_mem hY)) hx)

/-- Arbitrary indexed intersections preserve `AbstractConvexSpace.IsGammaConvexOn`. -/
lemma IsGammaConvexOn.iInter {S : AbstractConvexSpace X D} {ι : D → X} {κ : Type*}
    {Y : κ → Set X} (h : ∀ k, S.IsGammaConvexOn ι (Y k)) : S.IsGammaConvexOn ι (⋂ k, Y k) := by
  rw [isGammaConvexOn_iff]
  intro x hx
  refine Set.mem_iInter.mpr fun k ↦ ?_
  exact (h k) (S.gammaHull_mono (Set.preimage_mono (Set.iInter_subset Y k)) hx)

/-- When $D = X$, a subset $Y \subseteq X$ is *$\Gamma$-convex* if
$\mathrm{co}_\Gamma Y \subseteq Y$. -/
abbrev IsGammaConvex (S : AbstractConvexSpace X X) (Y : Set X) : Prop :=
  S.IsGammaConvexOn id Y

/-- Definitional unfolding of `AbstractConvexSpace.IsGammaConvex`. -/
lemma isGammaConvex_def (S : AbstractConvexSpace X X) (Y : Set X) :
    S.IsGammaConvex Y = (S.gammaHull Y ⊆ Y) := by
  rw [IsGammaConvex, isGammaConvexOn_def]
  rfl

/-- Unfolding equivalence for `AbstractConvexSpace.IsGammaConvex`. -/
@[grind =]
lemma isGammaConvex_iff {S : AbstractConvexSpace X X} {Y : Set X} :
    S.IsGammaConvex Y ↔ S.gammaHull Y ⊆ Y := Iff.rfl

/-- Finite-subset characterization of `AbstractConvexSpace.IsGammaConvex`. -/
lemma isGammaConvex_iff_forall_finset {S : AbstractConvexSpace X X} {Y : Set X} :
    S.IsGammaConvex Y ↔
      ∀ A : Finset X, (A : Set X) ⊆ Y → A.Nonempty → S.gamma A ⊆ Y :=
  isGammaConvexOn_iff_forall_finset

/-- The empty subset of $X$ is always $\Gamma$-convex. -/
lemma isGammaConvex_empty (S : AbstractConvexSpace X X) : S.IsGammaConvex ∅ := by
  simp

/-- The whole space $X$ is always $\Gamma$-convex. -/
lemma isGammaConvex_univ (S : AbstractConvexSpace X X) : S.IsGammaConvex Set.univ := by
  simp

/-- Binary intersections of $\Gamma$-convex subsets are $\Gamma$-convex. -/
lemma IsGammaConvex.inter {S : AbstractConvexSpace X X} {Y₁ Y₂ : Set X}
    (h₁ : S.IsGammaConvex Y₁) (h₂ : S.IsGammaConvex Y₂) : S.IsGammaConvex (Y₁ ∩ Y₂) :=
  IsGammaConvexOn.inter h₁ h₂

/-- Arbitrary set-family intersections of $\Gamma$-convex subsets are $\Gamma$-convex. -/
lemma IsGammaConvex.sInter {S : AbstractConvexSpace X X} {𝒞 : Set (Set X)}
    (h : ∀ Y ∈ 𝒞, S.IsGammaConvex Y) : S.IsGammaConvex (⋂₀ 𝒞) :=
  IsGammaConvexOn.sInter h

/-- Arbitrary indexed intersections of $\Gamma$-convex subsets are $\Gamma$-convex. -/
lemma IsGammaConvex.iInter {S : AbstractConvexSpace X X} {κ : Type*} {Y : κ → Set X}
    (h : ∀ k, S.IsGammaConvex (Y k)) : S.IsGammaConvex (⋂ k, Y k) :=
  IsGammaConvexOn.iInter h

/-- An abstract convex space $(X, D; \Gamma)$ is *compact* when its underlying topological space
$X$ is compact (`CompactSpace X`). -/
def IsCompact (_S : AbstractConvexSpace X D) [TopologicalSpace X] : Prop :=
  CompactSpace X

/-- Definitional unfolding of `AbstractConvexSpace.IsCompact`. -/
lemma isCompact_def (S : AbstractConvexSpace X D) [TopologicalSpace X] :
    S.IsCompact = CompactSpace X := by
  rw [IsCompact]

/-- Compactness of an abstract convex space is equivalent to `CompactSpace X`. -/
@[simp, grind =]
lemma isCompact_iff {S : AbstractConvexSpace X D} [TopologicalSpace X] :
    S.IsCompact ↔ CompactSpace X := Iff.rfl

end Convexity

/-! ### Subspaces, Products, and Domain Pullbacks -/

section SubspaceAndProduct

variable {X D : Type*}

/-- Subspace of $(X, D; \Gamma)$ on a $\Gamma$-convex subset $Y \subseteq X$ relative to a
nonempty domain subset $D' \subseteq D$. -/
def subspace (S : AbstractConvexSpace X D) {Y : Set X} {D' : Set D}
    (hY : S.IsGammaConvexRel Y D') : AbstractConvexSpace Y D' where
  hull A := by
    let A' : Finset D := A.1.map (Function.Embedding.subtype _)
    have hA'ne : A'.Nonempty := A.2.map
    have hA'sub : (A' : Set D) ⊆ D' := by
      intro d hd
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hd) with ⟨w, _, rfl⟩
      exact w.2
    have hsub : S.gamma A' ⊆ Y := hY.gamma_subset hA'sub
    refine ⟨Subtype.val ⁻¹' (S.gamma A'), ?_⟩
    rcases S.gamma_nonempty hA'ne with ⟨x, hx⟩
    exact ⟨⟨x, hsub hx⟩, hx⟩

/-- Ambient specialization $(X, D'; \Gamma')$ restricting the domain of $(X, D; \Gamma)$ to any
subset $D' \subseteq D$. -/
def subspaceUniv (S : AbstractConvexSpace X D) (D' : Set D) : AbstractConvexSpace X D' where
  hull A := S.hull ⟨A.1.map (Function.Embedding.subtype _), A.2.map⟩

/-- Characterization of `gamma` on a subspace $(Y, D'; \Gamma')$. -/
@[simp, grind =]
lemma gamma_subspace (S : AbstractConvexSpace X D) {Y : Set X} {D' : Set D}
    (hY : S.IsGammaConvexRel Y D') (A : Finset D') :
    (S.subspace hY).gamma A = Subtype.val ⁻¹' S.gamma (A.map (Function.Embedding.subtype _)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · simp [gamma_of_nonempty, subspace, hA]

/-- Characterization of `gamma` on an ambient domain restriction $(X, D'; \Gamma')$. -/
@[simp, grind =]
lemma gamma_subspaceUniv (S : AbstractConvexSpace X D) (D' : Set D) (A : Finset D') :
    (S.subspaceUniv D').gamma A = S.gamma (A.map (Function.Embedding.subtype _)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · simp [gamma_of_nonempty, subspaceUniv, hA, hA.map]

/-- Pushing forward `(S.subspace hY).gamma A` along the subtype inclusion recovers
`S.gamma (A.map (Function.Embedding.subtype _))`. -/
lemma image_val_gamma_subspace (S : AbstractConvexSpace X D) {Y : Set X} {D' : Set D}
    (hY : S.IsGammaConvexRel Y D') (A : Finset D') :
    Subtype.val '' (S.subspace hY).gamma A = S.gamma (A.map (Function.Embedding.subtype _)) := by
  rw [gamma_subspace, Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype,
    Set.ofPred_mem_eq]
  refine Set.inter_eq_left.mpr (hY.gamma_subset fun d hd ↦ ?_)
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hd) with ⟨w, _, rfl⟩
  exact w.2

/-- Arbitrary Cartesian product of a family of abstract convex spaces
$(X_i, D_i; \Gamma_i)_{i \in I}$ with $\Gamma(A) = \prod_{i \in I} \Gamma_i(\pi_i(A))$. -/
noncomputable def pi {I : Type*} (X D : I → Type*)
    (S : ∀ i, AbstractConvexSpace (X i) (D i)) :
    AbstractConvexSpace (∀ i, X i) (∀ i, D i) where
  hull A := by
    classical
    have hne : ∀ i, ((S i).gamma (A.1.image fun d ↦ d i)).Nonempty := fun i ↦
      (S i).gamma_nonempty (A.2.image _)
    refine ⟨Set.univ.pi fun i ↦ (S i).gamma (A.1.image fun d ↦ d i), ?_⟩
    exact ⟨fun i ↦ (hne i).some, fun i _ ↦ (hne i).some_mem⟩

/-- Evaluation of `gamma` on a product abstract convex space for any nonempty finite subset
$A \subseteq \prod_{i \in I} D_i$. -/
@[simp, grind =]
lemma gamma_pi_of_nonempty {I : Type*} {X D : I → Type*}
    (S : ∀ i, AbstractConvexSpace (X i) (D i)) [∀ i, DecidableEq (D i)]
    {A : Finset (∀ i, D i)} (hA : A.Nonempty) :
    (pi X D S).gamma A = Set.univ.pi fun i ↦ (S i).gamma (A.image fun d ↦ d i) := by
  rw [gamma_of_nonempty _ hA]
  dsimp only [pi]
  refine Set.pi_congr rfl fun i _ ↦ ?_
  have himg :
      @Finset.image (∀ j, D j) (D i) (Classical.decEq (D i)) (fun d ↦ d i) A =
        A.image fun d ↦ d i := by
    ext d
    simp
  exact congrArg (S i).gamma himg

/-- Membership characterization for `gamma` on a product abstract convex space. -/
@[grind =]
lemma mem_gamma_pi_iff {I : Type*} {X D : I → Type*}
    (S : ∀ i, AbstractConvexSpace (X i) (D i)) [∀ i, DecidableEq (D i)]
    {A : Finset (∀ i, D i)} {x : ∀ i, X i} :
    x ∈ (pi X D S).gamma A ↔
      A.Nonempty ∧ ∀ i, x i ∈ (S i).gamma (A.image fun d ↦ d i) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · simp [gamma_pi_of_nonempty S hA, hA]

/-- Pullback of an abstract convex space $(X, D; \Gamma)$ along a domain map $\varphi : D' \to D$,
defined by $(\varphi^* \Gamma)(A) = \Gamma(\varphi(A))$. -/
noncomputable def comapDom (S : AbstractConvexSpace X D) {D' : Type*} (φ : D' → D) :
    AbstractConvexSpace X D' where
  hull A := by
    classical
    exact S.hull ⟨A.1.image φ, A.2.image φ⟩

/-- Evaluation of `gamma` on a domain pullback `AbstractConvexSpace.comapDom`. -/
@[simp, grind =]
lemma gamma_comapDom [DecidableEq D] (S : AbstractConvexSpace X D) {D' : Type*} (φ : D' → D)
    (A : Finset D') : (S.comapDom φ).gamma A = S.gamma (A.image φ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rw [gamma_of_nonempty _ hA, gamma_of_nonempty _ (hA.image φ)]
    dsimp only [comapDom]
    have himg : @Finset.image D' D (Classical.decEq D) φ A = A.image φ := by
      ext d
      simp
    simp only [himg]

/-- If every factor abstract convex space is compact, then their arbitrary Cartesian product is
compact. -/
theorem IsCompact.pi {I : Type*} {X D : I → Type*}
    {S : ∀ i, AbstractConvexSpace (X i) (D i)} [∀ i, TopologicalSpace (X i)]
    (hS : ∀ i, (S i).IsCompact) : (pi X D S).IsCompact := by
  have : ∀ i, CompactSpace (X i) := fun i ↦ (isCompact_iff).mp (hS i)
  rw [isCompact_iff]
  exact Pi.compactSpace

/-- Arbitrary Cartesian products of $\Gamma$-convex subsets are $\Gamma$-convex in the product
abstract convex space. -/
theorem IsGammaConvex.univ_pi {I : Type*} {X : I → Type*}
    {S : ∀ i, AbstractConvexSpace (X i) (X i)} {Y : ∀ i, Set (X i)}
    (hY : ∀ i, (S i).IsGammaConvex (Y i)) :
    (pi X X S).IsGammaConvex (Set.univ.pi Y) := by
  classical
  rw [isGammaConvex_iff_forall_finset]
  intro A hA hAne x hx
  rw [mem_gamma_pi_iff] at hx
  intro i _
  have hAi : (A.image (fun d ↦ d i) : Set (X i)) ⊆ Y i := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨d, hdA, rfl⟩
    exact hA hdA i (Set.mem_univ i)
  exact (isGammaConvex_iff_forall_finset.mp (hY i)) _ hAi (hAne.image _) (hx.2 i)

end SubspaceAndProduct

/-! ### Real Vector Space Convex-Hull Instances -/

section ConvexHullInstances

/-- The canonical abstract convex space `(E, E; convexHull ℝ)` on any real module `E`. -/
def ofConvex (E : Type*) [AddCommGroup E] [Module ℝ E] : AbstractConvexSpace E E where
  hull A := ⟨convexHull ℝ (A.1 : Set E), (Finset.coe_nonempty.mpr A.2).mono (subset_convexHull ℝ _)⟩

/-- Evaluation of `gamma` in `AbstractConvexSpace.ofConvex` recovers `convexHull ℝ`. -/
@[simp, grind =]
lemma gamma_ofConvex {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Finset E) :
    (ofConvex E).gamma A = convexHull ℝ (A : Set E) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · simp [gamma_of_nonempty, ofConvex, hA]

/-- The $\Gamma$-convex hull in `AbstractConvexSpace.ofConvex` coincides with `convexHull ℝ`. -/
lemma gammaHull_ofConvex {E : Type*} [AddCommGroup E] [Module ℝ E] (D' : Set E) :
    (ofConvex E).gammaHull D' = convexHull ℝ D' := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min (fun x hx ↦ ?_) ?_)
  · rcases mem_gammaHull_iff.mp hx with ⟨A, hA, _, hxA⟩
    rw [gamma_ofConvex] at hxA
    exact convexHull_mono hA hxA
  · refine mem_gammaHull_iff.mpr ⟨{x}, by simpa using hx, Finset.singleton_nonempty x, ?_⟩
    rw [gamma_ofConvex]
    exact subset_convexHull ℝ _ (by simp)
  · intro x hx y hy a b ha hb hab
    rcases mem_gammaHull_iff.mp hx with ⟨A, hA, hAne, hxA⟩
    rcases mem_gammaHull_iff.mp hy with ⟨B, hB, _, hyB⟩
    rw [gamma_ofConvex] at hxA hyB
    have hCAB : (A : Set E) ⊆ ((A ∪ B : Finset E) : Set E) :=
      Finset.coe_subset.mpr Finset.subset_union_left
    have hCBA : (B : Set E) ⊆ ((A ∪ B : Finset E) : Set E) :=
      Finset.coe_subset.mpr Finset.subset_union_right
    refine mem_gammaHull_iff.mpr ⟨A ∪ B, ?_, hAne.mono Finset.subset_union_left, ?_⟩
    · simp [Finset.coe_union, Set.union_subset hA hB]
    · rw [gamma_ofConvex]
      exact (convex_convexHull ℝ _) (convexHull_mono hCAB hxA) (convexHull_mono hCBA hyB) ha hb hab

/-- A subset of a real module `E` is $\Gamma$-convex for `AbstractConvexSpace.ofConvex E` if and
only if it is convex over `ℝ`. -/
lemma isGammaConvex_ofConvex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (Y : Set E) :
    (ofConvex E).IsGammaConvex Y ↔ Convex ℝ Y := by
  rw [isGammaConvex_iff, gammaHull_ofConvex]
  refine ⟨fun h ↦ ?_, fun h ↦ convexHull_min Subset.rfl h⟩
  rw [← Set.Subset.antisymm h (subset_convexHull ℝ Y)]
  exact convex_convexHull ℝ Y

/-- The canonical abstract convex space `(K, K; convexHull ℝ)` on any convex subset `K` of a real
module `E`. -/
def ofConvexSubset {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} (hK : Convex ℝ K) :
    AbstractConvexSpace K K where
  hull A := by
    let A' : Finset E := A.1.map (Function.Embedding.subtype _)
    have hsub : (A' : Set E) ⊆ K := by
      intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
      exact y.2
    have hhull : convexHull ℝ (A' : Set E) ⊆ K := convexHull_min hsub hK
    refine ⟨Subtype.val ⁻¹' convexHull ℝ (A' : Set E), ?_⟩
    rcases A.2 with ⟨x, hx⟩
    have hx' : x.1 ∈ convexHull ℝ (A' : Set E) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
    exact ⟨⟨x.1, hhull hx'⟩, hx'⟩

/-- Evaluation of `gamma` in `AbstractConvexSpace.ofConvexSubset` recovers the preimage of
`convexHull ℝ`. -/
@[simp, grind =]
lemma gamma_ofConvexSubset {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) (A : Finset K) :
    (ofConvexSubset hK).gamma A = Subtype.val ⁻¹' convexHull ℝ (Subtype.val '' (A : Set K)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · simp [gamma_of_nonempty, ofConvexSubset, hA, Finset.coe_map]

/-- A subset `Y` of a convex set `K` is $\Gamma$-convex for `AbstractConvexSpace.ofConvexSubset hK`
if and only if its image in `E` is convex over `ℝ`. -/
lemma isGammaConvex_ofConvexSubset_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) (Y : Set K) :
    (ofConvexSubset hK).IsGammaConvex Y ↔ Convex ℝ (Subtype.val '' Y) := by
  classical
  rw [isGammaConvex_iff_forall_finset]
  constructor
  · intro h u hu v hv a b ha hb hab
    rcases hu with ⟨x, hxY, rfl⟩
    rcases hv with ⟨y, hyY, rfl⟩
    let A : Finset K := {x, y}
    have hAY : (A : Set K) ⊆ Y := by
      intro z hz
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    have hAne : A.Nonempty := Finset.insert_nonempty x {y}
    have hzK : a • x.1 + b • y.1 ∈ K := hK x.2 y.2 ha hb hab
    have hzx : x.1 ∈ Subtype.val '' (A : Set K) := ⟨x, by simp [A], rfl⟩
    have hzy : y.1 ∈ Subtype.val '' (A : Set K) := ⟨y, by simp [A], rfl⟩
    have hzhull : a • x.1 + b • y.1 ∈ convexHull ℝ (Subtype.val '' (A : Set K)) :=
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ hzx) (subset_convexHull ℝ _ hzy) ha hb hab
    have hzmem : (⟨a • x.1 + b • y.1, hzK⟩ : K) ∈ (ofConvexSubset hK).gamma A := by
      rw [gamma_ofConvexSubset]
      exact hzhull
    exact ⟨⟨a • x.1 + b • y.1, hzK⟩, h A hAY hAne hzmem, rfl⟩
  · intro hconv A hAY _ z hz
    rw [gamma_ofConvexSubset] at hz
    have hsub : Subtype.val '' (A : Set K) ⊆ Subtype.val '' Y := Set.image_mono hAY
    rcases convexHull_min hsub hconv hz with ⟨y, hyY, hyz⟩
    exact Subtype.val_injective hyz ▸ hyY

end ConvexHullInstances

/-! ### Concrete Witnesses -/

section Witnesses

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ equipped with its canonical convex-hull
structure is a compact abstract convex space. -/
theorem isCompact_ofConvexSubset_Icc_zero_one :
    (ofConvexSubset (convex_Icc (0 : ℝ) 1)).IsCompact := by
  rw [isCompact_iff]
  exact isCompact_iff_compactSpace.mp isCompact_Icc

/-- The real line $\mathbb{R}$ with its canonical convex-hull structure is not compact. -/
theorem not_isCompact_ofConvex_real : ¬ (ofConvex ℝ).IsCompact := by
  rw [isCompact_iff]
  intro hcomp
  exact NoncompactSpace.noncompact_univ (@isCompact_univ ℝ _ hcomp)

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ is $\Gamma$-convex in `ofConvex ℝ`. -/
theorem isGammaConvex_Icc_zero_one_real :
    (ofConvex ℝ).IsGammaConvex (Set.Icc (0 : ℝ) 1) :=
  (isGammaConvex_ofConvex_iff (Set.Icc (0 : ℝ) 1)).mpr (convex_Icc 0 1)

/-- The two-point set $\{0, 1\} \subseteq \mathbb{R}$ is not $\Gamma$-convex in `ofConvex ℝ`. -/
theorem not_isGammaConvex_pair_zero_one_real :
    ¬ (ofConvex ℝ).IsGammaConvex ({0, 1} : Set ℝ) := by
  intro h
  have hconv : Convex ℝ ({0, 1} : Set ℝ) := (isGammaConvex_ofConvex_iff _).mp h
  have hmid : ((1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ)) ∈ ({0, 1} : Set ℝ) :=
    hconv (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hmid

/-- Separating witness in $\mathbb{R}$: $[0, 1]$ is $\Gamma$-convex in `ofConvex ℝ` whereas
$\{0, 1\}$ is not. -/
theorem exists_isGammaConvex_and_not_isGammaConvex_real :
    (ofConvex ℝ).IsGammaConvex (Set.Icc (0 : ℝ) 1) ∧
      ¬ (ofConvex ℝ).IsGammaConvex ({0, 1} : Set ℝ) :=
  ⟨isGammaConvex_Icc_zero_one_real, not_isGammaConvex_pair_zero_one_real⟩

/-- The product square $[0, 2]^2$ equipped with the product abstract convex structure from
`AbstractConvexSpace.pi` is compact. -/
theorem isCompact_pi_Icc_zero_two :
    (pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2) (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2)
      (fun _ ↦ ofConvexSubset (convex_Icc (0 : ℝ) 2))).IsCompact := by
  rw [isCompact_iff]
  have : CompactSpace (Set.Icc (0 : ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact Pi.compactSpace

/-- In the product abstract convex space $[0, 2]^2$, the vector-space-convex diagonal
$\{(t, t) : t \in [0, 2]\}$ is not $\Gamma_{\mathrm{prod}}$-convex. -/
theorem not_isGammaConvex_diag_pi_Icc_zero_two :
    ¬ (pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2) (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2)
        (fun _ ↦ ofConvexSubset (convex_Icc (0 : ℝ) 2))).IsGammaConvex
      {x : Fin 2 → Set.Icc (0 : ℝ) 2 | x 0 = x 1} := by
  classical
  intro hdiag
  let Sprod := pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2) (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2)
    (fun _ ↦ ofConvexSubset (convex_Icc (0 : ℝ) 2))
  let p0 : Fin 2 → Set.Icc (0 : ℝ) 2 := fun _ ↦ ⟨0, by norm_num⟩
  let p2 : Fin 2 → Set.Icc (0 : ℝ) 2 := fun _ ↦ ⟨2, by norm_num⟩
  let p02 : Fin 2 → Set.Icc (0 : ℝ) 2 :=
    fun i ↦ if i = 0 then ⟨0, by norm_num⟩ else ⟨2, by norm_num⟩
  let A : Finset (Fin 2 → Set.Icc (0 : ℝ) 2) := {p0, p2}
  have hAdiag : (A : Set (Fin 2 → Set.Icc (0 : ℝ) 2)) ⊆ {x | x 0 = x 1} := by
    intro x hx
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> rfl
  have hp02_mem : p02 ∈ Sprod.gamma A := by
    rw [mem_gamma_pi_iff]
    refine ⟨Finset.insert_nonempty p0 {p2}, fun i ↦ ?_⟩
    rw [gamma_ofConvexSubset]
    refine subset_convexHull ℝ _ ?_
    fin_cases i
    · exact ⟨p0 0, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [A])), rfl⟩
    · exact ⟨p2 1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [A])), rfl⟩
  have hmem_diag : p02 ∈ {x : Fin 2 → Set.Icc (0 : ℝ) 2 | x 0 = x 1} :=
    (isGammaConvex_iff_forall_finset.mp hdiag) A hAdiag
      (Finset.insert_nonempty p0 {p2}) hp02_mem
  have h01 : (p02 0 : ℝ) = (p02 1 : ℝ) := congrArg Subtype.val hmem_diag
  norm_num [p02] at h01

end Witnesses

end AbstractConvexSpace

end PaperLib.Topology
