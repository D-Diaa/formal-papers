module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.SimpleGraph.Tangle.EndsDirections
public import PaperLib.Topology.Category.DirectedInverseLimit
public import Mathlib.Topology.Compactification.StoneCech

/-!
# $\aleph_0$-Tangles and Diestel's Inverse-Limit Homeomorphism

Under standard Lean axioms, infrastructure for finite-order oriented separations,
$\aleph_0$-tangles, end tangles,
canonical separations $s_{X \to \mathcal{C}}$, induced ultrafilters $U(\tau, X)$, and Diestel's
inverse-limit homeomorphism $\Theta \simeq_{\mathrm{t}} \varprojlim \mathrm{Ultrafilter}(C_X)$
on canonical `SimpleGraph` carriers (with no topology assumed on the vertex type).

## Main declarations

* Finite-order oriented separations and stars:
  `SimpleGraph.FiniteOrderSep`, `SimpleGraph.FiniteOrderSep.smallSide`,
  `SimpleGraph.FiniteOrderSep.bigSide`, `SimpleGraph.FiniteOrderSep.sepSet`,
  `SimpleGraph.FiniteOrderSep.sepFinset`, `SimpleGraph.FiniteOrderSep.rev`,
  `SimpleGraph.FiniteOrderSep.instPartialOrder`, `SimpleGraph.IsSepOrientation`,
  `SimpleGraph.IsConsistentOrientation`, `SimpleGraph.IsSepStar`, `SimpleGraph.sepStarInterior`
* $\aleph_0$-tangles and end tangles:
  `SimpleGraph.IsInfTangle`, `SimpleGraph.InfTangle`, `SimpleGraph.endTangle`,
  `SimpleGraph.endTangle_injective`, positive and negative witnesses on `SimpleGraph.hasse ℤ`
  and `completeGraph ℕ`
* Canonical separations, induced ultrafilters, and Diestel's inverse-limit homeomorphism:
  `SimpleGraph.compUnion`, `SimpleGraph.canonicalSep`, `SimpleGraph.tangleUltrafilter`,
  `SimpleGraph.compBondMap`, `SimpleGraph.ultrafilterBondMap`, `SimpleGraph.UltrafilterLim`,
  `SimpleGraph.infTangleToUltrafilterLim`, `SimpleGraph.ultrafilterLimToInfTangle`,
  `SimpleGraph.infTangleEquivUltrafilterLim`, `SimpleGraph.instTopologicalSpaceInfTangle`,
  `SimpleGraph.infTangleHomeomorphUltrafilterLim`, `SimpleGraph.instCompactSpaceInfTangle`,
  `SimpleGraph.instT2SpaceInfTangle`, `SimpleGraph.instTotallyDisconnectedSpaceInfTangle`,
  `SimpleGraph.isOpen_tangleBasicOpen`, `SimpleGraph.isClopen_tangleBasicOpen`
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Finite-Order Oriented Separations, Orientations, and Stars -/

section FiniteOrderSep

variable {V : Type u} (G : SimpleGraph V)

/-- A finite-order oriented separation `(A, B)` of $G$: a separation with finite separator
$A \cap B$, oriented with small side $A$ and big side $B$. -/
def FiniteOrderSep : Type u :=
  {p : Set V × Set V // G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).Finite}

lemma finiteOrderSep_def :
    G.FiniteOrderSep = {p : Set V × Set V // G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).Finite} := rfl

variable {G}

@[ext] lemma FiniteOrderSep.ext {s₁ s₂ : G.FiniteOrderSep}
    (h1 : s₁.1.1 = s₂.1.1) (h2 : s₁.1.2 = s₂.1.2) : s₁ = s₂ :=
  Subtype.ext (Prod.ext h1 h2)

/-- The small side $A$ of an oriented separation $(A, B)$. -/
def FiniteOrderSep.smallSide (s : G.FiniteOrderSep) : Set V := s.1.1

lemma FiniteOrderSep.smallSide_def (s : G.FiniteOrderSep) : s.smallSide = s.1.1 := rfl

/-- The big side $B$ of an oriented separation $(A, B)$. -/
def FiniteOrderSep.bigSide (s : G.FiniteOrderSep) : Set V := s.1.2

lemma FiniteOrderSep.bigSide_def (s : G.FiniteOrderSep) : s.bigSide = s.1.2 := rfl

/-- The separator $A \cap B$ of an oriented separation $(A, B)$. -/
def FiniteOrderSep.sepSet (s : G.FiniteOrderSep) : Set V := s.1.1 ∩ s.1.2

lemma FiniteOrderSep.sepSet_def (s : G.FiniteOrderSep) : s.sepSet = s.1.1 ∩ s.1.2 := rfl

/-- The finite separator $A \cap B$ of a finite-order separation as a `Finset V`. -/
noncomputable def FiniteOrderSep.sepFinset (s : G.FiniteOrderSep) : Finset V :=
  s.2.2.toFinset

lemma FiniteOrderSep.sepFinset_def (s : G.FiniteOrderSep) : s.sepFinset = s.2.2.toFinset := rfl

@[simp, grind =] lemma FiniteOrderSep.coe_sepFinset (s : G.FiniteOrderSep) :
    (s.sepFinset : Set V) = s.1.1 ∩ s.1.2 := s.2.2.coe_toFinset

@[simp, grind =] lemma FiniteOrderSep.mem_sepFinset_iff (s : G.FiniteOrderSep) {v : V} :
    v ∈ s.sepFinset ↔ v ∈ s.1.1 ∧ v ∈ s.1.2 := by
  rw [← Finset.mem_coe, s.coe_sepFinset, Set.mem_inter_iff]

/-- The reversed orientation `(B, A)` of an oriented separation `(A, B)`. -/
def FiniteOrderSep.rev (s : G.FiniteOrderSep) : G.FiniteOrderSep :=
  ⟨(s.1.2, s.1.1), s.2.1.symm, Set.inter_comm s.1.1 s.1.2 ▸ s.2.2⟩

lemma FiniteOrderSep.rev_def (s : G.FiniteOrderSep) :
    s.rev = ⟨(s.1.2, s.1.1), s.2.1.symm, Set.inter_comm s.1.1 s.1.2 ▸ s.2.2⟩ := rfl

@[simp, grind =] lemma FiniteOrderSep.rev_fst (s : G.FiniteOrderSep) : s.rev.1.1 = s.1.2 := rfl

@[simp, grind =] lemma FiniteOrderSep.rev_snd (s : G.FiniteOrderSep) : s.rev.1.2 = s.1.1 := rfl

@[simp, grind =] lemma FiniteOrderSep.rev_rev (s : G.FiniteOrderSep) : s.rev.rev = s :=
  FiniteOrderSep.ext rfl rfl

@[simp, grind =] lemma FiniteOrderSep.rev_smallSide (s : G.FiniteOrderSep) :
    s.rev.smallSide = s.bigSide := rfl

@[simp, grind =] lemma FiniteOrderSep.rev_bigSide (s : G.FiniteOrderSep) :
    s.rev.bigSide = s.smallSide := rfl

lemma FiniteOrderSep.rev_sepSet (s : G.FiniteOrderSep) : s.rev.sepSet = s.sepSet :=
  Set.inter_comm s.1.2 s.1.1

lemma FiniteOrderSep.rev_sepFinset (s : G.FiniteOrderSep) : s.rev.sepFinset = s.sepFinset := by
  ext v; simp [and_comm]

lemma FiniteOrderSep.rev_injective : Function.Injective (FiniteOrderSep.rev (G := G)) :=
  Function.LeftInverse.injective FiniteOrderSep.rev_rev

@[simp] lemma FiniteOrderSep.rev_inj {s₁ s₂ : G.FiniteOrderSep} : s₁.rev = s₂.rev ↔ s₁ = s₂ :=
  FiniteOrderSep.rev_injective.eq_iff

lemma FiniteOrderSep.union_eq_univ (s : G.FiniteOrderSep) : s.1.1 ∪ s.1.2 = Set.univ := s.2.1.1

lemma FiniteOrderSep.mem_or_mem (s : G.FiniteOrderSep) (v : V) : v ∈ s.1.1 ∨ v ∈ s.1.2 :=
  (Set.mem_union _ _ _).mp (s.union_eq_univ.symm ▸ Set.mem_univ v)

/-- Standard partial order on oriented separations:
$(A, B) \le (C, D) \iff A \subseteq C \land D \subseteq B$. -/
instance FiniteOrderSep.instPartialOrder : PartialOrder G.FiniteOrderSep where
  le s₁ s₂ := s₁.1.1 ⊆ s₂.1.1 ∧ s₂.1.2 ⊆ s₁.1.2
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := FiniteOrderSep.ext (Set.Subset.antisymm h₁₂.1 h₂₁.1)
    (Set.Subset.antisymm h₂₁.2 h₁₂.2)

@[simp, grind =] lemma FiniteOrderSep.le_iff {s₁ s₂ : G.FiniteOrderSep} :
    s₁ ≤ s₂ ↔ s₁.1.1 ⊆ s₂.1.1 ∧ s₂.1.2 ⊆ s₁.1.2 := Iff.rfl

lemma FiniteOrderSep.rev_le_rev_iff {s₁ s₂ : G.FiniteOrderSep} : s₁.rev ≤ s₂.rev ↔ s₂ ≤ s₁ := by
  simp [and_comm]

lemma FiniteOrderSep.rev_lt_rev_iff {s₁ s₂ : G.FiniteOrderSep} : s₁.rev < s₂.rev ↔ s₂ < s₁ := by
  simp only [lt_iff_le_not_ge, rev_le_rev_iff]

lemma FiniteOrderSep.le_rev_comm {s₁ s₂ : G.FiniteOrderSep} : s₁ ≤ s₂.rev ↔ s₂ ≤ s₁.rev := by
  simp [and_comm]

variable (G)

/-- A set $O$ of finite-order oriented separations is an *orientation* if it contains exactly one
of $(A, B)$ and $(B, A)$ for every finite-order separation. -/
def IsSepOrientation (O : Set G.FiniteOrderSep) : Prop :=
  ∀ s : G.FiniteOrderSep, (s ∈ O ∨ s.rev ∈ O) ∧ ¬ (s ∈ O ∧ s.rev ∈ O)

@[simp, grind =] lemma isSepOrientation_iff {O : Set G.FiniteOrderSep} :
    G.IsSepOrientation O ↔ ∀ s : G.FiniteOrderSep, (s ∈ O ∨ s.rev ∈ O) ∧ ¬ (s ∈ O ∧ s.rev ∈ O) :=
  Iff.rfl

variable {G}

lemma IsSepOrientation.mem_or_rev_mem {O : Set G.FiniteOrderSep} (hO : G.IsSepOrientation O)
    (s : G.FiniteOrderSep) : s ∈ O ∨ s.rev ∈ O := (hO s).1

lemma IsSepOrientation.rev_notMem {O : Set G.FiniteOrderSep} (hO : G.IsSepOrientation O)
    {s : G.FiniteOrderSep} (hs : s ∈ O) : s.rev ∉ O := fun hrev ↦ (hO s).2 ⟨hs, hrev⟩

lemma IsSepOrientation.rev_mem_iff {O : Set G.FiniteOrderSep} (hO : G.IsSepOrientation O)
    (s : G.FiniteOrderSep) : s.rev ∈ O ↔ s ∉ O :=
  ⟨fun hrev hs ↦ (hO s).2 ⟨hs, hrev⟩, fun hnot ↦ (hO s).1.resolve_left hnot⟩

variable (G)

/-- An orientation $O$ is *consistent* if no two distinct separations $(B, A)$ and $(C, D)$ in $O$
satisfy $(A, B) < (C, D)$. -/
def IsConsistentOrientation (O : Set G.FiniteOrderSep) : Prop :=
  G.IsSepOrientation O ∧
    ∀ ⦃s₁ s₂ : G.FiniteOrderSep⦄, s₁ ∈ O → s₂ ∈ O → s₁ ≠ s₂ → ¬ (s₁.rev < s₂)

@[simp, grind =] lemma isConsistentOrientation_iff {O : Set G.FiniteOrderSep} :
    G.IsConsistentOrientation O ↔
      G.IsSepOrientation O ∧
        ∀ ⦃s₁ s₂ : G.FiniteOrderSep⦄, s₁ ∈ O → s₂ ∈ O → s₁ ≠ s₂ → ¬ (s₁.rev < s₂) := Iff.rfl

variable {G}

/-- Consistent orientations are downward closed except possibly at a trivial reverse pair
$s_1 \le s_1^{\mathrm{rev}}$: if $s_1 \le s_2$, $s_2 \in O$, and $s_1^{\mathrm{rev}} \ne s_2$,
then $s_1 \in O$. -/
theorem IsConsistentOrientation.mem_of_le_of_rev_ne {O : Set G.FiniteOrderSep}
    (hO : G.IsConsistentOrientation O) {s₁ s₂ : G.FiniteOrderSep}
    (hle : s₁ ≤ s₂) (hs₂ : s₂ ∈ O) (hne : s₁.rev ≠ s₂) : s₁ ∈ O := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hs₂
  · by_contra hs₁
    exact hO.2 ((hO.1.rev_mem_iff s₁).mpr hs₁) hs₂ hne (by simpa using hlt)

/-- Any orientation that is downward closed under $\le$ is consistent. -/
theorem isConsistentOrientation_of_downward_closed {O : Set G.FiniteOrderSep}
    (hO : G.IsSepOrientation O)
    (hdown : ∀ ⦃s₁ s₂ : G.FiniteOrderSep⦄, s₁ ≤ s₂ → s₂ ∈ O → s₁ ∈ O) :
    G.IsConsistentOrientation O :=
  ⟨hO, fun _ _ hs₁ hs₂ _ hlt ↦ hO.rev_notMem hs₁ (hdown hlt.le hs₂)⟩

variable (G)

/-- A set $\sigma$ of finite-order oriented separations is a *star* if every two distinct elements
point towards each other: $s_1 \le s_2^{\mathrm{rev}}$. -/
def IsSepStar (σ : Set G.FiniteOrderSep) : Prop :=
  ∀ ⦃s₁ s₂ : G.FiniteOrderSep⦄, s₁ ∈ σ → s₂ ∈ σ → s₁ ≠ s₂ → s₁ ≤ s₂.rev

@[simp, grind =] lemma isSepStar_iff {σ : Set G.FiniteOrderSep} :
    G.IsSepStar σ ↔
      ∀ ⦃s₁ s₂ : G.FiniteOrderSep⦄, s₁ ∈ σ → s₂ ∈ σ → s₁ ≠ s₂ → s₁ ≤ s₂.rev := Iff.rfl

/-- The interior $\bigcap_{(A, B) \in \sigma} B$ of a set $\sigma$ of oriented separations. -/
def sepStarInterior (σ : Set G.FiniteOrderSep) : Set V := ⋂ s ∈ σ, s.1.2

lemma sepStarInterior_def (σ : Set G.FiniteOrderSep) :
    G.sepStarInterior σ = ⋂ s ∈ σ, s.1.2 := rfl

@[simp, grind =] lemma mem_sepStarInterior_iff {σ : Set G.FiniteOrderSep} {v : V} :
    v ∈ G.sepStarInterior σ ↔ ∀ s ∈ σ, v ∈ s.1.2 := by
  simp [sepStarInterior_def]

end FiniteOrderSep

/-! ### 2. $\aleph_0$-Tangles and End Tangles -/

section InfTangle

variable {V : Type u} (G : SimpleGraph V)

/-- A subset $O$ of finite-order oriented separations is an *$\aleph_0$-tangle* of $G$ if it is a
consistent orientation containing no finite star of finite interior. -/
def IsInfTangle (O : Set G.FiniteOrderSep) : Prop :=
  G.IsConsistentOrientation O ∧
    ∀ σ : Set G.FiniteOrderSep, σ ⊆ O → σ.Finite → G.IsSepStar σ → (G.sepStarInterior σ).Infinite

@[simp, grind =] lemma isInfTangle_iff {O : Set G.FiniteOrderSep} :
    G.IsInfTangle O ↔
      G.IsConsistentOrientation O ∧
        ∀ σ : Set G.FiniteOrderSep, σ ⊆ O → σ.Finite → G.IsSepStar σ →
          (G.sepStarInterior σ).Infinite := Iff.rfl

/-- The type $\Theta(G)$ of all $\aleph_0$-tangles of a simple graph $G$. -/
def InfTangle : Type u := {O : Set G.FiniteOrderSep // G.IsInfTangle O}

lemma infTangle_def : G.InfTangle = {O : Set G.FiniteOrderSep // G.IsInfTangle O} := rfl

variable {G}

instance InfTangle.instSetLike : SetLike G.InfTangle G.FiniteOrderSep where
  coe τ := τ.1
  coe_injective _ _ h := Subtype.ext h

@[ext] lemma InfTangle.ext {τ₁ τ₂ : G.InfTangle}
    (h : ∀ s : G.FiniteOrderSep, s ∈ τ₁.1 ↔ s ∈ τ₂.1) : τ₁ = τ₂ :=
  Subtype.ext (Set.ext h)

lemma isSepStar_singleton (s : G.FiniteOrderSep) : G.IsSepStar ({s} : Set G.FiniteOrderSep) :=
  fun _ _ h₁ h₂ hne ↦ (hne ((Set.mem_singleton_iff.mp h₁).trans
    (Set.mem_singleton_iff.mp h₂).symm)).elim

/-- Every separation belonging to an $\aleph_0$-tangle has infinite big side. -/
theorem InfTangle.bigSide_infinite (τ : G.InfTangle) {s : G.FiniteOrderSep} (hs : s ∈ τ.1) :
    s.1.2.Infinite := by
  have hinf := τ.2.2 {s} (Set.singleton_subset_iff.mpr hs) (Set.finite_singleton s)
    (isSepStar_singleton s)
  simpa [sepStarInterior_def] using hinf

/-- Every separation with finite big side has its reverse in any $\aleph_0$-tangle. -/
theorem InfTangle.rev_mem_of_finite_bigSide (τ : G.InfTangle) {s : G.FiniteOrderSep}
    (hfin : s.1.2.Finite) : s.rev ∈ τ.1 :=
  (τ.2.1.1.rev_mem_iff s).mpr fun hs ↦ τ.bigSide_infinite hs hfin

/-- The big side of any separation $s \in \tau$ has infinite strict complement $B \setminus A$. -/
theorem InfTangle.sdiff_infinite (τ : G.InfTangle) {s : G.FiniteOrderSep} (hs : s ∈ τ.1) :
    (s.1.2 \ s.1.1).Infinite := by
  have heq : s.1.2 \ s.1.1 = s.1.2 \ (s.1.1 ∩ s.1.2) := by
    ext v; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [heq]
  exact (τ.bigSide_infinite hs).sdiff s.2.2

/-- Every $\aleph_0$-tangle is downward closed under $\le$: if $s_1 \le s_2$ and $s_2 \in \tau$,
then $s_1 \in \tau$. -/
theorem InfTangle.mem_of_le (τ : G.InfTangle) {s₁ s₂ : G.FiniteOrderSep}
    (hle : s₁ ≤ s₂) (hs₂ : s₂ ∈ τ.1) : s₁ ∈ τ.1 := by
  by_cases hne : s₁.rev = s₂
  · exfalso
    have hsub : s₂.1.2 ⊆ s₂.1.1 ∩ s₂.1.2 := fun v hv ↦ ⟨hne ▸ hle.2 hv, hv⟩
    exact τ.bigSide_infinite hs₂ (s₂.2.2.subset hsub)
  · exact τ.2.1.mem_of_le_of_rev_ne hle hs₂ hne

/-- Any graph admitting an $\aleph_0$-tangle has infinitely many vertices. -/
theorem infinite_of_nonempty_infTangle [Nonempty G.InfTangle] : Infinite V := by
  obtain ⟨τ⟩ := ‹Nonempty G.InfTangle›
  let s : G.FiniteOrderSep := ⟨(∅, Set.univ), ⟨by simp, fun _ hu ↦ by simp at hu⟩, by simp⟩
  have hfin : s.rev.1.2.Finite := Set.finite_empty
  have hs : s ∈ τ.1 := by simpa using τ.rev_mem_of_finite_bigSide hfin
  exact Set.infinite_univ_iff.mp (τ.bigSide_infinite hs)

/-- Every component of $G - (A \cap B)$ lies wholly in $A \setminus B$ or wholly in
$B \setminus A$. -/
theorem FiniteOrderSep.componentCompl_subset_or_subset (s : G.FiniteOrderSep)
    (C : G.ComponentCompl (s.sepFinset : Set V)) :
    (C : Set V) ⊆ s.1.1 \ s.1.2 ∨ (C : Set V) ⊆ s.1.2 \ s.1.1 := by
  obtain ⟨v, hv⟩ := C.nonempty
  rcases s.mem_or_mem v with hvA | hvB
  · left; intro w hw
    obtain ⟨p, hp⟩ := C.exists_walk_mem hv hw
    have hw_not : w ∉ s.1.1 ∩ s.1.2 := s.coe_sepFinset ▸ C.notMem_of_mem hw
    by_contra hwAB
    have hwB : w ∈ s.1.2 := (s.mem_or_mem w).elim
      (fun hwA ↦ absurd ⟨hwA, fun hB ↦ hw_not ⟨hwA, hB⟩⟩ hwAB) id
    obtain ⟨z, hzp, hzAB⟩ := s.2.1.exists_mem_inter_of_walk hvA hwB p
    exact (s.coe_sepFinset ▸ C.notMem_of_mem (hp z hzp)) hzAB
  · right; intro w hw
    obtain ⟨p, hp⟩ := C.exists_walk_mem hv hw
    have hw_not : w ∉ s.1.1 ∩ s.1.2 := s.coe_sepFinset ▸ C.notMem_of_mem hw
    by_contra hwBA
    have hwA : w ∈ s.1.1 := (s.mem_or_mem w).elim id
      (fun hwB ↦ absurd ⟨hwB, fun hA ↦ hw_not ⟨hA, hwB⟩⟩ hwBA)
    obtain ⟨z, hzp, hzAB⟩ := s.2.1.symm.exists_mem_inter_of_walk hvB hwA p
    exact (s.coe_sepFinset ▸ C.notMem_of_mem (hp z hzp)) ⟨hzAB.2, hzAB.1⟩

private lemma endComponent_coe_eq_of_eq (ω : G.GraphEnd) {K₁ K₂ : Set V}
    (h₁ : K₁.Finite) (h₂ : K₂.Finite) (heq : K₁ = K₂) :
    (ω.endComponent h₁ : Set V) = (ω.endComponent h₂ : Set V) := by
  subst heq; rfl

private lemma endComponent_subset_or_subset (ω : G.GraphEnd) (s : G.FiniteOrderSep) :
    ((ω.endComponent s.2.2 : Set V) ⊆ s.1.2 \ s.1.1 ∨
      (ω.endComponent s.2.2 : Set V) ⊆ s.1.1 \ s.1.2) ∧
    ¬ ((ω.endComponent s.2.2 : Set V) ⊆ s.1.2 \ s.1.1 ∧
      (ω.endComponent s.2.2 : Set V) ⊆ s.1.1 \ s.1.2) := by
  have hor := s.componentCompl_subset_or_subset (ω.endComponent s.sepFinset.finite_toSet)
  rw [endComponent_coe_eq_of_eq ω s.sepFinset.finite_toSet s.2.2 s.coe_sepFinset] at hor
  refine ⟨hor.symm, fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := (ω.endComponent s.2.2).nonempty
  exact (h1 hv).2 (h2 hv).1

/-- The $\aleph_0$-tangle $\tau_\omega$ induced by a combinatorial graph end $\omega \in \Omega(G)$:
$(A, B) \in \tau_\omega \iff C(A \cap B, \omega) \subseteq B \setminus A$. -/
noncomputable def endTangle (G : SimpleGraph V) (ω : G.GraphEnd) : G.InfTangle :=
  ⟨{s : G.FiniteOrderSep | (ω.endComponent s.2.2 : Set V) ⊆ s.1.2 \ s.1.1}, by
    refine ⟨isConsistentOrientation_of_downward_closed ?_ ?_, ?_⟩
    · intro s
      have heq_rev := endComponent_coe_eq_of_eq ω s.rev.2.2 s.2.2 (Set.inter_comm s.1.2 s.1.1)
      change ((ω.endComponent s.2.2 : Set V) ⊆ s.1.2 \ s.1.1 ∨
          (ω.endComponent s.rev.2.2 : Set V) ⊆ s.1.1 \ s.1.2) ∧
        ¬ ((ω.endComponent s.2.2 : Set V) ⊆ s.1.2 \ s.1.1 ∧
          (ω.endComponent s.rev.2.2 : Set V) ⊆ s.1.1 \ s.1.2)
      rw [heq_rev]; exact endComponent_subset_or_subset ω s
    · intro s₁ s₂ hle hs₂
      change (ω.endComponent s₁.2.2 : Set V) ⊆ s₁.1.2 \ s₁.1.1
      change (ω.endComponent s₂.2.2 : Set V) ⊆ s₂.1.2 \ s₂.1.1 at hs₂
      classical
      obtain ⟨v, hv⟩ := (ω.endComponent (s₁.sepFinset ∪ s₂.sepFinset).finite_toSet).nonempty
      have hv1 : v ∈ (ω.endComponent s₁.2.2 : Set V) := by
        rw [← endComponent_coe_eq_of_eq ω s₁.sepFinset.finite_toSet s₁.2.2 s₁.coe_sepFinset]
        exact «end».component_subset_of_subset ω.toEnd Finset.subset_union_left hv
      have hv2 : v ∈ (ω.endComponent s₂.2.2 : Set V) := by
        rw [← endComponent_coe_eq_of_eq ω s₂.sepFinset.finite_toSet s₂.2.2 s₂.coe_sepFinset]
        exact «end».component_subset_of_subset ω.toEnd Finset.subset_union_right hv
      exact (endComponent_subset_or_subset ω s₁).1.resolve_right
        fun hsub ↦ (hs₂ hv2).2 (hle.1 (hsub hv1).1)
    · intro σ hσ hfin _
      classical
      let X : Finset V := hfin.toFinset.biUnion FiniteOrderSep.sepFinset
      refine («end».component_infinite ω.toEnd X).mono fun v hv ↦ (mem_sepStarInterior_iff G).mpr
        fun s hs ↦ ?_
      have hv_s : v ∈ (ω.endComponent s.2.2 : Set V) := by
        rw [← endComponent_coe_eq_of_eq ω s.sepFinset.finite_toSet s.2.2 s.coe_sepFinset]
        exact «end».component_subset_of_subset ω.toEnd
          (Finset.subset_biUnion_of_mem FiniteOrderSep.sepFinset (hfin.mem_toFinset.mpr hs)) hv
      exact (hσ hs hv_s).1⟩

lemma endTangle_def (G : SimpleGraph V) (ω : G.GraphEnd) :
    (G.endTangle ω).1 =
      {s : G.FiniteOrderSep | (ω.endComponent s.2.2 : Set V) ⊆ s.1.2 \ s.1.1} := rfl

@[simp, grind =] lemma mem_endTangle_iff {ω : G.GraphEnd} {s : G.FiniteOrderSep} :
    s ∈ (G.endTangle ω).1 ↔ (ω.endComponent s.2.2 : Set V) ⊆ s.1.2 \ s.1.1 := Iff.rfl

end InfTangle

/-! ### 3. Canonical Separations, Induced Ultrafilters, and Diestel's Homeomorphism -/

section CanonicalSepAndUltrafilter

variable {V : Type u} (G : SimpleGraph V)

/-- The vertex union $V[\mathcal{C}] = \bigcup_{C \in \mathcal{C}} C$ of a family $\mathcal{C}$
of components of $G - X$. -/
def compUnion {X : Finset V} (𝒞 : Set (G.ComponentCompl (X : Set V))) : Set V :=
  ⋃ C ∈ 𝒞, (C : Set V)

lemma compUnion_def {X : Finset V} (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.compUnion 𝒞 = ⋃ C ∈ 𝒞, (C : Set V) := rfl

@[simp, grind =] lemma mem_compUnion_iff {X : Finset V}
    {𝒞 : Set (G.ComponentCompl (X : Set V))} {v : V} :
    v ∈ G.compUnion 𝒞 ↔ ∃ C ∈ 𝒞, v ∈ C := by
  simp [compUnion_def]

variable {G}

lemma compUnion_mono {X : Finset V} {𝒞₁ 𝒞₂ : Set (G.ComponentCompl (X : Set V))}
    (h : 𝒞₁ ⊆ 𝒞₂) : G.compUnion 𝒞₁ ⊆ G.compUnion 𝒞₂ := fun _ hv ↦
  let ⟨C, hC, hvC⟩ := (mem_compUnion_iff G).mp hv
  (mem_compUnion_iff G).mpr ⟨C, h hC, hvC⟩

@[simp] lemma compUnion_empty (X : Finset V) :
    G.compUnion (∅ : Set (G.ComponentCompl (X : Set V))) = ∅ := by ext v; simp

lemma compUnion_disjoint_finset {X : Finset V} (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    Disjoint (G.compUnion 𝒞) (X : Set V) :=
  Set.disjoint_left.mpr fun _ hv hvX ↦
    let ⟨C, _, hvC⟩ := (mem_compUnion_iff G).mp hv; C.notMem_of_mem hvC hvX

lemma compUnion_union {X : Finset V} (𝒞₁ 𝒞₂ : Set (G.ComponentCompl (X : Set V))) :
    G.compUnion (𝒞₁ ∪ 𝒞₂) = G.compUnion 𝒞₁ ∪ G.compUnion 𝒞₂ := by
  ext v; simp [or_and_right, exists_or]

lemma compUnion_inter {X : Finset V} (𝒞₁ 𝒞₂ : Set (G.ComponentCompl (X : Set V))) :
    G.compUnion (𝒞₁ ∩ 𝒞₂) = G.compUnion 𝒞₁ ∩ G.compUnion 𝒞₂ := by
  ext v; simp only [mem_compUnion_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨C, ⟨h1, h2⟩, hv⟩ ↦ ⟨⟨C, h1, hv⟩, ⟨C, h2, hv⟩⟩,
    fun ⟨⟨C₁, h1, hv1⟩, ⟨C₂, h2, hv2⟩⟩ ↦ ?_⟩
  exact ⟨C₁, ⟨h1, ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨v, hv1, hv2⟩) ▸
    h2⟩, hv1⟩

lemma compUnion_compl {X : Finset V} (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.compUnion 𝒞ᶜ = (X : Set V)ᶜ \ G.compUnion 𝒞 := by
  ext v; simp only [mem_compUnion_iff, Set.mem_compl_iff, Set.mem_sdiff]
  refine ⟨fun ⟨C, hC, hvC⟩ ↦ ⟨C.notMem_of_mem hvC, fun ⟨D, hD, hvD⟩ ↦ hC ?_⟩,
    fun ⟨hvX, hnot⟩ ↦ ⟨G.componentComplMk hvX, fun hm ↦ hnot ⟨_, hm, G.componentComplMk_mem hvX⟩,
      G.componentComplMk_mem hvX⟩⟩
  exact ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨v, hvC, hvD⟩) ▸ hD

lemma union_compUnion_compl {X : Finset V} (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    (X : Set V) ∪ G.compUnion 𝒞 = (G.compUnion 𝒞ᶜ)ᶜ := by
  rw [compUnion_compl]; ext v; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff]; tauto

lemma compUnion_univ (X : Finset V) :
    G.compUnion (Set.univ : Set (G.ComponentCompl (X : Set V))) = (X : Set V)ᶜ := by
  simpa using compUnion_compl (G := G) (X := X) ∅

lemma compUnion_sdiff_finset {X : Finset V} (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    ((X : Set V) ∪ G.compUnion 𝒞) \ (G.compUnion 𝒞)ᶜ = G.compUnion 𝒞 := by ext v; simp

lemma compl_compUnion_inter {X : Finset V} (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    (G.compUnion 𝒞)ᶜ ∩ ((X : Set V) ∪ G.compUnion 𝒞) = (X : Set V) := by
  ext v; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
  exact ⟨fun ⟨hnot, hor⟩ ↦ hor.resolve_right hnot,
    fun hvX ↦ ⟨fun hv ↦ Set.disjoint_left.mp (compUnion_disjoint_finset 𝒞) hv hvX, Or.inl hvX⟩⟩

variable (G)

/-- The canonical separation $s_{X \to \mathcal{C}} = (V \setminus V[\mathcal{C}],
X \cup V[\mathcal{C}])$ associated to a finite separator $X$ and a family
$\mathcal{C} \subseteq \mathcal{C}_X$ of components of $G - X$. -/
def canonicalSep (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) : G.FiniteOrderSep :=
  ⟨((G.compUnion 𝒞)ᶜ, (X : Set V) ∪ G.compUnion 𝒞),
    ⟨by ext v; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto,
    fun u hu v hv hadj ↦ by
      obtain ⟨C, hC, hvC⟩ := (mem_compUnion_iff G).mp (not_not.mp hv.2)
      exact hu.1 ((mem_compUnion_iff G).mpr
        ⟨C, hC, ComponentCompl.mem_of_adj v u hvC (fun huX ↦ hu.2 (Or.inl huX)) hadj.symm⟩)⟩,
    by rw [compl_compUnion_inter]; exact X.finite_toSet⟩

lemma canonicalSep_def (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    (G.canonicalSep X 𝒞).1 = ((G.compUnion 𝒞)ᶜ, (X : Set V) ∪ G.compUnion 𝒞) := rfl

@[simp, grind =] lemma canonicalSep_fst (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    (G.canonicalSep X 𝒞).1.1 = (G.compUnion 𝒞)ᶜ := rfl

@[simp, grind =] lemma canonicalSep_snd (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    (G.canonicalSep X 𝒞).1.2 = (X : Set V) ∪ G.compUnion 𝒞 := rfl

@[simp, grind =] lemma canonicalSep_sepFinset (X : Finset V)
    (𝒞 : Set (G.ComponentCompl (X : Set V))) : (G.canonicalSep X 𝒞).sepFinset = X := by
  ext v; simp only [FiniteOrderSep.mem_sepFinset_iff, canonicalSep_fst, canonicalSep_snd,
    Set.mem_compl_iff, Set.mem_union]
  exact ⟨fun ⟨hnot, hor⟩ ↦ Finset.mem_coe.mp (hor.resolve_right hnot), fun hvX ↦
    ⟨fun hv ↦ Set.disjoint_left.mp (compUnion_disjoint_finset 𝒞) hv (Finset.mem_coe.mpr hvX),
      Or.inl (Finset.mem_coe.mpr hvX)⟩⟩

@[simp, grind =] lemma canonicalSep_rev (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    (G.canonicalSep X 𝒞).rev = G.canonicalSep X 𝒞ᶜ :=
  FiniteOrderSep.ext (union_compUnion_compl 𝒞)
    (by have h := union_compUnion_compl (G := G) (X := X) 𝒞ᶜ; rw [compl_compl] at h; exact h.symm)

lemma canonicalSep_anti {X : Finset V} {𝒞₁ 𝒞₂ : Set (G.ComponentCompl (X : Set V))}
    (h : 𝒞₁ ⊆ 𝒞₂) : G.canonicalSep X 𝒞₂ ≤ G.canonicalSep X 𝒞₁ :=
  ⟨Set.compl_subset_compl.mpr (compUnion_mono h),
    Set.union_subset_union_right _ (compUnion_mono h)⟩

/-- Every finite-order separation $s = (A, B)$ coincides with the canonical separation
$s_{X \to \mathcal{C}}$ for $X = A \cap B$ and
$\mathcal{C} = \{C \in \mathcal{C}_X \mid C \subseteq B \setminus A\}$. -/
theorem canonicalSep_of_finiteOrderSep (s : G.FiniteOrderSep) :
    G.canonicalSep s.sepFinset {C : G.ComponentCompl (s.sepFinset : Set V) |
      (C : Set V) ⊆ s.1.2 \ s.1.1} = s := by
  have hU : G.compUnion {C : G.ComponentCompl (s.sepFinset : Set V) |
      (C : Set V) ⊆ s.1.2 \ s.1.1} = s.1.2 \ s.1.1 := by
    ext v; simp only [mem_compUnion_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
    refine ⟨fun ⟨_, hC, hvC⟩ ↦ hC hvC, fun ⟨hvB, hvA⟩ ↦ ?_⟩
    have hv_notX : v ∉ (s.sepFinset : Set V) := fun h ↦ hvA (s.coe_sepFinset ▸ h).1
    refine ⟨G.componentComplMk hv_notX,
      (s.componentCompl_subset_or_subset _).resolve_left
        fun h1 ↦ hvA (h1 (G.componentComplMk_mem hv_notX)).1,
      G.componentComplMk_mem hv_notX⟩
  apply FiniteOrderSep.ext
  · change (G.compUnion _)ᶜ = s.1.1; rw [hU]; ext v
    simp only [Set.mem_compl_iff, Set.mem_sdiff]; have := s.mem_or_mem v; tauto
  · change (s.sepFinset : Set V) ∪ G.compUnion _ = s.1.2; rw [hU, s.coe_sepFinset]; ext v
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto

/-- Distinct graph ends induce distinct $\aleph_0$-tangles. -/
theorem endTangle_injective : Function.Injective (G.endTangle) := by
  intro ω₁ ω₂ h
  rw [GraphEnd.eq_iff_endComponent_eq]
  intro K hK
  let X : Finset V := hK.toFinset
  let C₁ : G.ComponentCompl (X : Set V) := ω₁.endComponent X.finite_toSet
  let s : G.FiniteOrderSep := G.canonicalSep X {C₁}
  have hsep : s.1.1 ∩ s.1.2 = (X : Set V) := compl_compUnion_inter {C₁}
  have hs1 : s ∈ (G.endTangle ω₁).1 := by
    rw [mem_endTangle_iff, endComponent_coe_eq_of_eq ω₁ s.2.2 X.finite_toSet hsep]
    exact fun v hv ↦ ⟨Or.inr ((mem_compUnion_iff G).mpr ⟨C₁, rfl, hv⟩),
      fun hnot ↦ hnot ((mem_compUnion_iff G).mpr ⟨C₁, rfl, hv⟩)⟩
  have hs2 : s ∈ (G.endTangle ω₂).1 := h ▸ hs1
  have hsub2 : (ω₂.endComponent X.finite_toSet : Set V) ⊆ (C₁ : Set V) := by
    rw [mem_endTangle_iff, endComponent_coe_eq_of_eq ω₂ s.2.2 X.finite_toSet hsep] at hs2
    intro v hv
    obtain ⟨D, hD, hvD⟩ := (mem_compUnion_iff G).mp (not_not.mp (hs2 hv).2)
    rwa [Set.mem_singleton_iff.mp hD] at hvD
  have hCeq : ω₁.endComponent X.finite_toSet = ω₂.endComponent X.finite_toSet := by
    obtain ⟨v, hv⟩ := (ω₂.endComponent X.finite_toSet).nonempty
    exact (ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨v, hv, hsub2 hv⟩)).symm
  apply ComponentCompl.coe_inj.mp
  rw [← endComponent_coe_eq_of_eq ω₁ X.finite_toSet hK hK.coe_toFinset,
    ← endComponent_coe_eq_of_eq ω₂ X.finite_toSet hK hK.coe_toFinset, hCeq]

/-- The ultrafilter $U(\tau, X)$ on $\mathcal{C}_X$ induced by an $\aleph_0$-tangle $\tau$ at a
finite vertex set $X$: $\mathcal{C} \in U(\tau, X) \iff s_{X \to \mathcal{C}} \in \tau$. -/
def tangleUltrafilter (τ : G.InfTangle) (X : Finset V) :
    Ultrafilter (G.ComponentCompl (X : Set V)) :=
  Ultrafilter.ofComplNotMemIff
    { sets := {𝒞 | G.canonicalSep X 𝒞 ∈ τ.1}
      univ_sets := by
        change G.canonicalSep X Set.univ ∈ τ.1
        have hmem := τ.rev_mem_of_finite_bigSide (s := G.canonicalSep X ∅)
          (by simp [X.finite_toSet])
        rwa [canonicalSep_rev, Set.compl_empty] at hmem
      sets_of_superset := fun h₁ hsub ↦ τ.mem_of_le (G.canonicalSep_anti hsub) h₁
      inter_sets := fun {𝒞₁ 𝒞₂} h₁ h₂ ↦ by
        change G.canonicalSep X (𝒞₁ ∩ 𝒞₂) ∈ τ.1
        by_contra hnot
        have h₃ : G.canonicalSep X (𝒞₁ ∩ 𝒞₂)ᶜ ∈ τ.1 :=
          canonicalSep_rev G X (𝒞₁ ∩ 𝒞₂) ▸ (τ.2.1.1.rev_mem_iff _).mpr hnot
        let A₁ : Set (G.ComponentCompl (X : Set V)) := 𝒞₁
        let A₂ : Set (G.ComponentCompl (X : Set V)) := 𝒞₁ᶜ ∪ 𝒞₂
        let A₃ : Set (G.ComponentCompl (X : Set V)) := (𝒞₁ ∩ 𝒞₂)ᶜ
        have hA₂ : G.canonicalSep X A₂ ∈ τ.1 :=
          τ.mem_of_le (G.canonicalSep_anti Set.subset_union_right) h₂
        let σ : Set G.FiniteOrderSep :=
          {G.canonicalSep X A₁, G.canonicalSep X A₂, G.canonicalSep X A₃}
        have hle_rev : ∀ {B₁ B₂ : Set (G.ComponentCompl (X : Set V))},
            B₁ ∪ B₂ = Set.univ → G.canonicalSep X B₁ ≤ (G.canonicalSep X B₂).rev := by
          intro B₁ B₂ huniv
          rw [canonicalSep_rev]
          exact G.canonicalSep_anti fun C hC ↦
            (huniv.symm ▸ Set.mem_univ C : C ∈ B₁ ∪ B₂).resolve_right hC
        have hσ_star : G.IsSepStar σ := fun x y hx hy hne ↦ by
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hne rfl).elim
          · exact hle_rev (by ext C; simp [A₁, A₂]; tauto)
          · exact hle_rev (by ext C; simp [A₁, A₃]; tauto)
          · exact hle_rev (by ext C; simp [A₁, A₂]; tauto)
          · exact (hne rfl).elim
          · exact hle_rev (by ext C; simp [A₂, A₃]; tauto)
          · exact hle_rev (by ext C; simp [A₁, A₃]; tauto)
          · exact hle_rev (by ext C; simp [A₂, A₃]; tauto)
          · exact (hne rfl).elim
        have hint_sub : G.sepStarInterior σ ⊆ (X : Set V) := fun v hv ↦ by
          rw [mem_sepStarInterior_iff] at hv
          by_contra hvX
          have h123 : v ∈ G.compUnion (A₁ ∩ A₂ ∩ A₃) := by
            rw [compUnion_inter, compUnion_inter]
            exact ⟨⟨(hv (G.canonicalSep X A₁) (by simp [σ])).resolve_left hvX,
              (hv (G.canonicalSep X A₂) (by simp [σ])).resolve_left hvX⟩,
              (hv (G.canonicalSep X A₃) (by simp [σ])).resolve_left hvX⟩
          have hemp : A₁ ∩ A₂ ∩ A₃ = ∅ := by ext C; simp [A₁, A₂, A₃]; tauto
          rw [hemp, compUnion_empty] at h123; exact h123
        exact τ.2.2 σ (fun _ hs ↦ by rcases hs with rfl | rfl | rfl <;> assumption)
          (((Set.finite_singleton _).insert _).insert _) hσ_star (X.finite_toSet.subset hint_sub) }
    (fun 𝒞 ↦ by
      change G.canonicalSep X 𝒞ᶜ ∉ τ.1 ↔ G.canonicalSep X 𝒞 ∈ τ.1
      rw [← canonicalSep_rev, τ.2.1.1.rev_mem_iff, not_not])

lemma tangleUltrafilter_def (τ : G.InfTangle) (X : Finset V)
    (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    𝒞 ∈ G.tangleUltrafilter τ X ↔ G.canonicalSep X 𝒞 ∈ τ.1 := Iff.rfl

@[simp, grind =] lemma mem_tangleUltrafilter_iff {τ : G.InfTangle} {X : Finset V}
    {𝒞 : Set (G.ComponentCompl (X : Set V))} :
    𝒞 ∈ G.tangleUltrafilter τ X ↔ G.canonicalSep X 𝒞 ∈ τ.1 := Iff.rfl

/-- The component bonding map $\mathcal{C}_Y \to \mathcal{C}_X$ for $X \subseteq Y$. -/
def compBondMap {X Y : Finset V} (h : X ⊆ Y) :
    G.ComponentCompl (Y : Set V) → G.ComponentCompl (X : Set V) :=
  fun C ↦ C.hom (Finset.coe_subset.mpr h)

lemma compBondMap_def {X Y : Finset V} (h : X ⊆ Y) (C : G.ComponentCompl (Y : Set V)) :
    G.compBondMap h C = C.hom (Finset.coe_subset.mpr h) := rfl

@[simp, grind =] lemma compBondMap_apply {X Y : Finset V} (h : X ⊆ Y)
    (C : G.ComponentCompl (Y : Set V)) :
    G.compBondMap h C = C.hom (Finset.coe_subset.mpr h) := rfl

lemma compBondMap_id (X : Finset V) (C : G.ComponentCompl (X : Set V)) :
    G.compBondMap (Finset.Subset.refl X) C = C := C.hom_refl

lemma compBondMap_comp {X Y Z : Finset V} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    (C : G.ComponentCompl (Z : Set V)) :
    G.compBondMap (hXY.trans hYZ) C = G.compBondMap hXY (G.compBondMap hYZ C) :=
  C.hom_trans (Finset.coe_subset.mpr hYZ) (Finset.coe_subset.mpr hXY)

/-- The bonding map $\mathrm{Ultrafilter}(\mathcal{C}_Y) \to \mathrm{Ultrafilter}(\mathcal{C}_X)$
for $X \subseteq Y$, induced by `Ultrafilter.map (G.compBondMap h)`. -/
def ultrafilterBondMap {X Y : Finset V} (h : X ⊆ Y) :
    Ultrafilter (G.ComponentCompl (Y : Set V)) → Ultrafilter (G.ComponentCompl (X : Set V)) :=
  Ultrafilter.map (G.compBondMap h)

lemma ultrafilterBondMap_def {X Y : Finset V} (h : X ⊆ Y) :
    G.ultrafilterBondMap h = Ultrafilter.map (G.compBondMap h) := rfl

@[simp, grind =] lemma mem_ultrafilterBondMap_iff {X Y : Finset V} (h : X ⊆ Y)
    {U : Ultrafilter (G.ComponentCompl (Y : Set V))} {𝒞 : Set (G.ComponentCompl (X : Set V))} :
    𝒞 ∈ G.ultrafilterBondMap h U ↔ G.compBondMap h ⁻¹' 𝒞 ∈ U := Iff.rfl

/-- Every ultrafilter bonding map `G.ultrafilterBondMap h` is continuous. -/
@[fun_prop] theorem continuous_ultrafilterBondMap {X Y : Finset V} (h : X ⊆ Y) :
    Continuous (G.ultrafilterBondMap h) :=
  continuous_generateFrom_iff.mpr fun _ ⟨_, h𝒞⟩ ↦ h𝒞 ▸ ultrafilter_isOpen_basic _

lemma compUnion_preimage_compBondMap {X Y : Finset V} (h : X ⊆ Y)
    (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.compUnion (G.compBondMap h ⁻¹' 𝒞) = G.compUnion 𝒞 \ (Y : Set V) := by
  ext v; simp only [mem_compUnion_iff, Set.mem_preimage, Set.mem_sdiff]
  refine ⟨fun ⟨D, hD, hvD⟩ ↦ ⟨⟨_, hD, D.subset_hom (Finset.coe_subset.mpr h) hvD⟩,
      D.notMem_of_mem hvD⟩,
    fun ⟨⟨C, hC, hvC⟩, hvY⟩ ↦ ⟨G.componentComplMk hvY, ?_, G.componentComplMk_mem hvY⟩⟩
  have heq : G.compBondMap h (G.componentComplMk hvY) = C :=
    (ComponentCompl.hom_eq_iff_not_disjoint _ (Finset.coe_subset.mpr h) _).mpr
      (Set.not_disjoint_iff.mpr ⟨v, G.componentComplMk_mem hvY, hvC⟩)
  rwa [heq]

/-- Coherence of induced ultrafilters: for $X \subseteq Y$,
`G.ultrafilterBondMap h (G.tangleUltrafilter τ Y) = G.tangleUltrafilter τ X`. -/
theorem tangleUltrafilter_bond (τ : G.InfTangle) {X Y : Finset V} (h : X ⊆ Y) :
    G.ultrafilterBondMap h (G.tangleUltrafilter τ Y) = G.tangleUltrafilter τ X := by
  apply Ultrafilter.coe_le_coe.mp
  intro 𝒞 h𝒞
  change G.canonicalSep X 𝒞 ∈ τ.1 at h𝒞
  change G.canonicalSep Y (G.compBondMap h ⁻¹' 𝒞) ∈ τ.1
  by_contra hnot
  have hrevY : (G.canonicalSep Y (G.compBondMap h ⁻¹' 𝒞)).rev ∈ τ.1 :=
    (τ.2.1.1.rev_mem_iff _).mpr hnot
  have hcompY := G.compUnion_preimage_compBondMap h 𝒞
  have ht_sep : G.IsSeparation ((X : Set V) ∪ G.compUnion 𝒞) ((G.compUnion 𝒞)ᶜ ∪ (Y : Set V)) :=
    ⟨by ext v; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto,
      fun u hu v hv hadj ↦ by
        obtain ⟨C, hC, huC⟩ := (mem_compUnion_iff G).mp
          (hu.1.resolve_left fun huX ↦ hu.2 (Or.inr (Finset.coe_subset.mpr h huX)))
        exact hv.2 (Or.inr ((mem_compUnion_iff G).mpr
          ⟨C, hC, ComponentCompl.mem_of_adj u v huC (fun hvX ↦ hv.2 (Or.inl hvX)) hadj⟩))⟩
  have ht_fin : (((X : Set V) ∪ G.compUnion 𝒞) ∩ ((G.compUnion 𝒞)ᶜ ∪ (Y : Set V))).Finite :=
    Y.finite_toSet.subset fun _ hv ↦ hv.1.elim
      (fun hvX ↦ Finset.coe_subset.mpr h hvX) (fun hvC ↦ hv.2.resolve_left (not_not.mpr hvC))
  let t : G.FiniteOrderSep := ⟨((X : Set V) ∪ G.compUnion 𝒞, (G.compUnion 𝒞)ᶜ ∪ (Y : Set V)),
    ht_sep, ht_fin⟩
  have ht_le_revY : t ≤ (G.canonicalSep Y (G.compBondMap h ⁻¹' 𝒞)).rev := by
    refine ⟨?_, ?_⟩
    · change (X : Set V) ∪ G.compUnion 𝒞 ⊆ (Y : Set V) ∪ G.compUnion (G.compBondMap h ⁻¹' 𝒞)
      rw [hcompY]; intro v hv
      rcases hv with hvX | hvC
      · exact Or.inl (Finset.coe_subset.mpr h hvX)
      · by_cases hvY : v ∈ (Y : Set V)
        · exact Or.inl hvY
        · exact Or.inr ⟨hvC, hvY⟩
    · change (G.compUnion (G.compBondMap h ⁻¹' 𝒞))ᶜ ⊆ (G.compUnion 𝒞)ᶜ ∪ (Y : Set V)
      rw [hcompY]; intro v hv
      by_cases hvY : v ∈ (Y : Set V)
      · exact Or.inr hvY
      · exact Or.inl fun hvC ↦ hv ⟨hvC, hvY⟩
  have ht_mem : t ∈ τ.1 := τ.mem_of_le ht_le_revY hrevY
  have ht_le_revX : t ≤ (G.canonicalSep X 𝒞).rev := ⟨Set.Subset.rfl, Set.subset_union_left⟩
  let σ : Set G.FiniteOrderSep := {t, G.canonicalSep X 𝒞}
  have hσ_star : G.IsSepStar σ := fun s₁ s₂ hs₁ hs₂ hne ↦ by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact ht_le_revX
    · exact FiniteOrderSep.le_rev_comm.mp ht_le_revX
    · exact (hne rfl).elim
  have hint_sub : G.sepStarInterior σ ⊆ (Y : Set V) := fun v hv ↦ by
    rw [mem_sepStarInterior_iff] at hv
    exact (hv (G.canonicalSep X 𝒞) (by simp [σ])).elim (fun hx ↦ Finset.coe_subset.mpr h hx)
      fun hC ↦ (hv t (by simp [σ])).resolve_left (not_not.mpr hC)
  exact τ.2.2 σ (fun _ hs ↦ by rcases hs with rfl | rfl <;> assumption)
    ((Set.finite_singleton _).insert _) hσ_star (Y.finite_toSet.subset hint_sub)

/-- The directed inverse limit $\varprojlim_{X} \mathrm{Ultrafilter}(\mathcal{C}_X)$ of
ultrafilter spaces on component spaces of $G$. -/
abbrev UltrafilterLim (G : SimpleGraph V) : Type u :=
  Topology.DirectedInverseLimit
    (fun X : Finset V ↦ Ultrafilter (G.ComponentCompl (X : Set V)))
    (fun _ _ h ↦ G.ultrafilterBondMap h)

/-- The forward map $\Theta(G) \to \varprojlim_X \mathrm{Ultrafilter}(\mathcal{C}_X)$ sending an
$\aleph_0$-tangle $\tau$ to its coherent family $(U(\tau, X))_X$ of induced ultrafilters. -/
def infTangleToUltrafilterLim (τ : G.InfTangle) : G.UltrafilterLim :=
  ⟨fun X ↦ G.tangleUltrafilter τ X, fun _ _ h ↦ G.tangleUltrafilter_bond τ h⟩

lemma infTangleToUltrafilterLim_def (τ : G.InfTangle) :
    G.infTangleToUltrafilterLim τ =
      ⟨fun X ↦ G.tangleUltrafilter τ X, fun _ _ h ↦ G.tangleUltrafilter_bond τ h⟩ := rfl

@[simp, grind =] lemma infTangleToUltrafilterLim_apply (τ : G.InfTangle) (X : Finset V) :
    (G.infTangleToUltrafilterLim τ).1 X = G.tangleUltrafilter τ X := rfl

private lemma compBondMap_coe_eq_of_eq {X Y : Finset V} (h : X ⊆ Y) (heq : X = Y)
    (C : G.ComponentCompl (Y : Set V)) :
    ((G.compBondMap h C : G.ComponentCompl (X : Set V)) : Set V) = (C : Set V) := by
  subst heq; rw [G.compBondMap_id]

/-- The inverse map $\varprojlim_X \mathrm{Ultrafilter}(\mathcal{C}_X) \to \Theta(G)$ recovering an
$\aleph_0$-tangle from a coherent family of ultrafilters on the component spaces. -/
noncomputable def ultrafilterLimToInfTangle (u : G.UltrafilterLim) : G.InfTangle :=
  ⟨{s : G.FiniteOrderSep |
      {C : G.ComponentCompl (s.sepFinset : Set V) | (C : Set V) ⊆ s.1.2 \ s.1.1} ∈
        u.1 s.sepFinset}, by
    have hmem_of_le_finset : ∀ (s : G.FiniteOrderSep) (Y : Finset V) (hXY : s.sepFinset ⊆ Y),
        {C : G.ComponentCompl (s.sepFinset : Set V) | (C : Set V) ⊆ s.1.2 \ s.1.1} ∈
          u.1 s.sepFinset ↔
          {D : G.ComponentCompl (Y : Set V) | (D : Set V) ⊆ s.1.2 \ s.1.1} ∈ u.1 Y := by
      intro s Y hXY
      rw [← u.bond hXY, mem_ultrafilterBondMap_iff]
      have hset : G.compBondMap hXY ⁻¹'
            {C : G.ComponentCompl (s.sepFinset : Set V) | (C : Set V) ⊆ s.1.2 \ s.1.1} =
          {D : G.ComponentCompl (Y : Set V) | (D : Set V) ⊆ s.1.2 \ s.1.1} := by
        ext D; simp only [Set.mem_preimage, Set.mem_ofPred_eq, compBondMap_apply]
        exact ⟨fun hD ↦ (D.subset_hom _).trans hD, fun hD ↦
          (s.componentCompl_subset_or_subset _).resolve_left fun h1 ↦
            let ⟨v, hv⟩ := D.nonempty; (hD hv).2 (h1 (D.subset_hom _ hv)).1⟩
      rw [hset]
    refine ⟨isConsistentOrientation_of_downward_closed ?_ ?_, ?_⟩
    · intro s
      have hsub : s.sepFinset ⊆ s.rev.sepFinset := s.rev_sepFinset.symm.le
      have hset : G.compBondMap hsub ⁻¹'
            {C : G.ComponentCompl (s.sepFinset : Set V) | (C : Set V) ⊆ s.1.2 \ s.1.1}ᶜ =
          {C : G.ComponentCompl (s.rev.sepFinset : Set V) |
            (C : Set V) ⊆ s.rev.1.2 \ s.rev.1.1} := by
        ext C; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
          FiniteOrderSep.rev_fst, FiniteOrderSep.rev_snd]
        have hhom := G.compBondMap_coe_eq_of_eq hsub s.rev_sepFinset.symm C
        rw [hhom]
        rcases s.componentCompl_subset_or_subset (G.compBondMap hsub C) with h1 | h2
        · rw [hhom] at h1
          exact ⟨fun _ ↦ h1, fun _ h2' ↦ let ⟨v, hv⟩ := C.nonempty; (h1 hv).2 (h2' hv).1⟩
        · rw [hhom] at h2
          exact ⟨fun hnot ↦ (hnot h2).elim,
            fun h1' _ ↦ let ⟨v, hv⟩ := C.nonempty; (h1' hv).2 (h2 hv).1⟩
      have hrev_mem :
          {C : G.ComponentCompl (s.rev.sepFinset : Set V) |
            (C : Set V) ⊆ s.rev.1.2 \ s.rev.1.1} ∈ u.1 s.rev.sepFinset ↔
          {C : G.ComponentCompl (s.sepFinset : Set V) | (C : Set V) ⊆ s.1.2 \ s.1.1}ᶜ ∈
            u.1 s.sepFinset := by
        rw [← hset, ← mem_ultrafilterBondMap_iff G hsub, u.bond hsub]
      change ({C : G.ComponentCompl (s.sepFinset : Set V) | (C : Set V) ⊆ s.1.2 \ s.1.1} ∈
            u.1 s.sepFinset ∨
          {C : G.ComponentCompl (s.rev.sepFinset : Set V) |
            (C : Set V) ⊆ s.rev.1.2 \ s.rev.1.1} ∈ u.1 s.rev.sepFinset) ∧
        ¬ ({C : G.ComponentCompl (s.sepFinset : Set V) | (C : Set V) ⊆ s.1.2 \ s.1.1} ∈
            u.1 s.sepFinset ∧
          {C : G.ComponentCompl (s.rev.sepFinset : Set V) |
            (C : Set V) ⊆ s.rev.1.2 \ s.rev.1.1} ∈ u.1 s.rev.sepFinset)
      rw [hrev_mem, Ultrafilter.compl_mem_iff_notMem]; tauto
    · intro s₁ s₂ hle hs₂
      classical
      let Y : Finset V := s₁.sepFinset ∪ s₂.sepFinset
      refine (hmem_of_le_finset s₁ Y Finset.subset_union_left).mpr
        (Filter.mem_of_superset ((hmem_of_le_finset s₂ Y Finset.subset_union_right).mp hs₂)
          fun _ hD _ hv ↦ ⟨hle.2 (hD hv).1, fun hv1A ↦ (hD hv).2 (hle.1 hv1A)⟩)
    · intro σ hσ hfin _
      classical
      let Y : Finset V := hfin.toFinset.biUnion FiniteOrderSep.sepFinset
      have hinter_mem :
          (⋂ s ∈ σ, {D : G.ComponentCompl (Y : Set V) | (D : Set V) ⊆ s.1.2 \ s.1.1}) ∈ u.1 Y :=
        (Filter.biInter_mem hfin).mpr fun s hs ↦ (hmem_of_le_finset s Y
          (Finset.subset_biUnion_of_mem FiniteOrderSep.sepFinset (hfin.mem_toFinset.mpr hs))).mp
          (hσ hs)
      by_contra hfin_int
      rw [Set.not_infinite] at hfin_int
      let Z : Finset V := Y ∪ hfin_int.toFinset
      have hmemZ : G.compBondMap Finset.subset_union_left ⁻¹'
          (⋂ s ∈ σ, {D : G.ComponentCompl (Y : Set V) | (D : Set V) ⊆ s.1.2 \ s.1.1}) ∈ u.1 Z := by
        rwa [← mem_ultrafilterBondMap_iff, u.bond Finset.subset_union_left]
      obtain ⟨E, hE⟩ := Filter.nonempty_of_mem hmemZ
      obtain ⟨v, hvE⟩ := E.nonempty
      have hv_int : v ∈ G.sepStarInterior σ := (mem_sepStarInterior_iff G).mpr fun s hs ↦
        (Set.mem_iInter₂.mp hE s hs
          (E.subset_hom (Finset.coe_subset.mpr Finset.subset_union_left) hvE)).1
      exact E.notMem_of_mem hvE
        (Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_int.mem_toFinset.mpr hv_int)))⟩

lemma ultrafilterLimToInfTangle_def (u : G.UltrafilterLim) (s : G.FiniteOrderSep) :
    s ∈ (G.ultrafilterLimToInfTangle u).1 ↔
      {C : G.ComponentCompl (s.sepFinset : Set V) | (C : Set V) ⊆ s.1.2 \ s.1.1} ∈
        u.1 s.sepFinset := Iff.rfl

@[simp, grind =] lemma mem_ultrafilterLimToInfTangle_iff {u : G.UltrafilterLim}
    {s : G.FiniteOrderSep} :
    s ∈ (G.ultrafilterLimToInfTangle u).1 ↔
      {C : G.ComponentCompl (s.sepFinset : Set V) | (C : Set V) ⊆ s.1.2 \ s.1.1} ∈
        u.1 s.sepFinset := Iff.rfl

@[simp, grind =] lemma ultrafilterLimToInfTangle_infTangleToUltrafilterLim (τ : G.InfTangle) :
    G.ultrafilterLimToInfTangle (G.infTangleToUltrafilterLim τ) = τ := by
  ext s
  simp only [mem_ultrafilterLimToInfTangle_iff, infTangleToUltrafilterLim_apply,
    mem_tangleUltrafilter_iff, canonicalSep_of_finiteOrderSep]

@[simp, grind =] lemma infTangleToUltrafilterLim_ultrafilterLimToInfTangle
    (u : G.UltrafilterLim) :
    G.infTangleToUltrafilterLim (G.ultrafilterLimToInfTangle u) = u := by
  ext X 𝒞
  simp only [infTangleToUltrafilterLim_apply, mem_tangleUltrafilter_iff,
    mem_ultrafilterLimToInfTangle_iff]
  have hsep : (G.canonicalSep X 𝒞).sepFinset = X := G.canonicalSep_sepFinset X 𝒞
  have hsub : X ⊆ (G.canonicalSep X 𝒞).sepFinset := hsep.ge
  have hset : {C : G.ComponentCompl ((G.canonicalSep X 𝒞).sepFinset : Set V) |
      (C : Set V) ⊆ (G.canonicalSep X 𝒞).1.2 \ (G.canonicalSep X 𝒞).1.1} =
      G.compBondMap hsub ⁻¹' 𝒞 := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_preimage, canonicalSep_fst, canonicalSep_snd,
      compUnion_sdiff_finset]
    have hhom := G.compBondMap_coe_eq_of_eq hsub hsep.symm C
    refine ⟨fun hC ↦ ?_, fun hC v hv ↦ ?_⟩
    · obtain ⟨v, hv⟩ := C.nonempty
      obtain ⟨D, hD, hvD⟩ := (mem_compUnion_iff G).mp (hC hv)
      have heq : G.compBondMap hsub C = D :=
        ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨v, hhom.symm ▸ hv, hvD⟩)
      rwa [heq]
    · have hv' : v ∈ (G.compBondMap hsub C : Set V) := hhom.symm ▸ hv
      exact (mem_compUnion_iff G).mpr ⟨G.compBondMap hsub C, hC, hv'⟩
  rw [hset, ← mem_ultrafilterBondMap_iff G hsub, u.bond hsub]

/-- Diestel's bijection $\Theta(G) \simeq \varprojlim_X \mathrm{Ultrafilter}(\mathcal{C}_X)$
between $\aleph_0$-tangles and coherent families of ultrafilters on component spaces. -/
noncomputable def infTangleEquivUltrafilterLim (G : SimpleGraph V) :
    G.InfTangle ≃ G.UltrafilterLim where
  toFun := G.infTangleToUltrafilterLim
  invFun := G.ultrafilterLimToInfTangle
  left_inv := G.ultrafilterLimToInfTangle_infTangleToUltrafilterLim
  right_inv := G.infTangleToUltrafilterLim_ultrafilterLimToInfTangle

lemma infTangleEquivUltrafilterLim_def :
    G.infTangleEquivUltrafilterLim =
      { toFun := G.infTangleToUltrafilterLim
        invFun := G.ultrafilterLimToInfTangle
        left_inv := G.ultrafilterLimToInfTangle_infTangleToUltrafilterLim
        right_inv := G.infTangleToUltrafilterLim_ultrafilterLimToInfTangle } := rfl

@[simp, grind =] lemma infTangleEquivUltrafilterLim_apply (τ : G.InfTangle) :
    G.infTangleEquivUltrafilterLim τ = G.infTangleToUltrafilterLim τ := rfl

@[simp, grind =] lemma infTangleEquivUltrafilterLim_symm_apply (u : G.UltrafilterLim) :
    G.infTangleEquivUltrafilterLim.symm u = G.ultrafilterLimToInfTangle u := rfl

/-- The canonical inverse-limit topology on the tangle space $\Theta(G)$, induced by
`SimpleGraph.infTangleToUltrafilterLim`. -/
instance instTopologicalSpaceInfTangle : TopologicalSpace G.InfTangle :=
  TopologicalSpace.induced G.infTangleToUltrafilterLim inferInstance

/-- **Diestel's inverse-limit homeomorphism**: $\Theta(G) \simeq_{\mathrm{t}}
\varprojlim_{X \in \mathrm{Finset}\ V} \mathrm{Ultrafilter}(\mathcal{C}_X)$. -/
noncomputable def infTangleHomeomorphUltrafilterLim (G : SimpleGraph V) :
    G.InfTangle ≃ₜ G.UltrafilterLim where
  toEquiv := G.infTangleEquivUltrafilterLim
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    change Continuous (G.infTangleToUltrafilterLim ∘ G.ultrafilterLimToInfTangle)
    rw [show G.infTangleToUltrafilterLim ∘ G.ultrafilterLimToInfTangle = id from
      funext G.infTangleToUltrafilterLim_ultrafilterLimToInfTangle]
    exact continuous_id

lemma infTangleHomeomorphUltrafilterLim_def :
    G.infTangleHomeomorphUltrafilterLim =
      { toEquiv := G.infTangleEquivUltrafilterLim
        continuous_toFun := continuous_induced_dom
        continuous_invFun := G.infTangleHomeomorphUltrafilterLim.continuous_invFun } := rfl

@[simp, grind =] lemma infTangleHomeomorphUltrafilterLim_apply (τ : G.InfTangle) :
    G.infTangleHomeomorphUltrafilterLim τ = G.infTangleToUltrafilterLim τ := rfl

@[simp, grind =] lemma infTangleHomeomorphUltrafilterLim_symm_apply (u : G.UltrafilterLim) :
    G.infTangleHomeomorphUltrafilterLim.symm u = G.ultrafilterLimToInfTangle u := rfl

/-- The inverse limit of ultrafilter spaces on component spaces is compact. -/
instance instCompactSpaceUltrafilterLim : CompactSpace G.UltrafilterLim :=
  Topology.compactSpace_directedInverseLimit fun _ _ h ↦ G.continuous_ultrafilterBondMap h

/-- The inverse limit of ultrafilter spaces on component spaces is totally disconnected. -/
instance instTotallyDisconnectedSpaceUltrafilterLim :
    TotallyDisconnectedSpace G.UltrafilterLim :=
  inferInstanceAs (TotallyDisconnectedSpace (Topology.DirectedInverseLimitSet
    (fun X : Finset V ↦ Ultrafilter (G.ComponentCompl (X : Set V)))
    (fun _ _ h ↦ G.ultrafilterBondMap h)))

/-- The tangle space $\Theta(G)$ is compact. -/
instance instCompactSpaceInfTangle : CompactSpace G.InfTangle :=
  G.infTangleHomeomorphUltrafilterLim.symm.compactSpace

/-- The tangle space $\Theta(G)$ is Hausdorff. -/
instance instT2SpaceInfTangle : T2Space G.InfTangle :=
  G.infTangleHomeomorphUltrafilterLim.isEmbedding.t2Space

/-- The tangle space $\Theta(G)$ is totally disconnected. -/
instance instTotallyDisconnectedSpaceInfTangle : TotallyDisconnectedSpace G.InfTangle := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro τ
  refine Set.Subset.antisymm (fun τ' hτ' ↦ ?_) (Set.singleton_subset_iff.mpr mem_connectedComponent)
  have hmap := G.infTangleHomeomorphUltrafilterLim.continuous.mapsTo_connectedComponent τ hτ'
  rw [connectedComponent_eq_singleton] at hmap
  exact Set.mem_singleton_iff.mpr
    (G.infTangleHomeomorphUltrafilterLim.injective (Set.mem_singleton_iff.mp hmap))

/-- The evaluation map $\tau \mapsto U(\tau, X)$ from $\Theta(G)$ to
$\mathrm{Ultrafilter}(\mathcal{C}_X)$ is continuous. -/
@[fun_prop] theorem continuous_tangleUltrafilter (X : Finset V) :
    Continuous (fun τ : G.InfTangle ↦ G.tangleUltrafilter τ X) :=
  (Topology.DirectedInverseLimit.continuous_proj X).comp
    G.infTangleHomeomorphUltrafilterLim.continuous

/-- Every basic tangle cylinder $\{\tau \in \Theta(G) \mid \mathcal{C} \in U(\tau, X)\}$ is
clopen in $\Theta(G)$. -/
theorem isClopen_tangleBasicOpen (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    IsClopen {τ : G.InfTangle | 𝒞 ∈ G.tangleUltrafilter τ X} :=
  ⟨(ultrafilter_isClosed_basic 𝒞).preimage (G.continuous_tangleUltrafilter X),
    (ultrafilter_isOpen_basic 𝒞).preimage (G.continuous_tangleUltrafilter X)⟩

/-- Every basic tangle cylinder $\{\tau \in \Theta(G) \mid \mathcal{C} \in U(\tau, X)\}$ is open
in $\Theta(G)$. -/
theorem isOpen_tangleBasicOpen (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    IsOpen {τ : G.InfTangle | 𝒞 ∈ G.tangleUltrafilter τ X} :=
  (G.isClopen_tangleBasicOpen X 𝒞).isOpen

end CanonicalSepAndUltrafilter

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive nontrivial witness for `SimpleGraph.IsInfTangle` and `SimpleGraph.InfTangle`:
`SimpleGraph.hasse ℤ` admits at least two distinct $\aleph_0$-tangles (the positive and negative
end tangles). -/
theorem exists_two_distinct_infTangle_hasse_int :
    ∃ τ₁ τ₂ : (hasse ℤ).InfTangle, τ₁ ≠ τ₂ ∧
      (hasse ℤ).IsInfTangle τ₁.1 ∧ (hasse ℤ).IsInfTangle τ₂.1 := by
  refine ⟨(hasse ℤ).endTangle hasseIntPosRay.toEnd, (hasse ℤ).endTangle hasseIntNegRay.toEnd, ?_,
    ((hasse ℤ).endTangle hasseIntPosRay.toEnd).2, ((hasse ℤ).endTangle hasseIntNegRay.toEnd).2⟩
  intro heq
  exact not_rayEquiv_hasseIntPosRay_hasseIntNegRay
    (Ray.toEnd_eq_iff.mp (endTangle_injective (G := hasse ℤ) heq))

/-- Negative nontrivial witness for `SimpleGraph.IsInfTangle`: the empty set of separations is not
an $\aleph_0$-tangle of `completeGraph ℕ`. -/
theorem not_isInfTangle_empty_completeGraph_nat : ¬ (completeGraph ℕ).IsInfTangle ∅ := fun h ↦ by
  let s : (completeGraph ℕ).FiniteOrderSep :=
    ⟨(∅, Set.univ), ⟨by simp, fun _ hu ↦ by simp at hu⟩, by simp⟩
  rcases h.1.1.mem_or_rev_mem s with hs | hs <;> exact hs

/-- Negative nontrivial witness for `SimpleGraph.IsInfTangle`: on a finite nontrivial graph such as
`completeGraph (Fin 2)`, no subset of separations is an $\aleph_0$-tangle. -/
theorem not_isInfTangle_completeGraph_fin2 (O : Set (completeGraph (Fin 2)).FiniteOrderSep) :
    ¬ (completeGraph (Fin 2)).IsInfTangle O := fun h ↦ by
  have : Nonempty (completeGraph (Fin 2)).InfTangle := ⟨⟨O, h⟩⟩
  have : Infinite (Fin 2) := infinite_of_nonempty_infTangle (G := completeGraph (Fin 2))
  exact not_finite (Fin 2)

end Witnesses

end SimpleGraph
