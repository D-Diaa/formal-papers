/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.OrderCocycle
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Laminations, Homeomorphism Fixed-Point Classification, and Convergence Groups

This module develops topological interval laminations, the fixed-point classification of
homeomorphisms, three-point rigid Möbius models, and convergence groups on arbitrary
topological spaces, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Lamination intervals, cushions, rainbows, leaves, gaps, and strong transversality**: vertex
   sets `PaperLib.Dynamics.Circle.vertexSet`, cushions `PaperLib.Dynamics.Circle.cushion`, nested
   rainbow sequences `PaperLib.Dynamics.Circle.IsRainbow` / `PaperLib.Dynamics.Circle.HasRainbow`,
   opposite intervals `PaperLib.Dynamics.Circle.opp` ($I^* = S \setminus \overline{I}$), leaf pairs
   `PaperLib.Dynamics.Circle.arcLeafOf`, the `PaperLib.Dynamics.Circle.LiesOn` relation, leaves
   `PaperLib.Dynamics.Circle.IsLeaf`, gaps `PaperLib.Dynamics.Circle.IsGap` and non-leaf gaps
   `PaperLib.Dynamics.Circle.IsNonLeafGap`, endpoint sets `PaperLib.Dynamics.Circle.endpointSet`,
   and strong transversality `PaperLib.Dynamics.Circle.IsStronglyTransverse`.
2. **Fixed-point classification and cusp points**: elliptic, parabolic, and hyperbolic
   homeomorphisms (`PaperLib.Dynamics.Circle.IsEllipticHomeo`,
   `PaperLib.Dynamics.Circle.IsParabolicHomeo`, `PaperLib.Dynamics.Circle.IsHyperbolicHomeo`),
   mutual exclusivity, conjugation and inversion invariance, cusp points
   `PaperLib.Dynamics.Circle.IsCuspPoint`, and concrete examples on `ℝ`, `Circle`, and
   `UnitAddCircle`.
3. **Three-point rigidity, Möbius subgroups, and convergence groups**: three-point rigid subgroups
   `PaperLib.Dynamics.Circle.IsThreePointRigidGroup`, Möbius elements and subgroups
   (`PaperLib.Dynamics.Circle.IsMobiusElement`, `PaperLib.Dynamics.Circle.IsMobiusLikeSubgroup`,
   `PaperLib.Dynamics.Circle.IsMobiusSubgroup`), fixed-point trichotomy for Möbius elements,
   subindices `PaperLib.Dynamics.Circle.IsSubindex`, collapsing subsequences
   `PaperLib.Dynamics.Circle.IsCollapseSubseq`, convergence sequences
   (`PaperLib.Dynamics.Circle.HasConvergenceProperty`,
   `PaperLib.Dynamics.Circle.IsHereditaryConvergenceSeq`), convergence groups
   `PaperLib.Dynamics.Circle.IsConvergenceGroup`, and the integer shift action
   `PaperLib.Dynamics.Circle.onePointShiftHom` on `OnePoint ℤ` alongside `ℝ` counterexamples.

## Main definitions

- `PaperLib.Dynamics.Circle.vertexSet`, `PaperLib.Dynamics.Circle.cushion`,
  `PaperLib.Dynamics.Circle.IsRainbow`, `PaperLib.Dynamics.Circle.HasRainbow`,
  `PaperLib.Dynamics.Circle.opp`, `PaperLib.Dynamics.Circle.arcLeafOf`,
  `PaperLib.Dynamics.Circle.LiesOn`, `PaperLib.Dynamics.Circle.IsLeaf`,
  `PaperLib.Dynamics.Circle.IsGap`, `PaperLib.Dynamics.Circle.IsNonLeafGap`,
  `PaperLib.Dynamics.Circle.endpointSet`, `PaperLib.Dynamics.Circle.IsStronglyTransverse`:
  lamination interval systems, opposite intervals, leaves, gaps, endpoints, and transversality.
- `PaperLib.Dynamics.Circle.IsEllipticHomeo`, `PaperLib.Dynamics.Circle.IsParabolicHomeo`,
  `PaperLib.Dynamics.Circle.IsHyperbolicHomeo`, `PaperLib.Dynamics.Circle.IsCuspPoint`:
  fixed-point classification of self-homeomorphisms and cusp points of subgroups.
- `PaperLib.Dynamics.Circle.IsThreePointRigidGroup`, `PaperLib.Dynamics.Circle.IsMobiusElement`,
  `PaperLib.Dynamics.Circle.IsMobiusLikeSubgroup`, `PaperLib.Dynamics.Circle.IsMobiusSubgroup`,
  `PaperLib.Dynamics.Circle.IsSubindex`, `PaperLib.Dynamics.Circle.IsCollapseSubseq`,
  `PaperLib.Dynamics.Circle.HasConvergenceProperty`,
  `PaperLib.Dynamics.Circle.IsHereditaryConvergenceSeq`,
  `PaperLib.Dynamics.Circle.IsConvergenceGroup`, `PaperLib.Dynamics.Circle.onePointShiftHom`:
  three-point rigid Möbius models, collapsing subsequences, and convergence groups.

## Main results

- `PaperLib.Dynamics.Circle.IsRainbow.mem_cushion_of_le`,
  `PaperLib.Dynamics.Circle.isRainbow_iff_succ`, `PaperLib.Dynamics.Circle.subset_opp_iff_disjoint`,
  `PaperLib.Dynamics.Circle.image_opp`, `PaperLib.Dynamics.Circle.liesOn_image_iff`,
  `PaperLib.Dynamics.Circle.endpointSet_union`,
  `PaperLib.Dynamics.Circle.IsStronglyTransverse.symm`: structural properties of rainbows,
  opposite intervals, leaves, endpoints, and strong transversality.
- `PaperLib.Dynamics.Circle.fixedPoints_conj`,
  `PaperLib.Dynamics.Circle.isEllipticHomeo_conj_iff`,
  `PaperLib.Dynamics.Circle.isParabolicHomeo_conj_iff`,
  `PaperLib.Dynamics.Circle.isHyperbolicHomeo_conj_iff`,
  `PaperLib.Dynamics.Circle.isCuspPoint_apply_of_mem`,
  `PaperLib.Dynamics.Circle.isParabolicHomeo_circleSqMap`: conjugation/inversion invariance and
  classification of circle homeomorphisms.
- `PaperLib.Dynamics.Circle.IsMobiusElement.fixedPoints_trichotomy`,
  `PaperLib.Dynamics.Circle.IsCollapseSubseq.tendsto_apply_of_tendsto`,
  `PaperLib.Dynamics.Circle.IsConvergenceGroup.isHereditaryConvergenceSeq`,
  `PaperLib.Dynamics.Circle.isThreePointRigidGroup_range_onePointShiftHom`,
  `PaperLib.Dynamics.Circle.isConvergenceGroup_range_onePointShiftHom`,
  `PaperLib.Dynamics.Circle.not_isConvergenceGroup_top_real`: Möbius trichotomy, pointwise
  convergence along collapsing subsequences, `OnePoint ℤ` convergence group witness, and
  non-convergence on `ℝ`.

## References

- [É. Ghys, *Groupes d'homéomorphismes du cercle et cohomologie bornée*][ghys87:groupes],
  Contemporary Mathematics **58** (1987), Part III, 81–106, doi:10.1090/conm/058.3/893858.
- F. W. Gehring and G. J. Martin, *Discrete quasiconformal groups I*, Proc. London Math. Soc. (3)
  **55** (1987), no. 2, 331–358.
- P. Tukia, *Convergence groups and Gromov's metric hyperbolic spaces*, New Zealand J. Math.
  **23** (1994), no. 2, 157–187.
- D. Gabai, *Convergence groups are Fuchsian groups*, Ann. of Math. (2) **136** (1992), no. 3,
  447–510.
- D. Calegari, *Foliations and the Geometry of 3-Manifolds*, Oxford Mathematical Monographs,
  Oxford University Press, Oxford, 2007, Chapters 2 and 8.
- [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Heldermann Verlag, Berlin,
  ISBN 3-88538-006-4, MR1039321.
- [J. R. Munkres, *Topology*][Munkres2000] (2000), 2nd ed., Prentice Hall, Upper Saddle River, NJ,
  ISBN 0-13-181629-2.

## Tags

lamination, circle homeomorphism, elliptic, parabolic, hyperbolic, cusp point,
convergence group, three-point rigidity
-/

public section

namespace PaperLib.Dynamics.Circle

open _root_.Dynamics (circleSqMap circleSqMap_coe circleSqMap_ne_id
  isOrientationPreservingCircleHomeo_addLeft isOrientationPreservingCircleHomeo_circleSqMap)

section LaminationTransversalityAndRainbows

variable {S : Type*}

/-- The vertex set $v(\mathcal{G}) = S \setminus \bigcup_{I \in \mathcal{G}} I$ of $\mathcal{G}$.
-/
def vertexSet (G : Set (Set S)) : Set S :=
  (⋃ I ∈ G, I)ᶜ

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.vertexSet`. -/
lemma vertexSet_def (G : Set (Set S)) : vertexSet G = (⋃ I ∈ G, I)ᶜ := by rfl

/-- Membership characterization of `PaperLib.Dynamics.Circle.vertexSet`. -/
lemma mem_vertexSet_iff {G : Set (Set S)} {x : S} :
    x ∈ vertexSet G ↔ ∀ I ∈ G, x ∉ I := by
  simp [vertexSet]

/-- The vertex set of the empty family is the entire ambient set. -/
@[simp] theorem vertexSet_empty : vertexSet (∅ : Set (Set S)) = Set.univ := by
  ext x
  simp [mem_vertexSet_iff]

/-- Taking vertex sets reverses inclusion of set families. -/
@[gcongr] theorem vertexSet_anti {G₁ G₂ : Set (Set S)} (h : G₁ ⊆ G₂) :
    vertexSet G₂ ⊆ vertexSet G₁ := by
  intro x hx
  rw [mem_vertexSet_iff] at hx ⊢
  intro I hI
  exact hx I (h hI)

/-- The cushion $C_p^I(\mathcal{L}) = \{J \in \mathcal{L} : p \in J \subseteq I\}$ at $(I, p)$. -/
def cushion (L : Set (Set S)) (I : Set S) (p : S) : Set (Set S) :=
  {J : Set S | J ∈ L ∧ p ∈ J ∧ J ⊆ I}

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.cushion`. -/
lemma cushion_def (L : Set (Set S)) (I : Set S) (p : S) :
    cushion L I p = {J : Set S | J ∈ L ∧ p ∈ J ∧ J ⊆ I} := by rfl

/-- Membership characterization of `PaperLib.Dynamics.Circle.cushion`. -/
lemma mem_cushion_iff {L : Set (Set S)} {I J : Set S} {p : S} :
    J ∈ cushion L I p ↔ J ∈ L ∧ p ∈ J ∧ J ⊆ I := Iff.rfl

/-- The cushion of the empty family is empty. -/
@[simp] theorem cushion_empty (I : Set S) (p : S) :
    cushion (∅ : Set (Set S)) I p = ∅ := by
  ext J
  simp [mem_cushion_iff]

/-- Cushions are monotone in the ambient family $\mathcal{L}$. -/
@[gcongr] theorem cushion_mono_left {L₁ L₂ : Set (Set S)} (h : L₁ ⊆ L₂) (I : Set S) (p : S) :
    cushion L₁ I p ⊆ cushion L₂ I p := by
  intro J hJ
  exact ⟨h hJ.1, hJ.2.1, hJ.2.2⟩

/-- Cushions are monotone in the bounding set $I$. -/
@[gcongr] theorem cushion_mono_right (L : Set (Set S)) {I₁ I₂ : Set S} (h : I₁ ⊆ I₂) (p : S) :
    cushion L I₁ p ⊆ cushion L I₂ p := by
  intro J hJ
  exact ⟨hJ.1, hJ.2.1, hJ.2.2.trans h⟩

/-- Sequence $(I_n)$ in $\mathcal{L}$ with $I_{n+1} \subseteq I_n$ and $\bigcap_n I_n = \{p\}$. -/
def IsRainbow (L : Set (Set S)) (p : S) (I : ℕ → Set S) : Prop :=
  (∀ n, I n ∈ L) ∧ Antitone I ∧ (⋂ n, I n) = {p}

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsRainbow`. -/
lemma isRainbow_iff {L : Set (Set S)} {p : S} {I : ℕ → Set S} :
    IsRainbow L p I ↔ (∀ n, I n ∈ L) ∧ Antitone I ∧ (⋂ n, I n) = {p} := Iff.rfl

/-- Every term of a rainbow in $\mathcal{L}$ belongs to $\mathcal{L}$. -/
theorem IsRainbow.mem {L : Set (Set S)} {p : S} {I : ℕ → Set S}
    (hI : IsRainbow L p I) (n : ℕ) : I n ∈ L :=
  hI.1 n

/-- A rainbow sequence is antitone under set inclusion. -/
theorem IsRainbow.antitone {L : Set (Set S)} {p : S} {I : ℕ → Set S}
    (hI : IsRainbow L p I) : Antitone I :=
  hI.2.1

/-- The intersection of all terms of a rainbow at $p$ equals $\{p\}$. -/
theorem IsRainbow.iInter_eq {L : Set (Set S)} {p : S} {I : ℕ → Set S}
    (hI : IsRainbow L p I) : (⋂ n, I n) = {p} :=
  hI.2.2

/-- Every term $I_n$ of a rainbow at $p$ contains $p$. -/
theorem IsRainbow.mem_of_nat {L : Set (Set S)} {p : S} {I : ℕ → Set S}
    (hI : IsRainbow L p I) (n : ℕ) : p ∈ I n :=
  Set.mem_iInter.mp (hI.iInter_eq.symm ▸ Set.mem_singleton p) n

/-- A rainbow in a smaller family $\mathcal{L}_1 \subseteq \mathcal{L}_2$ remains a rainbow in
$\mathcal{L}_2$. -/
theorem IsRainbow.mono {L₁ L₂ : Set (Set S)} (hL : L₁ ⊆ L₂) {p : S} {I : ℕ → Set S}
    (hI : IsRainbow L₁ p I) : IsRainbow L₂ p I :=
  ⟨fun n ↦ hL (hI.mem n), hI.antitone, hI.iInter_eq⟩

/-- Stepwise characterization of `IsRainbow` via $I_{n+1} \subseteq I_n$ for all $n$. -/
theorem isRainbow_iff_succ {L : Set (Set S)} {p : S} {I : ℕ → Set S} :
    IsRainbow L p I ↔ (∀ n, I n ∈ L) ∧ (∀ n, I (n + 1) ⊆ I n) ∧ (⋂ n, I n) = {p} :=
  and_congr_right' (and_congr_left'
    ⟨fun h n ↦ h (Nat.le_succ n), fun h ↦ antitone_nat_of_succ_le h⟩)

/-- Every term $I_n$ of a rainbow at $p$ with $k \le n$ belongs to the cushion $C_p^{I_k}$. -/
theorem IsRainbow.mem_cushion_of_le {L : Set (Set S)} {p : S} {I : ℕ → Set S}
    (hI : IsRainbow L p I) {k n : ℕ} (hkn : k ≤ n) : I n ∈ cushion L (I k) p :=
  ⟨hI.mem n, hI.mem_of_nat n, hI.antitone hkn⟩

/-- A point $p \in S$ has a rainbow in $\mathcal{L}$ if a rainbow sequence at $p$ exists. -/
def HasRainbow (L : Set (Set S)) (p : S) : Prop :=
  ∃ I : ℕ → Set S, IsRainbow L p I

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.HasRainbow`. -/
lemma hasRainbow_iff {L : Set (Set S)} {p : S} :
    HasRainbow L p ↔ ∃ I : ℕ → Set S, IsRainbow L p I := Iff.rfl

/-- Having a rainbow is monotone under enlargement of the set family $\mathcal{L}$. -/
theorem HasRainbow.mono {L₁ L₂ : Set (Set S)} (hL : L₁ ⊆ L₂) {p : S}
    (hp : HasRainbow L₁ p) : HasRainbow L₂ p :=
  let ⟨I, hI⟩ := hp
  ⟨I, hI.mono hL⟩

/-- Nested closed intervals $[-(n+1)^{-1}, (n+1)^{-1}]$ form a rainbow at $0 \in \mathbb{R}$. -/
theorem isRainbow_Icc_inv_succ :
    IsRainbow (Set.range fun n : ℕ ↦ Set.Icc (-(n + 1 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹)) (0 : ℝ)
      (fun n : ℕ ↦ Set.Icc (-(n + 1 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹)) := by
  -- Step 1: Membership in the range and antitonicity follow from monotonicity of `(n + 1)⁻¹`.
  refine ⟨Set.mem_range_self, fun m n hmn x hx ↦ ?_,
    Set.Subset.antisymm (fun x hx ↦ ?_) (by
      rintro x rfl
      exact Set.mem_iInter.mpr fun n ↦ ⟨neg_nonpos.mpr (by positivity), by positivity⟩)⟩
  · have hle : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- Step 2: Any nonzero point escapes `[-(n + 1)⁻¹, (n + 1)⁻¹]` for sufficiently large `n`.
  · rw [Set.mem_singleton_iff]
    by_contra hx0
    obtain ⟨n, hn⟩ := exists_nat_gt |x|⁻¹
    have habs : |x| ≤ ((n : ℝ) + 1)⁻¹ := abs_le.mpr (Set.mem_iInter.mp hx n)
    linarith [inv_lt_of_inv_lt₀ (abs_pos.mpr hx0) (by linarith : |x|⁻¹ < (n : ℝ) + 1)]

/-- Point $0 \in \mathbb{R}$ has a rainbow in $\{[-(n+1)^{-1}, (n+1)^{-1}]\}_{n \in \mathbb{N}}$. -/
theorem hasRainbow_range_Icc_inv_succ :
    HasRainbow (Set.range fun n : ℕ ↦ Set.Icc (-(n + 1 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹)) (0 : ℝ) :=
  ⟨_, isRainbow_Icc_inv_succ⟩

/-- The constant empty sequence is never a rainbow at any point $p \in S$. -/
theorem not_isRainbow_const_empty (L : Set (Set S)) (p : S) : ¬ IsRainbow L p (fun _ ↦ ∅) := by
  rintro ⟨_, _, hInter⟩
  rw [Set.iInter_const] at hInter
  exact Set.singleton_ne_empty p hInter.symm

/-- On any nontrivial type $S$, no point $p \in S$ has a rainbow in $\{S\}$. -/
theorem not_hasRainbow_singleton_univ [Nontrivial S] (p : S) :
    ¬ HasRainbow ({Set.univ} : Set (Set S)) p := by
  rintro ⟨I, hmem, _, hInter⟩
  obtain ⟨q, hqp⟩ := exists_ne p
  exact hqp (Set.mem_singleton_iff.mp (hInter ▸ Set.mem_iInter.mpr fun n ↦ by
    rw [Set.mem_singleton_iff.mp (hmem n)]
    trivial))

end LaminationTransversalityAndRainbows

section TopologicalLaminationIntervals

variable {S : Type*} [TopologicalSpace S]

/-- Opposite interval $I^* = S \setminus \overline{I}$ of a subset $I \subseteq S$. -/
def opp (I : Set S) : Set S :=
  (closure I)ᶜ

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.opp`. -/
lemma opp_def (I : Set S) : opp I = (closure I)ᶜ := by rfl

/-- Membership characterization of `PaperLib.Dynamics.Circle.opp`. -/
@[simp, grind =] lemma mem_opp_iff {I : Set S} {x : S} : x ∈ opp I ↔ x ∉ closure I := Iff.rfl

/-- The opposite interval of the empty set is `Set.univ`. -/
@[simp] theorem opp_empty : opp (∅ : Set S) = Set.univ := by
  simp [opp]

/-- The opposite interval of `Set.univ` is empty. -/
@[simp] theorem opp_univ : opp (Set.univ : Set S) = ∅ := by
  simp [opp]

/-- Taking the closure first does not change the opposite interval. -/
@[simp] theorem opp_closure (I : Set S) : opp (closure I) = opp I := by
  simp [opp]

/-- Every opposite interval `opp I` is open. -/
theorem isOpen_opp (I : Set S) : IsOpen (opp I) :=
  isClosed_closure.isOpen_compl

/-- The opposite-interval operation `opp` is antitone with respect to set inclusion. -/
@[gcongr] theorem opp_anti {I J : Set S} (h : I ⊆ J) : opp J ⊆ opp I :=
  Set.compl_subset_compl.mpr (closure_mono h)

/-- Every subset $I \subseteq S$ is disjoint from its opposite interval `opp I`. -/
theorem disjoint_opp_right (I : Set S) : Disjoint I (opp I) :=
  Set.disjoint_left.mpr fun _ hx hxo ↦ hxo (subset_closure hx)

/-- Every subset $I \subseteq S$ has empty intersection with its opposite interval $I^*$. -/
@[simp, grind =] theorem inter_opp_self (I : Set S) : I ∩ opp I = ∅ :=
  (disjoint_opp_right I).inter_eq

/-- An open set $I \subseteq S$ is contained in `opp J` iff $I$ and $J$ are disjoint. -/
theorem subset_opp_iff_disjoint {I J : Set S} (hI : IsOpen I) : I ⊆ opp J ↔ Disjoint I J := by
  rw [opp, Set.subset_compl_comm, ← Set.subset_compl_iff_disjoint_left]
  exact ⟨fun h ↦ subset_closure.trans h, fun h ↦ closure_minimal h hI.isClosed_compl⟩

/-- Every homeomorphism $f : S \simeq_t S$ commutes with the opposite-interval operation `opp`. -/
theorem image_opp (f : S ≃ₜ S) (I : Set S) : f '' opp I = opp (f '' I) := by
  rw [opp, opp, f.image_compl, f.image_closure]

/-- The unordered leaf pair $\ell(I) = \{I, I^*\}$ associated with $I \subseteq S$. -/
def arcLeafOf (I : Set S) : Set (Set S) :=
  {I, opp I}

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.arcLeafOf`. -/
lemma arcLeafOf_def (I : Set S) : arcLeafOf I = {I, opp I} := by rfl

/-- Membership characterization of `PaperLib.Dynamics.Circle.arcLeafOf`. -/
@[simp, grind =] lemma mem_arcLeafOf_iff {I J : Set S} :
    J ∈ arcLeafOf I ↔ J = I ∨ J = opp I := Iff.rfl

/-- Leaf $\ell(I) = \{I, I^*\}$ lies on $J \subseteq S$ if $I \subseteq J$ or $I^* \subseteq J$. -/
def LiesOn (I J : Set S) : Prop :=
  I ⊆ J ∨ opp I ⊆ J

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.LiesOn`. -/
lemma liesOn_iff {I J : Set S} : LiesOn I J ↔ I ⊆ J ∨ opp I ⊆ J := Iff.rfl

/-- The `LiesOn` relation is invariant under every homeomorphism $f : S \simeq_t S$. -/
theorem liesOn_image_iff (f : S ≃ₜ S) (I J : Set S) : LiesOn (f '' I) (f '' J) ↔ LiesOn I J := by
  simp only [LiesOn, ← image_opp, Set.image_subset_image_iff f.injective]

/-- On $\mathbb{R}$, $\ell((0, 1))$ lies on $(-1, \infty)$. -/
theorem liesOn_Ioo_Ioi : LiesOn (Set.Ioo (0 : ℝ) 1) (Set.Ioi (-1 : ℝ)) :=
  Or.inl fun _ hx ↦ Set.mem_Ioi.mpr (by linarith [hx.1])

/-- On $\mathbb{R}$, $\ell((0, 2))$ does not lie on the overlapping interval $(1, 3)$. -/
theorem not_liesOn_Ioo_Ioo : ¬ LiesOn (Set.Ioo (0 : ℝ) 2) (Set.Ioo (1 : ℝ) 3) := by
  rintro (h | h)
  · linarith [(h (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 2)).1]
  · have hmem : (-1 : ℝ) ∈ Set.Ioo 1 3 := h fun hc ↦ by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 2)] at hc
      linarith [hc.1]
    linarith [hmem.1]

/-- Family $\mathcal{G}$ equal to $\ell(I) = \{I, I^*\}$ for some $I \in \mathcal{L}$. -/
def IsLeaf (L : Set (Set S)) (G : Set (Set S)) : Prop :=
  ∃ I ∈ L, G = arcLeafOf I

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsLeaf`. -/
lemma isLeaf_iff {L G : Set (Set S)} : IsLeaf L G ↔ ∃ I ∈ L, G = arcLeafOf I := Iff.rfl

/-- On $\mathbb{R}$, $\ell((0, 1))$ is a leaf of $\{(0, 1), (0, 1)^*\}$. -/
theorem isLeaf_arcLeafOf_Ioo :
    IsLeaf {Set.Ioo (0 : ℝ) 1, opp (Set.Ioo (0 : ℝ) 1)} (arcLeafOf (Set.Ioo (0 : ℝ) 1)) :=
  ⟨Set.Ioo 0 1, Or.inl rfl, rfl⟩

/-- On $\mathbb{R}$, the singleton family $\{(0, 1)\}$ is not a leaf of itself. -/
theorem not_isLeaf_singleton_Ioo : ¬ IsLeaf {Set.Ioo (0 : ℝ) 1} {Set.Ioo (0 : ℝ) 1} := by
  rintro ⟨I, hI, heq⟩
  rw [Set.mem_singleton_iff] at hI
  subst hI
  have h2 : (2 : ℝ) ∈ opp (Set.Ioo (0 : ℝ) 1) := by
    rw [mem_opp_iff, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact fun h ↦ by linarith [h.2]
  have hmem : opp (Set.Ioo (0 : ℝ) 1) ∈ ({Set.Ioo (0 : ℝ) 1} : Set (Set ℝ)) := heq ▸ Or.inr rfl
  rw [Set.mem_singleton_iff.mp hmem] at h2
  linarith [h2.2]

/-- Pairwise disjoint $\mathcal{G} \subseteq \mathcal{L}$ on which every $\ell(I)$ lies. -/
def IsGap (L : Set (Set S)) (G : Set (Set S)) : Prop :=
  G ⊆ L ∧ G.Pairwise Disjoint ∧ ∀ I ∈ L, ∃ J ∈ G, LiesOn I J

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsGap`. -/
lemma isGap_iff {L G : Set (Set S)} :
    IsGap L G ↔ G ⊆ L ∧ G.Pairwise Disjoint ∧ ∀ I ∈ L, ∃ J ∈ G, LiesOn I J := Iff.rfl

/-- A gap $\mathcal{G}$ of $\mathcal{L}$ is a non-leaf gap if it is not a leaf of $\mathcal{L}$. -/
def IsNonLeafGap (L : Set (Set S)) (G : Set (Set S)) : Prop :=
  IsGap L G ∧ ¬ IsLeaf L G

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsNonLeafGap`. -/
lemma isNonLeafGap_iff {L G : Set (Set S)} :
    IsNonLeafGap L G ↔ IsGap L G ∧ ¬ IsLeaf L G := Iff.rfl

/-- On $\mathbb{R}$, $\ell((0, 1))$ is a gap of $\{(0, 1), (0, 1)^*\}$. -/
theorem isGap_arcLeafOf_Ioo :
    IsGap {Set.Ioo (0 : ℝ) 1, opp (Set.Ioo (0 : ℝ) 1)} (arcLeafOf (Set.Ioo (0 : ℝ) 1)) := by
  refine ⟨Set.Subset.rfl, ?_, fun I hI ↦ ⟨I, hI, Or.inl Set.Subset.rfl⟩⟩
  rintro I (rfl | rfl) J (rfl | rfl) hIJ
  exacts [(hIJ rfl).elim, disjoint_opp_right _, (disjoint_opp_right _).symm, (hIJ rfl).elim]

/-- On $\mathbb{R}$, the overlapping pair $\{(0, 2), (1, 3)\}$ is not a gap of itself. -/
theorem not_isGap_overlapping_Ioo :
    ¬ IsGap {Set.Ioo (0 : ℝ) 2, Set.Ioo (1 : ℝ) 3} {Set.Ioo (0 : ℝ) 2, Set.Ioo (1 : ℝ) 3} := by
  rintro ⟨_, hdisj, _⟩
  refine Set.disjoint_left.mp (hdisj (Or.inl rfl) (Or.inr rfl) fun heq ↦ ?_)
    (by norm_num : (3 / 2 : ℝ) ∈ Set.Ioo 0 2) (by norm_num)
  linarith [(heq ▸ (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 2)).1]

/-- On $\mathbb{R}$, the singleton family $\{(0, 1)\}$ is a non-leaf gap of itself. -/
theorem isNonLeafGap_singleton_Ioo : IsNonLeafGap {Set.Ioo (0 : ℝ) 1} {Set.Ioo (0 : ℝ) 1} :=
  ⟨⟨Set.Subset.rfl, Set.pairwise_singleton _ _, fun I hI ↦ ⟨I, hI, Or.inl Set.Subset.rfl⟩⟩,
    not_isLeaf_singleton_Ioo⟩

/-- On $\mathbb{R}$, $\ell((0, 1))$ is not a non-leaf gap of $\{(0, 1), (0, 1)^*\}$. -/
theorem not_isNonLeafGap_arcLeafOf_Ioo :
    ¬ IsNonLeafGap {Set.Ioo (0 : ℝ) 1, opp (Set.Ioo (0 : ℝ) 1)} (arcLeafOf (Set.Ioo (0 : ℝ) 1)) :=
  fun h ↦ h.2 isLeaf_arcLeafOf_Ioo

/-- Endpoint set $E(\mathcal{L}) = \bigcup_{I \in \mathcal{L}} v(\ell(I))$ of $\mathcal{L}$. -/
def endpointSet (L : Set (Set S)) : Set S :=
  ⋃ I ∈ L, vertexSet (arcLeafOf I)

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.endpointSet`. -/
lemma endpointSet_def (L : Set (Set S)) :
    endpointSet L = ⋃ I ∈ L, vertexSet (arcLeafOf I) := by rfl

/-- Membership characterization of `PaperLib.Dynamics.Circle.endpointSet`. -/
lemma mem_endpointSet_iff {L : Set (Set S)} {x : S} :
    x ∈ endpointSet L ↔ ∃ I ∈ L, x ∉ I ∧ x ∉ opp I := by
  simp only [endpointSet, Set.mem_iUnion, exists_prop, mem_vertexSet_iff, mem_arcLeafOf_iff]
  exact ⟨fun ⟨I, hI, hx⟩ ↦ ⟨I, hI, hx I (Or.inl rfl), hx (opp I) (Or.inr rfl)⟩,
    fun ⟨I, hI, hx₁, hx₂⟩ ↦ ⟨I, hI, by rintro J (rfl | rfl); exacts [hx₁, hx₂]⟩⟩

/-- The endpoint set of the empty family is empty. -/
@[simp] theorem endpointSet_empty : endpointSet (∅ : Set (Set S)) = ∅ := by
  ext x
  simp [mem_endpointSet_iff]

/-- Endpoint sets distribute over binary unions: $E(\mathcal{L}_1 \cup \mathcal{L}_2) =
E(\mathcal{L}_1) \cup E(\mathcal{L}_2)$. -/
@[simp, grind =] theorem endpointSet_union (L₁ L₂ : Set (Set S)) :
    endpointSet (L₁ ∪ L₂) = endpointSet L₁ ∪ endpointSet L₂ := by
  ext x
  simp only [mem_endpointSet_iff, Set.mem_union]
  exact ⟨fun ⟨I, hI, hx⟩ ↦ hI.imp (⟨I, ·, hx⟩) (⟨I, ·, hx⟩),
    fun h ↦ h.elim (fun ⟨I, hI, hx⟩ ↦ ⟨I, Or.inl hI, hx⟩) (fun ⟨I, hI, hx⟩ ↦ ⟨I, Or.inr hI, hx⟩)⟩

/-- Endpoint sets are monotone under inclusion of interval families. -/
@[gcongr] theorem endpointSet_mono {L₁ L₂ : Set (Set S)} (h : L₁ ⊆ L₂) :
    endpointSet L₁ ⊆ endpointSet L₂ := by
  intro x hx
  rcases mem_endpointSet_iff.mp hx with ⟨I, hI, hxI⟩
  exact mem_endpointSet_iff.mpr ⟨I, h hI, hxI⟩

/-- Interval families $\mathcal{L}_1, \mathcal{L}_2$ with disjoint endpoint sets. -/
def IsStronglyTransverse (L₁ L₂ : Set (Set S)) : Prop :=
  Disjoint (endpointSet L₁) (endpointSet L₂)

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsStronglyTransverse`. -/
lemma isStronglyTransverse_iff {L₁ L₂ : Set (Set S)} :
    IsStronglyTransverse L₁ L₂ ↔ Disjoint (endpointSet L₁) (endpointSet L₂) := Iff.rfl

/-- Strong transversality of interval families is symmetric. -/
theorem IsStronglyTransverse.symm {L₁ L₂ : Set (Set S)} (h : IsStronglyTransverse L₁ L₂) :
    IsStronglyTransverse L₂ L₁ := Disjoint.symm h

/-- Strong transversality is preserved under passing to subfamilies. -/
theorem IsStronglyTransverse.mono {L₁' L₁ L₂' L₂ : Set (Set S)} (h₁ : L₁' ⊆ L₁) (h₂ : L₂' ⊆ L₂)
    (h : IsStronglyTransverse L₁ L₂) : IsStronglyTransverse L₁' L₂' :=
  Disjoint.mono (endpointSet_mono h₁) (endpointSet_mono h₂) h

/-- Half-rays $\{(0, \infty)\}$ and $\{(1, \infty)\}$ on $\mathbb{R}$ are strongly transverse. -/
theorem isStronglyTransverse_singleton_Ioi :
    IsStronglyTransverse ({Set.Ioi (0 : ℝ)} : Set (Set ℝ)) {Set.Ioi (1 : ℝ)} := by
  rw [isStronglyTransverse_iff, Set.disjoint_left]
  rintro x hx0 hx1
  rcases mem_endpointSet_iff.mp hx0 with ⟨_, rfl, hxI, hxIo⟩
  rcases mem_endpointSet_iff.mp hx1 with ⟨_, rfl, hxJ, hxJo⟩
  simp only [mem_opp_iff, closure_Ioi, Set.mem_Ioi, Set.mem_Ici, not_lt, not_le] at *
  linarith

/-- The family $\{(0, \infty)\}$ on $\mathbb{R}$ is not strongly transverse to itself. -/
theorem not_isStronglyTransverse_self_singleton_Ioi :
    ¬ IsStronglyTransverse ({Set.Ioi (0 : ℝ)} : Set (Set ℝ)) {Set.Ioi (0 : ℝ)} := by
  rw [isStronglyTransverse_iff, Set.not_disjoint_iff]
  exact ⟨0, mem_endpointSet_iff.mpr ⟨Set.Ioi 0, rfl, by simp, by simp [closure_Ioi]⟩,
    mem_endpointSet_iff.mpr ⟨Set.Ioi 0, rfl, by simp, by simp [closure_Ioi]⟩⟩

end TopologicalLaminationIntervals

section CircleHomeoClassificationAndConvergenceGroups

open Filter Function Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- The fixed-point set of an inverse homeomorphism $g^{-1}$ equals that of $g$. -/
theorem fixedPoints_homeomorph_inv (g : X ≃ₜ X) :
    Function.fixedPoints ⇑g⁻¹ = Function.fixedPoints ⇑g := by
  ext x
  simp only [Function.mem_fixedPoints, IsFixedPt]
  exact ⟨fun h ↦ by simpa using (congr_arg g h).symm,
    fun h ↦ by simpa using (congr_arg g.symm h).symm⟩

/-- Fixed-point set under conjugation: $\mathrm{Fix}_{h g h^{-1}} = h(\mathrm{Fix}_g)$. -/
theorem fixedPoints_conj (h g : X ≃ₜ X) :
    Function.fixedPoints ⇑(h * g * h⁻¹) = h '' Function.fixedPoints ⇑g := by
  ext y
  simp only [Function.mem_fixedPoints, IsFixedPt, Homeomorph.mul_apply, mem_image]
  exact ⟨fun hy ↦ ⟨h.symm y, by simpa using congr_arg h.symm hy, h.apply_symm_apply y⟩,
    by rintro ⟨x, hx, rfl⟩; simp [hx]⟩

/-- Nontrivial homeomorphism $g : X \simeq_t X$ with empty fixed-point set. -/
def IsEllipticHomeo (g : X ≃ₜ X) : Prop :=
  g ≠ 1 ∧ Function.fixedPoints g = ∅

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsEllipticHomeo`. -/
lemma isEllipticHomeo_iff {g : X ≃ₜ X} :
    IsEllipticHomeo g ↔ g ≠ 1 ∧ Function.fixedPoints g = ∅ := Iff.rfl

/-- An elliptic homeomorphism is nontrivial. -/
theorem IsEllipticHomeo.ne_one {g : X ≃ₜ X} (hg : IsEllipticHomeo g) : g ≠ 1 :=
  hg.1

/-- An elliptic homeomorphism has empty fixed-point set. -/
theorem IsEllipticHomeo.fixedPoints_eq_empty {g : X ≃ₜ X} (hg : IsEllipticHomeo g) :
    Function.fixedPoints g = ∅ :=
  hg.2

/-- Nontrivial homeomorphism $g : X \simeq_t X$ with singleton fixed-point set $\{p\}$. -/
def IsParabolicHomeo (g : X ≃ₜ X) : Prop :=
  g ≠ 1 ∧ ∃ p : X, Function.fixedPoints g = {p}

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsParabolicHomeo`. -/
lemma isParabolicHomeo_iff {g : X ≃ₜ X} :
    IsParabolicHomeo g ↔ g ≠ 1 ∧ ∃ p : X, Function.fixedPoints g = {p} := Iff.rfl

/-- A parabolic homeomorphism is nontrivial. -/
theorem IsParabolicHomeo.ne_one {g : X ≃ₜ X} (hg : IsParabolicHomeo g) : g ≠ 1 :=
  hg.1

/-- Nontrivial homeomorphism $g : X \simeq_t X$ fixing two distinct points $\{p, q\}$. -/
def IsHyperbolicHomeo (g : X ≃ₜ X) : Prop :=
  g ≠ 1 ∧ ∃ p q : X, p ≠ q ∧ Function.fixedPoints g = {p, q}

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsHyperbolicHomeo`. -/
lemma isHyperbolicHomeo_iff {g : X ≃ₜ X} :
    IsHyperbolicHomeo g ↔ g ≠ 1 ∧ ∃ p q : X, p ≠ q ∧ Function.fixedPoints g = {p, q} := Iff.rfl

/-- A hyperbolic homeomorphism is nontrivial. -/
theorem IsHyperbolicHomeo.ne_one {g : X ≃ₜ X} (hg : IsHyperbolicHomeo g) : g ≠ 1 :=
  hg.1

/-- When $\mathrm{Fix}_g$ is finite, $g$ is elliptic iff $g \ne 1$ and $|\mathrm{Fix}_g| = 0$. -/
theorem isEllipticHomeo_iff_ncard_eq_zero {g : X ≃ₜ X} (hfin : (Function.fixedPoints g).Finite) :
    IsEllipticHomeo g ↔ g ≠ 1 ∧ (Function.fixedPoints g).ncard = 0 :=
  and_congr_right' (Set.ncard_eq_zero hfin).symm

/-- A homeomorphism is parabolic if and only if $g \ne 1$ and $|\mathrm{Fix}_g| = 1$. -/
theorem isParabolicHomeo_iff_ncard_eq_one {g : X ≃ₜ X} :
    IsParabolicHomeo g ↔ g ≠ 1 ∧ (Function.fixedPoints g).ncard = 1 :=
  and_congr_right' Set.ncard_eq_one.symm

/-- A homeomorphism is hyperbolic if and only if $g \ne 1$ and $|\mathrm{Fix}_g| = 2$. -/
theorem isHyperbolicHomeo_iff_ncard_eq_two {g : X ≃ₜ X} :
    IsHyperbolicHomeo g ↔ g ≠ 1 ∧ (Function.fixedPoints g).ncard = 2 :=
  and_congr_right' Set.ncard_eq_two.symm

/-- An elliptic homeomorphism is not parabolic. -/
theorem not_isParabolicHomeo_of_isEllipticHomeo {g : X ≃ₜ X} (hg : IsEllipticHomeo g) :
    ¬ IsParabolicHomeo g := by
  rintro ⟨_, p, hp⟩
  exact notMem_empty p (hg.2 ▸ hp ▸ mem_singleton p)

/-- An elliptic homeomorphism is not hyperbolic. -/
theorem not_isHyperbolicHomeo_of_isEllipticHomeo {g : X ≃ₜ X} (hg : IsEllipticHomeo g) :
    ¬ IsHyperbolicHomeo g := by
  rintro ⟨_, p, q, _, hpq⟩
  exact notMem_empty p (hg.2 ▸ hpq ▸ mem_insert p {q})

/-- A parabolic homeomorphism is not hyperbolic. -/
theorem not_isHyperbolicHomeo_of_isParabolicHomeo {g : X ≃ₜ X} (hg : IsParabolicHomeo g) :
    ¬ IsHyperbolicHomeo g := fun hh ↦ by
  linarith [(isParabolicHomeo_iff_ncard_eq_one.mp hg).2,
    (isHyperbolicHomeo_iff_ncard_eq_two.mp hh).2]

/-- Conjugating an elliptic homeomorphism $g$ by $h$ yields an elliptic homeomorphism. -/
theorem isEllipticHomeo_conj {g : X ≃ₜ X} (h : X ≃ₜ X) (hg : IsEllipticHomeo g) :
    IsEllipticHomeo (h * g * h⁻¹) :=
  ⟨conj_eq_one_iff.not.mpr hg.1, by rw [fixedPoints_conj, hg.2, image_empty]⟩

/-- Conjugation invariance: $h g h^{-1}$ is elliptic iff $g$ is elliptic. -/
theorem isEllipticHomeo_conj_iff (h g : X ≃ₜ X) :
    IsEllipticHomeo (h * g * h⁻¹) ↔ IsEllipticHomeo g :=
  ⟨fun H ↦ by simpa [mul_assoc] using isEllipticHomeo_conj h⁻¹ H, isEllipticHomeo_conj h⟩

/-- Conjugating a parabolic homeomorphism $g$ by $h$ yields a parabolic homeomorphism. -/
theorem isParabolicHomeo_conj {g : X ≃ₜ X} (h : X ≃ₜ X) (hg : IsParabolicHomeo g) :
    IsParabolicHomeo (h * g * h⁻¹) :=
  let ⟨hne, p, hp⟩ := hg
  ⟨conj_eq_one_iff.not.mpr hne, h p, by rw [fixedPoints_conj, hp, image_singleton]⟩

/-- Conjugation invariance: $h g h^{-1}$ is parabolic iff $g$ is parabolic. -/
theorem isParabolicHomeo_conj_iff (h g : X ≃ₜ X) :
    IsParabolicHomeo (h * g * h⁻¹) ↔ IsParabolicHomeo g :=
  ⟨fun H ↦ by simpa [mul_assoc] using isParabolicHomeo_conj h⁻¹ H, isParabolicHomeo_conj h⟩

/-- Conjugating a hyperbolic homeomorphism $g$ by $h$ yields a hyperbolic homeomorphism. -/
theorem isHyperbolicHomeo_conj {g : X ≃ₜ X} (h : X ≃ₜ X) (hg : IsHyperbolicHomeo g) :
    IsHyperbolicHomeo (h * g * h⁻¹) :=
  let ⟨hne, p, q, hpq, hfix⟩ := hg
  ⟨conj_eq_one_iff.not.mpr hne, h p, h q, h.injective.ne hpq,
    by rw [fixedPoints_conj, hfix, image_pair]⟩

/-- Conjugation invariance: $h g h^{-1}$ is hyperbolic iff $g$ is hyperbolic. -/
theorem isHyperbolicHomeo_conj_iff (h g : X ≃ₜ X) :
    IsHyperbolicHomeo (h * g * h⁻¹) ↔ IsHyperbolicHomeo g :=
  ⟨fun H ↦ by simpa [mul_assoc] using isHyperbolicHomeo_conj h⁻¹ H, isHyperbolicHomeo_conj h⟩

/-- Inversion invariance: $g^{-1}$ is elliptic iff $g$ is elliptic. -/
theorem isEllipticHomeo_inv_iff {g : X ≃ₜ X} :
    IsEllipticHomeo g⁻¹ ↔ IsEllipticHomeo g := by
  simp [IsEllipticHomeo, fixedPoints_homeomorph_inv]

/-- Inversion invariance: $g^{-1}$ is parabolic iff $g$ is parabolic. -/
theorem isParabolicHomeo_inv_iff {g : X ≃ₜ X} :
    IsParabolicHomeo g⁻¹ ↔ IsParabolicHomeo g := by
  simp [IsParabolicHomeo, fixedPoints_homeomorph_inv]

/-- Inversion invariance: $g^{-1}$ is hyperbolic iff $g$ is hyperbolic. -/
theorem isHyperbolicHomeo_inv_iff {g : X ≃ₜ X} :
    IsHyperbolicHomeo g⁻¹ ↔ IsHyperbolicHomeo g := by
  simp [IsHyperbolicHomeo, fixedPoints_homeomorph_inv]

/-- Point $p \in X$ fixed by some parabolic element $g \in G$. -/
def IsCuspPoint (G : Subgroup (X ≃ₜ X)) (p : X) : Prop :=
  ∃ g ∈ G, IsParabolicHomeo g ∧ g p = p

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsCuspPoint`. -/
lemma isCuspPoint_iff {G : Subgroup (X ≃ₜ X)} {p : X} :
    IsCuspPoint G p ↔ ∃ g ∈ G, IsParabolicHomeo g ∧ g p = p := Iff.rfl

/-- Point $p \in X$ is a cusp point of $G$ iff some nontrivial $g \in G$ fixes $\{p\}$. -/
theorem isCuspPoint_iff_exists_fixedPoints_eq_singleton {G : Subgroup (X ≃ₜ X)} {p : X} :
    IsCuspPoint G p ↔ ∃ g ∈ G, g ≠ 1 ∧ Function.fixedPoints g = {p} := by
  refine ⟨fun ⟨g, hgG, ⟨hne, q, hq⟩, hgp⟩ ↦ ⟨g, hgG, hne, ?_⟩,
    fun ⟨g, hgG, hne, hfix⟩ ↦ ⟨g, hgG, ⟨hne, p, hfix⟩, ?_⟩⟩
  · have hpq : p ∈ ({q} : Set X) := hq ▸ hgp
    exact (mem_singleton_iff.mp hpq) ▸ hq
  · have hmem : p ∈ Function.fixedPoints g := hfix ▸ mem_singleton p
    exact hmem

/-- If $p$ is a cusp point of $G$ and $h \in G$, then $h(p)$ is a cusp point of $G$. -/
theorem isCuspPoint_apply_of_mem {G : Subgroup (X ≃ₜ X)} {p : X} {h : X ≃ₜ X}
    (hh : h ∈ G) (hp : IsCuspPoint G p) : IsCuspPoint G (h p) := by
  rcases isCuspPoint_iff_exists_fixedPoints_eq_singleton.mp hp with ⟨g, hgG, hne, hfix⟩
  exact isCuspPoint_iff_exists_fixedPoints_eq_singleton.mpr ⟨h * g * h⁻¹,
    G.mul_mem (G.mul_mem hh hgG) (G.inv_mem hh), conj_eq_one_iff.not.mpr hne,
    by rw [fixedPoints_conj, hfix, image_singleton]⟩

variable (X) in
/-- Non-tautology witness: the identity homeomorphism on any space is not elliptic. -/
theorem not_isEllipticHomeo_one : ¬ IsEllipticHomeo (1 : X ≃ₜ X) := fun h ↦ h.1 rfl

variable (X) in
/-- Non-tautology witness: the identity homeomorphism on any space is not parabolic. -/
theorem not_isParabolicHomeo_one : ¬ IsParabolicHomeo (1 : X ≃ₜ X) := fun h ↦ h.1 rfl

variable (X) in
/-- Non-tautology witness: the identity homeomorphism on any space is not hyperbolic. -/
theorem not_isHyperbolicHomeo_one : ¬ IsHyperbolicHomeo (1 : X ≃ₜ X) := fun h ↦ h.1 rfl

/-- Translation $x \mapsto x + 1$ on $\mathbb{R}$ has no fixed points and is elliptic. -/
theorem isEllipticHomeo_addRight_one : IsEllipticHomeo (Homeomorph.addRight (1 : ℝ)) :=
  ⟨fun h ↦ by simpa using DFunLike.congr_fun h 0,
    by ext x; simp [Function.mem_fixedPoints, IsFixedPt]⟩

/-- Negation $x \mapsto -x$ on $\mathbb{R}$ fixes only $0$ and is parabolic. -/
theorem isParabolicHomeo_neg_real : IsParabolicHomeo (Homeomorph.neg ℝ) :=
  ⟨fun h ↦ by
      have h1 := DFunLike.congr_fun h 1
      rw [Homeomorph.coe_neg, Homeomorph.one_apply] at h1
      linarith,
    0, by
      ext x
      simp only [Function.mem_fixedPoints, IsFixedPt, Homeomorph.coe_neg, mem_singleton_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- The origin $0 \in \mathbb{R}$ is a cusp point of $\langle x \mapsto -x \rangle$. -/
theorem isCuspPoint_zpowers_neg_real : IsCuspPoint (Subgroup.zpowers (Homeomorph.neg ℝ)) (0 : ℝ) :=
  ⟨Homeomorph.neg ℝ, Subgroup.mem_zpowers _, isParabolicHomeo_neg_real, neg_zero⟩

/-- The trivial subgroup has no cusp points. -/
theorem not_isCuspPoint_bot (p : X) : ¬ IsCuspPoint (⊥ : Subgroup (X ≃ₜ X)) p := by
  rintro ⟨g, hg, hpara, _⟩
  exact hpara.1 (Subgroup.mem_bot.mp hg)

/-- Inversion $z \mapsto z^{-1}$ on `Circle` fixes $\{1, -1\}$ and is hyperbolic. -/
theorem isHyperbolicHomeo_inv_circle : IsHyperbolicHomeo (Homeomorph.inv Circle) := by
  refine ⟨fun h ↦ ?_, 1, -1, fun h ↦ by have hc := congr_arg Subtype.val h; norm_num at hc, ?_⟩
  · let iCircle : Circle := ⟨Complex.I, Metric.mem_sphere.mpr (by simp)⟩
    have hi := congr_arg (fun z : Circle ↦ (z : ℂ).im) (DFunLike.congr_fun h iCircle)
    rw [Homeomorph.coe_inv, Homeomorph.one_apply, Circle.coe_inv] at hi
    simp only [iCircle, Complex.inv_I, Complex.neg_im, Complex.I_im] at hi
    norm_num at hi
  · ext z
    simp only [Function.mem_fixedPoints, IsFixedPt, Homeomorph.coe_inv, mem_insert_iff,
      mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, by rintro (rfl | rfl); exacts [inv_one, Subtype.ext (by simp)]⟩
    have hmul : z * z = 1 := by
      nth_rw 2 [← hz]
      exact mul_inv_cancel z
    exact (sq_eq_one_iff.mp (by simpa [sq] using congr_arg Subtype.val hmul)).imp
      Subtype.ext Subtype.ext

/-- Canonical homeomorphism upgrade of rotation `isOrientationPreservingCircleHomeo_addLeft c`
equals `Homeomorph.addLeft c`. -/
@[simp, grind =] theorem toHomeomorph_isOrientationPreservingCircleHomeo_addLeft
    (c : UnitAddCircle) :
    (isOrientationPreservingCircleHomeo_addLeft c).toHomeomorph = Homeomorph.addLeft c := by
  ext z
  simp

/-- Every nontrivial rotation $z \mapsto c + z$ ($c \ne 0$) on `UnitAddCircle` is elliptic. -/
theorem isEllipticHomeo_addLeft_unitAddCircle {c : UnitAddCircle} (hc : c ≠ 0) :
    IsEllipticHomeo (Homeomorph.addLeft c) :=
  ⟨fun h ↦ hc (by simpa using DFunLike.congr_fun h (0 : UnitAddCircle)),
    by ext z; simp [Function.mem_fixedPoints, IsFixedPt, hc]⟩

/-- The nonlinear orientation-preserving map `circleSqMap` has unique fixed point $0$. -/
@[simp, grind =] theorem fixedPoints_circleSqMap : Function.fixedPoints circleSqMap = {0} := by
  ext z
  simp only [Function.mem_fixedPoints, IsFixedPt, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ by subst h; simpa using circleSqMap_coe (x := 0) (by norm_num)⟩
  -- Step 1: Lift `z` to its unique representative `x ∈ [0, 1)`.
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have hx : x ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).property
  have hzcoe : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
  -- Step 2: Compare `x^2` and `x` inside `[0, 1)` to force `x = 0`.
  rw [← hzcoe, circleSqMap_coe hx] at hz
  have hxsq : x ^ 2 ∈ Ico (0 : ℝ) (0 + 1) := ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
  have hxeq : x ^ 2 = x := UnitAddCircle.injOn_coe_Ico 0 hxsq (by simpa using hx) hz
  have hx0 : x = 0 := by nlinarith [hx.2]
  rw [← hzcoe, hx0, QuotientAddGroup.mk_zero]

/-- The nonlinear orientation-preserving circle homeomorphism `circleSqMap` on `UnitAddCircle` is
parabolic with unique fixed point $0$. -/
theorem isParabolicHomeo_circleSqMap :
    IsParabolicHomeo isOrientationPreservingCircleHomeo_circleSqMap.toHomeomorph :=
  ⟨fun h ↦ circleSqMap_ne_id (funext fun z ↦ DFunLike.congr_fun h z), 0, by simp⟩

/-- Subgroup $M \le X \simeq_t X$ where fixing three distinct points forces $m = 1$. -/
def IsThreePointRigidGroup (M : Subgroup (X ≃ₜ X)) : Prop :=
  ∀ m ∈ M, ∀ x₁ x₂ x₃ : X,
    x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → m x₁ = x₁ → m x₂ = x₂ → m x₃ = x₃ → m = 1

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsThreePointRigidGroup`. -/
lemma isThreePointRigidGroup_iff {M : Subgroup (X ≃ₜ X)} :
    IsThreePointRigidGroup M ↔ ∀ m ∈ M, ∀ x₁ x₂ x₃ : X,
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → m x₁ = x₁ → m x₂ = x₂ → m x₃ = x₃ → m = 1 := Iff.rfl

/-- Every subgroup of a three-point rigid group is three-point rigid. -/
theorem IsThreePointRigidGroup.anti {M₁ M₂ : Subgroup (X ≃ₜ X)} (h : M₁ ≤ M₂)
    (hM : IsThreePointRigidGroup M₂) : IsThreePointRigidGroup M₁ :=
  fun m hm ↦ hM m (h hm)

/-- The trivial subgroup is three-point rigid. -/
theorem isThreePointRigidGroup_bot : IsThreePointRigidGroup (⊥ : Subgroup (X ≃ₜ X)) :=
  fun _ hm _ _ _ _ _ _ _ _ _ ↦ Subgroup.mem_bot.mp hm

/-- Element $g : X \simeq_t X$ conjugate into $M$ by some $h \in H$ ($h g h^{-1} \in M$). -/
def IsMobiusElement (H M : Subgroup (X ≃ₜ X)) (g : X ≃ₜ X) : Prop :=
  ∃ h ∈ H, h * g * h⁻¹ ∈ M

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsMobiusElement`. -/
lemma isMobiusElement_iff {H M : Subgroup (X ≃ₜ X)} {g : X ≃ₜ X} :
    IsMobiusElement H M g ↔ ∃ h ∈ H, h * g * h⁻¹ ∈ M := Iff.rfl

/-- Every element of $M$ is Möbius relative to $(H, M)$. -/
theorem IsMobiusElement.of_mem (H : Subgroup (X ≃ₜ X)) {M : Subgroup (X ≃ₜ X)} {g : X ≃ₜ X}
    (hg : g ∈ M) : IsMobiusElement H M g :=
  ⟨1, H.one_mem, by simpa using hg⟩

/-- Being a Möbius element relative to $(H, M)$ is preserved under inversion. -/
theorem IsMobiusElement.inv {H M : Subgroup (X ≃ₜ X)} {g : X ≃ₜ X}
    (hg : IsMobiusElement H M g) : IsMobiusElement H M g⁻¹ := by
  rcases hg with ⟨h, hhH, hm⟩
  refine ⟨h, hhH, ?_⟩
  have heq : h * g⁻¹ * h⁻¹ = (h * g * h⁻¹)⁻¹ := by group
  rw [heq]
  exact M.inv_mem hm

/-- Subgroup $G \le X \simeq_t X$ whose elements are all Möbius relative to $(H, M)$. -/
def IsMobiusLikeSubgroup (H M G : Subgroup (X ≃ₜ X)) : Prop :=
  ∀ g ∈ G, IsMobiusElement H M g

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsMobiusLikeSubgroup`. -/
lemma isMobiusLikeSubgroup_iff {H M G : Subgroup (X ≃ₜ X)} :
    IsMobiusLikeSubgroup H M G ↔ ∀ g ∈ G, IsMobiusElement H M g := Iff.rfl

/-- Subgroup $G \le X \simeq_t X$ conjugated into $M$ by a single $h \in H$. -/
def IsMobiusSubgroup (H M G : Subgroup (X ≃ₜ X)) : Prop :=
  ∃ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ M

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsMobiusSubgroup`. -/
lemma isMobiusSubgroup_iff {H M G : Subgroup (X ≃ₜ X)} :
    IsMobiusSubgroup H M G ↔ ∃ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ M := Iff.rfl

/-- Every Möbius subgroup relative to $(H, M)$ is Möbius-like. -/
theorem isMobiusLikeSubgroup_of_isMobiusSubgroup {H M G : Subgroup (X ≃ₜ X)}
    (hG : IsMobiusSubgroup H M G) : IsMobiusLikeSubgroup H M G := by
  rcases hG with ⟨h, hhH, hh⟩
  exact fun g hg ↦ ⟨h, hhH, hh g hg⟩

/-- Every subgroup $M \le X \simeq_t X$ is a Möbius subgroup relative to $(H, M)$ via $1 \in H$. -/
theorem isMobiusSubgroup_self (H M : Subgroup (X ≃ₜ X)) : IsMobiusSubgroup H M M :=
  ⟨1, H.one_mem, fun g hg ↦ by simpa using hg⟩

/-- No nontrivial homeomorphism is Möbius relative to the trivial model subgroup $\bot$. -/
theorem not_isMobiusElement_bot_right (H : Subgroup (X ≃ₜ X)) {g : X ≃ₜ X} (hg : g ≠ 1) :
    ¬ IsMobiusElement H (⊥ : Subgroup (X ≃ₜ X)) g := by
  rintro ⟨h, _, hm⟩
  exact hg (conj_eq_one_iff.mp (Subgroup.mem_bot.mp hm))

/-- Reflection $x \mapsto -x + 2$ across $1 \in \mathbb{R}$ as a homeomorphism of $\mathbb{R}$. -/
def realReflTwo : ℝ ≃ₜ ℝ :=
  Homeomorph.addRight (2 : ℝ) * Homeomorph.neg ℝ

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.realReflTwo`. -/
lemma realReflTwo_def : realReflTwo = Homeomorph.addRight (2 : ℝ) * Homeomorph.neg ℝ := by rfl

/-- Pointwise formula `realReflTwo x = -x + 2` for reflection across $1 \in \mathbb{R}$. -/
lemma realReflTwo_apply (x : ℝ) : realReflTwo x = -x + 2 := by rfl

/-- The reflection `realReflTwo` across $1 \in \mathbb{R}$ is distinct from the identity. -/
theorem realReflTwo_ne_one : realReflTwo ≠ 1 := fun h ↦ by
  have h0 := DFunLike.congr_fun h 0
  rw [realReflTwo_apply, Homeomorph.one_apply] at h0
  norm_num at h0

/-- Conjugating `realReflTwo` by $y \mapsto y - 1$ yields negation on $\mathbb{R}$. -/
theorem conj_addRight_neg_one_realReflTwo :
    Homeomorph.addRight (-1 : ℝ) * realReflTwo * (Homeomorph.addRight (-1 : ℝ))⁻¹ =
      Homeomorph.neg ℝ := by
  have hinv : (Homeomorph.addRight (-1 : ℝ))⁻¹ = Homeomorph.addRight (1 : ℝ) := by
    ext y
    simp [Homeomorph.addRight_symm]
  ext x
  simp only [hinv, Homeomorph.mul_apply, Homeomorph.coe_addRight, realReflTwo_apply,
    Homeomorph.coe_neg]
  ring

/-- $\langle \mathrm{realReflTwo} \rangle$ is a Möbius subgroup for $(\top, \langle -1 \rangle)$. -/
theorem isMobiusSubgroup_zpowers_realReflTwo :
    IsMobiusSubgroup (⊤ : Subgroup (ℝ ≃ₜ ℝ)) (Subgroup.zpowers (Homeomorph.neg ℝ))
      (Subgroup.zpowers realReflTwo) := by
  refine ⟨Homeomorph.addRight (-1 : ℝ), Subgroup.mem_top _, fun g hg ↦ ?_⟩
  rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
  rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, conj_addRight_neg_one_realReflTwo]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k

/-- $\langle \mathrm{realReflTwo} \rangle$ is Möbius-like for $(\top, \langle -1 \rangle)$. -/
theorem isMobiusLikeSubgroup_zpowers_realReflTwo :
    IsMobiusLikeSubgroup (⊤ : Subgroup (ℝ ≃ₜ ℝ)) (Subgroup.zpowers (Homeomorph.neg ℝ))
      (Subgroup.zpowers realReflTwo) :=
  isMobiusLikeSubgroup_of_isMobiusSubgroup isMobiusSubgroup_zpowers_realReflTwo

/-- Reflection `realReflTwo` is a Möbius element for $(\top, \langle -1 \rangle)$. -/
theorem isMobiusElement_realReflTwo :
    IsMobiusElement (⊤ : Subgroup (ℝ ≃ₜ ℝ)) (Subgroup.zpowers (Homeomorph.neg ℝ)) realReflTwo :=
  isMobiusLikeSubgroup_zpowers_realReflTwo realReflTwo (Subgroup.mem_zpowers _)

private lemma zpowers_neg_real_apply_zero {m : ℝ ≃ₜ ℝ}
    (hm : m ∈ Subgroup.zpowers (Homeomorph.neg ℝ)) : m 0 = 0 := by
  let stabZero : Subgroup (ℝ ≃ₜ ℝ) := ⟨⟨⟨{f | f 0 = 0}, fun {a b} ha hb ↦
    (Homeomorph.mul_apply a b 0).trans ((congr_arg a hb).trans ha)⟩, rfl⟩,
    fun {a} ha ↦ by simpa using (congr_arg a.symm ha).symm⟩
  exact (Subgroup.zpowers_le (H := stabZero)).mpr (neg_zero : Homeomorph.neg ℝ ∈ stabZero) hm

/-- Reflection `realReflTwo` does not belong to $\langle x \mapsto -x \rangle$. -/
theorem not_realReflTwo_mem_zpowers_neg_real :
    realReflTwo ∉ Subgroup.zpowers (Homeomorph.neg ℝ) := by
  intro hm
  have hfix := zpowers_neg_real_apply_zero hm
  rw [realReflTwo_apply] at hfix
  norm_num at hfix

/-- $\langle \mathrm{realReflTwo} \rangle$ is not a subgroup of $\langle x \mapsto -x \rangle$. -/
theorem not_zpowers_realReflTwo_le_zpowers_neg_real :
    ¬ Subgroup.zpowers realReflTwo ≤ Subgroup.zpowers (Homeomorph.neg ℝ) :=
  fun h ↦ not_realReflTwo_mem_zpowers_neg_real (h (Subgroup.mem_zpowers _))

/-- Translation $x \mapsto x + 1$ is not Möbius for $(\top, \langle -1 \rangle)$. -/
theorem not_isMobiusElement_addRight_one_zpowers_neg :
    ¬ IsMobiusElement (⊤ : Subgroup (ℝ ≃ₜ ℝ)) (Subgroup.zpowers (Homeomorph.neg ℝ))
      (Homeomorph.addRight (1 : ℝ)) := by
  rintro ⟨h, _, hm⟩
  have hc := congr_arg h.symm (zpowers_neg_real_apply_zero hm)
  simp [Homeomorph.mul_apply, Homeomorph.coe_addRight] at hc

/-- Full group $\top$ on $\mathbb{R}$ is not Möbius-like for $(\top, \langle -1 \rangle)$. -/
theorem not_isMobiusLikeSubgroup_top_zpowers_neg :
    ¬ IsMobiusLikeSubgroup (⊤ : Subgroup (ℝ ≃ₜ ℝ)) (Subgroup.zpowers (Homeomorph.neg ℝ))
      (⊤ : Subgroup (ℝ ≃ₜ ℝ)) :=
  fun h ↦ not_isMobiusElement_addRight_one_zpowers_neg (h _ (Subgroup.mem_top _))

/-- Full group $\top$ on $\mathbb{R}$ is not Möbius for $(\top, \langle -1 \rangle)$. -/
theorem not_isMobiusSubgroup_top_zpowers_neg :
    ¬ IsMobiusSubgroup (⊤ : Subgroup (ℝ ≃ₜ ℝ)) (Subgroup.zpowers (Homeomorph.neg ℝ))
      (⊤ : Subgroup (ℝ ≃ₜ ℝ)) :=
  fun h ↦ not_isMobiusLikeSubgroup_top_zpowers_neg (isMobiusLikeSubgroup_of_isMobiusSubgroup h)

/-- Any Möbius element for a three-point rigid group $M$ fixing three distinct points is $1$. -/
theorem eq_one_of_isMobiusElement_of_three_fixedPoints {H M : Subgroup (X ≃ₜ X)}
    (hrigid : IsThreePointRigidGroup M) {g : X ≃ₜ X} (hg : IsMobiusElement H M g)
    {x₁ x₂ x₃ : X} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hx₁ : g x₁ = x₁) (hx₂ : g x₂ = x₂) (hx₃ : g x₃ = x₃) : g = 1 := by
  rcases hg with ⟨h, _, hm⟩
  have hfix (x : X) (hx : g x = x) : (h * g * h⁻¹) (h x) = h x :=
    ((fixedPoints_conj h g).symm ▸ mem_image_of_mem h hx : h x ∈ Function.fixedPoints _)
  by_contra hne
  exact hne (conj_eq_one_iff.mp (hrigid _ hm _ _ _ (h.injective.ne h12)
    (h.injective.ne h13) (h.injective.ne h23) (hfix x₁ hx₁) (hfix x₂ hx₂) (hfix x₃ hx₃)))

/-- Nontrivial Möbius elements for a 3-point rigid group are elliptic, parabolic, or hyperbolic. -/
theorem IsMobiusElement.fixedPoints_trichotomy {H M : Subgroup (X ≃ₜ X)}
    (hrigid : IsThreePointRigidGroup M) {g : X ≃ₜ X} (hg : IsMobiusElement H M g) (hne : g ≠ 1) :
    IsEllipticHomeo g ∨ IsParabolicHomeo g ∨ IsHyperbolicHomeo g := by
  -- Step 1: Split on whether `Fix_g` is empty or a singleton.
  by_cases hemp : Function.fixedPoints g = ∅
  · exact Or.inl ⟨hne, hemp⟩
  · obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hemp
    by_cases hsing : Function.fixedPoints g = {p}
    · exact Or.inr (Or.inl ⟨hne, p, hsing⟩)
    -- Step 2: Pick a second fixed point `q ≠ p`; 3-point rigidity rules out any third fixed point.
    · obtain ⟨q, hq, hqp⟩ := exists_of_ssubset
        (ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hp, Ne.symm hsing⟩)
      have hpq : p ≠ q := Ne.symm (by simpa using hqp)
      refine Or.inr (Or.inr ⟨hne, p, q, hpq, Subset.antisymm (fun r hr ↦ ?_)
        (by rintro r (rfl | rfl); exacts [hp, hq])⟩)
      by_contra hnot
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      exact hne (eq_one_of_isMobiusElement_of_three_fixedPoints hrigid hg
        hpq (Ne.symm hnot.1) (Ne.symm hnot.2) hp hq hr)

/-- Index map $\gamma = \alpha \circ \beta$ with strictly increasing $\alpha$ and $\beta$. -/
def IsSubindex (γ α : ℕ → ℕ) : Prop :=
  StrictMono α ∧ ∃ β : ℕ → ℕ, StrictMono β ∧ γ = α ∘ β

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsSubindex`. -/
lemma isSubindex_iff {γ α : ℕ → ℕ} :
    IsSubindex γ α ↔ StrictMono α ∧ ∃ β : ℕ → ℕ, StrictMono β ∧ γ = α ∘ β := Iff.rfl

/-- Precomposing strictly increasing $\alpha$ with strictly increasing $\beta$ gives a subindex. -/
theorem IsSubindex.comp {α β : ℕ → ℕ} (hα : StrictMono α) (hβ : StrictMono β) :
    IsSubindex (α ∘ β) α := ⟨hα, β, hβ, rfl⟩

/-- Every strictly increasing map $\alpha : \mathbb{N} \to \mathbb{N}$ is a subindex of itself. -/
theorem IsSubindex.refl {α : ℕ → ℕ} (hα : StrictMono α) : IsSubindex α α :=
  IsSubindex.comp hα strictMono_id

/-- The subindex relation on $\mathbb{N} \to \mathbb{N}$ is transitive. -/
theorem IsSubindex.trans {δ γ α : ℕ → ℕ} (hδγ : IsSubindex δ γ) (hγα : IsSubindex γ α) :
    IsSubindex δ α := by
  rcases hδγ with ⟨_, β₁, hβ₁, rfl⟩
  rcases hγα with ⟨hα, β₂, hβ₂, rfl⟩
  exact IsSubindex.comp hα (hβ₂.comp hβ₁)

/-- The shifted index map $n \mapsto n + 1$ is a subindex of the identity map. -/
theorem isSubindex_succ_id : IsSubindex (fun n : ℕ ↦ n + 1) id :=
  IsSubindex.comp strictMono_id (fun _ _ h ↦ Nat.add_lt_add_right h 1)

/-- The constant map $0$ is not a subindex of any map $\alpha : \mathbb{N} \to \mathbb{N}$. -/
theorem not_isSubindex_const_zero (α : ℕ → ℕ) : ¬ IsSubindex (fun _ : ℕ ↦ 0) α := by
  rintro ⟨hα, β, hβ, heq⟩
  have h01 := (hα.comp hβ) (zero_lt_one : 0 < 1)
  have hconst : (α ∘ β) 0 = (α ∘ β) 1 := by rw [← heq]
  omega

/-- Subsequence $g \circ \alpha$ converging uniformly on compacts of $X \setminus \{b\}$ to $a$. -/
def IsCollapseSubseq (g : ℕ → X ≃ₜ X) (α : ℕ → ℕ) (a b : X) : Prop :=
  StrictMono α ∧ ∀ K : Set X, IsCompact K → K ⊆ {b}ᶜ →
    ∀ U ∈ 𝓝 a, ∀ᶠ k in atTop, MapsTo (g (α k)) K U

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsCollapseSubseq`. -/
lemma isCollapseSubseq_iff {g : ℕ → X ≃ₜ X} {α : ℕ → ℕ} {a b : X} :
    IsCollapseSubseq g α a b ↔ StrictMono α ∧ ∀ K, IsCompact K → K ⊆ {b}ᶜ →
      ∀ U ∈ 𝓝 a, ∀ᶠ k in atTop, MapsTo (g (α k)) K U := Iff.rfl

/-- Sequence $g : \mathbb{N} \to X \simeq_t X$ admitting a collapsing subsequence. -/
def HasConvergenceProperty (g : ℕ → X ≃ₜ X) : Prop :=
  ∃ a b : X, ∃ α : ℕ → ℕ, IsCollapseSubseq g α a b

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.HasConvergenceProperty`. -/
lemma hasConvergenceProperty_iff {g : ℕ → X ≃ₜ X} :
    HasConvergenceProperty g ↔ ∃ a b : X, ∃ α : ℕ → ℕ, IsCollapseSubseq g α a b := Iff.rfl

/-- Sequence $g : \mathbb{N} \to X \simeq_t X$ whose subsequences all have convergence. -/
def IsHereditaryConvergenceSeq (g : ℕ → X ≃ₜ X) : Prop :=
  ∀ α : ℕ → ℕ, StrictMono α → HasConvergenceProperty (g ∘ α)

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsHereditaryConvergenceSeq`. -/
lemma isHereditaryConvergenceSeq_iff {g : ℕ → X ≃ₜ X} :
    IsHereditaryConvergenceSeq g ↔ ∀ α, StrictMono α → HasConvergenceProperty (g ∘ α) := Iff.rfl

/-- Every hereditary convergence sequence has the convergence property. -/
theorem IsHereditaryConvergenceSeq.hasConvergenceProperty {g : ℕ → X ≃ₜ X}
    (hg : IsHereditaryConvergenceSeq g) : HasConvergenceProperty g :=
  hg id strictMono_id

/-- Subgroup $G \le X \simeq_t X$ in which every injective sequence has convergence. -/
def IsConvergenceGroup (G : Subgroup (X ≃ₜ X)) : Prop :=
  ∀ g : ℕ → X ≃ₜ X, (∀ n, g n ∈ G) → Function.Injective g → HasConvergenceProperty g

/-- Equivalence unfolding `PaperLib.Dynamics.Circle.IsConvergenceGroup`. -/
lemma isConvergenceGroup_iff {G : Subgroup (X ≃ₜ X)} : IsConvergenceGroup G ↔
    ∀ g : ℕ → X ≃ₜ X, (∀ n, g n ∈ G) → Function.Injective g → HasConvergenceProperty g := Iff.rfl

/-- Every subgroup of a convergence group is a convergence group. -/
theorem IsConvergenceGroup.anti {G₁ G₂ : Subgroup (X ≃ₜ X)} (h : G₁ ≤ G₂)
    (hG : IsConvergenceGroup G₂) : IsConvergenceGroup G₁ :=
  fun g hg hinj ↦ hG g (fun n ↦ h (hg n)) hinj

/-- The trivial subgroup is vacuously a convergence group. -/
theorem isConvergenceGroup_bot : IsConvergenceGroup (⊥ : Subgroup (X ≃ₜ X)) := by
  intro g hg hinj
  exfalso
  have h01 : g 0 = g 1 := (Subgroup.mem_bot.mp (hg 0)).trans (Subgroup.mem_bot.mp (hg 1)).symm
  exact zero_ne_one (hinj h01)

/-- Subgroup-valued sequence characterization of `IsConvergenceGroup`. -/
theorem isConvergenceGroup_iff_subtype {G : Subgroup (X ≃ₜ X)} :
    IsConvergenceGroup G ↔
      ∀ g : ℕ → G, Function.Injective g → HasConvergenceProperty (fun n ↦ (g n : X ≃ₜ X)) :=
  ⟨fun hG g hinj ↦ hG (fun n ↦ (g n : X ≃ₜ X)) (fun n ↦ (g n).2) (Subtype.val_injective.comp hinj),
    fun hG g hg hinj ↦ hG (fun n ↦ ⟨g n, hg n⟩) fun _ _ hij ↦ hinj (congr_arg Subtype.val hij)⟩

/-- Every injective sequence in a convergence group is a hereditary convergence sequence. -/
theorem IsConvergenceGroup.isHereditaryConvergenceSeq {G : Subgroup (X ≃ₜ X)}
    (hG : IsConvergenceGroup G) {g : ℕ → X ≃ₜ X} (hg : ∀ n, g n ∈ G) (hinj : Injective g) :
    IsHereditaryConvergenceSeq g :=
  fun α hα ↦ hG (g ∘ α) (fun n ↦ hg (α n)) (hinj.comp hα.injective)

/-- Pointwise convergence along $u_k \to x \neq b$ for a collapsing subsequence. -/
theorem IsCollapseSubseq.tendsto_apply_of_tendsto [T1Space X] {g : ℕ → X ≃ₜ X} {α : ℕ → ℕ}
    {a b x : X} {u : ℕ → X} (hcol : IsCollapseSubseq g α a b) (hu : Tendsto u atTop (𝓝 x))
    (hxb : x ≠ b) : Tendsto (fun k ↦ g (α k) (u k)) atTop (𝓝 a) := by
  -- Step 1: Isolate a tail `v k = u (k + N)` staying away from `b`, so `insert x (range v)` is
  -- a compact subset of `{b}ᶜ`.
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (isOpen_compl_singleton.mem_nhds hxb))
  let v : ℕ → X := fun k ↦ u (k + N)
  have hv : Tendsto v atTop (𝓝 x) := (tendsto_add_atTop_iff_nat N).mpr hu
  have hKb : insert x (range v) ⊆ {b}ᶜ := by
    rintro y (rfl | ⟨k, rfl⟩)
    exacts [hxb, hN (k + N) (Nat.le_add_left N k)]
  -- Step 2: Apply uniform convergence on `insert x (range v)` to open neighborhoods `U` of `a`.
  rw [tendsto_nhds]
  intro U hUo haU
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hcol.2 (insert x (range v)) hv.isCompact_insert_range hKb U (hUo.mem_nhds haU))
  exact mem_atTop_sets.mpr ⟨max M N, fun k hk ↦ hM k (le_of_max_le_left hk)
    (Or.inr ⟨k - N, by dsimp [v]; rw [Nat.sub_add_cancel (le_of_max_le_right hk)]⟩)⟩

/-- Integer translations on $\mathbb{Z}$ extended to `OnePoint ℤ`. -/
def onePointShiftHom : Multiplicative ℤ →* (OnePoint ℤ ≃ₜ OnePoint ℤ) where
  toFun m := (Homeomorph.addLeft m.toAdd).onePointCongr
  map_one' := by ext x; cases x <;> simp [Homeomorph.onePointCongr]
  map_mul' m n := by ext x; cases x <;> simp [Homeomorph.onePointCongr, add_assoc]

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.onePointShiftHom`. -/
lemma onePointShiftHom_apply_def (m : Multiplicative ℤ) :
    onePointShiftHom m = (Homeomorph.addLeft m.toAdd).onePointCongr := by rfl

/-- Every shift `onePointShiftHom m` fixes `OnePoint.infty`. -/
@[simp, grind =] lemma onePointShiftHom_apply_infty (m : Multiplicative ℤ) :
    onePointShiftHom m OnePoint.infty = OnePoint.infty := by rfl

/-- Action of `onePointShiftHom m` on a finite point `(z : OnePoint ℤ)`. -/
@[simp, grind =] lemma onePointShiftHom_apply_coe (m : Multiplicative ℤ) (z : ℤ) :
    onePointShiftHom m (z : OnePoint ℤ) = ((m.toAdd + z : ℤ) : OnePoint ℤ) := by rfl

/-- The subgroup of integer shifts on `OnePoint ℤ` is three-point rigid. -/
theorem isThreePointRigidGroup_range_onePointShiftHom :
    IsThreePointRigidGroup onePointShiftHom.range := by
  rintro _ ⟨m, rfl⟩ x₁ x₂ _ h12 _ _ hx₁ hx₂ _
  have hcoe {y : ℤ} (hy : onePointShiftHom m y = y) : onePointShiftHom m = 1 := by
    have hmy : m.toAdd + y = y := OnePoint.coe_eq_coe.mp (by simpa using hy)
    have hm : m = 1 := Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)
    rw [hm, map_one]
  cases x₁ with
  | infty => cases x₂ with | infty => exact (h12 rfl).elim | coe y => exact hcoe hx₂
  | coe y => exact hcoe hx₁

/-- The full homeomorphism group of $\mathbb{R} \times \mathbb{R}$ is not three-point rigid. -/
theorem not_isThreePointRigidGroup_top_prod_real :
    ¬ IsThreePointRigidGroup (⊤ : Subgroup ((ℝ × ℝ) ≃ₜ (ℝ × ℝ))) := by
  intro h
  let f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have hf1 : f = 1 := h f (Subgroup.mem_top f) (0, 0) (1, 0) (2, 0)
    (by simp) (by simp) (by simp) (by ext <;> simp [f]) (by ext <;> simp [f]) (by ext <;> simp [f])
  have hbad := congr_arg Prod.snd (DFunLike.congr_fun hf1 (0, 1))
  dsimp [f] at hbad
  norm_num at hbad

/-- Injective integer shifts on `OnePoint ℤ` collapse along `id` to $\infty$ off $\{\infty\}$. -/
theorem isCollapseSubseq_onePointShiftHom_of_injective {m : ℕ → Multiplicative ℤ}
    (hm : Injective m) :
    IsCollapseSubseq (fun n ↦ onePointShiftHom (m n)) id OnePoint.infty OnePoint.infty := by
  -- Step 1: Any compact subset `K ⊆ {∞}ᶜ` and cocompact neighborhood complement `S` in `ℤ` are
  -- finite.
  have hminj : Injective fun n ↦ (m n).toAdd := fun _ _ h ↦ hm (Multiplicative.toAdd.injective h)
  refine ⟨strictMono_id, fun K hK hKb U hU ↦ ?_⟩
  obtain ⟨S, ⟨_, hScomp⟩, hSU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hU
  have hKeq : K = ((↑) : ℤ → OnePoint ℤ) '' (((↑) : ℤ → OnePoint ℤ) ⁻¹' K) :=
    Subset.antisymm (by rintro (_ | y) hz; exacts [(hKb hz rfl).elim, ⟨y, hz, rfl⟩])
      (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hKfin : (((↑) : ℤ → OnePoint ℤ) ⁻¹' K).Finite :=
    (OnePoint.isOpenEmbedding_coe.isCompact_iff.mpr (hKeq ▸ hK)).finite_of_discrete
  -- Step 2: By injectivity of `m`, only finitely many `k` map any `y ∈ K` into `S`.
  have hbad : {k : ℕ | ∃ y ∈ ((↑) : ℤ → OnePoint ℤ) ⁻¹' K, (m k).toAdd + y ∈ S}.Finite :=
    Finite.subset (hKfin.biUnion fun y _ ↦ hScomp.finite_of_discrete.biUnion fun s _ ↦
      Set.Subsingleton.finite (s := {k : ℕ | (m k).toAdd = s - y})
        fun _ hi _ hj ↦ hminj (hi.trans hj.symm))
      fun _ ⟨y, hy, hys⟩ ↦ mem_biUnion hy (mem_biUnion hys (by dsimp; omega))
  filter_upwards [Nat.cofinite_eq_atTop ▸ hbad.compl_mem_cofinite] with k hk z hz
  rcases hKeq ▸ hz with ⟨y, hy, rfl⟩
  exact hSU (Or.inl ⟨(m k).toAdd + y, fun hmem ↦ hk ⟨y, hy, hmem⟩, rfl⟩)

/-- The subgroup of integer shifts on `OnePoint ℤ` is a convergence group. -/
theorem isConvergenceGroup_range_onePointShiftHom : IsConvergenceGroup onePointShiftHom.range := by
  intro g hg hinj
  choose m hm using hg
  have hminj : Injective m := fun i j hij ↦ hinj (by rw [← hm i, ← hm j, hij])
  have hfun : g = fun n ↦ onePointShiftHom (m n) := funext fun n ↦ (hm n).symm
  rw [hfun]
  exact ⟨OnePoint.infty, OnePoint.infty, id, isCollapseSubseq_onePointShiftHom_of_injective hminj⟩

/-- The sequence of nonnegative integer shifts on `OnePoint ℤ` is injective. -/
theorem injective_onePointShiftHom_nat :
    Injective (fun n : ℕ ↦ onePointShiftHom (Multiplicative.ofAdd ↑n)) := fun i j hij ↦ by
  have h0 : ((i : ℤ) : OnePoint ℤ) = ((j : ℤ) : OnePoint ℤ) := by
    simpa using DFunLike.congr_fun hij ((0 : ℤ) : OnePoint ℤ)
  exact Int.ofNat.inj (OnePoint.coe_eq_coe.mp h0)

/-- Nonnegative shifts on `OnePoint ℤ` collapse along `id` to $\infty$ off $\{\infty\}$. -/
theorem isCollapseSubseq_onePointShiftHom_nat :
    IsCollapseSubseq (fun n ↦ onePointShiftHom (Multiplicative.ofAdd ↑n))
      id OnePoint.infty OnePoint.infty :=
  isCollapseSubseq_onePointShiftHom_of_injective fun _ _ h ↦
    Int.ofNat.inj (Multiplicative.ofAdd.injective h)

/-- Nonnegative shifts on `OnePoint ℤ` form a hereditary convergence sequence. -/
theorem isHereditaryConvergenceSeq_onePointShiftHom_nat :
    IsHereditaryConvergenceSeq (fun n ↦ onePointShiftHom (Multiplicative.ofAdd ↑n)) :=
  isConvergenceGroup_range_onePointShiftHom.isHereditaryConvergenceSeq
    (fun n ↦ ⟨Multiplicative.ofAdd ↑n, rfl⟩) injective_onePointShiftHom_nat

/-- Nonnegative integer shifts on `OnePoint ℤ` satisfy `HasConvergenceProperty`. -/
theorem hasConvergenceProperty_onePointShiftHom_nat :
    HasConvergenceProperty (fun n ↦ onePointShiftHom (Multiplicative.ofAdd ↑n)) :=
  isHereditaryConvergenceSeq_onePointShiftHom_nat.hasConvergenceProperty

/-- Sequence of integer translations $x \mapsto n + x$ on $\mathbb{R}$ lacks convergence. -/
theorem not_hasConvergenceProperty_addLeft_nat :
    ¬ HasConvergenceProperty (fun n : ℕ ↦ (Homeomorph.addLeft ↑n : ℝ ≃ₜ ℝ)) := by
  rintro ⟨a, b, α, hcol⟩
  refine not_tendsto_atTop_of_tendsto_nhds
    (hcol.tendsto_apply_of_tendsto tendsto_const_nhds (by linarith : b + 1 ≠ b)) ?_
  exact (tendsto_natCast_atTop_atTop.comp hcol.1.tendsto_atTop).atTop_add tendsto_const_nhds

/-- No subsequence of $x \mapsto n + x$ on $\mathbb{R}$ is a collapsing subsequence. -/
theorem not_isCollapseSubseq_addLeft_nat (α : ℕ → ℕ) (a b : ℝ) :
    ¬ IsCollapseSubseq (fun n : ℕ ↦ (Homeomorph.addLeft ↑n : ℝ ≃ₜ ℝ)) α a b :=
  fun h ↦ not_hasConvergenceProperty_addLeft_nat ⟨a, b, α, h⟩

/-- Translations $x \mapsto n + x$ on $\mathbb{R}$ are not a hereditary convergence sequence. -/
theorem not_isHereditaryConvergenceSeq_addLeft_nat :
    ¬ IsHereditaryConvergenceSeq (fun n : ℕ ↦ (Homeomorph.addLeft ↑n : ℝ ≃ₜ ℝ)) :=
  fun h ↦ not_hasConvergenceProperty_addLeft_nat h.hasConvergenceProperty

/-- The full homeomorphism group of $\mathbb{R}$ is not a convergence group. -/
theorem not_isConvergenceGroup_top_real : ¬ IsConvergenceGroup (⊤ : Subgroup (ℝ ≃ₜ ℝ)) := fun h ↦
  not_hasConvergenceProperty_addLeft_nat (h _ (fun _ ↦ Subgroup.mem_top _)
    fun _ _ hij ↦ by simpa using DFunLike.congr_fun hij 0)

end CircleHomeoClassificationAndConvergenceGroups

end PaperLib.Dynamics.Circle
