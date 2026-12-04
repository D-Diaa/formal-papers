/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import Mathlib.Topology.Compactness.Paracompact

import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Semicontinuity.Michael

/-!
# Majorized Correspondences and Maximal-Element Theorems

This module develops three classical classes of set-valued correspondences and their maximal-element
existence theorems in real topological vector spaces, all proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Class $U_\theta$ and $U_\theta$-majorized correspondences** (Yuan & Tarafdar 1999,
   Ding 1998): `IsClassUOn`, `IsUMajorantAt`, `IsUMajorizedOn`, and Ding's maximal-element
   theorem (`exists_mem_convexHull_isEmpty_of_isUMajorizedOn`, together with its convex-domain
   specialization `exists_mem_isEmpty_of_isUMajorizedOn_of_convex`) proved via the Fan–Glicksberg
   fixed-point theorem.
2. **Class $Q_\theta$ and $Q_\theta$-majorized correspondences** (Liu & Cai 2001): the bridge
   `HasOpenLowerSectionsOn.lowerHemicontinuousOn`, `IsClassQOn`, `IsClassQOpenSectionsOn`,
   `IsQMajorantAt`, `IsQMajorizedOn`, and Liu & Cai's maximal-element theorem
   (`exists_mem_isEmpty_of_isQMajorizedOn` and its compact-convex specialization
   `exists_mem_isEmpty_of_isQMajorizedOn_of_isCompact`) proved via partitions of unity,
   Michael's continuous selection theorem for correspondences with open lower sections, and
   Tychonoff's fixed-point theorem.
3. **Class $L_S$ and $L_S$-majorized correspondences** (Yuan 1999, Chang 2006, Ding 2007):
   `IsClassLSOn`, `IsLSMajorantAt`, `IsLSMajorizedOn`, and Chang's maximal-element theorem
   (`exists_mem_isEmpty_of_isLSMajorizedOn` and its compact-convex specialization
   `exists_mem_isEmpty_of_isLSMajorizedOn_of_isCompact`) proved via the
   Knaster–Kuratowski–Mazurkiewicz intersection theorem.

## Main definitions

- `IsClassUOn`, `IsUMajorantAt`, `IsUMajorizedOn`: class $U_\theta$ correspondences, local
  $U_\theta$-majorants, and $U_\theta$-majorized correspondences.
- `IsClassQOn`, `IsClassQOpenSectionsOn`, `IsQMajorantAt`, `IsQMajorizedOn`: class $Q_\theta$
  correspondences, the open-lower-section variant, local $Q_\theta$-majorants, and
  $Q_\theta$-majorized correspondences.
- `IsClassLSOn`, `IsLSMajorantAt`, `IsLSMajorizedOn`: class $L_S$ correspondences, local
  $L_S$-majorants, and $L_S$-majorized correspondences.

## Main results

- `IsClassUOn.isUMajorantAt`, `IsClassUOn.isUMajorizedOn`,
  `exists_mem_convexHull_isEmpty_of_isUMajorizedOn`,
  `exists_mem_isEmpty_of_isUMajorizedOn_of_convex`,
  `exists_mem_convexHull_isEmpty_of_isClassUOn`,
  `exists_mem_isEmpty_of_isClassUOn_of_convex`: Ding's maximal-element theorem and corollaries
  for $U_{\mathrm{id}}$-majorized correspondences in Hausdorff locally convex real topological
  vector spaces.
- `HasOpenLowerSectionsOn.lowerHemicontinuousOn`, `IsClassQOpenSectionsOn.isClassQOn`,
  `IsClassQOpenSectionsOn.isQMajorantAt`, `IsClassQOpenSectionsOn.isQMajorizedOn`,
  `exists_mem_isEmpty_of_isQMajorizedOn`,
  `exists_mem_isEmpty_of_isQMajorizedOn_of_isCompact`,
  `exists_mem_isEmpty_of_isClassQOpenSectionsOn`: Liu & Cai's maximal-element theorem and
  corollaries on paracompact normal convex sets.
- `IsClassLSOn.isLSMajorantAt`, `IsClassLSOn.isLSMajorizedOn`,
  `exists_mem_isEmpty_of_isLSMajorizedOn`,
  `exists_mem_isEmpty_of_isLSMajorizedOn_of_isCompact`, `exists_mem_isEmpty_of_isClassLSOn`:
  Chang's maximal-element theorem and corollaries under compact-convex coercivity in Hausdorff
  real topological vector spaces.

## References

- K. C. Border, *Fixed Point Theorems with Applications to Economics and Game Theory*, Cambridge
  University Press (1985), ISBN 9780521265645, doi:10.1017/cbo9780511625756.
- X. P. Ding, *Equilibria of noncompact generalized games with $U$-majorized preference
  correspondences*, Appl. Math. Lett. **11** (1998), 115–119,
  doi:10.1016/s0893-9659(98)00090-1.
- P. Deguire, K. K. Tan, and G. X.-Z. Yuan, *The study of maximal elements, fixed points for
  $\Phi$-majorized mappings and their applications to minimax and variational inequalities in
  product topological spaces*, Nonlinear Anal. **37** (1999), 933–951,
  doi:10.1016/s0362-546x(98)00084-4.
- G. X. Yuan, *KKM Theory and Applications in Nonlinear Analysis*, Marcel Dekker (1999).
- G. X.-Z. Yuan and E. Tarafdar, *Maximal elements and equilibria of generalized games for
  $U$-majorized and condensing correspondences*, Int. J. Math. Math. Sci. **22** (1999), 179–189,
  doi:10.1155/s0161171299221795.
- Z.-F. Shen, *Maximal Element Theorems of $H$-Majorized Correspondence and Existence of
  Equilibrium for Abstract Economies*, J. Math. Anal. Appl. **256** (2001), 67–79,
  doi:10.1006/jmaa.2000.7285.
- X. P. Ding, *Maximal elements of $L_S$-majorized mappings in product $L$-spaces and applications
  (I)*, Nonlinear Anal. **67** (2007), 963–973, doi:10.1016/j.na.2006.06.037.

## Tags

majorized correspondence, maximal element, Fan–Glicksberg, Michael selection, KKM theorem
-/

public section

section ClassUMajorized

open Filter Topology

/-- Let $E$ and $F$ be topological spaces with $F$ a real module, $X \subseteq E$,
$\theta : E \to F$, and $P : E \to \mathcal{P}(F)$. The correspondence $P$ belongs to class
$U_\theta$ on $X$ if $\theta(x) \notin P(x)$ for every $x \in X$, $P$ is upper hemicontinuous on
$X$, and $P(x)$ is closed and convex for every $x \in X$. -/
@[expose]
def IsClassUOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) : Prop :=
  (∀ x ∈ X, θ x ∉ P x) ∧ UpperHemicontinuousOn P X ∧ ∀ x ∈ X, IsClosed (P x) ∧ Convex ℝ (P x)

/-- Definitional unfolding of `IsClassUOn`. -/
lemma isClassUOn_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) :
    IsClassUOn X θ P ↔
      (∀ x ∈ X, θ x ∉ P x) ∧ UpperHemicontinuousOn P X ∧
        ∀ x ∈ X, IsClosed (P x) ∧ Convex ℝ (P x) :=
  Iff.rfl

/-- Unfolding characterization of `IsClassUOn`. -/
lemma isClassUOn_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F} :
    IsClassUOn X θ P ↔
      (∀ x ∈ X, θ x ∉ P x) ∧ UpperHemicontinuousOn P X ∧
        ∀ x ∈ X, IsClosed (P x) ∧ Convex ℝ (P x) :=
  Iff.rfl

/-- A correspondence $P_x : E \to \mathcal{P}(F)$ is a $U_\theta$-majorant of $P$ on $X$ at
$x \in E$ if there exists an open neighborhood $N \subseteq E$ of $x$ such that for every
$z \in X \cap N$, $P(z) \subseteq P_x(z)$ and $\theta(z) \notin P_x(z)$, while $P_x$ is upper
hemicontinuous on $X$ with closed convex values on $X$. -/
@[expose]
def IsUMajorantAt {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) (x : E) (P_x : E → Set F) : Prop :=
  ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ (∀ z ∈ X, z ∈ N → P z ⊆ P_x z ∧ θ z ∉ P_x z) ∧
    UpperHemicontinuousOn P_x X ∧ ∀ z ∈ X, IsClosed (P_x z) ∧ Convex ℝ (P_x z)

/-- Definitional unfolding of `IsUMajorantAt`. -/
lemma isUMajorantAt_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) (x : E) (P_x : E → Set F) :
    IsUMajorantAt X θ P x P_x ↔
      ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ (∀ z ∈ X, z ∈ N → P z ⊆ P_x z ∧ θ z ∉ P_x z) ∧
        UpperHemicontinuousOn P_x X ∧ ∀ z ∈ X, IsClosed (P_x z) ∧ Convex ℝ (P_x z) :=
  Iff.rfl

/-- Unfolding characterization of `IsUMajorantAt`. -/
lemma isUMajorantAt_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F} {x : E} {P_x : E → Set F} :
    IsUMajorantAt X θ P x P_x ↔
      ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ (∀ z ∈ X, z ∈ N → P z ⊆ P_x z ∧ θ z ∉ P_x z) ∧
        UpperHemicontinuousOn P_x X ∧ ∀ z ∈ X, IsClosed (P_x z) ∧ Convex ℝ (P_x z) :=
  Iff.rfl

/-- A correspondence $P : E \to \mathcal{P}(F)$ is $U_\theta$-majorized on $X \subseteq E$ if
every $x \in X$ with $P(x) \ne \emptyset$ admits a $U_\theta$-majorant $P_x$ on $X$ at $x$. -/
@[expose]
def IsUMajorizedOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) : Prop :=
  ∀ x ∈ X, (P x).Nonempty → ∃ P_x, IsUMajorantAt X θ P x P_x

/-- Definitional unfolding of `IsUMajorizedOn`. -/
lemma isUMajorizedOn_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) :
    IsUMajorizedOn X θ P ↔ ∀ x ∈ X, (P x).Nonempty → ∃ P_x, IsUMajorantAt X θ P x P_x :=
  Iff.rfl

/-- Unfolding characterization of `IsUMajorizedOn`. -/
lemma isUMajorizedOn_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F} :
    IsUMajorizedOn X θ P ↔ ∀ x ∈ X, (P x).Nonempty → ∃ P_x, IsUMajorantAt X θ P x P_x :=
  Iff.rfl

/-- Every correspondence of class $U_\theta$ on $X$ is its own $U_\theta$-majorant at each point
of $E$. -/
lemma IsClassUOn.isUMajorantAt {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F}
    (hP : IsClassUOn X θ P) (x : E) : IsUMajorantAt X θ P x P :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun z hz _ ↦ ⟨Set.Subset.rfl, hP.1 z hz⟩,
    hP.2.1, hP.2.2⟩

/-- Every correspondence of class $U_\theta$ on $X$ is $U_\theta$-majorized on $X$. -/
theorem IsClassUOn.isUMajorizedOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F}
    (hP : IsClassUOn X θ P) : IsUMajorizedOn X θ P :=
  fun x _ _ ↦ ⟨P, hP.isUMajorantAt x⟩

private lemma upperHemicontinuousOn_inter_isClosed {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {K : Set E} {L : Set F} {Q : E → Set F} (hQ : UpperHemicontinuousOn Q K)
    (hL : IsClosed L) : UpperHemicontinuousOn (fun z ↦ Q z ∩ L) K := by
  rw [upperHemicontinuousOn_iff_exists_open] at hQ ⊢
  intro z hz U hU hQU
  have hsub : Q z ⊆ U ∪ Lᶜ := fun y hy ↦ by
    by_cases hyL : y ∈ L
    · exact Or.inl (hQU ⟨hy, hyL⟩)
    · exact Or.inr hyL
  obtain ⟨V, hVo, hzV, hVsub⟩ := hQ z hz (U ∪ Lᶜ) (hU.union hL.isOpen_compl) hsub
  refine ⟨V, hVo, hzV, fun z' hz'K hz'V y ⟨hyQ, hyL⟩ ↦ ?_⟩
  rcases hVsub z' hz'K hz'V hyQ with hyU | hyLc
  · exact hyU
  · exact False.elim (hyLc hyL)

/-- **Ding's maximal-element theorem for $U_{\mathrm{id}}$-majorized correspondences**: let $E$
be a Hausdorff locally convex real topological vector space, $X \subseteq E$, and $D \subseteq E$
be a nonempty subset whose convex hull $K := \mathrm{conv}(D)$ is compact and contained in $X$.
If $P : E \to \mathcal{P}(E)$ satisfies $P(x) \subseteq D$ for every $x \in X$ and is
$U_{\mathrm{id}}$-majorized on $X$, then there exists $x^* \in \mathrm{conv}(D)$ such that
$P(x^*) = \emptyset$. -/
theorem exists_mem_convexHull_isEmpty_of_isUMajorizedOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {X D : Set E} (hD_ne : D.Nonempty) (hK_comp : IsCompact (convexHull ℝ D))
    (hKX : convexHull ℝ D ⊆ X) {P : E → Set E} (hPD : ∀ x ∈ X, P x ⊆ D)
    (hP : IsUMajorizedOn X id P) :
    ∃ xStar ∈ convexHull ℝ D, P xStar = ∅ := by
  classical
  set K : Set E := convexHull ℝ D
  have hK_ne : K.Nonempty := hD_ne.convexHull
  have hK_conv : Convex ℝ K := convex_convexHull ℝ D
  have hK_closed : IsClosed K := hK_comp.isClosed
  by_contra hno
  push Not at hno
  have hne : ∀ x ∈ K, (P x).Nonempty := hno
  -- Step 1: Extract a finite open cover of the compact set `K` by majorant neighborhoods.
  choose M hM using fun u : K ↦ hP u.1 (hKX u.2) (hne u.1 u.2)
  choose N hN_open huN hN_sub hM_uhc hM_cc using fun u : K ↦ hM u
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨s, hscov⟩ := isCompact_univ.elim_finite_subcover
    (fun u : K ↦ ((↑) : K → E) ⁻¹' N u)
    (fun u ↦ (hN_open u).preimage continuous_subtype_val)
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, huN u⟩)
  -- Step 2: Intersect active majorants on `K` into a closed-graph convex-valued correspondence `Φ`.
  let Q : K → E → Set E := fun x z ↦ M x z ∩ K
  have hQ_cg : ∀ x : K, HasClosedGraphOn K (Q x) := by
    intro x
    have hQ_uhc : UpperHemicontinuousOn (Q x) K :=
      upperHemicontinuousOn_inter_isClosed ((hM_uhc x).mono hKX) hK_closed
    have hQ_closed : ∀ z ∈ K, IsClosed (Q x z) := fun z hz ↦
      (hM_cc x z (hKX hz)).1.inter hK_closed
    exact (hasClosedGraphOn_iff_upperHemicontinuousOn hK_comp fun _ _ ↦ Set.inter_subset_right).mpr
      ⟨hQ_uhc, hQ_closed⟩
  let Φ : E → Set E := fun z ↦ K ∩ ⋂ (x ∈ s) (_ : z ∈ N x), M x z
  have hΦ_sub : ∀ z ∈ K, Φ z ⊆ K := fun _ _ ↦ Set.inter_subset_left
  have hΦ_ne : ∀ z ∈ K, (Φ z).Nonempty := by
    intro z hz
    obtain ⟨y, hyP⟩ := hne z hz
    refine ⟨y, ⟨subset_convexHull ℝ D (hPD z (hKX hz) hyP), ?_⟩⟩
    exact Set.mem_iInter₂.mpr fun x _ ↦ Set.mem_iInter.mpr fun hzN ↦
      (hN_sub x z (hKX hz) hzN).1 hyP
  have hΦ_conv : ∀ z ∈ K, Convex ℝ (Φ z) := fun z hz ↦
    hK_conv.inter (convex_iInter fun x ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
      (hM_cc x z (hKX hz)).2)
  have hΦ_cg : HasClosedGraphOn K Φ := by
    rw [hasClosedGraphOn_iff]
    have heq : correspondenceSubspaceGraph K Φ =
        ⋂ x ∈ s, ({p : K × K | (p.1 : E) ∈ N x}ᶜ ∪
          correspondenceSubspaceGraph K (Q x)) := by
      ext p
      simp only [mem_correspondenceSubspaceGraph_iff, Φ, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Q, p.2.2, and_true]
      refine ⟨fun h x hxs ↦ ?_, fun h ↦ ⟨trivial, fun x hxs hzN ↦ ?_⟩⟩
      · by_cases hzN : (p.1 : E) ∈ N x
        · exact Or.inr (h.2 x hxs hzN)
        · exact Or.inl hzN
      · rcases h x hxs with hzN' | hyM
        · exact False.elim (hzN' hzN)
        · exact hyM
    rw [heq]
    refine isClosed_biInter fun x _ ↦ IsClosed.union
      ((hN_open x).preimage continuous_subtype_val |>.preimage continuous_fst).isClosed_compl
      (hQ_cg x).isClosed_correspondenceSubspaceGraph
  -- Step 3: Apply the Fan–Glicksberg fixed-point theorem on `K` to reach a contradiction.
  obtain ⟨zStar, hzStar⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace hK_ne hK_comp hK_conv
    hΦ_cg hΦ_ne hΦ_conv hΦ_sub
  obtain ⟨x₀, hx₀s, hzStarN⟩ := Set.mem_iUnion₂.mp (hscov (Set.mem_univ ⟨zStar, hzStar.mem⟩))
  have hzStar_in : zStar ∈ M x₀ zStar :=
    (Set.mem_iInter.mp (Set.mem_iInter₂.mp hzStar.mem_apply.2 x₀ hx₀s)) hzStarN
  exact (hN_sub x₀ zStar (hKX hzStar.mem) hzStarN).2 hzStar_in

/-- Specialization of Ding's maximal-element theorem to a nonempty compact convex subset
$D \subseteq X$: if $P : E \to \mathcal{P}(E)$ satisfies $P(x) \subseteq D$ for every $x \in X$
and is $U_{\mathrm{id}}$-majorized on $X$, then there exists $x^* \in D$ such that
$P(x^*) = \emptyset$. -/
theorem exists_mem_isEmpty_of_isUMajorizedOn_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {X D : Set E} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hD_conv : Convex ℝ D) (hDX : D ⊆ X) {P : E → Set E} (hPD : ∀ x ∈ X, P x ⊆ D)
    (hP : IsUMajorizedOn X id P) :
    ∃ xStar ∈ D, P xStar = ∅ := by
  have hconv_eq : convexHull ℝ D = D := hD_conv.convexHull_eq
  obtain ⟨xStar, hxStar, hempty_eq⟩ := exists_mem_convexHull_isEmpty_of_isUMajorizedOn hD_ne
    (by rwa [hconv_eq]) (by rwa [hconv_eq]) hPD hP
  exact ⟨xStar, hconv_eq ▸ hxStar, hempty_eq⟩

/-- Corollary of Ding's maximal-element theorem for correspondences of class $U_{\mathrm{id}}$. -/
theorem exists_mem_convexHull_isEmpty_of_isClassUOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {X D : Set E} (hD_ne : D.Nonempty) (hK_comp : IsCompact (convexHull ℝ D))
    (hKX : convexHull ℝ D ⊆ X) {P : E → Set E} (hPD : ∀ x ∈ X, P x ⊆ D)
    (hP : IsClassUOn X id P) :
    ∃ xStar ∈ convexHull ℝ D, P xStar = ∅ :=
  exists_mem_convexHull_isEmpty_of_isUMajorizedOn hD_ne hK_comp hKX hPD hP.isUMajorizedOn

/-- Corollary of Ding's maximal-element theorem for correspondences of class $U_{\mathrm{id}}$ on
a nonempty compact convex subset $D \subseteq X$. -/
theorem exists_mem_isEmpty_of_isClassUOn_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {X D : Set E} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hD_conv : Convex ℝ D) (hDX : D ⊆ X) {P : E → Set E} (hPD : ∀ x ∈ X, P x ⊆ D)
    (hP : IsClassUOn X id P) :
    ∃ xStar ∈ D, P xStar = ∅ :=
  exists_mem_isEmpty_of_isUMajorizedOn_of_convex hD_ne hD_comp hD_conv hDX hPD hP.isUMajorizedOn

end ClassUMajorized

section ClassQMajorized

open Filter Topology

/-- If a correspondence $f : \alpha \to \mathcal{P}(\beta)$ has open lower sections on
$s \subseteq \alpha$, then $f$ is lower hemicontinuous on $s$. -/
theorem HasOpenLowerSectionsOn.lowerHemicontinuousOn {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → Set β} {s : Set α} (hf : HasOpenLowerSectionsOn f s) :
    LowerHemicontinuousOn f s :=
  lowerHemicontinuous_restrict_iff.mp
    (hasOpenLowerSections_restrict_iff.mpr hf).lowerHemicontinuous

/-- Let $E$ and $F$ be topological spaces with $F$ a real module, $X \subseteq E$,
$\theta : E \to F$, and $P : E \to \mathcal{P}(F)$. The correspondence $P$ belongs to class
$Q_\theta$ on $X$ if $\theta(x) \notin \overline{P(x)}$ for every $x \in X$, $P$ is lower
hemicontinuous on $X$, and $P(x)$ is open and convex for every $x \in X$. -/
@[expose]
def IsClassQOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) : Prop :=
  (∀ x ∈ X, θ x ∉ closure (P x)) ∧ LowerHemicontinuousOn P X ∧
    ∀ x ∈ X, IsOpen (P x) ∧ Convex ℝ (P x)

/-- Definitional unfolding of `IsClassQOn`. -/
lemma isClassQOn_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) :
    IsClassQOn X θ P ↔
      (∀ x ∈ X, θ x ∉ closure (P x)) ∧ LowerHemicontinuousOn P X ∧
        ∀ x ∈ X, IsOpen (P x) ∧ Convex ℝ (P x) :=
  Iff.rfl

/-- Unfolding characterization of `IsClassQOn`. -/
lemma isClassQOn_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F} :
    IsClassQOn X θ P ↔
      (∀ x ∈ X, θ x ∉ closure (P x)) ∧ LowerHemicontinuousOn P X ∧
        ∀ x ∈ X, IsOpen (P x) ∧ Convex ℝ (P x) :=
  Iff.rfl

/-- Open-lower-section variant of class $Q_\theta$ on $X$: $\theta(x) \notin \overline{P(x)}$ for
every $x \in X$, $P$ has open lower sections on $X$, and $P(x)$ is convex for every $x \in X$. -/
@[expose]
def IsClassQOpenSectionsOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) : Prop :=
  (∀ x ∈ X, θ x ∉ closure (P x)) ∧ HasOpenLowerSectionsOn P X ∧ ∀ x ∈ X, Convex ℝ (P x)

/-- Definitional unfolding of `IsClassQOpenSectionsOn`. -/
lemma isClassQOpenSectionsOn_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) :
    IsClassQOpenSectionsOn X θ P ↔
      (∀ x ∈ X, θ x ∉ closure (P x)) ∧ HasOpenLowerSectionsOn P X ∧ ∀ x ∈ X, Convex ℝ (P x) :=
  Iff.rfl

/-- Unfolding characterization of `IsClassQOpenSectionsOn`. -/
lemma isClassQOpenSectionsOn_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F} :
    IsClassQOpenSectionsOn X θ P ↔
      (∀ x ∈ X, θ x ∉ closure (P x)) ∧ HasOpenLowerSectionsOn P X ∧ ∀ x ∈ X, Convex ℝ (P x) :=
  Iff.rfl

/-- Every open-valued correspondence satisfying `IsClassQOpenSectionsOn` belongs to class
$Q_\theta$. -/
lemma IsClassQOpenSectionsOn.isClassQOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F}
    (hP : IsClassQOpenSectionsOn X θ P) (hopen : ∀ x ∈ X, IsOpen (P x)) :
    IsClassQOn X θ P :=
  ⟨hP.1, hP.2.1.lowerHemicontinuousOn, fun x hx ↦ ⟨hopen x hx, hP.2.2 x hx⟩⟩

/-- A correspondence $P_x : E \to \mathcal{P}(F)$ is a $Q_\theta$-majorant of $P$ on $X$ at
$x \in E$ if there exists an open neighborhood $N \subseteq E$ of $x$ such that for every
$z \in X \cap N$, $P(z) \subseteq P_x(z)$ and $\theta(z) \notin \overline{P_x(z)}$, while $P_x$
has open lower sections on $X$ and convex values on $X$. -/
@[expose]
def IsQMajorantAt {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) (x : E) (P_x : E → Set F) : Prop :=
  ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ (∀ z ∈ X, z ∈ N → P z ⊆ P_x z ∧ θ z ∉ closure (P_x z)) ∧
    HasOpenLowerSectionsOn P_x X ∧ ∀ z ∈ X, Convex ℝ (P_x z)

/-- Definitional unfolding of `IsQMajorantAt`. -/
lemma isQMajorantAt_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) (x : E) (P_x : E → Set F) :
    IsQMajorantAt X θ P x P_x ↔
      ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ (∀ z ∈ X, z ∈ N → P z ⊆ P_x z ∧ θ z ∉ closure (P_x z)) ∧
        HasOpenLowerSectionsOn P_x X ∧ ∀ z ∈ X, Convex ℝ (P_x z) :=
  Iff.rfl

/-- Unfolding characterization of `IsQMajorantAt`. -/
lemma isQMajorantAt_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F} {x : E} {P_x : E → Set F} :
    IsQMajorantAt X θ P x P_x ↔
      ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ (∀ z ∈ X, z ∈ N → P z ⊆ P_x z ∧ θ z ∉ closure (P_x z)) ∧
        HasOpenLowerSectionsOn P_x X ∧ ∀ z ∈ X, Convex ℝ (P_x z) :=
  Iff.rfl

/-- A correspondence $P : E \to \mathcal{P}(F)$ is $Q_\theta$-majorized on $X \subseteq E$ if
every $x \in X$ with $P(x) \ne \emptyset$ admits a $Q_\theta$-majorant $P_x$ on $X$ at $x$. -/
@[expose]
def IsQMajorizedOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) : Prop :=
  ∀ x ∈ X, (P x).Nonempty → ∃ P_x, IsQMajorantAt X θ P x P_x

/-- Definitional unfolding of `IsQMajorizedOn`. -/
lemma isQMajorizedOn_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] (X : Set E) (θ : E → F) (P : E → Set F) :
    IsQMajorizedOn X θ P ↔ ∀ x ∈ X, (P x).Nonempty → ∃ P_x, IsQMajorantAt X θ P x P_x :=
  Iff.rfl

/-- Unfolding characterization of `IsQMajorizedOn`. -/
lemma isQMajorizedOn_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F} :
    IsQMajorizedOn X θ P ↔ ∀ x ∈ X, (P x).Nonempty → ∃ P_x, IsQMajorantAt X θ P x P_x :=
  Iff.rfl

/-- Every correspondence satisfying `IsClassQOpenSectionsOn` is its own $Q_\theta$-majorant at
each point of $E$. -/
lemma IsClassQOpenSectionsOn.isQMajorantAt {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F}
    (hP : IsClassQOpenSectionsOn X θ P) (x : E) : IsQMajorantAt X θ P x P :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun z hz _ ↦ ⟨Set.Subset.rfl, hP.1 z hz⟩,
    hP.2.1, hP.2.2⟩

/-- Every correspondence satisfying `IsClassQOpenSectionsOn` is $Q_\theta$-majorized on $X$. -/
theorem IsClassQOpenSectionsOn.isQMajorizedOn {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] {X : Set E} {θ : E → F} {P : E → Set F}
    (hP : IsClassQOpenSectionsOn X θ P) : IsQMajorizedOn X θ P :=
  fun x _ _ ↦ ⟨P, hP.isQMajorantAt x⟩

/-- **Liu–Cai maximal-element theorem for $Q_{\mathrm{id}}$-majorized correspondences**: let $E$
be a Hausdorff locally convex real topological vector space, $X \subseteq E$ be a convex subset
whose subspace topology is paracompact and normal, and $D \subseteq E$ be a nonempty subset such
that $K := \overline{\mathrm{conv}(D)}$ is compact and contained in $X$. If
$P : E \to \mathcal{P}(E)$ satisfies $P(x) \subseteq D$ for every $x \in X$ and is
$Q_{\mathrm{id}}$-majorized on $X$, then there exists $x^* \in X$ such that $P(x^*) = \emptyset$. -/
theorem exists_mem_isEmpty_of_isQMajorizedOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {X D : Set E} [ParacompactSpace X] [NormalSpace X] (hX_conv : Convex ℝ X)
    (hD_ne : D.Nonempty) (hK_comp : IsCompact (closure (convexHull ℝ D)))
    (hKX : closure (convexHull ℝ D) ⊆ X) {P : E → Set E} (hPD : ∀ x ∈ X, P x ⊆ D)
    (hP : IsQMajorizedOn X id P) :
    ∃ xStar ∈ X, P xStar = ∅ := by
  classical
  have _ := hX_conv
  set K : Set E := closure (convexHull ℝ D)
  have hK_ne : K.Nonempty := hD_ne.convexHull.closure
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ D).closure
  by_contra hno
  push Not at hno
  have hne : ∀ x ∈ X, (P x).Nonempty := hno
  -- Step 1: Choose local `Q_id`-majorants and a subordinate partition of unity on `X`.
  choose M hM using fun u : X ↦ hP u.1 u.2 (hne u.1 u.2)
  choose N hN_open huN hN_sub hM_ols hM_conv using fun u : X ↦ hM u
  let U : X → Set X := fun u ↦ ((↑) : X → E) ⁻¹' N u
  have hU_open : ∀ u : X, IsOpen (U u) := fun u ↦ (hN_open u).preimage continuous_subtype_val
  have hU_cov : (Set.univ : Set X) ⊆ ⋃ u : X, U u := fun u _ ↦ Set.mem_iUnion.mpr ⟨u, huN u⟩
  obtain ⟨φ, hφ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU_open hU_cov
  -- Step 2: Intersect majorants over active supports to obtain an open-lower-section map `Ψ`.
  let Ψ : X → Set E := fun z ↦ K ∩ ⋂ (u : X) (_ : z ∈ tsupport (φ u)), M u z.1
  have hΨ_ne : ∀ z : X, (Ψ z).Nonempty := by
    intro z
    obtain ⟨y, hyP⟩ := hne z.1 z.2
    refine ⟨y, ⟨subset_closure (subset_convexHull ℝ D (hPD z.1 z.2 hyP)), ?_⟩⟩
    exact Set.mem_iInter₂.mpr fun u hzu ↦
      (hN_sub u z.1 z.2 (hφ_sub u hzu)).1 hyP
  have hΨ_conv : ∀ z : X, Convex ℝ (Ψ z) := fun z ↦
    hK_conv.inter (convex_iInter fun u ↦ convex_iInter fun _ ↦ hM_conv u z.1 z.2)
  have hΨ_ols : HasOpenLowerSections Ψ := by
    rw [hasOpenLowerSections_iff_isOpen]
    intro b
    rw [isOpen_iff_forall_mem_open]
    intro z₀ hb₀
    obtain ⟨V, hV_nhds, hV_fin⟩ := φ.locallyFinite_tsupport z₀
    obtain ⟨V₀, hV₀V, hV₀_open, hz₀V₀⟩ := mem_nhds_iff.mp hV_nhds
    let S₀ : Finset X := hV_fin.toFinset
    let O : X → Set X := fun u ↦ (tsupport (φ u))ᶜ ∪ {z : X | b ∈ M u z.1}
    have hO_open : ∀ u : X, IsOpen (O u) := by
      intro u
      have hsec : IsOpen {z : X | b ∈ M u z.1} :=
        hasOpenLowerSections_iff_isOpen.mp (hasOpenLowerSections_restrict_iff.mpr (hM_ols u)) b
      exact isClosed_closure.isOpen_compl.union hsec
    refine ⟨V₀ ∩ ⋂ u ∈ S₀, O u, ?_,
      hV₀_open.inter (S₀.finite_toSet.isOpen_biInter fun u _ ↦ hO_open u),
      ⟨hz₀V₀, Set.mem_iInter₂.mpr fun u _ ↦ ?_⟩⟩
    · intro z ⟨hzV₀, hzO⟩
      refine ⟨hb₀.1, Set.mem_iInter₂.mpr fun u hzu ↦ ?_⟩
      have huS₀ : u ∈ S₀ := hV_fin.mem_toFinset.mpr ⟨z, hzu, hV₀V hzV₀⟩
      rcases Set.mem_iInter₂.mp hzO u huS₀ with hnot | hbM
      · exact False.elim (hnot hzu)
      · exact hbM
    · by_cases hz₀u : z₀ ∈ tsupport (φ u)
      · exact Or.inr (Set.mem_iInter₂.mp hb₀.2 u hz₀u)
      · exact Or.inl hz₀u
  -- Step 3: Extract a continuous selection via Michael's theorem and find a fixed point on `K`.
  obtain ⟨f, hf_cont, hf_mem⟩ := hΨ_ols.exists_continuous_selection hΨ_ne hΨ_conv
  obtain ⟨x₀, _⟩ := hK_ne
  let g : E → E := fun x ↦ if hx : x ∈ X then f ⟨x, hx⟩ else x₀
  have hg_cont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : K.domRestrict g = f ∘ Set.inclusion hKX := by
      ext ⟨x, hx⟩
      simp [g, hKX hx]
    rw [hdom]
    exact hf_cont.comp (continuous_inclusion hKX)
  have hg_maps : Set.MapsTo g K K := by
    intro x hx
    dsimp only [g]
    rw [dite_eq_left (hKX hx)]
    exact (hf_mem ⟨x, hKX hx⟩).1
  obtain ⟨xStar, hxStarK, hfix⟩ := exists_isFixedPt_of_locallyConvexSpace
    hD_ne.convexHull.closure hK_comp hK_conv hg_cont hg_maps
  -- Step 4: Evaluate at an active partition index to contradict `xStar ∉ closure (M u₀ xStar)`.
  let zStar : X := ⟨xStar, hKX hxStarK⟩
  have hsum : ∑ᶠ u : X, φ u zStar = 1 := φ.sum_eq_one (Set.mem_univ zStar)
  have hex_u : ∃ u₀ : X, φ u₀ zStar ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hsum
  obtain ⟨u₀, hu₀⟩ := hex_u
  have hzStar_tsupp : zStar ∈ tsupport (φ u₀) := subset_tsupport _ hu₀
  have hxStar_mem : xStar ∈ M u₀ xStar := by
    have hmem := hf_mem zStar
    have hfix' : f zStar = xStar := by
      simpa [Function.IsFixedPt, g, zStar, hKX hxStarK] using hfix
    rw [hfix'] at hmem
    exact Set.mem_iInter₂.mp hmem.2 u₀ hzStar_tsupp
  have hxStar_not : xStar ∉ closure (M u₀ xStar) :=
    (hN_sub u₀ xStar (hKX hxStarK) (hφ_sub u₀ hzStar_tsupp)).2
  exact hxStar_not (subset_closure hxStar_mem)

/-- Specialization of Liu & Cai's maximal-element theorem to a nonempty compact convex subset
$K \subseteq E$: if $P : E \to \mathcal{P}(E)$ satisfies $P(x) \subseteq K$ for every $x \in K$
and is $Q_{\mathrm{id}}$-majorized on $K$, then there exists $x^* \in K$ such that
$P(x^*) = \emptyset$. -/
theorem exists_mem_isEmpty_of_isQMajorizedOn_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {P : E → Set E} (hPK : ∀ x ∈ K, P x ⊆ K)
    (hP : IsQMajorizedOn K id P) :
    ∃ xStar ∈ K, P xStar = ∅ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hcl_eq : closure (convexHull ℝ K) = K := by
    rw [hK_conv.convexHull_eq, hK_comp.isClosed.closure_eq]
  exact exists_mem_isEmpty_of_isQMajorizedOn hK_conv hK_ne (by rwa [hcl_eq])
    (by rw [hcl_eq]) hPK hP

/-- Corollary of Liu & Cai's maximal-element theorem for correspondences satisfying
`IsClassQOpenSectionsOn`. -/
theorem exists_mem_isEmpty_of_isClassQOpenSectionsOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {X D : Set E} [ParacompactSpace X] [NormalSpace X] (hX_conv : Convex ℝ X)
    (hD_ne : D.Nonempty) (hK_comp : IsCompact (closure (convexHull ℝ D)))
    (hKX : closure (convexHull ℝ D) ⊆ X) {P : E → Set E} (hPD : ∀ x ∈ X, P x ⊆ D)
    (hP : IsClassQOpenSectionsOn X id P) :
    ∃ xStar ∈ X, P xStar = ∅ :=
  exists_mem_isEmpty_of_isQMajorizedOn hX_conv hD_ne hK_comp hKX hPD hP.isQMajorizedOn

end ClassQMajorized

section ClassLSMajorized

open Filter Topology

/-- Let $E$ be a topological real module, $X \subseteq E$, $S : E \to E$, and
$P : E \to \mathcal{P}(E)$. The correspondence $P$ belongs to class $L_S$ on $X$ if
$S(z) \notin P(z)$ for every $z \in X$, $P(z)$ is convex for every $z \in X$, and
$\{z \in X \mid y \in P(z)\}$ is open in $X$ for every $y \in X$. -/
@[expose]
def IsClassLSOn {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (X : Set E) (S : E → E) (P : E → Set E) : Prop :=
  (∀ z ∈ X, S z ∉ P z) ∧ (∀ z ∈ X, Convex ℝ (P z)) ∧ ∀ y ∈ X, IsOpen {z : X | y ∈ P z.1}

/-- Definitional unfolding of `IsClassLSOn`. -/
lemma isClassLSOn_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (X : Set E) (S : E → E) (P : E → Set E) :
    IsClassLSOn X S P ↔
      (∀ z ∈ X, S z ∉ P z) ∧ (∀ z ∈ X, Convex ℝ (P z)) ∧ ∀ y ∈ X, IsOpen {z : X | y ∈ P z.1} :=
  Iff.rfl

/-- Unfolding characterization of `IsClassLSOn`. -/
lemma isClassLSOn_iff {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {X : Set E} {S : E → E} {P : E → Set E} :
    IsClassLSOn X S P ↔
      (∀ z ∈ X, S z ∉ P z) ∧ (∀ z ∈ X, Convex ℝ (P z)) ∧ ∀ y ∈ X, IsOpen {z : X | y ∈ P z.1} :=
  Iff.rfl

/-- A correspondence $B_x : E \to \mathcal{P}(E)$ is an $L_S$-majorant of $P$ on $X$ at
$x \in E$ if there exists an open neighborhood $N \subseteq E$ of $x$ such that
$P(z) \subseteq B_x(z)$ for every $z \in X \cap N$, $S(z) \notin B_x(z)$ for every $z \in X$,
$B_x(z)$ is convex for every $z \in X$, and $\{z \in X \mid y \in B_x(z)\}$ is open in $X$ for
every $y \in X$. -/
@[expose]
def IsLSMajorantAt {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (X : Set E) (S : E → E) (P : E → Set E) (x : E) (B_x : E → Set E) : Prop :=
  ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ (∀ z ∈ X, z ∈ N → P z ⊆ B_x z) ∧
    (∀ z ∈ X, S z ∉ B_x z) ∧ (∀ z ∈ X, Convex ℝ (B_x z)) ∧
    ∀ y ∈ X, IsOpen {z : X | y ∈ B_x z.1}

/-- Definitional unfolding of `IsLSMajorantAt`. -/
lemma isLSMajorantAt_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (X : Set E) (S : E → E) (P : E → Set E) (x : E) (B_x : E → Set E) :
    IsLSMajorantAt X S P x B_x ↔
      ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ (∀ z ∈ X, z ∈ N → P z ⊆ B_x z) ∧
        (∀ z ∈ X, S z ∉ B_x z) ∧ (∀ z ∈ X, Convex ℝ (B_x z)) ∧
        ∀ y ∈ X, IsOpen {z : X | y ∈ B_x z.1} :=
  Iff.rfl

/-- Unfolding characterization of `IsLSMajorantAt`. -/
lemma isLSMajorantAt_iff {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {X : Set E} {S : E → E} {P : E → Set E} {x : E} {B_x : E → Set E} :
    IsLSMajorantAt X S P x B_x ↔
      ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ (∀ z ∈ X, z ∈ N → P z ⊆ B_x z) ∧
        (∀ z ∈ X, S z ∉ B_x z) ∧ (∀ z ∈ X, Convex ℝ (B_x z)) ∧
        ∀ y ∈ X, IsOpen {z : X | y ∈ B_x z.1} :=
  Iff.rfl

/-- A correspondence $P : E \to \mathcal{P}(E)$ is $L_S$-majorized on $X \subseteq E$ if every
$x \in X$ with $P(x) \ne \emptyset$ admits an $L_S$-majorant $B_x$ on $X$ at $x$. -/
@[expose]
def IsLSMajorizedOn {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (X : Set E) (S : E → E) (P : E → Set E) : Prop :=
  ∀ x ∈ X, (P x).Nonempty → ∃ B_x, IsLSMajorantAt X S P x B_x

/-- Definitional unfolding of `IsLSMajorizedOn`. -/
lemma isLSMajorizedOn_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (X : Set E) (S : E → E) (P : E → Set E) :
    IsLSMajorizedOn X S P ↔ ∀ x ∈ X, (P x).Nonempty → ∃ B_x, IsLSMajorantAt X S P x B_x :=
  Iff.rfl

/-- Unfolding characterization of `IsLSMajorizedOn`. -/
lemma isLSMajorizedOn_iff {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {X : Set E} {S : E → E} {P : E → Set E} :
    IsLSMajorizedOn X S P ↔ ∀ x ∈ X, (P x).Nonempty → ∃ B_x, IsLSMajorantAt X S P x B_x :=
  Iff.rfl

/-- Every correspondence of class $L_S$ on $X$ is its own $L_S$-majorant at each point of $E$. -/
lemma IsClassLSOn.isLSMajorantAt {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {X : Set E} {S : E → E} {P : E → Set E} (hP : IsClassLSOn X S P) (x : E) :
    IsLSMajorantAt X S P x P :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun _ _ _ ↦ Set.Subset.rfl, hP.1, hP.2.1, hP.2.2⟩

/-- Every correspondence of class $L_S$ on $X$ is $L_S$-majorized on $X$. -/
theorem IsClassLSOn.isLSMajorizedOn {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {X : Set E} {S : E → E} {P : E → Set E} (hP : IsClassLSOn X S P) :
    IsLSMajorizedOn X S P :=
  fun x _ _ ↦ ⟨P, hP.isLSMajorantAt x⟩

private lemma exists_isOpen_closure_inter_subset {E : Type*} [TopologicalSpace E] [T2Space E]
    {C N : Set E} (hC : IsCompact C) (hN : IsOpen N) {x : E} (hxN : x ∈ N) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ closure W ∩ C ⊆ N := by
  have hCN_comp : IsCompact (C \ N) := hC.diff hN
  have hx_not : x ∉ C \ N := fun h ↦ h.2 hxN
  obtain ⟨V, W, hVo, hWo, hCN_V, hxW, hdisj⟩ :=
    IsCompact.separation_of_notMem hCN_comp hx_not
  refine ⟨W, hWo, hxW, fun z ⟨hzW, hzC⟩ ↦ ?_⟩
  by_contra hzN
  obtain ⟨w, hwV, hwW⟩ := mem_closure_iff.mp hzW V hVo (hCN_V ⟨hzC, hzN⟩)
  exact Set.disjoint_left.mp hdisj hwV hwW

private lemma isOpen_lowerSection_of_subset {E : Type*} [TopologicalSpace E] {S X : Set E}
    (hSX : S ⊆ X) {Q : E → Set E} {y : E} (hQ : IsOpen {z : X | y ∈ Q z.1}) :
    IsOpen {z : S | y ∈ Q z.1} :=
  hQ.preimage (continuous_inclusion hSX)

private lemma isOpen_lowerSection_biInter_closed {E ι : Type*} [TopologicalSpace E] {S : Set E}
    {t : Finset ι} {C : ι → Set E} {B : ι → E → Set E} {y : E} (hC : ∀ i ∈ t, IsClosed (C i))
    (hB : ∀ i ∈ t, IsOpen {z : S | y ∈ B i z.1}) :
    IsOpen {z : S | y ∈ ⋂ (i ∈ t) (_ : z.1 ∈ C i), B i z.1} := by
  have heq : {z : S | y ∈ ⋂ (i ∈ t) (_ : z.1 ∈ C i), B i z.1} =
      ⋂ i ∈ t, (((↑) : S → E) ⁻¹' C i)ᶜ ∪ {z : S | y ∈ B i z.1} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_preimage]
    refine ⟨fun h i hi ↦ ?_, fun h i hi hzC ↦ ?_⟩
    · by_cases hzC : z.1 ∈ C i
      · exact Or.inr (h i hi hzC)
      · exact Or.inl hzC
    · exact (h i hi).resolve_left (not_not.mpr hzC)
  rw [heq]
  exact t.finite_toSet.isOpen_biInter fun i hi ↦
    ((hC i hi).preimage continuous_subtype_val).isOpen_compl.union (hB i hi)

/-- **Chang's maximal-element theorem for $L_{\mathrm{id}}$-majorized correspondences**: let $E$
be a Hausdorff real topological vector space, $X \subseteq E$ be a nonempty convex subset, and
$P : E \to \mathcal{P}(E)$ satisfy $P(x) \subseteq X$ for every $x \in X$ and be
$L_{\mathrm{id}}$-majorized on $X$. Suppose there exists a compact set $D \subseteq X$ such that
every finite subset $S \subseteq X$ is contained in a compact convex subset $K \subseteq X$
satisfying $K \setminus \bigcup_{y \in K} \{z \in X \mid y \in P(z)\} \subseteq D$. Then there
exists $x^* \in D$ such that $P(x^*) = \emptyset$. -/
theorem exists_mem_isEmpty_of_isLSMajorizedOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {X D : Set E} (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hDX : D ⊆ X)
    (hD_comp : IsCompact D) {P : E → Set E} (hPX : ∀ x ∈ X, P x ⊆ X)
    (hP : IsLSMajorizedOn X id P)
    (hcoerc : ∀ S : Set E, S.Finite → S ⊆ X →
      ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ K ⊆ X ∧ S ⊆ K ∧
        K \ (⋃ y ∈ K, {z ∈ X | y ∈ P z}) ⊆ D) :
    ∃ xStar ∈ D, P xStar = ∅ := by
  classical
  have _ := hX_conv
  by_contra hno
  push Not at hno
  have hD_ne_val : ∀ x ∈ D, (P x).Nonempty := hno
  -- Step 1: Cover `D` finitely by shrunk majorant neighborhoods and form the local envelope `Φ_D`.
  choose B hB using fun u : D ↦ hP u.1 (hDX u.2) (hD_ne_val u.1 u.2)
  choose N hN_open huN hN_sub hB_irrefl hB_conv hB_open using fun u : D ↦ hB u
  choose W hWo huW hW_clos using fun u : D ↦
    exists_isOpen_closure_inter_subset hD_comp (hN_open u) (huN u)
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_comp
  obtain ⟨T₀, hT₀_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun u : D ↦ ((↑) : D → E) ⁻¹' W u)
    (fun u ↦ (hWo u).preimage continuous_subtype_val)
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, huW u⟩)
  let C : D → Set E := fun x ↦ closure (W x) ∩ D
  have hC_closed : ∀ x : D, IsClosed (C x) := fun _ ↦ isClosed_closure.inter hD_comp.isClosed
  have hC_sub : ∀ x : D, C x ⊆ N x := fun x ↦ hW_clos x
  let Φ_D : E → Set E := fun z ↦ ⋂ (x ∈ T₀) (_ : z ∈ C x), B x z
  have hΦ_D_open : ∀ y ∈ X, IsOpen {z : X | y ∈ Φ_D z.1} := fun y hy ↦
    isOpen_lowerSection_biInter_closed (fun x _ ↦ hC_closed x) (fun x _ ↦ hB_open x y hy)
  -- Step 2: Extract a finite witness set `S₀ ⊆ X` covering `D` under `Φ_D`, then apply coercivity.
  obtain ⟨S₀, hS₀X, hS₀_cov⟩ : ∃ S₀ : Finset E, (S₀ : Set E) ⊆ X ∧
      ∀ z ∈ D, ∃ y ∈ S₀, y ∈ Φ_D z := by
    let V_y : X → Set D := fun y ↦ {z : D | y.1 ∈ Φ_D z.1}
    have hV_open : ∀ y : X, IsOpen (V_y y) := fun y ↦
      isOpen_lowerSection_of_subset hDX (hΦ_D_open y.1 y.2)
    have hV_cov : (Set.univ : Set D) ⊆ ⋃ y : X, V_y y := by
      intro z _
      obtain ⟨y, hyP⟩ := hD_ne_val z.1 z.2
      refine Set.mem_iUnion.mpr ⟨⟨y, hPX z.1 (hDX z.2) hyP⟩, ?_⟩
      exact Set.mem_iInter₂.mpr fun x _ ↦ Set.mem_iInter.mpr fun hzC ↦
        hN_sub x z.1 (hDX z.2) (hC_sub x hzC) hyP
    obtain ⟨t, htcov⟩ := isCompact_univ.elim_finite_subcover V_y hV_open hV_cov
    refine ⟨t.image Subtype.val, ?_, fun z hzD ↦ ?_⟩
    · intro y hy
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.mp hy
      exact y'.2
    · obtain ⟨y', hy't, hzV⟩ := Set.mem_iUnion₂.mp (htcov (Set.mem_univ ⟨z, hzD⟩))
      exact ⟨y'.1, Finset.mem_image_of_mem _ hy't, hzV⟩
  obtain ⟨x₀, hx₀X⟩ := hX_ne
  let S₁ : Set E := insert x₀ (S₀ : Set E)
  have hS₁_fin : S₁.Finite := S₀.finite_toSet.insert x₀
  have hS₁X : S₁ ⊆ X := Set.insert_subset hx₀X hS₀X
  obtain ⟨K, hK_comp, hK_conv, hKX, hS₁K, hK_coerc⟩ := hcoerc S₁ hS₁_fin hS₁X
  have hK_ne : K.Nonempty := ⟨x₀, hS₁K (Set.mem_insert x₀ _)⟩
  have hK_ne_val : ∀ z ∈ K, (P z).Nonempty := by
    intro z hzK
    by_cases hzD : z ∈ D
    · exact hD_ne_val z hzD
    · have hz_in : z ∈ ⋃ y ∈ K, {z' ∈ X | y ∈ P z'} := by
        by_contra hnot
        exact hzD (hK_coerc ⟨hzK, hnot⟩)
      obtain ⟨y, _, hyP⟩ := Set.mem_iUnion₂.mp hz_in
      exact ⟨y, hyP.2⟩
  -- Step 3: Refine the cover of `D` inside `K` and cover the compact complement `K \ U`.
  have hx_of_ex : ∀ u : D, ∃ x ∈ T₀, u.1 ∈ W x := by
    intro u
    obtain ⟨x, hxT₀, hxu⟩ := Set.mem_iUnion₂.mp (hT₀_cov (Set.mem_univ u))
    exact ⟨x, hxT₀, hxu⟩
  choose x_of hx_ofT₀ hx_ofW using hx_of_ex
  have hW'_ex : ∀ u : D,
      ∃ W' : Set E, IsOpen W' ∧ u.1 ∈ W' ∧ closure W' ∩ K ⊆ W (x_of u) ∩ N (x_of u) := by
    intro u
    have huWN : u.1 ∈ W (x_of u) ∩ N (x_of u) :=
      ⟨hx_ofW u, hC_sub (x_of u) ⟨subset_closure (hx_ofW u), u.2⟩⟩
    exact exists_isOpen_closure_inter_subset hK_comp
      ((hWo (x_of u)).inter (hN_open (x_of u))) huWN
  choose W' hW'o huW' hW'_clos using hW'_ex
  obtain ⟨T₂, hT₂_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun u : D ↦ ((↑) : D → E) ⁻¹' W' u)
    (fun u ↦ (hW'o u).preimage continuous_subtype_val)
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, huW' u⟩)
  let C₂ : D → Set E := fun x ↦ closure (W' x) ∩ K
  have hC₂_closed : ∀ x : D, IsClosed (C₂ x) := fun _ ↦ isClosed_closure.inter hK_comp.isClosed
  have hC₂_sub : ∀ x : D, C₂ x ⊆ W (x_of x) ∩ N (x_of x) := fun x ↦ hW'_clos x
  let U : Set E := ⋃ u ∈ T₂, W' u
  have hU_open : IsOpen U := isOpen_biUnion fun u _ ↦ hW'o u
  have hDU : D ⊆ U := fun z hzD ↦ by
    obtain ⟨u, huT₂, hzW'⟩ := Set.mem_iUnion₂.mp (hT₂_cov (Set.mem_univ (⟨z, hzD⟩ : D)))
    exact Set.mem_biUnion huT₂ hzW'
  have hKU_comp : IsCompact (K \ U) := hK_comp.diff hU_open
  choose B' hB' using fun u : ↥(K \ U) ↦ hP u.1 (hKX u.2.1) (hK_ne_val u.1 u.2.1)
  choose M' hM'_open huM' hM'_sub hB'_irrefl hB'_conv hB'_open using fun u : ↥(K \ U) ↦ hB' u
  choose V' hV'o huV' hV'_clos using fun u : ↥(K \ U) ↦
    exists_isOpen_closure_inter_subset hKU_comp (hM'_open u) (huM' u)
  have : CompactSpace ↥(K \ U) := isCompact_iff_compactSpace.mp hKU_comp
  obtain ⟨T₁, hT₁_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun u : ↥(K \ U) ↦ ((↑) : ↥(K \ U) → E) ⁻¹' V' u)
    (fun u ↦ (hV'o u).preimage continuous_subtype_val)
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, huV' u⟩)
  let C' : ↥(K \ U) → Set E := fun x ↦ closure (V' x) ∩ (K \ U)
  have hC'_closed : ∀ x : ↥(K \ U), IsClosed (C' x) := fun _ ↦
    isClosed_closure.inter hKU_comp.isClosed
  have hC'_sub : ∀ x : ↥(K \ U), C' x ⊆ M' x := fun x ↦ hV'_clos x
  -- Step 4: Assemble the global irreflexive convex-valued envelope `Ψ` on `K` with open sections.
  let Ψ : E → Set E := fun z ↦
    Φ_D z ∩ (⋂ (u ∈ T₂) (_ : z ∈ C₂ u), B (x_of u) z) ∩
      ⋂ (x ∈ T₁) (_ : z ∈ C' x), B' x z
  have hΨ_conv : ∀ z ∈ K, Convex ℝ (Ψ z) := fun z hzK ↦
    ((convex_iInter fun x ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
      hB_conv x z (hKX hzK)).inter
      (convex_iInter fun u ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
        hB_conv (x_of u) z (hKX hzK))).inter
      (convex_iInter fun x ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
        hB'_conv x z (hKX hzK))
  have hΨ_open : ∀ y ∈ K, IsOpen {z : K | y ∈ Ψ z.1} := by
    intro y hyK
    have hset : {z : K | y ∈ Ψ z.1} =
        ({z : K | y ∈ Φ_D z.1} ∩
          {z : K | y ∈ ⋂ (u ∈ T₂) (_ : z.1 ∈ C₂ u), B (x_of u) z.1}) ∩
          {z : K | y ∈ ⋂ (x ∈ T₁) (_ : z.1 ∈ C' x), B' x z.1} := by
      ext z
      simp [Ψ]
    rw [hset]
    refine ((isOpen_lowerSection_of_subset hKX (hΦ_D_open y (hKX hyK))).inter
      (isOpen_lowerSection_biInter_closed (fun u _ ↦ hC₂_closed u) fun u _ ↦
        isOpen_lowerSection_of_subset hKX (hB_open (x_of u) y (hKX hyK)))).inter
      (isOpen_lowerSection_biInter_closed (fun x _ ↦ hC'_closed x) fun x _ ↦
        isOpen_lowerSection_of_subset hKX (hB'_open x y (hKX hyK)))
  have hΨ_cov_K : ∀ z ∈ K, ∃ y ∈ K, y ∈ Ψ z := by
    intro z hzK
    by_cases hzD : z ∈ D
    · obtain ⟨y, hyS₀, hyΦ⟩ := hS₀_cov z hzD
      refine ⟨y, hS₁K (Set.mem_insert_of_mem x₀ hyS₀), ⟨hyΦ, ?_⟩, ?_⟩
      · refine Set.mem_iInter₂.mpr fun u _ ↦ Set.mem_iInter.mpr fun hzC₂ ↦ ?_
        have hzC : z ∈ C (x_of u) := ⟨subset_closure (hC₂_sub u hzC₂).1, hzD⟩
        exact (Set.mem_iInter.mp (Set.mem_iInter₂.mp hyΦ (x_of u) (hx_ofT₀ u))) hzC
      · exact Set.mem_iInter₂.mpr fun x _ ↦ Set.mem_iInter.mpr fun hzC' ↦
          False.elim (hzC'.2.2 (hDU hzD))
    · have hz_in : z ∈ ⋃ y ∈ K, {z' ∈ X | y ∈ P z'} := by
        by_contra hnot
        exact hzD (hK_coerc ⟨hzK, hnot⟩)
      obtain ⟨y, hyK, hyP⟩ := Set.mem_iUnion₂.mp hz_in
      refine ⟨y, hyK, ⟨?_, ?_⟩, ?_⟩
      · exact Set.mem_iInter₂.mpr fun x _ ↦ Set.mem_iInter.mpr fun hzC ↦
          hN_sub x z (hKX hzK) (hC_sub x hzC) hyP.2
      · exact Set.mem_iInter₂.mpr fun u _ ↦ Set.mem_iInter.mpr fun hzC₂ ↦
          hN_sub (x_of u) z (hKX hzK) (hC₂_sub u hzC₂).2 hyP.2
      · exact Set.mem_iInter₂.mpr fun x _ ↦ Set.mem_iInter.mpr fun hzC' ↦
          hM'_sub x z (hKX hzK) (hC'_sub x hzC') hyP.2
  have hΨ_irrefl : ∀ z ∈ K, z ∉ Ψ z := by
    intro z hzK hzΨ
    by_cases hzU : z ∈ U
    · obtain ⟨u₀', hu₀'T₂, hzW'⟩ := Set.mem_iUnion₂.mp hzU
      have hzC₂ : z ∈ C₂ u₀' := ⟨subset_closure hzW', hzK⟩
      have hzB : z ∈ B (x_of u₀') z :=
        (Set.mem_iInter.mp (Set.mem_iInter₂.mp hzΨ.1.2 u₀' hu₀'T₂)) hzC₂
      exact hB_irrefl (x_of u₀') z (hKX hzK) hzB
    · obtain ⟨u₀', hu₀'T₁, hzV'⟩ :=
        Set.mem_iUnion₂.mp (hT₁_cov (Set.mem_univ (⟨z, hzK, hzU⟩ : ↥(K \ U))))
      have hzC' : z ∈ C' u₀' := ⟨subset_closure hzV', hzK, hzU⟩
      have hzB' : z ∈ B' u₀' z :=
        (Set.mem_iInter.mp (Set.mem_iInter₂.mp hzΨ.2 u₀' hu₀'T₁)) hzC'
      exact hB'_irrefl u₀' z (hKX hzK) hzB'
  -- Step 5: Apply the compact KKM intersection theorem to `F(y) := {z ∈ K | y ∉ Ψ z}`.
  let F : E → Set E := fun y ↦ {z ∈ K | y ∉ Ψ z}
  have hF_closed : ∀ y ∈ K, IsClosed (((↑) : K → E) ⁻¹' F y) := by
    intro y hyK
    have heq : ((↑) : K → E) ⁻¹' F y = {z : K | y ∈ Ψ z.1}ᶜ := by
      ext z
      simp [F]
    rw [heq]
    exact (hΨ_open y hyK).isClosed_compl
  have hF_kkm : IsKKMMapOn K F := by
    intro A hAK hAfin _ z hz
    by_contra hz_not
    have hzK : z ∈ K := convexHull_min hAK hK_conv hz
    have hA_sub : A ⊆ Ψ z := by
      intro y hyA
      by_contra hyΨ
      exact hz_not (Set.mem_biUnion hyA ⟨hzK, hyΨ⟩)
    exact hΨ_irrefl z hzK (convexHull_min hA_sub (hΨ_conv z hzK) hz)
  obtain ⟨zStar, hzStarK, hzStarF⟩ :=
    hF_kkm.exists_mem_forall_mem_of_isCompact Set.Subset.rfl hK_ne hK_comp hK_conv hF_closed
  obtain ⟨yStar, hyStarK, hyStarΨ⟩ := hΨ_cov_K zStar hzStarK
  exact (hzStarF yStar hyStarK).2 hyStarΨ

/-- Specialization of Chang's maximal-element theorem to a nonempty compact convex subset
$K \subseteq E$: if $P : E \to \mathcal{P}(E)$ satisfies $P(x) \subseteq K$ for every $x \in K$
and is $L_{\mathrm{id}}$-majorized on $K$, then there exists $x^* \in K$ such that
$P(x^*) = \emptyset$. -/
theorem exists_mem_isEmpty_of_isLSMajorizedOn_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {P : E → Set E} (hPK : ∀ x ∈ K, P x ⊆ K) (hP : IsLSMajorizedOn K id P) :
    ∃ xStar ∈ K, P xStar = ∅ :=
  exists_mem_isEmpty_of_isLSMajorizedOn hK_ne hK_conv Set.Subset.rfl hK_comp hPK hP
    fun _ _ hSK ↦ ⟨K, hK_comp, hK_conv, Set.Subset.rfl, hSK, fun _ h ↦ h.1⟩

/-- Corollary of Chang's maximal-element theorem for correspondences of class $L_{\mathrm{id}}$. -/
theorem exists_mem_isEmpty_of_isClassLSOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {X D : Set E} (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hDX : D ⊆ X)
    (hD_comp : IsCompact D) {P : E → Set E} (hPX : ∀ x ∈ X, P x ⊆ X)
    (hP : IsClassLSOn X id P)
    (hcoerc : ∀ S : Set E, S.Finite → S ⊆ X →
      ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ K ⊆ X ∧ S ⊆ K ∧
        K \ (⋃ y ∈ K, {z ∈ X | y ∈ P z}) ⊆ D) :
    ∃ xStar ∈ D, P xStar = ∅ :=
  exists_mem_isEmpty_of_isLSMajorizedOn hX_ne hX_conv hDX hD_comp hPX hP.isLSMajorizedOn hcoerc

end ClassLSMajorized
