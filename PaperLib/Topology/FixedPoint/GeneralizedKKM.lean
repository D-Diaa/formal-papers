/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.KyFanEquilibrium

/-!
# Generalized KKM Mappings, Compactly Closed Sets, and KKM-Type Bifunctions

This module develops the theory of compactly closed sets, relative compactly closed sets,
generalized Knaster–Kuratowski–Mazurkiewicz (KKM) mappings into a convex set, the compact
generalized KKM intersection theorem, and KKM-type set-valued bifunctions in real topological vector
spaces, together with concrete positive and separating witnesses on $\mathbb{R}$. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Topology.IsCompactlyClosed`, `PaperLib.Topology.IsCompactlyClosedIn`: predicates
  expressing that intersections with compact subsets (respectively, compact subsets of a reference
  set $D$) are closed in the subspace topology.
- `PaperLib.Topology.IsGeneralizedKKMOn`: generalized KKM mappings $F \colon K \to \mathcal{P}(X)$
  on $K_{\mathrm{set}}$ into $D \subseteq X$.
- `PaperLib.Topology.IsKKMTypeOn`: KKM-type bifunctions $G \colon X \to X \to \mathcal{P}(Y)$ on
  $D \subseteq X$.

## Main results

- `PaperLib.Topology.IsCompactlyClosed.of_isClosed`, `PaperLib.Topology.isCompactlyClosed_empty`,
  `PaperLib.Topology.isCompactlyClosed_univ`, `PaperLib.Topology.IsCompactlyClosed.inter`,
  `PaperLib.Topology.IsCompactlyClosed.union`, `PaperLib.Topology.IsCompactlyClosed.biInter`,
  `PaperLib.Topology.IsCompactlyClosed.iInter`,
  `PaperLib.Topology.IsCompactlyClosed.isCompactlyClosedIn`,
  `PaperLib.Topology.IsCompactlyClosedIn.of_isClosed`,
  `PaperLib.Topology.isCompactlyClosedIn_of_isClosed_preimage`,
  `PaperLib.Topology.IsCompactlyClosedIn.inter`, `PaperLib.Topology.IsCompactlyClosedIn.union`,
  `PaperLib.Topology.IsCompactlyClosedIn.biInter`,
  `PaperLib.Topology.IsCompactlyClosedIn.iInter`: permanence properties of compactly closed and
  relatively compactly closed sets.
- `PaperLib.Topology.IsGeneralizedKKMOn.mono`, `PaperLib.Topology.IsGeneralizedKKMOn.mono_dom`,
  `PaperLib.Topology.IsGeneralizedKKMOn.of_isKKMMapOn`: monotonicity and KKM reduction.
- `PaperLib.Topology.IsGeneralizedKKMOn.exists_mem_forall_mem_of_isCompact`,
  `PaperLib.Topology.IsGeneralizedKKMOn.exists_mem_forall_mem_of_isClosed_preimage`,
  `PaperLib.Topology.IsGeneralizedKKMOn.exists_mem_forall_mem_of_isClosed`: the generalized KKM
  intersection theorem in arbitrary real topological vector spaces under relative compact
  closedness, subspace closedness, and ambient closedness.
- `PaperLib.Topology.isKKMTypeOn_iff_finset`, `PaperLib.Topology.IsKKMTypeOn.mono`,
  `PaperLib.Topology.IsKKMTypeOn.self_mem`,
  `PaperLib.Topology.isKKMTypeOn_sub_iff_isKKMMapOn`: `Finset` characterization, domain
  monotonicity, diagonal membership, and the convex-domain equivalence with KKM mappings.
- `PaperLib.Topology.isCompactlyClosedIn_self_Ico_zero_one`,
  `PaperLib.Topology.not_isCompactlyClosed_Ico_zero_one`,
  `PaperLib.Topology.isKKMTypeOn_Icc_zero_one_sub`,
  `PaperLib.Topology.not_isKKMTypeOn_Icc_zero_one_add_one`: concrete positive and separating
  witnesses on $\mathbb{R}$.

## References

- S.-S. Chang and Y. Zhang, *Generalized KKM theorem and variational inequalities* (1991),
  J. Math. Anal. Appl. 159, 208–223, `doi:10.1016/0022-247x(91)90231-n`.
- G. X.-Z. Yuan, *KKM Theory and Applications in Nonlinear Analysis* (1999), Marcel Dekker.
- A. Granas and J. Dugundji, *Fixed Point Theory* (2003), Springer,
  `doi:10.1007/978-0-387-21593-8`, ISBN `9781441918055`.

## Tags

compactly closed, generalized KKM, KKM-type bifunction, topological vector space, fixed point
-/

public section

namespace PaperLib.Topology

/-! ### Compactly Closed Sets -/

section CompactlyClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $S$ of a topological space $X$ is *compactly closed* if for every compact subset
$M \subseteq X$, the preimage of $S$ in $M$ (corresponding to $S \cap M$) is closed in the subspace
topology on $M$. -/
@[expose] def IsCompactlyClosed (S : Set X) : Prop :=
  ∀ M : Set X, IsCompact M → IsClosed (((↑) : M → X) ⁻¹' S)

/-- Definitional unfolding of `PaperLib.Topology.IsCompactlyClosed`. -/
lemma isCompactlyClosed_def (S : Set X) :
    IsCompactlyClosed S ↔ ∀ M : Set X, IsCompact M → IsClosed (((↑) : M → X) ⁻¹' S) :=
  Iff.rfl

/-- Characterization of `PaperLib.Topology.IsCompactlyClosed`: $S \subseteq X$ is compactly closed
if and only if its intersection with every compact subset $M \subseteq X$ is closed in $M$. -/
@[grind =]
lemma isCompactlyClosed_iff {S : Set X} :
    IsCompactlyClosed S ↔ ∀ M : Set X, IsCompact M → IsClosed (((↑) : M → X) ⁻¹' S) :=
  Iff.rfl

/-- Every closed subset of a topological space $X$ is compactly closed in $X$. -/
lemma IsCompactlyClosed.of_isClosed {S : Set X} (hS : IsClosed S) :
    IsCompactlyClosed S :=
  fun _ _ ↦ hS.preimage continuous_subtype_val

/-- The empty set is compactly closed in any topological space. -/
lemma isCompactlyClosed_empty : IsCompactlyClosed (∅ : Set X) :=
  IsCompactlyClosed.of_isClosed isClosed_empty

/-- The whole space `Set.univ` is compactly closed in any topological space. -/
lemma isCompactlyClosed_univ : IsCompactlyClosed (Set.univ : Set X) :=
  IsCompactlyClosed.of_isClosed isClosed_univ

/-- The intersection of two compactly closed subsets of $X$ is compactly closed in $X$. -/
lemma IsCompactlyClosed.inter {S T : Set X}
    (hS : IsCompactlyClosed S) (hT : IsCompactlyClosed T) :
    IsCompactlyClosed (S ∩ T) :=
  fun M hM ↦ (hS M hM).inter (hT M hM)

/-- The union of two compactly closed subsets of $X$ is compactly closed in $X$. -/
lemma IsCompactlyClosed.union {S T : Set X}
    (hS : IsCompactlyClosed S) (hT : IsCompactlyClosed T) :
    IsCompactlyClosed (S ∪ T) :=
  fun M hM ↦ (hS M hM).union (hT M hM)

/-- A bounded intersection of compactly closed subsets of $X$ is compactly closed in $X$. -/
lemma IsCompactlyClosed.biInter {ι : Type*} {I : Set ι} {S : ι → Set X}
    (hS : ∀ i ∈ I, IsCompactlyClosed (S i)) :
    IsCompactlyClosed (⋂ i ∈ I, S i) := by
  intro M hM
  rw [Set.preimage_iInter₂]
  exact isClosed_biInter fun i hi ↦ hS i hi M hM

/-- An indexed intersection of compactly closed subsets of $X$ is compactly closed in $X$. -/
lemma IsCompactlyClosed.iInter {ι : Type*} {S : ι → Set X}
    (hS : ∀ i, IsCompactlyClosed (S i)) :
    IsCompactlyClosed (⋂ i, S i) := by
  intro M hM
  rw [Set.preimage_iInter]
  exact isClosed_iInter fun i ↦ hS i M hM

/-- Given subsets $D, S$ of a topological space $X$, $S$ is *compactly closed in $D$* if for every
compact subset $M \subseteq D$, the preimage of $S$ in $M$ is closed in the subspace topology on
$M$. -/
@[expose] def IsCompactlyClosedIn (D S : Set X) : Prop :=
  ∀ M ⊆ D, IsCompact M → IsClosed (((↑) : M → X) ⁻¹' S)

/-- Definitional unfolding of `PaperLib.Topology.IsCompactlyClosedIn`. -/
lemma isCompactlyClosedIn_def (D S : Set X) :
    IsCompactlyClosedIn D S ↔ ∀ M ⊆ D, IsCompact M → IsClosed (((↑) : M → X) ⁻¹' S) :=
  Iff.rfl

/-- Characterization of `PaperLib.Topology.IsCompactlyClosedIn`: $S$ is compactly closed in $D$
if and only if its intersection with every compact subset $M \subseteq D$ is closed in $M$. -/
@[grind =]
lemma isCompactlyClosedIn_iff {D S : Set X} :
    IsCompactlyClosedIn D S ↔ ∀ M ⊆ D, IsCompact M → IsClosed (((↑) : M → X) ⁻¹' S) :=
  Iff.rfl

/-- Every compactly closed subset of $X$ is compactly closed in any subset $D \subseteq X$. -/
lemma IsCompactlyClosed.isCompactlyClosedIn {S : Set X} (hS : IsCompactlyClosed S) (D : Set X) :
    IsCompactlyClosedIn D S :=
  fun M _ hM ↦ hS M hM

/-- Every closed subset of $X$ is compactly closed in any subset $D \subseteq X$. -/
lemma IsCompactlyClosedIn.of_isClosed (D : Set X) {S : Set X} (hS : IsClosed S) :
    IsCompactlyClosedIn D S :=
  (IsCompactlyClosed.of_isClosed hS).isCompactlyClosedIn D

/-- Any subset $S \subseteq X$ whose preimage in the subspace $D$ is closed in $D$ is compactly
closed in $D$. -/
lemma isCompactlyClosedIn_of_isClosed_preimage {D S : Set X}
    (hS : IsClosed (((↑) : D → X) ⁻¹' S)) :
    IsCompactlyClosedIn D S := by
  intro M hMD _
  have hpre : ((↑) : M → X) ⁻¹' S = Set.inclusion hMD ⁻¹' (((↑) : D → X) ⁻¹' S) := rfl
  rw [hpre]
  exact hS.preimage (continuous_inclusion hMD)

/-- The intersection of two subsets compactly closed in $D$ is compactly closed in $D$. -/
lemma IsCompactlyClosedIn.inter {D S T : Set X}
    (hS : IsCompactlyClosedIn D S) (hT : IsCompactlyClosedIn D T) :
    IsCompactlyClosedIn D (S ∩ T) :=
  fun M hMD hM ↦ (hS M hMD hM).inter (hT M hMD hM)

/-- The union of two subsets compactly closed in $D$ is compactly closed in $D$. -/
lemma IsCompactlyClosedIn.union {D S T : Set X}
    (hS : IsCompactlyClosedIn D S) (hT : IsCompactlyClosedIn D T) :
    IsCompactlyClosedIn D (S ∪ T) :=
  fun M hMD hM ↦ (hS M hMD hM).union (hT M hMD hM)

/-- A bounded intersection of subsets compactly closed in $D$ is compactly closed in $D$. -/
lemma IsCompactlyClosedIn.biInter {ι : Type*} {D : Set X} {I : Set ι} {S : ι → Set X}
    (hS : ∀ i ∈ I, IsCompactlyClosedIn D (S i)) :
    IsCompactlyClosedIn D (⋂ i ∈ I, S i) := by
  intro M hMD hM
  rw [Set.preimage_iInter₂]
  exact isClosed_biInter fun i hi ↦ hS i hi M hMD hM

/-- An indexed intersection of subsets compactly closed in $D$ is compactly closed in $D$. -/
lemma IsCompactlyClosedIn.iInter {ι : Type*} {D : Set X} {S : ι → Set X}
    (hS : ∀ i, IsCompactlyClosedIn D (S i)) :
    IsCompactlyClosedIn D (⋂ i, S i) := by
  intro M hMD hM
  rw [Set.preimage_iInter]
  exact isClosed_iInter fun i ↦ hS i M hMD hM

end CompactlyClosed

/-! ### Generalized KKM Mappings and Intersection Theorem -/

section GeneralizedKKM

/-- Let $X$ be a real module, $K_{\mathrm{set}} \subseteq K$, and $D \subseteq X$. A set-valued
mapping $F \colon K \to \mathcal{P}(X)$ is a *generalized KKM mapping* on $K_{\mathrm{set}}$ into
$D$ if for every finite nonempty tuple $(x_0, \dots, x_n)$ in $K_{\mathrm{set}}$, there exists a
tuple $(y_0, \dots, y_n)$ in $D$ such that $\mathrm{conv}\{y_i : i \in J\} \subseteq
\bigcup_{i \in J} F(x_i)$ for every nonempty $J \subseteq \{0, \dots, n\}$. -/
@[expose] def IsGeneralizedKKMOn {X K : Type*} [AddCommMonoid X] [Module ℝ X]
    (K_set : Set K) (D : Set X) (F : K → Set X) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → K), (∀ i, x i ∈ K_set) →
    ∃ y : Fin (n + 1) → X, (∀ i, y i ∈ D) ∧
      ∀ J : Finset (Fin (n + 1)), J.Nonempty →
        convexHull ℝ (y '' (J : Set (Fin (n + 1)))) ⊆ ⋃ i ∈ J, F (x i)

/-- Definitional unfolding of `PaperLib.Topology.IsGeneralizedKKMOn`. -/
lemma isGeneralizedKKMOn_def {X K : Type*} [AddCommMonoid X] [Module ℝ X]
    (K_set : Set K) (D : Set X) (F : K → Set X) :
    IsGeneralizedKKMOn K_set D F ↔
      ∀ (n : ℕ) (x : Fin (n + 1) → K), (∀ i, x i ∈ K_set) →
        ∃ y : Fin (n + 1) → X, (∀ i, y i ∈ D) ∧
          ∀ J : Finset (Fin (n + 1)), J.Nonempty →
            convexHull ℝ (y '' (J : Set (Fin (n + 1)))) ⊆ ⋃ i ∈ J, F (x i) :=
  Iff.rfl

/-- Characterization of `PaperLib.Topology.IsGeneralizedKKMOn`. -/
@[grind =]
lemma isGeneralizedKKMOn_iff {X K : Type*} [AddCommMonoid X] [Module ℝ X]
    {K_set : Set K} {D : Set X} {F : K → Set X} :
    IsGeneralizedKKMOn K_set D F ↔
      ∀ (n : ℕ) (x : Fin (n + 1) → K), (∀ i, x i ∈ K_set) →
        ∃ y : Fin (n + 1) → X, (∀ i, y i ∈ D) ∧
          ∀ J : Finset (Fin (n + 1)), J.Nonempty →
            convexHull ℝ (y '' (J : Set (Fin (n + 1)))) ⊆ ⋃ i ∈ J, F (x i) :=
  Iff.rfl

/-- Restricting the index set $K_{\mathrm{set}}$ preserves `PaperLib.Topology.IsGeneralizedKKMOn`.
-/
theorem IsGeneralizedKKMOn.mono {X K : Type*} [AddCommMonoid X] [Module ℝ X]
    {K_set K_set' : Set K} {D : Set X} {F : K → Set X}
    (hF : IsGeneralizedKKMOn K_set D F) (hK : K_set' ⊆ K_set) :
    IsGeneralizedKKMOn K_set' D F :=
  fun n x hx ↦ hF n x fun i ↦ hK (hx i)

/-- Enlarging the target domain $D$ preserves `PaperLib.Topology.IsGeneralizedKKMOn`. -/
theorem IsGeneralizedKKMOn.mono_dom {X K : Type*} [AddCommMonoid X] [Module ℝ X]
    {K_set : Set K} {D D' : Set X} {F : K → Set X}
    (hF : IsGeneralizedKKMOn K_set D F) (hD : D ⊆ D') :
    IsGeneralizedKKMOn K_set D' F := by
  intro n x hx
  obtain ⟨y, hyD, hy_hull⟩ := hF n x hx
  exact ⟨y, fun i ↦ hD (hyD i), hy_hull⟩

/-- Every KKM mapping $F$ on $D \subseteq X$ is a generalized KKM mapping on $D$ into $D$ by
choosing $y_i = x_i$. -/
theorem IsGeneralizedKKMOn.of_isKKMMapOn {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {D : Set X} {F : X → Set X} (hF : IsKKMMapOn D F) :
    IsGeneralizedKKMOn D D F := by
  intro n x hx
  refine ⟨x, hx, fun J hJ ↦ ?_⟩
  have hAD : x '' (J : Set (Fin (n + 1))) ⊆ D := by
    rintro _ ⟨i, -, rfl⟩
    exact hx i
  have hcov := hF (x '' (J : Set (Fin (n + 1)))) hAD (J.finite_toSet.image x)
    ((Finset.coe_nonempty.mpr hJ).image x)
  rwa [Set.biUnion_image] at hcov

private lemma IsGeneralizedKKMOn.nonempty_iInter_of_fin {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {K : Type*} {K_set : Set K} {D : Set X} {F : K → Set X}
    (hD_conv : Convex ℝ D) (hF_closed : ∀ y ∈ K_set, IsCompactlyClosedIn D (F y))
    (hF_gkkm : IsGeneralizedKKMOn K_set D F)
    {n : ℕ} {x : Fin (n + 1) → K} (hx : ∀ i, x i ∈ K_set) :
    ∃ z ∈ D, ∀ i, z ∈ F (x i) := by
  -- Step 1: Select mediating vertices `y` in `D` and push the standard simplex into `M ⊆ D`.
  obtain ⟨y, hyD, hy_hull⟩ := hF_gkkm n x hx
  let f : (Fin (n + 1) → ℝ) → X := fun w ↦ ∑ i, w i • y i
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  let M : Set X := f '' kkmSimplex (Fin (n + 1))
  have hM_comp : IsCompact M := (isCompact_kkmSimplex (Fin (n + 1))).image hf_cont
  have hMD : M ⊆ D := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨J, -, -, hmem⟩ := exists_finset_pos_mem_convexHull_image y hw
    exact convexHull_min (by rintro _ ⟨i, -, rfl⟩; exact hyD i) hD_conv hmem
  let b : kkmSimplex (Fin (n + 1)) → M := fun w ↦ ⟨f w.1, ⟨w.1, w.2, rfl⟩⟩
  have hb_cont : Continuous b := (hf_cont.comp continuous_subtype_val).subtype_mk _
  -- Step 2: Pull back `F (x i)` to closed, nonempty subsets `C i` covering `kkmSimplex`.
  let C : Fin (n + 1) → Set (Fin (n + 1) → ℝ) :=
    fun i ↦ {w | ∃ hw : w ∈ kkmSimplex (Fin (n + 1)), (b ⟨w, hw⟩ : X) ∈ F (x i)}
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦ by
    have hC_eq : C i =
        ((↑) : kkmSimplex (Fin (n + 1)) → Fin (n + 1) → ℝ) ''
          (b ⁻¹' (((↑) : M → X) ⁻¹' F (x i))) := by
      ext w
      simp [C]
    rw [hC_eq]
    have : CompactSpace (kkmSimplex (Fin (n + 1))) :=
      isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (n + 1)))
    have hsub_closed : IsClosed (((↑) : M → X) ⁻¹' F (x i)) :=
      hF_closed (x i) (hx i) M hMD hM_comp
    exact ((hsub_closed.preimage hb_cont).isCompact.image continuous_subtype_val).isClosed
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ by
    refine ⟨fun j ↦ if j = i then 1 else 0, ⟨fun j ↦ ?_, by simp⟩, ?_⟩
    · by_cases hj : j = i <;> simp [hj]
    · have hyi_mem :
          y i ∈ convexHull ℝ (y '' (({i} : Finset (Fin (n + 1))) : Set (Fin (n + 1)))) :=
        subset_convexHull ℝ _ ⟨i, Finset.mem_singleton_self i, rfl⟩
      have hyi_F : y i ∈ F (x i) := by
        simpa using hy_hull {i} (Finset.singleton_nonempty i) hyi_mem
      simpa [b, f, ite_smul] using hyi_F
  have hcov : ∀ w ∈ kkmSimplex (Fin (n + 1)), ∃ i, 0 < w i ∧ w ∈ C i := fun w hw ↦ by
    obtain ⟨J, hJ_ne, hJ_pos, hmem_J⟩ := exists_finset_pos_mem_convexHull_image y hw
    have hmem_U := hy_hull J hJ_ne hmem_J
    rcases Set.mem_iUnion₂.mp hmem_U with ⟨i, hi_J, hmem_F⟩
    exact ⟨i, hJ_pos i hi_J, hw, hmem_F⟩
  -- Step 3: Apply the closed-cover simplex intersection theorem to obtain `z ∈ M ⊆ D`.
  obtain ⟨w, hw, hall⟩ := exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed hC_ne hcov
  exact ⟨(b ⟨w, hw⟩ : X), hMD (b ⟨w, hw⟩).2, fun i ↦ (hall i).choose_spec⟩

/-- **Generalized KKM Intersection Theorem**: let $X$ be a real topological vector space,
$D \subseteq X$ be convex, and $F \colon K \to \mathcal{P}(X)$ be a generalized KKM mapping on
$K_{\mathrm{set}} \subseteq K$ into $D$ such that $F(y) \subseteq D$ and $F(y)$ is compactly
closed in $D$ for every $y \in K_{\mathrm{set}}$. If there exists $y_0 \in K_{\mathrm{set}}$ such
that $F(y_0)$ is compact, then there exists $x \in D$ with $x \in F(y)$ for all
$y \in K_{\mathrm{set}}$. -/
theorem IsGeneralizedKKMOn.exists_mem_forall_mem_of_isCompact {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {K : Type*} {K_set : Set K} {D : Set X} {F : K → Set X}
    (hD_conv : Convex ℝ D) (hF_sub : ∀ y ∈ K_set, F y ⊆ D)
    (hF_closed : ∀ y ∈ K_set, IsCompactlyClosedIn D (F y))
    (hF_gkkm : IsGeneralizedKKMOn K_set D F) {y₀ : K} (hy₀ : y₀ ∈ K_set)
    (hFy₀ : IsCompact (F y₀)) :
    ∃ x ∈ D, ∀ y ∈ K_set, x ∈ F y := by
  classical
  -- Step 1: Work in the compact subspace `F y₀` where each `S y` is closed.
  have : CompactSpace (F y₀) := isCompact_iff_compactSpace.mp hFy₀
  have : Nonempty K_set := ⟨⟨y₀, hy₀⟩⟩
  let S : K_set → Set (F y₀) := fun y ↦ ((↑) : F y₀ → X) ⁻¹' F y.1
  have hS_closed : ∀ y : K_set, IsClosed (S y) :=
    fun y ↦ hF_closed y.1 y.2 (F y₀) (hF_sub y₀ hy₀) hFy₀
  -- Step 2: Verify the finite intersection property for `S` by adjoining `y₀`.
  have hS_fip : ∀ s : Finset K_set, (⋂ y ∈ s, S y).Nonempty := by
    intro s
    let t : Finset K := insert y₀ (s.image Subtype.val)
    have ht_card : 0 < t.card := Finset.card_pos.mpr ⟨y₀, Finset.mem_insert_self y₀ _⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ht_card.ne'
    let e : t ≃ Fin (m + 1) := t.equivFinOfCardEq hm
    let x : Fin (m + 1) → K := fun i ↦ (e.symm i).1
    have hx : ∀ i, x i ∈ K_set := fun i ↦ by
      rcases Finset.mem_insert.mp (e.symm i).2 with h_eq | his
      · dsimp [x]
        rw [h_eq]
        exact hy₀
      · rcases Finset.mem_image.mp his with ⟨y, -, hy_eq⟩
        dsimp [x]
        rw [← hy_eq]
        exact y.2
    obtain ⟨z, -, hz⟩ := hF_gkkm.nonempty_iInter_of_fin hD_conv hF_closed hx
    have hz_Fy₀ : z ∈ F y₀ := by
      simpa [x] using hz (e ⟨y₀, Finset.mem_insert_self y₀ _⟩)
    refine ⟨⟨z, hz_Fy₀⟩, Set.mem_iInter₂.mpr fun y hy_s ↦ ?_⟩
    have hy_t : y.1 ∈ t := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hy_s)
    simpa [S, x] using hz (e ⟨y.1, hy_t⟩)
  -- Step 3: Conclude by compactness of `F y₀`.
  obtain ⟨⟨x, hxFy₀⟩, hxS⟩ := CompactSpace.iInter_nonempty hS_closed hS_fip
  exact ⟨x, hF_sub y₀ hy₀ hxFy₀, fun y hy ↦ Set.mem_iInter.mp hxS ⟨y, hy⟩⟩

/-- Generalized KKM intersection theorem when each $F(y)$ ($y \in K_{\mathrm{set}}$) has closed
preimage in the subspace $D$. -/
theorem IsGeneralizedKKMOn.exists_mem_forall_mem_of_isClosed_preimage {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {K : Type*} {K_set : Set K} {D : Set X} {F : K → Set X}
    (hD_conv : Convex ℝ D) (hF_sub : ∀ y ∈ K_set, F y ⊆ D)
    (hF_closed : ∀ y ∈ K_set, IsClosed (((↑) : D → X) ⁻¹' F y))
    (hF_gkkm : IsGeneralizedKKMOn K_set D F) {y₀ : K} (hy₀ : y₀ ∈ K_set)
    (hFy₀ : IsCompact (F y₀)) :
    ∃ x ∈ D, ∀ y ∈ K_set, x ∈ F y :=
  hF_gkkm.exists_mem_forall_mem_of_isCompact hD_conv hF_sub
    (fun y hy ↦ isCompactlyClosedIn_of_isClosed_preimage (hF_closed y hy)) hy₀ hFy₀

/-- Generalized KKM intersection theorem when each $F(y)$ ($y \in K_{\mathrm{set}}$) is closed in
the ambient topological vector space $X$. -/
theorem IsGeneralizedKKMOn.exists_mem_forall_mem_of_isClosed {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {K : Type*} {K_set : Set K} {D : Set X} {F : K → Set X}
    (hD_conv : Convex ℝ D) (hF_sub : ∀ y ∈ K_set, F y ⊆ D)
    (hF_closed : ∀ y ∈ K_set, IsClosed (F y))
    (hF_gkkm : IsGeneralizedKKMOn K_set D F) {y₀ : K} (hy₀ : y₀ ∈ K_set)
    (hFy₀ : IsCompact (F y₀)) :
    ∃ x ∈ D, ∀ y ∈ K_set, x ∈ F y :=
  hF_gkkm.exists_mem_forall_mem_of_isCompact hD_conv hF_sub
    (fun y hy ↦ IsCompactlyClosedIn.of_isClosed D (hF_closed y hy)) hy₀ hFy₀

end GeneralizedKKM

/-! ### KKM-Type Bifunctions -/

section KKMType

/-- Let $X$ be a real module, $Y$ be a type with $0$, and $D \subseteq X$. A set-valued bifunction
$G \colon X \to X \to \mathcal{P}(Y)$ is of *KKM-type on $D$* if for every finite nonempty subset
$A \subseteq D$ and every $x \in \mathrm{conv}(A) \cap D$, there exists $j \in A$ such that
$0 \in G(j, x)$. -/
@[expose] def IsKKMTypeOn {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [Zero Y]
    (D : Set X) (G : X → X → Set Y) : Prop :=
  ∀ A ⊆ D, A.Finite → A.Nonempty → ∀ x ∈ convexHull ℝ A ∩ D, ∃ j ∈ A, (0 : Y) ∈ G j x

/-- Definitional unfolding of `PaperLib.Topology.IsKKMTypeOn`. -/
lemma isKKMTypeOn_def {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [Zero Y]
    (D : Set X) (G : X → X → Set Y) :
    IsKKMTypeOn D G ↔
      ∀ A ⊆ D, A.Finite → A.Nonempty → ∀ x ∈ convexHull ℝ A ∩ D, ∃ j ∈ A, (0 : Y) ∈ G j x :=
  Iff.rfl

/-- Characterization of `PaperLib.Topology.IsKKMTypeOn`. -/
@[grind =]
lemma isKKMTypeOn_iff {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [Zero Y]
    {D : Set X} {G : X → X → Set Y} :
    IsKKMTypeOn D G ↔
      ∀ A ⊆ D, A.Finite → A.Nonempty → ∀ x ∈ convexHull ℝ A ∩ D, ∃ j ∈ A, (0 : Y) ∈ G j x :=
  Iff.rfl

/-- `Finset` characterization of `PaperLib.Topology.IsKKMTypeOn`: $G$ is of KKM-type on $D$ if
and only if for every nonempty finite set $A$ (`Finset`) with $(A : \mathrm{Set}\,X) \subseteq D$
and every $x \in \mathrm{conv}(A) \cap D$, there exists $j \in A$ with $0 \in G(j, x)$. -/
lemma isKKMTypeOn_iff_finset {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [Zero Y]
    {D : Set X} {G : X → X → Set Y} :
    IsKKMTypeOn D G ↔
      ∀ A : Finset X, (A : Set X) ⊆ D → A.Nonempty →
        ∀ x ∈ convexHull ℝ (A : Set X) ∩ D, ∃ j ∈ A, (0 : Y) ∈ G j x := by
  constructor
  · intro hG A hAD hAne x hx
    exact hG (A : Set X) hAD A.finite_toSet hAne x hx
  · intro hG A hAD hAfin hAne x hx
    simpa using hG hAfin.toFinset (by simpa using hAD) (by simpa using hAne) x (by simpa using hx)

/-- Restricting the domain $D$ preserves `PaperLib.Topology.IsKKMTypeOn`. -/
theorem IsKKMTypeOn.mono {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [Zero Y]
    {D E : Set X} {G : X → X → Set Y} (hG : IsKKMTypeOn D G) (hED : E ⊆ D) :
    IsKKMTypeOn E G :=
  fun A hAE hAfin hAne x hx ↦ hG A (hAE.trans hED) hAfin hAne x ⟨hx.1, hED hx.2⟩

/-- If $G$ is of KKM-type on $D \subseteq X$, then $0 \in G(x, x)$ for every $x \in D$. -/
theorem IsKKMTypeOn.self_mem {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [Zero Y]
    {D : Set X} {G : X → X → Set Y} (hG : IsKKMTypeOn D G) {x : X} (hx : x ∈ D) :
    (0 : Y) ∈ G x x := by
  have hcov := hG {x} (Set.singleton_subset_iff.mpr hx) (Set.finite_singleton x)
    (Set.singleton_nonempty x) x ⟨subset_convexHull ℝ {x} (Set.mem_singleton x), hx⟩
  simpa using hcov

/-- On a convex set $D \subseteq X$, the translated bifunction $(x, z) \mapsto \{t \mid t + z \in
P(x)\}$ is of KKM-type on $D$ if and only if $P$ is a KKM map on $D$. -/
theorem isKKMTypeOn_sub_iff_isKKMMapOn {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {D : Set X} (hD : Convex ℝ D) {P : X → Set X} :
    IsKKMTypeOn D (fun x z ↦ {t | t + z ∈ P x}) ↔ IsKKMMapOn D P := by
  constructor
  · intro hG A hAD hAfin hAne x hx
    have hxD : x ∈ D := convexHull_min hAD hD hx
    obtain ⟨j, hjA, hj0⟩ := hG A hAD hAfin hAne x ⟨hx, hxD⟩
    have hjx : x ∈ P j := by simpa using hj0
    exact Set.mem_biUnion hjA hjx
  · intro hP A hAD hAfin hAne x hx
    obtain ⟨j, hjA, hjx⟩ := Set.mem_iUnion₂.mp (hP A hAD hAfin hAne hx.1)
    exact ⟨j, hjA, by simpa using hjx⟩

end KKMType

/-! ### Concrete Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- The half-open interval $[0, 1) \subseteq \mathbb{R}$ is compactly closed in itself. -/
lemma isCompactlyClosedIn_self_Ico_zero_one :
    IsCompactlyClosedIn (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) := by
  refine isCompactlyClosedIn_of_isClosed_preimage ?_
  have hpre : ((↑) : Set.Ico (0 : ℝ) 1 → ℝ) ⁻¹' Set.Ico (0 : ℝ) 1 = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
  rw [hpre]
  exact isClosed_univ

/-- The half-open interval $[0, 1) \subseteq \mathbb{R}$ is not compactly closed in $\mathbb{R}$,
as witnessed by its non-closed intersection with the compact interval $[0, 1]$. -/
lemma not_isCompactlyClosed_Ico_zero_one :
    ¬ IsCompactlyClosed (Set.Ico (0 : ℝ) 1) := by
  intro h
  have hclosed : IsClosed (((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Set.Ico (0 : ℝ) 1) :=
    h (Set.Icc 0 1) isCompact_Icc
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hx₁_notMem : x₁ ∉ ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    simp [x₁]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x₁ hx₁_notMem
  let t : ℝ := max 0 (1 - ε / 2)
  have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
  let xt : Set.Icc (0 : ℝ) 1 := ⟨t, ht_mem.1, ht_mem.2.le⟩
  have hdist : dist xt x₁ < ε := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_mem.2.le)]
    have hle : 1 - ε / 2 ≤ t := le_max_right _ _
    linarith
  exact hball hdist ht_mem

/-- On $[0, 1] \subseteq \mathbb{R}$, the bifunction $(x, y) \mapsto (-\infty, x - y]$ is of
KKM-type. -/
lemma isKKMTypeOn_Icc_zero_one_sub :
    IsKKMTypeOn (Set.Icc (0 : ℝ) 1) (fun x y ↦ Set.Iic (x - y)) := by
  have hEq : (fun x y : ℝ ↦ Set.Iic (x - y)) = (fun x y : ℝ ↦ {t : ℝ | t + y ∈ Set.Iic x}) := by
    ext x y t
    simp [le_sub_iff_add_le]
  rw [hEq, isKKMTypeOn_sub_iff_isKKMMapOn (convex_Icc 0 1)]
  exact isKKMMapOn_Icc_Iic

/-- On $[0, 1] \subseteq \mathbb{R}$, the singleton bifunction $(x, y) \mapsto \{x + y + 1\}$ is
not of KKM-type. -/
lemma not_isKKMTypeOn_Icc_zero_one_add_one :
    ¬ IsKKMTypeOn (Set.Icc (0 : ℝ) 1) (fun x y ↦ {x + y + 1}) := by
  intro hG
  have h0 : (0 : ℝ) ∈ ({(0 : ℝ) + 0 + 1} : Set ℝ) :=
    hG.self_mem (Set.left_mem_Icc.mpr zero_le_one)
  simp at h0

end Witnesses

end PaperLib.Topology

end
