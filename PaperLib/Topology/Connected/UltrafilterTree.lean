module

public import PaperLib.Order.Filter.BoundedUltralimit
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Arhangel'skiĭ–Franklin Ultrafilter Tree Spaces and Stone–Čech Clopen Extensions

This module defines the Arhangel'skiĭ–Franklin sequential tree space
`TopologicalSpace.UltrafilterTreeSpace` on `List ℕ` parameterized by an ultrafilter assignment
`U : List ℕ → Ultrafilter ℕ`, proves its extremal disconnectedness, crowdedness, clopen
topological basis, zero-dimensionality, and Tychonoff separation when `U` assigns free ultrafilters
(contrasted with failure of `T₁` and `T₂` separation for principal assignments), and establishes
extremal disconnectedness, Boolean-algebraic clopen extension properties, and transfer of
non-isolated points for the Stone–Čech compactification `StoneCech`.

## Main declarations

- `Ultrafilter.IsFree.infinite_of_mem`, `Ultrafilter.isFree_iff_notMem_range_pure`: member sets of
  free ultrafilters are infinite, and `u.IsFree` is equivalent to `u ∉ Set.range pure`.
- `TopologicalSpace.UltrafilterTreeSpace`, `TopologicalSpace.UltrafilterTreeSpace.child`,
  `TopologicalSpace.UltrafilterTreeSpace.instTopologicalSpace`,
  `TopologicalSpace.UltrafilterTreeSpace.instExtremallyDisconnected`,
  `TopologicalSpace.UltrafilterTreeSpace.tendsto_child`,
  `TopologicalSpace.UltrafilterTreeSpace.not_isOpen_singleton`: tree carrier, child convergence,
  extremal disconnectedness, and crowdedness for arbitrary ultrafilter assignments.
- `TopologicalSpace.UltrafilterTreeSpace.coneWithout`,
  `TopologicalSpace.UltrafilterTreeSpace.openReachableSubtree`,
  `TopologicalSpace.UltrafilterTreeSpace.isClopen_coneWithout`,
  `TopologicalSpace.UltrafilterTreeSpace.isClopen_openReachableSubtree`,
  `TopologicalSpace.UltrafilterTreeSpace.t2Space_of_isFree`,
  `TopologicalSpace.UltrafilterTreeSpace.isTopologicalBasis_clopens_of_isFree`,
  `TopologicalSpace.UltrafilterTreeSpace.t35Space_of_isFree`,
  `TopologicalSpace.UltrafilterTreeSpace.t35Space_hyperfilter`,
  `TopologicalSpace.UltrafilterTreeSpace.not_t2Space_pure_zero`: clopen pruned cones, reachable
  subtrees, Tychonoff separation for free assignments, and `Nontrivial` witnesses.
- `TopologicalSpace.stoneCechClopen`, `TopologicalSpace.stoneCechClopen_eq_closure_image`,
  `TopologicalSpace.extremallyDisconnected_stoneCech`,
  `TopologicalSpace.not_isOpen_singleton_stoneCechUnit`: canonical clopen extensions, extremal
  disconnectedness, and non-isolation transfer in `StoneCech`.
-/

@[expose] public section

/-- Every member set of a free ultrafilter is infinite. -/
theorem Ultrafilter.IsFree.infinite_of_mem {α : Type*} {u : Ultrafilter α} (hu : u.IsFree)
    {s : Set α} (hs : s ∈ u) : s.Infinite :=
  fun hfin ↦ (Ultrafilter.isFree_iff_notMem_of_finite u).mp hu s hfin hs

/-- An ultrafilter `u` on `α` is free if and only if it is not in the range of `pure`. -/
theorem Ultrafilter.isFree_iff_notMem_range_pure {α : Type*} (u : Ultrafilter α) :
    u.IsFree ↔ u ∉ Set.range (pure : α → Ultrafilter α) := by
  refine ⟨?_, fun hu ↦ (Ultrafilter.isFree_iff_notMem_of_finite u).mpr fun F hF hFu ↦ ?_⟩
  · rintro hu ⟨a, rfl⟩
    exact Ultrafilter.not_isFree_pure a hu
  · induction F, hF using Set.Finite.induction_on with
    | empty => exact u.neBot.ne (Filter.empty_mem_iff_bot.mp hFu)
    | @insert a s _ _ ih =>
      rcases u.mem_or_compl_mem {a} with ha | hac
      · exact hu ⟨a, (Ultrafilter.eq_of_le (Filter.le_pure_iff.mpr ha)).symm⟩
      · exact ih (Filter.mem_of_superset (Filter.inter_mem hac hFu) fun _ ⟨hxa, hxins⟩ ↦
          (Set.mem_insert_iff.mp hxins).resolve_left hxa)

namespace TopologicalSpace

open Filter Function Set Topology

/-- Arhangel'skiĭ–Franklin sequential tree space on `List ℕ` parameterized by an ultrafilter
assignment `U : List ℕ → Ultrafilter ℕ`. -/
@[ext]
structure UltrafilterTreeSpace (U : List ℕ → Ultrafilter ℕ) where
  /-- The underlying finite sequence node in the countable tree `List ℕ`. -/
  node : List ℕ

namespace UltrafilterTreeSpace

variable {U : List ℕ → Ultrafilter ℕ}

@[simp] lemma node_mk (l : List ℕ) : (⟨l⟩ : UltrafilterTreeSpace U).node = l := rfl

@[simp] lemma mk_node (x : UltrafilterTreeSpace U) : (⟨x.node⟩ : UltrafilterTreeSpace U) = x := rfl

/-- Immediate-child constructor appending `a : ℕ` to `t`. -/
def child (t : UltrafilterTreeSpace U) (a : ℕ) : UltrafilterTreeSpace U := ⟨t.node ++ [a]⟩

lemma child_def (t : UltrafilterTreeSpace U) (a : ℕ) : t.child a = ⟨t.node ++ [a]⟩ := rfl

@[simp, grind =]
lemma child_node (t : UltrafilterTreeSpace U) (a : ℕ) : (t.child a).node = t.node ++ [a] := rfl

/-- Canonical topology on `UltrafilterTreeSpace U`: `G` is open if and only if for every `t ∈ G`,
`{a : ℕ | t.child a ∈ G} ∈ U t.node`. -/
instance instTopologicalSpace : TopologicalSpace (UltrafilterTreeSpace U) where
  IsOpen G := ∀ t ∈ G, {a : ℕ | t.child a ∈ G} ∈ U t.node
  isOpen_univ _ _ := univ_mem
  isOpen_inter _ _ h₁ h₂ t ht := inter_mem (h₁ t ht.1) (h₂ t ht.2)
  isOpen_sUnion _ hS t := fun ⟨G, hGS, htG⟩ ↦
    mem_of_superset (hS G hGS t htG) fun _ ha ↦ ⟨G, hGS, ha⟩

/-- Open-set characterization in `UltrafilterTreeSpace U`. -/
lemma isOpen_iff {G : Set (UltrafilterTreeSpace U)} :
    IsOpen G ↔ ∀ t ∈ G, {a : ℕ | t.child a ∈ G} ∈ U t.node := Iff.rfl

/-- Closed-set characterization in `UltrafilterTreeSpace U`. -/
lemma isClosed_iff {C : Set (UltrafilterTreeSpace U)} :
    IsClosed C ↔ ∀ t : UltrafilterTreeSpace U,
      {a : ℕ | t.child a ∈ C} ∈ U t.node → t ∈ C := by
  rw [← isOpen_compl_iff, isOpen_iff]
  exact ⟨fun h t hmem ↦ by_contra fun hnot ↦ (Ultrafilter.compl_mem_iff_notMem.mp (h t hnot)) hmem,
    fun h t hnot ↦ Ultrafilter.compl_mem_iff_notMem.mpr fun hmem ↦ hnot (h t hmem)⟩

/-- `UltrafilterTreeSpace U` is infinite. -/
instance instInfinite : Infinite (UltrafilterTreeSpace U) :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨[n]⟩ : UltrafilterTreeSpace U)) fun _ _ h ↦ by
    simpa using congr_arg UltrafilterTreeSpace.node h

/-- `UltrafilterTreeSpace U` is countable, since `List ℕ` is countable. -/
instance instCountable : Countable (UltrafilterTreeSpace U) :=
  Function.Injective.countable (f := UltrafilterTreeSpace.node) fun _ _ ↦ UltrafilterTreeSpace.ext

/-- `UltrafilterTreeSpace U` is nontrivial. -/
instance instNontrivial : Nontrivial (UltrafilterTreeSpace U) := inferInstance

/-- `UltrafilterTreeSpace U` is extremally disconnected for every ultrafilter assignment `U`. -/
instance instExtremallyDisconnected : ExtremallyDisconnected (UltrafilterTreeSpace U) where
  open_closure G hG := by
    rw [isOpen_iff]
    intro t ht_cl
    by_contra hnot
    have ht_not_G : t ∉ G := fun htG ↦
      hnot (mem_of_superset (hG t htG) fun _ ha ↦ subset_closure ha)
    have hcompl : {a : ℕ | t.child a ∉ closure G} ∈ U t.node :=
      Ultrafilter.compl_mem_iff_notMem.mpr hnot
    let W : Set (UltrafilterTreeSpace U) :=
      sUnion {O : Set (UltrafilterTreeSpace U) | IsOpen O ∧ Disjoint O G}
    have hW_open : IsOpen W := isOpen_sUnion fun _ hO ↦ hO.1
    have hW_disj : Disjoint W G := disjoint_sUnion_left.mpr fun _ hO ↦ hO.2
    have hV_open : IsOpen (insert t W) := by
      rw [isOpen_iff]
      intro s hs
      rcases mem_insert_iff.mp hs with rfl | hsW
      · refine mem_of_superset hcompl fun a (ha : s.child a ∉ closure G) ↦ Or.inr ?_
        rw [mem_closure_iff] at ha
        push Not at ha
        obtain ⟨O, hO_open, haO, hOG⟩ := ha
        exact ⟨O, ⟨hO_open, disjoint_iff_inter_eq_empty.mpr hOG⟩, haO⟩
      · exact mem_of_superset (hW_open s hsW) fun _ ha ↦ Or.inr ha
    obtain ⟨x, hxV, hxG⟩ := mem_closure_iff.mp ht_cl (insert t W) hV_open (mem_insert t W)
    exact (mem_insert_iff.mp hxV).elim (fun hxt ↦ ht_not_G (hxt ▸ hxG))
      fun hxW ↦ Set.disjoint_left.mp hW_disj hxW hxG

/-- Along `U t.node`, the immediate children `t.child a` converge to `t`. -/
theorem tendsto_child (t : UltrafilterTreeSpace U) : Tendsto t.child (U t.node) (𝓝 t) := by
  intro W hW
  obtain ⟨O, hOW, hO_open, htO⟩ := mem_nhds_iff.mp hW
  exact mem_of_superset (hO_open t htO) fun _ ha ↦ hOW ha

/-- Every point of `UltrafilterTreeSpace U` is non-isolated (no singleton is open). -/
theorem not_isOpen_singleton (t : UltrafilterTreeSpace U) :
    ¬ IsOpen ({t} : Set (UltrafilterTreeSpace U)) := by
  intro h_open
  obtain ⟨a, ha⟩ := Filter.nonempty_of_mem (h_open t (mem_singleton t))
  have hlen := congr_arg (fun x : UltrafilterTreeSpace U ↦ x.node.length) (mem_singleton_iff.mp ha)
  simp at hlen

/-- Pruned cone at node `t` along `S ⊆ ℕ`: `t` together with all descendants of `t ++ [a]` for
`a ∈ S`. -/
def coneWithout (t : List ℕ) (S : Set ℕ) : Set (UltrafilterTreeSpace U) :=
  {x : UltrafilterTreeSpace U | x.node = t ∨ ∃ a ∈ S, (t ++ [a]) <+: x.node}

lemma coneWithout_def (t : List ℕ) (S : Set ℕ) :
    coneWithout (U := U) t S =
      {x : UltrafilterTreeSpace U | x.node = t ∨ ∃ a ∈ S, (t ++ [a]) <+: x.node} := rfl

@[simp, grind =]
lemma mem_coneWithout_iff {t : List ℕ} {S : Set ℕ} {x : UltrafilterTreeSpace U} :
    x ∈ coneWithout (U := U) t S ↔ x.node = t ∨ ∃ a ∈ S, (t ++ [a]) <+: x.node := Iff.rfl

/-- The root node `⟨t⟩` belongs to its pruned cone `coneWithout t S` for every `S ⊆ ℕ`. -/
lemma self_mem_coneWithout (t : List ℕ) (S : Set ℕ) :
    (⟨t⟩ : UltrafilterTreeSpace U) ∈ coneWithout (U := U) t S := Or.inl rfl

private lemma child_mem_coneWithout_eq_of_not_prefix {t : List ℕ} {S : Set ℕ}
    {s : UltrafilterTreeSpace U} (hpref : ¬ t <+: s.node) {a : ℕ}
    (ha : s.child a ∈ coneWithout (U := U) t S) : s.node ++ [a] = t := by
  rcases ha with heq | ⟨c, _, hc⟩
  · exact heq
  · rw [child_node] at hc
    have hta : t <+: s.node ++ [a] := (List.prefix_append t [c]).trans hc
    exact False.elim (hpref ((List.prefix_concat_iff.mp hta).resolve_left fun h_eq ↦ by
      have hlen := hc.length_le
      rw [← h_eq, List.length_append, List.length_singleton] at hlen
      omega))

/-- When every `U s` is free and `S ∈ U t`, `coneWithout t S` is clopen in
`UltrafilterTreeSpace U`. -/
theorem isClopen_coneWithout (hfree : ∀ s, (U s).IsFree) (t : List ℕ) {S : Set ℕ}
    (hS : S ∈ U t) : IsClopen (coneWithout (U := U) t S) := by
  refine ⟨isClosed_iff.mpr fun s hmem ↦ ?_, isOpen_iff.mpr fun s hs ↦ ?_⟩
  · by_cases heq : s.node = t
    · exact Or.inl heq
    · by_cases hpref : t <+: s.node
      · rcases hpref with ⟨r, hr⟩
        cases r with
        | nil => rw [List.append_nil] at hr; exact Or.inl hr.symm
        | cons b r' =>
          obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hmem
          rcases ha with heq' | ⟨c, hcS, hcpref⟩
          · rw [child_node, ← hr] at heq'
            have hlen := congr_arg List.length heq'
            simp at hlen
          · rw [child_node, ← hr, List.append_assoc, List.cons_append,
              List.prefix_append_right_inj, List.cons_prefix_cons] at hcpref
            exact Or.inr ⟨c, hcS, by rw [← hr, hcpref.1]; exact ⟨r', by simp⟩⟩
      · have hfin : {a : ℕ | s.child a ∈ coneWithout (U := U) t S}.Finite :=
          Set.Subsingleton.finite fun a₁ ha₁ a₂ ha₂ ↦ by
            simpa using (child_mem_coneWithout_eq_of_not_prefix hpref ha₁).trans
              (child_mem_coneWithout_eq_of_not_prefix hpref ha₂).symm
        exact False.elim (((hfree s.node).infinite_of_mem hmem) hfin)
  · rcases hs with heq | ⟨b, hbS, hb⟩
    · refine mem_of_superset (heq ▸ hS) fun a ha ↦ Or.inr ⟨a, ha, ?_⟩
      rw [child_node, heq]
    · exact mem_of_superset univ_mem fun a _ ↦
        Or.inr ⟨b, hbS, hb.trans (by rw [child_node]; exact List.prefix_append s.node [a])⟩

/-- Non-principal-range form of `UltrafilterTreeSpace.isClopen_coneWithout`. -/
theorem isClopen_coneWithout_of_notMem_range_pure
    (hfree : ∀ s, U s ∉ range (pure : ℕ → Ultrafilter ℕ)) (t : List ℕ) {S : Set ℕ}
    (hS : S ∈ U t) : IsClopen (coneWithout (U := U) t S) :=
  isClopen_coneWithout (fun s ↦ (Ultrafilter.isFree_iff_notMem_range_pure (U s)).mpr (hfree s))
    t hS

/-- When every `U s` is free, distinct points of `UltrafilterTreeSpace U` are separated by a clopen
pruned cone. -/
theorem exists_isClopen_mem_and_notMem_of_ne (hfree : ∀ s, (U s).IsFree)
    {x y : UltrafilterTreeSpace U} (hne : x ≠ y) :
    ∃ K : Set (UltrafilterTreeSpace U), IsClopen K ∧ x ∈ K ∧ y ∉ K := by
  by_cases hxy : x.node <+: y.node
  · rcases hxy with ⟨r, hr⟩
    cases r with
    | nil => rw [List.append_nil] at hr; exact absurd (UltrafilterTreeSpace.ext hr) hne
    | cons b r' =>
      have hbc : ({b}ᶜ : Set ℕ) ∈ U x.node :=
        (Ultrafilter.isFree_iff_compl_mem_of_finite (U x.node)).mp (hfree x.node) {b}
          (Set.finite_singleton b)
      refine ⟨coneWithout x.node {b}ᶜ, isClopen_coneWithout hfree x.node hbc,
        self_mem_coneWithout x.node {b}ᶜ, ?_⟩
      rintro (hy_eq | ⟨a, ha_ne, hapref⟩)
      · have hlen := congr_arg List.length (hr.trans hy_eq); simp at hlen
      · rw [← hr, List.prefix_append_right_inj, List.cons_prefix_cons] at hapref
        exact ha_ne hapref.1
  · refine ⟨coneWithout x.node univ, isClopen_coneWithout hfree x.node univ_mem,
      self_mem_coneWithout x.node univ, ?_⟩
    rintro (hy_eq | ⟨a, _, hapref⟩)
    · exact hxy (hy_eq ▸ List.prefix_rfl)
    · exact hxy ((List.prefix_append x.node [a]).trans hapref)

/-- When every `U s` is a free ultrafilter, `UltrafilterTreeSpace U` is Hausdorff (`T2Space`). -/
theorem t2Space_of_isFree (hfree : ∀ s, (U s).IsFree) : T2Space (UltrafilterTreeSpace U) where
  t2 x y hne := by
    obtain ⟨K, hK, hxK, hyK⟩ := exists_isClopen_mem_and_notMem_of_ne hfree hne
    exact ⟨K, Kᶜ, hK.isOpen, hK.compl.isOpen, hxK, hyK, disjoint_compl_right⟩

/-- Non-principal-range form of `UltrafilterTreeSpace.t2Space_of_isFree`. -/
theorem t2Space_of_free (hfree : ∀ s, U s ∉ range (pure : ℕ → Ultrafilter ℕ)) :
    T2Space (UltrafilterTreeSpace U) :=
  t2Space_of_isFree fun s ↦ (Ultrafilter.isFree_iff_notMem_range_pure (U s)).mpr (hfree s)

/-- Given `G ⊆ UltrafilterTreeSpace U` and a root node `x₀`, the subtree of descendants `y` of `x₀`
all of whose intermediate prefixes between `x₀` and `y` belong to `G`. -/
def openReachableSubtree (G : Set (UltrafilterTreeSpace U)) (x₀ : List ℕ) :
    Set (UltrafilterTreeSpace U) :=
  {y : UltrafilterTreeSpace U | x₀ <+: y.node ∧ ∀ z : List ℕ, x₀ <+: z → z <+: y.node → ⟨z⟩ ∈ G}

lemma openReachableSubtree_def (G : Set (UltrafilterTreeSpace U)) (x₀ : List ℕ) :
    openReachableSubtree G x₀ =
      {y : UltrafilterTreeSpace U |
        x₀ <+: y.node ∧ ∀ z : List ℕ, x₀ <+: z → z <+: y.node → ⟨z⟩ ∈ G} := rfl

@[simp, grind =]
lemma mem_openReachableSubtree_iff {G : Set (UltrafilterTreeSpace U)} {x₀ : List ℕ}
    {y : UltrafilterTreeSpace U} :
    y ∈ openReachableSubtree G x₀ ↔
      x₀ <+: y.node ∧ ∀ z : List ℕ, x₀ <+: z → z <+: y.node → ⟨z⟩ ∈ G := Iff.rfl

/-- Every point of `openReachableSubtree G s₀` belongs to `G`. -/
lemma openReachableSubtree_subset (G : Set (UltrafilterTreeSpace U)) (s₀ : List ℕ) :
    openReachableSubtree G s₀ ⊆ G :=
  fun y hy ↦ hy.2 y.node hy.1 List.prefix_rfl

/-- Every point `x₀ ∈ G` belongs to `openReachableSubtree G x₀.node`. -/
lemma self_mem_openReachableSubtree {G : Set (UltrafilterTreeSpace U)}
    {x₀ : UltrafilterTreeSpace U} (hx₀ : x₀ ∈ G) : x₀ ∈ openReachableSubtree G x₀.node := by
  refine ⟨List.prefix_rfl, fun z h₁ h₂ ↦ ?_⟩
  rw [List.IsPrefix.eq_of_length h₂ (le_antisymm h₂.length_le h₁.length_le)]
  exact hx₀

/-- When every `U s` is free and `G` is open, `openReachableSubtree G s₀` is clopen. -/
lemma isClopen_openReachableSubtree (hfree : ∀ s, (U s).IsFree)
    {G : Set (UltrafilterTreeSpace U)} (hG : IsOpen G) (s₀ : List ℕ) :
    IsClopen (openReachableSubtree G s₀) := by
  refine ⟨isClosed_iff.mpr fun s hmem ↦ ?_, isOpen_iff.mpr fun y hy ↦ ?_⟩
  · obtain ⟨a₁, ha₁, a₂, ha₂, hne12⟩ := ((hfree s.node).infinite_of_mem hmem).nontrivial
    have hpref₂ : s₀ <+: s.node ++ [a₂] := ha₂.1
    have hne_s₀ : s₀ ≠ s.node ++ [a₁] := fun heq ↦ by
      rw [heq] at hpref₂
      exact hne12 (by simpa using List.IsPrefix.eq_of_length hpref₂ (by simp))
    have hs₀s : s₀ <+: s.node := (List.prefix_concat_iff.mp ha₁.1).resolve_left hne_s₀
    exact ⟨hs₀s, fun z hzs₀ hzs ↦ ha₁.2 z hzs₀ (hzs.trans (List.prefix_append s.node [a₁]))⟩
  · refine mem_of_superset (hG y (openReachableSubtree_subset G s₀ hy)) fun a ha ↦
      ⟨hy.1.trans (List.prefix_append y.node [a]), fun z hzs₀ hzya ↦ ?_⟩
    exact (eq_or_ne z (y.node ++ [a])).elim (fun hzeq ↦ hzeq ▸ ha)
      fun hzeq ↦ hy.2 z hzs₀ ((List.prefix_concat_iff.mp hzya).resolve_left hzeq)

/-- When every `U s` is free, the clopen subsets of `UltrafilterTreeSpace U` form a topological
basis. -/
theorem isTopologicalBasis_clopens_of_isFree (hfree : ∀ s, (U s).IsFree) :
    IsTopologicalBasis {K : Set (UltrafilterTreeSpace U) | IsClopen K} :=
  isTopologicalBasis_of_isOpen_of_nhds (fun _ hK ↦ hK.isOpen)
    fun x G hxG hG ↦ ⟨openReachableSubtree G x.node,
      isClopen_openReachableSubtree hfree hG x.node,
      self_mem_openReachableSubtree hxG, openReachableSubtree_subset G x.node⟩

/-- Non-principal-range form of `UltrafilterTreeSpace.isTopologicalBasis_clopens_of_isFree`. -/
theorem isTopologicalBasis_clopens_of_free (hfree : ∀ s, U s ∉ range (pure : ℕ → Ultrafilter ℕ)) :
    IsTopologicalBasis {K : Set (UltrafilterTreeSpace U) | IsClopen K} :=
  isTopologicalBasis_clopens_of_isFree fun s ↦
    (Ultrafilter.isFree_iff_notMem_range_pure (U s)).mpr (hfree s)

/-- When every `U s` is free, `UltrafilterTreeSpace U` is zero-dimensional. -/
theorem zeroDimensionalSpace_of_isFree (hfree : ∀ s, (U s).IsFree) :
    ZeroDimensionalSpace (UltrafilterTreeSpace U) :=
  zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr
    (isTopologicalBasis_clopens_of_isFree hfree)

/-- When every `U s` is free, `UltrafilterTreeSpace U` is Tychonoff (`T35Space`). -/
theorem t35Space_of_isFree (hfree : ∀ s, (U s).IsFree) : T35Space (UltrafilterTreeSpace U) :=
  let _ : T2Space (UltrafilterTreeSpace U) := t2Space_of_isFree hfree
  let _ : ZeroDimensionalSpace (UltrafilterTreeSpace U) := zeroDimensionalSpace_of_isFree hfree
  inferInstance

/-- Non-principal-range form of `UltrafilterTreeSpace.t35Space_of_isFree`. -/
theorem t35Space_of_free (hfree : ∀ s, U s ∉ range (pure : ℕ → Ultrafilter ℕ)) :
    T35Space (UltrafilterTreeSpace U) :=
  t35Space_of_isFree fun s ↦ (Ultrafilter.isFree_iff_notMem_range_pure (U s)).mpr (hfree s)

/-- Under the constant free assignment `fun _ ↦ Filter.hyperfilter ℕ`, `UltrafilterTreeSpace` is
Tychonoff (`T35Space`). -/
theorem t35Space_hyperfilter :
    T35Space (UltrafilterTreeSpace (fun _ ↦ Filter.hyperfilter ℕ)) :=
  t35Space_of_isFree fun _ ↦ Ultrafilter.isFree_hyperfilter ℕ

/-- Under the constant principal assignment `fun _ ↦ pure 0`, `UltrafilterTreeSpace` fails `T₁`
separation because every open neighborhood of `⟨[]⟩` contains `⟨[0]⟩`. -/
theorem not_t1Space_pure_zero :
    ¬ T1Space (UltrafilterTreeSpace (fun _ ↦ (pure 0 : Ultrafilter ℕ))) := by
  intro ht1
  let r : UltrafilterTreeSpace (fun _ ↦ (pure 0 : Ultrafilter ℕ)) := ⟨[]⟩
  have hopen : IsOpen ({r.child 0}ᶜ : Set (UltrafilterTreeSpace (fun _ ↦ pure 0))) :=
    isClosed_singleton.isOpen_compl
  have hr : r ∈ ({r.child 0}ᶜ : Set (UltrafilterTreeSpace (fun _ ↦ pure 0))) := fun heq ↦ by
    have hlen := congr_arg (fun x ↦ x.node.length) (mem_singleton_iff.mp heq)
    simp [r] at hlen
  exact hopen r hr (mem_singleton _)

/-- Under `fun _ ↦ pure 0`, `UltrafilterTreeSpace` fails Hausdorff (`T2Space`) separation. -/
theorem not_t2Space_pure_zero :
    ¬ T2Space (UltrafilterTreeSpace (fun _ ↦ (pure 0 : Ultrafilter ℕ))) :=
  fun _ ↦ not_t1Space_pure_zero inferInstance

/-- `Nontrivial` positive witness: a free assignment makes `UltrafilterTreeSpace` nontrivial,
extremally disconnected, crowded, and Tychonoff. -/
theorem exists_nontrivial_t35Space :
    ∃ U : List ℕ → Ultrafilter ℕ,
      Nontrivial (UltrafilterTreeSpace U) ∧ ExtremallyDisconnected (UltrafilterTreeSpace U) ∧
        (∀ t : UltrafilterTreeSpace U, ¬ IsOpen ({t} : Set (UltrafilterTreeSpace U))) ∧
        T35Space (UltrafilterTreeSpace U) :=
  ⟨fun _ ↦ Filter.hyperfilter ℕ, inferInstance, inferInstance, not_isOpen_singleton,
    t35Space_hyperfilter⟩

/-- `Nontrivial` negative witness: a principal assignment makes `UltrafilterTreeSpace` nontrivial
and extremally disconnected yet not Hausdorff. -/
theorem exists_nontrivial_not_t2Space :
    ∃ U : List ℕ → Ultrafilter ℕ,
      Nontrivial (UltrafilterTreeSpace U) ∧ ExtremallyDisconnected (UltrafilterTreeSpace U) ∧
        ¬ T2Space (UltrafilterTreeSpace U) :=
  ⟨fun _ ↦ pure 0, inferInstance, inferInstance, not_t2Space_pure_zero⟩

end UltrafilterTreeSpace

section StoneCechExtremallyDisconnectedAndClopenLift

private lemma stoneCech_clopen_subset_of_unit_preimage {T : Type*} [TopologicalSpace T]
    {A B : Set (StoneCech T)} (hA : IsOpen A) (hB : IsClosed B)
    (hsub : stoneCechUnit ⁻¹' A ⊆ stoneCechUnit ⁻¹' B) : A ⊆ B := by
  intro z hzA
  by_contra hzB
  obtain ⟨_, ⟨⟨hxA, hxBc⟩, x, rfl⟩⟩ :=
    denseRange_stoneCechUnit.inter_open_nonempty (A ∩ Bᶜ) (hA.inter hB.isOpen_compl) ⟨z, hzA, hzB⟩
  exact hxBc (hsub hxA)

/-- Canonical clopen subset of `StoneCech T` extending a clopen subset `K ⊆ T` along
`stoneCechUnit`, defined as the fiber over `true` of the Stone–Čech extension of `K.boolIndicator`.
-/
noncomputable def stoneCechClopen {T : Type*} [TopologicalSpace T] {K : Set T}
    (hK : IsClopen K) : Set (StoneCech T) :=
  stoneCechExtend ((continuous_boolIndicator_iff_isClopen K).mpr hK) ⁻¹' {true}

lemma stoneCechClopen_def {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsClopen K) :
    stoneCechClopen hK =
      stoneCechExtend ((continuous_boolIndicator_iff_isClopen K).mpr hK) ⁻¹' {true} := rfl

/-- For every clopen `K ⊆ T`, `stoneCechClopen hK` is clopen in `StoneCech T`. -/
lemma isClopen_stoneCechClopen {T : Type*} [TopologicalSpace T] {K : Set T}
    (hK : IsClopen K) : IsClopen (stoneCechClopen hK) :=
  (isClopen_discrete {true}).preimage (continuous_stoneCechExtend _)

/-- A point `stoneCechUnit x` lies in `stoneCechClopen hK` if and only if `x ∈ K`. -/
@[simp, grind =]
lemma stoneCechUnit_mem_stoneCechClopen_iff {T : Type*} [TopologicalSpace T] {K : Set T}
    (hK : IsClopen K) {x : T} : stoneCechUnit x ∈ stoneCechClopen hK ↔ x ∈ K := by
  rw [stoneCechClopen_def, mem_preimage, stoneCechExtend_stoneCechUnit, mem_singleton_iff,
    ← K.mem_iff_boolIndicator x]

/-- For every clopen `K ⊆ T`, `stoneCechClopen hK` equals `closure (stoneCechUnit '' K)`. -/
lemma stoneCechClopen_eq_closure_image {T : Type*} [TopologicalSpace T] {K : Set T}
    (hK : IsClopen K) : stoneCechClopen hK = closure (stoneCechUnit '' K) :=
  Subset.antisymm
    (stoneCech_clopen_subset_of_unit_preimage (isClopen_stoneCechClopen hK).isOpen
      isClosed_closure fun x hx ↦
        subset_closure ⟨x, (stoneCechUnit_mem_stoneCechClopen_iff hK).mp hx, rfl⟩)
    (closure_minimal (by
      rintro _ ⟨x, hxK, rfl⟩
      exact (stoneCechUnit_mem_stoneCechClopen_iff hK).mpr hxK)
      (isClopen_stoneCechClopen hK).isClosed)

/-- The Stone–Čech compactification `StoneCech T` of any extremally disconnected space `T` is
extremally disconnected. -/
theorem extremallyDisconnected_stoneCech (T : Type*) [TopologicalSpace T]
    [ExtremallyDisconnected T] : ExtremallyDisconnected (StoneCech T) where
  open_closure W hW := by
    let V : Set T := closure (stoneCechUnit ⁻¹' W)
    have hV_clopen : IsClopen V :=
      ⟨isClosed_closure, ExtremallyDisconnected.open_closure _
        (hW.preimage continuous_stoneCechUnit)⟩
    let K : Set (StoneCech T) := stoneCechClopen hV_clopen
    have hK : IsClopen K := isClopen_stoneCechClopen hV_clopen
    have hunit : stoneCechUnit ⁻¹' K = V := by
      ext x; exact stoneCechUnit_mem_stoneCechClopen_iff hV_clopen
    have hW_K : W ⊆ K := stoneCech_clopen_subset_of_unit_preimage hW hK.isClosed
      (hunit.symm ▸ subset_closure)
    have hK_cl : K ⊆ closure W := by
      refine stoneCech_clopen_subset_of_unit_preimage hK.isOpen isClosed_closure ?_
      rw [hunit]
      intro x hxV
      by_contra hx_ncl
      obtain ⟨y, hy_ncl, hyW⟩ := mem_closure_iff.mp hxV _
        (isClosed_closure.isOpen_compl.preimage continuous_stoneCechUnit) hx_ncl
      exact hy_ncl (subset_closure hyW)
    rw [Subset.antisymm (closure_minimal hW_K hK.isClosed) hK_cl]
    exact hK.isOpen

/-- Monotonicity of `stoneCechClopen` under inclusion. -/
lemma stoneCechClopen_mono {T : Type*} [TopologicalSpace T] {K₁ K₂ : Set T}
    (hK₁ : IsClopen K₁) (hK₂ : IsClopen K₂) (hsub : K₁ ⊆ K₂) :
    stoneCechClopen hK₁ ⊆ stoneCechClopen hK₂ :=
  stoneCech_clopen_subset_of_unit_preimage (isClopen_stoneCechClopen hK₁).isOpen
    (isClopen_stoneCechClopen hK₂).isClosed fun _ hx ↦
      (stoneCechUnit_mem_stoneCechClopen_iff hK₂).mpr
        (hsub ((stoneCechUnit_mem_stoneCechClopen_iff hK₁).mp hx))

/-- `stoneCechClopen` preserves binary intersections of clopen sets. -/
@[simp]
lemma stoneCechClopen_inter {T : Type*} [TopologicalSpace T] {K₁ K₂ : Set T}
    (hK₁ : IsClopen K₁) (hK₂ : IsClopen K₂) :
    stoneCechClopen (hK₁.inter hK₂) = stoneCechClopen hK₁ ∩ stoneCechClopen hK₂ :=
  Subset.antisymm
    (subset_inter (stoneCechClopen_mono _ hK₁ inter_subset_left)
      (stoneCechClopen_mono _ hK₂ inter_subset_right))
    (stoneCech_clopen_subset_of_unit_preimage
      ((isClopen_stoneCechClopen hK₁).isOpen.inter (isClopen_stoneCechClopen hK₂).isOpen)
      (isClopen_stoneCechClopen _).isClosed fun _ ⟨hx₁, hx₂⟩ ↦
        (stoneCechUnit_mem_stoneCechClopen_iff (hK₁.inter hK₂)).mpr
          ⟨(stoneCechUnit_mem_stoneCechClopen_iff hK₁).mp hx₁,
           (stoneCechUnit_mem_stoneCechClopen_iff hK₂).mp hx₂⟩)

/-- `stoneCechClopen` preserves binary unions of clopen sets. -/
@[simp]
lemma stoneCechClopen_union {T : Type*} [TopologicalSpace T] {K₁ K₂ : Set T}
    (hK₁ : IsClopen K₁) (hK₂ : IsClopen K₂) :
    stoneCechClopen (hK₁.union hK₂) = stoneCechClopen hK₁ ∪ stoneCechClopen hK₂ :=
  Subset.antisymm
    (stoneCech_clopen_subset_of_unit_preimage (isClopen_stoneCechClopen _).isOpen
      ((isClopen_stoneCechClopen hK₁).union (isClopen_stoneCechClopen hK₂)).isClosed fun _ hx ↦
        ((stoneCechUnit_mem_stoneCechClopen_iff (hK₁.union hK₂)).mp hx).imp
          (stoneCechUnit_mem_stoneCechClopen_iff hK₁).mpr
          (stoneCechUnit_mem_stoneCechClopen_iff hK₂).mpr)
    (union_subset (stoneCechClopen_mono hK₁ _ subset_union_left)
      (stoneCechClopen_mono hK₂ _ subset_union_right))

/-- Disjoint clopen subsets extend to disjoint clopen subsets in `StoneCech T`. -/
lemma disjoint_stoneCechClopen {T : Type*} [TopologicalSpace T] {K₁ K₂ : Set T}
    (hK₁ : IsClopen K₁) (hK₂ : IsClopen K₂) (hd : Disjoint K₁ K₂) :
    Disjoint (stoneCechClopen hK₁) (stoneCechClopen hK₂) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← stoneCechClopen_inter]
  have hemp : K₁ ∩ K₂ = ∅ := Set.disjoint_iff_inter_eq_empty.mp hd
  refine Subset.antisymm (stoneCech_clopen_subset_of_unit_preimage
    (isClopen_stoneCechClopen (hK₁.inter hK₂)).isOpen isClosed_empty fun x hx ↦ ?_)
    (empty_subset _)
  have hx_mem : x ∈ K₁ ∩ K₂ := (stoneCechUnit_mem_stoneCechClopen_iff (hK₁.inter hK₂)).mp hx
  rwa [hemp] at hx_mem

/-- Every clopen subset `O ⊆ StoneCech T` is recovered from its `stoneCechUnit` preimage. -/
lemma eq_stoneCechClopen_preimage {T : Type*} [TopologicalSpace T] {O : Set (StoneCech T)}
    (hO : IsClopen O) : O = stoneCechClopen (hO.preimage continuous_stoneCechUnit) :=
  Subset.antisymm
    (stoneCech_clopen_subset_of_unit_preimage hO.isOpen
      (isClopen_stoneCechClopen (hO.preimage continuous_stoneCechUnit)).isClosed
      fun _ hx ↦ (stoneCechUnit_mem_stoneCechClopen_iff
        (hO.preimage continuous_stoneCechUnit)).mpr hx)
    (stoneCech_clopen_subset_of_unit_preimage (isClopen_stoneCechClopen _).isOpen hO.isClosed
      fun _ hx ↦ (stoneCechUnit_mem_stoneCechClopen_iff
        (hO.preimage continuous_stoneCechUnit)).mp hx)

/-- If `x` is non-isolated in a Tychonoff space `T`, then `stoneCechUnit x` is non-isolated in
`StoneCech T`. -/
theorem not_isOpen_singleton_stoneCechUnit {T : Type*} [TopologicalSpace T] [T35Space T]
    {x : T} (hx : ¬ IsOpen ({x} : Set T)) :
    ¬ IsOpen ({stoneCechUnit x} : Set (StoneCech T)) := by
  intro h_open
  apply hx
  have hpre : stoneCechUnit ⁻¹' ({stoneCechUnit x} : Set (StoneCech T)) = {x} := by
    ext y; simp [isEmbedding_stoneCechUnit.injective.eq_iff]
  exact hpre ▸ h_open.preimage continuous_stoneCechUnit

/-- `Nontrivial` active witness for `UltrafilterTreeSpace`, `extremallyDisconnected_stoneCech`,
and `not_isOpen_singleton_stoneCechUnit` on a crowded Tychonoff tree space. -/
theorem exists_nontrivial_stoneCech_extremallyDisconnected_crowded :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : Nontrivial T) (_ : T35Space T),
      ExtremallyDisconnected (StoneCech T) ∧ Nontrivial (StoneCech T) ∧
        ∀ x : T, ¬ IsOpen ({stoneCechUnit x} : Set (StoneCech T)) := by
  let T := UltrafilterTreeSpace (fun _ ↦ Filter.hyperfilter ℕ)
  let _ : T35Space T := UltrafilterTreeSpace.t35Space_hyperfilter
  exact ⟨T, inferInstance, inferInstance, inferInstance, extremallyDisconnected_stoneCech T,
    Function.Injective.nontrivial isEmbedding_stoneCechUnit.injective, fun x ↦
      not_isOpen_singleton_stoneCechUnit (UltrafilterTreeSpace.not_isOpen_singleton x)⟩

end StoneCechExtremallyDisconnectedAndClopenLift

end TopologicalSpace
