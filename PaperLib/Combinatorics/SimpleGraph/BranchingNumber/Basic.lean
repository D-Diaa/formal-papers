module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure

/-!
# Minimal Vertex Cutsets, $\lambda$-Flows, Max-Flow Min-Cut Duality, and Branching Number

This module develops Lyons' flow and cutset theory on locally finite rooted trees `(G, o)`:

1. **Minimal vertex cutsets (`SimpleGraph.IsTree.IsMinimalCutset`)**: finite ancestor-antichains
   meeting every rooted downray, with uniqueness, singleton/level cutsets, and Kőnig finiteness.
2. **$\lambda$-flows (`SimpleGraph.IsTree.IsLambdaFlow`)**: nonnegative child-conserving vertex
   functions bounded by `lam⁻¹ ^ G.dist o v`, with cutset conservation, weak duality, and scaling.
3. **Furstenberg–Lyons exact max-flow min-cut duality
   (`SimpleGraph.IsTree.exists_isLambdaFlow_root_eq_iInf_cutset`)**: for `0 < lam`, existence of a
   `lam`-flow attaining `⨅ C, ∑ v ∈ C, lam⁻¹ ^ G.dist o v` via finite-depth DP and Tychonoff
   compactness.
4. **Branching number (`SimpleGraph.IsTree.branchingNumber`)**: supremum in `ℝ≥0∞` of `lam ≥ 1`
   with a nonzero `lam`-flow, cutset-infimum duality, threshold behavior, and root-independence.
5. **Concrete witnesses**: `branchingNumber = 1` on `SimpleGraph.natLineGraph` and nontrivial
   positive/negative witnesses for `IsMinimalCutset` and `IsLambdaFlow`.

## Main declarations

- Minimal cutsets: `SimpleGraph.IsTree.IsMinimalCutset`, `SimpleGraph.IsTree.isMinimalCutset_def`,
  `SimpleGraph.IsTree.isMinimalCutset_iff`, `SimpleGraph.IsTree.isMinimalCutset_singleton_root`,
  `SimpleGraph.IsTree.isMinimalCutset_levelFinset`,
  `SimpleGraph.IsTree.IsMinimalCutset.existsUnique_mem_of_isDownray`,
  `SimpleGraph.IsTree.IsMinimalCutset.finite_not_exists_ancestor_in`,
  `SimpleGraph.IsTree.IsMinimalCutset.nonempty_of_infinite`,
  `SimpleGraph.IsTree.exists_cutset_min_dist_ge`.
- $\lambda$-flows: `SimpleGraph.IsTree.IsLambdaFlow`, `SimpleGraph.IsTree.isLambdaFlow_def`,
  `SimpleGraph.IsTree.isLambdaFlow_iff`, `SimpleGraph.IsTree.IsLambdaFlow.nonneg`,
  `SimpleGraph.IsTree.IsLambdaFlow.sum_children`, `SimpleGraph.IsTree.IsLambdaFlow.le_inv_pow`,
  `SimpleGraph.IsTree.IsLambdaFlow.eq_zero_of_finite_sector`,
  `SimpleGraph.IsTree.IsLambdaFlow.sum_cutset_eq_root`,
  `SimpleGraph.IsTree.IsLambdaFlow.sum_levelFinset_eq_root`,
  `SimpleGraph.IsTree.IsLambdaFlow.sum_levelFinset_le_root`,
  `SimpleGraph.IsTree.IsLambdaFlow.root_le_sum_cutset`,
  `SimpleGraph.IsTree.IsLambdaFlow.mono_le`, `SimpleGraph.IsTree.IsLambdaFlow.smul`,
  `SimpleGraph.IsTree.exists_isLambdaFlow_one_of_infinite`.
- Duality & branching number: `SimpleGraph.IsTree.exists_isLambdaFlow_root_eq_iInf_cutset`,
  `SimpleGraph.IsTree.branchingNumber`, `SimpleGraph.IsTree.branchingNumber_def`,
  `SimpleGraph.IsTree.one_le_branchingNumber`,
  `SimpleGraph.IsTree.branchingNumber_eq_zero_of_finite`,
  `SimpleGraph.IsTree.exists_isLambdaFlow_pos_iff_pos_iInf_cutset`,
  `SimpleGraph.IsTree.branchingNumber_eq_cutset_iSup`,
  `SimpleGraph.IsTree.exists_isLambdaFlow_of_lt_branchingNumber`,
  `SimpleGraph.IsTree.exists_between_isLambdaFlow_of_lt_branchingNumber`,
  `SimpleGraph.IsTree.iInf_cutset_eq_zero_of_branchingNumber_lt`,
  `SimpleGraph.IsTree.exists_cutset_sum_lt_of_branchingNumber_lt`,
  `SimpleGraph.IsTree.branchingNumber_eq_of_root`.
- Concrete witnesses: `SimpleGraph.branchingNumber_natLineGraph`,
  `SimpleGraph.not_isMinimalCutset_empty`, `SimpleGraph.not_isMinimalCutset_pair_natLineGraph`,
  `SimpleGraph.isLambdaFlow_natLineGraph_const_one`,
  `SimpleGraph.not_isLambdaFlow_natLineGraph_const_two`,
  `SimpleGraph.not_isLambdaFlow_natLineGraph_root_only`.
-/

@[expose] public section

open scoped ENNReal Topology

namespace SimpleGraph

/-! ### Minimal Vertex Cutsets -/

section MinimalCutsets

variable {V : Type*} {G : SimpleGraph V}

/-- A finite set `C` of vertices in a rooted tree `(G, o)` is a *minimal vertex cutset* if no
element of `C` is a proper ancestor of another and every rooted geodesic downray intersects `C`. -/
def IsTree.IsMinimalCutset (hG : G.IsTree) (o : V) (C : Finset V) : Prop :=
  (∀ u ∈ C, ∀ v ∈ C, hG.IsAncestor o u v → u = v) ∧
    ∀ r : ℕ → V, hG.IsDownray o r → ∃ n : ℕ, r n ∈ C

/-- Definitional unfolding of `SimpleGraph.IsTree.IsMinimalCutset`. -/
theorem IsTree.isMinimalCutset_def (hG : G.IsTree) (o : V) (C : Finset V) :
    hG.IsMinimalCutset o C =
      ((∀ u ∈ C, ∀ v ∈ C, hG.IsAncestor o u v → u = v) ∧
        ∀ r : ℕ → V, hG.IsDownray o r → ∃ n : ℕ, r n ∈ C) := rfl

section MinimalCutsetOps

variable {hG : G.IsTree} {o : V} {C : Finset V}

@[simp, grind =]
theorem IsTree.isMinimalCutset_iff :
    hG.IsMinimalCutset o C ↔
      (∀ u ∈ C, ∀ v ∈ C, hG.IsAncestor o u v → u = v) ∧
        ∀ r : ℕ → V, hG.IsDownray o r → ∃ n : ℕ, r n ∈ C := Iff.rfl

/-- Distinct elements of a minimal vertex cutset are incomparable in the ancestor order. -/
theorem IsTree.IsMinimalCutset.antichain (hC : hG.IsMinimalCutset o C) {u v : V} (hu : u ∈ C)
    (hv : v ∈ C) (huv : hG.IsAncestor o u v) : u = v := hC.1 u hu v hv huv

/-- Every rooted geodesic downray meets a minimal vertex cutset at some index. -/
theorem IsTree.IsMinimalCutset.meets_isDownray (hC : hG.IsMinimalCutset o C) {r : ℕ → V}
    (hr : hG.IsDownray o r) : ∃ n : ℕ, r n ∈ C := hC.2 r hr

/-- Every rooted geodesic downray intersects a minimal vertex cutset at a unique step. -/
theorem IsTree.IsMinimalCutset.existsUnique_mem_of_isDownray (hC : hG.IsMinimalCutset o C)
    {r : ℕ → V} (hr : hG.IsDownray o r) : ∃! n : ℕ, r n ∈ C := by
  obtain ⟨n, hn⟩ := hC.2 r hr
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact hr.injective (hC.1 (r m) hm (r n) hn (hr.isAncestor_of_le hmn))
  · exact (hr.injective (hC.1 (r n) hn (r m) hm (hr.isAncestor_of_le hnm))).symm

/-- In a locally finite rooted tree, the set of vertices having no ancestor in a minimal vertex
cutset `C` is finite (by Kőnig's infinity lemma). -/
theorem IsTree.IsMinimalCutset.finite_not_exists_ancestor_in [G.LocallyFinite]
    (hC : hG.IsMinimalCutset o C) : {v : V | ∀ u ∈ C, ¬ hG.IsAncestor o u v}.Finite := by
  let S : Set V := {v : V | ∀ u ∈ C, ¬ hG.IsAncestor o u v}
  change S.Finite; by_contra hinf
  have hS_inf : S.Infinite := hinf
  have ho : o ∈ S := fun u hu huo ↦ by
    have hEq : u = o := hG.isAncestor_root_iff.mp huo
    subst hEq; obtain ⟨x, hx⟩ := hS_inf.nonempty; exact hx u hu (hG.isAncestor_root u x)
  have hclosed : ∀ x ∈ S, ∀ w : V, hG.IsAncestor o o w → hG.IsAncestor o w x → w ∈ S :=
    fun _ hx _ _ hwx u hu huw ↦ hx u hu (hG.isAncestor_trans huw hwx)
  have hsub : S ⊆ hG.sector o o := by rw [hG.sector_root]; exact Set.subset_univ S
  obtain ⟨r, hr, hrS⟩ :=
    hG.exists_isDownrayFrom_of_infinite_ancestorClosed hsub hS_inf ho hclosed
  obtain ⟨n, hn⟩ := hC.2 r hr
  exact hrS n (r n) hn (hG.isAncestor_refl o (r n))

/-- Every minimal vertex cutset in an infinite locally finite rooted tree is nonempty. -/
theorem IsTree.IsMinimalCutset.nonempty_of_infinite [G.LocallyFinite] [Infinite V]
    (hC : hG.IsMinimalCutset o C) : C.Nonempty := by
  obtain ⟨r, hr⟩ := hG.exists_isDownray_of_infinite o
  obtain ⟨n, hn⟩ := hC.2 r hr; exact ⟨r n, hn⟩

end MinimalCutsetOps

/-- The root singleton `{o}` is a minimal vertex cutset in any rooted tree `(G, o)`. -/
theorem IsTree.isMinimalCutset_singleton_root (hG : G.IsTree) (o : V) :
    hG.IsMinimalCutset o {o} := by
  refine ⟨fun u hu v hv _ ↦ ?_, fun r hr ↦ ⟨0, by simp [hr.1]⟩⟩
  rw [Finset.mem_singleton] at hu hv; exact hu.trans hv.symm

/-- Every level finset `hG.levelFinset o n` of a locally finite rooted tree is a minimal vertex
cutset. -/
theorem IsTree.isMinimalCutset_levelFinset (hG : G.IsTree) [G.LocallyFinite] (o : V) (n : ℕ) :
    hG.IsMinimalCutset o (hG.levelFinset o n) := by
  refine ⟨fun u hu v hv huv ↦ ?_, fun r hr ↦ ⟨n, ?_⟩⟩
  · have hdu : G.dist o u = n := hG.mem_levelFinset_iff.mp hu
    have hdv : G.dist o v = n := hG.mem_levelFinset_iff.mp hv
    by_contra hne
    have hlt := hG.vertexLength_lt_of_isAncestor_ne huv hne
    rw [vertexLength_def, vertexLength_def, hdu, hdv] at hlt; exact lt_irrefl n hlt
  · rw [hG.mem_levelFinset_iff, hr.dist_root n, dist_self, zero_add]

/-- Every locally finite rooted tree admits minimal vertex cutsets at arbitrarily large root
distance. -/
theorem IsTree.exists_cutset_min_dist_ge (hG : G.IsTree) [G.LocallyFinite] (o : V) (n : ℕ) :
    ∃ C : Finset V, hG.IsMinimalCutset o C ∧ ∀ v ∈ C, n ≤ G.dist o v :=
  ⟨hG.levelFinset o n, hG.isMinimalCutset_levelFinset o n, fun _ hv ↦
    (hG.mem_levelFinset_iff.mp hv).ge⟩

end MinimalCutsets

/-! ### $\lambda$-Flows on Locally Finite Rooted Trees -/

section LambdaFlows

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- A *$\lambda$-flow* on a locally finite rooted tree `(G, o)` is a nonnegative function
`f : V → ℝ` satisfying flow conservation `f v = ∑ w ∈ hG.childrenFinset o v, f w` and the capacity
bound `f v ≤ lam⁻¹ ^ G.dist o v` at every vertex `v`. -/
def IsTree.IsLambdaFlow (hG : G.IsTree) (o : V) (lam : ℝ) (f : V → ℝ) : Prop :=
  ∀ v : V, 0 ≤ f v ∧ f v = ∑ w ∈ hG.childrenFinset o v, f w ∧ f v ≤ lam⁻¹ ^ G.dist o v

/-- Definitional unfolding of `SimpleGraph.IsTree.IsLambdaFlow`. -/
theorem IsTree.isLambdaFlow_def (hG : G.IsTree) (o : V) (lam : ℝ) (f : V → ℝ) :
    hG.IsLambdaFlow o lam f =
      ∀ v : V, 0 ≤ f v ∧ f v = ∑ w ∈ hG.childrenFinset o v, f w ∧ f v ≤ lam⁻¹ ^ G.dist o v := rfl

/-- The identically zero function is a `lam`-flow for every `0 ≤ lam`. -/
theorem IsTree.isLambdaFlow_zero (hG : G.IsTree) (o : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    hG.IsLambdaFlow o lam (fun _ ↦ 0) := fun _ ↦
  ⟨le_rfl, by simp, pow_nonneg (inv_nonneg.mpr hlam) _⟩

section LambdaFlowOps

variable {hG : G.IsTree} {o : V} {lam : ℝ} {f : V → ℝ}

@[simp, grind =]
theorem IsTree.isLambdaFlow_iff :
    hG.IsLambdaFlow o lam f ↔
      ∀ v : V, 0 ≤ f v ∧ f v = ∑ w ∈ hG.childrenFinset o v, f w ∧ f v ≤ lam⁻¹ ^ G.dist o v :=
  Iff.rfl

theorem IsTree.IsLambdaFlow.nonneg (hf : hG.IsLambdaFlow o lam f) (v : V) : 0 ≤ f v := (hf v).1

theorem IsTree.IsLambdaFlow.sum_children (hf : hG.IsLambdaFlow o lam f) (v : V) :
    f v = ∑ w ∈ hG.childrenFinset o v, f w := (hf v).2.1

theorem IsTree.IsLambdaFlow.le_inv_pow (hf : hG.IsLambdaFlow o lam f) (v : V) :
    f v ≤ lam⁻¹ ^ G.dist o v := (hf v).2.2

/-- Every `lam`-flow vanishes at every vertex whose sector is finite. -/
theorem IsTree.IsLambdaFlow.eq_zero_of_finite_sector {v : V} (hf : hG.IsLambdaFlow o lam f)
    (hfin : (hG.sector o v).Finite) : f v = 0 := by
  suffices ∀ n : ℕ, ∀ u : V, ∀ hu : (hG.sector o u).Finite, hu.toFinset.card ≤ n → f u = 0 from
    this hfin.toFinset.card v hfin le_rfl
  intro n; induction n with
  | zero =>
    intro u hu hcard
    have hpos := Finset.card_pos.mpr ⟨u, hu.mem_toFinset.mpr (hG.self_mem_sector o u)⟩; omega
  | succ n ih =>
    intro u hu hcard; rw [hf.sum_children u]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hchild : hG.IsChild o u w := hG.mem_childrenFinset_iff.mp hw
    have hsub : hG.sector o w ⊆ hG.sector o u := fun _ hx ↦ hG.isAncestor_trans hchild.isAncestor hx
    have hfin_w : (hG.sector o w).Finite := hu.subset hsub
    have hssub : hfin_w.toFinset ⊂ hu.toFinset := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hx ↦
        hu.mem_toFinset.mpr (hsub (hfin_w.mem_toFinset.mp hx)), fun heq ↦ ?_⟩
      exact hG.notMem_sector_of_isChild hchild
        (hfin_w.mem_toFinset.mp (heq ▸ hu.mem_toFinset.mpr (hG.self_mem_sector o u)))
    have hlt := Finset.card_lt_card hssub; exact ih w hfin_w (by omega)

/-- Exact flow conservation across any minimal vertex cutset: `∑ v ∈ C, f v = f o`. -/
theorem IsTree.IsLambdaFlow.sum_cutset_eq_root (hf : hG.IsLambdaFlow o lam f) {C : Finset V}
    (hC : hG.IsMinimalCutset o C) : ∑ v ∈ C, f v = f o := by
  classical
  by_cases ho : o ∈ C
  · have hEq : C = {o} := by
      ext v; simp only [Finset.mem_singleton]
      exact ⟨fun hv ↦ (hC.1 o ho v hv (hG.isAncestor_root o v)).symm, fun h ↦ h ▸ ho⟩
    rw [hEq, Finset.sum_singleton]
  · have hSfin := hC.finite_not_exists_ancestor_in
    let A : Finset V := hSfin.toFinset
    have hmemA : ∀ x : V, x ∈ A ↔ ∀ u ∈ C, ¬ hG.IsAncestor o u x := fun _ ↦ hSfin.mem_toFinset
    have hoA : o ∈ A := (hmemA o).mpr fun u hu huo ↦ ho (hG.isAncestor_root_iff.mp huo ▸ hu)
    have hdisjAC : Disjoint (A.erase o) C := Finset.disjoint_left.mpr fun v hvA hvC ↦
      (hmemA v).mp (Finset.mem_of_mem_erase hvA) v hvC (hG.isAncestor_refl o v)
    have hbiUnion : A.biUnion (hG.childrenFinset o) = A.erase o ∪ C := by
      ext w
      simp only [Finset.mem_biUnion, hG.mem_childrenFinset_iff, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨x, hxA, hchild⟩
        by_cases hwC : w ∈ C
        · exact Or.inr hwC
        · refine Or.inl ⟨hchild.ne_root, (hmemA w).mpr fun u hu huw ↦ ?_⟩
          rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hchild.ne_root).mp huw with
            rfl | hup
          · exact hwC hu
          · rw [hG.isAncestor_treeParent_of_isChild hchild] at hup
            exact (hmemA x).mp hxA u hu hup
      · rintro (⟨hwo, hwA⟩ | hwC)
        · refine ⟨hG.treeParent o w, (hmemA _).mpr fun u hu hup ↦ ?_, hG.isChild_treeParent hwo⟩
          exact (hmemA w).mp hwA u hu (hG.isAncestor_trans hup (hG.treeParent_isAncestor hwo))
        · have hwo : w ≠ o := fun h ↦ ho (h ▸ hwC)
          refine ⟨hG.treeParent o w, (hmemA _).mpr fun u hu hup ↦ ?_, hG.isChild_treeParent hwo⟩
          have hu_eq : u = w :=
            hC.1 u hu w hwC (hG.isAncestor_trans hup (hG.treeParent_isAncestor hwo))
          have hle := hG.vertexLength_le_of_isAncestor (hu_eq ▸ hup)
          have hpar := hG.vertexLength_treeParent_add_one hwo; omega
    have hdisjChildren : Set.PairwiseDisjoint (A : Set V) (hG.childrenFinset o) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
        hne ((hG.mem_childrenFinset_iff.mp hw₁).unique_parent (hG.mem_childrenFinset_iff.mp hw₂))
    have hsum : ∑ x ∈ A, f x = ∑ w ∈ A.erase o, f w + ∑ w ∈ C, f w := by
      calc ∑ x ∈ A, f x
        _ = ∑ x ∈ A, ∑ w ∈ hG.childrenFinset o x, f w :=
            Finset.sum_congr rfl fun x _ ↦ hf.sum_children x
        _ = ∑ w ∈ A.biUnion (hG.childrenFinset o), f w := (Finset.sum_biUnion hdisjChildren).symm
        _ = ∑ w ∈ A.erase o ∪ C, f w := by rw [hbiUnion]
        _ = ∑ w ∈ A.erase o, f w + ∑ w ∈ C, f w := Finset.sum_union hdisjAC
    linarith [Finset.add_sum_erase A f hoA]

/-- Exact flow conservation at every level: `∑ v ∈ hG.levelFinset o n, f v = f o`. -/
theorem IsTree.IsLambdaFlow.sum_levelFinset_eq_root (hf : hG.IsLambdaFlow o lam f) (n : ℕ) :
    ∑ v ∈ hG.levelFinset o n, f v = f o :=
  hf.sum_cutset_eq_root (hG.isMinimalCutset_levelFinset o n)

/-- Flow mass at level `n` is bounded above by the root value `f o`. -/
theorem IsTree.IsLambdaFlow.sum_levelFinset_le_root (hf : hG.IsLambdaFlow o lam f) (n : ℕ) :
    ∑ v ∈ hG.levelFinset o n, f v ≤ f o := (hf.sum_levelFinset_eq_root n).le

/-- Weak max-flow min-cut duality: the root value of any `lam`-flow is bounded above by the
capacity sum of any minimal vertex cutset. -/
theorem IsTree.IsLambdaFlow.root_le_sum_cutset (hf : hG.IsLambdaFlow o lam f) {C : Finset V}
    (hC : hG.IsMinimalCutset o C) : f o ≤ ∑ v ∈ C, lam⁻¹ ^ G.dist o v := by
  rw [← hf.sum_cutset_eq_root hC]; exact Finset.sum_le_sum fun v _ ↦ hf.le_inv_pow v

/-- Scaling a `lam`-flow by a factor `c ∈ [0, 1]` yields a `lam`-flow. -/
theorem IsTree.IsLambdaFlow.smul {c : ℝ} (hf : hG.IsLambdaFlow o lam f) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) : hG.IsLambdaFlow o lam (fun v ↦ c * f v) := fun v ↦ by
  refine ⟨mul_nonneg hc0 (hf.nonneg v), ?_, ?_⟩
  · dsimp only; rw [hf.sum_children v, Finset.mul_sum]
  · calc c * f v ≤ 1 * f v := mul_le_mul_of_nonneg_right hc1 (hf.nonneg v)
      _ = f v := one_mul _
      _ ≤ lam⁻¹ ^ G.dist o v := hf.le_inv_pow v

end LambdaFlowOps

/-- Monotonicity in `lam`: if `0 < lam₁ ≤ lam₂`, every `lam₂`-flow is also a `lam₁`-flow. -/
theorem IsTree.IsLambdaFlow.mono_le {hG : G.IsTree} {o : V} {lam₁ lam₂ : ℝ} {f : V → ℝ}
    (hf : hG.IsLambdaFlow o lam₂ f) (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂) :
    hG.IsLambdaFlow o lam₁ f := fun v ↦
  ⟨hf.nonneg v, hf.sum_children v, (hf.le_inv_pow v).trans <|
    pow_le_pow_left₀ (inv_nonneg.mpr (hlam₁.trans_le hle).le)
      ((inv_le_inv₀ (hlam₁.trans_le hle) hlam₁).mpr hle) _⟩

/-- Every infinite locally finite rooted tree admits a unit `1`-flow supported on a geodesic
downray. -/
theorem IsTree.exists_isLambdaFlow_one_of_infinite (hG : G.IsTree) [Infinite V] (o : V) :
    ∃ f : V → ℝ, hG.IsLambdaFlow o 1 f ∧ f o = 1 := by
  classical
  obtain ⟨r, hr⟩ := hG.exists_isDownray_of_infinite o
  let f : V → ℝ := fun v ↦ if v ∈ Set.range r then 1 else 0
  refine ⟨f, fun v ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [f]; split_ifs <;> norm_num
  · by_cases hv : v ∈ Set.range r
    · obtain ⟨n, rfl⟩ := hv
      have hmem : r (n + 1) ∈ hG.childrenFinset o (r n) := hG.mem_childrenFinset_iff.mpr (hr.2 n)
      have hother : ∀ w ∈ hG.childrenFinset o (r n), w ≠ r (n + 1) → f w = 0 := fun w hw hne ↦ by
        have hnot : w ∉ Set.range r := by
          rintro ⟨m, rfl⟩
          have hdist := (hG.isChild_iff_adj_and_dist_eq.mp (hG.mem_childrenFinset_iff.mp hw)).2
          rw [hr.dist_root m, hr.dist_root n, dist_self, zero_add, zero_add] at hdist
          exact hne (congrArg r hdist)
        simp only [f, hnot, ↓reduceIte]
      rw [Finset.sum_eq_single (r (n + 1)) hother (fun h ↦ (h hmem).elim)]
      simp only [f, Set.mem_range_self, ↓reduceIte]
    · have hzero : ∀ w ∈ hG.childrenFinset o v, f w = 0 := fun w hw ↦ by
        have hchild : hG.IsChild o v w := hG.mem_childrenFinset_iff.mp hw
        have hnot : w ∉ Set.range r := by
          rintro ⟨m, rfl⟩
          cases m with
          | zero => exact hchild.ne_root hr.1
          | succ k => exact hv ⟨k, (hchild.unique_parent (hr.2 k)).symm⟩
        simp only [f, hnot, ↓reduceIte]
      rw [Finset.sum_eq_zero hzero]; simp only [f, hv, ↓reduceIte]
  · rw [inv_one, one_pow]; dsimp only [f]; split_ifs <;> norm_num
  · have ho : o ∈ Set.range r := ⟨0, hr.1⟩; simp only [f, ho, ↓reduceIte]

end LambdaFlows

/-! ### Furstenberg–Lyons Exact Max-Flow Min-Cut Duality on Trees -/

section MaxFlowMinCut

variable {V : Type*} {G : SimpleGraph V}

private lemma cutsetSum_bddBelow (hG : G.IsTree) (o : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow (Set.range fun C : {C : Finset V // hG.IsMinimalCutset o C} ↦
      ∑ v ∈ C.1, lam⁻¹ ^ G.dist o v) :=
  ⟨0, by rintro _ ⟨C, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hlam) _⟩

private lemma cutset_nonempty (hG : G.IsTree) (o : V) :
    Nonempty {C : Finset V // hG.IsMinimalCutset o C} :=
  ⟨⟨{o}, hG.isMinimalCutset_singleton_root o⟩⟩

section LocallyFiniteDP

variable [G.LocallyFinite]

private noncomputable def dpCap (hG : G.IsTree) (o : V) (lam : ℝ) : ℕ → V → ℝ
  | 0, v => lam⁻¹ ^ G.dist o v
  | k + 1, v => min (lam⁻¹ ^ G.dist o v) (∑ w ∈ hG.childrenFinset o v, dpCap hG o lam k w)

private lemma dpCap_nonneg (hG : G.IsTree) (o : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (k : ℕ) (v : V), 0 ≤ dpCap hG o lam k v
  | 0, _ => pow_nonneg (inv_nonneg.mpr hlam) _
  | k + 1, _ => le_min (pow_nonneg (inv_nonneg.mpr hlam) _)
      (Finset.sum_nonneg fun w _ ↦ dpCap_nonneg hG o hlam k w)

private lemma dpCap_le_inv_pow (hG : G.IsTree) (o : V) (lam : ℝ) :
    ∀ (k : ℕ) (v : V), dpCap hG o lam k v ≤ lam⁻¹ ^ G.dist o v
  | 0, _ => le_rfl
  | _ + 1, _ => min_le_left _ _

private lemma dpCap_le_sum_children (hG : G.IsTree) (o : V) (lam : ℝ) (k : ℕ) (v : V) :
    dpCap hG o lam (k + 1) v ≤ ∑ w ∈ hG.childrenFinset o v, dpCap hG o lam k w := min_le_right _ _

section CutsetDP

variable [DecidableEq V]

private noncomputable def dpCutset (hG : G.IsTree) (o : V) (lam : ℝ) : ℕ → V → Finset V
  | 0, v => {v}
  | k + 1, v =>
      if lam⁻¹ ^ G.dist o v ≤ ∑ w ∈ hG.childrenFinset o v, dpCap hG o lam k w then {v}
      else (hG.childrenFinset o v).biUnion (dpCutset hG o lam k)

private lemma dpCutset_subset_sector (hG : G.IsTree) (o : V) (lam : ℝ) :
    ∀ (k : ℕ) (v u : V), u ∈ dpCutset hG o lam k v → hG.IsAncestor o v u
  | 0, v, u, hu => by rw [dpCutset, Finset.mem_singleton] at hu; exact hu ▸ hG.isAncestor_refl o v
  | k + 1, v, u, hu => by
    dsimp only [dpCutset] at hu; split_ifs at hu with hle
    · rw [Finset.mem_singleton] at hu; exact hu ▸ hG.isAncestor_refl o v
    · obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp hu
      exact hG.isAncestor_trans (hG.mem_childrenFinset_iff.mp hw).isAncestor
        (dpCutset_subset_sector hG o lam k w u huw)

private lemma dpCutset_antichain (hG : G.IsTree) (o : V) (lam : ℝ) :
    ∀ (k : ℕ) (v u₁ u₂ : V), u₁ ∈ dpCutset hG o lam k v → u₂ ∈ dpCutset hG o lam k v →
      hG.IsAncestor o u₁ u₂ → u₁ = u₂
  | 0, v, u₁, u₂, h₁, h₂, _ => by
    rw [dpCutset, Finset.mem_singleton] at h₁ h₂; exact h₁.trans h₂.symm
  | k + 1, v, u₁, u₂, h₁, h₂, hanc => by
    dsimp only [dpCutset] at h₁ h₂; split_ifs at h₁ h₂ with hle
    · rw [Finset.mem_singleton] at h₁ h₂; exact h₁.trans h₂.symm
    · obtain ⟨w₁, hw₁, hu₁⟩ := Finset.mem_biUnion.mp h₁
      obtain ⟨w₂, hw₂, hu₂⟩ := Finset.mem_biUnion.mp h₂
      have hw12 : w₁ = w₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne
          (hG.mem_childrenFinset_iff.mp hw₁) (hG.mem_childrenFinset_iff.mp hw₂) hne)
          (hG.isAncestor_trans (dpCutset_subset_sector hG o lam k w₁ u₁ hu₁) hanc)
          (dpCutset_subset_sector hG o lam k w₂ u₂ hu₂)
      subst hw12; exact dpCutset_antichain hG o lam k w₁ u₁ u₂ hu₁ hu₂ hanc

private lemma dpCutset_meets_isDownrayFrom (hG : G.IsTree) (o : V) (lam : ℝ) :
    ∀ (k : ℕ) (v : V) (r : ℕ → V),
      hG.IsDownrayFrom o v r → ∃ n ≤ k, r n ∈ dpCutset hG o lam k v
  | 0, v, r, hr => ⟨0, le_rfl, by simp [dpCutset, hr.1]⟩
  | k + 1, v, r, hr => by
    dsimp only [dpCutset]; split_ifs with hle
    · exact ⟨0, Nat.zero_le _, by simp [hr.1]⟩
    · have hchild : r 1 ∈ hG.childrenFinset o v := by
        rw [hG.mem_childrenFinset_iff, ← hr.1]; exact hr.2 0
      obtain ⟨m, hm, hmem⟩ := dpCutset_meets_isDownrayFrom hG o lam k (r 1) _ (hr.shift 1)
      exact ⟨1 + m, by omega, Finset.mem_biUnion.mpr ⟨r 1, hchild, hmem⟩⟩

private lemma sum_dpCutset_eq_dpCap (hG : G.IsTree) (o : V) (lam : ℝ) :
    ∀ (k : ℕ) (v : V), ∑ u ∈ dpCutset hG o lam k v, lam⁻¹ ^ G.dist o u = dpCap hG o lam k v
  | 0, v => by simp [dpCutset, dpCap]
  | k + 1, v => by
    dsimp only [dpCutset, dpCap]; split_ifs with hle
    · rw [Finset.sum_singleton, min_eq_left hle]
    · have hdisj : Set.PairwiseDisjoint (hG.childrenFinset o v : Set V) (dpCutset hG o lam k) :=
        fun w₁ hw₁ w₂ hw₂ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
          Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne
            (hG.mem_childrenFinset_iff.mp hw₁) (hG.mem_childrenFinset_iff.mp hw₂) hne)
            (dpCutset_subset_sector hG o lam k w₁ u hu₁)
            (dpCutset_subset_sector hG o lam k w₂ u hu₂)
      rw [Finset.sum_biUnion hdisj, min_eq_right (le_of_not_ge hle)]
      exact Finset.sum_congr rfl fun w _ ↦ sum_dpCutset_eq_dpCap hG o lam k w

end CutsetDP

private noncomputable def dpFlowAux (hG : G.IsTree) (o : V) (lam : ℝ) (N : ℕ) : ℕ → V → ℝ
  | 0, v => by classical exact if v = o then dpCap hG o lam N o else 0
  | d + 1, v =>
      let p := hG.treeParent o v
      let S := ∑ u ∈ hG.childrenFinset o p, dpCap hG o lam (N - (d + 1)) u
      if d + 1 ≤ N ∧ S ≠ 0 then
        (dpFlowAux hG o lam N d p / S) * dpCap hG o lam (N - (d + 1)) v
      else 0

private noncomputable def dpFlow (hG : G.IsTree) (o : V) (lam : ℝ) (N : ℕ) (v : V) : ℝ :=
  dpFlowAux hG o lam N (G.dist o v) v

private lemma dpFlow_root (hG : G.IsTree) (o : V) (lam : ℝ) (N : ℕ) :
    dpFlow hG o lam N o = dpCap hG o lam N o := by classical simp [dpFlow, dpFlowAux]

private lemma dpFlowAux_bounds (hG : G.IsTree) (o : V) {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ) :
    ∀ (d : ℕ) (v : V), G.dist o v = d →
      0 ≤ dpFlowAux hG o lam N d v ∧
        (d ≤ N → dpFlowAux hG o lam N d v ≤ dpCap hG o lam (N - d) v) ∧
        dpFlowAux hG o lam N d v ≤ lam⁻¹ ^ d
  | 0, v, hd => by
    have hvo : v = o := (hG.connected.dist_eq_zero_iff.mp hd).symm
    subst v
    classical
    simp only [dpFlowAux, ↓reduceIte, Nat.sub_zero]
    exact ⟨dpCap_nonneg hG o hlam N o, fun _ ↦ le_rfl,
      by simpa [dist_self] using dpCap_le_inv_pow hG o lam N o⟩
  | d + 1, v, hd => by
    have hvne : v ≠ o := fun h ↦ by rw [h, dist_self] at hd; omega
    have hdp : G.dist o (hG.treeParent o v) = d := by
      have hpar := hG.vertexLength_treeParent_add_one hvne
      rw [vertexLength_def, vertexLength_def, hd] at hpar; omega
    obtain ⟨hp_nonneg, hp_le, _⟩ := dpFlowAux_bounds hG o hlam N d (hG.treeParent o v) hdp
    dsimp only [dpFlowAux]; split_ifs with hcond
    · rcases hcond with ⟨hdN, hSne⟩
      let S := ∑ u ∈ hG.childrenFinset o (hG.treeParent o v), dpCap hG o lam (N - (d + 1)) u
      have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun u _ ↦ dpCap_nonneg hG o hlam _ u
      have hSpos : 0 < S := lt_of_le_of_ne hSnonneg (Ne.symm hSne)
      have hsub : N - d = (N - (d + 1)) + 1 := by omega
      have hp_le_S : dpFlowAux hG o lam N d (hG.treeParent o v) ≤ S := calc
        dpFlowAux hG o lam N d (hG.treeParent o v) ≤ dpCap hG o lam (N - d) (hG.treeParent o v) :=
          hp_le (by omega)
        _ = dpCap hG o lam ((N - (d + 1)) + 1) (hG.treeParent o v) := by rw [hsub]
        _ ≤ S := dpCap_le_sum_children hG o lam _ _
      have hcap_nonneg : 0 ≤ dpCap hG o lam (N - (d + 1)) v := dpCap_nonneg hG o hlam _ v
      have hval_le : (dpFlowAux hG o lam N d (hG.treeParent o v) / S) *
          dpCap hG o lam (N - (d + 1)) v ≤ dpCap hG o lam (N - (d + 1)) v := by
        simpa using mul_le_mul_of_nonneg_right ((div_le_one hSpos).mpr hp_le_S) hcap_nonneg
      exact ⟨mul_nonneg (div_nonneg hp_nonneg hSnonneg) hcap_nonneg, fun _ ↦ hval_le,
        hval_le.trans (hd ▸ dpCap_le_inv_pow hG o lam (N - (d + 1)) v)⟩
    · exact ⟨le_rfl, fun _ ↦ dpCap_nonneg hG o hlam _ v, pow_nonneg (inv_nonneg.mpr hlam) _⟩

private lemma dpFlow_sum_children (hG : G.IsTree) (o : V) {lam : ℝ} (hlam : 0 ≤ lam)
    {N : ℕ} {v : V} (hv : G.dist o v < N) :
    dpFlow hG o lam N v = ∑ w ∈ hG.childrenFinset o v, dpFlow hG o lam N w := by
  let d := G.dist o v
  let S := ∑ u ∈ hG.childrenFinset o v, dpCap hG o lam (N - (d + 1)) u
  have hterm : ∀ w ∈ hG.childrenFinset o v, dpFlow hG o lam N w =
      if d + 1 ≤ N ∧ S ≠ 0 then
        (dpFlowAux hG o lam N d v / S) * dpCap hG o lam (N - (d + 1)) w
      else 0 := fun w hw ↦ by
    have hchild : hG.IsChild o v w := hG.mem_childrenFinset_iff.mp hw
    have hdw : G.dist o w = d + 1 := (hG.isChild_iff_adj_and_dist_eq.mp hchild).2
    rw [dpFlow, hdw]; dsimp only [dpFlowAux]; rw [hG.isAncestor_treeParent_of_isChild hchild]
  rw [Finset.sum_congr rfl hterm]
  by_cases hS : S = 0
  · simp only [hS, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero]
    obtain ⟨hnonneg, hle, _⟩ := dpFlowAux_bounds hG o hlam N d v rfl
    have hsub : N - d = (N - (d + 1)) + 1 := by omega
    have hle0 : dpFlow hG o lam N v ≤ 0 := calc
      dpFlow hG o lam N v ≤ dpCap hG o lam (N - d) v := hle hv.le
      _ = dpCap hG o lam ((N - (d + 1)) + 1) v := by rw [hsub]
      _ ≤ S := dpCap_le_sum_children hG o lam (N - (d + 1)) v
      _ = 0 := hS
    exact le_antisymm hle0 hnonneg
  · have hdN : d + 1 ≤ N := hv
    simp only [hdN, hS, ne_eq, not_false_eq_true, and_self, ↓reduceIte, ← Finset.mul_sum]
    change dpFlowAux hG o lam N d v = (dpFlowAux hG o lam N d v / S) * S
    exact (div_mul_cancel₀ _ hS).symm

private lemma mapClusterPt_continuous_eq {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X}
    (hx : MapClusterPt x Filter.atTop u) {g : X → ℝ} (hg : Continuous g)
    (heq : ∀ᶠ N in Filter.atTop, g (u N) = 0) : g x = 0 := by
  have : (𝓝 x ⊓ Filter.map u Filter.atTop).NeBot := hx
  have hev : ∀ᶠ y in 𝓝 x ⊓ Filter.map u Filter.atTop, (0 : ℝ) = g y :=
    ((Filter.eventually_map (m := u) (P := fun y ↦ (0 : ℝ) = g y)).mpr
      (heq.mono fun _ h ↦ h.symm)).filter_mono inf_le_right
  exact tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left inf_le_left)
    (tendsto_const_nhds.congr' hev)

private lemma mapClusterPt_continuous_ge {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X}
    (hx : MapClusterPt x Filter.atTop u) {g : X → ℝ} (hg : Continuous g) {c : ℝ}
    (hle : ∀ᶠ N in Filter.atTop, c ≤ g (u N)) : c ≤ g x := by
  have : (𝓝 x ⊓ Filter.map u Filter.atTop).NeBot := hx
  have hev : ∀ᶠ y in 𝓝 x ⊓ Filter.map u Filter.atTop, c ≤ g y :=
    ((Filter.eventually_map (m := u) (P := fun y ↦ c ≤ g y)).mpr hle).filter_mono inf_le_right
  exact ge_of_tendsto (hg.continuousAt.tendsto.mono_left inf_le_left) hev

/-- **Furstenberg–Lyons Exact Max-Flow Min-Cut Duality on Trees**: on any locally finite rooted
tree `(G, o)` and `0 < lam`, there exists a `lam`-flow `f` whose root value `f o` equals the
infimum of `∑ v ∈ C, lam⁻¹ ^ G.dist o v` over all minimal vertex cutsets `C`. -/
theorem IsTree.exists_isLambdaFlow_root_eq_iInf_cutset (hG : G.IsTree) (o : V) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ f : V → ℝ, hG.IsLambdaFlow o lam f ∧
      f o = ⨅ C : {C : Finset V // hG.IsMinimalCutset o C}, ∑ v ∈ C.1, lam⁻¹ ^ G.dist o v := by
  classical
  let K : Set (V → ℝ) := Set.pi Set.univ fun v ↦ Set.Icc (0 : ℝ) (lam⁻¹ ^ G.dist o v)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmemK : ∀ N : ℕ, dpFlow hG o lam N ∈ K := fun N v _ ↦ by
    obtain ⟨h0, _, hle⟩ := dpFlowAux_bounds hG o hlam.le N (G.dist o v) v rfl; exact ⟨h0, hle⟩
  have hleK : Filter.map (dpFlow hG o lam) Filter.atTop ≤ Filter.principal K :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hmemK))
  obtain ⟨f, hfK, hfcl⟩ := hK.exists_clusterPt hleK
  have hf : hG.IsLambdaFlow o lam f := fun v ↦ by
    refine ⟨(hfK v trivial).1, ?_, (hfK v trivial).2⟩
    let g : (V → ℝ) → ℝ := fun h ↦ h v - ∑ w ∈ hG.childrenFinset o v, h w
    have hg : Continuous g := by fun_prop
    have hev : ∀ᶠ N in Filter.atTop, g (dpFlow hG o lam N) = 0 :=
      Filter.eventually_atTop.mpr ⟨G.dist o v + 1, fun _ hN ↦
        sub_eq_zero.mpr (dpFlow_sum_children hG o hlam.le (by omega))⟩
    exact sub_eq_zero.mp (mapClusterPt_continuous_eq hfcl hg hev)
  have := cutset_nonempty hG o
  have hle : f o ≤ ⨅ C : {C : Finset V // hG.IsMinimalCutset o C},
      ∑ v ∈ C.1, lam⁻¹ ^ G.dist o v := le_ciInf fun C ↦ hf.root_le_sum_cutset C.2
  have hge : (⨅ C : {C : Finset V // hG.IsMinimalCutset o C},
      ∑ v ∈ C.1, lam⁻¹ ^ G.dist o v) ≤ f o := by
    refine mapClusterPt_continuous_ge hfcl (continuous_apply o)
      (Filter.Eventually.of_forall fun N ↦ ?_)
    have hcut : hG.IsMinimalCutset o (dpCutset hG o lam N o) :=
      ⟨fun u hu v hv huv ↦ dpCutset_antichain hG o lam N o u v hu hv huv,
        fun r hr ↦ let ⟨n, _, hn⟩ := dpCutset_meets_isDownrayFrom hG o lam N o r hr; ⟨n, hn⟩⟩
    rw [dpFlow_root, ← sum_dpCutset_eq_dpCap hG o lam N o]
    exact ciInf_le (cutsetSum_bddBelow hG o hlam.le) ⟨dpCutset hG o lam N o, hcut⟩
  exact ⟨f, hf, le_antisymm hle hge⟩

end LocallyFiniteDP

end MaxFlowMinCut

/-! ### Branching Number and Root-Independence -/

section BranchingNumber

variable {V : Type*} {G : SimpleGraph V}

section BranchingNumberAPI

variable [G.LocallyFinite]

/-- The *branching number* of a locally finite rooted tree `(G, o)`: the supremum in `ℝ≥0∞` of
all `lam ≥ 1` for which `(G, o)` admits a nonzero `lam`-flow. -/
noncomputable def IsTree.branchingNumber (hG : G.IsTree) (o : V) : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : 1 ≤ lam) (_ : ∃ f : V → ℝ, hG.IsLambdaFlow o lam f ∧ 0 < f o),
    ENNReal.ofReal lam

/-- Definitional unfolding of `SimpleGraph.IsTree.branchingNumber`. -/
theorem IsTree.branchingNumber_def (hG : G.IsTree) (o : V) :
    hG.branchingNumber o =
      ⨆ (lam : ℝ) (_ : 1 ≤ lam) (_ : ∃ f : V → ℝ, hG.IsLambdaFlow o lam f ∧ 0 < f o),
        ENNReal.ofReal lam := rfl

/-- Every infinite locally finite rooted tree has branching number at least `1`. -/
theorem IsTree.one_le_branchingNumber (hG : G.IsTree) [Infinite V] (o : V) :
    1 ≤ hG.branchingNumber o := by
  obtain ⟨f, hf, hfo⟩ := hG.exists_isLambdaFlow_one_of_infinite o
  rw [hG.branchingNumber_def]
  exact le_iSup_of_le (1 : ℝ) (le_iSup_of_le le_rfl (le_iSup_of_le ⟨f, hf, by linarith⟩ (by simp)))

/-- Every finite locally finite rooted tree has branching number `0`. -/
theorem IsTree.branchingNumber_eq_zero_of_finite (hG : G.IsTree) [Finite V] (o : V) :
    hG.branchingNumber o = 0 := by
  rw [hG.branchingNumber_def]
  refine le_antisymm (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun ⟨f, hf, hpos⟩ ↦ ?_) bot_le
  linarith [hf.eq_zero_of_finite_sector (Set.toFinite (hG.sector o o))]

/-- A locally finite rooted tree admits a nonzero `lam`-flow (`0 < lam`) iff the infimal capacity
of its minimal vertex cutsets is strictly positive. -/
theorem IsTree.exists_isLambdaFlow_pos_iff_pos_iInf_cutset (hG : G.IsTree) (o : V) {lam : ℝ}
    (hlam : 0 < lam) :
    (∃ f : V → ℝ, hG.IsLambdaFlow o lam f ∧ 0 < f o) ↔
      0 < ⨅ C : {C : Finset V // hG.IsMinimalCutset o C}, ∑ v ∈ C.1, lam⁻¹ ^ G.dist o v := by
  have := cutset_nonempty hG o
  refine ⟨fun ⟨f, hf, hpos⟩ ↦ lt_of_lt_of_le hpos (le_ciInf fun C ↦ hf.root_le_sum_cutset C.2),
    fun hpos ↦ let ⟨f, hf, heq⟩ := hG.exists_isLambdaFlow_root_eq_iInf_cutset o hlam
      ⟨f, hf, heq.symm ▸ hpos⟩⟩

/-- Cutset-infimum characterization of the branching number (Lyons' duality identity). -/
theorem IsTree.branchingNumber_eq_cutset_iSup (hG : G.IsTree) (o : V) :
    hG.branchingNumber o =
      ⨆ (lam : ℝ) (_ : 1 ≤ lam)
        (_ : 0 < ⨅ C : {C : Finset V // hG.IsMinimalCutset o C},
          ∑ v ∈ C.1, lam⁻¹ ^ G.dist o v), ENNReal.ofReal lam := by
  rw [hG.branchingNumber_def]
  refine iSup_congr fun lam ↦ iSup_congr fun hlam ↦ ?_
  rw [hG.exists_isLambdaFlow_pos_iff_pos_iInf_cutset o (lt_of_lt_of_le zero_lt_one hlam)]

/-- Below the branching number, there exists a strictly larger `β > lam` still below the branching
number that admits a nonzero `β`-flow. -/
theorem IsTree.exists_between_isLambdaFlow_of_lt_branchingNumber (hG : G.IsTree) (o : V) {lam : ℝ}
    (hlam : 0 < lam) (hlt : ENNReal.ofReal lam < hG.branchingNumber o) :
    ∃ β : ℝ, lam < β ∧ ENNReal.ofReal β < hG.branchingNumber o ∧
      ∃ f : V → ℝ, hG.IsLambdaFlow o β f ∧ 0 < f o := by
  rw [hG.branchingNumber_def] at hlt
  obtain ⟨lam', hlt'⟩ := lt_iSup_iff.mp hlt; obtain ⟨h1', hlt''⟩ := lt_iSup_iff.mp hlt'
  obtain ⟨⟨f, hf, hpos⟩, hof⟩ := lt_iSup_iff.mp hlt''
  have hlam'pos : 0 < lam' := lt_of_lt_of_le zero_lt_one h1'
  have hlam_lt : lam < lam' := (ENNReal.ofReal_lt_ofReal_iff hlam'pos).mp hof
  refine ⟨(lam + lam') / 2, by linarith,
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hlam'pos).mpr (by linarith))
      (by rw [hG.branchingNumber_def]; exact le_iSup_of_le lam' (le_iSup_of_le h1'
        (le_iSup_of_le ⟨f, hf, hpos⟩ le_rfl))),
    f, hf.mono_le (by linarith) (by linarith), hpos⟩

/-- Below the branching number, a nonzero `lam`-flow exists for every `0 < lam`. -/
theorem IsTree.exists_isLambdaFlow_of_lt_branchingNumber (hG : G.IsTree) (o : V) {lam : ℝ}
    (hlam : 0 < lam) (hlt : ENNReal.ofReal lam < hG.branchingNumber o) :
    ∃ f : V → ℝ, hG.IsLambdaFlow o lam f ∧ 0 < f o :=
  let ⟨_, hβ, _, f, hf, hpos⟩ := hG.exists_between_isLambdaFlow_of_lt_branchingNumber o hlam hlt
  ⟨f, hf.mono_le hlam hβ.le, hpos⟩

/-- Above the branching number, the infimal cutset capacity vanishes. -/
theorem IsTree.iInf_cutset_eq_zero_of_branchingNumber_lt (hG : G.IsTree) (o : V) {lam : ℝ}
    (hlam : 0 < lam) (hgt : hG.branchingNumber o < ENNReal.ofReal lam) :
    ⨅ C : {C : Finset V // hG.IsMinimalCutset o C}, ∑ v ∈ C.1, lam⁻¹ ^ G.dist o v = 0 := by
  have := cutset_nonempty hG o
  have hnonneg : 0 ≤ ⨅ C : {C : Finset V // hG.IsMinimalCutset o C},
      ∑ v ∈ C.1, lam⁻¹ ^ G.dist o v :=
    le_ciInf fun _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hlam.le) _
  by_cases hinf : Infinite V
  · have h1_le : 1 ≤ lam := ((ENNReal.ofReal_lt_ofReal_iff hlam).mp
      (by simpa using lt_of_le_of_lt (hG.one_le_branchingNumber o) hgt)).le
    refine le_antisymm ?_ hnonneg
    by_contra hpos; push Not at hpos
    refine not_lt_of_ge (a := ENNReal.ofReal lam) (b := hG.branchingNumber o) ?_ hgt
    rw [hG.branchingNumber_eq_cutset_iSup]
    exact le_iSup_of_le lam (le_iSup_of_le h1_le (le_iSup_of_le hpos le_rfl))
  · have : Finite V := not_infinite_iff_finite.mp hinf
    have hempty : hG.IsMinimalCutset o ∅ := ⟨fun _ hu ↦ (Finset.notMem_empty _ hu).elim,
      fun r hr ↦ (hG.not_exists_isDownray_of_finite o ⟨r, hr⟩).elim⟩
    exact le_antisymm (by simpa using ciInf_le (cutsetSum_bddBelow hG o hlam.le) ⟨∅, hempty⟩)
      hnonneg

/-- Above the branching number, there exist minimal vertex cutsets with arbitrarily small capacity
sum. -/
theorem IsTree.exists_cutset_sum_lt_of_branchingNumber_lt (hG : G.IsTree) (o : V) {lam ε : ℝ}
    (hlam : 0 < lam) (hgt : hG.branchingNumber o < ENNReal.ofReal lam) (hε : 0 < ε) :
    ∃ C : Finset V, hG.IsMinimalCutset o C ∧ ∑ v ∈ C, lam⁻¹ ^ G.dist o v < ε := by
  have := cutset_nonempty hG o
  obtain ⟨C, hClt⟩ := (ciInf_lt_iff (cutsetSum_bddBelow hG o hlam.le)).mp
    (by rwa [hG.iInf_cutset_eq_zero_of_branchingNumber_lt o hlam hgt])
  exact ⟨C.1, C.2, hClt⟩

end BranchingNumberAPI

private lemma isAncestor_reroot_of_sector (hG : G.IsTree) {o₁ o₂ w₀ x : V}
    (hw₀ : G.dist o₁ o₂ < G.dist o₁ w₀) (hx : hG.IsAncestor o₁ w₀ x) :
    hG.IsAncestor o₂ w₀ x := by
  have hconf : hG.confluent o₁ o₂ w₀ = hG.confluent o₁ o₂ x :=
    hG.confluent_eq_of_forall fun u ↦ by
      rw [hG.isAncestor_confluent_iff]
      refine ⟨fun ⟨huo2, hux⟩ ↦ ⟨huo2, ?_⟩,
        fun ⟨huo2, huw0⟩ ↦ ⟨huo2, hG.isAncestor_trans huw0 hx⟩⟩
      rcases hG.isAncestor_linear_of_isAncestor hux hx with h | h
      · exact h
      · have hle := hG.vertexLength_le_of_isAncestor (hG.isAncestor_trans h huo2)
        rw [vertexLength_def, vertexLength_def] at hle; omega
  have h1 := hG.dist_add_two_mul_dist_confluent o₁ o₂ w₀
  have h2 := hG.dist_add_two_mul_dist_confluent o₁ o₂ x
  have h3 := hG.isAncestor_iff_dist_add_dist_eq.mp hx
  rw [← hconf] at h2; exact hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)

private lemma isChild_reroot_iff_of_sector (hG : G.IsTree) {o₁ o₂ w₀ u v : V}
    (hw₀ : G.dist o₁ o₂ < G.dist o₁ w₀) (hu : hG.IsAncestor o₁ w₀ u) :
    hG.IsChild o₂ u v ↔ hG.IsChild o₁ u v := by
  have hfwd : ∀ {a b : V}, hG.IsAncestor o₁ w₀ a → hG.IsChild o₁ a b → hG.IsChild o₂ a b := by
    intro a b ha hab
    have hb := hG.isAncestor_trans ha hab.isAncestor
    have hda1 := hG.isAncestor_iff_dist_add_dist_eq.mp ha
    have hdb1 := hG.isAncestor_iff_dist_add_dist_eq.mp hb
    have hda2 := hG.isAncestor_iff_dist_add_dist_eq.mp (isAncestor_reroot_of_sector hG hw₀ ha)
    have hdb2 := hG.isAncestor_iff_dist_add_dist_eq.mp (isAncestor_reroot_of_sector hG hw₀ hb)
    have hstep := (hG.isChild_iff_adj_and_dist_eq.mp hab).2
    exact hG.isChild_iff_adj_and_dist_eq.mpr ⟨hab.adj, by omega⟩
  refine ⟨fun h2 ↦ ?_, hfwd hu⟩
  rcases (hG.adj_iff_isChild_or_isChild (o := o₁)).mp h2.adj with h1 | h1rev
  · exact h1
  · exfalso
    by_cases huw : u = w₀
    · subst huw
      have hwne : u ≠ o₁ := fun h ↦ by rw [h, dist_self] at hw₀; omega
      have hconf : hG.confluent o₁ o₂ v = hG.confluent o₁ o₂ u :=
        hG.confluent_eq_of_forall fun z ↦ by
          rw [hG.isAncestor_confluent_iff]
          refine ⟨fun ⟨hzo2, hzu⟩ ↦ ⟨hzo2, ?_⟩,
            fun ⟨hzo2, hzv⟩ ↦ ⟨hzo2, hG.isAncestor_trans hzv h1rev.isAncestor⟩⟩
          rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hwne).mp hzu with rfl | hzp
          · have hle := hG.vertexLength_le_of_isAncestor hzo2
            rw [vertexLength_def, vertexLength_def] at hle; omega
          · rwa [hG.isAncestor_treeParent_of_isChild h1rev] at hzp
      have h1d := hG.dist_add_two_mul_dist_confluent o₁ o₂ u
      have h2d := hG.dist_add_two_mul_dist_confluent o₁ o₂ v
      have h3d := (hG.isChild_iff_adj_and_dist_eq.mp h1rev).2
      have h4d := (hG.isChild_iff_adj_and_dist_eq.mp h2).2
      rw [hconf] at h2d; omega
    · have hv_anc : hG.IsAncestor o₁ w₀ v := by
        have hune : u ≠ o₁ := fun h ↦ by
          have hle := hG.vertexLength_le_of_isAncestor (h ▸ hu)
          rw [vertexLength_def, vertexLength_def, dist_self] at hle; omega
        rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hune).mp hu with hEq | hp
        · exact (huw hEq.symm).elim
        · rwa [hG.isAncestor_treeParent_of_isChild h1rev] at hp
      have h1len := h2.vertexLength_eq; have h2len := (hfwd hv_anc h1rev).vertexLength_eq; omega

private lemma exists_isLambdaFlow_reroot (hG : G.IsTree) [G.LocallyFinite] {o₁ o₂ : V}
    {lam : ℝ} (hlam : 1 ≤ lam) {f : V → ℝ} (hf : hG.IsLambdaFlow o₁ lam f) (hpos : 0 < f o₁) :
    ∃ g : V → ℝ, hG.IsLambdaFlow o₂ lam g ∧ 0 < g o₂ := by
  classical
  let M := G.dist o₁ o₂
  have hsum_pos : 0 < ∑ w ∈ hG.levelFinset o₁ (M + 1), f w := by
    rwa [hf.sum_levelFinset_eq_root (M + 1)]
  obtain ⟨w₀, hw₀_mem, hw₀_pos⟩ : ∃ w₀ ∈ hG.levelFinset o₁ (M + 1), 0 < f w₀ := by
    by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
  have hw₀_dist : G.dist o₁ w₀ = M + 1 := hG.mem_levelFinset_iff.mp hw₀_mem
  have hw₀_gt : G.dist o₁ o₂ < G.dist o₁ w₀ := by omega
  have hinv_le : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hlam)
  let c : ℝ := lam⁻¹ ^ M; have hc_pos : 0 < c := pow_pos hinv_pos M
  let g : V → ℝ := fun v ↦
    if hG.IsAncestor o₁ w₀ v then c * f v else if hG.IsAncestor o₂ v w₀ then c * f w₀ else 0
  have hcap_le : ∀ {x y : V}, G.dist o₂ x ≤ M + G.dist o₁ y → c * f y ≤ lam⁻¹ ^ G.dist o₂ x :=
    fun {x y} hdist ↦ calc c * f y ≤ lam⁻¹ ^ M * lam⁻¹ ^ G.dist o₁ y :=
        mul_le_mul_of_nonneg_left (hf.le_inv_pow y) hc_pos.le
      _ = lam⁻¹ ^ (M + G.dist o₁ y) := (pow_add _ _ _).symm
      _ ≤ lam⁻¹ ^ G.dist o₂ x := pow_le_pow_of_le_one hinv_pos.le hinv_le hdist
  have hg_flow : hG.IsLambdaFlow o₂ lam g := fun v ↦ by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [g]; split_ifs
      · exact mul_nonneg hc_pos.le (hf.nonneg v)
      · exact mul_nonneg hc_pos.le (hf.nonneg w₀)
      · exact le_rfl
    · by_cases hv1 : hG.IsAncestor o₁ w₀ v
      · have hch_eq : hG.childrenFinset o₂ v = hG.childrenFinset o₁ v := by
          ext u; simp only [hG.mem_childrenFinset_iff]
          exact isChild_reroot_iff_of_sector hG hw₀_gt hv1
        rw [hch_eq]
        have hterm : ∀ u ∈ hG.childrenFinset o₁ v, g u = c * f u := fun u hu ↦ by
          have hu1 := hG.isAncestor_trans hv1 (hG.mem_childrenFinset_iff.mp hu).isAncestor
          simp only [g, hu1, ↓reduceIte]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hf.sum_children v]
        simp only [g, hv1, ↓reduceIte]
      · have hchild_eq_w0 : ∀ {u : V}, hG.IsChild o₂ v u → hG.IsAncestor o₁ w₀ u → u = w₀ := by
          intro u hvu hu1
          have hw0u := isAncestor_reroot_of_sector hG hw₀_gt hu1
          rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hvu.ne_root).mp hw0u with
            hEq | hpar
          · exact hEq.symm
          · rw [hG.isAncestor_treeParent_of_isChild hvu] at hpar
            have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp hpar
            have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp hw0u
            have h3 := hG.isAncestor_iff_dist_add_dist_eq.mp hu1
            have h4 := (hG.isChild_iff_adj_and_dist_eq.mp hvu).2
            have hvu1 : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hvu.adj
            have htri1 : G.dist o₁ u ≤ G.dist o₁ v + G.dist v u := hG.connected.dist_triangle
            have htri2 : G.dist o₁ v ≤ G.dist o₁ w₀ + G.dist w₀ v := hG.connected.dist_triangle
            exact (hv1 (hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega))).elim
        by_cases hv2 : hG.IsAncestor o₂ v w₀
        · have hvne : v ≠ w₀ := fun h ↦ hv1 (h ▸ hG.isAncestor_refl o₁ w₀)
          obtain ⟨u₀, ⟨hvu₀, hu₀w₀⟩, hu₀_uniq⟩ :=
            (hG.mem_sector_ne_iff_existsUnique_child (o := o₂) (u := v) (v := w₀)).mp
              ⟨hv2, hvne.symm⟩
          have hgu₀ : g u₀ = c * f w₀ := by
            by_cases hu01 : hG.IsAncestor o₁ w₀ u₀
            · rw [hchild_eq_w0 hvu₀ hu01]; simp only [g, hG.isAncestor_refl, ↓reduceIte]
            · simp only [g, hu01, show hG.IsAncestor o₂ u₀ w₀ from hu₀w₀, ↓reduceIte]
          have hother : ∀ u ∈ hG.childrenFinset o₂ v, u ≠ u₀ → g u = 0 := fun u hu hne ↦ by
            have hvu : hG.IsChild o₂ v u := hG.mem_childrenFinset_iff.mp hu
            have hnot2 : ¬ hG.IsAncestor o₂ u w₀ := fun h ↦ hne (hu₀_uniq u ⟨hvu, h⟩)
            have hnot1 : ¬ hG.IsAncestor o₁ w₀ u := fun hu1 ↦
              hnot2 (hchild_eq_w0 hvu hu1 ▸ hG.isAncestor_refl o₂ w₀)
            simp only [g, hnot1, hnot2, ↓reduceIte]
          have hmem : u₀ ∈ hG.childrenFinset o₂ v := hG.mem_childrenFinset_iff.mpr hvu₀
          rw [Finset.sum_eq_single u₀ hother (fun h ↦ (h hmem).elim), hgu₀]
          simp only [g, hv1, hv2, ↓reduceIte]
        · have hzero : ∀ u ∈ hG.childrenFinset o₂ v, g u = 0 := fun u hu ↦ by
            have hvu : hG.IsChild o₂ v u := hG.mem_childrenFinset_iff.mp hu
            have hnot2 : ¬ hG.IsAncestor o₂ u w₀ :=
              fun h ↦ hv2 (hG.isAncestor_trans hvu.isAncestor h)
            have hnot1 : ¬ hG.IsAncestor o₁ w₀ u := fun hu1 ↦
              hv2 (hchild_eq_w0 hvu hu1 ▸ hvu.isAncestor)
            simp only [g, hnot1, hnot2, ↓reduceIte]
          rw [Finset.sum_eq_zero hzero]; simp only [g, hv1, hv2, ↓reduceIte]
    · dsimp only [g]; split_ifs with hv1 hv2
      · refine hcap_le ?_
        have := hG.connected.dist_triangle (u := o₂) (v := o₁) (w := v)
        rwa [dist_comm (u := o₂) (v := o₁)] at this
      · refine hcap_le ?_
        have h1 := hG.vertexLength_le_of_isAncestor hv2
        have h2 := hG.connected.dist_triangle (u := o₂) (v := o₁) (w := w₀)
        rw [vertexLength_def, vertexLength_def] at h1
        rw [dist_comm (u := o₂) (v := o₁)] at h2; exact h1.trans h2
      · exact pow_nonneg hinv_pos.le _
  have ho2_not1 : ¬ hG.IsAncestor o₁ w₀ o₂ := fun h ↦ by
    have hle := hG.vertexLength_le_of_isAncestor h; rw [vertexLength_def, vertexLength_def] at hle
    omega
  refine ⟨g, hg_flow, ?_⟩
  simp only [g, ho2_not1, ↓reduceIte, hG.isAncestor_root o₂ w₀]; exact mul_pos hc_pos hw₀_pos

/-- **Root-independence of the branching number**: on any locally finite tree `G`, the branching
number `hG.branchingNumber o` does not depend on the choice of root `o`. -/
theorem IsTree.branchingNumber_eq_of_root (hG : G.IsTree) [G.LocallyFinite] (o₁ o₂ : V) :
    hG.branchingNumber o₁ = hG.branchingNumber o₂ := by
  have hle : ∀ a b : V, hG.branchingNumber a ≤ hG.branchingNumber b := fun a b ↦ by
    rw [hG.branchingNumber_def, hG.branchingNumber_def]
    refine iSup_le fun lam ↦ iSup_le fun hlam ↦ iSup_le fun ⟨f, hf, hpos⟩ ↦
      le_iSup_of_le lam (le_iSup_of_le hlam
        (le_iSup_of_le (exists_isLambdaFlow_reroot hG hlam hf hpos) le_rfl))
  exact le_antisymm (hle o₁ o₂) (hle o₂ o₁)

end BranchingNumber

/-! ### Concrete Computations and Nontrivial Witnesses -/

section ConcreteWitnesses

/-- Negative witness: the empty finset is never a minimal vertex cutset in an infinite locally
finite rooted tree. -/
theorem not_isMinimalCutset_empty {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] [Infinite V] (o : V) : ¬ hG.IsMinimalCutset o ∅ := fun h ↦
  Finset.not_nonempty_empty h.nonempty_of_infinite

/-- Negative witness on `[Nontrivial ℕ]`: `{0, 1}` is not a minimal vertex cutset of
`(natLineGraph, 0)` because `0` is a proper ancestor of `1`. -/
theorem not_isMinimalCutset_pair_natLineGraph : ¬ isTree_natLineGraph.IsMinimalCutset 0 {0, 1} :=
  fun h ↦ by
    have h01 := h.1 0 (by simp) 1 (by simp) (isTree_natLineGraph.isAncestor_root 0 1)
    norm_num at h01

private lemma levelFinset_natLineGraph (n : ℕ) : isTree_natLineGraph.levelFinset 0 n = {n} := by
  ext v; simp [isTree_natLineGraph.mem_levelFinset_iff, dist_natLineGraph_zero]

private lemma childrenFinset_natLineGraph (n : ℕ) :
    isTree_natLineGraph.childrenFinset 0 n = {n + 1} := by
  ext v
  rw [isTree_natLineGraph.mem_childrenFinset_iff, isTree_natLineGraph.isChild_iff_adj_and_dist_eq,
    natLineGraph_adj, dist_natLineGraph_zero, dist_natLineGraph_zero, Finset.mem_singleton]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  subst h; rw [show ((n : ℤ) - ((n + 1 : ℕ) : ℤ)) = -1 by push_cast; ring]; norm_num

/-- Positive witness on `[Nontrivial ℕ]`: constant `1` is a `1`-flow on `(natLineGraph, 0)`. -/
theorem isLambdaFlow_natLineGraph_const_one :
    isTree_natLineGraph.IsLambdaFlow 0 1 (fun _ ↦ 1) := fun _ ↦ by
  simp [childrenFinset_natLineGraph]

/-- Negative witness on `[Nontrivial ℕ]`: constant `2` violates the root capacity bound. -/
theorem not_isLambdaFlow_natLineGraph_const_two :
    ¬ isTree_natLineGraph.IsLambdaFlow 0 1 (fun _ ↦ 2) := fun h ↦ by
  have h0 := h.le_inv_pow 0; norm_num at h0

/-- Negative witness on `[Nontrivial ℕ]`: the root indicator violates flow conservation at `0`. -/
theorem not_isLambdaFlow_natLineGraph_root_only :
    ¬ isTree_natLineGraph.IsLambdaFlow 0 1 (fun n ↦ if n = 0 then 1 else 0) := fun h ↦ by
  have h0 := h.sum_children 0; simp [childrenFinset_natLineGraph] at h0

/-- Exact branching number of `SimpleGraph.natLineGraph`: `branchingNumber = 1`. -/
theorem branchingNumber_natLineGraph : isTree_natLineGraph.branchingNumber 0 = 1 := by
  refine le_antisymm ?_ (isTree_natLineGraph.one_le_branchingNumber 0)
  rw [isTree_natLineGraph.branchingNumber_def]
  refine iSup_le fun lam ↦ iSup_le fun hlam ↦ iSup_le fun ⟨f, hf, hpos⟩ ↦ ?_
  have hlam_le : lam ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hbound : ∀ n : ℕ, f 0 ≤ lam⁻¹ ^ n := fun n ↦ by
      simpa [levelFinset_natLineGraph, dist_natLineGraph_zero] using
        hf.root_le_sum_cutset (isTree_natLineGraph.isMinimalCutset_levelFinset 0 n)
    have htend : Filter.Tendsto (fun n : ℕ ↦ lam⁻¹ ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
        (inv_lt_one_of_one_lt₀ hgt)
    linarith [ge_of_tendsto' htend hbound]
  simpa using ENNReal.ofReal_le_ofReal hlam_le

end ConcreteWitnesses

end SimpleGraph
