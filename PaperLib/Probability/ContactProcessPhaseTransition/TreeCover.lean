module

public import PaperLib.Probability.ContactProcessPhaseTransition.DiscreteContact
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree

/-!
# Regular-Tree Balls, Automorphisms, Universal-Covering Coupling, and Depth Weights

This module develops finite-radius regular-tree geometry and its interaction with the
discrete-time contact process:

1. **Finite-radius tree balls**: `ProbabilityTheory.treeBall`, `ProbabilityTheory.treeBallGraph`,
   `ProbabilityTheory.treeBallRoot`, and identification with `finiteSubgraphSurv`.
2. **Vertex-transitivity of `SimpleGraph.regularTreeBranchGraph k`**: explicit adjacent-swap
   automorphism `ProbabilityTheory.treeSwapAdjIso` and
   `ProbabilityTheory.exists_regularTreeBranchGraph_iso_base`.
3. **Shift and radius invariance**: `ProbabilityTheory.treeDiscreteMass` and
   `ProbabilityTheory.sum_hasDiscretePath_treeBall_shift`.
4. **Universal-covering-tree coupling**: lifting any finite graph of maximum degree at most
   `k + 1` onto `regularTreeBranchGraph k` to obtain
   `ProbabilityTheory.discreteOp_iter_infectedMassObs_le_treeDiscreteMass`.
5. **Exponential depth weights**: `ProbabilityTheory.expDepthObs`,
   `ProbabilityTheory.discreteOp_iter_expDepthObs_le`, `ProbabilityTheory.treeDiscreteMass_le_pow`,
   and `ProbabilityTheory.sum_depth_eq_le_exp_neg`.

## Main declarations

* `ProbabilityTheory.treeBall`, `ProbabilityTheory.treeBallGraph`,
  `ProbabilityTheory.treeBallRoot`,
  `ProbabilityTheory.contactSemigroup_treeBallGraph_eq_finiteSubgraphSurv`.
* `ProbabilityTheory.treeSwapAdj`, `ProbabilityTheory.treeSwapAdjIso`,
  `ProbabilityTheory.exists_regularTreeBranchGraph_iso_base`.
* `ProbabilityTheory.treeDiscreteMass`, `ProbabilityTheory.sum_hasDiscretePath_treeBall_shift`,
  `ProbabilityTheory.treeDiscreteMass_zero_eq`.
* `ProbabilityTheory.discreteOp_iter_infectedMassObs_le_treeDiscreteMass`.
* `ProbabilityTheory.expDepthObs`, `ProbabilityTheory.discreteOp_iter_expDepthObs_le`,
  `ProbabilityTheory.treeDiscreteMass_le_pow`, `ProbabilityTheory.sum_depth_eq_le_exp_neg`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph

namespace ProbabilityTheory

/-! ### Finite-radius regular-tree balls -/

section TreeBalls

/-- Adjacent vertices in `regularTreeBranchGraph k` differ in depth by `1`. -/
theorem depth_sub_one_or_add_one_of_adj {k : ℕ} {u v : RegularTreeBranch k}
    (h : (regularTreeBranchGraph k).Adj u v) :
    v.depth = u.depth + 1 ∨ u.depth = v.depth + 1 := by
  rcases regularTreeBranchGraph_adj.mp h with hv | hu
  · exact Or.inl (RegularTreeBranch.depth_of_parent_eq_some hv)
  · exact Or.inr (RegularTreeBranch.depth_of_parent_eq_some hu)

/-- Adjacent vertices in `regularTreeBranchGraph k` satisfy `v.depth ≤ u.depth + 1`. -/
theorem depth_le_add_one_of_adj {k : ℕ} {u v : RegularTreeBranch k}
    (h : (regularTreeBranchGraph k).Adj u v) : v.depth ≤ u.depth + 1 := by
  rcases depth_sub_one_or_add_one_of_adj h with h1 | h2 <;> omega

/-- The finite ball of graph radius `R` around `base` in `RegularTreeBranch k`. -/
def treeBall (k : ℕ) : ℕ → Finset (RegularTreeBranch k)
  | 0 => {.base}
  | R + 1 => treeBall k R ∪ (treeBall k R).biUnion regularTreeBranchNeighbors

/-- Membership in `treeBall k R` is equivalent to `v.depth ≤ R`. -/
@[simp]
theorem mem_treeBall {k R : ℕ} {v : RegularTreeBranch k} :
    v ∈ treeBall k R ↔ v.depth ≤ R := by
  induction R generalizing v with
  | zero =>
    cases v <;> simp [treeBall]
  | succ R ih =>
    simp only [treeBall, Finset.mem_union, Finset.mem_biUnion, ih, mem_regularTreeBranchNeighbors]
    constructor
    · rintro (h | ⟨u, hu, hadj⟩)
      · omega
      · have := depth_le_add_one_of_adj hadj; omega
    · intro hv
      by_cases hR : v.depth ≤ R
      · exact Or.inl hR
      · refine Or.inr ?_
        cases v with
        | base => simp at hR
        | branch j l =>
          cases l with
          | nil =>
            exact ⟨.base, by simp, regularTreeBranchGraph_adj.mpr (Or.inl rfl)⟩
          | cons c r =>
            simp only [RegularTreeBranch.depth_branch, List.length_cons] at hv hR
            refine ⟨.branch j r, by simp; omega, regularTreeBranchGraph_adj.mpr (Or.inl rfl)⟩

/-- Induced graph structure on `treeBall k R` as a finite simple graph. -/
def treeBallGraph (k R : ℕ) : SimpleGraph ↥(treeBall k R) :=
  (regularTreeBranchGraph k).comap Subtype.val

/-- Decidable adjacency instance for `treeBallGraph k R`. -/
instance instDecidableRelTreeBallGraphAdj (k R : ℕ) : DecidableRel (treeBallGraph k R).Adj :=
  fun u v ↦ instDecidableRelRegularTreeBranchGraphAdj k u.1 v.1

/-- Adjacency in `treeBallGraph k R` agrees with adjacency in `regularTreeBranchGraph k`. -/
@[simp]
theorem treeBallGraph_adj {k R : ℕ} {u v : ↥(treeBall k R)} :
    (treeBallGraph k R).Adj u v ↔ (regularTreeBranchGraph k).Adj u.1 v.1 := Iff.rfl

/-- Canonical root vertex `.base` inside `treeBall k R`. -/
def treeBallRoot (k R : ℕ) : ↥(treeBall k R) :=
  ⟨.base, mem_treeBall.mpr (by simp)⟩

/-- Value of `treeBallRoot k R` is `RegularTreeBranch.base`. -/
@[simp]
theorem treeBallRoot_val (k R : ℕ) : (treeBallRoot k R).1 = .base := rfl

/-- Every vertex of `treeBallGraph k R` has at most `k + 1` neighbors in `treeBallGraph k R`. -/
theorem card_adj_treeBallGraph_le (k R : ℕ) (u : ↥(treeBall k R)) :
    (Finset.univ.filter fun v : ↥(treeBall k R) ↦ (treeBallGraph k R).Adj u v).card ≤
      k + 1 := by
  have himg :
      ((Finset.univ.filter fun v : ↥(treeBall k R) ↦ (treeBallGraph k R).Adj u v).image
        Subtype.val) ⊆ regularTreeBranchNeighbors u.1 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    exact mem_regularTreeBranchNeighbors.mpr (Finset.mem_filter.mp hv).2
  calc (Finset.univ.filter fun v : ↥(treeBall k R) ↦ (treeBallGraph k R).Adj u v).card
      = ((Finset.univ.filter fun v : ↥(treeBall k R) ↦ (treeBallGraph k R).Adj u v).image
          Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (regularTreeBranchNeighbors u.1).card := Finset.card_le_card himg
    _ = k + 1 := card_regularTreeBranchNeighbors u.1

/-- Contact semigroup survival on `treeBallGraph k R` from `{treeBallRoot k R}` coincides with
`finiteSubgraphSurv` on `(regularTreeBranchGraph k)` over `treeBall k R`. -/
theorem contactSemigroup_treeBallGraph_eq_finiteSubgraphSurv (k R : ℕ) (rate t : ℝ) :
    contactSemigroup (treeBallGraph k R) rate t contactSurvObs {treeBallRoot k R} =
      finiteSubgraphSurv (regularTreeBranchGraph k) rate t (treeBall k R) {.base} := by
  let S : Set (RegularTreeBranch k) := (treeBall k R : Set (RegularTreeBranch k))
  let : Fintype ↥S := (treeBall k R).fintypeCoeSort
  let e : treeBallGraph k R ≃g (regularTreeBranchGraph k).induce S :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1, Finset.mem_coe.mpr x.2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_coe.mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hsurv (η : Finset ↥(treeBall k R)) :
      contactSurvObs (η.map e.toEquiv.toEmbedding) = contactSurvObs η := by
    by_cases h : η.Nonempty
    · rw [contactSurvObs_of_nonempty h.map, contactSurvObs_of_nonempty h]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hmap : ({treeBallRoot k R} : Finset ↥(treeBall k R)).map e.toEquiv.toEmbedding =
      restrictFinset S {RegularTreeBranch.base} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_singleton, Equiv.toEmbedding_apply,
      mem_restrictFinset, Subtype.ext_iff, treeBallRoot_val, e]
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨treeBallRoot k R, rfl, hx.symm⟩⟩
  rw [finiteSubgraphSurv_def, ← hmap, ← e.contactSemigroup_eq]
  exact congrFun (congrArg (contactSemigroup (treeBallGraph k R) rate t)
    (funext fun η ↦ (hsurv η).symm)) {treeBallRoot k R}

/-- In `RegularTreeBranch 0`, every vertex has depth at most `1`. -/
theorem depth_regularTreeBranch_zero_le_one (v : RegularTreeBranch 0) : v.depth ≤ 1 := by
  cases v with
  | base => simp
  | branch _ l =>
    cases l with
    | nil => simp
    | cons c _ => exact Fin.elim0 c

end TreeBalls

/-! ### Vertex-transitivity of `regularTreeBranchGraph k` -/

section TreeAutomorphisms

/-- Insert a `Fin k` index around `j₀ : Fin (k + 1)` to produce a distinct index in
`Fin (k + 1)`. -/
def finInsert {k : ℕ} (j₀ : Fin (k + 1)) (c : Fin k) : Fin (k + 1) :=
  if c.val < j₀.val then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩

/-- Inverse of `finInsert j₀` on indices `j ≠ j₀`. -/
def finRemove {k : ℕ} (j₀ j : Fin (k + 1)) (h : j ≠ j₀) : Fin k :=
  if hlt : j.val < j₀.val then ⟨j.val, by have := j₀.isLt; omega⟩
  else ⟨j.val - 1, by have := j.isLt; have := Fin.val_ne_of_ne h; omega⟩

private theorem finInsert_ne {k : ℕ} (j₀ : Fin (k + 1)) (c : Fin k) :
    finInsert j₀ c ≠ j₀ := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hlt : c.val < j₀.val
  · simp only [finInsert, hlt, ↓reduceIte] at hv; omega
  · simp only [finInsert, hlt, ↓reduceIte] at hv; omega

private theorem finRemove_finInsert {k : ℕ} (j₀ : Fin (k + 1)) (c : Fin k) :
    finRemove j₀ (finInsert j₀ c) (finInsert_ne j₀ c) = c := by
  ext
  by_cases hlt : c.val < j₀.val
  · simp only [finInsert, hlt, ↓reduceIte, finRemove, ↓reduceDIte]
  · have hnot : ¬ c.val + 1 < j₀.val := by omega
    simp only [finInsert, hlt, ↓reduceIte, finRemove, hnot, ↓reduceDIte]
    omega

private theorem finInsert_finRemove {k : ℕ} (j₀ j : Fin (k + 1)) (h : j ≠ j₀) :
    finInsert j₀ (finRemove j₀ j h) = j := by
  ext
  have hne := Fin.val_ne_of_ne h
  by_cases hlt : j.val < j₀.val
  · simp only [finRemove, hlt, ↓reduceDIte, finInsert, ↓reduceIte]
  · have hnot : ¬ j.val - 1 < j₀.val := by omega
    simp only [finRemove, hlt, ↓reduceDIte, finInsert, hnot, ↓reduceIte]
    omega

/-- Explicit graph involution on `RegularTreeBranch k` swapping `.base` with `.branch j₀ []`. -/
def treeSwapAdj {k : ℕ} (j₀ : Fin (k + 1)) : RegularTreeBranch k → RegularTreeBranch k
  | .base => .branch j₀ []
  | .branch j l =>
    if hj : j = j₀ then
      match l.reverse with
      | [] => .base
      | c :: r => .branch (finInsert j₀ c) r.reverse
    else
      .branch j₀ (l ++ [finRemove j₀ j hj])

/-- Definitional pattern-match unfolding of `treeSwapAdj`. -/
theorem treeSwapAdj_def {k : ℕ} (j₀ : Fin (k + 1)) (v : RegularTreeBranch k) :
    treeSwapAdj j₀ v = match v with
      | .base => .branch j₀ []
      | .branch j l =>
        if hj : j = j₀ then
          match l.reverse with
          | [] => .base
          | c :: r => .branch (finInsert j₀ c) r.reverse
        else
          .branch j₀ (l ++ [finRemove j₀ j hj]) := by
  cases v <;> rfl

/-- `treeSwapAdj j₀` maps `.base` to `.branch j₀ []`. -/
@[simp]
theorem treeSwapAdj_base {k : ℕ} (j₀ : Fin (k + 1)) :
    treeSwapAdj j₀ .base = .branch j₀ [] := rfl

/-- `treeSwapAdj j₀` is an involution on `RegularTreeBranch k`. -/
theorem treeSwapAdj_involutive {k : ℕ} (j₀ : Fin (k + 1)) :
    Function.Involutive (treeSwapAdj j₀) := by
  intro v
  cases v with
  | base =>
    simp [treeSwapAdj]
  | branch j l =>
    by_cases hj : j = j₀
    · subst hj
      simp only [treeSwapAdj, ↓reduceDIte]
      cases hrev : l.reverse with
      | nil =>
        have hl : l = [] := List.reverse_eq_nil_iff.mp hrev
        subst hl; rfl
      | cons c r =>
        have hl : r.reverse ++ [c] = l := by
          have := congrArg List.reverse hrev
          simpa using this.symm
        simp only [finInsert_ne, ↓reduceDIte, finRemove_finInsert, hl]
    · simp only [treeSwapAdj, hj, ↓reduceDIte, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse,
        finInsert_finRemove]

private theorem treeSwapAdj_adj_of_parent {k : ℕ} (j₀ : Fin (k + 1))
    {u v : RegularTreeBranch k} (h : v.parent = some u) :
    (regularTreeBranchGraph k).Adj (treeSwapAdj j₀ u) (treeSwapAdj j₀ v) := by
  cases v with
  | base => simp at h
  | branch j l =>
    cases l with
    | nil =>
      simp only [RegularTreeBranch.parent_branch_nil, Option.some.injEq] at h
      subst h
      by_cases hj : j = j₀
      · subst hj
        simp [treeSwapAdj]
      · simp [treeSwapAdj, hj]
    | cons c₀ l =>
      simp only [RegularTreeBranch.parent_branch_cons, Option.some.injEq] at h
      subst h
      by_cases hj : j = j₀
      · subst hj
        simp only [treeSwapAdj, ↓reduceDIte, List.reverse_cons]
        cases hrev : l.reverse with
        | nil =>
          simp
        | cons c r =>
          simp only [List.cons_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, regularTreeBranchGraph_adj, RegularTreeBranch.parent_branch_cons,
            true_or]
      · simp only [treeSwapAdj, hj, ↓reduceDIte, List.cons_append, regularTreeBranchGraph_adj,
          RegularTreeBranch.parent_branch_cons, true_or]

/-- Graph automorphism of `regularTreeBranchGraph k` swapping `.base` and `.branch j₀ []`. -/
def treeSwapAdjIso {k : ℕ} (j₀ : Fin (k + 1)) :
    regularTreeBranchGraph k ≃g regularTreeBranchGraph k where
  toEquiv := (treeSwapAdj_involutive j₀).toPerm
  map_rel_iff' {u v} := by
    have hfwd : ∀ {a b}, (regularTreeBranchGraph k).Adj a b →
        (regularTreeBranchGraph k).Adj (treeSwapAdj j₀ a) (treeSwapAdj j₀ b) := by
      intro a b hab
      rcases regularTreeBranchGraph_adj.mp hab with hb | ha
      · exact treeSwapAdj_adj_of_parent j₀ hb
      · exact (treeSwapAdj_adj_of_parent j₀ ha).symm
    constructor
    · intro h
      have h2 := hfwd h
      simpa only [Function.Involutive.coe_toPerm, treeSwapAdj_involutive j₀ _] using h2
    · intro h
      exact hfwd h

/-- Evaluation of `treeSwapAdjIso j₀` agrees with `treeSwapAdj j₀`. -/
@[simp]
theorem treeSwapAdjIso_apply {k : ℕ} (j₀ : Fin (k + 1)) (v : RegularTreeBranch k) :
    treeSwapAdjIso j₀ v = treeSwapAdj j₀ v := rfl

/-- Any automorphism of `regularTreeBranchGraph k` increases depth by at most `(φ .base).depth`. -/
theorem depth_iso_le {k : ℕ} (φ : regularTreeBranchGraph k ≃g regularTreeBranchGraph k)
    (v : RegularTreeBranch k) : (φ v).depth ≤ (φ .base).depth + v.depth := by
  cases v with
  | base => simp
  | branch j l =>
    induction l with
    | nil =>
      have hadj : (regularTreeBranchGraph k).Adj (φ .base) (φ (.branch j [])) :=
        φ.map_rel_iff.mpr (regularTreeBranchGraph_adj.mpr (Or.inl rfl))
      have hd := depth_le_add_one_of_adj hadj
      simpa using hd
    | cons c r ih =>
      have hadj : (regularTreeBranchGraph k).Adj (φ (.branch j r)) (φ (.branch j (c :: r))) :=
        φ.map_rel_iff.mpr (regularTreeBranchGraph_adj.mpr (Or.inl rfl))
      have hd := depth_le_add_one_of_adj hadj
      simp only [RegularTreeBranch.depth_branch, List.length_cons] at ih ⊢
      omega

/-- Vertex-transitivity of `regularTreeBranchGraph k`: for every vertex `v`, there is an
automorphism mapping `.base` to `v`. -/
theorem exists_regularTreeBranchGraph_iso_base (k : ℕ) (v : RegularTreeBranch k) :
    ∃ φ : regularTreeBranchGraph k ≃g regularTreeBranchGraph k, φ .base = v := by
  suffices h : ∀ n (v : RegularTreeBranch k), v.depth = n →
      ∃ φ : regularTreeBranchGraph k ≃g regularTreeBranchGraph k, φ .base = v from
    h v.depth v rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    cases v with
    | base => exact ⟨SimpleGraph.Iso.refl, rfl⟩
    | branch _ _ => simp at hv
  | succ n ih =>
    intro v hv
    cases v with
    | base => simp at hv
    | branch j l =>
      obtain ⟨u, hpar⟩ : ∃ u, (RegularTreeBranch.branch j l).parent = some u := by
        cases l with
        | nil => exact ⟨.base, rfl⟩
        | cons _ r => exact ⟨.branch j r, rfl⟩
      have hu_depth : u.depth = n := by
        have := RegularTreeBranch.depth_of_parent_eq_some hpar
        omega
      obtain ⟨ψ, hψ⟩ := ih u hu_depth
      have hadj : (regularTreeBranchGraph k).Adj u (.branch j l) :=
        regularTreeBranchGraph_adj.mpr (Or.inl hpar)
      have hadj' : (regularTreeBranchGraph k).Adj .base (ψ.symm (.branch j l)) := by
        rw [← ψ.map_rel_iff, hψ, ψ.apply_symm_apply]
        exact hadj
      have hmem : ψ.symm (.branch j l) ∈ regularTreeBranchNeighbors .base :=
        mem_regularTreeBranchNeighbors.mpr hadj'
      rw [regularTreeBranchNeighbors_def] at hmem
      rcases Finset.mem_image.mp hmem with ⟨j₀, -, hj₀⟩
      refine ⟨(treeSwapAdjIso j₀).trans ψ, ?_⟩
      change ψ (treeSwapAdjIso j₀ .base) = .branch j l
      rw [treeSwapAdjIso_apply, treeSwapAdj_base, hj₀, ψ.apply_symm_apply]

end TreeAutomorphisms

/-! ### Expected tree mass and shift/radius invariance -/

section TreeMassInvariance

/-- Expected infected mass at discrete time `j` starting from the root of `treeBallGraph k j`. -/
def treeDiscreteMass (k : ℕ) (p q : ℝ) (j : ℕ) : ℝ :=
  ((discreteOp (treeBallGraph k j) p q)^[j] infectedMassObs) {treeBallRoot k j}

/-- Definitional formula for `treeDiscreteMass`. -/
theorem treeDiscreteMass_def (k : ℕ) (p q : ℝ) (j : ℕ) :
    treeDiscreteMass k p q j =
      ((discreteOp (treeBallGraph k j) p q)^[j] infectedMassObs) {treeBallRoot k j} := rfl

/-- At `j = 0`, `treeDiscreteMass k p q 0 = 1`. -/
@[simp]
theorem treeDiscreteMass_zero (k : ℕ) (p q : ℝ) : treeDiscreteMass k p q 0 = 1 := by
  rw [treeDiscreteMass_def]
  simp [infectedMassObs_apply]

/-- Nonnegativity of `treeDiscreteMass` for `p, q ∈ [0, 1]`. -/
theorem treeDiscreteMass_nonneg (k : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : ℕ) :
    0 ≤ treeDiscreteMass k p q j := by
  rw [treeDiscreteMass_def, discreteOp_iter_infectedMassObs_singleton]
  exact Finset.sum_nonneg fun _ _ ↦ bernProb_nonneg (stParam_mem_Icc _ _ hp0 hp1 hq0 hq1) _

/-- Shift and radius invariance: for any vertex `u` of `treeBall k R` with
`u.1.depth + (t₁ - t₀) ≤ R` and `t₀ ≤ t₁ ≤ K`, the expected number of vertices
reachable at time `t₁` from `(t₀, u)` in `treeBallGraph k R` equals
`treeDiscreteMass k p q (t₁ - t₀)`. -/
theorem sum_hasDiscretePath_treeBall_shift (k R K t₀ t₁ : ℕ)
    (ht01 : t₀ ≤ t₁) (ht1K : t₁ ≤ K) (p q : ℝ)
    (u : ↥(treeBall k R)) (hu : u.1.depth + (t₁ - t₀) ≤ R) :
    ∑ y : ↥(treeBall k R),
      bernProb (stParam (treeBallGraph k R) K p q)
        (fun ω ↦ HasDiscretePath (treeBallGraph k R) ω t₀ u t₁ y) =
      treeDiscreteMass k p q (t₁ - t₀) := by
  classical
  let j : ℕ := t₁ - t₀
  obtain ⟨φ, hφ⟩ := exists_regularTreeBranchGraph_iso_base k u.1
  let embV : ↥(treeBall k j) → ↥(treeBall k R) := fun x ↦
    ⟨φ x.1, mem_treeBall.mpr <| by
      have hd := depth_iso_le φ x.1
      have hx : x.1.depth ≤ j := mem_treeBall.mp x.2
      rw [hφ] at hd
      omega⟩
  have hembV_inj : Function.Injective embV := fun x y h ↦
    Subtype.ext (φ.injective (congrArg Subtype.val h))
  have hembV_root : embV (treeBallRoot k j) = u := by
    ext; exact hφ
  have hembV_adj (x y : ↥(treeBall k j)) :
      (treeBallGraph k R).Adj (embV x) (embV y) ↔ (treeBallGraph k j).Adj x y :=
    φ.map_rel_iff
  let embE : Fin j × StepEdge ↥(treeBall k j) → Fin K × StepEdge ↥(treeBall k R) :=
    fun e ↦ (⟨t₀ + e.1.val, by omega⟩, match e.2 with
      | .inl x => .inl (embV x)
      | .inr (x, y) => .inr (embV x, embV y))
  have hembE_inj : Function.Injective embE := by
    rintro ⟨a₁, e₁⟩ ⟨a₂, e₂⟩ h
    simp only [embE, Prod.mk.injEq, Fin.ext_iff] at h
    have ha : a₁ = a₂ := Fin.ext (by omega)
    subst ha
    refine Prod.ext rfl ?_
    rcases e₁ with x₁ | ⟨x₁, y₁⟩ <;> rcases e₂ with x₂ | ⟨x₂, y₂⟩
    · exact congrArg Sum.inl (hembV_inj (Sum.inl.inj h.2))
    · cases h.2
    · cases h.2
    · have hp := Sum.inr.inj h.2
      exact congrArg Sum.inr
        (Prod.ext (hembV_inj (congrArg Prod.fst hp)) (hembV_inj (congrArg Prod.snd hp)))
  have hparam (e : Fin j × StepEdge ↥(treeBall k j)) :
      stParam (treeBallGraph k j) j p q e = stParam (treeBallGraph k R) K p q (embE e) := by
    rcases e with ⟨a, x | ⟨x, y⟩⟩
    · simp [embE]
    · by_cases hadj : (treeBallGraph k j).Adj x y
      · dsimp only [embE]
        rw [stParam_apply, stParam_apply, stepParam_inr_of_adj hadj,
          stepParam_inr_of_adj ((hembV_adj x y).mpr hadj)]
      · dsimp only [embE]
        rw [stParam_apply, stParam_apply, stepParam_inr_of_not_adj hadj,
          stepParam_inr_of_not_adj (mt (hembV_adj x y).mp hadj)]
  have hpull (ω : Fin K × StepEdge ↥(treeBall k R) → Bool) :
      ∀ {a b : ℕ} {v y : ↥(treeBall k R)}, HasDiscretePath (treeBallGraph k R) ω a v b y →
        b = t₁ → ∀ (s : ℕ) (x : ↥(treeBall k j)),
          a = t₀ + s → s ≤ j → v = embV x → x.1.depth ≤ s →
          ∃ y₀ : ↥(treeBall k j), y = embV y₀ ∧
            HasDiscretePath (treeBallGraph k j) (ω ∘ embE) s x j y₀ := by
    intro a b v y hp
    induction hp with
    | refl m _ z =>
      intro hb s x ha hs hv _
      have hsj : s = j := by omega
      subst hsj
      exact ⟨x, hv, .refl j le_rfl x⟩
    | @stepVert m b' hm v' y' hopen hrest ih =>
      intro hb s x ha hs hv hx
      have hmb' : m + 1 ≤ b' := hrest.le.1
      have hs_lt : s < j := by omega
      obtain ⟨y₀, hy₀, hp₀⟩ := ih hb (s + 1) x (by omega) (by omega) hv (by omega)
      refine ⟨y₀, hy₀, .stepVert hs_lt ?_ hp₀⟩
      change ω (⟨t₀ + s, _⟩, .inl (embV x)) = true
      have heq : (⟨t₀ + s, by omega⟩ : Fin K) = ⟨m, hm⟩ := Fin.ext ha.symm
      rw [heq, ← hv]
      exact hopen
    | @stepDiag m b' hm v' w y' hadj hopen hrest ih =>
      intro hb s x ha hs hv hx
      have hmb' : m + 1 ≤ b' := hrest.le.1
      have hs_lt : s < j := by omega
      have hadj_tree : (regularTreeBranchGraph k).Adj x.1 (φ.symm w.1) := by
        rw [← φ.map_rel_iff, φ.apply_symm_apply]
        have : (treeBallGraph k R).Adj (embV x) w := hv ▸ hadj
        exact this
      have hw_depth : (φ.symm w.1).depth ≤ s + 1 := by
        have := depth_le_add_one_of_adj hadj_tree
        omega
      let w₀ : ↥(treeBall k j) := ⟨φ.symm w.1, mem_treeBall.mpr (by omega)⟩
      have hw₀_eq : embV w₀ = w := by
        ext; exact φ.apply_symm_apply w.1
      obtain ⟨y₀, hy₀, hp₀⟩ :=
        ih hb (s + 1) w₀ (by omega) (by omega) hw₀_eq.symm hw_depth
      refine ⟨y₀, hy₀, .stepDiag hs_lt (treeBallGraph_adj.mpr hadj_tree) ?_ hp₀⟩
      change ω (⟨t₀ + s, _⟩, .inr (embV x, embV w₀)) = true
      have heq : (⟨t₀ + s, by omega⟩ : Fin K) = ⟨m, hm⟩ := Fin.ext ha.symm
      rw [heq, ← hv, hw₀_eq]
      exact hopen
  have hpush (ω : Fin K × StepEdge ↥(treeBall k R) → Bool) :
      ∀ {s b : ℕ} {x y₀ : ↥(treeBall k j)},
        HasDiscretePath (treeBallGraph k j) (ω ∘ embE) s x b y₀ → b = j →
        HasDiscretePath (treeBallGraph k R) ω (t₀ + s) (embV x) t₁ (embV y₀) := by
    intro s b x y₀ hp
    induction hp with
    | refl m _ z =>
      intro hb
      have hmt : t₀ + m = t₁ := by omega
      rw [hmt]
      exact .refl t₁ ht1K (embV z)
    | @stepVert m b' hm x' y' hopen _ ih =>
      intro hb
      have hmK : t₀ + m < K := by omega
      have hrest' := ih hb
      rw [show t₀ + (m + 1) = (t₀ + m) + 1 by omega] at hrest'
      exact .stepVert hmK hopen hrest'
    | @stepDiag m b' hm x' w' y' hadj hopen _ ih =>
      intro hb
      have hmK : t₀ + m < K := by omega
      have hrest' := ih hb
      rw [show t₀ + (m + 1) = (t₀ + m) + 1 by omega] at hrest'
      exact .stepDiag hmK ((hembV_adj x' w').mpr hadj) hopen hrest'
  have hprob_img (y₀ : ↥(treeBall k j)) :
      bernProb (stParam (treeBallGraph k R) K p q)
        (fun ω ↦ HasDiscretePath (treeBallGraph k R) ω t₀ u t₁ (embV y₀)) =
      bernProb (stParam (treeBallGraph k j) j p q)
        (fun ω' ↦ HasDiscretePath (treeBallGraph k j) ω' 0 (treeBallRoot k j) j y₀) := by
    have hiff (ω : Fin K × StepEdge ↥(treeBall k R) → Bool) :
        HasDiscretePath (treeBallGraph k R) ω t₀ u t₁ (embV y₀) ↔
          HasDiscretePath (treeBallGraph k j) (ω ∘ embE) 0 (treeBallRoot k j) j y₀ := by
      constructor
      · intro hp
        obtain ⟨y₁, hy₁, hp₁⟩ :=
          hpull ω hp rfl 0 (treeBallRoot k j) (by omega) (Nat.zero_le j) hembV_root.symm (by simp)
        have : y₁ = y₀ := hembV_inj hy₁.symm
        rwa [← this]
      · intro hp
        have h := hpush ω hp rfl
        rwa [Nat.add_zero, hembV_root] at h
    rw [bernProb_congr _ hiff]
    exact bernProb_comp_inj hembE_inj hparam
      (fun ω' ↦ HasDiscretePath (treeBallGraph k j) ω' 0 (treeBallRoot k j) j y₀)
  have hprob_zero (y : ↥(treeBall k R)) (hy : y ∉ Finset.univ.image embV) :
      bernProb (stParam (treeBallGraph k R) K p q)
        (fun ω ↦ HasDiscretePath (treeBallGraph k R) ω t₀ u t₁ y) = 0 := by
    have hfalse (ω : Fin K × StepEdge ↥(treeBall k R) → Bool) :
        ¬ HasDiscretePath (treeBallGraph k R) ω t₀ u t₁ y := by
      intro hp
      obtain ⟨y₀, hy₀, _⟩ := hpull ω hp rfl 0 (treeBallRoot k j) (by omega) (Nat.zero_le j)
        hembV_root.symm (by simp)
      exact hy (Finset.mem_image.mpr ⟨y₀, Finset.mem_univ y₀, hy₀.symm⟩)
    rw [bernProb_def, bernExp_def]
    exact Finset.sum_eq_zero fun ω _ ↦ by simp [Set.indicator, hfalse ω]
  rw [treeDiscreteMass_def, discreteOp_iter_infectedMassObs_singleton]
  have hsum_sub :
      ∑ y : ↥(treeBall k R),
        bernProb (stParam (treeBallGraph k R) K p q)
          (fun ω ↦ HasDiscretePath (treeBallGraph k R) ω t₀ u t₁ y) =
      ∑ y ∈ Finset.univ.image embV,
        bernProb (stParam (treeBallGraph k R) K p q)
          (fun ω ↦ HasDiscretePath (treeBallGraph k R) ω t₀ u t₁ y) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ hprob_zero y hy
  rw [hsum_sub, Finset.sum_image (fun _ _ _ _ h ↦ hembV_inj h)]
  exact Finset.sum_congr rfl fun y₀ _ ↦ hprob_img y₀

/-- For `k = 0` and `1 ≤ m`, `treeDiscreteMass 0 p q m` equals the `m`-step discrete expected mass
on the fixed 2-vertex graph `treeBallGraph 0 1`. -/
theorem treeDiscreteMass_zero_eq (p q : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    treeDiscreteMass 0 p q m =
      ((discreteOp (treeBallGraph 0 1) p q)^[m] infectedMassObs) {treeBallRoot 0 1} := by
  let embV : ↥(treeBall 0 1) ≃ ↥(treeBall 0 m) :=
    { toFun := fun x ↦
        ⟨x.1, mem_treeBall.mpr ((depth_regularTreeBranch_zero_le_one x.1).trans hm)⟩
      invFun := fun x ↦ ⟨x.1, mem_treeBall.mpr (depth_regularTreeBranch_zero_le_one x.1)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let embE : Fin m × StepEdge ↥(treeBall 0 1) ≃ Fin m × StepEdge ↥(treeBall 0 m) :=
    { toFun := fun e ↦ (e.1, match e.2 with
        | .inl x => .inl (embV x)
        | .inr (x, y) => .inr (embV x, embV y))
      invFun := fun e ↦ (e.1, match e.2 with
        | .inl x => .inl (embV.symm x)
        | .inr (x, y) => .inr (embV.symm x, embV.symm y))
      left_inv := by rintro ⟨a, x | ⟨x, y⟩⟩ <;> rfl
      right_inv := by rintro ⟨a, x | ⟨x, y⟩⟩ <;> rfl }
  have hembV_adj (x y : ↥(treeBall 0 1)) :
      (treeBallGraph 0 m).Adj (embV x) (embV y) ↔ (treeBallGraph 0 1).Adj x y := by
    rw [treeBallGraph_adj, treeBallGraph_adj]; rfl
  have hembV_symm_adj (u v : ↥(treeBall 0 m)) :
      (treeBallGraph 0 1).Adj (embV.symm u) (embV.symm v) ↔ (treeBallGraph 0 m).Adj u v := by
    rw [treeBallGraph_adj, treeBallGraph_adj]; rfl
  have hparam (e : Fin m × StepEdge ↥(treeBall 0 1)) :
      stParam (treeBallGraph 0 1) m p q e = stParam (treeBallGraph 0 m) m p q (embE e) := by
    rcases e with ⟨a, x | ⟨x, y⟩⟩
    · simp [embE]
    · have heval : (embE (a, .inr (x, y))).2 = .inr (embV x, embV y) := rfl
      rw [stParam_apply, stParam_apply, heval]
      by_cases hadj : (treeBallGraph 0 1).Adj x y
      · rw [stepParam_inr_of_adj hadj, stepParam_inr_of_adj ((hembV_adj x y).mpr hadj)]
      · rw [stepParam_inr_of_not_adj hadj,
          stepParam_inr_of_not_adj (mt (hembV_adj x y).mp hadj)]
  have hpath_iff (ω : Fin m × StepEdge ↥(treeBall 0 m) → Bool)
      {a b : ℕ} {x y : ↥(treeBall 0 1)} :
      HasDiscretePath (treeBallGraph 0 m) ω a (embV x) b (embV y) ↔
        HasDiscretePath (treeBallGraph 0 1) (ω ∘ embE) a x b y := by
    constructor
    · intro hp
      have hgen : ∀ {a' b' : ℕ} {u v : ↥(treeBall 0 m)},
          HasDiscretePath (treeBallGraph 0 m) ω a' u b' v →
          HasDiscretePath (treeBallGraph 0 1) (ω ∘ embE) a' (embV.symm u) b' (embV.symm v) := by
        intro a' b' u v h
        induction h with
        | refl k hk z => exact .refl k hk (embV.symm z)
        | stepVert hk hopen _ ih =>
          exact .stepVert hk (by simpa [embE] using hopen) ih
        | stepDiag hk hadj hopen _ ih =>
          exact .stepDiag hk ((hembV_symm_adj _ _).mpr hadj)
            (by simpa [embE] using hopen) ih
      simpa using hgen hp
    · intro hp
      have hgen : ∀ {a' b' : ℕ} {u v : ↥(treeBall 0 1)},
          HasDiscretePath (treeBallGraph 0 1) (ω ∘ embE) a' u b' v →
          HasDiscretePath (treeBallGraph 0 m) ω a' (embV u) b' (embV v) := by
        intro a' b' u v h
        induction h with
        | refl k hk z => exact .refl k hk (embV z)
        | stepVert hk hopen _ ih => exact .stepVert hk hopen ih
        | stepDiag hk hadj hopen _ ih =>
          exact .stepDiag hk ((hembV_adj _ _).mpr hadj) hopen ih
      exact hgen hp
  rw [treeDiscreteMass_def, discreteOp_iter_infectedMassObs_singleton,
    discreteOp_iter_infectedMassObs_singleton]
  symm
  refine Fintype.sum_equiv embV _ _ fun y ↦ ?_
  have hroot : embV (treeBallRoot 0 1) = treeBallRoot 0 m := rfl
  rw [← hroot, bernProb_congr _ (fun ω ↦ hpath_iff ω)]
  exact (bernProb_comp_inj embE.injective hparam
    (fun ω' ↦ HasDiscretePath (treeBallGraph 0 1) ω' 0 (treeBallRoot 0 1) m y)).symm

end TreeMassInvariance

/-! ### Universal-covering-tree discrete coupling -/

section TreeCoveringCoupling

private def enumFinset {V : Type*} (s : Finset V) (n : ℕ) (i : Fin n) : Option V :=
  if h : i.val < Fintype.card ↥s then
    some ((Fintype.equivFin ↥s).symm ⟨i.val, h⟩).1
  else
    none

private theorem mem_of_enumFinset_eq_some {V : Type*} {s : Finset V} {n : ℕ} {i : Fin n} {w : V}
    (h : enumFinset s n i = some w) : w ∈ s := by
  dsimp only [enumFinset] at h
  split_ifs at h with hlt
  · cases h
    exact ((Fintype.equivFin ↥s).symm ⟨i.val, hlt⟩).2

private theorem exists_enumFinset_eq_some {V : Type*} {s : Finset V} {n : ℕ}
    (hcard : s.card ≤ n) {w : V} (hw : w ∈ s) :
    ∃ i : Fin n, enumFinset s n i = some w := by
  let j : Fin (Fintype.card ↥s) := Fintype.equivFin ↥s ⟨w, hw⟩
  have hj : j.val < s.card := by simpa [Fintype.card_coe] using j.isLt
  refine ⟨⟨j.val, lt_of_lt_of_le hj hcard⟩, ?_⟩
  dsimp only [enumFinset]
  simp only [j.isLt, ↓reduceDIte]
  have hsymm : (Fintype.equivFin ↥s).symm ⟨j.val, j.isLt⟩ = ⟨w, hw⟩ := by
    change (Fintype.equivFin ↥s).symm j = ⟨w, hw⟩
    exact (Fintype.equivFin ↥s).symm_apply_apply ⟨w, hw⟩
  rw [hsymm]

private def treeLiftBranchPair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V) {k : ℕ} (j : Fin (k + 1)) :
    List (Fin k) → Option (V × V)
  | [] => (enumFinset (Finset.univ.filter (G.Adj x₀)) (k + 1) j).map (·, x₀)
  | c :: l =>
    match treeLiftBranchPair G x₀ j l with
    | some (u, p) => (enumFinset ((Finset.univ.filter (G.Adj u)).erase p) k c).map (·, u)
    | none => none

private def treeLift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V) {k : ℕ} :
    RegularTreeBranch k → Option V
  | .base => some x₀
  | .branch j l => (treeLiftBranchPair G x₀ j l).map Prod.fst

private theorem treeLiftBranchPair_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V) {k : ℕ} (j : Fin (k + 1)) :
    ∀ (l : List (Fin k)) {u p : V},
      treeLiftBranchPair G x₀ j l = some (u, p) →
      G.Adj u p ∧
        ∃ a : RegularTreeBranch k,
          (RegularTreeBranch.branch j l).parent = some a ∧ treeLift G x₀ a = some p
  | [], u, p, h => by
    simp only [treeLiftBranchPair, Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨w, hw, rfl, rfl⟩
    have hadj : G.Adj x₀ w := (Finset.mem_filter.mp (mem_of_enumFinset_eq_some hw)).2
    exact ⟨hadj.symm, .base, rfl, rfl⟩
  | c :: l, u, p, h => by
    simp only [treeLiftBranchPair] at h
    cases hl : treeLiftBranchPair G x₀ j l with
    | none => rw [hl] at h; cases h
    | some up =>
      rcases up with ⟨u', p'⟩
      rw [hl] at h
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨w, hw, rfl, rfl⟩
      have hmem := mem_of_enumFinset_eq_some hw
      have hadj : G.Adj u' w := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).2
      refine ⟨hadj.symm, .branch j l, rfl, ?_⟩
      simp [treeLift, hl]

private theorem exists_treeLift_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ k + 1) (x₀ : V)
    {a : RegularTreeBranch k} {u w : V}
    (ha : treeLift G x₀ a = some u) (hadj : G.Adj u w) :
    ∃ b : RegularTreeBranch k,
      (regularTreeBranchGraph k).Adj a b ∧ treeLift G x₀ b = some w := by
  have hcard_nbr (v : V) : (Finset.univ.filter (G.Adj v)).card ≤ k + 1 := by
    have hset : ((Finset.univ.filter (G.Adj v) : Finset V) : Set V) = G.neighborSet v := by
      ext z; simp [SimpleGraph.mem_neighborSet]
    have hnc : (Finset.univ.filter (G.Adj v)).card = (G.neighborSet v).ncard := by
      rw [← hset, Set.ncard_coe_finset]
    have hdv := hdeg v
    omega
  cases a with
  | base =>
    simp only [treeLift, Option.some.injEq] at ha
    subst ha
    obtain ⟨j, hj⟩ := exists_enumFinset_eq_some (hcard_nbr x₀)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
    refine ⟨.branch j [], regularTreeBranchGraph_adj.mpr (Or.inl rfl), ?_⟩
    simp [treeLift, treeLiftBranchPair, hj]
  | branch j l =>
    simp only [treeLift, Option.map_eq_some_iff] at ha
    rcases ha with ⟨⟨u', p⟩, hpair, rfl⟩
    obtain ⟨hup, a_par, hpar, ha_par⟩ := treeLiftBranchPair_spec G x₀ j l hpair
    by_cases hwp : w = p
    · subst hwp
      exact ⟨a_par, regularTreeBranchGraph_adj.mpr (Or.inr hpar), ha_par⟩
    · have hp_mem : p ∈ Finset.univ.filter (G.Adj u') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hup⟩
      have hcard_er : ((Finset.univ.filter (G.Adj u')).erase p).card ≤ k := by
        rw [Finset.card_erase_of_mem hp_mem]
        have := hcard_nbr u'
        omega
      have hw_mem : w ∈ (Finset.univ.filter (G.Adj u')).erase p :=
        Finset.mem_erase.mpr ⟨hwp, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩⟩
      obtain ⟨c, hc⟩ := exists_enumFinset_eq_some hcard_er hw_mem
      refine ⟨.branch j (c :: l), regularTreeBranchGraph_adj.mpr (Or.inl rfl), ?_⟩
      simp [treeLift, treeLiftBranchPair, hpair, hc]

/-- **Universal-covering-tree discrete coupling**: on any finite graph `G` of maximum degree at
most `k + 1`, the `m`-step discrete expected infected mass starting from any single vertex `x₀`
is bounded above by `treeDiscreteMass k p q m`. -/
theorem discreteOp_iter_infectedMassObs_le_treeDiscreteMass {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ k + 1)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (m : ℕ) (x₀ : V) :
    ((discreteOp G p q)^[m] infectedMassObs) {x₀} ≤ treeDiscreteMass k p q m := by
  classical
  let Covers (R : ℕ) (ξ : Finset V) (η : Finset ↥(treeBall k R)) : Prop :=
    ∀ u ∈ ξ, ∃ a ∈ η, treeLift G x₀ a.1 = some u
  have hmain : ∀ (R m r : ℕ), r + m ≤ R →
      ∀ (ξ : Finset V) (η : Finset ↥(treeBall k R)),
        Covers R ξ η → (∀ a ∈ η, a.1.depth ≤ r) →
        ((discreteOp G p q)^[m] infectedMassObs) ξ ≤
          ((discreteOp (treeBallGraph k R) p q)^[m] infectedMassObs) η := by
    intro R m
    induction m with
    | zero =>
      intro r _ ξ η hcov _
      simp only [Function.iterate_zero_apply, infectedMassObs_apply]
      let f : ↥ξ → ↥η := fun u ↦ ⟨(hcov u.1 u.2).choose, (hcov u.1 u.2).choose_spec.1⟩
      have hf_inj : Function.Injective f := by
        intro u₁ u₂ h
        have h1 : treeLift G x₀ (f u₁).1.1 = some u₁.1 := (hcov u₁.1 u₁.2).choose_spec.2
        have h2 : treeLift G x₀ (f u₂).1.1 = some u₂.1 := (hcov u₂.1 u₂.2).choose_spec.2
        rw [h] at h1
        exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
      have hcard : ξ.card ≤ η.card := by
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
      exact_mod_cast hcard
    | succ m ih =>
      intro r hr ξ η hcov hdepth
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      let fG := (discreteOp G p q)^[m] infectedMassObs
      let fT := (discreteOp (treeBallGraph k R) p q)^[m] infectedMassObs
      let act : Finset (StepEdge V) := Finset.univ.filter fun e ↦
        match e with
        | .inl u => u ∈ ξ
        | .inr (u, v) => u ∈ ξ ∧ G.Adj u v
      have hrep_spec (u : V) (hu : u ∈ ξ) :
          ∃ a ∈ η, treeLift G x₀ a.1 = some u := hcov u hu
      let rep (u : V) (hu : u ∈ ξ) : ↥(treeBall k R) := (hrep_spec u hu).choose
      have hrep_mem (u : V) (hu : u ∈ ξ) : rep u hu ∈ η := (hrep_spec u hu).choose_spec.1
      have hrep_lift (u : V) (hu : u ∈ ξ) : treeLift G x₀ (rep u hu).1 = some u :=
        (hrep_spec u hu).choose_spec.2
      have hnbr_spec (u v : V) (hu : u ∈ ξ) (hadj : G.Adj u v) :
          ∃ b : ↥(treeBall k R),
            (treeBallGraph k R).Adj (rep u hu) b ∧ treeLift G x₀ b.1 = some v := by
        obtain ⟨b, hbadj, hblift⟩ := exists_treeLift_adj G hdeg x₀ (hrep_lift u hu) hadj
        have hb_depth : b.depth ≤ R := by
          have hd1 := depth_le_add_one_of_adj hbadj
          have hd2 := hdepth (rep u hu) (hrep_mem u hu)
          omega
        exact ⟨⟨b, mem_treeBall.mpr hb_depth⟩, hbadj, hblift⟩
      let liftNbr (u v : V) (hu : u ∈ ξ) (hadj : G.Adj u v) : ↥(treeBall k R) :=
        (hnbr_spec u v hu hadj).choose
      have hliftNbr_adj (u v : V) (hu : u ∈ ξ) (hadj : G.Adj u v) :
          (treeBallGraph k R).Adj (rep u hu) (liftNbr u v hu hadj) :=
        (hnbr_spec u v hu hadj).choose_spec.1
      have hliftNbr_lift (u v : V) (hu : u ∈ ξ) (hadj : G.Adj u v) :
          treeLift G x₀ (liftNbr u v hu hadj).1 = some v :=
        (hnbr_spec u v hu hadj).choose_spec.2
      let ι : ↥act → StepEdge ↥(treeBall k R) := fun e ↦
        match he : e.1 with
        | .inl u =>
          have hu : u ∈ ξ := by
            have := (Finset.mem_filter.mp e.2).2
            rwa [he] at this
          .inl (rep u hu)
        | .inr (u, v) =>
          have huv : u ∈ ξ ∧ G.Adj u v := by
            have := (Finset.mem_filter.mp e.2).2
            rwa [he] at this
          .inr (rep u huv.1, liftNbr u v huv.1 huv.2)
      have hι_inj : Function.Injective ι := by
        rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
        rcases e₁ with u₁ | ⟨u₁, v₁⟩ <;> rcases e₂ with u₂ | ⟨u₂, v₂⟩ <;>
          simp only [ι, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
        · have hl1 := hrep_lift u₁ (by simpa [act] using he₁)
          have hl2 := hrep_lift u₂ (by simpa [act] using he₂)
          rw [h] at hl1
          exact Subtype.ext (congrArg Sum.inl (Option.some.inj (hl1.symm.trans hl2)))
        · have huv1 : u₁ ∈ ξ ∧ G.Adj u₁ v₁ := by simpa [act] using he₁
          have huv2 : u₂ ∈ ξ ∧ G.Adj u₂ v₂ := by simpa [act] using he₂
          have hl1 := hrep_lift u₁ huv1.1
          have hl2 := hrep_lift u₂ huv2.1
          rw [h.1] at hl1
          have hu : u₁ = u₂ := Option.some.inj (hl1.symm.trans hl2)
          have hln1 := hliftNbr_lift u₁ v₁ huv1.1 huv1.2
          have hln2 := hliftNbr_lift u₂ v₂ huv2.1 huv2.2
          rw [h.2] at hln1
          have hv : v₁ = v₂ := Option.some.inj (hln1.symm.trans hln2)
          exact Subtype.ext (congrArg Sum.inr (Prod.ext hu hv))
      have hι_param (e : ↥act) :
          stepParam G p q e.1 = stepParam (treeBallGraph k R) p q (ι e) := by
        rcases e with ⟨u | ⟨u, v⟩, he⟩
        · simp [ι]
        · have huv : u ∈ ξ ∧ G.Adj u v := by simpa [act] using he
          dsimp only [ι]
          rw [stepParam_inr_of_adj huv.2, stepParam_inr_of_adj (hliftNbr_adj u v huv.1 huv.2)]
      let stepAct (c₀ : ↥act → Bool) : Finset V := Finset.univ.filter fun v ↦
        (∃ hv : v ∈ ξ,
          c₀ ⟨.inl v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩ = true) ∨
        (∃ u, ∃ huv : u ∈ ξ ∧ G.Adj u v,
          c₀ ⟨.inr (u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩ = true)
      have hstep_eq (c : StepEdge V → Bool) : stepSet G c ξ = stepAct (c ∘ Subtype.val) := by
        ext v
        simp only [mem_stepSet, stepAct, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply]
        constructor
        · rintro (⟨hv, ho⟩ | ⟨u, hu, hadj, ho⟩)
          · exact Or.inl ⟨hv, ho⟩
          · exact Or.inr ⟨u, ⟨hu, hadj⟩, ho⟩
        · rintro (⟨hv, ho⟩ | ⟨u, ⟨hu, hadj⟩, ho⟩)
          · exact Or.inl ⟨hv, ho⟩
          · exact Or.inr ⟨u, hu, hadj, ho⟩
      have hstep_cov (c₂ : StepEdge ↥(treeBall k R) → Bool) :
          Covers R (stepAct (c₂ ∘ ι)) (stepSet (treeBallGraph k R) c₂ η) := by
        intro v hv
        simp only [stepAct, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply] at hv
        rcases hv with ⟨hvξ, ho⟩ | ⟨u, huv, ho⟩
        · refine ⟨rep v hvξ, (mem_stepSet _ _ _ _).mpr (Or.inl ⟨hrep_mem v hvξ, ho⟩),
            hrep_lift v hvξ⟩
        · refine ⟨liftNbr u v huv.1 huv.2, (mem_stepSet _ _ _ _).mpr
            (Or.inr ⟨rep u huv.1, hrep_mem u huv.1, hliftNbr_adj u v huv.1 huv.2, ho⟩),
            hliftNbr_lift u v huv.1 huv.2⟩
      have hstep_depth (c₂ : StepEdge ↥(treeBall k R) → Bool) :
          ∀ a ∈ stepSet (treeBallGraph k R) c₂ η, a.1.depth ≤ r + 1 := by
        intro a ha
        rcases (mem_stepSet _ _ _ _).mp ha with ⟨haξ, _⟩ | ⟨b, hbξ, hadj, _⟩
        · exact Nat.le_succ_of_le (hdepth a haξ)
        · exact (depth_le_add_one_of_adj hadj).trans (Nat.add_le_add_right (hdepth b hbξ) 1)
      have hpt (c₂ : StepEdge ↥(treeBall k R) → Bool) :
          fG (stepAct (c₂ ∘ ι)) ≤ fT (stepSet (treeBallGraph k R) c₂ η) :=
        ih (r + 1) (by omega) (stepAct (c₂ ∘ ι)) (stepSet (treeBallGraph k R) c₂ η)
          (hstep_cov c₂) (hstep_depth c₂)
      rw [discreteOp_def, discreteOp_def]
      calc bernExp (stepParam G p q) (fun c ↦ fG (stepSet G c ξ))
          = bernExp (stepParam G p q) (fun c ↦ fG (stepAct (c ∘ Subtype.val))) := by
            simp_rw [hstep_eq]
        _ = bernExp (stepParam G p q ∘ Subtype.val) (fun c₀ ↦ fG (stepAct c₀)) :=
            bernExp_comp_inj Subtype.val_injective (fun _ ↦ rfl) (fun c₀ ↦ fG (stepAct c₀))
        _ = bernExp (stepParam (treeBallGraph k R) p q) (fun c₂ ↦ fG (stepAct (c₂ ∘ ι))) :=
            (bernExp_comp_inj hι_inj hι_param (fun c₀ ↦ fG (stepAct c₀))).symm
        _ ≤ bernExp (stepParam (treeBallGraph k R) p q)
              (fun c₂ ↦ fT (stepSet (treeBallGraph k R) c₂ η)) :=
            bernExp_mono (stepParam_mem_Icc _ hp0 hp1 hq0 hq1) hpt
  rw [treeDiscreteMass_def]
  exact hmain m m 0 (by omega) {x₀} {treeBallRoot k m}
    (fun u hu ↦ ⟨treeBallRoot k m, Finset.mem_singleton_self _, by
      rw [Finset.mem_singleton.mp hu]; rfl⟩)
    (fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; simp)

end TreeCoveringCoupling

/-! ### Exponential depth weight bounds -/

section ExpDepthWeights

/-- Single-coordinate Bernoulli probability equals its parameter. -/
theorem bernProb_eval_eq_param {ι : Type*} [Fintype ι] (π : ι → ℝ) (e : ι) :
    bernProb π (fun ω ↦ ω e = true) = π e := by
  let f : Unit → ι := fun _ ↦ e
  have hf : Function.Injective f := fun _ _ _ ↦ rfl
  have h := bernProb_comp_inj (π₁ := π ∘ f) (π₂ := π) hf (fun _ ↦ rfl)
    (fun ω₀ : Unit → Bool ↦ ω₀ () = true)
  change bernProb π (fun ω ↦ (ω ∘ f) () = true) = π e
  rw [h, bernProb_def, bernExp_def]
  have hsum :
      ∑ ω₀ : Unit → Bool, bernWeight (π ∘ f) ω₀ *
        Set.indicator {ω' : Unit → Bool | ω' () = true} (fun _ ↦ (1 : ℝ)) ω₀ =
      ∑ b : Bool, (if b then π e else 1 - π e) *
        Set.indicator {b' : Bool | b' = true} (fun _ ↦ (1 : ℝ)) b := by
    refine Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ fun ω₀ ↦ ?_
    cases h0 : ω₀ () <;> simp [bernWeight_def, f, Equiv.funUnique, Set.indicator, h0]
  rw [hsum, Fintype.sum_bool]
  simp [Set.indicator]

/-- Exponential depth observable `∑ v ∈ ξ, exp (θ * depth v)` on `treeBall k R`. -/
def expDepthObs (k R : ℕ) (θ : ℝ) (ξ : Finset ↥(treeBall k R)) : ℝ :=
  ∑ v ∈ ξ, Real.exp (θ * (v.1.depth : ℝ))

/-- Definitional formula for `expDepthObs`. -/
theorem expDepthObs_def (k R : ℕ) (θ : ℝ) (ξ : Finset ↥(treeBall k R)) :
    expDepthObs k R θ ξ = ∑ v ∈ ξ, Real.exp (θ * (v.1.depth : ℝ)) := rfl

/-- At `θ = 0`, `expDepthObs k R 0` equals `infectedMassObs`. -/
@[simp]
theorem expDepthObs_zero (k R : ℕ) : expDepthObs k R 0 = infectedMassObs := by
  ext ξ
  simp [expDepthObs_def, infectedMassObs_apply]

/-- At the singleton root `{treeBallRoot k R}`, `expDepthObs` equals `1`. -/
@[simp]
theorem expDepthObs_singleton_root (k R : ℕ) (θ : ℝ) :
    expDepthObs k R θ {treeBallRoot k R} = 1 := by
  simp [expDepthObs_def]

/-- Nonnegativity of `expDepthObs`. -/
theorem expDepthObs_nonneg (k R : ℕ) (θ : ℝ) (ξ : Finset ↥(treeBall k R)) :
    0 ≤ expDepthObs k R θ ξ :=
  Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _

/-- One-step exponential depth drift bound on `treeBallGraph k R`. -/
theorem discreteOp_expDepthObs_le (k R : ℕ) {p q θ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ : 0 ≤ θ)
    (ξ : Finset ↥(treeBall k R)) :
    discreteOp (treeBallGraph k R) p q (expDepthObs k R θ) ξ ≤
      (q + (k + 1 : ℝ) * p * Real.exp θ) * expDepthObs k R θ ξ := by
  classical
  let π := stepParam (treeBallGraph k R) p q
  have hπ := stepParam_mem_Icc (treeBallGraph k R) hp0 hp1 hq0 hq1
  have hpt (c : StepEdge ↥(treeBall k R) → Bool) :
      expDepthObs k R θ (stepSet (treeBallGraph k R) c ξ) ≤
        (∑ v ∈ ξ, Set.indicator {c' | c' (.inl v) = true} (fun _ ↦ (1 : ℝ)) c *
          Real.exp (θ * (v.1.depth : ℝ))) +
        ∑ u ∈ ξ, ∑ v ∈ Finset.univ.filter (fun v ↦ (treeBallGraph k R).Adj u v),
          Set.indicator {c' | c' (.inr (u, v)) = true} (fun _ ↦ (1 : ℝ)) c *
            Real.exp (θ * (v.1.depth : ℝ)) := by
    have hstep_sum :
        expDepthObs k R θ (stepSet (treeBallGraph k R) c ξ) =
          ∑ v : ↥(treeBall k R),
            if v ∈ stepSet (treeBallGraph k R) c ξ then
              Real.exp (θ * (v.1.depth : ℝ)) else 0 := by
      rw [expDepthObs_def, ← Finset.sum_filter]
      congr 1; ext v; simp
    have hrhs1 :
        ∑ v ∈ ξ, Set.indicator {c' | c' (.inl v) = true} (fun _ ↦ (1 : ℝ)) c *
          Real.exp (θ * (v.1.depth : ℝ)) =
        ∑ v : ↥(treeBall k R),
          if v ∈ ξ then
            Set.indicator {c' | c' (.inl v) = true} (fun _ ↦ (1 : ℝ)) c *
              Real.exp (θ * (v.1.depth : ℝ))
          else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext v; simp
    have hrhs2 :
        ∑ u ∈ ξ, ∑ v ∈ Finset.univ.filter (fun v ↦ (treeBallGraph k R).Adj u v),
          Set.indicator {c' | c' (.inr (u, v)) = true} (fun _ ↦ (1 : ℝ)) c *
            Real.exp (θ * (v.1.depth : ℝ)) =
        ∑ v : ↥(treeBall k R), ∑ u ∈ ξ,
          if (treeBallGraph k R).Adj u v then
            Set.indicator {c' | c' (.inr (u, v)) = true} (fun _ ↦ (1 : ℝ)) c *
              Real.exp (θ * (v.1.depth : ℝ))
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter]
    rw [hstep_sum, hrhs1, hrhs2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hnn1 : 0 ≤ if v ∈ ξ then
        Set.indicator {c' | c' (.inl v) = true} (fun _ ↦ (1 : ℝ)) c *
          Real.exp (θ * (v.1.depth : ℝ)) else 0 := by
      split_ifs
      · exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c) (Real.exp_nonneg _)
      · exact le_rfl
    have hnn2 : 0 ≤ ∑ u ∈ ξ, if (treeBallGraph k R).Adj u v then
        Set.indicator {c' | c' (.inr (u, v)) = true} (fun _ ↦ (1 : ℝ)) c *
          Real.exp (θ * (v.1.depth : ℝ)) else 0 :=
      Finset.sum_nonneg fun u _ ↦ by
        split_ifs
        · exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c) (Real.exp_nonneg _)
        · exact le_rfl
    by_cases hv : v ∈ stepSet (treeBallGraph k R) c ξ
    · simp only [hv, ↓reduceIte]
      rcases (mem_stepSet _ _ _ _).mp hv with ⟨hvξ, ho⟩ | ⟨u, huξ, hadj, ho⟩
      · have h1 : Real.exp (θ * (v.1.depth : ℝ)) =
            if v ∈ ξ then Set.indicator {c' | c' (.inl v) = true} (fun _ ↦ (1 : ℝ)) c *
              Real.exp (θ * (v.1.depth : ℝ)) else 0 := by
          simp [hvξ, Set.indicator, ho]
        linarith
      · have hsingle : Real.exp (θ * (v.1.depth : ℝ)) =
            if (treeBallGraph k R).Adj u v then
              Set.indicator {c' | c' (.inr (u, v)) = true} (fun _ ↦ (1 : ℝ)) c *
                Real.exp (θ * (v.1.depth : ℝ)) else 0 := by
          simp only [hadj, ↓reduceIte]
          simp [Set.indicator, ho]
        have h2 : Real.exp (θ * (v.1.depth : ℝ)) ≤
            ∑ u' ∈ ξ, if (treeBallGraph k R).Adj u' v then
              Set.indicator {c' | c' (.inr (u', v)) = true} (fun _ ↦ (1 : ℝ)) c *
                Real.exp (θ * (v.1.depth : ℝ)) else 0 :=
          hsingle.trans_le (Finset.single_le_sum (f := fun u' ↦
            if (treeBallGraph k R).Adj u' v then
              Set.indicator {c' | c' (.inr (u', v)) = true} (fun _ ↦ (1 : ℝ)) c *
                Real.exp (θ * (v.1.depth : ℝ)) else 0) (fun u' _ ↦ by
            split_ifs
            · exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c)
                (Real.exp_nonneg _)
            · exact le_rfl) huξ)
        linarith
    · simp only [hv, ↓reduceIte]
      exact add_nonneg hnn1 hnn2
  have hexp_term {e : StepEdge ↥(treeBall k R)} (w : ℝ) :
      bernExp π (fun c ↦ Set.indicator {c' | c' e = true} (fun _ ↦ (1 : ℝ)) c * w) =
        π e * w := by
    rw [← bernProb_eval_eq_param π e, bernProb_def, bernExp_def, bernExp_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [discreteOp_def]
  calc bernExp π (fun c ↦ expDepthObs k R θ (stepSet (treeBallGraph k R) c ξ))
      ≤ bernExp π (fun c ↦
          (∑ v ∈ ξ, Set.indicator {c' | c' (.inl v) = true} (fun _ ↦ (1 : ℝ)) c *
            Real.exp (θ * (v.1.depth : ℝ))) +
          ∑ u ∈ ξ, ∑ v ∈ Finset.univ.filter (fun v ↦ (treeBallGraph k R).Adj u v),
            Set.indicator {c' | c' (.inr (u, v)) = true} (fun _ ↦ (1 : ℝ)) c *
              Real.exp (θ * (v.1.depth : ℝ))) := bernExp_mono hπ hpt
    _ = (∑ v ∈ ξ, q * Real.exp (θ * (v.1.depth : ℝ))) +
        ∑ u ∈ ξ, ∑ v ∈ Finset.univ.filter (fun v ↦ (treeBallGraph k R).Adj u v),
          p * Real.exp (θ * (v.1.depth : ℝ)) := by
        rw [bernExp_add, bernExp_sum, bernExp_sum]
        congr 1
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hexp_term]; rfl
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [bernExp_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [hexp_term]
          dsimp only [π]
          rw [stepParam_inr_of_adj (Finset.mem_filter.mp hv).2]
    _ ≤ q * expDepthObs k R θ ξ +
        ∑ u ∈ ξ, ((k + 1 : ℝ) *
          (p * (Real.exp θ * Real.exp (θ * (u.1.depth : ℝ))))) := by
        rw [← Finset.mul_sum, ← expDepthObs_def]
        refine add_le_add le_rfl (Finset.sum_le_sum fun u _ ↦ ?_)
        have hinner :
            ∑ v ∈ Finset.univ.filter (fun v ↦ (treeBallGraph k R).Adj u v),
              p * Real.exp (θ * (v.1.depth : ℝ)) ≤
            ∑ _v ∈ Finset.univ.filter (fun v ↦ (treeBallGraph k R).Adj u v),
              p * (Real.exp θ * Real.exp (θ * (u.1.depth : ℝ))) := by
          refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ hp0
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hd : (v.1.depth : ℝ) ≤ (u.1.depth : ℝ) + 1 := by
            exact_mod_cast depth_le_add_one_of_adj (Finset.mem_filter.mp hv).2
          nlinarith
        refine hinner.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_adj_treeBallGraph_le k R u
    _ = (q + (k + 1 : ℝ) * p * Real.exp θ) * expDepthObs k R θ ξ := by
        have hsum :
            ∑ u ∈ ξ, ((k + 1 : ℝ) *
              (p * (Real.exp θ * Real.exp (θ * (u.1.depth : ℝ))))) =
              (k + 1 : ℝ) * p * Real.exp θ * expDepthObs k R θ ξ := by
          rw [expDepthObs_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; ring

/-- Iterated exponential depth weight bound on `treeBallGraph k R`. -/
theorem discreteOp_iter_expDepthObs_le (k R : ℕ) {p q θ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ : 0 ≤ θ)
    (m : ℕ) (ξ : Finset ↥(treeBall k R)) :
    ((discreteOp (treeBallGraph k R) p q)^[m] (expDepthObs k R θ)) ξ ≤
      (q + (k + 1 : ℝ) * p * Real.exp θ) ^ m * expDepthObs k R θ ξ := by
  let α : ℝ := q + (k + 1 : ℝ) * p * Real.exp θ
  have hα : 0 ≤ α := by positivity
  induction m generalizing ξ with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
    have hstep := discreteOp_mono (treeBallGraph k R) hp0 hp1 hq0 hq1 ih ξ
    have hsmul : discreteOp (treeBallGraph k R) p q
        (fun η ↦ α ^ m * expDepthObs k R θ η) ξ =
        α ^ m * discreteOp (treeBallGraph k R) p q (expDepthObs k R θ) ξ :=
      discreteOp_smul (treeBallGraph k R) p q (α ^ m) (expDepthObs k R θ) ξ
    rw [hsmul] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left
      (discreteOp_expDepthObs_le k R hp0 hp1 hq0 hq1 hθ ξ) (pow_nonneg hα m))

/-- Crude exponential growth bound `treeDiscreteMass k p q m ≤ (1 + (k + 1) * p) ^ m`. -/
theorem treeDiscreteMass_le_pow (k : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    treeDiscreteMass k p q m ≤ (1 + (k + 1 : ℝ) * p) ^ m := by
  rw [treeDiscreteMass_def, ← expDepthObs_zero k m]
  have h := discreteOp_iter_expDepthObs_le k m hp0 hp1 hq0 hq1 le_rfl m {treeBallRoot k m}
  rw [Real.exp_zero, mul_one, expDepthObs_singleton_root, mul_one] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith) m)

/-- Exponentially small boundary mass at depth `N` after `i ≤ M` discrete steps. -/
theorem sum_depth_eq_le_exp_neg (k N M i : ℕ) (hi : i ≤ M) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ y ∈ Finset.univ.filter (fun y : ↥(treeBall k N) ↦ y.1.depth = N),
      bernProb (stParam (treeBallGraph k N) M p q)
        (fun ω ↦ HasDiscretePath (treeBallGraph k N) ω 0 (treeBallRoot k N) i y) ≤
      Real.exp (-(N : ℝ)) * (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ i := by
  classical
  let G := treeBallGraph k N
  let o := treeBallRoot k N
  let emb : Fin i × StepEdge ↥(treeBall k N) → Fin M × StepEdge ↥(treeBall k N) :=
    fun e ↦ (⟨e.1.val, lt_of_lt_of_le e.1.isLt hi⟩, e.2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a₁, e₁⟩ ⟨a₂, e₂⟩ h
    simp only [emb, Prod.mk.injEq, Fin.ext_iff] at h
    exact Prod.ext (Fin.ext h.1) h.2
  have hpath_iff (ω : Fin M × StepEdge ↥(treeBall k N) → Bool) (y : ↥(treeBall k N)) :
      HasDiscretePath G ω 0 o i y ↔ HasDiscretePath G (ω ∘ emb) 0 o i y := by
    constructor
    · intro hp
      have hgen : ∀ {a b : ℕ} {u v : ↥(treeBall k N)},
          HasDiscretePath G ω a u b v → b = i →
          HasDiscretePath G (ω ∘ emb) a u b v := by
        intro a b u v h
        induction h with
        | refl t _ z => intro hb; exact .refl t (hb ▸ le_rfl) z
        | @stepVert t b' ht u' v' hopen hrest ih =>
          intro hb
          have hti : t < i := by have := hrest.le.1; omega
          exact .stepVert hti hopen (ih hb)
        | @stepDiag t b' ht u' w' v' hadj hopen hrest ih =>
          intro hb
          have hti : t < i := by have := hrest.le.1; omega
          exact .stepDiag hti hadj hopen (ih hb)
      exact hgen hp rfl
    · intro hp
      have hgen : ∀ {a b : ℕ} {u v : ↥(treeBall k N)},
          HasDiscretePath G (ω ∘ emb) a u b v →
          HasDiscretePath G ω a u b v := by
        intro a b u v h
        induction h with
        | refl t ht z => exact .refl t (ht.trans hi) z
        | stepVert ht hopen _ ih => exact .stepVert (lt_of_lt_of_le ht hi) hopen ih
        | stepDiag ht hadj hopen _ ih => exact .stepDiag (lt_of_lt_of_le ht hi) hadj hopen ih
      exact hgen hp
  have hred (y : ↥(treeBall k N)) :
      bernProb (stParam G M p q) (fun ω ↦ HasDiscretePath G ω 0 o i y) =
      bernProb (stParam G i p q) (fun ω' ↦ HasDiscretePath G ω' 0 o i y) := by
    rw [bernProb_congr _ (fun ω ↦ hpath_iff ω y)]
    exact bernProb_comp_inj hemb_inj (fun _ ↦ rfl)
      (fun ω' ↦ HasDiscretePath G ω' 0 o i y)
  change ∑ y ∈ Finset.univ.filter (fun y : ↥(treeBall k N) ↦ y.1.depth = N),
      bernProb (stParam G M p q) (fun ω ↦ HasDiscretePath G ω 0 o i y) ≤ _
  simp_rw [hred]
  have hmul_le :
      Real.exp (N : ℝ) *
        ∑ y ∈ Finset.univ.filter (fun y : ↥(treeBall k N) ↦ y.1.depth = N),
          bernProb (stParam G i p q) (fun ω' ↦ HasDiscretePath G ω' 0 o i y) ≤
        ((discreteOp G p q)^[i] (expDepthObs k N 1)) {o} := by
    rw [← bernExp_discreteEvolve_eq_iter, Finset.mul_sum]
    have hpt (ω' : Fin i × StepEdge ↥(treeBall k N) → Bool) :
        ∑ y ∈ Finset.univ.filter (fun y : ↥(treeBall k N) ↦ y.1.depth = N),
          Real.exp (N : ℝ) *
            Set.indicator {ω | HasDiscretePath G ω 0 o i y} (fun _ ↦ (1 : ℝ)) ω' ≤
          expDepthObs k N 1 (discreteEvolve G ω' i le_rfl {o}) := by
      rw [expDepthObs_def]
      have hterm (y : ↥(treeBall k N)) (hy : y.1.depth = N) :
          Real.exp (N : ℝ) *
            Set.indicator {ω | HasDiscretePath G ω 0 o i y} (fun _ ↦ (1 : ℝ)) ω' =
          if y ∈ discreteEvolve G ω' i le_rfl {o} then
            Real.exp (1 * (y.1.depth : ℝ)) else 0 := by
        have hiff : y ∈ discreteEvolve G ω' i le_rfl {o} ↔ HasDiscretePath G ω' 0 o i y := by
          rw [mem_discreteEvolve_iff]; simp
        by_cases h : HasDiscretePath G ω' 0 o i y
        · simp [Set.indicator, h, hiff.mpr h, hy]
        · simp [Set.indicator, h, mt hiff.mp h]
      calc ∑ y ∈ Finset.univ.filter (fun y : ↥(treeBall k N) ↦ y.1.depth = N),
              Real.exp (N : ℝ) *
                Set.indicator {ω | HasDiscretePath G ω 0 o i y} (fun _ ↦ (1 : ℝ)) ω'
          = ∑ y ∈ Finset.univ.filter (fun y : ↥(treeBall k N) ↦ y.1.depth = N),
              if y ∈ discreteEvolve G ω' i le_rfl {o} then Real.exp (1 * (y.1.depth : ℝ))
              else 0 :=
            Finset.sum_congr rfl fun y hy ↦ hterm y (Finset.mem_filter.mp hy).2
        _ ≤ ∑ y : ↥(treeBall k N),
              if y ∈ discreteEvolve G ω' i le_rfl {o} then Real.exp (1 * (y.1.depth : ℝ))
              else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun y ↦ by split_ifs <;> positivity
        _ = ∑ y ∈ discreteEvolve G ω' i le_rfl {o}, Real.exp (1 * (y.1.depth : ℝ)) := by
            rw [← Finset.sum_filter]; congr 1; ext y; simp
    have hsum_eq :
        ∑ y ∈ Finset.univ.filter (fun y : ↥(treeBall k N) ↦ y.1.depth = N),
          Real.exp (N : ℝ) *
            bernProb (stParam G i p q) (fun ω' ↦ HasDiscretePath G ω' 0 o i y) =
        bernExp (stParam G i p q) (fun ω' ↦
          ∑ y ∈ Finset.univ.filter (fun y : ↥(treeBall k N) ↦ y.1.depth = N),
            Real.exp (N : ℝ) *
              Set.indicator {ω | HasDiscretePath G ω 0 o i y} (fun _ ↦ (1 : ℝ)) ω') := by
      rw [bernExp_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [bernProb_def, bernExp_smul]
    rw [hsum_eq]
    exact bernExp_mono (stParam_mem_Icc G i hp0 hp1 hq0 hq1) hpt
  have hupper : ((discreteOp G p q)^[i] (expDepthObs k N 1)) {o} ≤
      (1 + (k + 1 : ℝ) * p * Real.exp 1) ^ i := by
    have h := discreteOp_iter_expDepthObs_le k N hp0 hp1 hq0 hq1 zero_le_one i {o}
    rw [expDepthObs_singleton_root, mul_one] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith) i)
  have hcomb := hmul_le.trans hupper
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg (-(N : ℝ)))
  have hcancel : Real.exp (-(N : ℝ)) * (Real.exp (N : ℝ) *
      ∑ y ∈ Finset.univ.filter (fun y : ↥(treeBall k N) ↦ y.1.depth = N),
        bernProb (stParam G i p q) (fun ω' ↦ HasDiscretePath G ω' 0 o i y)) =
      ∑ y ∈ Finset.univ.filter (fun y : ↥(treeBall k N) ↦ y.1.depth = N),
        bernProb (stParam G i p q) (fun ω' ↦ HasDiscretePath G ω' 0 o i y) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

end ExpDepthWeights

end ProbabilityTheory

end
