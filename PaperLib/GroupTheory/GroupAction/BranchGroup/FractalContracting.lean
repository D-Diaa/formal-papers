/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Fractal

/-!
# Very Strongly Fractal Subgroups and Rigid-Section Stabilization

This module develops very strongly fractal subgroups and rigid-section stabilization results for
rooted tree automorphism groups `TreeAut X`, together with the
Francoeur–Grigorchuk–Leemann–Nagnibeda rigid-section stabilization theorem and non-regular-branch
criteria, building on `PaperLib.GroupTheory.GroupAction.BranchGroup.Fractal`.

1. **Very strongly fractal subgroups and vertex-stabilizer sections**:
   API lemmas `TreeAut.vertexStabilizerSectionSubgroup_nil`,
   `TreeAut.vertexStabilizerSectionSubgroup_top`, and
   `TreeAut.IsFractal.exists_mem_vertexStabilizer_restrict_eq`; `TreeAut.IsVeryStronglyFractal`
   and its level-stabilizer section surjectivity characterization
   `TreeAut.isVeryStronglyFractal_iff_setOf_restrictLetter_eq`, the implication
   `TreeAut.IsVeryStronglyFractal.isFractal`, and concrete witnesses
   (`TreeAut.isVeryStronglyFractal_top`, `TreeAut.not_isVeryStronglyFractal_bot`).
2. **Weakly regular branch supplements and rigid-section stabilization**:
   `TreeAut.IsRegularBranchOver.ne_bot`, `TreeAut.isWeaklyRegularBranchOver_top`,
   `TreeAut.isWeaklyRegularBranch_top`, `TreeAut.not_isWeaklyRegularBranch_bot`,
   `TreeAut.rigidSectionSubgroup_top`, descending chain and normality properties of
   `rigidSectionSubgroup` for self-similar and fractal subgroups, the
   Francoeur–Grigorchuk–Leemann–Nagnibeda stabilization theorem
   `TreeAut.IsFractal.exists_normal_rigidSectionSubgroup_eq` and its regular-branch corollary
   `TreeAut.IsRegularBranchOver.exists_normal_rigidSectionSubgroup_eq_of_isFractal`, the
   unconditional non-regular-branch criterion
   `TreeAut.not_isRegularBranch_of_relIndex_iInf_rigidSectionSubgroup_eq_zero`, and the binary
   odometer witness `TreeAut.Fin2.not_isRegularBranch_zpowers_odometer`.

## Main definitions

* `TreeAut.IsVeryStronglyFractal`: predicate asserting that a subgroup of `TreeAut X` is
  self-similar, level-transitive, and has surjective single-letter restriction
  `levelStabilizer G (k + 1) → levelStabilizer G k` for all `k : ℕ` and `x : X`.

## Main results

* **Vertex-stabilizer sections and very strong fractality**:
  `TreeAut.vertexStabilizerSectionSubgroup_nil`, `TreeAut.vertexStabilizerSectionSubgroup_top`,
  `TreeAut.IsFractal.exists_mem_vertexStabilizer_restrict_eq`,
  `TreeAut.IsVeryStronglyFractal.setOf_restrictLetter_levelStabilizer_succ`,
  `TreeAut.isVeryStronglyFractal_iff_setOf_restrictLetter_eq`,
  `TreeAut.IsVeryStronglyFractal.isFractal`, `TreeAut.isVeryStronglyFractal_top`,
  `TreeAut.not_isVeryStronglyFractal_bot`.
* **Weakly regular branch supplements and rigid-section stabilization**:
  `TreeAut.IsRegularBranchOver.ne_bot`, `TreeAut.isWeaklyRegularBranchOver_top`,
  `TreeAut.isWeaklyRegularBranch_top`, `TreeAut.not_isWeaklyRegularBranch_bot`,
  `TreeAut.rigidSectionSubgroup_top`, `TreeAut.le_rigidSectionSubgroup_of_branchingProduct_le`,
  `TreeAut.IsSelfSimilar.rigidSectionSubgroup_append_le`,
  `TreeAut.IsSelfSimilar.rigidSectionSubgroup_cons_le`,
  `TreeAut.IsFractal.normal_rigidSectionSubgroup`,
  `TreeAut.IsFractal.rigidSectionSubgroup_eq_of_length_eq`,
  `TreeAut.IsFractal.exists_normal_rigidSectionSubgroup_eq`,
  `TreeAut.IsRegularBranchOver.exists_normal_rigidSectionSubgroup_eq_of_isFractal`,
  `TreeAut.relIndex_eq_zero_of_branchingProduct_le_of_relIndex_iInf_eq_zero`,
  `TreeAut.not_isRegularBranch_of_relIndex_iInf_rigidSectionSubgroup_eq_zero`,
  `TreeAut.Fin2.not_isRegularBranch_zpowers_odometer`.

## References

* L. Bartholdi, R. I. Grigorchuk, and Z. Šunić, *Branch groups*, in *Handbook of Algebra*,
  Vol. 3, North-Holland, Amsterdam, 2003, `doi:10.1016/s1570-7954(03)80078-5`.
* V. Nekrashevych, *Self-Similar Groups*, Mathematical Surveys and Monographs 117, American
  Mathematical Society, Providence, RI, 2005, `doi:10.1090/surv/117`.

## Tags

rooted tree automorphism, branch group, very strongly fractal, rigid section, self-similar group
-/

public section

namespace TreeAut

/-! ### 1. Very Strongly Fractal Subgroups and Vertex-Stabilizer Sections -/

section FractalSubgroups

variable {X : Type*}

/-- At the root word `[]`, `vertexStabilizerSectionSubgroup G []` coincides with `G`. -/
@[simp, grind =]
theorem vertexStabilizerSectionSubgroup_nil (G : Subgroup (TreeAut X)) :
    vertexStabilizerSectionSubgroup G [] = G := by
  ext h
  simp

/-- At any word `v`, `vertexStabilizerSectionSubgroup ⊤ v` equals `⊤`. -/
@[simp, grind =]
theorem vertexStabilizerSectionSubgroup_top (v : List X) :
    vertexStabilizerSectionSubgroup (⊤ : Subgroup (TreeAut X)) v = ⊤ := by
  rw [eq_top_iff]
  intro h _
  exact mem_vertexStabilizerSectionSubgroup_iff.mpr
    ⟨rigidLift v h, ⟨Subgroup.mem_top _, rigidLift_apply_self v h⟩, restrict_rigidLift_self v h⟩

/-- In a fractal subgroup $G \le \mathrm{Aut}(X^*)$, every element $h \in G$ arises as $g|_v$ for
some $g \in \mathrm{St}_G(v)$. -/
theorem IsFractal.exists_mem_vertexStabilizer_restrict_eq {G : Subgroup (TreeAut X)}
    (hG : IsFractal G) (v : List X) {h : TreeAut X} (hh : h ∈ G) :
    ∃ g ∈ vertexStabilizer G v, g.restrict v = h :=
  (isFractal_iff_forall_exists_mem_vertexStabilizer.mp hG).2 v h hh

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is very strongly fractal if it is self-similar,
level-transitive, and for every $k \in \mathbb{N}$ and $x \in X$, single-letter restriction at $x$
maps $\mathrm{St}_G(k + 1)$ onto $\mathrm{St}_G(k)$. -/
@[expose] def IsVeryStronglyFractal (G : Subgroup (TreeAut X)) : Prop :=
  IsSelfSimilar G ∧ IsLevelTransitive G ∧
    ∀ (k : ℕ) (x : X), ∀ h ∈ levelStabilizer G k,
      ∃ g ∈ levelStabilizer G (k + 1), g.restrictLetter x = h

/-- Definitional unfolding of `IsVeryStronglyFractal G`. -/
theorem isVeryStronglyFractal_def (G : Subgroup (TreeAut X)) :
    IsVeryStronglyFractal G =
      (IsSelfSimilar G ∧ IsLevelTransitive G ∧
        ∀ (k : ℕ) (x : X), ∀ h ∈ levelStabilizer G k,
          ∃ g ∈ levelStabilizer G (k + 1), g.restrictLetter x = h) := rfl

/-- `G` is very strongly fractal iff it is self-similar, level-transitive, and every element of
`levelStabilizer G k` lifts along `restrictLetter x` to `levelStabilizer G (k + 1)`. -/
theorem isVeryStronglyFractal_iff {G : Subgroup (TreeAut X)} :
    IsVeryStronglyFractal G ↔
      IsSelfSimilar G ∧ IsLevelTransitive G ∧
        ∀ (k : ℕ) (x : X), ∀ h ∈ levelStabilizer G k,
          ∃ g ∈ levelStabilizer G (k + 1), g.restrictLetter x = h := Iff.rfl

/-- Every very strongly fractal subgroup of `TreeAut X` is self-similar. -/
theorem IsVeryStronglyFractal.isSelfSimilar {G : Subgroup (TreeAut X)}
    (hG : IsVeryStronglyFractal G) : IsSelfSimilar G := hG.1

/-- Every very strongly fractal subgroup of `TreeAut X` is level-transitive. -/
theorem IsVeryStronglyFractal.isLevelTransitive {G : Subgroup (TreeAut X)}
    (hG : IsVeryStronglyFractal G) : IsLevelTransitive G := hG.2.1

/-- In a very strongly fractal subgroup `G`, every element of `levelStabilizer G k` lifts to
`levelStabilizer G (k + 1)` at any letter `x : X`. -/
theorem IsVeryStronglyFractal.exists_mem_levelStabilizer_succ_restrictLetter_eq
    {G : Subgroup (TreeAut X)} (hG : IsVeryStronglyFractal G) (k : ℕ) (x : X) {h : TreeAut X}
    (hh : h ∈ levelStabilizer G k) :
    ∃ g ∈ levelStabilizer G (k + 1), g.restrictLetter x = h :=
  hG.2.2 k x h hh

/-- For a self-similar subgroup $G \le \mathrm{Aut}(X^*)$, single-letter sections of
$\mathrm{St}_G(k + 1)$ lie in $\mathrm{St}_G(k)$. -/
theorem IsSelfSimilar.setOf_restrictLetter_levelStabilizer_succ_subset {G : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) (k : ℕ) (x : X) :
    {g.restrictLetter x | g ∈ levelStabilizer G (k + 1)} ⊆
      (levelStabilizer G k : Set (TreeAut X)) := by
  rintro _ ⟨g, hg, rfl⟩
  have hg' : g ∈ levelStabilizer G (1 + k) := by rwa [Nat.add_comm]
  exact ((hG.mem_levelStabilizer_add_iff 1 k).mp hg').2 (List.Vector.singletonEquiv x)

/-- For a very strongly fractal subgroup $G \le \mathrm{Aut}(X^*)$, the set of single-letter
sections $\{g|_x \mid g \in \mathrm{St}_G(k + 1)\}$ equals $\mathrm{St}_G(k)$ for all
$k \in \mathbb{N}$ and $x \in X$. -/
theorem IsVeryStronglyFractal.setOf_restrictLetter_levelStabilizer_succ
    {G : Subgroup (TreeAut X)} (hG : IsVeryStronglyFractal G) (k : ℕ) (x : X) :
    {g.restrictLetter x | g ∈ levelStabilizer G (k + 1)} =
      (levelStabilizer G k : Set (TreeAut X)) :=
  Set.Subset.antisymm (hG.isSelfSimilar.setOf_restrictLetter_levelStabilizer_succ_subset k x)
    (fun _ hh ↦ hG.exists_mem_levelStabilizer_succ_restrictLetter_eq k x hh)

/-- Set-equality characterization of very strongly fractal subgroups via
$\{g|_x \mid g \in \mathrm{St}_G(k + 1)\} = \mathrm{St}_G(k)$. -/
theorem isVeryStronglyFractal_iff_setOf_restrictLetter_eq {G : Subgroup (TreeAut X)} :
    IsVeryStronglyFractal G ↔
      IsSelfSimilar G ∧ IsLevelTransitive G ∧
        ∀ (k : ℕ) (x : X),
          {g.restrictLetter x | g ∈ levelStabilizer G (k + 1)} =
            (levelStabilizer G k : Set (TreeAut X)) :=
  ⟨fun hG ↦ ⟨hG.isSelfSimilar, hG.isLevelTransitive,
      hG.setOf_restrictLetter_levelStabilizer_succ⟩,
    fun ⟨hself, htrans, hset⟩ ↦ ⟨hself, htrans, fun k x h hh ↦ by
      have hmem : h ∈ {g.restrictLetter x | g ∈ levelStabilizer G (k + 1)} :=
        (hset k x).symm ▸ hh
      exact hmem⟩⟩

/-- Every very strongly fractal subgroup $G \le \mathrm{Aut}(X^*)$ is fractal. -/
theorem IsVeryStronglyFractal.isFractal {G : Subgroup (TreeAut X)}
    (hG : IsVeryStronglyFractal G) : IsFractal G := by
  refine isFractal_iff_forall_singleton.mpr ⟨hG.isSelfSimilar, fun x ↦ ?_⟩
  refine le_antisymm (hG.isSelfSimilar.vertexStabilizerSectionSubgroup_le [x]) (fun h hh ↦ ?_)
  have hh0 : h ∈ levelStabilizer G 0 := by rwa [levelStabilizer_zero]
  obtain ⟨g, hg1, rfl⟩ := hG.exists_mem_levelStabilizer_succ_restrictLetter_eq 0 x hh0
  exact mem_vertexStabilizerSectionSubgroup_iff.mpr
    ⟨g, levelStabilizer_le_vertexStabilizer G [x] hg1, rfl⟩

/-- Over any alphabet $X$, the full tree automorphism group $\top \le \mathrm{Aut}(X^*)$ is very
strongly fractal. -/
theorem isVeryStronglyFractal_top : IsVeryStronglyFractal (⊤ : Subgroup (TreeAut X)) := by
  refine ⟨isSelfSimilar_top, isLevelTransitive_top, fun k x h hh ↦ ?_⟩
  refine ⟨rigidLift [x] h, ?_, ?_⟩
  · rw [mem_levelStabilizer_iff_forall_length_le] at hh ⊢
    refine ⟨Subgroup.mem_top _, fun u hu ↦ ?_⟩
    by_cases hp : [x] <+: u
    · obtain ⟨w, rfl⟩ := hp
      have hw : w.length ≤ k := by
        rw [List.length_append, List.length_singleton] at hu
        omega
      rw [rigidLift_apply_append, hh.2 w hw]
    · exact rigidLift_apply_of_not_prefix hp h
  · rw [restrictLetter_def, restrict_rigidLift_self]

/-- Over a nontrivial alphabet $X$, the trivial subgroup $\bot \le \mathrm{Aut}(X^*)$ is not very
strongly fractal. -/
theorem not_isVeryStronglyFractal_bot [Nontrivial X] :
    ¬ IsVeryStronglyFractal (⊥ : Subgroup (TreeAut X)) :=
  fun h ↦ not_isLevelTransitive_bot h.isLevelTransitive

end FractalSubgroups

/-! ### 2. Weakly Regular Branch Supplements and Rigid Section Stabilization -/

section RigidSectionStabilization

variable {X : Type*}

/-- Over a nontrivial alphabet $X$, the branching subgroup $K$ of any regular branch group $G$ over
$K$ is nontrivial (`K ≠ ⊥`). -/
theorem IsRegularBranchOver.ne_bot [Nontrivial X] {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : K ≠ ⊥ := by
  have hinf := h.infinite_right
  rintro rfl
  exact hinf.false

/-- Over a nontrivial alphabet $X$, $\top \le \mathrm{Aut}(X^*)$ is weakly regular branch over
itself. -/
theorem isWeaklyRegularBranchOver_top [Nontrivial X] :
    IsWeaklyRegularBranchOver (⊤ : Subgroup (TreeAut X)) ⊤ :=
  ⟨isLevelTransitive_top, le_rfl, top_ne_bot, le_top⟩

/-- Over a nontrivial alphabet $X$, $\top \le \mathrm{Aut}(X^*)$ is weakly regular branch. -/
theorem isWeaklyRegularBranch_top [Nontrivial X] :
    IsWeaklyRegularBranch (⊤ : Subgroup (TreeAut X)) :=
  isWeaklyRegularBranchOver_top.isWeaklyRegularBranch

/-- Over a nontrivial alphabet $X$, the trivial subgroup $\bot \le \mathrm{Aut}(X^*)$ is not weakly
regular branch. -/
theorem not_isWeaklyRegularBranch_bot [Nontrivial X] :
    ¬ IsWeaklyRegularBranch (⊥ : Subgroup (TreeAut X)) :=
  fun ⟨_, hK⟩ ↦ not_isLevelTransitive_bot hK.isLevelTransitive

/-- At any word `v`, `rigidSectionSubgroup ⊤ v` equals `⊤`. -/
@[simp, grind =]
theorem rigidSectionSubgroup_top (v : List X) :
    rigidSectionSubgroup (⊤ : Subgroup (TreeAut X)) v = ⊤ := by
  rw [rigidSectionSubgroup_eq_comap, Subgroup.comap_top]

/-- If $K \le G$ satisfies $\psi_1^{-1}(K^X) \le K$, then $K \le S_G(v)$ for every word
$v \in X^*$. -/
theorem le_rigidSectionSubgroup_of_branchingProduct_le {G K : Subgroup (TreeAut X)}
    (hKG : K ≤ G) (hbranch : branchingProduct K ≤ K) (v : List X) :
    K ≤ rigidSectionSubgroup G v := by
  rw [rigidSectionSubgroup_eq_comap]
  exact fun _ hk ↦ hKG (rigidLift_mem_of_branchingProduct_le hbranch v hk)

/-- For a self-similar subgroup $G \le \mathrm{Aut}(X^*)$, rigid section subgroups are antitone
with respect to left word concatenation: $S_G(u v) \le S_G(v)$. -/
theorem IsSelfSimilar.rigidSectionSubgroup_append_le {G : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) (u v : List X) :
    rigidSectionSubgroup G (u ++ v) ≤ rigidSectionSubgroup G v := by
  rw [rigidSectionSubgroup_eq_comap, rigidSectionSubgroup_eq_comap]
  intro h hh
  rw [Subgroup.mem_comap, rigidLift_append_apply] at hh
  have hres := (isSelfSimilar_iff.mp hG) _ hh u
  rwa [restrict_rigidLift_self] at hres

/-- For a self-similar subgroup $G \le \mathrm{Aut}(X^*)$, prepending a letter shrinks the rigid
section subgroup: $S_G(x :: v) \le S_G(v)$. -/
theorem IsSelfSimilar.rigidSectionSubgroup_cons_le {G : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) (x : X) (v : List X) :
    rigidSectionSubgroup G (x :: v) ≤ rigidSectionSubgroup G v := by
  rw [← List.singleton_append]
  exact hG.rigidSectionSubgroup_append_le [x] v

/-- For a fractal subgroup $G \le \mathrm{Aut}(X^*)$, every rigid section subgroup $S_G(v)$ is
normal inside $G$. -/
theorem IsFractal.normal_rigidSectionSubgroup {G : Subgroup (TreeAut X)}
    (hG : IsFractal G) (v : List X) : ((rigidSectionSubgroup G v).subgroupOf G).Normal := by
  refine ⟨fun a ha b ↦ ?_⟩
  rw [Subgroup.mem_subgroupOf, rigidSectionSubgroup_eq_comap, Subgroup.mem_comap] at ha ⊢
  obtain ⟨g, ⟨hgG, hgv⟩, hgres⟩ := hG.exists_mem_vertexStabilizer_restrict_eq v b.2
  change rigidLift v (b.1 * a.1 * b.1⁻¹) ∈ G
  have hconj := conj_rigidLift g v a.1
  rw [hgv, hgres] at hconj
  rw [← hconj]
  exact G.mul_mem (G.mul_mem hgG ha) (G.inv_mem hgG)

/-- For a fractal and level-transitive subgroup $G \le \mathrm{Aut}(X^*)$, the rigid section
subgroup $S_G(v)$ depends only on the word length $|v|$: $|u| = |v| \implies S_G(u) = S_G(v)$. -/
theorem IsFractal.rigidSectionSubgroup_eq_of_length_eq {G : Subgroup (TreeAut X)}
    (hG : IsFractal G) (htrans : IsLevelTransitive G) {u v : List X}
    (huv : u.length = v.length) :
    rigidSectionSubgroup G u = rigidSectionSubgroup G v := by
  obtain ⟨⟨g, hgG⟩, hgw⟩ := (htrans u.length).exists_smul_eq ⟨u, rfl⟩ ⟨v, huv.symm⟩
  have hgw_list : g u = v := congrArg List.Vector.toList hgw
  have heq := hG.isSelfSimilar.rigidSectionSubgroup_apply_eq_of_normal
    (hG.normal_rigidSectionSubgroup u) hgG
  exact (hgw_list ▸ heq).symm

private theorem exists_forall_eq_of_antitone_nat {f : ℕ → ℕ} (hf : Antitone f) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → f k = f k₀ := by
  obtain ⟨k₀, hk₀⟩ := Nat.sInf_mem (Set.range_nonempty f)
  exact ⟨k₀, fun k hk ↦ le_antisymm (hf hk) (hk₀ ▸ Nat.sInf_le ⟨k, rfl⟩)⟩

/-- **Francoeur–Grigorchuk–Leemann–Nagnibeda rigid-section stabilization**: if
$G \le \mathrm{Aut}(X^*)$ is fractal and level-transitive and $K \le G$ has finite relative index
$[G : K] \ne 0$ and satisfies $\psi_1^{-1}(K^X) \le K$, then there exist $k_0 \in \mathbb{N}$ and
a subgroup $L$ normal and of finite relative index in $G$ with $K \le L \le G$ such that
$S_G(v) = L$ for all words $v \in X^*$ of length $|v| \ge k_0$. -/
theorem IsFractal.exists_normal_rigidSectionSubgroup_eq {G : Subgroup (TreeAut X)}
    (hG : IsFractal G) (htrans : IsLevelTransitive G) {K : Subgroup (TreeAut X)}
    (hKG : K ≤ G) (hfin : K.relIndex G ≠ 0) (hbranch : branchingProduct K ≤ K) :
    ∃ (k₀ : ℕ) (L : Subgroup (TreeAut X)),
      K ≤ L ∧ L ≤ G ∧ (L.subgroupOf G).Normal ∧ L.relIndex G ≠ 0 ∧
        ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ v : List X, v.length = k → rigidSectionSubgroup G v = L := by
  by_cases hX : IsEmpty X
  · refine ⟨0, G, hKG, le_rfl, ?_, by simp, fun {_} _ v _ ↦ ?_⟩
    · rw [Subgroup.subgroupOf_self]
      infer_instance
    · rcases v with _ | ⟨x, _⟩
      · exact rigidSectionSubgroup_nil G
      · exact hX.elim x
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hX
    let S : ℕ → Subgroup (TreeAut X) := fun k ↦ rigidSectionSubgroup G (List.replicate k x₀)
    have hKS : ∀ k : ℕ, K ≤ S k :=
      fun k ↦ le_rigidSectionSubgroup_of_branchingProduct_le hKG hbranch _
    have hSG : ∀ k : ℕ, S k ≤ G := fun k ↦ hG.isSelfSimilar.rigidSectionSubgroup_le _
    have hS_anti : Antitone S := antitone_nat_of_succ_le fun k ↦ by
      dsimp [S]
      rw [List.replicate_succ]
      exact hG.isSelfSimilar.rigidSectionSubgroup_cons_le x₀ (List.replicate k x₀)
    have hK_rel_ne : ∀ k : ℕ, K.relIndex (S k) ≠ 0 :=
      fun k ↦ mt (Subgroup.relIndex_eq_zero_of_le_right (hSG k)) hfin
    have hf_anti : Antitone (fun k ↦ K.relIndex (S k)) :=
      fun m n hmn ↦ Subgroup.relIndex_le_of_le_right (hS_anti hmn) (hK_rel_ne m)
    obtain ⟨k₀, hk₀⟩ := exists_forall_eq_of_antitone_nat hf_anti
    refine ⟨k₀, S k₀, hKS k₀, hSG k₀, hG.normal_rigidSectionSubgroup _,
      mt (Subgroup.relIndex_eq_zero_of_le_left (hKS k₀)) hfin, fun {k} hk v hv ↦ ?_⟩
    have hSk_eq : S k = S k₀ := by
      refine le_antisymm (hS_anti hk) ?_
      rw [← Subgroup.relIndex_eq_one]
      have hmul := Subgroup.relIndex_mul_relIndex K (S k) (S k₀) (hKS k) (hS_anti hk)
      rw [hk₀ k hk] at hmul
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero (hK_rel_ne k₀)) (hmul.trans (mul_one _).symm)
    have hv_eq : rigidSectionSubgroup G v = S k :=
      hG.rigidSectionSubgroup_eq_of_length_eq htrans (hv.trans List.length_replicate.symm)
    exact hv_eq.trans hSk_eq

/-- For a fractal subgroup $G \le \mathrm{Aut}(X^*)$ that is regular branch over $K$, there exist
$k_0 \in \mathbb{N}$ and a normal finite-index subgroup $L \trianglelefteq G$ with
$K \le L \le G$ such that $S_G(v) = L$ for all words $v \in X^*$ of length $|v| \ge k_0$. -/
theorem IsRegularBranchOver.exists_normal_rigidSectionSubgroup_eq_of_isFractal
    {G K : Subgroup (TreeAut X)} (hbr : IsRegularBranchOver G K) (hfrac : IsFractal G) :
    ∃ (k₀ : ℕ) (L : Subgroup (TreeAut X)),
      K ≤ L ∧ L ≤ G ∧ (L.subgroupOf G).Normal ∧ L.relIndex G ≠ 0 ∧
        ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ v : List X, v.length = k → rigidSectionSubgroup G v = L :=
  hfrac.exists_normal_rigidSectionSubgroup_eq hbr.isLevelTransitive hbr.le
    hbr.relIndex_ne_zero hbr.branchingProduct_le

/-- Unconditional infinite-index obstruction: if $x_0 \in X$ and the intersection
$\bigcap_{k \in \mathbb{N}} S_G(x_0^k)$ has infinite relative index in $G$ (`relIndex = 0`), then
every subgroup $K \le G$ satisfying $\psi_1^{-1}(K^X) \le K$ also has `K.relIndex G = 0`. -/
theorem relIndex_eq_zero_of_branchingProduct_le_of_relIndex_iInf_eq_zero
    {G K : Subgroup (TreeAut X)} (x₀ : X)
    (hInf : (⨅ k : ℕ, rigidSectionSubgroup G (List.replicate k x₀)).relIndex G = 0)
    (hKG : K ≤ G) (hbranch : branchingProduct K ≤ K) :
    K.relIndex G = 0 :=
  Subgroup.relIndex_eq_zero_of_le_left
    (le_iInf fun k ↦
      le_rigidSectionSubgroup_of_branchingProduct_le hKG hbranch (List.replicate k x₀))
    hInf

/-- Unconditional non-regular-branch criterion: if $x_0 \in X$ and
$\bigcap_{k \in \mathbb{N}} S_G(x_0^k)$ has infinite relative index in $G$ (`relIndex = 0`), then
$G$ is not a regular branch group. -/
theorem not_isRegularBranch_of_relIndex_iInf_rigidSectionSubgroup_eq_zero
    {G : Subgroup (TreeAut X)} (x₀ : X)
    (hInf : (⨅ k : ℕ, rigidSectionSubgroup G (List.replicate k x₀)).relIndex G = 0) :
    ¬ IsRegularBranch G :=
  fun ⟨_, hK⟩ ↦ hK.relIndex_ne_zero
    (relIndex_eq_zero_of_branchingProduct_le_of_relIndex_iInf_eq_zero x₀ hInf
      hK.le hK.branchingProduct_le)

namespace Fin2

/-- On the binary tree, the fractal cyclic subgroup $\langle \tau \rangle$ generated by the
binary odometer is not a regular branch group (witnessing
`not_isRegularBranch_of_relIndex_iInf_rigidSectionSubgroup_eq_zero`). -/
theorem not_isRegularBranch_zpowers_odometer :
    ¬ IsRegularBranch (Subgroup.zpowers odometer) := by
  apply not_isRegularBranch_of_relIndex_iInf_rigidSectionSubgroup_eq_zero (0 : Fin 2)
  have h0 : rigidSectionSubgroup (Subgroup.zpowers odometer) [0] = ⊥ := by
    rw [eq_bot_iff]
    intro h hh
    obtain ⟨g, hg, rfl⟩ := mem_rigidSectionSubgroup_iff.mp hh
    rw [rigidVertexStabilizer_zpowers_odometer_singleton_zero, Subgroup.mem_bot] at hg
    rw [hg, one_restrict, Subgroup.mem_bot]
  have hbot : (⨅ k : ℕ, rigidSectionSubgroup (Subgroup.zpowers odometer)
      (List.replicate k (0 : Fin 2))) = ⊥ :=
    eq_bot_iff.mpr ((iInf_le _ 1).trans h0.le)
  have : Infinite (Subgroup.zpowers odometer) :=
    isSphericallyTransitive_odometer.isLevelTransitive_zpowers.infinite
  rw [hbot, Subgroup.relIndex_bot_left]
  exact Nat.card_eq_zero_of_infinite

end Fin2

end RigidSectionStabilization

end TreeAut
