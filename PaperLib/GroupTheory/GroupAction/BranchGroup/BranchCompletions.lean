/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Fractal
public import PaperLib.GroupTheory.Profinite.InverseLimit
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

import TauCeti.Topology.Algebra.Group.Profinite.Completion

/-!
# Level-$k$ Section Decompositions, Branch Witness, and Profinite Completions

Develops normality of `TreeAut.levelRigidStabilizer` inside `levelStabilizer`, level-$k$ section
decompositions via `TreeAut.geometricProductLift`, the trivial-subgroup non-branch witness
`PaperLib.TreeAut.not_isBranch_bot`, and the congruence, branch, and profinite completions
(together with their kernels and the congruence subgroup property) for subgroups
`G : Subgroup (TreeAut X)`, building on `PaperLib.GroupTheory.GroupAction.BranchGroup.Fractal` and
`PaperLib.GroupTheory.Profinite.InverseLimit`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.TreeAut.levelSectionEquiv`, `PaperLib.TreeAut.levelSectionHom`: level-$k$ section
  isomorphism $\mathrm{St}_{\mathrm{Aut}(X^*)}(k) \xrightarrow{\sim} \mathrm{Aut}(X^*)^{X^k}$
  (with inverse `TreeAut.geometricProductLift`) and its restriction to $\mathrm{St}_G(k)$.
- `PaperLib.TreeAut.DiscreteQuotientGrp`, `PaperLib.TreeAut.discreteQuotientMk`: discrete-topology
  type synonym for a quotient group $H / N$ and canonical quotient homomorphism.
- `PaperLib.TreeAut.congruenceQuotientSeq`, `PaperLib.TreeAut.congruenceCompletion`: inverse
  sequence $(G / \mathrm{St}_G(k))_{k \in \mathbb{N}}$ and congruence completion
  $\overline{G}^{\mathrm{cong}}$.
- `PaperLib.TreeAut.branchQuotientSeq`, `PaperLib.TreeAut.branchCompletion`: inverse sequence
  $(G / \mathrm{Rist}_G(k))_{k \in \mathbb{N}}$ and branch completion
  $\overline{G}^{\mathrm{br}}$.
- `PaperLib.TreeAut.rigidQuotientSeq`, `PaperLib.TreeAut.rigidQuotientShiftSeq`: inverse sequence
  $(\mathrm{St}_G(k) / \mathrm{Rist}_G(k))_{k \in \mathbb{N}}$ and its positive-level shift.
- `PaperLib.TreeAut.branchToCongruenceHom`, `PaperLib.TreeAut.rigidKernel`: canonical continuous
  homomorphism $\overline{G}^{\mathrm{br}} \to \overline{G}^{\mathrm{cong}}$ and its kernel.
- `PaperLib.TreeAut.profiniteToCongruenceHom`, `PaperLib.TreeAut.profiniteToBranchHom`,
  `PaperLib.TreeAut.congruenceKernel`, `PaperLib.TreeAut.branchKernel`: profinite comparison
  homomorphisms and their kernels.
- `PaperLib.TreeAut.HasCongruenceSubgroupProperty`: predicate asserting every finite-index subgroup
  of $G$ contains some level stabilizer $\mathrm{St}_G(k)$.

## Main results

- `PaperLib.TreeAut.instNormalLevelRigidStabilizerSubgroupOfLevelStabilizer`,
  `PaperLib.TreeAut.levelSectionHom_injective`,
  `PaperLib.TreeAut.quotientLevelStabilizerMulEquivMapTruncHom`,
  `PaperLib.TreeAut.natCard_map_truncHom_eq_relIndex`: section decomposition, normality of rigid
  level stabilizers in level stabilizers, and truncation index identity.
- `PaperLib.TreeAut.not_isBranch_bot`: over a nontrivial alphabet $X$, $\bot$ is not branch.
- `PaperLib.TreeAut.branchToCongruenceHom_surjective`,
  `PaperLib.TreeAut.rigidKernelContinuousMulEquiv`,
  `PaperLib.TreeAut.rigidQuotientSeqShiftContinuousMulEquiv`,
  `PaperLib.TreeAut.congruenceCompletionContinuousMulEquivTopologicalClosure`: topological group
  isomorphisms identifying the congruence completion with the topological closure and the rigid
  kernel with $\varprojlim_k \mathrm{St}_G(k) / \mathrm{Rist}_G(k)$.
- `PaperLib.TreeAut.profiniteToCongruenceHom_surjective`,
  `PaperLib.TreeAut.profiniteToBranchHom_surjective`,
  `PaperLib.TreeAut.branchToCongruenceHom_comp_profiniteToBranchHom`: surjectivity and
  factorization of the profinite completion maps.
- `PaperLib.TreeAut.congruenceKernel_eq_bot_iff`, `PaperLib.TreeAut.branchKernel_eq_bot_iff`,
  `PaperLib.TreeAut.rigidKernel_eq_bot_iff`,
  `PaperLib.TreeAut.hasCongruenceSubgroupProperty_iff_branchKernel_and_rigidKernel`: exact
  kernel characterizations and decomposition of the congruence subgroup property.
- `PaperLib.TreeAut.rigidKernel_top_eq_bot`,
  `PaperLib.TreeAut.hasCongruenceSubgroupProperty_of_finite`,
  `PaperLib.TreeAut.exists_nontrivial_hasCongruenceSubgroupProperty_fin2`,
  `PaperLib.TreeAut.not_hasCongruenceSubgroupProperty_zpowers_odometer`,
  `PaperLib.TreeAut.congruenceKernel_zpowers_odometer_ne_bot`: positive and negative witnesses.

## References

* L. Bartholdi, R. I. Grigorchuk, and Z. Šunić, *Branch groups*, in *Handbook of Algebra*,
  Vol. 3, North-Holland, Amsterdam, 2003, `doi:10.1016/s1570-7954(03)80078-5`.
* R. I. Grigorchuk, *Just infinite branch groups*, in *New Horizons in Pro-$p$ Groups*,
  Progress in Mathematics 184, Birkhäuser, Boston, 2000, `doi:10.1007/978-1-4612-1380-2_4`.
* V. Nekrashevych, *Self-Similar Groups*, Mathematical Surveys and Monographs 117, American
  Mathematical Society, Providence, RI, 2005, `doi:10.1090/surv/117`.
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer-Verlag, Berlin, 2010,
  `doi:10.1007/978-3-642-01642-4`.
* J. S. Wilson, *Profinite Groups*, Clarendon Press, Oxford, 1998,
  `doi:10.1093/oso/9780198500827.001.0001`.

## Tags

rooted tree automorphism, branch group, congruence completion, branch completion, rigid kernel,
congruence subgroup property
-/

public section

open Filter Topology TreeAut

namespace PaperLib.TreeAut

/-! ### 1. Level-$k$ Section Decomposition and Rigid Stabilizer Normality -/

section LevelSectionDecomposition

variable {X : Type*}

/-- For every subgroup $G \le \mathrm{Aut}(X^*)$ and $k \in \mathbb{N}$, $\mathrm{Rist}_G(k)$ is
normal inside $\mathrm{St}_G(k)$. -/
instance instNormalLevelRigidStabilizerSubgroupOfLevelStabilizer (G : Subgroup (TreeAut X))
    (k : ℕ) : ((levelRigidStabilizer G k).subgroupOf (levelStabilizer G k)).Normal :=
  ⟨fun a ha b ↦ (instNormalLevelRigidStabilizerSubgroupOf G k).conj_mem
    ⟨a.1, levelStabilizer_le G k a.2⟩ ha ⟨b.1, levelStabilizer_le G k b.2⟩⟩

/-- Level-$k$ section isomorphism $\psi_k : \mathrm{St}_{\mathrm{Aut}(X^*)}(k) \xrightarrow{\sim}
\mathrm{Aut}(X^*)^{X^k}$ sending $g \mapsto (v \mapsto g|_v)$, with explicit recursive inverse
`TreeAut.geometricProductLift`. -/
@[expose] def levelSectionEquiv (k : ℕ) :
    levelStabilizer (⊤ : Subgroup (TreeAut X)) k ≃* (List.Vector X k → TreeAut X) where
  toFun g v := g.1.restrict v.toList
  invFun f := ⟨geometricProductLift k f, geometricProductLift_mem_levelStabilizer k f⟩
  left_inv g := Subtype.ext (geometricProductLift_restrict_eq g.2)
  right_inv f := funext (restrict_geometricProductLift k f)
  map_mul' g₁ g₂ := funext fun v ↦ by
    change (g₁.1 * g₂.1).restrict v.toList = g₁.1.restrict v.toList * g₂.1.restrict v.toList
    rw [restrict_mul,
      (mem_levelStabilizer_iff_forall_length_eq.mp g₂.2).2 v.toList v.toList_length]

/-- Evaluation of `levelSectionEquiv k` at `g` and `v` is the section `g.1.restrict v.toList`. -/
@[simp, grind =]
theorem levelSectionEquiv_apply (k : ℕ) (g : levelStabilizer (⊤ : Subgroup (TreeAut X)) k)
    (v : List.Vector X k) : levelSectionEquiv k g v = g.1.restrict v.toList := rfl

/-- The underlying automorphism of `(levelSectionEquiv k).symm f` is `geometricProductLift k f`. -/
@[simp, grind =]
theorem levelSectionEquiv_symm_apply_coe (k : ℕ) (f : List.Vector X k → TreeAut X) :
    ((levelSectionEquiv k).symm f : TreeAut X) = geometricProductLift k f := rfl

/-- Level-$k$ section homomorphism $\psi_k : \mathrm{St}_G(k) \to \mathrm{Aut}(X^*)^{X^k}$ sending
$g \mapsto (v \mapsto g|_v)$. -/
@[expose] def levelSectionHom (G : Subgroup (TreeAut X)) (k : ℕ) :
    levelStabilizer G k →* (List.Vector X k → TreeAut X) :=
  (levelSectionEquiv k).toMonoidHom.comp (Subgroup.inclusion (levelStabilizer_mono le_top k))

/-- Evaluation of `levelSectionHom G k` at `g` and `v` is `g.1.restrict v.toList`. -/
@[simp, grind =]
theorem levelSectionHom_apply (G : Subgroup (TreeAut X)) (k : ℕ) (g : levelStabilizer G k)
    (v : List.Vector X k) : levelSectionHom G k g v = g.1.restrict v.toList := rfl

/-- The level-$k$ section homomorphism `levelSectionHom G k` is injective. -/
theorem levelSectionHom_injective (G : Subgroup (TreeAut X)) (k : ℕ) :
    Function.Injective (levelSectionHom G k) :=
  (levelSectionEquiv k).injective.comp (Subgroup.inclusion_injective _)

/-- Canonical isomorphism $G / \mathrm{St}_G(k) \xrightarrow{\sim} \mathrm{res}_k(G)$ induced by
the depth-$k$ truncation homomorphism. -/
@[expose] noncomputable def quotientLevelStabilizerMulEquivMapTruncHom
    (G : Subgroup (TreeAut X)) (k : ℕ) :
    (G ⧸ (levelStabilizer G k).subgroupOf G) ≃* G.map (TreeAut.truncHom k) :=
  let φ : G →* TruncatedTreeAut X k := (TreeAut.truncHom k).comp G.subtype
  have hker : φ.ker = (levelStabilizer G k).subgroupOf G := by
    ext ⟨g, hg⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_levelStabilizer_iff_truncHom]
    exact (and_iff_right hg).symm
  have hrange : φ.range = G.map (TreeAut.truncHom k) := by ext p; simp [φ]
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hrange))

/-- Evaluation of `quotientLevelStabilizerMulEquivMapTruncHom G k` on a coset `QuotientGroup.mk g`.
-/
@[simp, grind =]
theorem quotientLevelStabilizerMulEquivMapTruncHom_mk_coe (G : Subgroup (TreeAut X)) (k : ℕ)
    (g : G) :
    ((quotientLevelStabilizerMulEquivMapTruncHom G k (QuotientGroup.mk g) :
      G.map (TreeAut.truncHom k)) : TruncatedTreeAut X k) = TreeAut.truncHom k g.1 := rfl

/-- The cardinality of the depth-$k$ truncation image $\mathrm{res}_k(G)$ equals the relative
index $[G : \mathrm{St}_G(k)]$. -/
theorem natCard_map_truncHom_eq_relIndex (G : Subgroup (TreeAut X)) (k : ℕ) :
    Nat.card (G.map (TreeAut.truncHom k)) = (levelStabilizer G k).relIndex G := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  exact Nat.card_congr (quotientLevelStabilizerMulEquivMapTruncHom G k).toEquiv.symm

end LevelSectionDecomposition

/-! ### 2. Branch-Group Non-Example -/

section BranchWitness

variable {X : Type*}

/-- Over a nontrivial alphabet $X$, $\bot \le \mathrm{Aut}(X^*)$ is not a branch group. -/
theorem not_isBranch_bot [Nontrivial X] : ¬ IsBranch (⊥ : Subgroup (TreeAut X)) :=
  fun h ↦ not_isLevelTransitive_bot h.isLevelTransitive

end BranchWitness

/-! ### 3. Congruence, Branch, and Profinite Completions and Kernels -/

section Completions

variable {X : Type*}

/-- Type synonym equipping a quotient $H / N$ with the discrete topology (without leaking a global
`TopologicalSpace` instance onto `H ⧸ N`). -/
@[expose] def DiscreteQuotientGrp (H : Type*) [Group H] (N : Subgroup H) : Type _ := H ⧸ N

/-- Group structure on `DiscreteQuotientGrp H N`. -/
instance instGroupDiscreteQuotientGrp (H : Type*) [Group H] (N : Subgroup H) [N.Normal] :
    Group (DiscreteQuotientGrp H N) := inferInstanceAs (Group (H ⧸ N))

/-- Discrete topology on `DiscreteQuotientGrp H N`. -/
instance instTopologicalSpaceDiscreteQuotientGrp (H : Type*) [Group H] (N : Subgroup H) :
    TopologicalSpace (DiscreteQuotientGrp H N) := ⊥

/-- `DiscreteQuotientGrp H N` carries the discrete topology. -/
instance instDiscreteTopologyDiscreteQuotientGrp (H : Type*) [Group H] (N : Subgroup H) :
    DiscreteTopology (DiscreteQuotientGrp H N) := ⟨rfl⟩

/-- `DiscreteQuotientGrp H N` is a topological group in the discrete topology. -/
instance instIsTopologicalGroupDiscreteQuotientGrp (H : Type*) [Group H] (N : Subgroup H)
    [N.Normal] : IsTopologicalGroup (DiscreteQuotientGrp H N) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- `DiscreteQuotientGrp H N` is finite whenever `N` has finite index in `H`. -/
instance instFiniteDiscreteQuotientGrp (H : Type*) [Group H] (N : Subgroup H)
    [N.FiniteIndex] : Finite (DiscreteQuotientGrp H N) := inferInstanceAs (Finite (H ⧸ N))

/-- Canonical quotient homomorphism $H \to \mathrm{DiscreteQuotientGrp}\,H\,N$. -/
@[expose] def discreteQuotientMk {H : Type*} [Group H] (N : Subgroup H) [N.Normal] :
    H →* DiscreteQuotientGrp H N := QuotientGroup.mk' N

/-- `discreteQuotientMk N` is surjective. -/
theorem discreteQuotientMk_surjective {H : Type*} [Group H] (N : Subgroup H) [N.Normal] :
    Function.Surjective (discreteQuotientMk N) := QuotientGroup.mk'_surjective N

/-- The kernel of `discreteQuotientMk N` is `N`. -/
@[simp, grind =]
theorem ker_discreteQuotientMk {H : Type*} [Group H] (N : Subgroup H) [N.Normal] :
    (discreteQuotientMk N).ker = N := QuotientGroup.ker_mk' N

/-- `discreteQuotientMk N h = 1` if and only if `h ∈ N`. -/
@[simp, grind =]
theorem discreteQuotientMk_eq_one_iff {H : Type*} [Group H] (N : Subgroup H) [N.Normal] (h : H) :
    discreteQuotientMk N h = 1 ↔ h ∈ N := QuotientGroup.eq_one_iff h

/-- Inverse group sequence $(G / \mathrm{St}_G(k))_{k \in \mathbb{N}}$ of discrete congruence
quotients of $G \le \mathrm{Aut}(X^*)$. -/
abbrev congruenceQuotientSeq (G : Subgroup (TreeAut X)) : ProfiniteGrp.InverseGroupSeq where
  obj k := DiscreteQuotientGrp G ((levelStabilizer G k).subgroupOf G)
  bond k := QuotientGroup.map _ _ (MonoidHom.id G)
    (Subgroup.subgroupOf_mono G (levelStabilizer_antitone G (Nat.le_succ k)))

/-- The congruence completion $\overline{G}^{\mathrm{cong}} := \varprojlim_k G / \mathrm{St}_G(k)$
of a subgroup $G \le \mathrm{Aut}(X^*)$. -/
abbrev congruenceCompletion (G : Subgroup (TreeAut X)) : Type _ := (congruenceQuotientSeq G).Limit

/-- Every single-step bonding homomorphism of `congruenceQuotientSeq G` is surjective. -/
theorem congruenceQuotientSeq_bond_surjective (G : Subgroup (TreeAut X)) (k : ℕ) :
    Function.Surjective ((congruenceQuotientSeq G).bond k) := fun q ↦ by
  obtain ⟨g, rfl⟩ := discreteQuotientMk_surjective ((levelStabilizer G k).subgroupOf G) q
  exact ⟨discreteQuotientMk ((levelStabilizer G (k + 1)).subgroupOf G) g, rfl⟩

/-- Over a finite alphabet $X$, `congruenceCompletion G` is compact. -/
instance instCompactSpaceCongruenceCompletion [Finite X] (G : Subgroup (TreeAut X)) :
    CompactSpace (congruenceCompletion G) :=
  ProfiniteGrp.InverseGroupSeq.compactSpace_of_discrete_finite

/-- Inverse group sequence $(G / \mathrm{Rist}_G(k))_{k \in \mathbb{N}}$ of discrete branch
quotients of $G \le \mathrm{Aut}(X^*)$. -/
abbrev branchQuotientSeq (G : Subgroup (TreeAut X)) : ProfiniteGrp.InverseGroupSeq where
  obj k := DiscreteQuotientGrp G ((levelRigidStabilizer G k).subgroupOf G)
  bond k := QuotientGroup.map _ _ (MonoidHom.id G)
    (Subgroup.subgroupOf_mono G (levelRigidStabilizer_antitone G (Nat.le_succ k)))

/-- The branch completion $\overline{G}^{\mathrm{br}} := \varprojlim_k G / \mathrm{Rist}_G(k)$ of
a subgroup $G \le \mathrm{Aut}(X^*)$. -/
abbrev branchCompletion (G : Subgroup (TreeAut X)) : Type _ := (branchQuotientSeq G).Limit

/-- Every single-step bonding homomorphism of `branchQuotientSeq G` is surjective. -/
theorem branchQuotientSeq_bond_surjective (G : Subgroup (TreeAut X)) (k : ℕ) :
    Function.Surjective ((branchQuotientSeq G).bond k) := fun q ↦ by
  obtain ⟨g, rfl⟩ := discreteQuotientMk_surjective ((levelRigidStabilizer G k).subgroupOf G) q
  exact ⟨discreteQuotientMk ((levelRigidStabilizer G (k + 1)).subgroupOf G) g, rfl⟩

/-- When every rigid level stabilizer has finite relative index in $G$, the branch completion
`branchCompletion G` is compact. -/
theorem compactSpace_branchCompletion (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) :
    CompactSpace (branchCompletion G) := by
  have hfinIdx (k : ℕ) : ((levelRigidStabilizer G k).subgroupOf G).FiniteIndex := ⟨hfin k⟩
  exact ProfiniteGrp.InverseGroupSeq.compactSpace_of_discrete_finite

/-- Inverse group sequence $(\mathrm{St}_G(k) / \mathrm{Rist}_G(k))_{k \in \mathbb{N}}$ of
discrete rigid quotients of $G \le \mathrm{Aut}(X^*)$. -/
abbrev rigidQuotientSeq (G : Subgroup (TreeAut X)) : ProfiniteGrp.InverseGroupSeq where
  obj k := DiscreteQuotientGrp (levelStabilizer G k)
    ((levelRigidStabilizer G k).subgroupOf (levelStabilizer G k))
  bond k := QuotientGroup.map _ _ (Subgroup.inclusion (levelStabilizer_antitone G (Nat.le_succ k)))
    (fun _ hg ↦ levelRigidStabilizer_antitone G (Nat.le_succ k) hg)

/-- Canonical homomorphism $G \to \overline{G}^{\mathrm{cong}}$ into the congruence completion. -/
@[expose] def toCongruenceCompletion (G : Subgroup (TreeAut X)) : G →* congruenceCompletion G :=
  (congruenceQuotientSeq G).liftHom
    (fun k ↦ discreteQuotientMk ((levelStabilizer G k).subgroupOf G))
    (fun _ ↦ MonoidHom.ext fun _ ↦ rfl)

/-- Coordinate evaluation of `toCongruenceCompletion G g` at level `k`. -/
@[simp, grind =]
theorem toCongruenceCompletion_apply (G : Subgroup (TreeAut X)) (g : G) (k : ℕ) :
    toCongruenceCompletion G g k = discreteQuotientMk ((levelStabilizer G k).subgroupOf G) g := rfl

/-- Canonical homomorphism $G \to \overline{G}^{\mathrm{br}}$ into the branch completion. -/
@[expose] def toBranchCompletion (G : Subgroup (TreeAut X)) : G →* branchCompletion G :=
  (branchQuotientSeq G).liftHom
    (fun k ↦ discreteQuotientMk ((levelRigidStabilizer G k).subgroupOf G))
    (fun _ ↦ MonoidHom.ext fun _ ↦ rfl)

/-- Coordinate evaluation of `toBranchCompletion G g` at level `k`. -/
@[simp, grind =]
theorem toBranchCompletion_apply (G : Subgroup (TreeAut X)) (g : G) (k : ℕ) :
    toBranchCompletion G g k = discreteQuotientMk ((levelRigidStabilizer G k).subgroupOf G) g := rfl

/-- `toCongruenceCompletion G` is injective. -/
theorem toCongruenceCompletion_injective (G : Subgroup (TreeAut X)) :
    Function.Injective (toCongruenceCompletion G) := by
  refine ProfiniteGrp.InverseGroupSeq.liftHom_injective _ _ (eq_bot_iff.mpr fun g hg ↦ ?_)
  rw [Subgroup.mem_bot]; apply Subtype.ext
  have hinf : g.1 ∈ ⨅ k : ℕ, levelStabilizer G k := Subgroup.mem_iInf.mpr fun k ↦ by
    have hk := Subgroup.mem_iInf.mp hg k
    rwa [ker_discreteQuotientMk, Subgroup.mem_subgroupOf] at hk
  rwa [iInf_levelStabilizer_eq_bot, Subgroup.mem_bot] at hinf

/-- `toBranchCompletion G` is injective. -/
theorem toBranchCompletion_injective (G : Subgroup (TreeAut X)) :
    Function.Injective (toBranchCompletion G) := by
  refine ProfiniteGrp.InverseGroupSeq.liftHom_injective _ _ (eq_bot_iff.mpr fun g hg ↦ ?_)
  rw [Subgroup.mem_bot]; apply Subtype.ext
  have hinf : g.1 ∈ ⨅ k : ℕ, levelStabilizer G k := Subgroup.mem_iInf.mpr fun k ↦ by
    have hk := Subgroup.mem_iInf.mp hg k
    rw [ker_discreteQuotientMk, Subgroup.mem_subgroupOf] at hk
    exact levelRigidStabilizer_le_levelStabilizer G k hk
  rwa [iInf_levelStabilizer_eq_bot, Subgroup.mem_bot] at hinf

private theorem denseRange_liftHom_of_surjective {T : ProfiniteGrp.InverseGroupSeq}
    [∀ n, TopologicalSpace (T.obj n)]
    {H : Type*} [Group H] (f : ∀ n, H →* T.obj n)
    (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n)
    (hsurj : ∀ n, Function.Surjective (f n)) : DenseRange (T.liftHom f hf) := by
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨x, hxU⟩
  rw [(ProfiniteGrp.InverseGroupSeq.isInducing_coe (T := T)).isOpen_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU; rw [isOpen_pi_iff] at hV
  obtain ⟨s, u, hu_open, hu_sub⟩ := hV (x : ∀ n, T.obj n) hxU
  obtain ⟨h, hh⟩ := hsurj (s.sup id) (x (s.sup id))
  refine ⟨T.liftHom f hf h, hu_sub fun n hn ↦ ?_, ⟨h, rfl⟩⟩
  have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
  have hfn : T.liftHom f hf h n = x n := by
    rw [← ProfiniteGrp.InverseGroupSeq.Limit.bondingHom_proj (T.liftHom f hf h) hle,
      ← ProfiniteGrp.InverseGroupSeq.Limit.bondingHom_proj x hle,
      ProfiniteGrp.InverseGroupSeq.liftHom_apply, hh]
  change (T.liftHom f hf h) n ∈ u n; rw [hfn]; exact (hu_open n hn).2

/-- The canonical image of $G$ in `congruenceCompletion G` is dense. -/
theorem denseRange_toCongruenceCompletion (G : Subgroup (TreeAut X)) :
    DenseRange (toCongruenceCompletion G) :=
  denseRange_liftHom_of_surjective _ _ fun k ↦
    discreteQuotientMk_surjective ((levelStabilizer G k).subgroupOf G)

/-- The canonical image of $G$ in `branchCompletion G` is dense. -/
theorem denseRange_toBranchCompletion (G : Subgroup (TreeAut X)) :
    DenseRange (toBranchCompletion G) :=
  denseRange_liftHom_of_surjective _ _ fun k ↦
    discreteQuotientMk_surjective ((levelRigidStabilizer G k).subgroupOf G)

/-- Level-$k$ comparison homomorphism $G / \mathrm{Rist}_G(k) \to G / \mathrm{St}_G(k)$. -/
@[expose] def branchToCongruenceLevelHom (G : Subgroup (TreeAut X)) (k : ℕ) :
    (branchQuotientSeq G).obj k →* (congruenceQuotientSeq G).obj k :=
  QuotientGroup.map _ _ (MonoidHom.id G)
    (Subgroup.subgroupOf_mono G (levelRigidStabilizer_le_levelStabilizer G k))

/-- Evaluation of `branchToCongruenceLevelHom G k` on a coset of `levelRigidStabilizer G k`. -/
@[simp, grind =]
theorem branchToCongruenceLevelHom_mk (G : Subgroup (TreeAut X)) (k : ℕ) (g : G) :
    branchToCongruenceLevelHom G k
        (discreteQuotientMk ((levelRigidStabilizer G k).subgroupOf G) g) =
      discreteQuotientMk ((levelStabilizer G k).subgroupOf G) g := rfl

/-- Canonical continuous homomorphism $\overline{G}^{\mathrm{br}} \to \overline{G}^{\mathrm{cong}}$
from the branch completion to the congruence completion. -/
@[expose] def branchToCongruenceHom (G : Subgroup (TreeAut X)) :
    branchCompletion G →ₜ* congruenceCompletion G where
  toMonoidHom :=
    (congruenceQuotientSeq G).liftHom
      (fun k ↦ (branchToCongruenceLevelHom G k).comp ((branchQuotientSeq G).proj k))
      fun k ↦ MonoidHom.ext fun x ↦ by
        obtain ⟨g, hg⟩ := discreteQuotientMk_surjective
          ((levelRigidStabilizer G (k + 1)).subgroupOf G) (x (k + 1))
        have hxk : x k = discreteQuotientMk ((levelRigidStabilizer G k).subgroupOf G) g := by
          rw [← ProfiniteGrp.InverseGroupSeq.Limit.bond_proj x k, ← hg]; rfl
        change (congruenceQuotientSeq G).bond k
            (branchToCongruenceLevelHom G (k + 1) (x (k + 1))) =
          branchToCongruenceLevelHom G k (x k)
        rw [← hg, hxk]; rfl
  continuous_toFun := ProfiniteGrp.InverseGroupSeq.continuous_liftHom
    (T := congruenceQuotientSeq G) _ _ fun k ↦
      (continuous_of_discreteTopology (f := branchToCongruenceLevelHom G k)).comp
        (ProfiniteGrp.InverseGroupSeq.continuous_proj (T := branchQuotientSeq G) k)

/-- Coordinate evaluation of `branchToCongruenceHom G x` at level `k`. -/
@[simp, grind =]
theorem branchToCongruenceHom_apply (G : Subgroup (TreeAut X)) (x : branchCompletion G) (k : ℕ) :
    branchToCongruenceHom G x k = branchToCongruenceLevelHom G k (x k) := rfl

/-- `branchToCongruenceHom G` intertwines `toBranchCompletion G` with `toCongruenceCompletion G`.
-/
@[simp, grind =]
theorem branchToCongruenceHom_toBranchCompletion (G : Subgroup (TreeAut X)) (g : G) :
    branchToCongruenceHom G (toBranchCompletion G g) = toCongruenceCompletion G g :=
  ProfiniteGrp.InverseGroupSeq.Limit.ext fun _ ↦ rfl

/-- When all rigid level stabilizers have finite relative index in $G$, `branchToCongruenceHom G`
is surjective. -/
theorem branchToCongruenceHom_surjective (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) :
    Function.Surjective (branchToCongruenceHom G) := by
  have hcomp : CompactSpace (branchCompletion G) := compactSpace_branchCompletion G hfin
  have hclosed : IsClosed (Set.range (branchToCongruenceHom G)) :=
    (map_continuous (branchToCongruenceHom G)).isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← hclosed.closure_eq]
  refine Dense.closure_eq ((denseRange_toCongruenceCompletion G).mono ?_)
  rintro _ ⟨g, rfl⟩
  exact ⟨toBranchCompletion G g, branchToCongruenceHom_toBranchCompletion G g⟩

/-- The rigid kernel $\ker(\overline{G}^{\mathrm{br}} \to \overline{G}^{\mathrm{cong}}) \le
\overline{G}^{\mathrm{br}}$ of a subgroup $G \le \mathrm{Aut}(X^*)$. -/
@[expose] def rigidKernel (G : Subgroup (TreeAut X)) : Subgroup (branchCompletion G) :=
  (branchToCongruenceHom G).toMonoidHom.ker

/-- Definitional unfolding of `rigidKernel G`. -/
theorem rigidKernel_def (G : Subgroup (TreeAut X)) :
    rigidKernel G = (branchToCongruenceHom G).toMonoidHom.ker := rfl

/-- Membership characterization for `rigidKernel G`. -/
@[simp, grind =]
theorem mem_rigidKernel_iff {G : Subgroup (TreeAut X)} {x : branchCompletion G} :
    x ∈ rigidKernel G ↔ branchToCongruenceHom G x = 1 := Iff.rfl

/-- Canonical inclusion $\mathrm{St}_G(k) / \mathrm{Rist}_G(k) \hookrightarrow
G / \mathrm{Rist}_G(k)$ at level $k$. -/
@[expose] def rigidQuotientToBranchHom (G : Subgroup (TreeAut X)) (k : ℕ) :
    (rigidQuotientSeq G).obj k →* (branchQuotientSeq G).obj k :=
  QuotientGroup.map _ _ (Subgroup.inclusion (levelStabilizer_le G k)) (fun _ h ↦ h)

/-- `rigidQuotientToBranchHom G k` is injective at every level $k$. -/
theorem rigidQuotientToBranchHom_injective (G : Subgroup (TreeAut X)) (k : ℕ) :
    Function.Injective (rigidQuotientToBranchHom G k) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := discreteQuotientMk_surjective
    ((levelRigidStabilizer G k).subgroupOf (levelStabilizer G k)) q
  rw [Subgroup.mem_bot, discreteQuotientMk_eq_one_iff]
  exact (discreteQuotientMk_eq_one_iff ((levelRigidStabilizer G k).subgroupOf G)
    ⟨g.1, levelStabilizer_le G k g.2⟩).mp hq

/-- The image of `rigidQuotientToBranchHom G k` is the kernel of `branchToCongruenceLevelHom G k`.
-/
theorem range_rigidQuotientToBranchHom (G : Subgroup (TreeAut X)) (k : ℕ) :
    (rigidQuotientToBranchHom G k).range = (branchToCongruenceLevelHom G k).ker := by
  ext q
  obtain ⟨g, rfl⟩ := discreteQuotientMk_surjective ((levelRigidStabilizer G k).subgroupOf G) q
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, branchToCongruenceLevelHom_mk,
    discreteQuotientMk_eq_one_iff, Subgroup.mem_subgroupOf]
  refine ⟨?_, fun hg ↦ ⟨discreteQuotientMk _ ⟨g.1, hg⟩, rfl⟩⟩
  rintro ⟨r, hr⟩
  obtain ⟨s, rfl⟩ := discreteQuotientMk_surjective
    ((levelRigidStabilizer G k).subgroupOf (levelStabilizer G k)) r
  have hdiv : (⟨s.1, levelStabilizer_le G k s.2⟩ : G)⁻¹ * g ∈
      (levelRigidStabilizer G k).subgroupOf G := QuotientGroup.eq.mp hr
  simpa [mul_assoc] using (levelStabilizer G k).mul_mem s.2
    (levelRigidStabilizer_le_levelStabilizer G k hdiv)

/-- Level-$k$ group isomorphism identifying $\ker(G / \mathrm{Rist}_G(k) \to G / \mathrm{St}_G(k))$
with $\mathrm{St}_G(k) / \mathrm{Rist}_G(k)$. -/
@[expose] noncomputable def rigidLevelKerEquiv (G : Subgroup (TreeAut X)) (k : ℕ) :
    (branchToCongruenceLevelHom G k).ker ≃* (rigidQuotientSeq G).obj k :=
  (MulEquiv.subgroupCongr (range_rigidQuotientToBranchHom G k).symm).trans
    (MulEquiv.ofBijective ((rigidQuotientToBranchHom G k).rangeRestrict)
      ⟨fun _ _ h ↦ rigidQuotientToBranchHom_injective G k (Subtype.ext_iff.mp h),
        (rigidQuotientToBranchHom G k).rangeRestrict_surjective⟩).symm

/-- `rigidQuotientToBranchHom G k` applied to `rigidLevelKerEquiv G k y` recovers `y.1`. -/
@[simp]
theorem rigidQuotientToBranchHom_rigidLevelKerEquiv (G : Subgroup (TreeAut X)) (k : ℕ)
    (y : (branchToCongruenceLevelHom G k).ker) :
    rigidQuotientToBranchHom G k (rigidLevelKerEquiv G k y) = y.1 :=
  congrArg Subtype.val ((MulEquiv.ofBijective ((rigidQuotientToBranchHom G k).rangeRestrict)
    ⟨fun _ _ h ↦ rigidQuotientToBranchHom_injective G k (Subtype.ext_iff.mp h),
      (rigidQuotientToBranchHom G k).rangeRestrict_surjective⟩).apply_symm_apply
    ((MulEquiv.subgroupCongr (range_rigidQuotientToBranchHom G k).symm) y))

private theorem rigidQuotientToBranchHom_bond (G : Subgroup (TreeAut X)) (k : ℕ)
    (r : (rigidQuotientSeq G).obj (k + 1)) :
    rigidQuotientToBranchHom G k ((rigidQuotientSeq G).bond k r) =
      (branchQuotientSeq G).bond k (rigidQuotientToBranchHom G (k + 1) r) := by
  obtain ⟨s, rfl⟩ := discreteQuotientMk_surjective
    ((levelRigidStabilizer G (k + 1)).subgroupOf (levelStabilizer G (k + 1))) r
  rfl

/-- Canonical topological group isomorphism
$\ker(\overline{G}^{\mathrm{br}} \to \overline{G}^{\mathrm{cong}}) \xrightarrow{\sim}
\varprojlim_k \mathrm{St}_G(k) / \mathrm{Rist}_G(k)$ identifying the rigid kernel with the inverse
limit of the rigid quotients. -/
@[expose] noncomputable def rigidKernelContinuousMulEquiv (G : Subgroup (TreeAut X)) :
    rigidKernel G ≃ₜ* (rigidQuotientSeq G).Limit where
  toFun x :=
    ProfiniteGrp.InverseGroupSeq.Limit.mk
      (fun k ↦ rigidLevelKerEquiv G k ⟨x.1 k,
        ProfiniteGrp.InverseGroupSeq.Limit.ext_iff.mp (mem_rigidKernel_iff.mp x.2) k⟩)
      fun k ↦ by
        apply rigidQuotientToBranchHom_injective G k
        rw [rigidQuotientToBranchHom_bond, rigidQuotientToBranchHom_rigidLevelKerEquiv,
          rigidQuotientToBranchHom_rigidLevelKerEquiv]
        exact ProfiniteGrp.InverseGroupSeq.Limit.bond_proj x.1 k
  invFun y :=
    ⟨ProfiniteGrp.InverseGroupSeq.Limit.mk (fun k ↦ rigidQuotientToBranchHom G k (y k)) fun k ↦ by
        rw [← rigidQuotientToBranchHom_bond, ProfiniteGrp.InverseGroupSeq.Limit.bond_proj y k],
      mem_rigidKernel_iff.mpr <| ProfiniteGrp.InverseGroupSeq.Limit.ext fun k ↦ by
        rw [branchToCongruenceHom_apply, ProfiniteGrp.InverseGroupSeq.Limit.mk_apply,
          ProfiniteGrp.InverseGroupSeq.Limit.one_apply]
        obtain ⟨s, hs⟩ := discreteQuotientMk_surjective
          ((levelRigidStabilizer G k).subgroupOf (levelStabilizer G k)) (y k)
        rw [← hs]
        exact (discreteQuotientMk_eq_one_iff ((levelStabilizer G k).subgroupOf G)
          ⟨s.1, levelStabilizer_le G k s.2⟩).mpr s.2⟩
  left_inv x := Subtype.ext <| ProfiniteGrp.InverseGroupSeq.Limit.ext fun k ↦
    rigidQuotientToBranchHom_rigidLevelKerEquiv G k _
  right_inv y := ProfiniteGrp.InverseGroupSeq.Limit.ext fun k ↦
    rigidQuotientToBranchHom_injective G k (rigidQuotientToBranchHom_rigidLevelKerEquiv G k _)
  map_mul' x₁ x₂ := ProfiniteGrp.InverseGroupSeq.Limit.ext fun k ↦ by
    rw [ProfiniteGrp.InverseGroupSeq.Limit.mul_apply, ProfiniteGrp.InverseGroupSeq.Limit.mk_apply,
      ProfiniteGrp.InverseGroupSeq.Limit.mk_apply, ProfiniteGrp.InverseGroupSeq.Limit.mk_apply]
    exact (rigidLevelKerEquiv G k).map_mul
      ⟨x₁.1 k, ProfiniteGrp.InverseGroupSeq.Limit.ext_iff.mp (mem_rigidKernel_iff.mp x₁.2) k⟩
      ⟨x₂.1 k, ProfiniteGrp.InverseGroupSeq.Limit.ext_iff.mp (mem_rigidKernel_iff.mp x₂.2) k⟩
  continuous_toFun :=
    (ProfiniteGrp.InverseGroupSeq.isInducing_coe (T := rigidQuotientSeq G)).continuous_iff.mpr <|
      continuous_pi fun k ↦
        (continuous_of_discreteTopology (f := rigidLevelKerEquiv G k)).comp <|
          Continuous.subtype_mk
            ((ProfiniteGrp.InverseGroupSeq.continuous_proj (T := branchQuotientSeq G) k).comp
              continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((ProfiniteGrp.InverseGroupSeq.isInducing_coe (T := branchQuotientSeq G)).continuous_iff.mpr <|
      continuous_pi fun k ↦
        (continuous_of_discreteTopology (f := rigidQuotientToBranchHom G k)).comp
          (ProfiniteGrp.InverseGroupSeq.continuous_proj (T := rigidQuotientSeq G) k)) _

/-- Forward image under `rigidKernelContinuousMulEquiv G` satisfies
`rigidQuotientToBranchHom G k (e x k) = x.1 k`. -/
theorem rigidKernelContinuousMulEquiv_apply_toBranch (G : Subgroup (TreeAut X))
    (x : rigidKernel G) (k : ℕ) :
    rigidQuotientToBranchHom G k (rigidKernelContinuousMulEquiv G x k) = x.1 k :=
  rigidQuotientToBranchHom_rigidLevelKerEquiv G k
    ⟨x.1 k, ProfiniteGrp.InverseGroupSeq.Limit.ext_iff.mp (mem_rigidKernel_iff.mp x.2) k⟩

/-- Coordinate evaluation of `(rigidKernelContinuousMulEquiv G).symm y` at level `k`. -/
@[simp]
theorem rigidKernelContinuousMulEquiv_symm_apply (G : Subgroup (TreeAut X))
    (y : (rigidQuotientSeq G).Limit) (k : ℕ) :
    ((rigidKernelContinuousMulEquiv G).symm y).1 k = rigidQuotientToBranchHom G k (y k) := rfl

/-- Shifted rigid quotient inverse sequence $(\mathrm{St}_G(k+1) / \mathrm{Rist}_G(k+1))_{k \in
\mathbb{N}}$ indexing positive levels $k \ge 1$. -/
abbrev rigidQuotientShiftSeq (G : Subgroup (TreeAut X)) : ProfiniteGrp.InverseGroupSeq where
  obj k := (rigidQuotientSeq G).obj (k + 1)
  bond k := (rigidQuotientSeq G).bond (k + 1)

/-- Canonical topological group isomorphism identifying `(rigidQuotientSeq G).Limit` with the
positive-level shifted inverse limit `(rigidQuotientShiftSeq G).Limit`. -/
@[expose] def rigidQuotientSeqShiftContinuousMulEquiv (G : Subgroup (TreeAut X)) :
    (rigidQuotientSeq G).Limit ≃ₜ* (rigidQuotientShiftSeq G).Limit := by
  let N₀ := (levelRigidStabilizer G 0).subgroupOf (levelStabilizer G 0)
  have hsub0 : Subsingleton ((rigidQuotientSeq G).obj 0) := ⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := discreteQuotientMk_surjective N₀ x
    obtain ⟨b, rfl⟩ := discreteQuotientMk_surjective N₀ y
    have ha : discreteQuotientMk N₀ a = 1 :=
      (discreteQuotientMk_eq_one_iff N₀ a).mpr (by
        change a.1 ∈ levelRigidStabilizer G 0; rw [levelRigidStabilizer_zero]; exact a.2.1)
    have hb : discreteQuotientMk N₀ b = 1 :=
      (discreteQuotientMk_eq_one_iff N₀ b).mpr (by
        change b.1 ∈ levelRigidStabilizer G 0; rw [levelRigidStabilizer_zero]; exact b.2.1)
    exact ha.trans hb.symm⟩
  exact
    { toFun := fun y ↦ ProfiniteGrp.InverseGroupSeq.Limit.mk (fun k ↦ y (k + 1)) fun k ↦
        ProfiniteGrp.InverseGroupSeq.Limit.bond_proj y (k + 1)
      invFun := fun z ↦ ProfiniteGrp.InverseGroupSeq.Limit.mk
        (fun k ↦ match k with | 0 => 1 | k + 1 => z k)
        (fun k ↦ match k with
          | 0 => hsub0.elim _ _
          | k + 1 => ProfiniteGrp.InverseGroupSeq.Limit.bond_proj z k)
      left_inv := fun y ↦ ProfiniteGrp.InverseGroupSeq.Limit.ext fun k ↦ by
        cases k with
        | zero => exact hsub0.elim _ _
        | succ k => rfl
      right_inv := fun _ ↦ ProfiniteGrp.InverseGroupSeq.Limit.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ ProfiniteGrp.InverseGroupSeq.Limit.ext fun _ ↦ rfl
      continuous_toFun :=
        (ProfiniteGrp.InverseGroupSeq.isInducing_coe
          (T := rigidQuotientShiftSeq G)).continuous_iff.mpr <|
          continuous_pi fun k ↦
            ProfiniteGrp.InverseGroupSeq.continuous_proj (T := rigidQuotientSeq G) (k + 1)
      continuous_invFun :=
        (ProfiniteGrp.InverseGroupSeq.isInducing_coe
          (T := rigidQuotientSeq G)).continuous_iff.mpr <|
          continuous_pi fun k ↦ match k with
            | 0 => continuous_const
            | k + 1 =>
              ProfiniteGrp.InverseGroupSeq.continuous_proj (T := rigidQuotientShiftSeq G) k }

/-- Canonical topological group isomorphism
$\overline{G}^{\mathrm{cong}} \xrightarrow{\sim} \overline{G}$ identifying the congruence
completion of $G \le \mathrm{Aut}(X^*)$ with its topological closure in $\mathrm{Aut}(X^*)$. -/
@[expose] noncomputable def congruenceCompletionContinuousMulEquivTopologicalClosure
    (G : Subgroup (TreeAut X)) : congruenceCompletion G ≃ₜ* G.topologicalClosure := by
  let e : ∀ k : ℕ, (congruenceQuotientSeq G).obj k ≃* G.map (TreeAut.truncHom k) :=
    quotientLevelStabilizerMulEquivMapTruncHom G
  have hcast : ∀ (k : ℕ) (q : (congruenceQuotientSeq G).obj (k + 1)),
      TruncatedTreeAut.castSucc k (e (k + 1) q).1 = (e k ((congruenceQuotientSeq G).bond k q)).1 :=
    fun k q ↦ by
      obtain ⟨g, rfl⟩ := discreteQuotientMk_surjective ((levelStabilizer G (k + 1)).subgroupOf G) q
      exact TruncatedTreeAut.castSucc_truncHom k g.1
  have hex : ∀ x : congruenceCompletion G,
      ∃ g : TreeAut X, truncPiHom g = fun k ↦ (e k (x k)).1 := fun x ↦ by
    rw [← Set.mem_range, range_truncPiHom]
    intro k; rw [hcast k (x (k + 1)), ProfiniteGrp.InverseGroupSeq.Limit.bond_proj x k]
  let toTree : congruenceCompletion G → TreeAut X := fun x ↦ Classical.choose (hex x)
  have htoTree : ∀ (x : congruenceCompletion G) (k : ℕ),
      TreeAut.truncHom k (toTree x) = (e k (x k)).1 := fun x k ↦
    congrFun (Classical.choose_spec (hex x)) k
  exact
    { toFun := fun x ↦ ⟨toTree x, mem_topologicalClosure_subgroup_iff.mpr fun k ↦ by
        rw [htoTree x k]; exact (e k (x k)).2⟩
      invFun := fun g ↦ ProfiniteGrp.InverseGroupSeq.Limit.mk
        (fun k ↦ (e k).symm ⟨TreeAut.truncHom k g.1, mem_topologicalClosure_subgroup_iff.mp g.2 k⟩)
        fun k ↦ (e k).injective <| Subtype.ext <| by
          rw [← hcast k, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
          exact TruncatedTreeAut.castSucc_truncHom k g.1
      left_inv := fun x ↦ ProfiniteGrp.InverseGroupSeq.Limit.ext fun k ↦
        (e k).injective <| Subtype.ext <| by
          have h1 : (e k ((e k).symm ⟨TreeAut.truncHom k (toTree x),
              mem_topologicalClosure_subgroup_iff.mp (mem_topologicalClosure_subgroup_iff.mpr
                fun n ↦ htoTree x n ▸ (e n (x n)).2) k⟩)).1 = TreeAut.truncHom k (toTree x) :=
            congrArg Subtype.val (MulEquiv.apply_symm_apply (e k) _)
          exact h1.trans (htoTree x k)
      right_inv := fun g ↦ Subtype.ext <| truncPiHom_injective <| funext fun k ↦ by
        rw [truncPiHom_apply, truncPiHom_apply, htoTree]
        exact congrArg Subtype.val (MulEquiv.apply_symm_apply (e k) _)
      map_mul' := fun x y ↦ Subtype.ext <| truncPiHom_injective <| funext fun k ↦ by
        change TreeAut.truncHom k (toTree (x * y)) = TreeAut.truncHom k (toTree x * toTree y)
        rw [map_mul, htoTree (x * y) k, htoTree x k, htoTree y k]
        exact congrArg Subtype.val ((e k).map_mul (x k) (y k))
      continuous_toFun := Continuous.subtype_mk
        (continuous_iff_forall_continuous_truncHom.mpr fun k ↦ by
          have hcomp : (fun x : congruenceCompletion G ↦ TreeAut.truncHom k (toTree x)) =
              (fun q : (congruenceQuotientSeq G).obj k ↦ (e k q).1) ∘
                (congruenceQuotientSeq G).proj k := funext fun x ↦ htoTree x k
          rw [hcomp]
          exact (continuous_of_discreteTopology
              (f := fun q : (congruenceQuotientSeq G).obj k ↦ (e k q).1)).comp
            (ProfiniteGrp.InverseGroupSeq.continuous_proj (T := congruenceQuotientSeq G) k)) _
      continuous_invFun :=
        (ProfiniteGrp.InverseGroupSeq.isInducing_coe
          (T := congruenceQuotientSeq G)).continuous_iff.mpr <|
          continuous_pi fun k ↦
            (continuous_of_discreteTopology (f := (e k).symm)).comp <|
              Continuous.subtype_mk ((continuous_truncHom k).comp continuous_subtype_val) _ }

/-- Coordinate evaluation of `(congruenceCompletionContinuousMulEquivTopologicalClosure G).symm g`
at level `k`. -/
@[simp]
theorem congruenceCompletionContinuousMulEquivTopologicalClosure_symm_apply
    (G : Subgroup (TreeAut X)) (g : G.topologicalClosure) (k : ℕ) :
    ((congruenceCompletionContinuousMulEquivTopologicalClosure G).symm g) k =
      (quotientLevelStabilizerMulEquivMapTruncHom G k).symm
        ⟨TreeAut.truncHom k g.1, mem_topologicalClosure_subgroup_iff.mp g.2 k⟩ := rfl

/-- Depth-`k` truncation of the image of `x` under
`congruenceCompletionContinuousMulEquivTopologicalClosure G`. -/
@[simp]
theorem truncHom_congruenceCompletionContinuousMulEquivTopologicalClosure
    (G : Subgroup (TreeAut X)) (x : congruenceCompletion G) (k : ℕ) :
    TreeAut.truncHom k (congruenceCompletionContinuousMulEquivTopologicalClosure G x : TreeAut X) =
      (quotientLevelStabilizerMulEquivMapTruncHom G k (x k) : TruncatedTreeAut X k) := by
  let e := congruenceCompletionContinuousMulEquivTopologicalClosure G
  have hsymm := congruenceCompletionContinuousMulEquivTopologicalClosure_symm_apply G (e x) k
  rw [ContinuousMulEquiv.symm_apply_apply] at hsymm
  have happ := congrArg (fun q ↦ (quotientLevelStabilizerMulEquivMapTruncHom G k q).1) hsymm
  rw [MulEquiv.apply_symm_apply] at happ; exact happ.symm

/-- `congruenceCompletionContinuousMulEquivTopologicalClosure G` maps `toCongruenceCompletion G g`
to `g.1` in `TreeAut X`. -/
@[grind =]
theorem congruenceCompletionContinuousMulEquivTopologicalClosure_toCongruenceCompletion
    (G : Subgroup (TreeAut X)) (g : G) :
    (congruenceCompletionContinuousMulEquivTopologicalClosure G
      (toCongruenceCompletion G g) : TreeAut X) = g.1 := by
  refine truncPiHom_injective (funext fun k ↦ ?_)
  rw [truncPiHom_apply, truncPiHom_apply,
    truncHom_congruenceCompletionContinuousMulEquivTopologicalClosure]; rfl

/-- Canonical continuous homomorphism $\widehat{G} \to \overline{G}^{\mathrm{cong}}$ from the
profinite completion of $G$ onto its congruence completion. -/
noncomputable def profiniteToCongruenceHom [Finite X] (G : Subgroup (TreeAut X)) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) →ₜ* congruenceCompletion G :=
  (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G (congruenceCompletion G)).symm
    (toCongruenceCompletion G)

/-- `profiniteToCongruenceHom G` extends `toCongruenceCompletion G` along `etaFn`. -/
@[simp, grind =]
theorem profiniteToCongruenceHom_etaFn [Finite X] (G : Subgroup (TreeAut X)) (g : G) :
    profiniteToCongruenceHom G (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g) =
      toCongruenceCompletion G g :=
  TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn G
    (congruenceCompletion G) (toCongruenceCompletion G) g

/-- Over a finite alphabet $X$, `profiniteToCongruenceHom G` is surjective. -/
theorem profiniteToCongruenceHom_surjective [Finite X] (G : Subgroup (TreeAut X)) :
    Function.Surjective (profiniteToCongruenceHom G) :=
  TauCeti.ProfiniteCompletion.surjective_continuousMonoidHom_of_denseRange G
    (profiniteToCongruenceHom G) (by
      simpa only [profiniteToCongruenceHom_etaFn] using denseRange_toCongruenceCompletion G)

/-- Canonical continuous homomorphism $\widehat{G} \to \overline{G}^{\mathrm{br}}$ from the
profinite completion of $G$ onto its branch completion (when every rigid level stabilizer has
finite relative index in $G$). -/
noncomputable def profiniteToBranchHom (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) →ₜ* branchCompletion G :=
  have : CompactSpace (branchCompletion G) := compactSpace_branchCompletion G hfin
  (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G (branchCompletion G)).symm
    (toBranchCompletion G)

/-- `profiniteToBranchHom G hfin` extends `toBranchCompletion G` along `etaFn`. -/
@[simp, grind =]
theorem profiniteToBranchHom_etaFn (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) (g : G) :
    profiniteToBranchHom G hfin (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g) =
      toBranchCompletion G g := by
  have hcomp : CompactSpace (branchCompletion G) := compactSpace_branchCompletion G hfin
  exact TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn G
    (branchCompletion G) (toBranchCompletion G) g

/-- `profiniteToBranchHom G hfin` is surjective. -/
theorem profiniteToBranchHom_surjective (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) :
    Function.Surjective (profiniteToBranchHom G hfin) :=
  TauCeti.ProfiniteCompletion.surjective_continuousMonoidHom_of_denseRange G
    (profiniteToBranchHom G hfin) (by
      simpa only [profiniteToBranchHom_etaFn] using denseRange_toBranchCompletion G)

/-- Factorization of the congruence completion map through the branch completion:
$(\overline{G}^{\mathrm{br}} \to \overline{G}^{\mathrm{cong}}) \circ
(\widehat{G} \to \overline{G}^{\mathrm{br}}) = (\widehat{G} \to \overline{G}^{\mathrm{cong}})$.
-/
theorem branchToCongruenceHom_comp_profiniteToBranchHom [Finite X] (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) :
    (branchToCongruenceHom G).comp (profiniteToBranchHom G hfin) =
      profiniteToCongruenceHom G :=
  TauCeti.ProfiniteCompletion.continuousMonoidHom_ext G fun g ↦ by
    simp [branchToCongruenceHom_toBranchCompletion]

/-- The congruence kernel $\ker(\widehat{G} \to \overline{G}^{\mathrm{cong}})$ of $G$. -/
@[expose] noncomputable def congruenceKernel [Finite X] (G : Subgroup (TreeAut X)) :
    Subgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
  (profiniteToCongruenceHom G).toMonoidHom.ker

/-- Definitional unfolding of `congruenceKernel G`. -/
theorem congruenceKernel_def [Finite X] (G : Subgroup (TreeAut X)) :
    congruenceKernel G = (profiniteToCongruenceHom G).toMonoidHom.ker := rfl

/-- Membership characterization for `congruenceKernel G`. -/
@[simp, grind =]
theorem mem_congruenceKernel_iff [Finite X] {G : Subgroup (TreeAut X)}
    {c : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)} :
    c ∈ congruenceKernel G ↔ profiniteToCongruenceHom G c = 1 := Iff.rfl

/-- The branch kernel $\ker(\widehat{G} \to \overline{G}^{\mathrm{br}})$ of $G$. -/
@[expose] noncomputable def branchKernel (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) :
    Subgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
  (profiniteToBranchHom G hfin).toMonoidHom.ker

/-- Definitional unfolding of `branchKernel G hfin`. -/
theorem branchKernel_def (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) :
    branchKernel G hfin = (profiniteToBranchHom G hfin).toMonoidHom.ker := rfl

/-- Membership characterization for `branchKernel G hfin`. -/
@[simp, grind =]
theorem mem_branchKernel_iff {G : Subgroup (TreeAut X)}
    {hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0}
    {c : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)} :
    c ∈ branchKernel G hfin ↔ profiniteToBranchHom G hfin c = 1 := Iff.rfl

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ has the congruence subgroup property if every
finite-index subgroup $H \le G$ contains some level stabilizer $\mathrm{St}_G(k)$. -/
@[expose] def HasCongruenceSubgroupProperty (G : Subgroup (TreeAut X)) : Prop :=
  ∀ H : Subgroup G, H.FiniteIndex → ∃ k : ℕ, (levelStabilizer G k).subgroupOf G ≤ H

/-- Definitional unfolding of `HasCongruenceSubgroupProperty G`. -/
theorem hasCongruenceSubgroupProperty_def (G : Subgroup (TreeAut X)) :
    HasCongruenceSubgroupProperty G =
      ∀ H : Subgroup G, H.FiniteIndex → ∃ k : ℕ, (levelStabilizer G k).subgroupOf G ≤ H := rfl

/-- Characterization of `HasCongruenceSubgroupProperty G`. -/
@[grind =]
theorem hasCongruenceSubgroupProperty_iff {G : Subgroup (TreeAut X)} :
    HasCongruenceSubgroupProperty G ↔
      ∀ H : Subgroup G, H.FiniteIndex → ∃ k : ℕ, (levelStabilizer G k).subgroupOf G ≤ H := Iff.rfl

private theorem ker_profiniteLift_eq_bot_iff {G : Type*} [Group G]
    {T : ProfiniteGrp.InverseGroupSeq} [∀ n, TopologicalSpace (T.obj n)]
    [∀ n, DiscreteTopology (T.obj n)] [CompactSpace T.Limit]
    (hbond : ∀ k, Function.Surjective (T.bond k)) (N : ℕ → Subgroup G)
    (F : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) →ₜ* T.Limit)
    (hF_surj : Function.Surjective F)
    (hF_ker : ∀ (k : ℕ) (g : G),
      F (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g) ∈ T.kerSubgroup k ↔ g ∈ N k) :
    F.toMonoidHom.ker = ⊥ ↔ ∀ H : Subgroup G, H.FiniteIndex → ∃ k : ℕ, N k ≤ H := by
  rw [MonoidHom.ker_eq_bot_iff]
  refine ⟨fun hFinj H hHfin ↦ ?_, fun hcov ↦ ?_⟩
  · have : H.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore H
    let M : FiniteIndexNormalSubgroup G := FiniteIndexNormalSubgroup.ofSubgroup H.normalCore
    let K : Subgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
      (TauCeti.ProfiniteCompletion.coordinateHom G M).ker
    have hK_open : IsOpen (K : Set (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) :=
      @Continuous.isOpen_preimage _ _ _ ⊥ _
        (TauCeti.ProfiniteCompletion.continuous_coordinateHom G M) {1} trivial
    let e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ T.Limit :=
      (map_continuous F).homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFinj, hF_surj⟩)
    let U : Subgroup T.Limit := K.map F.toMonoidHom
    have hU_open : IsOpen (U : Set T.Limit) := e.isOpenMap _ hK_open
    obtain ⟨k, hk⟩ := (T.toFiniteQuotientTower hbond).exists_ker_le_of_isOpen hU_open
    rw [T.toFiniteQuotientTower_ker hbond k] at hk
    refine ⟨k, fun g hg ↦ H.normalCore_le ?_⟩
    obtain ⟨c, hcK, hFc⟩ := hk ((hF_ker k g).mpr hg)
    have hcK' : ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g ∈
        (TauCeti.ProfiniteCompletion.coordinateHom G M).ker := hFinj hFc ▸ hcK
    rw [MonoidHom.mem_ker, TauCeti.ProfiniteCompletion.coordinateHom_etaFn,
      QuotientGroup.eq_one_iff] at hcK'
    exact hcK'
  · refine
      TauCeti.ProfiniteCompletion.injective_continuousMonoidHom_of_forall_exists_nhds_one_comap_le
        G F fun M ↦ ?_
    obtain ⟨k, hk⟩ := hcov M.toSubgroup M.isFiniteIndex'
    exact ⟨(T.kerSubgroup k : Set T.Limit),
      (ProfiniteGrp.InverseGroupSeq.isOpen_kerSubgroup k).mem_nhds (Subgroup.one_mem _),
      fun g hg ↦ hk ((hF_ker k g).mp hg)⟩

/-- Exact characterization of the congruence kernel: `congruenceKernel G = ⊥` if and only if `G`
has the congruence subgroup property. -/
theorem congruenceKernel_eq_bot_iff [Finite X] (G : Subgroup (TreeAut X)) :
    congruenceKernel G = ⊥ ↔ HasCongruenceSubgroupProperty G :=
  ker_profiniteLift_eq_bot_iff (congruenceQuotientSeq_bond_surjective G)
    (fun k ↦ (levelStabilizer G k).subgroupOf G) (profiniteToCongruenceHom G)
    (profiniteToCongruenceHom_surjective G) fun k g ↦ by
      rw [profiniteToCongruenceHom_etaFn, ProfiniteGrp.InverseGroupSeq.mem_kerSubgroup_iff,
        toCongruenceCompletion_apply, discreteQuotientMk_eq_one_iff]

/-- Exact characterization of the branch kernel: `branchKernel G hfin = ⊥` if and only if every
finite-index subgroup of `G` contains `(levelRigidStabilizer G k).subgroupOf G` for some `k`. -/
theorem branchKernel_eq_bot_iff (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) :
    branchKernel G hfin = ⊥ ↔
      ∀ H : Subgroup G, H.FiniteIndex → ∃ k : ℕ, (levelRigidStabilizer G k).subgroupOf G ≤ H := by
  have hcomp : CompactSpace (branchCompletion G) := compactSpace_branchCompletion G hfin
  exact ker_profiniteLift_eq_bot_iff (branchQuotientSeq_bond_surjective G)
    (fun k ↦ (levelRigidStabilizer G k).subgroupOf G) (profiniteToBranchHom G hfin)
    (profiniteToBranchHom_surjective G hfin) fun k g ↦ by
      rw [profiniteToBranchHom_etaFn, ProfiniteGrp.InverseGroupSeq.mem_kerSubgroup_iff,
        toBranchCompletion_apply, discreteQuotientMk_eq_one_iff]

private theorem branchQuotientSeq_bondingHom_mk (G : Subgroup (TreeAut X)) {k n : ℕ}
    (hkn : k ≤ n) (g : G) :
    (branchQuotientSeq G).bondingHom k n hkn
        (discreteQuotientMk ((levelRigidStabilizer G n).subgroupOf G) g) =
      discreteQuotientMk ((levelRigidStabilizer G k).subgroupOf G) g := by
  induction hkn with
  | refl => simp
  | @step l hkl ih => rw [ProfiniteGrp.InverseGroupSeq.bondingHom_succ_right _ hkl]; exact ih

/-- Exact characterization of the rigid kernel: when all rigid level stabilizers have finite
relative index in $G$, `rigidKernel G = ⊥` if and only if every rigid level stabilizer contains
some level stabilizer (`∀ k, ∃ m, levelStabilizer G m ≤ levelRigidStabilizer G k`). -/
theorem rigidKernel_eq_bot_iff (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) :
    rigidKernel G = ⊥ ↔ ∀ k : ℕ, ∃ m : ℕ, levelStabilizer G m ≤ levelRigidStabilizer G k := by
  rw [rigidKernel_def, MonoidHom.ker_eq_bot_iff]
  refine ⟨fun hinj k ↦ ?_, fun hcov ↦ ?_⟩
  · have hcompB : CompactSpace (branchCompletion G) := compactSpace_branchCompletion G hfin
    have hsurj := branchToCongruenceHom_surjective G hfin
    have hcompC : CompactSpace (congruenceCompletion G) :=
      hsurj.compactSpace (map_continuous (branchToCongruenceHom G))
    let e : branchCompletion G ≃ₜ congruenceCompletion G :=
      (map_continuous (branchToCongruenceHom G)).homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (branchToCongruenceHom G) ⟨hinj, hsurj⟩)
    let U : Subgroup (congruenceCompletion G) :=
      ((branchQuotientSeq G).kerSubgroup k).map (branchToCongruenceHom G).toMonoidHom
    have hU_open : IsOpen (U : Set (congruenceCompletion G)) :=
      e.isOpenMap _ (ProfiniteGrp.InverseGroupSeq.isOpen_kerSubgroup k)
    obtain ⟨m, hm⟩ :=
      ((congruenceQuotientSeq G).toFiniteQuotientTower
        (congruenceQuotientSeq_bond_surjective G)).exists_ker_le_of_isOpen hU_open
    rw [(congruenceQuotientSeq G).toFiniteQuotientTower_ker
      (congruenceQuotientSeq_bond_surjective G) m] at hm
    refine ⟨m, fun g hg ↦ ?_⟩
    let g' : G := ⟨g, levelStabilizer_le G m hg⟩
    have hg'_mem : toCongruenceCompletion G g' ∈ (congruenceQuotientSeq G).kerSubgroup m :=
      (discreteQuotientMk_eq_one_iff ((levelStabilizer G m).subgroupOf G) g').mpr hg
    obtain ⟨x, hx, hFx⟩ := hm hg'_mem
    have hx' : toBranchCompletion G g' ∈ (branchQuotientSeq G).kerSubgroup k :=
      (hinj (hFx.trans (branchToCongruenceHom_toBranchCompletion G g').symm)) ▸ hx
    rwa [ProfiniteGrp.InverseGroupSeq.mem_kerSubgroup_iff, toBranchCompletion_apply,
      discreteQuotientMk_eq_one_iff, Subgroup.mem_subgroupOf] at hx'
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx; rw [Subgroup.mem_bot]
    refine ProfiniteGrp.InverseGroupSeq.Limit.ext fun k ↦ ?_
    obtain ⟨m, hm⟩ := hcov k
    let n := max m k
    obtain ⟨g, hg⟩ := discreteQuotientMk_surjective ((levelRigidStabilizer G n).subgroupOf G) (x n)
    have hst : g.1 ∈ levelStabilizer G n := by
      have hxn : branchToCongruenceHom G x n = 1 :=
        ProfiniteGrp.InverseGroupSeq.Limit.ext_iff.mp hx n
      rw [branchToCongruenceHom_apply, ← hg, branchToCongruenceLevelHom_mk,
        discreteQuotientMk_eq_one_iff, Subgroup.mem_subgroupOf] at hxn
      exact hxn
    rw [← ProfiniteGrp.InverseGroupSeq.Limit.bondingHom_proj x (le_max_right m k), ← hg,
      branchQuotientSeq_bondingHom_mk, ProfiniteGrp.InverseGroupSeq.Limit.one_apply,
      discreteQuotientMk_eq_one_iff, Subgroup.mem_subgroupOf]
    exact hm (levelStabilizer_antitone G (le_max_left m k) hst)

/-- Decomposition of the congruence subgroup property into vanishing of both the branch kernel and
the rigid kernel. -/
theorem hasCongruenceSubgroupProperty_iff_branchKernel_and_rigidKernel (G : Subgroup (TreeAut X))
    (hfin : ∀ k : ℕ, (levelRigidStabilizer G k).relIndex G ≠ 0) :
    HasCongruenceSubgroupProperty G ↔ branchKernel G hfin = ⊥ ∧ rigidKernel G = ⊥ := by
  rw [branchKernel_eq_bot_iff G hfin, rigidKernel_eq_bot_iff G hfin,
    hasCongruenceSubgroupProperty_iff]
  refine ⟨fun hCSP ↦ ⟨fun H hH ↦ ?_, fun k ↦ ?_⟩, fun ⟨hB, hR⟩ H hH ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hCSP H hH
    exact ⟨k, (Subgroup.subgroupOf_mono G (levelRigidStabilizer_le_levelStabilizer G k)).trans hk⟩
  · obtain ⟨m, hm⟩ := hCSP ((levelRigidStabilizer G k).subgroupOf G) ⟨hfin k⟩
    exact ⟨m, fun g hg ↦ hm (show (⟨g, levelStabilizer_le G m hg⟩ : G) ∈
      (levelStabilizer G m).subgroupOf G from hg)⟩
  · obtain ⟨k, hk⟩ := hB H hH; obtain ⟨m, hm⟩ := hR k
    exact ⟨m, (Subgroup.subgroupOf_mono G hm).trans hk⟩

/-- Over a finite alphabet $X$, $\top = \mathrm{Aut}(X^*)$ has trivial rigid kernel. -/
theorem rigidKernel_top_eq_bot [Finite X] : rigidKernel (⊤ : Subgroup (TreeAut X)) = ⊥ := by
  rw [rigidKernel_eq_bot_iff ⊤ fun k ↦ by
    rw [levelRigidStabilizer_top]; exact relIndex_levelStabilizer_ne_zero ⊤ k]
  exact fun k ↦ ⟨k, (levelRigidStabilizer_top k).ge⟩

/-- Every finite subgroup $G \le \mathrm{Aut}(X^*)$ satisfies `HasCongruenceSubgroupProperty G`. -/
theorem hasCongruenceSubgroupProperty_of_finite {G : Subgroup (TreeAut X)} [Finite G] :
    HasCongruenceSubgroupProperty G := by
  classical
  cases nonempty_fintype G
  have hex : ∀ g : G, g.1 ≠ 1 → ∃ v : List X, g.1 v ≠ v := fun g hne ↦ by
    by_contra hall; push Not at hall; exact hne (ext hall)
  let d : G → ℕ := fun g ↦ if h : g.1 = 1 then 0 else (Classical.choose (hex g h)).length
  let k : ℕ := Finset.univ.sup d
  have hk_bot : levelStabilizer G k = ⊥ := by
    rw [eq_bot_iff]
    intro g hg; rw [Subgroup.mem_bot]
    by_contra hne
    let g' : G := ⟨g, hg.1⟩
    have hle : (Classical.choose (hex g' hne)).length ≤ k := by
      have hd : d g' = (Classical.choose (hex g' hne)).length := by simp [d, g', hne]
      rw [← hd]; exact Finset.le_sup (f := d) (Finset.mem_univ g')
    exact Classical.choose_spec (hex g' hne)
      ((mem_levelStabilizer_iff_forall_length_le.mp hg).2 _ hle)
  intro H _
  refine ⟨k, fun g hg ↦ ?_⟩
  have hg1 : g = 1 := Subtype.ext (by
    have hmem : g.1 ∈ levelStabilizer G k := hg; rwa [hk_bot, Subgroup.mem_bot] at hmem)
  exact hg1 ▸ H.one_mem

/-- Positive nontrivial witness: on the binary tree, the order-$2$ subgroup generated by the
first-level swap is nontrivial and satisfies `HasCongruenceSubgroupProperty`. -/
theorem exists_nontrivial_hasCongruenceSubgroupProperty_fin2 :
    ∃ G : Subgroup (TreeAut (Fin 2)), Nontrivial G ∧ HasCongruenceSubgroupProperty G := by
  let s : TreeAut (Fin 2) := wreathMk (Equiv.swap 0 1) 1
  have hs2 : s ^ 2 = 1 := by rw [sq, wreathMk_mul, Equiv.swap_mul_self]; exact wreathMk_one
  have hs_ne : s ≠ 1 := fun h ↦ by
    have := congrArg (fun g : TreeAut (Fin 2) ↦ g.firstLevelPerm 0) h; simp [s] at this
  let G : Subgroup (TreeAut (Fin 2)) := Subgroup.zpowers s
  have : Finite G := (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hs2⟩).finite_zpowers
  exact ⟨G, ⟨⟨⟨s, Subgroup.mem_zpowers s⟩, 1, fun h ↦ hs_ne (congrArg Subtype.val h)⟩⟩,
    hasCongruenceSubgroupProperty_of_finite⟩

/-- Negative witness: on the binary tree, the cyclic odometer subgroup $\langle \tau \rangle$ fails
the congruence subgroup property (its index-$3$ subgroup contains no level stabilizer
$\mathrm{St}_{\langle \tau \rangle}(k)$). -/
theorem not_hasCongruenceSubgroupProperty_zpowers_odometer :
    ¬ HasCongruenceSubgroupProperty (Subgroup.zpowers Fin2.odometer) := by
  intro hCSP
  let G := Subgroup.zpowers Fin2.odometer
  have hzpow_inj : Function.Injective (fun m : ℤ ↦ (⟨Fin2.odometer ^ m, m, rfl⟩ : G)) := by
    intro m₁ m₂ h
    have heq : Fin2.odometer ^ m₁ = Fin2.odometer ^ m₂ := congrArg Subtype.val h
    by_contra hne
    have hpow : Fin2.odometer ^ (m₁ - m₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
    have hnat : Fin2.odometer ^ (m₁ - m₂).natAbs = 1 := by
      cases Int.natAbs_eq (m₁ - m₂) with
      | inl hpos =>
        have h' := congrArg (fun k : ℤ ↦ Fin2.odometer ^ k) hpos
        rw [hpow, zpow_natCast] at h'; exact h'.symm
      | inr hneg =>
        have h' := congrArg (fun k : ℤ ↦ Fin2.odometer ^ k) hneg
        rw [hpow, zpow_neg, zpow_natCast, eq_comm, inv_eq_one] at h'; exact h'
    exact Fin2.not_isOfFinOrder_odometer
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨(m₁ - m₂).natAbs, Int.natAbs_pos.mpr (sub_ne_zero.mpr hne),
        hnat⟩)
  let fHom : Multiplicative ℤ →* G :=
    { toFun := fun m ↦ ⟨Fin2.odometer ^ Multiplicative.toAdd m, Multiplicative.toAdd m, rfl⟩
      map_one' := Subtype.ext (zpow_zero _)
      map_mul' := fun m₁ m₂ ↦ Subtype.ext (zpow_add _ _ _) }
  let e : Multiplicative ℤ ≃* G := MulEquiv.ofBijective fHom
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective (hzpow_inj h),
      fun ⟨_, m, hm⟩ ↦ ⟨Multiplicative.ofAdd m, Subtype.ext hm⟩⟩
  let φ : G →* Multiplicative (ZMod 3) :=
    (Int.castAddHom (ZMod 3)).toMultiplicative.comp e.symm.toMonoidHom
  obtain ⟨k, hk⟩ := hCSP φ.ker (Subgroup.finiteIndex_ker φ)
  let g₀ : G := ⟨Fin2.odometer ^ (2 ^ k), Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩
  have hpow_mem : g₀ ∈ (levelStabilizer G k).subgroupOf G := by
    rw [Subgroup.mem_subgroupOf, mem_levelStabilizer_iff_levelHom]
    refine ⟨g₀.2, ?_⟩
    have hord : orderOf (levelHom k Fin2.odometer) = 2 ^ k := by
      simpa using Fin2.isSphericallyTransitive_odometer.orderOf_levelHom k
    change levelHom k (Fin2.odometer ^ (2 ^ k)) = 1
    rw [map_pow, ← hord, pow_orderOf_eq_one]
  have hker := hk hpow_mem
  rw [MonoidHom.mem_ker] at hker
  have he_symm : e.symm g₀ = Multiplicative.ofAdd ((2 ^ k : ℕ) : ℤ) :=
    e.injective (by
      rw [MulEquiv.apply_symm_apply]
      apply Subtype.ext
      change Fin2.odometer ^ (2 ^ k) = Fin2.odometer ^ ((2 ^ k : ℕ) : ℤ)
      rw [zpow_natCast])
  have h0 : ((2 ^ k : ℕ) : ZMod 3) = 0 := by
    simpa [φ, he_symm] using congrArg Multiplicative.toAdd hker
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h0)

/-- On the binary tree, the congruence kernel of $\langle \tau \rangle$ is nontrivial. -/
theorem congruenceKernel_zpowers_odometer_ne_bot :
    congruenceKernel (Subgroup.zpowers Fin2.odometer) ≠ ⊥ := by
  rw [ne_eq, congruenceKernel_eq_bot_iff]
  exact not_hasCongruenceSubgroupProperty_zpowers_odometer

end Completions

end PaperLib.TreeAut
