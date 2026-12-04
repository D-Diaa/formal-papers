module

public import PaperLib.Topology.Category.InverseLimit
public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient

import Mathlib.Topology.Bases
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Sequential Lie Approximation of Second-Countable Compact Groups and Quotients

This module develops sequential projective Lie approximation for second-countable compact
Hausdorff topological groups and their closed normal quotients, reusing `Topology.InverseSeq`,
`Topology.InverseLimit`, `Subgroup.towerTransitionMap`, `Subgroup.ProjectiveLimit`, and
`Subgroup.continuousMulEquivProjectiveLimit`.

## Main declarations

* `QuotientGroup.secondCountableTopology_quotient` and
  `TopologicalGroup.secondCountableTopology_cantorGroup`: second-countability for quotients of
  second-countable topological groups and for `TopologicalGroup.CantorGroup`.
* `Topology.lieQuotientInverseSeq`, `Topology.lieQuotientInverseSeqProj`,
  `Topology.projectiveLimitHomeomorphLieQuotientInverseLimit`, and
  `Topology.homeomorphLieQuotientInverseLimit`: countable inverse sequences of quotient groups
  along an antitone normal subgroup tower, canonical projections, and homeomorphisms with
  `Topology.InverseLimit`.
* `Subgroup.continuousMulEquivQuotientProjectiveLimit` and
  `Topology.homeomorphQuotientLieQuotientInverseLimit`: identification of a quotient $G / H$
  with the projective limit $\varprojlim_{n \in \mathbb{N}} G / N_n$ when
  $\bigcap_{n \in \mathbb{N}} N_n = H$ and each $N_n$ is compact normal with Hausdorff quotient.
* `TopologicalGroup.exists_decreasing_isLieQuotientKernel_of_secondCountable_compact` and
  `TopologicalGroup.exists_decreasing_isLieQuotientKernel_of_isClosed_normal`: existence of a
  decreasing sequence $(N_n)_{n \in \mathbb{N}}$ of compact-kernel Lie quotient subgroups on any
  second-countable compact Hausdorff group (converging to $\{1\}$) and for any closed normal
  subgroup $H$ (with $\bigcap_{n \in \mathbb{N}} N_n = H$).
* `TopologicalGroup.exists_decreasing_isLieQuotientKernel_cantorGroup` and
  `TopologicalGroup.not_exists_decreasing_isLieQuotientKernel_zmod_two_top`: positive witness on
  `TopologicalGroup.CantorGroup` and Hausdorffness-sharpness counterexample on indiscrete
  `Multiplicative (ZMod 2)`.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

section SecondCountability

namespace QuotientGroup

/-- Any quotient $G / N$ of a second-countable group with continuous multiplication is
second-countable. -/
theorem secondCountableTopology_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [SecondCountableTopology G] (N : Subgroup G) :
    SecondCountableTopology (G ⧸ N) :=
  TopologicalSpace.Quotient.secondCountableTopology QuotientGroup.isOpenMap_coe

end QuotientGroup

namespace TopologicalGroup

/-- The Cantor group $\prod_{n \in \mathbb{N}} \{1, -1\}$ is second-countable. -/
theorem secondCountableTopology_cantorGroup : SecondCountableTopology CantorGroup :=
  inferInstance

end TopologicalGroup

end SecondCountability

section LieQuotientInverseSequences

namespace Topology

universe u

/-- The countable inverse sequence $(G / N_n, \pi_{n, n+1})_{n \in \mathbb{N}}$ built from an
antitone sequence $(N_n)_{n \in \mathbb{N}}$ of normal subgroups of $G$ and canonical transition
homomorphisms `Subgroup.towerTransitionMap`. -/
abbrev lieQuotientInverseSeq {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) : InverseSeq.{u} where
  obj n := G ⧸ N n
  bond n := Subgroup.towerTransitionMap N hanti (Nat.le_succ n)

/-- Definitional characterization of `Topology.lieQuotientInverseSeq`. -/
lemma lieQuotientInverseSeq_def {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) :
    lieQuotientInverseSeq N hanti =
      { obj := fun n ↦ G ⧸ N n
        bond := fun n ↦ Subgroup.towerTransitionMap N hanti (Nat.le_succ n) } :=
  (rfl)

/-- The level-$n$ object of `Topology.lieQuotientInverseSeq N hanti` is `G ⧸ N n`. -/
theorem lieQuotientInverseSeq_obj {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) (n : ℕ) :
    (lieQuotientInverseSeq N hanti).obj n = (G ⧸ N n) :=
  (rfl)

/-- The $n$-th single-step bonding map of `Topology.lieQuotientInverseSeq N hanti` is
`Subgroup.towerTransitionMap N hanti (Nat.le_succ n)`. -/
theorem lieQuotientInverseSeq_bond {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) (n : ℕ) :
    (lieQuotientInverseSeq N hanti).bond n =
      Subgroup.towerTransitionMap N hanti (Nat.le_succ n) :=
  (rfl)

/-- Every multi-step bonding map of `Topology.lieQuotientInverseSeq N hanti` sends the coset
`QuotientGroup.mk g` in $G / N_m$ to `QuotientGroup.mk g` in $G / N_n$. -/
theorem lieQuotientInverseSeq_bondingMap_mk {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) {n m : ℕ} (h : n ≤ m) (g : G) :
    (lieQuotientInverseSeq N hanti).bondingMap n m h (QuotientGroup.mk g) =
      QuotientGroup.mk g := by
  induction h with
  | refl => simp
  | @step k hnk ih =>
    rw [InverseSeq.bondingMap_succ_right _ hnk, lieQuotientInverseSeq_bond,
      Subgroup.towerTransitionMap_mk, ih]

/-- Every multi-step bonding map of `Topology.lieQuotientInverseSeq N hanti` coincides with
`Subgroup.towerTransitionMap`. -/
theorem lieQuotientInverseSeq_bondingMap_eq_towerTransitionMap {G : Type u} [Group G]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N) {n m : ℕ} (h : n ≤ m)
    (q : G ⧸ N m) :
    (lieQuotientInverseSeq N hanti).bondingMap n m h q =
      Subgroup.towerTransitionMap N hanti h q := by
  induction q using QuotientGroup.induction_on with
  | H g => exact lieQuotientInverseSeq_bondingMap_mk N hanti h g

/-- Every single-step bonding map of `Topology.lieQuotientInverseSeq N hanti` is continuous for
the quotient topologies. -/
theorem continuous_lieQuotientInverseSeq_bond {G : Type u} [Group G] [TopologicalSpace G]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N) (n : ℕ) :
    Continuous ((lieQuotientInverseSeq N hanti).bond n) :=
  Subgroup.continuous_towerTransitionMap N hanti (Nat.le_succ n)

/-- Canonical projection $g \mapsto (g N_n)_{n \in \mathbb{N}}$ from $G$ into the sequential
inverse limit $\varprojlim (G / N_n)$. -/
def lieQuotientInverseSeqProj {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) (g : G) :
    InverseLimit (lieQuotientInverseSeq N hanti) :=
  ⟨fun _ ↦ QuotientGroup.mk g, fun _ ↦ rfl⟩

/-- Definitional characterization of `Topology.lieQuotientInverseSeqProj`. -/
lemma lieQuotientInverseSeqProj_def {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) :
    lieQuotientInverseSeqProj N hanti =
      fun g ↦ ⟨fun _ ↦ QuotientGroup.mk g, fun _ ↦ rfl⟩ :=
  (rfl)

/-- Coordinate evaluation of `Topology.lieQuotientInverseSeqProj`. -/
@[simp, grind =]
theorem lieQuotientInverseSeqProj_apply {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) (g : G) (n : ℕ) :
    lieQuotientInverseSeqProj N hanti g n = QuotientGroup.mk g :=
  (rfl)

/-- `Topology.lieQuotientInverseSeqProj` sends the identity element to $1$ in every coordinate. -/
theorem lieQuotientInverseSeqProj_one {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) (n : ℕ) :
    lieQuotientInverseSeqProj N hanti 1 n = 1 := by
  simp only [lieQuotientInverseSeqProj_apply, QuotientGroup.mk_one]

/-- `Topology.lieQuotientInverseSeqProj` is multiplicative in every coordinate. -/
theorem lieQuotientInverseSeqProj_mul {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) (g h : G) (n : ℕ) :
    lieQuotientInverseSeqProj N hanti (g * h) n =
      lieQuotientInverseSeqProj N hanti g n * lieQuotientInverseSeqProj N hanti h n := by
  simp only [lieQuotientInverseSeqProj_apply, QuotientGroup.mk_mul]

/-- `Topology.lieQuotientInverseSeqProj` respects inversion in every coordinate. -/
theorem lieQuotientInverseSeqProj_inv {G : Type u} [Group G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) (g : G) (n : ℕ) :
    lieQuotientInverseSeqProj N hanti g⁻¹ n = (lieQuotientInverseSeqProj N hanti g n)⁻¹ := by
  simp only [lieQuotientInverseSeqProj_apply, QuotientGroup.mk_inv]

/-- `Topology.lieQuotientInverseSeqProj` is continuous. -/
@[fun_prop]
theorem continuous_lieQuotientInverseSeqProj {G : Type u} [Group G] [TopologicalSpace G]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N) :
    Continuous (lieQuotientInverseSeqProj N hanti) := by
  rw [lieQuotientInverseSeqProj_def]
  exact Continuous.subtype_mk (continuous_pi fun _ ↦ QuotientGroup.continuous_mk) _

/-- Canonical homeomorphism identifying `Subgroup.ProjectiveLimit N hanti` with the sequential
inverse limit `Topology.InverseLimit (lieQuotientInverseSeq N hanti)`. -/
def projectiveLimitHomeomorphLieQuotientInverseLimit {G : Type u} [Group G]
    [TopologicalSpace G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N) :
    Subgroup.ProjectiveLimit N hanti ≃ₜ InverseLimit (lieQuotientInverseSeq N hanti) where
  toFun x := ⟨x.1, fun n ↦ x.2 (Nat.le_succ n)⟩
  invFun y := ⟨y.1, fun i j hij ↦ by
    rw [← lieQuotientInverseSeq_bondingMap_eq_towerTransitionMap N hanti hij]
    exact InverseLimit.forall_bond_eq_iff_forall_bondingMap_eq.mp y.2 hij⟩
  left_inv x := Subgroup.ProjectiveLimit.ext fun _ ↦ rfl
  right_inv y := InverseLimit.ext fun _ ↦ rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

/-- Definitional characterization of
`Topology.projectiveLimitHomeomorphLieQuotientInverseLimit`. -/
lemma projectiveLimitHomeomorphLieQuotientInverseLimit_def {G : Type u} [Group G]
    [TopologicalSpace G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (x : Subgroup.ProjectiveLimit N hanti) :
    (projectiveLimitHomeomorphLieQuotientInverseLimit N hanti x : ∀ n, G ⧸ N n) = x.1 :=
  (rfl)

/-- Coordinate evaluation of `Topology.projectiveLimitHomeomorphLieQuotientInverseLimit`. -/
@[simp, grind =]
theorem projectiveLimitHomeomorphLieQuotientInverseLimit_apply_coe {G : Type u} [Group G]
    [TopologicalSpace G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (x : Subgroup.ProjectiveLimit N hanti) (n : ℕ) :
    projectiveLimitHomeomorphLieQuotientInverseLimit N hanti x n = x.1 n :=
  (rfl)

/-- Coordinate evaluation of the inverse of
`Topology.projectiveLimitHomeomorphLieQuotientInverseLimit`. -/
@[simp, grind =]
theorem projectiveLimitHomeomorphLieQuotientInverseLimit_symm_apply_coe {G : Type u} [Group G]
    [TopologicalSpace G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (y : InverseLimit (lieQuotientInverseSeq N hanti)) (n : ℕ) :
    ((projectiveLimitHomeomorphLieQuotientInverseLimit N hanti).symm y).1 n = y n :=
  (rfl)

/-- Canonical homeomorphism $G \simeq_t \varprojlim (G / N_n)$ onto the sequential inverse limit
for an antitone tower $(N_n)_{n \in \mathbb{N}}$ of compact normal subgroups with Hausdorff
quotients, trivial intersection, and neighborhood concentration. -/
noncomputable def homeomorphLieQuotientInverseLimit {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = ⊥)
    (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ n, (N n : Set G) ⊆ U) :
    G ≃ₜ InverseLimit (lieQuotientInverseSeq N hanti) :=
  (Subgroup.continuousMulEquivProjectiveLimit N hanti hcomp hiInf hnhds).toHomeomorph.trans
    (projectiveLimitHomeomorphLieQuotientInverseLimit N hanti)

/-- Definitional characterization of `Topology.homeomorphLieQuotientInverseLimit`. -/
lemma homeomorphLieQuotientInverseLimit_def {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hcomp : ∀ n, CompactSpace (N n)) [∀ n, T2Space (G ⧸ N n)]
    (hiInf : (⨅ n, N n) = ⊥) (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ n, (N n : Set G) ⊆ U) :
    ⇑(homeomorphLieQuotientInverseLimit N hanti hcomp hiInf hnhds) =
      lieQuotientInverseSeqProj N hanti := by
  ext g n
  rfl

/-- Coordinate evaluation of `Topology.homeomorphLieQuotientInverseLimit`. -/
@[simp, grind =]
theorem homeomorphLieQuotientInverseLimit_apply_coe {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (N : ℕ → Subgroup G)
    [∀ n, (N n).Normal] (hanti : Antitone N) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = ⊥)
    (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ n, (N n : Set G) ⊆ U) (g : G) (n : ℕ) :
    homeomorphLieQuotientInverseLimit N hanti hcomp hiInf hnhds g n = QuotientGroup.mk g := by
  rw [homeomorphLieQuotientInverseLimit_def]
  rfl

/-- `Topology.homeomorphLieQuotientInverseLimit` preserves the identity in every coordinate. -/
theorem homeomorphLieQuotientInverseLimit_one {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hcomp : ∀ n, CompactSpace (N n)) [∀ n, T2Space (G ⧸ N n)]
    (hiInf : (⨅ n, N n) = ⊥) (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ n, (N n : Set G) ⊆ U) (n : ℕ) :
    homeomorphLieQuotientInverseLimit N hanti hcomp hiInf hnhds 1 n = 1 := by
  simp only [homeomorphLieQuotientInverseLimit_apply_coe, QuotientGroup.mk_one]

/-- `Topology.homeomorphLieQuotientInverseLimit` is multiplicative in every coordinate. -/
theorem homeomorphLieQuotientInverseLimit_mul {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hcomp : ∀ n, CompactSpace (N n)) [∀ n, T2Space (G ⧸ N n)]
    (hiInf : (⨅ n, N n) = ⊥) (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ n, (N n : Set G) ⊆ U)
    (g h : G) (n : ℕ) :
    homeomorphLieQuotientInverseLimit N hanti hcomp hiInf hnhds (g * h) n =
      homeomorphLieQuotientInverseLimit N hanti hcomp hiInf hnhds g n *
        homeomorphLieQuotientInverseLimit N hanti hcomp hiInf hnhds h n := by
  simp only [homeomorphLieQuotientInverseLimit_apply_coe, QuotientGroup.mk_mul]

/-- `Topology.homeomorphLieQuotientInverseLimit` preserves inversion in every coordinate. -/
theorem homeomorphLieQuotientInverseLimit_inv {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hcomp : ∀ n, CompactSpace (N n)) [∀ n, T2Space (G ⧸ N n)]
    (hiInf : (⨅ n, N n) = ⊥) (hnhds : ∀ U ∈ 𝓝 (1 : G), ∃ n, (N n : Set G) ⊆ U)
    (g : G) (n : ℕ) :
    homeomorphLieQuotientInverseLimit N hanti hcomp hiInf hnhds g⁻¹ n =
      (homeomorphLieQuotientInverseLimit N hanti hcomp hiInf hnhds g n)⁻¹ := by
  simp only [homeomorphLieQuotientInverseLimit_apply_coe, QuotientGroup.mk_inv]

end Topology

namespace Subgroup

universe u

private theorem isClosed_of_t2_quotient {G : Type u} [Group G] [TopologicalSpace G]
    (N : Subgroup G) [N.Normal] [T2Space (G ⧸ N)] : IsClosed (N : Set G) := by
  have heq : (N : Set G) = (QuotientGroup.mk : G → G ⧸ N) ⁻¹' {1} := by
    ext g
    simp
  exact heq ▸ isClosed_singleton.preimage QuotientGroup.continuous_mk

/-- Quotient topological group isomorphism $(G / H) \simeq_{t*} \varprojlim_{n \in \mathbb{N}}
G / N_n$ for a normal subgroup $H \trianglelefteq G$ and an antitone tower
$(N_n)_{n \in \mathbb{N}}$ of compact normal subgroups with $H \le N_n$, Hausdorff quotients
$G / N_n$, and $\bigcap_{n \in \mathbb{N}} N_n = H$. -/
noncomputable def continuousMulEquivQuotientProjectiveLimit {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.Normal]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hHN : ∀ n, H ≤ N n) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = H) :
    (G ⧸ H) ≃ₜ* ProjectiveLimit N hanti := by
  let K : ℕ → Subgroup (G ⧸ H) := fun n ↦ (N n).map (QuotientGroup.mk' H)
  have hK_norm : ∀ n, (K n).Normal := fun n ↦
    Subgroup.Normal.map inferInstance (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  have hK_anti : Antitone K := fun _ _ hij ↦ Subgroup.map_mono (hanti hij)
  have hK_comp : ∀ n, CompactSpace (K n) := fun n ↦ by
    have hNc : IsCompact (N n : Set G) := isCompact_iff_compactSpace.mpr (hcomp n)
    have himg : (K n : Set (G ⧸ H)) = QuotientGroup.mk '' (N n : Set G) := by
      ext q
      simp [K, Subgroup.coe_map]
    exact isCompact_iff_compactSpace.mp
      (himg ▸ hNc.image QuotientGroup.continuous_mk)
  let stageIso : ∀ n, (G ⧸ H) ⧸ K n ≃ₜ* G ⧸ N n := fun n ↦
    quotientQuotientContinuousMulEquiv H (N n) (hHN n)
  have hK_t2 : ∀ n, T2Space ((G ⧸ H) ⧸ K n) := fun n ↦
    (stageIso n).toHomeomorph.symm.t2Space
  have hK_iInf : (⨅ n, K n) = ⊥ := by
    refine eq_bot_iff.mpr fun q hq ↦ ?_
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hgN : ∀ n, g ∈ N n := fun n ↦ by
        obtain ⟨x, hx, hxq⟩ := Subgroup.mem_map.mp (Subgroup.mem_iInf.mp hq n)
        have hxg : x⁻¹ * g ∈ H := QuotientGroup.eq.mp hxq
        simpa using (N n).mul_mem hx (hHN n hxg)
      have hgH : g ∈ H := hiInf ▸ Subgroup.mem_iInf.mpr hgN
      exact (QuotientGroup.eq_one_iff g).mpr hgH
  have hH_closed : IsClosed (H : Set G) := by
    have heq : (H : Set G) = ⋂ n, (N n : Set G) := by
      ext g
      simp [← hiInf]
    exact heq ▸ isClosed_iInter fun n ↦ isClosed_of_t2_quotient (N n)
  have _ : T3Space (G ⧸ H) := QuotientGroup.instT3Space H
  have hK_nhds : ∀ U ∈ 𝓝 (1 : G ⧸ H), ∃ n, (K n : Set (G ⧸ H)) ⊆ U :=
    fun _ hU ↦ exists_subset_nhds_of_iInf_eq_bot K hK_comp hK_anti hK_iInf hU
  let e₁ : (G ⧸ H) ≃ₜ* ProjectiveLimit K hK_anti :=
    continuousMulEquivProjectiveLimit K hK_anti hK_comp hK_iInf hK_nhds
  have hcompat_fwd : ∀ ⦃i j : ℕ⦄ (hij : i ≤ j) (q : (G ⧸ H) ⧸ K j),
      towerTransitionMap N hanti hij (stageIso j q) =
        stageIso i (towerTransitionMap K hK_anti hij q) := by
    intro i j hij q
    induction q using QuotientGroup.induction_on with
    | H x =>
      induction x using QuotientGroup.induction_on with
      | H g =>
        change towerTransitionMap N hanti hij
            (quotientQuotientContinuousMulEquiv H (N j) (hHN j)
              ((QuotientGroup.mk g : G ⧸ H) : (G ⧸ H) ⧸ K j)) =
          quotientQuotientContinuousMulEquiv H (N i) (hHN i)
            (towerTransitionMap K hK_anti hij
              ((QuotientGroup.mk g : G ⧸ H) : (G ⧸ H) ⧸ K j))
        rw [quotientQuotientContinuousMulEquiv_mk, towerTransitionMap_mk,
          towerTransitionMap_mk, quotientQuotientContinuousMulEquiv_mk]
  have hcompat_bwd : ∀ ⦃i j : ℕ⦄ (hij : i ≤ j) (q : G ⧸ N j),
      towerTransitionMap K hK_anti hij ((stageIso j).symm q) =
        (stageIso i).symm (towerTransitionMap N hanti hij q) := by
    intro i j hij q
    apply (stageIso i).injective
    have hfwd := hcompat_fwd hij ((stageIso j).symm q)
    rw [(stageIso j).apply_symm_apply] at hfwd
    rw [(stageIso i).apply_symm_apply]
    exact hfwd.symm
  let e₂ : ProjectiveLimit K hK_anti ≃ₜ* ProjectiveLimit N hanti :=
    { toFun := fun x ↦
        ⟨fun n ↦ stageIso n (x.1 n), fun _ _ hij ↦ by
          rw [hcompat_fwd hij, x.2 hij]⟩
      invFun := fun y ↦
        ⟨fun n ↦ (stageIso n).symm (y.1 n), fun _ _ hij ↦ by
          rw [hcompat_bwd hij, y.2 hij]⟩
      left_inv := fun x ↦ ProjectiveLimit.ext fun n ↦ (stageIso n).symm_apply_apply _
      right_inv := fun y ↦ ProjectiveLimit.ext fun n ↦ (stageIso n).apply_symm_apply _
      map_mul' := fun x y ↦ ProjectiveLimit.ext fun n ↦ (stageIso n).map_mul _ _
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun n ↦ (stageIso n).continuous.comp
          ((continuous_apply n).comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun n ↦ (stageIso n).continuous_symm.comp
          ((continuous_apply n).comp continuous_subtype_val)) _ }
  exact e₁.trans e₂

/-- Definitional action of `Subgroup.continuousMulEquivQuotientProjectiveLimit` on cosets
`QuotientGroup.mk g`. -/
lemma continuousMulEquivQuotientProjectiveLimit_def {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.Normal]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hHN : ∀ n, H ≤ N n) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = H) (g : G) :
    (continuousMulEquivQuotientProjectiveLimit H N hanti hHN hcomp hiInf
      (QuotientGroup.mk g)).1 = fun _ ↦ QuotientGroup.mk g := by
  funext n
  change quotientQuotientContinuousMulEquiv H (N n) (hHN n)
    (QuotientGroup.mk (QuotientGroup.mk g)) = QuotientGroup.mk g
  exact quotientQuotientContinuousMulEquiv_mk H (N n) (hHN n) g

/-- Coordinate evaluation of `Subgroup.continuousMulEquivQuotientProjectiveLimit` on cosets
`QuotientGroup.mk g`. -/
@[simp, grind =]
theorem continuousMulEquivQuotientProjectiveLimit_apply_coe {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.Normal]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hHN : ∀ n, H ≤ N n) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = H) (g : G) (n : ℕ) :
    (continuousMulEquivQuotientProjectiveLimit H N hanti hHN hcomp hiInf
      (QuotientGroup.mk g)).1 n = QuotientGroup.mk g :=
  congrFun (continuousMulEquivQuotientProjectiveLimit_def H N hanti hHN hcomp hiInf g) n

end Subgroup

namespace Topology

universe u

/-- Canonical homeomorphism $G / H \simeq_t \varprojlim (G / N_n)$ onto the sequential inverse
limit for a normal subgroup $H \trianglelefteq G$ and an antitone tower $(N_n)_{n \in \mathbb{N}}$
of compact normal subgroups with $H \le N_n$, Hausdorff quotients, and
$\bigcap_{n \in \mathbb{N}} N_n = H$. -/
noncomputable def homeomorphQuotientLieQuotientInverseLimit {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.Normal]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hHN : ∀ n, H ≤ N n) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = H) :
    (G ⧸ H) ≃ₜ InverseLimit (lieQuotientInverseSeq N hanti) :=
  (Subgroup.continuousMulEquivQuotientProjectiveLimit H N hanti hHN hcomp
    hiInf).toHomeomorph.trans (projectiveLimitHomeomorphLieQuotientInverseLimit N hanti)

/-- Definitional action of `Topology.homeomorphQuotientLieQuotientInverseLimit` on cosets
`QuotientGroup.mk g`. -/
lemma homeomorphQuotientLieQuotientInverseLimit_def {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.Normal]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hHN : ∀ n, H ≤ N n) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = H) (g : G) :
    (homeomorphQuotientLieQuotientInverseLimit H N hanti hHN hcomp hiInf
      (QuotientGroup.mk g) : ∀ n, G ⧸ N n) = fun _ ↦ QuotientGroup.mk g := by
  exact Subgroup.continuousMulEquivQuotientProjectiveLimit_def H N hanti hHN hcomp hiInf g

/-- Coordinate evaluation of `Topology.homeomorphQuotientLieQuotientInverseLimit` on cosets
`QuotientGroup.mk g`. -/
@[simp, grind =]
theorem homeomorphQuotientLieQuotientInverseLimit_apply_coe {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.Normal]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hHN : ∀ n, H ≤ N n) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = H) (g : G) (n : ℕ) :
    homeomorphQuotientLieQuotientInverseLimit H N hanti hHN hcomp hiInf
      (QuotientGroup.mk g) n = QuotientGroup.mk g := by
  exact Subgroup.continuousMulEquivQuotientProjectiveLimit_apply_coe
    H N hanti hHN hcomp hiInf g n

/-- `Topology.homeomorphQuotientLieQuotientInverseLimit` preserves the identity in every
coordinate. -/
@[simp]
theorem homeomorphQuotientLieQuotientInverseLimit_one {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.Normal]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hHN : ∀ n, H ≤ N n) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = H) (n : ℕ) :
    homeomorphQuotientLieQuotientInverseLimit H N hanti hHN hcomp hiInf 1 n = 1 :=
  homeomorphQuotientLieQuotientInverseLimit_apply_coe H N hanti hHN hcomp hiInf 1 n

/-- `Topology.homeomorphQuotientLieQuotientInverseLimit` is multiplicative in every
coordinate. -/
@[simp, grind =]
theorem homeomorphQuotientLieQuotientInverseLimit_mul {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.Normal]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hHN : ∀ n, H ≤ N n) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = H) (q₁ q₂ : G ⧸ H) (n : ℕ) :
    homeomorphQuotientLieQuotientInverseLimit H N hanti hHN hcomp hiInf (q₁ * q₂) n =
      homeomorphQuotientLieQuotientInverseLimit H N hanti hHN hcomp hiInf q₁ n *
        homeomorphQuotientLieQuotientInverseLimit H N hanti hHN hcomp hiInf q₂ n := by
  change (Subgroup.continuousMulEquivQuotientProjectiveLimit H N hanti hHN hcomp hiInf
    (q₁ * q₂)).1 n = _
  rw [map_mul]
  rfl

/-- `Topology.homeomorphQuotientLieQuotientInverseLimit` respects inversion in every
coordinate. -/
@[simp, grind =]
theorem homeomorphQuotientLieQuotientInverseLimit_inv {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.Normal]
    (N : ℕ → Subgroup G) [∀ n, (N n).Normal] (hanti : Antitone N)
    (hHN : ∀ n, H ≤ N n) (hcomp : ∀ n, CompactSpace (N n))
    [∀ n, T2Space (G ⧸ N n)] (hiInf : (⨅ n, N n) = H) (q : G ⧸ H) (n : ℕ) :
    homeomorphQuotientLieQuotientInverseLimit H N hanti hHN hcomp hiInf q⁻¹ n =
      (homeomorphQuotientLieQuotientInverseLimit H N hanti hHN hcomp hiInf q n)⁻¹ := by
  change (Subgroup.continuousMulEquivQuotientProjectiveLimit H N hanti hHN hcomp hiInf
    q⁻¹).1 n = _
  rw [map_inv]
  rfl

end Topology

end LieQuotientInverseSequences

section CompactSequentialApproximation

namespace TopologicalGroup

private def approxSubgroupTower {G : Type*} [Group G] (K : ℕ → Subgroup G) : ℕ → Subgroup G
  | 0 => K 0
  | n + 1 => approxSubgroupTower K n ⊓ K (n + 1)

/-- **Sequential Peter–Weyl approximation**: every second-countable compact Hausdorff topological
group $G$ admits a decreasing sequence $(N_n)_{n \in \mathbb{N}}$ of compact-kernel Lie quotient
subgroups with trivial intersection $\bigcap_{n \in \mathbb{N}} N_n = \{1\}$ and neighborhood
concentration at $1$. -/
theorem exists_decreasing_isLieQuotientKernel_of_secondCountable_compact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] :
    ∃ N : ℕ → Subgroup G,
      (∀ n : ℕ, (N n).IsLieQuotientKernel) ∧ Antitone N ∧ (⨅ n : ℕ, N n) = ⊥ ∧
        ∀ U ∈ 𝓝 (1 : G), ∃ n : ℕ, (N n : Set G) ⊆ U := by
  classical
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (𝓝 (1 : G))
  let K : ℕ → Subgroup G := fun n ↦
    (peterWeyl_exists_isLieQuotientKernel_subset_nhds (hB.mem n)).choose
  have hK_ker : ∀ n, (K n).IsLieQuotientKernel := fun n ↦
    (peterWeyl_exists_isLieQuotientKernel_subset_nhds (hB.mem n)).choose_spec.1
  have hK_sub : ∀ n, (K n : Set G) ⊆ B n := fun n ↦
    (peterWeyl_exists_isLieQuotientKernel_subset_nhds (hB.mem n)).choose_spec.2
  let N : ℕ → Subgroup G := approxSubgroupTower K
  have hN_ker : ∀ n, (N n).IsLieQuotientKernel := fun n ↦ by
    induction n with
    | zero => exact hK_ker 0
    | succ n ih => exact TopologicalGroup.Subgroup.IsLieQuotientKernel.inf ih (hK_ker (n + 1))
  have hN_anti : Antitone N := antitone_nat_of_succ_le fun n ↦ inf_le_left
  have hN_sub_B : ∀ n : ℕ, ∀ g ∈ N n, g ∈ B n := by
    intro n g hg
    cases n with
    | zero => exact hK_sub 0 hg
    | succ n => exact hK_sub (n + 1) hg.2
  have hN_nhds : ∀ U ∈ 𝓝 (1 : G), ∃ n : ℕ, (N n : Set G) ⊆ U := by
    intro U hU
    obtain ⟨n, hnU⟩ := hB.mem_iff.mp hU
    exact ⟨n, fun g hg ↦ hnU (hN_sub_B n g hg)⟩
  have hN_iInf : (⨅ n : ℕ, N n) = ⊥ := by
    refine eq_bot_iff.mpr fun g hg ↦ ?_
    by_contra hne
    have hU : ({g}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
      isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne)
    obtain ⟨n, hnU⟩ := hN_nhds _ hU
    exact hnU (Subgroup.mem_iInf.mp hg n) rfl
  exact ⟨N, hN_ker, hN_anti, hN_iInf, hN_nhds⟩

/-- **Sequential Lie approximation modulo a closed normal subgroup**: in any second-countable
compact Hausdorff topological group $G$, every closed normal subgroup $H \trianglelefteq G$ is the
intersection $H = \bigcap_{n \in \mathbb{N}} N_n$ of a decreasing sequence
$(N_n)_{n \in \mathbb{N}}$ of compact-kernel Lie quotient subgroups containing $H$. -/
theorem exists_decreasing_isLieQuotientKernel_of_isClosed_normal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) :
    ∃ N : ℕ → Subgroup G,
      (∀ n : ℕ, (N n).IsLieQuotientKernel) ∧ Antitone N ∧ (∀ n : ℕ, H ≤ N n) ∧
        (⨅ n : ℕ, N n) = H := by
  have _ : T3Space (G ⧸ H) := QuotientGroup.instT3Space H
  have _ : SecondCountableTopology (G ⧸ H) := QuotientGroup.secondCountableTopology_quotient H
  obtain ⟨K, hK_ker, hK_anti, hK_iInf, -⟩ :=
    exists_decreasing_isLieQuotientKernel_of_secondCountable_compact (G := G ⧸ H)
  have hH_comp : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let π : G →* G ⧸ H := QuotientGroup.mk' H
  let N : ℕ → Subgroup G := fun n ↦ (K n).comap π
  refine ⟨N, fun n ↦ exists_isLieQuotientKernel_of_quotient hH_comp (hK_ker n),
    fun _ _ hmn ↦ Subgroup.comap_mono (hK_anti hmn), fun n g hg ↦ ?_, ?_⟩
  · change QuotientGroup.mk' H g ∈ K n
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg]
    exact (K n).one_mem
  · refine le_antisymm (fun g hg ↦ ?_) (le_iInf fun n g hg ↦ ?_)
    · have hgK : QuotientGroup.mk' H g ∈ ⨅ n : ℕ, K n :=
        Subgroup.mem_iInf.mpr fun n ↦ Subgroup.mem_iInf.mp hg n
      rw [hK_iInf, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hgK
      exact hgK
    · change QuotientGroup.mk' H g ∈ K n
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg]
      exact (K n).one_mem

end TopologicalGroup

end CompactSequentialApproximation

section Witnesses

namespace TopologicalGroup

/-- Positive witness: `TopologicalGroup.CantorGroup` admits a decreasing sequence of
compact-kernel Lie quotient subgroups converging to $\{1\}$. -/
theorem exists_decreasing_isLieQuotientKernel_cantorGroup :
    ∃ N : ℕ → Subgroup CantorGroup,
      (∀ n : ℕ, (N n).IsLieQuotientKernel) ∧ Antitone N ∧ (⨅ n : ℕ, N n) = ⊥ ∧
        ∀ U ∈ 𝓝 (1 : CantorGroup), ∃ n : ℕ, (N n : Set CantorGroup) ⊆ U :=
  have _ : SecondCountableTopology CantorGroup := secondCountableTopology_cantorGroup
  exists_decreasing_isLieQuotientKernel_of_secondCountable_compact

/-- Sharpness witness: indiscrete `Multiplicative (ZMod 2)` fails `T2Space` and admits no
decreasing sequence of compact-kernel Lie quotient subgroups with trivial intersection. -/
theorem not_exists_decreasing_isLieQuotientKernel_zmod_two_top :
    ¬ ∃ N : ℕ → Subgroup (Multiplicative (ZMod 2)),
      (∀ n : ℕ,
        @Subgroup.IsLieQuotientKernel (Multiplicative (ZMod 2)) _
          (⊤ : TopologicalSpace (Multiplicative (ZMod 2))) (N n)) ∧
      Antitone N ∧ (⨅ n : ℕ, N n) = ⊥ := by
  let G := Multiplicative (ZMod 2)
  let topG : TopologicalSpace G := ⊤
  rintro ⟨N, hker, -, hiInf⟩
  have ht2 : @T2Space G topG :=
    @Subgroup.t2Space_of_iInf_eq_bot G _ topG ℕ N
      (fun n ↦
        let _ := (hker n).normal
        (hker n).isFiniteDimRealLieGroup.t2Space)
      hiInf
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := @t2_separation G topG ht2 x y hxy
  rcases (@isOpen_top_iff G U).mp hUo with rfl | rfl
  · exact Set.notMem_empty x hxU
  · rcases (@isOpen_top_iff G V).mp hVo with rfl | rfl
    · exact Set.notMem_empty y hyV
    · exact Set.disjoint_iff.mp hdisj ⟨hxU, hyV⟩

end TopologicalGroup

end Witnesses
