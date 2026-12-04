/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Exponential.Generation
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Solvable Subgroups, Topological Closures, and Maximal Solvable Normal Subgroups

This module develops structural results on solvable subgroups, topological closures, Lie ideals
of closed normal subgroups, and maximal closed connected normal solvable subgroups in
finite-dimensional real Lie groups under standard Lean axioms:

1. **Topological Group Closures and Joins**: the commutator of topological closures lies in the
   closure of the commutator (`LieGroup.commutator_topologicalClosure_le`), topological closures
   of solvable subgroups are solvable in Hausdorff topological groups
   (`LieGroup.isSolvable_topologicalClosure`), and joins with a normal subgroup preserve
   preconnectedness (`LieGroup.isPreconnected_sup_of_normal`) and solvability
   (`LieGroup.isSolvable_sup_of_normal`).
2. **Lie Ideals and Solvability Correspondence**: closed normal subgroups of a finite-dimensional
   real Lie group yield Lie ideals of left-invariant derivations
   (`LieGroup.lieIdealOfNormalSubgroup`, `LieGroup.mem_lieIdealOfNormalSubgroup`), solvable Lie
   groups have solvable Lie algebras (`LieGroup.isSolvable_leftInvariantDerivation_of_isSolvable`),
   and closed solvable normal subgroups have solvable Lie ideals
   (`LieGroup.isSolvable_lieIdealOfNormalSubgroup`).
3. **Dimension Rigidity and Maximal Solvable Normal Subgroups**: nested closed subgroups with
   preconnected larger subgroup and equal Lie algebra dimension agree
   (`LieGroup.eq_of_le_of_finrank_lieSubalgebra_eq`), yielding a maximal closed preconnected
   solvable normal subgroup above any given one
   (`LieGroup.exists_maximal_isPreconnected_isClosed_normal_isSolvable`).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace LieGroup

/-! ### 1. Topological group closures and normal joins -/

section TopologicalGroup

/-- The commutator of the topological closures of two subgroups is contained in the topological
closure of their commutator. -/
theorem commutator_topologicalClosure_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A B : Subgroup G) :
    ⁅A.topologicalClosure, B.topologicalClosure⁆ ≤ ⁅A, B⁆.topologicalClosure := by
  rw [Subgroup.commutator_le]
  intro g₁ hg₁ g₂ hg₂
  let comm : G × G → G := fun p ↦ p.1 * p.2 * p.1⁻¹ * p.2⁻¹
  have hcont : Continuous comm :=
    ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
  have hprod : (g₁, g₂) ∈ _root_.closure ((A : Set G) ×ˢ (B : Set G)) := by
    rw [closure_prod_eq, ← Subgroup.topologicalClosure_coe, ← Subgroup.topologicalClosure_coe]
    exact ⟨hg₁, hg₂⟩
  have himg : comm (g₁, g₂) ∈ _root_.closure (comm '' ((A : Set G) ×ˢ (B : Set G))) :=
    image_closure_subset_closure_image hcont ⟨(g₁, g₂), hprod, rfl⟩
  have hsub : comm '' ((A : Set G) ×ˢ (B : Set G)) ⊆ ((⁅A, B⁆ : Subgroup G) : Set G) := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact Subgroup.commutator_mem_commutator ha hb
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
  exact _root_.closure_mono hsub himg

private lemma derivedSeries_map_topologicalClosure_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (k : ℕ) :
    (Subgroup.derivedSeries H.topologicalClosure k).map H.topologicalClosure.subtype ≤
      ((Subgroup.derivedSeries H k).map H.subtype).topologicalClosure := by
  induction k with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero]
    have htop1 : (⊤ : Subgroup H.topologicalClosure).map H.topologicalClosure.subtype =
        H.topologicalClosure := by
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have htop2 : (⊤ : Subgroup H).map H.subtype = H := by
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rw [htop1, htop2]
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator]
    calc
      ⁅(Subgroup.derivedSeries H.topologicalClosure k).map H.topologicalClosure.subtype,
        (Subgroup.derivedSeries H.topologicalClosure k).map H.topologicalClosure.subtype⁆
        ≤ ⁅((Subgroup.derivedSeries H k).map H.subtype).topologicalClosure,
            ((Subgroup.derivedSeries H k).map H.subtype).topologicalClosure⁆ :=
        Subgroup.commutator_mono ih ih
      _ ≤ ⁅(Subgroup.derivedSeries H k).map H.subtype,
            (Subgroup.derivedSeries H k).map H.subtype⁆.topologicalClosure :=
        commutator_topologicalClosure_le _ _
      _ = ((Subgroup.derivedSeries H (k + 1)).map H.subtype).topologicalClosure := by
        rw [← Subgroup.map_commutator, ← Subgroup.derivedSeries_succ]

private lemma topologicalClosure_bot_eq_bot
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] :
    (⊥ : Subgroup G).topologicalClosure = ⊥ :=
  le_antisymm (Subgroup.topologicalClosure_minimal _ le_rfl (by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton)) (Subgroup.le_topologicalClosure _)

/-- In a Hausdorff topological group, the topological closure of a solvable subgroup is solvable. -/
theorem isSolvable_topologicalClosure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (H : Subgroup G) [Group.IsSolvable H] :
    Group.IsSolvable H.topologicalClosure := by
  obtain ⟨N, hN⟩ := ‹Group.IsSolvable H›.solvable
  refine ⟨⟨N, le_bot_iff.mp fun x hx ↦ ?_⟩⟩
  have hmem : (x : G) ∈ ((Subgroup.derivedSeries H N).map H.subtype).topologicalClosure :=
    derivedSeries_map_topologicalClosure_le H N ⟨x, hx, rfl⟩
  rw [hN, Subgroup.map_bot, topologicalClosure_bot_eq_bot, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.mpr (Subtype.ext hmem)

private lemma coe_sup_eq_image_mul_of_normal
    {G : Type*} [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] :
    ((N₁ ⊔ N₂ : Subgroup G) : Set G) =
      (fun p : G × G ↦ p.1 * p.2) '' ((N₁ : Set G) ×ˢ (N₂ : Set G)) := by
  let S : Subgroup G :=
    { carrier := (fun p : G × G ↦ p.1 * p.2) '' ((N₁ : Set G) ×ˢ (N₂ : Set G))
      one_mem' := ⟨(1, 1), ⟨N₁.one_mem, N₂.one_mem⟩, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂⟩, rfl⟩
        refine ⟨(a₁ * (b₁ * a₂ * b₁⁻¹), b₁ * b₂),
          ⟨N₁.mul_mem ha₁ (‹N₁.Normal›.conj_mem a₂ ha₂ b₁), N₂.mul_mem hb₁ hb₂⟩, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        refine ⟨(b⁻¹ * a⁻¹ * b, b⁻¹),
          ⟨by simpa only [SetLike.mem_coe, inv_inv] using
            ‹N₁.Normal›.conj_mem a⁻¹ (N₁.inv_mem ha) b⁻¹, N₂.inv_mem hb⟩, ?_⟩
        group }
  have hsup : N₁ ⊔ N₂ = S := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · intro a ha
      exact ⟨(a, 1), ⟨ha, N₂.one_mem⟩, mul_one a⟩
    · intro b hb
      exact ⟨(1, b), ⟨N₁.one_mem, hb⟩, one_mul b⟩
    · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
  exact congrArg (fun K : Subgroup G ↦ (K : Set G)) hsup

/-- The join of a preconnected normal subgroup and a preconnected subgroup is preconnected. -/
theorem isPreconnected_sup_of_normal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N₁ N₂ : Subgroup G} [N₁.Normal]
    (h₁ : IsPreconnected (N₁ : Set G)) (h₂ : IsPreconnected (N₂ : Set G)) :
    IsPreconnected ((N₁ ⊔ N₂ : Subgroup G) : Set G) := by
  rw [coe_sup_eq_image_mul_of_normal N₁ N₂]
  exact (h₁.prod h₂).image _ continuous_mul.continuousOn

/-- The join of a solvable normal subgroup and a solvable subgroup is solvable. -/
theorem isSolvable_sup_of_normal
    {G : Type*} [Group G] {N₁ N₂ : Subgroup G} [N₁.Normal]
    [Group.IsSolvable N₁] [Group.IsSolvable N₂] :
    Group.IsSolvable ↥(N₁ ⊔ N₂) := by
  let K : Subgroup ↥(N₁ ⊔ N₂) := N₁.subgroupOf (N₁ ⊔ N₂)
  have hK_norm : K.Normal := Subgroup.Normal.subgroupOf ‹N₁.Normal› (N₁ ⊔ N₂)
  let eK : K ≃* N₁ := Subgroup.subgroupOfEquivOfLe le_sup_left
  have hK_solv : Group.IsSolvable K :=
    Group.isSolvable_of_isSolvable_injective (f := eK.toMonoidHom) eK.injective
  let f : N₂ →* ↥(N₁ ⊔ N₂) ⧸ K :=
    (QuotientGroup.mk' K).comp (Subgroup.inclusion le_sup_right)
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : (g : G) ∈ ((N₁ ⊔ N₂ : Subgroup G) : Set G) := g.property
    rw [coe_sup_eq_image_mul_of_normal N₁ N₂] at hg
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hg
    refine ⟨⟨b, hb⟩, ?_⟩
    have hg_eq : g = ⟨a, Subgroup.mem_sup_left ha⟩ * ⟨b, Subgroup.mem_sup_right hb⟩ :=
      Subtype.ext hab.symm
    change QuotientGroup.mk' K (Subgroup.inclusion le_sup_right ⟨b, hb⟩) = QuotientGroup.mk' K g
    rw [hg_eq, map_mul]
    have haK : QuotientGroup.mk' K ⟨a, Subgroup.mem_sup_left ha⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ha
    rw [haK, one_mul]
    rfl
  have hQ_solv : Group.IsSolvable (↥(N₁ ⊔ N₂) ⧸ K) := Group.isSolvable_of_surjective hf_surj
  exact Group.isSolvable_of_subgroup_quotient K

end TopologicalGroup

/-! ### 2. Lie ideals of closed normal subgroups and solvability correspondence -/

section LieIdeal

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

private lemma lie_mem_lieSubalgebraOfSubgroup_of_normal
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    {X Y : LeftInvariantDerivation I G}
    (hY : Y ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N) :
    ⁅X, Y⁆ ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N := by
  let 𝔨 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N
  let φ : ℝ → LeftInvariantDerivation I G :=
    fun s ↦ TauCeti.Lie.Ad (I := I) (lieExp (I := I) (s • X)) Y
  have hφ_mem : ∀ s : ℝ, φ s ∈ 𝔨 := fun s ↦
    TauCeti.Lie.Ad_mem_lieSubalgebraOfSubgroup (Subgroup.mem_normalizer_iff.mpr fun n ↦
      ⟨fun hn ↦ ‹N.Normal›.conj_mem n hn _, fun hn ↦ by
        simpa [mul_assoc] using ‹N.Normal›.conj_mem _ hn (lieExp (I := I) (s • X))⁻¹⟩)
      hY
  have hφ_zero : φ 0 = Y := by
    simp [φ, lieExp_zero]
  have hslope : ∀ s : ℝ, slope φ 0 s ∈ (𝔨 : Set (LeftInvariantDerivation I G)) := by
    intro s
    rw [slope_def_module]
    exact 𝔨.smul_mem _ (𝔨.sub_mem (hφ_mem s) (hφ_zero ▸ hφ_mem 0))
  have hderiv : HasDerivAt φ ⁅X, Y⁆ 0 :=
    TauCeti.Lie.hasDerivAt_Ad_lieExp_smul_apply_zero X Y
  exact (TauCeti.Lie.isClosed_lieSubalgebraOfSubgroup (I := I) hN).mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp hderiv) (Eventually.of_forall hslope)

/-- The Lie ideal of a closed normal subgroup `N` of a finite-dimensional real Lie group, obtained
by equipping `TauCeti.Lie.lieSubalgebraOfSubgroup N` with stability under ambient Lie brackets. -/
def lieIdealOfNormalSubgroup
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    LieIdeal ℝ (LeftInvariantDerivation I G) where
  __ := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule
  lie_mem := fun hY ↦ lie_mem_lieSubalgebraOfSubgroup_of_normal (I := I) N hN hY

/-- Membership in the Lie ideal of a closed normal subgroup coincides with membership in its
ambient Lie subalgebra. -/
@[simp]
theorem mem_lieIdealOfNormalSubgroup
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    {X : LeftInvariantDerivation I G} :
    X ∈ lieIdealOfNormalSubgroup (I := I) N hN ↔
      X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N :=
  Iff.rfl

/-- The underlying Lie subalgebra of `lieIdealOfNormalSubgroup N hN` is
`TauCeti.Lie.lieSubalgebraOfSubgroup N`. -/
@[simp]
theorem lieIdealOfNormalSubgroup_toLieSubalgebra
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    (lieIdealOfNormalSubgroup (I := I) N hN).toLieSubalgebra =
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N := by
  ext X
  rfl

private lemma lie_mem_succ_derivedClosure
    {C : ℕ → Subgroup G} (hC_closed : ∀ k, IsClosed (C k : Set G))
    (hC_comm : ∀ k, ⁅C k, C k⁆ ≤ C (k + 1))
    {k : ℕ} {X Y : LeftInvariantDerivation I G}
    (hX : X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (C k))
    (hY : Y ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (C k)) :
    ⁅X, Y⁆ ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (C (k + 1)) := by
  let 𝔨₁ := TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (C (k + 1))
  have had_sub_mem : ∀ t : ℝ,
      TauCeti.Lie.Ad (I := I) (lieExp (I := I) (t • X)) Y - Y ∈ 𝔨₁ := by
    intro t
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup (hC_closed (k + 1))]
    intro c
    let g := lieExp (I := I) (t • X)
    have hg : g ∈ C k :=
      TauCeti.Lie.lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup (hC_closed k) hX t
    have htrotter := tendsto_lieExp_smul_mul_lieExp_smul_pow (I := I) (G := G)
      (TauCeti.Lie.Ad (I := I) g Y) (-Y) c
    have heq_limit : TauCeti.Lie.Ad (I := I) g Y + -Y = TauCeti.Lie.Ad (I := I) g Y - Y :=
      sub_eq_add_neg _ _
    rw [heq_limit] at htrotter
    refine (hC_closed (k + 1)).mem_of_tendsto htrotter (Eventually.of_forall fun n ↦ ?_)
    let hₙ := lieExp (I := I) ((c / (n : ℝ)) • Y)
    have hhₙ : hₙ ∈ C k :=
      TauCeti.Lie.lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup (hC_closed k) hY (c / n)
    have h1 : lieExp (I := I) ((c / (n : ℝ)) • TauCeti.Lie.Ad (I := I) g Y) =
        g * hₙ * g⁻¹ := by
      rw [← map_smul, TauCeti.Lie.conj_lieExp (I := I) g ((c / (n : ℝ)) • Y)]
    have h2 : lieExp (I := I) ((c / (n : ℝ)) • (-Y)) = hₙ⁻¹ := by
      rw [smul_neg, lieExp_neg]
    rw [h1, h2]
    exact Subgroup.pow_mem _ (hC_comm k (Subgroup.commutator_mem_commutator hg hhₙ)) n
  let φ : ℝ → LeftInvariantDerivation I G :=
    fun t ↦ TauCeti.Lie.Ad (I := I) (lieExp (I := I) (t • X)) Y
  have hφ_zero : φ 0 = Y := by
    simp [φ, lieExp_zero]
  have hslope : ∀ t : ℝ, slope φ 0 t ∈ (𝔨₁ : Set (LeftInvariantDerivation I G)) := by
    intro t
    rw [slope_def_module, hφ_zero]
    exact 𝔨₁.smul_mem _ (had_sub_mem t)
  have hderiv : HasDerivAt φ ⁅X, Y⁆ 0 :=
    TauCeti.Lie.hasDerivAt_Ad_lieExp_smul_apply_zero X Y
  exact (TauCeti.Lie.isClosed_lieSubalgebraOfSubgroup (I := I) (hC_closed (k + 1))).mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp hderiv) (Eventually.of_forall hslope)

/-- The Lie algebra of left-invariant derivations of a solvable finite-dimensional real Lie group
is solvable. -/
theorem isSolvable_leftInvariantDerivation_of_isSolvable [Group.IsSolvable G] :
    LieAlgebra.IsSolvable (LeftInvariantDerivation I G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := I) (n := ∞)
  let C : ℕ → Subgroup G := fun k ↦ (Subgroup.derivedSeries G k).topologicalClosure
  have hC_closed : ∀ k, IsClosed (C k : Set G) := fun _ ↦ Subgroup.isClosed_topologicalClosure _
  have hC_normal : ∀ k, (C k).Normal := fun k ↦
    let _ : (Subgroup.derivedSeries G k).Normal := Subgroup.derivedSeries_normal (G := G) k
    Subgroup.is_normal_topologicalClosure _
  have hC_comm : ∀ k, ⁅C k, C k⁆ ≤ C (k + 1) := fun k ↦ by
    simpa only [C, Subgroup.derivedSeries_succ] using
      commutator_topologicalClosure_le (Subgroup.derivedSeries G k) (Subgroup.derivedSeries G k)
  let 𝔨 : ℕ → LieIdeal ℝ (LeftInvariantDerivation I G) := fun k ↦
    let _ := hC_normal k
    lieIdealOfNormalSubgroup (I := I) (C k) (hC_closed k)
  have hder_le : ∀ k : ℕ, LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) k ≤ 𝔨 k := by
    intro k
    induction k with
    | zero =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
      intro X _
      let _ := hC_normal 0
      dsimp only [𝔨]
      have hC0 : C 0 = ⊤ := eq_top_iff.mpr fun g _ ↦
        Subgroup.le_topologicalClosure _ (by rw [Subgroup.derivedSeries_zero]; exact trivial)
      rw [mem_lieIdealOfNormalSubgroup, hC0, TauCeti.Lie.lieSubalgebraOfSubgroup_top]
      exact LieSubalgebra.mem_top _
    | succ k ih =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieSubmodule.lie_le_iff]
      intro X hX Y hY
      let _ := hC_normal k
      let _ := hC_normal (k + 1)
      have hXk : X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (C k) :=
        (mem_lieIdealOfNormalSubgroup (I := I) (C k) (hC_closed k)).mp (ih hX)
      have hYk : Y ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (C k) :=
        (mem_lieIdealOfNormalSubgroup (I := I) (C k) (hC_closed k)).mp (ih hY)
      exact (mem_lieIdealOfNormalSubgroup (I := I) (C (k + 1)) (hC_closed (k + 1))).mpr
        (lie_mem_succ_derivedClosure hC_closed hC_comm hXk hYk)
  obtain ⟨N, hN⟩ := ‹Group.IsSolvable G›.solvable
  have hCN : C N = ⊥ := by
    simp only [C, hN, topologicalClosure_bot_eq_bot]
  have h𝔨N : 𝔨 N = ⊥ := by
    let _ := hC_normal N
    rw [eq_bot_iff]
    intro X hX
    have hX' : X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (C N) :=
      (mem_lieIdealOfNormalSubgroup (I := I) (C N) (hC_closed N)).mp hX
    have hbot : TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (C N) = ⊥ := by
      rw [hCN]
      exact TauCeti.Lie.lieSubalgebraOfSubgroup_eq_bot_of_isTotallyDisconnected
        (by rw [Subgroup.coe_bot]; exact isTotallyDisconnected_singleton)
    rw [hbot, LieSubalgebra.mem_bot] at hX'
    exact (LieSubmodule.mem_bot _).mpr hX'
  exact LieAlgebra.IsSolvable.mk (le_bot_iff.mp ((hder_le N).trans h𝔨N.le))

/-- The Lie ideal of a closed solvable normal subgroup of a finite-dimensional real Lie group is a
solvable Lie algebra. -/
theorem isSolvable_lieIdealOfNormalSubgroup
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) [Group.IsSolvable N] :
    LieAlgebra.IsSolvable (lieIdealOfNormalSubgroup (I := I) N hN) := by
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ : ChartedSpace (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule N :=
    d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) ∞ N :=
    d.lieGroup
  have hN_solv : LieAlgebra.IsSolvable
      (LeftInvariantDerivation
        𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) N) :=
    isSolvable_leftInvariantDerivation_of_isSolvable
  let e : (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N) ≃ₗ⁅ℝ⁆
      (lieIdealOfNormalSubgroup (I := I) N hN).toLieSubalgebra :=
    LieEquiv.ofEq _ _ (by simp)
  exact (LieAlgebra.solvable_iff_equiv_solvable (d.lieEquivLieSubalgebraOfSubgroup.trans e)).mp
    hN_solv

end LieIdeal

/-! ### 3. Dimension rigidity and maximal closed connected solvable normal subgroups -/

section MaximalSolvable

private lemma le_of_subalgebra_eq_and_embedded
    {E H G E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {N₁ N₂ : Subgroup G} (h₁ : IsClosed (N₁ : Set G)) (hconn₂ : IsPreconnected (N₂ : Set G))
    (d : TauCeti.Lie.EmbeddedLieSubgroupData I N₂ E')
    (hsub_eq : TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N₁ =
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N₂) :
    N₂ ≤ N₁ := by
  let _ : ChartedSpace E' N₂ := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ N₂ := d.lieGroup
  let _ : PreconnectedSpace N₂ := isPreconnected_iff_preconnectedSpace.mp hconn₂
  have hgen : Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E')) (G := N₂))) = ⊤ :=
    TauCeti.closure_range_lieExp_eq_top
  have hle_comap : ⊤ ≤ N₁.comap d.subtypeVal.toMonoidHom := by
    rw [← hgen, Subgroup.closure_le]
    rintro _ ⟨Y, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    change d.subtypeVal (lieExp Y) ∈ N₁
    rw [map_lieExp d.subtypeVal Y, ← d.lieMapSubtypeVal_apply]
    have hmem₂ : d.lieMapSubtypeVal Y ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N₂ :=
      d.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup Y
    rw [← hsub_eq] at hmem₂
    exact TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup h₁ hmem₂
  intro g hg
  have hg' := hle_comap (Subgroup.mem_top ⟨g, hg⟩)
  rw [Subgroup.mem_comap] at hg'
  change d.subtypeVal ⟨g, hg⟩ ∈ N₁ at hg'
  simpa only [d.subtypeVal_apply] using hg'

/-- If `N₁ ≤ N₂` are closed subgroups with `N₂` preconnected and their Lie subalgebras have the
same dimension, then `N₁ = N₂`. -/
theorem eq_of_le_of_finrank_lieSubalgebra_eq
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {N₁ N₂ : Subgroup G} (h₁ : IsClosed (N₁ : Set G)) (h₂ : IsClosed (N₂ : Set G))
    (hconn₂ : IsPreconnected (N₂ : Set G)) (hle : N₁ ≤ N₂)
    (hdim : Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N₁) =
      Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N₂)) :
    N₁ = N₂ := by
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  refine le_antisymm hle ?_
  have hsub_le : (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N₁).toSubmodule ≤
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N₂).toSubmodule :=
    TauCeti.Lie.lieSubalgebraOfSubgroup_mono hle
  have hsub_eq : TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N₁ =
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N₂ :=
    LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hsub_le hdim)
  exact le_of_subalgebra_eq_and_embedded h₁ hconn₂
    (TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) h₂) hsub_eq

/-- Given any closed preconnected solvable normal subgroup `M₀`, there exists a largest closed
preconnected solvable normal subgroup `R` containing `M₀` (which in fact contains every closed
preconnected solvable normal subgroup of `G`). -/
theorem exists_maximal_isPreconnected_isClosed_normal_isSolvable
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {M₀ : Subgroup G} [M₀.Normal]
    (hM₀_closed : IsClosed (M₀ : Set G)) (hM₀_conn : IsPreconnected (M₀ : Set G))
    [Group.IsSolvable M₀] :
    ∃ (R : Subgroup G) (_ : R.Normal),
      IsClosed (R : Set G) ∧ IsPreconnected (R : Set G) ∧ Group.IsSolvable R ∧ M₀ ≤ R ∧
      ∀ (N : Subgroup G) [N.Normal],
        IsClosed (N : Set G) → IsPreconnected (N : Set G) → Group.IsSolvable N → N ≤ R := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := I) (n := ∞)
  let S : Set (Subgroup G) :=
    {N : Subgroup G | N.Normal ∧ IsClosed (N : Set G) ∧ IsPreconnected (N : Set G) ∧
      Group.IsSolvable N}
  let D : Set ℕ :=
    (fun N : Subgroup G ↦
      Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N)) '' S
  have hM₀_mem : M₀ ∈ S := ⟨‹M₀.Normal›, hM₀_closed, hM₀_conn, inferInstance⟩
  have hD_ne : D.Nonempty := ⟨_, M₀, hM₀_mem, rfl⟩
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  have hD_bdd : BddAbove D := by
    refine ⟨Module.finrank ℝ (LeftInvariantDerivation I G), ?_⟩
    rintro _ ⟨N, _, rfl⟩
    exact Submodule.finrank_le (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule
  obtain ⟨R, ⟨hR_norm, hR_closed, hR_conn, hR_solv⟩, hR_max⟩ := Nat.sSup_mem hD_ne hD_bdd
  dsimp only at hR_max
  have hle_all : ∀ (N : Subgroup G) [N.Normal],
      IsClosed (N : Set G) → IsPreconnected (N : Set G) → Group.IsSolvable N → N ≤ R := by
    intro N hN_norm hN_closed hN_conn hN_solv
    let P : Subgroup G := (R ⊔ N).topologicalClosure
    have hRN_norm : (R ⊔ N).Normal := by
      refine ⟨fun x hx g ↦ ?_⟩
      change x ∈ ((R ⊔ N : Subgroup G) : Set G) at hx
      rw [coe_sup_eq_image_mul_of_normal R N] at hx
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hx
      have hconj : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      change g * (a * b) * g⁻¹ ∈ ((R ⊔ N : Subgroup G) : Set G)
      rw [hconj, coe_sup_eq_image_mul_of_normal R N]
      exact ⟨(g * a * g⁻¹, g * b * g⁻¹),
        ⟨hR_norm.conj_mem a ha g, hN_norm.conj_mem b hb g⟩, rfl⟩
    have hP_norm : P.Normal := Subgroup.is_normal_topologicalClosure _
    have hP_closed : IsClosed (P : Set G) := Subgroup.isClosed_topologicalClosure _
    have hP_conn : IsPreconnected (P : Set G) := by
      rw [Subgroup.topologicalClosure_coe]
      exact (isPreconnected_sup_of_normal hR_conn hN_conn).closure
    have hP_solv : Group.IsSolvable P := by
      let _ := hR_norm
      let _ := hR_solv
      have hRN_solv : Group.IsSolvable ↥(R ⊔ N) := isSolvable_sup_of_normal
      exact isSolvable_topologicalClosure (R ⊔ N)
    have hP_mem : P ∈ S := ⟨hP_norm, hP_closed, hP_conn, hP_solv⟩
    have hRP_le : R ≤ P := le_sup_left.trans (Subgroup.le_topologicalClosure _)
    have hdim_le : Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) R) ≤
        Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) P) :=
      Submodule.finrank_mono (TauCeti.Lie.lieSubalgebraOfSubgroup_mono hRP_le)
    have hdim_ge : Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) P) ≤
        Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) R) := by
      rw [hR_max]
      exact le_csSup hD_bdd ⟨P, hP_mem, rfl⟩
    have hRP_eq : R = P :=
      eq_of_le_of_finrank_lieSubalgebra_eq hR_closed hP_closed hP_conn hRP_le
        (le_antisymm hdim_le hdim_ge)
    calc
      N ≤ R ⊔ N := le_sup_right
      _ ≤ P := Subgroup.le_topologicalClosure _
      _ = R := hRP_eq.symm
  exact ⟨R, hR_norm, hR_closed, hR_conn, hR_solv,
    hle_all M₀ hM₀_closed hM₀_conn inferInstance, hle_all⟩

end MaximalSolvable

end LieGroup
