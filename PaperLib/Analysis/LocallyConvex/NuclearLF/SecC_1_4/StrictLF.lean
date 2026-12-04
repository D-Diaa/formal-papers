/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import Mathlib.Analysis.LocallyConvex.Montel
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.BoundedPrecompact
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Strict Locally Convex Inductive Limits, Seminorm Extensions, and LF-Space Permanence

This module develops infimal-convolution seminorm extensions along topological embeddings,
general LF-space permanence and De Wilde's open mapping theorem for webbed spaces onto Hausdorff
inductive limits of first-countable Baire spaces (without strictness), and the classical
Dieudonné--Schwartz--Schaefer--Köthe theory of strict countable locally convex inductive limits:
step embeddings, closedness of step ranges, Hausdorffness, regularity (characterization of
von Neumann bounded subsets), completeness and quasi-completeness, Montel permanence, and the
master corollary for strict inductive limits of Schwartz (in particular nuclear) Fréchet spaces.

## Main declarations

- `Seminorm.infConv`, `Seminorm.infConv_apply`, `Seminorm.infConv_le`,
  `Seminorm.infConv_comp_eq`, `Seminorm.continuous_infConv`,
  `Seminorm.le_infConv_of_forall_le`, `Seminorm.exists_extension_of_isInducing`,
  `Seminorm.exists_extension_of_isInducing_ge_of_not_mem_range`: infimal-convolution seminorm
  extensions along linear topological embeddings, with arbitrary prescribed lower bounds off a
  closed range.
- `TauCeti.FinalLocallyConvexTopology.barrelledSpace_rclike`,
  `TauCeti.FinalLocallyConvexTopology.bornologicalSpace_rclike`, `WebbedSpace.to_real`,
  `TauCeti.FinalLocallyConvexTopology.isOpenMap_of_webbedSpace`,
  `TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijective`,
  `IsFrechetSpace.montelSpace_of_isSchwartzSpace`: $\mathbb{K}$-linear barrelledness and
  bornological permanence for final locally convex topologies, De Wilde's open mapping and
  isomorphism theorems onto Hausdorff LF-spaces without strictness, and the Montel property of
  Schwartz Fréchet spaces.
- `StrictInductiveLimit.trans`, `StrictInductiveLimit.trans_refl`,
  `StrictInductiveLimit.trans_succ`, `StrictInductiveLimit.trans_comp`,
  `StrictInductiveLimit.incl_comp_trans`, `StrictInductiveLimit.isInducing_trans`,
  `StrictInductiveLimit.isClosed_range_trans`: iterated transition maps for a countable
  inductive system.
- `StrictInductiveLimit.exists_continuous_seminorm_comp_eq`,
  `StrictInductiveLimit.isInducing_incl`, `StrictInductiveLimit.isEmbedding_incl`,
  `StrictInductiveLimit.isClosed_range_incl`, `StrictInductiveLimit.t2Space_of_t2Space`,
  `StrictInductiveLimit.isVonNBounded_iff`, `StrictInductiveLimit.isVonNBounded_iff_exists_image`,
  `StrictInductiveLimit.completeSpace`, `StrictInductiveLimit.quasiCompleteSpace`,
  `StrictInductiveLimit.montelSpace`,
  `StrictInductiveLimit.strictLF_montel_complete_of_schwartz_frechet`: step-seminorm extensions,
  embedding and closed-range theorems, Hausdorffness, Dieudonné--Schwartz regularity,
  Köthe--Schaefer completeness and quasi-completeness, Montel permanence, and the strict
  Schwartz/nuclear LF-space master theorem.

## Source correspondence

- Schaefer, *Topological Vector Spaces*, Ch. II, §6.4--6.6 & §7.2; De Wilde, *Closed Graph Theorems
  and Webbed Spaces*; Dieudonné--Schwartz, *La dualité dans les espaces $(\mathcal{F})$ et
  $(\mathcal{LF})$*:
  - Infimal-convolution seminorm extension along embeddings: `Seminorm.infConv`,
    `Seminorm.infConv_apply`, `Seminorm.infConv_le`, `Seminorm.infConv_comp_eq`,
    `Seminorm.continuous_infConv`, `Seminorm.le_infConv_of_forall_le`,
    `Seminorm.exists_extension_of_isInducing`,
    `Seminorm.exists_extension_of_isInducing_ge_of_not_mem_range`.
  - General LF-space permanence and De Wilde open mapping theorem:
    `TauCeti.FinalLocallyConvexTopology.barrelledSpace_rclike`,
    `TauCeti.FinalLocallyConvexTopology.bornologicalSpace_rclike`, `WebbedSpace.to_real`,
    `TauCeti.FinalLocallyConvexTopology.isOpenMap_of_webbedSpace`,
    `TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijective`,
    `IsFrechetSpace.montelSpace_of_isSchwartzSpace`.
  - Strict countable locally convex inductive limits: `StrictInductiveLimit.trans`,
    `StrictInductiveLimit.exists_continuous_seminorm_comp_eq`,
    `StrictInductiveLimit.isInducing_incl`, `StrictInductiveLimit.isEmbedding_incl`,
    `StrictInductiveLimit.isClosed_range_incl`, `StrictInductiveLimit.t2Space_of_t2Space`,
    `StrictInductiveLimit.isVonNBounded_iff`, `StrictInductiveLimit.isVonNBounded_iff_exists_image`,
    `StrictInductiveLimit.completeSpace`, `StrictInductiveLimit.quasiCompleteSpace`,
    `StrictInductiveLimit.montelSpace`,
    `StrictInductiveLimit.strictLF_montel_complete_of_schwartz_frechet`.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise Uniformity

/-! ### 1. Infimal-convolution seminorm extension along topological embeddings -/

namespace Seminorm

section InfConv

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The infimal convolution seminorm $q(y) = \inf_{x \in E} (p(x) + r(y - T x))$ on $F$,
combining a seminorm $p$ on $E$ with an ambient seminorm $r$ on $F$ along a linear map
$T \colon E \to F$. When $p \le r \circ T$, its pullback along $T$ equals $p$ identically
(`Seminorm.infConv_comp_eq`). -/
noncomputable def infConv (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) :
    Seminorm 𝕜 F :=
  have hbdd : ∀ y : F, BddBelow (Set.range fun x : E ↦ p x + r (y - T x)) := fun _ ↦
    ⟨0, by rintro _ ⟨x, rfl⟩; exact add_nonneg (apply_nonneg p x) (apply_nonneg r _)⟩
  have hne : ∀ y : F, (Set.range fun x : E ↦ p x + r (y - T x)).Nonempty := fun y ↦
    ⟨p 0 + r (y - T 0), 0, rfl⟩
  Seminorm.ofSMulLE (fun y ↦ sInf (Set.range fun x : E ↦ p x + r (y - T x)))
    (le_antisymm
      (le_trans (csInf_le (hbdd 0) ⟨0, rfl⟩) (by simp))
      (le_csInf (hne 0) <| by
        rintro _ ⟨x, rfl⟩; exact add_nonneg (apply_nonneg p x) (apply_nonneg r _)))
    (fun y₁ y₂ ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ := exists_lt_of_csInf_lt (hne y₁) (lt_add_of_pos_right _ hε2)
      obtain ⟨_, ⟨x₂, rfl⟩, hx₂⟩ := exists_lt_of_csInf_lt (hne y₂) (lt_add_of_pos_right _ hε2)
      have hle_sum : sInf (Set.range fun x : E ↦ p x + r (y₁ + y₂ - T x)) ≤
          p (x₁ + x₂) + r (y₁ + y₂ - T (x₁ + x₂)) :=
        csInf_le (hbdd (y₁ + y₂)) ⟨x₁ + x₂, rfl⟩
      have htri : p (x₁ + x₂) + r (y₁ + y₂ - T (x₁ + x₂)) ≤
          (p x₁ + r (y₁ - T x₁)) + (p x₂ + r (y₂ - T x₂)) := by
        have hsub : y₁ + y₂ - T (x₁ + x₂) = (y₁ - T x₁) + (y₂ - T x₂) := by
          rw [map_add]; abel
        rw [hsub]
        linarith [map_add_le_add p x₁ x₂, map_add_le_add r (y₁ - T x₁) (y₂ - T x₂)]
      linarith)
    (fun c y ↦ by
      rcases eq_or_ne c 0 with rfl | hc
      · simp only [zero_smul, norm_zero, zero_mul]
        exact le_trans (csInf_le (hbdd 0) ⟨0, rfl⟩) (by simp)
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (hne y)
          (lt_add_of_pos_right _ (div_pos hε hc_pos))
        have hle_c : sInf (Set.range fun z : E ↦ p z + r (c • y - T z)) ≤
            p (c • x) + r (c • y - T (c • x)) :=
          csInf_le (hbdd (c • y)) ⟨c • x, rfl⟩
        have hhom : p (c • x) + r (c • y - T (c • x)) = ‖c‖ * (p x + r (y - T x)) := by
          rw [T.map_smul c x, ← smul_sub, map_smul_eq_mul, map_smul_eq_mul, mul_add]
        have hmul : ‖c‖ * (p x + r (y - T x)) <
            ‖c‖ * (sInf (Set.range fun x : E ↦ p x + r (y - T x)) + ε / ‖c‖) :=
          mul_lt_mul_of_pos_left hx hc_pos
        have hrhs : ‖c‖ * (sInf (Set.range fun x : E ↦ p x + r (y - T x)) + ε / ‖c‖) =
            ‖c‖ * sInf (Set.range fun x : E ↦ p x + r (y - T x)) + ε := by
          rw [mul_add, mul_div_cancel₀ _ hc_pos.ne']
        linarith)

/-- Pointwise evaluation formula for `Seminorm.infConv`. -/
@[simp, grind =]
theorem infConv_apply (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) (y : F) :
    infConv T p r y = sInf (Set.range fun x : E ↦ p x + r (y - T x)) := rfl

private lemma infConv_bddBelow (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) (y : F) :
    BddBelow (Set.range fun x : E ↦ p x + r (y - T x)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact add_nonneg (apply_nonneg p x) (apply_nonneg r _)⟩

private lemma infConv_nonempty (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) (y : F) :
    (Set.range fun x : E ↦ p x + r (y - T x)).Nonempty :=
  ⟨p 0 + r (y - T 0), 0, rfl⟩

/-- The infimal convolution seminorm is dominated by the ambient seminorm $r$. -/
theorem infConv_le (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) :
    infConv T p r ≤ r := fun y ↦ by
  rw [infConv_apply]
  exact le_trans (csInf_le (infConv_bddBelow T p r y) ⟨0, rfl⟩) (by simp)

/-- Pulling back `Seminorm.infConv T p r` along $T$ recovers $p$ identically whenever
$p \le r \circ T$. -/
@[simp]
theorem infConv_comp_eq (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F)
    (hle : p ≤ r.comp T) : (infConv T p r).comp T = p := by
  ext x₀
  rw [Seminorm.comp_apply, infConv_apply]
  refine le_antisymm ?_ ?_
  · exact le_trans (csInf_le (infConv_bddBelow T p r (T x₀)) ⟨x₀, rfl⟩) (by simp)
  · refine le_csInf (infConv_nonempty T p r (T x₀)) ?_
    rintro _ ⟨x, rfl⟩
    have h1 : p (x₀ - x) ≤ r (T x₀ - T x) := by
      simpa [Seminorm.comp_apply, map_sub] using hle (x₀ - x)
    have h2 : p x₀ ≤ p x + p (x₀ - x) := by
      have hadd : x₀ = x + (x₀ - x) := by abel
      conv_lhs => rw [hadd]
      exact map_add_le_add p x (x₀ - x)
    linarith

/-- If the ambient seminorm $r$ is continuous on a topological additive group $F$, then
`Seminorm.infConv T p r` is continuous. -/
theorem continuous_infConv [TopologicalSpace F] [IsTopologicalAddGroup F]
    (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) (hr : Continuous r) :
    Continuous (infConv T p r) :=
  Seminorm.continuous_of_le hr (infConv_le T p r)

/-- A uniform lower bound $C \le r(y_0 - T x)$ for all $x \in E$ implies
$C \le (\mathrm{infConv}\; T\; p\; r)(y_0)$. -/
theorem le_infConv_of_forall_le (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F)
    {y₀ : F} {C : ℝ} (hC : ∀ x : E, C ≤ r (y₀ - T x)) :
    C ≤ infConv T p r y₀ := by
  rw [infConv_apply]
  refine le_csInf (infConv_nonempty T p r y₀) ?_
  rintro _ ⟨x, rfl⟩
  linarith [apply_nonneg p x, hC x]

end InfConv

section EmbeddingExtension

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]

/-- Every continuous $\mathbb{K}$-seminorm $p$ on $E$ extends to a continuous $\mathbb{K}$-seminorm
$q$ on a locally convex space $F$ along any topology-inducing $\mathbb{K}$-linear map
$T \colon E \to F$. -/
theorem exists_extension_of_isInducing {T : E →ₗ[𝕜] F} (hT : Topology.IsInducing T)
    {p : Seminorm 𝕜 E} (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 F, Continuous q ∧ q.comp T = p := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 F := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 F := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨r, hr_cont, hle⟩ := Seminorm.exists_le_comp_of_isInducing hp hT
  exact ⟨infConv T p r, continuous_infConv T p r hr_cont, infConv_comp_eq T p r hle⟩

/-- **Prescribed-value seminorm extension off a closed subspace**: along a topology-inducing
$\mathbb{K}$-linear map $T \colon E \to F$ with closed range in a locally convex space $F$,
any continuous $\mathbb{K}$-seminorm $p$ on $E$ extends to a continuous $\mathbb{K}$-seminorm $q$
on $F$ satisfying $q \circ T = p$ and $C \le q(y_0)$ for a given $y_0 \notin \mathrm{range}(T)$
and $C \in \mathbb{R}$. -/
theorem exists_extension_of_isInducing_ge_of_not_mem_range {T : E →ₗ[𝕜] F}
    (hT : Topology.IsInducing T) (hclosed : IsClosed (Set.range T))
    {p : Seminorm 𝕜 E} (hp : Continuous p) {y₀ : F} (hy₀ : y₀ ∉ Set.range T) (C : ℝ) :
    ∃ q : Seminorm 𝕜 F, Continuous q ∧ q.comp T = p ∧ C ≤ q y₀ := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 F := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 F := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨r₁, hr₁_cont, hle₁⟩ := Seminorm.exists_le_comp_of_isInducing hp hT
  have hcompl_nhds : (Set.range T)ᶜ ∈ 𝓝 y₀ := hclosed.isOpen_compl.mem_nhds hy₀
  have hshift_nhds : (fun z : F ↦ y₀ - z) ⁻¹' (Set.range T)ᶜ ∈ 𝓝 (0 : F) :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hcompl_nhds)
  obtain ⟨r₂, hr₂_cont, hr₂_sub⟩ :=
    (PolynormableSpace.hasBasis_zero_ball 𝕜 F).mem_iff.mp hshift_nhds
  have hr₂_ge_one : ∀ x : E, (1 : ℝ) ≤ r₂ (y₀ - T x) := by
    intro x
    by_contra! hlt
    have hmem : y₀ - T x ∈ r₂.ball 0 1 := r₂.mem_ball_zero.mpr hlt
    have hnot : y₀ - (y₀ - T x) ∉ Set.range T := hr₂_sub hmem
    rw [sub_sub_cancel] at hnot
    exact hnot ⟨x, rfl⟩
  let c : ℝ≥0 := Real.toNNReal (max C 0)
  let r : Seminorm 𝕜 F := r₁ + c • r₂
  have hr_cont : Continuous r := hr₁_cont.add (hr₂_cont.const_smul c)
  have hle : p ≤ r.comp T := fun x ↦ by
    have h1 : p x ≤ r₁ (T x) := hle₁ x
    have h2 : 0 ≤ (c • r₂) (T x) := apply_nonneg (c • r₂) (T x)
    change p x ≤ r₁ (T x) + (c • r₂) (T x)
    linarith
  refine ⟨infConv T p r, continuous_infConv T p r hr_cont, infConv_comp_eq T p r hle, ?_⟩
  refine le_infConv_of_forall_le T p r fun x ↦ ?_
  have h1 : 0 ≤ r₁ (y₀ - T x) := apply_nonneg r₁ _
  have h2 : C ≤ (c : ℝ) := by
    rw [Real.coe_toNNReal _ (le_max_right C 0)]
    exact le_max_left C 0
  have h3 : (c : ℝ) * 1 ≤ (c : ℝ) * r₂ (y₀ - T x) :=
    mul_le_mul_of_nonneg_left (hr₂_ge_one x) c.coe_nonneg
  change C ≤ r₁ (y₀ - T x) + (c : ℝ) * r₂ (y₀ - T x)
  linarith

end EmbeddingExtension

end Seminorm

/-! ### 2. General LF-space permanence and De Wilde open mapping theorem -/

section GeneralLFPermanence

/-- Every final locally convex inductive limit of barrelled real topological vector spaces,
generated by $\mathbb{K}$-linear maps over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, is
barrelled over $\mathbb{K}$. -/
theorem TauCeti.FinalLocallyConvexTopology.barrelledSpace_rclike {ι : Type*} {E : ι → Type*}
    {F 𝕜 : Type*} [RCLike 𝕜]
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, BarrelledSpace ℝ (E i)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (f : ∀ i, E i →ₗ[𝕜] F) :
    @BarrelledSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  let _ : BarrelledSpace ℝ F :=
    TauCeti.FinalLocallyConvexTopology.barrelledSpace fun i ↦ (f i).restrictScalars ℝ
  refine ⟨fun p hp ↦ ?_⟩
  have hcont : Continuous (p.restrictScalars ℝ) :=
    Seminorm.continuous_of_lowerSemicontinuous (p.restrictScalars ℝ) hp
  exact hcont

/-- Every final locally convex inductive limit of bornological real topological vector spaces,
generated by $\mathbb{K}$-linear maps over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, is
bornological over $\mathbb{K}$. -/
theorem TauCeti.FinalLocallyConvexTopology.bornologicalSpace_rclike {ι : Type*} {E : ι → Type*}
    {F 𝕜 : Type*} [RCLike 𝕜]
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)]
    [∀ i, BornologicalSpace ℝ (E i)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (f : ∀ i, E i →ₗ[𝕜] F) :
    @BornologicalSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  let _ : ContinuousSMul 𝕜 F := TauCeti.FinalLocallyConvexTopology.continuousSMul f
  let _ : BornologicalSpace ℝ F :=
    TauCeti.FinalLocallyConvexTopology.bornologicalSpace fun i ↦ (f i).restrictScalars ℝ
  refine ⟨fun p hp ↦ ?_⟩
  have hpR : (p.restrictScalars ℝ).IsBornivorous := fun B hB ↦
    hp B (Bornology.isVonNBounded_rclike_iff_real.mpr hB)
  exact Seminorm.continuous_of_isBornivorous (p := p.restrictScalars ℝ) hpR

/-- Every webbed topological vector space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is
webbed over $\mathbb{R}$. -/
theorem WebbedSpace.to_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [WebbedSpace 𝕜 E] :
    WebbedSpace ℝ E := by
  obtain ⟨W⟩ := WebbedSpace.nonempty_completingWeb (𝕜 := 𝕜) (E := E)
  refine ⟨⟨{
    sets := W.sets
    absConvex := fun k t ↦ ⟨by
      rintro c hc _ ⟨x, hx, rfl⟩
      change c • x ∈ W.sets k t
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact (W.absConvex k t).1 (c : 𝕜) (by simpa [RCLike.norm_ofReal] using hc)
        (mem_smul_set.mpr ⟨x, hx, rfl⟩),
      (W.absConvex k t).2.lift ℝ⟩
    iUnion_zero := W.iUnion_zero
    iUnion_succ := W.iUnion_succ
    exists_pos_summable := fun s ↦ by
      obtain ⟨lam, hlam_pos, hlam_sum⟩ := W.exists_pos_summable s
      refine ⟨lam, hlam_pos, fun y α hy hα ↦ ?_⟩
      obtain ⟨v, hv⟩ := hlam_sum y (fun k ↦ (α k : 𝕜)) hy fun k ↦ by
        simpa [RCLike.norm_ofReal] using hα k
      refine ⟨v, hv.congr_fun fun k ↦ ?_⟩
      exact RCLike.real_smul_eq_coe_smul (K := 𝕜) (α k) (y k)
  }⟩⟩

private lemma locallyConvexSpace_quotient_real {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E]
    (N : Submodule 𝕜 E) : LocallyConvexSpace ℝ (E ⧸ N) := by
  let qR : E →ₗ[ℝ] E ⧸ N := N.mkQ.restrictScalars ℝ
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ N) (qR '' ·) (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (by simpa [qR] using N.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hsc⟩ ↦ hsc.linear_image qR
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp
    (N.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

/-- **De Wilde Open Mapping Theorem for general LF-spaces (no strictness)**: let $E$ be a webbed
locally convex space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $F$ carry the final
locally convex topology of $\mathbb{K}$-linear maps $f_i \colon F_i \to F$ from first-countable
Baire topological vector spaces $F_i$, assumed Hausdorff. Then every continuous
$\mathbb{K}$-linear surjection $S \colon E \to F$ is an open map. -/
theorem TauCeti.FinalLocallyConvexTopology.isOpenMap_of_webbedSpace {ι : Type*}
    {F_i : ι → Type*} {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [WebbedSpace 𝕜 E]
    [∀ i, AddCommGroup (F_i i)] [∀ i, Module 𝕜 (F_i i)] [∀ i, Module ℝ (F_i i)]
    [∀ i, IsScalarTower ℝ 𝕜 (F_i i)] [∀ i, TopologicalSpace (F_i i)]
    [∀ i, IsTopologicalAddGroup (F_i i)] [∀ i, ContinuousSMul 𝕜 (F_i i)]
    [∀ i, FirstCountableTopology (F_i i)] [∀ i, BaireSpace (F_i i)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (f : ∀ i, F_i i →ₗ[𝕜] F)
    (hT2 : @T2Space F (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ))
    {S : E →ₗ[𝕜] F}
    (hS_cont : @Continuous E F inferInstance
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) S)
    (hS_surj : Surjective S) :
    @IsOpenMap E F inferInstance
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) S := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  have : ∀ i, ContinuousSMul ℝ (F_i i) := fun i ↦ IsScalarTower.continuousSMul 𝕜
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  let N : Submodule 𝕜 E := LinearMap.ker S
  have : LocallyConvexSpace ℝ (E ⧸ N) := locallyConvexSpace_quotient_real N
  have : WebbedSpace 𝕜 (E ⧸ N) :=
    WebbedSpace.of_continuous_surjective N.mkQ N.continuous_mkQ N.mkQ_surjective
  have : WebbedSpace ℝ (E ⧸ N) := WebbedSpace.to_real (𝕜 := 𝕜)
  have : ContinuousSMul ℝ (E ⧸ N) := IsScalarTower.continuousSMul 𝕜
  let e : (E ⧸ N) ≃ₗ[𝕜] F := LinearEquiv.ofBijective (N.liftQ S le_rfl)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot N S le_rfl le_rfl),
     fun y ↦ let ⟨x, hx⟩ := hS_surj y; ⟨N.mkQ x, hx⟩⟩
  have he_cont : Continuous e := N.isQuotientMap_mkQ.continuous_iff.mpr hS_cont
  have hgraph_closed :
      IsClosed ((e.symm.toLinearMap.restrictScalars ℝ).graph : Set (F × (E ⧸ N))) := by
    have heq : ((e.symm.toLinearMap.restrictScalars ℝ).graph : Set (F × (E ⧸ N))) =
        {p | e p.2 = p.1} := by
      ext ⟨y, q⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe, mem_ofPred_eq]
      exact ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩
    exact heq ▸ isClosed_eq (he_cont.comp continuous_snd) continuous_fst
  have hsymm_cont : Continuous e.symm :=
    TauCeti.FinalLocallyConvexTopology.continuous_of_isClosed_graph_webbed
      (fun i ↦ (f i).restrictScalars ℝ) (e.symm.toLinearMap.restrictScalars ℝ) hgraph_closed
  exact (Homeomorph.mk e.toEquiv he_cont hsymm_cont).isOpenMap.comp N.isOpenMap_mkQ

/-- **De Wilde Isomorphism Theorem for general LF-spaces**: every continuous $\mathbb{K}$-linear
bijection from a webbed locally convex space $E$ onto a Hausdorff final locally convex inductive
limit $F$ of first-countable Baire spaces is a `ContinuousLinearEquiv`. -/
noncomputable def
    TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijective
    {ι : Type*} {F_i : ι → Type*} {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [WebbedSpace 𝕜 E]
    [∀ i, AddCommGroup (F_i i)] [∀ i, Module 𝕜 (F_i i)] [∀ i, Module ℝ (F_i i)]
    [∀ i, IsScalarTower ℝ 𝕜 (F_i i)] [∀ i, TopologicalSpace (F_i i)]
    [∀ i, IsTopologicalAddGroup (F_i i)] [∀ i, ContinuousSMul 𝕜 (F_i i)]
    [∀ i, FirstCountableTopology (F_i i)] [∀ i, BaireSpace (F_i i)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (f : ∀ i, F_i i →ₗ[𝕜] F)
    (hT2 : @T2Space F (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ))
    (S : E →ₗ[𝕜] F)
    (hS_cont : @Continuous E F inferInstance
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) S)
    (hS_bij : Bijective S) :
    let _ : TopologicalSpace F :=
      TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
    E ≃L[𝕜] F := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  let e : E ≃ₗ[𝕜] F := LinearEquiv.ofBijective S hS_bij
  have hopen : IsOpenMap S :=
    TauCeti.FinalLocallyConvexTopology.isOpenMap_of_webbedSpace f hT2 hS_cont hS_bij.2
  have hsymm_cont : Continuous e.symm := by
    rw [continuous_def]
    intro U hU
    have hpre : e.symm ⁻¹' U = S '' U := by
      ext y
      simp only [mem_preimage, mem_image]
      refine ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      have hinv : e.symm (S x) = x := e.symm_apply_apply x
      rwa [hinv]
    rw [hpre]
    exact hopen U hU
  exact { e with continuous_toFun := hS_cont, continuous_invFun := hsymm_cont }

/-- Every Schwartz (in particular nuclear) Fréchet space over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$ is a Montel space. -/
theorem IsFrechetSpace.montelSpace_of_isSchwartzSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    [IsSchwartzSpace 𝕜 E] : MontelSpace 𝕜 E := by
  have : IsUniformAddGroup E := hF.isUniformAddGroup
  have : CompleteSpace E := hF.completeSpace
  exact ⟨fun _ hclosed hbdd ↦ IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hclosed hbdd⟩

end GeneralLFPermanence

/-! ### 3. Strict countable locally convex inductive limits -/

namespace StrictInductiveLimit

section TransMaps

variable {𝕜 : Type*} [Semiring 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)]

/-- Iterated transition map $T_{m, n} \colon E_m \to E_n$ ($m \le n$) for a countable inductive
system $T_k \colon E_k \to E_{k+1}$. -/
def trans (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) : ∀ {m n : ℕ}, m ≤ n → E m →ₗ[𝕜] E n
  | _, _, h =>
      Nat.leRec (motive := fun n _ ↦ E _ →ₗ[𝕜] E n) LinearMap.id
        (fun k _ prev ↦ (T k).comp prev) h

/-- The transition map from a stage to itself is the identity. -/
@[simp]
theorem trans_refl (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (m : ℕ) :
    trans T (le_refl m) = LinearMap.id := by
  simp [trans]

/-- One-step recursion for `StrictInductiveLimit.trans`. -/
theorem trans_succ (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) {m n : ℕ} (h : m ≤ n) :
    trans T (Nat.le_succ_of_le h) = (T n).comp (trans T h) := by
  exact Nat.leRec_succ (motive := fun k _ ↦ E m →ₗ[𝕜] E k) LinearMap.id
    (fun k _ prev ↦ (T k).comp prev) h

/-- Single-step transition coincides with `T m`. -/
@[simp]
theorem trans_step (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (m : ℕ) :
    trans T (Nat.le_succ m) = T m := by
  rw [trans_succ T (le_refl m), trans_refl, LinearMap.comp_id]

/-- Functoriality (cocycle identity) of iterated transition maps. -/
theorem trans_comp (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    (trans T hmn).comp (trans T hlm) = trans T (hlm.trans hmn) := by
  induction hmn with
  | refl => rw [trans_refl, LinearMap.id_comp]
  | @step k hmk ih =>
      rw [trans_succ T hmk, LinearMap.comp_assoc, ih, trans_succ T (hlm.trans hmk)]

/-- Compatibility of `StrictInductiveLimit.trans` with the canonical maps `ι n : E n →ₗ[𝕜] F`. -/
theorem incl_comp_trans {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n) {m n : ℕ} (hmn : m ≤ n) :
    (ι n).comp (trans T hmn) = ι m := by
  induction hmn with
  | refl => rw [trans_refl, LinearMap.comp_id]
  | @step k hmk ih =>
      rw [trans_succ T hmk, ← LinearMap.comp_assoc, hι_comp k, ih]

/-- Pointwise form of compatibility of `StrictInductiveLimit.trans` with `ι`. -/
theorem incl_trans_apply {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n) {m n : ℕ} (hmn : m ≤ n) (x : E m) :
    ι n (trans T hmn x) = ι m x :=
  LinearMap.congr_fun (incl_comp_trans T ι hι_comp hmn) x

end TransMaps

section TransTopology

variable {𝕜 : Type*} [Semiring 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]

/-- Iterated transition maps of a strict inductive system are topology-inducing. -/
theorem isInducing_trans (T : ∀ n, E n →ₗ[𝕜] E (n + 1))
    (hstrict : ∀ n, Topology.IsInducing (T n)) {m n : ℕ} (hmn : m ≤ n) :
    Topology.IsInducing (trans T hmn) := by
  induction hmn with
  | refl => rw [trans_refl]; exact Topology.IsInducing.id
  | @step k hmk ih => rw [trans_succ T hmk]; exact (hstrict k).comp ih

/-- If every step transition map is topology-inducing with closed range, then every iterated
transition map has closed range. -/
theorem isClosed_range_trans (T : ∀ n, E n →ₗ[𝕜] E (n + 1))
    (hstrict : ∀ n, Topology.IsInducing (T n)) (hclosed : ∀ n, IsClosed (Set.range (T n)))
    {m n : ℕ} (hmn : m ≤ n) :
    IsClosed (Set.range (trans T hmn)) := by
  induction hmn with
  | refl => rw [trans_refl]; simp
  | @step k hmk ih =>
      rw [trans_succ T hmk]
      have hsub : Set.range ((T k).comp (trans T hmk)) = T k '' Set.range (trans T hmk) := by
        ext z; simp [Set.mem_image, Set.mem_range]
      rw [hsub]
      exact (hstrict k).isClosedMap (hclosed k) _ ih

end TransTopology

section MainTheorems

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, IsTopologicalAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)]
  [∀ n, LocallyConvexSpace ℝ (E n)]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

private lemma exists_compatible_seminorm_seq
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (hstrict : ∀ n, Topology.IsInducing (T n))
    (n₀ : ℕ) (p₀ : Seminorm 𝕜 (E n₀)) (hp₀ : Continuous p₀) :
    ∃ p : ∀ n, Seminorm 𝕜 (E n),
      (∀ n, Continuous (p n)) ∧
      (∀ n, (p (n + 1)).comp (T n) = p n) ∧
      p n₀ = p₀ := by
  classical
  have hup_step : ∀ (k : ℕ) (q : Seminorm 𝕜 (E (n₀ + k))), Continuous q →
      ∃ q' : Seminorm 𝕜 (E (n₀ + (k + 1))), Continuous q' ∧ q'.comp (T (n₀ + k)) = q :=
    fun k q hq ↦ Seminorm.exists_extension_of_isInducing (hstrict (n₀ + k)) hq
  let up : ∀ k : ℕ, {q : Seminorm 𝕜 (E (n₀ + k)) // Continuous q} :=
    Nat.rec ⟨p₀, hp₀⟩ fun k prev ↦
      ⟨(hup_step k prev.1 prev.2).choose, (hup_step k prev.1 prev.2).choose_spec.1⟩
  have hup_comp : ∀ k : ℕ, (up (k + 1)).1.comp (T (n₀ + k)) = (up k).1 :=
    fun k ↦ (hup_step k (up k).1 (up k).2).choose_spec.2
  have hup_trans : ∀ (k : ℕ) (h : n₀ ≤ n₀ + k), (up k).1.comp (trans T h) = p₀ := fun k ↦ by
    induction k with
    | zero => intro _; rw [trans_refl, Seminorm.comp_id]; rfl
    | succ k ih =>
        intro h
        have h' : n₀ ≤ n₀ + k := Nat.le_add_right n₀ k
        have hstep : trans T h = (T (n₀ + k)).comp (trans T h') := trans_succ T h'
        rw [hstep, Seminorm.comp_comp, hup_comp k, ih h']
  let p : ∀ n : ℕ, Seminorm 𝕜 (E n) := fun n ↦
    if h : n₀ ≤ n then
      (up (n - n₀)).1.comp (trans T (by omega : n ≤ n₀ + (n - n₀)))
    else
      p₀.comp (trans T (by omega : n ≤ n₀))
  have hp_cont : ∀ n, Continuous (p n) := fun n ↦ by
    dsimp only [p]
    split_ifs with h
    · exact (up (n - n₀)).2.comp (isInducing_trans T hstrict _).continuous
    · exact hp₀.comp (isInducing_trans T hstrict _).continuous
  have hp_n₀ : p n₀ = p₀ := by
    dsimp only [p]
    rw [dite_eq_left_of_eq_true (eq_true (le_refl n₀))]
    have hcast : ∀ (a : ℕ) (ha0 : a = 0) (ha : n₀ ≤ n₀ + a),
        (up a).1.comp (trans T ha) = p₀ := by
      rintro _ rfl ha
      exact hup_trans 0 ha
    exact hcast (n₀ - n₀) (Nat.sub_self n₀) (by omega)
  have hp_comp : ∀ n, (p (n + 1)).comp (T n) = p n := fun n ↦ by
    dsimp only [p]
    by_cases h : n₀ ≤ n
    · have h1 : n₀ ≤ n + 1 := Nat.le_succ_of_le h
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h)]
      ext x
      simp only [Seminorm.comp_apply]
      have hk : n + 1 - n₀ = (n - n₀) + 1 := by omega
      have hcast : ∀ (a b : ℕ) (hab : a = b) (ha : n + 1 ≤ n₀ + a) (hb : n + 1 ≤ n₀ + b)
          (z : E (n + 1)),
          (up a).1 (trans T ha z) = (up b).1 (trans T hb z) := by
        rintro a _ rfl _ _ z; rfl
      rw [hcast (n + 1 - n₀) ((n - n₀) + 1) hk (by omega) (by omega) (T n x)]
      have htrans1 : trans T (by omega : n + 1 ≤ n₀ + (n - n₀ + 1)) (T n x) =
          T (n₀ + (n - n₀)) (trans T (by omega : n ≤ n₀ + (n - n₀)) x) := by
        have hstep := trans_comp T (Nat.le_succ n) (by omega : n + 1 ≤ n₀ + (n - n₀ + 1))
        have hstep2 := trans_succ T (by omega : n ≤ n₀ + (n - n₀))
        have hfun := LinearMap.congr_fun (hstep.trans hstep2) x
        simpa [trans_step] using hfun
      rw [htrans1]
      exact DFunLike.congr_fun (hup_comp (n - n₀)) _
    · by_cases h1 : n₀ ≤ n + 1
      · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h)]
        ext x
        simp only [Seminorm.comp_apply]
        have hsub0 : n + 1 - n₀ = 0 := by omega
        have hcast : ∀ (a : ℕ) (ha0 : a = 0) (ha : n + 1 ≤ n₀ + a) (z : E (n + 1)),
            (up a).1 (trans T ha z) = p₀ (trans T (by omega : n + 1 ≤ n₀) z) := by
          rintro _ rfl _ z; rfl
        rw [hcast (n + 1 - n₀) hsub0 (by omega) (T n x)]
        have hcomp := trans_comp T (Nat.le_succ n) (by omega : n + 1 ≤ n₀)
        simpa [trans_step] using congrArg p₀ (LinearMap.congr_fun hcomp x)
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h)]
        ext x
        simp only [Seminorm.comp_apply]
        have hcomp := trans_comp T (Nat.le_succ n) (by omega : n + 1 ≤ n₀)
        simpa [trans_step] using congrArg p₀ (LinearMap.congr_fun hcomp x)
  exact ⟨p, hp_cont, hp_comp, hp_n₀⟩

omit [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)] in
private lemma exists_seminorm_on_limit
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (p : ∀ n, Seminorm 𝕜 (E n)) (hp_cont : ∀ n, Continuous (p n))
    (hp_comp : ∀ n, (p (n + 1)).comp (T n) = p n) :
    ∃ P : Seminorm 𝕜 F,
      @Continuous F ℝ
        (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ) _ P ∧
      ∀ n, P.comp (ι n) = p n := by
  classical
  have hp_trans : ∀ {m n : ℕ} (h : m ≤ n), (p n).comp (trans T h) = p m := by
    intro m n h
    induction h with
    | refl => rw [trans_refl, Seminorm.comp_id]
    | @step k hmk ih => rw [trans_succ T hmk, Seminorm.comp_comp, hp_comp k, ih]
  have hwell : ∀ {m n : ℕ} {x : E m} {y : E n}, ι m x = ι n y → p m x = p n y := by
    intro m n x y hxy
    let k := max m n
    have hmk : m ≤ k := le_max_left m n
    have hnk : n ≤ k := le_max_right m n
    have hEq : trans T hmk x = trans T hnk y := hinj k <| by
      rw [incl_trans_apply T ι hι_comp hmk, incl_trans_apply T ι hι_comp hnk, hxy]
    have h1 : p m x = p k (trans T hmk x) :=
      (DFunLike.congr_fun (hp_trans hmk) x).symm
    have h2 : p n y = p k (trans T hnk y) :=
      (DFunLike.congr_fun (hp_trans hnk) y).symm
    rw [h1, h2, hEq]
  let idx : F → ℕ := fun x ↦ (hcover x).choose
  let pre : ∀ x : F, E (idx x) := fun x ↦ (hcover x).choose_spec.choose
  have hpre : ∀ x : F, ι (idx x) (pre x) = x := fun x ↦ (hcover x).choose_spec.choose_spec
  let f : F → ℝ := fun x ↦ p (idx x) (pre x)
  have hf_eq : ∀ (n : ℕ) (y : E n), f (ι n y) = p n y := fun n y ↦ hwell (hpre (ι n y))
  have hf0 : f 0 = 0 := by
    have h0 : ι 0 (0 : E 0) = 0 := map_zero (ι 0)
    rw [← h0, hf_eq 0 0, map_zero]
  have hf_add : ∀ x y : F, f (x + y) ≤ f x + f y := by
    intro x y
    obtain ⟨m, a, rfl⟩ := hcover x
    obtain ⟨n, b, rfl⟩ := hcover y
    let k := max m n
    have hmk : m ≤ k := le_max_left m n
    have hnk : n ≤ k := le_max_right m n
    have hsum : ι m a + ι n b = ι k (trans T hmk a + trans T hnk b) := by
      rw [map_add, incl_trans_apply T ι hι_comp hmk, incl_trans_apply T ι hι_comp hnk]
    rw [hsum, hf_eq k, hf_eq m, hf_eq n]
    have h1 : p k (trans T hmk a) = p m a := DFunLike.congr_fun (hp_trans hmk) a
    have h2 : p k (trans T hnk b) = p n b := DFunLike.congr_fun (hp_trans hnk) b
    rw [← h1, ← h2]
    exact map_add_le_add (p k) _ _
  have hf_smul : ∀ (c : 𝕜) (x : F), f (c • x) ≤ ‖c‖ * f x := by
    intro c x
    obtain ⟨n, a, rfl⟩ := hcover x
    rw [← map_smul, hf_eq n, hf_eq n, map_smul_eq_mul]
  let P : Seminorm 𝕜 F := Seminorm.ofSMulLE f hf0 hf_add hf_smul
  have hP_comp : ∀ n, P.comp (ι n) = p n := fun n ↦ by ext y; exact hf_eq n y
  have hP_cont : @Continuous F ℝ
      (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ) _ P :=
    (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff ι P).mpr fun n ↦ by
      rw [hP_comp n]; exact hp_cont n
  exact ⟨P, hP_cont, hP_comp⟩

/-- **Step-seminorm extension theorem for strict inductive limits**: every continuous
$\mathbb{K}$-seminorm $p_0$ on stage $E_{n_0}$ extends to a continuous $\mathbb{K}$-seminorm $P$
on the strict locally convex inductive limit $F$ with $P \circ \iota_{n_0} = p_0$. -/
theorem exists_continuous_seminorm_comp_eq
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n))
    (n₀ : ℕ) (p₀ : Seminorm 𝕜 (E n₀)) (hp₀ : Continuous p₀) :
    ∃ P : Seminorm 𝕜 F,
      @Continuous F ℝ
        (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ) _ P ∧
      P.comp (ι n₀) = p₀ := by
  obtain ⟨p, hp_cont, hp_comp, hp_n₀⟩ := exists_compatible_seminorm_seq T hstrict n₀ p₀ hp₀
  obtain ⟨P, hP_cont, hP_comp⟩ :=
    exists_seminorm_on_limit T ι hι_comp hcover hinj p hp_cont hp_comp
  exact ⟨P, hP_cont, hp_n₀ ▸ hP_comp n₀⟩

/-- **Step-inducing theorem**: each canonical map $\iota_n \colon E_n \to F$ into a strict countable
locally convex inductive limit induces the original topology of $E_n$. -/
theorem isInducing_incl
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n)) (n : ℕ) :
    @Topology.IsInducing (E n) F inferInstance
      (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) (ι n) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  have hcont : Continuous (ι n) :=
    TauCeti.FinalLocallyConvexTopology.continuous (fun k ↦ (ι k).restrictScalars ℝ) n
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm (hcont.tendsto' 0 0 (map_zero (ι n))).le_comap fun U hU ↦ ?_
  have : ContinuousSMul ℝ (E n) := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 (E n) := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 (E n) := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨p₀, hp₀_cont, hp₀_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 (E n)).mem_iff.mp hU
  obtain ⟨P, hP_cont, hP_comp⟩ :=
    exists_continuous_seminorm_comp_eq T ι hι_comp hcover hinj hstrict n p₀ hp₀_cont
  refine Filter.mem_comap.mpr ⟨P.ball 0 1, Seminorm.ball_mem_nhds hP_cont one_pos, fun x hx ↦ ?_⟩
  apply hp₀_sub
  rw [Seminorm.mem_ball_zero]
  have hval : p₀ x = P (ι n x) := (DFunLike.congr_fun hP_comp x).symm
  rw [hval]
  exact P.mem_ball_zero.mp hx

/-- **Step-embedding theorem**: each canonical map $\iota_n \colon E_n \to F$ into a strict
countable locally convex inductive limit is a topological embedding. -/
theorem isEmbedding_incl
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n)) (n : ℕ) :
    @Topology.IsEmbedding (E n) F inferInstance
      (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) (ι n) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  exact ⟨isInducing_incl T ι hι_comp hcover hinj hstrict n, hinj n⟩

/-- **Closed-range theorem**: if each transition map $T_k$ has closed range in $E_{k+1}$, then each
step image $\mathrm{range}(\iota_n)$ is closed in the strict locally convex inductive limit $F$. -/
theorem isClosed_range_incl
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n))
    (hclosed : ∀ n, IsClosed (Set.range (T n))) (n : ℕ) :
    @IsClosed F
      (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) (Set.range (ι n)) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨m, ym, rfl⟩ := hcover y
  have hnm : n ≤ m := by
    by_contra hlt
    have hmn : m ≤ n := Nat.le_of_not_ge hlt
    exact hy ⟨trans T hmn ym, incl_trans_apply T ι hι_comp hmn ym⟩
  have hym_not : ym ∉ Set.range (trans T hnm) := by
    rintro ⟨x, rfl⟩
    exact hy ⟨x, (incl_trans_apply T ι hι_comp hnm x).symm⟩
  have hcl_m : IsClosed (Set.range (trans T hnm)) :=
    isClosed_range_trans T hstrict hclosed hnm
  obtain ⟨qm, hqm_cont, hqm_comp, hqm_ge⟩ :=
    Seminorm.exists_extension_of_isInducing_ge_of_not_mem_range
      (isInducing_trans T hstrict hnm) hcl_m (p := (0 : Seminorm 𝕜 (E n))) continuous_const
      hym_not 1
  obtain ⟨P, hP_cont, hP_comp⟩ :=
    exists_continuous_seminorm_comp_eq T ι hι_comp hcover hinj hstrict m qm hqm_cont
  have hP_pos : 0 < P (ι m ym) := by
    have hval : P (ι m ym) = qm ym := DFunLike.congr_fun hP_comp ym
    linarith
  have hP_zero : ∀ x : E n, P (ι n x) = 0 := fun x ↦ by
    rw [← incl_trans_apply T ι hι_comp hnm x]
    have h1 : P (ι m (trans T hnm x)) = qm (trans T hnm x) := DFunLike.congr_fun hP_comp _
    have h2 : qm (trans T hnm x) = 0 := by
      simpa using DFunLike.congr_fun hqm_comp x
    rw [h1, h2]
  have hU_open : IsOpen {z : F | 0 < P z} := isOpen_lt continuous_const hP_cont
  refine mem_of_superset (hU_open.mem_nhds hP_pos) ?_
  rintro z hz ⟨x, rfl⟩
  rw [Set.mem_ofPred_eq, hP_zero x] at hz
  exact lt_irrefl 0 hz

/-- **Hausdorffness theorem**: if every stage $E_n$ is Hausdorff, then the strict countable locally
convex inductive limit $F$ is Hausdorff. -/
theorem t2Space_of_t2Space
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n))
    [∀ n, T2Space (E n)] :
    @T2Space F (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  obtain ⟨n, y, rfl⟩ := hcover x
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by rw [hy0, map_zero])
  have : ContinuousSMul ℝ (E n) := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 (E n) := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 (E n) := LocallyConvexSpace.toPolynormableSpace
  have hcompl : ({y}ᶜ : Set (E n)) ∈ 𝓝 (0 : E n) :=
    isOpen_compl_singleton.mem_nhds hy_ne.symm
  obtain ⟨p₀, hp₀_cont, hp₀_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 (E n)).mem_iff.mp hcompl
  have hp₀_ge : (1 : ℝ) ≤ p₀ y := by
    by_contra! hlt
    exact hp₀_sub (p₀.mem_ball_zero.mpr hlt) (Set.mem_singleton y)
  obtain ⟨P, hP_cont, hP_comp⟩ :=
    exists_continuous_seminorm_comp_eq T ι hι_comp hcover hinj hstrict n p₀ hp₀_cont
  refine ⟨P.ball 0 1, Seminorm.ball_mem_nhds hP_cont one_pos, fun hmem ↦ ?_⟩
  rw [Seminorm.mem_ball_zero] at hmem
  have hval : P (ι n y) = p₀ y := DFunLike.congr_fun hP_comp y
  linarith

private lemma exists_stage_subset_of_isVonNBounded
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n))
    (hclosed : ∀ n, IsClosed (Set.range (T n)))
    {B : Set F}
    (hB : @Bornology.IsVonNBounded 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) B) :
    ∃ n : ℕ, B ⊆ Set.range (ι n) := by
  classical
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  let _ : ContinuousSMul 𝕜 F := TauCeti.FinalLocallyConvexTopology.continuousSMul ι
  by_contra! hnot
  have hstep : ∀ n : ℕ, ∃ (m : ℕ) (y : E m), n < m ∧ ι m y ∈ B ∧ ι m y ∉ Set.range (ι n) := by
    intro n
    obtain ⟨x, hxB, hxnot⟩ := Set.not_subset.mp (hnot n)
    obtain ⟨m, y, rfl⟩ := hcover x
    have hnm : n < m := by
      by_contra hle
      have hmn : m ≤ n := Nat.le_of_not_lt hle
      exact hxnot ⟨trans T hmn y, incl_trans_apply T ι hι_comp hmn y⟩
    exact ⟨m, y, hnm, hxB, hxnot⟩
  let seq : ℕ → ℕ := Nat.rec 0 fun _ n ↦ (hstep n).choose
  have hseq_lt : ∀ k : ℕ, seq k < seq (k + 1) := fun k ↦ (hstep (seq k)).choose_spec.choose_spec.1
  have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ hseq_lt
  let yk : ∀ k : ℕ, E (seq (k + 1)) := fun k ↦ (hstep (seq k)).choose_spec.choose
  have hyk_B : ∀ k : ℕ, ι (seq (k + 1)) (yk k) ∈ B :=
    fun k ↦ (hstep (seq k)).choose_spec.choose_spec.2.1
  have hyk_not : ∀ k : ℕ, ι (seq (k + 1)) (yk k) ∉ Set.range (ι (seq k)) :=
    fun k ↦ (hstep (seq k)).choose_spec.choose_spec.2.2
  have hq_step : ∀ (k : ℕ) (q : Seminorm 𝕜 (E (seq k))), Continuous q →
      ∃ q' : Seminorm 𝕜 (E (seq (k + 1))), Continuous q' ∧
        q'.comp (trans T (hseq_lt k).le) = q ∧ ((k : ℝ) + 1) ≤ q' (yk k) := fun k q hq ↦ by
    have hnot_trans : yk k ∉ Set.range (trans T (hseq_lt k).le) := by
      rintro ⟨z, hz⟩
      exact hyk_not k ⟨z, by rw [← hz, incl_trans_apply T ι hι_comp (hseq_lt k).le z]⟩
    exact Seminorm.exists_extension_of_isInducing_ge_of_not_mem_range
      (isInducing_trans T hstrict (hseq_lt k).le)
      (isClosed_range_trans T hstrict hclosed (hseq_lt k).le) hq hnot_trans ((k : ℝ) + 1)
  let qRec : ∀ k : ℕ, {q : Seminorm 𝕜 (E (seq k)) // Continuous q} :=
    Nat.rec ⟨0, continuous_const⟩ fun k prev ↦
      ⟨(hq_step k prev.1 prev.2).choose, (hq_step k prev.1 prev.2).choose_spec.1⟩
  have hq_comp : ∀ k : ℕ, (qRec (k + 1)).1.comp (trans T (hseq_lt k).le) = (qRec k).1 :=
    fun k ↦ (hq_step k (qRec k).1 (qRec k).2).choose_spec.2.1
  have hq_ge : ∀ k : ℕ, ((k : ℝ) + 1) ≤ (qRec (k + 1)).1 (yk k) :=
    fun k ↦ (hq_step k (qRec k).1 (qRec k).2).choose_spec.2.2
  have hq_trans : ∀ {j k : ℕ} (hjk : j ≤ k),
      (qRec k).1.comp (trans T (hseq_strict.monotone hjk)) = (qRec j).1 := by
    intro j k hjk
    induction hjk with
    | refl => rw [trans_refl, Seminorm.comp_id]
    | @step m hjm ih =>
        have hcomp : trans T (hseq_strict.monotone (Nat.le_succ_of_le hjm)) =
            (trans T (hseq_lt m).le).comp (trans T (hseq_strict.monotone hjm)) :=
          (trans_comp T (hseq_strict.monotone hjm) (hseq_lt m).le).symm
        rw [hcomp, Seminorm.comp_comp, hq_comp m, ih]
  let p : ∀ n : ℕ, Seminorm 𝕜 (E n) :=
    fun n ↦ (qRec n).1.comp (trans T (hseq_strict.id_le n))
  have hp_cont : ∀ n, Continuous (p n) :=
    fun n ↦ (qRec n).2.comp (isInducing_trans T hstrict (hseq_strict.id_le n)).continuous
  have hp_comp : ∀ n, (p (n + 1)).comp (T n) = p n := fun n ↦ by
    ext x
    simp only [p, Seminorm.comp_apply]
    have h1 : trans T (hseq_strict.id_le (n + 1)) (T n x) =
        trans T (hseq_lt n).le (trans T (hseq_strict.id_le n) x) := by
      have ha := trans_comp T (Nat.le_succ n) (hseq_strict.id_le (n + 1))
      have hb := trans_comp T (hseq_strict.id_le n) (hseq_lt n).le
      have hfun := LinearMap.congr_fun (ha.trans hb.symm) x
      simpa [trans_step] using hfun
    rw [h1]
    exact DFunLike.congr_fun (hq_comp n) _
  obtain ⟨P, hP_cont, hP_comp⟩ :=
    exists_seminorm_on_limit T ι hι_comp hcover hinj p hp_cont hp_comp
  have hP_bdd : BddAbove (P '' B) := by
    have hbdd := (Bornology.isVonNBounded_iff_forall_continuous_seminorm_isBounded (𝕜 := 𝕜)).mp hB P
      hP_cont
    exact (P.isBounded_image_iff_bddAbove).mp hbdd
  obtain ⟨M, hM⟩ := hP_bdd
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hP_val : P (ι (seq (k + 1)) (yk k)) = (qRec (k + 1)).1 (yk k) := by
    have h1 : P (ι (seq (k + 1)) (yk k)) = p (seq (k + 1)) (yk k) :=
      DFunLike.congr_fun (hP_comp (seq (k + 1))) (yk k)
    have hle_idx : k + 1 ≤ seq (k + 1) := hseq_strict.id_le (k + 1)
    have h2 : p (seq (k + 1)) (yk k) = (qRec (k + 1)).1 (yk k) := by
      have hcomp := hq_trans hle_idx
      have := DFunLike.congr_fun hcomp (yk k)
      simpa [p, Seminorm.comp_apply] using this
    rw [h1, h2]
  have hleM : P (ι (seq (k + 1)) (yk k)) ≤ M := hM (mem_image_of_mem P (hyk_B k))
  linarith [hq_ge k]

/-- **Dieudonné--Schwartz / Schaefer regularity theorem**: in a strict countable locally convex
inductive limit with closed step ranges, a subset $B \subseteq F$ is von Neumann bounded if and
only if $B$ is contained in some step $\mathrm{range}(\iota_n)$ and its preimage $\iota_n^{-1}(B)$
is von Neumann bounded in $E_n$. -/
theorem isVonNBounded_iff
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n))
    (hclosed : ∀ n, IsClosed (Set.range (T n))) {B : Set F} :
    @Bornology.IsVonNBounded 𝕜 F _ _ _
        (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) B ↔
      ∃ n : ℕ, B ⊆ Set.range (ι n) ∧ Bornology.IsVonNBounded 𝕜 (ι n ⁻¹' B) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  let _ : ContinuousSMul 𝕜 F := TauCeti.FinalLocallyConvexTopology.continuousSMul ι
  constructor
  · intro hB
    obtain ⟨n, hBn⟩ := exists_stage_subset_of_isVonNBounded T ι hι_comp hcover hinj hstrict
      hclosed hB
    refine ⟨n, hBn, ?_⟩
    rw [Bornology.isVonNBounded_iff_forall_continuous_seminorm_isBounded]
    intro p₀ hp₀
    obtain ⟨P, hP_cont, hP_comp⟩ :=
      exists_continuous_seminorm_comp_eq T ι hι_comp hcover hinj hstrict n p₀ hp₀
    have hPB : Bornology.IsBounded (P '' B) :=
      (Bornology.isVonNBounded_iff_forall_continuous_seminorm_isBounded (𝕜 := 𝕜)).mp hB P hP_cont
    refine hPB.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨ι n x, hx, ?_⟩
    exact DFunLike.congr_fun hP_comp x
  · rintro ⟨n, hBn, hpre⟩
    let ιn : E n →L[𝕜] F :=
      ⟨ι n, TauCeti.FinalLocallyConvexTopology.continuous (fun k ↦ (ι k).restrictScalars ℝ) n⟩
    refine (hpre.image ιn).subset ?_
    intro y hy
    obtain ⟨x, rfl⟩ := hBn hy
    exact ⟨x, hy, rfl⟩

/-- Image formulation of the Dieudonné--Schwartz regularity theorem: a subset $B \subseteq F$ is
von Neumann bounded in a strict inductive limit with closed step ranges if and only if
$B = \iota_n(A)$ for some stage $n$ and von Neumann bounded $A \subseteq E_n$. -/
theorem isVonNBounded_iff_exists_image
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n))
    (hclosed : ∀ n, IsClosed (Set.range (T n))) {B : Set F} :
    @Bornology.IsVonNBounded 𝕜 F _ _ _
        (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) B ↔
      ∃ (n : ℕ) (A : Set (E n)), Bornology.IsVonNBounded 𝕜 A ∧ ι n '' A = B := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  rw [isVonNBounded_iff T ι hι_comp hcover hinj hstrict hclosed]
  constructor
  · rintro ⟨n, hBn, hpre⟩
    exact ⟨n, ι n ⁻¹' B, hpre, Set.image_preimage_eq_iff.mpr hBn⟩
  · rintro ⟨n, A, hA, rfl⟩
    exact ⟨n, Set.image_subset_range (ι n) A, by rwa [Set.preimage_image_eq A (hinj n)]⟩

/-- **Montel permanence for strict inductive limits**: a strict countable locally convex inductive
limit with closed step ranges of Montel spaces is Montel. -/
theorem montelSpace
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n))
    (hclosed : ∀ n, IsClosed (Set.range (T n)))
    [∀ n, MontelSpace 𝕜 (E n)] :
    @MontelSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  refine ⟨fun s hs_closed hs_bdd ↦ ?_⟩
  obtain ⟨n, hsn, hpre_bdd⟩ :=
    (isVonNBounded_iff T ι hι_comp hcover hinj hstrict hclosed).mp hs_bdd
  have hcont : Continuous (ι n) :=
    TauCeti.FinalLocallyConvexTopology.continuous (fun k ↦ (ι k).restrictScalars ℝ) n
  have hpre_closed : IsClosed (ι n ⁻¹' s) := hs_closed.preimage hcont
  have hpre_compact : IsCompact (ι n ⁻¹' s) :=
    MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 hpre_closed hpre_bdd
  rw [← Set.image_preimage_eq_iff.mpr hsn]
  exact hpre_compact.image hcont

end MainTheorems

section CauchyStage

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)]
  [∀ n, IsUniformAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

private lemma exists_stage_of_cauchy
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    {f : Filter F}
    (hf : @Cauchy F
      (@IsTopologicalAddGroup.rightUniformSpace F _
        (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) _) f) :
    ∃ n : ℕ, ∀ U ∈ @nhds F (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) 0,
      ∃ S ∈ f, S ⊆ Set.range (ι n) + U := by
  classical
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  let _ : ContinuousSMul 𝕜 F := TauCeti.FinalLocallyConvexTopology.continuousSMul ι
  have : ∀ k, ContinuousSMul ℝ (E k) := fun k ↦ IsScalarTower.continuousSMul 𝕜
  by_contra! hbad
  choose U hU_nhds hU_not using hbad
  have hr_ex : ∀ n : ℕ, ∃ r : Seminorm 𝕜 F, Continuous r ∧ r.ball 0 1 ⊆ U n := fun n ↦ by
    let _ : PolynormableSpace 𝕜 F := TauCeti.FinalLocallyConvexTopology.polynormableSpace ι
    exact (PolynormableSpace.hasBasis_zero_ball 𝕜 F).mem_iff.mp (hU_nhds n)
  choose r hr_cont hr_sub using hr_ex
  let s : ∀ k : ℕ, Seminorm 𝕜 (E k) := fun k ↦ (Finset.range k).sup fun j ↦ (r j).comp (ι k)
  have hs_cont : ∀ k, Continuous (s k) := fun k ↦
    Seminorm.continuous_finsetSup fun j _ ↦
      (hr_cont j).comp (TauCeti.FinalLocallyConvexTopology.continuous
        (fun m ↦ (ι m).restrictScalars ℝ) k)
  let Wk : ∀ k : ℕ, Set (E k) := fun k ↦ (s k).closedBall 0 (1 / 2)
  have hWk_nhds : ∀ k, Wk k ∈ 𝓝 (0 : E k) := fun k ↦
    Filter.mem_of_superset (Seminorm.ball_mem_nhds (hs_cont k) (by norm_num : (0 : ℝ) < 1 / 2))
      ((s k).ball_subset_closedBall 0 (1 / 2))
  let W : Set F := convexHull 𝕜 (⋃ k : ℕ, ι k '' Wk k)
  have hWk_bal : ∀ k, Balanced 𝕜 (ι k '' Wk k) := fun k ↦ by
    rintro c hc _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨c • y, ?_, map_smul (ι k) c y⟩
    exact (s k).balanced_closedBall_zero (1 / 2) c hc (mem_smul_set.mpr ⟨y, hy, rfl⟩)
  have hW_bal : Balanced 𝕜 W := (balanced_iUnion hWk_bal).convexHull
  have hW_conv : Convex ℝ W := (convex_convexHull 𝕜 _).lift ℝ
  have hW_abs : Absorbent ℝ W := fun x ↦ by
    obtain ⟨k, y, rfl⟩ := hcover x
    have hy_abs : Absorbent ℝ (Wk k) := absorbent_nhds_zero (hWk_nhds k)
    refine (hy_abs y).eventually.mono fun c hc ↦ ?_
    rw [singleton_subset_iff] at hc ⊢
    rcases hc with ⟨u, hu, hcu⟩
    refine ⟨ι k u, subset_convexHull 𝕜 _ (mem_iUnion.mpr ⟨k, u, hu, rfl⟩), ?_⟩
    have hsmul : c • ι k u = ι k (c • u) :=
      (map_smul ((ι k).restrictScalars ℝ) c u).symm
    have hcu' : c • u = y := hcu
    change c • ι k u = ι k y
    rw [hsmul, hcu']
  have hW_zero : (0 : F) ∈ W := hW_abs.zero_mem
  let q : Seminorm 𝕜 F := gaugeSeminorm hW_bal hW_conv hW_abs
  have hq_cont : Continuous q := by
    rw [TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff ι q]
    intro k
    refine Seminorm.continuous' (r := 1) (Filter.mem_of_superset (hWk_nhds k) fun y hy ↦ ?_)
    rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply]
    exact gauge_le_one_of_mem (subset_convexHull 𝕜 _ (mem_iUnion.mpr ⟨k, y, hy, rfl⟩))
  have hW_sub : ∀ n : ℕ, W ⊆ Set.range (ι n) + U n := fun n ↦ by
    have htarget_sub : Set.range (ι n) + (r n).closedBall 0 (1 / 2) ⊆ Set.range (ι n) + U n :=
      add_subset_add_left fun z hz ↦ hr_sub n <| by
        rw [Seminorm.mem_ball_zero]
        rw [Seminorm.mem_closedBall_zero] at hz
        linarith
    refine Subset.trans (convexHull_min ?_ ?_) htarget_sub
    · refine iUnion_subset fun k ↦ ?_
      rintro _ ⟨y, hy, rfl⟩
      by_cases hkn : k ≤ n
      · refine ⟨ι k y, ⟨trans T hkn y, incl_trans_apply T ι hι_comp hkn y⟩, 0, ?_, add_zero _⟩
        rw [Seminorm.mem_closedBall_zero, map_zero]
        norm_num
      · have hnk : n < k := Nat.lt_of_not_ge hkn
        refine ⟨0, ⟨0, map_zero (ι n)⟩, ι k y, ?_, zero_add _⟩
        rw [Seminorm.mem_closedBall_zero]
        have hle : r n (ι k y) ≤ s k y :=
          (Finset.le_sup (f := fun j ↦ (r j).comp (ι k)) (Finset.mem_range.mpr hnk)) y
        exact hle.trans ((s k).mem_closedBall_zero.mp hy)
    · have hrange_conv : Convex 𝕜 (Set.range (ι n)) := by
        have hcoe : (LinearMap.range (ι n) : Set F) = Set.range (ι n) := rfl
        rw [← hcoe]
        exact (LinearMap.range (ι n)).convex
      exact hrange_conv.add (convex_RCLike_iff_convex_real.mpr ((r n).convex_closedBall 0 (1 / 2)))
  have hent : (fun p : F × F ↦ p.2 - p.1) ⁻¹' q.ball 0 1 ∈ 𝓤 F := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.preimage_mem_comap (Seminorm.ball_mem_nhds hq_cont one_pos)
  obtain ⟨S, hSf, hSS⟩ := mem_prod_same_iff.mp (hf.2 hent)
  obtain ⟨x₀, hx₀S⟩ := hf.1.nonempty_of_mem hSf
  obtain ⟨n, y₀, rfl⟩ := hcover x₀
  refine hU_not n S hSf fun x hxS ↦ ?_
  have hdiff_ball : x - ι n y₀ ∈ q.ball 0 1 := hSS (Set.mk_mem_prod hx₀S hxS)
  have hdiff_W : x - ι n y₀ ∈ W :=
    setOfPred_gauge_lt_one_subset_self hW_conv hW_zero hW_abs (q.mem_ball_zero.mp hdiff_ball)
  obtain ⟨a, ⟨z, rfl⟩, u, huU, hdiff_eq⟩ := hW_sub n hdiff_W
  refine ⟨ι n (y₀ + z), ⟨y₀ + z, rfl⟩, u, huU, ?_⟩
  have hdiff_eq' : ι n z + u = x - ι n y₀ := hdiff_eq
  change ι n (y₀ + z) + u = x
  rw [map_add, add_assoc, hdiff_eq', add_sub_cancel]

end CauchyStage

section CompletenessTheorems

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)]
  [∀ n, IsUniformAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)]
  [∀ n, LocallyConvexSpace ℝ (E n)]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- **Köthe--Schaefer completeness theorem**: every strict countable locally convex inductive limit
of complete locally convex spaces (equipped with its canonical right uniformity
`IsTopologicalAddGroup.rightUniformSpace F`) is complete. -/
theorem completeSpace
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n))
    [∀ n, CompleteSpace (E n)] :
    @CompleteSpace F
      (@IsTopologicalAddGroup.rightUniformSpace F _
        (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) _) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  refine ⟨fun {f} hf ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_stage_of_cauchy T ι hι_comp hcover hf
  let gF : Filter F := Filter.map (fun p : F × F ↦ p.1 + p.2) (f ×ˢ 𝓝 (0 : F))
  have hfg : f ≤ gF := by
    intro A hA
    rw [Filter.mem_map, Filter.mem_prod_iff] at hA
    obtain ⟨S, hSf, U, hU, hSU⟩ := hA
    refine Filter.mem_of_superset hSf fun x hx ↦ ?_
    have h0U : (0 : F) ∈ U := mem_of_mem_nhds hU
    simpa [add_zero] using hSU (Set.mk_mem_prod hx h0U)
  have hgF_neBot : gF.NeBot := hf.1.mono hfg
  have hgF_cauchy : Cauchy gF := by
    refine ⟨hgF_neBot, ?_⟩
    intro E_ent hE_ent
    rw [uniformity_eq_comap_nhds_zero] at hE_ent
    obtain ⟨V, hV, hVE⟩ := Filter.mem_comap.mp hE_ent
    obtain ⟨W, hW, hW_add⟩ := exists_nhds_zero_half hV
    obtain ⟨W₁, hW₁, hW₁_add⟩ := exists_nhds_zero_half hW
    have hW₁_symm : W₁ ∩ -W₁ ∈ 𝓝 (0 : F) := inter_mem hW₁ (neg_mem_nhds_zero F hW₁)
    have hWent : (fun p : F × F ↦ p.2 - p.1) ⁻¹' W ∈ 𝓤 F := by
      rw [uniformity_eq_comap_nhds_zero]; exact Filter.preimage_mem_comap hW
    obtain ⟨S, hSf, hSS⟩ := mem_prod_same_iff.mp (hf.2 hWent)
    have hmem_gF : S + (W₁ ∩ -W₁) ∈ gF := by
      refine Filter.mem_map.mpr (Filter.mem_prod_iff.mpr ⟨S, hSf, W₁ ∩ -W₁, hW₁_symm, ?_⟩)
      rintro ⟨s, w⟩ ⟨hs, hw⟩
      exact ⟨s, hs, w, hw, rfl⟩
    refine Filter.mem_of_superset (Filter.prod_mem_prod hmem_gF hmem_gF) ?_
    rintro ⟨a, b⟩ ⟨⟨s₁, hs₁, w₁, hw₁, rfl⟩, ⟨s₂, hs₂, w₂, hw₂, rfl⟩⟩
    apply hVE
    change (s₂ + w₂) - (s₁ + w₁) ∈ V
    have hdiff : (s₂ + w₂) - (s₁ + w₁) = (s₂ - s₁) + (w₂ + (-w₁)) := by abel
    rw [hdiff]
    exact hW_add _ (hSS (Set.mk_mem_prod hs₁ hs₂)) _ (hW₁_add _ hw₂.1 _ (Set.mem_neg.mp hw₁.2))
  have hmeet : ∀ A ∈ gF, (A ∩ Set.range (ι n)).Nonempty := by
    intro A hA
    rw [Filter.mem_map, Filter.mem_prod_iff] at hA
    obtain ⟨S₁, hS₁f, U, hU, hSU⟩ := hA
    have hnegU : -U ∈ 𝓝 (0 : F) := neg_mem_nhds_zero F hU
    obtain ⟨S₂, hS₂f, hS₂_sub⟩ := hn (-U) hnegU
    obtain ⟨x, hx₁, hx₂⟩ := hf.1.nonempty_of_mem (inter_mem hS₁f hS₂f)
    obtain ⟨y, hy_range, u, hu_neg, hxy⟩ := hS₂_sub hx₂
    have huU : -u ∈ U := Set.mem_neg.mp hu_neg
    refine ⟨y, ?_, hy_range⟩
    have hxy' : y + u = x := hxy
    have hy_eq : x + (-u) = y := by rw [← hxy']; abel
    rw [← hy_eq]
    exact hSU (Set.mk_mem_prod hx₁ huU)
  let hEn : Filter (E n) := Filter.comap (ι n) gF
  have hhEn_neBot : hEn.NeBot := Filter.comap_neBot fun A hA ↦ by
    obtain ⟨_, hA_mem, z, rfl⟩ := hmeet A hA
    exact ⟨z, hA_mem⟩
  have hind_unif : IsUniformInducing (ι n) :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := (ι n).toAddMonoidHom)
      (isInducing_incl T ι hι_comp hcover hinj hstrict n)
  have hhEn_cauchy : Cauchy hEn := by
    refine ⟨hhEn_neBot, ?_⟩
    rw [← hind_unif.comap_uniformity]
    calc
      hEn ×ˢ hEn = Filter.comap (Prod.map (ι n) (ι n)) (gF ×ˢ gF) :=
        Filter.prod_comap_comap_eq
      _ ≤ Filter.comap (Prod.map (ι n) (ι n)) (𝓤 F) :=
        Filter.comap_mono hgF_cauchy.2
  obtain ⟨z, hz⟩ := CompleteSpace.complete hhEn_cauchy
  have hcont_n : Continuous (ι n) :=
    TauCeti.FinalLocallyConvexTopology.continuous (fun k ↦ (ι k).restrictScalars ℝ) n
  have hmap_le : Filter.map (ι n) hEn ≤ 𝓝 (ι n z) :=
    (Filter.map_mono hz).trans hcont_n.continuousAt
  have hclust : ClusterPt (ι n z) gF := by
    have hmap_le_gF : Filter.map (ι n) hEn ≤ gF := Filter.map_comap_le
    have : (Filter.map (ι n) hEn).NeBot := hhEn_neBot.map (ι n)
    exact Filter.NeBot.mono this (le_inf hmap_le hmap_le_gF)
  have hgF_le : gF ≤ 𝓝 (ι n z) := le_nhds_of_cauchy_adhp hgF_cauchy hclust
  exact ⟨ι n z, hfg.trans hgF_le⟩

/-- **Quasi-completeness of strict inductive limits**: every strict countable locally convex
inductive limit of complete locally convex spaces is quasi-complete with respect to its canonical
right uniformity. -/
theorem quasiCompleteSpace
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n))
    [∀ n, CompleteSpace (E n)] :
    @QuasiCompleteSpace 𝕜 F _
      (@IsTopologicalAddGroup.rightUniformSpace F _
        (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) _) _ _ := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : CompleteSpace F := completeSpace T ι hι_comp hcover hinj hstrict
  infer_instance

end CompletenessTheorems

section StrictSchwartzFrechet

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- **Master corollary for strict inductive limits of Schwartz (in particular nuclear) Fréchet
spaces**: a strict countable locally convex inductive limit of Schwartz Fréchet spaces over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is automatically Hausdorff, complete, quasi-complete,
barrelled, bornological, webbed, and Montel. -/
theorem strictLF_montel_complete_of_schwartz_frechet
    [hF : ∀ n, IsFrechetSpace 𝕜 (E n)] [∀ n, IsSchwartzSpace 𝕜 (E n)]
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n)) :
    let tF := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
    @T2Space F tF ∧
      @CompleteSpace F (@IsTopologicalAddGroup.rightUniformSpace F _ tF _) ∧
      @QuasiCompleteSpace 𝕜 F _ (@IsTopologicalAddGroup.rightUniformSpace F _ tF _) _ _ ∧
      @BarrelledSpace 𝕜 F _ _ _ tF ∧
      @BornologicalSpace 𝕜 F _ _ _ tF ∧
      @WebbedSpace 𝕜 F _ _ _ _ tF ∧
      @MontelSpace 𝕜 F _ _ _ tF := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  have hUnif : ∀ n, IsUniformAddGroup (E n) := fun n ↦ (hF n).isUniformAddGroup
  have hT2E : ∀ n, T2Space (E n) := fun n ↦ (hF n).t2Space
  have hCompE : ∀ n, CompleteSpace (E n) := fun n ↦ (hF n).completeSpace
  have hFirstE : ∀ n, FirstCountableTopology (E n) := fun n ↦ (hF n).firstCountableTopology
  have hLCE : ∀ n, LocallyConvexSpace ℝ (E n) := fun n ↦
    IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜) (E := E n)
  have hSMulE : ∀ n, ContinuousSMul 𝕜 (E n) := fun n ↦
    (PolynormableSpace.withSeminorms 𝕜 (E n)).continuousSMul
  have hSMulRE : ∀ n, ContinuousSMul ℝ (E n) := fun n ↦ IsScalarTower.continuousSMul 𝕜
  have hBaireE : ∀ n, BaireSpace (E n) := fun n ↦
    IsFrechetSpace.baireSpace (𝕜 := 𝕜) (E := E n)
  have hBarRE : ∀ n, BarrelledSpace ℝ (E n) := fun n ↦ BaireSpace.instBarrelledSpace
  have hBornRE : ∀ n, BornologicalSpace ℝ (E n) := fun n ↦
    FirstCountableTopology.instBornologicalSpace
  have hWebE : ∀ n, WebbedSpace 𝕜 (E n) := fun n ↦
    WebbedSpace.of_complete_firstCountable_polynormable
  have hMontelE : ∀ n, MontelSpace 𝕜 (E n) := fun n ↦
    IsFrechetSpace.montelSpace_of_isSchwartzSpace
  have hclosed : ∀ n, IsClosed (Set.range (T n)) := fun n ↦
    (AddMonoidHom.isUniformInducing_of_isInducing (f := (T n).toAddMonoidHom)
      (hstrict n)).isComplete_range.isClosed
  have hcov_univ : (⋃ n : ℕ, Set.range (ι n)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ let ⟨n, y, hy⟩ := hcover x; Set.mem_iUnion.mpr ⟨n, y, hy⟩
  let ιCLM : ∀ n, E n →L[𝕜] F := fun n ↦
    ⟨ι n, TauCeti.FinalLocallyConvexTopology.continuous (fun k ↦ (ι k).restrictScalars ℝ) n⟩
  refine ⟨t2Space_of_t2Space T ι hι_comp hcover hinj hstrict,
    completeSpace T ι hι_comp hcover hinj hstrict,
    quasiCompleteSpace T ι hι_comp hcover hinj hstrict,
    TauCeti.FinalLocallyConvexTopology.barrelledSpace_rclike ι,
    TauCeti.FinalLocallyConvexTopology.bornologicalSpace_rclike ι,
    WebbedSpace.of_iUnion_range_eq_univ ιCLM hcov_univ,
    montelSpace T ι hι_comp hcover hinj hstrict hclosed⟩

end StrictSchwartzFrechet

end StrictInductiveLimit
