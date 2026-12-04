module

public import PaperLib.RepresentationTheory.BanachPropertyT.Defs
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Coset.Basic

/-!
# Super-Expanders, Lafforgue's Quotient Cayley Graph Criterion, and Warped Cones

This module develops the Mendel--Naor Poincaré inequality and super-expander families on finite
graphs, Lafforgue's criterion deducing Poincaré inequalities and super-expansion for families of
finite quotient Cayley graphs from Banach property `(T)` on `ℓ²`-direct sums, the warped cone
pseudometric `(M, d_Γ^t)` with its universal maximality property and bi-Lipschitz independence of
finite symmetric generating sets, uniform quasi-isometry to super-expanders, and nontrivial
complete/edgeless graph witnesses.

## Main declarations

- **Mendel--Naor Poincaré inequality & super-expanders**:
  `BanachPropertyT.HasPoincareInequality`, `BanachPropertyT.hasPoincareInequality_def`,
  `BanachPropertyT.hasPoincareInequality_iff`,
  `BanachPropertyT.HasPoincareInequality.of_continuousLinearEquiv`,
  `BanachPropertyT.IsSuperExpanderFamily`, `BanachPropertyT.isSuperExpanderFamily_def`,
  `BanachPropertyT.isSuperExpanderFamily_iff`,
  `BanachPropertyT.isSuperExpanderFamily_iff_uniformConvex`.
- **Finite quotient Cayley graphs & Lafforgue's criterion**:
  `BanachPropertyT.quotientCayleyGraph`, `BanachPropertyT.quotientCayleyGraph_def`,
  `BanachPropertyT.quotientCayleyGraph_adj`,
  `BanachPropertyT.degree_quotientCayleyGraph_le`,
  `BanachPropertyT.degree_quotientCayleyGraph_le_of_symm`,
  `BanachPropertyT.hasPoincareInequality_quotientCayleyGraph_of_hasBanachPropertyT`,
  `BanachPropertyT.hasPoincareInequality_quotientCayleyGraph_of_uniformConvex`,
  `BanachPropertyT.isSuperExpanderFamily_quotientCayleyGraph_of_hasBanachPropertyT`.
- **Warped cone pseudometric & bi-Lipschitz equivalence**:
  `BanachPropertyT.warpedConeStepCost`, `BanachPropertyT.warpedConeDist`,
  `BanachPropertyT.warpedConeDist_nonneg`, `BanachPropertyT.warpedConeDist_self`,
  `BanachPropertyT.warpedConeDist_symm`, `BanachPropertyT.warpedConeDist_triangle`,
  `BanachPropertyT.warpedConeDist_le_mul_dist`, `BanachPropertyT.warpedConeDist_smul_le_one`,
  `BanachPropertyT.le_warpedConeDist_of_pseudoMetric`,
  `BanachPropertyT.warpedConeDist_bilipschitz_of_generating_sets`,
  `BanachPropertyT.WarpedConeSpace`, `BanachPropertyT.toWarpedConeSpace`,
  `BanachPropertyT.ofWarpedConeSpace`, `BanachPropertyT.pseudoMetricSpaceWarpedCone`,
  `BanachPropertyT.IsQuasiIsometricToSuperExpander`.
- **Non-degenerate `[Nontrivial]` witnesses**:
  `BanachPropertyT.hasPoincareInequality_completeGraph`,
  `BanachPropertyT.not_hasPoincareInequality_edgelessGraph_real`.
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal

namespace BanachPropertyT

universe u v

/-! ### 1. Mendel--Naor Poincaré Inequality and Super-Expander Families -/

section PoincareAndSuperExpander

/-- A sequence of finite simple graphs `(V i, G i)` satisfies a *Mendel--Naor Poincaré inequality*
with respect to a real normed space `E` when there exist constants `p > 0` and `γ > 0` such that
for every `i` and every `φ : V i → E`,
`|V i|⁻² ∑_{u, v} ‖φ u - φ v‖^p ≤ γ |V i|⁻¹ ∑_u ∑_{v ∈ N(u)} ‖φ u - φ v‖^p`. -/
def HasPoincareInequality {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∃ (p γ : ℝ), 0 < p ∧ 0 < γ ∧ ∀ (i : ℕ) (φ : V i → E),
    (Fintype.card (V i) : ℝ)⁻¹ ^ 2 * ∑ u : V i, ∑ v : V i, ‖φ u - φ v‖ ^ p ≤
      γ * (Fintype.card (V i) : ℝ)⁻¹ *
        ∑ u : V i, ∑ v ∈ (G i).neighborFinset u, ‖φ u - φ v‖ ^ p

theorem hasPoincareInequality_def {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (E : Type*) [NormedAddCommGroup E] :
    HasPoincareInequality G E =
      ∃ (p γ : ℝ), 0 < p ∧ 0 < γ ∧ ∀ (i : ℕ) (φ : V i → E),
        (Fintype.card (V i) : ℝ)⁻¹ ^ 2 * ∑ u : V i, ∑ v : V i, ‖φ u - φ v‖ ^ p ≤
          γ * (Fintype.card (V i) : ℝ)⁻¹ *
            ∑ u : V i, ∑ v ∈ (G i).neighborFinset u, ‖φ u - φ v‖ ^ p := by rfl

@[simp, grind =]
theorem hasPoincareInequality_iff {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (E : Type*) [NormedAddCommGroup E] :
    HasPoincareInequality G E ↔
      ∃ (p γ : ℝ), 0 < p ∧ 0 < γ ∧ ∀ (i : ℕ) (φ : V i → E),
        (Fintype.card (V i) : ℝ)⁻¹ ^ 2 * ∑ u : V i, ∑ v : V i, ‖φ u - φ v‖ ^ p ≤
          γ * (Fintype.card (V i) : ℝ)⁻¹ *
            ∑ u : V i, ∑ v ∈ (G i).neighborFinset u, ‖φ u - φ v‖ ^ p := by rfl

/-- The Mendel--Naor Poincaré inequality is preserved under continuous linear equivalences. -/
theorem HasPoincareInequality.of_continuousLinearEquiv {V : ℕ → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : HasPoincareInequality G F) (e : E ≃L[ℝ] F) : HasPoincareInequality G E := by
  obtain ⟨p, γ, hp, hγ, hineq⟩ := hF
  set C₁ : ℝ := ‖(e : E →L[ℝ] F)‖ + 1
  set C₂ : ℝ := ‖(e.symm : F →L[ℝ] E)‖ + 1
  have hC₁ : 0 < C₁ := by linarith [norm_nonneg (e : E →L[ℝ] F)]
  have hC₂ : 0 < C₂ := by linarith [norm_nonneg (e.symm : F →L[ℝ] E)]
  have hC₁p : 0 < C₁ ^ p := Real.rpow_pos_of_pos hC₁ p
  have hC₂p : 0 < C₂ ^ p := Real.rpow_pos_of_pos hC₂ p
  refine ⟨p, γ * (C₁ * C₂) ^ p, hp, mul_pos hγ (Real.rpow_pos_of_pos (mul_pos hC₁ hC₂) p),
    fun i φ ↦ ?_⟩
  have hlow (x y : V i) : ‖φ x - φ y‖ ^ p ≤ C₂ ^ p * ‖e (φ x) - e (φ y)‖ ^ p := by
    have h1 : ‖φ x - φ y‖ ≤ C₂ * ‖e (φ x) - e (φ y)‖ := by
      have h2 : ‖e.symm (e (φ x - φ y))‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖e (φ x - φ y)‖ :=
        e.symm.toContinuousLinearMap.le_opNorm (e (φ x - φ y))
      rw [e.symm_apply_apply, map_sub] at h2
      nlinarith [norm_nonneg (e (φ x) - e (φ y))]
    calc ‖φ x - φ y‖ ^ p ≤ (C₂ * ‖e (φ x) - e (φ y)‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
      _ = C₂ ^ p * ‖e (φ x) - e (φ y)‖ ^ p := Real.mul_rpow hC₂.le (norm_nonneg _)
  have hhigh (x y : V i) : ‖e (φ x) - e (φ y)‖ ^ p ≤ C₁ ^ p * ‖φ x - φ y‖ ^ p := by
    have h1 : ‖e (φ x) - e (φ y)‖ ≤ C₁ * ‖φ x - φ y‖ := by
      have h2 : ‖e (φ x - φ y)‖ ≤ ‖(e : E →L[ℝ] F)‖ * ‖φ x - φ y‖ :=
        e.toContinuousLinearMap.le_opNorm (φ x - φ y)
      rw [map_sub] at h2
      nlinarith [norm_nonneg (φ x - φ y)]
    calc ‖e (φ x) - e (φ y)‖ ^ p ≤ (C₁ * ‖φ x - φ y‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
      _ = C₁ ^ p * ‖φ x - φ y‖ ^ p := Real.mul_rpow hC₁.le (norm_nonneg _)
  have hsumL :
      ∑ u : V i, ∑ v : V i, ‖φ u - φ v‖ ^ p ≤
        C₂ ^ p * ∑ u : V i, ∑ v : V i, ‖e (φ u) - e (φ v)‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ ↦ hlow u v
  have hsumR :
      ∑ u : V i, ∑ v ∈ (G i).neighborFinset u, ‖e (φ u) - e (φ v)‖ ^ p ≤
        C₁ ^ p * ∑ u : V i, ∑ v ∈ (G i).neighborFinset u, ‖φ u - φ v‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ ↦ hhigh u v
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card (V i) : ℝ)⁻¹ := by positivity
  have hF_applied := hineq i (e ∘ φ)
  have hmul : (C₁ * C₂) ^ p = C₁ ^ p * C₂ ^ p := Real.mul_rpow hC₁.le hC₂.le
  calc (Fintype.card (V i) : ℝ)⁻¹ ^ 2 * ∑ u : V i, ∑ v : V i, ‖φ u - φ v‖ ^ p
      ≤ (Fintype.card (V i) : ℝ)⁻¹ ^ 2 *
          (C₂ ^ p * ∑ u : V i, ∑ v : V i, ‖e (φ u) - e (φ v)‖ ^ p) :=
        mul_le_mul_of_nonneg_left hsumL (sq_nonneg _)
    _ = C₂ ^ p * ((Fintype.card (V i) : ℝ)⁻¹ ^ 2 *
          ∑ u : V i, ∑ v : V i, ‖e (φ u) - e (φ v)‖ ^ p) := by ring
    _ ≤ C₂ ^ p * (γ * (Fintype.card (V i) : ℝ)⁻¹ *
          ∑ u : V i, ∑ v ∈ (G i).neighborFinset u, ‖e (φ u) - e (φ v)‖ ^ p) :=
        mul_le_mul_of_nonneg_left hF_applied hC₂p.le
    _ ≤ C₂ ^ p * (γ * (Fintype.card (V i) : ℝ)⁻¹ *
          (C₁ ^ p * ∑ u : V i, ∑ v ∈ (G i).neighborFinset u, ‖φ u - φ v‖ ^ p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsumR (mul_nonneg hγ.le hcard_nn)) hC₂p.le
    _ = γ * (C₁ * C₂) ^ p * (Fintype.card (V i) : ℝ)⁻¹ *
          ∑ u : V i, ∑ v ∈ (G i).neighborFinset u, ‖φ u - φ v‖ ^ p := by
        rw [hmul]; ring

/-- A sequence of finite simple graphs `(V i, G i)` is a *super-expander family* (with respect to
universe `u`) if the vertex degrees are uniformly bounded, `|V i| → ∞`, and the family satisfies a
Mendel--Naor Poincaré inequality for every complete super-reflexive real Banach space `E : Type u`.
-/
def IsSuperExpanderFamily {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] : Prop :=
  (∃ D : ℕ, ∀ (i : ℕ) (v : V i), (G i).degree v ≤ D) ∧
    Tendsto (fun i ↦ Fintype.card (V i)) atTop atTop ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      NormedSpace.IsSuperReflexive E → HasPoincareInequality G E

theorem isSuperExpanderFamily_def {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] :
    IsSuperExpanderFamily.{u} G =
      ((∃ D : ℕ, ∀ (i : ℕ) (v : V i), (G i).degree v ≤ D) ∧
        Tendsto (fun i ↦ Fintype.card (V i)) atTop atTop ∧
        ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
          NormedSpace.IsSuperReflexive E → HasPoincareInequality G E) := by rfl

@[simp, grind =]
theorem isSuperExpanderFamily_iff {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] :
    IsSuperExpanderFamily.{u} G ↔
      (∃ D : ℕ, ∀ (i : ℕ) (v : V i), (G i).degree v ≤ D) ∧
        Tendsto (fun i ↦ Fintype.card (V i)) atTop atTop ∧
        ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
          NormedSpace.IsSuperReflexive E → HasPoincareInequality G E := by rfl

/-- Super-expansion across all complete super-reflexive spaces in universe `u` is equivalent to
uniformly bounded degree, `|V i| → ∞`, and a Poincaré inequality for all complete uniformly convex
spaces in universe `u`. -/
theorem isSuperExpanderFamily_iff_uniformConvex {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] :
    IsSuperExpanderFamily.{u} G ↔
      (∃ D : ℕ, ∀ (i : ℕ) (v : V i), (G i).degree v ≤ D) ∧
        Tendsto (fun i ↦ Fintype.card (V i)) atTop atTop ∧
        ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
          [CompleteSpace E] [UniformConvexSpace E], HasPoincareInequality G E := by
  refine ⟨fun ⟨hdeg, hcard, hSR⟩ ↦
      ⟨hdeg, hcard, fun E _ _ _ _ ↦ hSR E (NormedSpace.isSuperReflexive_of_uniformConvexSpace E)⟩,
    fun ⟨hdeg, hcard, hUC⟩ ↦ ⟨hdeg, hcard, fun E _ _ _ hSR ↦ ?_⟩⟩
  obtain ⟨N, _, _, _, ⟨e⟩⟩ := (NormedSpace.isSuperReflexive_iff E).mp hSR
  have : CompleteSpace N :=
    (UniformEquiv.mk e.toEquiv e.toContinuousLinearMap.uniformContinuous
      e.symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mp ‹_›
  exact (hUC N).of_continuousLinearEquiv e

end PoincareAndSuperExpander

/-! ### 2. Finite Quotient Cayley Graphs and Lafforgue's Criterion -/

section QuotientCayleyGraph

/-- The undirected Cayley graph on the quotient group `Γ ⧸ N` generated by the image of a finite
subset `S : Finset Γ` under left multiplication. -/
def quotientCayleyGraph {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal] (S : Finset Γ) :
    SimpleGraph (Γ ⧸ N) where
  Adj x y := x ≠ y ∧ ∃ s ∈ S, (s : Γ ⧸ N) * x = y ∨ (s : Γ ⧸ N) * y = x
  symm := ⟨fun _ _ ⟨hne, s, hs, h⟩ ↦ ⟨hne.symm, s, hs, h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

theorem quotientCayleyGraph_def {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal] (S : Finset Γ) :
    quotientCayleyGraph N S =
      { Adj := fun x y ↦ x ≠ y ∧ ∃ s ∈ S, (s : Γ ⧸ N) * x = y ∨ (s : Γ ⧸ N) * y = x
        symm := ⟨fun _ _ ⟨hne, s, hs, h⟩ ↦ ⟨hne.symm, s, hs, h.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ } := by rfl

@[simp, grind =]
theorem quotientCayleyGraph_adj {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal] (S : Finset Γ)
    (x y : Γ ⧸ N) :
    (quotientCayleyGraph N S).Adj x y ↔
      x ≠ y ∧ ∃ s ∈ S, (s : Γ ⧸ N) * x = y ∨ (s : Γ ⧸ N) * y = x := by rfl

/-- When `S` is symmetric (`∀ s ∈ S, s⁻¹ ∈ S`), adjacency in `quotientCayleyGraph N S` simplifies
to `x ≠ y ∧ ∃ s ∈ S, (s : Γ ⧸ N) * x = y`. -/
theorem quotientCayleyGraph_adj_of_symm {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]
    {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (x y : Γ ⧸ N) :
    (quotientCayleyGraph N S).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, (s : Γ ⧸ N) * x = y := by
  simp only [quotientCayleyGraph_adj, and_congr_right_iff]
  intro _
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, Or.inl h⟩⟩
  rcases h with h | h
  · exact ⟨s, hs, h⟩
  · refine ⟨s⁻¹, hS s hs, ?_⟩
    have hinv : ((s⁻¹ : Γ) : Γ ⧸ N) = (s : Γ ⧸ N)⁻¹ :=
      map_inv (QuotientGroup.mk' N) s
    rw [hinv, ← h, inv_mul_cancel_left]

/-- Every vertex in `quotientCayleyGraph N S` has degree at most `2 * S.card`. -/
theorem degree_quotientCayleyGraph_le {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]
    [Fintype (Γ ⧸ N)] (S : Finset Γ) [DecidableRel (quotientCayleyGraph N S).Adj]
    (x : Γ ⧸ N) : (quotientCayleyGraph N S).degree x ≤ 2 * S.card := by
  classical
  have hsub : (quotientCayleyGraph N S).neighborFinset x ⊆
      S.image (fun s : Γ ↦ (s : Γ ⧸ N) * x) ∪ S.image (fun s : Γ ↦ (s : Γ ⧸ N)⁻¹ * x) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, quotientCayleyGraph_adj] at hy
    obtain ⟨_, s, hs, h | h⟩ := hy
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, ?_⟩)
      rw [← h, inv_mul_cancel_left]
  calc (quotientCayleyGraph N S).degree x
      = ((quotientCayleyGraph N S).neighborFinset x).card := rfl
    _ ≤ (S.image (fun s : Γ ↦ (s : Γ ⧸ N) * x) ∪ S.image (fun s : Γ ↦ (s : Γ ⧸ N)⁻¹ * x)).card :=
        Finset.card_le_card hsub
    _ ≤ (S.image (fun s : Γ ↦ (s : Γ ⧸ N) * x)).card +
          (S.image (fun s : Γ ↦ (s : Γ ⧸ N)⁻¹ * x)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * S.card := by omega

/-- When `S` is symmetric, every vertex in `quotientCayleyGraph N S` has degree at most `S.card`.
-/
theorem degree_quotientCayleyGraph_le_of_symm {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]
    [Fintype (Γ ⧸ N)] {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    [DecidableRel (quotientCayleyGraph N S).Adj] (x : Γ ⧸ N) :
    (quotientCayleyGraph N S).degree x ≤ S.card := by
  classical
  have hsub : (quotientCayleyGraph N S).neighborFinset x ⊆
      S.image (fun s : Γ ↦ (s : Γ ⧸ N) * x) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, quotientCayleyGraph_adj_of_symm N hS] at hy
    obtain ⟨_, s, hs, h⟩ := hy
    exact Finset.mem_image.mpr ⟨s, hs, h⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-! #### Lafforgue's Quotient Cayley Graph Criterion -/

section Lafforgue

private lemma quotientShift_memℓp {Γ : Type*} [Group Γ] {N : ℕ → Subgroup Γ}
    [∀ i, (N i).Normal] {E : Type*} [NormedAddCommGroup E]
    (g : Γ) (f : lp (fun _ : (i : ℕ) × (Γ ⧸ N i) ↦ E) 2) :
    Memℓp (fun p : (i : ℕ) × (Γ ⧸ N i) ↦ f ⟨p.1, (g : Γ ⧸ N p.1)⁻¹ * p.2⟩) 2 := by
  have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let e : ((i : ℕ) × (Γ ⧸ N i)) ≃ ((i : ℕ) × (Γ ⧸ N i)) :=
    { toFun := fun p ↦ ⟨p.1, (g : Γ ⧸ N p.1)⁻¹ * p.2⟩
      invFun := fun p ↦ ⟨p.1, (g : Γ ⧸ N p.1) * p.2⟩
      left_inv := fun ⟨i, x⟩ ↦ Sigma.ext rfl (by simp)
      right_inv := fun ⟨i, x⟩ ↦ Sigma.ext rfl (by simp) }
  exact (memℓp_gen_iff hp0).mpr (e.summable_iff.mpr ((memℓp_gen_iff hp0).mp f.2))

private lemma quotientShift_norm_eq {Γ : Type*} [Group Γ] {N : ℕ → Subgroup Γ}
    [∀ i, (N i).Normal] {E : Type*} [NormedAddCommGroup E]
    (g : Γ) (f : lp (fun _ : (i : ℕ) × (Γ ⧸ N i) ↦ E) 2) :
    ‖(⟨fun p ↦ f ⟨p.1, (g : Γ ⧸ N p.1)⁻¹ * p.2⟩, quotientShift_memℓp g f⟩ :
      lp (fun _ : (i : ℕ) × (Γ ⧸ N i) ↦ E) 2)‖ = ‖f‖ := by
  have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let e : ((i : ℕ) × (Γ ⧸ N i)) ≃ ((i : ℕ) × (Γ ⧸ N i)) :=
    { toFun := fun p ↦ ⟨p.1, (g : Γ ⧸ N p.1)⁻¹ * p.2⟩
      invFun := fun p ↦ ⟨p.1, (g : Γ ⧸ N p.1) * p.2⟩
      left_inv := fun ⟨i, x⟩ ↦ Sigma.ext rfl (by simp)
      right_inv := fun ⟨i, x⟩ ↦ Sigma.ext rfl (by simp) }
  rw [lp.norm_eq_tsum_rpow hp0, lp.norm_eq_tsum_rpow hp0]
  congr 1
  exact e.tsum_eq (fun p ↦ ‖f p‖ ^ (2 : ℝ≥0∞).toReal)

private noncomputable def quotientRegularRep {Γ : Type*} [Group Γ] (N : ℕ → Subgroup Γ)
    [∀ i, (N i).Normal] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Γ →* (lp (fun _ : (i : ℕ) × (Γ ⧸ N i) ↦ E) 2 ≃ₗᵢ[ℝ]
      lp (fun _ : (i : ℕ) × (Γ ⧸ N i) ↦ E) 2) where
  toFun g :=
    { toFun := fun f ↦ ⟨fun p ↦ f ⟨p.1, (g : Γ ⧸ N p.1)⁻¹ * p.2⟩, quotientShift_memℓp g f⟩
      invFun := fun f ↦ ⟨fun p ↦ f ⟨p.1, (g : Γ ⧸ N p.1) * p.2⟩, by
        change Memℓp _ 2
        simpa only [QuotientGroup.mk_inv, inv_inv] using quotientShift_memℓp g⁻¹ f⟩
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl
      left_inv := fun f ↦ by ext p; simp
      right_inv := fun f ↦ by ext p; simp
      norm_map' := quotientShift_norm_eq g }
  map_one' := by ext f p; simp
  map_mul' g h := by
    ext f p
    change f ⟨p.1, ((g * h : Γ) : Γ ⧸ N p.1)⁻¹ * p.2⟩ =
      f ⟨p.1, (h : Γ ⧸ N p.1)⁻¹ * ((g : Γ ⧸ N p.1)⁻¹ * p.2)⟩
    rw [QuotientGroup.mk_mul, mul_inv_rev, mul_assoc]

private lemma norm_sq_fiber_embed {Γ : Type*} [Group Γ] {N : ℕ → Subgroup Γ}
    [∀ i, Fintype (Γ ⧸ N i)] {E : Type*} [NormedAddCommGroup E] (i : ℕ) (ψ : (Γ ⧸ N i) → E) :
    let vFun : (j : ℕ) × (Γ ⧸ N j) → E := fun p ↦ if h : p.1 = i then ψ (h ▸ p.2) else 0
    have hmem : Memℓp vFun 2 := by
      classical
      have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      refine (memℓp_gen_iff hp0).mpr (summable_of_ne_finset_zero
        (s := Finset.univ.image (fun x : Γ ⧸ N i ↦ (⟨i, x⟩ : (j : ℕ) × (Γ ⧸ N j)))) ?_)
      intro p hp
      have hne : p.1 ≠ i := fun heq ↦ hp (Finset.mem_image.mpr ⟨heq ▸ p.2, Finset.mem_univ _, by
        cases p; subst heq; rfl⟩)
      simp [vFun, hne]
    ‖(⟨vFun, hmem⟩ : lp (fun _ : (j : ℕ) × (Γ ⧸ N j) ↦ E) 2)‖ ^ 2 =
      ∑ x : Γ ⧸ N i, ‖ψ x‖ ^ 2 := by
  classical
  intro vFun hmem
  have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hhas : HasSum (fun p ↦ ‖(⟨vFun, hmem⟩ : lp (fun _ : (j : ℕ) × (Γ ⧸ N j) ↦ E) 2) p‖ ^ 2)
      (‖(⟨vFun, hmem⟩ : lp (fun _ : (j : ℕ) × (Γ ⧸ N j) ↦ E) 2)‖ ^ 2) := by
    simpa only [h2eq, Real.rpow_two] using
      lp.hasSum_norm hp0 (⟨vFun, hmem⟩ : lp (fun _ : (j : ℕ) × (Γ ⧸ N j) ↦ E) 2)
  let emb : (Γ ⧸ N i) ↪ ((j : ℕ) × (Γ ⧸ N j)) :=
    ⟨fun x ↦ ⟨i, x⟩, fun _ _ h ↦ by simpa using h⟩
  have hfin : HasSum (fun p ↦ ‖(⟨vFun, hmem⟩ : lp (fun _ : (j : ℕ) × (Γ ⧸ N j) ↦ E) 2) p‖ ^ 2)
      (∑ x : Γ ⧸ N i, ‖ψ x‖ ^ 2) := by
    have h0 : HasSum (fun p ↦ ‖vFun p‖ ^ 2) (∑ p ∈ Finset.univ.map emb, ‖vFun p‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun p hp ↦ by
        have hne : p.1 ≠ i := fun heq ↦ hp (Finset.mem_map.mpr ⟨heq ▸ p.2, Finset.mem_univ _, by
          cases p; subst heq; rfl⟩)
        simp [vFun, hne]
    rw [Finset.sum_map] at h0
    have hsum_eq : ∑ x : Γ ⧸ N i, ‖vFun (emb x)‖ ^ 2 = ∑ x : Γ ⧸ N i, ‖ψ x‖ ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ congrArg (fun z : E ↦ ‖z‖ ^ 2) (dite_eq_left rfl)
    rwa [hsum_eq] at h0
  exact hhas.unique hfin

private lemma exists_word_bound_on_finset {Γ : Type*} [Group Γ] {S : Finset Γ}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set Γ) = ⊤)
    (F : Finset Γ) :
    ∃ L : ℕ, ∀ g ∈ F, ∃ l : List Γ, l.length ≤ L ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g := by
  classical
  have hword : ∀ g : Γ, ∃ l : List Γ, (∀ s ∈ l, s ∈ S) ∧ l.prod = g := fun g ↦ by
    have hg : g ∈ Subgroup.closure (S : Set Γ) := hS_gen ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction (p := fun x _ ↦ ∃ l : List Γ, (∀ s ∈ l, s ∈ S) ∧ l.prod = x)
      (fun s hs ↦ ⟨[s], by simpa using hs, by simp⟩)
      ⟨[], by simp, rfl⟩
      (fun _ _ _ _ ⟨l₁, hl₁, hp₁⟩ ⟨l₂, hl₂, hp₂⟩ ↦
        ⟨l₁ ++ l₂, fun s hs ↦ (List.mem_append.mp hs).elim (hl₁ s) (hl₂ s),
          by rw [List.prod_append, hp₁, hp₂]⟩)
      (fun _ _ ⟨l, hl, hp⟩ ↦ ⟨(l.map (·⁻¹)).reverse, fun s hs ↦ by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
          exact hS_symm t (hl t ht),
        by rw [← List.prod_inv_reverse, hp]⟩) hg
  choose w hw_mem hw_prod using hword
  exact ⟨F.sup fun g ↦ (w g).length, fun g hg ↦
    ⟨w g, Finset.le_sup (f := fun x ↦ (w x).length) hg, hw_mem g, hw_prod g⟩⟩

private lemma norm_sub_list_prod_le {Γ E : Type*} [Group Γ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (v : E) :
    ∀ l : List Γ, ‖π l.prod v - v‖ ≤ (l.map fun s ↦ ‖π s v - v‖).sum
  | [] => by simp
  | s :: t => by
    simp only [List.prod_cons, List.map_cons, List.sum_cons, map_mul]
    have h1 : ‖(π s) ((π t.prod) v) - (π s) v‖ = ‖(π t.prod) v - v‖ := by
      rw [← map_sub, (π s).norm_map]
    have htri : ‖(π s) ((π t.prod) v) - v‖ ≤
        ‖(π s) ((π t.prod) v) - (π s) v‖ + ‖(π s) v - v‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le ((π s) ((π t.prod) v) - (π s) v) ((π s) v - v)
    have ih := norm_sub_list_prod_le π v t
    change ‖(π s) ((π t.prod) v) - v‖ ≤ _
    linarith

private lemma norm_sub_sq_sum_le_mul_sum_sq {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    (f : α → E) :
    ∑ u : α, ∑ v : α, ‖f u - f v‖ ^ 2 ≤ 4 * (Fintype.card α : ℝ) * ∑ u : α, ‖f u‖ ^ 2 := by
  have hterm (u v : α) : ‖f u - f v‖ ^ 2 ≤ 2 * ‖f u‖ ^ 2 + 2 * ‖f v‖ ^ 2 := by
    have h1 : ‖f u - f v‖ ≤ ‖f u‖ + ‖f v‖ := norm_sub_le (f u) (f v)
    have h2 : 0 ≤ (‖f u‖ - ‖f v‖) ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (f u - f v), norm_nonneg (f u), norm_nonneg (f v)]
  calc ∑ u : α, ∑ v : α, ‖f u - f v‖ ^ 2
      ≤ ∑ u : α, ∑ v : α, (2 * ‖f u‖ ^ 2 + 2 * ‖f v‖ ^ 2) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm u v
    _ = ∑ u : α, (∑ _v : α, 2 * ‖f u‖ ^ 2 + ∑ v : α, 2 * ‖f v‖ ^ 2) :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_add_distrib
    _ = (∑ u : α, (Fintype.card α : ℝ) * (2 * ‖f u‖ ^ 2)) +
          (Fintype.card α : ℝ) * ∑ v : α, 2 * ‖f v‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        exact Finset.sum_congr rfl fun u _ ↦ by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 4 * (Fintype.card α : ℝ) * ∑ u : α, ‖f u‖ ^ 2 := by
        have h1 : ∑ u : α, (Fintype.card α : ℝ) * (2 * ‖f u‖ ^ 2) =
            (Fintype.card α : ℝ) * (2 * ∑ u : α, ‖f u‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
        have h2 : ∑ v : α, 2 * ‖f v‖ ^ 2 = 2 * ∑ v : α, ‖f v‖ ^ 2 := by rw [← Finset.mul_sum]
        rw [h1, h2]; ring

/-- **Banach property `(T)` implies a Poincaré inequality on finite quotient Cayley graphs.** If
a discrete finitely generated group `Γ` with finite generating set `S` has Banach property `(T)`
with respect to `E' = ℓ²(⨆ i, Γ ⧸ N i; E)`, then the family of quotient Cayley graphs
`quotientCayleyGraph (N i) S` satisfies a Mendel--Naor Poincaré inequality with respect to `E`
(with exponent `p = 2`). -/
theorem hasPoincareInequality_quotientCayleyGraph_of_hasBanachPropertyT
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {S : Finset Γ} (hS_gen : Subgroup.closure (S : Set Γ) = ⊤)
    (N : ℕ → Subgroup Γ) [∀ i, (N i).Normal] [∀ i, Fintype (Γ ⧸ N i)]
    [∀ i, DecidableRel (quotientCayleyGraph (N i) S).Adj]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : HasBanachPropertyT Γ (lp (fun _ : (i : ℕ) × (Γ ⧸ N i) ↦ E) 2)) :
    HasPoincareInequality (fun i ↦ quotientCayleyGraph (N i) S) E := by
  classical
  let S' : Finset Γ := S ∪ S.image (·⁻¹)
  have hS'_symm : ∀ s ∈ S', s⁻¹ ∈ S' := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      rw [inv_inv]
      exact Finset.mem_union_left _ hr
  have hS'_gen : Subgroup.closure (S' : Set Γ) = ⊤ :=
    eq_top_iff.mpr (hS_gen ▸ Subgroup.closure_mono (by
      intro s hs; exact Finset.mem_coe.mpr (Finset.mem_union_left _ hs)))
  let π := quotientRegularRep N E
  have hNoAIV := (hasBanachPropertyT_iff Γ _).mp hT π (IsStronglyContinuous.of_discreteTopology π)
  rw [hasAlmostInvariantVectors_iff] at hNoAIV; push Not at hNoAIV
  obtain ⟨K, hK_comp, ε, hε_pos, hK_gap⟩ := hNoAIV
  have hK_fin : K.Finite := hK_comp.finite_of_discrete
  obtain ⟨L, hL⟩ := exists_word_bound_on_finset hS'_symm hS'_gen hK_fin.toFinset
  let M : ℝ := (L : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let γ : ℝ := 4 * (2 * M / ε) ^ 2 * ((S'.card : ℝ) + 1)
  have hγ_pos : 0 < γ := by positivity
  refine ⟨2, γ, by norm_num, hγ_pos, fun i φ ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (Γ ⧸ N i) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- Center `φ` by subtracting its mean `m`.
  let m : E := (Fintype.card (Γ ⧸ N i) : ℝ)⁻¹ • ∑ x : Γ ⧸ N i, φ x
  let ψ : (Γ ⧸ N i) → E := fun x ↦ φ x - m
  have hψ_diff (u v : Γ ⧸ N i) : φ u - φ v = ψ u - ψ v := by simp [ψ]
  have hψ_sum : ∑ x : Γ ⧸ N i, ψ x = 0 := by
    simp only [ψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, m, smul_smul, mul_inv_cancel₀ hcard_pos.ne', one_smul, sub_self]
  -- Embed `ψ` into the `i`-th fiber of `ℓ²(⨆ j, Γ ⧸ N j; E)`.
  let vFun : (j : ℕ) × (Γ ⧸ N j) → E := fun p ↦ if h : p.1 = i then ψ (h ▸ p.2) else 0
  have hv_mem : Memℓp vFun 2 := by
    have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine (memℓp_gen_iff hp0).mpr (summable_of_ne_finset_zero
      (s := Finset.univ.image (fun x : Γ ⧸ N i ↦ (⟨i, x⟩ : (j : ℕ) × (Γ ⧸ N j)))) ?_)
    intro p hp
    have hne : p.1 ≠ i := fun heq ↦ hp (Finset.mem_image.mpr ⟨heq ▸ p.2, Finset.mem_univ _, by
      cases p; subst heq; rfl⟩)
    simp [vFun, hne]
  let v : lp (fun _ : (j : ℕ) × (Γ ⧸ N j) ↦ E) 2 := ⟨vFun, hv_mem⟩
  have hv_sq : ‖v‖ ^ 2 = ∑ x : Γ ⧸ N i, ‖ψ x‖ ^ 2 := norm_sq_fiber_embed i ψ
  -- Bound the quotient norm `‖[v]‖` from below by `‖v‖ / 2`.
  let q : (lp (fun _ : (j : ℕ) × (Γ ⧸ N j) ↦ E) 2) ⧸ NormedSpace.invariantSubmodule π :=
    Submodule.Quotient.mk v
  have hv_le_two_q : ‖v‖ ≤ 2 * ‖q‖ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨u, hu_eq, hu_norm⟩ := Submodule.Quotient.norm_mk_lt q (half_pos hδ)
    have hwu : v - u ∈ NormedSpace.invariantSubmodule π :=
      (Submodule.Quotient.eq _).mp hu_eq.symm
    let w := v - u
    have hw_const : ∀ x : Γ ⧸ N i, w ⟨i, x⟩ = w ⟨i, 1⟩ := fun x ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have hg : (π g w) ⟨i, (g : Γ ⧸ N i)⟩ = w ⟨i, (g : Γ ⧸ N i)⟩ :=
        congrArg (fun f : lp (fun _ : (j : ℕ) × (Γ ⧸ N j) ↦ E) 2 ↦ f ⟨i, (g : Γ ⧸ N i)⟩)
          ((NormedSpace.mem_invariantSubmodule_iff π).mp hwu g)
      change w ⟨i, (g : Γ ⧸ N i)⁻¹ * (g : Γ ⧸ N i)⟩ = w ⟨i, (g : Γ ⧸ N i)⟩ at hg
      rw [inv_mul_cancel] at hg
      exact hg.symm
    let c : E := w ⟨i, 1⟩
    have hu_fiber_sq : ∑ x : Γ ⧸ N i, ‖ψ x - c‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hhas : HasSum (fun p ↦ ‖u p‖ ^ 2) (‖u‖ ^ 2) := by
        simpa only [h2eq, Real.rpow_two] using lp.hasSum_norm hp0 u
      let emb : (Γ ⧸ N i) ↪ ((j : ℕ) × (Γ ⧸ N j)) :=
        ⟨fun x ↦ ⟨i, x⟩, fun _ _ h ↦ by simpa using h⟩
      have hsum_le : ∑ p ∈ Finset.univ.map emb, ‖u p‖ ^ 2 ≤ ‖u‖ ^ 2 :=
        hhas.summable.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _) |>.trans_eq hhas.tsum_eq
      rw [Finset.sum_map] at hsum_le
      refine (le_of_eq ?_).trans hsum_le
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hux : u ⟨i, x⟩ = ψ x - c := by
        have hcx : (v - u) ⟨i, x⟩ = c := hw_const x
        change v ⟨i, x⟩ - u ⟨i, x⟩ = c at hcx
        have hvx : v ⟨i, x⟩ = ψ x := by simp [v, vFun]
        rw [hvx] at hcx
        exact eq_sub_of_add_eq' (eq_add_of_sub_eq hcx).symm
      change ‖ψ x - c‖ ^ 2 = ‖u ⟨i, x⟩‖ ^ 2
      rw [hux]
    have hc_sq : (Fintype.card (Γ ⧸ N i) : ℝ) * ‖c‖ ^ 2 ≤ ∑ x : Γ ⧸ N i, ‖ψ x - c‖ ^ 2 := by
      have hsum_c : ∑ x : Γ ⧸ N i, (c - ψ x) = (Fintype.card (Γ ⧸ N i) : ℝ) • c := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
          hψ_sum, sub_zero]
      have hnorm_c : (Fintype.card (Γ ⧸ N i) : ℝ) * ‖c‖ ≤ ∑ x : Γ ⧸ N i, ‖ψ x - c‖ := by
        calc (Fintype.card (Γ ⧸ N i) : ℝ) * ‖c‖
            = ‖(Fintype.card (Γ ⧸ N i) : ℝ) • c‖ := by
              rw [norm_smul, Real.norm_of_nonneg hcard_pos.le]
          _ = ‖∑ x : Γ ⧸ N i, (c - ψ x)‖ := by rw [hsum_c]
          _ ≤ ∑ x : Γ ⧸ N i, ‖c - ψ x‖ := norm_sum_le _ _
          _ = ∑ x : Γ ⧸ N i, ‖ψ x - c‖ := Finset.sum_congr rfl fun x _ ↦ norm_sub_rev c (ψ x)
      have hcs : (∑ x : Γ ⧸ N i, ‖ψ x - c‖) ^ 2 ≤
          (Fintype.card (Γ ⧸ N i) : ℝ) * ∑ x : Γ ⧸ N i, ‖ψ x - c‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun _ : Γ ⧸ N i ↦ (1 : ℝ)) (g := fun x : Γ ⧸ N i ↦ ‖ψ x - c‖)
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          using h
      have hsq : ((Fintype.card (Γ ⧸ N i) : ℝ) * ‖c‖) ^ 2 ≤
          (Fintype.card (Γ ⧸ N i) : ℝ) * ∑ x : Γ ⧸ N i, ‖ψ x - c‖ ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hnorm_c 2).trans hcs
      nlinarith
    have hv_sq_le : ‖v‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
      rw [hv_sq]
      have hpt (x : Γ ⧸ N i) : ‖ψ x‖ ^ 2 ≤ 2 * ‖ψ x - c‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
        have h1 : ‖ψ x‖ ≤ ‖ψ x - c‖ + ‖c‖ := by
          simpa only [sub_add_cancel] using norm_add_le (ψ x - c) c
        nlinarith [sq_nonneg (‖ψ x - c‖ - ‖c‖), norm_nonneg (ψ x), norm_nonneg (ψ x - c),
          norm_nonneg c]
      calc ∑ x : Γ ⧸ N i, ‖ψ x‖ ^ 2
          ≤ ∑ x : Γ ⧸ N i, (2 * ‖ψ x - c‖ ^ 2 + 2 * ‖c‖ ^ 2) :=
            Finset.sum_le_sum fun x _ ↦ hpt x
        _ = 2 * ∑ x : Γ ⧸ N i, ‖ψ x - c‖ ^ 2 + 2 * ((Fintype.card (Γ ⧸ N i) : ℝ) * ‖c‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]; ring
        _ ≤ 4 * ∑ x : Γ ⧸ N i, ‖ψ x - c‖ ^ 2 := by linarith
        _ ≤ 4 * ‖u‖ ^ 2 := by linarith
    have hv_le_two_u : ‖v‖ ≤ 2 * ‖u‖ := by
      nlinarith [norm_nonneg v, norm_nonneg u, hv_sq_le]
    linarith
  -- Now relate `‖v‖^2` to the generator energy `∑ s ∈ S', ‖π s v - v‖^2`.
  have hgen_bound : ‖v‖ ^ 2 ≤ (2 * M / ε) ^ 2 * ∑ s ∈ S', ‖π s v - v‖ ^ 2 := by
    rcases (norm_nonneg q).eq_or_lt with hq0 | hq_pos
    · have hv0 : ‖v‖ = 0 := le_antisymm (by linarith [hv_le_two_q]) (norm_nonneg v)
      rw [hv0, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · obtain ⟨g, hgK, hg_ge⟩ := hK_gap (‖q‖⁻¹ • q) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne'])
      have hq_step : ε * ‖q‖ ≤ ‖π g v - v‖ := by
        have h1 : quotientRep π g (‖q‖⁻¹ • q) - ‖q‖⁻¹ • q =
            ‖q‖⁻¹ • Submodule.Quotient.mk (π g v - v) := by
          simp only [q, map_smul, smul_sub, quotientRep_mk, Submodule.Quotient.mk_sub]
        rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le),
          le_inv_mul_iff₀ hq_pos, mul_comm] at hg_ge
        exact hg_ge.trans (Submodule.Quotient.norm_mk_le _ _)
      obtain ⟨l, hl_len, hl_mem, hl_prod⟩ := hL g (hK_fin.mem_toFinset.mpr hgK)
      have hlist_le : ‖π g v - v‖ ≤ (l.map fun s ↦ ‖π s v - v‖).sum := by
        rw [← hl_prod]; exact norm_sub_list_prod_le π v l
      have hmax_le : ∃ s₀ ∈ S', ‖π g v - v‖ ≤ (L : ℝ) * ‖π s₀ v - v‖ := by
        cases l with
        | nil =>
          simp only [List.map_nil, List.sum_nil] at hlist_le
          exfalso; linarith [mul_pos hε_pos hq_pos]
        | cons s₀ t =>
          have hex : ∃ s ∈ s₀ :: t, ∀ r ∈ s₀ :: t, ‖π r v - v‖ ≤ ‖π s v - v‖ := by
            let tFin : Finset Γ := (s₀ :: t).toFinset
            have htne : tFin.Nonempty := ⟨s₀, List.mem_toFinset.mpr List.mem_cons_self⟩
            obtain ⟨s, hs, hmax⟩ := tFin.exists_max_image (fun r ↦ ‖π r v - v‖) htne
            exact ⟨s, List.mem_toFinset.mp hs, fun r hr ↦ hmax r (List.mem_toFinset.mpr hr)⟩
          obtain ⟨s, hs_l, hmax⟩ := hex
          have hsum_le_len : ((s₀ :: t).map fun r ↦ ‖π r v - v‖).sum ≤
              ((s₀ :: t).length : ℝ) * ‖π s v - v‖ := by
            have hle_each : ∀ x ∈ (s₀ :: t).map (fun r ↦ ‖π r v - v‖), x ≤ ‖π s v - v‖ := by
              intro x hx
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
              exact hmax r hr
            have h1 := List.sum_le_length_nsmul ((s₀ :: t).map fun r ↦ ‖π r v - v‖)
              ‖π s v - v‖ hle_each
            simpa only [List.length_map, nsmul_eq_mul] using h1
          refine ⟨s, hl_mem s hs_l, hlist_le.trans (hsum_le_len.trans ?_)⟩
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl_len) (norm_nonneg _)
      obtain ⟨s₀, hs₀, hs₀_bound⟩ := hmax_le
      have hv_le : ‖v‖ ≤ (2 * M / ε) * ‖π s₀ v - v‖ := by
        have h1 : ε * ‖v‖ ≤ 2 * M * ‖π s₀ v - v‖ := by
          have hLM : (L : ℝ) ≤ M := by simp [M]
          have : (L : ℝ) * ‖π s₀ v - v‖ ≤ M * ‖π s₀ v - v‖ :=
            mul_le_mul_of_nonneg_right hLM (norm_nonneg _)
          nlinarith [hv_le_two_q, hq_step, hs₀_bound]
        rw [div_mul_eq_mul_div, le_div_iff₀ hε_pos]; linarith
      have hsq : ‖v‖ ^ 2 ≤ (2 * M / ε) ^ 2 * ‖π s₀ v - v‖ ^ 2 := by
        calc ‖v‖ ^ 2 ≤ ((2 * M / ε) * ‖π s₀ v - v‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg v) hv_le 2
          _ = (2 * M / ε) ^ 2 * ‖π s₀ v - v‖ ^ 2 := mul_pow _ _ 2
      exact hsq.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖π r v - v‖) hs₀) (sq_nonneg _))
  -- Evaluate `‖π s v - v‖^2` on the `i`-th fiber and relate it to edge energy.
  have hgen_energy (s : Γ) (hs : s ∈ S') :
      ‖π s v - v‖ ^ 2 ≤ ∑ u : Γ ⧸ N i, ∑ w ∈ (quotientCayleyGraph (N i) S).neighborFinset u,
        ‖φ u - φ w‖ ^ 2 := by
    have hdiff_eq : ‖π s v - v‖ ^ 2 = ∑ x : Γ ⧸ N i, ‖ψ ((s : Γ ⧸ N i)⁻¹ * x) - ψ x‖ ^ 2 := by
      let dFun : (j : ℕ) × (Γ ⧸ N j) → E :=
        fun p ↦ if h : p.1 = i then ψ ((s : Γ ⧸ N i)⁻¹ * (h ▸ p.2)) - ψ (h ▸ p.2) else 0
      have hd_mem : Memℓp dFun 2 := by
        have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        refine (memℓp_gen_iff hp0).mpr (summable_of_ne_finset_zero
          (s := Finset.univ.image (fun x : Γ ⧸ N i ↦ (⟨i, x⟩ : (j : ℕ) × (Γ ⧸ N j)))) ?_)
        intro p hp
        have hne : p.1 ≠ i := fun heq ↦ hp (Finset.mem_image.mpr ⟨heq ▸ p.2, Finset.mem_univ _, by
          cases p; subst heq; rfl⟩)
        simp [dFun, hne]
      have heq_lp : π s v - v = (⟨dFun, hd_mem⟩ : lp (fun _ : (j : ℕ) × (Γ ⧸ N j) ↦ E) 2) := by
        ext p
        by_cases hp : p.1 = i
        · cases p with
          | mk j x =>
            dsimp only at hp; subst hp
            change vFun ⟨j, (s : Γ ⧸ N j)⁻¹ * x⟩ - vFun ⟨j, x⟩ = dFun ⟨j, x⟩
            simp [vFun, dFun]
        · change vFun ⟨p.1, (s : Γ ⧸ N p.1)⁻¹ * p.2⟩ - vFun p = dFun p
          simp [vFun, dFun, hp]
      rw [heq_lp]
      exact norm_sq_fiber_embed (N := N) (E := E) i (fun x ↦ ψ ((s : Γ ⧸ N i)⁻¹ * x) - ψ x)
    rw [hdiff_eq]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    let w : Γ ⧸ N i := (s : Γ ⧸ N i)⁻¹ * u
    have hdiff_uw : ‖ψ w - ψ u‖ ^ 2 = ‖φ u - φ w‖ ^ 2 := by
      rw [← hψ_diff, norm_sub_rev]
    rw [hdiff_uw]
    by_cases huw : u = w
    · rw [huw, sub_self, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hadj : (quotientCayleyGraph (N i) S).Adj u w := by
        rw [quotientCayleyGraph_adj]
        refine ⟨huw, ?_⟩
        rcases Finset.mem_union.mp hs with hsS | hsInv
        · exact ⟨s, hsS, Or.inr (by simp [w])⟩
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hsInv
          have hinv : ((r⁻¹ : Γ) : Γ ⧸ N i) = (r : Γ ⧸ N i)⁻¹ :=
            map_inv (QuotientGroup.mk' (N i)) r
          exact ⟨r, hr, Or.inl (by simp [w, hinv])⟩
      exact Finset.single_le_sum (fun z _ ↦ sq_nonneg ‖φ u - φ z‖)
        ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
  have hsum_gen :
      ∑ s ∈ S', ‖π s v - v‖ ^ 2 ≤
        ((S'.card : ℝ) + 1) * ∑ u : Γ ⧸ N i, ∑ w ∈ (quotientCayleyGraph (N i) S).neighborFinset u,
          ‖φ u - φ w‖ ^ 2 := by
    calc ∑ s ∈ S', ‖π s v - v‖ ^ 2
        ≤ ∑ _s ∈ S', ∑ u : Γ ⧸ N i, ∑ w ∈ (quotientCayleyGraph (N i) S).neighborFinset u,
            ‖φ u - φ w‖ ^ 2 := Finset.sum_le_sum hgen_energy
      _ = (S'.card : ℝ) * ∑ u : Γ ⧸ N i, ∑ w ∈ (quotientCayleyGraph (N i) S).neighborFinset u,
            ‖φ u - φ w‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((S'.card : ℝ) + 1) * ∑ u : Γ ⧸ N i, ∑ w ∈ (quotientCayleyGraph (N i) S).neighborFinset u,
            ‖φ u - φ w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  -- Assemble the Poincaré inequality with exponent `2` and constant `γ`.
  have hdouble :
      ∑ u : Γ ⧸ N i, ∑ w : Γ ⧸ N i, ‖φ u - φ w‖ ^ (2 : ℝ) ≤
        4 * (Fintype.card (Γ ⧸ N i) : ℝ) * ‖v‖ ^ 2 := by
    simp_rw [Real.rpow_two, hψ_diff, hv_sq]
    exact norm_sub_sq_sum_le_mul_sum_sq ψ
  simp_rw [Real.rpow_two] at hdouble ⊢
  have hcard_ne : (Fintype.card (Γ ⧸ N i) : ℝ) ≠ 0 := hcard_pos.ne'
  calc (Fintype.card (Γ ⧸ N i) : ℝ)⁻¹ ^ 2 * ∑ u : Γ ⧸ N i, ∑ w : Γ ⧸ N i, ‖φ u - φ w‖ ^ 2
      ≤ (Fintype.card (Γ ⧸ N i) : ℝ)⁻¹ ^ 2 * (4 * (Fintype.card (Γ ⧸ N i) : ℝ) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdouble (sq_nonneg _)
    _ = 4 * (Fintype.card (Γ ⧸ N i) : ℝ)⁻¹ * ‖v‖ ^ 2 := by field_simp [hcard_ne]
    _ ≤ 4 * (Fintype.card (Γ ⧸ N i) : ℝ)⁻¹ *
          ((2 * M / ε) ^ 2 * ∑ s ∈ S', ‖π s v - v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hgen_bound (by positivity)
    _ ≤ 4 * (Fintype.card (Γ ⧸ N i) : ℝ)⁻¹ *
          ((2 * M / ε) ^ 2 * (((S'.card : ℝ) + 1) *
            ∑ u : Γ ⧸ N i, ∑ w ∈ (quotientCayleyGraph (N i) S).neighborFinset u,
              ‖φ u - φ w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_gen (sq_nonneg _)) (by positivity)
    _ = γ * (Fintype.card (Γ ⧸ N i) : ℝ)⁻¹ *
          ∑ u : Γ ⧸ N i, ∑ w ∈ (quotientCayleyGraph (N i) S).neighborFinset u,
            ‖φ u - φ w‖ ^ 2 := by simp only [γ]; ring

/-- Uniformly convex corollary of quotient Cayley graph Poincaré inequality: if a discrete
finitely generated group `Γ` has Banach property `(T)` for all complete uniformly convex spaces in
universe `max u v`, then for every complete uniformly convex space `E : Type u` and sequence of
finite-index normal subgroups `N i` of `Γ : Type v`, the quotient Cayley graphs satisfy a
Mendel--Naor Poincaré inequality with respect to `E`. -/
theorem hasPoincareInequality_quotientCayleyGraph_of_uniformConvex
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {S : Finset Γ} (hS_gen : Subgroup.closure (S : Set Γ) = ⊤)
    (N : ℕ → Subgroup Γ) [∀ i, (N i).Normal] [∀ i, Fintype (Γ ⧸ N i)]
    [∀ i, DecidableRel (quotientCayleyGraph (N i) S).Adj]
    (hT : ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] [UniformConvexSpace F], HasBanachPropertyT Γ F)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [UniformConvexSpace E] :
    HasPoincareInequality (fun i ↦ quotientCayleyGraph (N i) S) E := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hUC_lp : UniformConvexSpace (lp (fun _ : (i : ℕ) × (Γ ⧸ N i) ↦ E) 2) :=
    NormedSpace.uniformConvexSpace_lp_two_of_hasModulusOfConvexityLowerBound
      (fun ε hε _ ↦ (TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos E).mp ‹_› ε hε)
      (fun _ ↦ NormedSpace.hasModulusOfConvexityLowerBound_modulusOfConvexity E)
  exact hasPoincareInequality_quotientCayleyGraph_of_hasBanachPropertyT hS_gen N
    (hT (lp (fun _ : (i : ℕ) × (Γ ⧸ N i) ↦ E) 2))

/-- **Super-expander family from Banach property `(T)`.** If a discrete finitely generated group
`Γ : Type v` with finite generating set `S` has Banach property `(T)` for all complete uniformly
convex spaces in universe `max u v`, and `N : ℕ → Subgroup Γ` is a sequence of finite-index normal
subgroups with `|Γ ⧸ N i| → ∞`, then the quotient Cayley graphs `quotientCayleyGraph (N i) S` form
a super-expander family in universe `u`. -/
theorem isSuperExpanderFamily_quotientCayleyGraph_of_hasBanachPropertyT
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {S : Finset Γ} (hS_gen : Subgroup.closure (S : Set Γ) = ⊤)
    (N : ℕ → Subgroup Γ) [∀ i, (N i).Normal] [∀ i, Fintype (Γ ⧸ N i)]
    [∀ i, DecidableRel (quotientCayleyGraph (N i) S).Adj]
    (hcard : Tendsto (fun i ↦ Fintype.card (Γ ⧸ N i)) atTop atTop)
    (hT : ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] [UniformConvexSpace F], HasBanachPropertyT Γ F) :
    IsSuperExpanderFamily.{u} (fun i ↦ quotientCayleyGraph (N i) S) :=
  (isSuperExpanderFamily_iff_uniformConvex _).mpr
    ⟨⟨2 * S.card, fun i v ↦ degree_quotientCayleyGraph_le (N i) S v⟩,
      hcard, fun _ _ _ _ _ ↦
        hasPoincareInequality_quotientCayleyGraph_of_uniformConvex hS_gen N hT⟩

end Lafforgue

end QuotientCayleyGraph

/-! ### 3. Warped Cone Pseudometric, Maximality, and Bi-Lipschitz Equivalence -/

section WarpedCone

/-- Single-step cost at scale `t` along a finite generating set `S` for the warped cone:
`min (t * dist a b) 1` when `b = s • a` for some `s ∈ S`, and `t * dist a b` otherwise. -/
noncomputable def warpedConeStepCost {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) (t : ℝ) (a b : M) : ℝ :=
  by classical exact if ∃ s ∈ S, s • a = b then min (t * dist a b) 1 else t * dist a b

theorem warpedConeStepCost_def {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) (t : ℝ) (a b : M) :
    warpedConeStepCost S t a b =
      (by classical exact if ∃ s ∈ S, s • a = b then min (t * dist a b) 1 else t * dist a b) := by
  rfl

private lemma warpedConeStepCost_nonneg {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) {t : ℝ} (ht : 0 ≤ t) (a b : M) : 0 ≤ warpedConeStepCost S t a b := by
  classical
  simp only [warpedConeStepCost]
  split_ifs
  · exact le_min (mul_nonneg ht dist_nonneg) zero_le_one
  · exact mul_nonneg ht dist_nonneg

private lemma warpedConeStepCost_le_mul_dist {Γ M : Type*} [Group Γ] [MetricSpace M]
    [MulAction Γ M] (S : Finset Γ) (t : ℝ) (a b : M) :
    warpedConeStepCost S t a b ≤ t * dist a b := by
  classical
  simp only [warpedConeStepCost]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

private lemma warpedConeStepCost_smul_le_one {Γ M : Type*} [Group Γ] [MetricSpace M]
    [MulAction Γ M] {S : Finset Γ} (t : ℝ) (a : M) {s : Γ} (hs : s ∈ S) :
    warpedConeStepCost S t a (s • a) ≤ 1 := by
  classical
  simp only [warpedConeStepCost, show ∃ r ∈ S, r • a = s • a from ⟨s, hs, rfl⟩, ↓reduceIte]
  exact min_le_right _ _

private lemma warpedConeStepCost_symm {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (t : ℝ) (a b : M) :
    warpedConeStepCost S t a b = warpedConeStepCost S t b a := by
  classical
  have hiff : (∃ s ∈ S, s • a = b) ↔ (∃ s ∈ S, s • b = a) := by
    refine ⟨fun ⟨s, hs, h⟩ ↦ ⟨s⁻¹, hS s hs, by rw [← h, inv_smul_smul]⟩,
      fun ⟨s, hs, h⟩ ↦ ⟨s⁻¹, hS s hs, by rw [← h, inv_smul_smul]⟩⟩
  simp only [warpedConeStepCost, dist_comm a b, hiff]

/-- The `t`-level warped cone distance `d_Γ^t(x, y)` on a metric space `M` with a `Γ`-action and
finite generating set `S`: the infimum of total step costs over all finite chains from `x` to `y`.
-/
noncomputable def warpedConeDist {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) (t : ℝ) (x y : M) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (p : Fin (n + 1) → M),
    p 0 = x ∧ p (Fin.last n) = y ∧
      r = ∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ)}

theorem warpedConeDist_def {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) (t : ℝ) (x y : M) :
    warpedConeDist S t x y =
      sInf {r : ℝ | ∃ (n : ℕ) (p : Fin (n + 1) → M),
        p 0 = x ∧ p (Fin.last n) = y ∧
          r = ∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ)} := by rfl

private lemma warpedConeChains_bddBelow {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) {t : ℝ} (ht : 0 ≤ t) (x y : M) :
    BddBelow {r : ℝ | ∃ (n : ℕ) (p : Fin (n + 1) → M),
      p 0 = x ∧ p (Fin.last n) = y ∧
        r = ∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ)} :=
  ⟨0, by
    rintro _ ⟨n, p, -, -, rfl⟩
    exact Finset.sum_nonneg fun k _ ↦ warpedConeStepCost_nonneg S ht _ _⟩

private lemma warpedConeDist_le_chain {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) {t : ℝ} (ht : 0 ≤ t) {x y : M} (n : ℕ) (p : Fin (n + 1) → M)
    (hp0 : p 0 = x) (hpn : p (Fin.last n) = y) :
    warpedConeDist S t x y ≤ ∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ) :=
  csInf_le (warpedConeChains_bddBelow S ht x y) ⟨n, p, hp0, hpn, rfl⟩

private lemma warpedConeChains_nonempty {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) (t : ℝ) (x y : M) :
    {r : ℝ | ∃ (n : ℕ) (p : Fin (n + 1) → M),
      p 0 = x ∧ p (Fin.last n) = y ∧
        r = ∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ)}.Nonempty :=
  ⟨warpedConeStepCost S t x y, 1, ![x, y], rfl, rfl, by simp⟩

/-- The warped cone distance is nonnegative for `0 ≤ t`. -/
theorem warpedConeDist_nonneg {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) {t : ℝ} (ht : 0 ≤ t) (x y : M) :
    0 ≤ warpedConeDist S t x y :=
  le_csInf (warpedConeChains_nonempty S t x y) fun _ ⟨_, _, _, _, hr⟩ ↦
    hr ▸ Finset.sum_nonneg fun _ _ ↦ warpedConeStepCost_nonneg S ht _ _

/-- The warped cone distance vanishes on the diagonal for `0 ≤ t`. -/
@[simp, grind =]
theorem warpedConeDist_self {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) {t : ℝ} (ht : 0 ≤ t) (x : M) :
    warpedConeDist S t x x = 0 :=
  le_antisymm
    ((warpedConeDist_le_chain S ht 0 (fun _ ↦ x) rfl rfl).trans_eq (by simp))
    (warpedConeDist_nonneg S ht x x)

/-- The warped cone distance is bounded above by `t * dist x y` for `0 ≤ t`. -/
theorem warpedConeDist_le_mul_dist {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) {t : ℝ} (ht : 0 ≤ t) (x y : M) :
    warpedConeDist S t x y ≤ t * dist x y :=
  (warpedConeDist_le_chain S ht 1 ![x, y] rfl rfl).trans
    (by simpa using warpedConeStepCost_le_mul_dist S t x y)

/-- Action by any generator `s ∈ S` moves any point by warped cone distance at most `1`. -/
theorem warpedConeDist_smul_le_one {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    {S : Finset Γ} {t : ℝ} (ht : 0 ≤ t) (x : M) {s : Γ} (hs : s ∈ S) :
    warpedConeDist S t x (s • x) ≤ 1 :=
  (warpedConeDist_le_chain S ht 1 ![x, s • x] rfl rfl).trans
    (by simpa using warpedConeStepCost_smul_le_one t x hs)

/-- The warped cone distance is symmetric when `S` is symmetric and `0 ≤ t`. -/
theorem warpedConeDist_symm {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S) {t : ℝ} (ht : 0 ≤ t) (x y : M) :
    warpedConeDist S t x y = warpedConeDist S t y x := by
  have hle (a b : M) : warpedConeDist S t a b ≤ warpedConeDist S t b a := by
    refine le_csInf (warpedConeChains_nonempty S t b a) ?_
    rintro _ ⟨n, p, hp0, hpn, rfl⟩
    let q : Fin (n + 1) → M := fun k ↦ p k.rev
    have hq0 : q 0 = a := by simpa [q] using hpn
    have hqn : q (Fin.last n) = b := by simpa [q] using hp0
    have hsum : ∑ k : Fin n, warpedConeStepCost S t (q k.castSucc) (q k.succ) =
        ∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
      have h1 : (k.castSucc : Fin (n + 1)).rev = (Fin.rev k).succ := by
        ext; simp [Fin.rev]; omega
      have h2 : (k.succ : Fin (n + 1)).rev = (Fin.rev k).castSucc := by
        ext; simp [Fin.rev]
      simp only [q, Fin.revPerm_apply, h1, h2]
      exact warpedConeStepCost_symm hS t _ _
    exact (warpedConeDist_le_chain S ht n q hq0 hqn).trans_eq hsum
  exact le_antisymm (hle x y) (hle y x)

/-- The warped cone distance satisfies the triangle inequality for `0 ≤ t`. -/
theorem warpedConeDist_triangle {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) {t : ℝ} (ht : 0 ≤ t) (x y z : M) :
    warpedConeDist S t x z ≤ warpedConeDist S t x y + warpedConeDist S t y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₁, ⟨n, p, hp0, hpn, rfl⟩, hr₁⟩ :=
    exists_lt_of_csInf_lt (warpedConeChains_nonempty S t x y)
      (lt_add_of_pos_right (warpedConeDist S t x y) (half_pos hε))
  obtain ⟨r₂, ⟨m, q, hq0, hqm, rfl⟩, hr₂⟩ :=
    exists_lt_of_csInf_lt (warpedConeChains_nonempty S t y z)
      (lt_add_of_pos_right (warpedConeDist S t y z) (half_pos hε))
  let r : Fin (n + m + 1) → M := fun k ↦
    if h : k.val ≤ n then p ⟨k.val, Nat.lt_succ_of_le h⟩
    else q ⟨k.val - n, by omega⟩
  have hr0 : r 0 = x := by simp [r, hp0]
  have hrnm : r (Fin.last (n + m)) = z := by
    by_cases hm : m = 0
    · subst hm
      have hq0_eq : q 0 = q (Fin.last 0) := rfl
      have hyz : y = z := by rw [← hq0, hq0_eq, hqm]
      simp only [r, add_zero, Fin.val_last, le_refl, ↓reduceDIte]
      exact hpn.trans hyz
    · have hnot : ¬ (n + m ≤ n) := by omega
      simp only [r, Fin.val_last, hnot, ↓reduceDIte]
      exact (congrArg q (Fin.ext (by simp))).trans hqm
  have hr_sum :
      ∑ k : Fin (n + m), warpedConeStepCost S t (r k.castSucc) (r k.succ) =
        (∑ k : Fin n, warpedConeStepCost S t (p k.castSucc) (p k.succ)) +
          ∑ k : Fin m, warpedConeStepCost S t (q k.castSucc) (q k.succ) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : (Fin.castAdd m k).castSucc.val ≤ n := by simp
      have h2 : (Fin.castAdd m k).succ.val ≤ n := by simp
      simp only [r, h1, h2, ↓reduceDIte]; rfl
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h2 : ¬ ((Fin.natAdd n k).succ.val ≤ n) := by simp
      have hleft : r (Fin.natAdd n k).castSucc = q k.castSucc := by
        by_cases hk0 : k.val = 0
        · have h1 : (Fin.natAdd n k).castSucc.val ≤ n := by simp [hk0]
          simp only [r, h1, ↓reduceDIte]
          have hpn' : p ⟨(Fin.natAdd n k).castSucc.val, Nat.lt_succ_of_le h1⟩ = p (Fin.last n) :=
            congrArg p (Fin.ext (by simp [hk0]))
          have hq0' : q k.castSucc = q 0 := congrArg q (Fin.ext (by simp [hk0]))
          rw [hpn', hpn, hq0', hq0]
        · have h1 : ¬ ((Fin.natAdd n k).castSucc.val ≤ n) := by simp; omega
          simp only [r, h1, ↓reduceDIte]
          exact congrArg q (Fin.ext (by simp))
      have hright : r (Fin.natAdd n k).succ = q k.succ := by
        simp only [r, h2, ↓reduceDIte]
        exact congrArg q (Fin.ext (by simp; omega))
      rw [hleft, hright]
  have hle := (warpedConeDist_le_chain S ht (n + m) r hr0 hrnm).trans_eq hr_sum
  linarith

/-- **Universal maximality of the warped cone distance**: any pseudometric `d` on `M` satisfying
`d x y ≤ t * dist x y` and `d x (s • x) ≤ 1` for all `s ∈ S` is bounded above by
`warpedConeDist S t`. -/
theorem le_warpedConeDist_of_pseudoMetric {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    (S : Finset Γ) (t : ℝ) (d : M → M → ℝ)
    (hd_self : ∀ x : M, d x x = 0)
    (hd_tri : ∀ x y z : M, d x z ≤ d x y + d y z)
    (hd_dist : ∀ x y : M, d x y ≤ t * dist x y)
    (hd_smul : ∀ (x : M), ∀ s ∈ S, d x (s • x) ≤ 1) (x y : M) :
    d x y ≤ warpedConeDist S t x y := by
  refine le_csInf (warpedConeChains_nonempty S t x y) ?_
  rintro _ ⟨n, p, hp0, hpn, rfl⟩
  have hstep (a b : M) : d a b ≤ warpedConeStepCost S t a b := by
    classical
    simp only [warpedConeStepCost]
    split_ifs with h
    · obtain ⟨s, hs, rfl⟩ := h
      exact le_min (hd_dist a (s • a)) (hd_smul a s hs)
    · exact hd_dist a b
  have hind : ∀ (m : ℕ) (q : Fin (m + 1) → M),
      d (q 0) (q (Fin.last m)) ≤ ∑ k : Fin m, d (q k.castSucc) (q k.succ) := by
    intro m
    induction m with
    | zero => intro q; simp [hd_self]
    | succ m ih =>
      intro q
      rw [Fin.sum_univ_castSucc]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      have h1 := hd_tri (q 0) (q (Fin.last m).castSucc) (q (Fin.last m).succ)
      have h2 := ih (fun k : Fin (m + 1) ↦ q k.castSucc)
      have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
      have hsucc : ∀ k : Fin m, (k.succ : Fin (m + 1)).castSucc = k.castSucc.succ :=
        fun _ ↦ Fin.ext rfl
      rw [h0] at h2
      have hsum : ∑ k : Fin m, d (q k.castSucc.castSucc) (q k.succ.castSucc) =
          ∑ k : Fin m, d (q k.castSucc.castSucc) (q k.castSucc.succ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hsucc k]
      rw [hsum] at h2
      rw [← hlast]
      linarith
  have hchain := hind n p
  rw [hp0, hpn] at hchain
  exact hchain.trans (Finset.sum_le_sum fun k _ ↦ hstep _ _)

/-- **Bi-Lipschitz independence of generating set.** If `S` and `S'` are two finite symmetric
generating sets of `Γ`, then there exists a uniform constant `L ≥ 1`
(independent of `t > 0`) such that `L⁻¹ * d_{S'}^t ≤ d_S^t ≤ L * d_{S'}^t` for all `t > 0` and all
`x, y : M`. -/
theorem warpedConeDist_bilipschitz_of_generating_sets {Γ M : Type*} [Group Γ] [MetricSpace M]
    [MulAction Γ M] {S S' : Finset Γ}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set Γ) = ⊤)
    (hS'_symm : ∀ s ∈ S', s⁻¹ ∈ S') (hS'_gen : Subgroup.closure (S' : Set Γ) = ⊤) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (t : ℝ), 0 < t → ∀ x y : M,
      L⁻¹ * warpedConeDist S' t x y ≤ warpedConeDist S t x y ∧
        warpedConeDist S t x y ≤ L * warpedConeDist S' t x y := by
  obtain ⟨L₁, hL₁⟩ := exists_word_bound_on_finset hS_symm hS_gen S'
  obtain ⟨L₂, hL₂⟩ := exists_word_bound_on_finset hS'_symm hS'_gen S
  let L : ℝ := max 1 (max (L₁ : ℝ) (L₂ : ℝ))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hL₁_le : (L₁ : ℝ) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL₂_le : (L₂ : ℝ) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hdir : ∀ (A B : Finset Γ) (K : ℕ),
      (∀ s ∈ A, ∃ l : List Γ, l.length ≤ K ∧ (∀ r ∈ l, r ∈ B) ∧ l.prod = s) →
      (K : ℝ) ≤ L → ∀ (t : ℝ), 0 < t → ∀ x y : M,
        warpedConeDist B t x y ≤ L * warpedConeDist A t x y := by
    intro A B K hAB hKL t ht x y
    have hsmul_word : ∀ (z : M) (l : List Γ), (∀ r ∈ l, r ∈ B) →
        warpedConeDist B t z (l.prod • z) ≤ (l.length : ℝ) := by
      intro z l
      induction l generalizing z with
      | nil => intro _; simp [warpedConeDist_self B ht.le]
      | cons r tr ih =>
        intro hmem
        simp only [List.prod_cons, mul_smul, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := warpedConeDist_triangle B ht.le z (tr.prod • z) (r • (tr.prod • z))
        have h2 := ih z (fun u hu ↦ hmem u (List.mem_cons_of_mem r hu))
        have h3 := warpedConeDist_smul_le_one ht.le (tr.prod • z) (hmem r List.mem_cons_self)
        linarith
    have hd := le_warpedConeDist_of_pseudoMetric A t
      (fun a b ↦ L⁻¹ * warpedConeDist B t a b)
      (fun a ↦ by simp [warpedConeDist_self B ht.le])
      (fun a b c ↦ by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (warpedConeDist_triangle B ht.le a b c)
          (inv_nonneg.mpr hL_pos.le))
      (fun a b ↦ by
        have h1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
        calc L⁻¹ * warpedConeDist B t a b
            ≤ 1 * (t * dist a b) := mul_le_mul h1 (warpedConeDist_le_mul_dist B ht.le a b)
              (warpedConeDist_nonneg B ht.le a b) zero_le_one
          _ = t * dist a b := one_mul _)
      (fun a s hs ↦ by
        obtain ⟨l, hlen, hl_mem, hl_prod⟩ := hAB s hs
        rw [← hl_prod, inv_mul_le_iff₀ hL_pos, mul_one]
        exact (hsmul_word a l hl_mem).trans ((Nat.cast_le.mpr hlen).trans hKL))
      x y
    rwa [inv_mul_le_iff₀ hL_pos] at hd
  refine ⟨L, hL1, fun t ht x y ↦ ⟨?_, hdir S' S L₁ hL₁ hL₁_le t ht x y⟩⟩
  rw [inv_mul_le_iff₀ hL_pos]
  exact hdir S S' L₂ hL₂ hL₂_le t ht x y

/-- Type synonym of a metric space `M` carrying the `t`-level warped cone pseudometric associated
with a `Γ`-action and a finite generating set `S`. -/
@[expose] def WarpedConeSpace {Γ : Type*} (M : Type*) (_S : Finset Γ) (_t : ℝ) : Type _ := M

/-- Canonical equivalence sending `M` into `WarpedConeSpace M S t`. -/
@[expose] def toWarpedConeSpace {Γ M : Type*} (S : Finset Γ) (t : ℝ) :
    M ≃ WarpedConeSpace M S t := Equiv.refl M

/-- Canonical equivalence reading points back from `WarpedConeSpace M S t`. -/
@[expose] def ofWarpedConeSpace {Γ M : Type*} (S : Finset Γ) (t : ℝ) :
    WarpedConeSpace M S t ≃ M := (toWarpedConeSpace S t).symm

@[simp, grind =]
theorem ofWarpedConeSpace_toWarpedConeSpace {Γ M : Type*} (S : Finset Γ) (t : ℝ) (x : M) :
    ofWarpedConeSpace S t (toWarpedConeSpace S t x) = x :=
  (toWarpedConeSpace S t).symm_apply_apply x

@[simp, grind =]
theorem toWarpedConeSpace_ofWarpedConeSpace {Γ M : Type*} (S : Finset Γ) (t : ℝ)
    (x : WarpedConeSpace M S t) :
    toWarpedConeSpace S t (ofWarpedConeSpace S t x) = x :=
  (toWarpedConeSpace S t).apply_symm_apply x

/-- The canonical `PseudoMetricSpace` structure on `WarpedConeSpace M S t` for a symmetric finite
generating set `S` and nonnegative scale `t`. -/
@[expose, instance_reducible]
noncomputable def pseudoMetricSpaceWarpedCone {Γ M : Type*} [Group Γ] [MetricSpace M]
    [MulAction Γ M] {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S) {t : ℝ} (ht : 0 ≤ t) :
    PseudoMetricSpace (WarpedConeSpace M S t) where
  dist x y := warpedConeDist S t (ofWarpedConeSpace S t x) (ofWarpedConeSpace S t y)
  dist_self _ := warpedConeDist_self S ht _
  dist_comm _ _ := warpedConeDist_symm hS ht _ _
  dist_triangle _ _ _ := warpedConeDist_triangle S ht _ _ _

@[simp]
theorem dist_pseudoMetricSpaceWarpedCone {Γ M : Type*} [Group Γ] [MetricSpace M] [MulAction Γ M]
    {S : Finset Γ} (hS : ∀ s ∈ S, s⁻¹ ∈ S) {t : ℝ} (ht : 0 ≤ t)
    (x y : WarpedConeSpace M S t) :
    @dist (WarpedConeSpace M S t) (pseudoMetricSpaceWarpedCone hS ht).toDist x y =
      warpedConeDist S t (ofWarpedConeSpace S t x) (ofWarpedConeSpace S t y) := rfl

/-- The canonical shortest-path pseudometric on a connected simple graph `G` (real-valued graph
distance `(G.dist x y : ℝ)`). -/
@[expose, instance_reducible]
noncomputable def pseudoMetricSpaceOfConnected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) : PseudoMetricSpace V where
  dist x y := (G.dist x y : ℝ)
  dist_self _ := by simp
  dist_comm _ _ := by simp [SimpleGraph.dist_comm]
  dist_triangle _ _ _ := by exact_mod_cast hconn.dist_triangle

/-- The distance of `pseudoMetricSpaceOfConnected hconn` equals the real-valued graph distance. -/
theorem dist_pseudoMetricSpaceOfConnected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (x y : V) :
    @dist V (pseudoMetricSpaceOfConnected hconn).toDist x y = (G.dist x y : ℝ) := rfl

/-- A sequence of pseudometric spaces `(X i)` is *uniformly quasi-isometric to a super-expander
family* (in universe `u` for the Banach spaces and universe `v` for the graph vertices) when there
exist a super-expander family of connected finite graphs `(V i, G i)` and uniform constants
`L, C : ℝ` such that each `X i` admits an `(L, C)`-quasi-isometry to `(V i, G.dist)`. -/
def IsQuasiIsometricToSuperExpander {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] : Prop :=
  ∃ (V : ℕ → Type v) (_ : ∀ i, Fintype (V i)) (G : ∀ i, SimpleGraph (V i))
    (_ : ∀ i, DecidableRel (G i).Adj) (hconn : ∀ i, (G i).Connected),
    IsSuperExpanderFamily.{u} G ∧
      ∃ (L C : ℝ), ∀ i : ℕ, ∃ f : X i → V i,
        @Metric.IsQuasiIsometry (X i) (V i) _ (pseudoMetricSpaceOfConnected (hconn i)) L C f

theorem isQuasiIsometricToSuperExpander_def {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] :
    IsQuasiIsometricToSuperExpander.{u, v} (X := X) =
      ∃ (V : ℕ → Type v) (_ : ∀ i, Fintype (V i)) (G : ∀ i, SimpleGraph (V i))
        (_ : ∀ i, DecidableRel (G i).Adj) (hconn : ∀ i, (G i).Connected),
        IsSuperExpanderFamily.{u} G ∧
          ∃ (L C : ℝ), ∀ i : ℕ, ∃ f : X i → V i,
            @Metric.IsQuasiIsometry (X i) (V i) _
              (pseudoMetricSpaceOfConnected (hconn i)) L C f := by rfl

@[simp, grind =]
theorem isQuasiIsometricToSuperExpander_iff {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] :
    IsQuasiIsometricToSuperExpander.{u, v} (X := X) ↔
      ∃ (V : ℕ → Type v) (_ : ∀ i, Fintype (V i)) (G : ∀ i, SimpleGraph (V i))
        (_ : ∀ i, DecidableRel (G i).Adj) (hconn : ∀ i, (G i).Connected),
        IsSuperExpanderFamily.{u} G ∧
          ∃ (L C : ℝ), ∀ i : ℕ, ∃ f : X i → V i,
            @Metric.IsQuasiIsometry (X i) (V i) _
              (pseudoMetricSpaceOfConnected (hconn i)) L C f := by rfl

end WarpedCone

/-! ### 4. Non-Degenerate `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness on `[Nontrivial]` graphs: the sequence of complete graphs on `Fin (i + 2)`
satisfies the Mendel--Naor Poincaré inequality for every real normed space `E` (with `p = 2` and
`γ = 1`). -/
theorem hasPoincareInequality_completeGraph (E : Type*) [NormedAddCommGroup E] :
    HasPoincareInequality (V := fun i ↦ Fin (i + 2)) (fun _ ↦ (⊤ : SimpleGraph _)) E := by
  refine ⟨2, 1, by norm_num, by norm_num, fun i φ ↦ ?_⟩
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card (Fin (i + 2)) : ℝ) := by
    simp only [Fintype.card_fin]; exact_mod_cast (by omega : 1 ≤ i + 2)
  have hinv_le : (Fintype.card (Fin (i + 2)) : ℝ)⁻¹ ^ 2 ≤
      (Fintype.card (Fin (i + 2)) : ℝ)⁻¹ := by
    have hle1 : (Fintype.card (Fin (i + 2)) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcard_ge
    nlinarith [inv_nonneg.mpr (zero_le_one.trans hcard_ge)]
  have hsum_eq :
      ∑ u : Fin (i + 2), ∑ v : Fin (i + 2), ‖φ u - φ v‖ ^ (2 : ℝ) =
        ∑ u : Fin (i + 2), ∑ v ∈ (⊤ : SimpleGraph (Fin (i + 2))).neighborFinset u,
          ‖φ u - φ v‖ ^ (2 : ℝ) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, not_ne_iff] at hv
    simp [hv]
  rw [one_mul, hsum_eq]
  exact mul_le_mul_of_nonneg_right hinv_le
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- Negative witness on `[Nontrivial]` graphs and `ℝ`: the sequence of edgeless graphs on
`Fin (i + 2)` does not satisfy the Mendel--Naor Poincaré inequality for `ℝ`. -/
theorem not_hasPoincareInequality_edgelessGraph_real :
    ¬ HasPoincareInequality (V := fun i ↦ Fin (i + 2)) (fun _ ↦ (⊥ : SimpleGraph _)) ℝ := by
  rintro ⟨p, γ, -, -, hineq⟩
  let φ : Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else 1
  have h0 := hineq 0 φ
  have hR : ∑ u : Fin 2, ∑ v ∈ (⊥ : SimpleGraph (Fin 2)).neighborFinset u, ‖φ u - φ v‖ ^ p = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hemp : (⊥ : SimpleGraph (Fin 2)).neighborFinset u = ∅ := by
      ext v; simp
    rw [hemp, Finset.sum_empty]
  have hL_pos : 0 < ∑ u : Fin 2, ∑ v : Fin 2, ‖φ u - φ v‖ ^ p := by
    have hterm : (0 : ℝ) < ‖φ 0 - φ 1‖ ^ p := by
      have hne : ‖φ 0 - φ 1‖ = 1 := by simp [φ]
      rw [hne, Real.one_rpow]; exact zero_lt_one
    have hle1 : ‖φ 0 - φ 1‖ ^ p ≤ ∑ v : Fin 2, ‖φ 0 - φ v‖ ^ p :=
      Finset.single_le_sum (f := fun v : Fin 2 ↦ ‖φ 0 - φ v‖ ^ p)
        (fun v _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ (1 : Fin 2))
    have hle2 : ∑ v : Fin 2, ‖φ 0 - φ v‖ ^ p ≤
        ∑ u : Fin 2, ∑ v : Fin 2, ‖φ u - φ v‖ ^ p :=
      Finset.single_le_sum (f := fun u : Fin 2 ↦ ∑ v : Fin 2, ‖φ u - φ v‖ ^ p)
        (fun u _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Finset.mem_univ (0 : Fin 2))
    linarith
  rw [hR, mul_zero] at h0
  have hcard_inv_pos : (0 : ℝ) < (Fintype.card (Fin 2) : ℝ)⁻¹ ^ 2 := by
    simp only [Fintype.card_fin]; positivity
  have hprod_pos : 0 < (Fintype.card (Fin 2) : ℝ)⁻¹ ^ 2 *
      ∑ u : Fin 2, ∑ v : Fin 2, ‖φ u - φ v‖ ^ p := mul_pos hcard_inv_pos hL_pos
  linarith

end Witnesses

end BanachPropertyT
