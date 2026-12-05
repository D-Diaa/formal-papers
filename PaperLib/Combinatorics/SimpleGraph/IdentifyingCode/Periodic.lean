/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Basic

import Mathlib.Analysis.Subadditive
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Discharging

/-!
# Quadratic Volume Growth and Fundamental-Domain Codes on $\mathbb{Z}^2$-Periodic Graphs

Reusable periodic-graph machinery for identifying codes and asymptotic ball-volume growth on
$\mathbb{Z}^2$-periodic locally finite connected graphs `(ℤ × ℤ) × α` with finite nonempty
fiber `α`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
$\mathbb{Z}^2$-translation automorphisms, uniform degree bounds, $\Lambda$-periodic subsets and
coset transversals, the directional Fekete limit `feketeZ2` and continuous homogeneous norm
`feketeNorm` on `ℝ × ℝ`, exact quadratic ball growth
`IsZ2Periodic.exists_tendsto_closedBallSet_div_sq` and `SimpleGraph.HasSlowGrowth`,
fundamental-domain radius-`2` verification and exact code densities, and a concrete
`SimpleGraph.intLatticeGraph 2` witness.

## Main declarations

* `PaperLib.SimpleGraph.IsZ2Periodic`, `PaperLib.SimpleGraph.IsZ2Periodic.translateIso`,
  `PaperLib.SimpleGraph.IsZ2Periodic.exists_degree_le`,
  `PaperLib.SimpleGraph.IsZ2Periodic.exists_degree_encard_le`,
  `PaperLib.SimpleGraph.IsSublatticePeriodic`, `PaperLib.SimpleGraph.IsZ2CosetTransversal`,
  `PaperLib.SimpleGraph.sublatticeFundamentalDomain`, `PaperLib.SimpleGraph.feketeZ2`,
  `PaperLib.SimpleGraph.feketeNorm`, `PaperLib.SimpleGraph.continuous_feketeNorm`,
  `PaperLib.SimpleGraph.exists_feketeNorm_bounds`, `PaperLib.SimpleGraph.feketeNorm_eq_zero_iff`,
  `PaperLib.SimpleGraph.feketeNorm_unique`,
  `PaperLib.SimpleGraph.IsZ2Periodic.exists_tendsto_closedBallSet_div_sq`,
  `PaperLib.SimpleGraph.IsZ2Periodic.hasSlowGrowth`,
  `PaperLib.SimpleGraph.hasSlowGrowth_of_iso_z2Periodic`,
  `PaperLib.SimpleGraph.isIdentifyingCode_of_aut_edist_fundamentalDomain`,
  `PaperLib.SimpleGraph.Connected.isIdentifyingCode_of_aut_fundamentalDomain`,
  `PaperLib.SimpleGraph.tendsto_ballDensityRatio_of_aut_fundamentalDomain`,
  `PaperLib.SimpleGraph.codeDensity_eq_of_aut_fundamentalDomain`,
  `PaperLib.SimpleGraph.IsZ2Periodic.tendsto_ballDensityRatio_of_sublatticePeriodic`,
  `PaperLib.SimpleGraph.IsZ2Periodic.codeDensity_eq_of_sublatticePeriodic`,
  `PaperLib.SimpleGraph.IsZ2Periodic.isIdentifyingCode_iff_sublatticePeriodic`,
  `PaperLib.SimpleGraph.exists_tendsto_closedBallSet_div_sq_intLatticeGraph_two`,
  `PaperLib.SimpleGraph.hasSlowGrowth_intLatticeGraph_two`.

## References

* T. Sunada, *Topological Crystallography*, Springer, 2012 (DOI: `10.1007/978-4-431-54177-6`).
* B. Bollobás, *Modern Graph Theory*, Springer, 1998 (DOI: `10.1007/978-1-4612-0619-4`).
* R. Diestel, *Graph Theory*, Springer, 2025 (DOI: `10.1007/978-3-662-70107-2`).
* I. Charon, O. Hudry, and A. Lobstein, "Identifying Codes with Small Radius in Some Infinite
  Regular Graphs", *Electron. J. Combin.* 9 (2002), R11 (DOI: `10.37236/1628`).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section PeriodicGraphs

/-- A simple graph `G` on `(ℤ × ℤ) × α` is **$\mathbb{Z}^2$-periodic** if every lattice
translation `(x, i) ↦ (x + t, i)` preserves adjacency. -/
@[expose]
def IsZ2Periodic {α : Type*} (G : SimpleGraph ((ℤ × ℤ) × α)) : Prop :=
  ∀ (t : ℤ × ℤ) (u v : (ℤ × ℤ) × α), G.Adj (u.1 + t, u.2) (v.1 + t, v.2) ↔ G.Adj u v

/-- Definitional expansion of `PaperLib.SimpleGraph.IsZ2Periodic`. -/
theorem isZ2Periodic_def {α : Type*} (G : SimpleGraph ((ℤ × ℤ) × α)) :
    IsZ2Periodic G = ∀ (t : ℤ × ℤ) (u v : (ℤ × ℤ) × α),
      G.Adj (u.1 + t, u.2) (v.1 + t, v.2) ↔ G.Adj u v := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsZ2Periodic`. -/
@[grind =]
theorem isZ2Periodic_iff {α : Type*} {G : SimpleGraph ((ℤ × ℤ) × α)} :
    IsZ2Periodic G ↔ ∀ (t : ℤ × ℤ) (u v : (ℤ × ℤ) × α),
      G.Adj (u.1 + t, u.2) (v.1 + t, v.2) ↔ G.Adj u v := Iff.rfl

/-- Translation by `t : ℤ × ℤ` as a graph automorphism of a $\mathbb{Z}^2$-periodic graph. -/
@[expose]
def IsZ2Periodic.translateIso {α : Type*} {G : SimpleGraph ((ℤ × ℤ) × α)}
    (hper : IsZ2Periodic G) (t : ℤ × ℤ) : G ≃g G where
  toFun u := (u.1 + t, u.2)
  invFun u := (u.1 - t, u.2)
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' := fun {u v} ↦ hper t u v

/-- Forward evaluation of `PaperLib.SimpleGraph.IsZ2Periodic.translateIso`. -/
@[simp, grind =]
theorem IsZ2Periodic.translateIso_apply {α : Type*} {G : SimpleGraph ((ℤ × ℤ) × α)}
    (hper : IsZ2Periodic G) (t : ℤ × ℤ) (u : (ℤ × ℤ) × α) :
    hper.translateIso t u = (u.1 + t, u.2) := rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.IsZ2Periodic.translateIso`. -/
@[simp, grind =]
theorem IsZ2Periodic.translateIso_symm_apply {α : Type*} {G : SimpleGraph ((ℤ × ℤ) × α)}
    (hper : IsZ2Periodic G) (t : ℤ × ℤ) (u : (ℤ × ℤ) × α) :
    (hper.translateIso t).symm u = (u.1 - t, u.2) := rfl

/-- Extended shortest-path distance in a $\mathbb{Z}^2$-periodic graph is translation-invariant. -/
theorem IsZ2Periodic.edist_translate {α : Type*} {G : SimpleGraph ((ℤ × ℤ) × α)}
    (hper : IsZ2Periodic G) (t : ℤ × ℤ) (u v : (ℤ × ℤ) × α) :
    G.edist (u.1 + t, u.2) (v.1 + t, v.2) = G.edist u v := (hper.translateIso t).edist_eq u v

/-- Shortest-path distance in a $\mathbb{Z}^2$-periodic graph is translation-invariant. -/
theorem IsZ2Periodic.dist_translate {α : Type*} {G : SimpleGraph ((ℤ × ℤ) × α)}
    (hper : IsZ2Periodic G) (t : ℤ × ℤ) (u v : (ℤ × ℤ) × α) :
    G.dist (u.1 + t, u.2) (v.1 + t, v.2) = G.dist u v := (hper.translateIso t).dist_eq u v

/-- Every locally finite $\mathbb{Z}^2$-periodic simple graph on `(ℤ × ℤ) × α` with finite fiber
`α` has finite vertex neighbor sets of uniformly bounded cardinality `(G.neighborSet v).ncard ≤ Δ`.
-/
theorem IsZ2Periodic.exists_degree_le {α : Type*} [Finite α] {G : SimpleGraph ((ℤ × ℤ) × α)}
    (hper : IsZ2Periodic G) (hlf : G.IsLocallyFinite) :
    ∃ Δ : ℕ, ∀ v : (ℤ × ℤ) × α, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ Δ := by
  classical
  cases nonempty_fintype α
  refine ⟨Finset.univ.sup (fun i : α ↦ (G.neighborSet ((0, 0), i)).ncard), fun v ↦ ⟨hlf v, ?_⟩⟩
  have h := (hper.translateIso v.1).image_neighborSet (v := ((0, 0), v.2))
  rw [show hper.translateIso v.1 ((0, 0), v.2) = v by ext <;> simp] at h
  rw [← h, Set.ncard_image_of_injective _ (hper.translateIso v.1).injective]
  exact Finset.le_sup (f := fun i : α ↦ (G.neighborSet ((0, 0), i)).ncard) (Finset.mem_univ v.2)

/-- Every locally finite $\mathbb{Z}^2$-periodic simple graph on `(ℤ × ℤ) × α` with finite fiber
`α` has uniformly bounded extended neighbor-set cardinality `(G.neighborSet v).encard ≤ Δ`. -/
theorem IsZ2Periodic.exists_degree_encard_le {α : Type*} [Finite α]
    {G : SimpleGraph ((ℤ × ℤ) × α)} (hper : IsZ2Periodic G) (hlf : G.IsLocallyFinite) :
    ∃ Δ : ℕ, ∀ v : (ℤ × ℤ) × α, (G.neighborSet v).encard ≤ Δ := by
  obtain ⟨Δ, hΔ⟩ := hper.exists_degree_le hlf
  exact ⟨Δ, fun v ↦ by rw [← (hΔ v).1.cast_ncard_eq]; exact_mod_cast (hΔ v).2⟩

/-- A subset `C : Set ((ℤ × ℤ) × α)` is **$\Lambda$-periodic** for an additive subgroup
`Λ : AddSubgroup (ℤ × ℤ)` if it is invariant under lattice translations by all `t ∈ Λ`. -/
@[expose]
def IsSublatticePeriodic {α : Type*} (Λ : AddSubgroup (ℤ × ℤ)) (C : Set ((ℤ × ℤ) × α)) : Prop :=
  ∀ ⦃t : ℤ × ℤ⦄, t ∈ Λ → ∀ v : (ℤ × ℤ) × α, (v.1 + t, v.2) ∈ C ↔ v ∈ C

/-- Definitional expansion of `PaperLib.SimpleGraph.IsSublatticePeriodic`. -/
theorem isSublatticePeriodic_def {α : Type*} (Λ : AddSubgroup (ℤ × ℤ)) (C : Set ((ℤ × ℤ) × α)) :
    IsSublatticePeriodic Λ C =
      ∀ ⦃t : ℤ × ℤ⦄, t ∈ Λ → ∀ v : (ℤ × ℤ) × α, (v.1 + t, v.2) ∈ C ↔ v ∈ C := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsSublatticePeriodic`. -/
@[grind =]
theorem isSublatticePeriodic_iff {α : Type*} {Λ : AddSubgroup (ℤ × ℤ)}
    {C : Set ((ℤ × ℤ) × α)} :
    IsSublatticePeriodic Λ C ↔
      ∀ ⦃t : ℤ × ℤ⦄, t ∈ Λ → ∀ v : (ℤ × ℤ) × α, (v.1 + t, v.2) ∈ C ↔ v ∈ C := Iff.rfl

/-- A subset `T₀ : Set (ℤ × ℤ)` is a **coset transversal** for `Λ : AddSubgroup (ℤ × ℤ)` if every
`x : ℤ × ℤ` decomposes uniquely as `x = x₀ + t` with `x₀ ∈ T₀` and `t ∈ Λ`. -/
@[expose]
def IsZ2CosetTransversal (Λ : AddSubgroup (ℤ × ℤ)) (T₀ : Set (ℤ × ℤ)) : Prop :=
  ∀ x : ℤ × ℤ, ∃! p : T₀ × Λ, (p.1 : ℤ × ℤ) + (p.2 : ℤ × ℤ) = x

/-- Definitional expansion of `PaperLib.SimpleGraph.IsZ2CosetTransversal`. -/
theorem isZ2CosetTransversal_def (Λ : AddSubgroup (ℤ × ℤ)) (T₀ : Set (ℤ × ℤ)) :
    IsZ2CosetTransversal Λ T₀ =
      ∀ x : ℤ × ℤ, ∃! p : T₀ × Λ, (p.1 : ℤ × ℤ) + (p.2 : ℤ × ℤ) = x := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsZ2CosetTransversal`. -/
@[grind =]
theorem isZ2CosetTransversal_iff {Λ : AddSubgroup (ℤ × ℤ)} {T₀ : Set (ℤ × ℤ)} :
    IsZ2CosetTransversal Λ T₀ ↔
      ∀ x : ℤ × ℤ, ∃! p : T₀ × Λ, (p.1 : ℤ × ℤ) + (p.2 : ℤ × ℤ) = x := Iff.rfl

/-- The lifted fundamental domain `T₀ ×ˢ univ` in `(ℤ × ℤ) × α` over a base transversal
`T₀ : Set (ℤ × ℤ)`. -/
@[expose]
def sublatticeFundamentalDomain {α : Type*} (T₀ : Set (ℤ × ℤ)) : Set ((ℤ × ℤ) × α) :=
  T₀ ×ˢ (Set.univ : Set α)

/-- Membership in `PaperLib.SimpleGraph.sublatticeFundamentalDomain`. -/
@[simp, grind =]
theorem mem_sublatticeFundamentalDomain {α : Type*} (T₀ : Set (ℤ × ℤ)) (v : (ℤ × ℤ) × α) :
    v ∈ (sublatticeFundamentalDomain T₀ : Set ((ℤ × ℤ) × α)) ↔ v.1 ∈ T₀ := by
  simp [sublatticeFundamentalDomain]

/-- Cardinality of `PaperLib.SimpleGraph.sublatticeFundamentalDomain`. -/
theorem ncard_sublatticeFundamentalDomain {α : Type*} (T₀ : Set (ℤ × ℤ)) :
    (sublatticeFundamentalDomain (α := α) T₀).ncard = T₀.ncard * Nat.card α := by
  rw [sublatticeFundamentalDomain, Set.ncard_prod, Set.ncard_univ]

end PeriodicGraphs

section QuadraticGrowth

open Filter MeasureTheory Set
open scoped Topology Pointwise ENNReal

private def r2L1 (v : ℝ × ℝ) : ℝ := |v.1| + |v.2|

private lemma r2L1_nonneg (v : ℝ × ℝ) : 0 ≤ r2L1 v := by unfold r2L1; positivity

private lemma r2L1_neg (v : ℝ × ℝ) : r2L1 (-v) = r2L1 v := by simp [r2L1, abs_neg]

private lemma r2L1_smul (c : ℝ) (v : ℝ × ℝ) : r2L1 (c • v) = |c| * r2L1 v := by
  simp only [r2L1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]; ring

private lemma r2L1_add_le (u v : ℝ × ℝ) : r2L1 (u + v) ≤ r2L1 u + r2L1 v := by
  simp only [r2L1, Prod.fst_add, Prod.snd_add]; linarith [abs_add_le u.1 v.1, abs_add_le u.2 v.2]

private lemma continuous_r2L1 : Continuous r2L1 := by unfold r2L1; fun_prop

private def z2Vec (x : ℤ × ℤ) : ℝ × ℝ := ((x.1 : ℝ), (x.2 : ℝ))

@[simp] private lemma z2Vec_neg (x : ℤ × ℤ) : z2Vec (-x) = -z2Vec x := by simp [z2Vec]

@[simp] private lemma z2Vec_sub (x y : ℤ × ℤ) : z2Vec (x - y) = z2Vec x - z2Vec y := by
  simp [z2Vec]

private lemma z2Vec_nsmul (n : ℕ) (x : ℤ × ℤ) : z2Vec (n • x) = (n : ℝ) • z2Vec x := by
  ext <;> simp [z2Vec, nsmul_eq_mul]

private def z2L1 (x : ℤ × ℤ) : ℝ := r2L1 (z2Vec x)

private lemma z2L1_nonneg (x : ℤ × ℤ) : 0 ≤ z2L1 x := r2L1_nonneg _

private lemma z2L1_zero : z2L1 (0 : ℤ × ℤ) = 0 := by simp [z2L1, r2L1, z2Vec]

private lemma z2L1_neg (x : ℤ × ℤ) : z2L1 (-x) = z2L1 x := by simp [z2L1, r2L1_neg]

private lemma z2L1_add_le (x y : ℤ × ℤ) : z2L1 (x + y) ≤ z2L1 x + z2L1 y := by
  simpa [z2L1, z2Vec] using r2L1_add_le (z2Vec x) (z2Vec y)

private lemma z2L1_nsmul (n : ℕ) (x : ℤ × ℤ) : z2L1 (n • x) = (n : ℝ) * z2L1 x := by
  rw [z2L1, z2Vec_nsmul, r2L1_smul, abs_of_nonneg (Nat.cast_nonneg n)]; rfl

private lemma z2L1_eq_natAbs (x : ℤ × ℤ) : z2L1 x = ((x.1.natAbs + x.2.natAbs : ℕ) : ℝ) := by
  simp [z2L1, r2L1, z2Vec, Nat.cast_natAbs, Int.cast_abs]

open scoped Function

section BaseDistance
variable {α : Type*} {G : SimpleGraph ((ℤ × ℤ) × α)}

private noncomputable def z2BaseDist (G : SimpleGraph ((ℤ × ℤ) × α)) (i₀ : α) (x : ℤ × ℤ) : ℝ :=
  (G.dist ((0, 0), i₀) (x, i₀) : ℝ)

private lemma z2BaseDist_nonneg (G : SimpleGraph ((ℤ × ℤ) × α)) (i₀ : α) (x : ℤ × ℤ) :
    0 ≤ z2BaseDist G i₀ x := Nat.cast_nonneg _

private lemma z2BaseDist_zero (G : SimpleGraph ((ℤ × ℤ) × α)) (i₀ : α) :
    z2BaseDist G i₀ (0, 0) = 0 := by simp [z2BaseDist]

private lemma z2BaseDist_neg (hper : IsZ2Periodic G) (i₀ : α) (x : ℤ × ℤ) :
    z2BaseDist G i₀ (-x) = z2BaseDist G i₀ x := by
  simp only [z2BaseDist]
  have htr := hper.dist_translate x ((0, 0), i₀) (-x, i₀)
  rw [neg_add_cancel, show ((0, 0) + x, i₀) = (x, i₀) by simp] at htr
  rw [← htr, G.dist_comm]; rfl

private lemma z2BaseDist_add_le (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (x y : ℤ × ℤ) : z2BaseDist G i₀ (x + y) ≤ z2BaseDist G i₀ x + z2BaseDist G i₀ y := by
  simp only [z2BaseDist]
  have htr : G.dist (x, i₀) (x + y, i₀) = G.dist ((0, 0), i₀) (y, i₀) := by
    have h := hper.dist_translate x ((0, 0), i₀) (y, i₀)
    rwa [show (0, 0) + x = x from zero_add x, add_comm y x] at h
  have htri := hconn.dist_triangle (u := ((0, 0), i₀)) (v := (x, i₀)) (w := (x + y, i₀))
  rw [htr] at htri; exact_mod_cast htri

private lemma z2BaseDist_nsmul_le (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (n : ℕ) (x : ℤ × ℤ) : z2BaseDist G i₀ (n • x) ≤ n * z2BaseDist G i₀ x := by
  induction n with
  | zero => simp [show (0 : ℤ × ℤ) = (0, 0) from rfl, z2BaseDist_zero]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (z2BaseDist_add_le hper hconn i₀ _ _).trans (add_le_add ih le_rfl)

private lemma z2BaseDist_le_linear (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ x : ℤ × ℤ, z2BaseDist G i₀ x ≤ c₂ * z2L1 x := by
  let c₂ : ℝ := max 1 (max (z2BaseDist G i₀ (1, 0)) (z2BaseDist G i₀ (0, 1)))
  refine ⟨c₂, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x ↦ ?_⟩
  have haxis : ∀ (k : ℤ) (e : ℤ × ℤ),
      z2BaseDist G i₀ (k • e) ≤ |(k : ℝ)| * z2BaseDist G i₀ e := fun k e ↦ by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa [natCast_zsmul] using z2BaseDist_nsmul_le hper hconn i₀ n e
    · simpa [neg_smul, natCast_zsmul, z2BaseDist_neg hper i₀] using
        z2BaseDist_nsmul_le hper hconn i₀ n e
  have h1 := haxis x.1 (1, 0); have h2 := haxis x.2 (0, 1)
  rw [show x.1 • ((1 : ℤ), (0 : ℤ)) = (x.1, 0) by ext <;> simp] at h1
  rw [show x.2 • ((0 : ℤ), (1 : ℤ)) = (0, x.2) by ext <;> simp] at h2
  have hadd := z2BaseDist_add_le hper hconn i₀ (x.1, 0) (0, x.2)
  rw [show (x.1, 0) + (0, x.2) = x by ext <;> simp] at hadd
  have hbd1 := h1.trans (mul_le_mul_of_nonneg_left
    ((le_max_left _ _).trans (le_max_right _ _) : z2BaseDist G i₀ (1, 0) ≤ c₂) (abs_nonneg _))
  have hbd2 := h2.trans (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (le_max_right _ _) : z2BaseDist G i₀ (0, 1) ≤ c₂) (abs_nonneg _))
  calc z2BaseDist G i₀ x ≤ |(x.1 : ℝ)| * c₂ + |(x.2 : ℝ)| * c₂ := by linarith
    _ = c₂ * z2L1 x := by unfold z2L1 r2L1 z2Vec; ring

private lemma linear_le_z2BaseDist [Finite α] (hper : IsZ2Periodic G) (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) (i₀ : α) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℤ × ℤ, c₁ * z2L1 x ≤ z2BaseDist G i₀ x := by
  classical
  cases nonempty_fintype α
  let Rnat : ℕ := max 1 (Finset.univ.sup fun i : α ↦
    (hlf ((0, 0), i)).toFinset.sup fun w ↦ w.1.1.natAbs + w.1.2.natAbs)
  have hstep : ∀ {u v : (ℤ × ℤ) × α}, G.Adj u v → z2L1 (v.1 - u.1) ≤ (Rnat : ℝ) := by
    intro u v huv
    have hadj0 : G.Adj ((0, 0), u.2) (v.1 - u.1, v.2) := by
      have h := (hper (-u.1) u v).mpr huv; rwa [add_neg_cancel, ← sub_eq_add_neg] at h
    have hle1 : (v.1 - u.1).1.natAbs + (v.1 - u.1).2.natAbs ≤
        (hlf ((0, 0), u.2)).toFinset.sup fun w ↦ w.1.1.natAbs + w.1.2.natAbs :=
      Finset.le_sup (f := fun w : (ℤ × ℤ) × α ↦ w.1.1.natAbs + w.1.2.natAbs)
        ((hlf ((0, 0), u.2)).mem_toFinset.mpr hadj0)
    have hle2 := Finset.le_sup (f := fun i : α ↦
      (hlf ((0, 0), i)).toFinset.sup fun w ↦ w.1.1.natAbs + w.1.2.natAbs) (Finset.mem_univ u.2)
    rw [z2L1_eq_natAbs]; exact_mod_cast (hle1.trans hle2).trans (le_max_right _ _)
  have hR : (0 : ℝ) < Rnat := by positivity
  refine ⟨1 / (Rnat : ℝ), one_div_pos.mpr hR, fun x ↦ ?_⟩
  rw [one_div, inv_mul_le_iff₀ hR, mul_comm]
  obtain ⟨w, hw⟩ := (hconn ((0, 0), i₀) (x, i₀)).exists_walk_length_eq_dist
  have hwalk : ∀ {a b : (ℤ × ℤ) × α} (p : G.Walk a b),
      z2L1 (b.1 - a.1) ≤ (p.length : ℝ) * Rnat := fun p ↦ by
    induction p with
    | nil => simp [z2L1_zero]
    | @cons a b c hadj p ih =>
      rw [Walk.length_cons, Nat.cast_succ, add_mul, one_mul,
        show c.1 - a.1 = (b.1 - a.1) + (c.1 - b.1) by abel]
      exact (z2L1_add_le _ _).trans (by linarith [hstep hadj])
  calc z2L1 x = z2L1 (x - (0, 0)) := by rw [show x - (0, 0) = x by ext <;> simp]
    _ ≤ (w.length : ℝ) * Rnat := hwalk w
    _ = z2BaseDist G i₀ x * Rnat := by rw [hw]; rfl

end BaseDistance

section FeketeNorm

private lemma tendsto_two_zpow_neg :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).congr
    fun m ↦ by simp [inv_pow]

private lemma tendsto_dyadic_floor (r : ℝ) :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ)) * (⌊(2 : ℝ) ^ m * r⌋ : ℝ)) atTop (nhds r) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_two_zpow_neg
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  have hfl : |(⌊(2 : ℝ) ^ m * r⌋ : ℝ) - (2 : ℝ) ^ m * r| ≤ 1 := abs_le.mpr
    ⟨by linarith [Int.lt_floor_add_one ((2 : ℝ) ^ m * r)],
     by linarith [Int.floor_le ((2 : ℝ) ^ m * r)]⟩
  have heq : (2 : ℝ) ^ (-(m : ℤ)) * (⌊(2 : ℝ) ^ m * r⌋ : ℝ) - r =
      (2 : ℝ) ^ (-(m : ℤ)) * ((⌊(2 : ℝ) ^ m * r⌋ : ℝ) - (2 : ℝ) ^ m * r) := by
    rw [mul_sub, ← mul_assoc, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero m (by norm_num)), one_mul]
  rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos h2m]
  simpa using mul_le_mul_of_nonneg_left hfl h2m.le

private noncomputable def dyadicPt (m : ℕ) (v : ℝ × ℝ) : ℤ × ℤ :=
  (⌊(2 : ℝ) ^ m * v.1⌋, ⌊(2 : ℝ) ^ m * v.2⌋)

private lemma tendsto_dyadicPt_vec (v : ℝ × ℝ) :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ)) • z2Vec (dyadicPt m v)) atTop (nhds v) := by
  rw [← Prod.mk.eta (p := v), nhds_prod_eq]
  exact ((tendsto_dyadic_floor v.1).prodMk (tendsto_dyadic_floor v.2)).congr fun _ ↦ rfl

variable {α : Type*} {G : SimpleGraph ((ℤ × ℤ) × α)}

private lemma subadditive_z2BaseDist (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (x : ℤ × ℤ) : Subadditive (fun n : ℕ ↦ z2BaseDist G i₀ (n • x)) := fun m n ↦ by
  change z2BaseDist G i₀ ((m + n) • x) ≤ z2BaseDist G i₀ (m • x) + z2BaseDist G i₀ (n • x)
  rw [add_nsmul]; exact z2BaseDist_add_le hper hconn i₀ _ _

/-- The directional Fekete asymptotic graph distance
$\lim_{n \to \infty} d_G((0, i_0), (nx, i_0)) / n$ on a connected $\mathbb{Z}^2$-periodic simple
graph `G` with base fiber `i₀`. -/
noncomputable def feketeZ2 (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (x : ℤ × ℤ) : ℝ :=
  (subadditive_z2BaseDist hper hconn i₀ x).lim

/-- Convergence of the scaled shortest-path distance `G.dist ((0, 0), i₀) (n • x, i₀) / n` to
`PaperLib.SimpleGraph.feketeZ2 hper hconn i₀ x`. -/
theorem tendsto_feketeZ2 (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) (x : ℤ × ℤ) :
    Tendsto (fun n : ℕ ↦ (G.dist ((0, 0), i₀) (n • x, i₀) : ℝ) / (n : ℝ)) atTop
      (nhds (feketeZ2 hper hconn i₀ x)) :=
  (subadditive_z2BaseDist hper hconn i₀ x).tendsto_lim
    ⟨0, by rintro _ ⟨_, rfl⟩; exact div_nonneg (z2BaseDist_nonneg G i₀ _) (Nat.cast_nonneg _)⟩

/-- The directional Fekete limit never exceeds `(G.dist ((0, 0), i₀) (x, i₀) : ℝ)`. -/
theorem feketeZ2_le (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) (x : ℤ × ℤ) :
    feketeZ2 hper hconn i₀ x ≤ (G.dist ((0, 0), i₀) (x, i₀) : ℝ) := by
  have h := (subadditive_z2BaseDist hper hconn i₀ x).lim_le_div
    ⟨0, by rintro _ ⟨_, rfl⟩; exact div_nonneg (z2BaseDist_nonneg G i₀ _) (Nat.cast_nonneg _)⟩
    one_ne_zero
  simpa [feketeZ2, z2BaseDist] using h

/-- Nonnegativity of `PaperLib.SimpleGraph.feketeZ2`. -/
theorem feketeZ2_nonneg (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) (x : ℤ × ℤ) :
    0 ≤ feketeZ2 hper hconn i₀ x :=
  ge_of_tendsto (tendsto_feketeZ2 hper hconn i₀ x)
    (Eventually.of_forall fun _ ↦ div_nonneg (z2BaseDist_nonneg G i₀ _) (Nat.cast_nonneg _))

/-- Symmetry `feketeZ2 hper hconn i₀ (-x) = feketeZ2 hper hconn i₀ x`. -/
theorem feketeZ2_neg (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) (x : ℤ × ℤ) :
    feketeZ2 hper hconn i₀ (-x) = feketeZ2 hper hconn i₀ x :=
  tendsto_nhds_unique ((tendsto_feketeZ2 hper hconn i₀ (-x)).congr fun n ↦ by
    rw [smul_neg]; exact congrArg (· / (n : ℝ)) (z2BaseDist_neg hper i₀ _))
    (tendsto_feketeZ2 hper hconn i₀ x)

/-- Positive integer homogeneity `feketeZ2 hper hconn i₀ (k • x) = k * feketeZ2 hper hconn i₀ x`.
-/
theorem feketeZ2_nsmul (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) (k : ℕ)
    (x : ℤ × ℤ) :
    feketeZ2 hper hconn i₀ (k • x) = (k : ℝ) * feketeZ2 hper hconn i₀ x := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [zero_smul, Nat.cast_zero, zero_mul]
    exact tendsto_nhds_unique (tendsto_feketeZ2 hper hconn i₀ 0) (tendsto_const_nhds.congr
      fun n ↦ by simp [show (0 : ℤ × ℤ) = (0, 0) from rfl])
  · have hcomp := ((tendsto_feketeZ2 hper hconn i₀ x).comp (tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun n hn ↦ Nat.le_trans hn (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk))⟩)).const_mul
      (k : ℝ)
    refine tendsto_nhds_unique (tendsto_feketeZ2 hper hconn i₀ (k • x))
      (hcomp.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩))
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk; dsimp only [Function.comp_def]
    rw [show n • (k • x) = (k * n) • x by rw [← smul_assoc, smul_eq_mul, mul_comm k n, mul_nsmul],
      Nat.cast_mul]; field_simp [hk0]

/-- Subadditivity of `PaperLib.SimpleGraph.feketeZ2`. -/
theorem feketeZ2_add_le (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) (x y : ℤ × ℤ) :
    feketeZ2 hper hconn i₀ (x + y) ≤ feketeZ2 hper hconn i₀ x + feketeZ2 hper hconn i₀ y := by
  refine le_of_tendsto_of_tendsto (tendsto_feketeZ2 hper hconn i₀ (x + y))
    ((tendsto_feketeZ2 hper hconn i₀ x).add (tendsto_feketeZ2 hper hconn i₀ y)) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [← add_div, smul_add]
  exact div_le_div_of_nonneg_right (z2BaseDist_add_le hper hconn i₀ _ _) (Nat.cast_nonneg n)

private lemma feketeZ2_bounds (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    {c₁ c₂ : ℝ} (hc₁ : ∀ x : ℤ × ℤ, c₁ * z2L1 x ≤ z2BaseDist G i₀ x)
    (hc₂ : ∀ x : ℤ × ℤ, z2BaseDist G i₀ x ≤ c₂ * z2L1 x) (x : ℤ × ℤ) :
    c₁ * z2L1 x ≤ feketeZ2 hper hconn i₀ x ∧ feketeZ2 hper hconn i₀ x ≤ c₂ * z2L1 x := by
  have hseq : ∀ n : ℕ, 1 ≤ n → c₁ * z2L1 x ≤ z2BaseDist G i₀ (n • x) / (n : ℝ) ∧
      z2BaseDist G i₀ (n • x) / (n : ℝ) ≤ c₂ * z2L1 x := fun n hn ↦ by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hL1 := z2L1_nsmul n x
    refine ⟨(le_div_iff₀ hn0).mpr ?_, (div_le_iff₀ hn0).mpr ?_⟩
    · rw [mul_comm (c₁ * z2L1 x), ← mul_assoc, mul_comm (n : ℝ) c₁, mul_assoc, ← hL1]
      exact hc₁ (n • x)
    · rw [mul_comm (c₂ * z2L1 x), ← mul_assoc, mul_comm (n : ℝ) c₂, mul_assoc, ← hL1]
      exact hc₂ (n • x)
  exact ⟨ge_of_tendsto (tendsto_feketeZ2 hper hconn i₀ x)
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hseq n hn).1),
    le_of_tendsto (tendsto_feketeZ2 hper hconn i₀ x)
      ((eventually_ge_atTop 1).mono fun n hn ↦ (hseq n hn).2)⟩

private noncomputable def dyadicApprox (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (m : ℕ) (v : ℝ × ℝ) : ℝ :=
  (2 : ℝ) ^ (-(m : ℤ)) * feketeZ2 hper hconn i₀ (dyadicPt m v)

private lemma feketeZ2_abs_sub_le (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    {c₂ : ℝ} (hc₂ : ∀ x : ℤ × ℤ, z2BaseDist G i₀ x ≤ c₂ * z2L1 x) (x y : ℤ × ℤ) :
    |feketeZ2 hper hconn i₀ x - feketeZ2 hper hconn i₀ y| ≤ c₂ * z2L1 (x - y) := by
  have hxy := feketeZ2_add_le hper hconn i₀ y (x - y); rw [add_sub_cancel] at hxy
  have hyx := feketeZ2_add_le hper hconn i₀ x (y - x); rw [add_sub_cancel] at hyx
  rw [← feketeZ2_neg hper hconn i₀ (y - x), neg_sub] at hyx
  have hbd := (feketeZ2_le hper hconn i₀ (x - y)).trans (hc₂ (x - y))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_int_le_one {z : ℤ} (hlo : (-2 : ℝ) < z) (hhi : (z : ℝ) < 2) : |(z : ℝ)| ≤ 1 := by
  have hz1 : (-2 : ℤ) < z := by exact_mod_cast hlo
  have hz2 : z < (2 : ℤ) := by exact_mod_cast hhi
  exact abs_le.mpr ⟨by exact_mod_cast (by omega : (-1 : ℤ) ≤ z),
    by exact_mod_cast (by omega : z ≤ 1)⟩

private lemma dyadicApprox_step_dist (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    {c₂ : ℝ} (hc₂ : ∀ x : ℤ × ℤ, z2BaseDist G i₀ x ≤ c₂ * z2L1 x) (m : ℕ) (v : ℝ × ℝ) :
    Dist.dist (dyadicApprox hper hconn i₀ m v) (dyadicApprox hper hconn i₀ (m + 1) v) ≤
      (2 * c₂) / 2 / (2 : ℝ) ^ m := by
  have hc₂0 : 0 ≤ c₂ := by
    have h0 := hc₂ (1, 0); rw [show z2L1 (1, 0) = 1 by simp [z2L1, r2L1, z2Vec], mul_one] at h0
    exact (z2BaseDist_nonneg G i₀ _).trans h0
  have h1 : ∀ r : ℝ, |((⌊2 * r⌋ - 2 * ⌊r⌋ : ℤ) : ℝ)| ≤ 1 := fun r ↦ abs_int_le_one
    (by push_cast; linarith [Int.floor_le r, Int.lt_floor_add_one (2 * r)])
    (by push_cast; linarith [Int.floor_le (2 * r), Int.lt_floor_add_one r])
  have hstepL1 : z2L1 (2 • dyadicPt m v - dyadicPt (m + 1) v) ≤ 2 := by
    rw [← z2L1_neg, neg_sub]
    simp only [z2L1, r2L1, z2Vec, dyadicPt, Prod.fst_sub, Prod.snd_sub, two_smul, Prod.fst_add,
      Prod.snd_add, pow_succ', mul_assoc, Int.cast_sub, Int.cast_add]
    have hx := h1 ((2 : ℝ) ^ m * v.1); have hy := h1 ((2 : ℝ) ^ m * v.2); push_cast at hx hy
    have hrx : (⌊(2 : ℝ) ^ m * v.1⌋ : ℝ) + ⌊(2 : ℝ) ^ m * v.1⌋ = 2 * ⌊(2 : ℝ) ^ m * v.1⌋ := by ring
    have hry : (⌊(2 : ℝ) ^ m * v.2⌋ : ℝ) + ⌊(2 : ℝ) ^ m * v.2⌋ = 2 * ⌊(2 : ℝ) ^ m * v.2⌋ := by ring
    rw [hrx, hry]; linarith
  rw [Real.dist_eq, dyadicApprox, dyadicApprox]
  have hpow : (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by positivity
  have h2f : (2 : ℝ) * feketeZ2 hper hconn i₀ (dyadicPt m v) =
      feketeZ2 hper hconn i₀ (2 • dyadicPt m v) := by
    simpa using (feketeZ2_nsmul hper hconn i₀ 2 (dyadicPt m v)).symm
  rw [hpow, mul_assoc, mul_left_comm (2 : ℝ), h2f, ← mul_sub, abs_mul, abs_of_pos h2m]
  have hsub := (feketeZ2_abs_sub_le hper hconn i₀ hc₂ _ _).trans
    (mul_le_mul_of_nonneg_left hstepL1 hc₂0)
  have hle := mul_le_mul_of_nonneg_left hsub h2m.le
  rw [show (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (2 ^ m)⁻¹ * 2⁻¹ by
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one, zpow_neg,
      zpow_natCast]] at hle ⊢
  exact hle.trans_eq (by ring)

/-- The continuous homogeneous extension of `PaperLib.SimpleGraph.feketeZ2` to `ℝ × ℝ`, defined
by dyadic rational approximation. -/
noncomputable def feketeNorm (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (v : ℝ × ℝ) : ℝ :=
  limUnder atTop (fun m : ℕ ↦ dyadicApprox hper hconn i₀ m v)

private lemma tendsto_feketeNorm (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (v : ℝ × ℝ) :
    Tendsto (fun m : ℕ ↦ dyadicApprox hper hconn i₀ m v) atTop
      (nhds (feketeNorm hper hconn i₀ v)) := by
  obtain ⟨c₂, _, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
  exact (cauchySeq_of_le_geometric_two
    (dyadicApprox_step_dist hper hconn i₀ hc₂ · v)).tendsto_limUnder

/-- Restriction of `PaperLib.SimpleGraph.feketeNorm` to integer lattice points agrees with
`PaperLib.SimpleGraph.feketeZ2`. -/
theorem feketeNorm_cast (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) (x : ℤ × ℤ) :
    feketeNorm hper hconn i₀ ((x.1 : ℝ), (x.2 : ℝ)) = feketeZ2 hper hconn i₀ x := by
  refine tendsto_nhds_unique (tendsto_feketeNorm hper hconn i₀ (z2Vec x))
    (tendsto_const_nhds.congr fun m ↦ ?_)
  have hpt : dyadicPt m (z2Vec x) = (2 ^ m) • x := by
    have hfl : ∀ k : ℤ, ⌊(2 : ℝ) ^ m * (k : ℝ)⌋ = (2 ^ m : ℕ) • k := fun k ↦ by
      rw [show (2 : ℝ) ^ m * (k : ℝ) = ((((2 ^ m : ℕ) • k : ℤ) : ℝ)) by simp, Int.floor_intCast]
    ext <;> simp only [dyadicPt, z2Vec] <;> [exact hfl x.1; exact hfl x.2]
  rw [dyadicApprox, hpt, feketeZ2_nsmul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero m (by norm_num))]

private lemma feketeNorm_z2Vec (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (x : ℤ × ℤ) : feketeNorm hper hconn i₀ (z2Vec x) = feketeZ2 hper hconn i₀ x :=
  feketeNorm_cast hper hconn i₀ x

/-- Nonnegativity of `PaperLib.SimpleGraph.feketeNorm`. -/
theorem feketeNorm_nonneg (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) (v : ℝ × ℝ) :
    0 ≤ feketeNorm hper hconn i₀ v :=
  ge_of_tendsto (tendsto_feketeNorm hper hconn i₀ v) (Eventually.of_forall fun _ ↦
    mul_nonneg (by positivity) (feketeZ2_nonneg hper hconn i₀ _))

/-- Subadditivity (triangle inequality) of `PaperLib.SimpleGraph.feketeNorm`. -/
theorem feketeNorm_add_le (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (u v : ℝ × ℝ) :
    feketeNorm hper hconn i₀ (u + v) ≤
      feketeNorm hper hconn i₀ u + feketeNorm hper hconn i₀ v := by
  obtain ⟨c₂, _, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
  have h1 : ∀ a b : ℝ, |((⌊a + b⌋ - (⌊a⌋ + ⌊b⌋) : ℤ) : ℝ)| ≤ 1 := fun a b ↦ abs_int_le_one
    (by push_cast; linarith [Int.floor_le a, Int.floor_le b, Int.lt_floor_add_one (a + b)])
    (by push_cast; linarith [Int.floor_le (a + b), Int.lt_floor_add_one a, Int.lt_floor_add_one b])
  refine le_of_tendsto_of_tendsto (tendsto_feketeNorm hper hconn i₀ (u + v)) (by
    simpa using ((tendsto_feketeNorm hper hconn i₀ u).add (tendsto_feketeNorm hper hconn i₀ v)).add
      (tendsto_two_zpow_neg.const_mul (2 * c₂))) (Eventually.of_forall fun m ↦ ?_)
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  have hd_sub : z2L1 (dyadicPt m (u + v) - (dyadicPt m u + dyadicPt m v)) ≤ 2 := by
    simp only [z2L1, r2L1, z2Vec, dyadicPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, mul_add, Int.cast_sub, Int.cast_add]
    have hx := h1 ((2 : ℝ) ^ m * u.1) ((2 : ℝ) ^ m * v.1)
    have hy := h1 ((2 : ℝ) ^ m * u.2) ((2 : ℝ) ^ m * v.2); push_cast at hx hy; linarith
  have h1' := feketeZ2_add_le hper hconn i₀ (dyadicPt m u + dyadicPt m v)
    (dyadicPt m (u + v) - (dyadicPt m u + dyadicPt m v)); rw [add_sub_cancel] at h1'
  have h2' := feketeZ2_add_le hper hconn i₀ (dyadicPt m u) (dyadicPt m v)
  have h3' := (feketeZ2_le hper hconn i₀
    (dyadicPt m (u + v) - (dyadicPt m u + dyadicPt m v))).trans (hc₂ _)
  have htri := mul_le_mul_of_nonneg_left (by nlinarith : feketeZ2 hper hconn i₀
    (dyadicPt m (u + v)) ≤ feketeZ2 hper hconn i₀ (dyadicPt m u) +
      feketeZ2 hper hconn i₀ (dyadicPt m v) + 2 * c₂) h2m.le
  simp only [dyadicApprox]
  rw [show 2 * c₂ * ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ (-(m : ℤ)) * (2 * c₂) by
    rw [zpow_neg, zpow_natCast, mul_comm]]
  linarith

/-- Symmetry `feketeNorm hper hconn i₀ (-v) = feketeNorm hper hconn i₀ v`. -/
theorem feketeNorm_neg (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) (v : ℝ × ℝ) :
    feketeNorm hper hconn i₀ (-v) = feketeNorm hper hconn i₀ v := by
  obtain ⟨c₂, hc₂pos, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
  have h1 : ∀ r : ℝ, |((⌊-r⌋ + ⌊r⌋ : ℤ) : ℝ)| ≤ 1 := fun r ↦ abs_int_le_one
    (by push_cast; linarith [Int.lt_floor_add_one (-r), Int.lt_floor_add_one r])
    (by push_cast; linarith [Int.floor_le (-r), Int.floor_le r])
  have heq := tendsto_nhds_unique
    (((tendsto_feketeNorm hper hconn i₀ (-v)).sub (tendsto_feketeNorm hper hconn i₀ v)).abs)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_two_zpow_neg.const_mul (2 * c₂)) (fun _ ↦ abs_nonneg _) fun m ↦ ?_)
  · linarith [abs_eq_zero.mp heq]
  · have h2m : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    have hdL1 : z2L1 (dyadicPt m (-v) + dyadicPt m v) ≤ 2 := by
      simp only [z2L1, r2L1, z2Vec, dyadicPt, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
        Prod.snd_neg, mul_neg, Int.cast_add]
      have hx := h1 ((2 : ℝ) ^ m * v.1); have hy := h1 ((2 : ℝ) ^ m * v.2); push_cast at hx hy
      linarith
    simp only [dyadicApprox]
    rw [← feketeZ2_neg hper hconn i₀ (dyadicPt m v), ← mul_sub, abs_mul, abs_of_pos h2m]
    have hsub := feketeZ2_abs_sub_le hper hconn i₀ hc₂ (dyadicPt m (-v)) (-dyadicPt m v)
    rw [sub_neg_eq_add] at hsub
    have hmul := mul_le_mul_of_nonneg_left (hsub.trans (mul_le_mul_of_nonneg_left hdL1 hc₂pos.le))
      h2m.le
    rw [show 2 * c₂ * ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ (-(m : ℤ)) * (2 * c₂) by
      rw [zpow_neg, zpow_natCast, mul_comm]]
    linarith

private lemma feketeNorm_bounds (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    {c₁ c₂ : ℝ} (hc₁ : ∀ x : ℤ × ℤ, c₁ * z2L1 x ≤ z2BaseDist G i₀ x)
    (hc₂ : ∀ x : ℤ × ℤ, z2BaseDist G i₀ x ≤ c₂ * z2L1 x) (v : ℝ × ℝ) :
    c₁ * r2L1 v ≤ feketeNorm hper hconn i₀ v ∧ feketeNorm hper hconn i₀ v ≤ c₂ * r2L1 v := by
  have hL1 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ)) * z2L1 (dyadicPt m v))
      atTop (nhds (r2L1 v)) := ((continuous_r2L1.tendsto v).comp (tendsto_dyadicPt_vec v)).congr
    fun m ↦ by simp [z2L1, r2L1_smul]
  refine ⟨le_of_tendsto_of_tendsto (hL1.const_mul c₁) (tendsto_feketeNorm hper hconn i₀ v)
      (Eventually.of_forall fun m ↦ ?_),
    le_of_tendsto_of_tendsto (tendsto_feketeNorm hper hconn i₀ v) (hL1.const_mul c₂)
      (Eventually.of_forall fun m ↦ ?_)⟩ <;>
    [have h := mul_le_mul_of_nonneg_left (feketeZ2_bounds hper hconn i₀ hc₁ hc₂ (dyadicPt m v)).1
      (by positivity : 0 ≤ (2 : ℝ) ^ (-(m : ℤ)));
     have h := mul_le_mul_of_nonneg_left (feketeZ2_bounds hper hconn i₀ hc₁ hc₂ (dyadicPt m v)).2
      (by positivity : 0 ≤ (2 : ℝ) ^ (-(m : ℤ)))] <;> dsimp only [dyadicApprox] <;> linarith

private lemma feketeNorm_abs_sub_le (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    {c₂ : ℝ} (hc₂ : ∀ x : ℤ × ℤ, z2BaseDist G i₀ x ≤ c₂ * z2L1 x) (u v : ℝ × ℝ) :
    |feketeNorm hper hconn i₀ u - feketeNorm hper hconn i₀ v| ≤ c₂ * r2L1 (u - v) := by
  have htri₁ := feketeNorm_add_le hper hconn i₀ v (u - v); rw [add_sub_cancel] at htri₁
  have htri₂ := feketeNorm_add_le hper hconn i₀ u (v - u); rw [add_sub_cancel] at htri₂
  rw [← feketeNorm_neg hper hconn i₀ (v - u), neg_sub] at htri₂
  have hbd := (feketeNorm_bounds hper hconn i₀ (c₁ := 0) (fun x ↦ by
    simpa using z2BaseDist_nonneg G i₀ x) hc₂ (u - v)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Continuity of `PaperLib.SimpleGraph.feketeNorm` on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_feketeNorm (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) :
    Continuous (feketeNorm hper hconn i₀) := by
  obtain ⟨c₂, hc₂pos, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
  rw [continuous_iff_continuousAt]; intro u; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε / (2 * c₂), div_pos hε (by positivity), fun {v} hv ↦ ?_⟩
  have hv' : |v.1 - u.1| < ε / (2 * c₂) ∧ |v.2 - u.2| < ε / (2 * c₂) := by
    simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hv
  have hr2 : r2L1 (v - u) < ε / c₂ := by
    simp only [r2L1, Prod.fst_sub, Prod.snd_sub]
    linarith [hv'.1, hv'.2, show ε / (2 * c₂) + ε / (2 * c₂) = ε / c₂ by ring]
  rw [Real.dist_eq]
  exact (feketeNorm_abs_sub_le hper hconn i₀ hc₂ v u).trans_lt
    ((mul_lt_mul_of_pos_left hr2 hc₂pos).trans_eq (mul_div_cancel₀ ε hc₂pos.ne'))

private lemma feketeNorm_dyadic_mul (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (k : ℕ) (v : ℝ × ℝ) :
    feketeNorm hper hconn i₀ ((2 : ℝ) ^ k • v) = (2 : ℝ) ^ k * feketeNorm hper hconn i₀ v := by
  have heq : (fun m : ℕ ↦ dyadicApprox hper hconn i₀ m ((2 : ℝ) ^ k • v)) =
      fun m : ℕ ↦ (2 : ℝ) ^ k * dyadicApprox hper hconn i₀ (m + k) v := by
    ext m; have hpt : dyadicPt m ((2 : ℝ) ^ k • v) = dyadicPt (m + k) v := by
      ext <;> simp [dyadicPt, pow_add, mul_assoc, mul_left_comm ((2 : ℝ) ^ m)]
    simp only [dyadicApprox, hpt]
    rw [← mul_assoc, Nat.cast_add, neg_add, zpow_add₀ (by norm_num),
      show (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℤ) by simp, mul_left_comm ((2 : ℝ) ^ (k : ℤ)),
      ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  exact tendsto_nhds_unique ((tendsto_feketeNorm hper hconn i₀ ((2 : ℝ) ^ k • v)).congr
    (congrFun heq))
    (((tendsto_feketeNorm hper hconn i₀ v).comp (tendsto_add_atTop_nat k)).const_mul _)

private lemma feketeNorm_nat_smul (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (k : ℕ) (w : ℝ × ℝ) :
    feketeNorm hper hconn i₀ ((k : ℝ) • w) = (k : ℝ) * feketeNorm hper hconn i₀ w := by
  have hle : ∀ (m : ℕ) (u : ℝ × ℝ),
      feketeNorm hper hconn i₀ ((m : ℝ) • u) ≤ (m : ℝ) * feketeNorm hper hconn i₀ u := fun m u ↦ by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, zero_mul]
      obtain ⟨c₂, _, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
      simpa [r2L1] using (feketeNorm_bounds hper hconn i₀ (c₁ := 0) (fun x ↦ by
        simpa using z2BaseDist_nonneg G i₀ x) hc₂ 0).2
    | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul]
      exact (feketeNorm_add_le hper hconn i₀ _ _).trans (add_le_add ih le_rfl)
  refine le_antisymm (hle k w) ?_
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k ≤ 2 ^ r := ⟨k, Nat.le_of_lt (Nat.lt_pow_self (by norm_num))⟩
  have hsplit : (2 : ℝ) ^ r • w = (k : ℝ) • w + ((2 ^ r - k : ℕ) : ℝ) • w := by
    rw [← add_smul, ← Nat.cast_add, Nat.add_sub_of_le hr, Nat.cast_pow, Nat.cast_ofNat]
  have htri := feketeNorm_add_le hper hconn i₀ ((k : ℝ) • w) (((2 ^ r - k : ℕ) : ℝ) • w)
  rw [← hsplit, feketeNorm_dyadic_mul hper hconn i₀ r w] at htri
  have hcast : ((2 ^ r - k : ℕ) : ℝ) = (2 : ℝ) ^ r - (k : ℝ) := by
    rw [Nat.cast_sub hr, Nat.cast_pow, Nat.cast_ofNat]
  have hrem : feketeNorm hper hconn i₀ (((2 ^ r - k : ℕ) : ℝ) • w) ≤
      ((2 : ℝ) ^ r - (k : ℝ)) * feketeNorm hper hconn i₀ w := by
    rw [← hcast]; exact hle (2 ^ r - k) w
  nlinarith

/-- Absolute homogeneity `feketeNorm hper hconn i₀ (t • v) = |t| * feketeNorm hper hconn i₀ v`.
-/
theorem feketeNorm_smul (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (t : ℝ) (v : ℝ × ℝ) :
    feketeNorm hper hconn i₀ (t • v) = |t| * feketeNorm hper hconn i₀ v := by
  have hdyadic : ∀ (m : ℕ) (w : ℝ × ℝ),
      feketeNorm hper hconn i₀ ((2 : ℝ) ^ (-(m : ℤ)) • w) =
        (2 : ℝ) ^ (-(m : ℤ)) * feketeNorm hper hconn i₀ w := fun m w ↦ by
    have hmul := feketeNorm_dyadic_mul hper hconn i₀ m ((2 : ℝ) ^ (-(m : ℤ)) • w)
    rw [smul_smul, show (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = 1 by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero m (by norm_num))], one_smul] at hmul
    rw [hmul, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero m (by norm_num))]
  have hnonneg : ∀ (s : ℝ), 0 ≤ s → ∀ w : ℝ × ℝ,
      feketeNorm hper hconn i₀ (s • w) = s * feketeNorm hper hconn i₀ w := fun s hs w ↦ by
    let q : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (-(m : ℤ)) * (⌊(2 : ℝ) ^ m * s⌋ : ℝ)
    have hq_eq : ∀ m : ℕ, feketeNorm hper hconn i₀ (q m • w) =
        q m * feketeNorm hper hconn i₀ w := fun m ↦ by
      let k : ℕ := ⌊(2 : ℝ) ^ m * s⌋.toNat
      have hk : (⌊(2 : ℝ) ^ m * s⌋ : ℝ) = (k : ℝ) := by
        have hz : ⌊(2 : ℝ) ^ m * s⌋ = (k : ℤ) :=
          (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))).symm
        exact_mod_cast hz
      rw [show q m • w = (2 : ℝ) ^ (-(m : ℤ)) • ((k : ℝ) • w) by simp [q, hk, smul_smul],
        hdyadic m, feketeNorm_nat_smul hper hconn i₀ k w]; simp [q, hk, mul_assoc]
    exact tendsto_nhds_unique ((((continuous_feketeNorm hper hconn i₀).tendsto (s • w)).comp
      ((tendsto_dyadic_floor s).smul_const w)).congr hq_eq) ((tendsto_dyadic_floor s).mul_const _)
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact hnonneg t ht v
  · rw [abs_of_nonpos ht, show t • v = -((-t) • v) by rw [neg_smul, neg_neg],
      feketeNorm_neg hper hconn i₀]; exact hnonneg (-t) (neg_nonneg.mpr ht) v

/-- `PaperLib.SimpleGraph.feketeNorm` vanishes at the origin `0 : ℝ × ℝ`. -/
theorem feketeNorm_zero (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) :
    feketeNorm hper hconn i₀ 0 = 0 := by
  simpa using feketeNorm_smul hper hconn i₀ 0 0

/-- Equivalence bounds for `PaperLib.SimpleGraph.feketeNorm` against the $\ell_\infty$ and
$\ell_1$ norms on `ℝ × ℝ`. -/
theorem exists_feketeNorm_bounds [Finite α] (hper : IsZ2Periodic G) (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) (i₀ : α) :
    ∃ R L : ℝ, 1 ≤ R ∧ 1 ≤ L ∧ ∀ v : ℝ × ℝ,
      (1 / R) * max |v.1| |v.2| ≤ feketeNorm hper hconn i₀ v ∧
        feketeNorm hper hconn i₀ v ≤ L * (|v.1| + |v.2|) := by
  obtain ⟨c₁, hc₁pos, hc₁⟩ := linear_le_z2BaseDist (G := G) hper hconn hlf i₀
  obtain ⟨c₂, _, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
  let R : ℝ := max 1 (1 / c₁); let L : ℝ := max 1 c₂
  refine ⟨R, L, le_max_left _ _, le_max_left _ _, fun v ↦ ?_⟩
  have hbd := feketeNorm_bounds hper hconn i₀ hc₁ hc₂ v
  have hR_le : 1 / R ≤ c₁ := by
    rw [one_div, inv_le_comm₀ (by positivity) hc₁pos]
    exact (le_max_right 1 (1 / c₁)).trans_eq' (one_div c₁)
  have hmax_le : max |v.1| |v.2| ≤ r2L1 v :=
    max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  exact ⟨(mul_le_mul hR_le hmax_le (by positivity) hc₁pos.le).trans hbd.1,
    hbd.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (r2L1_nonneg v))⟩

/-- Nondegeneracy (definiteness) of `PaperLib.SimpleGraph.feketeNorm`: it vanishes at `v` iff
`v = 0`. -/
theorem feketeNorm_eq_zero_iff [Finite α] (hper : IsZ2Periodic G) (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) (i₀ : α) (v : ℝ × ℝ) :
    feketeNorm hper hconn i₀ v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ feketeNorm_zero hper hconn i₀⟩
  obtain ⟨R, _, hR, _, hbd⟩ := exists_feketeNorm_bounds hper hconn hlf i₀
  have h0 : max |v.1| |v.2| ≤ 0 := nonpos_of_mul_nonpos_right (hv ▸ (hbd v).1) (by positivity)
  exact Prod.ext
    (abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h0) (abs_nonneg _)))
    (abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans h0) (abs_nonneg _)))

/-- Uniqueness of `PaperLib.SimpleGraph.feketeNorm`: any continuous positively homogeneous
function on `ℝ × ℝ` agreeing with `PaperLib.SimpleGraph.feketeZ2` on `ℤ × ℤ` equals
`PaperLib.SimpleGraph.feketeNorm`. -/
theorem feketeNorm_unique (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    {N : ℝ × ℝ → ℝ} (hcont : Continuous N)
    (hsmul : ∀ (t : ℝ) (v : ℝ × ℝ), 0 ≤ t → N (t • v) = t * N v)
    (hcast : ∀ x : ℤ × ℤ, N ((x.1 : ℝ), (x.2 : ℝ)) = feketeZ2 hper hconn i₀ x) :
    N = feketeNorm hper hconn i₀ := by
  ext v
  refine tendsto_nhds_unique ((hcont.tendsto v).comp (tendsto_dyadicPt_vec v))
    ((tendsto_feketeNorm hper hconn i₀ v).congr fun m ↦ ?_)
  dsimp only [Function.comp_def, dyadicApprox]
  rw [hsmul _ _ (by positivity), ← hcast (dyadicPt m v)]; rfl

private lemma exists_good_rational_near (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    {c₂ ε : ℝ} (hc₂pos : 0 < c₂) (hc₂ : ∀ x : ℤ × ℤ, z2BaseDist G i₀ x ≤ c₂ * z2L1 x)
    (hε : 0 < ε) {v : ℝ × ℝ} (hv1 : feketeNorm hper hconn i₀ v = 1) :
    ∃ (w : ℤ × ℤ) (M : ℕ), M ≠ 0 ∧
      c₂ * r2L1 (v - ((w.1 : ℝ) / (M : ℝ), (w.2 : ℝ) / (M : ℝ))) < ε / 3 ∧
      z2BaseDist G i₀ w / (M : ℝ) < 1 + 2 * ε / 3 := by
  let δ : ℝ := ε / (3 * c₂)
  obtain ⟨q₁, hq₁⟩ := Rat.denseRange_cast.exists_dist_lt v.1 (by positivity : 0 < δ / 4)
  obtain ⟨q₂, hq₂⟩ := Rat.denseRange_cast.exists_dist_lt v.2 (by positivity : 0 < δ / 4)
  let N : ℕ := q₁.den * q₂.den; have hN : 0 < N := Nat.mul_pos q₁.den_pos q₂.den_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let z : ℤ × ℤ := (q₁.num * (q₂.den : ℤ), q₂.num * (q₁.den : ℤ))
  have hd₁ : (q₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_pos.ne'
  have hd₂ : (q₂.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_pos.ne'
  have hq1 : (q₁ : ℝ) = (z.1 : ℝ) / (N : ℝ) := by
    rw [← Rat.num_div_den q₁]; push_cast [z, N]; field_simp
  have hq2 : (q₂ : ℝ) = (z.2 : ℝ) / (N : ℝ) := by
    rw [← Rat.num_div_den q₂]; push_cast [z, N]; field_simp
  let q : ℝ × ℝ := ((z.1 : ℝ) / (N : ℝ), (z.2 : ℝ) / (N : ℝ))
  have hr_lt : r2L1 (v - q) < δ / 2 := by
    simp only [r2L1, Prod.fst_sub, Prod.snd_sub, q, ← hq1, ← hq2]
    linarith [show |v.1 - (q₁ : ℝ)| < δ / 4 by simpa [Real.dist_eq] using hq₁,
      show |v.2 - (q₂ : ℝ)| < δ / 4 by simpa [Real.dist_eq] using hq₂]
  have hc2r_lt : c₂ * r2L1 (v - q) < ε / 3 := by
    have h1 := mul_lt_mul_of_pos_left hr_lt hc₂pos
    have h2 : c₂ * (δ / 2) = ε / 6 := by simp only [δ]; field_simp; ring
    linarith
  have hfz : feketeZ2 hper hconn i₀ z < (N : ℝ) * (1 + ε / 3) := by
    have hdiff := feketeNorm_abs_sub_le hper hconn i₀ hc₂ q v; rw [← r2L1_neg, neg_sub] at hdiff
    have hνq : feketeNorm hper hconn i₀ q < 1 + ε / 3 := by linarith [abs_le.mp hdiff, hv1]
    have hq_eq : q = ((N : ℝ)⁻¹) • z2Vec z := by ext <;> simp [q, z2Vec, div_eq_inv_mul]
    have hsm := feketeNorm_smul hper hconn i₀ ((N : ℝ)⁻¹) (z2Vec z)
    rw [← hq_eq, abs_of_pos (inv_pos.mpr hNpos), feketeNorm_z2Vec] at hsm
    exact (inv_mul_lt_iff₀ hNpos).mp (by linarith)
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp ((tendsto_feketeZ2 hper hconn i₀ z).eventually
    (gt_mem_nhds (show feketeZ2 hper hconn i₀ z < (N : ℝ) * (1 + 2 * ε / 3) by
      nlinarith [show (1 : ℝ) ≤ N from by exact_mod_cast hN])))
  let p := max p₀ 1
  refine ⟨p • z, p * N, Nat.mul_ne_zero (by omega) hN.ne', ?_, ?_⟩
  · rwa [show (((p • z).1 : ℝ) / ((p * N : ℕ) : ℝ), ((p • z).2 : ℝ) / ((p * N : ℕ) : ℝ)) = q by
      ext <;> simp [q, nsmul_eq_mul, mul_div_mul_left _ _ (by positivity : (p : ℝ) ≠ 0)]]
  · rw [Nat.cast_mul, div_mul_eq_div_div, div_lt_iff₀ hNpos, mul_comm (1 + 2 * ε / 3) (N : ℝ)]
    exact hp₀ p (le_max_left _ _)

/-- Uniform `(1 + ε)`-multiplicative approximation of `G.dist ((0, 0), i₀) (x, i₀)` by
`PaperLib.SimpleGraph.feketeZ2`. -/
theorem feketeZ2_approx_of_eps [Finite α] (hper : IsZ2Periodic G) (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) (i₀ : α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℤ × ℤ,
      feketeZ2 hper hconn i₀ x ≤ (G.dist ((0, 0), i₀) (x, i₀) : ℝ) ∧
        (G.dist ((0, 0), i₀) (x, i₀) : ℝ) ≤ (1 + ε) * feketeZ2 hper hconn i₀ x + C := by
  obtain ⟨c₁, hc₁pos, hc₁⟩ := linear_le_z2BaseDist (G := G) hper hconn hlf i₀
  obtain ⟨c₂, hc₂pos, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
  let S : Set (ℝ × ℝ) := {v : ℝ × ℝ | feketeNorm hper hconn i₀ v = 1}
  have hS_compact : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_singleton.preimage (continuous_feketeNorm hper hconn i₀), by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨1 / c₁, fun v hv ↦ ?_⟩
      have hr : r2L1 v ≤ 1 / c₁ := (le_div_iff₀ hc₁pos).mpr (by
        linarith [(feketeNorm_bounds hper hconn i₀ hc₁ hc₂ v).1,
          show feketeNorm hper hconn i₀ v = 1 from hv])
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      change |v.1| ≤ 1 / c₁ ∧ |v.2| ≤ 1 / c₁; simp only [r2L1] at hr
      exact ⟨by linarith [abs_nonneg v.2], by linarith [abs_nonneg v.1]⟩⟩
  let U : (ℤ × ℤ) × ℕ → Set (ℝ × ℝ) := fun q ↦ if q.2 = 0 then ∅ else {v : ℝ × ℝ |
    c₂ * r2L1 (v - ((q.1.1 : ℝ) / (q.2 : ℝ), (q.1.2 : ℝ) / (q.2 : ℝ))) < ε / 3 ∧
    z2BaseDist G i₀ q.1 / (q.2 : ℝ) < 1 + 2 * ε / 3}
  have hU_open : ∀ q, IsOpen (U q) := fun q ↦ by
    by_cases hq : q.2 = 0; · simp [U, hq]
    simp only [U, hq, ↓reduceIte]
    have hcont : Continuous (fun v : ℝ × ℝ ↦
        c₂ * r2L1 (v - ((q.1.1 : ℝ) / (q.2 : ℝ), (q.1.2 : ℝ) / (q.2 : ℝ)))) :=
      continuous_const.mul (continuous_r2L1.comp (continuous_id.sub continuous_const))
    by_cases hbd : z2BaseDist G i₀ q.1 / (q.2 : ℝ) < 1 + 2 * ε / 3
    · simpa [hbd] using isOpen_lt hcont continuous_const
    · simp [hbd]
  obtain ⟨T, hT⟩ := hS_compact.elim_finite_subcover U hU_open fun v hv ↦ by
    obtain ⟨w, M, hM, h1, h2⟩ := exists_good_rational_near hper hconn i₀ hc₂pos hc₂ hε hv
    exact Set.mem_iUnion.mpr ⟨(w, M), by simpa [U, hM] using ⟨h1, h2⟩⟩
  let Mnat : ℕ := T.sup fun q ↦ q.1.1.natAbs + q.1.2.natAbs
  refine ⟨c₂ * (Mnat : ℝ), by positivity, fun x ↦ ⟨feketeZ2_le hper hconn i₀ x, ?_⟩⟩
  rcases eq_or_ne x (0, 0) with rfl | hx
  · change z2BaseDist G i₀ (0, 0) ≤ _; rw [z2BaseDist_zero]
    have h0 := feketeZ2_nonneg hper hconn i₀ (0, 0); positivity
  · have hxpos : 0 < z2L1 x := by
      have : x.1 ≠ 0 ∨ x.2 ≠ 0 := by by_contra h; push Not at h; exact hx (Prod.ext h.1 h.2)
      simp only [z2L1, r2L1, z2Vec]
      rcases this with h1 | h2 <;> [have h := abs_pos.mpr (Int.cast_ne_zero (α := ℝ).mpr h1);
        have h := abs_pos.mpr (Int.cast_ne_zero (α := ℝ).mpr h2)] <;>
        linarith [abs_nonneg (x.1 : ℝ), abs_nonneg (x.2 : ℝ)]
    let t : ℝ := feketeZ2 hper hconn i₀ x
    have htpos : 0 < t := (mul_pos hc₁pos hxpos).trans_le
      (feketeZ2_bounds hper hconn i₀ hc₁ hc₂ x).1
    let v : ℝ × ℝ := (t⁻¹) • z2Vec x
    have hvT := hT (show v ∈ S by
      change feketeNorm hper hconn i₀ ((t⁻¹) • z2Vec x) = 1
      rw [feketeNorm_smul, feketeNorm_z2Vec, abs_of_pos (inv_pos.mpr htpos),
        inv_mul_cancel₀ htpos.ne'])
    simp only [Set.mem_iUnion, exists_prop] at hvT; obtain ⟨⟨w, M⟩, hTmem, hUmem⟩ := hvT
    have hM0 : M ≠ 0 := fun h0 ↦ by simp [U, h0] at hUmem
    simp only [U, hM0, ↓reduceIte, Set.mem_ofPred_eq] at hUmem; obtain ⟨hclose, hgw⟩ := hUmem
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    let p : ℕ := ⌊t / (M : ℝ)⌋.toNat
    have hp_fl : (p : ℝ) = (⌊t / (M : ℝ)⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg htpos.le hMpos.le))
    have hp_le : (p : ℝ) ≤ t / (M : ℝ) := hp_fl ▸ Int.floor_le _
    have hrem : |t / (M : ℝ) - (p : ℝ)| ≤ 1 := abs_le.mpr
      ⟨by linarith, by linarith [hp_fl, Int.lt_floor_add_one (t / (M : ℝ))]⟩
    have hx_split : z2Vec x - (p : ℝ) • z2Vec w =
        t • (v - ((w.1 : ℝ) / (M : ℝ), (w.2 : ℝ) / (M : ℝ))) +
          (t / (M : ℝ) - (p : ℝ)) • z2Vec w := by
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_add, Prod.snd_add, z2Vec, v] <;> field_simp [htpos.ne', hMpos.ne'] <;> ring
    have hz_rem : z2L1 (x - p • w) ≤
        t * r2L1 (v - ((w.1 : ℝ) / (M : ℝ), (w.2 : ℝ) / (M : ℝ))) + z2L1 w := by
      rw [z2L1, z2Vec_sub, z2Vec_nsmul, hx_split]
      exact (r2L1_add_le _ _).trans (add_le_add (by rw [r2L1_smul, abs_of_pos htpos])
        (by rw [r2L1_smul]; exact mul_le_of_le_one_left (z2L1_nonneg w) hrem))
    have hsup : w.1.natAbs + w.2.natAbs ≤ Mnat :=
      Finset.le_sup (f := fun q : (ℤ × ℤ) × ℕ ↦ q.1.1.natAbs + q.1.2.natAbs) hTmem
    have hw_le_C : c₂ * z2L1 w ≤ c₂ * (Mnat : ℝ) := by
      rw [z2L1_eq_natAbs]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsup) hc₂pos.le
    have hadd := (z2BaseDist_add_le hper hconn i₀ (p • w) (x - p • w)).trans
      (add_le_add (z2BaseDist_nsmul_le hper hconn i₀ p w) (hc₂ (x - p • w)))
    rw [add_sub_cancel] at hadd
    have hp_mul := mul_le_mul_of_nonneg_right hp_le (z2BaseDist_nonneg G i₀ w)
    have hc2_mul := mul_le_mul_of_nonneg_left hz_rem hc₂pos.le
    have hgw_mul := mul_le_mul_of_nonneg_left hgw.le htpos.le
    have hcl_mul := mul_le_mul_of_nonneg_left hclose.le htpos.le
    have hid : t * (z2BaseDist G i₀ w / (M : ℝ)) = (t / (M : ℝ)) * z2BaseDist G i₀ w := by ring
    change z2BaseDist G i₀ x ≤ (1 + ε) * t + c₂ * (Mnat : ℝ); linarith

end FeketeNorm

section VolumeCounting

private noncomputable def z2UnitSquare (x : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ico ((x.1 : ℝ) - 1 / 2) ((x.1 : ℝ) + 1 / 2) ×ˢ Ico ((x.2 : ℝ) - 1 / 2) ((x.2 : ℝ) + 1 / 2)

private lemma z2UnitSquare_measurableSet (x : ℤ × ℤ) : MeasurableSet (z2UnitSquare x) :=
  measurableSet_Ico.prod measurableSet_Ico

private lemma z2UnitSquare_volume (x : ℤ × ℤ) :
    (volume : Measure (ℝ × ℝ)) (z2UnitSquare x) = 1 := by
  rw [z2UnitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  norm_num

private lemma z2UnitSquare_pairwiseDisjoint : Pairwise (Disjoint on z2UnitSquare) := by
  intro x y hne; rw [Function.onFun, Set.disjoint_left]
  rintro ⟨u, v⟩ ⟨hux, hvx⟩ ⟨huy, hvy⟩; apply hne
  have hcoord : ∀ {a b : ℤ} {w : ℝ}, w ∈ Ico ((a : ℝ) - 1 / 2) ((a : ℝ) + 1 / 2) →
      w ∈ Ico ((b : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) → a = b := fun {a b w} ha hb ↦ by
    have hz1 : a - b < 1 := by exact_mod_cast (by linarith [ha.1, hb.2] : ((a : ℝ) - b) < 1)
    have hz2 : b - a < 1 := by exact_mod_cast (by linarith [ha.2, hb.1] : ((b : ℝ) - a) < 1)
    omega
  exact Prod.ext (hcoord hux huy) (hcoord hvx hvy)

private lemma exists_mem_z2UnitSquare (v : ℝ × ℝ) : ∃ x : ℤ × ℤ, v ∈ z2UnitSquare x := by
  refine ⟨(⌊v.1 + 1 / 2⌋, ⌊v.2 + 1 / 2⌋), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [Int.floor_le (v.1 + 1 / 2), Int.lt_floor_add_one (v.1 + 1 / 2),
      Int.floor_le (v.2 + 1 / 2), Int.lt_floor_add_one (v.2 + 1 / 2)]

private lemma r2L1_sub_le_one_of_mem_z2UnitSquare {x : ℤ × ℤ} {v : ℝ × ℝ}
    (hv : v ∈ z2UnitSquare x) : r2L1 (v - z2Vec x) ≤ 1 := by
  have h1 : |v.1 - (x.1 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩
  have h2 : |v.2 - (x.2 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩
  simp only [r2L1, Prod.fst_sub, Prod.snd_sub, z2Vec]; linarith

private lemma tendsto_real_shift_sq_div (a V : ℝ) :
    Tendsto (fun ρ : ℝ ↦ (ρ + a) ^ 2 * V / ρ ^ 2) atTop (nhds V) := by
  have h1 : Tendsto (fun ρ : ℝ ↦ (1 : ℝ) + a / ρ) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := a)).div_atTop tendsto_id)
  have h2 := (h1.pow 2).mul_const V; rw [one_pow, one_mul] at h2
  refine h2.congr' (eventually_atTop.mpr ⟨1, fun ρ hρ ↦ ?_⟩)
  have hρ0 : ρ ≠ 0 := by linarith
  field_simp [hρ0]

private lemma tendsto_nat_shift_sq_div (a : ℝ) :
    Tendsto (fun r : ℕ ↦ ((r : ℝ) + a) ^ 2 / (r : ℝ) ^ 2) atTop (nhds 1) :=
  ((tendsto_real_shift_sq_div a 1).comp tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp

variable {α : Type*} {G : SimpleGraph ((ℤ × ℤ) × α)}

private noncomputable def feketeBallZ2 (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α)
    (ρ : ℝ) : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ | feketeZ2 hper hconn i₀ x ≤ ρ}

private noncomputable def feketeUnitBall (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) :
    Set (ℝ × ℝ) :=
  {v : ℝ × ℝ | feketeNorm hper hconn i₀ v ≤ 1}

private lemma feketeUnitBall_volume_lt_top [Finite α] (hper : IsZ2Periodic G) (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) (i₀ : α) : volume (feketeUnitBall hper hconn i₀) < ⊤ := by
  obtain ⟨c₁, hc₁pos, hc₁⟩ := linear_le_z2BaseDist (G := G) hper hconn hlf i₀
  obtain ⟨_, _, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
  have hsub : feketeUnitBall hper hconn i₀ ⊆
      (Icc (-(1 / c₁)) (1 / c₁)) ×ˢ (Icc (-(1 / c₁)) (1 / c₁)) := fun ⟨u, v⟩ huv ↦ by
    have hr : r2L1 (u, v) ≤ 1 / c₁ := (le_div_iff₀ hc₁pos).mpr
      (by linarith [(feketeNorm_bounds hper hconn i₀ hc₁ hc₂ (u, v)).1,
        show feketeNorm hper hconn i₀ (u, v) ≤ 1 from huv])
    simp only [r2L1] at hr
    exact ⟨abs_le.mp ((le_add_of_nonneg_right (abs_nonneg v)).trans hr),
      abs_le.mp ((le_add_of_nonneg_left (abs_nonneg u)).trans hr)⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]; simp only [Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma feketeUnitBall_volume_pos_ne_top [Finite α] (hper : IsZ2Periodic G)
    (hconn : G.Connected) (hlf : G.IsLocallyFinite) (i₀ : α) :
    0 < (volume (feketeUnitBall hper hconn i₀)).toReal := by
  obtain ⟨_, _, hc₁⟩ := linear_le_z2BaseDist (G := G) hper hconn hlf i₀
  obtain ⟨c₂, hc₂pos, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
  have hsub_in : (Icc (-(1 / (2 * c₂))) (1 / (2 * c₂))) ×ˢ
      (Icc (-(1 / (2 * c₂))) (1 / (2 * c₂))) ⊆ feketeUnitBall hper hconn i₀ := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩; change feketeNorm hper hconn i₀ (u, v) ≤ 1
    have hbd := (feketeNorm_bounds hper hconn i₀ hc₁ hc₂ (u, v)).2
    have hr : r2L1 (u, v) ≤ 1 / c₂ := by
      simp only [r2L1]
      linarith [abs_le.mpr hu, abs_le.mpr hv, show 1 / (2 * c₂) + 1 / (2 * c₂) = 1 / c₂ by ring]
    exact hbd.trans
      ((mul_le_mul_of_nonneg_left hr hc₂pos.le).trans_eq (mul_div_cancel₀ 1 hc₂pos.ne'))
  have hpos_vol : (0 : ℝ≥0∞) < volume (feketeUnitBall hper hconn i₀) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub_in)
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp only [Real.volume_Icc, sub_neg_eq_add]
    have hpos : (0 : ℝ) < 1 / (2 * c₂) + 1 / (2 * c₂) := by positivity
    rw [← ENNReal.ofReal_mul hpos.le]; exact ENNReal.ofReal_pos.mpr (mul_pos hpos hpos)
  exact ENNReal.toReal_pos hpos_vol.ne' (feketeUnitBall_volume_lt_top hper hconn hlf i₀).ne

private lemma feketeBallZ2_finite [Finite α] (hper : IsZ2Periodic G) (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) (i₀ : α) (ρ : ℝ) : (feketeBallZ2 hper hconn i₀ ρ).Finite := by
  obtain ⟨c₁, hc₁pos, hc₁⟩ := linear_le_z2BaseDist (G := G) hper hconn hlf i₀
  obtain ⟨_, _, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
  let N : ℤ := ⌈max 0 ρ / c₁⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset fun x hx ↦ ?_
  have hlow := (feketeZ2_bounds hper hconn i₀ hc₁ hc₂ x).1
  have hr : z2L1 x ≤ max 0 ρ / c₁ := (le_div_iff₀ hc₁pos).mpr
    (by linarith [show feketeZ2 hper hconn i₀ x ≤ ρ from hx, le_max_right 0 ρ])
  have h1 : |(x.1 : ℝ)| ≤ (N : ℝ) :=
    ((le_add_of_nonneg_right (abs_nonneg (x.2 : ℝ))).trans hr).trans (Int.le_ceil _)
  have h2 : |(x.2 : ℝ)| ≤ (N : ℝ) :=
    ((le_add_of_nonneg_left (abs_nonneg (x.1 : ℝ))).trans hr).trans (Int.le_ceil _)
  exact ⟨abs_le.mp (by exact_mod_cast h1), abs_le.mp (by exact_mod_cast h2)⟩

private lemma feketeBallZ2_tendsto_div_sq [Finite α] (hper : IsZ2Periodic G) (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) (i₀ : α) :
    Tendsto (fun ρ : ℝ ↦ ((feketeBallZ2 hper hconn i₀ ρ).ncard : ℝ) / ρ ^ 2) atTop
      (nhds (volume (feketeUnitBall hper hconn i₀)).toReal) := by
  obtain ⟨c₂, hc₂pos, hc₂⟩ := z2BaseDist_le_linear (G := G) hper hconn i₀
  have hHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let B : Set (ℝ × ℝ) := feketeUnitBall hper hconn i₀; let V : ℝ := (volume B).toReal
  have hV_ne : volume B ≠ ⊤ := (feketeUnitBall_volume_lt_top hper hconn hlf i₀).ne
  have hsmul_vol : ∀ {r : ℝ}, 0 ≤ r → (volume (r • B)).toReal = r ^ 2 * V := fun {r} hr ↦ by
    have hfin := Measure.addHaar_smul_of_nonneg (volume : Measure (ℝ × ℝ)) hr B
    rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by rw [Module.finrank_prod, Module.finrank_self]] at hfin
    rw [hfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]
  have hbound : ∀ {ρ : ℝ}, c₂ < ρ →
      (ρ - c₂) ^ 2 * V ≤ ((feketeBallZ2 hper hconn i₀ ρ).ncard : ℝ) ∧
        ((feketeBallZ2 hper hconn i₀ ρ).ncard : ℝ) ≤ (ρ + c₂) ^ 2 * V := fun {ρ} hρ ↦ by
    have hfin := feketeBallZ2_finite hper hconn hlf i₀ ρ; let T := hfin.toFinset
    have hunion_vol : volume (⋃ x ∈ T, z2UnitSquare x) = (T.card : ℝ≥0∞) := by
      rw [measure_biUnion_finset (fun _ _ _ _ hxy ↦ z2UnitSquare_pairwiseDisjoint hxy)
        (fun x _ ↦ z2UnitSquare_measurableSet x)]; simp [z2UnitSquare_volume]
    have hunion_toReal : (volume (⋃ x ∈ T, z2UnitSquare x)).toReal =
        ((feketeBallZ2 hper hconn i₀ ρ).ncard : ℝ) := by
      rw [hunion_vol, Set.ncard_eq_toFinset_card _ hfin, ENNReal.toReal_natCast]
    have hsub_upper : (⋃ x ∈ T, z2UnitSquare x) ⊆ (ρ + c₂) • B := fun v hv ↦ by
      simp only [Set.mem_iUnion] at hv; obtain ⟨x, hxT, hvx⟩ := hv
      have hdiff : |feketeNorm hper hconn i₀ v - feketeZ2 hper hconn i₀ x| ≤ c₂ := by
        rw [← feketeNorm_z2Vec hper hconn i₀ x]
        nlinarith [feketeNorm_abs_sub_le hper hconn i₀ hc₂ v (z2Vec x),
          r2L1_sub_le_one_of_mem_z2UnitSquare hvx]
      have hpos : 0 < ρ + c₂ := by linarith
      refine ⟨(ρ + c₂)⁻¹ • v, ?_, ?_⟩
      · change feketeNorm hper hconn i₀ ((ρ + c₂)⁻¹ • v) ≤ 1
        rw [feketeNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
        linarith [abs_le.mp hdiff, show feketeZ2 hper hconn i₀ x ≤ ρ from hfin.mem_toFinset.mp hxT]
      · change (ρ + c₂) • ((ρ + c₂)⁻¹ • v) = v; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hsub_lower : (ρ - c₂) • B ⊆ ⋃ x ∈ T, z2UnitSquare x := by
      rintro _ ⟨w, hwB, rfl⟩; obtain ⟨x, hvx⟩ := exists_mem_z2UnitSquare ((ρ - c₂) • w)
      refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hfin.mem_toFinset.mpr ?_, hvx⟩⟩
      change feketeZ2 hper hconn i₀ x ≤ ρ
      have hνv : feketeNorm hper hconn i₀ ((ρ - c₂) • w) ≤ ρ - c₂ := by
        rw [feketeNorm_smul, abs_of_nonneg (sub_nonneg.mpr hρ.le)]
        exact mul_le_of_le_one_right (sub_nonneg.mpr hρ.le) hwB
      have hdiff : |feketeZ2 hper hconn i₀ x - feketeNorm hper hconn i₀ ((ρ - c₂) • w)| ≤ c₂ := by
        rw [← feketeNorm_z2Vec hper hconn i₀ x]
        have h1 := feketeNorm_abs_sub_le hper hconn i₀ hc₂ (z2Vec x) ((ρ - c₂) • w)
        rw [← r2L1_neg, neg_sub] at h1; nlinarith [r2L1_sub_le_one_of_mem_z2UnitSquare hvx]
      linarith [abs_le.mp hdiff]
    have hne_u : volume (⋃ x ∈ T, z2UnitSquare x) ≠ ⊤ := by
      rw [hunion_vol]; exact ENNReal.natCast_ne_top _
    have hne_s : volume ((ρ + c₂) • B) ≠ ⊤ := by
      rw [Measure.addHaar_smul_of_nonneg (volume : Measure (ℝ × ℝ)) (by linarith) B]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_ne
    refine ⟨?_, ?_⟩
    · have h := ENNReal.toReal_mono hne_u (measure_mono hsub_lower)
      rwa [hunion_toReal, hsmul_vol (sub_nonneg.mpr hρ.le)] at h
    · have h := ENNReal.toReal_mono hne_s (measure_mono hsub_upper)
      rwa [hunion_toReal, hsmul_vol (by linarith)] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_real_shift_sq_div (-c₂) V).congr fun ρ ↦ by ring_nf)
    (tendsto_real_shift_sq_div c₂ V)
    (eventually_atTop.mpr ⟨max 1 (c₂ + 1), fun ρ hρ ↦ div_le_div_of_nonneg_right
      (hbound (by linarith [le_max_right (1 : ℝ) (c₂ + 1)])).1 (sq_nonneg ρ)⟩)
    (eventually_atTop.mpr ⟨max 1 (c₂ + 1), fun ρ hρ ↦ div_le_div_of_nonneg_right
      (hbound (by linarith [le_max_right (1 : ℝ) (c₂ + 1)])).2 (sq_nonneg ρ)⟩)

end VolumeCounting

section MainPeriodicGrowth

private lemma fiber_dist_bound {α : Type*} [Finite α] {G : SimpleGraph ((ℤ × ℤ) × α)}
    (hper : IsZ2Periodic G) (hconn : G.Connected) (i₀ : α) (w₀ : (ℤ × ℤ) × α)
    (hw₀ : w₀.1 = (0, 0)) :
    ∃ D : ℕ, ∀ (x : ℤ × ℤ) (j : α),
      (G.dist ((0, 0), i₀) (x, i₀) : ℤ) - 2 * (D : ℤ) ≤ (G.dist w₀ (x, j) : ℤ) ∧
      (G.dist w₀ (x, j) : ℤ) ≤ (G.dist ((0, 0), i₀) (x, i₀) : ℤ) + 2 * (D : ℤ) := by
  classical
  cases nonempty_fintype α
  let D : ℕ := Finset.univ.sup fun j : α ↦ G.dist ((0, 0), i₀) ((0, 0), j)
  refine ⟨D, fun x j ↦ ?_⟩
  have hDw : G.dist ((0, 0), i₀) w₀ ≤ D := by
    rw [show w₀ = ((0, 0), w₀.2) from Prod.ext hw₀ rfl]
    exact Finset.le_sup (f := fun j' : α ↦ G.dist ((0, 0), i₀) ((0, 0), j')) (Finset.mem_univ w₀.2)
  have hDj : G.dist (x, i₀) (x, j) ≤ D := by
    have htr := hper.dist_translate x ((0, 0), i₀) ((0, 0), j)
    rw [show (0, 0) + x = x from zero_add x] at htr; rw [htr]
    exact Finset.le_sup (f := fun j' : α ↦ G.dist ((0, 0), i₀) ((0, 0), j')) (Finset.mem_univ j)
  have h1 := hconn.dist_triangle (u := ((0, 0), i₀)) (v := w₀) (w := (x, i₀))
  have h2 := hconn.dist_triangle (u := w₀) (v := (x, j)) (w := (x, i₀))
  have h3 := hconn.dist_triangle (u := w₀) (v := ((0, 0), i₀)) (w := (x, j))
  have h4 := hconn.dist_triangle (u := ((0, 0), i₀)) (v := (x, i₀)) (w := (x, j))
  have hji : G.dist (x, j) (x, i₀) = G.dist (x, i₀) (x, j) := G.dist_comm
  have hw0 : G.dist w₀ ((0, 0), i₀) = G.dist ((0, 0), i₀) w₀ := G.dist_comm
  omega

private lemma tendsto_card_feketeBallZ2_affine {α : Type*} [Finite α]
    {G : SimpleGraph ((ℤ × ℤ) × α)} (hper : IsZ2Periodic G) (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) (i₀ : α) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun r : ℕ ↦ ((Nat.card α : ℝ) *
        ((feketeBallZ2 hper hconn i₀ (a * (r : ℝ) + b)).ncard : ℝ)) / (r : ℝ) ^ 2)
      atTop (nhds ((Nat.card α : ℝ) * (volume (feketeUnitBall hper hconn i₀)).toReal * a ^ 2)) := by
  have hρ : Tendsto (fun r : ℕ ↦ a * (r : ℝ) + b) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add (tendsto_const_nhds (x := b))
  have hratio : Tendsto (fun r : ℕ ↦ (a * (r : ℝ) + b) ^ 2 / (r : ℝ) ^ 2) atTop (nhds (a ^ 2)) := by
    refine ((tendsto_real_shift_sq_div (b / a) (a ^ 2)).comp
      tendsto_natCast_atTop_atTop).congr' (eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩)
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp; field_simp [hr0, ha.ne']
  have hmul := (tendsto_const_nhds (x := (Nat.card α : ℝ))).mul
    (((feketeBallZ2_tendsto_div_sq hper hconn hlf i₀).comp hρ).mul hratio)
  rw [show (Nat.card α : ℝ) * ((volume (feketeUnitBall hper hconn i₀)).toReal * a ^ 2) =
      (Nat.card α : ℝ) * (volume (feketeUnitBall hper hconn i₀)).toReal * a ^ 2 by ring] at hmul
  refine hmul.congr' (eventually_atTop.mpr ⟨max 1 (Nat.ceil (|b| / a) + 1), fun r hr ↦ ?_⟩)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := le_trans (le_max_left 1 _) hr; omega)
  have hr_big : |b| / a < (r : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by
    exact_mod_cast (by have := le_trans (le_max_right 1 _) hr; omega : Nat.ceil (|b| / a) < r))
  have hρ0 : a * (r : ℝ) + b ≠ 0 := by
    have h1 := (div_lt_iff₀' ha).mp hr_big; linarith [neg_abs_le b, abs_nonneg b]
  dsimp; field_simp [hr0, hρ0]

/-- Every connected locally finite $\mathbb{Z}^2$-periodic simple graph on `(ℤ × ℤ) × α` (with
`α` finite and nonempty) has exact asymptotic quadratic ball volume growth: there exists `c > 0`
such that `|N_r[w]| / r^2 → c` as `r → ∞` for every vertex `w`. -/
theorem IsZ2Periodic.exists_tendsto_closedBallSet_div_sq {α : Type*} [Finite α] [Nonempty α]
    {G : SimpleGraph ((ℤ × ℤ) × α)} (hper : IsZ2Periodic G) (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : (ℤ × ℤ) × α,
      Tendsto (fun r : ℕ ↦ ((G.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2) atTop (nhds c) := by
  obtain ⟨i₀⟩ := ‹Nonempty α›
  let c : ℝ := (Nat.card α : ℝ) * (volume (feketeUnitBall hper hconn i₀)).toReal
  refine ⟨c, mul_pos (Nat.cast_pos.mpr Nat.card_pos)
    (feketeUnitBall_volume_pos_ne_top hper hconn hlf i₀), fun w ↦ ?_⟩
  let w₀ : (ℤ × ℤ) × α := ((0, 0), w.2)
  have hball_iso : ∀ r : ℕ, (G.closedBallSet w r).ncard = (G.closedBallSet w₀ r).ncard := fun r ↦ by
    have h := (hper.translateIso w.1).image_closedBallSet w₀ r
    rw [show hper.translateIso w.1 w₀ = w by ext <;> simp [w₀]] at h
    rw [← h, Set.ncard_image_of_injective _ (hper.translateIso w.1).injective]
  obtain ⟨D, hD_bound⟩ := fiber_dist_bound hper hconn i₀ w₀ rfl
  have hmem_ball : ∀ (r : ℕ) (v : (ℤ × ℤ) × α),
      v ∈ G.closedBallSet w₀ r ↔ G.dist w₀ v ≤ r := fun r v ↦ by
    rw [mem_closedBallSet, ← (hconn w₀ v).coe_dist_eq_edist]; exact Nat.cast_le
  have hupper_lim : ∀ᶠ r in atTop, ((G.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2 ≤
      ((Nat.card α : ℝ) *
        ((feketeBallZ2 hper hconn i₀ (1 * (r : ℝ) + 2 * (D : ℝ))).ncard : ℝ)) / (r : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with r _; rw [hball_iso r]
    have hsub : G.closedBallSet w₀ r ⊆
        feketeBallZ2 hper hconn i₀ (1 * (r : ℝ) + 2 * (D : ℝ)) ×ˢ (Set.univ : Set α) := by
      rintro ⟨x, j⟩ hxj; rw [hmem_ball] at hxj; refine ⟨?_, trivial⟩
      change feketeZ2 hper hconn i₀ x ≤ 1 * (r : ℝ) + 2 * (D : ℝ)
      have hloR : (G.dist ((0, 0), i₀) (x, i₀) : ℝ) - 2 * (D : ℝ) ≤ (G.dist w₀ (x, j) : ℝ) := by
        exact_mod_cast (hD_bound x j).1
      have hxjR : (G.dist w₀ (x, j) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hxj
      exact (feketeZ2_le hper hconn i₀ x).trans (by linarith)
    have hnc := Set.ncard_le_ncard hsub
      ((feketeBallZ2_finite hper hconn hlf i₀ _).prod (Set.toFinite (Set.univ : Set α)))
    rw [Set.ncard_prod, Set.ncard_univ, mul_comm] at hnc
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnc) (sq_nonneg _)
  have hupper_tendsto : Tendsto (fun r : ℕ ↦ ((Nat.card α : ℝ) *
      ((feketeBallZ2 hper hconn i₀ (1 * (r : ℝ) + 2 * (D : ℝ))).ncard : ℝ)) / (r : ℝ) ^ 2)
      atTop (nhds c) := by
    simpa [c] using tendsto_card_feketeBallZ2_affine hper hconn hlf i₀ zero_lt_one (2 * (D : ℝ))
  have hlower_eps : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop,
      c / (1 + ε) ^ 2 - ε ≤ ((G.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2 := by
    intro ε hε; obtain ⟨Cε, _, hCε⟩ := feketeZ2_approx_of_eps (G := G) hper hconn hlf i₀ hε
    let a : ℝ := (1 + ε)⁻¹; let b : ℝ := -(2 * (D : ℝ) + Cε) / (1 + ε)
    have hlim := tendsto_card_feketeBallZ2_affine hper hconn hlf i₀
      (inv_pos.mpr (by linarith : 0 < 1 + ε)) b
    rw [show (Nat.card α : ℝ) * (volume (feketeUnitBall hper hconn i₀)).toReal *
        ((1 + ε)⁻¹) ^ 2 = c / (1 + ε) ^ 2 by simp only [c, inv_pow, div_eq_mul_inv]] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : c / (1 + ε) ^ 2 - ε <
        c / (1 + ε) ^ 2))] with r hlim_r
    rw [hball_iso r]
    have hsub : feketeBallZ2 hper hconn i₀ (a * (r : ℝ) + b) ×ˢ (Set.univ : Set α) ⊆
        G.closedBallSet w₀ r := by
      rintro ⟨x, j⟩ ⟨hxρ, _⟩; rw [hmem_ball]
      have h1 := (hCε x).2
      have h2 := mul_le_mul_of_nonneg_left (show feketeZ2 hper hconn i₀ x ≤ a * r + b from hxρ)
        (by linarith : 0 ≤ 1 + ε)
      have ha_eq : (1 + ε) * (a * (r : ℝ) + b) = (r : ℝ) - 2 * (D : ℝ) - Cε := by
        simp only [a, b]; field_simp [(by linarith : (1 + ε : ℝ) ≠ 0)]; ring
      rw [ha_eq] at h2
      have hhiR : (G.dist w₀ (x, j) : ℝ) ≤ (G.dist ((0, 0), i₀) (x, i₀) : ℝ) + 2 * (D : ℝ) := by
        exact_mod_cast (hD_bound x j).2
      exact_mod_cast (by linarith : (G.dist w₀ (x, j) : ℝ) ≤ (r : ℝ))
    have hnc := Set.ncard_le_ncard hsub (hlf.finite_closedBallSet w₀ r)
    rw [Set.ncard_prod, Set.ncard_univ, mul_comm] at hnc
    linarith [div_le_div_of_nonneg_right (by exact_mod_cast hnc : (Nat.card α : ℝ) *
      ((feketeBallZ2 hper hconn i₀ (a * (r : ℝ) + b)).ncard : ℝ) ≤
        ((G.closedBallSet w₀ r).ncard : ℝ)) (sq_nonneg (r : ℝ))]
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hcont : ContinuousAt (fun ε : ℝ ↦ c / (1 + ε) ^ 2 - ε) 0 := by fun_prop (disch := norm_num)
  obtain ⟨η, hη, hmem⟩ := Metric.tendsto_nhds_nhds.mp (by simpa using hcont.tendsto) δ hδ
  let ε : ℝ := η / 2; have hεeq : ε = η / 2 := rfl
  have hεc := hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; exact half_lt_self hη)
  rw [Real.dist_eq, abs_sub_lt_iff] at hεc
  obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.mp (hlower_eps ε (half_pos hη))
  obtain ⟨r₂, hr₂⟩ := Filter.eventually_atTop.mp hupper_lim
  obtain ⟨r₃, hr₃⟩ := Filter.eventually_atTop.mp
    (hupper_tendsto.eventually (gt_mem_nhds (by linarith : c < c + δ)))
  refine ⟨max r₁ (max r₂ r₃), fun r hr ↦ ?_⟩
  have hlo := hr₁ r (le_trans (le_max_left _ _) hr)
  have hhi1 := hr₂ r (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr))
  have hhi2 := hr₃ r (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hεc.1, hεc.2, hεeq]

/-- Every connected locally finite $\mathbb{Z}^2$-periodic simple graph on `(ℤ × ℤ) × α` (with
`α` finite and nonempty) has the slow growth property (`SimpleGraph.HasSlowGrowth`). -/
theorem IsZ2Periodic.hasSlowGrowth {α : Type*} [Finite α] [Nonempty α]
    {G : SimpleGraph ((ℤ × ℤ) × α)} (hper : IsZ2Periodic G) (hconn : G.Connected)
    (hlf : G.IsLocallyFinite) : G.HasSlowGrowth := by
  obtain ⟨c, hcpos, hc⟩ := hper.exists_tendsto_closedBallSet_div_sq hconn hlf
  obtain ⟨i₀⟩ := ‹Nonempty α›; let s : (ℤ × ℤ) × α := ((0, 0), i₀); refine ⟨hconn, s, ?_⟩
  have hs := hc s
  have hlim := ((hs.comp (tendsto_add_atTop_nat 1)).div hs hcpos.ne').mul
    (tendsto_nat_shift_sq_div 1)
  rw [div_self hcpos.ne', one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs.eventually (lt_mem_nhds hcpos), eventually_ge_atTop 1] with r hrpos hr1
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr10 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hnc0 : ((G.closedBallSet s r).ncard : ℝ) ≠ 0 := fun hzero ↦ by simp [hzero] at hrpos
  dsimp only [Pi.div_apply, Function.comp_def]; push_cast; field_simp [hr0, hr10, hnc0]

/-- Transfer of quadratic ball growth and slow growth along a graph isomorphism from `G` to a
connected locally finite $\mathbb{Z}^2$-periodic graph `H` on `(ℤ × ℤ) × α` (`α` finite and
nonempty). -/
theorem hasSlowGrowth_of_iso_z2Periodic {V α : Type*} [Finite α] [Nonempty α]
    {G : SimpleGraph V} {H : SimpleGraph ((ℤ × ℤ) × α)} (e : G ≃g H) (hper : IsZ2Periodic H)
    (hconn : H.Connected) (hlf : H.IsLocallyFinite) :
    G.HasSlowGrowth ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w : V,
        Tendsto (fun r : ℕ ↦ ((G.closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
          atTop (nhds c) := by
  obtain ⟨c, hcpos, hc⟩ := hper.exists_tendsto_closedBallSet_div_sq hconn hlf
  refine ⟨e.hasSlowGrowth_iff.mpr (hper.hasSlowGrowth hconn hlf), c, hcpos, fun w ↦
    (hc (e w)).congr fun r ↦ ?_⟩
  rw [← e.image_closedBallSet w r, Set.ncard_image_of_injective _ e.injective]

end MainPeriodicGrowth

end QuadraticGrowth

/-! ### 3. Fundamental-Domain and Orbit Radius-`2` Code Verification and Densities -/

section FundamentalDomain

open Function

/-- **Orbit / fundamental-domain radius-`2` identifying-code criterion (extended-distance form)**:
if a family of automorphisms `Φ : ι → (G ≃g G)` stabilizes `C : Set V` and translates `F : Set V`
to cover `V`, then to verify `G.IsIdentifyingCode C` it suffices to check nonemptiness of `I_C(u)`
for `u ∈ F` and separation `I_C(u) ≠ I_C(v)` for `u ∈ F` and `v ≠ u` with `G.edist u v ≤ 2`. -/
theorem isIdentifyingCode_of_aut_edist_fundamentalDomain {V ι : Type*} {G : SimpleGraph V}
    {C F : Set V} (Φ : ι → (G ≃g G)) (hstab : ∀ i v, Φ i v ∈ C ↔ v ∈ C)
    (hcover : ∀ w : V, ∃ i, ∃ u ∈ F, Φ i u = w)
    (hdomF : ∀ u ∈ F, (G.identifyingSet C u).Nonempty)
    (hsepF : ∀ u ∈ F, ∀ v : V, u ≠ v → G.edist u v ≤ 2 →
      G.identifyingSet C u ≠ G.identifyingSet C v) :
    G.IsIdentifyingCode C := by
  have himg_C : ∀ i : ι, Φ i '' C = C := fun i ↦ Set.ext fun w ↦
    ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (hstab i v).mpr hv,
     fun hw ↦ ⟨(Φ i).symm w, (hstab i _).mp (by simpa using hw), (Φ i).apply_symm_apply w⟩⟩
  have himg_I : ∀ (i : ι) (v : V), Φ i '' G.identifyingSet C v = G.identifyingSet C (Φ i v) :=
    fun i v ↦ by rw [(Φ i).image_identifyingSet C v, himg_C i]
  refine isIdentifyingCode_of_edist_le_two (fun w ↦ ?_) (fun w₁ w₂ hne hed ↦ ?_)
  · obtain ⟨i, u, huF, rfl⟩ := hcover w; rw [← himg_I i u]; exact (hdomF u huF).image (Φ i)
  · obtain ⟨i, u, huF, rfl⟩ := hcover w₁; let v : V := (Φ i).symm w₂
    have huv : u ≠ v := fun heq ↦ hne (by simpa [v] using congrArg (Φ i) heq)
    have hed' : G.edist u v ≤ 2 := by
      have h := (Φ i).edist_eq u v; rw [(Φ i).apply_symm_apply w₂] at h; rwa [← h]
    intro heq; apply hsepF u huF v huv hed'; apply Set.image_injective.mpr (Φ i).injective
    rw [himg_I i u, himg_I i v, (Φ i).apply_symm_apply w₂, heq]

/-- Two-way characterization of `SimpleGraph.IsIdentifyingCode` for an automorphism-invariant
subset `C` with fundamental domain `F` via extended distance `G.edist u v ≤ 2`. -/
theorem isIdentifyingCode_iff_aut_edist_fundamentalDomain {V ι : Type*} {G : SimpleGraph V}
    {C F : Set V} (Φ : ι → (G ≃g G)) (hstab : ∀ i v, Φ i v ∈ C ↔ v ∈ C)
    (hcover : ∀ w : V, ∃ i, ∃ u ∈ F, Φ i u = w) :
    G.IsIdentifyingCode C ↔
      (∀ u ∈ F, (G.identifyingSet C u).Nonempty) ∧
      (∀ u ∈ F, ∀ v : V, u ≠ v → G.edist u v ≤ 2 →
        G.identifyingSet C u ≠ G.identifyingSet C v) :=
  ⟨fun hC ↦ ⟨fun u _ ↦ hC.1 u, fun _ _ _ huv _ heq ↦ huv (hC.2 heq)⟩,
    fun ⟨hdomF, hsepF⟩ ↦ isIdentifyingCode_of_aut_edist_fundamentalDomain Φ hstab hcover
      hdomF hsepF⟩

/-- **Connected fundamental-domain radius-`2` identifying-code criterion**: on a connected graph
`G`, an automorphism-invariant set `C` meeting `F`-orbits is an identifying code whenever
`I_C(u) ≠ ∅` for all `u ∈ F` and `I_C(u) ≠ I_C(v)` for all `u ∈ F` and `v ≠ u` with
`G.dist u v ≤ 2`. -/
theorem Connected.isIdentifyingCode_of_aut_fundamentalDomain {V ι : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {C F : Set V} (Φ : ι → (G ≃g G))
    (hstab : ∀ i v, Φ i v ∈ C ↔ v ∈ C) (hcover : ∀ w : V, ∃ i, ∃ u ∈ F, Φ i u = w)
    (hdomF : ∀ u ∈ F, (G.identifyingSet C u).Nonempty)
    (hsepF : ∀ u ∈ F, ∀ v : V, u ≠ v → G.dist u v ≤ 2 →
      G.identifyingSet C u ≠ G.identifyingSet C v) :
    G.IsIdentifyingCode C :=
  isIdentifyingCode_of_aut_edist_fundamentalDomain Φ hstab hcover hdomF fun u hu v huv hed ↦
    hsepF u hu v huv (Nat.cast_le.mp (show (G.dist u v : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) by
      simpa [(hconn u v).coe_dist_eq_edist] using hed))

/-- Two-way characterization of `SimpleGraph.IsIdentifyingCode` on a connected graph `G` for an
automorphism-invariant subset `C` with fundamental domain `F` via `G.dist u v ≤ 2`. -/
theorem Connected.isIdentifyingCode_iff_aut_fundamentalDomain {V ι : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {C F : Set V} (Φ : ι → (G ≃g G))
    (hstab : ∀ i v, Φ i v ∈ C ↔ v ∈ C) (hcover : ∀ w : V, ∃ i, ∃ u ∈ F, Φ i u = w) :
    G.IsIdentifyingCode C ↔
      (∀ u ∈ F, (G.identifyingSet C u).Nonempty) ∧
      (∀ u ∈ F, ∀ v : V, u ≠ v → G.dist u v ≤ 2 →
        G.identifyingSet C u ≠ G.identifyingSet C v) :=
  ⟨fun hC ↦ ⟨fun u _ ↦ hC.1 u, fun _ _ _ huv _ heq ↦ huv (hC.2 heq)⟩,
    fun ⟨hdomF, hsepF⟩ ↦
      Connected.isIdentifyingCode_of_aut_fundamentalDomain hconn Φ hstab hcover hdomF hsepF⟩

private lemma aut_tile_partition_data {V ι : Type*} {G : SimpleGraph V}
    {C F : Set V} (Φ : ι → (G ≃g G)) (hstab : ∀ i v, Φ i v ∈ C ↔ v ∈ C)
    (hcover : ∀ w : V, ∃ i, ∃ u ∈ F, Φ i u = w) (hFfin : F.Finite) (hFne : F.Nonempty) :
    (⋃ i, Φ i '' F) = Set.univ ∧ 1 ≤ F.ncard ∧
      (∃ d : ℕ, ∀ i, ∀ u ∈ Φ i '' F, ∀ v ∈ Φ i '' F, G.dist u v ≤ d) ∧
      (∀ i, (Φ i '' F).Finite ∧ (Φ i '' F).ncard = F.ncard) ∧
      (∀ i, (C ∩ (Φ i '' F)).ncard = (C ∩ F).ncard) := by
  classical
  refine ⟨Set.eq_univ_iff_forall.mpr fun w ↦ let ⟨i, u, hu, hw⟩ := hcover w;
      Set.mem_iUnion.mpr ⟨i, u, hu, hw⟩,
    (Set.ncard_pos hFfin).mpr hFne,
    ⟨(hFfin.prod hFfin).toFinset.sup (fun p : V × V ↦ G.dist p.1 p.2), ?_⟩,
    fun i ↦ ⟨hFfin.image (Φ i), Set.ncard_image_of_injective F (Φ i).injective⟩, fun i ↦ ?_⟩
  · rintro i _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; rw [(Φ i).dist_eq u v]
    exact Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2)
      ((hFfin.prod hFfin).mem_toFinset.mpr (Set.mk_mem_prod hu hv))
  · have himg : Φ i '' (C ∩ F) = C ∩ (Φ i '' F) := Set.ext fun w ↦
      ⟨fun ⟨u, ⟨huC, huF⟩, h⟩ ↦ h ▸ ⟨(hstab i u).mpr huC, u, huF, rfl⟩,
       fun ⟨hwC, u, huF, h⟩ ↦ ⟨u, ⟨(hstab i u).mp (h ▸ hwC), huF⟩, h⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ (Φ i).injective]

/-- On a slow-growth graph of bounded degree, if automorphisms `Φ : ι → (G ≃g G)` partition `V`
into pairwise disjoint translates of a finite nonempty fundamental domain `F` while stabilizing
`C`, then `G.ballDensityRatio C w r → |C ∩ F| / |F|` as `r → ∞` for every vertex `w : V`. -/
theorem tendsto_ballDensityRatio_of_aut_fundamentalDomain {V ι : Type*} {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C F : Set V} (Φ : ι → (G ≃g G)) (hstab : ∀ i v, Φ i v ∈ C ↔ v ∈ C)
    (hdisj : Pairwise (Disjoint on fun i : ι ↦ Φ i '' F))
    (hcover : ∀ w : V, ∃ i, ∃ u ∈ F, Φ i u = w)
    (hFfin : F.Finite) (hFne : F.Nonempty) (w : V) :
    Filter.Tendsto (G.ballDensityRatio C w) Filter.atTop
      (nhds (((C ∩ F).ncard : ℝ) / (F.ncard : ℝ))) := by
  obtain ⟨hcov, hm, ⟨d, hdiam⟩, hcard, hinter⟩ := aut_tile_partition_data Φ hstab hcover hFfin hFne
  exact hsg.tendsto_ballDensityRatio_of_tile_partition hΔ hdisj hcov hm hdiam hcard hinter w

/-- Under the hypotheses of
`PaperLib.SimpleGraph.tendsto_ballDensityRatio_of_aut_fundamentalDomain`, the code density
`G.codeDensity C` equals `|C ∩ F| / |F|`. -/
theorem codeDensity_eq_of_aut_fundamentalDomain {V ι : Type*} {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C F : Set V} (Φ : ι → (G ≃g G)) (hstab : ∀ i v, Φ i v ∈ C ↔ v ∈ C)
    (hdisj : Pairwise (Disjoint on fun i : ι ↦ Φ i '' F))
    (hcover : ∀ w : V, ∃ i, ∃ u ∈ F, Φ i u = w) (hFfin : F.Finite) (hFne : F.Nonempty) :
    G.codeDensity C = ((C ∩ F).ncard : ℝ) / (F.ncard : ℝ) := by
  obtain ⟨hcov, hm, ⟨d, hdiam⟩, hcard, hinter⟩ := aut_tile_partition_data Φ hstab hcover hFfin hFne
  exact hsg.codeDensity_eq_of_tile_partition hΔ hdisj hcov hm hdiam hcard hinter

private lemma sublattice_aut_data {α : Type*} [Nonempty α] {G : SimpleGraph ((ℤ × ℤ) × α)}
    (hper : IsZ2Periodic G) {Λ : AddSubgroup (ℤ × ℤ)} {C : Set ((ℤ × ℤ) × α)}
    {T₀ : Set (ℤ × ℤ)} (hC : IsSublatticePeriodic Λ C) (hT : IsZ2CosetTransversal Λ T₀) :
    let Φ : Λ → (G ≃g G) := fun t ↦ hper.translateIso (t : ℤ × ℤ)
    let F := sublatticeFundamentalDomain (α := α) T₀
    (∀ t v, Φ t v ∈ C ↔ v ∈ C) ∧ Pairwise (Disjoint on fun t : Λ ↦ Φ t '' F) ∧
      (∀ w : (ℤ × ℤ) × α, ∃ t, ∃ u ∈ F, Φ t u = w) ∧ F.Nonempty := by
  intro Φ F
  refine ⟨fun t v ↦ hC t.2 v, fun t₁ t₂ hne ↦ ?_, fun w ↦ ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]; rintro w ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
    have h₁ : ((⟨u₁.1, hu₁.1⟩ : T₀) : ℤ × ℤ) + (t₁ : ℤ × ℤ) = (Φ t₁ u₁).1 := rfl
    have h₂ : ((⟨u₂.1, hu₂.1⟩ : T₀) : ℤ × ℤ) + (t₂ : ℤ × ℤ) = (Φ t₁ u₁).1 := by
      simpa [Φ] using congrArg Prod.fst heq
    exact hne (congrArg Prod.snd ((hT _).unique (y₁ := (⟨u₁.1, hu₁.1⟩, t₁))
      (y₂ := (⟨u₂.1, hu₂.1⟩, t₂)) h₁ h₂))
  · obtain ⟨⟨⟨x₀, hx₀⟩, t⟩, hsum, -⟩ := hT w.1
    exact ⟨t, (x₀, w.2), (mem_sublatticeFundamentalDomain T₀ (x₀, w.2)).mpr hx₀, Prod.ext hsum rfl⟩
  · obtain ⟨⟨⟨x₀, hx₀⟩, _⟩, -, -⟩ := hT (0, 0); obtain ⟨i₀⟩ := ‹Nonempty α›
    exact ⟨(x₀, i₀), (mem_sublatticeFundamentalDomain T₀ (x₀, i₀)).mpr hx₀⟩

/-- Exact ball-density limit for a $\Lambda$-periodic subset `C` of a connected locally finite
$\mathbb{Z}^2$-periodic graph with finite coset transversal `T₀`. -/
theorem IsZ2Periodic.tendsto_ballDensityRatio_of_sublatticePeriodic {α : Type*}
    [Finite α] [Nonempty α] {G : SimpleGraph ((ℤ × ℤ) × α)}
    (hper : IsZ2Periodic G) (hconn : G.Connected) (hlf : G.IsLocallyFinite)
    {Λ : AddSubgroup (ℤ × ℤ)} {C : Set ((ℤ × ℤ) × α)} {T₀ : Set (ℤ × ℤ)}
    (hC : IsSublatticePeriodic Λ C) (hT : IsZ2CosetTransversal Λ T₀)
    (hTfin : T₀.Finite) (w : (ℤ × ℤ) × α) :
    Filter.Tendsto (G.ballDensityRatio C w) Filter.atTop
      (nhds (((C ∩ sublatticeFundamentalDomain (α := α) T₀).ncard : ℝ) /
        ((T₀.ncard : ℝ) * (Nat.card α : ℝ)))) := by
  obtain ⟨hstab, hdisj, hcover, hFne⟩ := sublattice_aut_data hper hC hT
  have h := tendsto_ballDensityRatio_of_aut_fundamentalDomain (hper.hasSlowGrowth hconn hlf)
    (hper.exists_degree_encard_le hlf) (fun t : Λ ↦ hper.translateIso (t : ℤ × ℤ)) hstab hdisj
    hcover (hTfin.prod Set.finite_univ) hFne w
  rwa [ncard_sublatticeFundamentalDomain, Nat.cast_mul] at h

/-- Exact code density for a $\Lambda$-periodic subset `C` of a connected locally finite
$\mathbb{Z}^2$-periodic graph with finite coset transversal `T₀`. -/
theorem IsZ2Periodic.codeDensity_eq_of_sublatticePeriodic {α : Type*}
    [Finite α] [Nonempty α] {G : SimpleGraph ((ℤ × ℤ) × α)}
    (hper : IsZ2Periodic G) (hconn : G.Connected) (hlf : G.IsLocallyFinite)
    {Λ : AddSubgroup (ℤ × ℤ)} {C : Set ((ℤ × ℤ) × α)} {T₀ : Set (ℤ × ℤ)}
    (hC : IsSublatticePeriodic Λ C) (hT : IsZ2CosetTransversal Λ T₀)
    (hTfin : T₀.Finite) :
    G.codeDensity C = ((C ∩ sublatticeFundamentalDomain (α := α) T₀).ncard : ℝ) /
      ((T₀.ncard : ℝ) * (Nat.card α : ℝ)) := by
  obtain ⟨hstab, hdisj, hcover, hFne⟩ := sublattice_aut_data hper hC hT
  have h := codeDensity_eq_of_aut_fundamentalDomain (hper.hasSlowGrowth hconn hlf)
    (hper.exists_degree_encard_le hlf) (fun t : Λ ↦ hper.translateIso (t : ℤ × ℤ)) hstab hdisj
    hcover (hTfin.prod Set.finite_univ) hFne
  rwa [ncard_sublatticeFundamentalDomain, Nat.cast_mul] at h

/-- Fundamental-domain radius-`2` identifying-code characterization for a $\Lambda$-periodic subset
`C` of a connected $\mathbb{Z}^2$-periodic graph with coset transversal `T₀`. -/
theorem IsZ2Periodic.isIdentifyingCode_iff_sublatticePeriodic {α : Type*}
    {G : SimpleGraph ((ℤ × ℤ) × α)} (hper : IsZ2Periodic G) (hconn : G.Connected)
    {Λ : AddSubgroup (ℤ × ℤ)} {C : Set ((ℤ × ℤ) × α)} {T₀ : Set (ℤ × ℤ)}
    (hC : IsSublatticePeriodic Λ C) (hT : IsZ2CosetTransversal Λ T₀) :
    G.IsIdentifyingCode C ↔
      (∀ u ∈ sublatticeFundamentalDomain (α := α) T₀, (G.identifyingSet C u).Nonempty) ∧
      (∀ u ∈ sublatticeFundamentalDomain (α := α) T₀, ∀ v : (ℤ × ℤ) × α,
        u ≠ v → G.dist u v ≤ 2 → G.identifyingSet C u ≠ G.identifyingSet C v) := by
  let Φ : Λ → (G ≃g G) := fun t ↦ hper.translateIso (t : ℤ × ℤ)
  refine Connected.isIdentifyingCode_iff_aut_fundamentalDomain hconn Φ (fun t v ↦ hC t.2 v) ?_
  intro w; obtain ⟨⟨⟨x₀, hx₀⟩, t⟩, hsum, -⟩ := hT w.1
  exact ⟨t, (x₀, w.2), (mem_sublatticeFundamentalDomain T₀ (x₀, w.2)).mpr hx₀, Prod.ext hsum rfl⟩

end FundamentalDomain

/-! ### 4. Concrete Witness on `SimpleGraph.intLatticeGraph 2` -/

section IntLatticeTwoWitness

private def z2UnitIsoIntLatticeTwo :
    ((intLatticeGraph 2).comap (fun p : (ℤ × ℤ) × Unit ↦ ![p.1.1, p.1.2])) ≃g
      intLatticeGraph 2 where
  toFun p := ![p.1.1, p.1.2]
  invFun f := ((f 0, f 1), ())
  left_inv p := by ext <;> simp
  right_inv f := by ext i; fin_cases i <;> rfl
  map_rel_iff' := Iff.rfl

private lemma z2Unit_isZ2Periodic :
    IsZ2Periodic ((intLatticeGraph 2).comap (fun p : (ℤ × ℤ) × Unit ↦ ![p.1.1, p.1.2])) := by
  intro t u v; simp only [comap_adj, intLatticeGraph_adj, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.fst_add, Prod.snd_add]
  rw [show (u.1.1 + t.1) - (v.1.1 + t.1) = u.1.1 - v.1.1 by ring,
    show (u.1.2 + t.2) - (v.1.2 + t.2) = u.1.2 - v.1.2 by ring]

private example :
    IsZ2CosetTransversal (⊤ : AddSubgroup (ℤ × ℤ)) {(0, 0)} ∧
      ∃ Δ : ℕ, ∀ v : (ℤ × ℤ) × Unit,
        (((intLatticeGraph 2).comap (fun p : (ℤ × ℤ) × Unit ↦ ![p.1.1, p.1.2])).neighborSet
          v).Finite ∧
        (((intLatticeGraph 2).comap (fun p : (ℤ × ℤ) × Unit ↦ ![p.1.1, p.1.2])).neighborSet
          v).ncard ≤ Δ := by
  refine ⟨fun x ↦ ⟨(⟨(0, 0), rfl⟩, ⟨x, trivial⟩), by simp, ?_⟩, ?_⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, _⟩⟩ hab; simp only [Set.mem_singleton_iff] at ha; subst ha
    have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab
    simp only [Prod.fst_add, Prod.snd_add, zero_add] at h1 h2
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (Prod.ext h1 h2))
  · exact z2Unit_isZ2Periodic.exists_degree_le (z2UnitIsoIntLatticeTwo.symm.isLocallyFinite_iff.mp
      (IsLocallyFinite.of_locallyFinite (G := intLatticeGraph 2)))

/-- The `2`-dimensional integer lattice graph `SimpleGraph.intLatticeGraph 2` has exact quadratic
ball volume growth: there exists `c > 0` such that `|N_r[w]| / r^2 → c` as `r → ∞` for every
`w : Fin 2 → ℤ`. -/
theorem exists_tendsto_closedBallSet_div_sq_intLatticeGraph_two :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 2 → ℤ,
      Filter.Tendsto
        (fun r : ℕ ↦ (((intLatticeGraph 2).closedBallSet w r).ncard : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c) :=
  (hasSlowGrowth_of_iso_z2Periodic z2UnitIsoIntLatticeTwo.symm z2Unit_isZ2Periodic
    (z2UnitIsoIntLatticeTwo.symm.connected_iff.mp (connected_intLatticeGraph 2))
    (z2UnitIsoIntLatticeTwo.symm.isLocallyFinite_iff.mp
      (IsLocallyFinite.of_locallyFinite (G := intLatticeGraph 2)))).2

/-- The `2`-dimensional integer lattice graph `SimpleGraph.intLatticeGraph 2` satisfies
`SimpleGraph.HasSlowGrowth`. -/
theorem hasSlowGrowth_intLatticeGraph_two : (intLatticeGraph 2).HasSlowGrowth :=
  (hasSlowGrowth_of_iso_z2Periodic z2UnitIsoIntLatticeTwo.symm z2Unit_isZ2Periodic
    (z2UnitIsoIntLatticeTwo.symm.connected_iff.mp (connected_intLatticeGraph 2))
    (z2UnitIsoIntLatticeTwo.symm.isLocallyFinite_iff.mp
      (IsLocallyFinite.of_locallyFinite (G := intLatticeGraph 2)))).1

end IntLatticeTwoWitness

end PaperLib.SimpleGraph
