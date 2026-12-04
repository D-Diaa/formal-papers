/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Harmonic Morphisms and Horizontal Conformality

Discrete random-walk Laplacians, harmonic functions at vertices, weak graph homomorphisms,
fiber and extended fiber neighbor counts, horizontal conformality, discrete harmonic morphisms,
Urakawa's equivalence theorem characterizing discrete harmonic morphisms via horizontal
conformality, combinatorial conformality, pushforward quotient graphs `G.map φ`, and concrete
separating witnesses on small finite graphs.

## Main declarations

- `PaperLib.SimpleGraph.rwLaplacian`, `PaperLib.SimpleGraph.rwLaplacian_def`,
  `PaperLib.SimpleGraph.rwLaplacian_const`, `PaperLib.SimpleGraph.IsHarmonicAt`,
  `PaperLib.SimpleGraph.isHarmonicAt_def`,
  `PaperLib.SimpleGraph.isHarmonicAt_iff_rwLaplacian_eq_zero`,
  `PaperLib.SimpleGraph.isHarmonicAt_const`: discrete random-walk Laplacian and local harmonicity.
- `PaperLib.SimpleGraph.fiberNeighborCount`, `PaperLib.SimpleGraph.fiberNeighborCount_def`,
  `PaperLib.SimpleGraph.extFiberNeighborCount`, `PaperLib.SimpleGraph.extFiberNeighborCount_def`,
  `PaperLib.SimpleGraph.extFiberNeighborCount_self`,
  `PaperLib.SimpleGraph.extFiberNeighborCount_of_ne`,
  `PaperLib.SimpleGraph.IsWeakHomomorphism`, `PaperLib.SimpleGraph.isWeakHomomorphism_def`,
  `PaperLib.SimpleGraph.sum_fiberNeighborCount_eq_degree`,
  `PaperLib.SimpleGraph.sum_extFiberNeighborCount_eq_degree_add_one`: fiber neighbor counts,
  weak graph homomorphisms, and degree-sum identities.
- `PaperLib.SimpleGraph.IsHorizontallyConformal`,
  `PaperLib.SimpleGraph.isHorizontallyConformal_def`,
  `PaperLib.SimpleGraph.isHorizontallyConformal_iff_exists`,
  `PaperLib.SimpleGraph.IsHorizontallyConformal.degree_eq`,
  `PaperLib.SimpleGraph.IsHarmonicMorphism`, `PaperLib.SimpleGraph.isHarmonicMorphism_def`,
  `PaperLib.SimpleGraph.isHarmonicMorphism_iff`,
  `PaperLib.SimpleGraph.isHarmonicMorphism_iff_isHorizontallyConformal`,
  `PaperLib.SimpleGraph.isHarmonicMorphism_iff_isHorizontallyConformal_of_degree_pos`: horizontal
  conformality, discrete harmonic morphisms, and Urakawa's characterization theorem.
- `PaperLib.SimpleGraph.IsCombinatoriallyConformal`,
  `PaperLib.SimpleGraph.isCombinatoriallyConformal_def`,
  `PaperLib.SimpleGraph.isCombinatoriallyConformal_iff_exists`,
  `PaperLib.SimpleGraph.IsCombinatoriallyConformal.isHorizontallyConformal`,
  `PaperLib.SimpleGraph.IsCombinatoriallyConformal.isHarmonicMorphism`: combinatorial conformality.
- `PaperLib.SimpleGraph.isWeakHomomorphism_map`, `PaperLib.SimpleGraph.connected_map`,
  `PaperLib.SimpleGraph.isHorizontallyConformal_map_of_card_le_two`,
  `PaperLib.SimpleGraph.isHarmonicMorphism_map_of_card_le_two`: pushforward quotient graphs
  `G.map φ`.
- `PaperLib.SimpleGraph.cycleFourToCompleteTwo`,
  `PaperLib.SimpleGraph.isHorizontallyConformal_cycleGraph_four`,
  `PaperLib.SimpleGraph.isHarmonicMorphism_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isCombinatoriallyConformal_cycleGraph_four`,
  `PaperLib.SimpleGraph.isCombinatoriallyConformal_top_finThree`,
  `PaperLib.SimpleGraph.not_isWeakHomomorphism_top_bot_finTwo`,
  `PaperLib.SimpleGraph.not_isHarmonicMorphism_top_bot_finTwo`: concrete separating witnesses on
  $C_4 \to K_2$, $K_3 \to K_3$, and $K_2 \to \bot$.

## References

- H. Urakawa, *A discrete analogue of the harmonic morphism and Green kernel comparison
  theorems*, Glasgow Math. J. 42 (2000), no. 3, 319–334.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Random-Walk Laplacian and Discrete Harmonic Functions -/

section LaplacianAndHarmonic

variable {V : Type*}

/-- The random-walk (normalized) graph Laplacian
`(Δ f)(x) = f(x) - (1 / deg(x)) ∑_{z ~ x} f(z)` on a locally finite simple graph. -/
noncomputable def rwLaplacian (G : SimpleGraph V) [G.LocallyFinite]
    (f : V → ℝ) (x : V) : ℝ :=
  f x - (1 / (G.degree x : ℝ)) * ∑ z ∈ G.neighborFinset x, f z

/-- Definitional equation for `PaperLib.SimpleGraph.rwLaplacian`. -/
theorem rwLaplacian_def (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    rwLaplacian G f x = f x - (1 / (G.degree x : ℝ)) * ∑ z ∈ G.neighborFinset x, f z := by
  rfl

/-- A real-valued function `f : V → ℝ` is harmonic at vertex `x` in `G` if
`deg(x) · f(x) = ∑_{z ~ x} f(z)`. -/
def IsHarmonicAt (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : Prop :=
  (G.degree x : ℝ) * f x = ∑ z ∈ G.neighborFinset x, f z

/-- Definitional equation for `PaperLib.SimpleGraph.IsHarmonicAt`. -/
theorem isHarmonicAt_def (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    IsHarmonicAt G f x ↔ (G.degree x : ℝ) * f x = ∑ z ∈ G.neighborFinset x, f z :=
  Iff.rfl

/-- At a vertex of positive degree, harmonicity is equivalent to the vanishing of the
random-walk Laplacian. -/
theorem isHarmonicAt_iff_rwLaplacian_eq_zero (G : SimpleGraph V) [G.LocallyFinite]
    (f : V → ℝ) {x : V} (hx : 0 < G.degree x) :
    IsHarmonicAt G f x ↔ rwLaplacian G f x = 0 := by
  have hd : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  rw [isHarmonicAt_def, rwLaplacian_def, sub_eq_zero, one_div,
    eq_inv_mul_iff_mul_eq₀ hd, eq_comm]

/-- Every constant function is harmonic at every vertex. -/
@[simp]
theorem isHarmonicAt_const (G : SimpleGraph V) [G.LocallyFinite] (c : ℝ) (x : V) :
    IsHarmonicAt G (fun _ ↦ c) x := by
  rw [isHarmonicAt_def, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- The random-walk Laplacian vanishes on any constant function at a vertex of positive degree. -/
theorem rwLaplacian_const (G : SimpleGraph V) [G.LocallyFinite] (c : ℝ) {x : V}
    (hx : 0 < G.degree x) :
    rwLaplacian G (fun _ ↦ c) x = 0 :=
  (isHarmonicAt_iff_rwLaplacian_eq_zero G (fun _ ↦ c) hx).mp (isHarmonicAt_const G c x)

/-- The random-walk Laplacian is additive in the function argument. -/
theorem rwLaplacian_add (G : SimpleGraph V) [G.LocallyFinite] (f g : V → ℝ) (x : V) :
    rwLaplacian G (fun z ↦ f z + g z) x = rwLaplacian G f x + rwLaplacian G g x := by
  simp only [rwLaplacian_def, Finset.sum_add_distrib]; ring

/-- The random-walk Laplacian commutes with negation. -/
theorem rwLaplacian_neg (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    rwLaplacian G (fun z ↦ -f z) x = -rwLaplacian G f x := by
  simp only [rwLaplacian_def, Finset.sum_neg_distrib]; ring

/-- The random-walk Laplacian commutes with subtraction. -/
theorem rwLaplacian_sub (G : SimpleGraph V) [G.LocallyFinite] (f g : V → ℝ) (x : V) :
    rwLaplacian G (fun z ↦ f z - g z) x = rwLaplacian G f x - rwLaplacian G g x := by
  simp only [rwLaplacian_def, Finset.sum_sub_distrib]; ring

/-- The random-walk Laplacian commutes with scalar multiplication. -/
theorem rwLaplacian_smul (G : SimpleGraph V) [G.LocallyFinite] (c : ℝ) (f : V → ℝ) (x : V) :
    rwLaplacian G (fun z ↦ c * f z) x = c * rwLaplacian G f x := by
  simp only [rwLaplacian_def, ← Finset.mul_sum]; ring

/-- The sum of two functions harmonic at `x` is harmonic at `x`. -/
theorem IsHarmonicAt.add {G : SimpleGraph V} [G.LocallyFinite] {f g : V → ℝ} {x : V}
    (hf : IsHarmonicAt G f x) (hg : IsHarmonicAt G g x) :
    IsHarmonicAt G (fun z ↦ f z + g z) x := by
  rw [isHarmonicAt_def, Finset.sum_add_distrib, ← hf, ← hg]; ring

/-- The negation of a function harmonic at `x` is harmonic at `x`. -/
theorem IsHarmonicAt.neg {G : SimpleGraph V} [G.LocallyFinite] {f : V → ℝ} {x : V}
    (hf : IsHarmonicAt G f x) :
    IsHarmonicAt G (fun z ↦ -f z) x := by
  rw [isHarmonicAt_def, Finset.sum_neg_distrib, ← hf]; ring

/-- The difference of two functions harmonic at `x` is harmonic at `x`. -/
theorem IsHarmonicAt.sub {G : SimpleGraph V} [G.LocallyFinite] {f g : V → ℝ} {x : V}
    (hf : IsHarmonicAt G f x) (hg : IsHarmonicAt G g x) :
    IsHarmonicAt G (fun z ↦ f z - g z) x := by
  rw [isHarmonicAt_def, Finset.sum_sub_distrib, ← hf, ← hg]; ring

/-- A scalar multiple of a function harmonic at `x` is harmonic at `x`. -/
theorem IsHarmonicAt.smul {G : SimpleGraph V} [G.LocallyFinite] (c : ℝ) {f : V → ℝ} {x : V}
    (hf : IsHarmonicAt G f x) :
    IsHarmonicAt G (fun z ↦ c * f z) x := by
  rw [isHarmonicAt_def, ← Finset.mul_sum, ← hf]; ring

end LaplacianAndHarmonic

/-! ### 2. Fiber Neighbor Counts and Weak Graph Homomorphisms -/

section FiberCountsAndWeakHom

variable {V 𝒱 𝒲 : Type*}

/-- The number of neighbors `z` of `x` in `G` mapped to `y'` by `φ`. -/
noncomputable def fiberNeighborCount (G : SimpleGraph V) [G.LocallyFinite]
    (φ : V → 𝒱) (x : V) (y' : 𝒱) : ℕ := by
  classical
  exact ((G.neighborFinset x).filter (fun z ↦ φ z = y')).card

/-- Definitional equation for `PaperLib.SimpleGraph.fiberNeighborCount`. -/
theorem fiberNeighborCount_def (G : SimpleGraph V) [G.LocallyFinite]
    (φ : V → 𝒱) (x : V) (y' : 𝒱) [DecidablePred (fun z ↦ φ z = y')] :
    fiberNeighborCount G φ x y' = ((G.neighborFinset x).filter (fun z ↦ φ z = y')).card := by
  classical
  unfold fiberNeighborCount
  congr 1
  ext z
  simp

/-- The fiber neighbor count at `x` never exceeds the degree of `x`. -/
theorem fiberNeighborCount_le_degree (G : SimpleGraph V) [G.LocallyFinite]
    (φ : V → 𝒱) (x : V) (y' : 𝒱) :
    fiberNeighborCount G φ x y' ≤ G.degree x := by
  classical
  rw [fiberNeighborCount_def, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- The number of vertices `z` in `{x} ∪ N_G(x)` mapped to `y'` by `φ`. -/
noncomputable def extFiberNeighborCount (G : SimpleGraph V) [G.LocallyFinite]
    (φ : V → 𝒱) (x : V) (y' : 𝒱) : ℕ := by
  classical
  exact ((insert x (G.neighborFinset x)).filter (fun z ↦ φ z = y')).card

/-- Definitional equation for `PaperLib.SimpleGraph.extFiberNeighborCount`. -/
theorem extFiberNeighborCount_def (G : SimpleGraph V) [G.LocallyFinite]
    (φ : V → 𝒱) (x : V) (y' : 𝒱) [DecidableEq V] [DecidablePred (fun z ↦ φ z = y')] :
    extFiberNeighborCount G φ x y' =
      ((insert x (G.neighborFinset x)).filter (fun z ↦ φ z = y')).card := by
  classical
  unfold extFiberNeighborCount
  congr 1
  ext z
  simp

/-- At `y' = φ x`, the extended fiber neighbor count exceeds `fiberNeighborCount` by `1`. -/
@[simp, grind =]
theorem extFiberNeighborCount_self (G : SimpleGraph V) [G.LocallyFinite]
    (φ : V → 𝒱) (x : V) :
    extFiberNeighborCount G φ x (φ x) = fiberNeighborCount G φ x (φ x) + 1 := by
  classical
  rw [extFiberNeighborCount_def, fiberNeighborCount_def, Finset.filter_insert]
  simp

/-- Away from `φ x`, the extended fiber neighbor count agrees with `fiberNeighborCount`. -/
@[simp, grind =]
theorem extFiberNeighborCount_of_ne (G : SimpleGraph V) [G.LocallyFinite]
    (φ : V → 𝒱) {x : V} {y' : 𝒱} (h : φ x ≠ y') :
    extFiberNeighborCount G φ x y' = fiberNeighborCount G φ x y' := by
  classical
  rw [extFiberNeighborCount_def, fiberNeighborCount_def, Finset.filter_insert]
  simp [h]

/-- The extended fiber neighbor count at `φ x` is strictly positive. -/
theorem extFiberNeighborCount_pos_self (G : SimpleGraph V) [G.LocallyFinite]
    (φ : V → 𝒱) (x : V) :
    0 < extFiberNeighborCount G φ x (φ x) := by
  rw [extFiberNeighborCount_self]
  exact Nat.succ_pos _

/-- A vertex map `φ : V → 𝒱` is a weak graph homomorphism from `G` to `𝒢` if adjacent
vertices in `G` map either to adjacent vertices or to the same vertex in `𝒢`. -/
def IsWeakHomomorphism (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱) (φ : V → 𝒱) : Prop :=
  ∀ ⦃x z : V⦄, G.Adj x z → 𝒢.Adj (φ x) (φ z) ∨ φ x = φ z

/-- Definitional equation for `PaperLib.SimpleGraph.IsWeakHomomorphism`. -/
theorem isWeakHomomorphism_def (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱) (φ : V → 𝒱) :
    IsWeakHomomorphism G 𝒢 φ ↔ ∀ ⦃x z : V⦄, G.Adj x z → 𝒢.Adj (φ x) (φ z) ∨ φ x = φ z :=
  Iff.rfl

/-- Adjacent vertices in `G` map under a weak homomorphism to adjacent or equal vertices. -/
theorem IsWeakHomomorphism.adj_or_eq {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱} {φ : V → 𝒱}
    (hφ : IsWeakHomomorphism G 𝒢 φ) {x z : V} (hxz : G.Adj x z) :
    𝒢.Adj (φ x) (φ z) ∨ φ x = φ z :=
  hφ hxz

/-- The identity map is a weak homomorphism on any graph. -/
@[simp]
theorem isWeakHomomorphism_id (G : SimpleGraph V) : IsWeakHomomorphism G G id :=
  fun _ _ h ↦ Or.inl h

/-- Weak homomorphisms compose. -/
theorem IsWeakHomomorphism.comp {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱} {ℋ : SimpleGraph 𝒲}
    {φ : V → 𝒱} {ψ : 𝒱 → 𝒲}
    (hψ : IsWeakHomomorphism 𝒢 ℋ ψ) (hφ : IsWeakHomomorphism G 𝒢 φ) :
    IsWeakHomomorphism G ℋ (ψ ∘ φ) := by
  intro x z hxz
  rcases hφ hxz with hadj | heq
  · exact hψ hadj
  · exact Or.inr (congrArg ψ heq)

/-- Every graph homomorphism is a weak graph homomorphism. -/
theorem Hom.isWeakHomomorphism {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱} (f : G →g 𝒢) :
    IsWeakHomomorphism G 𝒢 f :=
  fun _ _ h ↦ Or.inl (f.map_adj h)

/-- Weak homomorphisms preserve graph reachability. -/
theorem IsWeakHomomorphism.reachable {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱} {φ : V → 𝒱}
    (hφ : IsWeakHomomorphism G 𝒢 φ) {u v : V} (h : G.Reachable u v) :
    𝒢.Reachable (φ u) (φ v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih =>
    rcases hφ hadj with hadj' | heq
    · exact hadj'.reachable.trans ih
    · rw [heq]
      exact ih

/-- A surjective weak homomorphism from a connected graph has a connected codomain. -/
theorem IsWeakHomomorphism.connected_of_surjective {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱}
    {φ : V → 𝒱} (hφ : IsWeakHomomorphism G 𝒢 φ) (hG : G.Connected)
    (hsurj : Function.Surjective φ) :
    𝒢.Connected where
  preconnected y₁ y₂ := by
    obtain ⟨x₁, rfl⟩ := hsurj y₁
    obtain ⟨x₂, rfl⟩ := hsurj y₂
    exact hφ.reachable (hG.preconnected x₁ x₂)
  nonempty :=
    let ⟨v₀⟩ := hG.nonempty
    ⟨φ v₀⟩

private lemma mapsTo_insert_neighborFinset (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] [𝒢.LocallyFinite] [DecidableEq 𝒱] {φ : V → 𝒱}
    (hφ : IsWeakHomomorphism G 𝒢 φ) (x : V) :
    ∀ z ∈ G.neighborFinset x, φ z ∈ insert (φ x) (𝒢.neighborFinset (φ x)) := by
  intro z hz
  rw [mem_neighborFinset] at hz
  rw [Finset.mem_insert, mem_neighborFinset]
  rcases hφ hz with hadj | heq
  · exact Or.inr hadj
  · exact Or.inl heq.symm

/-- Under a weak homomorphism, the fiber neighbor count at `φ x` plus the sum of fiber neighbor
counts over neighbors of `φ x` equals `G.degree x`. -/
theorem fiberNeighborCount_self_add_sum_neighbors (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] [𝒢.LocallyFinite] {φ : V → 𝒱}
    (hφ : IsWeakHomomorphism G 𝒢 φ) (x : V) :
    fiberNeighborCount G φ x (φ x) +
      ∑ y' ∈ 𝒢.neighborFinset (φ x), fiberNeighborCount G φ x y' = G.degree x := by
  classical
  have hmaps : ((G.neighborFinset x : Set V)).MapsTo φ
      ((insert (φ x) (𝒢.neighborFinset (φ x)) : Finset 𝒱) : Set 𝒱) := by
    intro z hz
    exact Finset.mem_coe.mpr (mapsTo_insert_neighborFinset G 𝒢 hφ x z (Finset.mem_coe.mp hz))
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [G.card_neighborFinset_eq_degree,
    Finset.sum_insert (𝒢.notMem_neighborFinset_self (φ x))] at hsum
  simpa only [fiberNeighborCount_def] using hsum.symm

/-- Under a weak homomorphism, the fiber neighbor counts of `x` over `{φ x} ∪ N_𝒢(φ x)` sum
to `G.degree x`. -/
theorem sum_fiberNeighborCount_eq_degree (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] [𝒢.LocallyFinite] [DecidableEq 𝒱] {φ : V → 𝒱}
    (hφ : IsWeakHomomorphism G 𝒢 φ) (x : V) :
    ∑ y' ∈ insert (φ x) (𝒢.neighborFinset (φ x)), fiberNeighborCount G φ x y' = G.degree x := by
  rw [Finset.sum_insert (𝒢.notMem_neighborFinset_self (φ x))]
  exact fiberNeighborCount_self_add_sum_neighbors G 𝒢 hφ x

/-- Under a weak homomorphism, the extended fiber neighbor counts of `x` over
`{φ x} ∪ N_𝒢(φ x)` sum to `G.degree x + 1`. -/
theorem sum_extFiberNeighborCount_eq_degree_add_one (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] [𝒢.LocallyFinite] [DecidableEq 𝒱] {φ : V → 𝒱}
    (hφ : IsWeakHomomorphism G 𝒢 φ) (x : V) :
    ∑ y' ∈ insert (φ x) (𝒢.neighborFinset (φ x)), extFiberNeighborCount G φ x y' =
      G.degree x + 1 := by
  rw [Finset.sum_insert (𝒢.notMem_neighborFinset_self (φ x)), extFiberNeighborCount_self]
  have hcongr : ∑ y' ∈ 𝒢.neighborFinset (φ x), extFiberNeighborCount G φ x y' =
      ∑ y' ∈ 𝒢.neighborFinset (φ x), fiberNeighborCount G φ x y' := by
    refine Finset.sum_congr rfl fun y' hy' ↦ ?_
    rw [mem_neighborFinset] at hy'
    exact extFiberNeighborCount_of_ne G φ hy'.ne
  rw [hcongr]
  have hdeg := fiberNeighborCount_self_add_sum_neighbors G 𝒢 hφ x
  omega

end FiberCountsAndWeakHom

/-! ### 3. Horizontal Conformality, Harmonic Morphisms, and Urakawa's Theorem -/

section HorizontalConformalityAndUrakawa

variable {V 𝒱 𝒲 : Type*}

/-- A vertex map `φ : V → 𝒱` is horizontally conformal from `G` to `𝒢` if it is a weak
homomorphism and for every `x : V`, all neighbors `y'` of `φ x` in `𝒢` have the same fiber
neighbor count `fiberNeighborCount G φ x y'`. -/
def IsHorizontallyConformal (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱) [G.LocallyFinite]
    (φ : V → 𝒱) : Prop :=
  IsWeakHomomorphism G 𝒢 φ ∧
    ∀ (y : 𝒱) (x : V), φ x = y →
      ∀ ⦃y₁ y₂ : 𝒱⦄, 𝒢.Adj y y₁ → 𝒢.Adj y y₂ →
        fiberNeighborCount G φ x y₁ = fiberNeighborCount G φ x y₂

/-- Definitional equation for `PaperLib.SimpleGraph.IsHorizontallyConformal`. -/
theorem isHorizontallyConformal_def (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱) [G.LocallyFinite]
    (φ : V → 𝒱) :
    IsHorizontallyConformal G 𝒢 φ ↔
      IsWeakHomomorphism G 𝒢 φ ∧
        ∀ (y : 𝒱) (x : V), φ x = y →
          ∀ ⦃y₁ y₂ : 𝒱⦄, 𝒢.Adj y y₁ → 𝒢.Adj y y₂ →
            fiberNeighborCount G φ x y₁ = fiberNeighborCount G φ x y₂ :=
  Iff.rfl

/-- Every horizontally conformal map is a weak homomorphism. -/
theorem IsHorizontallyConformal.weakHomomorphism {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱}
    [G.LocallyFinite] {φ : V → 𝒱} (h : IsHorizontallyConformal G 𝒢 φ) :
    IsWeakHomomorphism G 𝒢 φ :=
  h.1

/-- Under a horizontally conformal map, any two neighbors of `φ x` in `𝒢` have equal fiber
neighbor counts at `x`. -/
theorem IsHorizontallyConformal.fiberNeighborCount_eq {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱}
    [G.LocallyFinite] {φ : V → 𝒱} (h : IsHorizontallyConformal G 𝒢 φ)
    {x : V} {y₁ y₂ : 𝒱} (hy₁ : 𝒢.Adj (φ x) y₁) (hy₂ : 𝒢.Adj (φ x) y₂) :
    fiberNeighborCount G φ x y₁ = fiberNeighborCount G φ x y₂ :=
  h.2 (φ x) x rfl hy₁ hy₂

/-- Horizontal conformality is equivalent to being a weak homomorphism such that at each
`x : V`, the fiber neighbor count is constant across all neighbors of `φ x` in `𝒢`. -/
theorem isHorizontallyConformal_iff_exists (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] (φ : V → 𝒱) :
    IsHorizontallyConformal G 𝒢 φ ↔
      IsWeakHomomorphism G 𝒢 φ ∧
        ∀ x : V, ∃ c : ℕ, ∀ y' : 𝒱, 𝒢.Adj (φ x) y' → fiberNeighborCount G φ x y' = c := by
  constructor
  · rintro ⟨hweak, hconf⟩
    refine ⟨hweak, fun x ↦ ?_⟩
    by_cases h : ∃ y₀ : 𝒱, 𝒢.Adj (φ x) y₀
    · obtain ⟨y₀, hy₀⟩ := h
      exact ⟨fiberNeighborCount G φ x y₀, fun y' hy' ↦ hconf (φ x) x rfl hy' hy₀⟩
    · refine ⟨0, fun y' hy' ↦ False.elim (h ⟨y', hy'⟩)⟩
  · rintro ⟨hweak, hex⟩
    refine ⟨hweak, fun y x hxy y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hex x
    subst hxy
    rw [hc y₁ hy₁, hc y₂ hy₂]

private lemma degree_eq_of_forall_fiberNeighborCount_eq (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] [𝒢.LocallyFinite] {φ : V → 𝒱}
    (hweak : IsWeakHomomorphism G 𝒢 φ) (x : V) (c : ℕ)
    (hc : ∀ y' : 𝒱, 𝒢.Adj (φ x) y' → fiberNeighborCount G φ x y' = c) :
    G.degree x = fiberNeighborCount G φ x (φ x) + 𝒢.degree (φ x) * c := by
  have hsum := fiberNeighborCount_self_add_sum_neighbors G 𝒢 hweak x
  have hcongr : ∑ y' ∈ 𝒢.neighborFinset (φ x), fiberNeighborCount G φ x y' =
      ∑ _y' ∈ 𝒢.neighborFinset (φ x), c := by
    refine Finset.sum_congr rfl fun y' hy' ↦ hc y' ?_
    exact (𝒢.mem_neighborFinset (φ x) y').mp hy'
  rw [hcongr, Finset.sum_const, 𝒢.card_neighborFinset_eq_degree, smul_eq_mul] at hsum
  exact hsum.symm

/-- Degree identity for horizontally conformal maps: if `y₀` is adjacent to `φ x` in `𝒢`, then
`G.degree x = fiberNeighborCount G φ x (φ x) + 𝒢.degree (φ x) * fiberNeighborCount G φ x y₀`. -/
theorem IsHorizontallyConformal.degree_eq {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱}
    [G.LocallyFinite] [𝒢.LocallyFinite] {φ : V → 𝒱}
    (h : IsHorizontallyConformal G 𝒢 φ) {x : V} {y₀ : 𝒱} (hy₀ : 𝒢.Adj (φ x) y₀) :
    G.degree x =
      fiberNeighborCount G φ x (φ x) + 𝒢.degree (φ x) * fiberNeighborCount G φ x y₀ :=
  degree_eq_of_forall_fiberNeighborCount_eq G 𝒢 h.weakHomomorphism x _
    fun _ hy' ↦ h.fiberNeighborCount_eq hy' hy₀

/-- A vertex map `φ : V → 𝒱` is a discrete harmonic morphism from `G` to `𝒢` if pulling
back any function `f : 𝒱 → ℝ` harmonic at `y ∈ Set.range φ` yields a function `f ∘ φ`
harmonic at every `x ∈ φ⁻¹(y)`. -/
def IsHarmonicMorphism (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] [𝒢.LocallyFinite] (φ : V → 𝒱) : Prop :=
  ∀ y ∈ Set.range φ, ∀ x : V, φ x = y →
    ∀ f : 𝒱 → ℝ, IsHarmonicAt 𝒢 f y → IsHarmonicAt G (f ∘ φ) x

/-- Definitional equation for `PaperLib.SimpleGraph.IsHarmonicMorphism`. -/
theorem isHarmonicMorphism_def (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] [𝒢.LocallyFinite] (φ : V → 𝒱) :
    IsHarmonicMorphism G 𝒢 φ ↔
      ∀ y ∈ Set.range φ, ∀ x : V, φ x = y →
        ∀ f : 𝒱 → ℝ, IsHarmonicAt 𝒢 f y → IsHarmonicAt G (f ∘ φ) x :=
  Iff.rfl

/-- Pointwise characterization of discrete harmonic morphisms. -/
theorem isHarmonicMorphism_iff (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] [𝒢.LocallyFinite] (φ : V → 𝒱) :
    IsHarmonicMorphism G 𝒢 φ ↔
      ∀ x : V, ∀ f : 𝒱 → ℝ, IsHarmonicAt 𝒢 f (φ x) → IsHarmonicAt G (f ∘ φ) x := by
  constructor
  · intro h x f hf
    exact h (φ x) ⟨x, rfl⟩ x rfl f hf
  · rintro h y _ x rfl f hf
    exact h x f hf

/-- The identity map is a discrete harmonic morphism on any locally finite graph. -/
@[simp]
theorem isHarmonicMorphism_id (G : SimpleGraph V) [G.LocallyFinite] :
    IsHarmonicMorphism G G id := by
  intro y _ x hxy f hf
  cases hxy
  exact hf

/-- Discrete harmonic morphisms compose. -/
theorem IsHarmonicMorphism.comp {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱} {ℋ : SimpleGraph 𝒲}
    [G.LocallyFinite] [𝒢.LocallyFinite] [ℋ.LocallyFinite]
    {φ : V → 𝒱} {ψ : 𝒱 → 𝒲}
    (hψ : IsHarmonicMorphism 𝒢 ℋ ψ) (hφ : IsHarmonicMorphism G 𝒢 φ) :
    IsHarmonicMorphism G ℋ (ψ ∘ φ) := by
  rw [isHarmonicMorphism_iff] at hψ hφ ⊢
  intro x f hf
  exact hφ x (f ∘ ψ) (hψ (φ x) f hf)

private lemma sum_neighborFinset_comp_eq (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] [𝒢.LocallyFinite] {φ : V → 𝒱}
    (hweak : IsWeakHomomorphism G 𝒢 φ) (x : V) (f : 𝒱 → ℝ) :
    ∑ z ∈ G.neighborFinset x, f (φ z) =
      (fiberNeighborCount G φ x (φ x) : ℝ) * f (φ x) +
        ∑ y' ∈ 𝒢.neighborFinset (φ x), (fiberNeighborCount G φ x y' : ℝ) * f y' := by
  classical
  have hfib : ∑ y' ∈ insert (φ x) (𝒢.neighborFinset (φ x)),
      ∑ z ∈ (G.neighborFinset x).filter (fun z ↦ φ z = y'), f (φ z) =
      ∑ z ∈ G.neighborFinset x, f (φ z) :=
    Finset.sum_fiberwise_of_maps_to (mapsTo_insert_neighborFinset G 𝒢 hweak x) (fun z ↦ f (φ z))
  have hterm : ∀ y' ∈ insert (φ x) (𝒢.neighborFinset (φ x)),
      (∑ z ∈ (G.neighborFinset x).filter (fun z ↦ φ z = y'), f (φ z)) =
        (fiberNeighborCount G φ x y' : ℝ) * f y' := by
    intro y' _
    have hcongr : ∑ z ∈ (G.neighborFinset x).filter (fun z ↦ φ z = y'), f (φ z) =
        ∑ _z ∈ (G.neighborFinset x).filter (fun z ↦ φ z = y'), f y' := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [Finset.mem_filter] at hz
      rw [hz.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, fiberNeighborCount_def]
  rw [← hfib, Finset.sum_congr rfl hterm,
    Finset.sum_insert (𝒢.notMem_neighborFinset_self (φ x))]

private lemma weakHomomorphism_of_harmonicMorphism {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱}
    [G.LocallyFinite] [𝒢.LocallyFinite] {φ : V → 𝒱}
    (hφ : Function.Surjective φ) (hhm : IsHarmonicMorphism G 𝒢 φ) :
    IsWeakHomomorphism G 𝒢 φ := by
  classical
  intro x z hxz
  by_cases hadj : 𝒢.Adj (φ x) (φ z)
  · exact Or.inl hadj
  by_cases heq : φ x = φ z
  · exact Or.inr heq
  exfalso
  let f : 𝒱 → ℝ := fun w ↦ if w = φ z then 1 else 0
  have hf : IsHarmonicAt 𝒢 f (φ x) := by
    rw [isHarmonicAt_def]
    have hfx : f (φ x) = 0 := by simp [f, heq]
    have hsum : ∑ w ∈ 𝒢.neighborFinset (φ x), f w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [mem_neighborFinset] at hw
      simp only [f, ite_eq_right_iff]
      intro hwz
      exact False.elim (hadj (hwz ▸ hw))
    rw [hfx, mul_zero, hsum]
  have hcomp : IsHarmonicAt G (f ∘ φ) x := hhm (φ x) (hφ (φ x)) x rfl f hf
  rw [isHarmonicAt_def] at hcomp
  have hcomp_lhs : (G.degree x : ℝ) * (f ∘ φ) x = 0 := by simp [f, heq]
  have hz_mem : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hxz
  have hnonneg : ∀ z' ∈ G.neighborFinset x, 0 ≤ (f ∘ φ) z' := by
    intro z' _
    dsimp only [Function.comp_apply, f]
    split_ifs <;> norm_num
  have hle : (f ∘ φ) z ≤ ∑ z' ∈ G.neighborFinset x, (f ∘ φ) z' :=
    Finset.single_le_sum hnonneg hz_mem
  have hfz : (f ∘ φ) z = 1 := by simp [f]
  linarith

private lemma fiberNeighborCount_eq_of_harmonicMorphism {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱}
    [G.LocallyFinite] [𝒢.LocallyFinite] {φ : V → 𝒱}
    (hφ : Function.Surjective φ) (hhm : IsHarmonicMorphism G 𝒢 φ)
    (y : 𝒱) (x : V) (hxy : φ x = y) {y₁ y₂ : 𝒱} (hy₁ : 𝒢.Adj y y₁) (hy₂ : 𝒢.Adj y y₂) :
    fiberNeighborCount G φ x y₁ = fiberNeighborCount G φ x y₂ := by
  classical
  by_cases hy₁₂ : y₁ = y₂
  · rw [hy₁₂]
  let f : 𝒱 → ℝ := fun w ↦ if w = y₁ then 1 else if w = y₂ then -1 else 0
  have hf_decomp : ∀ w : 𝒱, f w =
      (if w = y₁ then (1 : ℝ) else 0) - (if w = y₂ then (1 : ℝ) else 0) := by
    intro w
    dsimp only [f]
    split_ifs with h1 h2 h2
    · exact False.elim (hy₁₂ (h1.symm.trans h2))
    · ring
    · ring
    · ring
  have hf : IsHarmonicAt 𝒢 f y := by
    rw [isHarmonicAt_def]
    have hfy : f y = 0 := by simp [f, hy₁.ne, hy₂.ne]
    have hy₁_mem : y₁ ∈ 𝒢.neighborFinset y := (𝒢.mem_neighborFinset y y₁).mpr hy₁
    have hy₂_mem : y₂ ∈ 𝒢.neighborFinset y := (𝒢.mem_neighborFinset y y₂).mpr hy₂
    have hsum : ∑ w ∈ 𝒢.neighborFinset y, f w = 0 := by
      simp_rw [hf_decomp]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' _ y₁, Finset.sum_ite_eq' _ y₂]
      simp [hy₁_mem, hy₂_mem]
    rw [hfy, mul_zero, hsum]
  have hcomp : IsHarmonicAt G (f ∘ φ) x := hhm y (hφ y) x hxy f hf
  rw [isHarmonicAt_def] at hcomp
  have hcomp_lhs : (G.degree x : ℝ) * (f ∘ φ) x = 0 := by
    simp [f, hxy, hy₁.ne, hy₂.ne]
  have hcomp_rhs : ∑ z ∈ G.neighborFinset x, (f ∘ φ) z =
      (fiberNeighborCount G φ x y₁ : ℝ) - (fiberNeighborCount G φ x y₂ : ℝ) := by
    simp_rw [Function.comp_apply, hf_decomp]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
      fiberNeighborCount_def, fiberNeighborCount_def]
  have hdiff : (fiberNeighborCount G φ x y₁ : ℝ) - (fiberNeighborCount G φ x y₂ : ℝ) = 0 := by
    rw [← hcomp_rhs, ← hcomp, hcomp_lhs]
  exact Nat.cast_injective (sub_eq_zero.mp hdiff)

private lemma harmonicMorphism_of_horizontallyConformal {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱}
    [G.LocallyFinite] [𝒢.LocallyFinite] {φ : V → 𝒱}
    (hhc : IsHorizontallyConformal G 𝒢 φ) :
    IsHarmonicMorphism G 𝒢 φ := by
  rintro y _ x rfl f hf
  rw [isHarmonicAt_def] at hf ⊢
  obtain ⟨c, hc⟩ := (isHorizontallyConformal_iff_exists G 𝒢 φ).mp hhc |>.2 x
  have hdeg := degree_eq_of_forall_fiberNeighborCount_eq G 𝒢 hhc.weakHomomorphism x c hc
  have hcomp := sum_neighborFinset_comp_eq G 𝒢 hhc.weakHomomorphism x f
  have hcongr : ∑ y' ∈ 𝒢.neighborFinset (φ x), (fiberNeighborCount G φ x y' : ℝ) * f y' =
      (c : ℝ) * ∑ y' ∈ 𝒢.neighborFinset (φ x), f y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' hy' ↦ ?_
    rw [hc y' ((𝒢.mem_neighborFinset (φ x) y').mp hy')]
  change (G.degree x : ℝ) * f (φ x) = ∑ z ∈ G.neighborFinset x, f (φ z)
  rw [hcomp, hcongr, ← hf, hdeg]
  push_cast
  ring

/-- **Urakawa's Theorem**: a surjective map between locally finite simple graphs is a discrete
harmonic morphism if and only if it is horizontally conformal. -/
theorem isHarmonicMorphism_iff_isHorizontallyConformal
    (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱) [G.LocallyFinite] [𝒢.LocallyFinite]
    {φ : V → 𝒱} (hφ : Function.Surjective φ) :
    IsHarmonicMorphism G 𝒢 φ ↔ IsHorizontallyConformal G 𝒢 φ :=
  ⟨fun hhm ↦ ⟨weakHomomorphism_of_harmonicMorphism hφ hhm,
      fiberNeighborCount_eq_of_harmonicMorphism hφ hhm⟩,
    harmonicMorphism_of_horizontallyConformal⟩

/-- When all vertices in `G` and `𝒢` have positive degree, `IsHarmonicMorphism G 𝒢 φ` is
equivalent to preservation of vanishing of the random-walk Laplacian. -/
theorem isHarmonicMorphism_iff_rwLaplacian
    (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱) [G.LocallyFinite] [𝒢.LocallyFinite]
    (hG : ∀ x : V, 0 < G.degree x) (h𝒢 : ∀ y : 𝒱, 0 < 𝒢.degree y)
    (φ : V → 𝒱) :
    IsHarmonicMorphism G 𝒢 φ ↔
      ∀ y ∈ Set.range φ, ∀ x : V, φ x = y →
        ∀ f : 𝒱 → ℝ, rwLaplacian 𝒢 f y = 0 → rwLaplacian G (f ∘ φ) x = 0 := by
  constructor
  · intro h y hy x hxy f hf
    rw [← isHarmonicAt_iff_rwLaplacian_eq_zero G (f ∘ φ) (hG x)]
    exact h y hy x hxy f ((isHarmonicAt_iff_rwLaplacian_eq_zero 𝒢 f (h𝒢 y)).mpr hf)
  · intro h y hy x hxy f hf
    rw [isHarmonicAt_iff_rwLaplacian_eq_zero G (f ∘ φ) (hG x)]
    exact h y hy x hxy f ((isHarmonicAt_iff_rwLaplacian_eq_zero 𝒢 f (h𝒢 y)).mp hf)

/-- **Urakawa's Theorem (Laplacian form)**: when all vertices in `G` and `𝒢` have positive
degree, a surjective map `φ` pulls back functions with vanishing random-walk Laplacian at
`φ x` to functions with vanishing random-walk Laplacian at `x` if and only if `φ` is
horizontally conformal. -/
theorem isHarmonicMorphism_iff_isHorizontallyConformal_of_degree_pos
    (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱) [G.LocallyFinite] [𝒢.LocallyFinite]
    (hG : ∀ x : V, 0 < G.degree x) (h𝒢 : ∀ y : 𝒱, 0 < 𝒢.degree y)
    {φ : V → 𝒱} (hφ : Function.Surjective φ) :
    (∀ y ∈ Set.range φ, ∀ x : V, φ x = y →
      ∀ f : 𝒱 → ℝ, rwLaplacian 𝒢 f y = 0 → rwLaplacian G (f ∘ φ) x = 0) ↔
      IsHorizontallyConformal G 𝒢 φ :=
  (isHarmonicMorphism_iff_rwLaplacian G 𝒢 hG h𝒢 φ).symm.trans
    (isHarmonicMorphism_iff_isHorizontallyConformal G 𝒢 hφ)

end HorizontalConformalityAndUrakawa

/-! ### 4. Combinatorial Conformality -/

section CombinatorialConformality

variable {V 𝒱 : Type*}

/-- A vertex map `φ : V → 𝒱` is combinatorially conformal from `G` to `𝒢` if it is a weak
homomorphism and for every `x : V`, the extended fiber neighbor count
`extFiberNeighborCount G φ x y'` is constant over `{φ x} ∪ N_𝒢(φ x)`. -/
def IsCombinatoriallyConformal (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱) [G.LocallyFinite]
    (φ : V → 𝒱) : Prop :=
  IsWeakHomomorphism G 𝒢 φ ∧
    ∀ (y : 𝒱) (x : V), φ x = y →
      ∀ ⦃y₁ y₂ : 𝒱⦄, (𝒢.Adj y y₁ ∨ y₁ = y) → (𝒢.Adj y y₂ ∨ y₂ = y) →
        extFiberNeighborCount G φ x y₁ = extFiberNeighborCount G φ x y₂

/-- Definitional equation for `PaperLib.SimpleGraph.IsCombinatoriallyConformal`. -/
theorem isCombinatoriallyConformal_def (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱) [G.LocallyFinite]
    (φ : V → 𝒱) :
    IsCombinatoriallyConformal G 𝒢 φ ↔
      IsWeakHomomorphism G 𝒢 φ ∧
        ∀ (y : 𝒱) (x : V), φ x = y →
          ∀ ⦃y₁ y₂ : 𝒱⦄, (𝒢.Adj y y₁ ∨ y₁ = y) → (𝒢.Adj y y₂ ∨ y₂ = y) →
            extFiberNeighborCount G φ x y₁ = extFiberNeighborCount G φ x y₂ :=
  Iff.rfl

/-- Combinatorial conformality is equivalent to being a weak homomorphism such that at each
`x : V`, the extended fiber neighbor count is constant on `{φ x} ∪ N_𝒢(φ x)`. -/
theorem isCombinatoriallyConformal_iff_exists (G : SimpleGraph V) (𝒢 : SimpleGraph 𝒱)
    [G.LocallyFinite] (φ : V → 𝒱) :
    IsCombinatoriallyConformal G 𝒢 φ ↔
      IsWeakHomomorphism G 𝒢 φ ∧
        ∀ x : V, ∃ c : ℕ, ∀ y' : 𝒱,
          (𝒢.Adj (φ x) y' ∨ y' = φ x) → extFiberNeighborCount G φ x y' = c := by
  constructor
  · rintro ⟨hweak, hcc⟩
    exact ⟨hweak, fun x ↦ ⟨extFiberNeighborCount G φ x (φ x),
      fun y' hy' ↦ hcc (φ x) x rfl hy' (Or.inr rfl)⟩⟩
  · rintro ⟨hweak, hex⟩
    refine ⟨hweak, fun y x hxy y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hex x
    subst hxy
    rw [hc y₁ hy₁, hc y₂ hy₂]

/-- The identity map on any locally finite graph is combinatorially conformal. -/
@[simp]
theorem isCombinatoriallyConformal_id (G : SimpleGraph V) [G.LocallyFinite] :
    IsCombinatoriallyConformal G G id := by
  classical
  refine ⟨isWeakHomomorphism_id G, fun y x hxy y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  cases hxy
  have hcard : ∀ u : V, (G.Adj x u ∨ u = x) → extFiberNeighborCount G id x u = 1 := by
    intro u hu
    rw [extFiberNeighborCount_def]
    have hfilt : (insert x (G.neighborFinset x)).filter (fun z : V ↦ id z = u) = {u} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, mem_neighborFinset, id_eq,
        Finset.mem_singleton]
      refine ⟨fun h ↦ h.2, ?_⟩
      rintro rfl
      rcases hu with hadj | rfl
      · exact ⟨Or.inr hadj, rfl⟩
      · exact ⟨Or.inl rfl, rfl⟩
    rw [hfilt, Finset.card_singleton]
  rw [hcard y₁ hy₁, hcard y₂ hy₂]

/-- Every combinatorially conformal map is horizontally conformal. -/
theorem IsCombinatoriallyConformal.isHorizontallyConformal
    {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱} [G.LocallyFinite] {φ : V → 𝒱}
    (hcc : IsCombinatoriallyConformal G 𝒢 φ) :
    IsHorizontallyConformal G 𝒢 φ := by
  refine ⟨hcc.1, fun y x hxy y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  rw [← extFiberNeighborCount_of_ne G φ (hxy ▸ hy₁.ne),
    ← extFiberNeighborCount_of_ne G φ (hxy ▸ hy₂.ne)]
  exact hcc.2 y x hxy (Or.inl hy₁) (Or.inl hy₂)

/-- Every surjective combinatorially conformal map is a discrete harmonic morphism. -/
theorem IsCombinatoriallyConformal.isHarmonicMorphism
    {G : SimpleGraph V} {𝒢 : SimpleGraph 𝒱} [G.LocallyFinite] [𝒢.LocallyFinite]
    {φ : V → 𝒱} (hcc : IsCombinatoriallyConformal G 𝒢 φ) (hφ : Function.Surjective φ) :
    IsHarmonicMorphism G 𝒢 φ :=
  (isHarmonicMorphism_iff_isHorizontallyConformal G 𝒢 hφ).mpr hcc.isHorizontallyConformal

end CombinatorialConformality

/-! ### 5. Pushforward Quotient Graphs -/

section QuotientGraph

variable {V 𝒱 : Type*}

/-- Every vertex map `φ : V → 𝒱` is a weak homomorphism from `G` to its pushforward quotient
graph `G.map φ`. -/
@[simp]
theorem isWeakHomomorphism_map (G : SimpleGraph V) (φ : V → 𝒱) :
    IsWeakHomomorphism G (G.map φ) φ := by
  intro x z hxz
  by_cases h : φ x = φ z
  · exact Or.inr h
  · exact Or.inl (map_adj_apply' hxz h)

/-- The pushforward quotient graph `G.map φ` of a connected graph `G` under a surjective
vertex map `φ` is connected. -/
theorem connected_map {G : SimpleGraph V} {φ : V → 𝒱}
    (hG : G.Connected) (hφ : Function.Surjective φ) :
    (G.map φ).Connected :=
  (isWeakHomomorphism_map G φ).connected_of_surjective hG hφ

private lemma eq_of_ne_of_ne_of_fintype_card_le_two {α : Type*} [Fintype α]
    {a b c : α} (hba : b ≠ a) (hca : c ≠ a) (hcard : Fintype.card α ≤ 2) :
    b = c := by
  classical
  by_contra hbc
  have h1 : a ∉ ({b, c} : Finset α) := by simp [hba.symm, hca.symm]
  have h2 : b ∉ ({c} : Finset α) := Finset.notMem_singleton.mpr hbc
  have h3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hle : ({a, b, c} : Finset α).card ≤ Fintype.card α := by
    simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ _)
  omega

private lemma isHorizontallyConformal_of_fintype_card_le_two {G : SimpleGraph V}
    {𝒢 : SimpleGraph 𝒱} [G.LocallyFinite] [Fintype 𝒱] {φ : V → 𝒱}
    (hweak : IsWeakHomomorphism G 𝒢 φ) (hcard : Fintype.card 𝒱 ≤ 2) :
    IsHorizontallyConformal G 𝒢 φ := by
  refine ⟨hweak, fun y x _ y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  rw [eq_of_ne_of_ne_of_fintype_card_le_two hy₁.ne' hy₂.ne' hcard]

/-- Any map into a vertex type of cardinality at most `2` is horizontally conformal onto its
pushforward quotient graph `G.map φ`. -/
theorem isHorizontallyConformal_map_of_card_le_two (G : SimpleGraph V) [G.LocallyFinite]
    [Fintype 𝒱] (φ : V → 𝒱) (hcard : Fintype.card 𝒱 ≤ 2) :
    IsHorizontallyConformal G (G.map φ) φ :=
  isHorizontallyConformal_of_fintype_card_le_two (isWeakHomomorphism_map G φ) hcard

/-- Any surjective map into a vertex type of cardinality at most `2` is a harmonic morphism
onto its pushforward quotient graph `G.map φ`. -/
theorem isHarmonicMorphism_map_of_card_le_two (G : SimpleGraph V) [G.LocallyFinite]
    [Fintype 𝒱] {φ : V → 𝒱} [(G.map φ).LocallyFinite]
    (hφ : Function.Surjective φ) (hcard : Fintype.card 𝒱 ≤ 2) :
    IsHarmonicMorphism G (G.map φ) φ :=
  (isHarmonicMorphism_iff_isHorizontallyConformal G (G.map φ) hφ).mpr
    (isHorizontallyConformal_map_of_card_le_two G φ hcard)

end QuotientGraph

/-! ### 6. Concrete Separating Witnesses -/

section Witnesses

/-- The parity projection `Fin 4 → Fin 2` mapping the `4`-cycle `C_4` onto `K_2`. -/
def cycleFourToCompleteTwo (i : Fin 4) : Fin 2 :=
  ⟨i.1 % 2, Nat.mod_lt i.1 (by decide)⟩

/-- Evaluation formula for `PaperLib.SimpleGraph.cycleFourToCompleteTwo`. -/
@[simp]
theorem cycleFourToCompleteTwo_apply (i : Fin 4) :
    cycleFourToCompleteTwo i = ⟨i.1 % 2, Nat.mod_lt i.1 (by decide)⟩ := by
  rfl

/-- `cycleFourToCompleteTwo` is surjective onto `Fin 2`. -/
theorem cycleFourToCompleteTwo_surjective :
    Function.Surjective cycleFourToCompleteTwo := by
  intro y
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- The parity projection `C_4 → K_2` is horizontally conformal. -/
theorem isHorizontallyConformal_cycleGraph_four :
    IsHorizontallyConformal (cycleGraph 4) (⊤ : SimpleGraph (Fin 2)) cycleFourToCompleteTwo := by
  refine isHorizontallyConformal_of_fintype_card_le_two ?_ (by simp)
  intro x z hxz
  fin_cases x <;> fin_cases z <;> simp_all [cycleGraph_adj, cycleFourToCompleteTwo]

/-- The parity projection `C_4 → K_2` is a discrete harmonic morphism. -/
theorem isHarmonicMorphism_cycleGraph_four :
    IsHarmonicMorphism (cycleGraph 4) (⊤ : SimpleGraph (Fin 2)) cycleFourToCompleteTwo :=
  (isHarmonicMorphism_iff_isHorizontallyConformal (cycleGraph 4) (⊤ : SimpleGraph (Fin 2))
    cycleFourToCompleteTwo_surjective).mpr isHorizontallyConformal_cycleGraph_four

/-- The parity projection `C_4 → K_2` is not combinatorially conformal: at `x = 0`, the extended
fiber neighbor count is `2` over `1` but `1` over `0`. -/
theorem not_isCombinatoriallyConformal_cycleGraph_four :
    ¬ IsCombinatoriallyConformal (cycleGraph 4) (⊤ : SimpleGraph (Fin 2))
      cycleFourToCompleteTwo := by
  intro hcc
  have h := hcc.2 0 0 rfl (y₁ := 1) (y₂ := 0) (Or.inl (by decide)) (Or.inr rfl)
  have hne : cycleFourToCompleteTwo 0 ≠ (1 : Fin 2) := by decide
  have hself := extFiberNeighborCount_self (cycleGraph 4) cycleFourToCompleteTwo 0
  change extFiberNeighborCount (cycleGraph 4) cycleFourToCompleteTwo 0 0 =
    fiberNeighborCount (cycleGraph 4) cycleFourToCompleteTwo 0 0 + 1 at hself
  rw [extFiberNeighborCount_of_ne (cycleGraph 4) cycleFourToCompleteTwo hne, hself] at h
  have h1 : fiberNeighborCount (cycleGraph 4) cycleFourToCompleteTwo 0 1 = 2 := by
    rw [fiberNeighborCount_def, cycleGraph_neighborFinset]
    decide
  have h0 : fiberNeighborCount (cycleGraph 4) cycleFourToCompleteTwo 0 0 = 0 := by
    rw [fiberNeighborCount_def, cycleGraph_neighborFinset]
    decide
  omega

/-- The identity map `K_3 → K_3` is combinatorially conformal. -/
theorem isCombinatoriallyConformal_top_finThree :
    IsCombinatoriallyConformal (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) id :=
  isCombinatoriallyConformal_id (⊤ : SimpleGraph (Fin 3))

/-- The identity map `K_2 → ⊥` is not a weak graph homomorphism. -/
theorem not_isWeakHomomorphism_top_bot_finTwo :
    ¬ IsWeakHomomorphism (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) id := by
  intro h
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  rcases h hadj with hbot | heq
  · exact hbot
  · exact absurd heq (by decide)

/-- The identity map `K_2 → ⊥` is not a discrete harmonic morphism. -/
theorem not_isHarmonicMorphism_top_bot_finTwo :
    ¬ IsHarmonicMorphism (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) id := by
  intro h
  have hhc := (isHarmonicMorphism_iff_isHorizontallyConformal
    (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) Function.surjective_id).mp h
  exact not_isWeakHomomorphism_top_bot_finTwo hhc.weakHomomorphism

end Witnesses

end PaperLib.SimpleGraph
