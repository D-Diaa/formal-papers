/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Wave Cones, Iterated Laminates, and Directional Convex Hulls

This module develops Tartar's general algebraic and convex-analytic theory of wave cones,
iterated laminates, $\Lambda$-convex and $\Lambda$-affine functions, and $\Lambda$-convex
separation hulls over arbitrary real vector spaces:

1. **Iterated laminates and lamination convex hull** (`\label{def:cc-laminates}`):
   recursive $\Lambda$-laminates `PaperLib.CompensatedCompactness.laminateIter`, the first
   laminate `PaperLib.CompensatedCompactness.firstLaminate`, and the lamination convex hull
   `PaperLib.CompensatedCompactness.laminationConvexHull`, with centered decomposition and
   midpoint helpers and joint monotonicity in $(\Lambda, C)$.
2. **Directional convexity, affinity, and $\Lambda$-convex hulls** (`\label{def:cc-dir-convex}`,
   `\label{thm:cc-hull-hierarchy}`):
   `PaperLib.CompensatedCompactness.IsDirConvex`, `PaperLib.CompensatedCompactness.IsDirAffine`,
   and `PaperLib.CompensatedCompactness.dirConvexHull`, strict separation duality,
   arbitrary-threshold characterization, convex-cone and bounded-above supremum permanence,
   $\Lambda$-affine zero-set transfer, the inclusion hierarchy
   $C \subseteq C^{\mathrm{lc},\Lambda} \subseteq C^\Lambda$, idempotence
   $(C^\Lambda)^\Lambda = C^\Lambda$, and the sandwich collapse criterion
   $C^{1,\Lambda} = C^{\mathrm{lc},\Lambda} = C^\Lambda = S$.
3. **Planar cross-cone witnesses** (`\label{thm:cc-hull-hierarchy}`(v)):
   `PaperLib.CompensatedCompactness.planarCrossCone` on $\mathbb{R} \times \mathbb{R}$, proving
   that the hyperbolic product $(x, y) \mapsto x y$ is $\Lambda_{\times}$-affine yet not globally
   convex, that $(0, 0)$ lies in the first laminate of $\{(1, 0), (-1, 0)\}$ outside the base set,
   and that $0 \notin \Lambda$ can force $C^{1,\Lambda} = \emptyset$ on a nonempty singleton $C$.

## Main definitions

* `PaperLib.CompensatedCompactness.laminateIter`, `PaperLib.CompensatedCompactness.firstLaminate`,
  `PaperLib.CompensatedCompactness.laminationConvexHull`
* `PaperLib.CompensatedCompactness.IsDirConvex`, `PaperLib.CompensatedCompactness.IsDirAffine`,
  `PaperLib.CompensatedCompactness.dirConvexHull`
* `PaperLib.CompensatedCompactness.planarCrossCone`

## Main results

* `PaperLib.CompensatedCompactness.notMem_dirConvexHull_iff`,
  `PaperLib.CompensatedCompactness.mem_dirConvexHull_iff_forall_le`
* `PaperLib.CompensatedCompactness.isDirConvex_of_convexOn`,
  `PaperLib.CompensatedCompactness.isDirConvex_sSup_image`,
  `PaperLib.CompensatedCompactness.isDirAffine_of_exists_line_eq`,
  `PaperLib.CompensatedCompactness.IsDirAffine.eq_zero_of_mem_dirConvexHull`
* `PaperLib.CompensatedCompactness.laminateIter_subset_dirConvexHull`,
  `PaperLib.CompensatedCompactness.laminationConvexHull_subset_dirConvexHull`,
  `PaperLib.CompensatedCompactness.dirConvexHull_idem`,
  `PaperLib.CompensatedCompactness.hulls_eq_of_subset_firstLaminate_of_dirConvexHull_subset`
* `PaperLib.CompensatedCompactness.isDirAffine_planarHyperbolicProd`,
  `PaperLib.CompensatedCompactness.not_convexOn_planarHyperbolicProd`

## References

* L. Tartar, *The Compensated Compactness Method Applied to Systems of Conservation Laws*, in
  *Systems of Nonlinear Partial Differential Equations*, Springer, 1983, pp. 263--285,
  DOI `10.1007/978-94-009-7189-9_13`.
* L. C. Evans, *Weak Convergence Methods for Nonlinear Partial Differential Equations*, CBMS
  Regional Conference Series in Mathematics 74, AMS, 1990, DOI `10.1090/cbms/074`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, DOI `10.1090/gsm/019`.
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Applied Mathematical Sciences 115,
  Springer, 2010, DOI `10.1007/978-1-4419-7055-8`.
-/

public section

namespace PaperLib.CompensatedCompactness

open Set

/-! ### 1. Iterated Wave-Cone Laminates and Lamination Convex Hull -/

section Laminates

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The $k$-th iterated $\Lambda$-laminate $C^{k,\Lambda}$ of a subset $C \subseteq V$ with
respect to a directional cone $\Lambda \subseteq V$. -/
def laminateIter (Λ C : Set V) : ℕ → Set V
  | 0 => C
  | k + 1 =>
    {z : V | ∃ z₁ ∈ laminateIter Λ C k, ∃ z₂ ∈ laminateIter Λ C k,
      z₁ - z₂ ∈ Λ ∧ ∃ t ∈ Icc (0 : ℝ) 1, z = t • z₁ + (1 - t) • z₂}

@[simp, grind =]
theorem laminateIter_zero (Λ C : Set V) : laminateIter Λ C 0 = C := by rfl

theorem laminateIter_succ (Λ C : Set V) (k : ℕ) :
    laminateIter Λ C (k + 1) =
      {z : V | ∃ z₁ ∈ laminateIter Λ C k, ∃ z₂ ∈ laminateIter Λ C k,
        z₁ - z₂ ∈ Λ ∧ ∃ t ∈ Icc (0 : ℝ) 1, z = t • z₁ + (1 - t) • z₂} := by rfl

@[grind =]
theorem mem_laminateIter_succ_iff {Λ C : Set V} {k : ℕ} {z : V} :
    z ∈ laminateIter Λ C (k + 1) ↔
      ∃ z₁ ∈ laminateIter Λ C k, ∃ z₂ ∈ laminateIter Λ C k,
        z₁ - z₂ ∈ Λ ∧ ∃ t ∈ Icc (0 : ℝ) 1, z = t • z₁ + (1 - t) • z₂ := Iff.rfl

/-- The first $\Lambda$-laminate $C^{1,\Lambda}$ of $C \subseteq V$, consisting of segments
$t z_1 + (1 - t) z_2$ ($t \in [0, 1]$) with $z_1, z_2 \in C$ and $z_1 - z_2 \in \Lambda$. -/
def firstLaminate (Λ C : Set V) : Set V := laminateIter Λ C 1

theorem firstLaminate_def (Λ C : Set V) : firstLaminate Λ C = laminateIter Λ C 1 := by rfl

@[grind =]
theorem mem_firstLaminate_iff {Λ C : Set V} {z : V} :
    z ∈ firstLaminate Λ C ↔
      ∃ z₁ ∈ C, ∃ z₂ ∈ C, z₁ - z₂ ∈ Λ ∧ ∃ t ∈ Icc (0 : ℝ) 1, z = t • z₁ + (1 - t) • z₂ :=
  Iff.rfl

/-- The lamination convex hull $C^{\mathrm{lc},\Lambda} = \bigcup_{k=0}^\infty C^{k,\Lambda}$
of $C \subseteq V$ with respect to $\Lambda \subseteq V$. -/
def laminationConvexHull (Λ C : Set V) : Set V := ⋃ k : ℕ, laminateIter Λ C k

theorem laminationConvexHull_def (Λ C : Set V) :
    laminationConvexHull Λ C = ⋃ k : ℕ, laminateIter Λ C k := by rfl

@[grind =]
theorem mem_laminationConvexHull_iff {Λ C : Set V} {z : V} :
    z ∈ laminationConvexHull Λ C ↔ ∃ k : ℕ, z ∈ laminateIter Λ C k := mem_iUnion

/-- Every iterate $C^{k,\Lambda}$ is contained in $C^{\mathrm{lc},\Lambda}$. -/
theorem laminateIter_subset_laminationConvexHull (Λ C : Set V) (k : ℕ) :
    laminateIter Λ C k ⊆ laminationConvexHull Λ C :=
  subset_iUnion (laminateIter Λ C) k

/-- The base set $C = C^{0,\Lambda}$ is unconditionally contained in $C^{\mathrm{lc},\Lambda}$. -/
theorem subset_laminationConvexHull (Λ C : Set V) : C ⊆ laminationConvexHull Λ C :=
  laminateIter_subset_laminationConvexHull Λ C 0

/-- The first laminate $C^{1,\Lambda}$ is contained in $C^{\mathrm{lc},\Lambda}$. -/
theorem firstLaminate_subset_laminationConvexHull (Λ C : Set V) :
    firstLaminate Λ C ⊆ laminationConvexHull Λ C :=
  laminateIter_subset_laminationConvexHull Λ C 1

/-- When $0 \in \Lambda$, the laminate filtration $k \mapsto C^{k,\Lambda}$ is increasing. -/
theorem subset_laminateIter_succ_of_zero_mem {Λ : Set V} (h0 : (0 : V) ∈ Λ) (C : Set V)
    (k : ℕ) : laminateIter Λ C k ⊆ laminateIter Λ C (k + 1) := by
  intro z hz
  refine ⟨z, hz, z, hz, ?_, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · simpa using h0
  · simp

/-- When $0 \in \Lambda$, the base set $C$ is contained in its first laminate $C^{1,\Lambda}$. -/
theorem subset_firstLaminate_of_zero_mem {Λ : Set V} (h0 : (0 : V) ∈ Λ) (C : Set V) :
    C ⊆ firstLaminate Λ C :=
  subset_laminateIter_succ_of_zero_mem h0 C 0

/-- Midpoint constructor for `firstLaminate`: if $z_1, z_2 \in C$ and $z_1 - z_2 \in \Lambda$,
then $\frac{1}{2} z_1 + \frac{1}{2} z_2 \in C^{1,\Lambda}$. -/
theorem midpoint_mem_firstLaminate {Λ C : Set V} {z₁ z₂ : V} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hΛ : z₁ - z₂ ∈ Λ) : (2⁻¹ : ℝ) • z₁ + (2⁻¹ : ℝ) • z₂ ∈ firstLaminate Λ C := by
  refine ⟨z₁, hz₁, z₂, hz₂, hΛ, 2⁻¹, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hhalf : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [hhalf]

/-- Centered perturbation constructor for `firstLaminate`: if $\lambda \in [0, 1]$,
$z + (1 - \lambda) w \in C$, $z - \lambda w \in C$, and $w \in \Lambda$, then
$z \in C^{1,\Lambda}$. -/
theorem add_smul_sub_mem_firstLaminate {Λ C : Set V} {z w : V} {lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hz₁ : z + (1 - lam) • w ∈ C) (hz₂ : z - lam • w ∈ C)
    (hw : w ∈ Λ) : z ∈ firstLaminate Λ C := by
  refine ⟨z + (1 - lam) • w, hz₁, z - lam • w, hz₂, ?_, lam, hlam, ?_⟩
  · have hdiff : (z + (1 - lam) • w) - (z - lam • w) = w := by module
    rwa [hdiff]
  · module

/-- Joint monotonicity of $C^{k,\Lambda}$ in the directional cone $\Lambda$ and the set $C$. -/
theorem laminateIter_mono {Λ₁ Λ₂ C₁ C₂ : Set V} (hΛ : Λ₁ ⊆ Λ₂) (hC : C₁ ⊆ C₂) :
    ∀ k : ℕ, laminateIter Λ₁ C₁ k ⊆ laminateIter Λ₂ C₂ k
  | 0 => hC
  | k + 1 => by
    rintro z ⟨z₁, hz₁, z₂, hz₂, hdiff, t, ht, rfl⟩
    exact ⟨z₁, laminateIter_mono hΛ hC k hz₁, z₂, laminateIter_mono hΛ hC k hz₂,
      hΛ hdiff, t, ht, rfl⟩

/-- Joint monotonicity of $C^{1,\Lambda}$ in $\Lambda$ and $C$. -/
theorem firstLaminate_mono {Λ₁ Λ₂ C₁ C₂ : Set V} (hΛ : Λ₁ ⊆ Λ₂) (hC : C₁ ⊆ C₂) :
    firstLaminate Λ₁ C₁ ⊆ firstLaminate Λ₂ C₂ :=
  laminateIter_mono hΛ hC 1

/-- Joint monotonicity of $C^{\mathrm{lc},\Lambda}$ in $\Lambda$ and $C$. -/
theorem laminationConvexHull_mono {Λ₁ Λ₂ C₁ C₂ : Set V} (hΛ : Λ₁ ⊆ Λ₂) (hC : C₁ ⊆ C₂) :
    laminationConvexHull Λ₁ C₁ ⊆ laminationConvexHull Λ₂ C₂ :=
  iUnion_mono fun k ↦ laminateIter_mono hΛ hC k

end Laminates

/-! ### 2. Directional Convexity, Directional Affinity, and the $\Lambda$-Convex Hull -/

section DirConvex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real-valued function $G \colon V \to \mathbb{R}$ is **$\Lambda$-convex** if its restriction
$t \mapsto G(z_0 + t v)$ is convex on $\mathbb{R}$ for every base point $z_0 \in V$ and every
direction $v \in \Lambda$. -/
def IsDirConvex (Λ : Set V) (G : V → ℝ) : Prop :=
  ∀ z₀ : V, ∀ v ∈ Λ, ConvexOn ℝ univ (fun t : ℝ ↦ G (z₀ + t • v))

theorem isDirConvex_def (Λ : Set V) (G : V → ℝ) :
    IsDirConvex Λ G = ∀ z₀ : V, ∀ v ∈ Λ, ConvexOn ℝ univ (fun t : ℝ ↦ G (z₀ + t • v)) := by rfl

@[grind =]
theorem isDirConvex_iff {Λ : Set V} {G : V → ℝ} :
    IsDirConvex Λ G ↔ ∀ z₀ : V, ∀ v ∈ Λ, ConvexOn ℝ univ (fun t : ℝ ↦ G (z₀ + t • v)) :=
  Iff.rfl

/-- A real-valued function $G \colon V \to \mathbb{R}$ is **$\Lambda$-affine** if both $G$ and
$-G$ are $\Lambda$-convex. -/
def IsDirAffine (Λ : Set V) (G : V → ℝ) : Prop :=
  IsDirConvex Λ G ∧ IsDirConvex Λ (-G)

theorem isDirAffine_def (Λ : Set V) (G : V → ℝ) :
    IsDirAffine Λ G = (IsDirConvex Λ G ∧ IsDirConvex Λ (-G)) := by rfl

@[simp, grind =]
theorem isDirAffine_iff {Λ : Set V} {G : V → ℝ} :
    IsDirAffine Λ G ↔ IsDirConvex Λ G ∧ IsDirConvex Λ (-G) := Iff.rfl

/-- The **$\Lambda$-convex hull** $C^\Lambda$ of $C \subseteq V$: the set of points $z \in V$
such that every $\Lambda$-convex function $G \colon V \to \mathbb{R}$ satisfying $G|_C \le 0$
also satisfies $G(z) \le 0$. -/
def dirConvexHull (Λ C : Set V) : Set V :=
  {z : V | ∀ G : V → ℝ, IsDirConvex Λ G → (∀ w ∈ C, G w ≤ 0) → G z ≤ 0}

theorem dirConvexHull_def (Λ C : Set V) :
    dirConvexHull Λ C =
      {z : V | ∀ G : V → ℝ, IsDirConvex Λ G → (∀ w ∈ C, G w ≤ 0) → G z ≤ 0} := by rfl

@[grind =]
theorem mem_dirConvexHull_iff {Λ C : Set V} {z : V} :
    z ∈ dirConvexHull Λ C ↔
      ∀ G : V → ℝ, IsDirConvex Λ G → (∀ w ∈ C, G w ≤ 0) → G z ≤ 0 := Iff.rfl

/-- Strict separation characterization of $C^\Lambda$: $z \notin C^\Lambda$ if and only if there
exists a $\Lambda$-convex function $G \colon V \to \mathbb{R}$ with $G|_C \le 0$ and $G(z) > 0$. -/
theorem notMem_dirConvexHull_iff {Λ C : Set V} {z : V} :
    z ∉ dirConvexHull Λ C ↔
      ∃ G : V → ℝ, IsDirConvex Λ G ∧ (∀ w ∈ C, G w ≤ 0) ∧ 0 < G z := by
  rw [mem_dirConvexHull_iff]
  push Not
  rfl

/-- Every constant function $V \to \mathbb{R}$ is $\Lambda$-convex. -/
theorem isDirConvex_const (Λ : Set V) (c : ℝ) : IsDirConvex Λ (fun _ : V ↦ c) := by
  intro _ _ _
  exact convexOn_const c convex_univ

/-- Sum of two $\Lambda$-convex functions is $\Lambda$-convex. -/
theorem IsDirConvex.add {Λ : Set V} {G₁ G₂ : V → ℝ} (h₁ : IsDirConvex Λ G₁)
    (h₂ : IsDirConvex Λ G₂) : IsDirConvex Λ (G₁ + G₂) :=
  fun z₀ v hv ↦ (h₁ z₀ v hv).add (h₂ z₀ v hv)

/-- Nonnegative scalar multiple of a $\Lambda$-convex function is $\Lambda$-convex. -/
theorem IsDirConvex.smul {Λ : Set V} {G : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hG : IsDirConvex Λ G) :
    IsDirConvex Λ (c • G) :=
  fun z₀ v hv ↦ (hG z₀ v hv).smul hc

/-- Adding a constant to a $\Lambda$-convex function preserves $\Lambda$-convexity. -/
theorem IsDirConvex.add_const {Λ : Set V} {G : V → ℝ} (hG : IsDirConvex Λ G) (c : ℝ) :
    IsDirConvex Λ (fun z ↦ G z + c) :=
  hG.add (isDirConvex_const Λ c)

/-- Subtracting a constant from a $\Lambda$-convex function preserves $\Lambda$-convexity. -/
theorem IsDirConvex.sub_const {Λ : Set V} {G : V → ℝ} (hG : IsDirConvex Λ G) (c : ℝ) :
    IsDirConvex Λ (fun z ↦ G z - c) := by
  simpa [sub_eq_add_neg] using hG.add_const (-c)

/-- Pointwise binary maximum of two $\Lambda$-convex functions is $\Lambda$-convex. -/
theorem IsDirConvex.max {Λ : Set V} {G₁ G₂ : V → ℝ} (h₁ : IsDirConvex Λ G₁)
    (h₂ : IsDirConvex Λ G₂) : IsDirConvex Λ (fun z ↦ max (G₁ z) (G₂ z)) :=
  fun z₀ v hv ↦ (h₁ z₀ v hv).sup (h₂ z₀ v hv)

/-- Translation of a $\Lambda$-convex function is $\Lambda$-convex. -/
theorem IsDirConvex.comp_add_right {Λ : Set V} {G : V → ℝ} (hG : IsDirConvex Λ G) (w₀ : V) :
    IsDirConvex Λ (fun z ↦ G (z + w₀)) := by
  intro z₀ v hv
  simpa only [add_right_comm z₀ _ w₀] using hG (z₀ + w₀) v hv

/-- Anti-monotonicity of $\Lambda$-convexity in the directional cone $\Lambda$. -/
theorem IsDirConvex.anti {Λ₁ Λ₂ : Set V} (hΛ : Λ₁ ⊆ Λ₂) {G : V → ℝ} (hG : IsDirConvex Λ₂ G) :
    IsDirConvex Λ₁ G :=
  fun z₀ v hv ↦ hG z₀ v (hΛ hv)

/-- Pointwise `iSup` of a nonempty, pointwise bounded-above family of $\Lambda$-convex functions
is $\Lambda$-convex. -/
theorem isDirConvex_iSup {ι : Sort*} [Nonempty ι] {Λ : Set V} {G : ι → V → ℝ}
    (hG : ∀ i : ι, IsDirConvex Λ (G i))
    (hbdd : ∀ z : V, BddAbove (range fun i : ι ↦ G i z)) :
    IsDirConvex Λ (fun z ↦ ⨆ i : ι, G i z) := by
  intro z₀ v hv
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  dsimp only
  refine ciSup_le fun i ↦ ?_
  calc
    G i (z₀ + (a • s + b • t) • v)
      ≤ a • G i (z₀ + s • v) + b • G i (z₀ + t • v) :=
        (hG i z₀ v hv).2 (mem_univ s) (mem_univ t) ha hb hab
    _ ≤ a • (⨆ j : ι, G j (z₀ + s • v)) + b • (⨆ j : ι, G j (z₀ + t • v)) := by
        simp only [smul_eq_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (le_ciSup (hbdd (z₀ + s • v)) i) ha)
          (mul_le_mul_of_nonneg_left (le_ciSup (hbdd (z₀ + t • v)) i) hb)

/-- Pointwise supremum $\sup_{p \in S} F_p(z)$ over a nonempty parameter set $S$ is
$\Lambda$-convex whenever each $F_p$ ($p \in S$) is $\Lambda$-convex and $p \mapsto F_p(z)$ is
bounded above on $S$ at every $z \in V$. -/
theorem isDirConvex_sSup_image {α : Type*} {S : Set α} (hS : S.Nonempty) {Λ : Set V}
    {F : α → V → ℝ} (hF : ∀ p ∈ S, IsDirConvex Λ (F p))
    (hbdd : ∀ z : V, BddAbove ((fun p : α ↦ F p z) '' S)) :
    IsDirConvex Λ (fun z ↦ sSup ((fun p : α ↦ F p z) '' S)) := by
  have _ : Nonempty S := hS.to_subtype
  have hiSup : IsDirConvex Λ (fun z ↦ ⨆ q : S, F q.1 z) := by
    refine isDirConvex_iSup (fun (q : S) ↦ hF q.1 q.2) fun z ↦ ?_
    have hrange : (range fun q : S ↦ F q.1 z) = (fun p : α ↦ F p z) '' S := by
      ext y
      simp
    rw [hrange]
    exact hbdd z
  have heq : (fun z ↦ sSup ((fun p : α ↦ F p z) '' S)) = fun z ↦ ⨆ q : S, F q.1 z := by
    ext z
    rw [sSup_image']
  rwa [heq]

/-- Arbitrary-threshold characterization of $C^\Lambda$: $z \in C^\Lambda$ if and only if every
$\Lambda$-convex function bounded above by $c \in \mathbb{R}$ on $C$ is bounded above by $c$ at
$z$. -/
theorem mem_dirConvexHull_iff_forall_le {Λ C : Set V} {z : V} :
    z ∈ dirConvexHull Λ C ↔
      ∀ (G : V → ℝ) (c : ℝ), IsDirConvex Λ G → (∀ w ∈ C, G w ≤ c) → G z ≤ c := by
  constructor
  · intro hz G c hG hC
    have hsub : G z - c ≤ 0 :=
      hz (fun w ↦ G w - c) (hG.sub_const c) fun w hw ↦ sub_nonpos.mpr (hC w hw)
    exact sub_nonpos.mp hsub
  · intro h G hG hC
    exact h G 0 hG hC

/-- Upper-bound transfer from $C$ to $C^\Lambda$ for any $\Lambda$-convex function. -/
theorem IsDirConvex.le_of_mem_dirConvexHull {Λ C : Set V} {G : V → ℝ} {c : ℝ} {z : V}
    (hG : IsDirConvex Λ G) (hC : ∀ w ∈ C, G w ≤ c) (hz : z ∈ dirConvexHull Λ C) : G z ≤ c :=
  (mem_dirConvexHull_iff_forall_le.mp hz) G c hG hC

/-- Anti-monotonicity of $\Lambda$-affinity in the directional cone $\Lambda$. -/
theorem IsDirAffine.anti {Λ₁ Λ₂ : Set V} (hΛ : Λ₁ ⊆ Λ₂) {G : V → ℝ} (hG : IsDirAffine Λ₂ G) :
    IsDirAffine Λ₁ G :=
  ⟨hG.1.anti hΛ, hG.2.anti hΛ⟩

/-- Negation preserves $\Lambda$-affinity. -/
theorem IsDirAffine.neg {Λ : Set V} {G : V → ℝ} (hG : IsDirAffine Λ G) : IsDirAffine Λ (-G) := by
  refine ⟨hG.2, ?_⟩
  simpa using hG.1

/-- Sums of $\Lambda$-affine functions are $\Lambda$-affine. -/
theorem IsDirAffine.add {Λ : Set V} {G₁ G₂ : V → ℝ} (h₁ : IsDirAffine Λ G₁)
    (h₂ : IsDirAffine Λ G₂) : IsDirAffine Λ (G₁ + G₂) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  have hneg : -(G₁ + G₂) = -G₁ + -G₂ := by ext z; simp [add_comm]
  rw [hneg]
  exact h₁.2.add h₂.2

/-- Scalar multiples of $\Lambda$-affine functions by any real $c \in \mathbb{R}$ are
$\Lambda$-affine. -/
theorem IsDirAffine.smul {Λ : Set V} {G : V → ℝ} (hG : IsDirAffine Λ G) (c : ℝ) :
    IsDirAffine Λ (c • G) := by
  rcases le_total 0 c with hc | hc
  · refine ⟨hG.1.smul hc, ?_⟩
    have hneg : -(c • G) = c • (-G) := by ext z; simp
    rw [hneg]
    exact hG.2.smul hc
  · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    have hpos : c • G = (-c) • (-G) := by ext z; simp
    have hneg : -(c • G) = (-c) • G := by ext z; simp
    exact ⟨hpos ▸ hG.2.smul hnc, hneg ▸ hG.1.smul hnc⟩

/-- Sufficient criterion for $\Lambda$-affinity: if $t \mapsto G(z_0 + t v)$ is an affine
polynomial $a + b t$ along every line directed in $\Lambda$, then $G$ is $\Lambda$-affine. -/
theorem isDirAffine_of_exists_line_eq {Λ : Set V} {G : V → ℝ}
    (hline : ∀ z₀ : V, ∀ v ∈ Λ, ∃ a b : ℝ, ∀ t : ℝ, G (z₀ + t • v) = a + b * t) :
    IsDirAffine Λ G := by
  refine ⟨fun z₀ v hv ↦ ?_, fun z₀ v hv ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := hline z₀ v hv
    refine ⟨convex_univ, fun s _ t _ p q _ _ hpq ↦ ?_⟩
    simp only [hab, smul_eq_mul]
    have hlin : a + b * (p * s + q * t) = p * (a + b * s) + q * (a + b * t) := by
      linear_combination -a * hpq
    exact hlin.le
  · obtain ⟨a, b, hab⟩ := hline z₀ v hv
    refine ⟨convex_univ, fun s _ t _ p q _ _ hpq ↦ ?_⟩
    simp only [Pi.neg_apply, hab, smul_eq_mul]
    have hlin : -(a + b * (p * s + q * t)) = p * -(a + b * s) + q * -(a + b * t) := by
      linear_combination a * hpq
    exact hlin.le

/-- Zero-set transfer for $\Lambda$-affine functions: if $G$ is $\Lambda$-affine and vanishes
on $C$, then $G$ vanishes on $C^\Lambda$. -/
theorem IsDirAffine.eq_zero_of_mem_dirConvexHull {Λ C : Set V} {G : V → ℝ} {z : V}
    (hG : IsDirAffine Λ G) (hC : ∀ w ∈ C, G w = 0) (hz : z ∈ dirConvexHull Λ C) : G z = 0 := by
  have hle : G z ≤ 0 := hz G hG.1 fun w hw ↦ (hC w hw).le
  have hge : (-G) z ≤ 0 := hz (-G) hG.2 fun w hw ↦ by simp [hC w hw]
  linarith [Pi.neg_apply G z]

/-! ### 3. Inclusion Hierarchy, Monotonicity, Idempotence, and Sandwich Collapse -/

/-- Every subset $C \subseteq V$ is contained in its $\Lambda$-convex hull $C^\Lambda$. -/
theorem subset_dirConvexHull (Λ C : Set V) : C ⊆ dirConvexHull Λ C :=
  fun _ hz _ _ hC ↦ hC _ hz

/-- Every iterated laminate $C^{k,\Lambda}$ ($k \in \mathbb{N}$) is contained in $C^\Lambda$. -/
theorem laminateIter_subset_dirConvexHull (Λ C : Set V) :
    ∀ k : ℕ, laminateIter Λ C k ⊆ dirConvexHull Λ C
  | 0 => subset_dirConvexHull Λ C
  | k + 1 => by
    rintro z ⟨z₁, hz₁, z₂, hz₂, hdiff, t, ⟨ht0, ht1⟩, rfl⟩ G hG hC
    have hz₁' : G z₁ ≤ 0 := laminateIter_subset_dirConvexHull Λ C k hz₁ G hG hC
    have hz₂' : G z₂ ≤ 0 := laminateIter_subset_dirConvexHull Λ C k hz₂ G hG hC
    have hconv := (hG z₂ (z₁ - z₂) hdiff).2 (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ))
      ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    dsimp only at hconv
    have hpt : z₂ + (t • (1 : ℝ) + (1 - t) • (0 : ℝ)) • (z₁ - z₂) = t • z₁ + (1 - t) • z₂ := by
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
      module
    have h1 : z₂ + (1 : ℝ) • (z₁ - z₂) = z₁ := by simp
    have h0 : z₂ + (0 : ℝ) • (z₁ - z₂) = z₂ := by simp
    rw [hpt, h1, h0] at hconv
    simp only [smul_eq_mul] at hconv
    have hsum : t * G z₁ + (1 - t) * G z₂ ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht0 hz₁')
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hz₂')
    exact hconv.trans hsum

/-- The first laminate $C^{1,\Lambda}$ is contained in $C^\Lambda$. -/
theorem firstLaminate_subset_dirConvexHull (Λ C : Set V) :
    firstLaminate Λ C ⊆ dirConvexHull Λ C :=
  laminateIter_subset_dirConvexHull Λ C 1

/-- The lamination convex hull $C^{\mathrm{lc},\Lambda}$ is contained in $C^\Lambda$. -/
theorem laminationConvexHull_subset_dirConvexHull (Λ C : Set V) :
    laminationConvexHull Λ C ⊆ dirConvexHull Λ C :=
  iUnion_subset (laminateIter_subset_dirConvexHull Λ C)

/-- Joint monotonicity of the $\Lambda$-convex hull $C^\Lambda$ in $\Lambda$ and $C$. -/
theorem dirConvexHull_mono {Λ₁ Λ₂ C₁ C₂ : Set V} (hΛ : Λ₁ ⊆ Λ₂) (hC : C₁ ⊆ C₂) :
    dirConvexHull Λ₁ C₁ ⊆ dirConvexHull Λ₂ C₂ :=
  fun _ hz G hG hC₂ ↦ hz G (hG.anti hΛ) fun w hw ↦ hC₂ w (hC hw)

/-- Idempotence of the $\Lambda$-convex hull: $(C^\Lambda)^\Lambda = C^\Lambda$. -/
@[simp]
theorem dirConvexHull_idem (Λ C : Set V) :
    dirConvexHull Λ (dirConvexHull Λ C) = dirConvexHull Λ C := by
  refine Subset.antisymm ?_ (subset_dirConvexHull Λ (dirConvexHull Λ C))
  intro z hz G hG hC
  exact hz G hG fun w hw ↦ hw G hG hC

/-- Sandwich collapse criterion: if $S \subseteq C^{1,\Lambda}$ and $C^\Lambda \subseteq S$,
then the first laminate, lamination convex hull, and $\Lambda$-convex hull of $C$ all coincide
with $S$. -/
theorem hulls_eq_of_subset_firstLaminate_of_dirConvexHull_subset {Λ C S : Set V}
    (h_lower : S ⊆ firstLaminate Λ C) (h_upper : dirConvexHull Λ C ⊆ S) :
    firstLaminate Λ C = S ∧ laminationConvexHull Λ C = S ∧ dirConvexHull Λ C = S := by
  have h1 : firstLaminate Λ C ⊆ laminationConvexHull Λ C :=
    firstLaminate_subset_laminationConvexHull Λ C
  have h2 : laminationConvexHull Λ C ⊆ dirConvexHull Λ C :=
    laminationConvexHull_subset_dirConvexHull Λ C
  exact ⟨Subset.antisymm (h1.trans (h2.trans h_upper)) h_lower,
    Subset.antisymm (h2.trans h_upper) (h_lower.trans h1),
    Subset.antisymm h_upper (h_lower.trans (h1.trans h2))⟩

end DirConvex

/-! ### 4. Planar Cross-Cone Separation and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- The planar coordinate-axis wave cone $\Lambda_{\times} = \{(x, y) \in \mathbb{R}^2 : x y = 0\}$
arising from decoupled one-dimensional conservation laws. -/
def planarCrossCone : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 * p.2 = 0}

theorem planarCrossCone_def : planarCrossCone = {p : ℝ × ℝ | p.1 * p.2 = 0} := by rfl

@[simp, grind =]
theorem mem_planarCrossCone_iff {p : ℝ × ℝ} : p ∈ planarCrossCone ↔ p.1 * p.2 = 0 := Iff.rfl

/-- The origin $(0, 0)$ belongs to `planarCrossCone`. -/
theorem zero_mem_planarCrossCone : (0 : ℝ × ℝ) ∈ planarCrossCone := by simp

/-- The hyperbolic product $(x, y) \mapsto x y$ is $\Lambda_{\times}$-affine on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isDirAffine_planarHyperbolicProd :
    IsDirAffine planarCrossCone (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  refine isDirAffine_of_exists_line_eq fun z₀ v hv ↦ ?_
  rw [mem_planarCrossCone_iff] at hv
  refine ⟨z₀.1 * z₀.2, z₀.1 * v.2 + z₀.2 * v.1, fun t ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination t ^ 2 * hv

/-- The hyperbolic product $(x, y) \mapsto x y$ is **not** globally convex on
$\mathbb{R} \times \mathbb{R}$, strictly separating `IsDirConvex planarCrossCone` from
`ConvexOn ℝ univ`. -/
theorem not_convexOn_planarHyperbolicProd :
    ¬ ConvexOn ℝ univ (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  rintro ⟨_, hconv2⟩
  have hmid := @hconv2 ((1 : ℝ), (-1 : ℝ)) (mem_univ _) ((-1 : ℝ), (1 : ℝ)) (mem_univ _)
    (2⁻¹ : ℝ) (2⁻¹ : ℝ) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hmid

/-- The origin $(0, 0)$ lies in the first $\Lambda_{\times}$-laminate of
$\{(1, 0), (-1, 0)\}$ while lying outside $\{(1, 0), (-1, 0)\}$ itself. -/
theorem zero_mem_firstLaminate_planarCrossCone_diff :
    ((0 : ℝ), (0 : ℝ)) ∈
      firstLaminate planarCrossCone {((1 : ℝ), (0 : ℝ)), ((-1 : ℝ), (0 : ℝ))} \
        {((1 : ℝ), (0 : ℝ)), ((-1 : ℝ), (0 : ℝ))} := by
  refine ⟨?_, ?_⟩
  · have hmem := midpoint_mem_firstLaminate (Λ := planarCrossCone)
      (C := {((1 : ℝ), (0 : ℝ)), ((-1 : ℝ), (0 : ℝ))})
      (Or.inl rfl) (Or.inr rfl) (by simp)
    convert hmem using 1
    ext <;> norm_num
  · simp

/-- Sharpness of the $0 \in \Lambda$ hypothesis in `subset_firstLaminate_of_zero_mem`: for
$\Lambda = \emptyset$, the first laminate of the nonempty singleton $\{(0, 0)\}$ is empty. -/
@[simp]
theorem firstLaminate_empty_singleton :
    firstLaminate (∅ : Set (ℝ × ℝ)) {((0 : ℝ), (0 : ℝ))} = ∅ := by
  ext z
  simp [mem_firstLaminate_iff]

end Witnesses

/-- Every globally convex function $G \colon V \to \mathbb{R}$ is $\Lambda$-convex for any
$\Lambda \subseteq V$. -/
theorem isDirConvex_of_convexOn {V : Type*} [AddCommGroup V] [Module ℝ V] {G : V → ℝ}
    (hG : ConvexOn ℝ univ G) (Λ : Set V) : IsDirConvex Λ G := by
  intro z₀ v _
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hline : z₀ + (a • s + b • t) • v = a • (z₀ + s • v) + b • (z₀ + t • v) := by
    have h1 : z₀ = (a + b) • z₀ := by rw [hab, one_smul]
    conv_lhs => rw [h1]
    module
  rw [hline]
  exact hG.2 (mem_univ _) (mem_univ _) ha hb hab

end PaperLib.CompensatedCompactness
