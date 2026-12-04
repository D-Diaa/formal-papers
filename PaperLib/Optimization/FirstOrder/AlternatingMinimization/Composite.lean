/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.AlternatingMinimization.Basic

import PaperLib.Optimization.FirstOrder.ProximalGradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Composite Two-Block Alternating Minimization (Beck 2015)

Foundational convergence theory for two-block alternating minimization (Gauss–Seidel block
coordinate descent) of composite extended-real objectives
`F(x, y) = f(x, y) + g₁(x) + g₂(y)` on real normed and Hilbert spaces `H₁ × H₂`, where `f` is
a smooth (possibly nonconvex) bivariate coupling and `g₁ : H₁ → EReal`, `g₂ : H₂ → EReal` are
proper, convex, lower semicontinuous nonsmooth block regularizers (possibly taking `+∞` outside
closed convex domains):

1. **Composite objective and alternating minimization predicate**:
   `PaperLib.Optimization.compositeTwoBlockEreal`, `PaperLib.Optimization.compositeTwoBlockObj`,
   `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq` (`_def`, `@[grind =] _iff`, `.isMinOn_fst`,
   `.isMinOn_snd`, `.isTwoBlockAltMinSeq_of_coe`), effective-domain preservation
   (`.apply_fst_ne_top`, `.apply_snd_ne_top`), half-step/full-step descent (`.le_fst_step`,
   `.le_snd_step`, `.le_step`), antitonicity (`.antitone`), sublevel invariance (`.mem_sublevel`),
   and cluster-point existence under compact sublevel sets
   (`.exists_tendsto_subseq_of_isCompact_sublevel`, `.exists_mapClusterPt_of_isCompact_sublevel`).
2. **Beck (2015, Lemma 3.3) cluster-point block stationarity without coordinatewise uniqueness**:
   for `C^{1,1}` smooth coupling `f` and proper convex lower semicontinuous regularizers `g₁, g₂`,
   comparison against the first-block proximal-gradient step yields square-summable gradient
   mappings, forcing every cluster point `(x_star, y_star)` to satisfy the coupled first-order
   subdifferential optimality conditions
   `-grad₁ x_star y_star ∈ TauCeti.subdifferential (innerₗ H₁) g₁ x_star` and
   `-grad₂ x_star y_star ∈ TauCeti.subdifferential (innerₗ H₂) g₂ y_star`
   (`PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.subdiff_of_tendsto`,
   `.subdiff_of_mapClusterPt`, `.hasLipschitzGrad_subdiff_of_tendsto`,
   `.hasLipschitzGrad_subdiff_of_mapClusterPt`, and smooth differentiable specialization
   `.gradient_add_eq_zero_of_mapClusterPt`).
3. **Active and sharpness witnesses**:
   closed-form geometric convergence of nonsmooth constrained composite alternating minimization
   to a kink stationary point and failure of stationarity without coupling smoothness (proved as
   `private` theorems).

## Main declarations

* `PaperLib.Optimization.compositeTwoBlockEreal`, `PaperLib.Optimization.compositeTwoBlockObj`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq`,
  `PaperLib.Optimization.isCompositeTwoBlockAltMinSeq_def`,
  `PaperLib.Optimization.isCompositeTwoBlockAltMinSeq_iff`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.isMinOn_fst`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.isMinOn_snd`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.isTwoBlockAltMinSeq_of_coe`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.apply_fst_ne_top`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.apply_snd_ne_top`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.le_fst_step`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.le_snd_step`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.le_step`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.antitone`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.mem_sublevel`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.exists_tendsto_subseq_of_isCompact_sublevel`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.exists_mapClusterPt_of_isCompact_sublevel`.
* `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.subdiff_of_tendsto`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.subdiff_of_mapClusterPt`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.hasLipschitzGrad_subdiff_of_tendsto`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.hasLipschitzGrad_subdiff_of_mapClusterPt`,
  `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq.gradient_add_eq_zero_of_mapClusterPt`.
## References

- A. Beck, *On the Convergence of Alternating Minimization for Convex Programming with
  Applications to Iteratively Reweighted Least Squares and Decomposition Schemes*,
  SIAM Journal on Optimization **25** (2015), no. 1, 185--209, `doi:10.1137/13094829x`.
- P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable Minimization*,
  Journal of Optimization Theory and Applications **109** (2001), 475--494,
  `doi:10.1023/a:1017501703105`.
- A. Beck, *First-Order Methods in Optimization*, SIAM, 2017, `doi:10.1137/1.9781611974997`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, `doi:10.1007/978-3-319-48311-5`.
-/

public section

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace PaperLib.Optimization

section CompositeDefs

variable {E₁ E₂ : Type*}

/-- Extended-real composite two-block objective `(f x y : EReal) + g₁ x + g₂ y`. -/
@[expose]
noncomputable def compositeTwoBlockEreal (f : E₁ → E₂ → ℝ) (g₁ : E₁ → EReal) (g₂ : E₂ → EReal)
    (x : E₁) (y : E₂) : EReal :=
  (f x y : EReal) + g₁ x + g₂ y

/-- Definitional unfolding of `PaperLib.Optimization.compositeTwoBlockEreal`. -/
theorem compositeTwoBlockEreal_def (f : E₁ → E₂ → ℝ) (g₁ : E₁ → EReal) (g₂ : E₂ → EReal)
    (x : E₁) (y : E₂) :
    compositeTwoBlockEreal f g₁ g₂ x y = (f x y : EReal) + g₁ x + g₂ y :=
  rfl

/-- For real-valued regularizers coerced to `EReal`, `compositeTwoBlockEreal` equals the coerced
real sum `((f x y + r₁ x + r₂ y : ℝ) : EReal)`. -/
theorem compositeTwoBlockEreal_coe (f : E₁ → E₂ → ℝ) (r₁ : E₁ → ℝ) (r₂ : E₂ → ℝ)
    (x : E₁) (y : E₂) :
    compositeTwoBlockEreal f (fun u ↦ (r₁ u : EReal)) (fun v ↦ (r₂ v : EReal)) x y =
      ((f x y + r₁ x + r₂ y : ℝ) : EReal) := by
  rw [compositeTwoBlockEreal_def, EReal.coe_add, EReal.coe_add]

/-- When `g₁` and `g₂` never take `⊥`, `compositeTwoBlockEreal f g₁ g₂ x y` never takes `⊥`. -/
theorem compositeTwoBlockEreal_ne_bot {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal} {g₂ : E₂ → EReal}
    (hbot₁ : ∀ u, g₁ u ≠ ⊥) (hbot₂ : ∀ v, g₂ v ≠ ⊥) (x : E₁) (y : E₂) :
    compositeTwoBlockEreal f g₁ g₂ x y ≠ ⊥ := by
  rw [compositeTwoBlockEreal_def, ne_eq, EReal.add_eq_bot_iff, EReal.add_eq_bot_iff]
  rintro (⟨h1 | h1⟩ | h2)
  · exact EReal.coe_ne_bot _ h1
  · exact hbot₁ x h1
  · exact hbot₂ y h2

/-- Real-valued composite two-block objective `f x y + (g₁ x).toReal + (g₂ y).toReal`. -/
@[expose]
noncomputable def compositeTwoBlockObj (f : E₁ → E₂ → ℝ) (g₁ : E₁ → EReal) (g₂ : E₂ → EReal)
    (x : E₁) (y : E₂) : ℝ :=
  f x y + (g₁ x).toReal + (g₂ y).toReal

/-- Definitional unfolding of `PaperLib.Optimization.compositeTwoBlockObj`. -/
theorem compositeTwoBlockObj_def (f : E₁ → E₂ → ℝ) (g₁ : E₁ → EReal) (g₂ : E₂ → EReal)
    (x : E₁) (y : E₂) :
    compositeTwoBlockObj f g₁ g₂ x y = f x y + (g₁ x).toReal + (g₂ y).toReal :=
  rfl

/-- For real-valued regularizers coerced to `EReal`, `compositeTwoBlockObj` simplifies to
`f x y + r₁ x + r₂ y`. -/
theorem compositeTwoBlockObj_coe (f : E₁ → E₂ → ℝ) (r₁ : E₁ → ℝ) (r₂ : E₂ → ℝ)
    (x : E₁) (y : E₂) :
    compositeTwoBlockObj f (fun u ↦ (r₁ u : EReal)) (fun v ↦ (r₂ v : EReal)) x y =
      f x y + r₁ x + r₂ y := by
  simp [compositeTwoBlockObj_def]

/-- On the joint effective domain (`g₁ x ≠ ⊥, ⊤` and `g₂ y ≠ ⊥, ⊤`), `compositeTwoBlockEreal`
coincides with `(compositeTwoBlockObj f g₁ g₂ x y : EReal)`. -/
theorem compositeTwoBlockEreal_eq_coe {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal} {g₂ : E₂ → EReal}
    {x : E₁} {y : E₂} (hb₁ : g₁ x ≠ ⊥) (ht₁ : g₁ x ≠ ⊤) (hb₂ : g₂ y ≠ ⊥) (ht₂ : g₂ y ≠ ⊤) :
    compositeTwoBlockEreal f g₁ g₂ x y = ((compositeTwoBlockObj f g₁ g₂ x y : ℝ) : EReal) := by
  rw [compositeTwoBlockEreal_def, compositeTwoBlockObj_def, EReal.coe_add, EReal.coe_add,
    EReal.coe_toReal ht₁ hb₁, EReal.coe_toReal ht₂ hb₂]

/-- Exact two-block alternating minimization sequence for the composite objective
`F(x, y) = f(x, y) + g₁(x) + g₂(y)`: at every step `k`, `x (k + 1)` globally minimizes
`u ↦ (f u (y k) : EReal) + g₁ u` and `y (k + 1)` globally minimizes
`v ↦ (f (x (k + 1)) v : EReal) + g₂ v`. -/
@[expose]
def IsCompositeTwoBlockAltMinSeq (f : E₁ → E₂ → ℝ) (g₁ : E₁ → EReal) (g₂ : E₂ → EReal)
    (x : ℕ → E₁) (y : ℕ → E₂) : Prop :=
  (∀ k, IsMinOn (fun u ↦ (f u (y k) : EReal) + g₁ u) Set.univ (x (k + 1))) ∧
    (∀ k, IsMinOn (fun v ↦ (f (x (k + 1)) v : EReal) + g₂ v) Set.univ (y (k + 1)))

/-- Definitional unfolding of `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq`. -/
theorem isCompositeTwoBlockAltMinSeq_def (f : E₁ → E₂ → ℝ) (g₁ : E₁ → EReal) (g₂ : E₂ → EReal)
    (x : ℕ → E₁) (y : ℕ → E₂) :
    IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y ↔
      (∀ k, IsMinOn (fun u ↦ (f u (y k) : EReal) + g₁ u) Set.univ (x (k + 1))) ∧
        (∀ k, IsMinOn (fun v ↦ (f (x (k + 1)) v : EReal) + g₂ v) Set.univ (y (k + 1))) :=
  Iff.rfl

/-- Elementwise characterization of `PaperLib.Optimization.IsCompositeTwoBlockAltMinSeq`. -/
@[grind =]
theorem isCompositeTwoBlockAltMinSeq_iff (f : E₁ → E₂ → ℝ) (g₁ : E₁ → EReal) (g₂ : E₂ → EReal)
    (x : ℕ → E₁) (y : ℕ → E₂) :
    IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y ↔
      (∀ k u, (f (x (k + 1)) (y k) : EReal) + g₁ (x (k + 1)) ≤ (f u (y k) : EReal) + g₁ u) ∧
        (∀ k v, (f (x (k + 1)) (y (k + 1)) : EReal) + g₂ (y (k + 1)) ≤
          (f (x (k + 1)) v : EReal) + g₂ v) := by
  simp [IsCompositeTwoBlockAltMinSeq, isMinOn_univ_iff]

/-- First-block global optimality at step `k`. -/
theorem IsCompositeTwoBlockAltMinSeq.isMinOn_fst {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal}
    {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y) (k : ℕ) :
    IsMinOn (fun u ↦ (f u (y k) : EReal) + g₁ u) Set.univ (x (k + 1)) :=
  h.1 k

/-- Second-block global optimality at step `k`. -/
theorem IsCompositeTwoBlockAltMinSeq.isMinOn_snd {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal}
    {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂}
    (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y) (k : ℕ) :
    IsMinOn (fun v ↦ (f (x (k + 1)) v : EReal) + g₂ v) Set.univ (y (k + 1)) :=
  h.2 k

/-- Equivalence between `IsCompositeTwoBlockAltMinSeq` for real-valued block regularizers `r₁, r₂`
and `IsTwoBlockAltMinSeq` for `fun u v ↦ f u v + r₁ u + r₂ v`. -/
theorem IsCompositeTwoBlockAltMinSeq.isTwoBlockAltMinSeq_of_coe {f : E₁ → E₂ → ℝ}
    {r₁ : E₁ → ℝ} {r₂ : E₂ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂} :
    IsCompositeTwoBlockAltMinSeq f (fun u ↦ (r₁ u : EReal)) (fun v ↦ (r₂ v : EReal)) x y ↔
      IsTwoBlockAltMinSeq (fun u v ↦ f u v + r₁ u + r₂ v) x y := by
  simp only [isCompositeTwoBlockAltMinSeq_iff, isTwoBlockAltMinSeq_iff, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun k u ↦ ?_, fun k v ↦ ?_⟩
  · linarith [h1 k u]
  · linarith [h2 k v]
  · linarith [h1 k u]
  · linarith [h2 k v]

/-- For proper `g₁` and `g₁ (x 0) ≠ ⊤`, every iterate `x k` stays in `dom(g₁)`. -/
theorem IsCompositeTwoBlockAltMinSeq.apply_fst_ne_top {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal}
    {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂} (hg₁ : TauCeti.IsProper g₁) (hx₀ : g₁ (x 0) ≠ ⊤)
    (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y) : ∀ k, g₁ (x k) ≠ ⊤
  | 0 => hx₀
  | k + 1 => by
    obtain ⟨u₀, hu₀⟩ := hg₁.exists_ne_top
    have hle := isMinOn_univ_iff.1 (h.isMinOn_fst k) u₀
    intro htop
    rw [htop, EReal.coe_add_top, top_le_iff] at hle
    exact EReal.add_ne_top (EReal.coe_ne_top _) hu₀ hle

/-- For proper `g₂` and `g₂ (y 0) ≠ ⊤`, every iterate `y k` stays in `dom(g₂)`. -/
theorem IsCompositeTwoBlockAltMinSeq.apply_snd_ne_top {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal}
    {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂} (hg₂ : TauCeti.IsProper g₂) (hy₀ : g₂ (y 0) ≠ ⊤)
    (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y) : ∀ k, g₂ (y k) ≠ ⊤
  | 0 => hy₀
  | k + 1 => by
    obtain ⟨v₀, hv₀⟩ := hg₂.exists_ne_top
    have hle := isMinOn_univ_iff.1 (h.isMinOn_snd k) v₀
    intro htop
    rw [htop, EReal.coe_add_top, top_le_iff] at hle
    exact EReal.add_ne_top (EReal.coe_ne_top _) hv₀ hle

/-- Half-step real objective descent along the first block. -/
theorem IsCompositeTwoBlockAltMinSeq.le_fst_step {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal}
    {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂} (hg₁ : TauCeti.IsProper g₁) (hx₀ : g₁ (x 0) ≠ ⊤)
    (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y) (k : ℕ) :
    compositeTwoBlockObj f g₁ g₂ (x (k + 1)) (y k) ≤ compositeTwoBlockObj f g₁ g₂ (x k) (y k) := by
  have hle := isMinOn_univ_iff.1 (h.isMinOn_fst k) (x k)
  have hx1 : g₁ (x (k + 1)) ≠ ⊤ := h.apply_fst_ne_top hg₁ hx₀ (k + 1)
  have hxk : g₁ (x k) ≠ ⊤ := h.apply_fst_ne_top hg₁ hx₀ k
  rw [← EReal.coe_toReal hx1 (hg₁.ne_bot _), ← EReal.coe_toReal hxk (hg₁.ne_bot _),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  simp only [compositeTwoBlockObj_def]
  linarith

/-- Half-step real objective descent along the second block. -/
theorem IsCompositeTwoBlockAltMinSeq.le_snd_step {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal}
    {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂} (hg₂ : TauCeti.IsProper g₂) (hy₀ : g₂ (y 0) ≠ ⊤)
    (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y) (k : ℕ) :
    compositeTwoBlockObj f g₁ g₂ (x (k + 1)) (y (k + 1)) ≤
      compositeTwoBlockObj f g₁ g₂ (x (k + 1)) (y k) := by
  have hle := isMinOn_univ_iff.1 (h.isMinOn_snd k) (y k)
  have hy1 : g₂ (y (k + 1)) ≠ ⊤ := h.apply_snd_ne_top hg₂ hy₀ (k + 1)
  have hyk : g₂ (y k) ≠ ⊤ := h.apply_snd_ne_top hg₂ hy₀ k
  rw [← EReal.coe_toReal hy1 (hg₂.ne_bot _), ← EReal.coe_toReal hyk (hg₂.ne_bot _),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  simp only [compositeTwoBlockObj_def]
  linarith

/-- Full-step real objective descent along a composite alternating minimization sequence. -/
theorem IsCompositeTwoBlockAltMinSeq.le_step {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal}
    {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂} (hg₁ : TauCeti.IsProper g₁)
    (hg₂ : TauCeti.IsProper g₂) (hx₀ : g₁ (x 0) ≠ ⊤) (hy₀ : g₂ (y 0) ≠ ⊤)
    (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y) (k : ℕ) :
    compositeTwoBlockObj f g₁ g₂ (x (k + 1)) (y (k + 1)) ≤
      compositeTwoBlockObj f g₁ g₂ (x k) (y k) :=
  (h.le_snd_step hg₂ hy₀ k).trans (h.le_fst_step hg₁ hx₀ k)

/-- Monotone antitonicity of composite objective values along the trajectory. -/
theorem IsCompositeTwoBlockAltMinSeq.antitone {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal}
    {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂} (hg₁ : TauCeti.IsProper g₁)
    (hg₂ : TauCeti.IsProper g₂) (hx₀ : g₁ (x 0) ≠ ⊤) (hy₀ : g₂ (y 0) ≠ ⊤)
    (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y) :
    Antitone (fun k ↦ compositeTwoBlockObj f g₁ g₂ (x k) (y k)) :=
  antitone_nat_of_succ_le (h.le_step hg₁ hg₂ hx₀ hy₀)

/-- Every iterate `(x k, y k)` remains in the initial extended-real sublevel set. -/
theorem IsCompositeTwoBlockAltMinSeq.mem_sublevel {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal}
    {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂} (hg₁ : TauCeti.IsProper g₁)
    (hg₂ : TauCeti.IsProper g₂) (hx₀ : g₁ (x 0) ≠ ⊤) (hy₀ : g₂ (y 0) ≠ ⊤)
    (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y) (k : ℕ) :
    (x k, y k) ∈
      { p : E₁ × E₂ |
        compositeTwoBlockEreal f g₁ g₂ p.1 p.2 ≤ (compositeTwoBlockObj f g₁ g₂ (x 0) (y 0) :
          EReal) } := by
  have hx : g₁ (x k) ≠ ⊤ := h.apply_fst_ne_top hg₁ hx₀ k
  have hy : g₂ (y k) ≠ ⊤ := h.apply_snd_ne_top hg₂ hy₀ k
  change compositeTwoBlockEreal f g₁ g₂ (x k) (y k) ≤
    ((compositeTwoBlockObj f g₁ g₂ (x 0) (y 0) : ℝ) : EReal)
  rw [compositeTwoBlockEreal_eq_coe (hg₁.ne_bot _) hx (hg₂.ne_bot _) hy, EReal.coe_le_coe_iff]
  exact h.antitone hg₁ hg₂ hx₀ hy₀ (Nat.zero_le k)

end CompositeDefs

section Metric

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

/-- Under compact extended-real sublevel sets, any composite alternating minimization trajectory
from a feasible initial point admits a convergent subsequence. -/
theorem IsCompositeTwoBlockAltMinSeq.exists_tendsto_subseq_of_isCompact_sublevel
    {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal} {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂}
    (hg₁ : TauCeti.IsProper g₁) (hg₂ : TauCeti.IsProper g₂) (hx₀ : g₁ (x 0) ≠ ⊤)
    (hy₀ : g₂ (y 0) ≠ ⊤) (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y)
    (hcomp : ∀ α : ℝ, IsCompact { p : E₁ × E₂ | compositeTwoBlockEreal f g₁ g₂ p.1 p.2 ≤ α }) :
    ∃ (φ : ℕ → ℕ) (x_star : E₁) (y_star : E₂),
      StrictMono φ ∧
        Filter.Tendsto (fun j ↦ (x (φ j), y (φ j))) Filter.atTop (𝓝 (x_star, y_star)) := by
  obtain ⟨⟨x_star, y_star⟩, _, φ, hφ, htend⟩ :=
    (hcomp (compositeTwoBlockObj f g₁ g₂ (x 0) (y 0))).tendsto_subseq
      (h.mem_sublevel hg₁ hg₂ hx₀ hy₀)
  exact ⟨φ, x_star, y_star, hφ, htend⟩

/-- Under compact extended-real sublevel sets, any composite alternating minimization trajectory
from a feasible initial point admits at least one cluster point `(x_star, y_star)`. -/
theorem IsCompositeTwoBlockAltMinSeq.exists_mapClusterPt_of_isCompact_sublevel
    {f : E₁ → E₂ → ℝ} {g₁ : E₁ → EReal} {g₂ : E₂ → EReal} {x : ℕ → E₁} {y : ℕ → E₂}
    (hg₁ : TauCeti.IsProper g₁) (hg₂ : TauCeti.IsProper g₂) (hx₀ : g₁ (x 0) ≠ ⊤)
    (hy₀ : g₂ (y 0) ≠ ⊤) (h : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y)
    (hcomp : ∀ α : ℝ, IsCompact { p : E₁ × E₂ | compositeTwoBlockEreal f g₁ g₂ p.1 p.2 ≤ α }) :
    ∃ (x_star : E₁) (y_star : E₂),
      MapClusterPt (x_star, y_star) Filter.atTop (fun k ↦ (x k, y k)) := by
  obtain ⟨φ, x_star, y_star, hφ, htend⟩ :=
    h.exists_tendsto_subseq_of_isCompact_sublevel hg₁ hg₂ hx₀ hy₀ hcomp
  exact ⟨x_star, y_star, ClusterPt.mono htend.mapClusterPt (Filter.map_mono hφ.tendsto_atTop)⟩

end Metric

section BeckStationarity

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private lemma neg_mem_subdifferential_of_isMinOn_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {g : H → H} {ψ : H → EReal} (hψ : TauCeti.IsProper ψ)
    (hconv : Convex ℝ { p : H × ℝ | ψ p.1 ≤ p.2 })
    (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    {xBar : H} (hmin : ∀ z : H, (f xBar : EReal) + ψ xBar ≤ (f z : EReal) + ψ z) :
    -g xBar ∈ TauCeti.subdifferential (innerₗ H) ψ xBar := by
  obtain ⟨z₀, hz₀⟩ := hψ.exists_ne_top
  have hx_top : ψ xBar ≠ ⊤ := fun htop ↦ by
    have hle := hmin z₀
    rw [htop, EReal.coe_add_top, top_le_iff] at hle
    exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀ hle
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
    hψ.ne_bot hx_top).2 fun z hz ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm (g xBar) (z - xBar)]
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) xBar z
  have hderiv : HasDerivAt φ ⟪g xBar, z - xBar⟫ 0 := by
    have hd :
        HasFDerivAt f (innerSL ℝ (g xBar)) (AffineMap.lineMap (k := ℝ) xBar z (0 : ℝ)) := by
      rw [AffineMap.lineMap_apply_zero]
      exact hf_deriv xBar
    have hline : HasDerivAt (fun t : ℝ ↦ AffineMap.lineMap (k := ℝ) xBar z t) (z - xBar) 0 := by
      have heq : (fun t : ℝ ↦ AffineMap.lineMap (k := ℝ) xBar z t) =
          fun t : ℝ ↦ xBar + t • (z - xBar) := by
        ext t
        rw [AffineMap.lineMap_apply_module]
        module
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - xBar)).const_add xBar
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H) (E := ℝ) (0 : ℝ) hd hline
  have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g xBar, z - xBar⟫) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv.hasDerivWithinAt
  have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ), (ψ xBar).toReal - (ψ z).toReal ≤ slope φ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set w := AffineMap.lineMap (k := ℝ) xBar z t
    have hw_epi := TauCeti.le_coe_of_convex_epigraph hconv hx_top hz
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← AffineMap.lineMap_apply_module (k := ℝ) xBar z t] at hw_epi
    have hw_top : ψ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
    have hw_real := EReal.toReal_le_toReal hw_epi (hψ.ne_bot w) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hw_real
    have hmin_w := hmin w
    rw [← EReal.coe_toReal hx_top (hψ.ne_bot xBar), ← EReal.coe_toReal hw_top (hψ.ne_bot w),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_w
    simp only [slope_def_field, φ, Function.comp_apply, AffineMap.lineMap_apply_zero, sub_zero]
    rw [le_div_iff₀ ht.1]
    change ((ψ xBar).toReal - (ψ z).toReal) * t ≤ f w - f xBar
    nlinarith
  linarith [ge_of_tendsto hslope_lim hslope_ge]

private lemma exists_coe_lt_of_ne_bot {E : Type*} (ψ : E → EReal) (hbot : ∀ z, ψ z ≠ ⊥)
    (z : E) : ∃ b : ℝ, (b : EReal) < ψ z := by
  rcases eq_or_ne (ψ z) ⊤ with htop | htop
  · exact ⟨0, htop ▸ EReal.coe_lt_top 0⟩
  · refine ⟨(ψ z).toReal - 1, ?_⟩
    nth_rw 2 [← EReal.coe_toReal htop (hbot z)]
    rw [EReal.coe_lt_coe_iff]
    linarith

omit [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [InnerProductSpace ℝ H₂] in
private lemma composite_lower_bound_of_tendsto {f : H₁ → H₂ → ℝ} {g₁ : H₁ → EReal}
    {g₂ : H₂ → EReal} {x : ℕ → H₁} {y : ℕ → H₂} {φ : ℕ → ℕ} {x_star : H₁} {y_star : H₂}
    (hcont : Continuous (Function.uncurry f))
    (hg₁_prop : TauCeti.IsProper g₁) (hg₁_lsc : LowerSemicontinuous g₁)
    (hg₂_prop : TauCeti.IsProper g₂) (hg₂_lsc : LowerSemicontinuous g₂)
    (hx₀ : g₁ (x 0) ≠ ⊤) (hy₀ : g₂ (y 0) ≠ ⊤)
    (hseq : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y)
    (hφ : StrictMono φ)
    (htend : Tendsto (fun j ↦ (x (φ j), y (φ j))) atTop (𝓝 (x_star, y_star))) :
    g₁ x_star ≠ ⊤ ∧ g₂ y_star ≠ ⊤ ∧
      ∀ k : ℕ, compositeTwoBlockObj f g₁ g₂ x_star y_star ≤
        compositeTwoBlockObj f g₁ g₂ (x k) (y k) := by
  have hx_tend : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 x_star) :=
    (continuous_fst.tendsto (x_star, y_star)).comp htend
  have hy_tend : Tendsto (fun j ↦ y (φ j)) atTop (𝓝 y_star) :=
    (continuous_snd.tendsto (x_star, y_star)).comp htend
  have hf_tend : Tendsto (fun j ↦ f (x (φ j)) (y (φ j))) atTop (𝓝 (f x_star y_star)) :=
    (hcont.tendsto (x_star, y_star)).comp htend
  have hant : Antitone (fun k ↦ compositeTwoBlockObj f g₁ g₂ (x k) (y k)) :=
    hseq.antitone hg₁_prop hg₂_prop hx₀ hy₀
  have hx_all : ∀ k, g₁ (x k) ≠ ⊤ := hseq.apply_fst_ne_top hg₁_prop hx₀
  have hy_all : ∀ k, g₂ (y k) ≠ ⊤ := hseq.apply_snd_ne_top hg₂_prop hy₀
  obtain ⟨b₁, hb₁⟩ := exists_coe_lt_of_ne_bot g₁ hg₁_prop.ne_bot x_star
  obtain ⟨b₂, hb₂⟩ := exists_coe_lt_of_ne_bot g₂ hg₂_prop.ne_bot y_star
  have hx_star_top : g₁ x_star ≠ ⊤ := by
    intro htop
    set r₁ : ℝ :=
      compositeTwoBlockObj f g₁ g₂ (x 0) (y 0) - (f x_star y_star - 1) - b₂ + 1
    have hlt₁ : (r₁ : EReal) < g₁ x_star := by
      rw [htop]
      exact EReal.coe_lt_top r₁
    have hev₁ : ∀ᶠ j in atTop, (r₁ : EReal) < g₁ (x (φ j)) :=
      hx_tend.eventually (hg₁_lsc.lowerSemicontinuousAt x_star r₁ hlt₁)
    have hev₂ : ∀ᶠ j in atTop, (b₂ : EReal) < g₂ (y (φ j)) :=
      hy_tend.eventually (hg₂_lsc.lowerSemicontinuousAt y_star b₂ hb₂)
    have hevf : ∀ᶠ j in atTop, f x_star y_star - 1 < f (x (φ j)) (y (φ j)) :=
      hf_tend (Ioi_mem_nhds (by linarith))
    obtain ⟨j, hj1, hj2, hjf⟩ := (hev₁.and (hev₂.and hevf)).exists
    have hle₁ : r₁ ≤ (g₁ (x (φ j))).toReal := by
      have h' := hj1
      rw [← EReal.coe_toReal (hx_all (φ j)) (hg₁_prop.ne_bot _), EReal.coe_lt_coe_iff] at h'
      exact h'.le
    have hle₂ : b₂ ≤ (g₂ (y (φ j))).toReal := by
      have h' := hj2
      rw [← EReal.coe_toReal (hy_all (φ j)) (hg₂_prop.ne_bot _), EReal.coe_lt_coe_iff] at h'
      exact h'.le
    have htop_le := hant (Nat.zero_le (φ j))
    dsimp only [r₁, compositeTwoBlockObj] at hle₁ htop_le
    linarith
  have hy_star_top : g₂ y_star ≠ ⊤ := by
    intro htop
    set r₂ : ℝ :=
      compositeTwoBlockObj f g₁ g₂ (x 0) (y 0) - (f x_star y_star - 1) - b₁ + 1
    have hlt₂ : (r₂ : EReal) < g₂ y_star := by
      rw [htop]
      exact EReal.coe_lt_top r₂
    have hev₁ : ∀ᶠ j in atTop, (b₁ : EReal) < g₁ (x (φ j)) :=
      hx_tend.eventually (hg₁_lsc.lowerSemicontinuousAt x_star b₁ hb₁)
    have hev₂ : ∀ᶠ j in atTop, (r₂ : EReal) < g₂ (y (φ j)) :=
      hy_tend.eventually (hg₂_lsc.lowerSemicontinuousAt y_star r₂ hlt₂)
    have hevf : ∀ᶠ j in atTop, f x_star y_star - 1 < f (x (φ j)) (y (φ j)) :=
      hf_tend (Ioi_mem_nhds (by linarith))
    obtain ⟨j, hj1, hj2, hjf⟩ := (hev₁.and (hev₂.and hevf)).exists
    have hle₁ : b₁ ≤ (g₁ (x (φ j))).toReal := by
      have h' := hj1
      rw [← EReal.coe_toReal (hx_all (φ j)) (hg₁_prop.ne_bot _), EReal.coe_lt_coe_iff] at h'
      exact h'.le
    have hle₂ : r₂ ≤ (g₂ (y (φ j))).toReal := by
      have h' := hj2
      rw [← EReal.coe_toReal (hy_all (φ j)) (hg₂_prop.ne_bot _), EReal.coe_lt_coe_iff] at h'
      exact h'.le
    have htop_le := hant (Nat.zero_le (φ j))
    dsimp only [r₂, compositeTwoBlockObj] at hle₂ htop_le
    linarith
  refine ⟨hx_star_top, hy_star_top, fun k ↦ ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hr₁ : (((g₁ x_star).toReal - ε / 3 : ℝ) : EReal) < g₁ x_star := by
    nth_rw 2 [← EReal.coe_toReal hx_star_top (hg₁_prop.ne_bot _)]
    rw [EReal.coe_lt_coe_iff]
    linarith
  have hr₂ : (((g₂ y_star).toReal - ε / 3 : ℝ) : EReal) < g₂ y_star := by
    nth_rw 2 [← EReal.coe_toReal hy_star_top (hg₂_prop.ne_bot _)]
    rw [EReal.coe_lt_coe_iff]
    linarith
  have hev₁ : ∀ᶠ j in atTop, (((g₁ x_star).toReal - ε / 3 : ℝ) : EReal) < g₁ (x (φ j)) :=
    hx_tend.eventually (hg₁_lsc.lowerSemicontinuousAt x_star _ hr₁)
  have hev₂ : ∀ᶠ j in atTop, (((g₂ y_star).toReal - ε / 3 : ℝ) : EReal) < g₂ (y (φ j)) :=
    hy_tend.eventually (hg₂_lsc.lowerSemicontinuousAt y_star _ hr₂)
  have hevf : ∀ᶠ j in atTop, f x_star y_star - ε / 3 < f (x (φ j)) (y (φ j)) :=
    hf_tend (Ioi_mem_nhds (by linarith))
  have hevk : ∀ᶠ j in atTop, k ≤ φ j := hφ.tendsto_atTop (eventually_ge_atTop k)
  obtain ⟨j, hj1, hj2, hjf, hjk⟩ := (hev₁.and (hev₂.and (hevf.and hevk))).exists
  have hle₁ : (g₁ x_star).toReal - ε / 3 ≤ (g₁ (x (φ j))).toReal := by
    have h' := hj1
    rw [← EReal.coe_toReal (hx_all (φ j)) (hg₁_prop.ne_bot _), EReal.coe_lt_coe_iff] at h'
    exact h'.le
  have hle₂ : (g₂ y_star).toReal - ε / 3 ≤ (g₂ (y (φ j))).toReal := by
    have h' := hj2
    rw [← EReal.coe_toReal (hy_all (φ j)) (hg₂_prop.ne_bot _), EReal.coe_lt_coe_iff] at h'
    exact h'.le
  have hmono := hant hjk
  simp only [compositeTwoBlockObj_def] at hmono ⊢
  linarith

omit [InnerProductSpace ℝ H₂] in
private lemma first_block_subdiff_of_tendsto {L₁ : ℝ}
    {f : H₁ → H₂ → ℝ} {grad₁ : H₁ → H₂ → H₁} {g₁ : H₁ → EReal} {g₂ : H₂ → EReal}
    {x : ℕ → H₁} {y : ℕ → H₂} {φ : ℕ → ℕ} {x_star : H₁} {y_star : H₂}
    (hcont : Continuous (Function.uncurry f))
    (hgrad₁_cont : Continuous (Function.uncurry grad₁))
    (hsmooth₁ : ∀ v : H₂, TauCeti.HasLipschitzGrad L₁ (fun u ↦ f u v) (fun u ↦ grad₁ u v))
    (hg₁_prop : TauCeti.IsProper g₁) (hg₁_lsc : LowerSemicontinuous g₁)
    (hg₁_conv : Convex ℝ { p : H₁ × ℝ | g₁ p.1 ≤ p.2 })
    (hg₂_prop : TauCeti.IsProper g₂) (hg₂_lsc : LowerSemicontinuous g₂)
    (hx₀ : g₁ (x 0) ≠ ⊤) (hy₀ : g₂ (y 0) ≠ ⊤)
    (hseq : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y)
    (hφ : StrictMono φ)
    (htend : Tendsto (fun j ↦ (x (φ j), y (φ j))) atTop (𝓝 (x_star, y_star))) :
    -grad₁ x_star y_star ∈ TauCeti.subdifferential (innerₗ H₁) g₁ x_star := by
  set L₁' : ℝ := max L₁ 1
  have hL₁'_pos : 0 < L₁' := lt_of_lt_of_le zero_lt_one (le_max_right L₁ 1)
  have hsmooth₁' :
      ∀ v : H₂, TauCeti.HasLipschitzGrad L₁' (fun u ↦ f u v) (fun u ↦ grad₁ u v) :=
    fun v ↦ (hsmooth₁ v).mono (le_max_left L₁ 1)
  let γ₁ : ℝ≥0 := ⟨L₁'⁻¹, inv_nonneg.2 hL₁'_pos.le⟩
  have hγ₁ : 0 < γ₁ := NNReal.coe_pos.1 (inv_pos.2 hL₁'_pos)
  have hγ₁L : (γ₁ : ℝ) * L₁' = 1 := inv_mul_cancel₀ hL₁'_pos.ne'
  obtain ⟨_, _, hlow⟩ := composite_lower_bound_of_tendsto hcont hg₁_prop hg₁_lsc hg₂_prop hg₂_lsc
    hx₀ hy₀ hseq hφ htend
  have hx_all : ∀ k, g₁ (x k) ≠ ⊤ := hseq.apply_fst_ne_top hg₁_prop hx₀
  let G : ℕ → H₁ := fun k ↦ TauCeti.gradMapping (fun u ↦ grad₁ u (y k)) g₁ γ₁ (x k)
  have hdesc : ∀ k : ℕ,
      ((γ₁ : ℝ) / 2) * ‖G k‖ ^ 2 ≤
        compositeTwoBlockObj f g₁ g₂ (x k) (y k) -
          compositeTwoBlockObj f g₁ g₂ (x (k + 1)) (y (k + 1)) := by
    intro k
    set x_tilde := TauCeti.proxGradStep (fun u ↦ grad₁ u (y k)) g₁ γ₁ (x k)
    have hpg := TauCeti.compositeObj_proxGradStep_le (f := fun u ↦ f u (y k))
      (g := fun u ↦ grad₁ u (y k)) (ψ := g₁) (γ := γ₁) (L := L₁') hg₁_prop hg₁_lsc hg₁_conv
      hγ₁ (fun u w ↦ (hsmooth₁' (y k)).apply_le_add_inner_add_div_norm_sq u w) (hx_all k)
    have hxt_top : g₁ x_tilde ≠ ⊤ :=
      TauCeti.apply_proxGradStep_ne_top _ hg₁_prop hg₁_lsc hg₁_conv hγ₁ (x k)
    have hmin_xk :
        TauCeti.compositeObj (fun u ↦ f u (y k)) g₁ (x (k + 1)) ≤
          TauCeti.compositeObj (fun u ↦ f u (y k)) g₁ x_tilde := by
      have hle := isMinOn_univ_iff.1 (hseq.isMinOn_fst k) x_tilde
      rw [← EReal.coe_toReal (hx_all (k + 1)) (hg₁_prop.ne_bot _),
        ← EReal.coe_toReal hxt_top (hg₁_prop.ne_bot _),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      simpa only [TauCeti.compositeObj_def] using hle
    have hcoeff : (γ₁ : ℝ) * (1 - (γ₁ : ℝ) * L₁' / 2) = (γ₁ : ℝ) / 2 := by
      rw [hγ₁L]
      ring
    rw [hcoeff] at hpg
    have hsnd := hseq.le_snd_step hg₂_prop hy₀ k
    simp only [compositeTwoBlockObj_def, TauCeti.compositeObj_def] at hpg hmin_xk hsnd ⊢
    change _ ≤ _ - ((γ₁ : ℝ) / 2) * ‖G k‖ ^ 2 at hpg
    linarith
  have hsum_le : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ‖G k‖ ^ 2 ≤
        (compositeTwoBlockObj f g₁ g₂ (x 0) (y 0) -
          compositeTwoBlockObj f g₁ g₂ x_star y_star) / ((γ₁ : ℝ) / 2) := by
    intro N
    have hcpos : 0 < (γ₁ : ℝ) / 2 := by
      have : (0 : ℝ) < (γ₁ : ℝ) := NNReal.coe_pos.2 hγ₁
      linarith
    rw [le_div_iff₀ hcpos, mul_comm, Finset.mul_sum]
    have htel :
        ∑ k ∈ Finset.range N, ((γ₁ : ℝ) / 2 * ‖G k‖ ^ 2) ≤
          ∑ k ∈ Finset.range N,
            (compositeTwoBlockObj f g₁ g₂ (x k) (y k) -
              compositeTwoBlockObj f g₁ g₂ (x (k + 1)) (y (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ hdesc k
    rw [Finset.sum_range_sub' (fun k ↦ compositeTwoBlockObj f g₁ g₂ (x k) (y k)) N] at htel
    linarith [hlow N]
  have hsumm : Summable (fun k ↦ ‖G k‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ sq_nonneg (‖G k‖)) hsum_le
  have hnorm_sq_tend : Tendsto (fun k ↦ ‖G k‖ ^ 2) atTop (𝓝 0) := hsumm.tendsto_atTop_zero
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_tend
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hG_sub_zero : Tendsto (fun j ↦ G (φ j)) atTop (𝓝 0) :=
    hG_tend.comp hφ.tendsto_atTop
  let Gmap : H₁ × H₂ → H₁ := fun p ↦
    (γ₁ : ℝ)⁻¹ • (p.1 - TauCeti.proximalMap g₁ γ₁ (p.1 - (γ₁ : ℝ) • grad₁ p.1 p.2))
  have hGmap_cont : Continuous Gmap := by
    refine continuous_const.smul (continuous_fst.sub ?_)
    have hprox := (TauCeti.lipschitzWith_proximalMap hg₁_prop hg₁_conv hg₁_lsc hγ₁).continuous
    exact hprox.comp (continuous_fst.sub (continuous_const.smul hgrad₁_cont))
  have hG_eq : ∀ k, G k = Gmap (x k, y k) := fun k ↦ by
    simp only [G, Gmap, TauCeti.gradMapping_of_pos _ _ hγ₁, TauCeti.proxGradStep_def]
  have hG_sub_lim : Tendsto (fun j ↦ G (φ j)) atTop (𝓝 (Gmap (x_star, y_star))) := by
    simpa only [Function.comp_def, hG_eq] using (hGmap_cont.tendsto (x_star, y_star)).comp htend
  have hG_zero : TauCeti.gradMapping (fun u ↦ grad₁ u y_star) g₁ γ₁ x_star = 0 := by
    rw [TauCeti.gradMapping_of_pos _ _ hγ₁, TauCeti.proxGradStep_def]
    exact tendsto_nhds_unique hG_sub_lim hG_sub_zero
  exact (TauCeti.proxGradStep_eq_self_iff_neg_mem_subdifferential (fun u ↦ grad₁ u y_star)
    hg₁_prop hg₁_lsc hg₁_conv hγ₁ x_star).1
    ((TauCeti.proxGradStep_eq_self_iff_gradMapping_eq_zero _ g₁ hγ₁ x_star).2 hG_zero)

omit [InnerProductSpace ℝ H₁] [CompleteSpace H₁] in
private lemma second_block_subdiff_of_tendsto
    {f : H₁ → H₂ → ℝ} {grad₂ : H₁ → H₂ → H₂} {g₁ : H₁ → EReal} {g₂ : H₂ → EReal}
    {x : ℕ → H₁} {y : ℕ → H₂} {φ : ℕ → ℕ} {x_star : H₁} {y_star : H₂}
    (hcont : Continuous (Function.uncurry f))
    (hgrad₂_cont : Continuous (Function.uncurry grad₂))
    (hderiv₂ : ∀ u : H₁, ∀ v : H₂, HasFDerivAt (fun z ↦ f u z) (innerSL ℝ (grad₂ u v)) v)
    (hg₁_prop : TauCeti.IsProper g₁) (hg₁_lsc : LowerSemicontinuous g₁)
    (hg₂_prop : TauCeti.IsProper g₂) (hg₂_lsc : LowerSemicontinuous g₂)
    (hg₂_conv : Convex ℝ { p : H₂ × ℝ | g₂ p.1 ≤ p.2 })
    (hx₀ : g₁ (x 0) ≠ ⊤) (hy₀ : g₂ (y 0) ≠ ⊤)
    (hseq : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y)
    (hφ : StrictMono φ)
    (htend : Tendsto (fun j ↦ (x (φ j), y (φ j))) atTop (𝓝 (x_star, y_star))) :
    -grad₂ x_star y_star ∈ TauCeti.subdifferential (innerₗ H₂) g₂ y_star := by
  obtain ⟨_, hy_star_top, _⟩ := composite_lower_bound_of_tendsto hcont hg₁_prop hg₁_lsc
    hg₂_prop hg₂_lsc hx₀ hy₀ hseq hφ htend
  have hy_tend : Tendsto (fun j ↦ y (φ j)) atTop (𝓝 y_star) :=
    (continuous_snd.tendsto (x_star, y_star)).comp htend
  have hy_all : ∀ k, g₂ (y k) ≠ ⊤ := hseq.apply_snd_ne_top hg₂_prop hy₀
  have hsub_at_j : ∀ j ≥ 1,
      -grad₂ (x (φ j)) (y (φ j)) ∈ TauCeti.subdifferential (innerₗ H₂) g₂ (y (φ j)) := by
    intro j hj
    have hphi_pos : 1 ≤ φ j := hj.trans (hφ.id_le j)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hphi_pos
    refine neg_mem_subdifferential_of_isMinOn_add hg₂_prop hg₂_conv (hderiv₂ (x (φ j))) ?_
    intro z
    simpa only [← hm] using isMinOn_univ_iff.1 (hseq.isMinOn_snd m) z
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₂)
    hg₂_prop.ne_bot hy_star_top).2 fun v hv ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm (grad₂ x_star y_star) (v - y_star)]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hr : (((g₂ y_star).toReal - ε / 2 : ℝ) : EReal) < g₂ y_star := by
    nth_rw 2 [← EReal.coe_toReal hy_star_top (hg₂_prop.ne_bot _)]
    rw [EReal.coe_lt_coe_iff]
    linarith
  have hev_g₂ : ∀ᶠ j in atTop, (((g₂ y_star).toReal - ε / 2 : ℝ) : EReal) < g₂ (y (φ j)) :=
    hy_tend.eventually (hg₂_lsc.lowerSemicontinuousAt y_star _ hr)
  have hinner_tend :
      Tendsto (fun j ↦ ⟪grad₂ (x (φ j)) (y (φ j)), v - y (φ j)⟫) atTop
        (𝓝 ⟪grad₂ x_star y_star, v - y_star⟫) := by
    have h1 := (hgrad₂_cont.tendsto (x_star, y_star)).comp htend
    have h2 : Tendsto (fun j ↦ v - y (φ j)) atTop (𝓝 (v - y_star)) :=
      tendsto_const_nhds.sub hy_tend
    exact h1.inner h2
  have hev_inner : ∀ᶠ j in atTop,
      ⟪grad₂ (x (φ j)) (y (φ j)), v - y (φ j)⟫ < ⟪grad₂ x_star y_star, v - y_star⟫ + ε / 2 :=
    hinner_tend (Iio_mem_nhds (by linarith))
  obtain ⟨j, hj1, hjg, hjinn⟩ := ((eventually_ge_atTop 1).and (hev_g₂.and hev_inner)).exists
  have hsub_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂)
    (hsub_at_j j hj1) hv
  rw [innerₗ_apply_apply, inner_neg_right,
    real_inner_comm (grad₂ (x (φ j)) (y (φ j))) (v - y (φ j))] at hsub_ineq
  have hg_low : (g₂ y_star).toReal - ε / 2 ≤ (g₂ (y (φ j))).toReal := by
    have h' := hjg
    rw [← EReal.coe_toReal (hy_all (φ j)) (hg₂_prop.ne_bot _), EReal.coe_lt_coe_iff] at h'
    exact h'.le
  linarith

/-- **Beck (2015, Lemma 3.3) — Block-Smooth Subsequence Stationarity**:
Consider the composite two-block objective `F(x, y) = f(x, y) + g₁(x) + g₂(y)` on real Hilbert
spaces `H₁ × H₂`, where `f` is jointly continuous with continuous partial gradients `grad₁, grad₂`,
the first-block slice `u ↦ f u v` has uniformly `L₁`-Lipschitz gradient, and `g₁, g₂` are proper,
lower semicontinuous, convex extended-real functionals. Then for any alternating minimization
sequence starting in `dom(g₁) × dom(g₂)` and any convergent subsequence
`(x (φ j), y (φ j)) → (x_star, y_star)`, `(x_star, y_star)` satisfies the block subdifferential
stationarity conditions `-grad₁ x_star y_star ∈ ∂g₁(x_star)` and
`-grad₂ x_star y_star ∈ ∂g₂(y_star)` (without requiring uniqueness of block minimizers or
convexity of `f`). -/
theorem IsCompositeTwoBlockAltMinSeq.subdiff_of_tendsto {L₁ : ℝ}
    {f : H₁ → H₂ → ℝ} {grad₁ : H₁ → H₂ → H₁} {grad₂ : H₁ → H₂ → H₂}
    {g₁ : H₁ → EReal} {g₂ : H₂ → EReal}
    {x : ℕ → H₁} {y : ℕ → H₂} {φ : ℕ → ℕ} {x_star : H₁} {y_star : H₂}
    (hcont : Continuous (Function.uncurry f))
    (hgrad₁_cont : Continuous (Function.uncurry grad₁))
    (hgrad₂_cont : Continuous (Function.uncurry grad₂))
    (hsmooth₁ : ∀ v : H₂, TauCeti.HasLipschitzGrad L₁ (fun u ↦ f u v) (fun u ↦ grad₁ u v))
    (hderiv₂ : ∀ u : H₁, ∀ v : H₂, HasFDerivAt (fun z ↦ f u z) (innerSL ℝ (grad₂ u v)) v)
    (hg₁_prop : TauCeti.IsProper g₁) (hg₁_lsc : LowerSemicontinuous g₁)
    (hg₁_conv : Convex ℝ { p : H₁ × ℝ | g₁ p.1 ≤ p.2 })
    (hg₂_prop : TauCeti.IsProper g₂) (hg₂_lsc : LowerSemicontinuous g₂)
    (hg₂_conv : Convex ℝ { p : H₂ × ℝ | g₂ p.1 ≤ p.2 })
    (hx₀ : g₁ (x 0) ≠ ⊤) (hy₀ : g₂ (y 0) ≠ ⊤)
    (hseq : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y)
    (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun j ↦ (x (φ j), y (φ j))) Filter.atTop (𝓝 (x_star, y_star))) :
    -grad₁ x_star y_star ∈ TauCeti.subdifferential (innerₗ H₁) g₁ x_star ∧
      -grad₂ x_star y_star ∈ TauCeti.subdifferential (innerₗ H₂) g₂ y_star :=
  ⟨first_block_subdiff_of_tendsto hcont hgrad₁_cont hsmooth₁ hg₁_prop hg₁_lsc hg₁_conv
      hg₂_prop hg₂_lsc hx₀ hy₀ hseq hφ htend,
    second_block_subdiff_of_tendsto hcont hgrad₂_cont hderiv₂ hg₁_prop hg₁_lsc hg₂_prop hg₂_lsc
      hg₂_conv hx₀ hy₀ hseq hφ htend⟩

/-- **Beck (2015, Lemma 3.3) — Block-Smooth Cluster-Point Stationarity**:
Every cluster point `(x_star, y_star)` of a composite two-block alternating minimization sequence
under block-smooth coupling and proper convex lower semicontinuous regularizers satisfies
`-grad₁ x_star y_star ∈ ∂g₁(x_star)` and `-grad₂ x_star y_star ∈ ∂g₂(y_star)`. -/
theorem IsCompositeTwoBlockAltMinSeq.subdiff_of_mapClusterPt {L₁ : ℝ}
    {f : H₁ → H₂ → ℝ} {grad₁ : H₁ → H₂ → H₁} {grad₂ : H₁ → H₂ → H₂}
    {g₁ : H₁ → EReal} {g₂ : H₂ → EReal}
    {x : ℕ → H₁} {y : ℕ → H₂} {x_star : H₁} {y_star : H₂}
    (hcont : Continuous (Function.uncurry f))
    (hgrad₁_cont : Continuous (Function.uncurry grad₁))
    (hgrad₂_cont : Continuous (Function.uncurry grad₂))
    (hsmooth₁ : ∀ v : H₂, TauCeti.HasLipschitzGrad L₁ (fun u ↦ f u v) (fun u ↦ grad₁ u v))
    (hderiv₂ : ∀ u : H₁, ∀ v : H₂, HasFDerivAt (fun z ↦ f u z) (innerSL ℝ (grad₂ u v)) v)
    (hg₁_prop : TauCeti.IsProper g₁) (hg₁_lsc : LowerSemicontinuous g₁)
    (hg₁_conv : Convex ℝ { p : H₁ × ℝ | g₁ p.1 ≤ p.2 })
    (hg₂_prop : TauCeti.IsProper g₂) (hg₂_lsc : LowerSemicontinuous g₂)
    (hg₂_conv : Convex ℝ { p : H₂ × ℝ | g₂ p.1 ≤ p.2 })
    (hx₀ : g₁ (x 0) ≠ ⊤) (hy₀ : g₂ (y 0) ≠ ⊤)
    (hseq : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y)
    (hclust : MapClusterPt (x_star, y_star) Filter.atTop (fun k ↦ (x k, y k))) :
    -grad₁ x_star y_star ∈ TauCeti.subdifferential (innerₗ H₁) g₁ x_star ∧
      -grad₂ x_star y_star ∈ TauCeti.subdifferential (innerₗ H₂) g₂ y_star := by
  obtain ⟨φ, hφ, htend⟩ := hclust.tendsto_subseq
  exact hseq.subdiff_of_tendsto hcont hgrad₁_cont hgrad₂_cont hsmooth₁ hderiv₂
    hg₁_prop hg₁_lsc hg₁_conv hg₂_prop hg₂_lsc hg₂_conv hx₀ hy₀ hφ htend

omit [CompleteSpace H₁] in
private lemma hasLipschitzGrad_slices {L : ℝ} {f : H₁ → H₂ → ℝ}
    {grad : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂)}
    (hsmooth : TauCeti.HasLipschitzGrad L (Function.uncurry f ∘ WithLp.ofLp) grad) :
    let grad₁ : H₁ → H₂ → H₁ := fun u v ↦ (grad (WithLp.toLp 2 (u, v))).ofLp.1
    let grad₂ : H₁ → H₂ → H₂ := fun u v ↦ (grad (WithLp.toLp 2 (u, v))).ofLp.2
    Continuous (Function.uncurry f) ∧
      Continuous (Function.uncurry grad₁) ∧
      Continuous (Function.uncurry grad₂) ∧
      (∀ v : H₂, TauCeti.HasLipschitzGrad L (fun u ↦ f u v) (fun u ↦ grad₁ u v)) ∧
      (∀ u : H₁, ∀ v : H₂, HasFDerivAt (fun z ↦ f u z) (innerSL ℝ (grad₂ u v)) v) := by
  intro grad₁ grad₂
  have htoLp_cont : Continuous (fun p : H₁ × H₂ ↦ WithLp.toLp 2 p) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous
  have hofLp_cont : Continuous (fun p : WithLp 2 (H₁ × H₂) ↦ p.ofLp) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).continuous
  have hcont : Continuous (Function.uncurry f) := hsmooth.continuous.comp htoLp_cont
  have hgrad_cont : Continuous (fun p : H₁ × H₂ ↦ (grad (WithLp.toLp 2 p)).ofLp) :=
    hofLp_cont.comp (hsmooth.continuous_grad.comp htoLp_cont)
  refine ⟨hcont, continuous_fst.comp hgrad_cont, continuous_snd.comp hgrad_cont,
    fun v ↦ ⟨hsmooth.nonneg, fun u ↦ ?_, fun u₁ u₂ ↦ ?_⟩, fun u v ↦ ?_⟩
  · have hlin : HasFDerivAt (fun z : H₁ ↦ WithLp.toLp 2 (z, v))
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ H₁ H₂)) u := by
      let T : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ H₁ H₂)
      have heq : (fun z : H₁ ↦ WithLp.toLp 2 (z, v)) = fun z ↦ T z + WithLp.toLp 2 (0, v) := by
        funext z
        apply WithLp.ofLp_injective (p := 2)
        ext <;> simp [T]
      simpa only [← heq] using T.hasFDerivAt.add_const (WithLp.toLp 2 (0, v))
    have hcomp := (hsmooth.hasFDerivAt (WithLp.toLp 2 (u, v))).comp u hlin
    refine hcomp.congr_fderiv ?_
    ext w
    simp [grad₁]
  · have hnorm_diff₁ :
        ‖grad₁ u₁ v - grad₁ u₂ v‖ ≤
          ‖grad (WithLp.toLp 2 (u₁, v)) - grad (WithLp.toLp 2 (u₂, v))‖ := by
      have hsq : ‖grad₁ u₁ v - grad₁ u₂ v‖ ^ 2 ≤
          ‖grad (WithLp.toLp 2 (u₁, v)) - grad (WithLp.toLp 2 (u₂, v))‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact (abs_le_of_sq_le_sq' (by simpa [sq] using hsq) (norm_nonneg _)).2
    have hnorm_diff₂ : ‖WithLp.toLp 2 (u₁, v) - WithLp.toLp 2 (u₂, v)‖ = ‖u₁ - u₂‖ := by
      have hsq : ‖WithLp.toLp 2 (u₁, v) - WithLp.toLp 2 (u₂, v)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp
      have hle1 := (abs_le_of_sq_le_sq' (by simpa [sq] using hsq.le) (norm_nonneg _)).2
      have hle2 := (abs_le_of_sq_le_sq' (by simpa [sq] using hsq.symm.le) (norm_nonneg _)).2
      exact le_antisymm hle1 hle2
    calc ‖grad₁ u₁ v - grad₁ u₂ v‖
        ≤ ‖grad (WithLp.toLp 2 (u₁, v)) - grad (WithLp.toLp 2 (u₂, v))‖ := hnorm_diff₁
      _ ≤ L * ‖WithLp.toLp 2 (u₁, v) - WithLp.toLp 2 (u₂, v)‖ := hsmooth.lipschitz _ _
      _ = L * ‖u₁ - u₂‖ := by rw [hnorm_diff₂]
  · have hlin : HasFDerivAt (fun z : H₂ ↦ WithLp.toLp 2 (u, z))
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ H₁ H₂)) v := by
      let T : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ H₁ H₂)
      have heq : (fun z : H₂ ↦ WithLp.toLp 2 (u, z)) = fun z ↦ T z + WithLp.toLp 2 (u, 0) := by
        funext z
        apply WithLp.ofLp_injective (p := 2)
        ext <;> simp [T]
      simpa only [← heq] using T.hasFDerivAt.add_const (WithLp.toLp 2 (u, 0))
    have hcomp := (hsmooth.hasFDerivAt (WithLp.toLp 2 (u, v))).comp v hlin
    refine hcomp.congr_fderiv ?_
    ext w
    simp [grad₂]

/-- **Beck (2015, Lemma 3.3) — Joint `C^{1,1}` Coupling (Subsequence Form)**:
If `Function.uncurry f ∘ WithLp.ofLp` has `L`-Lipschitz gradient `grad` on the `L²`-Hilbert
product `WithLp 2 (H₁ × H₂)`, and `g₁, g₂` are proper convex lower semicontinuous regularizers,
then any convergent subsequence limit `(x_star, y_star)` of a composite two-block alternating
minimization sequence satisfies
`-grad₁(x_star, y_star) ∈ ∂g₁(x_star)` and `-grad₂(x_star, y_star) ∈ ∂g₂(y_star)`. -/
theorem IsCompositeTwoBlockAltMinSeq.hasLipschitzGrad_subdiff_of_tendsto {L : ℝ}
    {f : H₁ → H₂ → ℝ} {grad : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂)}
    {g₁ : H₁ → EReal} {g₂ : H₂ → EReal}
    {x : ℕ → H₁} {y : ℕ → H₂} {φ : ℕ → ℕ} {x_star : H₁} {y_star : H₂}
    (hsmooth : TauCeti.HasLipschitzGrad L (Function.uncurry f ∘ WithLp.ofLp) grad)
    (hg₁_prop : TauCeti.IsProper g₁) (hg₁_lsc : LowerSemicontinuous g₁)
    (hg₁_conv : Convex ℝ { p : H₁ × ℝ | g₁ p.1 ≤ p.2 })
    (hg₂_prop : TauCeti.IsProper g₂) (hg₂_lsc : LowerSemicontinuous g₂)
    (hg₂_conv : Convex ℝ { p : H₂ × ℝ | g₂ p.1 ≤ p.2 })
    (hx₀ : g₁ (x 0) ≠ ⊤) (hy₀ : g₂ (y 0) ≠ ⊤)
    (hseq : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y)
    (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun j ↦ (x (φ j), y (φ j))) Filter.atTop (𝓝 (x_star, y_star))) :
    -(grad (WithLp.toLp 2 (x_star, y_star))).ofLp.1 ∈
        TauCeti.subdifferential (innerₗ H₁) g₁ x_star ∧
      -(grad (WithLp.toLp 2 (x_star, y_star))).ofLp.2 ∈
        TauCeti.subdifferential (innerₗ H₂) g₂ y_star := by
  obtain ⟨hcont, hg1c, hg2c, hsl, hd2⟩ := hasLipschitzGrad_slices hsmooth
  exact hseq.subdiff_of_tendsto hcont hg1c hg2c hsl hd2 hg₁_prop hg₁_lsc hg₁_conv
    hg₂_prop hg₂_lsc hg₂_conv hx₀ hy₀ hφ htend

/-- **Beck (2015, Lemma 3.3) — Joint `C^{1,1}` Coupling (Cluster-Point Form)**:
Any cluster point `(x_star, y_star)` of a composite two-block alternating minimization sequence
with `L`-Lipschitz joint gradient `grad` and proper convex lower semicontinuous block regularizers
satisfies `-grad₁(x_star, y_star) ∈ ∂g₁(x_star)` and `-grad₂(x_star, y_star) ∈ ∂g₂(y_star)`. -/
theorem IsCompositeTwoBlockAltMinSeq.hasLipschitzGrad_subdiff_of_mapClusterPt {L : ℝ}
    {f : H₁ → H₂ → ℝ} {grad : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂)}
    {g₁ : H₁ → EReal} {g₂ : H₂ → EReal}
    {x : ℕ → H₁} {y : ℕ → H₂} {x_star : H₁} {y_star : H₂}
    (hsmooth : TauCeti.HasLipschitzGrad L (Function.uncurry f ∘ WithLp.ofLp) grad)
    (hg₁_prop : TauCeti.IsProper g₁) (hg₁_lsc : LowerSemicontinuous g₁)
    (hg₁_conv : Convex ℝ { p : H₁ × ℝ | g₁ p.1 ≤ p.2 })
    (hg₂_prop : TauCeti.IsProper g₂) (hg₂_lsc : LowerSemicontinuous g₂)
    (hg₂_conv : Convex ℝ { p : H₂ × ℝ | g₂ p.1 ≤ p.2 })
    (hx₀ : g₁ (x 0) ≠ ⊤) (hy₀ : g₂ (y 0) ≠ ⊤)
    (hseq : IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y)
    (hclust : MapClusterPt (x_star, y_star) Filter.atTop (fun k ↦ (x k, y k))) :
    -(grad (WithLp.toLp 2 (x_star, y_star))).ofLp.1 ∈
        TauCeti.subdifferential (innerₗ H₁) g₁ x_star ∧
      -(grad (WithLp.toLp 2 (x_star, y_star))).ofLp.2 ∈
        TauCeti.subdifferential (innerₗ H₂) g₂ y_star := by
  obtain ⟨φ, hφ, htend⟩ := hclust.tendsto_subseq
  exact hseq.hasLipschitzGrad_subdiff_of_tendsto hsmooth hg₁_prop hg₁_lsc hg₁_conv
    hg₂_prop hg₂_lsc hg₂_conv hx₀ hy₀ hφ htend

private lemma add_grad_eq_zero_of_neg_mem_subdifferential_coe {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r : H → ℝ} {v g' x : H}
    (hsub : -v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (r z : EReal)) x)
    (hd : HasFDerivAt r (innerSL ℝ g') x) :
    v + g' = 0 := by
  have hmin : IsMinOn (fun z ↦ r z + ⟪v, z - x⟫) Set.univ x := by
    rw [isMinOn_univ_iff]
    intro z
    have hineq := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) r).1 hsub z
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm v (z - x)] at hineq
    simp only [sub_self, inner_zero_right, add_zero]
    linarith
  have hlin : HasFDerivAt (fun z ↦ ⟪v, z - x⟫) (innerSL ℝ v) x := by
    have heq : (fun z : H ↦ ⟪v, z - x⟫) = fun z ↦ innerSL ℝ v z - ⟪v, x⟫ := by
      ext z
      simp [inner_sub_right]
    rw [heq]
    exact (innerSL ℝ v).hasFDerivAt.sub_const ⟪v, x⟫
  have hsum_deriv : HasFDerivAt (fun z ↦ r z + ⟪v, z - x⟫) (innerSL ℝ (g' + v)) x := by
    convert hd.add hlin using 1
    ext w
    simp
  have hfermat : innerSL ℝ (g' + v) = 0 := by
    rw [← hsum_deriv.fderiv]
    exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall (isMinOn_univ_iff.1 hmin))
  have hnorm : ‖v + g'‖ ^ 2 = 0 := by
    have h0 := congrArg (fun ℓ : H →L[ℝ] ℝ ↦ ℓ (v + g')) hfermat
    change ⟪g' + v, v + g'⟫ = 0 at h0
    rw [add_comm g' v, real_inner_self_eq_norm_sq] at h0
    exact h0
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)

/-- **Smooth Differentiable Regularizer Specialization (Beck 2015, Lemma 3.3)**:
If in addition `g₁, g₂` are coerced continuous convex real-valued functions `r₁, r₂` that are
Fréchet differentiable at a cluster point `(x_star, y_star)` with gradients `g₁', g₂'`, then
`grad₁(x_star, y_star) + g₁' = 0` and `grad₂(x_star, y_star) + g₂' = 0`. -/
theorem IsCompositeTwoBlockAltMinSeq.gradient_add_eq_zero_of_mapClusterPt {L : ℝ}
    {f : H₁ → H₂ → ℝ} {grad : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂)}
    {r₁ : H₁ → ℝ} {r₂ : H₂ → ℝ} {g₁' : H₁} {g₂' : H₂}
    {x : ℕ → H₁} {y : ℕ → H₂} {x_star : H₁} {y_star : H₂}
    (hsmooth : TauCeti.HasLipschitzGrad L (Function.uncurry f ∘ WithLp.ofLp) grad)
    (hr₁_cont : Continuous r₁) (hr₁_conv : ConvexOn ℝ Set.univ r₁)
    (hr₂_cont : Continuous r₂) (hr₂_conv : ConvexOn ℝ Set.univ r₂)
    (hr₁_deriv : HasFDerivAt r₁ (innerSL ℝ g₁') x_star)
    (hr₂_deriv : HasFDerivAt r₂ (innerSL ℝ g₂') y_star)
    (hseq : IsCompositeTwoBlockAltMinSeq f (fun u ↦ (r₁ u : EReal)) (fun v ↦ (r₂ v : EReal)) x y)
    (hclust : MapClusterPt (x_star, y_star) Filter.atTop (fun k ↦ (x k, y k))) :
    (grad (WithLp.toLp 2 (x_star, y_star))).ofLp.1 + g₁' = 0 ∧
      (grad (WithLp.toLp 2 (x_star, y_star))).ofLp.2 + g₂' = 0 := by
  have hg₁_conv : Convex ℝ { p : H₁ × ℝ | (r₁ p.1 : EReal) ≤ p.2 } := by
    simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hr₁_conv
  have hg₂_conv : Convex ℝ { p : H₂ × ℝ | (r₂ p.1 : EReal) ≤ p.2 } := by
    simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hr₂_conv
  have h1 := hseq.hasLipschitzGrad_subdiff_of_mapClusterPt hsmooth
    (TauCeti.isProper_coe r₁) (continuous_coe_real_ereal.comp hr₁_cont).lowerSemicontinuous
    hg₁_conv
    (TauCeti.isProper_coe r₂) (continuous_coe_real_ereal.comp hr₂_cont).lowerSemicontinuous
    hg₂_conv
    (EReal.coe_ne_top _) (EReal.coe_ne_top _) hclust
  exact ⟨add_grad_eq_zero_of_neg_mem_subdifferential_coe h1.1 hr₁_deriv,
    add_grad_eq_zero_of_neg_mem_subdifferential_coe h1.2 hr₂_deriv⟩

end BeckStationarity

section Witnesses

/-- **Nonsmooth Constrained Composite Witness**:
For `f(x, y) = (x - y)²` with nonsmooth regularizer `g₁(x) = |x|` and interval-constrained
extended-real regularizer `g₂(y) = (y - 1)²` on `[-1, 1]` (`+∞` outside), the trajectory
`x k = 2⁻¹ ^ k`, `y k = 1 / 2 + 2⁻¹ ^ (k + 1)` satisfies `IsCompositeTwoBlockAltMinSeq` from
`(x 0, y 0) = (1, 1)`, converges to the kink stationary point `(0, 1 / 2)`, and satisfies
`-∇₁ f(0, 1 / 2) = 1 ∈ ∂g₁(0)` and `-∇₂ f(0, 1 / 2) = -1 ∈ ∂g₂(1 / 2)`. -/
private theorem compositeAltMin_nonsmooth_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ (x - y) ^ 2
    let g₁ : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
    let g₂ : ℝ → EReal :=
      fun y ↦ if y ∈ Set.Icc (-1 : ℝ) 1 then (((y - 1) ^ 2 : ℝ) : EReal) else ⊤
    let x : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ k
    let y : ℕ → ℝ := fun k ↦ 1 / 2 + (2⁻¹ : ℝ) ^ (k + 1)
    TauCeti.IsProper g₁ ∧ LowerSemicontinuous g₁ ∧ Convex ℝ { p : ℝ × ℝ | g₁ p.1 ≤ p.2 } ∧
      TauCeti.IsProper g₂ ∧ LowerSemicontinuous g₂ ∧ Convex ℝ { p : ℝ × ℝ | g₂ p.1 ≤ p.2 } ∧
      g₁ (x 0) ≠ ⊤ ∧ g₂ (y 0) ≠ ⊤ ∧
      IsCompositeTwoBlockAltMinSeq f g₁ g₂ x y ∧
      Filter.Tendsto (fun k ↦ (x k, y k)) Filter.atTop (𝓝 (0, 1 / 2)) ∧
      (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) g₁ 0 ∧
      (-1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) g₂ (1 / 2) := by
  intro f g₁ g₂ x y
  have hg₁_prop : TauCeti.IsProper g₁ := TauCeti.isProper_coe (fun u : ℝ ↦ |u|)
  have hg₁_lsc : LowerSemicontinuous g₁ :=
    continuous_coe_real_ereal.comp continuous_abs |>.lowerSemicontinuous
  have hg₁_conv : Convex ℝ { p : ℝ × ℝ | g₁ p.1 ≤ p.2 } := by
    have habs_conv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ |u|) :=
      ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ by
        calc |a • u + b • v| = |a * u + b * v| := rfl
          _ ≤ |a * u| + |b * v| := abs_add_le _ _
          _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
    simpa only [Set.mem_univ, ite_true] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 habs_conv
  have hg₂_prop : TauCeti.IsProper g₂ :=
    TauCeti.isProper_ite ⟨(0 : ℝ), by norm_num⟩ (fun v ↦ (v - 1) ^ 2)
  have hg₂_lsc : LowerSemicontinuous g₂ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | bot =>
      have hemp : g₂ ⁻¹' Set.Iic ⊥ = ∅ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
        dsimp only [g₂]
        split_ifs
        · exact EReal.coe_ne_bot _
        · exact top_ne_bot
      rw [hemp]
      exact isClosed_empty
    | top =>
      simp [Set.Iic_top]
    | coe r =>
      have hpre : g₂ ⁻¹' Set.Iic (r : EReal) =
          Set.Icc (-1 : ℝ) 1 ∩ { v : ℝ | (v - 1) ^ 2 ≤ r } := by
        ext v
        by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1
        · simp only [Set.mem_preimage, Set.mem_Iic, g₂, Set.mem_inter_iff, Set.mem_ofPred_eq,
            hv, ite_true, EReal.coe_le_coe_iff, true_and]
        · simp only [Set.mem_preimage, Set.mem_Iic, g₂, Set.mem_inter_iff, Set.mem_ofPred_eq,
            hv, ite_false, top_le_iff, EReal.coe_ne_top, false_and]
      rw [hpre]
      exact isClosed_Icc.inter (isClosed_le (by fun_prop) continuous_const)
  have hg₂_conv : Convex ℝ { p : ℝ × ℝ | g₂ p.1 ≤ p.2 } := by
    dsimp only [g₂]
    rw [← TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.Icc (-1 : ℝ) 1)
      (u := fun v : ℝ ↦ (v - 1) ^ 2)]
    have hsq : ConvexOn ℝ Set.univ (fun v : ℝ ↦ (v - 1) ^ 2) :=
      ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
        have hlin : a • u + b • v - 1 = a * (u - 1) + b * (v - 1) := by
          simp only [smul_eq_mul]
          linarith
        have hdiff :
            (a + b) * (a * (u - 1) ^ 2 + b * (v - 1) ^ 2) - (a * (u - 1) + b * (v - 1)) ^ 2 =
              a * b * (u - v) ^ 2 := by
          ring
        rw [hab, one_mul] at hdiff
        dsimp only
        rw [hlin]
        simp only [smul_eq_mul]
        linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]⟩
    exact hsq.subset (subset_univ _) (convex_Icc (-1 : ℝ) 1)
  have hy₀ : g₂ (y 0) ≠ ⊤ := by
    dsimp only [g₂, y]
    have hy0_mem : (1 / 2 + (2⁻¹ : ℝ) ^ (0 + 1)) ∈ Set.Icc (-1 : ℝ) 1 := by
      norm_num
    simp only [hy0_mem, ite_true]
    exact EReal.coe_ne_top _
  refine ⟨hg₁_prop, hg₁_lsc, hg₁_conv, hg₂_prop, hg₂_lsc, hg₂_conv, EReal.coe_ne_top _,
    hy₀, ?_, ?_, ?_, ?_⟩
  · rw [isCompositeTwoBlockAltMinSeq_iff]
    refine ⟨fun k u ↦ ?_, fun k v ↦ ?_⟩
    · rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [f, g₁, x, y]
      have hx_pos : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (k + 1) := by positivity
      rw [abs_of_nonneg hx_pos]
      have hdiff : (u - (1 / 2 + (2⁻¹ : ℝ) ^ (k + 1))) ^ 2 + |u| -
          (((2⁻¹ : ℝ) ^ (k + 1) - (1 / 2 + (2⁻¹ : ℝ) ^ (k + 1))) ^ 2 + (2⁻¹ : ℝ) ^ (k + 1)) =
          (u - (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 + (|u| - u) := by ring
      linarith [hdiff, sq_nonneg (u - (2⁻¹ : ℝ) ^ (k + 1)), le_abs_self u]
    · by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1
      · have hy_mem : y (k + 1) ∈ Set.Icc (-1 : ℝ) 1 := by
          dsimp only [y]
          have hpow_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 2) := by positivity
          have hpow_le : (2⁻¹ : ℝ) ^ (k + 2) ≤ (2⁻¹ : ℝ) ^ (1 : ℕ) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          norm_num at hpow_le
          constructor <;> linarith
        simp only [g₂, hy_mem, hv, ite_true, ← EReal.coe_add, EReal.coe_le_coe_iff]
        dsimp only [f, x, y]
        have hpow : (2⁻¹ : ℝ) ^ (k + 1) = 2 * (2⁻¹ : ℝ) ^ (k + 2) := by
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
          ring
        have hdiff : ((2⁻¹ : ℝ) ^ (k + 1) - v) ^ 2 + (v - 1) ^ 2 -
            (((2⁻¹ : ℝ) ^ (k + 1) - (1 / 2 + (2⁻¹ : ℝ) ^ (k + 2))) ^ 2 +
              (1 / 2 + (2⁻¹ : ℝ) ^ (k + 2) - 1) ^ 2) =
            2 * (v - (1 / 2 + (2⁻¹ : ℝ) ^ (k + 2))) ^ 2 := by
          rw [hpow]
          ring
        linarith [sq_nonneg (v - (1 / 2 + (2⁻¹ : ℝ) ^ (k + 2)))]
      · have hy_mem : y (k + 1) ∈ Set.Icc (-1 : ℝ) 1 := by
          dsimp only [y]
          have hpow_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 2) := by positivity
          have hpow_le : (2⁻¹ : ℝ) ^ (k + 2) ≤ (2⁻¹ : ℝ) ^ (1 : ℕ) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          norm_num at hpow_le
          constructor <;> linarith
        simp only [g₂, hy_mem, hv, ite_true, ite_false, EReal.coe_add_top]
        exact le_top
  · have hpow : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hy_tend : Tendsto (fun k : ℕ ↦ 1 / 2 + (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds.add (hpow.comp (tendsto_add_atTop_nat 1)))
    exact hpow.prodMk_nhds hy_tend
  · rw [TauCeti.mem_subdifferential_coe_iff]
    intro u
    simp only [abs_zero, sub_zero, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, one_mul,
      zero_add]
    exact le_abs_self u
  · rw [TauCeti.mem_subdifferential_ite_iff (innerₗ ℝ)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)]
    intro v _
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (v - 1 / 2)]

/-- **Nonsmooth Coupling Sharpness Witness**:
For the convex nonsmooth bivariate coupling `f(x, y) = 2 * |x - y| + (x + y)² - 2 * (x + y)`
with `g₁ = 0` and `g₂ = 0`, every sublevel set is compact and `(x_k, y_k) ≡ (0, 0)` is an exact
composite alternating minimization sequence (with unique coordinatewise minimizers) converging to
`(0, 0)`, yet `(0, 0)` is neither a local minimizer nor a global minimizer (`f(t, t) < 0` for all
`t ∈ (0, 1)`), showing smoothness of the coupling `f` cannot be omitted in Beck (2015, Lemma 3.3).
-/
private theorem nonsmoothCoupling_sharpness_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ 2 * |x - y| + (x + y) ^ 2 - 2 * (x + y)
    (∀ α : ℝ,
        IsCompact { p : ℝ × ℝ | compositeTwoBlockEreal f 0 0 p.1 p.2 ≤ (α : EReal) }) ∧
      IsCompositeTwoBlockAltMinSeq f 0 0 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, f t t < f 0 0) := by
  intro f
  refine ⟨fun α ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · let M : ℝ := max (α + 1) 0
    have hcont : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2) := by
      change Continuous (fun p : ℝ × ℝ ↦ 2 * |p.1 - p.2| + (p.1 + p.2) ^ 2 - 2 * (p.1 + p.2))
      continuity
    have hclosed :
        IsClosed { p : ℝ × ℝ | compositeTwoBlockEreal f 0 0 p.1 p.2 ≤ (α : EReal) } := by
      have heq : { p : ℝ × ℝ | compositeTwoBlockEreal f 0 0 p.1 p.2 ≤ (α : EReal) } =
          { p : ℝ × ℝ | f p.1 p.2 ≤ α } := by
        ext p
        simp [compositeTwoBlockEreal_def, EReal.coe_le_coe_iff]
      rw [heq]
      exact isClosed_le hcont continuous_const
    let B : ℝ := Real.sqrt M / 2 + M / 4 + 1
    have hsub : { p : ℝ × ℝ | compositeTwoBlockEreal f 0 0 p.1 p.2 ≤ (α : EReal) } ⊆
        Set.Icc (-B) B ×ˢ Set.Icc (-B) B := by
      rintro ⟨x, y⟩ hxy
      simp only [Set.mem_ofPred_eq, compositeTwoBlockEreal_def, Pi.zero_apply, add_zero,
        EReal.coe_le_coe_iff] at hxy
      change 2 * |x - y| + (x + y) ^ 2 - 2 * (x + y) ≤ α at hxy
      have hid : 2 * |x - y| + (x + y - 1) ^ 2 = f x y + 1 := by
        dsimp [f]
        ring
      have hsum_bd : (x + y - 1) ^ 2 ≤ M := by
        have : 0 ≤ 2 * |x - y| := by positivity
        linarith [hid, le_max_left (α + 1) 0]
      have hdiff_bd : 2 * |x - y| ≤ M := by
        have : 0 ≤ (x + y - 1) ^ 2 := sq_nonneg _
        linarith [hid, le_max_left (α + 1) 0]
      have hsum_abs : |x + y - 1| ≤ Real.sqrt M :=
        Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hsum_bd)
      have hdiff_abs : |x - y| ≤ M / 2 := by linarith [hdiff_bd]
      have hx_le : |x| ≤ B := by
        have h2x : 2 * |x| = |(x + y - 1) + (x - y) + 1| := by
          rw [show (x + y - 1) + (x - y) + 1 = 2 * x by ring, abs_mul,
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have htri : |(x + y - 1) + (x - y) + 1| ≤ |x + y - 1| + |x - y| + 1 := by
          linarith [abs_add_le ((x + y - 1) + (x - y)) (1 : ℝ),
            abs_add_le (x + y - 1) (x - y), (abs_one : |(1 : ℝ)| = 1)]
        dsimp only [B]
        linarith [hsum_abs, hdiff_abs]
      have hy_le : |y| ≤ B := by
        have h2y : 2 * |y| = |(x + y - 1) - (x - y) + 1| := by
          rw [show (x + y - 1) - (x - y) + 1 = 2 * y by ring, abs_mul,
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have htri : |(x + y - 1) - (x - y) + 1| ≤ |x + y - 1| + |x - y| + 1 := by
          linarith [abs_add_le ((x + y - 1) - (x - y)) (1 : ℝ),
            abs_sub (x + y - 1) (x - y), (abs_one : |(1 : ℝ)| = 1)]
        dsimp only [B]
        linarith [hsum_abs, hdiff_abs]
      exact ⟨abs_le.1 hx_le, abs_le.1 hy_le⟩
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  · rw [isCompositeTwoBlockAltMinSeq_iff]
    refine ⟨fun _ u ↦ ?_, fun _ v ↦ ?_⟩
    · simp only [Pi.zero_apply, add_zero, EReal.coe_le_coe_iff]
      dsimp only [f]
      simp only [sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, abs_zero]
      nlinarith [le_abs_self u, sq_nonneg u]
    · simp only [Pi.zero_apply, add_zero, EReal.coe_le_coe_iff]
      dsimp only [f]
      simp only [zero_sub, abs_neg, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, abs_zero]
      nlinarith [le_abs_self v, sq_nonneg v]
  · dsimp only [f]
    simp only [sub_self, abs_zero, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    nlinarith [ht.1, ht.2]

end Witnesses

end PaperLib.Optimization
