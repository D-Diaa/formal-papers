/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Topology.Sion

import Mathlib.Analysis.Convex.Mul

/-!
# Sion's Minimax Theorem on Noncompact Domains

Noncompact--compact minimax duality, outer-extremum attainment, minimax threshold quantifier-swap
equivalences, and guarded real-valued minimax equality for quasiconvex--quasiconcave and
convex--concave kernels on arbitrary real topological vector spaces, built over
`Mathlib.Topology.Sion` and `PaperLib.Optimization.GameTheory.ZeroSum`.

In contrast to compact--compact saddle-point theorems, when only the maximizing domain $Y$ is
compact while the minimizing domain $X$ is an arbitrary (possibly noncompact) convex set, a saddle
point need not exist; nevertheless, strong minimax equality holds in any complete dense linear
order (in particular `EReal`), the outer supremum over $Y$ is attained, and non-strict threshold
inequalities swap quantifiers exactly.

## Main declarations

* `Optimization.iSup_iInf_le_iInf_iSup`: weak minimax inequality
  `⨆ y ∈ Y, ⨅ x ∈ X, L x y ≤ ⨅ x ∈ X, ⨆ y ∈ Y, L x y` in any `CompleteLattice`.
* `Optimization.iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_complete`,
  `Optimization.exists_iInf_eq_iInf_iSup_of_quasiconvexOn_complete`: noncompact-$X$, compact-$Y$
  Sion minimax equality and outer-supremum attainment in any complete dense linear order.
* `Optimization.iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn`,
  `Optimization.exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn`,
  `Optimization.exists_iSup_eq_iSup_iInf_of_quasiconvexOn_quasiconcaveOn`: `EReal`-valued Sion
  minimax equality and outer-extremum attainment for real-valued kernels `L : E → F → ℝ` when one
  domain is compact and the other is arbitrary convex.
* `Optimization.exists_forall_le_of_le_iInf_iSup`,
  `Optimization.exists_forall_lt_of_lt_iInf_iSup`,
  `Optimization.forall_exists_le_iff_exists_forall_le_of_quasiconvexOn`: non-strict and strict
  minimax threshold extraction and quantifier-swap equivalence
  `(∀ x ∈ X, ∃ y ∈ Y, c ≤ L x y) ↔ (∃ y ∈ Y, ∀ x ∈ X, c ≤ L x y)`.
* `Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn`,
  `Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn`,
  `Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn`: convex--concave,
  separately continuous specializations for optimization applications.
* `Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn`,
  `Optimization.maximinValue_eq_minimaxValue_of_quasiconvexOn`,
  `Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn`: guarded real-valued
  minimax equality (`GameTheory.maximinValue X Y L = GameTheory.minimaxValue X Y L`) and
  attainment on noncompact $X$ and compact $Y$ under column lower boundedness.
* `Optimization.sion_noncompact_product_witness`,
  `Optimization.sion_noncompact_no_saddle_witness`,
  `Optimization.sion_duality_gap_of_noncompact_both`,
  `Optimization.sion_duality_gap_of_nonconvex`: concrete non-vacuity witnesses (including a
  noncompact--compact minimax equality without saddle points and strict-threshold failure) and
  hypothesis-sharpness counterexamples when compactness or convexity is dropped.
-/

@[expose] public section

open Set Topology

namespace Optimization

/-! ### Weak minimax inequality in complete lattices -/

section WeakMinimax

/-- **Weak minimax inequality**: for arbitrary sets $X \subseteq E$, $Y \subseteq F$, and any
kernel $L : E \to F \to \beta$ valued in a complete lattice $\beta$, the maximin value never
exceeds the minimax value: $\sup_{y \in Y} \inf_{x \in X} L(x, y) \le \inf_{x \in X} \sup_{y \in Y}
L(x, y)$. -/
theorem iSup_iInf_le_iInf_iSup {E F β : Type*} [CompleteLattice β]
    (X : Set E) (Y : Set F) (L : E → F → β) :
    (⨆ y ∈ Y, ⨅ x ∈ X, L x y) ≤ ⨅ x ∈ X, ⨆ y ∈ Y, L x y :=
  iSup₂_le fun y hy ↦ le_iInf₂ fun x hx ↦ iInf₂_le_of_le x hx (le_iSup₂_of_le y hy le_rfl)

end WeakMinimax

/-! ### Noncompact--compact Sion minimax theorem in complete dense linear orders -/

section CompleteOrderSion

variable {E F β : Type*} [CompleteLinearOrder β] [DenselyOrdered β]
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- **Noncompact--compact Sion minimax theorem (complete dense linear order)**: let $X \subseteq E$
be a convex (not necessarily compact) subset and $Y \subseteq F$ a nonempty compact convex subset
of real topological vector spaces. If $L : E \to F \to \beta$ is lower semicontinuous and
quasiconvex on $X$ in its first argument and upper semicontinuous and quasiconcave on $Y$ in its
second argument, then $\sup_{y \in Y} \inf_{x \in X} L(x, y) = \inf_{x \in X} \sup_{y \in Y}
L(x, y)$. -/
theorem iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_complete
    {X : Set E} {Y : Set F} {L : E → F → β}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y)) :
    (⨆ y ∈ Y, ⨅ x ∈ X, L x y) = ⨅ x ∈ X, ⨆ y ∈ Y, L x y := by
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hX_conv : Convex ℝ X := (hqconv y₀ hy₀).convex
  have hdual :=
    Sion.minimax' (β := βᵒᵈ) (X := Y) (Y := X) (f := fun y x ↦ OrderDual.toDual (L x y))
      ⟨y₀, hy₀⟩ hY_conv hY_comp
      (fun x hx ↦ husc x hx)
      (fun x hx ↦ (hqconc x hx).dual)
      hX_conv
      (fun y hy ↦ hlsc y hy)
      (fun y hy ↦ (hqconv y hy).dual)
  have h := congrArg OrderDual.ofDual hdual
  simp only [ofDual_iSup, ofDual_iInf, OrderDual.ofDual_toDual] at h
  exact h

/-- **Outer-supremum attainment in noncompact--compact Sion minimax (complete dense linear order)**:
under the hypotheses of `iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_complete`, there exists
$y^* \in Y$ attaining the common minimax value:
$\inf_{x \in X} L(x, y^*) = \inf_{x \in X} \sup_{y \in Y} L(x, y)$. -/
theorem exists_iInf_eq_iInf_iSup_of_quasiconvexOn_complete
    {X : Set E} {Y : Set F} {L : E → F → β}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y)) :
    ∃ yStar ∈ Y, (⨅ x ∈ X, L x yStar) = ⨅ x ∈ X, ⨆ y ∈ Y, L x y := by
  have husc_inf : UpperSemicontinuousOn (fun y ↦ ⨅ x ∈ X, L x y) Y :=
    upperSemicontinuousOn_biInf fun x hx ↦ husc x hx
  obtain ⟨yStar, hyStar, hmax⟩ := husc_inf.exists_isMaxOn hY_ne hY_comp
  refine ⟨yStar, hyStar, ?_⟩
  rw [← iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_complete
    hY_ne hY_conv hY_comp hlsc hqconv husc hqconc]
  exact le_antisymm (le_iSup₂_of_le yStar hyStar le_rfl) (iSup₂_le fun y hy ↦ hmax hy)

end CompleteOrderSion

/-! ### `EReal`-valued Sion minimax theorem and attainment for real kernels -/

section RealKernelEReal

private lemma lowerSemicontinuousOn_ereal_coe
    {E : Type*} [TopologicalSpace E] {X : Set E} {g : E → ℝ}
    (hg : LowerSemicontinuousOn g X) :
    LowerSemicontinuousOn (fun x ↦ (g x : EReal)) X :=
  continuous_coe_real_ereal.comp_lowerSemicontinuousOn hg EReal.coe_strictMono.monotone

private lemma upperSemicontinuousOn_ereal_coe
    {F : Type*} [TopologicalSpace F] {Y : Set F} {g : F → ℝ}
    (hg : UpperSemicontinuousOn g Y) :
    UpperSemicontinuousOn (fun y ↦ (g y : EReal)) Y :=
  continuous_coe_real_ereal.comp_upperSemicontinuousOn hg EReal.coe_strictMono.monotone

variable {E F : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- **Noncompact--compact Sion minimax theorem in `EReal`**: for a real-valued kernel
$L : E \to F \to \mathbb{R}$ on a convex (possibly noncompact) set $X \subseteq E$ and a nonempty
compact convex set $Y \subseteq F$ in real topological vector spaces, if $L(\cdot, y)$ is lower
semicontinuous and quasiconvex on $X$ for every $y \in Y$ and $L(x, \cdot)$ is upper semicontinuous
and quasiconcave on $Y$ for every $x \in X$, then
$\sup_{y \in Y} \inf_{x \in X} L(x, y) = \inf_{x \in X} \sup_{y \in Y} L(x, y)$ in `EReal`. -/
theorem iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
    {X : Set E} {Y : Set F} {L : E → F → ℝ}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y)) :
    (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) = ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal) :=
  iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_complete (β := EReal) hY_ne hY_conv hY_comp
    (fun y hy ↦ lowerSemicontinuousOn_ereal_coe (hlsc y hy))
    (fun y hy ↦ (hqconv y hy).monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)
    (fun x hx ↦ upperSemicontinuousOn_ereal_coe (husc x hx))
    (fun x hx ↦ (hqconc x hx).monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)

/-- **Outer-supremum attainment in `EReal` (compact $Y$, noncompact $X$)**: under the hypotheses of
`iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn`, there exists $y^* \in Y$ such that
$\inf_{x \in X} L(x, y^*) = \inf_{x \in X} \sup_{y \in Y} L(x, y)$ in `EReal`. -/
theorem exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
    {X : Set E} {Y : Set F} {L : E → F → ℝ}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y)) :
    ∃ yStar ∈ Y, (⨅ x ∈ X, (L x yStar : EReal)) = ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal) :=
  exists_iInf_eq_iInf_iSup_of_quasiconvexOn_complete (β := EReal) hY_ne hY_conv hY_comp
    (fun y hy ↦ lowerSemicontinuousOn_ereal_coe (hlsc y hy))
    (fun y hy ↦ (hqconv y hy).monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)
    (fun x hx ↦ upperSemicontinuousOn_ereal_coe (husc x hx))
    (fun x hx ↦ (hqconc x hx).monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)

/-- **Outer-infimum attainment in `EReal` (compact $X$, noncompact $Y$)**: symmetrically, when
$X \subseteq E$ is nonempty, compact, and convex and $Y \subseteq F$ is convex (possibly
noncompact), there exists $x^* \in X$ such that
$\sup_{y \in Y} L(x^*, y) = \sup_{y \in Y} \inf_{x \in X} L(x, y)$ in `EReal`. -/
theorem exists_iSup_eq_iSup_iInf_of_quasiconvexOn_quasiconcaveOn
    {X : Set E} {Y : Set F} {L : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_comp : IsCompact X)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y)) :
    ∃ xStar ∈ X, (⨆ y ∈ Y, (L xStar y : EReal)) = ⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal) := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hY_conv : Convex ℝ Y := (hqconc x₀ hx₀).convex
  have hlsc_sup : LowerSemicontinuousOn (fun x ↦ ⨆ y ∈ Y, (L x y : EReal)) X :=
    lowerSemicontinuousOn_biSup fun y hy ↦ lowerSemicontinuousOn_ereal_coe (hlsc y hy)
  obtain ⟨xStar, hxStar, hmin⟩ := hlsc_sup.exists_isMinOn ⟨x₀, hx₀⟩ hX_comp
  refine ⟨xStar, hxStar, ?_⟩
  have hminimax :=
    Sion.minimax' (X := X) (Y := Y) (f := fun x y ↦ (L x y : EReal))
      ⟨x₀, hx₀⟩ hX_conv hX_comp
      (fun y hy ↦ lowerSemicontinuousOn_ereal_coe (hlsc y hy))
      (fun y hy ↦ (hqconv y hy).monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)
      hY_conv
      (fun x hx ↦ upperSemicontinuousOn_ereal_coe (husc x hx))
      (fun x hx ↦ (hqconc x hx).monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone)
  rw [← hminimax]
  exact le_antisymm (le_iInf₂ fun x hx ↦ hmin hx) (iInf₂_le xStar hxStar)

/-! ### Minimax threshold extraction and quantifier-swap equivalences -/

/-- **Non-strict threshold extraction**: if a real level $c$ does not exceed the minimax value
$\inf_{x \in X} \sup_{y \in Y} L(x, y)$ in `EReal`, then there exists a uniform $y^* \in Y$
satisfying $c \le L(x, y^*)$ for all $x \in X$. -/
theorem exists_forall_le_of_le_iInf_iSup
    {X : Set E} {Y : Set F} {L : E → F → ℝ} {c : ℝ}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y))
    (hc : (c : EReal) ≤ ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) :
    ∃ yStar ∈ Y, ∀ x ∈ X, c ≤ L x yStar := by
  obtain ⟨yStar, hyStar, hval⟩ :=
    exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
      hY_ne hY_conv hY_comp hlsc hqconv husc hqconc
  refine ⟨yStar, hyStar, fun x hx ↦ ?_⟩
  have hle : (c : EReal) ≤ (L x yStar : EReal) :=
    hc.trans (hval.symm.le.trans (iInf₂_le x hx))
  exact EReal.coe_le_coe_iff.mp hle

/-- **Strict threshold extraction**: if a real level $c$ is strictly below the minimax value
$\inf_{x \in X} \sup_{y \in Y} L(x, y)$ in `EReal`, then there exists a uniform $y^* \in Y$
satisfying $c < L(x, y^*)$ for all $x \in X$. -/
theorem exists_forall_lt_of_lt_iInf_iSup
    {X : Set E} {Y : Set F} {L : E → F → ℝ} {c : ℝ}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y))
    (hc : (c : EReal) < ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) :
    ∃ yStar ∈ Y, ∀ x ∈ X, c < L x yStar := by
  obtain ⟨yStar, hyStar, hval⟩ :=
    exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
      hY_ne hY_conv hY_comp hlsc hqconv husc hqconc
  refine ⟨yStar, hyStar, fun x hx ↦ ?_⟩
  have hlt : (c : EReal) < (L x yStar : EReal) :=
    hc.trans_le (hval.symm.le.trans (iInf₂_le x hx))
  exact EReal.coe_lt_coe_iff.mp hlt

/-- **Minimax quantifier-swap equivalence (quasiconvex--quasiconcave)**: for any real threshold
$c$, a convex (possibly noncompact) set $X \subseteq E$, and a nonempty compact convex set
$Y \subseteq F$, there exists a uniform $y \in Y$ with $c \le L(x, y)$ for all $x \in X$ if and
only if for every $x \in X$ there exists $y \in Y$ with $c \le L(x, y)$. -/
theorem forall_exists_le_iff_exists_forall_le_of_quasiconvexOn
    {X : Set E} {Y : Set F} {L : E → F → ℝ} {c : ℝ}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y)) :
    (∀ x ∈ X, ∃ y ∈ Y, c ≤ L x y) ↔ (∃ y ∈ Y, ∀ x ∈ X, c ≤ L x y) := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy, h⟩ x hx ↦ ⟨y, hy, h x hx⟩⟩
  refine exists_forall_le_of_le_iInf_iSup hY_ne hY_conv hY_comp hlsc hqconv husc hqconc ?_
  refine le_iInf₂ fun x hx ↦ ?_
  obtain ⟨y, hy, hcy⟩ := h x hx
  exact le_iSup₂_of_le y hy (EReal.coe_le_coe_iff.mpr hcy)

/-! ### Convex--concave continuous specializations -/

/-- **Convex--concave noncompact--compact Sion minimax equality in `EReal`**: specialization of
`iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn` when $L(\cdot, y)$ is continuous and
convex on $X$ and $L(x, \cdot)$ is continuous and concave on $Y$. -/
theorem iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    {X : Set E} {Y : Set F} {L : E → F → ℝ}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ L x y) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ L x y))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ L x y) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ L x y)) :
    (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) = ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal) :=
  iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn hY_ne hY_conv hY_comp
    (fun y hy ↦ (hcont_x y hy).lowerSemicontinuousOn)
    (fun y hy ↦ (hconv y hy).quasiconvexOn)
    (fun x hx ↦ (hcont_y x hx).upperSemicontinuousOn)
    (fun x hx ↦ (hconc x hx).quasiconcaveOn)

/-- **Convex--concave outer-supremum attainment in `EReal`**: specialization of
`exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn` for separately continuous
convex--concave kernels. -/
theorem exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    {X : Set E} {Y : Set F} {L : E → F → ℝ}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ L x y) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ L x y))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ L x y) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ L x y)) :
    ∃ yStar ∈ Y, (⨅ x ∈ X, (L x yStar : EReal)) = ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal) :=
  exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn hY_ne hY_conv hY_comp
    (fun y hy ↦ (hcont_x y hy).lowerSemicontinuousOn)
    (fun y hy ↦ (hconv y hy).quasiconvexOn)
    (fun x hx ↦ (hcont_y x hx).upperSemicontinuousOn)
    (fun x hx ↦ (hconc x hx).quasiconcaveOn)

/-- **Minimax quantifier-swap equivalence (convex--concave)**: for separately continuous
convex--concave kernels $L : E \to F \to \mathbb{R}$ on a convex (possibly noncompact) set $X$
and a nonempty compact convex set $Y$,
$(\forall x \in X,\, \exists y \in Y,\, c \le L(x, y)) \iff
(\exists y \in Y,\, \forall x \in X,\, c \le L(x, y))$. -/
theorem forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
    {X : Set E} {Y : Set F} {L : E → F → ℝ} {c : ℝ}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ L x y) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ L x y))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ L x y) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ L x y)) :
    (∀ x ∈ X, ∃ y ∈ Y, c ≤ L x y) ↔ (∃ y ∈ Y, ∀ x ∈ X, c ≤ L x y) :=
  forall_exists_le_iff_exists_forall_le_of_quasiconvexOn hY_ne hY_conv hY_comp
    (fun y hy ↦ (hcont_x y hy).lowerSemicontinuousOn)
    (fun y hy ↦ (hconv y hy).quasiconvexOn)
    (fun x hx ↦ (hcont_y x hx).upperSemicontinuousOn)
    (fun x hx ↦ (hconc x hx).quasiconcaveOn)

/-! ### Guarded real-valued minimax equality and attainment -/

private lemma ereal_coe_sInf_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (g '' s)) :
    ((sInf (g '' s) : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) := by
  apply le_antisymm
  · refine le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)
  · obtain ⟨x₀, hx₀⟩ := hs
    have htop : (⨅ x ∈ s, (g x : EReal)) ≠ ⊤ :=
      (lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)).ne
    obtain ⟨b, hb⟩ := hbdd
    have hbot : (⨅ x ∈ s, (g x : EReal)) ≠ ⊥ := by
      have hge : (b : EReal) ≤ ⨅ x ∈ s, (g x : EReal) :=
        le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hb ⟨x, hx, rfl⟩)
      exact (lt_of_lt_of_le (EReal.bot_lt_coe b) hge).ne'
    have hm : (((⨅ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hm]
    refine EReal.coe_le_coe_iff.mpr (le_csInf (Set.Nonempty.image g ⟨x₀, hx₀⟩) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hm.trans_le (iInf₂_le x hx))

private lemma ereal_coe_sSup_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    ((sSup (g '' s) : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) := by
  apply le_antisymm
  · obtain ⟨x₀, hx₀⟩ := hs
    have hbot : (⨆ x ∈ s, (g x : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le x₀ hx₀ le_rfl)).ne'
    obtain ⟨B, hB⟩ := hbdd
    have htop : (⨆ x ∈ s, (g x : EReal)) ≠ ⊤ := by
      have hle : (⨆ x ∈ s, (g x : EReal)) ≤ (B : EReal) :=
        iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩)
      exact (lt_of_le_of_lt hle (EReal.coe_lt_top B)).ne
    have hM : (((⨆ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hM]
    refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.Nonempty.image g ⟨x₀, hx₀⟩) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans_eq hM.symm)
  · refine iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- **Guarded real-valued noncompact--compact minimax equality and attainment**: on a nonempty
convex (possibly noncompact) set $X \subseteq E$ and a nonempty compact convex set $Y \subseteq F$,
if every column slice $x \mapsto L(x, y)$ ($y \in Y$) is bounded below, lower semicontinuous, and
quasiconvex on $X$ and every row slice $y \mapsto L(x, y)$ ($x \in X$) is upper semicontinuous and
quasiconcave on $Y$, then the real maximin and minimax values coincide and some $y^* \in Y$ attains
the common value. -/
theorem exists_sInf_eq_minimaxValue_of_quasiconvexOn
    {X : Set E} {Y : Set F} {L : E → F → ℝ}
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ L x y) '' X))
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y)) :
    ∃ yStar ∈ Y,
      sInf ((fun x ↦ L x yStar) '' X) = GameTheory.minimaxValue X Y L ∧
        GameTheory.maximinValue X Y L = GameTheory.minimaxValue X Y L := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hY_conv : Convex ℝ Y := (hqconc x₀ hx₀).convex
  have hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ L x y) '' Y) :=
    fun x hx ↦ (husc x hx).bddAbove_of_isCompact hY_comp
  have houter_bdd_below :
      BddBelow ((fun x ↦ sSup ((fun y ↦ L x y) '' Y)) '' X) := by
    refine ⟨sInf ((fun x ↦ L x y₀) '' X), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le (hbdd_below y₀ hy₀) ⟨x, hx, rfl⟩).trans
      (le_csSup (hbdd_above x hx) ⟨y₀, hy₀, rfl⟩)
  have houter_bdd_above :
      BddAbove ((fun y ↦ sInf ((fun x ↦ L x y) '' X)) '' Y) := by
    refine ⟨sSup ((fun y ↦ L x₀ y) '' Y), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (csInf_le (hbdd_below y hy) ⟨x₀, hx₀, rfl⟩).trans
      (le_csSup (hbdd_above x₀ hx₀) ⟨y, hy, rfl⟩)
  have hminimax_coe :
      ((GameTheory.minimaxValue X Y L : ℝ) : EReal) =
        ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal) := by
    rw [GameTheory.minimaxValue_def, ereal_coe_sInf_image ⟨x₀, hx₀⟩ houter_bdd_below]
    refine iInf_congr fun x ↦ iInf_congr fun hx ↦ ?_
    exact ereal_coe_sSup_image ⟨y₀, hy₀⟩ (hbdd_above x hx)
  have hmaximin_coe :
      ((GameTheory.maximinValue X Y L : ℝ) : EReal) =
        ⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal) := by
    rw [GameTheory.maximinValue_def, ereal_coe_sSup_image ⟨y₀, hy₀⟩ houter_bdd_above]
    refine iSup_congr fun y ↦ iSup_congr fun hy ↦ ?_
    exact ereal_coe_sInf_image ⟨x₀, hx₀⟩ (hbdd_below y hy)
  obtain ⟨yStar, hyStar, hyStar_eq⟩ :=
    exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
      ⟨y₀, hy₀⟩ hY_conv hY_comp hlsc hqconv husc hqconc
  have hEq_ereal :
      ((GameTheory.maximinValue X Y L : ℝ) : EReal) =
        ((GameTheory.minimaxValue X Y L : ℝ) : EReal) := by
    rw [hmaximin_coe, hminimax_coe]
    exact iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
      ⟨y₀, hy₀⟩ hY_conv hY_comp hlsc hqconv husc hqconc
  have hyStar_real :
      ((sInf ((fun x ↦ L x yStar) '' X) : ℝ) : EReal) =
        ((GameTheory.minimaxValue X Y L : ℝ) : EReal) := by
    rw [ereal_coe_sInf_image ⟨x₀, hx₀⟩ (hbdd_below yStar hyStar), hminimax_coe]
    exact hyStar_eq
  exact ⟨yStar, hyStar, EReal.coe_eq_coe_iff.mp hyStar_real, EReal.coe_eq_coe_iff.mp hEq_ereal⟩

/-- **Guarded real-valued noncompact--compact Sion minimax equality**: under the hypotheses of
`exists_sInf_eq_minimaxValue_of_quasiconvexOn`, the real maximin and minimax values agree:
`GameTheory.maximinValue X Y L = GameTheory.minimaxValue X Y L`. -/
theorem maximinValue_eq_minimaxValue_of_quasiconvexOn
    {X : Set E} {Y : Set F} {L : E → F → ℝ}
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ L x y) '' X))
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y)) :
    GameTheory.maximinValue X Y L = GameTheory.minimaxValue X Y L :=
  (exists_sInf_eq_minimaxValue_of_quasiconvexOn
    hX_ne hY_ne hY_comp hbdd_below hlsc hqconv husc hqconc).choose_spec.2.2

/-- **Guarded real-valued convex--concave noncompact--compact Sion minimax equality**:
specialization of `maximinValue_eq_minimaxValue_of_quasiconvexOn` for separately continuous
convex--concave kernels. -/
theorem maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    {X : Set E} {Y : Set F} {L : E → F → ℝ}
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ L x y) '' X))
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ L x y) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ L x y))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ L x y) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ L x y)) :
    GameTheory.maximinValue X Y L = GameTheory.minimaxValue X Y L :=
  maximinValue_eq_minimaxValue_of_quasiconvexOn hX_ne hY_ne hY_comp hbdd_below
    (fun y hy ↦ (hcont_x y hy).lowerSemicontinuousOn)
    (fun y hy ↦ (hconv y hy).quasiconvexOn)
    (fun x hx ↦ (hcont_y x hx).upperSemicontinuousOn)
    (fun x hx ↦ (hconc x hx).quasiconcaveOn)

end RealKernelEReal

/-! ### Non-vacuity witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- **Noncompact--compact positive minimax witness (real and `EReal`)**: on the noncompact convex
ray $X = [0, \infty)$ and compact convex interval $Y = [0, 1]$, the bilinear kernel $L(x, y) = x y$
has common maximin and minimax value $0$ in both `ℝ` and `EReal`. -/
theorem sion_noncompact_product_witness :
    ¬ IsCompact (Set.Ici (0 : ℝ)) ∧
      GameTheory.maximinValue (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1) (· * ·) = 0 ∧
      GameTheory.minimaxValue (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1) (· * ·) = 0 ∧
      (⨆ y ∈ Set.Icc (0 : ℝ) 1, ⨅ x ∈ Set.Ici (0 : ℝ), ((x * y : ℝ) : EReal)) = 0 ∧
      (⨅ x ∈ Set.Ici (0 : ℝ), ⨆ y ∈ Set.Icc (0 : ℝ) 1, ((x * y : ℝ) : EReal)) = 0 := by
  have hnc : ¬ IsCompact (Set.Ici (0 : ℝ)) := by
    intro hcomp
    obtain ⟨C, hC⟩ := hcomp.bddAbove
    have hmem : max C 0 + 1 ∈ Set.Ici (0 : ℝ) := by
      simp only [Set.mem_Ici]
      linarith [le_max_right C 0]
    linarith [hC hmem, le_max_left C 0]
  have hY_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hX_ne : (Set.Ici (0 : ℝ)).Nonempty := ⟨0, le_rfl⟩
  have hbdd_below : ∀ y ∈ Set.Icc (0 : ℝ) 1, BddBelow ((fun x ↦ x * y) '' Set.Ici (0 : ℝ)) := by
    intro y hy
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mul_nonneg hx hy.1
  have hconv : ∀ y ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ x * y) := by
    intro y _
    exact ((LinearMap.mul ℝ ℝ).flip y).convexOn (convex_Ici 0)
  have hconc : ∀ x ∈ Set.Ici (0 : ℝ), ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun y ↦ x * y) := by
    intro x _
    exact (LinearMap.mul ℝ ℝ x).concaveOn (convex_Icc 0 1)
  have hminimax_real :
      GameTheory.minimaxValue (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1) (· * ·) = 0 := by
    rw [GameTheory.minimaxValue_def]
    have hsup : ∀ x ∈ Set.Ici (0 : ℝ), sSup ((fun y ↦ x * y) '' Set.Icc (0 : ℝ) 1) = x := by
      intro x hx
      refine le_antisymm ?_ ?_
      · refine csSup_le (hY_ne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        exact mul_le_of_le_one_right hx hy.2
      · refine le_csSup ⟨x, by rintro _ ⟨y, hy, rfl⟩; exact mul_le_of_le_one_right hx hy.2⟩
          ⟨1, ⟨by norm_num, le_rfl⟩, mul_one x⟩
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨0, le_rfl, hsup 0 le_rfl⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hsup x hx]
      exact hx
    · refine le_csInf (hX_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hsup x hx]
      exact hx
  have hmaximin_eq :
      GameTheory.maximinValue (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1) (· * ·) =
        GameTheory.minimaxValue (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1) (· * ·) :=
    maximinValue_eq_minimaxValue_of_convexOn_concaveOn hX_ne hY_ne isCompact_Icc hbdd_below
      (fun y _ ↦ (continuous_id.mul continuous_const).continuousOn) hconv
      (fun x _ ↦ (continuous_const.mul continuous_id).continuousOn) hconc
  have hinf_sup_ereal :
      (⨅ x ∈ Set.Ici (0 : ℝ), ⨆ y ∈ Set.Icc (0 : ℝ) 1, ((x * y : ℝ) : EReal)) = 0 := by
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le (0 : ℝ) le_rfl ?_
      refine iSup₂_le fun y _ ↦ ?_
      simp
    · refine le_iInf₂ fun x _ ↦ le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, by norm_num⟩ ?_
      simp
  have hsup_inf_ereal :
      (⨆ y ∈ Set.Icc (0 : ℝ) 1, ⨅ x ∈ Set.Ici (0 : ℝ), ((x * y : ℝ) : EReal)) = 0 := by
    have hEq := iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn hY_ne (convex_Icc 0 1) isCompact_Icc
      (fun y _ ↦ (continuous_id.mul continuous_const).continuousOn) hconv
      (fun x _ ↦ (continuous_const.mul continuous_id).continuousOn) hconc
    exact hEq.trans hinf_sup_ereal
  exact ⟨hnc, hmaximin_eq.trans hminimax_real, hminimax_real, hsup_inf_ereal, hinf_sup_ereal⟩

/-- **Noncompact--compact minimax without saddle points and strict-threshold sharpness**: for
$L(x, y) = y - x y^2$ on noncompact $X = [0, \infty)$ and compact $Y = [0, 1]$, $L$ is separately
continuous and convex--concave, minimax equality holds in `EReal` with common value $0$ attained
at $y^* = 0$, yet no saddle point exists on $X \times Y$ and the strict threshold condition
$\forall x \in X,\, \exists y \in Y,\, 0 < L(x, y)$ does not imply a uniform $y \in Y$ with
$0 < L(x, y)$ for all $x \in X$. -/
theorem sion_noncompact_no_saddle_witness :
    let X : Set ℝ := Set.Ici 0
    let Y : Set ℝ := Set.Icc 0 1
    let L : ℝ → ℝ → ℝ := fun x y ↦ y - x * y ^ 2
    (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) = 0 ∧
      (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) = 0 ∧
      (¬ ∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y L a b) ∧
      (∀ x ∈ X, ∃ y ∈ Y, 0 < L x y) ∧
      (¬ ∃ y ∈ Y, ∀ x ∈ X, 0 < L x y) := by
  intro X Y L
  have hY_ne : Y.Nonempty := ⟨0, ⟨le_rfl, by norm_num⟩⟩
  have hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ L x y) := by
    intro y _
    have haff : (fun x : ℝ ↦ L x y) = fun x ↦ (-(y ^ 2) * x) + y := by
      ext x; simp [L]; ring
    rw [haff]
    exact ((LinearMap.mul ℝ ℝ (-(y ^ 2))).convexOn (convex_Ici 0)).add
      (convexOn_const y (convex_Ici 0))
  have hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ L x y) := by
    intro x hx
    have hsq : ConvexOn ℝ Y (fun y : ℝ ↦ x * y ^ 2) :=
      (convexOn_pow 2).subset (fun _ hy ↦ (mem_Icc.mp hy).1) (convex_Icc 0 1) |>.smul
        (mem_Ici.mp hx)
    have hlin : ConcaveOn ℝ Y (fun y : ℝ ↦ y) := LinearMap.id.concaveOn (convex_Icc 0 1)
    have hneg : ConcaveOn ℝ Y (fun y : ℝ ↦ y + -(x * y ^ 2)) := hlin.add hsq.neg
    have heq : (fun y ↦ L x y) = fun y ↦ y + -(x * y ^ 2) := by
      ext y; simp [L, sub_eq_add_neg]
    rwa [heq]
  have hstrict_ex : ∀ x ∈ X, ∃ y ∈ Y, 0 < L x y := by
    intro x hx
    have hpos : 0 < 2 * (x + 1) := by linarith [mem_Ici.mp hx]
    have hge : 1 ≤ 2 * (x + 1) := by linarith [mem_Ici.mp hx]
    refine ⟨(2 * (x + 1))⁻¹, ⟨inv_nonneg.mpr hpos.le, inv_le_one_of_one_le₀ hge⟩, ?_⟩
    dsimp only [L]
    rw [inv_pow, sub_pos]
    have hlt : x < 2 * (x + 1) := by linarith [mem_Ici.mp hx]
    calc x * ((2 * (x + 1)) ^ 2)⁻¹
        = x / ((2 * (x + 1)) * (2 * (x + 1))) := by rw [div_eq_mul_inv, sq]
      _ < (2 * (x + 1)) / ((2 * (x + 1)) * (2 * (x + 1))) :=
          div_lt_div_of_pos_right hlt (by positivity)
      _ = (2 * (x + 1))⁻¹ := by field_simp
  have hnot_strict_unif : ¬ ∃ y ∈ Y, ∀ x ∈ X, 0 < L x y := by
    rintro ⟨y, hy, hall⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hypos
    · have := hall 0 le_rfl
      simp [L] at this
    · have hxmem : y⁻¹ ∈ X := inv_nonneg.mpr hy.1
      have hlt := hall y⁻¹ hxmem
      dsimp only [L] at hlt
      have hzero : y - y⁻¹ * y ^ 2 = 0 := by
        have hne : y ≠ 0 := hypos.ne'
        field_simp
        ring
      linarith
  have hsup_inf_le : (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) ≤ 0 := by
    refine iSup₂_le fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.1 with rfl | hypos
    · refine iInf₂_le_of_le (0 : ℝ) le_rfl ?_
      simp [L]
    · refine iInf₂_le_of_le y⁻¹ (inv_nonneg.mpr hy.1) ?_
      have hne : y ≠ 0 := hypos.ne'
      have hzero : L y⁻¹ y = 0 := by dsimp only [L]; field_simp; ring
      rw [hzero]
      exact le_rfl
  have hsup_inf_ge : (0 : EReal) ≤ ⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal) := by
    refine le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, by norm_num⟩ ?_
    refine le_iInf₂ fun x _ ↦ ?_
    simp [L]
  have hsup_inf : (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) = 0 := le_antisymm hsup_inf_le hsup_inf_ge
  have hinf_sup : (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) = 0 := by
    have hEq := iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn hY_ne (convex_Icc 0 1) isCompact_Icc
      (fun y _ ↦ (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn) hconv
      (fun x _ ↦ (continuous_id.sub (continuous_const.mul (continuous_pow 2))).continuousOn) hconc
    exact hEq.symm.trans hsup_inf
  have hno_saddle : ¬ ∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y L a b := by
    rintro ⟨a, ha, b, hb, hsaddle⟩
    obtain ⟨y, hy, hpos⟩ := hstrict_ex a ha
    have hle_b : ∀ x ∈ X, 0 < L x b := fun x hx ↦ hpos.trans_le (hsaddle x hx y hy)
    exact hnot_strict_unif ⟨b, hb, hle_b⟩
  exact ⟨hsup_inf, hinf_sup, hno_saddle, hstrict_ex, hnot_strict_unif⟩

/-- **Sharpness counterexample (dropping compactness of both domains)**: on the noncompact convex
domains $X = Y = \mathbb{R}$ with affine continuous kernel $L(x, y) = y - x$, minimax equality
fails maximally ($\bot < \top$ in `EReal`) and the threshold quantifier-swap fails at $c = 0$. -/
theorem sion_duality_gap_of_noncompact_both :
    let L : ℝ → ℝ → ℝ := fun x y ↦ y - x
    (⨆ y ∈ (Set.univ : Set ℝ), ⨅ x ∈ (Set.univ : Set ℝ), (L x y : EReal)) <
      (⨅ x ∈ (Set.univ : Set ℝ), ⨆ y ∈ (Set.univ : Set ℝ), (L x y : EReal)) ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∃ y ∈ (Set.univ : Set ℝ), (0 : ℝ) ≤ L x y) ∧
      (¬ ∃ y ∈ (Set.univ : Set ℝ), ∀ x ∈ (Set.univ : Set ℝ), (0 : ℝ) ≤ L x y) := by
  intro L
  have hbot : (⨆ y ∈ (Set.univ : Set ℝ), ⨅ x ∈ (Set.univ : Set ℝ), (L x y : EReal)) = ⊥ := by
    rw [eq_bot_iff]
    refine iSup₂_le fun y _ ↦ ?_
    rw [le_bot_iff, iInf_eq_bot]
    intro b hb
    induction b using EReal.rec with
    | bot => exact absurd hb (lt_irrefl _)
    | coe r =>
      refine ⟨y - r + 1, ?_⟩
      simp only [Set.mem_univ, iInf_pos]
      have hlt : L (y - r + 1) y < r := by dsimp only [L]; linarith
      exact EReal.coe_lt_coe_iff.mpr hlt
    | top =>
      refine ⟨y + 1, ?_⟩
      simp only [Set.mem_univ, iInf_pos]
      exact EReal.coe_lt_top _
  have htop : (⨅ x ∈ (Set.univ : Set ℝ), ⨆ y ∈ (Set.univ : Set ℝ), (L x y : EReal)) = ⊤ := by
    rw [eq_top_iff]
    refine le_iInf₂ fun x _ ↦ ?_
    rw [top_le_iff, iSup_eq_top]
    intro b hb
    induction b using EReal.rec with
    | bot =>
      refine ⟨x, ?_⟩
      simp only [Set.mem_univ, iSup_pos]
      exact EReal.bot_lt_coe _
    | coe r =>
      refine ⟨x + r + 1, ?_⟩
      simp only [Set.mem_univ, iSup_pos]
      have hlt : r < L x (x + r + 1) := by dsimp only [L]; linarith
      exact EReal.coe_lt_coe_iff.mpr hlt
    | top => exact absurd hb (lt_irrefl _)
  refine ⟨by rw [hbot, htop]; exact bot_lt_top,
    fun x _ ↦ ⟨x, Set.mem_univ _, by simp [L]⟩, ?_⟩
  rintro ⟨y, -, hy⟩
  have hle := hy (y + 1) (Set.mem_univ _)
  dsimp only [L] at hle
  linarith

/-- **Sharpness counterexample (dropping convexity)**: on the compact nonconvex set
$X = \{-1, 1\}$ and the compact convex set $Y = [-1, 1]$ with continuous bilinear kernel
$L(x, y) = x y$, there is a strict minimax duality gap ($0 < 1$ in `EReal`) and the threshold
quantifier-swap fails at $c = 1$. -/
theorem sion_duality_gap_of_nonconvex :
    let X : Set ℝ := {-1, 1}
    let Y : Set ℝ := Set.Icc (-1) 1
    let L : ℝ → ℝ → ℝ := fun x y ↦ x * y
    (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) = 0 ∧
      (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) = 1 ∧
      (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) < (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) ∧
      (∀ x ∈ X, ∃ y ∈ Y, (1 : ℝ) ≤ L x y) ∧
      (¬ ∃ y ∈ Y, ∀ x ∈ X, (1 : ℝ) ≤ L x y) := by
  intro X Y L
  have hsup_inf : (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) = 0 := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun y _ ↦ ?_
      by_cases hy : 0 ≤ y
      · refine iInf₂_le_of_le (-1 : ℝ) (by simp [X]) ?_
        have hle : (-1 : ℝ) * y ≤ 0 := by linarith
        exact_mod_cast hle
      · refine iInf₂_le_of_le (1 : ℝ) (by simp [X]) ?_
        have hle : (1 : ℝ) * y ≤ 0 := by linarith
        exact_mod_cast hle
    · refine le_iSup₂_of_le (0 : ℝ) ⟨by norm_num, by norm_num⟩ ?_
      refine le_iInf₂ fun x _ ↦ ?_
      simp [L]
  have hinf_sup : (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) = 1 := by
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le (1 : ℝ) (by simp [X]) ?_
      refine iSup₂_le fun y hy ↦ ?_
      have hle : (1 : ℝ) * y ≤ 1 := by linarith [hy.2]
      exact_mod_cast hle
    · refine le_iInf₂ fun x hx ↦ ?_
      rcases hx with rfl | rfl
      · refine le_iSup₂_of_le (-1 : ℝ) ⟨le_rfl, by norm_num⟩ ?_
        simp [L]
      · refine le_iSup₂_of_le (1 : ℝ) ⟨by norm_num, le_rfl⟩ ?_
        simp [L]
  have hgap : (⨆ y ∈ Y, ⨅ x ∈ X, (L x y : EReal)) < ⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal) := by
    rw [hsup_inf, hinf_sup]
    exact zero_lt_one
  have hex : ∀ x ∈ X, ∃ y ∈ Y, (1 : ℝ) ≤ L x y := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by norm_num [L]⟩
    · exact ⟨1, ⟨by norm_num, le_rfl⟩, by norm_num [L]⟩
  have hnot_unif : ¬ ∃ y ∈ Y, ∀ x ∈ X, (1 : ℝ) ≤ L x y := by
    rintro ⟨y, -, hy⟩
    have h1 := hy (-1) (by simp [X])
    have h2 := hy 1 (by simp [X])
    dsimp only [L] at h1 h2
    linarith
  exact ⟨hsup_inf, hinf_sup, hgap, hex, hnot_unif⟩

end Witnesses

end Optimization
