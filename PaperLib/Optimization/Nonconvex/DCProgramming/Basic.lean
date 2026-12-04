/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Foundations of DC Programming on Real Hilbert Spaces

Basic definitions, optimality conditions, Toland duality, and non-degeneracy witnesses for
difference-of-convex (DC) optimization problems $\inf_{x \in H} (g(x) \mathbin{\dot{-}} h(x))$
on real inner product and Hilbert spaces.

In `namespace PaperLib.Optimization`:

## Main definitions

- `PaperLib.Optimization.erealDcObj`: domain-guarded DC objective $(g \mathbin{\dot{-}} h)(x)$.
- `PaperLib.Optimization.DCProgram`: DC program carrier with convex real epigraphs and lower
  finiteness, with `PaperLib.Optimization.DCProgram.obj`, `PaperLib.Optimization.DCProgram.dom`, and
  `PaperLib.Optimization.DCProgram.ofReal`.
- `PaperLib.Optimization.IsDCMinimizer`, `PaperLib.Optimization.IsDCCritical`,
  `PaperLib.Optimization.IsDCStationary`: optimality, criticality, and stationarity predicates.

## Main results

- **Domain-guarded DC objective**: `PaperLib.Optimization.erealDcObj_def`,
  `PaperLib.Optimization.erealDcObj_top_left`, `PaperLib.Optimization.erealDcObj_of_ne_top`,
  `PaperLib.Optimization.erealDcObj_coe_left`, `PaperLib.Optimization.erealDcObj_coe_right`,
  `PaperLib.Optimization.erealDcObj_coe_coe`, `PaperLib.Optimization.erealDcObj_ne_bot_of_ne_top`.
- **DC program API**: `PaperLib.Optimization.DCProgram.obj_apply`,
  `PaperLib.Optimization.DCProgram.convex_dom`,
  `PaperLib.Optimization.DCProgram.dom_g_subset_dom_h_of_iInf_ne_bot`.
- **Optimality, criticality, and stationarity**:
  `PaperLib.Optimization.IsDCStationary.isDCCritical`,
  `PaperLib.Optimization.subdifferential_innerₗ_eq_singleton_of_hasGradientAt`,
  `PaperLib.Optimization.isDCCritical_iff_grad_mem_subdifferential`,
  `PaperLib.Optimization.isDCStationary_iff_subdifferential_eq_singleton`,
  `PaperLib.Optimization.IsDCMinimizer.subset_subdifferential`,
  `PaperLib.Optimization.IsDCMinimizer.isDCStationary`,
  `PaperLib.Optimization.IsDCMinimizer.subdifferential_eq_singleton_of_hasGradientAt`.
- **Fenchel–Rockafellar & Toland characterizations**:
  `PaperLib.Optimization.mem_subdifferential_iff_isMinOn_sub`,
  `PaperLib.Optimization.mem_subdifferential_innerₗ_iff_isMinOn_sub`,
  `PaperLib.Optimization.InGamma0.mem_subdifferential_fenchelConjugate_innerₗ_iff_isMinOn`,
  `PaperLib.Optimization.mem_subdifferential_fenchelConjugate_innerₗ_iff_isMinOn`,
  `PaperLib.Optimization.InGamma0.mem_subdifferential_innerₗ_iff_isMinOn_fenchelConjugate`,
  `PaperLib.Optimization.mem_subdifferential_innerₗ_iff_isMinOn_fenchelConjugate`,
  `PaperLib.Optimization.toland_duality`, `PaperLib.Optimization.IsDCMinimizer.dual_isDCMinimizer`.
- **Separation theorems**: `PaperLib.Optimization.exists_isDCStationary_not_isDCMinimizer`,
  `PaperLib.Optimization.exists_isDCMinimizer_not_isDCStationary`.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017. DOI: 10.1007/978-3-319-48311-5.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998.
  DOI: 10.1007/978-3-642-02431-3.
- H. A. Le Thi and T. Pham Dinh, "DC programming and DCA: thirty years of developments",
  *Mathematical Programming* 169 (2018), 5–68. DOI: 10.1007/s10107-018-1235-y.
- R. T. Rockafellar, "Directionally Lipschitzian functions and subdifferential calculus",
  *Proceedings of the London Mathematical Society* (3) 39 (1979), no. 2, 331–355.
  DOI: 10.1112/plms/s3-39.2.331.
-/

public section

open Filter Metric Set Topology
open PaperLib.Optimization.FirstOrder
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsProperPotential erealDomSub erealDomSub_def
  erealDomSub_of_ne_top erealDomSub_top_left)
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Private `EReal` and Subdifferential Helpers -/

private lemma ne_bot_and_ne_top_of_sub_ne_bot {u v : EReal} (h : u - v ≠ ⊥) :
    u ≠ ⊥ ∧ v ≠ ⊤ := by
  refine ⟨fun hu ↦ h ?_, fun hv ↦ h ?_⟩
  · subst hu; simp [sub_eq_add_neg]
  · subst hv; simp [sub_eq_add_neg]

private lemma toReal_sub_toReal_eq {u v : EReal} (hub : u ≠ ⊥) (hut : u ≠ ⊤)
    (hvb : v ≠ ⊥) (hvt : v ≠ ⊤) : u - v = (((u.toReal - v.toReal : ℝ) : EReal)) := by
  conv_lhs => rw [← EReal.coe_toReal hut hub, ← EReal.coe_toReal hvt hvb]
  rw [← EReal.coe_sub]

private lemma coe_sub_iSup_eq_iInf_coe_sub {ι : Type*} (r : ℝ) (f : ι → EReal) :
    (r : EReal) - ⨆ i, f i = ⨅ i, ((r : EReal) - f i) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.sub_le_sub le_rfl (le_iSup f i)) ?_
  by_contra! hlt
  induction hsup : ⨆ i, f i with
  | bot => rw [hsup] at hlt; simp at hlt
  | top =>
    rw [hsup, sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at hlt
    have ⟨s, hs⟩ : ∃ s : ℝ, (s : EReal) ≤ ⨅ i, ((r : EReal) - f i) := by
      induction hinf : ⨅ i, ((r : EReal) - f i) with
      | bot => rw [hinf] at hlt; exact absurd hlt (lt_irrefl _)
      | top => exact ⟨0, le_top⟩
      | coe c => exact ⟨c, le_rfl⟩
    have hle : ⨆ i, f i ≤ ((r - s : ℝ) : EReal) := iSup_le fun i ↦ by
      have hi := hs.trans (iInf_le (fun j ↦ (r : EReal) - f j) i)
      induction hfi : f i with
      | bot => exact bot_le
      | top => rw [hfi] at hi; simp [sub_eq_add_neg] at hi
      | coe t =>
        rw [hfi, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hi
        rw [EReal.coe_le_coe_iff]; linarith
    rw [hsup] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  | coe t =>
    rw [hsup, ← EReal.coe_sub] at hlt
    have ⟨s, hgt, hs⟩ : ∃ s : ℝ, r - t < s ∧ (s : EReal) ≤ ⨅ i, ((r : EReal) - f i) := by
      induction hinf : ⨅ i, ((r : EReal) - f i) with
      | bot => rw [hinf] at hlt; exact absurd hlt not_lt_bot
      | top => exact ⟨r - t + 1, lt_add_one _, le_top⟩
      | coe c =>
        rw [hinf, EReal.coe_lt_coe_iff] at hlt
        exact ⟨c, hlt, le_rfl⟩
    have hle : ⨆ i, f i ≤ ((r - s : ℝ) : EReal) := iSup_le fun i ↦ by
      have hi := hs.trans (iInf_le (fun j ↦ (r : EReal) - f j) i)
      induction hfi : f i with
      | bot => exact bot_le
      | top => rw [hfi] at hi; simp [sub_eq_add_neg] at hi
      | coe u =>
        rw [hfi, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hi
        rw [EReal.coe_le_coe_iff]; linarith
    rw [hsup, EReal.coe_le_coe_iff] at hle
    linarith

/-! ### 1. Domain-Guarded DC Objective -/

section DCObj

/-- Domain-guarded difference-of-convex objective $(g \mathbin{\dot{-}} h)(x)$, equal to $+\infty$
when $g(x) = +\infty$ and to $g(x) - h(x)$ when $g(x) < +\infty$. -/
@[expose] noncomputable def erealDcObj {H : Type*} (g h : H → EReal) (x : H) : EReal :=
  erealDomSub (g x) (h x)

/-- Definitional unfolding of `erealDcObj`. -/
theorem erealDcObj_def {H : Type*} (g h : H → EReal) (x : H) :
    erealDcObj g h x = erealDomSub (g x) (h x) := rfl

/-- When the first component is constantly $+\infty$, `erealDcObj` evaluates to $+\infty$. -/
@[simp, grind =] theorem erealDcObj_top_left {H : Type*} (h : H → EReal) (x : H) :
    erealDcObj (fun _ ↦ ⊤) h x = ⊤ := by
  rw [erealDcObj_def, erealDomSub_top_left]

/-- Wherever $g(x) = +\infty$, the DC objective equals $+\infty$. -/
theorem erealDcObj_eq_top_of_eq_top {H : Type*} {g h : H → EReal} {x : H} (hg : g x = ⊤) :
    erealDcObj g h x = ⊤ := by
  rw [erealDcObj_def, hg, erealDomSub_top_left]

/-- Wherever $g(x) < +\infty$, the DC objective reduces to standard `EReal` subtraction
$g(x) - h(x)$. -/
theorem erealDcObj_of_ne_top {H : Type*} {g h : H → EReal} {x : H} (hg : g x ≠ ⊤) :
    erealDcObj g h x = g x - h x := by
  rw [erealDcObj_def, erealDomSub_of_ne_top hg]

/-- For a real-valued left component $g : H \to \mathbb{R}$, `erealDcObj` equals
$(g(x) : \overline{\mathbb{R}}) - h(x)$. -/
@[simp] theorem erealDcObj_coe_left {H : Type*} (g : H → ℝ) (h : H → EReal) (x : H) :
    erealDcObj (fun z ↦ (g z : EReal)) h x = (g x : EReal) - h x :=
  erealDcObj_of_ne_top (EReal.coe_ne_top (g x))

/-- For a real-valued right component $h : H \to \mathbb{R}$, `erealDcObj` equals
$g(x) - (h(x) : \overline{\mathbb{R}})$, even where $g(x) = +\infty$. -/
@[simp] theorem erealDcObj_coe_right {H : Type*} (g : H → EReal) (h : H → ℝ) (x : H) :
    erealDcObj g (fun z ↦ (h z : EReal)) x = g x - (h x : EReal) := by
  rcases eq_or_ne (g x) ⊤ with hgt | hgt
  · rw [erealDcObj_eq_top_of_eq_top hgt, hgt, sub_eq_add_neg, ← EReal.coe_neg,
      EReal.top_add_coe]
  · exact erealDcObj_of_ne_top hgt

/-- For two real-valued functions, `erealDcObj` coincides with real subtraction coerced to
`EReal`. -/
theorem erealDcObj_coe_coe {H : Type*} (g h : H → ℝ) (x : H) :
    erealDcObj (fun z ↦ (g z : EReal)) (fun z ↦ (h z : EReal)) x = ((g x - h x : ℝ) : EReal) := by
  simp

/-- If $g(x) \neq -\infty$ and $h(x) \neq +\infty$, then $(g \mathbin{\dot{-}} h)(x) \neq -\infty$.
-/
theorem erealDcObj_ne_bot_of_ne_top {H : Type*} {g h : H → EReal} {x : H}
    (hg : g x ≠ ⊥) (hh : h x ≠ ⊤) : erealDcObj g h x ≠ ⊥ := by
  rcases eq_or_ne (g x) ⊤ with hgt | hgt
  · rw [erealDcObj_eq_top_of_eq_top hgt]; exact top_ne_bot
  · rw [erealDcObj_of_ne_top hgt]
    induction hgx : g x with
    | bot => exact absurd hgx hg
    | top => exact absurd hgx hgt
    | coe r =>
      induction hhx : h x with
      | top => exact absurd hhx hh
      | bot => simp [sub_eq_add_neg]
      | coe s => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _

/-- When $h(x) \neq -\infty$, $(g \mathbin{\dot{-}} h)(x) = +\infty$ iff $g(x) = +\infty$. -/
theorem erealDcObj_eq_top_iff {H : Type*} {g h : H → EReal} {x : H} (hh : h x ≠ ⊥) :
    erealDcObj g h x = ⊤ ↔ g x = ⊤ := by
  refine ⟨fun htop ↦ ?_, erealDcObj_eq_top_of_eq_top⟩
  by_contra hg_ne
  rw [erealDcObj_of_ne_top hg_ne] at htop
  induction hgx : g x with
  | top => exact absurd hgx hg_ne
  | bot => rw [hgx] at htop; simp [sub_eq_add_neg] at htop
  | coe r =>
    rw [hgx] at htop
    induction hhx : h x with
    | bot => exact absurd hhx hh
    | top => rw [hhx] at htop; simp [sub_eq_add_neg] at htop
    | coe s => rw [hhx, ← EReal.coe_sub] at htop; exact EReal.coe_ne_top _ htop

/-- When $g(x) < +\infty$ and $(g \mathbin{\dot{-}} h)(x) \neq -\infty$, both $g(x) \neq -\infty$
and $h(x) < +\infty$. -/
theorem ne_bot_and_ne_top_of_erealDcObj_ne_bot {H : Type*} {g h : H → EReal} {x : H}
    (hobj : erealDcObj g h x ≠ ⊥) (hg : g x ≠ ⊤) : g x ≠ ⊥ ∧ h x ≠ ⊤ := by
  rw [erealDcObj_of_ne_top hg] at hobj
  exact ne_bot_and_ne_top_of_sub_ne_bot hobj

end DCObj

/-! ### 2. DC Program Structure and Domain Properties -/

section DCProgramSection

/-- A difference-of-convex (DC) optimization program $\inf_{x \in H} (g(x) \mathbin{\dot{-}} h(x))$
on a real inner product space, where both $g, h : H \to \overline{\mathbb{R}}$ have convex real
epigraphs and never take $-\infty$. -/
@[ext]
structure DCProgram (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- Convex outer part $g$. -/
  g : H → EReal
  /-- Convex subtracted part $h$. -/
  h : H → EReal
  /-- Epigraph convexity of $g$. -/
  convex_epigraph_g : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}
  /-- Epigraph convexity of $h$. -/
  convex_epigraph_h : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}
  /-- Lower finiteness of $g$. -/
  g_ne_bot : ∀ x, g x ≠ ⊥
  /-- Lower finiteness of $h$. -/
  h_ne_bot : ∀ x, h x ≠ ⊥

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The domain-guarded DC objective function $x \mapsto (g \mathbin{\dot{-}} h)(x)$ of a
`DCProgram`. -/
@[expose] noncomputable def DCProgram.obj (P : DCProgram H) (x : H) : EReal := erealDcObj P.g P.h x

/-- Definitional unfolding of `DCProgram.obj`. -/
theorem DCProgram.obj_def (P : DCProgram H) (x : H) : P.obj x = erealDcObj P.g P.h x := rfl

/-- Evaluation rule for `DCProgram.obj`. -/
@[grind =] theorem DCProgram.obj_apply (P : DCProgram H) (x : H) :
    P.obj x = erealDcObj P.g P.h x := rfl

/-- Effective domain $\{x \in H \mid (g \mathbin{\dot{-}} h)(x) \neq +\infty\}$ of a `DCProgram`. -/
@[expose] def DCProgram.dom (P : DCProgram H) : Set H := {x | P.obj x ≠ ⊤}

/-- Membership characterization for `DCProgram.dom`. -/
theorem DCProgram.mem_dom_iff (P : DCProgram H) (x : H) : x ∈ P.dom ↔ P.obj x ≠ ⊤ := Iff.rfl

/-- Because $h$ never takes $-\infty$, the effective domain of `P.obj` coincides with
$\mathrm{dom}\,P.g = \{x \mid P.g(x) \neq +\infty\}$. -/
theorem DCProgram.dom_eq_setOf_g_ne_top (P : DCProgram H) : P.dom = {x | P.g x ≠ ⊤} := by
  ext x; exact not_congr (erealDcObj_eq_top_iff (P.h_ne_bot x))

/-- Effective-domain membership for a `DCProgram` is equivalent to $P.g(x) \neq +\infty$. -/
theorem DCProgram.mem_dom_iff_g_ne_top (P : DCProgram H) (x : H) : x ∈ P.dom ↔ P.g x ≠ ⊤ :=
  not_congr (erealDcObj_eq_top_iff (P.h_ne_bot x))

/-- The effective domain `P.dom` of a `DCProgram` is convex. -/
theorem DCProgram.convex_dom (P : DCProgram H) : Convex ℝ P.dom := by
  rw [P.dom_eq_setOf_g_ne_top]
  exact TauCeti.convex_setOf_ne_top P.convex_epigraph_g

/-- Wherever $P.h(x) \neq +\infty$, `P.obj x ≠ ⊥`. -/
theorem DCProgram.obj_ne_bot_of_h_ne_top (P : DCProgram H) {x : H} (hx : P.h x ≠ ⊤) :
    P.obj x ≠ ⊥ :=
  erealDcObj_ne_bot_of_ne_top (P.g_ne_bot x) hx

/-- If $\inf_{x \in H} P.\mathrm{obj}(x) > -\infty$, then `P.obj` never takes $-\infty$. -/
theorem DCProgram.obj_ne_bot_of_iInf_ne_bot (P : DCProgram H)
    (hinf : (⨅ x : H, P.obj x) ≠ ⊥) (x : H) : P.obj x ≠ ⊥ := fun hx ↦
  hinf (le_bot_iff.mp ((iInf_le P.obj x).trans hx.le))

/-- If $\inf_{x \in H} P.\mathrm{obj}(x) > -\infty$, then $\mathrm{dom}\,P.g \subseteq
\mathrm{dom}\,P.h$, i.e. $P.g(x) \neq +\infty \implies P.h(x) \neq +\infty$ for all $x \in H$. -/
theorem DCProgram.dom_g_subset_dom_h_of_iInf_ne_bot (P : DCProgram H)
    (hinf : (⨅ x : H, P.obj x) ≠ ⊥) : {x | P.g x ≠ ⊤} ⊆ {x | P.h x ≠ ⊤} := fun x hx ↦
  (ne_bot_and_ne_top_of_erealDcObj_ne_bot (P.obj_ne_bot_of_iInf_ne_bot hinf x) hx).2

/-- Construct a `DCProgram` from two globally convex real-valued functions $g_0, h_0 : H \to
\mathbb{R}$. -/
@[expose] noncomputable def DCProgram.ofReal (g₀ h₀ : H → ℝ) (hg : ConvexOn ℝ Set.univ g₀)
    (hh : ConvexOn ℝ Set.univ h₀) : DCProgram H where
  g x := (g₀ x : EReal)
  h x := (h₀ x : EReal)
  convex_epigraph_g := by
    convert hg.convex_epigraph using 1; ext ⟨_, _⟩; simp
  convex_epigraph_h := by
    convert hh.convex_epigraph using 1; ext ⟨_, _⟩; simp
  g_ne_bot _ := EReal.coe_ne_bot _
  h_ne_bot _ := EReal.coe_ne_bot _

/-- First component of `DCProgram.ofReal`. -/
@[simp] theorem DCProgram.ofReal_g (g₀ h₀ : H → ℝ) (hg : ConvexOn ℝ Set.univ g₀)
    (hh : ConvexOn ℝ Set.univ h₀) :
    (DCProgram.ofReal g₀ h₀ hg hh).g = fun x ↦ (g₀ x : EReal) :=
  rfl

/-- Second component of `DCProgram.ofReal`. -/
@[simp] theorem DCProgram.ofReal_h (g₀ h₀ : H → ℝ) (hg : ConvexOn ℝ Set.univ g₀)
    (hh : ConvexOn ℝ Set.univ h₀) :
    (DCProgram.ofReal g₀ h₀ hg hh).h = fun x ↦ (h₀ x : EReal) :=
  rfl

/-- Objective evaluation formula for `DCProgram.ofReal`. -/
theorem DCProgram.ofReal_obj (g₀ h₀ : H → ℝ) (hg : ConvexOn ℝ Set.univ g₀)
    (hh : ConvexOn ℝ Set.univ h₀) (x : H) :
    (DCProgram.ofReal g₀ h₀ hg hh).obj x = ((g₀ x - h₀ x : ℝ) : EReal) := by
  simp [DCProgram.obj_apply]

end DCProgramSection

/-! ### 3. Optimality, Criticality, Stationarity, and Toland Necessary Conditions -/

section OptimalityConditions

/-- $x$ is a global DC minimizer of $g \mathbin{\dot{-}} h$ if $(g \mathbin{\dot{-}} h)(x)$ is
finite and $(g \mathbin{\dot{-}} h)(x) \le (g \mathbin{\dot{-}} h)(y)$ for every $y$. -/
@[expose] def IsDCMinimizer {H : Type*} (g h : H → EReal) (x : H) : Prop :=
  erealDcObj g h x ≠ ⊤ ∧ erealDcObj g h x ≠ ⊥ ∧ ∀ y : H, erealDcObj g h x ≤ erealDcObj g h y

/-- Definitional unfolding of `IsDCMinimizer`. -/
theorem isDCMinimizer_def {H : Type*} (g h : H → EReal) (x : H) :
    IsDCMinimizer g h x =
      (erealDcObj g h x ≠ ⊤ ∧ erealDcObj g h x ≠ ⊥ ∧
        ∀ y : H, erealDcObj g h x ≤ erealDcObj g h y) := rfl

/-- Logical equivalence characterizing `IsDCMinimizer`. -/
@[grind =] theorem isDCMinimizer_iff {H : Type*} {g h : H → EReal} {x : H} :
    IsDCMinimizer g h x ↔
      erealDcObj g h x ≠ ⊤ ∧ erealDcObj g h x ≠ ⊥ ∧
        ∀ y : H, erealDcObj g h x ≤ erealDcObj g h y := Iff.rfl

/-- A global DC minimizer has objective value strictly below $+\infty$. -/
theorem IsDCMinimizer.ne_top {H : Type*} {g h : H → EReal} {x : H}
    (hx : IsDCMinimizer g h x) : erealDcObj g h x ≠ ⊤ := hx.1

/-- A global DC minimizer has objective value strictly above $-\infty$. -/
theorem IsDCMinimizer.ne_bot {H : Type*} {g h : H → EReal} {x : H}
    (hx : IsDCMinimizer g h x) : erealDcObj g h x ≠ ⊥ := hx.2.1

/-- A global DC minimizer achieves the minimum objective value across all points. -/
theorem IsDCMinimizer.le {H : Type*} {g h : H → EReal} {x : H}
    (hx : IsDCMinimizer g h x) (y : H) : erealDcObj g h x ≤ erealDcObj g h y := hx.2.2 y

/-- At a global DC minimizer $x$, $g(x) \neq +\infty$. -/
theorem IsDCMinimizer.g_ne_top {H : Type*} {g h : H → EReal} {x : H}
    (hx : IsDCMinimizer g h x) : g x ≠ ⊤ := fun hgt ↦
  hx.ne_top (erealDcObj_eq_top_of_eq_top hgt)

/-- At a global DC minimizer $x$, $g(x) \neq -\infty$. -/
theorem IsDCMinimizer.g_ne_bot {H : Type*} {g h : H → EReal} {x : H}
    (hx : IsDCMinimizer g h x) : g x ≠ ⊥ :=
  (ne_bot_and_ne_top_of_erealDcObj_ne_bot hx.ne_bot hx.g_ne_top).1

/-- At a global DC minimizer $x$, $h(x) \neq +\infty$. -/
theorem IsDCMinimizer.h_ne_top {H : Type*} {g h : H → EReal} {x : H}
    (hx : IsDCMinimizer g h x) : h x ≠ ⊤ :=
  (ne_bot_and_ne_top_of_erealDcObj_ne_bot hx.ne_bot hx.g_ne_top).2

/-- At a global DC minimizer $x$, $h(x) \neq -\infty$. -/
theorem IsDCMinimizer.h_ne_bot {H : Type*} {g h : H → EReal} {x : H}
    (hx : IsDCMinimizer g h x) : h x ≠ ⊥ := fun hhb ↦ by
  have hobj := hx.ne_top
  rw [erealDcObj_of_ne_top hx.g_ne_top, hhb, sub_eq_add_neg, EReal.neg_bot] at hobj
  exact hobj (EReal.add_top_of_ne_bot hx.g_ne_bot)

/-- Every global DC minimizer forces $\mathrm{dom}\,g \subseteq \mathrm{dom}\,h$. -/
theorem IsDCMinimizer.dom_g_subset_dom_h {H : Type*} {g h : H → EReal} {x : H}
    (hx : IsDCMinimizer g h x) : {y | g y ≠ ⊤} ⊆ {y | h y ≠ ⊤} := fun y hy ↦ by
  have hbot : erealDcObj g h y ≠ ⊥ := fun hby ↦
    hx.ne_bot (le_bot_iff.mp ((hx.le y).trans hby.le))
  exact (ne_bot_and_ne_top_of_erealDcObj_ne_bot hbot hy).2

/-- The global infimum equals the value attained at any global DC minimizer. -/
theorem IsDCMinimizer.iInf_eq {H : Type*} {g h : H → EReal} {x : H}
    (hx : IsDCMinimizer g h x) : (⨅ y : H, erealDcObj g h y) = erealDcObj g h x :=
  le_antisymm (iInf_le (erealDcObj g h) x) (le_iInf hx.le)

/-- Existence of a global DC minimizer forces the global infimum to exceed $-\infty$. -/
theorem IsDCMinimizer.iInf_ne_bot {H : Type*} {g h : H → EReal} {x : H}
    (hx : IsDCMinimizer g h x) : (⨅ y : H, erealDcObj g h y) ≠ ⊥ := by
  rw [hx.iInf_eq]; exact hx.ne_bot

section HilbertOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- $x \in H$ is a DC critical point of $(g, h)$ if $\partial g(x) \cap \partial h(x) \neq
\varnothing$. -/
@[expose] def IsDCCritical (g h : H → EReal) (x : H) : Prop :=
  (subdifferential (innerₗ H) g x ∩ subdifferential (innerₗ H) h x).Nonempty

/-- Definitional unfolding of `IsDCCritical`. -/
theorem isDCCritical_def (g h : H → EReal) (x : H) :
    IsDCCritical g h x =
      (subdifferential (innerₗ H) g x ∩ subdifferential (innerₗ H) h x).Nonempty := rfl

/-- Logical equivalence characterizing `IsDCCritical`. -/
@[grind =] theorem isDCCritical_iff {g h : H → EReal} {x : H} :
    IsDCCritical g h x ↔
      (subdifferential (innerₗ H) g x ∩ subdifferential (innerₗ H) h x).Nonempty := Iff.rfl

/-- $x \in H$ is a DC stationary point of $(g, h)$ if $\partial h(x)$ is nonempty and
$\partial h(x) \subseteq \partial g(x)$. -/
@[expose] def IsDCStationary (g h : H → EReal) (x : H) : Prop :=
  (subdifferential (innerₗ H) h x).Nonempty ∧
    subdifferential (innerₗ H) h x ⊆ subdifferential (innerₗ H) g x

/-- Definitional unfolding of `IsDCStationary`. -/
theorem isDCStationary_def (g h : H → EReal) (x : H) :
    IsDCStationary g h x =
      ((subdifferential (innerₗ H) h x).Nonempty ∧
        subdifferential (innerₗ H) h x ⊆ subdifferential (innerₗ H) g x) := rfl

/-- Logical equivalence characterizing `IsDCStationary`. -/
@[grind =] theorem isDCStationary_iff {g h : H → EReal} {x : H} :
    IsDCStationary g h x ↔
      (subdifferential (innerₗ H) h x).Nonempty ∧
        subdifferential (innerₗ H) h x ⊆ subdifferential (innerₗ H) g x := Iff.rfl

/-- DC stationarity requires $\partial h(x)$ to be nonempty. -/
theorem IsDCStationary.nonempty_subdifferential {g h : H → EReal} {x : H}
    (hx : IsDCStationary g h x) : (subdifferential (innerₗ H) h x).Nonempty := hx.1

/-- DC stationarity implies $\partial h(x) \subseteq \partial g(x)$. -/
theorem IsDCStationary.subset_subdifferential {g h : H → EReal} {x : H}
    (hx : IsDCStationary g h x) :
    subdifferential (innerₗ H) h x ⊆ subdifferential (innerₗ H) g x := hx.2

/-- Every DC stationary point is DC critical. -/
theorem IsDCStationary.isDCCritical {g h : H → EReal} {x : H} (hx : IsDCStationary g h x) :
    IsDCCritical g h x :=
  let ⟨v, hv⟩ := hx.1
  ⟨v, hx.2 hv, hv⟩

/-- For a convex function $g : H \to \overline{\mathbb{R}}$ that never takes $-\infty$, is finite
on an open neighborhood $U$ of $x$, and whose real representative has gradient $\mathrm{grad}$ at
$x$, the subdifferential reduces to the singleton $\{\mathrm{grad}\}$. -/
theorem subdifferential_innerₗ_eq_singleton_of_hasGradientAt [CompleteSpace H] {g : H → EReal}
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_bot : ∀ z, g z ≠ ⊥)
    {U : Set H} (hU : IsOpen U) {x grad : H} (hxU : x ∈ U) (hgU : ∀ z ∈ U, g z ≠ ⊤)
    (hgrad : HasGradientAt (fun z ↦ (g z).toReal) grad x) :
    subdifferential (innerₗ H) g x = {grad} := by
  have hdom : ∀ᶠ z in 𝓝 x, g z ≠ ⊤ := Filter.eventually_of_mem (hU.mem_nhds hxU) hgU
  have hd : DifferentiableAt ℝ (fun z ↦ (g z).toReal) x := hgrad.differentiableAt
  ext v
  rw [mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hge := TauCeti.gradient_toReal_eq_of_mem_subdifferential hv hdom hd
    exact (hge.symm.trans hgrad.gradient)
  · subst hv
    rw [← hgrad.gradient]
    exact TauCeti.gradient_toReal_mem_subdifferential hg_conv hg_bot (hgU x hxU) hd

/-- When $g$ is convex, finite on an open neighborhood $U$ of $x$, and has gradient $\mathrm{grad}$
at $x$, DC criticality at $x$ is equivalent to $\mathrm{grad} \in \partial h(x)$. -/
theorem isDCCritical_iff_grad_mem_subdifferential [CompleteSpace H] {g h : H → EReal}
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_bot : ∀ z, g z ≠ ⊥)
    {U : Set H} (hU : IsOpen U) {x grad : H} (hxU : x ∈ U) (hgU : ∀ z ∈ U, g z ≠ ⊤)
    (hgrad : HasGradientAt (fun z ↦ (g z).toReal) grad x) :
    IsDCCritical g h x ↔ grad ∈ subdifferential (innerₗ H) h x := by
  rw [isDCCritical_iff,
    subdifferential_innerₗ_eq_singleton_of_hasGradientAt hg_conv hg_bot hU hxU hgU hgrad,
    singleton_inter_nonempty]

/-- When $g$ is convex, finite on an open neighborhood $U$ of $x$, and has gradient $\mathrm{grad}$
at $x$, DC stationarity at $x$ is equivalent to $\partial h(x) = \{\mathrm{grad}\}$. -/
theorem isDCStationary_iff_subdifferential_eq_singleton [CompleteSpace H] {g h : H → EReal}
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_bot : ∀ z, g z ≠ ⊥)
    {U : Set H} (hU : IsOpen U) {x grad : H} (hxU : x ∈ U) (hgU : ∀ z ∈ U, g z ≠ ⊤)
    (hgrad : HasGradientAt (fun z ↦ (g z).toReal) grad x) :
    IsDCStationary g h x ↔ subdifferential (innerₗ H) h x = {grad} := by
  rw [isDCStationary_iff,
    subdifferential_innerₗ_eq_singleton_of_hasGradientAt hg_conv hg_bot hU hxU hgU hgrad]
  refine ⟨fun ⟨⟨y, hy⟩, hsub⟩ ↦ ?_, fun heq ↦ ?_⟩
  · ext v
    rw [mem_singleton_iff]
    exact ⟨fun hv ↦ mem_singleton_iff.mp (hsub hv),
      fun hv ↦ hv ▸ (mem_singleton_iff.mp (hsub hy)) ▸ hy⟩
  · rw [heq]; exact ⟨singleton_nonempty grad, subset_rfl⟩

/-- **Toland's necessary optimality condition**: at any global DC minimizer $x$ of
$g \mathbin{\dot{-}} h$, $\partial h(x) \subseteq \partial g(x)$. -/
theorem IsDCMinimizer.subset_subdifferential {g h : H → EReal} {x : H}
    (hmin : IsDCMinimizer g h x) :
    subdifferential (innerₗ H) h x ⊆ subdifferential (innerₗ H) g x := by
  intro v hv
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) ?_
    hmin.g_ne_top).mpr fun y hy ↦ ?_
  · exact fun z ↦ by
      by_contra hzb
      have hmin_y := hmin.le z
      have hobj_z : erealDcObj g h z = ⊥ := by
        rcases eq_or_ne (g z) ⊤ with hzt | hzt
        · exact absurd (hzt.symm.trans hzb) top_ne_bot
        · rw [erealDcObj_of_ne_top hzt, hzb, sub_eq_add_neg, EReal.bot_add]
      exact hmin.ne_bot (le_bot_iff.mp (hmin_y.trans hobj_z.le))
  · have hy_h_bot : h y ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hv y
    have hy_h_top : h y ≠ ⊤ := hmin.dom_g_subset_dom_h hy
    have hy_g_bot : g y ≠ ⊥ :=
      (ne_bot_and_ne_top_of_erealDcObj_ne_bot (fun hby ↦
        hmin.ne_bot (le_bot_iff.mp ((hmin.le y).trans hby.le))) hy).1
    have hle := hmin.le y
    rw [erealDcObj_of_ne_top hmin.g_ne_top, erealDcObj_of_ne_top hy,
      toReal_sub_toReal_eq hmin.g_ne_bot hmin.g_ne_top hmin.h_ne_bot hmin.h_ne_top,
      toReal_sub_toReal_eq hy_g_bot hy hy_h_bot hy_h_top, EReal.coe_le_coe_iff] at hle
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hv hy_h_top
    simp only [innerₗ_apply_apply] at hsub ⊢
    linarith

/-- At a global DC minimizer where $\partial h(x) \neq \varnothing$, $x$ is DC stationary. -/
theorem IsDCMinimizer.isDCStationary {g h : H → EReal} {x : H} (hmin : IsDCMinimizer g h x)
    (hne : (subdifferential (innerₗ H) h x).Nonempty) : IsDCStationary g h x :=
  ⟨hne, hmin.subset_subdifferential⟩

/-- At a global DC minimizer where $\partial h(x) \neq \varnothing$, $x$ is DC critical. -/
theorem IsDCMinimizer.isDCCritical {g h : H → EReal} {x : H} (hmin : IsDCMinimizer g h x)
    (hne : (subdifferential (innerₗ H) h x).Nonempty) : IsDCCritical g h x :=
  (hmin.isDCStationary hne).isDCCritical

/-- At a global DC minimizer where $\partial h(x) \neq \varnothing$ and $g$ is convex, locally
finite near $x$, and differentiable with gradient $\mathrm{grad}$, $\partial h(x) =
\{\mathrm{grad}\}$. -/
theorem IsDCMinimizer.subdifferential_eq_singleton_of_hasGradientAt [CompleteSpace H]
    {g h : H → EReal} {x : H} (hmin : IsDCMinimizer g h x)
    (hne : (subdifferential (innerₗ H) h x).Nonempty)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_bot : ∀ z, g z ≠ ⊥)
    {U : Set H} (hU : IsOpen U) {grad : H} (hxU : x ∈ U) (hgU : ∀ z ∈ U, g z ≠ ⊤)
    (hgrad : HasGradientAt (fun z ↦ (g z).toReal) grad x) :
    subdifferential (innerₗ H) h x = {grad} :=
  (isDCStationary_iff_subdifferential_eq_singleton hg_conv hg_bot hU hxU hgU hgrad).mp
    (hmin.isDCStationary hne)

end HilbertOptimality

end OptimalityConditions

/-! ### 4. Fenchel–Rockafellar & Toland Duality Characterizations -/

section DualityCharacterization

/-- **Subdifferential-minimizer equivalence on arbitrary dual pairs**: for any proper potential
$f : E \to \overline{\mathbb{R}}$, $y \in \partial_B f(x)$ iff $x$ globally minimizes
$z \mapsto f(z) - B(z, y)$. -/
theorem mem_subdifferential_iff_isMinOn_sub {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (hf : IsProperPotential f) {x : E} {y : F} :
    y ∈ subdifferential B f x ↔ IsMinOn (fun z ↦ f z - (B z y : EReal)) Set.univ x := by
  rw [TauCeti.mem_subdifferential_iff, isMinOn_univ_iff]
  constructor
  · rintro ⟨hbot, htop, hle⟩ z
    rcases eq_or_ne (f z) ⊤ with hzt | hzt
    · rw [hzt]; simp [sub_eq_add_neg]
    · have hz := hle z
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hzt (hf.ne_bot z), ← EReal.coe_add,
        EReal.coe_le_coe_iff, map_sub, LinearMap.sub_apply] at hz
      rw [toReal_sub_toReal_eq hbot htop (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
        toReal_sub_toReal_eq (hf.ne_bot z) hzt (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
        EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff]
      linarith
  · intro hmin
    obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
    have hfx_top : f x ≠ ⊤ := fun hxt ↦ by
      have h0 := hmin x₀
      rw [hxt] at h0
      simp only [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe, top_le_iff] at h0
      rw [← EReal.coe_toReal hx₀ (hf.ne_bot x₀), ← EReal.coe_add] at h0
      exact EReal.coe_ne_top _ h0
    refine ⟨hf.ne_bot x, hfx_top, fun z ↦ ?_⟩
    rcases eq_or_ne (f z) ⊤ with hzt | hzt
    · rw [hzt]; exact le_top
    · have hz := hmin z
      rw [toReal_sub_toReal_eq (hf.ne_bot x) hfx_top (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
        toReal_sub_toReal_eq (hf.ne_bot z) hzt (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
        EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff] at hz
      rw [← EReal.coe_toReal hfx_top (hf.ne_bot x), ← EReal.coe_toReal hzt (hf.ne_bot z),
        ← EReal.coe_add, EReal.coe_le_coe_iff, map_sub, LinearMap.sub_apply]
      linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner-product subdifferential-minimizer equivalence for any proper potential
$f : H \to \overline{\mathbb{R}}$. -/
theorem mem_subdifferential_innerₗ_iff_isMinOn_sub {f : H → EReal}
    (hf : IsProperPotential f) {x y : H} :
    y ∈ subdifferential (innerₗ H) f x ↔
      IsMinOn (fun z ↦ f z - (⟪y, z⟫_ℝ : EReal)) Set.univ x := by
  rw [mem_subdifferential_iff_isMinOn_sub (innerₗ H) hf]
  have heq : (fun z ↦ f z - (innerₗ H z y : EReal)) = fun z ↦ f z - (⟪y, z⟫_ℝ : EReal) := by
    funext z; simp only [innerₗ_apply_apply, real_inner_comm]
  rw [heq]

section CompleteCharacterization

variable [CompleteSpace H]

/-- **Toland / Fenchel–Rockafellar characterization (conjugate side, $\Gamma_0(H)$ form)**:
for $\varphi \in \Gamma_0(H)$, $v \in \partial \varphi^\star(y)$ iff $v$ minimizes
$x \mapsto \varphi(x) - \langle y, x \rangle$ on $H$. -/
theorem InGamma0.mem_subdifferential_fenchelConjugate_innerₗ_iff_isMinOn {φ : H → EReal}
    (hφ : InGamma0 φ) {v y : H} :
    v ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) φ) y ↔
      IsMinOn (fun x ↦ φ x - (⟪y, x⟫_ℝ : EReal)) Set.univ v := by
  rw [hφ.mem_subdifferential_fenchelConjugate_iff,
    mem_subdifferential_innerₗ_iff_isMinOn_sub hφ.isProperPotential]

/-- **Toland / Fenchel–Rockafellar characterization (conjugate side, unpacked form)**:
for proper, lower semicontinuous, convex $\varphi : H \to \overline{\mathbb{R}}$,
$v \in \partial \varphi^\star(y)$ iff $v$ minimizes $x \mapsto \varphi(x) - \langle y, x \rangle$
on $H$. -/
theorem mem_subdifferential_fenchelConjugate_innerₗ_iff_isMinOn {φ : H → EReal}
    (hprop : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) {v y : H} :
    v ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) φ) y ↔
      IsMinOn (fun x ↦ φ x - (⟪y, x⟫_ℝ : EReal)) Set.univ v :=
  InGamma0.mem_subdifferential_fenchelConjugate_innerₗ_iff_isMinOn ⟨hprop, hlsc, hconv⟩

/-- **Toland / Fenchel–Rockafellar characterization (primal side, $\Gamma_0(H)$ form)**:
for $\varphi \in \Gamma_0(H)$, $w \in \partial \varphi(x)$ iff $w$ minimizes
$y \mapsto \varphi^\star(y) - \langle x, y \rangle$ on $H$. -/
theorem InGamma0.mem_subdifferential_innerₗ_iff_isMinOn_fenchelConjugate {φ : H → EReal}
    (hφ : InGamma0 φ) {w x : H} :
    w ∈ subdifferential (innerₗ H) φ x ↔
      IsMinOn (fun y ↦ fenchelConjugate (innerₗ H) φ y - (⟪x, y⟫_ℝ : EReal)) Set.univ w := by
  have hstar := InGamma0.mem_subdifferential_fenchelConjugate_innerₗ_iff_isMinOn
    hφ.fenchelConjugate (v := w) (y := x)
  rwa [hφ.biconjugate_eq] at hstar

/-- **Toland / Fenchel–Rockafellar characterization (primal side, unpacked form)**:
for proper, lower semicontinuous, convex $\varphi : H \to \overline{\mathbb{R}}$,
$w \in \partial \varphi(x)$ iff $w$ minimizes $y \mapsto \varphi^\star(y) - \langle x, y \rangle$
on $H$. -/
theorem mem_subdifferential_innerₗ_iff_isMinOn_fenchelConjugate {φ : H → EReal}
    (hprop : IsProperPotential φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) {w x : H} :
    w ∈ subdifferential (innerₗ H) φ x ↔
      IsMinOn (fun y ↦ fenchelConjugate (innerₗ H) φ y - (⟪x, y⟫_ℝ : EReal)) Set.univ w :=
  InGamma0.mem_subdifferential_innerₗ_iff_isMinOn_fenchelConjugate ⟨hprop, hlsc, hconv⟩

private lemma iInf_erealDcObj_conj_le_iInf_erealDcObj {g h : H → EReal}
    (hg : InGamma0 g) (hh : InGamma0 h) :
    (⨅ y : H, erealDcObj (fenchelConjugate (innerₗ H) h) (fenchelConjugate (innerₗ H) g) y) ≤
      ⨅ x : H, erealDcObj g h x := by
  refine le_iInf fun x ↦ ?_
  rcases eq_or_ne (g x) ⊤ with hgt | hgt
  · rw [erealDcObj_eq_top_of_eq_top hgt]; exact le_top
  · rw [erealDcObj_of_ne_top hgt]
    set rx : ℝ := (g x).toReal
    have hgx_eq : g x = (rx : EReal) := (EReal.coe_toReal hgt (hg.ne_bot x)).symm
    have hhx_eq : h x = ⨆ y : H, ((innerₗ H y x : ℝ) : EReal) -
        fenchelConjugate (innerₗ H) h y := by
      have hbic := congrFun hh.biconjugate_eq x
      rw [TauCeti.fenchelConjugate_apply] at hbic
      exact hbic.symm
    rw [hgx_eq, hhx_eq, coe_sub_iSup_eq_iInf_coe_sub]
    refine iInf_mono fun y ↦ ?_
    rcases eq_or_ne (fenchelConjugate (innerₗ H) h y) ⊤ with hht | hht
    · rw [hht]; simp [sub_eq_add_neg]
    · rw [erealDcObj_of_ne_top hht]
      rcases eq_or_ne (fenchelConjugate (innerₗ H) g y) ⊤ with hgt' | hgt'
      · rw [hgt']; simp [sub_eq_add_neg]
      · have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ H) g x y
        rw [hgx_eq, ← EReal.coe_toReal hgt' (hg.fenchelConjugate.ne_bot y),
          innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
        have hhb : fenchelConjugate (innerₗ H) h y ≠ ⊥ := hh.fenchelConjugate.ne_bot y
        have hgb : fenchelConjugate (innerₗ H) g y ≠ ⊥ := hg.fenchelConjugate.ne_bot y
        rw [← EReal.coe_toReal hht hhb, ← EReal.coe_toReal hgt' hgb,
          innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        linarith [real_inner_comm y x]

/-- **Toland duality theorem**: for $g, h \in \Gamma_0(H)$ on a complete real Hilbert space,
$\inf_{x \in H} (g(x) \mathbin{\dot{-}} h(x)) = \inf_{y \in H} (h^\star(y) \mathbin{\dot{-}}
g^\star(y))$. -/
theorem toland_duality {g h : H → EReal} (hg : InGamma0 g) (hh : InGamma0 h) :
    (⨅ x : H, erealDcObj g h x) =
      ⨅ y : H, erealDcObj (fenchelConjugate (innerₗ H) h) (fenchelConjugate (innerₗ H) g) y := by
  refine le_antisymm ?_ (iInf_erealDcObj_conj_le_iInf_erealDcObj hg hh)
  have hrev := iInf_erealDcObj_conj_le_iInf_erealDcObj hh.fenchelConjugate hg.fenchelConjugate
  rwa [hg.biconjugate_eq, hh.biconjugate_eq] at hrev

/-- **Toland primal-dual minimizer correspondence**: if $g, h \in \Gamma_0(H)$, $x$ is a global DC
minimizer of $g \mathbin{\dot{-}} h$, and $y \in \partial h(x)$, then $y$ is a global DC minimizer
of the Toland dual $h^\star \mathbin{\dot{-}} g^\star$. -/
theorem IsDCMinimizer.dual_isDCMinimizer {g h : H → EReal} (hg : InGamma0 g) (hh : InGamma0 h)
    {x y : H} (hmin : IsDCMinimizer g h x) (hy : y ∈ subdifferential (innerₗ H) h x) :
    IsDCMinimizer (fenchelConjugate (innerₗ H) h) (fenchelConjugate (innerₗ H) g) y := by
  have hy_g : y ∈ subdifferential (innerₗ H) g x := hmin.subset_subdifferential hy
  have hhtop : fenchelConjugate (innerₗ H) h y ≠ ⊤ :=
    TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hy
  have hdual_val :
      erealDcObj (fenchelConjugate (innerₗ H) h) (fenchelConjugate (innerₗ H) g) y =
        erealDcObj g h x := by
    rw [erealDcObj_of_ne_top hhtop, erealDcObj_of_ne_top hmin.g_ne_top,
      TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hy,
      TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hy_g,
      ← EReal.coe_toReal hmin.g_ne_top hmin.g_ne_bot,
      ← EReal.coe_toReal hmin.h_ne_top hmin.h_ne_bot]
    simp only [← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
  refine ⟨?_, ?_, fun w ↦ ?_⟩
  · rw [hdual_val]; exact hmin.ne_top
  · rw [hdual_val]; exact hmin.ne_bot
  · rw [hdual_val, ← hmin.iInf_eq, toland_duality hg hh]
    exact iInf_le _ w

end CompleteCharacterization

end DualityCharacterization

/-! ### 5. Non-Degenerate 2D Instantiation and Hierarchy-Separation Witnesses -/

section Witnesses

private lemma convexOn_norm_sq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ConvexOn ℝ Set.univ (fun x : H ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [h1, norm_sub_sq_real]
    linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  linarith

private lemma convexOn_abs_coord0 :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
    _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma hasGradientAt_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) : HasGradientAt (fun z : H ↦ ‖z‖ ^ 2) (2 • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
  ext v
  simp [two_smul]

/-- Non-degenerate nonsmooth 2D DC program on `EuclideanSpace ℝ (Fin 2)` with
$g(x) = \|x\|^2$ and $h(x) = \frac{1}{2}\|x\|^2 + |x_0|$. -/
private noncomputable def dcWitnessProgram : DCProgram (EuclideanSpace ℝ (Fin 2)) :=
  DCProgram.ofReal
    (fun x ↦ ‖x‖ ^ 2)
    (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + |x 0|)
    (by exact convexOn_norm_sq _)
    (by exact ((convexOn_norm_sq _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add convexOn_abs_coord0)

/-- First component of `dcWitnessProgram`: $g(x) = \|x\|^2$. -/
private lemma dcWitnessProgram_g :
    dcWitnessProgram.g = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 : ℝ) : EReal) := rfl

/-- Second component of `dcWitnessProgram`: $h(x) = \frac{1}{2}\|x\|^2 + |x_0|$. -/
private lemma dcWitnessProgram_h :
    dcWitnessProgram.h =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 + |x 0| : ℝ) : EReal) := rfl

private lemma eucl2_inner_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply]

private lemma eucl2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private def eucl2Unit0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)

private def eucl2Unit1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)

private lemma eucl2Unit0_coord : eucl2Unit0 0 = 1 ∧ eucl2Unit0 1 = 0 := by
  simp [eucl2Unit0]

private lemma eucl2Unit1_coord : eucl2Unit1 0 = 0 ∧ eucl2Unit1 1 = 1 := by
  simp [eucl2Unit1]

/-- Exact subdifferential of the nonsmooth witness component $h(x) = \frac{1}{2}\|x\|^2 + |x_0|$ at
$x = 0$: $\partial h(0) = [-1, 1] \times \{0\}$. -/
private lemma subdifferential_dcWitnessProgram_h_zero :
    subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) dcWitnessProgram.h 0 =
      {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ 1 ∧ v 1 = 0} := by
  ext v
  rw [dcWitnessProgram_h, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, sub_zero, PiLp.zero_apply, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, abs_zero, add_zero, zero_add,
    mem_ofPred_eq]
  constructor
  · intro hv
    have hv1 : v 1 = 0 := by
      have htest := hv ((v 1) • eucl2Unit1)
      rw [eucl2_inner_apply, eucl2_norm_sq] at htest
      simp only [PiLp.smul_apply, smul_eq_mul, eucl2Unit1_coord.1, eucl2Unit1_coord.2, mul_zero,
        mul_one, zero_mul, abs_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add] at htest
      nlinarith [sq_nonneg (v 1)]
    have hv0 : |v 0| ≤ 1 := by
      by_contra hnot
      rw [not_le] at hnot
      have hv0_ne : v 0 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hnot; linarith
      rcases lt_or_gt_of_ne hv0_ne with hneg | hpos
      · have hlt : v 0 < -1 := by rw [abs_of_neg hneg] at hnot; linarith
        set t : ℝ := v 0 + 1
        have htest := hv (t • eucl2Unit0)
        rw [eucl2_inner_apply, eucl2_norm_sq] at htest
        simp only [PiLp.smul_apply, smul_eq_mul, eucl2Unit0_coord.1, eucl2Unit0_coord.2, mul_one,
          mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          at htest
        rw [abs_of_neg (by linarith : t < 0)] at htest
        nlinarith [sq_pos_of_neg (by linarith : t < 0)]
      · have hgt : 1 < v 0 := by rw [abs_of_pos hpos] at hnot; exact hnot
        set t : ℝ := v 0 - 1
        have htest := hv (t • eucl2Unit0)
        rw [eucl2_inner_apply, eucl2_norm_sq] at htest
        simp only [PiLp.smul_apply, smul_eq_mul, eucl2Unit0_coord.1, eucl2Unit0_coord.2, mul_one,
          mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          at htest
        rw [abs_of_pos (by linarith : 0 < t)] at htest
        nlinarith [sq_pos_of_pos (by linarith : 0 < t)]
    exact ⟨hv0, hv1⟩
  · rintro ⟨hv0, hv1⟩ z
    rw [eucl2_inner_apply, hv1, mul_zero, add_zero]
    have hmul : z 0 * v 0 ≤ |z 0| := by
      calc z 0 * v 0 ≤ |z 0 * v 0| := le_abs_self _
        _ = |z 0| * |v 0| := abs_mul _ _
        _ ≤ |z 0| * 1 := mul_le_mul_of_nonneg_left hv0 (abs_nonneg _)
        _ = |z 0| := mul_one _
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by positivity
    linarith

/-- At $x = 0$, the 2D witness DC program is DC critical ($0 \in \partial g(0) \cap \partial h(0)$).
-/
private lemma isDCCritical_dcWitnessProgram_zero :
    IsDCCritical dcWitnessProgram.g dcWitnessProgram.h 0 := by
  refine ⟨0, ?_, ?_⟩
  · have hg_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (dcWitnessProgram.g z).toReal) =
        fun z ↦ ‖z‖ ^ 2 := funext fun _ ↦ EReal.toReal_coe _
    have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (dcWitnessProgram.g z).toReal)
        0 0 := by
      rw [hg_eq]; simpa using hasGradientAt_norm_sq (0 : EuclideanSpace ℝ (Fin 2))
    rw [subdifferential_innerₗ_eq_singleton_of_hasGradientAt dcWitnessProgram.convex_epigraph_g
      dcWitnessProgram.g_ne_bot isOpen_univ (mem_univ 0) (fun z _ ↦ EReal.coe_ne_top _) hgrad]
    exact mem_singleton 0
  · rw [subdifferential_dcWitnessProgram_h_zero]
    simp

/-- At $x = 0$, the 2D witness DC program is NOT DC stationary because
$(1, 0) \in \partial h(0) \setminus \partial g(0)$. -/
private lemma not_isDCStationary_dcWitnessProgram_zero :
    ¬ IsDCStationary dcWitnessProgram.g dcWitnessProgram.h 0 := by
  intro hst
  have hg_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (dcWitnessProgram.g z).toReal) =
      fun z ↦ ‖z‖ ^ 2 := funext fun _ ↦ EReal.toReal_coe _
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (dcWitnessProgram.g z).toReal)
      0 0 := by
    rw [hg_eq]; simpa using hasGradientAt_norm_sq (0 : EuclideanSpace ℝ (Fin 2))
  have hsub := (isDCStationary_iff_subdifferential_eq_singleton dcWitnessProgram.convex_epigraph_g
    dcWitnessProgram.g_ne_bot isOpen_univ (mem_univ 0) (fun z _ ↦ EReal.coe_ne_top _) hgrad).mp
    hst
  have he0 : eucl2Unit0 ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      dcWitnessProgram.h 0 := by
    rw [subdifferential_dcWitnessProgram_h_zero]
    simp [eucl2Unit0_coord.1, eucl2Unit0_coord.2]
  rw [hsub, mem_singleton_iff] at he0
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) he0
  simp [eucl2Unit0_coord.1] at h0

/-- At $x = 0$, the 2D witness DC program is NOT a DC minimizer. -/
private lemma not_isDCMinimizer_dcWitnessProgram_zero :
    ¬ IsDCMinimizer dcWitnessProgram.g dcWitnessProgram.h 0 := by
  intro hmin
  have hle := hmin.le eucl2Unit0
  rw [dcWitnessProgram_g, dcWitnessProgram_h, erealDcObj_coe_coe, erealDcObj_coe_coe] at hle
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, eucl2_norm_sq, eucl2Unit0_coord.1, eucl2Unit0_coord.2, one_pow, mul_one,
    abs_one, EReal.coe_le_coe_iff] at hle
  norm_num at hle

/-- Both $(\pm 1, 0)$ are global DC minimizers of the 2D witness DC program. -/
private lemma isDCMinimizer_dcWitnessProgram_e0 (s : ℝ) (hs : s = 1 ∨ s = -1) :
    IsDCMinimizer dcWitnessProgram.g dcWitnessProgram.h
      (s • WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)) := by
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hval : erealDcObj dcWitnessProgram.g dcWitnessProgram.h
      (s • WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)) =
      ((-(1 / 2 : ℝ) : ℝ) : EReal) := by
    change erealDcObj dcWitnessProgram.g dcWitnessProgram.h (s • eucl2Unit0) = _
    rw [dcWitnessProgram_g, dcWitnessProgram_h, erealDcObj_coe_coe]
    simp only [eucl2_norm_sq, PiLp.smul_apply, smul_eq_mul, eucl2Unit0_coord.1,
      eucl2Unit0_coord.2, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, hs_sq, hs_abs, EReal.coe_eq_coe_iff]
    norm_num
  refine ⟨hval ▸ EReal.coe_ne_top _, hval ▸ EReal.coe_ne_bot _, fun y ↦ ?_⟩
  rw [hval, dcWitnessProgram_g, dcWitnessProgram_h, erealDcObj_coe_coe, EReal.coe_le_coe_iff,
    eucl2_norm_sq]
  have hsq : |y 0| ^ 2 = y 0 ^ 2 := sq_abs (y 0)
  nlinarith [sq_nonneg (|y 0| - 1), sq_nonneg (y 1)]

/-- At both global minimizers $(\pm 1, 0)$ of the 2D witness, DC stationarity holds and
$\partial h(\pm e_0) = \{\nabla g(\pm e_0)\} = \{\pm 2 e_0\}$. -/
private lemma isDCStationary_and_subdifferential_dcWitnessProgram_e0 (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let e₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    IsDCStationary dcWitnessProgram.g dcWitnessProgram.h (s • e₀) ∧
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) dcWitnessProgram.h (s • e₀) =
        {(2 * s) • e₀} := by
  dsimp only
  set x : EuclideanSpace ℝ (Fin 2) := s • eucl2Unit0
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hmem : (2 * s) • eucl2Unit0 ∈
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) dcWitnessProgram.h x := by
    rw [dcWitnessProgram_h, TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, eucl2_inner_apply, eucl2_norm_sq, eucl2_norm_sq]
    simp only [x, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eucl2Unit0_coord.1,
      eucl2Unit0_coord.2, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, hs_sq, hs_abs]
    have hsign : s * z 0 ≤ |z 0| := by
      rcases hs with rfl | rfl
      · simpa using le_abs_self (z 0)
      · simpa using neg_le_abs (z 0)
    nlinarith [sq_nonneg (z 0 - s), sq_nonneg (z 1)]
  have hmin : IsDCMinimizer dcWitnessProgram.g dcWitnessProgram.h x :=
    isDCMinimizer_dcWitnessProgram_e0 s hs
  have hg_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (dcWitnessProgram.g z).toReal) =
      fun z ↦ ‖z‖ ^ 2 := funext fun _ ↦ EReal.toReal_coe _
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (dcWitnessProgram.g z).toReal)
      ((2 * s) • eucl2Unit0) x := by
    rw [hg_eq]
    convert hasGradientAt_norm_sq x using 1
    dsimp only [x]
    module
  refine ⟨hmin.isDCStationary ⟨_, hmem⟩,
    hmin.subdifferential_eq_singleton_of_hasGradientAt ⟨_, hmem⟩
      dcWitnessProgram.convex_epigraph_g dcWitnessProgram.g_ne_bot isOpen_univ (mem_univ x)
      (fun z _ ↦ EReal.coe_ne_top _) hgrad⟩

/-- Separation between DC stationarity and global DC minimality on any nontrivial real inner
product space: $g(x) = 0$ and $h(x) = \|x\|^2$ satisfy `IsDCStationary` at $0$ without being
a global DC minimizer. -/
theorem exists_isDCStationary_not_isDCMinimizer (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (P : DCProgram H) (x : H), IsDCStationary P.g P.h x ∧ ¬ IsDCMinimizer P.g P.h x := by
  let P : DCProgram H :=
    DCProgram.ofReal (fun _ ↦ 0) (fun z ↦ ‖z‖ ^ 2) (convexOn_const 0 convex_univ)
      (convexOn_norm_sq H)
  have hsub_h : subdifferential (innerₗ H) P.h 0 = {0} := by
    ext v
    rw [mem_singleton_iff]
    dsimp only [P]
    rw [DCProgram.ofReal_h, TauCeti.mem_subdifferential_coe_iff]
    simp only [innerₗ_apply_apply, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    refine ⟨fun h ↦ ?_, fun hv z ↦ by subst hv; simp⟩
    have htest := h ((1 / 2 : ℝ) • v)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow] at htest
    have hnv : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnv)
  have h0_g : (0 : H) ∈ subdifferential (innerₗ H) P.g 0 := by
    dsimp only [P]; rw [DCProgram.ofReal_g, TauCeti.mem_subdifferential_coe_iff]; simp
  refine ⟨P, 0, ⟨⟨0, by rw [hsub_h]; exact mem_singleton 0⟩, fun v hv ↦ ?_⟩, fun hmin ↦ ?_⟩
  · rw [hsub_h, mem_singleton_iff] at hv; rwa [hv]
  · obtain ⟨w, hw⟩ := exists_ne (0 : H)
    have hle := hmin.le w
    dsimp only [P] at hle
    rw [DCProgram.ofReal_g, DCProgram.ofReal_h, erealDcObj_coe_coe, erealDcObj_coe_coe] at hle
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self,
      EReal.coe_zero, zero_sub] at hle
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    have hpos : 0 < ‖w‖ ^ 2 := by positivity [norm_pos_iff.mpr hw]
    linarith

/-- Separation showing necessity of $\partial h(x) \neq \varnothing$ in Toland's stationarity
implication: at $x = 0$ for $\delta_{[0, \infty)} \mathbin{\dot{-}} \mathrm{negSqrtRay}$, $0$ is a
global DC minimizer yet $\partial h(0) = \varnothing$, so neither `IsDCStationary` nor
`IsDCCritical` holds. -/
theorem exists_isDCMinimizer_not_isDCStationary :
    ∃ (P : DCProgram ℝ) (x : ℝ),
      IsDCMinimizer P.g P.h x ∧ ¬ IsDCStationary P.g P.h x ∧ ¬ IsDCCritical P.g P.h x := by
  let g : ℝ → EReal := fun z ↦ if z ∈ Ici (0 : ℝ) then ((0 : ℝ) : EReal) else ⊤
  have hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} :=
    (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Ici (0 : ℝ)) (u := fun _ ↦ (0 : ℝ))).mp
      (convexOn_const 0 (convex_Ici 0))
  let P : DCProgram ℝ :=
    { g := g
      h := TauCeti.negSqrtRay
      convex_epigraph_g := hg_conv
      convex_epigraph_h := TauCeti.convex_epigraph_negSqrtRay
      g_ne_bot := fun _ ↦ by dsimp only [g]; split_ifs <;> simp
      h_ne_bot := TauCeti.isProper_negSqrtRay.ne_bot }
  have hobj0 : erealDcObj P.g P.h 0 = 0 := by
    simp [P, g, erealDcObj_of_ne_top, TauCeti.negSqrtRay_of_nonneg]
  have hmin : IsDCMinimizer P.g P.h 0 := by
    refine ⟨hobj0 ▸ EReal.coe_ne_top 0, hobj0 ▸ EReal.coe_ne_bot 0, fun y ↦ ?_⟩
    rw [hobj0]
    by_cases hy : 0 ≤ y
    · have hgy : P.g y = 0 := by simp [P, g, hy]
      rw [erealDcObj_of_ne_top (by rw [hgy]; exact EReal.coe_ne_top 0), hgy]
      dsimp only [P]
      rw [TauCeti.negSqrtRay_of_nonneg hy, zero_sub, ← EReal.coe_neg, neg_neg,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact Real.sqrt_nonneg y
    · have hgy : P.g y = ⊤ := by simp [P, g, hy]
      rw [erealDcObj_eq_top_of_eq_top hgy]; exact le_top
  have hsub_empty : subdifferential (innerₗ ℝ) P.h 0 = ∅ := by
    ext v
    rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff]
    change InnerProductSpace.toDual ℝ ℝ v ∈
        subdifferential (topDualPairing ℝ ℝ).flip TauCeti.negSqrtRay 0 ↔ _
    rw [TauCeti.subdifferential_negSqrtRay_zero]
    simp
  refine ⟨P, 0, hmin, fun hst ↦ ?_, fun hcr ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hst.1; rw [hsub_empty] at hv; exact hv
  · obtain ⟨v, _, hv⟩ := hcr; rw [hsub_empty] at hv; exact hv

end Witnesses

end PaperLib.Optimization
