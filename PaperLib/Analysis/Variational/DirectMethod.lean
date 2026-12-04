module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Lower Semicontinuity, Norm Coercivity, and Tonelli's Direct Method

This module develops weak sequential closure, weak sequential lower semicontinuity, norm
coercivity, Mazur's convex weak lower semicontinuity equivalence, and Tonelli's direct method in
reflexive real normed spaces, together with norm convergence under quadratic growth and midpoint
strong convexity.

## Main declarations

* `TauCeti.IsWeakSeqClosed`, `TauCeti.IsWeakSeqLowerSemicontinuousOn`,
  `TauCeti.IsWeakSeqLowerSemicontinuous`, `TauCeti.IsNormCoerciveOn`, `TauCeti.IsNormCoercive`,
  `TauCeti.isNormCoercive_iff_tendsto_cobounded`.
* `TauCeti.convex_sublevel_of_convex_epigraph`,
  `TauCeti.lowerSemicontinuous_iff_weakSpace_of_convex_epigraph`,
  `TauCeti.isWeakSeqLowerSemicontinuous_iff_lowerSemicontinuous_of_convex_epigraph`,
  `IsClosed.isWeakSeqClosed_of_convex`, `ConvexOn.isWeakSeqLowerSemicontinuousOn_coe`.
* `TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace`,
  `TauCeti.isClosed_setOf_isMinOn`, `TauCeti.convex_setOf_isMinOn`,
  `TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn`,
  `TauCeti.iInf_ne_bot_of_isWeakSeqLowerSemicontinuousOn`,
  `TauCeti.exists_isMinOn_of_convex_epigraph`, `TauCeti.isCompact_toWeakSpace_setOf_isMinOn`,
  `TauCeti.existsUnique_isMinOn_of_strictConvexOn`, `TauCeti.tendsto_toWeakSpace_of_strictConvexOn`,
  `TauCeti.existsUnique_isMinOn_of_quadratic_growth`, `TauCeti.tendsto_of_quadratic_growth`,
  `TauCeti.quadratic_growth_of_midpoint_strong_convex`,
  `TauCeti.tendsto_of_midpoint_strong_convex`.
* `TauCeti.exists_nontrivial_hilbert_direct_method_witness`,
  `TauCeti.exists_not_weakSeqClosed_and_not_lsc_and_not_coercive`,
  `TauCeti.exp_neg_not_isNormCoercive_and_no_minimizer`,
  `TauCeti.tendsto_toWeakSpace_lp_single_two`,
  `TauCeti.one_sub_norm_l2_not_isWeakSeqLowerSemicontinuousOn`.
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-! ### Weak sequential closure and weak sequential lower semicontinuity -/

section WeakSequential

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `C` of a real seminormed space `E` is sequentially weakly closed if it contains every
weak limit `x : E` of every sequence in `C`. -/
def IsWeakSeqClosed (C : Set E) : Prop :=
  ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) →
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) → x ∈ C

/-- Definitional characterization of `IsWeakSeqClosed C` via weakly convergent sequences. -/
theorem isWeakSeqClosed_def (C : Set E) :
    IsWeakSeqClosed C ↔ ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) →
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) → x ∈ C := Iff.rfl

/-- Simp characterization of `IsWeakSeqClosed C` via weak sequential limits in `C`. -/
@[simp, grind =]
theorem isWeakSeqClosed_iff {C : Set E} :
    IsWeakSeqClosed C ↔ ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) →
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) → x ∈ C := Iff.rfl

/-- An extended-real functional `φ : E → EReal` is sequentially weakly lower semicontinuous on
`C ⊆ E` if `φ x ≤ liminf_{n → ∞} φ (u n)` whenever `x ∈ C`, `u n ∈ C`, and `u_n ⇀ x`. -/
def IsWeakSeqLowerSemicontinuousOn (φ : E → EReal) (C : Set E) : Prop :=
  ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃u : ℕ → E⦄, (∀ n, u n ∈ C) →
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
    φ x ≤ liminf (fun n ↦ φ (u n)) atTop

/-- Definitional characterization of `IsWeakSeqLowerSemicontinuousOn φ C`. -/
theorem isWeakSeqLowerSemicontinuousOn_def (φ : E → EReal) (C : Set E) :
    IsWeakSeqLowerSemicontinuousOn φ C ↔ ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃u : ℕ → E⦄, (∀ n, u n ∈ C) →
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      φ x ≤ liminf (fun n ↦ φ (u n)) atTop := Iff.rfl

/-- Simp characterization of `IsWeakSeqLowerSemicontinuousOn φ C` via weak sequential `liminf`. -/
@[simp, grind =]
theorem isWeakSeqLowerSemicontinuousOn_iff {φ : E → EReal} {C : Set E} :
    IsWeakSeqLowerSemicontinuousOn φ C ↔ ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃u : ℕ → E⦄, (∀ n, u n ∈ C) →
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      φ x ≤ liminf (fun n ↦ φ (u n)) atTop := Iff.rfl

/-- An extended-real functional `φ : E → EReal` is sequentially weakly lower semicontinuous if
`φ x ≤ liminf_{n → ∞} φ (u n)` whenever `u` converges weakly to `x` in `E`. -/
def IsWeakSeqLowerSemicontinuous (φ : E → EReal) : Prop :=
  ∀ ⦃x : E⦄ ⦃u : ℕ → E⦄,
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
    φ x ≤ liminf (fun n ↦ φ (u n)) atTop

/-- Definitional characterization of `IsWeakSeqLowerSemicontinuous φ`. -/
theorem isWeakSeqLowerSemicontinuous_def (φ : E → EReal) :
    IsWeakSeqLowerSemicontinuous φ ↔ ∀ ⦃x : E⦄ ⦃u : ℕ → E⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      φ x ≤ liminf (fun n ↦ φ (u n)) atTop := Iff.rfl

/-- Simp characterization of `IsWeakSeqLowerSemicontinuous φ` via weak sequential `liminf`. -/
@[simp, grind =]
theorem isWeakSeqLowerSemicontinuous_iff {φ : E → EReal} :
    IsWeakSeqLowerSemicontinuous φ ↔ ∀ ⦃x : E⦄ ⦃u : ℕ → E⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      φ x ≤ liminf (fun n ↦ φ (u n)) atTop := Iff.rfl

/-- Sequential weak lower semicontinuity on `Set.univ` equals global sequential weak LSC. -/
theorem isWeakSeqLowerSemicontinuousOn_univ {φ : E → EReal} :
    IsWeakSeqLowerSemicontinuousOn φ univ ↔ IsWeakSeqLowerSemicontinuous φ := by simp

/-- The empty set is sequentially weakly closed. -/
theorem isWeakSeqClosed_empty : IsWeakSeqClosed (∅ : Set E) := fun _ _ hu ↦ False.elim (hu 0)

/-- The whole space `Set.univ` is sequentially weakly closed. -/
theorem isWeakSeqClosed_univ : IsWeakSeqClosed (univ : Set E) := fun _ _ _ _ ↦ mem_univ _

/-- Binary intersection preserves sequential weak closure. -/
theorem IsWeakSeqClosed.inter {C D : Set E} (hC : IsWeakSeqClosed C) (hD : IsWeakSeqClosed D) :
    IsWeakSeqClosed (C ∩ D) :=
  fun _ _ hu hlim ↦ ⟨hC (fun n ↦ (hu n).1) hlim, hD (fun n ↦ (hu n).2) hlim⟩

/-- Arbitrary indexed intersection preserves sequential weak closure. -/
theorem isWeakSeqClosed_iInter {ι : Sort*} {C : ι → Set E}
    (hC : ∀ i, IsWeakSeqClosed (C i)) : IsWeakSeqClosed (⋂ i, C i) :=
  fun _ _ hu hlim ↦ mem_iInter.mpr fun i ↦ hC i (fun n ↦ mem_iInter.mp (hu n) i) hlim

/-- Every sequentially weakly closed subset of a seminormed space is norm-closed. -/
theorem IsWeakSeqClosed.isClosed {C : Set E} (hC : IsWeakSeqClosed C) : IsClosed C :=
  isSeqClosed_iff_isClosed.mp fun _ x hu hlim ↦
    hC hu (((toWeakSpaceCLM ℝ E).continuous.tendsto x).comp hlim)

/-- Global sequential weak lower semicontinuity restricts to any subset `C ⊆ E`. -/
theorem IsWeakSeqLowerSemicontinuous.isWeakSeqLowerSemicontinuousOn {φ : E → EReal}
    (hφ : IsWeakSeqLowerSemicontinuous φ) (C : Set E) : IsWeakSeqLowerSemicontinuousOn φ C :=
  fun _ _ _ _ hlim ↦ hφ hlim

/-- Sequential weak lower semicontinuity on sets is anti-monotone in the domain set. -/
theorem IsWeakSeqLowerSemicontinuousOn.mono {φ : E → EReal} {C D : Set E}
    (hφ : IsWeakSeqLowerSemicontinuousOn φ D) (hCD : C ⊆ D) : IsWeakSeqLowerSemicontinuousOn φ C :=
  fun _ hx _ hu hlim ↦ hφ (hCD hx) (fun n ↦ hCD (hu n)) hlim

/-- Every constant functional is sequentially weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_const (c : EReal) :
    IsWeakSeqLowerSemicontinuous (fun _ : E ↦ c) := fun _ _ _ ↦ by simp [liminf_const]

/-- Binary pointwise supremum preserves sequential weak lower semicontinuity. -/
theorem IsWeakSeqLowerSemicontinuous.sup {φ ψ : E → EReal}
    (hφ : IsWeakSeqLowerSemicontinuous φ) (hψ : IsWeakSeqLowerSemicontinuous ψ) :
    IsWeakSeqLowerSemicontinuous (fun x ↦ φ x ⊔ ψ x) := fun _ _ hlim ↦ sup_le
  ((hφ hlim).trans (liminf_le_liminf (Eventually.of_forall fun _ ↦ le_sup_left)))
  ((hψ hlim).trans (liminf_le_liminf (Eventually.of_forall fun _ ↦ le_sup_right)))

/-- Arbitrary indexed pointwise supremum preserves sequential weak lower semicontinuity. -/
theorem isWeakSeqLowerSemicontinuous_iSup {ι : Type*} {φ : ι → E → EReal}
    (hφ : ∀ i, IsWeakSeqLowerSemicontinuous (φ i)) :
    IsWeakSeqLowerSemicontinuous (fun x ↦ ⨆ i, φ i x) := fun _ u hlim ↦
  (iSup_mono fun i ↦ hφ i hlim).trans (iSup_liminf_le_liminf_iSup (u := fun i n ↦ φ i (u n)))

/-- Pointwise addition of extended-real functionals preserves sequential weak lower semicontinuity
(in `EReal`, `⊥ + ⊤ = ⊥` makes `EReal.le_liminf_add` hold unconditionally, covering all pairs
avoiding `⊥ + ⊤`). -/
theorem IsWeakSeqLowerSemicontinuous.add {φ ψ : E → EReal}
    (hφ : IsWeakSeqLowerSemicontinuous φ) (hψ : IsWeakSeqLowerSemicontinuous ψ) :
    IsWeakSeqLowerSemicontinuous (fun x ↦ φ x + ψ x) :=
  fun _ _ hlim ↦ (add_le_add (hφ hlim) (hψ hlim)).trans EReal.le_liminf_add

/-- Nonnegative real scaling preserves sequential weak lower semicontinuity. -/
theorem IsWeakSeqLowerSemicontinuous.const_mul {φ : E → EReal}
    (hφ : IsWeakSeqLowerSemicontinuous φ) {c : ℝ} (hc : 0 ≤ c) :
    IsWeakSeqLowerSemicontinuous (fun x ↦ (c : EReal) * φ x) := fun _ _ hlim ↦ by
  rw [EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c)]
  exact mul_le_mul_of_nonneg_left (hφ hlim) (EReal.coe_nonneg.mpr hc)

/-- Every continuous linear functional `ℓ : StrongDual ℝ E`, coerced into `EReal`, is sequentially
weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_coe_strongDual (ℓ : StrongDual ℝ E) :
    IsWeakSeqLowerSemicontinuous (fun x ↦ (ℓ x : EReal)) := fun x _ hlim ↦
  (((continuous_coe_real_ereal.tendsto (ℓ x)).comp
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim ℓ)).liminf_eq).ge

end WeakSequential

/-! ### Norm coercivity and coboundedness -/

section NormCoercivity

variable {E : Type*} [SeminormedAddCommGroup E]

/-- An extended-real functional `φ : E → EReal` is norm-coercive on `C ⊆ E` if every real sublevel
set `{x ∈ C | φ x ≤ t}` (`t : ℝ`) is norm-bounded. -/
def IsNormCoerciveOn (φ : E → EReal) (C : Set E) : Prop := ∀ t : ℝ, IsBounded {x ∈ C | φ x ≤ t}

/-- Definitional characterization of `IsNormCoerciveOn φ C` via bounded real sublevel sets. -/
theorem isNormCoerciveOn_def (φ : E → EReal) (C : Set E) :
    IsNormCoerciveOn φ C ↔ ∀ t : ℝ, IsBounded {x ∈ C | φ x ≤ t} := Iff.rfl

/-- Simp characterization of `IsNormCoerciveOn φ C` via bounded real sublevel sets in `C`. -/
@[simp, grind =]
theorem isNormCoerciveOn_iff {φ : E → EReal} {C : Set E} :
    IsNormCoerciveOn φ C ↔ ∀ t : ℝ, IsBounded {x ∈ C | φ x ≤ t} := Iff.rfl

/-- An extended-real functional `φ : E → EReal` is norm-coercive if every real sublevel set
`{x : E | φ x ≤ t}` (`t : ℝ`) is norm-bounded. -/
def IsNormCoercive (φ : E → EReal) : Prop := ∀ t : ℝ, IsBounded {x : E | φ x ≤ t}

/-- Definitional characterization of `IsNormCoercive φ` via bounded real sublevel sets. -/
theorem isNormCoercive_def (φ : E → EReal) :
    IsNormCoercive φ ↔ ∀ t : ℝ, IsBounded {x : E | φ x ≤ t} := Iff.rfl

/-- Simp characterization of `IsNormCoercive φ` via bounded real sublevel sets. -/
@[simp, grind =]
theorem isNormCoercive_iff {φ : E → EReal} :
    IsNormCoercive φ ↔ ∀ t : ℝ, IsBounded {x : E | φ x ≤ t} := Iff.rfl

/-- Norm coercivity on `Set.univ` coincides with global norm coercivity. -/
theorem isNormCoerciveOn_univ {φ : E → EReal} :
    IsNormCoerciveOn φ univ ↔ IsNormCoercive φ := by simp

/-- Global norm coercivity restricts to any subset `C ⊆ E`. -/
theorem IsNormCoercive.isNormCoerciveOn {φ : E → EReal} (hφ : IsNormCoercive φ) (C : Set E) :
    IsNormCoerciveOn φ C := fun t ↦ (hφ t).subset fun _ hx ↦ hx.2

/-- Pointwise dominance preserves norm coercivity on `C`. -/
theorem IsNormCoerciveOn.mono {φ ψ : E → EReal} {C : Set E}
    (hφ : IsNormCoerciveOn φ C) (hle : ∀ x ∈ C, φ x ≤ ψ x) : IsNormCoerciveOn ψ C :=
  fun t ↦ (hφ t).subset fun x hx ↦ ⟨hx.1, (hle x hx.1).trans hx.2⟩

/-- Pointwise dominance preserves global norm coercivity. -/
theorem IsNormCoercive.mono {φ ψ : E → EReal}
    (hφ : IsNormCoercive φ) (hle : ∀ x, φ x ≤ ψ x) : IsNormCoercive ψ :=
  fun t ↦ (hφ t).subset fun x hx ↦ (hle x).trans hx

/-- An extended-real functional `φ : E → EReal` is norm-coercive if and only if `φ(x) → +∞` along
the cobounded filter `Bornology.cobounded E`. -/
theorem isNormCoercive_iff_tendsto_cobounded {φ : E → EReal} :
    IsNormCoercive φ ↔ Tendsto φ (cobounded E) (𝓝 (⊤ : EReal)) := by
  rw [tendsto_def]
  refine ⟨fun hφ s hs ↦ ?_, fun hlim t ↦ isBounded_def.mpr ?_⟩
  · obtain ⟨t, hat⟩ := EReal.mem_nhds_top_iff.mp hs
    filter_upwards [isBounded_def.mp (hφ t)] with x hx using hat (by simpa using hx)
  · filter_upwards [hlim _ (Ioi_mem_nhds (EReal.coe_lt_top t))] with x hx
    simpa using not_le_of_gt (show (t : EReal) < φ x from hx)

/-- Linear or superlinear norm growth `φ x ≥ α * ‖x‖ ^ p - β` (`α > 0`, `p ≥ 1`) on `C` implies
norm coercivity on `C`. -/
theorem isNormCoerciveOn_of_rpow_norm_le {φ : E → EReal} {C : Set E} {α β p : ℝ}
    (hα : 0 < α) (hp : 1 ≤ p)
    (hgrowth : ∀ x ∈ C, ((α * ‖x‖ ^ p - β : ℝ) : EReal) ≤ φ x) : IsNormCoerciveOn φ C := by
  refine fun t ↦ isBounded_iff_forall_norm_le.mpr ⟨max 1 ((t + β) / α), fun x hx ↦ ?_⟩
  rcases le_or_gt ‖x‖ 1 with hle | hgt
  · exact hle.trans (le_max_left _ _)
  · have hbound : α * ‖x‖ ^ p - β ≤ t := EReal.coe_le_coe_iff.mp ((hgrowth x hx.1).trans hx.2)
    have h1le : ‖x‖ ≤ ‖x‖ ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hp
    exact (h1le.trans ((le_div_iff₀ hα).mpr (by linarith))).trans (le_max_right _ _)

/-- Global linear or superlinear norm growth `φ x ≥ α * ‖x‖ ^ p - β` (`α > 0`, `p ≥ 1`) implies
norm coercivity. -/
theorem isNormCoercive_of_rpow_norm_le {φ : E → EReal} {α β p : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hgrowth : ∀ x : E, ((α * ‖x‖ ^ p - β : ℝ) : EReal) ≤ φ x) : IsNormCoercive φ :=
  isNormCoerciveOn_univ.mp (isNormCoerciveOn_of_rpow_norm_le hα hp fun x _ ↦ hgrowth x)

end NormCoercivity

section SuperlinearDualPerturbation

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under strictly superlinear growth `φ x ≥ α * ‖x‖ ^ p - β` (`α > 0`, `p > 1`), perturbing `φ`
by any continuous linear functional `ℓ : StrongDual ℝ E` preserves norm coercivity on `C`. -/
theorem isNormCoerciveOn_add_strongDual_of_rpow_norm_le {φ : E → EReal} {C : Set E} {α β p : ℝ}
    (hα : 0 < α) (hp : 1 < p)
    (hgrowth : ∀ x ∈ C, ((α * ‖x‖ ^ p - β : ℝ) : EReal) ≤ φ x) (ℓ : StrongDual ℝ E) :
    IsNormCoerciveOn (fun x ↦ φ x + (ℓ x : EReal)) C := by
  have hlim : Tendsto (fun r : ℝ ↦ (α / 2) * r ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).const_mul_atTop (half_pos hα)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop ‖ℓ‖)
  set R₀ := max 1 R
  refine isNormCoerciveOn_of_rpow_norm_le (half_pos hα) hp.le (β := β + ‖ℓ‖ * R₀) fun x hx ↦ ?_
  have habs : |ℓ x| ≤ ‖ℓ‖ * ‖x‖ := by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm x
  have hscalar : (α / 2) * ‖x‖ ^ p - (β + ‖ℓ‖ * R₀) ≤ (α * ‖x‖ ^ p - β) + ℓ x := by
    rcases le_or_gt ‖x‖ R₀ with hsmall | hlarge
    · have hmul : ‖ℓ‖ * ‖x‖ ≤ ‖ℓ‖ * R₀ := mul_le_mul_of_nonneg_left hsmall (norm_nonneg ℓ)
      have hpos_pow : 0 ≤ (α / 2) * ‖x‖ ^ p := by positivity
      linarith [neg_abs_le (ℓ x)]
    · have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 R).trans hlarge.le)
      have hR_le : ‖ℓ‖ ≤ (α / 2) * ‖x‖ ^ (p - 1) := hR ‖x‖ ((le_max_right 1 R).trans hlarge.le)
      have hmul : ‖ℓ‖ * ‖x‖ ≤ (α / 2) * ‖x‖ ^ p := by
        calc ‖ℓ‖ * ‖x‖ ≤ ((α / 2) * ‖x‖ ^ (p - 1)) * ‖x‖ :=
              mul_le_mul_of_nonneg_right hR_le hx_pos.le
          _ = (α / 2) * (‖x‖ ^ (p - 1) * ‖x‖ ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
          _ = (α / 2) * ‖x‖ ^ p := by rw [← Real.rpow_add hx_pos, sub_add_cancel]
      have hR₀ : 0 ≤ ‖ℓ‖ * R₀ := mul_nonneg (norm_nonneg ℓ) (zero_le_one.trans (le_max_left 1 R))
      linarith [neg_abs_le (ℓ x)]
  exact (EReal.coe_le_coe_iff.mpr hscalar).trans
    ((EReal.coe_add _ _).trans_le (add_le_add (hgrowth x hx) le_rfl))

/-- Global superlinear norm-coercivity under perturbation by any `ℓ : StrongDual ℝ E` (`p > 1`). -/
theorem isNormCoercive_add_strongDual_of_rpow_norm_le {φ : E → EReal} {α β p : ℝ}
    (hα : 0 < α) (hp : 1 < p)
    (hgrowth : ∀ x : E, ((α * ‖x‖ ^ p - β : ℝ) : EReal) ≤ φ x) (ℓ : StrongDual ℝ E) :
    IsNormCoercive (fun x ↦ φ x + (ℓ x : EReal)) :=
  isNormCoerciveOn_univ.mp
    (isNormCoerciveOn_add_strongDual_of_rpow_norm_le hα hp (fun x _ ↦ hgrowth x) ℓ)

end SuperlinearDualPerturbation

/-! ### Mazur's convex weak lower semicontinuity equivalence -/

section SublevelConvexity

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Every extended-real sublevel `{x : E | φ x ≤ a}` (`a : EReal`, including `⊤` and `⊥`) of a
functional `φ : E → EReal` with convex real epigraph `{p : E × ℝ | φ p.1 ≤ p.2}` is convex. -/
theorem convex_sublevel_of_convex_epigraph {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (a : EReal) : Convex ℝ {x : E | φ x ≤ a} := by
  have hreal (r : ℝ) : Convex ℝ {x : E | φ x ≤ (r : EReal)} := fun x hx y hy s t hs ht hst ↦ by
    have hmem := hconv (x := (x, r)) (y := (y, r)) hx hy hs ht hst
    have hsr : s * r + t * r = r := by linear_combination r * hst
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hsr, mem_ofPred_eq] using hmem
  induction a with
  | top =>
    have huniv : {x : E | φ x ≤ ⊤} = univ := by simp
    exact huniv ▸ convex_univ
  | coe r => exact hreal r
  | bot =>
    have hbot_eq : {x : E | φ x ≤ ⊥} = ⋂ n : ℕ, {x : E | φ x ≤ (-(n : ℝ) : EReal)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, le_bot_iff]
      refine ⟨fun hx n ↦ hx ▸ bot_le, fun hx ↦ ?_⟩
      induction hφx : φ x with
      | bot => rfl
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_gt (-r)
        linarith [EReal.coe_le_coe_iff.mp (hφx ▸ hx n)]
      | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top (-(0 : ℕ) : ℝ)) (hφx ▸ hx 0))
    exact hbot_eq ▸ convex_iInter fun n ↦ hreal (-(n : ℝ))

end SublevelConvexity

section MazurWeakLSC

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma lowerSemicontinuous_of_comp_toWeakSpace_symm {φ : E → EReal}
    (h : LowerSemicontinuous (fun w : WeakSpace ℝ E ↦ φ ((toWeakSpace ℝ E).symm w))) :
    LowerSemicontinuous φ := by
  simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace, LinearEquiv.symm_apply_apply] using
    h.comp (toWeakSpaceCLM ℝ E).continuous

/-- **Mazur's convex weak lower semicontinuity equivalence (part i).** For `φ : E → EReal` with
convex real epigraph, norm lower semicontinuity and weak lower semicontinuity on `WeakSpace ℝ E`
are equivalent. -/
theorem lowerSemicontinuous_iff_weakSpace_of_convex_epigraph {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) :
    LowerSemicontinuous φ ↔
      LowerSemicontinuous (fun w : WeakSpace ℝ E ↦ φ ((toWeakSpace ℝ E).symm w)) := by
  refine ⟨fun hlsc ↦ ?_, lowerSemicontinuous_of_comp_toWeakSpace_symm⟩
  have hquasi : QuasiconvexOn ℝ univ φ := fun a ↦ by
    simpa only [mem_univ, true_and] using convex_sublevel_of_convex_epigraph hconv a
  exact hquasi.lowerSemicontinuous_comp_toWeakSpace_symm hlsc

/-- Weak topological lower semicontinuity implies sequential weak lower semicontinuity. -/
theorem isWeakSeqLowerSemicontinuous_of_weakSpace {φ : E → EReal}
    (h : LowerSemicontinuous (fun w : WeakSpace ℝ E ↦ φ ((toWeakSpace ℝ E).symm w))) :
    IsWeakSeqLowerSemicontinuous φ := fun x u hlim ↦ by
  set g : WeakSpace ℝ E → EReal := fun w ↦ φ ((toWeakSpace ℝ E).symm w)
  have hcomp : liminf g (Filter.map (fun n ↦ toWeakSpace ℝ E (u n)) atTop) =
      liminf (fun n ↦ φ (u n)) atTop := by
    simp [Filter.liminf, Filter.limsInf, Filter.map_map, Function.comp_def, g]
  simpa only [g, LinearEquiv.symm_apply_apply, hcomp] using
    (h.le_liminf (toWeakSpace ℝ E x)).trans (liminf_le_liminf_of_le hlim)

/-- Every norm-lower-semicontinuous `φ : E → EReal` with convex real epigraph is sequentially
weakly lower semicontinuous. -/
theorem _root_.LowerSemicontinuous.isWeakSeqLowerSemicontinuous_of_convex_epigraph {φ : E → EReal}
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) :
    IsWeakSeqLowerSemicontinuous φ :=
  isWeakSeqLowerSemicontinuous_of_weakSpace
    ((lowerSemicontinuous_iff_weakSpace_of_convex_epigraph hconv).mp hlsc)

/-- Every sequentially weakly lower semicontinuous functional on a seminormed space is
norm-lower-semicontinuous, since norm convergence implies weak convergence and seminormed spaces
are first-countable. -/
theorem IsWeakSeqLowerSemicontinuous.lowerSemicontinuous {φ : E → EReal}
    (hφ : IsWeakSeqLowerSemicontinuous φ) : LowerSemicontinuous φ :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ isSeqClosed_iff_isClosed.mp
    fun _ x hu hlim ↦ (hφ (((toWeakSpaceCLM ℝ E).continuous.tendsto x).comp hlim)).trans
      ((liminf_le_liminf (Eventually.of_forall hu)).trans_eq (liminf_const a))

/-- For `φ : E → EReal` with convex real epigraph, sequential weak lower semicontinuity is
equivalent to norm lower semicontinuity. -/
theorem isWeakSeqLowerSemicontinuous_iff_lowerSemicontinuous_of_convex_epigraph {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) :
    IsWeakSeqLowerSemicontinuous φ ↔ LowerSemicontinuous φ :=
  ⟨IsWeakSeqLowerSemicontinuous.lowerSemicontinuous,
    fun hlsc ↦ hlsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hconv⟩

/-- **Mazur's convex weak lower semicontinuity theorem (part ii, sets).** Every norm-closed convex
subset of a real seminormed space is sequentially weakly closed. -/
theorem _root_.IsClosed.isWeakSeqClosed_of_convex {C : Set E}
    (hC : IsClosed C) (hconv : Convex ℝ C) : IsWeakSeqClosed C :=
  fun _ _ hu hlim ↦ hconv.mem_of_tendsto_weak hC hu hlim

/-- **Mazur's convex weak lower semicontinuity theorem (part ii, functionals).** Every real-valued
function `f : E → ℝ` that is convex and norm-lower-semicontinuous on a norm-closed subset `C` is
sequentially weakly lower semicontinuous on `C`. -/
theorem _root_.ConvexOn.isWeakSeqLowerSemicontinuousOn_coe {C : Set E} {f : E → ℝ}
    (hf_conv : ConvexOn ℝ C f) (hC : IsClosed C) (hf_lsc : LowerSemicontinuousOn f C) :
    IsWeakSeqLowerSemicontinuousOn (fun x ↦ (f x : EReal)) C := by
  classical
  let φ : E → EReal := fun x ↦ if x ∈ C then (f x : EReal) else ⊤
  have hφ_lsc : LowerSemicontinuous φ := lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ by
    induction a with
    | top =>
      have huniv : φ ⁻¹' Iic ⊤ = univ := by simp
      exact huniv ▸ isClosed_univ
    | bot =>
      have hempty : φ ⁻¹' Iic ⊥ = ∅ := by
        ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
        exact TauCeti.ite_ne_bot x
      exact hempty ▸ isClosed_empty
    | coe r =>
      obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hf_lsc r
      have hsub : φ ⁻¹' Iic (r : EReal) = C ∩ f ⁻¹' Iic r := by
        ext x; by_cases hx : x ∈ C <;> simp [φ, hx]
      exact (hsub.trans hv_eq) ▸ hC.inter hv_closed
  have hφ_weak := hφ_lsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph
    (TauCeti.convexOn_iff_convex_epigraph_ite.mp hf_conv)
  intro x hx u hu hlim
  have hux (n : ℕ) : φ (u n) = (f (u n) : EReal) := by simp [φ, hu n]
  have hxx : φ x = (f x : EReal) := by simp [φ, hx]
  simpa only [hxx, hux] using hφ_weak hlim

/-- Real-valued sequential `liminf` form of Mazur's theorem on a norm-closed convex set `C`,
when `f ∘ u` is cobounded under `(· ≥ ·)`. -/
theorem _root_.ConvexOn.le_liminf_of_tendsto_toWeakSpace {C : Set E} {f : E → ℝ}
    (hf_conv : ConvexOn ℝ C f) (hC : IsClosed C) (hf_lsc : LowerSemicontinuousOn f C)
    {x : E} (hx : x ∈ C) {u : ℕ → E} (huC : ∀ n, u n ∈ C)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ f (u n))) :
    f x ≤ liminf (fun n ↦ f (u n)) atTop := by
  have hereal := (hf_conv.isWeakSeqLowerSemicontinuousOn_coe hC hf_lsc) hx huC hlim
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : ((f x - ε : ℝ) : EReal) < liminf (fun n ↦ (f (u n) : EReal)) atTop :=
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self (f x) hε)).trans_le hereal
  have hev : ∀ᶠ n in atTop, f x - ε ≤ f (u n) :=
    (eventually_lt_of_lt_liminf hlt).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le
  linarith [le_liminf_of_le hcobdd hev]

/-- The norm `x ↦ (‖x‖ : EReal)` is sequentially weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_norm :
    IsWeakSeqLowerSemicontinuous (fun x : E ↦ (‖x‖ : EReal)) :=
  isWeakSeqLowerSemicontinuousOn_univ.mp <|
    convexOn_univ_norm.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      (continuous_norm.lowerSemicontinuous.lowerSemicontinuousOn univ)

/-- Weak limits do not increase norms: if `u_n ⇀ x`, then `‖x‖ ≤ liminf_{n → ∞} ‖u_n‖`. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace {x : E} {u : ℕ → E}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    ‖x‖ ≤ liminf (fun n ↦ ‖u n‖) atTop := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  exact convexOn_univ_norm.le_liminf_of_tendsto_toWeakSpace isClosed_univ
    (continuous_norm.lowerSemicontinuous.lowerSemicontinuousOn univ) (mem_univ x)
    (fun n ↦ mem_univ (u n)) hlim
    (IsCoboundedUnder.of_frequently_le (a := M)
      (Frequently.of_forall fun n ↦ hM (u n) (mem_range_self n)))

/-- For every `p ≥ 1`, `x ↦ ((‖x‖ ^ p : ℝ) : EReal)` is sequentially weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_rpow_norm {p : ℝ} (hp : 1 ≤ p) :
    IsWeakSeqLowerSemicontinuous (fun x : E ↦ ((‖x‖ ^ p : ℝ) : EReal)) := by
  have hconv : ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ p) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
    (Real.rpow_le_rpow (norm_nonneg _)
      (convexOn_univ_norm.2 (mem_univ x) (mem_univ y) ha hb hab) (zero_le_one.trans hp)).trans
      ((convexOn_rpow hp).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)⟩
  have hcont : Continuous (fun x : E ↦ ‖x‖ ^ p) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)
  exact isWeakSeqLowerSemicontinuousOn_univ.mp (hconv.isWeakSeqLowerSemicontinuousOn_coe
    isClosed_univ (hcont.lowerSemicontinuous.lowerSemicontinuousOn univ))

/-- For every `p ≥ 1` and `u_n ⇀ x`, `‖x‖ ^ p ≤ liminf_{n → ∞} ‖u_n‖ ^ p`. -/
theorem rpow_norm_le_liminf_of_tendsto_toWeakSpace {p : ℝ} (hp : 1 ≤ p) {x : E} {u : ℕ → E}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    ‖x‖ ^ p ≤ liminf (fun n ↦ ‖u n‖ ^ p) atTop := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖ ^ p) :=
    IsCoboundedUnder.of_frequently_le (a := (max M 0) ^ p) <| Frequently.of_forall fun n ↦
      Real.rpow_le_rpow (norm_nonneg _)
        ((hM (u n) (mem_range_self n)).trans (le_max_left M 0)) (zero_le_one.trans hp)
  have hereal := isWeakSeqLowerSemicontinuous_rpow_norm hp hlim
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : ((‖x‖ ^ p - ε : ℝ) : EReal) < liminf (fun n ↦ ((‖u n‖ ^ p : ℝ) : EReal)) atTop :=
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)).trans_le hereal
  have hev : ∀ᶠ n in atTop, ‖x‖ ^ p - ε ≤ ‖u n‖ ^ p :=
    (eventually_lt_of_lt_liminf hlt).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le
  linarith [le_liminf_of_le hcobdd hev]

end MazurWeakLSC

/-! ### Reflexivity of Hilbert spaces and Tonelli's direct method -/

/-- Every complete real inner product space is reflexive: `NormedSpace.inclusionInDoubleDual ℝ H`
is surjective via Fréchet–Riesz (`InnerProductSpace.toDual`). -/
theorem surjective_inclusionInDoubleDual_of_innerProductSpace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := fun Φ ↦ by
  let D := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H := Φ.comp D.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨D.symm ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨y, rfl⟩ := D.surjective f
  exact InnerProductSpace.toDual_apply_apply.trans
    ((real_inner_comm (D.symm ψ) y).trans InnerProductSpace.toDual_symm_apply)

private lemma setOf_isMinOn_eq_sublevel {α : Type*} {C : Set α} {φ : α → EReal} :
    {x ∈ C | IsMinOn φ C x} = {x ∈ C | φ x ≤ ⨅ y ∈ C, φ y} := by
  ext x; simp only [mem_ofPred_eq, isMinOn_iff, le_iInf₂_iff]

/-- The minimizer set `{x ∈ C | IsMinOn φ C x}` is closed whenever `C` is closed and `φ` is lower
semicontinuous on `C`. -/
theorem isClosed_setOf_isMinOn {α : Type*} [TopologicalSpace α] {C : Set α} {φ : α → EReal}
    (hC : IsClosed C) (hφ : LowerSemicontinuousOn φ C) : IsClosed {x ∈ C | IsMinOn φ C x} := by
  rw [setOf_isMinOn_eq_sublevel]
  obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hφ (⨅ y ∈ C, φ y)
  change IsClosed (C ∩ φ ⁻¹' Iic (⨅ y ∈ C, φ y))
  exact hv_eq ▸ hC.inter hv_closed

/-- The minimizer set `{x ∈ C | IsMinOn φ C x}` is convex whenever `C` is convex and `φ` has convex
real epigraph. -/
theorem convex_setOf_isMinOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {φ : E → EReal} (hC : Convex ℝ C) (hφ : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) :
    Convex ℝ {x ∈ C | IsMinOn φ C x} :=
  setOf_isMinOn_eq_sublevel ▸ hC.inter (convex_sublevel_of_convex_epigraph hφ (⨅ y ∈ C, φ y))

section TonelliReflexive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_antitone_gt_tendsto_ereal {m : EReal} (hm : m < ⊤) :
    ∃ c : ℕ → ℝ, Antitone c ∧ (∀ n, m < (c n : EReal)) ∧
      Tendsto (fun n ↦ (c n : EReal)) atTop (𝓝 m) := by
  induction m with
  | top => exact False.elim (lt_irrefl _ hm)
  | bot =>
    refine ⟨fun n ↦ -(n : ℝ), fun _ _ hij ↦ neg_le_neg (Nat.cast_le.mpr hij),
      fun _ ↦ EReal.bot_lt_coe _, tendsto_def.mpr fun s hs ↦ ?_⟩
    obtain ⟨y, hy⟩ := EReal.mem_nhds_bot_iff.mp hs
    obtain ⟨N, hN⟩ := exists_nat_gt (-y)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact hy (EReal.coe_lt_coe_iff.mpr (by linarith))
  | coe r =>
    refine ⟨fun n ↦ r + 1 / ((n : ℝ) + 1), fun _ _ hij ↦ by dsimp only; gcongr,
      fun _ ↦ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r (by positivity)), ?_⟩
    have hreal : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hreal
    exact (continuous_coe_real_ereal.tendsto r).comp hreal

/-- **Tonelli's direct method in reflexive normed spaces (part i, existence).** On a reflexive
real normed space `E`, if `C ⊆ E` is nonempty and sequentially weakly closed, `φ : E → EReal` is
sequentially weakly lower semicontinuous on `C`, and either `C` is norm-bounded or `φ` is
norm-coercive on `C`, then `φ` attains its global infimum on `C`. -/
theorem exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsWeakSeqClosed C)
    {φ : E → EReal} (hφ_lsc : IsWeakSeqLowerSemicontinuousOn φ C)
    (hcoerc : IsBounded C ∨ IsNormCoerciveOn φ C) :
    ∃ x₀ ∈ C, IsMinOn φ C x₀ ∧ ⨅ x ∈ C, φ x = φ x₀ := by
  set m : EReal := ⨅ x ∈ C, φ x
  by_cases hm_top : m = ⊤
  · obtain ⟨x₀, hx₀C⟩ := hC_ne
    have hmin : IsMinOn φ C x₀ := isMinOn_iff.mpr fun x hx ↦ le_top.trans (hm_top ▸ biInf_le φ hx)
    exact ⟨x₀, hx₀C, hmin, le_antisymm (biInf_le φ hx₀C) (le_iInf₂ fun x hx ↦ hmin hx)⟩
  · obtain ⟨c, hc_anti, hmc, hc_lim⟩ := exists_antitone_gt_tendsto_ereal (Ne.lt_top hm_top)
    have hex (n : ℕ) : ∃ u ∈ C, φ u < (c n : EReal) := by
      by_contra! hge; exact not_le_of_gt (hmc n) (le_iInf₂ hge)
    choose u huC huc using hex
    have hbdd : IsBounded (range u) := by
      rcases hcoerc with hB | hC_coerc
      · exact hB.subset (range_subset_iff.mpr huC)
      · exact (hC_coerc (c 0)).subset fun _ ⟨n, hn⟩ ↦
          hn ▸ ⟨huC n, (huc n).le.trans (EReal.coe_le_coe_iff.mpr (hc_anti (Nat.zero_le n)))⟩
    obtain ⟨x₀, σ, hσ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hE hbdd) (fun n ↦ mem_range_self n)
    have hx₀C : x₀ ∈ C := hC_closed (fun k ↦ huC (σ k)) hlim
    have hφx₀ : φ x₀ ≤ m := (hφ_lsc hx₀C (fun k ↦ huC (σ k)) hlim).trans
      ((liminf_le_liminf (Eventually.of_forall fun k ↦ (huc (σ k)).le)).trans_eq
        (hc_lim.comp hσ.tendsto_atTop).liminf_eq)
    have hmin : IsMinOn φ C x₀ := isMinOn_iff.mpr fun _ hx ↦ hφx₀.trans (biInf_le φ hx)
    exact ⟨x₀, hx₀C, hmin, le_antisymm (biInf_le φ hx₀C) hφx₀⟩

/-- On a reflexive real normed space `E`, if `C ⊆ E` is nonempty and sequentially weakly closed,
`φ : E → EReal` is sequentially weakly lower semicontinuous on `C`, either `C` is norm-bounded or
`φ` is norm-coercive on `C`, and `φ` never takes `⊥` on `C`, then `(⨅ x ∈ C, φ x) ≠ ⊥`. -/
theorem iInf_ne_bot_of_isWeakSeqLowerSemicontinuousOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsWeakSeqClosed C)
    {φ : E → EReal} (hφ_lsc : IsWeakSeqLowerSemicontinuousOn φ C)
    (hcoerc : IsBounded C ∨ IsNormCoerciveOn φ C)
    (hbot : ∀ x ∈ C, φ x ≠ ⊥) : (⨅ x ∈ C, φ x) ≠ ⊥ := by
  obtain ⟨x₀, hx₀C, -, h_eq⟩ :=
    exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hE hC_ne hC_closed hφ_lsc hcoerc
  exact h_eq.symm ▸ hbot x₀ hx₀C

/-- Convex norm-lower-semicontinuous specialization of Tonelli's existence theorem on a nonempty
norm-closed convex subset `C` of a reflexive real normed space `E`, under either boundedness of `C`
or norm-coercivity of `φ` on `C`. -/
theorem exists_isMinOn_of_convex_epigraph
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {φ : E → EReal} (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (hφ_lsc : LowerSemicontinuous φ)
    (hcoerc : IsBounded C ∨ IsNormCoerciveOn φ C) :
    ∃ x₀ ∈ C, IsMinOn φ C x₀ ∧ ⨅ x ∈ C, φ x = φ x₀ :=
  exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hE hC_ne
    (hC_closed.isWeakSeqClosed_of_convex hC_conv)
    ((hφ_lsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph
      hφ_conv).isWeakSeqLowerSemicontinuousOn C) hcoerc

/-- Under Tonelli's convex hypotheses (with `∃ x₁ ∈ C, φ x₁ ≠ ⊤` and `φ` never `⊥` on `C` in the
unbounded coercive case), the minimizer set `{x ∈ C | IsMinOn φ C x}` is norm-bounded and weakly
compact. -/
theorem isCompact_toWeakSpace_setOf_isMinOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {φ : E → EReal} (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (hφ_lsc : LowerSemicontinuous φ)
    (hcoerc : IsBounded C ∨
      (IsNormCoerciveOn φ C ∧ (∃ x₁ ∈ C, φ x₁ ≠ ⊤) ∧ ∀ x ∈ C, φ x ≠ ⊥)) :
    IsBounded {x ∈ C | IsMinOn φ C x} ∧
      IsCompact (toWeakSpace ℝ E '' {x ∈ C | IsMinOn φ C x}) := by
  have hM_closed := isClosed_setOf_isMinOn hC_closed (hφ_lsc.lowerSemicontinuousOn C)
  have hM_conv := convex_setOf_isMinOn hC_conv hφ_conv
  have hM_bdd : IsBounded {x ∈ C | IsMinOn φ C x} := by
    rcases hcoerc with hB | ⟨hC_coerc, ⟨x₁, hx₁C, hx₁_top⟩, hbot⟩
    · exact hB.subset fun _ hx ↦ hx.1
    · obtain ⟨x₀, hx₀C, -, h_eq⟩ := exists_isMinOn_of_convex_epigraph hE ⟨x₁, hx₁C⟩
        hC_closed hC_conv hφ_conv hφ_lsc (Or.inr hC_coerc)
      have hm_top : (⨅ y ∈ C, φ y) ≠ ⊤ := ((biInf_le φ hx₁C).trans_lt hx₁_top.lt_top).ne
      have hm_bot : (⨅ y ∈ C, φ y) ≠ ⊥ := h_eq.symm ▸ hbot x₀ hx₀C
      rw [setOf_isMinOn_eq_sublevel, ← EReal.coe_toReal hm_top hm_bot]
      exact hC_coerc (⨅ y ∈ C, φ y).toReal
  exact ⟨hM_bdd,
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE hM_closed hM_conv hM_bdd⟩

/-- **Tonelli's direct method (part ii, uniqueness).** A strictly convex, norm-lower-semicontinuous
function `f : E → ℝ` on a nonempty norm-closed convex subset `C` of a reflexive space `E`, under
either boundedness of `C` or norm-coercivity of `f` on `C`, admits a unique minimizer on `C`. -/
theorem existsUnique_isMinOn_of_strictConvexOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    {f : E → ℝ} (hf_strict : StrictConvexOn ℝ C f) (hf_lsc : LowerSemicontinuousOn f C)
    (hcoerc : IsBounded C ∨ IsNormCoerciveOn (fun x ↦ (f x : EReal)) C) :
    ∃! x₀ : E, x₀ ∈ C ∧ IsMinOn f C x₀ := by
  obtain ⟨x₀, hx₀C, hmin_ereal, -⟩ := exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hE hC_ne
    (hC_closed.isWeakSeqClosed_of_convex hf_strict.1)
    (hf_strict.convexOn.isWeakSeqLowerSemicontinuousOn_coe hC_closed hf_lsc) hcoerc
  have hmin : IsMinOn f C x₀ :=
    isMinOn_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin_ereal y hy)
  exact ⟨x₀, ⟨hx₀C, hmin⟩, fun y ⟨hyC, hymin⟩ ↦ hf_strict.eq_of_isMinOn hymin hmin hyC hx₀C⟩

/-- **Tonelli's direct method (part ii, Urysohn full weak convergence).** Under strict convexity on
a norm-closed subset `C` of a reflexive space `E`, every minimizing sequence `u` in `C` with
`f(u_n) → inf_{x ∈ C} f(x)` converges weakly to the unique minimizer `x₀ ∈ C`. -/
theorem tendsto_toWeakSpace_of_strictConvexOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {C : Set E} (hC_closed : IsClosed C)
    {f : E → ℝ} (hf_strict : StrictConvexOn ℝ C f) (hf_lsc : LowerSemicontinuousOn f C)
    (hcoerc : IsBounded C ∨ IsNormCoerciveOn (fun x ↦ (f x : EReal)) C)
    {x₀ : E} (hx₀ : x₀ ∈ C) (hmin : IsMinOn f C x₀) {u : ℕ → E} (huC : ∀ n, u n ∈ C)
    (hu_min : Tendsto (f ∘ u) atTop (𝓝 (sInf (f '' C)))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x₀)) := by
  have hinf_eq : sInf (f '' C) = f x₀ :=
    le_antisymm (csInf_le ⟨f x₀, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ isMinOn_iff.mp hmin y hy⟩
      ⟨x₀, hx₀, rfl⟩)
      (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ isMinOn_iff.mp hmin y hy)
  rw [hinf_eq] at hu_min
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  set v : ℕ → E := fun k ↦ u (ν (σ k))
  have hvC (k : ℕ) : v k ∈ C := huC (ν (σ k))
  have hv_lim : Tendsto (fun k ↦ f (v k)) atTop (𝓝 (f x₀)) := hu_min.comp hνσ.tendsto_atTop
  have hv_bdd : IsBounded (range v) := by
    rcases hcoerc with hB | hC_coerc
    · exact hB.subset (range_subset_iff.mpr hvC)
    · obtain ⟨K, hK⟩ := eventually_atTop.mp (hv_lim.eventually (Iio_mem_nhds (lt_add_one (f x₀))))
      have htail : IsBounded (v '' {k : ℕ | K ≤ k}) :=
        (hC_coerc (f x₀ + 1)).subset fun _ ⟨k, hk, h⟩ ↦
          h ▸ ⟨hvC k, EReal.coe_le_coe_iff.mpr (mem_Iio.mp (hK k hk)).le⟩
      exact (((finite_lt_nat K).image v).isBounded.union htail).subset fun _ ⟨k, hk⟩ ↦
        hk ▸ (lt_or_ge k K).imp (fun h ↦ ⟨k, h, rfl⟩) (fun h ↦ ⟨k, h, rfl⟩)
  obtain ⟨z, τ, hτ, hz_lim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hE hv_bdd) (fun k ↦ mem_range_self k)
  have hzC : z ∈ C := (hC_closed.isWeakSeqClosed_of_convex hf_strict.1) (fun j ↦ hvC (τ j)) hz_lim
  have hf_sub : Tendsto (fun j ↦ (f (v (τ j)) : EReal)) atTop (𝓝 (f x₀ : EReal)) :=
    ((continuous_coe_real_ereal.tendsto (f x₀)).comp hv_lim).comp hτ.tendsto_atTop
  have hfz_le : f z ≤ f x₀ := EReal.coe_le_coe_iff.mp <|
    ((hf_strict.convexOn.isWeakSeqLowerSemicontinuousOn_coe hC_closed hf_lsc)
      hzC (fun j ↦ hvC (τ j)) hz_lim).trans_eq hf_sub.liminf_eq
  have hz_min : IsMinOn f C z :=
    isMinOn_iff.mpr fun y hy ↦ hfz_le.trans (isMinOn_iff.mp hmin y hy)
  exact ⟨fun j ↦ σ (τ j), (hf_strict.eq_of_isMinOn hz_min hmin hzC hx₀) ▸ hz_lim⟩

end TonelliReflexive

/-! ### Quadratic growth, strong convexity, and norm convergence -/

section QuadraticGrowth

variable {X : Type*} [NormedAddCommGroup X]

/-- **Tonelli's direct method (part iii, uniqueness under quadratic growth).** If `x₀ ∈ S`
satisfies `f x - f x₀ ≥ (μ / 2) * ‖x - x₀‖ ^ 2` on `S` with `μ > 0`, then `x₀` is the unique
minimizer of `f` on `S`. -/
theorem existsUnique_isMinOn_of_quadratic_growth {S : Set X} {f : X → ℝ} {x₀ : X} {μ : ℝ}
    (hx₀ : x₀ ∈ S) (hμ : 0 < μ) (hquad : ∀ x ∈ S, (μ / 2) * ‖x - x₀‖ ^ 2 ≤ f x - f x₀) :
    IsMinOn f S x₀ ∧ ∃! y : X, y ∈ S ∧ IsMinOn f S y := by
  have hmin : IsMinOn f S x₀ := isMinOn_iff.mpr fun x hx ↦ by
    have hnonneg : 0 ≤ (μ / 2) * ‖x - x₀‖ ^ 2 := by positivity
    linarith [hquad x hx]
  refine ⟨hmin, x₀, ⟨hx₀, hmin⟩, fun y ⟨hyS, hymin⟩ ↦ ?_⟩
  have hmul : (μ / 2) * ‖y - x₀‖ ^ 2 ≤ 0 :=
    (hquad y hyS).trans (sub_nonpos.mpr (isMinOn_iff.mp hymin x₀ hx₀))
  have hsq_nonpos : ‖y - x₀‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm_zero : ‖y - x₀‖ = 0 := by nlinarith [sq_nonneg ‖y - x₀‖, norm_nonneg (y - x₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- **Tonelli's direct method (part iii, norm convergence under quadratic growth).** On any normed
additive group `X`, uniform quadratic growth `(μ / 2) * ‖x - x₀‖ ^ 2 ≤ f x - f x₀` (`μ > 0`) on `S`
forces every sequence `u` in `S` with `f (u n) → f x₀` to converge in norm to `x₀`. -/
theorem tendsto_of_quadratic_growth {S : Set X} {f : X → ℝ} {x₀ : X} {μ : ℝ}
    (hμ : 0 < μ) (hquad : ∀ x ∈ S, (μ / 2) * ‖x - x₀‖ ^ 2 ≤ f x - f x₀)
    {u : ℕ → X} (huS : ∀ n, u n ∈ S) (hu_min : Tendsto (f ∘ u) atTop (𝓝 (f x₀))) :
    Tendsto u atTop (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiff : Tendsto (fun n ↦ (2 / μ) * (f (u n) - f x₀)) atTop (𝓝 0) := by
    simpa using (hu_min.sub_const (f x₀)).const_mul (2 / μ)
  have hsq : Tendsto (fun n ↦ ‖u n - x₀‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith [hquad (u n) (huS n)]) hdiff
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end QuadraticGrowth

section StrongConvexity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Midpoint `μ`-strong convexity implies `(μ / 4)`-quadratic growth.** On a convex subset `S`
of a real normed space `X`, midpoint `μ`-strong convexity on `S` implies that every minimizer
`x₀ ∈ S` of `f` on `S` satisfies `(μ / 4) * ‖x - x₀‖ ^ 2 ≤ f x - f x₀` for all `x ∈ S`. -/
theorem quadratic_growth_of_midpoint_strong_convex {S : Set X} (hS : Convex ℝ S) {f : X → ℝ} {μ : ℝ}
    (hstrong : ∀ x ∈ S, ∀ y ∈ S,
      f ((1 / 2 : ℝ) • (x + y)) ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y - (μ / 8) * ‖x - y‖ ^ 2)
    {x₀ : X} (hx₀ : x₀ ∈ S) (hmin : IsMinOn f S x₀) :
    ∀ x ∈ S, (μ / 4) * ‖x - x₀‖ ^ 2 ≤ f x - f x₀ := fun x hx ↦ by
  have hmid_mem : (1 / 2 : ℝ) • (x + x₀) ∈ S := by
    rw [smul_add]; exact hS hx hx₀ (by positivity) (by positivity) (by norm_num)
  linarith [isMinOn_iff.mp hmin _ hmid_mem, hstrong x hx x₀ hx₀]

/-- Every minimizer `x₀ ∈ S` of a midpoint `μ`-strongly convex function (`μ > 0`) on a convex set
`S` is unique and attracts every minimizing sequence in `S` in the norm topology. -/
theorem tendsto_of_midpoint_strong_convex {S : Set X} (hS : Convex ℝ S)
    {f : X → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : ∀ x ∈ S, ∀ y ∈ S,
      f ((1 / 2 : ℝ) • (x + y)) ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y - (μ / 8) * ‖x - y‖ ^ 2)
    {x₀ : X} (hx₀ : x₀ ∈ S) (hmin : IsMinOn f S x₀) :
    (∀ y ∈ S, IsMinOn f S y → y = x₀) ∧
      ∀ u : ℕ → X, (∀ n, u n ∈ S) → Tendsto (f ∘ u) atTop (𝓝 (f x₀)) → Tendsto u atTop (𝓝 x₀) := by
  have hquad : ∀ x ∈ S, ((μ / 2) / 2) * ‖x - x₀‖ ^ 2 ≤ f x - f x₀ := fun x hx ↦ by
    linarith [quadratic_growth_of_midpoint_strong_convex hS hstrong hx₀ hmin x hx]
  have huniq := (existsUnique_isMinOn_of_quadratic_growth hx₀ (half_pos hμ) hquad).2
  exact ⟨fun y hyS hymin ↦ huniq.unique ⟨hyS, hymin⟩ ⟨hx₀, hmin⟩,
    fun u huS hu_min ↦ tendsto_of_quadratic_growth (half_pos hμ) hquad huS hu_min⟩

end StrongConvexity

/-! ### Non-vacuity witnesses and sharpness counterexamples -/

section Witnesses

/-- Positive non-vacuity witness on any nontrivial real Hilbert space `E`: for `v₀ ≠ 0`,
`f x = (1 / 2) * ‖x - v₀‖ ^ 2` is sequentially weakly lower semicontinuous, norm-coercive,
satisfies `1`-quadratic growth, and uniquely attains its minimum at `v₀ ≠ 0`. -/
theorem exists_nontrivial_hilbert_direct_method_witness {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧
      ∃ (v₀ : E) (f : E → ℝ), v₀ ≠ 0 ∧ IsWeakSeqClosed (univ : Set E) ∧
        IsWeakSeqLowerSemicontinuous (fun x ↦ (f x : EReal)) ∧
        IsNormCoercive (fun x ↦ (f x : EReal)) ∧
        (∀ x : E, (1 / 2 : ℝ) * ‖x - v₀‖ ^ 2 ≤ f x - f v₀) ∧
        ∃! x₀ : E, x₀ ∈ (univ : Set E) ∧ IsMinOn f univ x₀ := by
  refine ⟨surjective_inclusionInDoubleDual_of_innerProductSpace, ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let f : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - v₀‖ ^ 2
  have hf_conv : ConvexOn ℝ univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hdecomp : a • x + b • y - v₀ = a • (x - v₀) + b • (y - v₀) := by
      calc a • x + b • y - v₀ = a • x + b • y - (a + b) • v₀ := by rw [hab, one_smul]
        _ = a • (x - v₀) + b • (y - v₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖a • x + b • y - v₀‖ ≤ a * ‖x - v₀‖ + b * ‖y - v₀‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    have hsq_mono := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : 0 ≤ a * b * (‖x - v₀‖ - ‖y - v₀‖) ^ 2 := by positivity
    dsimp [f]; nlinarith⟩
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_lsc := isWeakSeqLowerSemicontinuousOn_univ.mp <|
    hf_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      (hf_cont.lowerSemicontinuous.lowerSemicontinuousOn univ)
  have hf_coerc : IsNormCoercive (fun x ↦ (f x : EReal)) := by
    refine isNormCoercive_of_rpow_norm_le (α := 1 / 4) (β := (1 / 2) * ‖v₀‖ ^ 2) (p := 2)
      (by norm_num) (by norm_num) fun x ↦ EReal.coe_le_coe_iff.mpr ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg x) (norm_le_insert' x v₀) 2
    rw [Real.rpow_two]; dsimp [f]; nlinarith [sq_nonneg (‖x - v₀‖ - ‖v₀‖)]
  have hquad : ∀ x : E, (1 / 2 : ℝ) * ‖x - v₀‖ ^ 2 ≤ f x - f v₀ := fun x ↦ by simp [f]
  obtain ⟨-, huniq⟩ := existsUnique_isMinOn_of_quadratic_growth (S := univ) (mem_univ v₀)
    zero_lt_one (fun x _ ↦ by simpa using hquad x)
  exact ⟨v₀, f, hv₀, isWeakSeqClosed_univ, hf_lsc, hf_coerc, hquad, huniq⟩

/-- Non-tautology witnesses on any nontrivial real normed space `E`: there exist subsets that are
not sequentially weakly closed, functionals that are not sequentially weakly lower semicontinuous,
functionals that are not globally norm-coercive, and nonempty (unbounded) subsets carrying both
norm-coercive and non-norm-coercive functionals. -/
theorem exists_not_weakSeqClosed_and_not_lsc_and_not_coercive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    (∃ C : Set E, ¬ IsWeakSeqClosed C) ∧
      (∃ φ : E → EReal, ¬ IsWeakSeqLowerSemicontinuous φ) ∧
      (∃ ψ : E → EReal, ¬ IsNormCoercive ψ) ∧
      (∃ (C : Set E) (ψ : E → EReal), C.Nonempty ∧ IsNormCoerciveOn ψ C) ∧
      ∃ (C : Set E) (ψ : E → EReal), C.Nonempty ∧ ¬ IsNormCoerciveOn ψ C := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : ℕ → E := fun n ↦ (1 / ((n : ℝ) + 1)) • v
  have hu_ne (n : ℕ) : u n ≠ 0 := smul_ne_zero (one_div_ne_zero (by positivity)) hv
  have hu_norm : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
  have hu_weak := ((toWeakSpaceCLM ℝ E).continuous.tendsto 0).comp hu_norm
  let ray : Set E := range fun t : ℝ ↦ t • v
  have hnot_on : ¬ IsNormCoerciveOn (fun _ : E ↦ (0 : EReal)) ray := fun hψ ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hψ 0)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨n, hn⟩ := exists_nat_gt (max R 0 / ‖v‖)
    have hbound := hR ((n : ℝ) • v) ⟨⟨n, rfl⟩, EReal.coe_zero.ge⟩
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hbound
    linarith [le_max_left R 0, (div_lt_iff₀ hv_pos).mp hn]
  have hcoerc_on : IsNormCoerciveOn (fun x : E ↦ (‖x‖ : EReal)) ray :=
    (isNormCoercive_of_rpow_norm_le (α := 1) (β := 0) (p := 1) zero_lt_one le_rfl
      fun x ↦ by simp only [Real.rpow_one, one_mul, sub_zero, le_refl]).isNormCoerciveOn ray
  refine ⟨⟨{0}ᶜ, fun hC ↦ hC (fun n ↦ hu_ne n) hu_weak rfl⟩,
    ⟨fun x : E ↦ if x = 0 then 1 else 0, fun hφ ↦ ?_⟩,
    ⟨fun _ ↦ 0, fun hψ ↦ hnot_on (hψ.isNormCoerciveOn ray)⟩,
    ⟨ray, fun x ↦ (‖x‖ : EReal), range_nonempty _, hcoerc_on⟩,
    ⟨ray, fun _ ↦ 0, range_nonempty _, hnot_on⟩⟩
  have hle := hφ hu_weak
  simp only [↓reduceIte, hu_ne, liminf_const] at hle
  exact not_lt_of_ge hle zero_lt_one

/-- **Sharpness of norm coercivity (`x ↦ exp(-x)` on `ℝ`).** The smooth functional
`x ↦ Real.exp (-x)` on `ℝ` is strictly convex, `C^∞`, bounded below, and sequentially weakly lower
semicontinuous, yet fails to be norm-coercive and attains no global minimum on `ℝ`. -/
theorem exp_neg_not_isNormCoercive_and_no_minimizer :
    StrictConvexOn ℝ univ (fun x : ℝ ↦ Real.exp (-x)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.exp (-x)) ∧
      BddBelow (range fun x : ℝ ↦ Real.exp (-x)) ∧
      IsWeakSeqLowerSemicontinuous (fun x : ℝ ↦ (Real.exp (-x) : EReal)) ∧
      ¬ IsNormCoercive (fun x : ℝ ↦ (Real.exp (-x) : EReal)) ∧
      ¬ ∃ x₀ : ℝ, IsMinOn (fun x : ℝ ↦ Real.exp (-x)) univ x₀ := by
  have hstrict : StrictConvexOn ℝ univ (fun x : ℝ ↦ Real.exp (-x)) := ⟨convex_univ,
    fun x _ y _ hxy a b ha hb hab ↦ by
      have hcomb : -(a • x + b • y) = a • (-x) + b • (-y) := by simp only [smul_eq_mul]; ring
      dsimp only; rw [hcomb]
      exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _) (neg_injective.ne hxy) ha hb hab⟩
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.exp (-x)) :=
    Real.contDiff_exp.comp contDiff_neg
  have hlsc := isWeakSeqLowerSemicontinuousOn_univ.mp <|
    hstrict.convexOn.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      (hsmooth.continuous.lowerSemicontinuous.lowerSemicontinuousOn univ)
  have hnot_coerc : ¬ IsNormCoercive (fun x : ℝ ↦ (Real.exp (-x) : EReal)) := fun hcoerc ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hcoerc 1)
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hmem : (n : ℝ) ∈ {x : ℝ | (Real.exp (-x) : EReal) ≤ (1 : ℝ)} := by
      simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Real.exp_le_one_iff]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle := hR (n : ℝ) hmem
    rw [Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle; linarith
  have hno_min : ¬ ∃ x₀ : ℝ, IsMinOn (fun x : ℝ ↦ Real.exp (-x)) univ x₀ := fun ⟨x₀, hmin⟩ ↦ by
    linarith [isMinOn_iff.mp hmin _ (mem_univ (x₀ + 1)),
      Real.exp_lt_exp.mpr (by linarith : -(x₀ + 1) < -x₀)]
  exact ⟨hstrict, hsmooth, ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ (Real.exp_pos (-x)).le⟩, hlsc,
    hnot_coerc, hno_min⟩

/-- The standard unit basis vectors `e_n = lp.single 2 n 1` in `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`
converge weakly to `0`. -/
theorem tendsto_toWeakSpace_lp_single_two :
    Tendsto (fun n : ℕ ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ)))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  let g : ℕ → ℝ := fun n ↦ f (lp.single 2 n (1 : ℝ))
  have hsum : Summable (fun n : ℕ ↦ g n ^ 2) := by
    refine summable_of_sum_le (c := ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    set z : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ n ∈ s, lp.single 2 n (g n)
    have hnorm : ‖z‖ ^ 2 = ∑ n ∈ s, g n ^ 2 := by
      have hr : ‖z‖ ^ (2 : ℝ) = ∑ n ∈ s, |g n| ^ (2 : ℝ) := by
        simpa [z, ENNReal.toReal_ofNat] using
          lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) g s
      rw [← Real.rpow_two, hr]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_two, sq_abs]
    have hfz : ∑ n ∈ s, g n ^ 2 = f z := by
      simp only [z, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [sq, ← smul_eq_mul, ← f.map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
    have hle : ∑ n ∈ s, g n ^ 2 ≤ ‖f‖ * ‖z‖ :=
      hfz.trans_le ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.le_opNorm z))
    nlinarith [sq_nonneg (‖f‖ - ‖z‖), norm_nonneg f, norm_nonneg z]
  have habs0 : Tendsto (fun n : ℕ ↦ |g n|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  have hf0 : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs0)
  simpa only [g, map_zero] using hf0

/-- **Sharpness of convexity / weak lower semicontinuity on `ℓ²(ℕ)`.** On the closed unit ball
`closedBall 0 1` of `lp (fun _ : ℕ ↦ ℝ) 2`, `x ↦ ((1 - ‖x‖ : ℝ) : EReal)` is norm-continuous and
bounded on a nonempty convex weakly compact set, yet is not sequentially weakly lower
semicontinuous on `closedBall 0 1` because `e_n = lp.single 2 n 1 ⇀ 0` with `1 - ‖e_n‖ = 0 < 1`. -/
theorem one_sub_norm_l2_not_isWeakSeqLowerSemicontinuousOn :
    IsCompact (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' closedBall 0 1) ∧
      Convex ℝ (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      Continuous (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ 1 - ‖x‖) ∧
      (∃ u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, (∀ n, u n ∈ closedBall 0 1) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (u n)) atTop
          (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) ∧
        (∀ n, ((1 - ‖u n‖ : ℝ) : EReal) = 0) ∧
        ((1 - ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖ : ℝ) : EReal) = 1) ∧
      ¬ IsWeakSeqLowerSemicontinuousOn
        (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ((1 - ‖x‖ : ℝ) : EReal)) (closedBall 0 1) := by
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    surjective_inclusionInDoubleDual_of_innerProductSpace
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  have he_mem (n : ℕ) : e n ∈ closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
    mem_closedBall_zero_iff.mpr (he_norm n).le
  have hφ_e (n : ℕ) : ((1 - ‖e n‖ : ℝ) : EReal) = 0 := by rw [he_norm n, sub_self, EReal.coe_zero]
  have hφ_zero : ((1 - ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖ : ℝ) : EReal) = 1 := by simp
  have hnot_lsc : ¬ IsWeakSeqLowerSemicontinuousOn
      (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ((1 - ‖x‖ : ℝ) : EReal)) (closedBall 0 1) := fun hlsc ↦ by
    have hle := hlsc (mem_closedBall_self zero_le_one) he_mem tendsto_toWeakSpace_lp_single_two
    simp only [hφ_zero, hφ_e, liminf_const] at hle
    exact not_lt_of_ge hle zero_lt_one
  exact ⟨TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 1, convex_closedBall 0 1,
    continuous_const.sub continuous_norm,
    ⟨e, he_mem, tendsto_toWeakSpace_lp_single_two, hφ_e, hφ_zero⟩, hnot_lsc⟩

end Witnesses

end TauCeti
