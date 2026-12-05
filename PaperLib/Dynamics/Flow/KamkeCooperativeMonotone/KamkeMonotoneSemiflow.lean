/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.CooperativeComparison
public import PaperLib.Dynamics.Semigroup.Defs
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Kamke–Müller Quasimonotone Systems, Monotone Semiflows, and Competitive Planar Convergence

Monotone semiflows on normed spaces ordered by solid normal cones, Kamke–Müller quasimonotonicity,
order-interval dichotomies, strictly subhomogeneous systems, and bounded-orbit convergence for
planar competitive systems, proved under standard Lean axioms.

## Main declarations
* `Dynamics.KamkeFisherChemotaxis.{IsSolidOrderCone,IsNormalOrderCone,ConeLe,ConeLt}`
* `Dynamics.KamkeFisherChemotaxis.{ConeStronglyLt,coneOrderInterval,nonnegOrthant}`
* `Dynamics.KamkeFisherChemotaxis.{SatisfiesKamkeQuasimonotone,kamke_flow_orderPreserving_iff}`
* `Dynamics.KamkeFisherChemotaxis.stronglyMonotone_orderInterval_dichotomy`
* `Dynamics.KamkeFisherChemotaxis.subhomogeneous_monotone_uniquePositiveEquil`
* `Dynamics.KamkeFisherChemotaxis.tendsto_equil_eventually_monotone_of_planarCompetitiveOn`
-/

open Bornology Filter Matrix Metric Set Topology
open scoped ContDiff NNReal

public section

namespace Dynamics.KamkeFisherChemotaxis

private lemma isMetzler_fin_two_iff {R : Type*} [Zero R] [LE R] {M : Matrix (Fin 2) (Fin 2) R} :
    M.IsMetzler ↔ 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 := by
  rw [Matrix.isMetzler_iff]
  refine ⟨fun h ↦ ⟨h 0 1 (by decide), h 1 0 (by decide)⟩, fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h.1 | exact h.2

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma ici_sdiff_eq_Ioi (t : ℝ) : Ici t \ {t} = Ioi t := by ext s; simp [lt_iff_le_and_ne]

private lemma hasDerivWithinAt_max_zero_Ici {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivWithinAt g g' (Ici t) t) : HasDerivWithinAt (fun s ↦ max (g s) 0)
      (if 0 < g t then g' else if g t < 0 then 0 else max g' 0) (Ici t) t := by
  have ht := hg.continuousWithinAt.tendsto; by_cases hp : 0 < g t
  · simpa only [hp, ↓reduceIte] using hg.congr_of_eventuallyEq ((ht.eventually
      (isOpen_Ioi.mem_nhds hp)).mono fun _ hs ↦ max_eq_left hs.le) (max_eq_left hp.le)
  · by_cases hn : g t < 0
    · simpa only [hp, hn, ↓reduceIte] using (hasDerivWithinAt_const t (Ici t) (0 : ℝ)
        ).congr_of_eventuallyEq ((ht.eventually (isOpen_Iio.mem_nhds hn)).mono fun _ hs ↦
          max_eq_right hs.le) (max_eq_right hn.le)
    · simp only [hp, hn, ↓reduceIte]
      have hgt : g t = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
      rw [hasDerivWithinAt_iff_tendsto_slope, ici_sdiff_eq_Ioi] at hg ⊢
      refine ((continuous_id.max continuous_const).continuousAt.tendsto.comp hg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      simp only [Function.comp_def, id_eq, slope_def_field, hgt, sub_zero, max_self,
        div_eq_inv_mul, mul_max_of_nonneg (g s) 0 (inv_nonneg.mpr (sub_pos.mpr hs).le), mul_zero]

/-! ### 1. Solid and Normal Order Cones, Cone Orders, and Monotone Semiflows -/
section OrderCones
section SolidCone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A subset `C : Set E` is a **solid order cone** if it is closed, contains `0`, is closed
under addition and nonnegative scaling, is pointed (`x ∈ C → -x ∈ C → x = 0`), and has nonempty
topological interior. -/
def IsSolidOrderCone (C : Set E) : Prop :=
  IsClosed C ∧ (0 : E) ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
    (∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C) ∧ (∀ x ∈ C, -x ∈ C → x = 0) ∧ (interior C).Nonempty

theorem isSolidOrderCone_def (C : Set E) : IsSolidOrderCone C = (IsClosed C ∧ (0 : E) ∈ C ∧
    (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧ (∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C) ∧
    (∀ x ∈ C, -x ∈ C → x = 0) ∧ (interior C).Nonempty) := by rfl

@[simp, grind =] theorem isSolidOrderCone_iff {C : Set E} : IsSolidOrderCone C ↔ IsClosed C ∧
    (0 : E) ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧ (∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C) ∧
    (∀ x ∈ C, -x ∈ C → x = 0) ∧ (interior C).Nonempty := by rfl

theorem IsSolidOrderCone.isClosed {C : Set E} (h : IsSolidOrderCone C) : IsClosed C := h.1

theorem IsSolidOrderCone.zero_mem {C : Set E} (h : IsSolidOrderCone C) : (0 : E) ∈ C := h.2.1

theorem IsSolidOrderCone.add_mem {C : Set E} (h : IsSolidOrderCone C) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C := h.2.2.1 x hx y hy

theorem IsSolidOrderCone.smul_mem {C : Set E} (h : IsSolidOrderCone C) {c : ℝ}
    (hc : 0 ≤ c) {x : E} (hx : x ∈ C) : c • x ∈ C := h.2.2.2.1 c hc x hx

theorem IsSolidOrderCone.pointed {C : Set E} (h : IsSolidOrderCone C) {x : E}
    (hx : x ∈ C) (hnx : -x ∈ C) : x = 0 := h.2.2.2.2.1 x hx hnx

theorem IsSolidOrderCone.interior_nonempty {C : Set E} (h : IsSolidOrderCone C) :
    (interior C).Nonempty := h.2.2.2.2.2

theorem IsSolidOrderCone.convex {C : Set E} (hC : IsSolidOrderCone C) : Convex ℝ C :=
  fun _ hx _ hy _ _ ha hb _ ↦ hC.add_mem (hC.smul_mem ha hx) (hC.smul_mem hb hy)

theorem IsSolidOrderCone.add_mem_interior_of_mem {C : Set E} (hC : IsSolidOrderCone C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ interior C) : x + y ∈ interior C :=
  interior_maximal (t := (fun z : E ↦ z - x) ⁻¹' interior C)
    (fun z hz ↦ (show x + (z - x) = z by abel) ▸ hC.add_mem hx (interior_subset hz))
    (isOpen_interior.preimage (continuous_id.sub continuous_const)) (by simpa using hy)

theorem IsSolidOrderCone.mem_interior_add_of_mem {C : Set E} (hC : IsSolidOrderCone C)
    {x y : E} (hx : x ∈ interior C) (hy : y ∈ C) : x + y ∈ interior C :=
  add_comm x y ▸ hC.add_mem_interior_of_mem hy hx

theorem IsSolidOrderCone.smul_mem_interior {C : Set E} (hC : IsSolidOrderCone C)
    {c : ℝ} (hc : 0 < c) {x : E} (hx : x ∈ interior C) : c • x ∈ interior C :=
  interior_mono (s := (Homeomorph.smulOfNeZero c hc.ne') '' C)
    (by rintro _ ⟨y, hy, rfl⟩; exact hC.smul_mem hc.le hy)
    (by rw [← (Homeomorph.smulOfNeZero c hc.ne').image_interior]; exact ⟨x, hx, rfl⟩)

theorem IsSolidOrderCone.zero_notMem_interior [Nontrivial E] {C : Set E}
    (hC : IsSolidOrderCone C) : (0 : E) ∉ interior C := fun h0 ↦ by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let t := r / (2 * ‖v‖); have ht : 0 < t := by positivity
  have hm {s : E} (hs : ‖s‖ < r) := interior_subset (hb (by simpa [mem_ball_zero_iff] using hs))
  have hn : ‖t • v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_pos_iff.mpr hv]
  exact (smul_eq_zero.mp (hC.pointed (hm hn) (hm (by simpa using hn)))).elim ht.ne' hv

theorem exists_Ioo_sub_smul_mem_of_mem_interior {C : Set E} {q : E} (hq : q ∈ interior C)
    (p : E) : ∃ lam ∈ Ioo (0 : ℝ) 1, q - lam • p ∈ C := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  let l := min (1 / 2) (r / (2 * (‖p‖ + 1))); have hl : 0 < l := by positivity
  refine ⟨l, ⟨hl, (min_le_left _ _).trans_lt (by norm_num)⟩, interior_subset (hb ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hl.le]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg p)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg p]
end SolidCone
section NormalCone
variable {E : Type*} [NormedAddCommGroup E]
/-- A cone `C : Set E` is a **normal order cone** if there exists `K > 0` such that
`x ∈ C` and `y - x ∈ C` imply `‖x‖ ≤ K * ‖y‖`. -/
def IsNormalOrderCone (C : Set E) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x y : E, x ∈ C → y - x ∈ C → ‖x‖ ≤ K * ‖y‖

theorem isNormalOrderCone_def (C : Set E) :
    IsNormalOrderCone C = ∃ K : ℝ, 0 < K ∧ ∀ x y : E, x ∈ C → y - x ∈ C → ‖x‖ ≤ K * ‖y‖ := by rfl

@[simp, grind =] theorem isNormalOrderCone_iff {C : Set E} :
    IsNormalOrderCone C ↔ ∃ K : ℝ, 0 < K ∧ ∀ x y : E, x ∈ C → y - x ∈ C → ‖x‖ ≤ K * ‖y‖ := by rfl

theorem IsNormalOrderCone.pointed {C : Set E} (hN : IsNormalOrderCone C) {x : E}
    (hx : x ∈ C) (hnx : -x ∈ C) : x = 0 :=
  let ⟨_, _, hK⟩ := hN; norm_le_zero_iff.mp <| (hK x 0 hx (by simpa using hnx)).trans_eq (by simp)
end NormalCone
end OrderCones

section ConeOrders
variable {E : Type*}
/-- Weak cone order `ConeLe C x y := y - x ∈ C`. -/
def ConeLe [Sub E] (C : Set E) (x y : E) : Prop := y - x ∈ C

theorem coneLe_def [Sub E] (C : Set E) (x y : E) : ConeLe C x y = (y - x ∈ C) := by rfl

@[simp, grind =] theorem coneLe_iff [Sub E] {C : Set E} {x y : E} :
    ConeLe C x y ↔ y - x ∈ C := by rfl

/-- Strict cone order `ConeLt C x y := y - x ∈ C ∧ x ≠ y`. -/
def ConeLt [Sub E] (C : Set E) (x y : E) : Prop := y - x ∈ C ∧ x ≠ y

theorem coneLt_def [Sub E] (C : Set E) (x y : E) : ConeLt C x y = (y - x ∈ C ∧ x ≠ y) := by rfl

@[simp, grind =] theorem coneLt_iff [Sub E] {C : Set E} {x y : E} :
    ConeLt C x y ↔ y - x ∈ C ∧ x ≠ y := by rfl

/-- Strong cone order `ConeStronglyLt C x y := y - x ∈ interior C`. -/
def ConeStronglyLt [TopologicalSpace E] [Sub E] (C : Set E) (x y : E) : Prop := y - x ∈ interior C

theorem coneStronglyLt_def [TopologicalSpace E] [Sub E] (C : Set E) (x y : E) :
    ConeStronglyLt C x y = (y - x ∈ interior C) := by rfl

@[simp, grind =] theorem coneStronglyLt_iff [TopologicalSpace E] [Sub E] {C : Set E} {x y : E} :
    ConeStronglyLt C x y ↔ y - x ∈ interior C := by rfl

/-- Order interval `[u, v]_C = {x | ConeLe C u x ∧ ConeLe C x v}`. -/
def coneOrderInterval [Sub E] (C : Set E) (u v : E) : Set E := {x | ConeLe C u x ∧ ConeLe C x v}

theorem coneOrderInterval_def [Sub E] (C : Set E) (u v : E) :
    coneOrderInterval C u v = {x | ConeLe C u x ∧ ConeLe C x v} := by rfl

@[simp, grind =] theorem mem_coneOrderInterval_iff [Sub E] {C : Set E} {u v x : E} :
    x ∈ coneOrderInterval C u v ↔ x - u ∈ C ∧ v - x ∈ C := by rfl

theorem ConeLt.coneLe [Sub E] {C : Set E} {x y : E} (h : ConeLt C x y) : ConeLe C x y := h.1

theorem ConeStronglyLt.coneLe [TopologicalSpace E] [Sub E] {C : Set E} {x y : E}
    (h : ConeStronglyLt C x y) : ConeLe C x y := interior_subset h

section ConeOrderProps
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem coneLe_refl {C : Set E} (hC : IsSolidOrderCone C) (x : E) : ConeLe C x x := by
  simpa [coneLe_iff] using hC.zero_mem

theorem ConeLe.trans {C : Set E} (hC : IsSolidOrderCone C) {x y z : E}
    (hxy : ConeLe C x y) (hyz : ConeLe C y z) : ConeLe C x z :=
  coneLe_iff.mpr <| (show z - x = (z - y) + (y - x) by abel) ▸ hC.add_mem hyz hxy

theorem ConeLe.antisymm {C : Set E} (hC : IsSolidOrderCone C) {x y : E}
    (hxy : ConeLe C x y) (hyx : ConeLe C y x) : x = y :=
  (sub_eq_zero.mp (hC.pointed hxy ((show -(y - x) = x - y by abel) ▸ hyx))).symm

theorem ConeStronglyLt.coneLt [Nontrivial E] {C : Set E} (hC : IsSolidOrderCone C)
    {x y : E} (h : ConeStronglyLt C x y) : ConeLt C x y :=
  ⟨h.coneLe, fun heq ↦ by subst heq; exact hC.zero_notMem_interior (by simpa using h)⟩

theorem ConeStronglyLt.of_coneLe_of_coneStronglyLt {C : Set E} (hC : IsSolidOrderCone C)
    {x y z : E} (hxy : ConeLe C x y) (hyz : ConeStronglyLt C y z) : ConeStronglyLt C x z :=
  coneStronglyLt_iff.mpr <| (show z - x = (z - y) + (y - x) by abel) ▸
    hC.mem_interior_add_of_mem hyz hxy

theorem ConeStronglyLt.of_coneStronglyLt_of_coneLe {C : Set E} (hC : IsSolidOrderCone C)
    {x y z : E} (hxy : ConeStronglyLt C x y) (hyz : ConeLe C y z) : ConeStronglyLt C x z :=
  coneStronglyLt_iff.mpr <| (show z - x = (z - y) + (y - x) by abel) ▸
    hC.add_mem_interior_of_mem hyz hxy

theorem isClosed_coneOrderInterval {C : Set E} (hC : IsSolidOrderCone C) (u v : E) :
    IsClosed (coneOrderInterval C u v) :=
  (show coneOrderInterval C u v = (fun x ↦ x - u) ⁻¹' C ∩ (fun x ↦ v - x) ⁻¹' C by ext x; simp) ▸
    (hC.isClosed.preimage (continuous_id.sub continuous_const)).inter
      (hC.isClosed.preimage (continuous_const.sub continuous_id))

theorem convex_coneOrderInterval {C : Set E} (hC : IsSolidOrderCone C) (u v : E) :
    Convex ℝ (coneOrderInterval C u v) := fun x hx y hy a b ha hb hab ↦
  ⟨coneLe_iff.mpr <| (show a • x + b • y - u = a • (x - u) + b • (y - u) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]) ▸
      hC.add_mem (hC.smul_mem ha hx.1) (hC.smul_mem hb hy.1),
    coneLe_iff.mpr <| (show v - (a • x + b • y) = a • (v - x) + b • (v - y) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]) ▸
      hC.add_mem (hC.smul_mem ha hx.2) (hC.smul_mem hb hy.2)⟩
end ConeOrderProps

theorem isBounded_coneOrderInterval {E : Type*} [NormedAddCommGroup E] {C : Set E}
    (hN : IsNormalOrderCone C) (u v : E) : IsBounded (coneOrderInterval C u v) :=
  let ⟨K, _, hK⟩ := hN; isBounded_iff_forall_norm_le.mpr ⟨‖u‖ + K * ‖v - u‖, fun x hx ↦
    (show ‖x‖ = ‖u + (x - u)‖ by rw [add_sub_cancel]) ▸ (norm_add_le u (x - u)).trans
      (add_le_add_right (hK _ _ hx.1 (by rw [sub_sub_sub_cancel_right]; exact hx.2)) _)⟩

theorem tendsto_of_coneLe_sandwich {E : Type*} [NormedAddCommGroup E] {α : Type*} {l : Filter α}
    {C : Set E} (hN : IsNormalOrderCone C) {a b c : α → E} {L : E}
    (hab : ∀ᶠ t in l, ConeLe C (a t) (b t)) (hbc : ∀ᶠ t in l, ConeLe C (b t) (c t))
    (ha : Tendsto a l (𝓝 L)) (hc : Tendsto c l (𝓝 L)) : Tendsto b l (𝓝 L) := by
  obtain ⟨K, _, hK⟩ := hN; have hba : Tendsto (fun t ↦ ‖b t - a t‖) l (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by filter_upwards [hab, hbc] with t h1 h2
        exact hK _ _ h1 (by rw [sub_sub_sub_cancel_right]; exact h2))
    (by simpa only [sub_self, norm_zero, mul_zero] using tendsto_const_nhds.mul (hc.sub ha).norm)
  simpa only [sub_add_cancel, zero_add] using (tendsto_zero_iff_norm_tendsto_zero.mpr hba).add ha
end ConeOrders

section NonnegOrthant
/-- The nonnegative orthant `{x : ι → ℝ | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthant (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem nonnegOrthant_def (ι : Type*) : nonnegOrthant ι = {x | ∀ i, 0 ≤ x i} := by rfl

@[simp, grind =] theorem mem_nonnegOrthant_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i := by rfl

theorem interior_nonnegOrthant_eq (ι : Type*) [Finite ι] :
    interior (nonnegOrthant ι) = {x | ∀ i, 0 < x i} := by
  rw [show nonnegOrthant ι = Set.univ.pi (fun _ : ι ↦ Ici (0 : ℝ)) by ext x; simp [Pi.le_def],
    interior_pi_set Set.finite_univ]; ext x; simp

theorem isSolidOrderCone_nonnegOrthant (ι : Type*) [Fintype ι] :
    IsSolidOrderCone (nonnegOrthant ι) :=
  ⟨(show nonnegOrthant ι = Set.univ.pi (fun _ : ι ↦ Ici (0 : ℝ)) by ext x; simp [Pi.le_def]) ▸
      isClosed_set_pi fun _ _ ↦ isClosed_Ici, fun _ ↦ le_rfl,
    fun _ hx _ hy i ↦ add_nonneg (hx i) (hy i), fun _ hc _ hx i ↦ mul_nonneg hc (hx i),
    fun _ hx hnx ↦ funext fun i ↦ le_antisymm (neg_nonneg.mp (hnx i)) (hx i),
    ⟨fun _ ↦ 1, by rw [interior_nonnegOrthant_eq]; intro _; exact zero_lt_one⟩⟩

theorem isNormalOrderCone_nonnegOrthant (ι : Type*) [Fintype ι] :
    IsNormalOrderCone (nonnegOrthant ι) := ⟨1, zero_lt_one, fun x y hx hyx ↦ by
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg y)]; intro i; rw [Real.norm_eq_abs,
    abs_of_nonneg (hx i)]; exact (sub_nonneg.mp (hyx i)).trans ((le_abs_self _).trans
      (norm_le_pi_norm y i))⟩

theorem coneLe_nonnegOrthant_iff {ι : Type*} {x y : ι → ℝ} :
    ConeLe (nonnegOrthant ι) x y ↔ x ≤ y := by simp [ConeLe, Pi.le_def, sub_nonneg]

theorem coneStronglyLt_nonnegOrthant_iff {ι : Type*} [Finite ι] {x y : ι → ℝ} :
    ConeStronglyLt (nonnegOrthant ι) x y ↔ ∀ i, x i < y i := by
  simp [ConeStronglyLt, interior_nonnegOrthant_eq, sub_pos]

theorem coneOrderInterval_nonnegOrthant_eq_Icc {ι : Type*} (u v : ι → ℝ) :
    coneOrderInterval (nonnegOrthant ι) u v = Icc u v := by
  ext x; simp [mem_Icc, Pi.le_def, sub_nonneg]
end NonnegOrthant

section MonotoneSemiflows
open PaperLib.Dynamics.Semigroup
section MonotoneDefs
variable {E : Type*} [TopologicalSpace E] [Sub E]
/-- A continuous semiflow `Φ : ℝ → E → E` is **cone-monotone** with respect to `C` if it is a
continuous semigroup preserving `ConeLe C` for all `t ≥ 0`. -/
def IsConeMonotoneSemiflow (C : Set E) (Φ : ℝ → E → E) : Prop := IsContinuousSemigroup Φ ∧
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃x y : E⦄, ConeLe C x y → ConeLe C (Φ t x) (Φ t y)

theorem isConeMonotoneSemiflow_def (C : Set E) (Φ : ℝ → E → E) : IsConeMonotoneSemiflow C Φ =
    (IsContinuousSemigroup Φ ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃x y : E⦄, ConeLe C x y → ConeLe C (Φ t x) (Φ t y)) := by rfl

@[grind =] theorem isConeMonotoneSemiflow_iff {C : Set E} {Φ : ℝ → E → E} :
    IsConeMonotoneSemiflow C Φ ↔ IsContinuousSemigroup Φ ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃x y : E⦄, ConeLe C x y → ConeLe C (Φ t x) (Φ t y) := by rfl

/-- A continuous semiflow `Φ : ℝ → E → E` is **strongly cone-monotone** with respect to `C` if
`ConeLt C x y` implies `ConeStronglyLt C (Φ t x) (Φ t y)` for all `t > 0`. -/
def IsStronglyConeMonotoneSemiflow (C : Set E) (Φ : ℝ → E → E) : Prop :=
  IsContinuousSemigroup Φ ∧
    ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃x y : E⦄, ConeLt C x y → ConeStronglyLt C (Φ t x) (Φ t y)

theorem isStronglyConeMonotoneSemiflow_def (C : Set E) (Φ : ℝ → E → E) :
    IsStronglyConeMonotoneSemiflow C Φ = (IsContinuousSemigroup Φ ∧
      ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃x y : E⦄, ConeLt C x y → ConeStronglyLt C (Φ t x) (Φ t y)) := by rfl

@[grind =] theorem isStronglyConeMonotoneSemiflow_iff {C : Set E} {Φ : ℝ → E → E} :
    IsStronglyConeMonotoneSemiflow C Φ ↔ IsContinuousSemigroup Φ ∧
      ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃x y : E⦄, ConeLt C x y → ConeStronglyLt C (Φ t x) (Φ t y) := by rfl

/-- A continuous semiflow `Φ : ℝ → E → E` is **strongly order-preserving** with respect to `C` if
it is cone-monotone and any `ConeLt C x y` has neighborhoods `U, V` ordered after `t₀ ≥ 0`. -/
def IsStronglyOrderPreserving (C : Set E) (Φ : ℝ → E → E) : Prop :=
  IsConeMonotoneSemiflow C Φ ∧ ∀ ⦃x y : E⦄, ConeLt C x y → ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ t₀ ≥ (0 : ℝ),
    ∀ ⦃t : ℝ⦄, t₀ ≤ t → ∀ u ∈ U, ∀ v ∈ V, ConeLe C (Φ t u) (Φ t v)

theorem isStronglyOrderPreserving_def (C : Set E) (Φ : ℝ → E → E) :
    IsStronglyOrderPreserving C Φ = (IsConeMonotoneSemiflow C Φ ∧
      ∀ ⦃x y : E⦄, ConeLt C x y → ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ t₀ ≥ (0 : ℝ),
        ∀ ⦃t : ℝ⦄, t₀ ≤ t → ∀ u ∈ U, ∀ v ∈ V, ConeLe C (Φ t u) (Φ t v)) := by rfl

@[grind =] theorem isStronglyOrderPreserving_iff {C : Set E} {Φ : ℝ → E → E} :
    IsStronglyOrderPreserving C Φ ↔ IsConeMonotoneSemiflow C Φ ∧
      ∀ ⦃x y : E⦄, ConeLt C x y → ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ t₀ ≥ (0 : ℝ),
        ∀ ⦃t : ℝ⦄, t₀ ≤ t → ∀ u ∈ U, ∀ v ∈ V, ConeLe C (Φ t u) (Φ t v) := by rfl
end MonotoneDefs
theorem IsStronglyConeMonotoneSemiflow.isConeMonotoneSemiflow {E : Type*}
    [TopologicalSpace E] [AddGroup E] {C : Set E} (h0 : (0 : E) ∈ C)
    {Φ : ℝ → E → E} (hΦ : IsStronglyConeMonotoneSemiflow C Φ) : IsConeMonotoneSemiflow C Φ :=
  ⟨hΦ.1, fun t ht x y hxy ↦ (eq_or_lt_of_le ht).elim
    (fun h ↦ h ▸ by simpa [hΦ.1.map_zero] using hxy) fun hpos ↦ (eq_or_ne x y).elim
    (fun h ↦ h ▸ by simp [coneLe_iff, h0]) fun hne ↦ interior_subset (hΦ.2 hpos ⟨hxy, hne⟩)⟩

theorem IsStronglyConeMonotoneSemiflow.isStronglyOrderPreserving {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : IsSolidOrderCone C)
    {Φ : ℝ → E → E} (hΦ : IsStronglyConeMonotoneSemiflow C Φ) : IsStronglyOrderPreserving C Φ := by
  have hmono := hΦ.isConeMonotoneSemiflow hC.zero_mem; refine ⟨hmono, fun x y hlt ↦ ?_⟩
  have hnhds : (fun p : E × E ↦ Φ 1 p.2 - Φ 1 p.1) ⁻¹' interior C ∈ 𝓝 (x, y) :=
    (((hΦ.1.continuous_map zero_le_one).comp continuous_snd).sub
      ((hΦ.1.continuous_map zero_le_one).comp continuous_fst)).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (hΦ.2 zero_lt_one hlt))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds; obtain ⟨U, hU, V, hV, hsub⟩ := hnhds
  refine ⟨U, hU, V, hV, 1, zero_le_one, fun t ht u hu v hv ↦ ?_⟩
  rw [show t = (t - 1) + 1 from (sub_add_cancel t 1).symm, hΦ.1.map_add (sub_nonneg.mpr ht)
    zero_le_one u, hΦ.1.map_add (sub_nonneg.mpr ht) zero_le_one v]
  exact hmono.2 (sub_nonneg.mpr ht) (interior_subset (hsub (Set.mk_mem_prod hu hv)))

theorem IsConeMonotoneSemiflow.isForwardInvariant_coneOrderInterval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : IsSolidOrderCone C)
    {Φ : ℝ → E → E} (hΦ : IsConeMonotoneSemiflow C Φ) {uLow uHigh : E}
    (hsub : ∀ t ≥ (0 : ℝ), ConeLe C uLow (Φ t uLow))
    (hsup : ∀ t ≥ (0 : ℝ), ConeLe C (Φ t uHigh) uHigh) :
    IsForwardInvariant Φ (coneOrderInterval C uLow uHigh) := fun _ ht _ hx ↦
  ⟨(hsub _ ht).trans hC (hΦ.2 ht hx.1), (hΦ.2 ht hx.2).trans hC (hsup _ ht)⟩
end MonotoneSemiflows

/-! ### 2. Müller–Kamke Quasimonotonicity Equivalence and Flow Monotonicity -/
section KamkeQuasimonotone
/-- A vector field `f : (ι → ℝ) → (ι → ℝ)` satisfies the **Kamke–Müller quasimonotone condition**
on `D` if `x, y ∈ D`, `x ≤ y`, and `x i = y i` imply `f x i ≤ f y i`. -/
def SatisfiesKamkeQuasimonotone {ι : Type*} (D : Set (ι → ℝ)) (f : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i, x i = y i → (∀ j, x j ≤ y j) → f x i ≤ f y i

theorem satisfiesKamkeQuasimonotone_def {ι : Type*} (D : Set (ι → ℝ)) (f : (ι → ℝ) → (ι → ℝ)) :
    SatisfiesKamkeQuasimonotone D f =
      (∀ x ∈ D, ∀ y ∈ D, ∀ i, x i = y i → (∀ j, x j ≤ y j) → f x i ≤ f y i) := by rfl

@[simp, grind =] theorem satisfiesKamkeQuasimonotone_iff
    {ι : Type*} {D : Set (ι → ℝ)} {f : (ι → ℝ) → (ι → ℝ)} : SatisfiesKamkeQuasimonotone D f ↔
      ∀ x ∈ D, ∀ y ∈ D, ∀ i, x i = y i → (∀ j, x j ≤ y j) → f x i ≤ f y i := by rfl

theorem satisfiesKamkeQuasimonotone_iff_isEuclideanQuasimonotoneOn {ι : Type*}
    {D : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    ODE.IsEuclideanQuasimonotoneOn f D ↔
      SatisfiesKamkeQuasimonotone ((WithLp.equiv 2 (ι → ℝ)) '' D)
        (fun x ↦ WithLp.equiv 2 (ι → ℝ) (f ((WithLp.equiv 2 (ι → ℝ)).symm x))) :=
  ODE.isEuclideanQuasimonotoneOn_iff.trans
    ⟨by rintro hf _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ i hxi hle; exact hf x hx y hy i hxi hle,
     fun hf x hx y hy i hxi hle ↦ hf x ⟨x, hx, rfl⟩ y ⟨y, hy, rfl⟩ i hxi hle⟩

theorem SatisfiesKamkeQuasimonotone.deriv_update_nonneg {ι : Type*} [DecidableEq ι]
    {D : Set (ι → ℝ)} (hD : IsOpen D) {f : (ι → ℝ) → (ι → ℝ)}
    (hf : SatisfiesKamkeQuasimonotone D f) {x : ι → ℝ} (hx : x ∈ D) {i j : ι} (hij : i ≠ j) :
    0 ≤ deriv (fun s ↦ f (Function.update x j s) i) (x j) := by
  let g : ℝ → ℝ := fun s ↦ f (Function.update x j s) i
  by_cases hdiff : DifferentiableAt ℝ g (x j)
  · have hslope : Tendsto (slope g (x j)) (𝓝[>] (x j)) (𝓝 (deriv g (x j))) := by
      have h := hdiff.hasDerivAt.hasDerivWithinAt (s := Ioi (x j))
      rwa [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at h
    have hcont : ContinuousAt (Function.update x j) (x j) := continuousAt_pi.mpr fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simpa using continuousAt_id' (x k)
      · simp [hkj, continuousAt_const]
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin, (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (hD.mem_nhds (by simpa using hx))] with s hs hsD; rw [slope_def_field]; dsimp [g]
    refine div_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr (mem_Ioi.mp hs).le)
    simpa [Function.update_self] using hf x hx (Function.update x j s) hsD i (by simp [hij])
      fun k ↦ by by_cases hkj : k = j <;> simp [hkj, (mem_Ioi.mp hs).le]
  · exact (deriv_zero_of_not_differentiableAt hdiff).ge

private lemma deriv_update_eq_fderiv_single {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} (hfx : DifferentiableAt ℝ f x) (i j : ι) :
    deriv (fun s ↦ f (Function.update x j s) i) (x j) = fderiv ℝ f x (Pi.single j 1) i := by
  have := Fintype.ofFinite ι
  have hline : HasDerivAt (fun s : ℝ ↦ Function.update x j s) (Pi.single j 1) (x j) :=
    hasDerivAt_pi.mpr fun k ↦ by rcases eq_or_ne k j with rfl | hkj <;>
      [simpa using hasDerivAt_id' (x k);
       simpa [hkj, Pi.single_eq_of_ne hkj] using hasDerivAt_const (x j) (x k)]
  exact (hasDerivAt_pi.mp ((by simpa using hfx.hasFDerivAt :
    HasFDerivAt f _ _).comp_hasDerivAt (x j) hline) i).deriv

theorem satisfiesKamkeQuasimonotone_iff_deriv_update_nonneg {ι : Type*} [Finite ι] [DecidableEq ι]
    {D : Set (ι → ℝ)} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    {f : (ι → ℝ) → (ι → ℝ)} (hf_diff : DifferentiableOn ℝ f D) :
    SatisfiesKamkeQuasimonotone D f ↔ ∀ x ∈ D, ∀ i j : ι, i ≠ j →
      0 ≤ deriv (fun s ↦ f (Function.update x j s) i) (x j) := by
  have := Fintype.ofFinite ι; refine ⟨fun h x hx i j hij ↦ h.deriv_update_nonneg hD_open hx hij,
    fun hd x hx y hy i hxi hle ↦ ?_⟩; let γ (t : ℝ) := (1 - t) • x + t • y
  have hγ {t} (ht : t ∈ Icc (0 : ℝ) 1) := hD_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hgd {t} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ f (γ t) i) (fderiv ℝ f (γ t) (y - x) i) t :=
    hasDerivAt_pi.mp ((hf_diff.differentiableAt (hD_open.mem_nhds (hγ ht))
      ).hasFDerivAt.comp_hasDerivAt t ((((hasDerivAt_id' t).const_sub 1).smul_const x).add
      ((hasDerivAt_id' t).smul_const y) |>.congr_deriv (by simp [sub_eq_add_neg, add_comm]))) i
  have hm : MonotoneOn (fun t ↦ f (γ t) i) (Icc 0 1) := monotoneOn_of_deriv_nonneg
    (convex_Icc 0 1) (fun _ ht ↦ (hgd ht).continuousAt.continuousWithinAt)
    (fun _ ht ↦ (hgd (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have hdt := hf_diff.differentiableAt (hD_open.mem_nhds (hγ (interior_subset ht)))
      rw [(hgd (interior_subset ht)).deriv, (show y - x = ∑ j : ι, (y j - x j) • Pi.single j
        (1 : ℝ) by ext k; simp [Pi.single_apply]), map_sum, Finset.sum_apply]
      refine Finset.sum_nonneg fun j _ ↦ ?_; rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne i j with rfl | hij; · simp [hxi]
      · exact mul_nonneg (sub_nonneg.mpr (hle j)) (deriv_update_eq_fderiv_single hdt i j ▸
          hd _ (hγ (interior_subset ht)) i j hij)
  simpa [γ] using hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

theorem satisfiesKamkeQuasimonotone_iff_deriv_update_nonneg_of_contDiffOn {ι : Type*}
    [Fintype ι] [DecidableEq ι] {D : Set (ι → ℝ)} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    {f : (ι → ℝ) → (ι → ℝ)} (hf_c1 : ContDiffOn ℝ 1 f D) :
    SatisfiesKamkeQuasimonotone D f ↔ ∀ x ∈ D, ∀ i j : ι, i ≠ j →
      0 ≤ deriv (fun s ↦ f (Function.update x j s) i) (x j) :=
  satisfiesKamkeQuasimonotone_iff_deriv_update_nonneg hD_open hD_conv
    (hf_c1.differentiableOn one_ne_zero)

theorem satisfiesKamkeQuasimonotone_mulVec_add_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    {b : ι → ℝ} : SatisfiesKamkeQuasimonotone Set.univ (fun w ↦ M *ᵥ w + b) ↔ M.IsMetzler := by
  classical
  refine ⟨fun hf i j hij ↦ ?_, fun hM x _ y _ i hxi hle ↦ ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using hf 0 (mem_univ _) (Pi.single j 1) (mem_univ _) i
      (by simp [Pi.single_eq_of_ne hij]) fun k ↦ by by_cases hkj : k = j <;> simp [hkj]
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, add_le_add_iff_right]
    rw [← sub_nonneg, ← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [← mul_sub]; rcases eq_or_ne i j with rfl | hij; · simp [hxi]
    · exact mul_nonneg (hM.offDiag hij) (sub_nonneg.mpr (hle j))

theorem satisfiesKamkeQuasimonotone_mulVec_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    SatisfiesKamkeQuasimonotone Set.univ (fun w ↦ M *ᵥ w) ↔ M.IsMetzler := by
  simpa using satisfiesKamkeQuasimonotone_mulVec_add_iff (M := M) (b := 0)

private lemma pi_quasimonotone_comparison_le {ι : Type*} [Fintype ι] {a b L : ℝ}
    {S : ℝ → Set (ι → ℝ)} {G : ℝ → (ι → ℝ) → (ι → ℝ)} {v ρ v' ρ' : ℝ → (ι → ℝ)}
    (hL : 0 ≤ L) (hv_cont : ∀ i, ContinuousOn (fun t ↦ v t i) (Icc a b))
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Icc a b))
    (hv_deriv : ∀ t ∈ Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ v s i) (v' t i) (Ici t) t)
    (hρ_deriv : ∀ t ∈ Ico a b, ∀ i, HasDerivWithinAt (fun s ↦ ρ s i) (ρ' t i) (Ici t) t)
    (hv_mem : ∀ t ∈ Ico a b, v t ∈ S t) (hρ_mem : ∀ t ∈ Ico a b, ρ t ∈ S t)
    (hsup_mem : ∀ t ∈ Ico a b, (fun i ↦ max (v t i) (ρ t i)) ∈ S t)
    (hG_qm : ∀ t ∈ Ico a b, SatisfiesKamkeQuasimonotone (S t) (G t))
    (hG_lip : ∀ t ∈ Ico a b, ∀ ⦃w w'⦄, w ∈ S t → w' ∈ S t → w ≤ w' →
      ∀ i, G t w' i - G t w i ≤ L * ∑ j, (w' j - w j))
    (hv_le : ∀ t ∈ Ico a b, ∀ i, v' t i ≤ G t (v t) i)
    (hρ_ge : ∀ t ∈ Ico a b, ∀ i, G t (ρ t) i ≤ ρ' t i)
    (hinit : v a ≤ ρ a) : ∀ t ∈ Icc a b, v t ≤ ρ t := by
  classical
  let f (t : ℝ) := ∑ i : ι, max (v t i - ρ t i) 0
  let f' (t : ℝ) := ∑ i : ι, if 0 < v t i - ρ t i then v' t i - ρ' t i
    else if v t i - ρ t i < 0 then 0 else max (v' t i - ρ' t i) 0
  have hf_cont : ContinuousOn f (Icc a b) := by
    suffices ∀ s : Finset ι, ContinuousOn (fun t ↦ ∑ i ∈ s, max (v t i - ρ t i) 0) (Icc a b) from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert i s hi ih => simpa only [Finset.sum_insert hi, Function.comp_def, id_eq] using
        ((continuous_id.max continuous_const).comp_continuousOn
          ((hv_cont i).fun_sub (hρ_cont i))).fun_add ih
  have hf_liminf t (ht : t ∈ Ico a b) r (hr : f' t < r) :
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (f z - f t) < r := by
    have hsum : HasDerivWithinAt f (f' t) (Ici t) t := by
      simpa only [f, f', Pi.sub_apply] using HasDerivWithinAt.fun_sum (u := Finset.univ)
        fun i _ ↦ hasDerivWithinAt_max_zero_Ici ((hv_deriv t ht i).sub (hρ_deriv t ht i))
    exact ((ici_sdiff_eq_Ioi t ▸ hasDerivWithinAt_iff_tendsto_slope.mp hsum).eventually
      (isOpen_Iio.mem_nhds hr)).frequently.mono
      fun z hz ↦ by simpa only [slope_def_module, smul_eq_mul] using hz
  have hbound t (ht : t ∈ Ico a b) : f' t ≤ ((Fintype.card ι : ℝ) * L) * f t + 0 := by
    rw [add_zero]; let m (j : ι) := max (v t j) (ρ t j)
    have hsum : ∑ j : ι, (m j - ρ t j) = f t := Finset.sum_congr rfl fun j _ ↦ by
      dsimp [m]; rcases le_total (v t j) (ρ t j) with h | h <;>
        [rw [max_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)];
         rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])
    have hnn : 0 ≤ L * f t := mul_nonneg hL (Finset.sum_nonneg fun j _ ↦ le_max_right _ _)
    have hGd := sub_le_sub (hv_le t ht i) (hρ_ge t ht i)
    have hlip := hsum ▸ hG_lip t ht (hρ_mem t ht) (hsup_mem t ht) (fun j ↦ le_max_right _ _) i
    have hqm (h : v t i = m i) := hG_qm t ht (v t) (hv_mem t ht) m (hsup_mem t ht) i h
      fun j ↦ le_max_left _ _
    split_ifs with hp hn
    · linarith [hqm (max_eq_left (sub_pos.mp hp).le).symm]
    · exact hnn
    · exact max_le (by linarith [hqm (by dsimp [m]; rw [le_antisymm
        (sub_nonpos.mp (not_lt.mp hp)) (sub_nonneg.mp (not_lt.mp hn)), max_self])]) hnn
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hf_cont hf_liminf
    (Finset.sum_nonpos fun i _ ↦ max_le (sub_nonpos.mpr (hinit i)) le_rfl) hbound; intro t ht i
  linarith [(Finset.single_le_sum (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)).trans
    (by simpa only [gronwallBound_ε0_δ0] using hgron t ht), le_max_left (v t i - ρ t i) 0]

/-- **Kamke–Müller characterization of order-preserving forward flows**: for a Lipschitz vector
field `f` on a sup-closed domain `D ⊆ ι → ℝ` generating forward trajectories `Φ` in `D`,
`SatisfiesKamkeQuasimonotone D f` holds if and only if `Φ t` is order-preserving on `D` for all
`t ≥ 0`. -/
theorem kamke_flow_orderPreserving_iff {ι : Type*} [Fintype ι] {D : Set (ι → ℝ)}
    {f : (ι → ℝ) → (ι → ℝ)} {L : ℝ≥0} {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hD_sup : ∀ x ∈ D, ∀ y ∈ D, (fun i ↦ max (x i) (y i)) ∈ D)
    (hf_lip : LipschitzOnWith L f D) (hΦ_zero : ∀ x ∈ D, Φ 0 x = x)
    (hΦ_mem : ∀ t ≥ (0 : ℝ), ∀ x ∈ D, Φ t x ∈ D)
    (hΦ_cont : ∀ x ∈ D, ContinuousOn (fun s ↦ Φ s x) (Ici 0))
    (hΦ_deriv : ∀ x ∈ D, ∀ t ≥ (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun s ↦ Φ s x i) (f (Φ t x) i) (Ici t) t) :
    SatisfiesKamkeQuasimonotone D f ↔
      ∀ t ≥ (0 : ℝ), ∀ x ∈ D, ∀ y ∈ D, x ≤ y → Φ t x ≤ Φ t y := by
  refine ⟨fun hqm t ht x hx y hy hxy ↦ ?_, fun hmono x hx y hy i hxi hle ↦ ?_⟩
  · refine pi_quasimonotone_comparison_le (a := 0) (b := t) (L := (L : ℝ)) (S := fun _ ↦ D)
      (G := fun _ ↦ f) (v := fun s ↦ Φ s x) (ρ := fun s ↦ Φ s y) (v' := fun s ↦ f (Φ s x))
      (ρ' := fun s ↦ f (Φ s y)) L.coe_nonneg
      (fun i ↦ (continuous_apply i).comp_continuousOn ((hΦ_cont x hx).mono Icc_subset_Ici_self))
      (fun i ↦ (continuous_apply i).comp_continuousOn ((hΦ_cont y hy).mono Icc_subset_Ici_self))
      (fun s hs i ↦ hΦ_deriv x hx s hs.1 i) (fun s hs i ↦ hΦ_deriv y hy s hs.1 i)
      (fun s hs ↦ hΦ_mem s hs.1 x hx) (fun s hs ↦ hΦ_mem s hs.1 y hy)
      (fun s hs ↦ hD_sup _ (hΦ_mem s hs.1 x hx) _ (hΦ_mem s hs.1 y hy))
      (fun _ _ ↦ hqm) (fun _ _ w w' hw hw' hle i ↦ ?_) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
      (by simpa [hΦ_zero x hx, hΦ_zero y hy] using hxy) t ⟨ht, le_rfl⟩
    have hn : ‖w' - w‖ ≤ ∑ j : ι, (w' j - w j) := (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hle j))).mpr fun k ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hle k))]
        exact Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hle j)) (Finset.mem_univ k)
    have hLip : ‖f w' - f w‖ ≤ (L : ℝ) * ‖w' - w‖ := by
      simpa [dist_eq_norm] using hf_lip.dist_le_mul w' hw' w hw
    exact ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸
      norm_le_pi_norm (f w' - f w) i)).trans
      (hLip.trans (mul_le_mul_of_nonneg_left hn L.coe_nonneg))
  · have hsl z (hz : z ∈ D) : Tendsto (slope (fun s ↦ Φ s z i) 0) (𝓝[>] 0) (𝓝 (f z i)) := by
      have h : HasDerivWithinAt (fun s ↦ Φ s z i) (f z i) (Ioi 0) 0 := by
        simpa [hΦ_zero z hz] using (hΦ_deriv z hz 0 le_rfl i).mono (Ioi_subset_Ici le_rfl)
      rwa [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at h
    refine le_of_tendsto_of_tendsto (hsl x hx) (hsl y hy) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [slope_def_field, slope_def_field, hΦ_zero x hx, hΦ_zero y hy, sub_zero, hxi]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (hmono s hs.le x hx y hy hle i) (y i)) hs.le

theorem kamke_flow_orderPreserving_iff_of_hasDerivWithinAt_Ici_zero {ι : Type*} [Fintype ι]
    {D : Set (ι → ℝ)} {f : (ι → ℝ) → (ι → ℝ)} {L : ℝ≥0} {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hD_sup : ∀ x ∈ D, ∀ y ∈ D, (fun i ↦ max (x i) (y i)) ∈ D)
    (hf_lip : LipschitzOnWith L f D) (hΦ_zero : ∀ x ∈ D, Φ 0 x = x)
    (hΦ_mem : ∀ t ≥ (0 : ℝ), ∀ x ∈ D, Φ t x ∈ D)
    (hΦ_deriv : ∀ x ∈ D, ∀ t ≥ (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun s ↦ Φ s x i) (f (Φ t x) i) (Ici 0) t) :
    SatisfiesKamkeQuasimonotone D f ↔ ∀ t ≥ (0 : ℝ), ∀ x ∈ D, ∀ y ∈ D, x ≤ y → Φ t x ≤ Φ t y :=
  kamke_flow_orderPreserving_iff hD_sup hf_lip hΦ_zero hΦ_mem
    (fun x hx ↦ continuousOn_pi.mpr fun i t ht ↦ (hΦ_deriv x hx t ht i).continuousWithinAt)
    (fun x hx t ht i ↦ (hΦ_deriv x hx t ht i).mono (Ici_subset_Ici.mpr ht))

theorem euclideanKamke_flow_orderPreserving {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ≥0}
    {Φ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hD_sup : ∀ x ∈ D, ∀ z ∈ D, (WithLp.toLp 2 (fun i ↦ max (x i) (z i))) ∈ D)
    (hv_lip : LipschitzOnWith L v D) (hv_quasi : ODE.IsEuclideanQuasimonotoneOn v D)
    (hΦ_zero : ∀ x ∈ D, Φ 0 x = x) (hΦ_mem : ∀ t ≥ (0 : ℝ), ∀ x ∈ D, Φ t x ∈ D)
    (hΦ_cont : ∀ x ∈ D, ContinuousOn (fun s ↦ Φ s x) (Ici 0))
    (hΦ_deriv : ∀ x ∈ D, ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t) :
    ∀ t ≥ (0 : ℝ), ∀ x ∈ D, ∀ y ∈ D, (∀ i, x i ≤ y i) → ∀ i, Φ t x i ≤ Φ t y i :=
  fun t ht x hx y hy hxy i ↦ ODE.kamkeComparison_le_of_le (v := fun _ ↦ v) (D := D)
    (a := 0) (b := t) (L := (L : ℝ)) hD_sup
    ((hΦ_cont x hx).mono Icc_subset_Ici_self) ((hΦ_cont y hy).mono Icc_subset_Ici_self)
    (fun s hs ↦ hΦ_mem s hs.1.le x hx) (fun s hs ↦ hΦ_mem s hs.1.le y hy)
    (fun s hs ↦ hΦ_deriv x hx s hs.1) (fun s hs ↦ hΦ_deriv y hy s hs.1)
    (fun _ _ w hw z hz ↦ by simpa [dist_eq_norm] using hv_lip.dist_le_mul w hw z hz)
    (fun _ _ ↦ hv_quasi) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    (by simpa [hΦ_zero x hx, hΦ_zero y hy] using hxy) t ⟨ht, le_rfl⟩ i
end KamkeQuasimonotone

/-! ### 3. Extremal Equilibria and Order-Interval Dichotomy -/
section OrderIntervalDichotomy
open PaperLib.Dynamics.Semigroup
private lemma orbit_monotone_of_subequil {E : Type*} [TopologicalSpace E] [Sub E]
    {C : Set E} {Φ : ℝ → E → E} (hΦ : IsConeMonotoneSemiflow C Φ) {u : E}
    (hsub : ∀ t ≥ (0 : ℝ), ConeLe C u (Φ t u)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ConeLe C (Φ s u) (Φ t u) := (add_sub_cancel s t).symm ▸
  (hΦ.1.map_add hs (sub_nonneg.mpr hst) u).symm ▸ hΦ.2 hs (hsub (t - s) (sub_nonneg.mpr hst))

private lemma equil_of_tendsto_semigroup {E : Type*} [TopologicalSpace E] [T2Space E]
    {Φ : ℝ → E → E} (hΦ : IsContinuousSemigroup Φ) {u e : E}
    (htend : Tendsto (fun t ↦ Φ t u) atTop (𝓝 e)) : ∀ t ≥ (0 : ℝ), Φ t e = e := fun t ht ↦
  tendsto_nhds_unique ((hΦ.continuous_map ht).continuousAt.tendsto.comp htend)
    ((htend.comp (tendsto_atTop_add_const_left atTop t tendsto_id)).congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; exact hΦ.map_add ht hs u))

private lemma isCompact_closure_orbit_orthant_Icc {ι : Type*} [Finite ι]
    {Φ : ℝ → (ι → ℝ) → (ι → ℝ)} (hΦ : IsConeMonotoneSemiflow (nonnegOrthant ι) Φ)
    {uLow uHigh : ι → ℝ} (hu : uLow ≤ uHigh)
    (hsub : ∀ t ≥ (0 : ℝ), uLow ≤ Φ t uLow) (hsup : ∀ t ≥ (0 : ℝ), Φ t uHigh ≤ uHigh) :
    IsCompact (closure ((fun t ↦ Φ t uLow) '' Ici 0)) ∧
    IsCompact (closure ((fun t ↦ Φ t uHigh) '' Ici 0)) := by
  have := Fintype.ofFinite ι; have hC := isSolidOrderCone_nonnegOrthant ι
  have hinv := hΦ.isForwardInvariant_coneOrderInterval hC
    (fun t ht ↦ coneLe_nonnegOrthant_iff.mpr (hsub t ht))
    (fun t ht ↦ coneLe_nonnegOrthant_iff.mpr (hsup t ht))
  have hc : IsCompact (coneOrderInterval (nonnegOrthant ι) uLow uHigh) :=
    coneOrderInterval_nonnegOrthant_eq_Icc uLow uHigh ▸ isCompact_Icc
  have hmk {x} (hx : x ∈ coneOrderInterval (nonnegOrthant ι) uLow uHigh) :=
    hc.of_isClosed_subset isClosed_closure (closure_minimal (Set.image_subset_iff.mpr
      fun t ht ↦ hinv (mem_Ici.mp ht) hx) hc.isClosed)
  exact ⟨hmk ⟨coneLe_refl hC _, coneLe_nonnegOrthant_iff.mpr hu⟩,
    hmk ⟨coneLe_nonnegOrthant_iff.mpr hu, coneLe_refl hC _⟩⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem tendsto_equil_of_subequilibrium {C : Set E} (hC : IsSolidOrderCone C)
    (hN : IsNormalOrderCone C) {Φ : ℝ → E → E} (hΦ : IsConeMonotoneSemiflow C Φ) {u : E}
    (hsub : ∀ t ≥ (0 : ℝ), ConeLe C u (Φ t u))
    (hcomp : IsCompact (closure ((fun t ↦ Φ t u) '' Ici 0))) : ∃ e : E, ConeLe C u e ∧
      (∀ t ≥ (0 : ℝ), Φ t e = e) ∧ Tendsto (fun t ↦ Φ t u) atTop (𝓝 e) := by
  obtain ⟨e, _, φ, hφ_m, hφ_l⟩ := hcomp.isSeqCompact fun n : ℕ ↦
    subset_closure ⟨(n : ℝ), Nat.cast_nonneg n, rfl⟩
  have hle_e t (ht : 0 ≤ t) : ConeLe C (Φ t u) e := hC.isClosed.mem_of_tendsto
    (hφ_l.sub tendsto_const_nhds) (by
      filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ_m.tendsto_atTop).eventually
        (eventually_ge_atTop t)] with k hk; exact orbit_monotone_of_subequil hΦ hsub ht hk)
  have htend : Tendsto (fun t ↦ Φ t u) atTop (𝓝 e) := by
    obtain ⟨K, hK_pos, hK⟩ := hN; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hφ_l) (ε / K) (div_pos hε hK_pos)
    refine ⟨(φ k₀ : ℝ), fun t ht ↦ ?_⟩
    have hn := hK (e - Φ t u) (e - Φ (φ k₀ : ℝ) u) (hle_e t ((Nat.cast_nonneg _).trans ht))
      (by rw [sub_sub_sub_cancel_left]; exact orbit_monotone_of_subequil hΦ hsub
            (Nat.cast_nonneg _) ht)
    have hdk : ‖e - Φ (φ k₀ : ℝ) u‖ < ε / K := by
      simpa [dist_comm, dist_eq_norm] using hk₀ k₀ le_rfl
    rw [dist_comm, dist_eq_norm]
    exact hn.trans_lt ((mul_lt_mul_of_pos_left hdk hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne'))
  exact ⟨e, by simpa [hΦ.1.map_zero] using hle_e 0 le_rfl,
    equil_of_tendsto_semigroup hΦ.1 htend, htend⟩

theorem tendsto_equil_of_superequilibrium {C : Set E} (hC : IsSolidOrderCone C)
    (hN : IsNormalOrderCone C) {Φ : ℝ → E → E} (hΦ : IsConeMonotoneSemiflow C Φ) {u : E}
    (hsup : ∀ t ≥ (0 : ℝ), ConeLe C (Φ t u) u)
    (hcomp : IsCompact (closure ((fun t ↦ Φ t u) '' Ici 0))) : ∃ e : E, ConeLe C e u ∧
      (∀ t ≥ (0 : ℝ), Φ t e = e) ∧ Tendsto (fun t ↦ Φ t u) atTop (𝓝 e) := by
  let Ψ : ℝ → E → E := fun t x ↦ -Φ t (-x); have hΨ : IsConeMonotoneSemiflow C Ψ :=
    ⟨⟨fun x ↦ by simp [Ψ, hΦ.1.map_zero], fun t s ht hs x ↦ by simp [Ψ, hΦ.1.map_add ht hs],
      fun t ht ↦ continuous_neg.comp ((hΦ.1.continuous_map ht).comp continuous_neg)⟩,
    fun t ht x y hxy ↦ coneLe_iff.mpr <| by
      dsimp [Ψ]; rw [neg_sub_neg]; exact hΦ.2 ht (coneLe_iff.mpr (by rw [neg_sub_neg]; exact hxy))⟩
  obtain ⟨e, he_u, he_eq, htend⟩ := tendsto_equil_of_subequilibrium (u := -u) hC hN hΨ
    (fun t ht ↦ coneLe_iff.mpr (by dsimp [Ψ]; rw [neg_neg, neg_sub_neg]; exact hsup t ht))
    ((hcomp.image continuous_neg).of_isClosed_subset isClosed_closure (closure_minimal
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨Φ t u, subset_closure ⟨t, ht, rfl⟩, by simp [Ψ]⟩)
      (hcomp.image continuous_neg).isClosed))
  exact ⟨-e, by simpa [coneLe_iff, sub_neg_eq_add, add_comm] using he_u,
    fun t ht ↦ by simpa [Ψ] using congrArg Neg.neg (he_eq t ht), by simpa [Ψ] using htend.neg⟩

theorem exists_extremal_equilibria_coneOrderInterval {C : Set E} (hC : IsSolidOrderCone C)
    (hN : IsNormalOrderCone C) {Φ : ℝ → E → E} (hΦ : IsConeMonotoneSemiflow C Φ)
    {uLow uHigh : E} (hu : ConeLe C uLow uHigh) (hsub : ∀ t ≥ (0 : ℝ), ConeLe C uLow (Φ t uLow))
    (hsup : ∀ t ≥ (0 : ℝ), ConeLe C (Φ t uHigh) uHigh)
    (hcompLow : IsCompact (closure ((fun t ↦ Φ t uLow) '' Ici 0)))
    (hcompHigh : IsCompact (closure ((fun t ↦ Φ t uHigh) '' Ici 0))) :
    ∃ eLow eHigh : E, eLow ∈ coneOrderInterval C uLow uHigh ∧
      eHigh ∈ coneOrderInterval C uLow uHigh ∧ ConeLe C eLow eHigh ∧
      (∀ t ≥ (0 : ℝ), Φ t eLow = eLow) ∧ (∀ t ≥ (0 : ℝ), Φ t eHigh = eHigh) ∧
      Tendsto (fun t ↦ Φ t uLow) atTop (𝓝 eLow) ∧ Tendsto (fun t ↦ Φ t uHigh) atTop (𝓝 eHigh) ∧
      ∀ p ∈ coneOrderInterval C uLow uHigh, (∀ t ≥ (0 : ℝ), Φ t p = p) →
        p ∈ coneOrderInterval C eLow eHigh := by
  obtain ⟨eL, huL, heL_eq, htL⟩ := tendsto_equil_of_subequilibrium hC hN hΦ hsub hcompLow
  obtain ⟨eH, heH_u, heH_eq, htH⟩ := tendsto_equil_of_superequilibrium hC hN hΦ hsup hcompHigh
  have he_le : ConeLe C eL eH := hC.isClosed.mem_of_tendsto (htH.sub htL)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hΦ.2 ht hu)
  refine ⟨eL, eH, ⟨huL, he_le.trans hC heH_u⟩, ⟨huL.trans hC he_le, heH_u⟩, he_le, heL_eq,
    heH_eq, htL, htH, fun p hp hp_eq ↦ ⟨?_, ?_⟩⟩ <;> exact hC.isClosed.mem_of_tendsto
      (by first | exact tendsto_const_nhds.sub htL | exact htH.sub tendsto_const_nhds)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          first | simpa [hp_eq t ht] using hΦ.2 ht hp.1 | simpa [hp_eq t ht] using hΦ.2 ht hp.2)

/-- **Order-interval dichotomy for strongly monotone semiflows**: on a solid normal cone `C` with
sub/superequilibria `uLow ≤_C uHigh` having precompact orbits, either `eLow = eHigh` and every
orbit in `[uLow, uHigh]_C` converges to `eLow`, or `ConeStronglyLt C eLow eHigh`. -/
theorem stronglyMonotone_orderInterval_dichotomy {C : Set E} (hC : IsSolidOrderCone C)
    (hN : IsNormalOrderCone C) {Φ : ℝ → E → E} (hΦ : IsStronglyConeMonotoneSemiflow C Φ)
    {uLow uHigh : E} (hu : ConeLe C uLow uHigh) (hsub : ∀ t ≥ (0 : ℝ), ConeLe C uLow (Φ t uLow))
    (hsup : ∀ t ≥ (0 : ℝ), ConeLe C (Φ t uHigh) uHigh)
    (hcompLow : IsCompact (closure ((fun t ↦ Φ t uLow) '' Ici 0)))
    (hcompHigh : IsCompact (closure ((fun t ↦ Φ t uHigh) '' Ici 0))) :
    ∃ eLow eHigh : E, eLow ∈ coneOrderInterval C uLow uHigh ∧
      eHigh ∈ coneOrderInterval C uLow uHigh ∧ ConeLe C eLow eHigh ∧
      (∀ t ≥ (0 : ℝ), Φ t eLow = eLow) ∧ (∀ t ≥ (0 : ℝ), Φ t eHigh = eHigh) ∧
      Tendsto (fun t ↦ Φ t uLow) atTop (𝓝 eLow) ∧ Tendsto (fun t ↦ Φ t uHigh) atTop (𝓝 eHigh) ∧
      (∀ p ∈ coneOrderInterval C uLow uHigh, (∀ t ≥ (0 : ℝ), Φ t p = p) →
        p ∈ coneOrderInterval C eLow eHigh) ∧
      ((eLow = eHigh ∧ ∀ x ∈ coneOrderInterval C uLow uHigh,
        Tendsto (fun t ↦ Φ t x) atTop (𝓝 eLow)) ∨ ConeStronglyLt C eLow eHigh) := by
  have hmono := hΦ.isConeMonotoneSemiflow hC.zero_mem
  obtain ⟨eL, eH, h1, h2, he_le, h4, h5, htL, htH, hbd⟩ :=
    exists_extremal_equilibria_coneOrderInterval hC hN hmono hu hsub hsup hcompLow hcompHigh
  refine ⟨eL, eH, h1, h2, he_le, h4, h5, htL, htH, hbd, ?_⟩; rcases eq_or_ne eL eH with rfl | hne
  · refine Or.inl ⟨rfl, fun x hx ↦ tendsto_of_coneLe_sandwich hN ?_ ?_ htL htH⟩ <;>
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht <;>
      [exact hmono.2 ht hx.1; exact hmono.2 ht hx.2]
  · right; simpa [h4 1 zero_le_one, h5 1 zero_le_one] using hΦ.2 zero_lt_one ⟨he_le, hne⟩

theorem stronglyMonotone_orderInterval_dichotomy_orthant {ι : Type*} [Finite ι]
    {Φ : ℝ → (ι → ℝ) → (ι → ℝ)} (hΦ : IsStronglyConeMonotoneSemiflow (nonnegOrthant ι) Φ)
    {uLow uHigh : ι → ℝ} (hu : uLow ≤ uHigh) (hsub : ∀ t ≥ (0 : ℝ), uLow ≤ Φ t uLow)
    (hsup : ∀ t ≥ (0 : ℝ), Φ t uHigh ≤ uHigh) :
    ∃ eLow eHigh : ι → ℝ, eLow ∈ Icc uLow uHigh ∧ eHigh ∈ Icc uLow uHigh ∧ eLow ≤ eHigh ∧
      (∀ t ≥ (0 : ℝ), Φ t eLow = eLow) ∧ (∀ t ≥ (0 : ℝ), Φ t eHigh = eHigh) ∧
      Tendsto (fun t ↦ Φ t uLow) atTop (𝓝 eLow) ∧ Tendsto (fun t ↦ Φ t uHigh) atTop (𝓝 eHigh) ∧
      (∀ p ∈ Icc uLow uHigh, (∀ t ≥ (0 : ℝ), Φ t p = p) → p ∈ Icc eLow eHigh) ∧
      ((eLow = eHigh ∧ ∀ x ∈ Icc uLow uHigh, Tendsto (fun t ↦ Φ t x) atTop (𝓝 eLow)) ∨
        (∀ i, eLow i < eHigh i)) := by
  have := Fintype.ofFinite ι; have hC := isSolidOrderCone_nonnegOrthant ι
  have hN := isNormalOrderCone_nonnegOrthant ι
  have ⟨hcL, hcH⟩ := isCompact_closure_orbit_orthant_Icc
    (hΦ.isConeMonotoneSemiflow hC.zero_mem) hu hsub hsup
  simpa only [coneOrderInterval_nonnegOrthant_eq_Icc, coneLe_nonnegOrthant_iff,
    coneStronglyLt_nonnegOrthant_iff] using
    stronglyMonotone_orderInterval_dichotomy hC hN hΦ (coneLe_nonnegOrthant_iff.mpr hu)
      (fun t ht ↦ coneLe_nonnegOrthant_iff.mpr (hsub t ht))
      (fun t ht ↦ coneLe_nonnegOrthant_iff.mpr (hsup t ht)) hcL hcH
end OrderIntervalDichotomy

/-! ### 4. Strictly Subhomogeneous Positive Cooperative Systems -/
section StrictlySubhomogeneous
/-- A semiflow `Φ : ℝ → E → E` is **strictly subhomogeneous** on `interior C` if
`ConeStronglyLt C (lam • Φ t x) (Φ t (lam • x))` for all `t > 0`, `lam ∈ (0, 1)`, and
`x ∈ interior C`. -/
def IsStrictlySubhomogeneous {E : Type*} [TopologicalSpace E] [Sub E] [SMul ℝ E]
    (C : Set E) (Φ : ℝ → E → E) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃lam : ℝ⦄, lam ∈ Ioo (0 : ℝ) 1 → ∀ ⦃x : E⦄, x ∈ interior C →
    ConeStronglyLt C (lam • Φ t x) (Φ t (lam • x))

theorem isStrictlySubhomogeneous_def {E : Type*} [TopologicalSpace E] [Sub E] [SMul ℝ E]
    (C : Set E) (Φ : ℝ → E → E) : IsStrictlySubhomogeneous C Φ =
      (∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃lam : ℝ⦄, lam ∈ Ioo (0 : ℝ) 1 → ∀ ⦃x : E⦄, x ∈ interior C →
        ConeStronglyLt C (lam • Φ t x) (Φ t (lam • x))) := by rfl

@[simp, grind =] theorem isStrictlySubhomogeneous_iff {E : Type*} [TopologicalSpace E]
    [Sub E] [SMul ℝ E] {C : Set E} {Φ : ℝ → E → E} : IsStrictlySubhomogeneous C Φ ↔
      ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃lam : ℝ⦄, lam ∈ Ioo (0 : ℝ) 1 → ∀ ⦃x : E⦄, x ∈ interior C →
        ConeStronglyLt C (lam • Φ t x) (Φ t (lam • x)) := by rfl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma coneLe_equil_of_isStrictlySubhomogeneous {C : Set E} (hC : IsSolidOrderCone C)
    {Φ : ℝ → E → E} (hΦ : IsConeMonotoneSemiflow C Φ) (hsub : IsStrictlySubhomogeneous C Φ)
    {p q : E} (hp : p ∈ interior C) (hq : q ∈ interior C)
    (hp_eq : ∀ t ≥ (0 : ℝ), Φ t p = p) (hq_eq : ∀ t ≥ (0 : ℝ), Φ t q = q) : ConeLe C p q := by
  by_cases hE : Nontrivial E
  · let S : Set ℝ := {lam : ℝ | 0 < lam ∧ ConeLe C (lam • p) q}; have hS_ne : S.Nonempty :=
      let ⟨l, hl, hm⟩ := exists_Ioo_sub_smul_mem_of_mem_interior hq p; ⟨l, hl.1, hm⟩
    have hS_bdd : BddAbove S := by
      by_contra hnb; choose lam hS hl using fun n : ℕ ↦ not_bddAbove_iff.mp hnb (n + 1)
      have htop : Tendsto lam atTop atTop := tendsto_atTop_mono (fun n ↦ (hl n).le)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact hC.zero_notMem_interior ((hC.pointed (interior_subset hp) (hC.isClosed.mem_of_tendsto
        (by simpa using ((tendsto_inv_atTop_zero.comp htop).smul_const q).sub tendsto_const_nhds)
        (Eventually.of_forall fun n ↦ by
          simpa [smul_sub, inv_smul_smul₀ (hS n).1.ne'] using
            hC.smul_mem (inv_nonneg.mpr (hS n).1.le) (hS n).2))) ▸ hp)
    let lStar := sSup S
    have hl_pos : 0 < lStar := let ⟨_, h⟩ := hS_ne; lt_of_lt_of_le h.1 (le_csSup hS_bdd h)
    have hl_le : ConeLe C (lStar • p) q :=
      let ⟨_, _, ha_lim, ha_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
      hC.isClosed.mem_of_tendsto (tendsto_const_nhds.sub (ha_lim.smul_const p))
        (Eventually.of_forall fun n ↦ (ha_mem n).2)
    have hl_ge : 1 ≤ lStar := by
      by_contra hlt; obtain ⟨δ, hδ, hδm⟩ := exists_Ioo_sub_smul_mem_of_mem_interior
        (ConeStronglyLt.of_coneStronglyLt_of_coneLe hC
          (hp_eq 1 zero_le_one ▸ hsub zero_lt_one ⟨hl_pos, not_le.mp hlt⟩ hp)
          (hq_eq 1 zero_le_one ▸ hΦ.2 zero_le_one hl_le)) p
      linarith [le_csSup hS_bdd (⟨by linarith [hδ.1], by rwa [coneLe_iff,
        show q - (lStar + δ) • p = (q - lStar • p) - δ • p by rw [add_smul]; abel]⟩ :
        lStar + δ ∈ S), hδ.1]
    have hqp : q - p = (q - lStar • p) + (lStar - 1) • p := by rw [sub_smul, one_smul]; abel
    exact coneLe_iff.mpr <| hqp ▸ hC.add_mem hl_le
      (hC.smul_mem (sub_nonneg.mpr hl_ge) (interior_subset hp))
  · let _ := not_nontrivial_iff_subsingleton.mp hE
    rw [Subsingleton.elim p q]; exact coneLe_refl hC q

private lemma subhomogeneous_tendsto_of_endpoints {C : Set E} (hC : IsSolidOrderCone C)
    (hN : IsNormalOrderCone C) {Φ : ℝ → E → E} (hΦ : IsConeMonotoneSemiflow C Φ)
    (hsub : IsStrictlySubhomogeneous C Φ) {p x : E} (hp : p ∈ interior C) (hx : x ∈ interior C)
    (hp_eq : ∀ t ≥ (0 : ℝ), Φ t p = p)
    (huniq : ∀ q ∈ interior C, (∀ t ≥ (0 : ℝ), Φ t q = q) → q = p)
    (hpre : ∀ uLow uHigh : E, uLow ∈ interior C → uHigh ∈ interior C → ConeLe C uLow uHigh →
      (∀ t ≥ (0 : ℝ), ConeLe C uLow (Φ t uLow)) → (∀ t ≥ (0 : ℝ), ConeLe C (Φ t uHigh) uHigh) →
      IsCompact (closure ((fun t ↦ Φ t uLow) '' Ici 0)) ∧
      IsCompact (closure ((fun t ↦ Φ t uHigh) '' Ici 0))) :
    Tendsto (fun t ↦ Φ t x) atTop (𝓝 p) := by
  by_cases hE : Nontrivial E
  · obtain ⟨l₁, hl₁, hle_x⟩ := exists_Ioo_sub_smul_mem_of_mem_interior hx p
    obtain ⟨r, hr, hr_mem⟩ := exists_Ioo_sub_smul_mem_of_mem_interior hp x
    let l₂ := r⁻¹; have hl₂ : 0 < l₂ := inv_pos.mpr hr.1
    have hinv (y : E) : l₂ • p - y = l₂ • (p - r • y) := by
      dsimp [l₂]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
    let uL := l₁ • p; let uH := l₂ • p
    have hsL t (ht : 0 ≤ t) : ConeLe C uL (Φ t uL) := (eq_or_lt_of_le ht).elim
      (fun h ↦ by subst h; rw [hΦ.1.map_zero]; exact coneLe_refl hC uL)
      fun hpos ↦ by simpa [hp_eq t ht, uL] using (hsub hpos hl₁ hp).coneLe
    have hsH t (ht : 0 ≤ t) : ConeLe C (Φ t uH) uH := (eq_or_lt_of_le ht).elim
      (fun h ↦ by subst h; rw [hΦ.1.map_zero]; exact coneLe_refl hC uH) fun hpos ↦ by
        have hst := hsub hpos hr (hC.smul_mem_interior hl₂ hp)
        rw [show r • uH = p by dsimp [uH, l₂]; rw [smul_smul, mul_inv_cancel₀ hr.1.ne', one_smul],
          hp_eq t ht] at hst
        exact coneLe_iff.mpr <| hinv (Φ t uH) ▸ hC.smul_mem hl₂.le hst.coneLe
    have hLH : ConeLe C uL uH := coneLe_iff.mpr <| (show uH - uL = (l₂ - l₁) • p by
      dsimp [uH, uL]; rw [sub_smul]) ▸ hC.smul_mem
        (by linarith [hl₁.2, (one_lt_inv₀ hr.1).mpr hr.2]) (interior_subset hp)
    obtain ⟨hcL, hcH⟩ := hpre uL uH (hC.smul_mem_interior hl₁.1 hp)
      (hC.smul_mem_interior hl₂ hp) hLH hsL hsH
    obtain ⟨eL, huLe, heL_eq, htL⟩ := tendsto_equil_of_subequilibrium hC hN hΦ hsL hcL
    obtain ⟨eH, _, heH_eq, htH⟩ := tendsto_equil_of_superequilibrium hC hN hΦ hsH hcH
    have heL_int : eL ∈ interior C := (show eL = uL + (eL - uL) by abel) ▸
      hC.mem_interior_add_of_mem (hC.smul_mem_interior hl₁.1 hp) huLe
    have heLH : ConeLe C eL eH := hC.isClosed.mem_of_tendsto (htH.sub htL)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hΦ.2 ht hLH)
    refine tendsto_of_coneLe_sandwich hN ?_ ?_ (huniq eL heL_int heL_eq ▸ htL)
      (huniq eH ((show eH = eL + (eH - eL) by abel) ▸
        hC.mem_interior_add_of_mem heL_int heLH) heH_eq ▸ htH) <;>
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht <;>
      [exact hΦ.2 ht hle_x; exact hΦ.2 ht (coneLe_iff.mpr <| hinv x ▸ hC.smul_mem hl₂.le hr_mem)]
  · let _ := not_nontrivial_iff_subsingleton.mp hE
    exact (tendsto_congr fun _ ↦ Subsingleton.elim _ _).mpr tendsto_const_nhds

/-- **Uniqueness and global interior attraction for strictly subhomogeneous monotone semiflows**:
(a) at most one equilibrium exists in `interior C`; and (b) if every orbit in `interior C` has
compact closure and `p ∈ interior C` is an equilibrium, every `x ∈ interior C` converges to `p`. -/
theorem subhomogeneous_monotone_uniquePositiveEquil {C : Set E} (hC : IsSolidOrderCone C)
    (hN : IsNormalOrderCone C) {Φ : ℝ → E → E} (hΦ : IsConeMonotoneSemiflow C Φ)
    (hsub : IsStrictlySubhomogeneous C Φ) : (∀ p ∈ interior C, ∀ q ∈ interior C,
      (∀ t ≥ (0 : ℝ), Φ t p = p) → (∀ t ≥ (0 : ℝ), Φ t q = q) → p = q) ∧
    ((∀ y ∈ interior C, IsCompact (closure ((fun t ↦ Φ t y) '' Ici 0))) →
      ∀ p ∈ interior C, (∀ t ≥ (0 : ℝ), Φ t p = p) →
        ∀ x ∈ interior C, Tendsto (fun t ↦ Φ t x) atTop (𝓝 p)) :=
  have huniq p (hp : p ∈ interior C) q (hq : q ∈ interior C)
      (hp_eq : ∀ t ≥ (0 : ℝ), Φ t p = p) (hq_eq : ∀ t ≥ (0 : ℝ), Φ t q = q) :=
    (coneLe_equil_of_isStrictlySubhomogeneous hC hΦ hsub hp hq hp_eq hq_eq).antisymm hC
      (coneLe_equil_of_isStrictlySubhomogeneous hC hΦ hsub hq hp hq_eq hp_eq)
  ⟨huniq, fun hpre p hp hp_eq _ hx ↦ subhomogeneous_tendsto_of_endpoints hC hN hΦ hsub
    hp hx hp_eq (fun q hq hq_eq ↦ huniq q hq p hp hq_eq hp_eq)
    (fun uL uH huL huH _ _ _ ↦ ⟨hpre uL huL, hpre uH huH⟩)⟩

theorem subhomogeneous_monotone_uniquePositiveEquil_orthant {ι : Type*} [Finite ι]
    {Φ : ℝ → (ι → ℝ) → (ι → ℝ)} (hΦ : IsConeMonotoneSemiflow (nonnegOrthant ι) Φ)
    (hsub : IsStrictlySubhomogeneous (nonnegOrthant ι) Φ) {p : ι → ℝ}
    (hp : p ∈ interior (nonnegOrthant ι)) (hp_eq : ∀ t ≥ (0 : ℝ), Φ t p = p) :
    (∀ q ∈ interior (nonnegOrthant ι), (∀ t ≥ (0 : ℝ), Φ t q = q) → p = q) ∧
      ∀ x ∈ interior (nonnegOrthant ι), Tendsto (fun t ↦ Φ t x) atTop (𝓝 p) :=
  let _ := Fintype.ofFinite ι
  let hC := isSolidOrderCone_nonnegOrthant ι; let hN := isNormalOrderCone_nonnegOrthant ι
  let hmain := subhomogeneous_monotone_uniquePositiveEquil hC hN hΦ hsub
  ⟨fun q hq hq_eq ↦ hmain.1 p hp q hq hp_eq hq_eq, fun _ hx ↦
    subhomogeneous_tendsto_of_endpoints hC hN hΦ hsub hp hx hp_eq
      (fun q hq hq_eq ↦ hmain.1 q hq p hp hq_eq hp_eq) fun _ _ _ _ huLH hsL hsH ↦
        isCompact_closure_orbit_orthant_Icc hΦ (coneLe_nonnegOrthant_iff.mp huLH)
          (fun t ht ↦ coneLe_nonnegOrthant_iff.mp (hsL t ht))
          (fun t ht ↦ coneLe_nonnegOrthant_iff.mp (hsH t ht))⟩
end StrictlySubhomogeneous

/-! ### 5. Competitive Planar Reversal and Planar Bounded Orbit Convergence -/
section PlanarCompetitive
/-- A planar vector field `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` is **competitive** on `D` if it is
off-diagonal antitone. -/
def IsPlanarCompetitive (D : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i : Fin 2, x i = y i → (∀ j, x j ≤ y j) → f y i ≤ f x i

theorem isPlanarCompetitive_def (D : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    IsPlanarCompetitive D f =
      (∀ x ∈ D, ∀ y ∈ D, ∀ i : Fin 2, x i = y i → (∀ j, x j ≤ y j) → f y i ≤ f x i) := by rfl

@[simp, grind =] theorem isPlanarCompetitive_iff
    {D : Set (Fin 2 → ℝ)} {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} : IsPlanarCompetitive D f ↔
      ∀ x ∈ D, ∀ y ∈ D, ∀ i : Fin 2, x i = y i → (∀ j, x j ≤ y j) → f y i ≤ f x i := by rfl

/-- The Southeast cone `{(w₀, w₁) | 0 ≤ w₀ ∧ w₁ ≤ 0}` in `Fin 2 → ℝ`. -/
def seCone : Set (Fin 2 → ℝ) := {w | 0 ≤ w 0 ∧ w 1 ≤ 0}

theorem seCone_def : seCone = {w : Fin 2 → ℝ | 0 ≤ w 0 ∧ w 1 ≤ 0} := by rfl

@[simp, grind =] theorem mem_seCone_iff {w : Fin 2 → ℝ} : w ∈ seCone ↔ 0 ≤ w 0 ∧ w 1 ≤ 0 := by rfl

/-- Reflection `(x₀, x₁) ↦ (x₀, -x₁)` conjugating `nonnegOrthant (Fin 2)` to `seCone`. -/
def seReflect (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0, -x 1]

theorem seReflect_def : seReflect = fun x : Fin 2 → ℝ ↦ ![x 0, -x 1] := by rfl

@[simp, grind =] theorem seReflect_apply (x : Fin 2 → ℝ) : seReflect x = ![x 0, -x 1] := by rfl

theorem seReflect_involutive (x : Fin 2 → ℝ) : seReflect (seReflect x) = x := by
  ext i; fin_cases i <;> simp

private lemma seReflect_sub (x y : Fin 2 → ℝ) : seReflect x - seReflect y = seReflect (x - y) := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]; ring

private lemma continuous_seReflect : Continuous seReflect := continuous_pi fun i ↦ by
  rcases fin2_eq i with rfl | rfl
  exacts [continuous_apply 0, continuous_neg.comp (continuous_apply 1)]

theorem norm_seReflect (x : Fin 2 → ℝ) : ‖seReflect x‖ = ‖x‖ := by
  have hle (y : Fin 2 → ℝ) : ‖seReflect y‖ ≤ ‖y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr
    fun i ↦ by fin_cases i <;> simpa [seReflect_apply] using norm_le_pi_norm y _
  exact le_antisymm (hle x) ((congrArg norm (seReflect_involutive x)).symm ▸ hle (seReflect x))

theorem isSolidOrderCone_seCone : IsSolidOrderCone seCone :=
  ⟨(show seCone = ((fun w : Fin 2 → ℝ ↦ w 0) ⁻¹' Ici 0) ∩ ((fun w : Fin 2 → ℝ ↦ w 1) ⁻¹' Iic 0)
      by ext w; simp) ▸ (isClosed_Ici.preimage (continuous_apply 0)).inter
      (isClosed_Iic.preimage (continuous_apply 1)), by simp,
    fun _ hx _ hy ↦ ⟨add_nonneg hx.1 hy.1, add_nonpos hx.2 hy.2⟩,
    fun _ hc _ hx ↦ ⟨mul_nonneg hc hx.1, mul_nonpos_of_nonneg_of_nonpos hc hx.2⟩,
    fun x hx hnx ↦ by ext i; fin_cases i <;>
      [exact le_antisymm (neg_nonneg.mp hnx.1) hx.1; exact le_antisymm hx.2 (neg_nonpos.mp hnx.2)],
    ⟨![1, -1], interior_maximal (s := seCone) (t := {w : Fin 2 → ℝ | 0 < w 0} ∩ {w | w 1 < 0})
      (fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩) ((isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 1) continuous_const)) (by norm_num)⟩⟩

theorem isNormalOrderCone_seCone : IsNormalOrderCone seCone := ⟨1, zero_lt_one, fun x y hx hyx ↦ by
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg y)]; intro i; fin_cases i
  · change |x 0| ≤ ‖y‖; rw [abs_of_nonneg hx.1]
    exact (sub_nonneg.mp hyx.1).trans ((le_abs_self _).trans (norm_le_pi_norm y 0))
  · change |x 1| ≤ ‖y‖; rw [abs_of_nonpos hx.2]
    exact (neg_le_neg (sub_nonpos.mp hyx.2)).trans ((neg_le_abs _).trans (norm_le_pi_norm y 1))⟩

theorem isPlanarCompetitive_iff_satisfiesKamke_neg {D : Set (Fin 2 → ℝ)}
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} :
    IsPlanarCompetitive D f ↔ SatisfiesKamkeQuasimonotone D (-f) :=
  ⟨fun hf x hx y hy i hxi hle ↦ neg_le_neg (hf x hx y hy i hxi hle),
   fun hf x hx y hy i hxi hle ↦ neg_le_neg_iff.mp (hf x hx y hy i hxi hle)⟩

theorem isPlanarCompetitive_iff_satisfiesKamke_seReflect {D : Set (Fin 2 → ℝ)}
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} : IsPlanarCompetitive D f ↔
      SatisfiesKamkeQuasimonotone (seReflect '' D) (seReflect ∘ f ∘ seReflect) := by
  refine ⟨?_, fun hf x hx y hy i hxi hle ↦ ?_⟩
  · rintro hf _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ i hxi hle
    simp only [Function.comp_apply, seReflect_involutive]; rcases fin2_eq i with rfl | rfl
    · exact hf y hy x hx 0 hxi.symm fun j ↦ by
        fin_cases j; exacts [hxi.symm.le, neg_le_neg_iff.mp (hle 1)]
    · exact neg_le_neg (hf x hx y hy 1 (neg_inj.mp hxi) fun j ↦ by
        fin_cases j; exacts [hle 0, (neg_inj.mp hxi).le])
  · rcases fin2_eq i with rfl | rfl
    · have h := hf (seReflect y) ⟨y, hy, rfl⟩ (seReflect x) ⟨x, hx, rfl⟩ 0 hxi.symm fun j ↦ by
        fin_cases j <;> simp [hxi, hle 1]
      simp only [Function.comp_apply, seReflect_involutive] at h
      simpa only [seReflect_apply, Matrix.cons_val_zero] using h
    · have h := hf (seReflect x) ⟨x, hx, rfl⟩ (seReflect y) ⟨y, hy, rfl⟩ 1 (by simp [hxi])
        fun j ↦ by rcases fin2_eq j with rfl | rfl <;> simp [hxi, hle 0]
      simp only [Function.comp_apply, seReflect_involutive] at h
      simp only [seReflect_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      exact neg_le_neg_iff.mp h

theorem IsPlanarCompetitive.deriv_update_nonpos {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hf : IsPlanarCompetitive D f) {x : Fin 2 → ℝ} (hx : x ∈ D) :
    deriv (fun s ↦ f (Function.update x 1 s) 0) (x 1) ≤ 0 ∧
      deriv (fun s ↦ f (Function.update x 0 s) 1) (x 0) ≤ 0 :=
  have hd : ∀ {i j : Fin 2}, i ≠ j → deriv (fun s ↦ f (Function.update x j s) i) (x j) ≤ 0 :=
    fun {i j} hij ↦ neg_nonneg.mp <| by
      have h := (isPlanarCompetitive_iff_satisfiesKamke_neg.mp hf).deriv_update_nonneg hD hx hij
      change 0 ≤ deriv (-(fun s ↦ f (Function.update x j s) i)) (x j) at h; rwa [deriv.neg] at h
  ⟨hd (by decide), hd (by decide)⟩

theorem isPlanarCompetitive_iff_deriv_nonpos {D : Set (Fin 2 → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hf_diff : DifferentiableOn ℝ f D) : IsPlanarCompetitive D f ↔ ∀ x ∈ D,
      deriv (fun s ↦ f (Function.update x 1 s) 0) (x 1) ≤ 0 ∧
      deriv (fun s ↦ f (Function.update x 0 s) 1) (x 0) ≤ 0 := by
  rw [isPlanarCompetitive_iff_satisfiesKamke_neg,
    satisfiesKamkeQuasimonotone_iff_deriv_update_nonneg hD_open hD_conv hf_diff.neg]
  have hneg x i j : deriv (fun s ↦ (-f) (Function.update x j s) i) (x j) =
      -deriv (fun s ↦ f (Function.update x j s) i) (x j) :=
    (deriv.neg : deriv (-(fun s ↦ f (Function.update x j s) i)) (x j) = _)
  refine ⟨fun h x hx ↦ ⟨neg_nonneg.mp (hneg x 0 1 ▸ h x hx 0 1 (by decide)),
    neg_nonneg.mp (hneg x 1 0 ▸ h x hx 1 0 (by decide))⟩, fun h x hx i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij ⊢ <;>
    rw [hneg] <;> [exact neg_nonneg.mpr (h x hx).1; exact neg_nonneg.mpr (h x hx).2]

theorem isPlanarCompetitive_flow_seCone_orderPreserving_iff {D : Set (Fin 2 → ℝ)}
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {L : ℝ≥0} {Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hD_se : ∀ x ∈ D, ∀ y ∈ D, ![max (x 0) (y 0), min (x 1) (y 1)] ∈ D)
    (hf_lip : LipschitzOnWith L f D) (hΦ_zero : ∀ x ∈ D, Φ 0 x = x)
    (hΦ_mem : ∀ t ≥ (0 : ℝ), ∀ x ∈ D, Φ t x ∈ D)
    (hΦ_cont : ∀ x ∈ D, ContinuousOn (fun s ↦ Φ s x) (Ici 0))
    (hΦ_deriv : ∀ x ∈ D, ∀ t ≥ (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun s ↦ Φ s x i) (f (Φ t x) i) (Ici t) t) : IsPlanarCompetitive D f ↔
      ∀ t ≥ (0 : ℝ), ∀ x ∈ D, ∀ y ∈ D, ConeLe seCone x y → ConeLe seCone (Φ t x) (Φ t y) := by
  let Ψ (t : ℝ) (u : Fin 2 → ℝ) := seReflect (Φ t (seReflect u))
  have hed a b : edist (seReflect a) (seReflect b) = edist a b := by
    simp only [eDist_eq_eNorm_sub, seReflect_sub, eNorm_eq_nnNorm]; congr 1; ext
    exact norm_seReflect _
  have hΨ_cont : ∀ u ∈ seReflect '' D, ContinuousOn (fun s ↦ Ψ s u) (Ici 0) := by
    rintro _ ⟨x, hx, rfl⟩; exact (continuous_seReflect.comp_continuousOn (hΦ_cont x hx)).congr
      fun s _ ↦ by dsimp [Ψ]; rw [seReflect_involutive]
  have hΨ_deriv : ∀ u ∈ seReflect '' D, ∀ t ≥ (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun s ↦ Ψ s u i) ((seReflect ∘ f ∘ seReflect) (Ψ t u) i) (Ici t) t := by
    rintro _ ⟨x, hx, rfl⟩ t ht i
    have h0 : HasDerivWithinAt (fun s ↦ seReflect (Φ s x) i)
        (seReflect (f (Φ t x)) i) (Ici t) t := by
      rcases fin2_eq i with rfl | rfl
      · simpa only [seReflect_apply, Matrix.cons_val_zero] using hΦ_deriv x hx t ht 0
      · simpa only [seReflect_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.neg_def]
          using (hΦ_deriv x hx t ht 1).neg
    refine (h0.congr_of_eventuallyEq_of_mem (eventually_nhdsWithin_of_forall fun s _ ↦ by
      dsimp [Ψ]; rw [seReflect_involutive]) (mem_Ici.mpr le_rfl)).congr_deriv
      (by dsimp only [Ψ, Function.comp_def]; rw [seReflect_involutive, seReflect_involutive])
  rw [isPlanarCompetitive_iff_satisfiesKamke_seReflect, kamke_flow_orderPreserving_iff
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        refine ⟨![max (x 0) (y 0), min (x 1) (y 1)], hD_se x hx y hy, funext fun i ↦ ?_⟩
        rcases fin2_eq i with rfl | rfl; · rfl
        · dsimp [seReflect]; rcases le_total (x 1) (y 1) with h | h <;> simp [h])
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        simpa only [Function.comp_apply, seReflect_involutive, hed] using hf_lip hx hy)
    (by rintro _ ⟨x, hx, rfl⟩; dsimp [Ψ]; rw [seReflect_involutive, hΦ_zero x hx])
    (by rintro t ht _ ⟨x, hx, rfl⟩
        exact ⟨Φ t x, hΦ_mem t ht x hx, by dsimp [Ψ]; rw [seReflect_involutive]⟩) hΨ_cont hΨ_deriv]
  constructor
  · intro h t ht x hx y hy hle; have hr := h t ht _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      fun i ↦ by fin_cases i; exacts [sub_nonneg.mp hle.1, neg_le_neg (sub_nonpos.mp hle.2)]
    have h0 := hr 0; have h1 := hr 1; simp only [Ψ, seReflect_involutive] at h0 h1
    simp only [seReflect_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    exact ⟨sub_nonneg.mpr h0, sub_nonpos.mpr (neg_le_neg_iff.mp h1)⟩
  · rintro h t ht _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hle i
    have hr := h t ht x hx y hy ⟨sub_nonneg.mpr (by simpa using hle 0),
      sub_nonpos.mpr (by simpa using hle 1)⟩; simp only [Ψ, seReflect_involutive]
    rcases fin2_eq i with rfl | rfl <;> simp only [seReflect_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exacts [sub_nonneg.mp hr.1, neg_le_neg (sub_nonpos.mp hr.2)]

private lemma tendsto_of_monotoneOn_Ici_bddAbove {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : MonotoneOn g (Ici t₀)) (hbdd : BddAbove (g '' Ici t₀)) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  let L := sSup (g '' Ici t₀); refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
    (⟨g t₀, t₀, le_rfl, rfl⟩ : (g '' Ici t₀).Nonempty) (sub_lt_self L hε)
  refine ⟨max t₀ t₁, fun t ht ↦ ?_⟩
  have := hg ht₁ ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)
  have := le_csSup hbdd ⟨t, (le_max_left _ _).trans ht, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_of_antitoneOn_Ici_bddBelow {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : AntitoneOn g (Ici t₀)) (hbdd : BddBelow (g '' Ici t₀)) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) :=
  let ⟨m, hm⟩ := hbdd
  let ⟨L, hL⟩ := tendsto_of_monotoneOn_Ici_bddAbove
    (fun _ ha _ hb hab ↦ neg_le_neg (hg ha hb hab))
    ⟨-m, fun _ ⟨t, ht, e⟩ ↦ e ▸ neg_le_neg (hm ⟨t, ht, rfl⟩)⟩
  ⟨-L, by simpa using hL.neg⟩

private lemma planar_metzler_nonneg_prop {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {w : ℝ → Fin 2 → ℝ}
    (hw_cont : ContinuousOn w (Ici 0)) (hM_metz : ∀ t ≥ (0 : ℝ), (M t).IsMetzler)
    (hw_deriv : ∀ t ≥ (0 : ℝ), ∀ i : Fin 2,
      HasDerivWithinAt (fun s ↦ w s i) ((M t *ᵥ w t) i) (Ici t) t)
    (hM_bdd : ∀ t₀ T : ℝ, 0 ≤ t₀ → t₀ ≤ T →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ico t₀ T, ∀ i j : Fin 2, M t i j ≤ K)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hw₀ : 0 ≤ w t₀) {t : ℝ} (ht : t₀ ≤ t) : 0 ≤ w t :=
  let ⟨K, hK, hKbdd⟩ := hM_bdd t₀ t ht₀ ht
  pi_quasimonotone_comparison_le (a := t₀) (b := t) (L := K) (S := fun _ ↦ Set.univ)
    (G := fun s u ↦ M s *ᵥ u) (v := fun _ ↦ 0) (ρ := w) (v' := fun _ ↦ 0)
    (ρ' := fun s ↦ M s *ᵥ w s) hK (fun _ ↦ continuousOn_const)
    (fun i ↦ (continuous_apply i).comp_continuousOn
      (hw_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀))))
    (fun s _ _ ↦ hasDerivWithinAt_const s (Ici s) (0 : ℝ))
    (fun s hs i ↦ hw_deriv s (ht₀.trans hs.1) i) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun s hs ↦ satisfiesKamkeQuasimonotone_mulVec_iff.mpr (hM_metz s (ht₀.trans hs.1)))
    (fun s hs u u' _ _ hle i ↦ by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_sub (M s i j) (u' j) (u j) ▸
        mul_le_mul_of_nonneg_right (hKbdd s hs i j) (sub_nonneg.mpr (hle j)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl) hw₀ t ⟨ht, le_rfl⟩

/-- **Monotone convergence of bounded planar `C¹` competitive orbits**: every bounded forward
trajectory `x` of a `C¹` planar competitive vector field `f` in an open set `U` (with orbit
closure inside `U`) is eventually coordinatewise monotone and converges as `t → +∞` to an
equilibrium `e ∈ U`. -/
theorem tendsto_equil_eventually_monotone_of_planarCompetitiveOn {U : Set (Fin 2 → ℝ)}
    (hU : IsOpen U) {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hf_c1 : ContDiffOn ℝ 1 f U)
    (hf_comp : IsPlanarCompetitive U f) {x : ℝ → (Fin 2 → ℝ)} (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ U)
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (f (x t)) (Ici 0) t)
    (hx_bdd : IsBounded (x '' Ici 0)) (hx_cl : closure (x '' Ici 0) ⊆ U) :
    (∃ t₀ ≥ (0 : ℝ), ∀ i : Fin 2,
      MonotoneOn (fun t ↦ x t i) (Ici t₀) ∨ AntitoneOn (fun t ↦ x t i) (Ici t₀)) ∧
    ∃ e ∈ U, f e = 0 ∧ Tendsto x atTop (𝓝 e) := by
  have hx_cont : ContinuousOn x (Ici 0) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f U := hf_c1.differentiableOn one_ne_zero
  let A t (i j : Fin 2) : ℝ := fderiv ℝ f (x t) (Pi.single j 1) i
  let M t : Matrix (Fin 2) (Fin 2) ℝ := !![A t 0 0, -A t 0 1; -A t 1 0, A t 1 1]
  let w t : Fin 2 → ℝ := seReflect (f (x t))
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
  have hw_cont : ContinuousOn w (Ici 0) :=
    continuous_seReflect.comp_continuousOn (hf_c1.continuousOn.comp hx_cont fun t ht ↦ hx_mem t ht)
  have hM_metz t (ht : 0 ≤ t) : (M t).IsMetzler :=
    let hdt := hf_diff.differentiableAt (hU.mem_nhds (hx_mem t ht))
    let hd := hf_comp.deriv_update_nonpos hU (hx_mem t ht)
    isMetzler_fin_two_iff.mpr ⟨by simpa [M, A, deriv_update_eq_fderiv_single hdt 0 1] using hd.1,
      by simpa [M, A, deriv_update_eq_fderiv_single hdt 1 0] using hd.2⟩
  have hw_deriv t (ht : 0 ≤ t) (i : Fin 2) :
      HasDerivWithinAt (fun s ↦ w s i) ((M t *ᵥ w t) i) (Ici t) t := by
    have hfx := ((hf_diff.differentiableAt (hU.mem_nhds
      (hx_mem t ht))).hasFDerivAt.comp_hasDerivWithinAt t (hx_deriv t ht)).mono
      (Ici_subset_Ici.mpr ht)
    have hd : f (x t) = f (x t) 0 • Pi.single 0 (1 : ℝ) + f (x t) 1 • Pi.single 1 (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    rcases fin2_eq i with rfl | rfl
    · refine ((π 0).hasFDerivAt.comp_hasDerivWithinAt t hfx).congr_deriv ?_
      rw [hd]; simp [π, M, w, A, seReflect_apply, mulVec, dotProduct, Fin.sum_univ_two]; ring
    · refine ((π 1).hasFDerivAt.comp_hasDerivWithinAt t hfx).neg.congr_deriv ?_
      rw [hd]; simp [π, M, w, A, seReflect_apply, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hM_bdd t₀ T (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ico t₀ T, ∀ i j : Fin 2, M t i j ≤ K := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((hf_c1.continuousOn_fderiv_of_isOpen hU le_rfl).comp hx_cont fun t ht ↦ hx_mem t ht).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀)))
    refine ⟨B, (norm_nonneg _).trans (hB t₀ ⟨le_rfl, ht₀T⟩), fun t ht i j ↦ ?_⟩
    have hsn : ‖(Pi.single j (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := by simp [Pi.norm_single]
    have hle : |A t i j| ≤ B := ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (fderiv ℝ f (x t)
      (Pi.single j 1)) i).trans (((fderiv ℝ f (x t)).le_opNorm _).trans
        (by rw [hsn, mul_one]; exact hB t (Ico_subset_Icc_self ht)))
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> dsimp [M] <;>
      linarith [(abs_le.mp hle).1, (abs_le.mp hle).2]
  have hnn {t₀} (ht₀ : 0 ≤ t₀) (hw₀ : 0 ≤ w t₀) {t} (ht : t₀ ≤ t) :=
    planar_metzler_nonneg_prop hw_cont hM_metz hw_deriv hM_bdd ht₀ hw₀ ht
  have hnp {t₀} (ht₀ : 0 ≤ t₀) (hw₀ : w t₀ ≤ 0) {t} (ht : t₀ ≤ t) : w t ≤ 0 :=
    neg_nonneg.mp (planar_metzler_nonneg_prop hw_cont.neg hM_metz (fun s hs i ↦ by
      rw [show (-w) s = -(w s) from rfl, Matrix.mulVec_neg]; exact (hw_deriv s hs i).neg)
      hM_bdd ht₀ (neg_nonneg.mpr hw₀) ht)
  have hcd {t} (ht : 0 < t) (i : Fin 2) : HasDerivAt (fun s ↦ x s i) (f (x t) i) t :=
    (π i).hasFDerivAt.comp_hasDerivAt t ((hx_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))
  have hcd_int {t₀ s} (ht₀ : 0 ≤ t₀) (hs : s ∈ interior (Ici t₀)) (i : Fin 2) :
      HasDerivAt (fun r ↦ x r i) (f (x s) i) s ∧ t₀ ≤ s := by
    rw [interior_Ici] at hs; exact ⟨hcd (ht₀.trans_lt hs) i, hs.le⟩
  have hmo t₀ (ht₀ : 0 ≤ t₀) i (h : ∀ t ≥ t₀, 0 ≤ f (x t) i) :=
    monotoneOn_of_deriv_nonneg (convex_Ici t₀)
      ((continuous_apply i).comp_continuousOn (hx_cont.mono (Ici_subset_Ici.mpr ht₀)))
      (fun _ hs ↦ (hcd_int ht₀ hs i).1.differentiableAt.differentiableWithinAt)
      fun s hs ↦ (hcd_int ht₀ hs i).1.deriv ▸ h s (hcd_int ht₀ hs i).2
  have han t₀ (ht₀ : 0 ≤ t₀) i (h : ∀ t ≥ t₀, f (x t) i ≤ 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t₀)
      ((continuous_apply i).comp_continuousOn (hx_cont.mono (Ici_subset_Ici.mpr ht₀)))
      (fun _ hs ↦ (hcd_int ht₀ hs i).1.differentiableAt.differentiableWithinAt)
      fun s hs ↦ (hcd_int ht₀ hs i).1.deriv ▸ h s (hcd_int ht₀ hs i).2
  have hsign : ∃ t₀ ≥ (0 : ℝ), ∀ i : Fin 2,
      (∀ t ≥ t₀, 0 ≤ f (x t) i) ∨ (∀ t ≥ t₀, f (x t) i ≤ 0) := by
    by_cases hq1 : ∃ t₀ ≥ (0 : ℝ), 0 ≤ w t₀
    · obtain ⟨t₀, ht₀, hw₀⟩ := hq1; refine ⟨t₀, ht₀, fun i ↦ ?_⟩; rcases fin2_eq i with rfl | rfl
      · exact Or.inl fun t ht ↦ hnn ht₀ hw₀ ht 0
      · exact Or.inr fun t ht ↦ neg_nonneg.mp (hnn ht₀ hw₀ ht 1)
    · by_cases hq3 : ∃ t₀ ≥ (0 : ℝ), w t₀ ≤ 0
      · obtain ⟨t₀, ht₀, hw₀⟩ := hq3; refine ⟨t₀, ht₀, fun i ↦ ?_⟩; rcases fin2_eq i with rfl | rfl
        · exact Or.inr fun t ht ↦ hnp ht₀ hw₀ ht 0
        · exact Or.inl fun t ht ↦ neg_nonpos.mp (hnp ht₀ hw₀ ht 1)
      · push Not at hq1 hq3; have hw_sub := continuousOn_iff_continuous_domRestrict.mp hw_cont
        have : PreconnectedSpace (Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
        rcases isPreconnected_univ.subset_or_subset
            ((isOpen_lt continuous_const ((continuous_apply 0).comp hw_sub)).inter
              (isOpen_lt ((continuous_apply 1).comp hw_sub) continuous_const))
            ((isOpen_lt ((continuous_apply 0).comp hw_sub) continuous_const).inter
              (isOpen_lt continuous_const ((continuous_apply 1).comp hw_sub)))
            (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_irrefl (0 : ℝ) (h1.1.trans h2.1))
            (fun ⟨t, ht⟩ _ ↦ by
              have hn1 := hq1 t ht; have hn3 := hq3 t ht
              simp only [Pi.le_def, Pi.zero_apply, Fin.forall_fin_two, not_and_or,
                not_le] at hn1 hn3
              rcases hn1 with h0 | h1 <;> rcases hn3 with h0' | h1' <;> first
                | exact absurd (h0.trans h0') (lt_irrefl _)
                | exact absurd (h1'.trans h1) (lt_irrefl _)
                | exact Or.inl ⟨h0', h1⟩ | exact Or.inr ⟨h0, h1'⟩) with hs1 | hs2
        · exact ⟨0, le_rfl, fun i ↦ Or.inl fun t ht ↦ by
            have h := hs1 (mem_univ ⟨t, ht⟩); fin_cases i; exacts [h.1.le, neg_nonpos.mp h.2.le]⟩
        · exact ⟨0, le_rfl, fun i ↦ Or.inr fun t ht ↦ by
            have h := hs2 (mem_univ ⟨t, ht⟩); fin_cases i; exacts [h.1.le, neg_nonneg.mp h.2.le]⟩
  obtain ⟨t₀, ht₀, hsi⟩ := hsign
  have hmono_i i := (hsi i).elim (fun h ↦ Or.inl (hmo t₀ ht₀ i h)) (fun h ↦ Or.inr (han t₀ ht₀ i h))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  have hcb (i : Fin 2) : ∃ L : ℝ, Tendsto (fun t ↦ x t i) atTop (𝓝 L) := (hmono_i i).elim
    (fun h ↦ tendsto_of_monotoneOn_Ici_bddAbove h ⟨R, fun _ ⟨t, ht, e⟩ ↦ e ▸
      (le_abs_self _).trans ((norm_le_pi_norm (x t) i).trans (hR (x t) ⟨t, ht₀.trans ht, rfl⟩))⟩)
    fun h ↦ tendsto_of_antitoneOn_Ici_bddBelow h ⟨-R, fun _ ⟨t, ht, e⟩ ↦ e ▸
      (abs_le.mp ((norm_le_pi_norm (x t) i).trans (hR (x t) ⟨t, ht₀.trans ht, rfl⟩))).1⟩
  obtain ⟨e₀, he₀⟩ := hcb 0; obtain ⟨e₁, he₁⟩ := hcb 1; let e : Fin 2 → ℝ := ![e₀, e₁]
  have he_tend : Tendsto x atTop (𝓝 e) := tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> assumption
  have he_mem : e ∈ U := hx_cl (mem_closure_of_tendsto he_tend
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact ⟨t, ht, rfl⟩))
  have hfe : f e = 0 := by
    have hft := (hf_c1.continuousOn.continuousAt (hU.mem_nhds he_mem)).tendsto.comp he_tend
    ext i; choose c hcm hce using fun n : ℕ ↦ exists_hasDerivAt_eq_slope (fun s ↦ x s i)
      (fun s ↦ f (x s) i) (Nat.cast_lt.mpr n.lt_succ_self)
      (((continuous_apply i).comp_continuousOn hx_cont).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (Nat.cast_nonneg n))))
      fun t ht ↦ hcd ((Nat.cast_nonneg n).trans_lt ht.1) i
    have hd := ((tendsto_pi_nhds.mp he_tend i).comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1))).sub
      ((tendsto_pi_nhds.mp he_tend i).comp tendsto_natCast_atTop_atTop); rw [sub_self] at hd
    exact tendsto_nhds_unique (((continuous_apply i).tendsto (f e)).comp (hft.comp
      (tendsto_atTop_mono (fun n ↦ (hcm n).1.le) tendsto_natCast_atTop_atTop)))
      (hd.congr fun n ↦ by have h1 := hce n; rw [show ((n.succ : ℕ) : ℝ) - (n : ℝ) = 1 by
        push_cast; ring, div_one] at h1; exact h1.symm)
  exact ⟨⟨t₀, ht₀, hmono_i⟩, e, he_mem, hfe, he_tend⟩

theorem tendsto_equil_eventually_monotone_of_planarCompetitive {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hf_c1 : ContDiff ℝ 1 f) (hf_comp : IsPlanarCompetitive Set.univ f) {x : ℝ → (Fin 2 → ℝ)}
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (f (x t)) (Ici 0) t)
    (hx_bdd : IsBounded (x '' Ici 0)) :
    (∃ t₀ ≥ (0 : ℝ), ∀ i : Fin 2, MonotoneOn (fun t ↦ x t i) (Ici t₀) ∨
      AntitoneOn (fun t ↦ x t i) (Ici t₀)) ∧ ∃ e : Fin 2 → ℝ, f e = 0 ∧ Tendsto x atTop (𝓝 e) :=
  let ⟨hmon, e, _, hfe, htend⟩ := tendsto_equil_eventually_monotone_of_planarCompetitiveOn
    isOpen_univ hf_c1.contDiffOn hf_comp (fun _ _ ↦ mem_univ _) hx_deriv hx_bdd (subset_univ _)
  ⟨hmon, e, hfe, htend⟩
end PlanarCompetitive

/-! ### 6. Non-Vacuity Witnesses -/
section Witnesses
open PaperLib.Dynamics.Semigroup
theorem orderCone_witnesses :
    IsSolidOrderCone (nonnegOrthant (Fin 2)) ∧ IsNormalOrderCone (nonnegOrthant (Fin 2)) ∧
    ¬ IsSolidOrderCone {x : Fin 2 → ℝ | 0 ≤ x 0} ∧ ¬ IsNormalOrderCone {x : Fin 2 → ℝ | 0 ≤ x 0} ∧
    ¬ IsSolidOrderCone {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0} :=
  ⟨isSolidOrderCone_nonnegOrthant (Fin 2), isNormalOrderCone_nonnegOrthant (Fin 2),
    fun hC ↦ by simpa using congrFun (hC.pointed (x := ![0, 1]) (by norm_num) (by norm_num)) 1,
    fun ⟨K, _, hK⟩ ↦ by
      have h := (norm_le_pi_norm (![0, K + 1] : Fin 2 → ℝ) 1).trans (hK ![0, K + 1] 0
        (by norm_num) (by norm_num)); simp at h; linarith [le_abs_self (K + 1)],
    fun hC ↦ by
      obtain ⟨v, hv⟩ := hC.interior_nonempty
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior v hv
      have hn : ‖(![v 0, r / 2] : Fin 2 → ℝ) - v‖ < r := ((pi_norm_le_iff_of_nonneg
        (half_pos hr).le).mpr fun i ↦ by rcases fin2_eq i with rfl | rfl <;>
          simp [Pi.sub_apply, (half_pos hr).le, (interior_subset hv).2, abs_of_pos hr]).trans_lt
        (half_lt_self hr)
      exact absurd (interior_subset <| hb <| mem_ball_iff_norm.mpr hn).2 (by simp [hr.ne'])⟩

/-- Coupled `2 × 2` linear Metzler flow `Φ t x = exp(t M) x` for `M = [[-2, 1], [1, -2]]`. -/
noncomputable def coupledMetzlerFlow (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![((x 0 + x 1) / 2) * Real.exp (-t) + ((x 0 - x 1) / 2) * Real.exp (-3 * t),
    ((x 0 + x 1) / 2) * Real.exp (-t) - ((x 0 - x 1) / 2) * Real.exp (-3 * t)]

theorem coupledMetzlerFlow_def (t : ℝ) (x : Fin 2 → ℝ) : coupledMetzlerFlow t x =
    ![((x 0 + x 1) / 2) * Real.exp (-t) + ((x 0 - x 1) / 2) * Real.exp (-3 * t),
      ((x 0 + x 1) / 2) * Real.exp (-t) - ((x 0 - x 1) / 2) * Real.exp (-3 * t)] := by rfl

@[simp, grind =] theorem coupledMetzlerFlow_zero_apply (t : ℝ) (x : Fin 2 → ℝ) :
    coupledMetzlerFlow t x 0 =
      ((x 0 + x 1) / 2) * Real.exp (-t) + ((x 0 - x 1) / 2) * Real.exp (-3 * t) := by rfl

@[simp, grind =] theorem coupledMetzlerFlow_one_apply (t : ℝ) (x : Fin 2 → ℝ) :
    coupledMetzlerFlow t x 1 =
      ((x 0 + x 1) / 2) * Real.exp (-t) - ((x 0 - x 1) / 2) * Real.exp (-3 * t) := by rfl

theorem coupledMetzlerFlow_stronglyMonotone_witness :
    IsStronglyConeMonotoneSemiflow (nonnegOrthant (Fin 2)) coupledMetzlerFlow ∧
    IsStronglyOrderPreserving (nonnegOrthant (Fin 2)) coupledMetzlerFlow ∧
    IsConeMonotoneSemiflow (nonnegOrthant (Fin 2)) coupledMetzlerFlow := by
  have hC := isSolidOrderCone_nonnegOrthant (Fin 2)
  have hs : IsStronglyConeMonotoneSemiflow (nonnegOrthant (Fin 2)) coupledMetzlerFlow :=
    ⟨⟨fun x ↦ by ext i; fin_cases i <;> (simp; ring), fun t s _ _ x ↦ by
        ext i; fin_cases i <;> simp [show -(t + s) = -t + -s by ring,
          show -3 * (t + s) = -3 * t + -3 * s by ring, Real.exp_add] <;> ring,
      fun t _ ↦ continuous_pi_iff.mpr fun i ↦ by rcases fin2_eq i with rfl | rfl <;>
        [simp only [coupledMetzlerFlow_zero_apply]; simp only [coupledMetzlerFlow_one_apply]] <;>
        fun_prop⟩, fun t ht x y hlt ↦ by
      rw [coneStronglyLt_nonnegOrthant_iff]; have hxy := coneLe_nonnegOrthant_iff.mp hlt.1
      have hne : x 0 < y 0 ∨ x 1 < y 1 := by_contra fun hn ↦ hlt.2 <| by
        push Not at hn; ext k; fin_cases k <;> dsimp <;> linarith [hxy 0, hxy 1]
      have hexp : Real.exp (-(3 * t)) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
      intro i; rcases fin2_eq i with rfl | rfl <;> rcases hne with h0 | h1 <;>
        (rw [← sub_pos]; simp; nlinarith [hxy 0, hxy 1, hexp, Real.exp_pos (-(3 * t))])⟩
  exact ⟨hs, hs.isStronglyOrderPreserving hC, hs.isConeMonotoneSemiflow hC.zero_mem⟩

theorem monotoneSemiflow_negative_witnesses :
    let shear : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t x ↦ ![x 0 - t * x 1, x 1]
    IsContinuousSemigroup shear ∧ ¬ IsConeMonotoneSemiflow (nonnegOrthant (Fin 2)) shear ∧
    IsConeMonotoneSemiflow (nonnegOrthant (Fin 2)) (expContractionFlow (E := Fin 2 → ℝ) 1) ∧
    ¬ IsStronglyConeMonotoneSemiflow (nonnegOrthant (Fin 2))
      (expContractionFlow (E := Fin 2 → ℝ) 1) ∧
    ¬ IsStronglyOrderPreserving (nonnegOrthant (Fin 2)) (expContractionFlow (E := Fin 2 → ℝ) 1) ∧
    ¬ IsStrictlySubhomogeneous (nonnegOrthant (Fin 2))
      (expContractionFlow (E := Fin 2 → ℝ) 1) := by
  intro shear; have hlt : ConeLt (nonnegOrthant (Fin 2)) (0 : Fin 2 → ℝ) ![1, 0] :=
    ⟨coneLe_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      fun h ↦ by simpa using congrFun h 0⟩
  refine ⟨⟨fun x ↦ by ext i; fin_cases i <;> simp [shear],
      fun t s _ _ x ↦ by ext i; fin_cases i <;> [(simp [shear]; ring); simp [shear]],
      fun t _ ↦ continuous_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop⟩, fun hm ↦ by
      have h := (coneLe_nonnegOrthant_iff.mp (hm.2 zero_le_one (coneLe_nonnegOrthant_iff.mpr
        fun i ↦ by fin_cases i <;> norm_num : ConeLe (nonnegOrthant (Fin 2)) 0 ![0, 1]))) 0
      norm_num [shear] at h,
    ⟨isContinuousSemigroup_expContractionFlow 1, fun t _ x y hxy i ↦ by
      simpa [expContractionFlow_apply] using
        mul_le_mul_of_nonneg_left (coneLe_nonnegOrthant_iff.mp hxy i) (Real.exp_pos _).le⟩,
    fun hs ↦ by simpa [expContractionFlow_apply] using
      (coneStronglyLt_nonnegOrthant_iff.mp (hs.2 zero_lt_one hlt)) 1, fun ⟨_, hsop⟩ ↦ by
      obtain ⟨U, hU, V, hV, t₀, _, hm⟩ := hsop hlt
      obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.mp hV
      let δ := min r₁ r₂ / 2; have hδ : 0 < δ := by positivity
      have hb (u z : Fin 2 → ℝ) {r} (hr : δ < r) (hu : ∀ i, |u i - z i| ≤ δ) : u ∈ ball z r :=
        mem_ball_iff_norm.mpr <| ((pi_norm_le_iff_of_nonneg hδ.le).mpr hu).trans_lt hr
      have hr := (coneLe_nonnegOrthant_iff.mp (hm (le_max_left t₀ 1) ![0, δ]
        (hb₁ <| hb _ _ (by dsimp [δ]; linarith [min_le_left r₁ r₂])
          fun i ↦ by fin_cases i <;> simp [abs_of_pos hδ, hδ.le]) ![1, -δ]
        (hb₂ <| hb _ _ (by dsimp [δ]; linarith [min_le_right r₁ r₂])
          fun i ↦ by fin_cases i <;> simp [abs_of_pos hδ, hδ.le]))) 1
      simp only [expContractionFlow_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hr; nlinarith [Real.exp_pos (-1 * max t₀ 1)], fun hsub ↦ by
      have hst := (coneStronglyLt_nonnegOrthant_iff.mp (hsub zero_lt_one (lam := 1 / 2)
        (x := ![1, 1]) ⟨by norm_num, by norm_num⟩ (by
          rw [interior_nonnegOrthant_eq]; intro i; fin_cases i <;> norm_num))) 0
      simp [expContractionFlow_apply] at hst; linarith⟩

/-- Nonlinear strictly subhomogeneous logistic-type flow on `Fin 2 → ℝ`. -/
noncomputable def logisticPiecewiseFlow (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if 0 ≤ x i then x i / (x i * (1 - Real.exp (-t)) + Real.exp (-t)) else Real.exp t * x i

theorem logisticPiecewiseFlow_def (t : ℝ) (x : Fin 2 → ℝ) : logisticPiecewiseFlow t x =
    fun i ↦ if 0 ≤ x i then x i / (x i * (1 - Real.exp (-t)) + Real.exp (-t))
      else Real.exp t * x i := by rfl

@[simp, grind =] theorem logisticPiecewiseFlow_apply (t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    logisticPiecewiseFlow t x i = if 0 ≤ x i then
      x i / (x i * (1 - Real.exp (-t)) + Real.exp (-t)) else Real.exp t * x i := by rfl

private lemma logisticScalar_denom_pos {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 < u * (1 - Real.exp (-t)) + Real.exp (-t) := by
  have := Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0); nlinarith [Real.exp_pos (-t)]

theorem logisticPiecewiseFlow_subhomogeneous_witness :
    IsConeMonotoneSemiflow (nonnegOrthant (Fin 2)) logisticPiecewiseFlow ∧
    IsStrictlySubhomogeneous (nonnegOrthant (Fin 2)) logisticPiecewiseFlow ∧
    (∀ t ≥ (0 : ℝ), logisticPiecewiseFlow t ![1, 1] = ![1, 1]) ∧
    ∀ x ∈ interior (nonnegOrthant (Fin 2)),
      Tendsto (fun t ↦ logisticPiecewiseFlow t x) atTop (𝓝 ![1, 1]) := by
  have dp {t u} := @logisticScalar_denom_pos t u
  have hmono : IsConeMonotoneSemiflow (nonnegOrthant (Fin 2)) logisticPiecewiseFlow :=
    ⟨⟨fun x ↦ by ext i; simp [logisticPiecewiseFlow_apply], fun t s ht hs x ↦ by
        ext i; simp only [logisticPiecewiseFlow_apply]; by_cases hx : 0 ≤ x i
        · have hd := dp hs hx; have : 0 ≤ x i / (x i * (1 - Real.exp (-s)) + Real.exp (-s)) :=
            div_nonneg hx hd.le; split_ifs
          have he : x i / (x i * (1 - Real.exp (-s)) + Real.exp (-s)) * (1 - Real.exp (-t)) +
              Real.exp (-t) = (x i * (1 - Real.exp (-(t + s))) + Real.exp (-(t + s))) /
                (x i * (1 - Real.exp (-s)) + Real.exp (-s)) := by
            rw [show -(t + s) = -t + -s by ring, Real.exp_add]; field_simp [hd.ne']; ring
          rw [he, div_div_div_cancel_right₀ hd.ne']
        · have : ¬ (0 ≤ Real.exp s * x i) :=
            not_le.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) (lt_of_not_ge hx))
          split_ifs; rw [← mul_assoc, ← Real.exp_add],
      fun t ht ↦ continuous_pi_iff.mpr fun i ↦ (continuous_if_le continuous_const continuous_id
        (continuousOn_id.div ((continuousOn_id.mul continuousOn_const).add continuousOn_const)
          fun _ hu ↦ (dp ht hu).ne') (continuous_const.mul continuous_id).continuousOn
        fun u hu ↦ by simp only [id_eq] at hu; simp [← hu]).comp (continuous_apply i)⟩,
    fun t ht x y hxy ↦ coneLe_nonnegOrthant_iff.mpr fun i ↦ by
      have hxy' := coneLe_nonnegOrthant_iff.mp hxy i; simp only [logisticPiecewiseFlow_apply]
      by_cases hx : 0 ≤ x i <;> by_cases hy : 0 ≤ y i <;> split_ifs <;> try linarith
      · rw [div_le_div_iff₀ (dp ht hx) (dp ht hy)]; nlinarith [hxy', Real.exp_pos (-t)]
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (lt_of_not_ge hx).le).trans
          (div_nonneg hy (dp ht hy).le)
      · exact mul_le_mul_of_nonneg_left hxy' (Real.exp_pos _).le⟩
  have hsub : IsStrictlySubhomogeneous (nonnegOrthant (Fin 2)) logisticPiecewiseFlow :=
    fun t ht lam hlam x hx ↦ coneStronglyLt_nonnegOrthant_iff.mpr fun i ↦ by
      have hxi : 0 < x i := (interior_nonnegOrthant_eq (Fin 2) ▸ hx) i
      simp only [Pi.smul_apply, smul_eq_mul, logisticPiecewiseFlow_apply]
      split_ifs <;> try linarith [mul_nonneg hlam.1.le hxi.le]
      rw [mul_div_assoc', div_lt_div_iff₀ (dp ht.le hxi.le)
        (dp ht.le (mul_nonneg hlam.1.le hxi.le))]
      nlinarith [mul_pos (mul_pos (mul_pos hlam.1 hxi) (sub_pos.mpr hlam.2))
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -t < 0)))]
  have hp_eq : ∀ t ≥ (0 : ℝ), logisticPiecewiseFlow t ![1, 1] = ![1, 1] := fun t _ ↦ by
    ext i; fin_cases i <;> simp [logisticPiecewiseFlow_apply]
  exact ⟨hmono, hsub, hp_eq, (subhomogeneous_monotone_uniquePositiveEquil_orthant hmono hsub
    (by rw [interior_nonnegOrthant_eq]; intro i; fin_cases i <;> norm_num) hp_eq).2⟩

theorem kamke_and_competitive_witnesses :
    SatisfiesKamkeQuasimonotone Set.univ (fun x : Fin 2 → ℝ ↦ !![-2, 1; 1, -2] *ᵥ x) ∧
    ¬ SatisfiesKamkeQuasimonotone Set.univ (fun x : Fin 2 → ℝ ↦ ![-x 1, 0]) ∧
    IsPlanarCompetitive Set.univ (fun x : Fin 2 → ℝ ↦ !![-2, -1; -1, -2] *ᵥ x) ∧
    IsPlanarCompetitive (nonnegOrthant (Fin 2))
      (fun x : Fin 2 → ℝ ↦ ![x 0 * (2 - x 0 - x 1), x 1 * (2 - x 1 - x 0)]) ∧
    ¬ IsPlanarCompetitive Set.univ (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) ∧
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ !![-2, -1; -1, -2] *ᵥ x
    let x : ℝ → (Fin 2 → ℝ) :=
      fun t ↦ ![Real.exp (-3 * t) + Real.exp (-t), Real.exp (-3 * t) - Real.exp (-t)]
    (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (f (x t)) (Ici 0) t) ∧
      x 1 1 < x 0 1 ∧ x 1 1 < x 2 1 ∧ Tendsto x atTop (𝓝 (0 : Fin 2 → ℝ)) := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-2, -1; -1, -2]
  have hmat (v : Fin 2 → ℝ) : M₀ *ᵥ v = ![-2 * v 0 - v 1, -v 0 - 2 * v 1] := by
    ext k; fin_cases k <;> simp [M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hcomp : IsPlanarCompetitive Set.univ (fun x : Fin 2 → ℝ ↦ M₀ *ᵥ x) :=
    fun a _ b _ i hi hab ↦ by fin_cases i <;> simp [hmat] <;> linarith [hi, hab 0, hab 1]
  refine ⟨by rw [satisfiesKamkeQuasimonotone_mulVec_iff, isMetzler_fin_two_iff]; norm_num,
    fun hqm ↦ by
      have h := hqm 0 (mem_univ _) ![0, 1] (mem_univ _) 0 (by simp)
        (fun j ↦ by fin_cases j <;> norm_num)
      norm_num at h,
    hcomp, fun x hx y hy i hxi hle ↦ by
      rcases fin2_eq i with rfl | rfl
      · have := hx 0; have := hle 1
        change y 0 * (2 - y 0 - y 1) ≤ x 0 * (2 - x 0 - x 1); rw [hxi]; nlinarith
      · have := hx 1; have := hle 0
        change y 1 * (2 - y 1 - y 0) ≤ x 1 * (2 - x 1 - x 0); rw [hxi]; nlinarith,
    fun hc ↦ by
      have h := hc 0 (mem_univ _) ![1, 0] (mem_univ _) 1 (by simp)
        (fun j ↦ by fin_cases j <;> norm_num)
      norm_num at h, ?_⟩
  dsimp only; let x : ℝ → (Fin 2 → ℝ) :=
    fun t ↦ ![Real.exp (-3 * t) + Real.exp (-t), Real.exp (-3 * t) - Real.exp (-t)]
  have hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (M₀ *ᵥ x t) (Ici 0) t := fun t _ ↦ by
    have hd (c : ℝ) : HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul c).exp
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).hasDerivWithinAt
    have hm := congrFun (hmat (x t)) i; rcases fin2_eq i with rfl | rfl
    · exact ((hd (-3)).add (by simpa using hd (-1))).congr_deriv (by rw [hm]; simp [x]; ring)
    · exact ((hd (-3)).sub (by simpa using hd (-1))).congr_deriv (by rw [hm]; simp [x]; ring)
  have hx_bdd : IsBounded (x '' Ici 0) := isBounded_iff_forall_norm_le.mpr ⟨2, by
    rintro _ ⟨t, (ht : 0 ≤ t), rfl⟩
    have := Real.exp_le_one_iff.mpr (by linarith : -(3 * t) ≤ 0); have := Real.exp_pos (-(3 * t))
    have := Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0); have := Real.exp_pos (-t)
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      rcases fin2_eq i with rfl | rfl <;> simp [x, abs_le] <;> constructor <;> linarith⟩
  obtain ⟨_, e, hfe, htend⟩ := tendsto_equil_eventually_monotone_of_planarCompetitive
    (f := fun v ↦ M₀ *ᵥ v) (Matrix.mulVecLin M₀).toContinuousLinearMap.contDiff
    hcomp hx_deriv hx_bdd
  have he0 : e = 0 := by
    have h0 := congrFun hfe 0; have h1 := congrFun hfe 1; rw [hmat] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.zero_apply] at h0 h1
    ext i; rcases fin2_eq i with rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith
  have hx12 : x 1 1 < x 2 1 := by
    set e := Real.exp (-1 : ℝ); have hp : 0 < e := Real.exp_pos _; have hlt : e < 1 / 2 := by
      dsimp [e]; rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by positivity)
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have hid : x 2 1 - x 1 1 = e * (1 - e - e ^ 2 + e ^ 5) := by
      change (Real.exp (-3 * 2) - Real.exp (-2)) - (Real.exp (-3 * 1) - Real.exp (-1)) = _
      rw [show (-3 : ℝ) * 2 = (6 : ℕ) * (-1) by norm_num, show (-3 : ℝ) * 1 = (3 : ℕ) * (-1) by
        norm_num, show (-2 : ℝ) = (2 : ℕ) * (-1) by norm_num]; simp only [Real.exp_nat_mul]; ring
    nlinarith [mul_pos hp (by nlinarith [pow_pos hp 5] : 0 < 1 - e - e ^ 2 + e ^ 5)]
  exact ⟨hx_deriv, by simp, hx12, he0 ▸ htend⟩
end Witnesses
end Dynamics.KamkeFisherChemotaxis
end
