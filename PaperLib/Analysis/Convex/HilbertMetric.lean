/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Order.ConePart
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Log.BirkhoffCrossRatio

/-!
# Hilbert's Projective Metric and Two-Cone Birkhoff Contraction

Relative to a pointed cone $C \subseteq E$ in a real vector space, the upper and lower cone gauges
$M_C(x, y) = \inf\{\beta \ge 0 \mid \beta y - x \in C\}$ and
$m_C(x, y) = \sup\{\alpha \ge 0 \mid x - \alpha y \in C\}$ measure two-sided positive scalar
comparability, and $d_C(x, y) = \log(M_C(x, y) / m_C(x, y))$ defines *Hilbert's projective metric*
on each Birkhoff–Thompson part of $C$. This module develops:
1. **Abstract pointed-cone calculus (`PointedCone`)**: positive ray scaling, self-distance,
   submultiplicativity under cone dominance, explicit bracket bounds, reciprocity
   $m_C(x, y) = M_C(y, x)^{-1}$, symmetry, nonnegativity, the triangle inequality, multiplicative
   approximation brackets, closed-cone attainment and ray/unit-sphere separation, and the
   **two-space Birkhoff contraction theorem** from $(E, C)$ to $(F, C')$ with contraction factor
   $\tanh(\Delta / 4)$ requiring zero closedness hypotheses on either cone.
2. **Continuous-function cone calculus (`ContinuousMap`)**: `ContinuousMap.nonnegCone Z` and
   `ContinuousMap.posPartSet Z` in $C(Z, \mathbb{R})$, pointwise reciprocal/quotient/log/exp and
   external product operations, exact supremum-norm and logarithmic-oscillation formulas on compact
   nonempty spaces, reciprocal isometry, pointwise-product subadditivity, external-product exact
   additivity, and nontrivial witnesses on $C(\mathrm{Bool}, \mathbb{R})$.

## Main declarations

* **Abstract gauges & pseudometric**: `PointedCone.coneUpperGauge`, `PointedCone.coneLowerGauge`,
  `PointedCone.hilbertDist`, `PointedCone.coneUpperGauge_smul`, `PointedCone.coneLowerGauge_smul`,
  `PointedCone.hilbertDist_smul`, `PointedCone.hilbertDist_self`,
  `PointedCone.coneUpperGauge_le_mul_of_dominates`, `PointedCone.coneUpperGauge_le_mul`,
  `PointedCone.coneLowerGauge_le_coneUpperGauge_of_brackets`,
  `PointedCone.coneLowerGauge_eq_inv_coneUpperGauge`, `PointedCone.hilbertDist_eq_log_mul`,
  `PointedCone.hilbertDist_comm`, `PointedCone.hilbertDist_nonneg`,
  `PointedCone.hilbertDist_triangle`, `PointedCone.exists_brackets_div_lt_mul_exp`,
  `PointedCone.hilbertDist_eq_zero_iff`, `PointedCone.hilbertDist_eq_zero_iff_eq_of_norm_eq_one`.
* **Two-cone Birkhoff contraction**: `PointedCone.projDiam`, `PointedCone.birkhoffContractionRatio`,
  `PointedCone.hilbertDist_map_le_tanh`, `PointedCone.hilbertDist_map_le_tanh_projDiam`,
  `PointedCone.birkhoffContractionRatio_le_tanh`,
  `PointedCone.birkhoffContractionRatio_le_tanh_projDiam`.
* **Continuous-function cone calculus & witnesses**: `ContinuousMap.nonnegCone`,
  `ContinuousMap.salient_nonnegCone`, `ContinuousMap.isClosed_nonnegCone`,
  `ContinuousMap.posPartSet`, `ContinuousMap.posInv`, `ContinuousMap.posDiv`,
  `ContinuousMap.posLog`, `ContinuousMap.posExp`, `ContinuousMap.mulProd`,
  `ContinuousMap.setOf_samePart_nonnegCone_one_eq_posPartSet`,
  `ContinuousMap.coneUpperGauge_nonnegCone_eq`, `ContinuousMap.coneLowerGauge_nonnegCone_eq`,
  `ContinuousMap.hilbertDist_nonnegCone_eq`, `ContinuousMap.hilbertDist_nonnegCone_one_right`,
  `ContinuousMap.hilbertDist_nonnegCone_eq_osc_log`,
  `ContinuousMap.abs_log_div_le_abs_log_div_add_hilbertDist`, `ContinuousMap.hilbertDist_posInv`,
  `ContinuousMap.hilbertDist_mul_le`, `ContinuousMap.hilbertDist_mulProd`,
  `ContinuousMap.boolExpStep`, `ContinuousMap.hilbertDist_boolExpStep_one`,
  `ContinuousMap.boolIndicatorTrue`,
  `ContinuousMap.boolIndicatorTrue_mem_nonnegCone_not_samePart_one`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PointedCone

section GaugesAndPseudometric

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Upper cone gauge $M_C(x, y) = \inf\{\beta \ge 0 \mid \beta \cdot y - x \in C\}$. -/
noncomputable def coneUpperGauge (C : PointedCone ℝ E) (x y : E) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ β • y - x ∈ C}

theorem coneUpperGauge_def (C : PointedCone ℝ E) (x y : E) :
    C.coneUpperGauge x y = sInf {β : ℝ | 0 ≤ β ∧ β • y - x ∈ C} := rfl

/-- Lower cone gauge $m_C(x, y) = \sup\{\alpha \ge 0 \mid x - \alpha \cdot y \in C\}$. -/
noncomputable def coneLowerGauge (C : PointedCone ℝ E) (x y : E) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ x - α • y ∈ C}

theorem coneLowerGauge_def (C : PointedCone ℝ E) (x y : E) :
    C.coneLowerGauge x y = sSup {α : ℝ | 0 ≤ α ∧ x - α • y ∈ C} := rfl

/-- Hilbert's projective metric $d_C(x, y) = \log(M_C(x, y) / m_C(x, y))$ on a pointed cone $C$. -/
noncomputable def hilbertDist (C : PointedCone ℝ E) (x y : E) : ℝ :=
  Real.log (C.coneUpperGauge x y / C.coneLowerGauge x y)

theorem hilbertDist_def (C : PointedCone ℝ E) (x y : E) :
    C.hilbertDist x y = Real.log (C.coneUpperGauge x y / C.coneLowerGauge x y) := rfl

/-- `PointedCone.coneUpperGauge` is always nonnegative. -/
theorem coneUpperGauge_nonneg (C : PointedCone ℝ E) (x y : E) : 0 ≤ C.coneUpperGauge x y :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- `PointedCone.coneLowerGauge` is always nonnegative. -/
theorem coneLowerGauge_nonneg (C : PointedCone ℝ E) (x y : E) : 0 ≤ C.coneLowerGauge x y :=
  Real.sSup_nonneg fun _ h ↦ h.1

/-- Any nonnegative upper cone bracket $\beta \cdot y - x \in C$ bounds `coneUpperGauge` above. -/
theorem coneUpperGauge_le {C : PointedCone ℝ E} {x y : E} {β : ℝ}
    (hβ : 0 ≤ β) (hxβ : β • y - x ∈ C) : C.coneUpperGauge x y ≤ β :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hβ, hxβ⟩

private lemma coneUpperGauge_smul_le (C : PointedCone ℝ E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : E) : C.coneUpperGauge (a • x) (b • y) ≤ (a / b) * C.coneUpperGauge x y := by
  have hab : 0 < a / b := div_pos ha hb
  have hba : 0 < b / a := div_pos hb ha
  have hmem : ∀ β : ℝ, β • (b • y) - a • x ∈ C ↔ ((b / a) * β) • y - x ∈ C := fun β ↦ by
    have heq : β • (b • y) - a • x = a • (((b / a) * β) • y - x) := by
      rw [smul_sub, smul_smul, smul_smul]; congr 2; field_simp [ha.ne']
    rw [heq, C.smul_mem_iff ha]
  rcases {γ : ℝ | 0 ≤ γ ∧ γ • y - x ∈ C}.eq_empty_or_nonempty with hS | ⟨γ₀, hγ₀⟩
  · have hS' : {β : ℝ | 0 ≤ β ∧ β • (b • y) - a • x ∈ C} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun β hβ ↦ by
        have : (b / a) * β ∈ {γ : ℝ | 0 ≤ γ ∧ γ • y - x ∈ C} :=
          ⟨mul_nonneg hba.le hβ.1, (hmem β).mp hβ.2⟩
        simp [hS] at this
    simp [coneUpperGauge_def, hS, hS']
  · rw [← div_le_iff₀' hab]
    refine le_csInf ⟨γ₀, hγ₀⟩ fun γ hγ ↦ (div_le_iff₀' hab).mpr ?_
    refine coneUpperGauge_le (mul_nonneg hab.le hγ.1) ((hmem _).mpr ?_)
    convert hγ.2 using 2; field_simp [ha.ne', hb.ne']

/-- Positive ray scaling of `PointedCone.coneUpperGauge`:
$M_C(a \cdot x, b \cdot y) = (a / b) M_C(x, y)$ for $a, b > 0$. -/
theorem coneUpperGauge_smul (C : PointedCone ℝ E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : E) :
    C.coneUpperGauge (a • x) (b • y) = (a / b) * C.coneUpperGauge x y := by
  refine le_antisymm (coneUpperGauge_smul_le C ha hb x y) ?_
  have h := coneUpperGauge_smul_le C (inv_pos.mpr ha) (inv_pos.mpr hb) (a • x) (b • y)
  rw [inv_smul_smul₀ ha.ne', inv_smul_smul₀ hb.ne', inv_div_inv] at h
  exact (mul_le_mul_of_nonneg_left h (div_pos ha hb).le).trans_eq (by field_simp [ha.ne', hb.ne'])

private lemma coneLowerGauge_smul_le (C : PointedCone ℝ E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : E) : C.coneLowerGauge (a • x) (b • y) ≤ (a / b) * C.coneLowerGauge x y := by
  have hab : 0 < a / b := div_pos ha hb
  have hba : 0 < b / a := div_pos hb ha
  have hmem : ∀ α : ℝ, a • x - α • (b • y) ∈ C ↔ x - ((b / a) * α) • y ∈ C := fun α ↦ by
    have heq : a • x - α • (b • y) = a • (x - ((b / a) * α) • y) := by
      rw [smul_sub, smul_smul, smul_smul]; congr 2; field_simp [ha.ne']
    rw [heq, C.smul_mem_iff ha]
  let A := {γ : ℝ | 0 ≤ γ ∧ x - γ • y ∈ C}
  let A' := {α : ℝ | 0 ≤ α ∧ a • x - α • (b • y) ∈ C}
  change sSup A' ≤ (a / b) * sSup A
  rcases A'.eq_empty_or_nonempty with hA' | ⟨α₀, hα₀⟩
  · rw [hA', Real.sSup_empty]; exact mul_nonneg hab.le (C.coneLowerGauge_nonneg x y)
  · by_cases hbdd : BddAbove A
    · refine csSup_le ⟨α₀, hα₀⟩ fun α hα ↦ ?_
      have hγ : (b / a) * α ∈ A := ⟨mul_nonneg hba.le hα.1, (hmem α).mp hα.2⟩
      calc α = (a / b) * ((b / a) * α) := by field_simp [ha.ne', hb.ne']
        _ ≤ (a / b) * sSup A := mul_le_mul_of_nonneg_left (le_csSup hbdd hγ) hab.le
    · have hbdd' : ¬ BddAbove A' := fun ⟨M, hM⟩ ↦ hbdd ⟨(b / a) * M, fun γ hγ ↦ by
        have hα : (a / b) * γ ∈ A' := ⟨mul_nonneg hab.le hγ.1, (hmem _).mpr <| by
          convert hγ.2 using 2; field_simp [ha.ne', hb.ne']⟩
        calc γ = (b / a) * ((a / b) * γ) := by field_simp [ha.ne', hb.ne']
          _ ≤ (b / a) * M := mul_le_mul_of_nonneg_left (hM hα) hba.le⟩
      simp [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd']

/-- Positive ray scaling of `PointedCone.coneLowerGauge`:
$m_C(a \cdot x, b \cdot y) = (a / b) m_C(x, y)$ for $a, b > 0$. -/
theorem coneLowerGauge_smul (C : PointedCone ℝ E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : E) :
    C.coneLowerGauge (a • x) (b • y) = (a / b) * C.coneLowerGauge x y := by
  refine le_antisymm (coneLowerGauge_smul_le C ha hb x y) ?_
  have h := coneLowerGauge_smul_le C (inv_pos.mpr ha) (inv_pos.mpr hb) (a • x) (b • y)
  rw [inv_smul_smul₀ ha.ne', inv_smul_smul₀ hb.ne', inv_div_inv] at h
  exact (mul_le_mul_of_nonneg_left h (div_pos ha hb).le).trans_eq (by field_simp [ha.ne', hb.ne'])

/-- Positive ray invariance of Hilbert's projective metric:
$d_C(a \cdot x, b \cdot y) = d_C(x, y)$ for $a, b > 0$. -/
theorem hilbertDist_smul (C : PointedCone ℝ E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : E) :
    C.hilbertDist (a • x) (b • y) = C.hilbertDist x y := by
  rw [hilbertDist_def, hilbertDist_def, coneUpperGauge_smul C ha hb, coneLowerGauge_smul C ha hb,
    mul_div_mul_left _ _ (div_pos ha hb).ne']

/-- Left positive scalar invariance of `PointedCone.hilbertDist`. -/
@[simp]
theorem hilbertDist_smul_left (C : PointedCone ℝ E) {a : ℝ} (ha : 0 < a) (x y : E) :
    C.hilbertDist (a • x) y = C.hilbertDist x y := by
  simpa using C.hilbertDist_smul ha zero_lt_one x y

/-- Right positive scalar invariance of `PointedCone.hilbertDist`. -/
@[simp]
theorem hilbertDist_smul_right (C : PointedCone ℝ E) {b : ℝ} (hb : 0 < b) (x y : E) :
    C.hilbertDist x (b • y) = C.hilbertDist x y := by
  simpa using C.hilbertDist_smul zero_lt_one hb x y

private lemma coneGauges_self_of_neg_notMem {C : PointedCone ℝ E} {x : E} (hnx : -x ∉ C) :
    C.coneUpperGauge x x = 1 ∧ C.coneLowerGauge x x = 1 := by
  have hneg : ∀ {t : ℝ}, t < 0 → t • x ∈ C → False := fun {t} ht hmem ↦ by
    have hpos : 0 < -t := neg_pos.mpr ht
    have heq : -x = (-t)⁻¹ • (t • x) := by
      rw [smul_smul, show (-t)⁻¹ * t = -1 by field_simp [ht.ne], neg_one_smul]
    exact hnx (heq ▸ C.smul_mem (inv_nonneg.mpr hpos.le) hmem)
  have hle1 : ∀ α ∈ {α : ℝ | 0 ≤ α ∧ x - α • x ∈ C}, α ≤ 1 := fun α hα ↦ by
    by_contra hlt; exact hneg (sub_neg.mpr (lt_of_not_ge hlt)) (by simpa [sub_smul] using hα.2)
  refine ⟨le_antisymm (coneUpperGauge_le zero_le_one (by simp))
    (le_csInf ⟨1, zero_le_one, by simp⟩ fun β hβ ↦ ?_),
    le_antisymm (csSup_le ⟨1, zero_le_one, by simp⟩ hle1)
      (le_csSup ⟨1, hle1⟩ ⟨zero_le_one, by simp⟩)⟩
  by_contra hlt; exact hneg (sub_neg.mpr (lt_of_not_ge hlt)) (by simpa [sub_smul] using hβ.2)

/-- Every vector has Hilbert projective distance $0$ from itself relative to any pointed cone. -/
@[simp]
theorem hilbertDist_self (C : PointedCone ℝ E) (x : E) : C.hilbertDist x x = 0 := by
  by_cases hnx : -x ∈ C
  · have h0 : C.coneUpperGauge x x = 0 :=
      le_antisymm (coneUpperGauge_le le_rfl (by simpa using hnx)) (C.coneUpperGauge_nonneg x x)
    rw [hilbertDist_def, h0, zero_div, Real.log_zero]
  · obtain ⟨h1, h2⟩ := coneGauges_self_of_neg_notMem hnx
    rw [hilbertDist_def, h1, h2, div_self one_ne_zero, Real.log_one]

/-- On a salient pointed cone $C$, any nonzero $x \in C$ has $M_C(x, x) = 1$. -/
theorem coneUpperGauge_self {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x : E} (hx : x ∈ C) (hx0 : x ≠ 0) : C.coneUpperGauge x x = 1 :=
  (coneGauges_self_of_neg_notMem (hC x hx hx0)).1

/-- On a salient pointed cone $C$, any nonzero $x \in C$ has $m_C(x, x) = 1$. -/
theorem coneLowerGauge_self {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x : E} (hx : x ∈ C) (hx0 : x ≠ 0) : C.coneLowerGauge x x = 1 :=
  (coneGauges_self_of_neg_notMem (hC x hx hx0)).2

/-- Submultiplicativity of `PointedCone.coneUpperGauge` under cone dominance: if $y$ cone-dominates
$x$ and $z$ cone-dominates $y$, then $M_C(x, z) \le M_C(x, y) M_C(y, z)$. -/
theorem coneUpperGauge_le_mul_of_dominates {C : PointedCone ℝ E} {x y z : E}
    (hyx : PaperLib.PointedCone.Dominates C y x)
    (hzy : PaperLib.PointedCone.Dominates C z y) :
    C.coneUpperGauge x z ≤ C.coneUpperGauge x y * C.coneUpperGauge y z := by
  obtain ⟨β₁₀, hβ₁₀, hmem₁₀⟩ := (PaperLib.PointedCone.dominates_iff C y x).mp hyx
  obtain ⟨β₂₀, hβ₂₀, hmem₂₀⟩ := (PaperLib.PointedCone.dominates_iff C z y).mp hzy
  have hprod : ∀ {β₁ β₂ : ℝ}, 0 ≤ β₁ → β₁ • y - x ∈ C → 0 ≤ β₂ → β₂ • z - y ∈ C →
      C.coneUpperGauge x z ≤ β₁ * β₂ := fun {β₁ β₂} h₁ hm₁ h₂ hm₂ ↦ by
    refine coneUpperGauge_le (mul_nonneg h₁ h₂) ?_
    have hsum : β₁ • (β₂ • z - y) + (β₁ • y - x) ∈ C := C.add_mem (C.smul_mem h₁ hm₂) hm₁
    rwa [smul_sub, ← mul_smul, sub_add_sub_cancel] at hsum
  have hstep : ∀ {β₂ : ℝ}, 0 ≤ β₂ → β₂ • z - y ∈ C →
      C.coneUpperGauge x z ≤ C.coneUpperGauge x y * β₂ := fun {β₂} h₂ hm₂ ↦ by
    rcases h₂.eq_or_lt with rfl | h₂pos
    · simpa using hprod hβ₁₀ hmem₁₀ le_rfl hm₂
    · rw [← div_le_iff₀ h₂pos]
      exact le_csInf ⟨β₁₀, hβ₁₀, hmem₁₀⟩ fun _ h₁ ↦ (div_le_iff₀ h₂pos).mpr (hprod h₁.1 h₁.2 h₂ hm₂)
  rcases (C.coneUpperGauge_nonneg x y).eq_or_lt with hM0 | hMpos
  · simpa [← hM0] using hstep hβ₂₀ hmem₂₀
  · rw [← div_le_iff₀' hMpos]
    exact le_csInf ⟨β₂₀, hβ₂₀, hmem₂₀⟩ fun _ h₂ ↦ (div_le_iff₀' hMpos).mpr (hstep h₂.1 h₂.2)

/-- Submultiplicativity of `PointedCone.coneUpperGauge` along a Birkhoff–Thompson part. -/
theorem coneUpperGauge_le_mul {C : PointedCone ℝ E} {x y z : E}
    (hxy : PaperLib.PointedCone.SamePart C x y) (hyz : PaperLib.PointedCone.SamePart C y z) :
    C.coneUpperGauge x z ≤ C.coneUpperGauge x y * C.coneUpperGauge y z :=
  coneUpperGauge_le_mul_of_dominates hxy.dominates_symm hyz.dominates_symm

private lemma scalar_le_of_sub_smul_mem {C : PointedCone ℝ E}
    (hC : (C : ConvexCone ℝ E).Salient) {x y : E} (hy : y ∈ C) (hy0 : y ≠ 0)
    {α β : ℝ} (hxα : x - α • y ∈ C) (hxβ : β • y - x ∈ C) : α ≤ β := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < α - β := sub_pos.mpr hlt
  have hba : (β - α) • y ∈ C := by
    have hsum : (β • y - x) + (x - α • y) ∈ C := C.add_mem hxβ hxα
    rwa [sub_add_sub_cancel, ← sub_smul] at hsum
  have heq : -y = (α - β)⁻¹ • ((β - α) • y) := by
    rw [smul_smul, show (α - β)⁻¹ * (β - α) = -1 by field_simp [hpos.ne']; ring, neg_one_smul]
  exact hC y hy hy0 (heq ▸ C.smul_mem (inv_nonneg.mpr hpos.le) hba)

/-- Explicit two-sided cone-bracket bounds on a salient pointed cone $C$: if
$y \in C \setminus \{0\}$, $0 < \alpha$, $x - \alpha \cdot y \in C$, and $\beta \cdot y - x \in C$,
then $\alpha \le m_C(x, y) \le M_C(x, y) \le \beta$ and $d_C(x, y) \le \log(\beta / \alpha)$. -/
theorem coneLowerGauge_le_coneUpperGauge_of_brackets {C : PointedCone ℝ E}
    (hC : (C : ConvexCone ℝ E).Salient) {x y : E} (hy : y ∈ C) (hy0 : y ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hxα : x - α • y ∈ C) (hxβ : β • y - x ∈ C) :
    α ≤ C.coneLowerGauge x y ∧ C.coneLowerGauge x y ≤ C.coneUpperGauge x y ∧
      C.coneUpperGauge x y ≤ β ∧ C.hilbertDist x y ≤ Real.log (β / α) := by
  have hβ0 : 0 ≤ β := hα.le.trans (scalar_le_of_sub_smul_mem hC hy hy0 hxα hxβ)
  have hlo : α ≤ C.coneLowerGauge x y :=
    le_csSup ⟨β, fun _ h ↦ scalar_le_of_sub_smul_mem hC hy hy0 h.2 hxβ⟩ ⟨hα.le, hxα⟩
  have hmid : C.coneLowerGauge x y ≤ C.coneUpperGauge x y :=
    csSup_le ⟨α, hα.le, hxα⟩ fun _ h₁ ↦
      le_csInf ⟨β, hβ0, hxβ⟩ fun _ h₂ ↦ scalar_le_of_sub_smul_mem hC hy hy0 h₁.2 h₂.2
  have hhi : C.coneUpperGauge x y ≤ β := coneUpperGauge_le hβ0 hxβ
  have hm_pos : 0 < C.coneLowerGauge x y := hα.trans_le hlo
  refine ⟨hlo, hmid, hhi, ?_⟩
  rw [hilbertDist_def]
  exact Real.log_le_log (div_pos (hm_pos.trans_le hmid) hm_pos) (div_le_div₀ hβ0 hhi hα hlo)

/-- On a salient pointed cone $C$, if `PaperLib.PointedCone.SamePart C x y` and $x \ne 0$, then
$y \ne 0$. -/
theorem SamePart.right_ne_zero {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) : y ≠ 0 := by
  rintro rfl; exact hx0 ((PaperLib.PointedCone.samePart_zero_right_iff_eq_zero hC).mp hxy)

/-- On a salient pointed cone $C$, if `PaperLib.PointedCone.SamePart C x y` and $y \ne 0$, then
$x \ne 0$. -/
theorem SamePart.left_ne_zero {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hy0 : y ≠ 0) : x ≠ 0 :=
  SamePart.right_ne_zero hC hxy.symm hy0

/-- Ordered positive cone brackets for nonzero vectors in the same part of a salient cone $C$. -/
theorem SamePart.exists_brackets {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ x - α • y ∈ C ∧ β • y - x ∈ C := by
  have hy0 : y ≠ 0 := SamePart.right_ne_zero hC hxy hx0
  obtain ⟨_, hy, a, b, _, hb, hbx, hay⟩ := (PaperLib.PointedCone.samePart_iff C x y).mp hxy
  have hxα : x - b⁻¹ • y ∈ C := by
    have hmem : b⁻¹ • (b • x - y) ∈ C := C.smul_mem (inv_pos.mpr hb).le hbx
    rwa [smul_sub, inv_smul_smul₀ hb.ne'] at hmem
  exact ⟨b⁻¹, a, inv_pos.mpr hb, scalar_le_of_sub_smul_mem hC hy hy0 hxα hay, hxα, hay⟩

/-- Strict positivity of `coneLowerGauge` for nonzero vectors in the same part of a salient cone. -/
theorem coneLowerGauge_pos {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) :
    0 < C.coneLowerGauge x y := by
  obtain ⟨α, β, hα, _, hxα, hxβ⟩ := SamePart.exists_brackets hC hxy hx0
  exact hα.trans_le (coneLowerGauge_le_coneUpperGauge_of_brackets hC hxy.right_mem
    (SamePart.right_ne_zero hC hxy hx0) hα hxα hxβ).1

/-- Ordering $m_C(x, y) \le M_C(x, y)$ for nonzero vectors in the same part of a salient cone. -/
theorem coneLowerGauge_le_coneUpperGauge {C : PointedCone ℝ E}
    (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) :
    C.coneLowerGauge x y ≤ C.coneUpperGauge x y := by
  obtain ⟨α, β, hα, _, hxα, hxβ⟩ := SamePart.exists_brackets hC hxy hx0
  exact (coneLowerGauge_le_coneUpperGauge_of_brackets hC hxy.right_mem
    (SamePart.right_ne_zero hC hxy hx0) hα hxα hxβ).2.1

/-- Strict positivity of `coneUpperGauge` for nonzero vectors in the same part of a salient cone. -/
theorem coneUpperGauge_pos {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) :
    0 < C.coneUpperGauge x y :=
  (coneLowerGauge_pos hC hxy hx0).trans_le (coneLowerGauge_le_coneUpperGauge hC hxy hx0)

/-- Reciprocity $m_C(x, y) = M_C(y, x)^{-1}$ for nonzero vectors in the same part of a salient
cone. -/
theorem coneLowerGauge_eq_inv_coneUpperGauge {C : PointedCone ℝ E}
    (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) :
    C.coneLowerGauge x y = (C.coneUpperGauge y x)⁻¹ := by
  have hy0 : y ≠ 0 := SamePart.right_ne_zero hC hxy hx0
  have hm_pos : 0 < C.coneLowerGauge x y := coneLowerGauge_pos hC hxy hx0
  have hM_pos : 0 < C.coneUpperGauge y x := coneUpperGauge_pos hC hxy.symm hy0
  obtain ⟨α₀, β₀, hα₀, _, hxα₀, hxβ₀⟩ := SamePart.exists_brackets hC hxy hx0
  obtain ⟨_, β₁, hα₁, hαβ₁, _, hyβ₁⟩ := SamePart.exists_brackets hC hxy.symm hy0
  refine le_antisymm (csSup_le ⟨α₀, hα₀.le, hxα₀⟩ fun α hα ↦ ?_) ?_
  · rcases hα.1.eq_or_lt with rfl | hα_pos
    · exact inv_nonneg.mpr hM_pos.le
    · have hyx : α⁻¹ • x - y ∈ C := by
        have hmem : α⁻¹ • (x - α • y) ∈ C := C.smul_mem (inv_pos.mpr hα_pos).le hα.2
        rwa [smul_sub, inv_smul_smul₀ hα_pos.ne'] at hmem
      exact (le_inv_comm₀ hα_pos hM_pos).mpr (coneUpperGauge_le (inv_pos.mpr hα_pos).le hyx)
  · rw [inv_le_comm₀ hM_pos hm_pos]
    refine le_csInf ⟨β₁, hα₁.le.trans hαβ₁, hyβ₁⟩ fun β hβ ↦ ?_
    rcases hβ.1.eq_or_lt with rfl | hβ_pos
    · exact (hC y hxy.right_mem hy0 (by simpa using hβ.2)).elim
    · have hxy_mem : x - β⁻¹ • y ∈ C := by
        have hmem : β⁻¹ • (β • x - y) ∈ C := C.smul_mem (inv_pos.mpr hβ_pos).le hβ.2
        rwa [smul_sub, inv_smul_smul₀ hβ_pos.ne'] at hmem
      exact (inv_le_comm₀ hβ_pos hm_pos).mp
        (coneLowerGauge_le_coneUpperGauge_of_brackets hC hxy.right_mem hy0
          (inv_pos.mpr hβ_pos) hxy_mem hxβ₀).1

/-- Dual reciprocity $M_C(x, y) = m_C(y, x)^{-1}$ on a salient pointed cone. -/
theorem coneUpperGauge_eq_inv_coneLowerGauge {C : PointedCone ℝ E}
    (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) :
    C.coneUpperGauge x y = (C.coneLowerGauge y x)⁻¹ := by
  rw [coneLowerGauge_eq_inv_coneUpperGauge hC hxy.symm (SamePart.right_ne_zero hC hxy hx0),
    inv_inv]

/-- Product formula $d_C(x, y) = \log(M_C(x, y) M_C(y, x))$ on a salient pointed cone. -/
theorem hilbertDist_eq_log_mul {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) :
    C.hilbertDist x y = Real.log (C.coneUpperGauge x y * C.coneUpperGauge y x) := by
  rw [hilbertDist_def, coneLowerGauge_eq_inv_coneUpperGauge hC hxy hx0, div_inv_eq_mul]

/-- Symmetry of Hilbert's projective metric on each part of a salient pointed cone. -/
theorem hilbertDist_comm {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) :
    C.hilbertDist x y = C.hilbertDist y x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y = 0 := (PaperLib.PointedCone.samePart_zero_left_iff_eq_zero hC).mp hxy
    subst hy0; rfl
  · rw [hilbertDist_eq_log_mul hC hxy hx0,
      hilbertDist_eq_log_mul hC hxy.symm (SamePart.right_ne_zero hC hxy hx0), mul_comm]

/-- Nonnegativity of Hilbert's projective metric on each part of a salient pointed cone. -/
theorem hilbertDist_nonneg {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) : 0 ≤ C.hilbertDist x y := by
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y = 0 := (PaperLib.PointedCone.samePart_zero_left_iff_eq_zero hC).mp hxy
    subst hy0; simp
  · rw [hilbertDist_def]
    exact Real.log_nonneg ((one_le_div (coneLowerGauge_pos hC hxy hx0)).mpr
      (coneLowerGauge_le_coneUpperGauge hC hxy hx0))

/-- **Triangle inequality** for Hilbert's projective metric on each part of a salient cone. -/
theorem hilbertDist_triangle {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x y z : E} (hxy : PaperLib.PointedCone.SamePart C x y)
    (hyz : PaperLib.PointedCone.SamePart C y z) :
    C.hilbertDist x z ≤ C.hilbertDist x y + C.hilbertDist y z := by
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y = 0 := (PaperLib.PointedCone.samePart_zero_left_iff_eq_zero hC).mp hxy; subst hy0
    have hz0 : z = 0 := (PaperLib.PointedCone.samePart_zero_left_iff_eq_zero hC).mp hyz; subst hz0
    simp
  · have hy0 : y ≠ 0 := SamePart.right_ne_zero hC hxy hx0
    have hz0 : z ≠ 0 := SamePart.right_ne_zero hC hyz hy0
    have hxz : PaperLib.PointedCone.SamePart C x z := hxy.trans hyz
    have hMxy := mul_pos (coneUpperGauge_pos hC hxy hx0) (coneUpperGauge_pos hC hxy.symm hy0)
    have hMyz := mul_pos (coneUpperGauge_pos hC hyz hy0) (coneUpperGauge_pos hC hyz.symm hz0)
    have hMxz := mul_pos (coneUpperGauge_pos hC hxz hx0) (coneUpperGauge_pos hC hxz.symm hz0)
    rw [hilbertDist_eq_log_mul hC hxz hx0, hilbertDist_eq_log_mul hC hxy hx0,
      hilbertDist_eq_log_mul hC hyz hy0, ← Real.log_mul hMxy.ne' hMyz.ne']
    refine Real.log_le_log hMxz ?_
    calc C.coneUpperGauge x z * C.coneUpperGauge z x
        ≤ (C.coneUpperGauge x y * C.coneUpperGauge y z) *
            (C.coneUpperGauge z y * C.coneUpperGauge y x) :=
          mul_le_mul (coneUpperGauge_le_mul hxy hyz) (coneUpperGauge_le_mul hyz.symm hxy.symm)
            (C.coneUpperGauge_nonneg z x)
            (mul_nonneg (C.coneUpperGauge_nonneg x y) (C.coneUpperGauge_nonneg y z))
      _ = (C.coneUpperGauge x y * C.coneUpperGauge y x) *
            (C.coneUpperGauge y z * C.coneUpperGauge z y) := by ring

/-- Multiplicative $\delta$-approximation brackets on a salient pointed cone $C$. -/
theorem exists_brackets_div_lt_mul_exp {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ x - α • y ∈ C ∧ β • y - x ∈ C ∧
      β / α < (C.coneUpperGauge x y / C.coneLowerGauge x y) * Real.exp δ := by
  have hy0 : y ≠ 0 := SamePart.right_ne_zero hC hxy hx0
  obtain ⟨α₀, β₀, hα₀, hαβ₀, hxα₀, hxβ₀⟩ := SamePart.exists_brackets hC hxy hx0
  have hm_pos : 0 < C.coneLowerGauge x y := coneLowerGauge_pos hC hxy hx0
  have hM_pos : 0 < C.coneUpperGauge x y := coneUpperGauge_pos hC hxy hx0
  have he1 : 1 < Real.exp (δ / 2) := Real.one_lt_exp_iff.mpr (half_pos hδ)
  have hA_ne : {α : ℝ | 0 ≤ α ∧ x - α • y ∈ C}.Nonempty := ⟨α₀, hα₀.le, hxα₀⟩
  have hB_ne : {β : ℝ | 0 ≤ β ∧ β • y - x ∈ C}.Nonempty := ⟨β₀, hα₀.le.trans hαβ₀, hxβ₀⟩
  obtain ⟨α, hα_mem, hα_gt⟩ := exists_lt_of_lt_csSup hA_ne
    ((div_lt_iff₀ (Real.exp_pos _)).mpr (lt_mul_of_one_lt_right hm_pos he1))
  obtain ⟨β, hβ_mem, hβ_lt⟩ := exists_lt_of_csInf_lt hB_ne (lt_mul_of_one_lt_right hM_pos he1)
  have hα_pos : 0 < α := (div_pos hm_pos (Real.exp_pos _)).trans hα_gt
  refine ⟨α, β, hα_pos, scalar_le_of_sub_smul_mem hC hxy.right_mem hy0 hα_mem.2 hβ_mem.2,
    hα_mem.2, hβ_mem.2, ?_⟩
  have he : Real.exp (δ / 2) * Real.exp (δ / 2) = Real.exp δ := by rw [← Real.exp_add, add_halves]
  exact (div_lt_div_of_pos_right hβ_lt hα_pos).trans
    ((div_lt_div_of_pos_left (mul_pos hM_pos (Real.exp_pos _))
      (div_pos hm_pos (Real.exp_pos _)) hα_gt).trans_eq (by rw [div_div_eq_mul_div, ← he]; ring))

end GaugesAndPseudometric

section ClosedConeSeparation

/-- Attainment of `PointedCone.coneUpperGauge` on a closed cone when $y$ cone-dominates $x$. -/
theorem coneUpperGauge_smul_sub_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [ContinuousSub E]
    {C : PointedCone ℝ E} (hclosed : IsClosed (C : Set E))
    {x y : E} (hyx : PaperLib.PointedCone.Dominates C y x) :
    C.coneUpperGauge x y • y - x ∈ C := by
  obtain ⟨β₀, hβ₀, hxβ₀⟩ := (PaperLib.PointedCone.dominates_iff C y x).mp hyx
  have hcl : IsClosed {β : ℝ | 0 ≤ β ∧ β • y - x ∈ C} :=
    isClosed_Ici.inter (hclosed.preimage ((continuous_id.smul continuous_const).sub
      continuous_const))
  exact (hcl.csInf_mem ⟨β₀, hβ₀, hxβ₀⟩ ⟨0, fun _ h ↦ h.1⟩).2

/-- Attainment of `PointedCone.coneLowerGauge` on a closed salient cone. -/
theorem sub_coneLowerGauge_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [ContinuousSub E]
    {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient) (hclosed : IsClosed (C : Set E))
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) :
    x - C.coneLowerGauge x y • y ∈ C := by
  have hy0 : y ≠ 0 := SamePart.right_ne_zero hC hxy hx0
  obtain ⟨α₀, β₀, hα₀, _, hxα₀, hxβ₀⟩ := SamePart.exists_brackets hC hxy hx0
  have hcl : IsClosed {α : ℝ | 0 ≤ α ∧ x - α • y ∈ C} :=
    isClosed_Ici.inter (hclosed.preimage (continuous_const.sub
      (continuous_id.smul continuous_const)))
  exact (hcl.csSup_mem ⟨α₀, hα₀.le, hxα₀⟩
    ⟨β₀, fun _ h ↦ scalar_le_of_sub_smul_mem hC hxy.right_mem hy0 h.2 hxβ₀⟩).2

/-- **Ray separation** on a closed salient pointed cone: for nonzero $x, y$ in the same part of
$C$, $d_C(x, y) = 0$ if and only if $x = c \cdot y$ for some $c > 0$. -/
theorem hilbertDist_eq_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [ContinuousSub E]
    {C : PointedCone ℝ E} (hC : (C : ConvexCone ℝ E).Salient) (hclosed : IsClosed (C : Set E))
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx0 : x ≠ 0) :
    C.hilbertDist x y = 0 ↔ ∃ c : ℝ, 0 < c ∧ x = c • y := by
  refine ⟨fun hd ↦ ?_, fun ⟨c, hc, h⟩ ↦ h ▸ by rw [C.hilbertDist_smul_left hc, C.hilbertDist_self]⟩
  have hm_pos : 0 < C.coneLowerGauge x y := coneLowerGauge_pos hC hxy hx0
  have hM_pos : 0 < C.coneUpperGauge x y := coneUpperGauge_pos hC hxy hx0
  rw [hilbertDist_def, Real.log_eq_zero] at hd
  have hMm : C.coneUpperGauge x y = C.coneLowerGauge x y :=
    (div_eq_one_iff_eq hm_pos.ne').mp (hd.resolve_left (div_pos hM_pos hm_pos).ne' |>.resolve_right
      (by linarith [div_pos hM_pos hm_pos]))
  set c := C.coneLowerGauge x y
  have hlo : x - c • y ∈ C := sub_coneLowerGauge_smul_mem hC hclosed hxy hx0
  have hhi : c • y - x ∈ C := by
    simpa [hMm] using coneUpperGauge_smul_sub_mem hclosed hxy.dominates_symm
  refine ⟨c, hm_pos, sub_eq_zero.mp ?_⟩
  by_contra hne
  exact hC (x - c • y) hlo hne (by simpa [neg_sub] using hhi)

/-- **Unit-sphere metric separation** in a real seminormed space: on a closed salient pointed cone
$C$, any two unit-norm elements $x, y$ in the same part satisfy $d_C(x, y) = 0 \iff x = y$. -/
theorem hilbertDist_eq_zero_iff_eq_of_norm_eq_one {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {C : PointedCone ℝ E}
    (hC : (C : ConvexCone ℝ E).Salient) (hclosed : IsClosed (C : Set E))
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    C.hilbertDist x y = 0 ↔ x = y := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  refine ⟨fun hd ↦ ?_, fun h ↦ h ▸ C.hilbertDist_self y⟩
  obtain ⟨c, hc, rfl⟩ := (hilbertDist_eq_zero_iff hC hclosed hxy hx0).mp hd
  rw [norm_smul, Real.norm_of_nonneg hc.le, hy, mul_one] at hx
  rw [hx, one_smul]

end ClosedConeSeparation

section TwoConeBirkhoff

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Projective diameter $\Delta_{C'}(S; L) = \sup_{x, y \in S} d_{C'}(L x, L y)$. -/
noncomputable def projDiam (C' : PointedCone ℝ F) (S : Set E) (L : E →ₗ[ℝ] F) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ S, ∃ y ∈ S, d = C'.hilbertDist (L x) (L y)}

theorem projDiam_def (C' : PointedCone ℝ F) (S : Set E) (L : E →ₗ[ℝ] F) :
    projDiam C' S L = sSup {d : ℝ | ∃ x ∈ S, ∃ y ∈ S, d = C'.hilbertDist (L x) (L y)} := rfl

/-- `PointedCone.projDiam` is unconditionally nonnegative. -/
theorem projDiam_nonneg (C' : PointedCone ℝ F) (S : Set E) (L : E →ₗ[ℝ] F) :
    0 ≤ projDiam C' S L := by
  let D := {d : ℝ | ∃ x ∈ S, ∃ y ∈ S, d = C'.hilbertDist (L x) (L y)}
  change 0 ≤ sSup D
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [D]
  · by_cases hbdd : BddAbove D
    · exact le_csSup hbdd ⟨x₀, hx₀, x₀, hx₀, (C'.hilbertDist_self (L x₀)).symm⟩
    · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Any nonnegative pairwise bound on $d_{C'}(L x, L y)$ over $S$ bounds `PointedCone.projDiam`. -/
theorem projDiam_le {C' : PointedCone ℝ F} {S : Set E} {L : E →ₗ[ℝ] F} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (h : ∀ x ∈ S, ∀ y ∈ S, C'.hilbertDist (L x) (L y) ≤ Δ) :
    projDiam C' S L ≤ Δ :=
  Real.sSup_le (fun _ ⟨x, hx, y, hy, hd⟩ ↦ hd ▸ h x hx y hy) hΔ

/-- Pairwise image distances are bounded by `PointedCone.projDiam` when bounded above. -/
theorem hilbertDist_le_projDiam {C' : PointedCone ℝ F} {S : Set E} {L : E →ₗ[ℝ] F}
    (hbdd : BddAbove {d : ℝ | ∃ x ∈ S, ∃ y ∈ S, d = C'.hilbertDist (L x) (L y)})
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    C'.hilbertDist (L x) (L y) ≤ projDiam C' S L :=
  le_csSup hbdd ⟨x, hx, y, hy, rfl⟩

/-- Birkhoff contraction ratio
$\kappa_{C, C'}(S; L) = \inf\{\kappa \ge 0 \mid \forall x, y \in S,\; d_{C'}(L x, L y) \le \kappa\,
d_C(x, y)\}$. -/
noncomputable def birkhoffContractionRatio (C : PointedCone ℝ E) (C' : PointedCone ℝ F)
    (S : Set E) (L : E →ₗ[ℝ] F) : ℝ :=
  sInf {κ : ℝ | 0 ≤ κ ∧ ∀ x ∈ S, ∀ y ∈ S, C'.hilbertDist (L x) (L y) ≤ κ * C.hilbertDist x y}

theorem birkhoffContractionRatio_def (C : PointedCone ℝ E) (C' : PointedCone ℝ F)
    (S : Set E) (L : E →ₗ[ℝ] F) :
    birkhoffContractionRatio C C' S L =
      sInf {κ : ℝ | 0 ≤ κ ∧
        ∀ x ∈ S, ∀ y ∈ S, C'.hilbertDist (L x) (L y) ≤ κ * C.hilbertDist x y} := rfl

/-- `PointedCone.birkhoffContractionRatio` is unconditionally nonnegative. -/
theorem birkhoffContractionRatio_nonneg (C : PointedCone ℝ E) (C' : PointedCone ℝ F)
    (S : Set E) (L : E →ₗ[ℝ] F) : 0 ≤ birkhoffContractionRatio C C' S L :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- Any nonnegative Lipschitz constant $\kappa \ge 0$ on $S$ bounds `birkhoffContractionRatio`. -/
theorem birkhoffContractionRatio_le {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    {S : Set E} {L : E →ₗ[ℝ] F} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ x ∈ S, ∀ y ∈ S, C'.hilbertDist (L x) (L y) ≤ κ * C.hilbertDist x y) :
    birkhoffContractionRatio C C' S L ≤ κ :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hκ, h⟩

private lemma tanh_div_four_eq_exp_div_two (t : ℝ) :
    Real.tanh (t / 4) = (Real.exp (t / 2) - 1) / (Real.exp (t / 2) + 1) := by
  have h : Real.exp (t / 2) = Real.exp (t / 4) * Real.exp (t / 4) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 < Real.exp (t / 4) := Real.exp_pos _
  rw [Real.tanh_eq, Real.exp_neg, h]; field_simp

private lemma birkhoff_two_cone_bracket_step {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC' : (C' : ConvexCone ℝ F).Salient) {L : E →ₗ[ℝ] F} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u ∈ C, L u ≠ 0 → ∀ v ∈ C, L v ≠ 0 →
      PaperLib.PointedCone.SamePart C' (L u) (L v) ∧ C'.hilbertDist (L u) (L v) ≤ Δ)
    {x y : E} (hLy : L y ∈ C') (hLy0 : L y ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hxα : x - α • y ∈ C) (hxβ : β • y - x ∈ C)
    {δ : ℝ} (hδ : 0 < δ) :
    C'.hilbertDist (L x) (L y) ≤ Real.tanh ((Δ + δ) / 4) * Real.log (β / α) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hκ0 : 0 ≤ Real.tanh ((Δ + δ) / 4) := Real.tanh_nonneg (by linarith)
  have hlog0 : 0 ≤ Real.log (β / α) := Real.log_nonneg ((one_le_div hα).mpr hαβ)
  by_cases hLu0 : L (x - α • y) = 0
  · have hLx : L x = α • L y := sub_eq_zero.mp (by rwa [map_sub, map_smul] at hLu0)
    rw [hLx, C'.hilbertDist_smul_left hα, C'.hilbertDist_self]; exact mul_nonneg hκ0 hlog0
  by_cases hLv0 : L (β • y - x) = 0
  · have hLx : L x = β • L y := (sub_eq_zero.mp (by rwa [map_sub, map_smul] at hLv0)).symm
    rw [hLx, C'.hilbertDist_smul_left hβ, C'.hilbertDist_self]; exact mul_nonneg hκ0 hlog0
  obtain ⟨hpart, hd_le⟩ := hdiam (x - α • y) hxα hLu0 (β • y - x) hxβ hLv0
  obtain ⟨p, q, hp, hpq, hpC', hqC', hqp_lt⟩ :=
    exists_brackets_div_lt_mul_exp hC' hpart.symm hLv0 hδ
  have hq : 0 < q := hp.trans_le hpq
  have h1p : 0 < 1 + p := by linarith
  have h1q : 0 < 1 + q := by linarith
  have hqp_le : q / p ≤ Real.exp (Δ + δ) := by
    have hm_pos := coneLowerGauge_pos hC' hpart.symm hLv0
    have hM_pos := coneUpperGauge_pos hC' hpart.symm hLv0
    calc q / p ≤ _ := hqp_lt.le
      _ = Real.exp (C'.hilbertDist (L (x - α • y)) (L (β • y - x))) * Real.exp δ := by
            rw [hilbertDist_comm hC' hpart, hilbertDist_def, Real.exp_log (div_pos hM_pos hm_pos)]
      _ ≤ Real.exp Δ * Real.exp δ :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd_le) (Real.exp_pos δ).le
      _ = Real.exp (Δ + δ) := (Real.exp_add Δ δ).symm
  let α' : ℝ := (β + q * α) / (1 + q)
  let β' : ℝ := (β + p * α) / (1 + p)
  have hxα' : L x - α' • L y ∈ C' := by
    have hsmul := C'.smul_mem (inv_nonneg.mpr h1q.le) hqC'
    have hlin : q • L (x - α • y) - L (β • y - x) = (1 + q) • L x - (β + q * α) • L y := by
      simp only [map_sub, map_smul, smul_sub, smul_smul, add_smul, one_smul]; abel
    rwa [hlin, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h1q.ne', one_smul,
      inv_mul_eq_div] at hsmul
  have hxβ' : β' • L y - L x ∈ C' := by
    have hsmul := C'.smul_mem (inv_nonneg.mpr h1p.le) hpC'
    have hlin : L (β • y - x) - p • L (x - α • y) = (β + p * α) • L y - (1 + p) • L x := by
      simp only [map_sub, map_smul, smul_sub, smul_smul, add_smul, one_smul]; abel
    rwa [hlin, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h1p.ne', one_smul,
      inv_mul_eq_div] at hsmul
  have hd_le' : C'.hilbertDist (L x) (L y) ≤ Real.log (β' / α') :=
    (coneLowerGauge_le_coneUpperGauge_of_brackets hC' hLy hLy0 (div_pos (by positivity) h1q)
      hxα' hxβ').2.2.2
  have hratio : β' / α' = ((β / α) * 1 + p) * (1 + q) / ((1 + p) * ((β / α) * 1 + q)) := by
    dsimp only [α', β']; field_simp [hα.ne', h1p.ne', h1q.ne', (show β + q * α ≠ 0 by positivity)]
  have hcross : (1 : ℝ) * q ≤ (Real.exp ((Δ + δ) / 2)) ^ 2 * (p * 1) := by
    rw [one_mul, mul_one, sq, ← Real.exp_add, add_halves]; exact (div_le_iff₀ hp).mp hqp_le
  have hlog := TauCeti.log_birkhoff_cross_ratio_le zero_le_one hp.le hq.le
    ((one_le_div hα).mpr hαβ) (Real.one_le_exp (by linarith)) hcross
  rw [← hratio, ← tanh_div_four_eq_exp_div_two] at hlog
  exact hd_le'.trans hlog

/-- **Two-Space Birkhoff Contraction Theorem**: for salient pointed cones $C \subseteq E$ and
$C' \subseteq F$ (without closedness hypotheses), linear $L : E \to F$, and $\Delta \ge 0$, if
every pair $u, v \in C$ with $L u \ne 0$ and $L v \ne 0$ satisfies $L u \sim_{C'} L v$ and
$d_{C'}(L u, L v) \le \Delta$, then $d_{C'}(L x, L y) \le \tanh(\Delta / 4)\, d_C(x, y)$ whenever
`PaperLib.PointedCone.SamePart C x y`. -/
theorem hilbertDist_map_le_tanh {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hC' : (C' : ConvexCone ℝ F).Salient)
    {L : E →ₗ[ℝ] F} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u ∈ C, L u ≠ 0 → ∀ v ∈ C, L v ≠ 0 →
      PaperLib.PointedCone.SamePart C' (L u) (L v) ∧ C'.hilbertDist (L u) (L v) ≤ Δ)
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) :
    C'.hilbertDist (L x) (L y) ≤ Real.tanh (Δ / 4) * C.hilbertDist x y := by
  have hmaps : C.map L ≤ C' := fun _ hz ↦ by
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
    by_cases hLw : L w = 0
    · rw [hLw]; exact C'.zero_mem
    · exact (hdiam w hw hLw w hw hLw).1.left_mem
  have hLxy : PaperLib.PointedCone.SamePart C' (L x) (L y) := hxy.map hmaps
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y = 0 := (PaperLib.PointedCone.samePart_zero_left_iff_eq_zero hC).mp hxy
    subst hy0; simp
  by_cases hLy0 : L y = 0
  · have hLx0 : L x = 0 :=
      (PaperLib.PointedCone.samePart_zero_right_iff_eq_zero hC').mp (hLy0 ▸ hLxy)
    rw [hLx0, hLy0, C'.hilbertDist_self]
    exact mul_nonneg (Real.tanh_nonneg (by linarith)) (hilbertDist_nonneg hC hxy)
  have hm_pos : 0 < C.coneLowerGauge x y := coneLowerGauge_pos hC hxy hx0
  have hM_pos : 0 < C.coneUpperGauge x y := coneUpperGauge_pos hC hxy hx0
  have hcont : Continuous fun δ : ℝ ↦ Real.tanh ((Δ + δ) / 4) * (C.hilbertDist x y + δ) := by
    fun_prop
  have hlim : Tendsto (fun δ : ℝ ↦ Real.tanh ((Δ + δ) / 4) * (C.hilbertDist x y + δ))
      (𝓝[>] 0) (𝓝 (Real.tanh (Δ / 4) * C.hilbertDist x y)) := by
    simpa [add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ ↦ ?_))
  change 0 < δ at hδ
  obtain ⟨α, β, hα, hαβ, hxα, hxβ, hba_lt⟩ := exists_brackets_div_lt_mul_exp hC hxy hx0 hδ
  have hstep := birkhoff_two_cone_bracket_step hC' hΔ hdiam hLxy.right_mem hLy0 hα hαβ hxα hxβ hδ
  have hlog_le : Real.log (β / α) ≤ C.hilbertDist x y + δ := by
    have hle := Real.log_le_log (div_pos (hα.trans_le hαβ) hα) hba_lt.le
    rwa [Real.log_mul (div_pos hM_pos hm_pos).ne' (Real.exp_pos δ).ne', Real.log_exp,
      ← hilbertDist_def] at hle
  exact hstep.trans (mul_le_mul_of_nonneg_left hlog_le (Real.tanh_nonneg (by linarith)))

/-- Projective-diameter form of the two-space Birkhoff contraction theorem. -/
theorem hilbertDist_map_le_tanh_projDiam {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hC' : (C' : ConvexCone ℝ F).Salient) {L : E →ₗ[ℝ] F}
    (hpart : ∀ u ∈ C, u ≠ 0 → ∀ v ∈ C, v ≠ 0 → PaperLib.PointedCone.SamePart C' (L u) (L v))
    (hbdd : BddAbove {d : ℝ | ∃ u ∈ {w : E | w ∈ C ∧ w ≠ 0},
      ∃ v ∈ {w : E | w ∈ C ∧ w ≠ 0}, d = C'.hilbertDist (L u) (L v)})
    {x y : E} (hxy : PaperLib.PointedCone.SamePart C x y) :
    C'.hilbertDist (L x) (L y) ≤
      Real.tanh (projDiam C' {w : E | w ∈ C ∧ w ≠ 0} L / 4) * C.hilbertDist x y := by
  refine hilbertDist_map_le_tanh hC hC' (projDiam_nonneg C' _ L) (fun u hu hLu v hv hLv ↦ ?_) hxy
  have hu0 : u ≠ 0 := fun h ↦ hLu (by simp [h])
  have hv0 : v ≠ 0 := fun h ↦ hLv (by simp [h])
  exact ⟨hpart u hu hu0 v hv hv0, hilbertDist_le_projDiam hbdd ⟨hu, hu0⟩ ⟨hv, hv0⟩⟩

/-- Contraction-ratio bound `birkhoffContractionRatio C C' S L ≤ Real.tanh (Δ / 4)` on a single
Birkhoff–Thompson part $S \subseteq E$. -/
theorem birkhoffContractionRatio_le_tanh {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hC' : (C' : ConvexCone ℝ F).Salient)
    {S : Set E} (hS : ∀ x ∈ S, ∀ y ∈ S, PaperLib.PointedCone.SamePart C x y)
    {L : E →ₗ[ℝ] F} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u ∈ C, L u ≠ 0 → ∀ v ∈ C, L v ≠ 0 →
      PaperLib.PointedCone.SamePart C' (L u) (L v) ∧ C'.hilbertDist (L u) (L v) ≤ Δ) :
    birkhoffContractionRatio C C' S L ≤ Real.tanh (Δ / 4) :=
  birkhoffContractionRatio_le (Real.tanh_nonneg (by linarith))
    fun x hx y hy ↦ hilbertDist_map_le_tanh hC hC' hΔ hdiam (hS x hx y hy)

/-- Projective-diameter contraction-ratio bound on a single Birkhoff–Thompson part $S \subseteq E$.
-/
theorem birkhoffContractionRatio_le_tanh_projDiam {C : PointedCone ℝ E} {C' : PointedCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hC' : (C' : ConvexCone ℝ F).Salient)
    {S : Set E} (hS : ∀ x ∈ S, ∀ y ∈ S, PaperLib.PointedCone.SamePart C x y) {L : E →ₗ[ℝ] F}
    (hpart : ∀ u ∈ C, u ≠ 0 → ∀ v ∈ C, v ≠ 0 → PaperLib.PointedCone.SamePart C' (L u) (L v))
    (hbdd : BddAbove {d : ℝ | ∃ u ∈ {w : E | w ∈ C ∧ w ≠ 0},
      ∃ v ∈ {w : E | w ∈ C ∧ w ≠ 0}, d = C'.hilbertDist (L u) (L v)}) :
    birkhoffContractionRatio C C' S L ≤
      Real.tanh (projDiam C' {w : E | w ∈ C ∧ w ≠ 0} L / 4) :=
  birkhoffContractionRatio_le (Real.tanh_nonneg (div_nonneg (projDiam_nonneg C' _ L) (by norm_num)))
    fun x hx y hy ↦ hilbertDist_map_le_tanh_projDiam hC hC' hpart hbdd (hS x hx y hy)

end TwoConeBirkhoff

end PointedCone

namespace ContinuousMap

section TopologicalSpace

/-- The pointed cone $C_+(Z) = \{f \in C(Z, \mathbb{R}) \mid \forall z,\; 0 \le f(z)\}$. -/
def nonnegCone (Z : Type*) [TopologicalSpace Z] : PointedCone ℝ C(Z, ℝ) where
  carrier := {f : C(Z, ℝ) | ∀ z, 0 ≤ f z}
  add_mem' hf hg z := add_nonneg (hf z) (hg z)
  zero_mem' _ := le_rfl
  smul_mem' c _ hf z := mul_nonneg c.2 (hf z)

@[simp, grind =]
theorem mem_nonnegCone_iff {Z : Type*} [TopologicalSpace Z] {f : C(Z, ℝ)} :
    f ∈ nonnegCone Z ↔ ∀ z, 0 ≤ f z := Iff.rfl

@[simp, norm_cast]
theorem coe_nonnegCone (Z : Type*) [TopologicalSpace Z] :
    (nonnegCone Z : Set C(Z, ℝ)) = {f : C(Z, ℝ) | ∀ z, 0 ≤ f z} := rfl

/-- `ContinuousMap.nonnegCone Z` is salient for every topological space $Z$. -/
theorem salient_nonnegCone (Z : Type*) [TopologicalSpace Z] :
    (nonnegCone Z : ConvexCone ℝ C(Z, ℝ)).Salient := by
  intro _ hf hf0 hnf
  exact hf0 (ext fun z ↦ le_antisymm (neg_nonneg.mp (hnf z)) (hf z))

/-- `ContinuousMap.nonnegCone Z` is closed in $C(Z, \mathbb{R})$ for every topological space $Z$. -/
theorem isClosed_nonnegCone (Z : Type*) [TopologicalSpace Z] :
    IsClosed (nonnegCone Z : Set C(Z, ℝ)) := by
  have heq : (nonnegCone Z : Set C(Z, ℝ)) = ⋂ z : Z, (fun f : C(Z, ℝ) ↦ f z) ⁻¹' Ici 0 := by
    ext f; simp
  exact heq ▸ isClosed_iInter fun z ↦ isClosed_Ici.preimage (continuous_eval_const z)

/-- The set $C_{++}(Z) = \{f \in C(Z, \mathbb{R}) \mid \forall z,\; 0 < f(z)\}$ of strictly positive
continuous functions on $Z$. -/
def posPartSet (Z : Type*) [TopologicalSpace Z] : Set C(Z, ℝ) := {f : C(Z, ℝ) | ∀ z, 0 < f z}

theorem posPartSet_def (Z : Type*) [TopologicalSpace Z] :
    posPartSet Z = {f : C(Z, ℝ) | ∀ z, 0 < f z} := rfl

@[simp, grind =]
theorem mem_posPartSet_iff {Z : Type*} [TopologicalSpace Z] {f : C(Z, ℝ)} :
    f ∈ posPartSet Z ↔ ∀ z, 0 < f z := Iff.rfl

/-- Every strictly positive continuous function belongs to `ContinuousMap.nonnegCone Z`. -/
theorem posPartSet_subset_nonnegCone (Z : Type*) [TopologicalSpace Z] :
    posPartSet Z ⊆ (nonnegCone Z : Set C(Z, ℝ)) := fun _ hf z ↦ (hf z).le

/-- The constant function $1$ belongs to `ContinuousMap.posPartSet Z`. -/
theorem one_mem_posPartSet (Z : Type*) [TopologicalSpace Z] : (1 : C(Z, ℝ)) ∈ posPartSet Z :=
  fun _ ↦ zero_lt_one

/-- `ContinuousMap.posPartSet Z` is convex in $C(Z, \mathbb{R})$. -/
theorem convex_posPartSet (Z : Type*) [TopologicalSpace Z] : Convex ℝ (posPartSet Z) := by
  refine convex_iff_forall_pos.mpr fun _ hf _ hg _ _ ha hb _ z ↦ ?_
  exact add_pos (mul_pos ha (hf z)) (mul_pos hb (hg z))

section PosOps

variable {Z : Type*} [TopologicalSpace Z]

/-- `ContinuousMap.posPartSet Z` is closed under addition. -/
theorem add_mem_posPartSet {f g : C(Z, ℝ)} (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) :
    f + g ∈ posPartSet Z := fun z ↦ add_pos (hf z) (hg z)

/-- `ContinuousMap.posPartSet Z` is closed under multiplication by strictly positive scalars. -/
theorem smul_mem_posPartSet {c : ℝ} (hc : 0 < c) {f : C(Z, ℝ)} (hf : f ∈ posPartSet Z) :
    c • f ∈ posPartSet Z := fun z ↦ mul_pos hc (hf z)

/-- `ContinuousMap.posPartSet Z` is closed under pointwise multiplication. -/
theorem mul_mem_posPartSet {f g : C(Z, ℝ)} (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) :
    f * g ∈ posPartSet Z := fun z ↦ mul_pos (hf z) (hg z)

/-- On a nonempty space $Z$, every element of `ContinuousMap.posPartSet Z` is nonzero. -/
theorem ne_zero_of_mem_posPartSet [Nonempty Z] {f : C(Z, ℝ)} (hf : f ∈ posPartSet Z) : f ≠ 0 := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›; intro h0; exact (hf z₀).ne' (by simp [h0])

/-- Pointwise reciprocal $z \mapsto (f(z))^{-1}$ of $f \in C_{++}(Z)$. -/
noncomputable def posInv (f : C(Z, ℝ)) (hf : f ∈ posPartSet Z) : C(Z, ℝ) :=
  ⟨fun z ↦ (f z)⁻¹, f.continuous.inv₀ fun z ↦ (hf z).ne'⟩

theorem posInv_def (f : C(Z, ℝ)) (hf : f ∈ posPartSet Z) :
    posInv f hf = ⟨fun z ↦ (f z)⁻¹, f.continuous.inv₀ fun z ↦ (hf z).ne'⟩ := rfl

@[simp, grind =]
theorem posInv_apply (f : C(Z, ℝ)) (hf : f ∈ posPartSet Z) (z : Z) : posInv f hf z = (f z)⁻¹ := rfl

/-- Pointwise inversion maps `ContinuousMap.posPartSet Z` into itself. -/
theorem posInv_mem_posPartSet {f : C(Z, ℝ)} (hf : f ∈ posPartSet Z) :
    posInv f hf ∈ posPartSet Z := fun z ↦ inv_pos.mpr (hf z)

/-- Pointwise quotient $z \mapsto f(z) / g(z)$ by $g \in C_{++}(Z)$. -/
noncomputable def posDiv (f g : C(Z, ℝ)) (hg : g ∈ posPartSet Z) : C(Z, ℝ) :=
  ⟨fun z ↦ f z / g z, f.continuous.div g.continuous fun z ↦ (hg z).ne'⟩

theorem posDiv_def (f g : C(Z, ℝ)) (hg : g ∈ posPartSet Z) :
    posDiv f g hg = ⟨fun z ↦ f z / g z, f.continuous.div g.continuous fun z ↦ (hg z).ne'⟩ := rfl

@[simp, grind =]
theorem posDiv_apply (f g : C(Z, ℝ)) (hg : g ∈ posPartSet Z) (z : Z) :
    posDiv f g hg z = f z / g z := rfl

/-- Quotients of strictly positive continuous functions belong to `posPartSet Z`. -/
theorem posDiv_mem_posPartSet {f g : C(Z, ℝ)} (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) :
    posDiv f g hg ∈ posPartSet Z := fun z ↦ div_pos (hf z) (hg z)

@[simp]
theorem posDiv_one_right (f : C(Z, ℝ)) : posDiv f 1 (one_mem_posPartSet Z) = f := by ext z; simp

@[simp]
theorem posDiv_one_left (g : C(Z, ℝ)) (hg : g ∈ posPartSet Z) : posDiv 1 g hg = posInv g hg := by
  ext z; simp

/-- Pointwise logarithm $z \mapsto \log(f(z))$ of $f \in C_{++}(Z)$. -/
noncomputable def posLog (f : C(Z, ℝ)) (hf : f ∈ posPartSet Z) : C(Z, ℝ) :=
  ⟨fun z ↦ Real.log (f z), f.continuous.log fun z ↦ (hf z).ne'⟩

theorem posLog_def (f : C(Z, ℝ)) (hf : f ∈ posPartSet Z) :
    posLog f hf = ⟨fun z ↦ Real.log (f z), f.continuous.log fun z ↦ (hf z).ne'⟩ := rfl

@[simp, grind =]
theorem posLog_apply (f : C(Z, ℝ)) (hf : f ∈ posPartSet Z) (z : Z) :
    posLog f hf z = Real.log (f z) := rfl

/-- Pointwise exponential $z \mapsto \exp(\varphi(z))$ of $\varphi \in C(Z, \mathbb{R})$. -/
noncomputable def posExp (φ : C(Z, ℝ)) : C(Z, ℝ) :=
  ⟨fun z ↦ Real.exp (φ z), Real.continuous_exp.comp φ.continuous⟩

theorem posExp_def (φ : C(Z, ℝ)) :
    posExp φ = ⟨fun z ↦ Real.exp (φ z), Real.continuous_exp.comp φ.continuous⟩ := rfl

@[simp, grind =]
theorem posExp_apply (φ : C(Z, ℝ)) (z : Z) : posExp φ z = Real.exp (φ z) := rfl

/-- `posExp φ` belongs to `ContinuousMap.posPartSet Z` for every $\varphi \in C(Z, \mathbb{R})$. -/
theorem posExp_mem_posPartSet (φ : C(Z, ℝ)) : posExp φ ∈ posPartSet Z :=
  fun z ↦ Real.exp_pos (φ z)

@[simp]
theorem posExp_posLog (f : C(Z, ℝ)) (hf : f ∈ posPartSet Z) : posExp (posLog f hf) = f := by
  ext z; simp [Real.exp_log (hf z)]

@[simp]
theorem posLog_posExp (φ : C(Z, ℝ)) : posLog (posExp φ) (posExp_mem_posPartSet φ) = φ := by
  ext z; simp

end PosOps

/-- External tensor product $(f \boxtimes g)(x, y) = f(x) g(y)$ in $C(X \times Y, \mathbb{R})$. -/
def mulProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, ℝ)) (g : C(Y, ℝ)) : C(X × Y, ℝ) :=
  ⟨fun p ↦ f p.1 * g p.2, (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩

theorem mulProd_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, ℝ)) (g : C(Y, ℝ)) :
    mulProd f g = ⟨fun p ↦ f p.1 * g p.2,
      (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩ := rfl

@[simp, grind =]
theorem mulProd_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, ℝ)) (g : C(Y, ℝ)) (p : X × Y) : mulProd f g p = f p.1 * g p.2 := rfl

/-- External tensor products preserve strict positivity. -/
theorem mulProd_mem_posPartSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} (hf : f ∈ posPartSet X) (hg : g ∈ posPartSet Y) :
    mulProd f g ∈ posPartSet (X × Y) := fun p ↦ mul_pos (hf p.1) (hg p.2)

end TopologicalSpace

section CompactSpace

/-- On compact $Z$, any two functions in `posPartSet Z` lie in the same part of `nonnegCone Z`. -/
theorem samePart_nonnegCone_of_mem_posPartSet {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {f g : C(Z, ℝ)} (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) :
    PaperLib.PointedCone.SamePart (nonnegCone Z) f g := by
  rw [PaperLib.PointedCone.samePart_iff (nonnegCone Z) f g]
  refine ⟨posPartSet_subset_nonnegCone Z hf, posPartSet_subset_nonnegCone Z hg,
    ‖posDiv f g hg‖ + 1, ‖posDiv g f hf‖ + 1,
    add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,
    add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hle := ((posDiv g f hf).apply_le_norm z).trans (le_add_of_nonneg_right zero_le_one)
    simpa [sub_nonneg] using (div_le_iff₀ (hf z)).mp hle
  · have hle := ((posDiv f g hg).apply_le_norm z).trans (le_add_of_nonneg_right zero_le_one)
    simpa [sub_nonneg] using (div_le_iff₀ (hg z)).mp hle

/-- On compact $Z$, $f$ lies in the same part of `nonnegCone Z` as $1$ iff $f \in C_{++}(Z)$. -/
@[simp]
theorem samePart_nonnegCone_one_right_iff {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {f : C(Z, ℝ)} : PaperLib.PointedCone.SamePart (nonnegCone Z) f 1 ↔ f ∈ posPartSet Z := by
  refine ⟨fun h z ↦ ?_, fun hf ↦ samePart_nonnegCone_of_mem_posPartSet hf (one_mem_posPartSet Z)⟩
  obtain ⟨_, _, _, b, _, hb, hbf, _⟩ := (PaperLib.PointedCone.samePart_iff (nonnegCone Z) f 1).mp h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le (by simpa [sub_nonneg] using hbf z)) hb.le

/-- On compact $Z$, `posPartSet Z` is the exact Birkhoff–Thompson part of $1$ in `nonnegCone Z`. -/
theorem setOf_samePart_nonnegCone_one_eq_posPartSet (Z : Type*)
    [TopologicalSpace Z] [CompactSpace Z] :
    {f : C(Z, ℝ) | PaperLib.PointedCone.SamePart (nonnegCone Z) f 1} = posPartSet Z :=
  Set.ext fun _ ↦ samePart_nonnegCone_one_right_iff

end CompactSpace

section CompactNonempty

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]

/-- Every $f \in C_{++}(Z)$ on compact nonempty $Z$ is bounded below by some $m > 0$. -/
theorem exists_pos_le_of_mem_posPartSet {f : C(Z, ℝ)} (hf : f ∈ posPartSet Z) :
    ∃ m > 0, ∀ z, m ≤ f z := by
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
  exact ⟨f z₀, hf z₀, fun z ↦ hz₀ (mem_univ z)⟩

private lemma exists_eq_norm_of_mem_nonnegCone {f : C(Z, ℝ)} (hf : f ∈ nonnegCone Z) :
    ∃ z₀ : Z, f z₀ = ‖f‖ := by
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
  refine ⟨z₀, le_antisymm (f.apply_le_norm z₀) ((f.norm_le (hf z₀)).mpr fun z ↦ ?_)⟩
  rw [Real.norm_of_nonneg (hf z)]; exact hz₀ (mem_univ z)

private lemma norm_eq_sSup_range_of_mem_nonnegCone {f : C(Z, ℝ)} (hf : f ∈ nonnegCone Z) :
    ‖f‖ = sSup (Set.range f) := by
  obtain ⟨z₀, hz₀⟩ := exists_eq_norm_of_mem_nonnegCone hf
  exact le_antisymm (hz₀ ▸ le_csSup (isCompact_range f.continuous).bddAbove (mem_range_self z₀))
    (csSup_le (range_nonempty f) (by rintro _ ⟨z, rfl⟩; exact f.apply_le_norm z))

/-- Every $f \in C_{++}(Z)$ on compact nonempty $Z$ has strictly positive supremum norm. -/
theorem norm_pos_of_mem_posPartSet {f : C(Z, ℝ)} (hf : f ∈ posPartSet Z) : 0 < ‖f‖ := by
  obtain ⟨z₀, hz₀⟩ := exists_eq_norm_of_mem_nonnegCone (posPartSet_subset_nonnegCone Z hf)
  exact hz₀ ▸ hf z₀

private lemma sInf_range_and_norm_posInv {f : C(Z, ℝ)} (hf : f ∈ posPartSet Z) :
    (∃ z₀ : Z, sInf (Set.range f) = f z₀) ∧ ‖posInv f hf‖ = (sInf (Set.range f))⁻¹ := by
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
  have hsInf : sInf (Set.range f) = f z₀ :=
    le_antisymm (csInf_le (isCompact_range f.continuous).bddBelow (mem_range_self z₀))
      (le_csInf (range_nonempty f) (by rintro _ ⟨z, rfl⟩; exact hz₀ (mem_univ z)))
  refine ⟨⟨z₀, hsInf⟩, hsInf.symm ▸ le_antisymm ?_ (by simpa using (posInv f hf).apply_le_norm z₀)⟩
  refine ((posInv f hf).norm_le (inv_pos.mpr (hf z₀)).le).mpr fun z ↦ ?_
  rw [posInv_apply, Real.norm_of_nonneg (inv_pos.mpr (hf z)).le]
  exact inv_anti₀ (hf z₀) (hz₀ (mem_univ z))

/-- Exact evaluation $M_{C_+(Z)}(f, g) = \|f / g\|_\infty$ on $C_{++}(Z)$ for compact nonempty $Z$.
-/
theorem coneUpperGauge_nonnegCone_eq {f g : C(Z, ℝ)}
    (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) :
    (nonnegCone Z).coneUpperGauge f g = ‖posDiv f g hg‖ := by
  have hmem : ‖posDiv f g hg‖ • g - f ∈ nonnegCone Z := fun z ↦ by
    simpa [sub_nonneg] using (div_le_iff₀ (hg z)).mp ((posDiv f g hg).apply_le_norm z)
  refine le_antisymm (PointedCone.coneUpperGauge_le (norm_nonneg _) hmem) ?_
  obtain ⟨z₀, hz₀⟩ :=
    exists_eq_norm_of_mem_nonnegCone (posPartSet_subset_nonnegCone Z (posDiv_mem_posPartSet hf hg))
  refine le_csInf ⟨‖posDiv f g hg‖, norm_nonneg _, hmem⟩ fun β hβ ↦ ?_
  rw [← hz₀, posDiv_apply, div_le_iff₀ (hg z₀)]
  linarith [show 0 ≤ β * g z₀ - f z₀ from hβ.2 z₀]

/-- Exact evaluation $m_{C_+(Z)}(f, g) = \|g / f\|_\infty^{-1}$ on $C_{++}(Z)$. -/
theorem coneLowerGauge_nonnegCone_eq {f g : C(Z, ℝ)}
    (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) :
    (nonnegCone Z).coneLowerGauge f g = ‖posDiv g f hf‖⁻¹ := by
  rw [PointedCone.coneLowerGauge_eq_inv_coneUpperGauge (salient_nonnegCone Z)
    (samePart_nonnegCone_of_mem_posPartSet hf hg) (ne_zero_of_mem_posPartSet hf),
    coneUpperGauge_nonnegCone_eq hg hf]

/-- Supremum-norm formula $d_{C_+(Z)}(f, g) = \log \|f / g\|_\infty + \log \|g / f\|_\infty$. -/
theorem hilbertDist_nonnegCone_eq {f g : C(Z, ℝ)}
    (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) :
    (nonnegCone Z).hilbertDist f g = Real.log ‖posDiv f g hg‖ + Real.log ‖posDiv g f hf‖ := by
  rw [PointedCone.hilbertDist_eq_log_mul (salient_nonnegCone Z)
      (samePart_nonnegCone_of_mem_posPartSet hf hg) (ne_zero_of_mem_posPartSet hf),
    coneUpperGauge_nonnegCone_eq hf hg, coneUpperGauge_nonnegCone_eq hg hf,
    Real.log_mul (norm_pos_of_mem_posPartSet (posDiv_mem_posPartSet hf hg)).ne'
      (norm_pos_of_mem_posPartSet (posDiv_mem_posPartSet hg hf)).ne']

/-- Distance to $1$ via supremum norms:
$d_{C_+(Z)}(f, 1) = \log \|f\|_\infty + \log \|f^{-1}\|_\infty$. -/
theorem hilbertDist_nonnegCone_one_right {f : C(Z, ℝ)} (hf : f ∈ posPartSet Z) :
    (nonnegCone Z).hilbertDist f 1 = Real.log ‖f‖ + Real.log ‖posInv f hf‖ := by
  rw [hilbertDist_nonnegCone_eq hf (one_mem_posPartSet Z), posDiv_one_right, posDiv_one_left]

/-- Distance to $1$ via extrema: $d_{C_+(Z)}(f, 1) = \log(\sup_Z f) - \log(\inf_Z f)$. -/
theorem hilbertDist_nonnegCone_one_right_eq_log_sSup_sub_log_sInf {f : C(Z, ℝ)}
    (hf : f ∈ posPartSet Z) :
    (nonnegCone Z).hilbertDist f 1 =
      Real.log (sSup (Set.range f)) - Real.log (sInf (Set.range f)) := by
  rw [hilbertDist_nonnegCone_one_right hf,
    norm_eq_sSup_range_of_mem_nonnegCone (posPartSet_subset_nonnegCone Z hf),
    (sInf_range_and_norm_posInv hf).2, Real.log_inv, sub_eq_add_neg]

/-- Logarithmic oscillation formula
$d_{C_+(Z)}(f, g) = \sup_Z \log(f / g) - \inf_Z \log(f / g)$ on $C_{++}(Z)$. -/
theorem hilbertDist_nonnegCone_eq_osc_log {f g : C(Z, ℝ)}
    (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) :
    (nonnegCone Z).hilbertDist f g =
      sSup (Set.range (posLog (posDiv f g hg) (posDiv_mem_posPartSet hf hg))) -
        sInf (Set.range (posLog (posDiv f g hg) (posDiv_mem_posPartSet hf hg))) := by
  set q := posDiv f g hg; set hq := posDiv_mem_posPartSet hf hg
  have hinv_eq : posDiv g f hf = posInv q hq := by ext z; simp [q]
  obtain ⟨z_max, hz_max⟩ := exists_eq_norm_of_mem_nonnegCone (posPartSet_subset_nonnegCone Z hq)
  obtain ⟨⟨z_min, hz_min⟩, hnorm_inv⟩ := sInf_range_and_norm_posInv hq
  have hsSup : sSup (Set.range (posLog q hq)) = Real.log ‖q‖ := by
    rw [← hz_max]
    refine le_antisymm (csSup_le (range_nonempty _) ?_)
      (le_csSup (isCompact_range (posLog q hq).continuous).bddAbove ⟨z_max, posLog_apply q hq _⟩)
    rintro _ ⟨z, rfl⟩; exact Real.log_le_log (hq z) ((q.apply_le_norm z).trans_eq hz_max.symm)
  have hsInf : sInf (Set.range (posLog q hq)) = -Real.log ‖posInv q hq‖ := by
    rw [hnorm_inv, hz_min, Real.log_inv, neg_neg]
    refine le_antisymm
      (csInf_le (isCompact_range (posLog q hq).continuous).bddBelow ⟨z_min, posLog_apply q hq _⟩)
      (le_csInf (range_nonempty _) ?_)
    rintro _ ⟨z, rfl⟩
    exact Real.log_le_log (hq z_min)
      (hz_min ▸ csInf_le (isCompact_range q.continuous).bddBelow (mem_range_self z))
  rw [hilbertDist_nonnegCone_eq hf hg, hinv_eq, hsSup, hsInf, sub_neg_eq_add]

/-- Pointwise reciprocal isometry $d_{C_+(Z)}(f^{-1}, g^{-1}) = d_{C_+(Z)}(f, g)$ on $C_{++}(Z)$. -/
theorem hilbertDist_posInv {f g : C(Z, ℝ)} (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) :
    (nonnegCone Z).hilbertDist (posInv f hf) (posInv g hg) = (nonnegCone Z).hilbertDist f g := by
  have h₁ : posDiv (posInv f hf) (posInv g hg) (posInv_mem_posPartSet hg) = posDiv g f hf := by
    ext z; exact inv_div_inv (f z) (g z)
  have h₂ : posDiv (posInv g hg) (posInv f hf) (posInv_mem_posPartSet hf) = posDiv f g hg := by
    ext z; exact inv_div_inv (g z) (f z)
  rw [hilbertDist_nonnegCone_eq (posInv_mem_posPartSet hf) (posInv_mem_posPartSet hg),
    hilbertDist_nonnegCone_eq hf hg, h₁, h₂, add_comm]

/-- Pointwise-product subadditivity
$d_{C_+(Z)}(f_1 g_1, f_2 g_2) \le d_{C_+(Z)}(f_1, f_2) + d_{C_+(Z)}(g_1, g_2)$ on $C_{++}(Z)$. -/
theorem hilbertDist_mul_le {f₁ f₂ g₁ g₂ : C(Z, ℝ)}
    (hf₁ : f₁ ∈ posPartSet Z) (hf₂ : f₂ ∈ posPartSet Z)
    (hg₁ : g₁ ∈ posPartSet Z) (hg₂ : g₂ ∈ posPartSet Z) :
    (nonnegCone Z).hilbertDist (f₁ * g₁) (f₂ * g₂) ≤
      (nonnegCone Z).hilbertDist f₁ f₂ + (nonnegCone Z).hilbertDist g₁ g₂ := by
  have hstep : ∀ {a₁ a₂ b₁ b₂ : C(Z, ℝ)} (ha₁ : a₁ ∈ posPartSet Z) (ha₂ : a₂ ∈ posPartSet Z)
      (hb₁ : b₁ ∈ posPartSet Z) (hb₂ : b₂ ∈ posPartSet Z),
      Real.log ‖posDiv (a₁ * b₁) (a₂ * b₂) (mul_mem_posPartSet ha₂ hb₂)‖ ≤
        Real.log ‖posDiv a₁ a₂ ha₂‖ + Real.log ‖posDiv b₁ b₂ hb₂‖ :=
    fun {a₁ a₂ b₁ b₂} ha₁ ha₂ hb₁ hb₂ ↦ by
      have hdiv : posDiv (a₁ * b₁) (a₂ * b₂) (mul_mem_posPartSet ha₂ hb₂) =
          posDiv a₁ a₂ ha₂ * posDiv b₁ b₂ hb₂ := by ext z; exact mul_div_mul_comm _ _ _ _
      rw [← Real.log_mul (norm_pos_of_mem_posPartSet (posDiv_mem_posPartSet ha₁ ha₂)).ne'
        (norm_pos_of_mem_posPartSet (posDiv_mem_posPartSet hb₁ hb₂)).ne']
      exact Real.log_le_log (norm_pos_of_mem_posPartSet (posDiv_mem_posPartSet
        (mul_mem_posPartSet ha₁ hb₁) (mul_mem_posPartSet ha₂ hb₂))) (hdiv ▸ norm_mul_le _ _)
  rw [hilbertDist_nonnegCone_eq (mul_mem_posPartSet hf₁ hg₁) (mul_mem_posPartSet hf₂ hg₂),
    hilbertDist_nonnegCone_eq hf₁ hf₂, hilbertDist_nonnegCone_eq hg₁ hg₂]
  linarith [hstep hf₁ hf₂ hg₁ hg₂, hstep hf₂ hf₁ hg₂ hg₁]

/-- Left common-multiplier invariance $d_{C_+(Z)}(h f, h g) = d_{C_+(Z)}(f, g)$ on $C_{++}(Z)$. -/
theorem hilbertDist_mul_left {h f g : C(Z, ℝ)}
    (hh : h ∈ posPartSet Z) (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) :
    (nonnegCone Z).hilbertDist (h * f) (h * g) = (nonnegCone Z).hilbertDist f g := by
  have h₁ : posDiv (h * f) (h * g) (mul_mem_posPartSet hh hg) = posDiv f g hg := by
    ext z; exact mul_div_mul_left (f z) (g z) (hh z).ne'
  have h₂ : posDiv (h * g) (h * f) (mul_mem_posPartSet hh hf) = posDiv g f hf := by
    ext z; exact mul_div_mul_left (g z) (f z) (hh z).ne'
  rw [hilbertDist_nonnegCone_eq (mul_mem_posPartSet hh hf) (mul_mem_posPartSet hh hg),
    hilbertDist_nonnegCone_eq hf hg, h₁, h₂]

/-- Right common-multiplier invariance $d_{C_+(Z)}(f h, g h) = d_{C_+(Z)}(f, g)$ on $C_{++}(Z)$. -/
theorem hilbertDist_mul_right {f g h : C(Z, ℝ)}
    (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) (hh : h ∈ posPartSet Z) :
    (nonnegCone Z).hilbertDist (f * h) (g * h) = (nonnegCone Z).hilbertDist f g := by
  rw [mul_comm f h, mul_comm g h]; exact hilbertDist_mul_left hh hf hg

end CompactNonempty

section PointwiseLogBoundAndProducts

/-- Pointwise logarithmic ratio oscillation bound on compact $Z$:
$|\log(f(z) / g(z)) - \log(f(z_0) / g(z_0))| \le d_{C_+(Z)}(f, g)$. -/
theorem abs_log_div_sub_log_div_le_hilbertDist {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {f g : C(Z, ℝ)} (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) (z z₀ : Z) :
    |Real.log (f z / g z) - Real.log (f z₀ / g z₀)| ≤ (nonnegCone Z).hilbertDist f g := by
  have : Nonempty Z := ⟨z⟩
  set φ := posLog (posDiv f g hg) (posDiv_mem_posPartSet hf hg)
  have hbddA : BddAbove (Set.range φ) := (isCompact_range φ.continuous).bddAbove
  have hbddB : BddBelow (Set.range φ) := (isCompact_range φ.continuous).bddBelow
  have hz_hi : Real.log (f z / g z) ≤ sSup (Set.range φ) := le_csSup hbddA ⟨z, by simp [φ]⟩
  have hz_lo : sInf (Set.range φ) ≤ Real.log (f z / g z) := csInf_le hbddB ⟨z, by simp [φ]⟩
  have hz₀_hi : Real.log (f z₀ / g z₀) ≤ sSup (Set.range φ) := le_csSup hbddA ⟨z₀, by simp [φ]⟩
  have hz₀_lo : sInf (Set.range φ) ≤ Real.log (f z₀ / g z₀) := csInf_le hbddB ⟨z₀, by simp [φ]⟩
  rw [hilbertDist_nonnegCone_eq_osc_log hf hg, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Pointwise logarithmic ratio bound relative to $z_0 \in Z$:
$|\log(f(z) / g(z))| \le |\log(f(z_0) / g(z_0))| + d_{C_+(Z)}(f, g)$. -/
theorem abs_log_div_le_abs_log_div_add_hilbertDist {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] {f g : C(Z, ℝ)} (hf : f ∈ posPartSet Z) (hg : g ∈ posPartSet Z) (z z₀ : Z) :
    |Real.log (f z / g z)| ≤ |Real.log (f z₀ / g z₀)| + (nonnegCone Z).hilbertDist f g := by
  calc |Real.log (f z / g z)|
      = |Real.log (f z₀ / g z₀) + (Real.log (f z / g z) - Real.log (f z₀ / g z₀))| := by ring_nf
    _ ≤ |Real.log (f z₀ / g z₀)| + |Real.log (f z / g z) - Real.log (f z₀ / g z₀)| := abs_add_le _ _
    _ ≤ |Real.log (f z₀ / g z₀)| + (nonnegCone Z).hilbertDist f g :=
          add_le_add_right (abs_log_div_sub_log_div_le_hilbertDist hf hg z z₀) _

/-- Exact supremum-norm multiplicativity $\|f \boxtimes g\|_\infty = \|f\|_\infty \|g\|_\infty$ on
compact nonempty spaces. -/
@[simp]
theorem norm_mulProd {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y] (f : C(X, ℝ)) (g : C(Y, ℝ)) :
    ‖mulProd f g‖ = ‖f‖ * ‖g‖ := by
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (continuous_norm.comp f.continuous).continuousOn
  obtain ⟨y₀, _, hy₀⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (continuous_norm.comp g.continuous).continuousOn
  have hfx₀ : ‖f x₀‖ = ‖f‖ :=
    le_antisymm (f.norm_coe_le_norm x₀) ((f.norm_le (norm_nonneg _)).mpr fun x ↦ hx₀ (mem_univ x))
  have hgy₀ : ‖g y₀‖ = ‖g‖ :=
    le_antisymm (g.norm_coe_le_norm y₀) ((g.norm_le (norm_nonneg _)).mpr fun y ↦ hy₀ (mem_univ y))
  refine le_antisymm
    (((mulProd f g).norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg g))).mpr fun p ↦ ?_) ?_
  · rw [mulProd_apply, norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm p.1) (g.norm_coe_le_norm p.2)
      (norm_nonneg _) (norm_nonneg _)
  · calc ‖f‖ * ‖g‖ = ‖mulProd f g (x₀, y₀)‖ := by rw [mulProd_apply, norm_mul, hfx₀, hgy₀]
      _ ≤ ‖mulProd f g‖ := (mulProd f g).norm_coe_le_norm (x₀, y₀)

/-- **Tensor-product exact additivity** of Hilbert's projective metric on compact nonempty spaces:
$d_{C_+(X \times Y)}(f_1 \boxtimes g_1, f_2 \boxtimes g_2) = d_{C_+(X)}(f_1, f_2) +
d_{C_+(Y)}(g_1, g_2)$. -/
theorem hilbertDist_mulProd {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {f₁ f₂ : C(X, ℝ)} {g₁ g₂ : C(Y, ℝ)}
    (hf₁ : f₁ ∈ posPartSet X) (hf₂ : f₂ ∈ posPartSet X)
    (hg₁ : g₁ ∈ posPartSet Y) (hg₂ : g₂ ∈ posPartSet Y) :
    (nonnegCone (X × Y)).hilbertDist (mulProd f₁ g₁) (mulProd f₂ g₂) =
      (nonnegCone X).hilbertDist f₁ f₂ + (nonnegCone Y).hilbertDist g₁ g₂ := by
  have hdiv : ∀ {a₁ a₂ : C(X, ℝ)} {b₁ b₂ : C(Y, ℝ)} (ha₁ : a₁ ∈ posPartSet X)
      (ha₂ : a₂ ∈ posPartSet X) (hb₁ : b₁ ∈ posPartSet Y) (hb₂ : b₂ ∈ posPartSet Y),
      Real.log ‖posDiv (mulProd a₁ b₁) (mulProd a₂ b₂) (mulProd_mem_posPartSet ha₂ hb₂)‖ =
        Real.log ‖posDiv a₁ a₂ ha₂‖ + Real.log ‖posDiv b₁ b₂ hb₂‖ :=
    fun {a₁ a₂ b₁ b₂} ha₁ ha₂ hb₁ hb₂ ↦ by
      have heq : posDiv (mulProd a₁ b₁) (mulProd a₂ b₂) (mulProd_mem_posPartSet ha₂ hb₂) =
          mulProd (posDiv a₁ a₂ ha₂) (posDiv b₁ b₂ hb₂) := by ext p; exact mul_div_mul_comm _ _ _ _
      rw [heq, norm_mulProd, Real.log_mul
        (norm_pos_of_mem_posPartSet (posDiv_mem_posPartSet ha₁ ha₂)).ne'
        (norm_pos_of_mem_posPartSet (posDiv_mem_posPartSet hb₁ hb₂)).ne']
  rw [hilbertDist_nonnegCone_eq (mulProd_mem_posPartSet hf₁ hg₁) (mulProd_mem_posPartSet hf₂ hg₂),
    hilbertDist_nonnegCone_eq hf₁ hf₂, hilbertDist_nonnegCone_eq hg₁ hg₂,
    hdiv hf₁ hf₂ hg₁ hg₂, hdiv hf₂ hf₁ hg₂ hg₁]; ring

end PointwiseLogBoundAndProducts

section BoolWitnesses

/-- Concrete positive witness function on $\mathrm{Bool}$ sending `true` to $e$ and `false` to $1$.
-/
noncomputable def boolExpStep : C(Bool, ℝ) :=
  ⟨fun b ↦ if b then Real.exp 1 else 1, continuous_of_discreteTopology⟩

theorem boolExpStep_def :
    boolExpStep = ⟨fun b ↦ if b then Real.exp 1 else 1, continuous_of_discreteTopology⟩ := rfl

@[simp, grind =]
theorem boolExpStep_apply (b : Bool) : boolExpStep b = if b then Real.exp 1 else 1 := rfl

/-- `ContinuousMap.boolExpStep` belongs to `ContinuousMap.posPartSet Bool`. -/
theorem boolExpStep_mem_posPartSet : boolExpStep ∈ posPartSet Bool := by
  intro b; cases b <;> simp [Real.exp_pos 1]

/-- Concrete positive-distance witness on $C(\mathrm{Bool}, \mathbb{R})$:
$d_{C_+(\mathrm{Bool})}(\mathrm{boolExpStep}, 1) = 1$. -/
theorem hilbertDist_boolExpStep_one : (nonnegCone Bool).hilbertDist boolExpStep 1 = 1 := by
  have hnorm : ‖boolExpStep‖ = Real.exp 1 := by
    refine le_antisymm ((boolExpStep.norm_le (Real.exp_pos 1).le).mpr fun b ↦ ?_)
      (by simpa using boolExpStep.apply_le_norm true)
    cases b
    · simp
    · simp [Real.norm_of_nonneg (Real.exp_pos 1).le]
  have hnorm_inv : ‖posInv boolExpStep boolExpStep_mem_posPartSet‖ = 1 := by
    refine le_antisymm
      (((posInv boolExpStep boolExpStep_mem_posPartSet).norm_le zero_le_one).mpr fun b ↦ ?_)
      (by simpa using (posInv boolExpStep boolExpStep_mem_posPartSet).apply_le_norm false)
    cases b
    · simp
    · simpa [Real.norm_of_nonneg (inv_pos.mpr (Real.exp_pos 1)).le] using
        inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
  rw [hilbertDist_nonnegCone_one_right boolExpStep_mem_posPartSet, hnorm, hnorm_inv,
    Real.log_exp, Real.log_one, add_zero]

/-- Concrete boundary function on $\mathrm{Bool}$ sending `true` to $1$ and `false` to $0$. -/
def boolIndicatorTrue : C(Bool, ℝ) :=
  ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩

theorem boolIndicatorTrue_def :
    boolIndicatorTrue = ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩ := rfl

@[simp, grind =]
theorem boolIndicatorTrue_apply (b : Bool) : boolIndicatorTrue b = if b then 1 else 0 := rfl

/-- Concrete boundary separation witness on $C(\mathrm{Bool}, \mathbb{R})$: `boolIndicatorTrue` is a
nonzero element of `nonnegCone Bool` outside `posPartSet Bool` and not in
`PaperLib.PointedCone.SamePart` with `1`. -/
theorem boolIndicatorTrue_mem_nonnegCone_not_samePart_one :
    boolIndicatorTrue ∈ nonnegCone Bool ∧ boolIndicatorTrue ≠ 0 ∧
      boolIndicatorTrue ∉ posPartSet Bool ∧
        ¬ PaperLib.PointedCone.SamePart (nonnegCone Bool) boolIndicatorTrue 1 := by
  have hnot_pos : boolIndicatorTrue ∉ posPartSet Bool := fun h ↦ by simpa using h false
  refine ⟨fun b ↦ by cases b <;> norm_num, fun h0 ↦ ?_, hnot_pos, ?_⟩
  · have htrue : boolIndicatorTrue true = 0 := by simp [h0]
    simp at htrue
  · rwa [samePart_nonnegCone_one_right_iff]

end BoolWitnesses

end ContinuousMap
