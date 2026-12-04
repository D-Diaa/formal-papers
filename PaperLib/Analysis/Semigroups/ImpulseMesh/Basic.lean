module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.SuccPred.Nat
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.Semigroups.Identity

/-!
# Impulse Time Meshes, Ordered Operator Products, and Piecewise Continuous Spaces

Foundational structures and lemmas for impulsive evolution equations on a compact time interval
`[0, b]` (`b > 0`) with finitely many prescribed impulse times
`0 = t₀ < t₁ < ... < t_p < t_{p+1} = b`, proved unconditionally under standard Lean axioms:

1. **Impulse time meshes** (`ImpulsiveEvolution.ImpulseMesh`): strictly increasing finite
   partitions `0 = t₀ < t₁ < ... < t_p < t_{p+1} = b`, canonical half-open subinterval indexing
   `ImpulseMesh.subintervalIdx`, and canonical zero-impulse / single-impulse constructors.
2. **Ordered products of bounded linear operators** (`ImpulsiveEvolution.descOpProd`,
   `ImpulsiveEvolution.ascOpProd`): descending (`T_b ∘ ... ∘ T_a`) and ascending
   (`T_a ∘ ... ∘ T_b`) operator compositions with left/right recursion identities, Hilbert-space
   adjoint duality (`adjoint_descOpProd`, `adjoint_ascOpProd`), and operator-norm bounds
   (`norm_descOpProd_le`, `norm_ascOpProd_le`).
3. **Piecewise continuous Banach space `PC([0, b], H)`** (`ImpulsiveEvolution.PiecewiseCont`):
   the product Banach space `∀ k : Fin (mesh.p + 1), C(Icc (t_k) (t_{k+1}), H)` equipped with the
   supremum norm, pointwise evaluation `PiecewiseCont.eval` (continuous on `[0, t₁]` and
   left-continuous on each `(t_k, t_{k+1}]`), right-hand limits `PiecewiseCont.rightLim` at
   interior impulse points, linearity and uniform norm bounds, a.e. strong measurability, and
   Bochner integrability on `(0, b]`.
4. **Linear impulsive jump and single-step transition operators**
   (`ImpulsiveEvolution.impulseJumpOp`, `ImpulsiveEvolution.impulseStepOp`): the jump operators
   `I + B_j` and semigroup step transitions `(I + B_j) S(t_j - t_{j-1})` for a strongly continuous
   semigroup `S` on `H`.
5. **Non-vacuity and discontinuity witness**
   (`ImpulsiveEvolution.exists_impulseMesh_single_jump_witness`): explicit single-impulse mesh on
   `[0, 2]` with a piecewise continuous trajectory exhibiting a genuine jump discontinuity
   `ξ(1⁺) ≠ ξ(1)` and a nontrivial impulsive transition operator.

## Main declarations

* `ImpulsiveEvolution.ImpulseMesh`, `ImpulsiveEvolution.ImpulseMesh.subintervalIdx`,
  `ImpulsiveEvolution.ImpulseMesh.subintervalIdx_spec`,
  `ImpulsiveEvolution.ImpulseMesh.subintervalIdx_eq_of_zero`,
  `ImpulsiveEvolution.ImpulseMesh.subintervalIdx_eq_of_Ioc`.
* `ImpulsiveEvolution.descOpProd`, `ImpulsiveEvolution.ascOpProd`,
  `ImpulsiveEvolution.adjoint_descOpProd`, `ImpulsiveEvolution.adjoint_ascOpProd`,
  `ImpulsiveEvolution.norm_descOpProd_le`, `ImpulsiveEvolution.norm_ascOpProd_le`.
* `ImpulsiveEvolution.PiecewiseCont`, `ImpulsiveEvolution.PiecewiseCont.eval`,
  `ImpulsiveEvolution.PiecewiseCont.rightLim`, `ImpulsiveEvolution.PiecewiseCont.norm_eval_le`,
  `ImpulsiveEvolution.PiecewiseCont.aestronglyMeasurable_eval`,
  `ImpulsiveEvolution.PiecewiseCont.integrableOn_eval`.
* `ImpulsiveEvolution.impulseJumpOp`, `ImpulsiveEvolution.impulseStepOp`,
  `ImpulsiveEvolution.norm_impulseJumpOp_le`, `ImpulsiveEvolution.norm_impulseStepOp_le`.
* `ImpulsiveEvolution.exists_impulseMesh_single_jump_witness`.
-/

public section

noncomputable section

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace NNReal Topology

namespace ImpulsiveEvolution

/-! ### Impulse time mesh -/

/-- A strictly increasing partition $0 = t_0 < t_1 < \dots < t_p < t_{p+1} = b$ of $[0, b]$
into $p + 1$ subintervals $[t_k, t_{k+1}]$ ($k = 0, \dots, p$). -/
@[ext]
structure ImpulseMesh (b : ℝ) where
  /-- Number of interior impulse times $t_1, \dots, t_p$. -/
  p : ℕ
  /-- Positivity of the terminal time $b$. -/
  hb : 0 < b
  /-- Strictly increasing grid points $t_0, t_1, \dots, t_{p+1}$. -/
  t : Fin (p + 2) → ℝ
  /-- Left endpoint $t_0 = 0$. -/
  t_zero : t ⟨0, Nat.zero_lt_succ _⟩ = 0
  /-- Right endpoint $t_{p+1} = b$. -/
  t_last : t ⟨p + 1, Nat.lt_succ_self _⟩ = b
  /-- Strict monotonicity $t_0 < t_1 < \dots < t_{p+1}$. -/
  strictMono : StrictMono t

namespace ImpulseMesh

variable {b : ℝ} (mesh : ImpulseMesh b)

/-- The trivial impulse mesh on $[0, b]$ with $p = 0$ interior impulse points. -/
def trivial {b : ℝ} (hb : 0 < b) : ImpulseMesh b where
  p := 0
  hb := hb
  t i := if i.val = 0 then 0 else b
  t_zero := rfl
  t_last := rfl
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact hb
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)

/-- A single-impulse mesh $0 < t_1 < b$ on $[0, b]$ with $p = 1$ interior impulse point. -/
def single {b t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁b : t₁ < b) : ImpulseMesh b where
  p := 1
  hb := ht₁0.trans ht₁b
  t i :=
    match i.val with
    | 0 => 0
    | 1 => t₁
    | _ => b
  t_zero := rfl
  t_last := rfl
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact ht₁0
    · exact ht₁0.trans ht₁b
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
    · exact ht₁b
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)

/-- The trivial mesh has $0$ interior impulse points. -/
@[simp]
theorem trivial_p {b : ℝ} (hb : 0 < b) : (trivial hb).p = 0 := by rfl

/-- Grid point evaluation for the trivial impulse mesh on $[0, b]$. -/
theorem trivial_t {b : ℝ} (hb : 0 < b) (i : Fin ((trivial hb).p + 2)) :
    (trivial hb).t i = if i.val = 0 then 0 else b := by rfl

/-- A single-impulse mesh has $1$ interior impulse point. -/
@[simp]
theorem single_p {b t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁b : t₁ < b) : (single ht₁0 ht₁b).p = 1 := by rfl

/-- Grid point evaluation for a single-impulse mesh $0 < t_1 < b$. -/
theorem single_t {b t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁b : t₁ < b)
    (i : Fin ((single ht₁0 ht₁b).p + 2)) :
    (single ht₁0 ht₁b).t i =
      match i.val with
      | 0 => 0
      | 1 => t₁
      | _ => b := by rfl

/-- The unique interior impulse point of `ImpulseMesh.single ht₁0 ht₁b` equals $t_1$. -/
@[simp]
theorem single_t_one {b t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁b : t₁ < b) :
    (single ht₁0 ht₁b).t 1 = t₁ := by rfl

/-- The left endpoint of the $0$-th subinterval is $0$. -/
theorem t_castSucc_zero :
    mesh.t (⟨0, Nat.zero_lt_succ _⟩ : Fin (mesh.p + 1)).castSucc = 0 :=
  mesh.t_zero

/-- The right endpoint of the $p$-th subinterval is $b$. -/
theorem t_succ_last :
    mesh.t (⟨mesh.p, Nat.lt_succ_self _⟩ : Fin (mesh.p + 1)).succ = b :=
  mesh.t_last

/-- Nonnegativity of every mesh point $t_i \ge 0$. -/
theorem t_nonneg (i : Fin (mesh.p + 2)) : 0 ≤ mesh.t i := by
  have h0 : mesh.t ⟨0, Nat.zero_lt_succ _⟩ ≤ mesh.t i :=
    mesh.strictMono.monotone (Nat.zero_le _)
  linarith [mesh.t_zero]

/-- Upper bound $t_i \le b$ for every mesh point. -/
theorem t_le_b (i : Fin (mesh.p + 2)) : mesh.t i ≤ b := by
  have h1 : mesh.t i ≤ mesh.t ⟨mesh.p + 1, Nat.lt_succ_self _⟩ :=
    mesh.strictMono.monotone (Nat.le_of_lt_succ i.isLt)
  linarith [mesh.t_last]

/-- Strict positivity of each subinterval length $t_{k+1} - t_k > 0$. -/
theorem t_lt_succ (k : Fin (mesh.p + 1)) : mesh.t k.castSucc < mesh.t k.succ :=
  mesh.strictMono (Fin.castSucc_lt_succ (i := k))

/-- Nonnegativity of each subinterval length $t_k \le t_{k+1}$. -/
theorem t_le_succ (k : Fin (mesh.p + 1)) : mesh.t k.castSucc ≤ mesh.t k.succ :=
  (mesh.t_lt_succ k).le

/-- Subinterval length bound $t_{k+1} - t_k \le b$. -/
theorem sub_t_le_b (k : Fin (mesh.p + 1)) : mesh.t k.succ - mesh.t k.castSucc ≤ b := by
  linarith [mesh.t_le_b k.succ, mesh.t_nonneg k.castSucc]

/-- Every $s \in [0, b]$ lies in at least one closed mesh subinterval $[t_k, t_{k+1}]$. -/
theorem exists_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hsb : s ≤ b) :
    ∃ k : Fin (mesh.p + 1), s ∈ Icc (mesh.t k.castSucc) (mesh.t k.succ) := by
  suffices h : ∀ (n : ℕ) (hn : n ≤ mesh.p + 1),
      s ≤ mesh.t ⟨n, Nat.lt_succ_of_le hn⟩ →
      ∃ k : Fin (mesh.p + 1), s ∈ Icc (mesh.t k.castSucc) (mesh.t k.succ) from
    h (mesh.p + 1) le_rfl (by linarith [mesh.t_last])
  intro n
  induction n with
  | zero =>
    intro _ hs_le
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, ?_⟩
    · linarith [mesh.t_castSucc_zero]
    · exact hs_le.trans (mesh.t_le_succ ⟨0, Nat.zero_lt_succ _⟩)
  | succ m ih =>
    intro hm hs_le
    let idxM : Fin (mesh.p + 2) := ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
    by_cases hsm : s ≤ mesh.t idxM
    · exact ih (Nat.le_of_succ_le hm) hsm
    · push Not at hsm
      refine ⟨⟨m, Nat.succ_le_iff.mp hm⟩, hsm.le, hs_le⟩

/-- Unique subinterval index $k \in \{0, \dots, p\}$ assigning $s \in [0, b]$ to $[0, t_1]$ when
$s \le t_1$ and to $(t_k, t_{k+1}]$ when $s > t_1$. -/
def subintervalIdx (s : ℝ) : Fin (mesh.p + 1) :=
  if hs : ∃ k : Fin (mesh.p + 1),
      (k.val = 0 ∧ s ≤ mesh.t k.succ) ∨
        (0 < k.val ∧ mesh.t k.castSucc < s ∧ s ≤ mesh.t k.succ)
  then Classical.choose hs
  else ⟨0, Nat.zero_lt_succ _⟩

/-- Definitional unfolding of `ImpulseMesh.subintervalIdx`. -/
theorem subintervalIdx_def (s : ℝ) :
    mesh.subintervalIdx s =
      if hs : ∃ k : Fin (mesh.p + 1),
          (k.val = 0 ∧ s ≤ mesh.t k.succ) ∨
            (0 < k.val ∧ mesh.t k.castSucc < s ∧ s ≤ mesh.t k.succ)
      then Classical.choose hs
      else ⟨0, Nat.zero_lt_succ _⟩ := by rfl

/-- Specification of `subintervalIdx` for every $s \in [0, b]$. -/
theorem subintervalIdx_spec {s : ℝ} (hs0 : 0 ≤ s) (hsb : s ≤ b) :
    let k := mesh.subintervalIdx s
    s ∈ Icc (mesh.t k.castSucc) (mesh.t k.succ) ∧
      ((k.val = 0 ∧ s ≤ mesh.t k.succ) ∨
        (0 < k.val ∧ mesh.t k.castSucc < s ∧ s ≤ mesh.t k.succ)) := by
  have hex : ∃ k : Fin (mesh.p + 1),
      (k.val = 0 ∧ s ≤ mesh.t k.succ) ∨
        (0 < k.val ∧ mesh.t k.castSucc < s ∧ s ≤ mesh.t k.succ) := by
    by_cases hs1 : s ≤ mesh.t (⟨0, Nat.zero_lt_succ _⟩ : Fin (mesh.p + 1)).succ
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, Or.inl ⟨rfl, hs1⟩⟩
    · push Not at hs1
      obtain ⟨k, hk0, hkb⟩ := mesh.exists_mem_Icc hs0 hsb
      have hk_pos : 0 < k.val := by
        by_contra h0
        have hk_eq : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
        subst hk_eq
        linarith
      by_cases hstrict : mesh.t k.castSucc < s
      · exact ⟨k, Or.inr ⟨hk_pos, hstrict, hkb⟩⟩
      · have heq : s = mesh.t k.castSucc := le_antisymm (not_lt.mp hstrict) hk0
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        let k' : Fin (mesh.p + 1) := ⟨m, by omega⟩
        have hsucc : k'.succ = k.castSucc := Fin.ext (by simp [k', hm])
        have hlt' : mesh.t k'.castSucc < s := by
          rw [heq, ← hsucc]
          exact mesh.t_lt_succ k'
        by_cases hm0 : m = 0
        · exact ⟨k', Or.inl ⟨hm0, by rw [hsucc, heq]⟩⟩
        · exact ⟨k', Or.inr ⟨Nat.pos_of_ne_zero hm0, hlt', by rw [hsucc, heq]⟩⟩
  have hch := Classical.choose_spec hex
  have hidx : mesh.subintervalIdx s = Classical.choose hex := dite_eq_left hex
  rw [hidx]
  rcases hch with ⟨hk0, hle⟩ | ⟨hkpos, hgt, hle⟩
  · have hk_eq : Classical.choose hex = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
    have ht0 : mesh.t (Classical.choose hex).castSucc = 0 := by
      rw [hk_eq]
      exact mesh.t_castSucc_zero
    exact ⟨⟨by linarith, hle⟩, Or.inl ⟨hk0, hle⟩⟩
  · exact ⟨⟨hgt.le, hle⟩, Or.inr ⟨hkpos, hgt, hle⟩⟩

/-- Uniqueness of the half-open subinterval index on $[0, t_1]$. -/
theorem subintervalIdx_eq_of_zero {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ mesh.t (⟨0, Nat.zero_lt_succ _⟩ : Fin (mesh.p + 1)).succ) :
    mesh.subintervalIdx s = ⟨0, Nat.zero_lt_succ _⟩ := by
  have hsb : s ≤ b := hs1.trans (mesh.t_le_b _)
  have hsp := (mesh.subintervalIdx_spec hs0 hsb).2
  rcases hsp with ⟨hk0, _⟩ | ⟨hkpos, hgt, _⟩
  · exact Fin.ext hk0
  · exfalso
    have hle : mesh.t (⟨0, Nat.zero_lt_succ _⟩ : Fin (mesh.p + 1)).succ ≤
        mesh.t (mesh.subintervalIdx s).castSucc :=
      mesh.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hkpos))
    linarith

/-- Uniqueness of the half-open subinterval index on $(t_k, t_{k+1}]$ for $k \ge 1$. -/
theorem subintervalIdx_eq_of_Ioc {k : Fin (mesh.p + 1)} (hk : 0 < k.val) {s : ℝ}
    (hgt : mesh.t k.castSucc < s) (hle : s ≤ mesh.t k.succ) :
    mesh.subintervalIdx s = k := by
  have hs0 : 0 ≤ s := (mesh.t_nonneg k.castSucc).trans hgt.le
  have hsb : s ≤ b := hle.trans (mesh.t_le_b k.succ)
  have hsp := (mesh.subintervalIdx_spec hs0 hsb).2
  rcases hsp with ⟨hm0, hmle⟩ | ⟨_, hmgt, hmle⟩
  · exfalso
    have hm_eq : mesh.subintervalIdx s = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hm0
    have hle' : mesh.t (mesh.subintervalIdx s).succ ≤ mesh.t k.castSucc := by
      rw [hm_eq]
      exact mesh.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hk))
    linarith
  · apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have hle' : mesh.t (mesh.subintervalIdx s).succ ≤ mesh.t k.castSucc :=
        mesh.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
      linarith
    · have hle' : mesh.t k.succ ≤ mesh.t (mesh.subintervalIdx s).castSucc :=
        mesh.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt'))
      linarith

end ImpulseMesh

/-! ### Ordered products of bounded linear operators -/

section OrderedProducts

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Descending ordered operator product
$\prod_{j=b}^{a} T_j = T_b \circ T_{b-1} \circ \dots \circ T_a$
for $1 \le a \le b$ (empty product $\mathrm{id}$ when $b < a$). -/
def descOpProd (T : ℕ → (H →L[ℝ] H)) : ℕ → ℕ → (H →L[ℝ] H)
  | _, 0 => ContinuousLinearMap.id ℝ H
  | a, k + 1 =>
    if a ≤ k + 1 then (T (k + 1)).comp (descOpProd T a k) else ContinuousLinearMap.id ℝ H

/-- Ascending ordered operator product
$\prod_{j=a}^{b} T_j = T_a \circ T_{a+1} \circ \dots \circ T_b$
for $1 \le a \le b$ (empty product $\mathrm{id}$ when $b < a$). -/
def ascOpProd (T : ℕ → (H →L[ℝ] H)) : ℕ → ℕ → (H →L[ℝ] H)
  | _, 0 => ContinuousLinearMap.id ℝ H
  | a, k + 1 =>
    if a ≤ k + 1 then (ascOpProd T a k).comp (T (k + 1)) else ContinuousLinearMap.id ℝ H

/-- Base case $b = 0$ for a descending ordered product. -/
@[simp]
theorem descOpProd_zero (T : ℕ → (H →L[ℝ] H)) (a : ℕ) :
    descOpProd T a 0 = ContinuousLinearMap.id ℝ H := by rfl

/-- Base case $b = 0$ for an ascending ordered product. -/
@[simp]
theorem ascOpProd_zero (T : ℕ → (H →L[ℝ] H)) (a : ℕ) :
    ascOpProd T a 0 = ContinuousLinearMap.id ℝ H := by rfl

/-- Empty descending product when $b < a$. -/
theorem descOpProd_of_gt (T : ℕ → (H →L[ℝ] H)) {a b : ℕ} (hab : b < a) :
    descOpProd T a b = ContinuousLinearMap.id ℝ H := by
  cases b with
  | zero => rfl
  | succ k => simp [descOpProd, not_le.mpr hab]

/-- Empty ascending product when $b < a$. -/
theorem ascOpProd_of_gt (T : ℕ → (H →L[ℝ] H)) {a b : ℕ} (hab : b < a) :
    ascOpProd T a b = ContinuousLinearMap.id ℝ H := by
  cases b with
  | zero => rfl
  | succ k => simp [ascOpProd, not_le.mpr hab]

/-- Right-step recurrence for a descending ordered product. -/
theorem descOpProd_succ_right (T : ℕ → (H →L[ℝ] H)) {a k : ℕ} (hak : a ≤ k + 1) :
    descOpProd T a (k + 1) = (T (k + 1)).comp (descOpProd T a k) := by
  simp [descOpProd, hak]

/-- Right-step recurrence for an ascending ordered product. -/
theorem ascOpProd_succ_right (T : ℕ → (H →L[ℝ] H)) {a k : ℕ} (hak : a ≤ k + 1) :
    ascOpProd T a (k + 1) = (ascOpProd T a k).comp (T (k + 1)) := by
  simp [ascOpProd, hak]

/-- Singleton descending product for $a \ge 1$. -/
theorem descOpProd_self (T : ℕ → (H →L[ℝ] H)) {a : ℕ} (ha : 1 ≤ a) :
    descOpProd T a a = T a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ha)
  rw [descOpProd_succ_right T le_rfl, descOpProd_of_gt T (Nat.lt_succ_self k),
    ContinuousLinearMap.comp_id]

/-- Singleton ascending product for $a \ge 1$. -/
theorem ascOpProd_self (T : ℕ → (H →L[ℝ] H)) {a : ℕ} (ha : 1 ≤ a) :
    ascOpProd T a a = T a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ha)
  rw [ascOpProd_succ_right T le_rfl, ascOpProd_of_gt T (Nat.lt_succ_self k),
    ContinuousLinearMap.id_comp]

/-- Left-step recurrence for a descending ordered product ($1 \le a \le b$). -/
theorem descOpProd_succ_left (T : ℕ → (H →L[ℝ] H)) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    descOpProd T a b = (descOpProd T (a + 1) b).comp (T a) := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [descOpProd_self T ha, descOpProd_of_gt T (Nat.lt_succ_self _),
        ContinuousLinearMap.id_comp]
    · have hak : a ≤ k := Nat.lt_succ_iff.mp hlt
      rw [descOpProd_succ_right T hab, ih hak, descOpProd_succ_right T (by omega),
        ContinuousLinearMap.comp_assoc]

/-- Left-step recurrence for an ascending ordered product ($1 \le a \le b$). -/
theorem ascOpProd_succ_left (T : ℕ → (H →L[ℝ] H)) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ascOpProd T a b = (T a).comp (ascOpProd T (a + 1) b) := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [ascOpProd_self T ha, ascOpProd_of_gt T (Nat.lt_succ_self _),
        ContinuousLinearMap.comp_id]
    · have hak : a ≤ k := Nat.lt_succ_iff.mp hlt
      rw [ascOpProd_succ_right T hab, ih hak, ascOpProd_succ_right T (by omega),
        ContinuousLinearMap.comp_assoc]

/-- Adjoint of a descending product equals the ascending product of adjoints. -/
@[simp]
theorem adjoint_descOpProd {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] (T : ℕ → (H' →L[ℝ] H')) (a b : ℕ) :
    adjoint (descOpProd T a b) = ascOpProd (fun j ↦ adjoint (T j)) a b := by
  induction b with
  | zero => simp [descOpProd, ascOpProd, ContinuousLinearMap.adjoint_id]
  | succ k ih =>
    by_cases hak : a ≤ k + 1
    · simp only [descOpProd, ascOpProd, hak, ↓reduceIte, ContinuousLinearMap.adjoint_comp, ih]
    · simp [descOpProd, ascOpProd, hak, ContinuousLinearMap.adjoint_id]

/-- Adjoint of an ascending product equals the descending product of adjoints. -/
@[simp]
theorem adjoint_ascOpProd {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] (T : ℕ → (H' →L[ℝ] H')) (a b : ℕ) :
    adjoint (ascOpProd T a b) = descOpProd (fun j ↦ adjoint (T j)) a b := by
  induction b with
  | zero => simp [descOpProd, ascOpProd, ContinuousLinearMap.adjoint_id]
  | succ k ih =>
    by_cases hak : a ≤ k + 1
    · simp only [descOpProd, ascOpProd, hak, ↓reduceIte, ContinuousLinearMap.adjoint_comp, ih]
    · simp [descOpProd, ascOpProd, hak, ContinuousLinearMap.adjoint_id]

/-- Operator norm bound for a descending product ($1 \le a$) when each factor has norm $\le R$. -/
theorem norm_descOpProd_le (T : ℕ → (H →L[ℝ] H)) {R : ℝ} (hR : 0 ≤ R) {a b : ℕ} (ha : 1 ≤ a)
    (hT : ∀ j, a ≤ j → j ≤ b → ‖T j‖ ≤ R) :
    ‖descOpProd T a b‖ ≤ R ^ (b + 1 - a) := by
  induction b with
  | zero =>
    rw [descOpProd_of_gt T (by omega)]
    have hsub : 0 + 1 - a = 0 := by omega
    rw [hsub, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    by_cases hak : a ≤ k + 1
    · rw [descOpProd_succ_right T hak]
      have hpow : k + 1 + 1 - a = (k + 1 - a) + 1 := by omega
      rw [hpow, pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hT (k + 1) hak le_rfl)
          (ih fun j hj1 hj2 ↦ hT j hj1 (Nat.le_succ_of_le hj2))
          (norm_nonneg _) hR)
    · rw [descOpProd_of_gt T (not_le.mp hak)]
      have hsub : k + 1 + 1 - a = 0 := by omega
      rw [hsub, pow_zero]
      exact ContinuousLinearMap.norm_id_le

/-- Operator norm bound for an ascending product ($1 \le a$) when each factor has norm $\le R$. -/
theorem norm_ascOpProd_le (T : ℕ → (H →L[ℝ] H)) {R : ℝ} (hR : 0 ≤ R) {a b : ℕ} (ha : 1 ≤ a)
    (hT : ∀ j, a ≤ j → j ≤ b → ‖T j‖ ≤ R) :
    ‖ascOpProd T a b‖ ≤ R ^ (b + 1 - a) := by
  induction b with
  | zero =>
    rw [ascOpProd_of_gt T (by omega)]
    have hsub : 0 + 1 - a = 0 := by omega
    rw [hsub, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    by_cases hak : a ≤ k + 1
    · rw [ascOpProd_succ_right T hak]
      have hpow : k + 1 + 1 - a = (k + 1 - a) + 1 := by omega
      rw [hpow, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (ih fun j hj1 hj2 ↦ hT j hj1 (Nat.le_succ_of_le hj2))
          (hT (k + 1) hak le_rfl) (norm_nonneg _) (pow_nonneg hR _))
    · rw [ascOpProd_of_gt T (not_le.mp hak)]
      have hsub : k + 1 + 1 - a = 0 := by omega
      rw [hsub, pow_zero]
      exact ContinuousLinearMap.norm_id_le

end OrderedProducts

/-! ### Piecewise continuous functions on an impulse mesh -/

/-- The Banach space $PC([0, b], H)$ of piecewise continuous functions on $[0, b]$ with jump
points $t_1, \dots, t_p$, represented as $(p + 1)$-tuples of continuous functions on the closed
subintervals $[t_k, t_{k+1}]$ ($k = 0, \dots, p$) equipped with the supremum norm. -/
abbrev PiecewiseCont {b : ℝ} (mesh : ImpulseMesh b) (H : Type*) [TopologicalSpace H] :=
  ∀ k : Fin (mesh.p + 1), C(Icc (mesh.t k.castSucc) (mesh.t k.succ), H)

namespace PiecewiseCont

section Eval

variable {b : ℝ} {mesh : ImpulseMesh b} {H : Type*} [NormedAddCommGroup H]

/-- Pointwise evaluation $\xi(s) \in H$ for $s \in [0, b]$, continuous on $[0, t_1]$ and
left-continuous on each $(t_k, t_{k+1}]$ ($k \ge 1$). -/
def eval (ξ : PiecewiseCont mesh H) (s : ℝ) : H :=
  let k := mesh.subintervalIdx s
  if hs : s ∈ Icc (mesh.t k.castSucc) (mesh.t k.succ) then
    ξ k ⟨s, hs⟩
  else
    0

/-- Definitional unfolding of `PiecewiseCont.eval`. -/
theorem eval_def (ξ : PiecewiseCont mesh H) (s : ℝ) :
    eval ξ s =
      let k := mesh.subintervalIdx s
      if hs : s ∈ Icc (mesh.t k.castSucc) (mesh.t k.succ) then ξ k ⟨s, hs⟩ else 0 := by rfl

/-- Right-hand limit $\xi(t_{k+1}^+) \in H$ at the $k$-th interior impulse point $t_{k+1}$
($k = 0, \dots, p-1$). -/
def rightLim (ξ : PiecewiseCont mesh H) (k : Fin mesh.p) : H :=
  ξ ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩
    ⟨mesh.t (⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩ : Fin (mesh.p + 1)).castSucc,
      left_mem_Icc.mpr (mesh.t_le_succ _)⟩

/-- Definitional unfolding of `PiecewiseCont.rightLim`. -/
theorem rightLim_def (ξ : PiecewiseCont mesh H) (k : Fin mesh.p) :
    rightLim ξ k =
      ξ ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩
        ⟨mesh.t (⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩ : Fin (mesh.p + 1)).castSucc,
          left_mem_Icc.mpr (mesh.t_le_succ _)⟩ := by rfl

/-- Evaluation on the initial closed subinterval $[0, t_1]$. -/
theorem eval_eq_zero_piece (ξ : PiecewiseCont mesh H) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ mesh.t (⟨0, Nat.zero_lt_succ _⟩ : Fin (mesh.p + 1)).succ) :
    eval ξ s = ξ ⟨0, Nat.zero_lt_succ _⟩
      ⟨s, ⟨by linarith [mesh.t_castSucc_zero], hs1⟩⟩ := by
  have hk := mesh.subintervalIdx_eq_of_zero hs0 hs1
  dsimp only [eval]
  generalize mesh.subintervalIdx s = k at hk ⊢
  subst hk
  exact dite_eq_left ⟨by linarith [mesh.t_castSucc_zero], hs1⟩

/-- Evaluation at the left endpoint $s = 0$. -/
theorem eval_zero (ξ : PiecewiseCont mesh H) :
    eval ξ 0 = ξ ⟨0, Nat.zero_lt_succ _⟩
      ⟨0, ⟨by linarith [mesh.t_castSucc_zero],
        by linarith [mesh.t_castSucc_zero, mesh.t_le_succ ⟨0, Nat.zero_lt_succ _⟩]⟩⟩ :=
  eval_eq_zero_piece ξ le_rfl
    (by linarith [mesh.t_castSucc_zero, mesh.t_le_succ ⟨0, Nat.zero_lt_succ _⟩])

/-- Evaluation at the right endpoint $s = b$. -/
theorem eval_b (ξ : PiecewiseCont mesh H) :
    eval ξ b = ξ ⟨mesh.p, Nat.lt_succ_self _⟩
      ⟨b, ⟨by linarith [mesh.t_succ_last, mesh.t_le_succ ⟨mesh.p, Nat.lt_succ_self _⟩],
        by linarith [mesh.t_succ_last]⟩⟩ := by
  by_cases hp : mesh.p = 0
  · have hb1 : b = mesh.t (⟨0, Nat.zero_lt_succ _⟩ : Fin (mesh.p + 1)).succ := by
      have hlast := mesh.t_last
      have hidx : (⟨mesh.p + 1, Nat.lt_succ_self _⟩ : Fin (mesh.p + 2)) =
          (⟨0, Nat.zero_lt_succ _⟩ : Fin (mesh.p + 1)).succ := Fin.ext (by simp [hp])
      rw [hidx] at hlast
      exact hlast.symm
    have hres := eval_eq_zero_piece ξ mesh.hb.le hb1.le
    refine hres.trans ?_
    have hk_eq : (⟨0, Nat.zero_lt_succ _⟩ : Fin (mesh.p + 1)) =
        ⟨mesh.p, Nat.lt_succ_self _⟩ := Fin.ext (by simp [hp])
    let f : Fin (mesh.p + 1) → H := fun k ↦
      if h : b ∈ Icc (mesh.t k.castSucc) (mesh.t k.succ) then ξ k ⟨b, h⟩ else 0
    have hf0 : f ⟨0, Nat.zero_lt_succ _⟩ =
        ξ ⟨0, Nat.zero_lt_succ _⟩ ⟨b, ⟨by linarith [mesh.t_castSucc_zero, mesh.hb], hb1.le⟩⟩ :=
      dite_eq_left _
    have hfp : f ⟨mesh.p, Nat.lt_succ_self _⟩ =
        ξ ⟨mesh.p, Nat.lt_succ_self _⟩
          ⟨b, ⟨by linarith [mesh.t_succ_last, mesh.t_le_succ ⟨mesh.p, Nat.lt_succ_self _⟩],
            by linarith [mesh.t_succ_last]⟩⟩ :=
      dite_eq_left _
    rw [← hf0, ← hfp, hk_eq]
  · have hp_pos : 0 < mesh.p := Nat.pos_of_ne_zero hp
    let kLast : Fin (mesh.p + 1) := ⟨mesh.p, Nat.lt_succ_self _⟩
    have hgt : mesh.t kLast.castSucc < b := by
      linarith [mesh.t_lt_succ kLast, mesh.t_succ_last]
    have hle : b ≤ mesh.t kLast.succ := by
      linarith [mesh.t_succ_last]
    have hk := mesh.subintervalIdx_eq_of_Ioc hp_pos hgt hle
    dsimp only [eval]
    generalize mesh.subintervalIdx b = k at hk ⊢
    subst hk
    exact dite_eq_left ⟨hgt.le, hle⟩

/-- Evaluation on the $k$-th half-open subinterval $(t_k, t_{k+1}]$ ($k \ge 1$). -/
theorem eval_eq_piece_of_Ioc (ξ : PiecewiseCont mesh H) {k : Fin (mesh.p + 1)} (hk : 0 < k.val)
    {s : ℝ} (hgt : mesh.t k.castSucc < s) (hle : s ≤ mesh.t k.succ) :
    eval ξ s = ξ k ⟨s, ⟨hgt.le, hle⟩⟩ := by
  have hidx := mesh.subintervalIdx_eq_of_Ioc hk hgt hle
  dsimp only [eval]
  generalize mesh.subintervalIdx s = m at hidx ⊢
  subst hidx
  exact dite_eq_left ⟨hgt.le, hle⟩

/-- Evaluation of the zero piecewise continuous trajectory vanishes everywhere. -/
@[simp]
theorem eval_zero_fun (s : ℝ) : eval (0 : PiecewiseCont mesh H) s = 0 := by
  simp only [eval_def]
  split_ifs <;> rfl

/-- Additivity of pointwise evaluation. -/
@[simp]
theorem eval_add (ξ η : PiecewiseCont mesh H) (s : ℝ) :
    eval (ξ + η) s = eval ξ s + eval η s := by
  simp only [eval_def]
  split_ifs <;> simp

/-- Subtractivity of pointwise evaluation. -/
@[simp]
theorem eval_sub (ξ η : PiecewiseCont mesh H) (s : ℝ) :
    eval (ξ - η) s = eval ξ s - eval η s := by
  simp only [eval_def]
  split_ifs <;> simp

/-- Scalar homogeneity of pointwise evaluation. -/
@[simp]
theorem eval_smul [NormedSpace ℝ H] (c : ℝ) (ξ : PiecewiseCont mesh H) (s : ℝ) :
    eval (c • ξ) s = c • eval ξ s := by
  simp only [eval_def]
  split_ifs <;> simp

/-- Norm bound `‖eval ξ s‖ ≤ ‖ξ‖` for every $s \in [0, b]$. -/
theorem norm_eval_le (ξ : PiecewiseCont mesh H) {s : ℝ} (hs0 : 0 ≤ s) (hsb : s ≤ b) :
    ‖eval ξ s‖ ≤ ‖ξ‖ := by
  have hsp := (mesh.subintervalIdx_spec hs0 hsb).1
  simp only [eval, dite_eq_left hsp]
  exact (ContinuousMap.norm_coe_le_norm (ξ (mesh.subintervalIdx s)) ⟨s, hsp⟩).trans
    (norm_le_pi_norm ξ (mesh.subintervalIdx s))

/-- Continuity of `eval ξ` on the first closed subinterval $[0, t_1]$. -/
theorem continuousOn_eval_zero (ξ : PiecewiseCont mesh H) :
    ContinuousOn (eval ξ)
      (Icc 0 (mesh.t (⟨0, Nat.zero_lt_succ _⟩ : Fin (mesh.p + 1)).succ)) := by
  let k0 : Fin (mesh.p + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let g : ℝ → H := fun y ↦
    ξ k0 ⟨max (mesh.t k0.castSucc) (min y (mesh.t k0.succ)),
      ⟨le_max_left _ _, max_le (mesh.t_le_succ k0) (min_le_right _ _)⟩⟩
  have hg : Continuous g := (ξ k0).continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)
  refine hg.continuousOn.congr fun y hy ↦ (eval_eq_zero_piece ξ hy.1 hy.2).trans ?_
  dsimp only [g]
  congr 1
  have h0 : mesh.t k0.castSucc ≤ y := by linarith [mesh.t_castSucc_zero, hy.1]
  exact Subtype.ext (by dsimp only; rw [min_eq_left hy.2, max_eq_right h0])

/-- Continuity of `eval ξ` on each half-open subinterval $(t_k, t_{k+1}]$ ($k \ge 1$). -/
theorem continuousOn_eval_Ioc (ξ : PiecewiseCont mesh H) {k : Fin (mesh.p + 1)} (hk : 0 < k.val) :
    ContinuousOn (eval ξ) (Ioc (mesh.t k.castSucc) (mesh.t k.succ)) := by
  let g : ℝ → H := fun y ↦
    ξ k ⟨max (mesh.t k.castSucc) (min y (mesh.t k.succ)),
      ⟨le_max_left _ _, max_le (mesh.t_le_succ k) (min_le_right _ _)⟩⟩
  have hg : Continuous g := (ξ k).continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)
  refine hg.continuousOn.congr fun y hy ↦ (eval_eq_piece_of_Ioc ξ hk hy.1 hy.2).trans ?_
  dsimp only [g]
  congr 1
  exact Subtype.ext (by dsimp only; rw [min_eq_left hy.2, max_eq_right hy.1.le])

/-- Every `ξ : PiecewiseCont mesh H` has a.e. strongly measurable evaluation on `(0, b]`. -/
theorem aestronglyMeasurable_eval (ξ : PiecewiseCont mesh H) :
    AEStronglyMeasurable (eval ξ) (volume.restrict (Ioc 0 b)) := by
  have h_eq : EqOn (eval ξ) (fun s ↦
      ∑ k : Fin (mesh.p + 1),
        (Ioc (mesh.t k.castSucc) (mesh.t k.succ)).indicator (eval ξ) s) (Ioc 0 b) := by
    intro s hs
    have hsp := mesh.subintervalIdx_spec hs.1.le hs.2
    dsimp only
    rw [Finset.sum_eq_single (mesh.subintervalIdx s)]
    · rw [indicator_of_mem]
      rcases hsp.2 with ⟨hk0, hle⟩ | ⟨_, hgt, hle⟩
      · have hk_eq : mesh.subintervalIdx s = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        have ht0 : mesh.t (mesh.subintervalIdx s).castSucc = 0 := by
          rw [hk_eq]
          exact mesh.t_castSucc_zero
        exact ⟨by linarith [hs.1], hle⟩
      · exact ⟨hgt, hle⟩
    · intro k _ hkne
      rw [indicator_of_notMem]
      intro hmem
      by_cases hk0 : k.val = 0
      · have hk_eq : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        subst hk_eq
        exact hkne (mesh.subintervalIdx_eq_of_zero hs.1.le hmem.2).symm
      · exact hkne (mesh.subintervalIdx_eq_of_Ioc (Nat.pos_of_ne_zero hk0) hmem.1 hmem.2).symm
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hsum : AEStronglyMeasurable
      (∑ k : Fin (mesh.p + 1), (Ioc (mesh.t k.castSucc) (mesh.t k.succ)).indicator (eval ξ))
      (volume.restrict (Ioc 0 b)) := by
    refine Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦ ?_
    have hcont : ContinuousOn (eval ξ) (Ioc (mesh.t k.castSucc) (mesh.t k.succ)) := by
      by_cases hk0 : k.val = 0
      · have hk_eq : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        subst hk_eq
        exact (continuousOn_eval_zero ξ).mono fun s hs ↦
          ⟨by linarith [mesh.t_castSucc_zero, hs.1], hs.2⟩
      · exact continuousOn_eval_Ioc ξ (Nat.pos_of_ne_zero hk0)
    have hsub : Ioc (mesh.t k.castSucc) (mesh.t k.succ) ⊆ Ioc 0 b :=
      Ioc_subset_Ioc (mesh.t_nonneg k.castSucc) (mesh.t_le_b k.succ)
    have haesm := hcont.aestronglyMeasurable (μ := volume) measurableSet_Ioc
    rw [← Measure.restrict_restrict_of_subset hsub] at haesm
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr haesm
  exact hsum.congr ((ae_restrict_iff' measurableSet_Ioc).mpr
    (ae_of_all _ fun s hs ↦ by simpa only [Finset.sum_apply] using (h_eq hs).symm))

/-- Bochner integrability of `eval ξ` on `(0, b]`. -/
theorem integrableOn_eval (ξ : PiecewiseCont mesh H) :
    IntegrableOn (eval ξ) (Ioc 0 b) volume :=
  (integrableOn_const (C := ‖ξ‖) (hs := measure_Ioc_lt_top.ne)).mono'
    (aestronglyMeasurable_eval ξ)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hs ↦ norm_eval_le ξ hs.1.le hs.2)

end Eval

end PiecewiseCont

/-! ### Linear impulsive jump and single-step transition operators -/

section ImpulsiveOperators

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {b : ℝ} (mesh : ImpulseMesh b)
variable (S : StronglyContinuousSemigroup H)
variable (B : Fin mesh.p → (H →L[ℝ] H))

/-- Transition operator $I + B_j$ at the $j$-th impulse ($1 \le j \le p$), extended by $I$ out of
range. -/
def impulseJumpOp (j : ℕ) : H →L[ℝ] H :=
  if hj : 1 ≤ j ∧ j ≤ mesh.p then
    ContinuousLinearMap.id ℝ H + B ⟨j - 1, by omega⟩
  else
    ContinuousLinearMap.id ℝ H

/-- Definitional unfolding of `impulseJumpOp`. -/
theorem impulseJumpOp_def (j : ℕ) :
    impulseJumpOp mesh B j =
      if hj : 1 ≤ j ∧ j ≤ mesh.p then
        ContinuousLinearMap.id ℝ H + B ⟨j - 1, by omega⟩
      else
        ContinuousLinearMap.id ℝ H := by rfl

/-- Single-step state transition $(I + B_j) S(t_j - t_{j-1})$ ($1 \le j \le p$), extended by $I$
out of range. -/
def impulseStepOp (j : ℕ) : H →L[ℝ] H :=
  if hj : 1 ≤ j ∧ j ≤ mesh.p then
    (impulseJumpOp mesh B j).comp
      (S.realOperator (mesh.t ⟨j, by omega⟩ - mesh.t ⟨j - 1, by omega⟩))
  else
    ContinuousLinearMap.id ℝ H

/-- Definitional unfolding of `impulseStepOp`. -/
theorem impulseStepOp_def (j : ℕ) :
    impulseStepOp mesh S B j =
      if hj : 1 ≤ j ∧ j ≤ mesh.p then
        (impulseJumpOp mesh B j).comp
          (S.realOperator (mesh.t ⟨j, by omega⟩ - mesh.t ⟨j - 1, by omega⟩))
      else
        ContinuousLinearMap.id ℝ H := by rfl

/-- Out-of-range simplification for `impulseJumpOp`. -/
theorem impulseJumpOp_of_not_mem {j : ℕ} (hj : ¬ (1 ≤ j ∧ j ≤ mesh.p)) :
    impulseJumpOp mesh B j = ContinuousLinearMap.id ℝ H := by
  simp [impulseJumpOp_def, hj]

/-- Out-of-range simplification for `impulseStepOp`. -/
theorem impulseStepOp_of_not_mem {j : ℕ} (hj : ¬ (1 ≤ j ∧ j ≤ mesh.p)) :
    impulseStepOp mesh S B j = ContinuousLinearMap.id ℝ H := by
  simp [impulseStepOp_def, hj]

/-- Zero-index simplification for `impulseJumpOp`. -/
@[simp]
theorem impulseJumpOp_zero : impulseJumpOp mesh B 0 = ContinuousLinearMap.id ℝ H :=
  impulseJumpOp_of_not_mem mesh B (by omega)

/-- Zero-index simplification for `impulseStepOp`. -/
@[simp]
theorem impulseStepOp_zero : impulseStepOp mesh S B 0 = ContinuousLinearMap.id ℝ H :=
  impulseStepOp_of_not_mem mesh S B (by omega)

/-- Operator-norm bound for `impulseJumpOp` on an interior impulse index $1 \le j \le p$. -/
theorem norm_impulseJumpOp_le {j : ℕ} (hj : 1 ≤ j ∧ j ≤ mesh.p) :
    ‖impulseJumpOp mesh B j‖ ≤ 1 + ‖B ⟨j - 1, by omega⟩‖ := by
  rw [impulseJumpOp_def, dite_eq_left hj]
  have hid : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have htri := norm_add_le (ContinuousLinearMap.id ℝ H) (B ⟨j - 1, by omega⟩)
  linarith

/-- Operator-norm bound for `impulseStepOp` on an interior impulse index $1 \le j \le p$. -/
theorem norm_impulseStepOp_le {j : ℕ} (hj : 1 ≤ j ∧ j ≤ mesh.p) :
    ‖impulseStepOp mesh S B j‖ ≤
      (1 + ‖B ⟨j - 1, by omega⟩‖) *
        ‖S.realOperator (mesh.t ⟨j, by omega⟩ - mesh.t ⟨j - 1, by omega⟩)‖ := by
  rw [impulseStepOp_def, dite_eq_left hj]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_impulseJumpOp_le mesh B hj) (norm_nonneg _))

end ImpulsiveOperators

/-! ### Non-vacuity and jump-discontinuity witness -/

/-- Non-vacuity witness: on $[0, 2]$ with a single interior impulse at $t_1 = 1$, there exist a
piecewise continuous trajectory $\xi \in PC([0, 2], \mathbb{R})$, a $C_0$-semigroup $S$ on
$\mathbb{R}$, and a jump operator $B$ such that $\xi(1) = 0$, $\xi(1^+) = 1 \neq \xi(1)$, and
`impulseStepOp mesh S B 1 1 = 3`. -/
theorem exists_impulseMesh_single_jump_witness :
    ∃ (mesh : ImpulseMesh (2 : ℝ)) (hp : mesh.p = 1) (ξ : PiecewiseCont mesh ℝ)
      (S : StronglyContinuousSemigroup ℝ) (B : Fin mesh.p → (ℝ →L[ℝ] ℝ)),
      mesh.t ⟨1, by omega⟩ = 1 ∧
      PiecewiseCont.eval ξ 1 = 0 ∧
      PiecewiseCont.rightLim ξ ⟨0, by omega⟩ = 1 ∧
      impulseStepOp mesh S B 1 (1 : ℝ) = 3 := by
  let mesh : ImpulseMesh (2 : ℝ) := ImpulseMesh.single (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2)
  let ξ : PiecewiseCont mesh ℝ := fun k ↦
    if k.val = 0 then ContinuousMap.const _ (0 : ℝ) else ContinuousMap.const _ (1 : ℝ)
  let S : StronglyContinuousSemigroup ℝ := StronglyContinuousSemigroup.id ℝ
  let B : Fin mesh.p → (ℝ →L[ℝ] ℝ) := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  refine ⟨mesh, rfl, ξ, S, B, rfl, ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ mesh.t (⟨0, Nat.zero_lt_succ _⟩ : Fin (mesh.p + 1)).succ := by
      change (1 : ℝ) ≤ 1; exact le_rfl
    rw [PiecewiseCont.eval_eq_zero_piece ξ zero_le_one h1]
    rfl
  · rw [PiecewiseCont.rightLim_def]
    rfl
  · rw [impulseStepOp_def, dite_eq_left ⟨le_rfl, le_rfl⟩, impulseJumpOp_def,
      dite_eq_left ⟨le_rfl, le_rfl⟩]
    change (ContinuousLinearMap.id ℝ ℝ + B ⟨0, Nat.zero_lt_one⟩)
      (S.realOperator (mesh.t ⟨1, by omega⟩ - mesh.t ⟨0, by omega⟩) 1) = 3
    have hS : S.realOperator (mesh.t ⟨1, by omega⟩ - mesh.t ⟨0, by omega⟩) (1 : ℝ) = 1 := by
      rw [StronglyContinuousSemigroup.realOperator_def]
      exact StronglyContinuousSemigroup.id_apply_apply _ 1
    rw [hS]
    simp [B]
    norm_num

end ImpulsiveEvolution
