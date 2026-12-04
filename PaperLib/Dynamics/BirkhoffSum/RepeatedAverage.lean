module

public import PaperLib.Dynamics.BirkhoffSum.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Repeated Time Averages and Uniformly Historic Behavior

Iterated Cesàro averages (`Dynamics.repeatedCesaroAvg`), repeated Birkhoff time averages
(`Dynamics.repeatedBirkhoffAverage`) of arbitrary integer order `s : ℕ`, proportional block-visit
predicates (`Dynamics.HasProportionalBlockVisits`), trapping-escaping gap conditions
(`Dynamics.IsTrappingEscapingSeq`, `Dynamics.HasTrappingEscapingGap`), asymptotic shift
invariance, and the Repeated-Average Divergence Theorem across all orders `s ≥ 1`.

## Main declarations

- `Dynamics.repeatedCesaroAvg`, `Dynamics.repeatedCesaroAvg_zero`, `Dynamics.repeatedCesaroAvg_one`,
  `Dynamics.repeatedCesaroAvg_succ_succ`, `Dynamics.repeatedCesaroAvg_const`,
  `Dynamics.norm_repeatedCesaroAvg_le`: iterated Cesàro averages, formulas, linearity, norm bounds.
- `Dynamics.repeatedBirkhoffAverage`, `Dynamics.repeatedBirkhoffAverage_def`,
  `Dynamics.repeatedBirkhoffAverage_one`, `Function.Semiconj.repeatedBirkhoffAverage_comp`,
  `Function.IsFixedPt.repeatedBirkhoffAverage_eq`: repeated Birkhoff averages & `s = 1` match.
- `Dynamics.HasProportionalBlockVisits`, `Dynamics.IsTrappingEscapingSeq`,
  `Dynamics.HasTrappingEscapingGap`, `Dynamics.HasTrappingEscapingGap.hasProportionalBlockVisits`,
  `Dynamics.HasTrappingEscapingGap.hasProportionalBlockVisits_compl`: proportional block visits
  and trapping-escaping gaps.
- `Dynamics.tendsto_repeatedCesaroAvg_shift_iff`,
  `Dynamics.tendsto_repeatedBirkhoffAverage_apply_iff`: asymptotic shift invariance.
- `Dynamics.mem_of_hasProportionalBlockVisits_of_tendsto_repeatedCesaroAvg`,
  `Dynamics.not_tendsto_repeatedCesaroAvg_of_hasProportionalBlockVisits`,
  `Dynamics.not_tendsto_repeatedBirkhoffAverage_of_hasTrappingEscapingGap`,
  `Dynamics.mem_birkhoffIrregularSet_of_hasTrappingEscapingGap`,
  `Dynamics.exists_not_tendsto_repeatedCesaroAvg_real`,
  `Dynamics.exists_not_tendsto_repeatedBirkhoffAverage_shift_bool`,
  `Dynamics.tendsto_repeatedCesaroAvg_const_zero`,
  `Dynamics.not_hasProportionalBlockVisits_const_zero_Ici_one`: divergence & witnesses.
-/

public section

open Filter Function Set
open scoped Topology

namespace Dynamics

section RepeatedCesaroAvg
section AddCommMonoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Iterated Cesàro time averages of `u : ℕ → E`: order `0` returns `u n`, order `1` averages
`u 0, ..., u (n - 1)`, and order `s + 2` averages the order `s + 1` means over `1 ≤ k ≤ n`. -/
@[expose] noncomputable def repeatedCesaroAvg (u : ℕ → E) : ℕ → ℕ → E
  | 0, n => u n
  | 1, n => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k
  | s + 2, n => (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, repeatedCesaroAvg u (s + 1) k

/-- Order-`0` evaluation of `repeatedCesaroAvg`. -/
@[simp] theorem repeatedCesaroAvg_zero (u : ℕ → E) (n : ℕ) : repeatedCesaroAvg u 0 n = u n := rfl

/-- Order-`1` unfolding of `repeatedCesaroAvg`. -/
theorem repeatedCesaroAvg_one (u : ℕ → E) (n : ℕ) :
    repeatedCesaroAvg u 1 n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, u k := rfl

/-- Higher-order recurrence for `repeatedCesaroAvg` at order `s + 2`. -/
theorem repeatedCesaroAvg_succ_succ (u : ℕ → E) (s n : ℕ) :
    repeatedCesaroAvg u (s + 2) n =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, repeatedCesaroAvg u (s + 1) k := rfl

/-- Positive-order iterated Cesàro averages vanish at `n = 0`. -/
@[simp] theorem repeatedCesaroAvg_eval_zero (u : ℕ → E) {s : ℕ} (hs : 1 ≤ s) :
    repeatedCesaroAvg u s 0 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
  cases r with
  | zero => simp [repeatedCesaroAvg_one]
  | succ r => simp [repeatedCesaroAvg_succ_succ]

/-- Positive-order iterated Cesàro averages at `n = 1` return `u 0`. -/
@[simp] theorem repeatedCesaroAvg_eval_one (u : ℕ → E) {s : ℕ} (hs : 1 ≤ s) :
    repeatedCesaroAvg u s 1 = u 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
  induction r with
  | zero => simp [repeatedCesaroAvg_one]
  | succ r ih => simp [repeatedCesaroAvg_succ_succ, ih]

/-- For every order `s : ℕ` and `1 ≤ n`, `repeatedCesaroAvg (fun _ ↦ c) s n = c`. -/
@[simp] theorem repeatedCesaroAvg_const (c : E) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    repeatedCesaroAvg (fun _ ↦ c) s n = c := by
  rcases s with _ | s
  · rfl
  · induction s generalizing n with
    | zero =>
      rw [repeatedCesaroAvg_one, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))]
    | succ s ih =>
      rw [repeatedCesaroAvg_succ_succ, Finset.sum_congr rfl fun k hk ↦ ih (Finset.mem_Icc.mp hk).1,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℝ,
        inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Pointwise additivity of `repeatedCesaroAvg`. -/
theorem repeatedCesaroAvg_add_apply (u v : ℕ → E) (s n : ℕ) :
    repeatedCesaroAvg (fun k ↦ u k + v k) s n =
      repeatedCesaroAvg u s n + repeatedCesaroAvg v s n := by
  rcases s with _ | s
  · rfl
  · induction s generalizing n with
    | zero =>
      rw [repeatedCesaroAvg_one, repeatedCesaroAvg_one, repeatedCesaroAvg_one,
        Finset.sum_add_distrib, smul_add]
    | succ s ih =>
      rw [repeatedCesaroAvg_succ_succ, repeatedCesaroAvg_succ_succ, repeatedCesaroAvg_succ_succ,
        Finset.sum_congr rfl fun k _ ↦ ih k, Finset.sum_add_distrib, smul_add]

/-- Additivity of `repeatedCesaroAvg`. -/
@[simp] theorem repeatedCesaroAvg_add (u v : ℕ → E) (s n : ℕ) :
    repeatedCesaroAvg (u + v) s n = repeatedCesaroAvg u s n + repeatedCesaroAvg v s n :=
  repeatedCesaroAvg_add_apply u v s n

/-- Pointwise scalar homogeneity of `repeatedCesaroAvg`. -/
theorem repeatedCesaroAvg_smul_apply {S : Type*} [DistribSMul S E] [SMulCommClass ℝ S E] (c : S)
    (u : ℕ → E) (s n : ℕ) :
    repeatedCesaroAvg (fun k ↦ c • u k) s n = c • repeatedCesaroAvg u s n := by
  rcases s with _ | s
  · rfl
  · induction s generalizing n with
    | zero => rw [repeatedCesaroAvg_one, repeatedCesaroAvg_one, ← Finset.smul_sum, smul_comm]
    | succ s ih =>
      rw [repeatedCesaroAvg_succ_succ, repeatedCesaroAvg_succ_succ,
        Finset.sum_congr rfl fun k _ ↦ ih k, ← Finset.smul_sum, smul_comm]

/-- Scalar homogeneity of `repeatedCesaroAvg`. -/
@[simp] theorem repeatedCesaroAvg_smul {S : Type*} [DistribSMul S E] [SMulCommClass ℝ S E] (c : S)
    (u : ℕ → E) (s n : ℕ) : repeatedCesaroAvg (c • u) s n = c • repeatedCesaroAvg u s n :=
  repeatedCesaroAvg_smul_apply c u s n

/-- Real-linear maps commute with `repeatedCesaroAvg`. -/
theorem map_repeatedCesaroAvg {F : Type*} [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F)
    (u : ℕ → E) (s n : ℕ) : f (repeatedCesaroAvg u s n) = repeatedCesaroAvg (f ∘ u) s n := by
  rcases s with _ | s
  · rfl
  · induction s generalizing n with
    | zero => rw [repeatedCesaroAvg_one, repeatedCesaroAvg_one, map_smul, map_sum]; rfl
    | succ s ih =>
      rw [repeatedCesaroAvg_succ_succ, repeatedCesaroAvg_succ_succ, map_smul, map_sum]
      exact congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ ih k)

end AddCommMonoid

section AddCommGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation compatibility for `repeatedCesaroAvg`. -/
@[simp] theorem repeatedCesaroAvg_neg (u : ℕ → E) (s n : ℕ) :
    repeatedCesaroAvg (-u) s n = -repeatedCesaroAvg u s n := by
  simpa only [neg_one_smul] using repeatedCesaroAvg_smul (-1 : ℝ) u s n

/-- Subtraction compatibility for `repeatedCesaroAvg`. -/
@[simp] theorem repeatedCesaroAvg_sub (u v : ℕ → E) (s n : ℕ) :
    repeatedCesaroAvg (u - v) s n = repeatedCesaroAvg u s n - repeatedCesaroAvg v s n := by
  simp only [sub_eq_add_neg, repeatedCesaroAvg_add, repeatedCesaroAvg_neg]

/-- Guarded constant-shift compatibility for `repeatedCesaroAvg` when `1 ≤ n`. -/
theorem repeatedCesaroAvg_add_const (u : ℕ → E) (c : E) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    repeatedCesaroAvg (fun k ↦ u k + c) s n = repeatedCesaroAvg u s n + c := by
  rw [repeatedCesaroAvg_add_apply, repeatedCesaroAvg_const c s hn]

/-- Guarded constant-subtraction compatibility for `repeatedCesaroAvg` when `1 ≤ n`. -/
theorem repeatedCesaroAvg_sub_const (u : ℕ → E) (c : E) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    repeatedCesaroAvg (fun k ↦ u k - c) s n = repeatedCesaroAvg u s n - c := by
  simpa only [sub_eq_add_neg] using repeatedCesaroAvg_add_const u (-c) s hn

end AddCommGroup

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_inv_nat_smul_sum_le {ι : Type*} {S : Finset ι} {f : ι → E} {n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hcard : S.card = n) (hf : ∀ i ∈ S, ‖f i‖ ≤ R) :
    ‖(n : ℝ)⁻¹ • ∑ i ∈ S, f i‖ ≤ R := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hR
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i ∈ S, f i‖ ≤ (n : ℝ)⁻¹ * ∑ i ∈ S, ‖f i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ S, R :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) (inv_nonneg.mpr hn_pos.le)
      _ = R := by rw [Finset.sum_const, hcard, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

/-- Uniform norm bound for `repeatedCesaroAvg`: if `‖u n‖ ≤ R` for all `n`, then
`‖repeatedCesaroAvg u s n‖ ≤ R` for all `s, n`. -/
theorem norm_repeatedCesaroAvg_le {u : ℕ → E} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) (s n : ℕ) :
    ‖repeatedCesaroAvg u s n‖ ≤ R := by
  have hR : 0 ≤ R := (norm_nonneg (u 0)).trans (hu 0)
  rcases s with _ | s
  · exact hu n
  · induction s generalizing n with
    | zero =>
      rw [repeatedCesaroAvg_one]
      exact norm_inv_nat_smul_sum_le hR (Finset.card_range n) fun k _ ↦ hu k
    | succ s ih =>
      rw [repeatedCesaroAvg_succ_succ]
      exact norm_inv_nat_smul_sum_le hR (by rw [Nat.card_Icc, Nat.add_sub_cancel]) fun k _ ↦ ih k

end Seminormed

end RepeatedCesaroAvg

section RepeatedBirkhoffAverage

section AddCommMonoid

variable {X E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Repeated Birkhoff time average of order `s` and length `n` for an observable `φ : X → E`
along the forward orbit of `x` under `T : X → X`. -/
@[expose] noncomputable def repeatedBirkhoffAverage (T : X → X) (φ : X → E) (s n : ℕ) (x : X) : E :=
  repeatedCesaroAvg (fun k ↦ φ (T^[k] x)) s n

/-- Definitional equality for `repeatedBirkhoffAverage`. -/
theorem repeatedBirkhoffAverage_def (T : X → X) (φ : X → E) (s n : ℕ) (x : X) :
    repeatedBirkhoffAverage T φ s n x = repeatedCesaroAvg (fun k ↦ φ (T^[k] x)) s n := rfl

/-- Order-`0` evaluation of `repeatedBirkhoffAverage`. -/
@[simp] theorem repeatedBirkhoffAverage_zero (T : X → X) (φ : X → E) (n : ℕ) (x : X) :
    repeatedBirkhoffAverage T φ 0 n x = φ (T^[n] x) := rfl

/-- At order `s = 1`, `repeatedBirkhoffAverage` coincides with Mathlib's `birkhoffAverage`. -/
@[simp] theorem repeatedBirkhoffAverage_one (T : X → X) (φ : X → E) (n : ℕ) (x : X) :
    repeatedBirkhoffAverage T φ 1 n x = birkhoffAverage ℝ T φ n x := rfl

/-- Higher-order recurrence for `repeatedBirkhoffAverage` at order `s + 2`. -/
theorem repeatedBirkhoffAverage_succ_succ (T : X → X) (φ : X → E) (s n : ℕ) (x : X) :
    repeatedBirkhoffAverage T φ (s + 2) n x =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, repeatedBirkhoffAverage T φ (s + 1) k x := rfl

/-- Positive-order repeated Birkhoff averages vanish at `n = 0`. -/
@[simp] theorem repeatedBirkhoffAverage_eval_zero (T : X → X) (φ : X → E) {s : ℕ} (hs : 1 ≤ s)
    (x : X) : repeatedBirkhoffAverage T φ s 0 x = 0 :=
  repeatedCesaroAvg_eval_zero (fun k ↦ φ (T^[k] x)) hs

/-- Positive-order repeated Birkhoff averages at `n = 1` equal `φ x`. -/
@[simp] theorem repeatedBirkhoffAverage_eval_one (T : X → X) (φ : X → E) {s : ℕ} (hs : 1 ≤ s)
    (x : X) : repeatedBirkhoffAverage T φ s 1 x = φ x :=
  repeatedCesaroAvg_eval_one (fun k ↦ φ (T^[k] x)) hs

/-- For every order `s : ℕ` and `1 ≤ n`, `repeatedBirkhoffAverage T (fun _ ↦ c) s n x = c`. -/
@[simp] theorem repeatedBirkhoffAverage_const (T : X → X) (c : E) (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : X) : repeatedBirkhoffAverage T (fun _ ↦ c) s n x = c :=
  repeatedCesaroAvg_const c s hn

/-- Additivity of `repeatedBirkhoffAverage`. -/
@[simp] theorem repeatedBirkhoffAverage_add (T : X → X) (φ ψ : X → E) (s n : ℕ) (x : X) :
    repeatedBirkhoffAverage T (φ + ψ) s n x =
      repeatedBirkhoffAverage T φ s n x + repeatedBirkhoffAverage T ψ s n x :=
  repeatedCesaroAvg_add_apply (fun k ↦ φ (T^[k] x)) (fun k ↦ ψ (T^[k] x)) s n

/-- Scalar homogeneity of `repeatedBirkhoffAverage`. -/
@[simp] theorem repeatedBirkhoffAverage_smul {S : Type*} [DistribSMul S E] [SMulCommClass ℝ S E]
    (T : X → X) (c : S) (φ : X → E) (s n : ℕ) (x : X) :
    repeatedBirkhoffAverage T (c • φ) s n x = c • repeatedBirkhoffAverage T φ s n x :=
  repeatedCesaroAvg_smul_apply c (fun k ↦ φ (T^[k] x)) s n

end AddCommMonoid
end RepeatedBirkhoffAverage
end Dynamics

section FunctionExtensions
open Dynamics
variable {X E : Type*} [AddCommMonoid E] [Module ℝ E]
namespace Function

/-- Pullback of `Dynamics.repeatedBirkhoffAverage` along a semiconjugacy `π : X → Y`. -/
theorem Semiconj.repeatedBirkhoffAverage_comp_apply {Y : Type*} {π : X → Y}
    {T : X → X} {S : Y → Y} (hπ : Function.Semiconj π T S) (ψ : Y → E) (s n : ℕ) (x : X) :
    repeatedBirkhoffAverage T (ψ ∘ π) s n x = repeatedBirkhoffAverage S ψ s n (π x) := by
  simp only [repeatedBirkhoffAverage_def, Function.comp_apply, hπ.iterate_right _ x]

/-- Function-level pullback of `Dynamics.repeatedBirkhoffAverage` along a semiconjugacy `π`. -/
theorem Semiconj.repeatedBirkhoffAverage_comp {Y : Type*} {π : X → Y} {T : X → X}
    {S : Y → Y} (hπ : Function.Semiconj π T S) (ψ : Y → E) (s n : ℕ) :
    repeatedBirkhoffAverage T (ψ ∘ π) s n = repeatedBirkhoffAverage S ψ s n ∘ π :=
  funext <| hπ.repeatedBirkhoffAverage_comp_apply ψ s n

/-- At any fixed point `T x = x` and `1 ≤ n`, `Dynamics.repeatedBirkhoffAverage T φ s n x = φ x`. -/
theorem IsFixedPt.repeatedBirkhoffAverage_eq {T : X → X} {x : X}
    (hx : Function.IsFixedPt T x) (φ : X → E) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    repeatedBirkhoffAverage T φ s n x = φ x := by
  have hseq : (fun k ↦ φ (T^[k] x)) = fun _ ↦ φ x := funext fun k ↦ by rw [(hx.iterate k).eq]
  rw [repeatedBirkhoffAverage_def, hseq, repeatedCesaroAvg_const (φ x) s hn]

end Function
end FunctionExtensions

namespace Dynamics
section RepeatedBirkhoffAverage
section AddCommGroup
variable {X E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation compatibility for `repeatedBirkhoffAverage`. -/
@[simp] theorem repeatedBirkhoffAverage_neg (T : X → X) (φ : X → E) (s n : ℕ) (x : X) :
    repeatedBirkhoffAverage T (-φ) s n x = -repeatedBirkhoffAverage T φ s n x :=
  repeatedCesaroAvg_neg (fun k ↦ φ (T^[k] x)) s n

/-- Subtraction compatibility for `repeatedBirkhoffAverage`. -/
@[simp] theorem repeatedBirkhoffAverage_sub (T : X → X) (φ ψ : X → E) (s n : ℕ) (x : X) :
    repeatedBirkhoffAverage T (φ - ψ) s n x =
      repeatedBirkhoffAverage T φ s n x - repeatedBirkhoffAverage T ψ s n x :=
  repeatedCesaroAvg_sub (fun k ↦ φ (T^[k] x)) (fun k ↦ ψ (T^[k] x)) s n

/-- Guarded constant-shift compatibility for `repeatedBirkhoffAverage` when `1 ≤ n`. -/
theorem repeatedBirkhoffAverage_add_const (T : X → X) (φ : X → E) (c : E) (s : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (x : X) :
    repeatedBirkhoffAverage T (fun y ↦ φ y + c) s n x = repeatedBirkhoffAverage T φ s n x + c :=
  repeatedCesaroAvg_add_const (fun k ↦ φ (T^[k] x)) c s hn

end AddCommGroup

section Seminormed

variable {X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Orbit-wise norm bound for `repeatedBirkhoffAverage`. -/
theorem norm_repeatedBirkhoffAverage_le_of_orbit {T : X → X} {φ : X → E} {x : X} {R : ℝ}
    (hφ : ∀ k, ‖φ (T^[k] x)‖ ≤ R) (s n : ℕ) : ‖repeatedBirkhoffAverage T φ s n x‖ ≤ R :=
  norm_repeatedCesaroAvg_le hφ s n

/-- Uniform norm bound for `repeatedBirkhoffAverage` when `‖φ y‖ ≤ R` everywhere on `X`. -/
theorem norm_repeatedBirkhoffAverage_le (T : X → X) {φ : X → E} {R : ℝ} (hφ : ∀ y, ‖φ y‖ ≤ R)
    (s n : ℕ) (x : X) : ‖repeatedBirkhoffAverage T φ s n x‖ ≤ R :=
  norm_repeatedBirkhoffAverage_le_of_orbit (fun k ↦ hφ (T^[k] x)) s n

end Seminormed

end RepeatedBirkhoffAverage

section ProportionalVisitsAndGap

/-- A sequence `u : ℕ → X` has proportional block visits to `U : Set X` with ratio `c > 0` if
arbitrarily far along `ℕ` there exist blocks `Set.Ico M (M + K)` of positive length `K ≥ c * M`
on which `u` stays inside `U`. -/
@[expose] def HasProportionalBlockVisits {X : Type*} (u : ℕ → X) (U : Set X) (c : ℝ) : Prop :=
  0 < c ∧
    ∀ N : ℕ, ∃ M K : ℕ, N ≤ M ∧ 0 < K ∧ c * (M : ℝ) ≤ (K : ℝ) ∧ ∀ k ∈ Set.Ico M (M + K), u k ∈ U

/-- Definitional equality for `HasProportionalBlockVisits`. -/
theorem hasProportionalBlockVisits_def {X : Type*} (u : ℕ → X) (U : Set X) (c : ℝ) :
    HasProportionalBlockVisits u U c =
      (0 < c ∧ ∀ N : ℕ, ∃ M K : ℕ,
        N ≤ M ∧ 0 < K ∧ c * (M : ℝ) ≤ (K : ℝ) ∧ ∀ k ∈ Set.Ico M (M + K), u k ∈ U) := rfl

/-- Positivity of the proportionality constant `c` in `HasProportionalBlockVisits`. -/
theorem HasProportionalBlockVisits.pos {X : Type*} {u : ℕ → X} {U : Set X} {c : ℝ}
    (h : HasProportionalBlockVisits u U c) : 0 < c := h.1

/-- Monotonicity of `HasProportionalBlockVisits` under shrinking `c' ≤ c` and enlarging `U ⊆ V`. -/
theorem HasProportionalBlockVisits.mono {X : Type*} {u : ℕ → X} {U V : Set X} {c c' : ℝ}
    (h : HasProportionalBlockVisits u U c) (hc' : 0 < c') (hc : c' ≤ c) (hUV : U ⊆ V) :
    HasProportionalBlockVisits u V c' := by
  refine ⟨hc', fun N ↦ ?_⟩
  rcases h.2 N with ⟨M, K, hNM, hK, hcMK, hu⟩
  exact ⟨M, K, hNM, hK, (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg M)).trans hcMK,
    fun k hk ↦ hUV (hu k hk)⟩

/-- Image transfer of `HasProportionalBlockVisits` along `f : X → Y` sending `U` into `V`. -/
theorem HasProportionalBlockVisits.comp {X Y : Type*} {u : ℕ → X} {U : Set X} {V : Set Y}
    {f : X → Y} {c : ℝ} (h : HasProportionalBlockVisits u U c) (hf : Set.MapsTo f U V) :
    HasProportionalBlockVisits (f ∘ u) V c := by
  refine ⟨h.1, fun N ↦ ?_⟩
  rcases h.2 N with ⟨M, K, hNM, hK, hcMK, hu⟩
  exact ⟨M, K, hNM, hK, hcMK, fun k hk ↦ hf (hu k hk)⟩

/-- Forward shifting preserves `HasProportionalBlockVisits` with the same ratio `c`. -/
theorem HasProportionalBlockVisits.shift_add {X : Type*} {u : ℕ → X} {U : Set X} {c : ℝ}
    (h : HasProportionalBlockVisits u U c) (m : ℕ) :
    HasProportionalBlockVisits (fun k ↦ u (k + m)) U c := by
  refine ⟨h.1, fun N ↦ ?_⟩
  rcases h.2 (N + m) with ⟨M, K, hNM, hK, hcMK, hu⟩
  refine ⟨M - m, K, by omega, hK, ?_, fun k hk ↦ ?_⟩
  · have hcast : ((M - m : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M m
    exact (mul_le_mul_of_nonneg_left hcast h.1.le).trans hcMK
  · rw [Set.mem_Ico] at hk; exact hu (k + m) ⟨by omega, by omega⟩

/-- A sequence `u : ℕ → X` is trapping-escaping relative to `U : Set X` with initial offset `n₀`
and positive block lengths `p, q : ℕ → ℕ` if after index `n₀` it alternates between trapping
blocks of length `p n` inside `U` and escaping blocks of length `q n` outside `U`. -/
@[expose] def IsTrappingEscapingSeq {X : Type*} (u : ℕ → X) (U : Set X) (n₀ : ℕ) (p q : ℕ → ℕ) :
    Prop :=
  (∀ k, 0 < p k ∧ 0 < q k) ∧
    ∀ n : ℕ,
      (∀ k ∈ Set.Ico (n₀ + ∑ i ∈ Finset.range n, (p i + q i))
          (n₀ + ∑ i ∈ Finset.range n, (p i + q i) + p n), u k ∈ U) ∧
      (∀ k ∈ Set.Ico (n₀ + ∑ i ∈ Finset.range n, (p i + q i) + p n)
          (n₀ + ∑ i ∈ Finset.range (n + 1), (p i + q i)), u k ∉ U)

/-- Definitional equality for `IsTrappingEscapingSeq`. -/
theorem isTrappingEscapingSeq_def {X : Type*} (u : ℕ → X) (U : Set X) (n₀ : ℕ) (p q : ℕ → ℕ) :
    IsTrappingEscapingSeq u U n₀ p q =
      ((∀ k, 0 < p k ∧ 0 < q k) ∧
        ∀ n : ℕ,
          (∀ k ∈ Set.Ico (n₀ + ∑ i ∈ Finset.range n, (p i + q i))
              (n₀ + ∑ i ∈ Finset.range n, (p i + q i) + p n), u k ∈ U) ∧
          (∀ k ∈ Set.Ico (n₀ + ∑ i ∈ Finset.range n, (p i + q i) + p n)
              (n₀ + ∑ i ∈ Finset.range (n + 1), (p i + q i)), u k ∉ U)) := rfl

/-- Trapping-escaping gap condition relative to `U : Set X` with positive asymptotic gap ratios
`lam, mu > 0`. -/
@[expose] def HasTrappingEscapingGap {X : Type*} (u : ℕ → X) (U : Set X) (lam mu : ℝ) : Prop :=
  0 < lam ∧ 0 < mu ∧
    ∃ (n₀ : ℕ) (p q : ℕ → ℕ),
      IsTrappingEscapingSeq u U n₀ p q ∧
        (∀ c < lam, ∀ᶠ n in Filter.atTop,
          c ≤ (p n : ℝ) / ((n₀ + ∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ)) ∧
        (∀ d < mu, ∀ᶠ n in Filter.atTop,
          d ≤ (q n : ℝ) / ((n₀ + ∑ i ∈ Finset.range n, (p i + q i) + p n : ℕ) : ℝ))

/-- Definitional equality for `HasTrappingEscapingGap`. -/
theorem hasTrappingEscapingGap_def {X : Type*} (u : ℕ → X) (U : Set X) (lam mu : ℝ) :
    HasTrappingEscapingGap u U lam mu =
      (0 < lam ∧ 0 < mu ∧
        ∃ (n₀ : ℕ) (p q : ℕ → ℕ),
          IsTrappingEscapingSeq u U n₀ p q ∧
            (∀ c < lam, ∀ᶠ n in Filter.atTop,
              c ≤ (p n : ℝ) / ((n₀ + ∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ)) ∧
            (∀ d < mu, ∀ᶠ n in Filter.atTop,
              d ≤ (q n : ℝ) / ((n₀ + ∑ i ∈ Finset.range n, (p i + q i) + p n : ℕ) : ℝ))) := rfl

/-- Positivity of the trapping gap ratio `lam` in `HasTrappingEscapingGap`. -/
theorem HasTrappingEscapingGap.pos_left {X : Type*} {u : ℕ → X} {U : Set X} {lam mu : ℝ}
    (h : HasTrappingEscapingGap u U lam mu) : 0 < lam := h.1

/-- Positivity of the escaping gap ratio `mu` in `HasTrappingEscapingGap`. -/
theorem HasTrappingEscapingGap.pos_right {X : Type*} {u : ℕ → X} {U : Set X} {lam mu : ℝ}
    (h : HasTrappingEscapingGap u U lam mu) : 0 < mu := h.2.1

private lemma sum_shift_block_start (n₀ : ℕ) (p q : ℕ → ℕ) (n : ℕ) :
    n₀ + p 0 + ∑ i ∈ Finset.range n, (q i + p (i + 1)) =
      n₀ + ∑ i ∈ Finset.range n, (p i + q i) + p n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← Nat.add_assoc, ih, Finset.sum_range_succ]; omega

private lemma sum_shift_block_mid (n₀ : ℕ) (p q : ℕ → ℕ) (n : ℕ) :
    n₀ + p 0 + ∑ i ∈ Finset.range n, (q i + p (i + 1)) + q n =
      n₀ + ∑ i ∈ Finset.range (n + 1), (p i + q i) := by
  rw [sum_shift_block_start, Finset.sum_range_succ]; omega

/-- Complement symmetry of `HasTrappingEscapingGap`: swapping `U` and `Uᶜ` exchanges `lam` and
`mu`. -/
theorem HasTrappingEscapingGap.compl {X : Type*} {u : ℕ → X} {U : Set X} {lam mu : ℝ}
    (h : HasTrappingEscapingGap u U lam mu) : HasTrappingEscapingGap u Uᶜ mu lam := by
  rcases h with ⟨hlam, hmu, n₀, p, q, ⟨hpq, hblocks⟩, hp_lim, hq_lim⟩
  refine ⟨hmu, hlam, n₀ + p 0, q, fun k ↦ p (k + 1), ⟨fun k ↦ ⟨(hpq k).2, (hpq (k + 1)).1⟩,
    fun n ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩, ?_, ?_⟩
  · rw [sum_shift_block_start] at hk
    have hk' : k ∈ Set.Ico (n₀ + ∑ i ∈ Finset.range n, (p i + q i) + p n)
        (n₀ + ∑ i ∈ Finset.range (n + 1), (p i + q i)) := by
      simp only [Set.mem_Ico, Finset.sum_range_succ] at hk ⊢; omega
    exact (hblocks n).2 k hk'
  · rw [sum_shift_block_mid, sum_shift_block_start] at hk
    exact Set.notMem_compl_iff.mpr ((hblocks (n + 1)).1 k hk)
  · intro d hd; filter_upwards [hq_lim d hd] with n hn
    simpa only [sum_shift_block_start] using hn
  · intro c hc; obtain ⟨N, hN⟩ := eventually_atTop.mp (hp_lim c hc)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
      simpa only [sum_shift_block_mid] using hN (n + 1) (by omega)⟩

/-- Any sequence satisfying `HasTrappingEscapingGap u U lam mu` has proportional block visits to
`U` for every ratio `0 < c < lam`. -/
theorem HasTrappingEscapingGap.hasProportionalBlockVisits {X : Type*} {u : ℕ → X} {U : Set X}
    {lam mu : ℝ} (h : HasTrappingEscapingGap u U lam mu) {c : ℝ} (hc₀ : 0 < c) (hclam : c < lam) :
    HasProportionalBlockVisits u U c := by
  rcases h with ⟨_, _, n₀, p, q, ⟨hpq, hblocks⟩, hp_lim, _⟩
  refine ⟨hc₀, fun N ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hp_lim c hclam)
  let n : ℕ := max N₁ (N + 1)
  let M : ℕ := n₀ + ∑ i ∈ Finset.range n, (p i + q i)
  have hsum_ge : n ≤ ∑ i ∈ Finset.range n, (p i + q i) := by
    calc n = ∑ _i ∈ Finset.range n, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range n, (p i + q i) :=
        Finset.sum_le_sum fun i _ ↦ by have := (hpq i).1; have := (hpq i).2; omega
  have hM_pos : 0 < M := by have : 1 ≤ n := le_trans (by omega) (le_max_right N₁ _); omega
  refine ⟨M, p n, by have := le_max_right N₁ (N + 1); omega, (hpq n).1,
    (le_div_iff₀ (Nat.cast_pos.mpr hM_pos)).mp (hN₁ n (le_max_left N₁ (N + 1))), (hblocks n).1⟩

/-- Any sequence satisfying `HasTrappingEscapingGap u U lam mu` has proportional block visits to
`Uᶜ` for every ratio `0 < d < mu`. -/
theorem HasTrappingEscapingGap.hasProportionalBlockVisits_compl {X : Type*} {u : ℕ → X}
    {U : Set X} {lam mu : ℝ} (h : HasTrappingEscapingGap u U lam mu) {d : ℝ} (hd₀ : 0 < d)
    (hdmu : d < mu) : HasProportionalBlockVisits u Uᶜ d :=
  h.compl.hasProportionalBlockVisits hd₀ hdmu

end ProportionalVisitsAndGap

section ShiftInvariance

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_cesaro_Icc_zero {d : ℕ → E} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, d k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hd ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hd (ε / 2) (half_pos hε)
  let N₁ : ℕ := max N₀ 1
  let C : ℝ := ∑ k ∈ Finset.Icc 1 (N₁ - 1), ‖d k‖
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans ((le_max_left N₁ N₂).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (N₁ - 1) ∪ Finset.Icc N₁ n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (N₁ - 1)) (Finset.Icc N₁ n) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by rw [Finset.mem_Icc] at hk1 hk2; omega
  have hsum_norm : ‖∑ k ∈ Finset.Icc 1 n, d k‖ ≤ C + (n : ℝ) * (ε / 2) := by
    rw [hsplit, Finset.sum_union hdisj]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
    calc ‖∑ k ∈ Finset.Icc N₁ n, d k‖ ≤ ∑ k ∈ Finset.Icc N₁ n, ‖d k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc N₁ n, (ε / 2) := Finset.sum_le_sum fun k hk ↦ by
        simpa [dist_zero_right] using
          (hN₀ k ((le_max_left N₀ 1).trans (Finset.mem_Icc.mp hk).1)).le
      _ = ((Finset.Icc N₁ n).card : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc N₁ n).card ≤ n))
        (half_pos hε).le
  have hC_bound : (n : ℝ)⁻¹ * C < ε / 2 := by
    rw [inv_mul_lt_iff₀ hn_pos]
    have hN₂_lt : 2 * C / ε < (n : ℝ) :=
      hN₂.trans_le (by exact_mod_cast (le_max_right N₁ N₂).trans hn)
    linarith [(div_lt_iff₀ hε).mp hN₂_lt]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc 1 n, d k‖
      ≤ (n : ℝ)⁻¹ * (C + (n : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * C + ε / 2 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    _ < ε := by linarith

private lemma tendsto_repeatedCesaroAvg_shift_sub_zero {u : ℕ → E} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R)
    {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n ↦ repeatedCesaroAvg (fun k ↦ u (k + 1)) s n - repeatedCesaroAvg u s n)
      atTop (𝓝 0) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
  induction r with
  | zero =>
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const
        (R + R))
    filter_upwards [eventually_ne_atTop 0] with n _
    have hdiff : repeatedCesaroAvg (fun k ↦ u (k + 1)) 1 n - repeatedCesaroAvg u 1 n =
        (n : ℝ)⁻¹ • (u n - u 0) := by
      rw [repeatedCesaroAvg_one, repeatedCesaroAvg_one, ← smul_sub]
      congr 1
      have h1 : ∑ k ∈ Finset.range n, u (k + 1) = (∑ k ∈ Finset.range (n + 1), u k) - u 0 := by
        rw [Finset.sum_range_succ', add_sub_cancel_right]
      rw [h1, Finset.sum_range_succ]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hu n) (hu 0)))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  | succ r ih =>
    have h_eq : (fun n : ℕ ↦ repeatedCesaroAvg (fun k ↦ u (k + 1)) (r + 2) n -
          repeatedCesaroAvg u (r + 2) n) =
        fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n,
          (repeatedCesaroAvg (fun m ↦ u (m + 1)) (r + 1) k - repeatedCesaroAvg u (r + 1) k) := by
      ext n; rw [repeatedCesaroAvg_succ_succ, repeatedCesaroAvg_succ_succ, ← smul_sub,
        Finset.sum_sub_distrib]
    rw [h_eq]; exact tendsto_cesaro_Icc_zero (ih (by omega))

/-- For any norm-bounded sequence `u : ℕ → E` and any order `s : ℕ`, the iterated Cesàro
averages of `k ↦ u (k + 1)` converge to `L` if and only if those of `u` converge to `L`. -/
theorem tendsto_repeatedCesaroAvg_shift_iff {u : ℕ → E} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R)
    (s : ℕ) (L : E) :
    Tendsto (fun n ↦ repeatedCesaroAvg (fun k ↦ u (k + 1)) s n) atTop (𝓝 L) ↔
      Tendsto (fun n ↦ repeatedCesaroAvg u s n) atTop (𝓝 L) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [repeatedCesaroAvg_zero]; exact tendsto_add_atTop_iff_nat 1
  · have hsub := tendsto_repeatedCesaroAvg_shift_sub_zero hu (Nat.pos_of_ne_zero hs)
    refine ⟨fun hshift ↦ ?_, fun horig ↦ ?_⟩
    · have : (fun n ↦ repeatedCesaroAvg u s n) = fun n ↦
          repeatedCesaroAvg (fun k ↦ u (k + 1)) s n -
            (repeatedCesaroAvg (fun k ↦ u (k + 1)) s n - repeatedCesaroAvg u s n) := by ext; abel
      rw [this]; simpa using hshift.sub hsub
    · have : (fun n ↦ repeatedCesaroAvg (fun k ↦ u (k + 1)) s n) = fun n ↦
          repeatedCesaroAvg u s n +
            (repeatedCesaroAvg (fun k ↦ u (k + 1)) s n - repeatedCesaroAvg u s n) := by ext; abel
      rw [this]; simpa using horig.add hsub

/-- Multi-step shift invariance of convergence for `repeatedCesaroAvg` of a bounded sequence. -/
theorem tendsto_repeatedCesaroAvg_shift_add_iff {u : ℕ → E} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R)
    (s m : ℕ) (L : E) :
    Tendsto (fun n ↦ repeatedCesaroAvg (fun k ↦ u (k + m)) s n) atTop (𝓝 L) ↔
      Tendsto (fun n ↦ repeatedCesaroAvg u s n) atTop (𝓝 L) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := tendsto_repeatedCesaroAvg_shift_iff (fun n ↦ hu (n + m)) s L
    have hcongr : (fun k ↦ u (k + (m + 1))) = fun k ↦ u (k + 1 + m) :=
      funext fun k ↦ by rw [add_right_comm, add_assoc]
    rw [hcongr, hstep, ih]

/-- For an observable `φ : X → E` bounded along the forward orbit of `x`, convergence of
`repeatedBirkhoffAverage T φ s n (T x)` is equivalent to convergence at `x`. -/
theorem tendsto_repeatedBirkhoffAverage_apply_iff {X : Type*} {T : X → X} {φ : X → E} {x : X}
    {R : ℝ} (hφ : ∀ k, ‖φ (T^[k] x)‖ ≤ R) (s : ℕ) (L : E) :
    Tendsto (fun n ↦ repeatedBirkhoffAverage T φ s n (T x)) atTop (𝓝 L) ↔
      Tendsto (fun n ↦ repeatedBirkhoffAverage T φ s n x) atTop (𝓝 L) := by
  have h_eq : (fun n ↦ repeatedBirkhoffAverage T φ s n (T x)) =
      fun n ↦ repeatedCesaroAvg (fun k ↦ φ (T^[k + 1] x)) s n := by
    ext n; simp only [repeatedBirkhoffAverage_def, Function.iterate_succ_apply]
  rw [h_eq]; simp_rw [repeatedBirkhoffAverage_def]; exact tendsto_repeatedCesaroAvg_shift_iff hφ s L

/-- Forward-iterate invariance of convergence for `repeatedBirkhoffAverage` when `φ` is bounded
along the forward orbit of `x`. -/
theorem tendsto_repeatedBirkhoffAverage_iterate_iff {X : Type*} {T : X → X} {φ : X → E} {x : X}
    {R : ℝ} (hφ : ∀ k, ‖φ (T^[k] x)‖ ≤ R) (s m : ℕ) (L : E) :
    Tendsto (fun n ↦ repeatedBirkhoffAverage T φ s n (T^[m] x)) atTop (𝓝 L) ↔
      Tendsto (fun n ↦ repeatedBirkhoffAverage T φ s n x) atTop (𝓝 L) := by
  have h_eq : (fun n ↦ repeatedBirkhoffAverage T φ s n (T^[m] x)) =
      fun n ↦ repeatedCesaroAvg (fun k ↦ φ (T^[k + m] x)) s n := by
    ext n; simp only [repeatedBirkhoffAverage_def, Function.iterate_add_apply]
  rw [h_eq]; simp_rw [repeatedBirkhoffAverage_def]
  exact tendsto_repeatedCesaroAvg_shift_add_iff hφ s m L

end ShiftInvariance

section DiscreteConvolutionKernel

private noncomputable def kernelB : ℕ → ℕ → ℤ → ℝ
  | 0, _, k => if k = 0 then 1 else 0
  | r + 1, h, k => (h : ℝ)⁻¹ * ∑ i ∈ Finset.range h, kernelB r h (k - (i : ℤ))

private lemma kernelB_nonneg (r h : ℕ) (k : ℤ) : 0 ≤ kernelB r h k := by
  induction r generalizing k with
  | zero => simp only [kernelB]; split_ifs <;> norm_num
  | succ r ih =>
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg h))
      (Finset.sum_nonneg fun i _ ↦ ih (k - (i : ℤ)))

private lemma kernelB_support {r h : ℕ} {k : ℤ} (hk : kernelB r h k ≠ 0) :
    0 ≤ k ∧ k ≤ (r : ℤ) * ((h : ℤ) - 1) := by
  induction r generalizing k with
  | zero =>
    simp only [kernelB, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not] at hk
    subst hk; simp
  | succ r ih =>
    have hsum : ∑ i ∈ Finset.range h, kernelB r h (k - (i : ℤ)) ≠ 0 :=
      fun h0 ↦ hk (by simp [kernelB, h0])
    obtain ⟨i, hi, hki⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    obtain ⟨hlo, hhi⟩ := ih hki
    have hi_lt : i < h := Finset.mem_range.mp hi
    have hcast : ((r + 1 : ℕ) : ℤ) * ((h : ℤ) - 1) = (r : ℤ) * ((h : ℤ) - 1) + ((h : ℤ) - 1) := by
      push_cast; ring
    omega

private lemma kernelB_eq_zero_of_notMem {r h : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (0 : ℤ) ((r : ℤ) * ((h : ℤ) - 1))) : kernelB r h k = 0 := by
  by_contra hne; exact hk (Finset.mem_Icc.mpr (kernelB_support hne))

private lemma sum_kernelB_eq_one {r h : ℕ} (hh : 0 < h) {A B : ℤ} (hA : A ≤ 0)
    (hB : (r : ℤ) * ((h : ℤ) - 1) ≤ B) : ∑ k ∈ Finset.Icc A B, kernelB r h k = 1 := by
  induction r generalizing A B with
  | zero =>
    have hmem : (0 : ℤ) ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨hA, by simpa using hB⟩
    rw [Finset.sum_eq_single (0 : ℤ) (fun k _ hk ↦ by simp [kernelB, hk])
      (fun hnot ↦ (hnot hmem).elim)]
    simp [kernelB]
  | succ r ih =>
    simp only [kernelB, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ i ∈ Finset.range h, ∑ k ∈ Finset.Icc A B, kernelB r h (k - (i : ℤ)) = 1 := by
      intro i hi
      have hbij : ∑ k ∈ Finset.Icc A B, kernelB r h (k - (i : ℤ)) =
          ∑ m ∈ Finset.Icc (A - (i : ℤ)) (B - (i : ℤ)), kernelB r h m :=
        Finset.sum_bij (fun k _ ↦ k - (i : ℤ))
          (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
          (fun _ _ _ _ ha ↦ by omega)
          (fun m hm ↦ ⟨m + (i : ℤ), Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm; omega),
            by omega⟩) (fun _ _ ↦ rfl)
      have hi_lt : i < h := Finset.mem_range.mp hi
      have hcast : ((r + 1 : ℕ) : ℤ) * ((h : ℤ) - 1) =
          (r : ℤ) * ((h : ℤ) - 1) + ((h : ℤ) - 1) := by push_cast; ring
      rw [hbij]; exact ih (by omega) (by omega)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hh.ne')]

private lemma kernelB_sub_succ (r h : ℕ) (k : ℤ) :
    kernelB (r + 1) h k - kernelB (r + 1) h (k + 1) =
      (h : ℝ)⁻¹ * (kernelB r h (k + 1 - (h : ℤ)) - kernelB r h (k + 1)) := by
  cases h with
  | zero => simp [kernelB]
  | succ m =>
    simp only [kernelB, ← mul_sub]; congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hcongr : ∑ i ∈ Finset.range m, kernelB r (m + 1) (k + 1 - ((i + 1 : ℕ) : ℤ)) =
        ∑ i ∈ Finset.range m, kernelB r (m + 1) (k - (i : ℤ)) :=
      Finset.sum_congr rfl fun i _ ↦ by congr 1; push_cast; ring
    have htail : k - (m : ℤ) = k + 1 - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcongr, htail]; ring_nf

private def diffWeighted (w : ℤ → ℝ) (k : ℤ) : ℝ := (w k - w (k + 1)) * (k : ℝ)

private lemma diffWeighted_iterate_sub (j : ℕ) (w₁ w₂ : ℤ → ℝ) :
    diffWeighted^[j] (fun k ↦ w₁ k - w₂ k) =
      fun k ↦ diffWeighted^[j] w₁ k - diffWeighted^[j] w₂ k := by
  induction j with
  | zero => rfl
  | succ j ih => ext k; simp only [Function.iterate_succ_apply', ih, diffWeighted]; ring

private lemma diffWeighted_iterate_smul (j : ℕ) (c : ℝ) (w : ℤ → ℝ) :
    diffWeighted^[j] (fun k ↦ c * w k) = fun k ↦ c * diffWeighted^[j] w k := by
  induction j with
  | zero => rfl
  | succ j ih => ext k; simp only [Function.iterate_succ_apply', ih, diffWeighted]; ring

private lemma diffWeighted_iterate_sum {ι : Type*} (S : Finset ι) (j : ℕ) (f : ι → ℤ → ℝ) :
    diffWeighted^[j] (fun k ↦ ∑ i ∈ S, f i k) = fun k ↦ ∑ i ∈ S, diffWeighted^[j] (f i) k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext k; simp only [Function.iterate_succ_apply', ih, diffWeighted, ← Finset.sum_sub_distrib,
      Finset.sum_mul]

private lemma diffWeighted_iterate_support (w : ℤ → ℝ) {A B : ℕ} (j : ℕ)
    (hw : ∀ k : ℤ, k < (A : ℤ) ∨ (B : ℤ) < k → w k = 0) :
    ∀ k : ℤ, k < (A : ℤ) - (j : ℤ) ∨ (B : ℤ) < k → diffWeighted^[j] w k = 0 := by
  induction j with
  | zero => simpa using hw
  | succ j ih =>
    intro k hk
    rw [Function.iterate_succ_apply', diffWeighted, ih k (by omega), ih (k + 1) (by omega),
      sub_zero, zero_mul]

private noncomputable def diffOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : ℕ → E) (k : ℕ) : E :=
  (k : ℝ) • g k - ((k - 1 : ℕ) : ℝ) • g (k - 1)

private lemma diffOp_repeatedCesaroAvg_one_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ℕ → E) (L : E) {k : ℕ} (hk : 1 ≤ k) :
    diffOp (fun m ↦ repeatedCesaroAvg u 1 m - L) k = u (k - 1) - L := by
  have hmul : ∀ m : ℕ, (m : ℝ) • repeatedCesaroAvg u 1 m = ∑ i ∈ Finset.range m, u i := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [repeatedCesaroAvg_one, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm)]
  have hL : (k : ℝ) • L - ((k - 1 : ℕ) : ℝ) • L = L := by
    rw [← sub_smul, Nat.cast_sub hk, Nat.cast_one]; simp
  have hsum : (k : ℝ) • repeatedCesaroAvg u 1 k -
      ((k - 1 : ℕ) : ℝ) • repeatedCesaroAvg u 1 (k - 1) = u (k - 1) := by
    rw [hmul k, hmul (k - 1)]
    conv_lhs => lhs; rw [(Nat.sub_add_cancel hk).symm, Finset.sum_range_succ]
    abel
  rw [diffOp, smul_sub, smul_sub]
  calc ((k : ℝ) • repeatedCesaroAvg u 1 k - (k : ℝ) • L) -
        (((k - 1 : ℕ) : ℝ) • repeatedCesaroAvg u 1 (k - 1) - ((k - 1 : ℕ) : ℝ) • L)
      = ((k : ℝ) • repeatedCesaroAvg u 1 k -
          ((k - 1 : ℕ) : ℝ) • repeatedCesaroAvg u 1 (k - 1)) -
        ((k : ℝ) • L - ((k - 1 : ℕ) : ℝ) • L) := by abel
    _ = u (k - 1) - L := by rw [hsum, hL]

private lemma diffOp_repeatedCesaroAvg_succ_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ℕ → E) (L : E) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    diffOp (fun m ↦ repeatedCesaroAvg u (r + 1) m - L) k = repeatedCesaroAvg u r k - L := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hmul : ∀ m : ℕ, (m : ℝ) • repeatedCesaroAvg u (r' + 2) m =
      ∑ i ∈ Finset.Icc 1 m, repeatedCesaroAvg u (r' + 1) i := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [repeatedCesaroAvg_succ_succ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm)]
  have hL : (k : ℝ) • L - ((k - 1 : ℕ) : ℝ) • L = L := by
    rw [← sub_smul, Nat.cast_sub hk, Nat.cast_one]; simp
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum : (k : ℝ) • repeatedCesaroAvg u (r' + 2) k -
      ((k - 1 : ℕ) : ℝ) • repeatedCesaroAvg u (r' + 2) (k - 1) =
      repeatedCesaroAvg u (r' + 1) k := by
    rw [hmul k, hmul (k - 1), hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    abel
  rw [diffOp, smul_sub, smul_sub]
  calc ((k : ℝ) • repeatedCesaroAvg u (r' + 2) k - (k : ℝ) • L) -
        (((k - 1 : ℕ) : ℝ) • repeatedCesaroAvg u (r' + 2) (k - 1) - ((k - 1 : ℕ) : ℝ) • L)
      = ((k : ℝ) • repeatedCesaroAvg u (r' + 2) k -
          ((k - 1 : ℕ) : ℝ) • repeatedCesaroAvg u (r' + 2) (k - 1)) -
        ((k : ℝ) • L - ((k - 1 : ℕ) : ℝ) • L) := by abel
    _ = repeatedCesaroAvg u (r' + 1) k - L := by rw [hsum, hL]

private lemma sum_Icc_smul_diffOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℤ → ℝ) (g : ℕ → E) (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B)
    (hwA : w ((A - 1 : ℕ) : ℤ) = 0) (hwB : w ((B + 1 : ℕ) : ℤ) = 0) :
    ∑ k ∈ Finset.Icc A B, w (k : ℤ) • diffOp g k =
      ∑ k ∈ Finset.Icc (A - 1) B, diffWeighted w (k : ℤ) • g k := by
  have hsplit : ∑ k ∈ Finset.Icc A B, w (k : ℤ) • diffOp g k =
      ∑ k ∈ Finset.Icc A B, (w (k : ℤ) * (k : ℝ)) • g k -
        ∑ k ∈ Finset.Icc A B, (w (k : ℤ) * ((k - 1 : ℕ) : ℝ)) • g (k - 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [diffOp, smul_sub, smul_smul]
  have h1_ext : ∑ k ∈ Finset.Icc A B, (w (k : ℤ) * (k : ℝ)) • g k =
      ∑ k ∈ Finset.Icc (A - 1) B, (w (k : ℤ) * (k : ℝ)) • g k := by
    have hI : Finset.Icc (A - 1) B = insert (A - 1) (Finset.Icc A B) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hwA, zero_mul, zero_smul,
      zero_add]
  have h2_shift : ∑ k ∈ Finset.Icc A B, (w (k : ℤ) * ((k - 1 : ℕ) : ℝ)) • g (k - 1) =
      ∑ j ∈ Finset.Icc (A - 1) (B - 1), (w ((j + 1 : ℕ) : ℤ) * (j : ℝ)) • g j :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩)
      (fun k hk ↦ by rw [Nat.sub_add_cancel (hA.trans (Finset.mem_Icc.mp hk).1)])
  have h2_ext : ∑ j ∈ Finset.Icc (A - 1) (B - 1), (w ((j + 1 : ℕ) : ℤ) * (j : ℝ)) • g j =
      ∑ j ∈ Finset.Icc (A - 1) B, (w ((j + 1 : ℕ) : ℤ) * (j : ℝ)) • g j := by
    have hI : Finset.Icc (A - 1) B = insert B (Finset.Icc (A - 1) (B - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hwB, zero_mul, zero_smul,
      zero_add]
  rw [hsplit, h1_ext, h2_shift, h2_ext, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [diffWeighted, ← sub_smul, ← sub_mul]; congr 2

private lemma sum_Icc_iterated_diffOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ℕ → E) (L : E) (w₀ : ℤ → ℝ) {M B s : ℕ} (hM : 1 ≤ M) (hs : 1 ≤ s) (hMB : M + s ≤ B)
    (hw₀ : ∀ k : ℤ, k < ((M + s : ℕ) : ℤ) ∨ (B : ℤ) < k → w₀ k = 0) :
    ∑ k ∈ Finset.Icc (M + s) B, w₀ (k : ℤ) • (u (k - 1) - L) =
      ∑ k ∈ Finset.Icc M B, diffWeighted^[s] w₀ (k : ℤ) • (repeatedCesaroAvg u s k - L) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have h_ind : ∀ j ≤ r + 1,
      ∑ k ∈ Finset.Icc (M + (r + 1)) B, w₀ (k : ℤ) • (u (k - 1) - L) =
        ∑ k ∈ Finset.Icc (M + (r + 1) - (j + 1)) B,
          diffWeighted^[j + 1] w₀ (k : ℤ) • (repeatedCesaroAvg u (j + 1) k - L) := by
    intro j hj
    induction j with
    | zero =>
      have hcongr : ∑ k ∈ Finset.Icc (M + (r + 1)) B, w₀ (k : ℤ) • (u (k - 1) - L) =
          ∑ k ∈ Finset.Icc (M + (r + 1)) B,
            w₀ (k : ℤ) • diffOp (fun m ↦ repeatedCesaroAvg u 1 m - L) k :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [diffOp_repeatedCesaroAvg_one_sub u L (by have := (Finset.mem_Icc.mp hk).1; omega)]
      rw [hcongr]
      simpa using sum_Icc_smul_diffOp w₀ (fun m ↦ repeatedCesaroAvg u 1 m - L)
        (M + (r + 1)) B (by omega) hMB (hw₀ _ (Or.inl (by omega))) (hw₀ _ (Or.inr (by omega)))
    | succ j ih =>
      rw [ih (by omega)]
      have hcongr : ∑ k ∈ Finset.Icc (M + (r + 1) - (j + 1)) B,
            diffWeighted^[j + 1] w₀ (k : ℤ) • (repeatedCesaroAvg u (j + 1) k - L) =
          ∑ k ∈ Finset.Icc (M + (r + 1) - (j + 1)) B,
            diffWeighted^[j + 1] w₀ (k : ℤ) •
              diffOp (fun m ↦ repeatedCesaroAvg u (j + 2) m - L) k :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [diffOp_repeatedCesaroAvg_succ_sub u L (Nat.succ_pos j)
            (by have := (Finset.mem_Icc.mp hk).1; omega)]
      have hsupp := diffWeighted_iterate_support w₀ (j + 1) hw₀
      have hA_lo : ((M + (r + 1) - (j + 1) - 1 : ℕ) : ℤ) <
          ((M + (r + 1) : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) := by omega
      have hstep := sum_Icc_smul_diffOp (diffWeighted^[j + 1] w₀)
        (fun m ↦ repeatedCesaroAvg u (j + 2) m - L) (M + (r + 1) - (j + 1)) B
        (by omega) (by omega) (hsupp _ (Or.inl hA_lo)) (hsupp _ (Or.inr (by omega)))
      rw [hcongr]
      have hsub : M + (r + 1) - (j + 1) - 1 = M + (r + 1) - (j + 1 + 1) := by omega
      rw [hsub] at hstep
      simpa only [Function.iterate_succ_apply'] using hstep
  simpa using h_ind r (by omega)

private noncomputable def kernelTerm (r h a : ℕ) (d k : ℤ) : ℝ :=
  (k : ℝ) ^ a * kernelB r h (k - d)

private def kernelBound : ℕ → ℕ → ℝ
  | 0, _ => 1
  | j + 1, a =>
    2 * kernelBound j (a + 1) + ∑ t ∈ Finset.range a, (a.choose t : ℝ) * kernelBound j (t + 1)

private lemma kernelBound_nonneg (j a : ℕ) : 0 ≤ kernelBound j a := by
  induction j generalizing a with
  | zero => norm_num [kernelBound]
  | succ j ih =>
    exact add_nonneg (mul_nonneg (by norm_num) (ih (a + 1)))
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (Nat.cast_nonneg _) (ih (t + 1)))

private lemma diffWeighted_kernelTerm (r h a : ℕ) (d : ℤ) :
    diffWeighted (kernelTerm (r + 1) h a d) =
      fun k : ℤ ↦
        (h : ℝ)⁻¹ * (kernelTerm r h (a + 1) (d + (h : ℤ) - 1) k -
          kernelTerm r h (a + 1) (d - 1) k) -
        ∑ t ∈ Finset.range a, (a.choose t : ℝ) * kernelTerm (r + 1) h (t + 1) (d - 1) k := by
  ext k
  have hpow : ((k + 1 : ℤ) : ℝ) ^ a =
      (k : ℝ) ^ a + ∑ t ∈ Finset.range a, (a.choose t : ℝ) * (k : ℝ) ^ t := by
    rw [show ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
      add_pow (k : ℝ) (1 : ℝ) a, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_comm]
    exact congrArg ((k : ℝ) ^ a + ·) (Finset.sum_congr rfl fun t _ ↦ by ring)
  have hsub : kernelB (r + 1) h (k - d) - kernelB (r + 1) h (k + 1 - d) =
      (h : ℝ)⁻¹ * (kernelB r h (k - (d + (h : ℤ) - 1)) - kernelB r h (k - (d - 1))) := by
    rw [show k + 1 - d = (k - d) + 1 by ring, kernelB_sub_succ,
      show (k - d) + 1 - (h : ℤ) = k - (d + (h : ℤ) - 1) by ring,
      show (k - d) + 1 = k - (d - 1) by ring]
  have hprod : (∑ t ∈ Finset.range a, (a.choose t : ℝ) * (k : ℝ) ^ t) *
        kernelB (r + 1) h (k + 1 - d) * (k : ℝ) =
      ∑ t ∈ Finset.range a, (a.choose t : ℝ) * kernelTerm (r + 1) h (t + 1) (d - 1) k := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by
      simp only [kernelTerm]; rw [show k + 1 - d = k - (d - 1) by ring, pow_succ]; ring
  simp only [diffWeighted, kernelTerm] at *
  calc ((k : ℝ) ^ a * kernelB (r + 1) h (k - d) -
          ((k + 1 : ℤ) : ℝ) ^ a * kernelB (r + 1) h (k + 1 - d)) * (k : ℝ)
      = (k : ℝ) ^ (a + 1) * (kernelB (r + 1) h (k - d) - kernelB (r + 1) h (k + 1 - d)) -
        (∑ t ∈ Finset.range a, (a.choose t : ℝ) * (k : ℝ) ^ t) *
          kernelB (r + 1) h (k + 1 - d) * (k : ℝ) := by rw [hpow, pow_succ]; ring
    _ = _ := by rw [hsub, hprod]; ring

private lemma sum_Icc_abs_diffWeighted_kernelTerm_le {h B : ℕ} (hh : 0 < h) (hB : h ≤ B) :
    ∀ j r a : ℕ, j ≤ r → ∀ d : ℤ,
      ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ), |diffWeighted^[j] (kernelTerm r h a d) k| ≤
        kernelBound j a * ((B : ℝ) ^ (a + j) / (h : ℝ) ^ j) := by
  intro j
  induction j with
  | zero =>
    intro r a _ d
    simp only [Function.iterate_zero, id_eq, kernelBound, add_zero, pow_zero, div_one, one_mul]
    have hmass : ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ), kernelB r h (k - d) ≤ 1 := by
      let I := Finset.Icc (0 : ℤ) ((r : ℤ) * ((h : ℤ) - 1))
      have hfilt : ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ), kernelB r h (k - d) =
          ∑ k ∈ (Finset.Icc (0 : ℤ) (B : ℤ)).filter (fun k ↦ k - d ∈ I),
            kernelB r h (k - d) :=
        (Finset.sum_filter_of_ne fun k _ hk ↦ by
          by_contra hnot; exact hk (kernelB_eq_zero_of_notMem hnot)).symm
      rw [hfilt, ← Finset.sum_image (f := kernelB r h) (g := fun k ↦ k - d)
        (fun _ _ _ _ ha ↦ sub_left_injective ha)]
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ kernelB_nonneg r h m)).trans
        (sum_kernelB_eq_one hh (le_refl 0) (le_refl _)).le
      intro m hm; rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
    calc ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ), |kernelTerm r h a d k|
        ≤ ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ), (B : ℝ) ^ a * kernelB r h (k - d) :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            simp only [kernelTerm, abs_mul, abs_of_nonneg (pow_nonneg hk0 a),
              abs_of_nonneg (kernelB_nonneg r h (k - d))]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hk0 (by exact_mod_cast hk.2) a) (kernelB_nonneg r h (k - d))
      _ = (B : ℝ) ^ a * ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ), kernelB r h (k - d) := by
          rw [← Finset.mul_sum]
      _ ≤ (B : ℝ) ^ a * 1 := mul_le_mul_of_nonneg_left hmass (pow_nonneg (Nat.cast_nonneg B) a)
      _ = (B : ℝ) ^ a := mul_one _
  | succ j ih =>
    intro r a hjr d
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hjr)
    have hsplit : diffWeighted^[j + 1] (kernelTerm (r' + 1) h a d) = fun k : ℤ ↦
        (h : ℝ)⁻¹ * (diffWeighted^[j] (kernelTerm r' h (a + 1) (d + (h : ℤ) - 1)) k -
          diffWeighted^[j] (kernelTerm r' h (a + 1) (d - 1)) k) -
        ∑ t ∈ Finset.range a,
          (a.choose t : ℝ) * diffWeighted^[j] (kernelTerm (r' + 1) h (t + 1) (d - 1)) k := by
      ext k
      rw [Function.iterate_succ_apply, diffWeighted_kernelTerm, diffWeighted_iterate_sub,
        diffWeighted_iterate_smul, diffWeighted_iterate_sub, diffWeighted_iterate_sum]
      dsimp only
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ congrFun (diffWeighted_iterate_smul j _ _) k
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (hh.trans_le hB)
    have h1_le_B : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (hh.trans_le hB)
    have h_le_B : (h : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hsum1 := ih r' (a + 1) (by omega) (d + (h : ℤ) - 1)
    have hsum2 := ih r' (a + 1) (by omega) (d - 1)
    have hsum3 : ∀ t ∈ Finset.range a,
        ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ),
          |diffWeighted^[j] (kernelTerm (r' + 1) h (t + 1) (d - 1)) k| ≤
          kernelBound j (t + 1) * ((B : ℝ) ^ (a + (j + 1)) / (h : ℝ) ^ (j + 1)) := by
      intro t ht
      have h_le : t + 1 + j ≤ a + j := Nat.add_le_add_right (Finset.mem_range.mp ht) j
      have hpow_le : (B : ℝ) ^ (t + 1 + j) / (h : ℝ) ^ j ≤
          (B : ℝ) ^ (a + (j + 1)) / (h : ℝ) ^ (j + 1) := by
        refine (div_le_div_of_nonneg_right (pow_le_pow_right₀ h1_le_B h_le)
          (pow_nonneg hh_pos.le j)).trans ?_
        rw [div_le_div_iff₀ (pow_pos hh_pos j) (pow_pos hh_pos (j + 1)), ← add_assoc,
          pow_succ (B : ℝ) (a + j), pow_succ (h : ℝ) j]
        have hmul : (B : ℝ) ^ (a + j) * (h : ℝ) ^ j * (h : ℝ) ≤
            (B : ℝ) ^ (a + j) * (h : ℝ) ^ j * (B : ℝ) :=
          mul_le_mul_of_nonneg_left h_le_B
            (mul_nonneg (pow_nonneg hB_pos.le _) (pow_nonneg hh_pos.le _))
        linarith
      exact (ih (r' + 1) (t + 1) (by omega) (d - 1)).trans
        (mul_le_mul_of_nonneg_left hpow_le (kernelBound_nonneg j (t + 1)))
    have hpow : (h : ℝ)⁻¹ * ((B : ℝ) ^ (a + 1 + j) / (h : ℝ) ^ j) =
        (B : ℝ) ^ (a + (j + 1)) / (h : ℝ) ^ (j + 1) := by
      rw [add_assoc a 1 j, add_comm 1 j, pow_succ (h : ℝ) j]; field_simp
    calc ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ), |diffWeighted^[j + 1] (kernelTerm (r' + 1) h a d) k|
        ≤ ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ),
            ((h : ℝ)⁻¹ * (|diffWeighted^[j] (kernelTerm r' h (a + 1) (d + (h : ℤ) - 1)) k| +
                |diffWeighted^[j] (kernelTerm r' h (a + 1) (d - 1)) k|) +
              ∑ t ∈ Finset.range a, (a.choose t : ℝ) *
                |diffWeighted^[j] (kernelTerm (r' + 1) h (t + 1) (d - 1)) k|) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [hsplit]
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hh_pos.le)]
              exact mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr hh_pos.le)
            · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ = (h : ℝ)⁻¹ *
            (∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ),
              |diffWeighted^[j] (kernelTerm r' h (a + 1) (d + (h : ℤ) - 1)) k| +
             ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ),
              |diffWeighted^[j] (kernelTerm r' h (a + 1) (d - 1)) k|) +
          ∑ t ∈ Finset.range a, (a.choose t : ℝ) * ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ),
            |diffWeighted^[j] (kernelTerm (r' + 1) h (t + 1) (d - 1)) k| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
          exact congrArg (_ + ·) (Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.mul_sum])
      _ ≤ (h : ℝ)⁻¹ *
            (kernelBound j (a + 1) * ((B : ℝ) ^ (a + 1 + j) / (h : ℝ) ^ j) +
             kernelBound j (a + 1) * ((B : ℝ) ^ (a + 1 + j) / (h : ℝ) ^ j)) +
          ∑ t ∈ Finset.range a, (a.choose t : ℝ) *
            (kernelBound j (t + 1) * ((B : ℝ) ^ (a + (j + 1)) / (h : ℝ) ^ (j + 1))) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (inv_nonneg.mpr hh_pos.le))
            (Finset.sum_le_sum fun t ht ↦
              mul_le_mul_of_nonneg_left (hsum3 t ht) (Nat.cast_nonneg _))
      _ = kernelBound (j + 1) a * ((B : ℝ) ^ (a + (j + 1)) / (h : ℝ) ^ (j + 1)) := by
          rw [kernelBound, mul_add, mul_left_comm (h : ℝ)⁻¹ (kernelBound j (a + 1)), hpow]
          have hsum_f : ∑ t ∈ Finset.range a, (a.choose t : ℝ) *
                (kernelBound j (t + 1) * ((B : ℝ) ^ (a + (j + 1)) / (h : ℝ) ^ (j + 1))) =
              (∑ t ∈ Finset.range a, (a.choose t : ℝ) * kernelBound j (t + 1)) *
                ((B : ℝ) ^ (a + (j + 1)) / (h : ℝ) ^ (j + 1)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ ↦ (mul_assoc _ _ _).symm
          rw [hsum_f]; ring

end DiscreteConvolutionKernel

section RepeatedAverageDivergence

/-- **Repeated-Average Limit Localization Theorem**: if `u : ℕ → E` has proportional block visits
to a closed convex set `U : Set E` with ratio `c > 0`, and its repeated Cesàro averages of order
`s ≥ 1` converge to `L : E`, then `L ∈ U`. -/
theorem mem_of_hasProportionalBlockVisits_of_tendsto_repeatedCesaroAvg {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {U : Set E} {c : ℝ} {s : ℕ}
    {L : E} (hs : 1 ≤ s) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (hvisit : HasProportionalBlockVisits u U c)
    (htend : Tendsto (fun n ↦ repeatedCesaroAvg u s n) atTop (𝓝 L)) : L ∈ U := by
  rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hc_pos : 0 < c := hvisit.pos
  let C_val : ℝ := kernelBound s 0 * (2 * ((s : ℝ) + 1) * (c⁻¹ + 1)) ^ s
  have hC_nonneg : 0 ≤ C_val :=
    mul_nonneg (kernelBound_nonneg s 0) (pow_nonneg (by positivity) s)
  let δ : ℝ := ε / (2 * (C_val + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend δ hδ_pos
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((6 * (s : ℝ) + 6) / c)
  obtain ⟨M, K, hNM, _, hcMK, hu_block⟩ := hvisit.2 (max N₀ (max N₁ 1))
  have hM1 : 1 ≤ M := (le_max_right N₁ 1).trans ((le_max_right N₀ _).trans hNM)
  have hMN₀ : N₀ ≤ M := (le_max_left N₀ _).trans hNM
  have hMN₁ : N₁ ≤ M := (le_max_left N₁ 1).trans ((le_max_right N₀ _).trans hNM)
  have hK_ge : 6 * s + 6 ≤ K := by
    have hK_real : (6 * (s : ℝ) + 6) ≤ (K : ℝ) := calc
      (6 * (s : ℝ) + 6) = c * ((6 * (s : ℝ) + 6) / c) := by field_simp
      _ ≤ c * (N₁ : ℝ) := mul_le_mul_of_nonneg_left hN₁ hc_pos.le
      _ ≤ c * (M : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hMN₁) hc_pos.le
      _ ≤ (K : ℝ) := hcMK
    exact_mod_cast hK_real
  let h : ℕ := (K - (2 * s + 2)) / (s + 1)
  let B : ℕ := M + K - 1
  have hh_ge4 : 4 ≤ h := by rw [Nat.le_div_iff_mul_le (Nat.succ_pos s)]; omega
  have hh_pos : 0 < h := by omega
  have hh_le_B : h ≤ B := by
    have hh_le_K : h ≤ K := (Nat.div_le_self _ _).trans (by omega)
    omega
  have h_right : ((s + 1 : ℕ) : ℤ) * ((h : ℤ) - 1) ≤ (B : ℤ) - ((M + s : ℕ) : ℤ) := by
    have hmul : ((s + 1 : ℕ) : ℤ) * (h : ℤ) ≤ ((K - (2 * s + 2) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_div_le (K - (2 * s + 2)) (s + 1)
    have hcast : ((s + 1 : ℕ) : ℤ) * ((h : ℤ) - 1) ≤ ((s + 1 : ℕ) : ℤ) * (h : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  let w₀ : ℤ → ℝ := kernelTerm (s + 1) h 0 ((M + s : ℕ) : ℤ)
  let y : E := ∑ k ∈ Finset.Icc (M + s) B, w₀ (k : ℤ) • u (k - 1)
  have hw₀_sum : ∑ k ∈ Finset.Icc (M + s) B, w₀ (k : ℤ) = 1 := by
    have hbij : ∑ k ∈ Finset.Icc (M + s) B, w₀ (k : ℤ) =
        ∑ m ∈ Finset.Icc (0 : ℤ) ((B : ℤ) - ((M + s : ℕ) : ℤ)), kernelB (s + 1) h m :=
      Finset.sum_bij (fun k _ ↦ (k : ℤ) - ((M + s : ℕ) : ℤ))
        (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
        (fun _ _ _ _ ha ↦ by omega)
        (fun m hm ↦ ⟨(m + ((M + s : ℕ) : ℤ)).toNat,
          Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm; omega),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun k _ ↦ by simp [w₀, kernelTerm])
    rw [hbij]; exact sum_kernelB_eq_one hh_pos (le_refl 0) h_right
  have hy_mem : y ∈ U :=
    hU_conv.sum_mem (fun k _ ↦ by simpa [w₀, kernelTerm] using kernelB_nonneg (s + 1) h _)
      hw₀_sum fun k hk ↦ hu_block (k - 1) (by rw [Finset.mem_Icc] at hk; exact ⟨by omega, by omega⟩)
  have hw₀_supp : ∀ k : ℤ, k < ((M + s : ℕ) : ℤ) ∨ (B : ℤ) < k → w₀ k = 0 := fun k hk ↦ by
    simp only [w₀, kernelTerm, pow_zero, one_mul]
    exact kernelB_eq_zero_of_notMem (by rw [Finset.mem_Icc]; omega)
  have hy_sub : y - L =
      ∑ k ∈ Finset.Icc M B, diffWeighted^[s] w₀ (k : ℤ) • (repeatedCesaroAvg u s k - L) := by
    have hL_sum : L = ∑ k ∈ Finset.Icc (M + s) B, w₀ (k : ℤ) • L := by
      rw [← Finset.sum_smul, hw₀_sum, one_smul]
    calc y - L = ∑ k ∈ Finset.Icc (M + s) B, w₀ (k : ℤ) • (u (k - 1) - L) := by
          conv_lhs => rhs; rw [hL_sum]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      _ = ∑ k ∈ Finset.Icc M B, diffWeighted^[s] w₀ (k : ℤ) • (repeatedCesaroAvg u s k - L) :=
          sum_Icc_iterated_diffOp u L w₀ hM1 hs (by omega) hw₀_supp
  have hh_ratio : (B : ℝ) / (h : ℝ) ≤ 2 * ((s : ℝ) + 1) * (c⁻¹ + 1) := by
    have hdiv_lt : K - (2 * s + 2) < (h + 1) * (s + 1) :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_self h) (Nat.succ_pos s)
    have hK_lt : (K : ℝ) < 2 * ((s : ℝ) + 1) * (h : ℝ) := by
      have hcast_sub : ((K - (2 * s + 2) : ℕ) : ℝ) = (K : ℝ) - (2 * (s : ℝ) + 2) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h1 : (K : ℝ) - (2 * (s : ℝ) + 2) < ((h : ℝ) + 1) * ((s : ℝ) + 1) := by
        rw [← hcast_sub]; exact_mod_cast hdiv_lt
      have h2 : (6 : ℝ) * (s : ℝ) + 6 ≤ (K : ℝ) := by exact_mod_cast hK_ge
      linarith
    have hB_le : (B : ℝ) ≤ (c⁻¹ + 1) * (K : ℝ) := by
      have hM_le : (M : ℝ) ≤ c⁻¹ * (K : ℝ) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc_pos, mul_comm]; exact hcMK
      have hB_le_MK : (B : ℝ) ≤ (M : ℝ) + (K : ℝ) := by exact_mod_cast Nat.sub_le (M + K) 1
      linarith
    rw [div_le_iff₀ (Nat.cast_pos.mpr hh_pos)]
    calc (B : ℝ) ≤ (c⁻¹ + 1) * (K : ℝ) := hB_le
      _ ≤ (c⁻¹ + 1) * (2 * ((s : ℝ) + 1) * (h : ℝ)) :=
        mul_le_mul_of_nonneg_left hK_lt.le (by positivity)
      _ = 2 * ((s : ℝ) + 1) * (c⁻¹ + 1) * (h : ℝ) := by ring
  have hw_l1 : ∑ k ∈ Finset.Icc M B, |diffWeighted^[s] w₀ (k : ℤ)| ≤ C_val := by
    have hsub_sum : ∑ k ∈ Finset.Icc M B, |diffWeighted^[s] w₀ (k : ℤ)| ≤
        ∑ k ∈ Finset.Icc (0 : ℤ) (B : ℤ), |diffWeighted^[s] w₀ k| := by
      rw [← Finset.sum_image (f := fun k ↦ |diffWeighted^[s] w₀ k|) (g := fun k : ℕ ↦ (k : ℤ))
        (fun _ _ _ _ ha ↦ Int.ofNat.inj ha)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
      intro z hz; rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk ⊢; omega
    have hk_bound := sum_Icc_abs_diffWeighted_kernelTerm_le hh_pos hh_le_B s (s + 1) 0
      (Nat.le_succ s) ((M + s : ℕ) : ℤ)
    have hpow_le : (B : ℝ) ^ (0 + s) / (h : ℝ) ^ s ≤ (2 * ((s : ℝ) + 1) * (c⁻¹ + 1)) ^ s := by
      rw [zero_add, ← div_pow]
      exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg h)) hh_ratio s
    exact hsub_sum.trans (hk_bound.trans
      (mul_le_mul_of_nonneg_left hpow_le (kernelBound_nonneg s 0)))
  have hdist : dist L y < ε := by
    rw [dist_comm, dist_eq_norm, hy_sub]
    calc ‖∑ k ∈ Finset.Icc M B, diffWeighted^[s] w₀ (k : ℤ) • (repeatedCesaroAvg u s k - L)‖
        ≤ ∑ k ∈ Finset.Icc M B,
            ‖diffWeighted^[s] w₀ (k : ℤ) • (repeatedCesaroAvg u s k - L)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.Icc M B, |diffWeighted^[s] w₀ (k : ℤ)| * ‖repeatedCesaroAvg u s k - L‖ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k ∈ Finset.Icc M B, |diffWeighted^[s] w₀ (k : ℤ)| * δ := Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using
          (hN₀ k (hMN₀.trans (Finset.mem_Icc.mp hk).1)).le) (abs_nonneg _)
      _ = (∑ k ∈ Finset.Icc M B, |diffWeighted^[s] w₀ (k : ℤ)|) * δ := by rw [← Finset.sum_mul]
      _ ≤ C_val * δ := mul_le_mul_of_nonneg_right hw_l1 hδ_pos.le
      _ < ε := by
        dsimp only [δ]
        have hlt : C_val * (ε / (2 * (C_val + 1))) < (C_val + 1) * (ε / (2 * (C_val + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one C_val) (div_pos hε (by positivity))
        have hhalf : (C_val + 1) * (ε / (2 * (C_val + 1))) = ε / 2 := by field_simp
        linarith
  exact ⟨y, hy_mem, hdist⟩

/-- **Repeated-Average Divergence Theorem (Cesàro form)**: if `U₁, U₂ : Set E` are disjoint closed
convex sets and `u : ℕ → E` has proportional block visits to both `U₁` and `U₂`, then for every
order `s ≥ 1` and every `L : E`, `repeatedCesaroAvg u s n` does not converge to `L`. -/
theorem not_tendsto_repeatedCesaroAvg_of_hasProportionalBlockVisits {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {U₁ U₂ : Set E} {c₁ c₂ : ℝ}
    (hU₁_closed : IsClosed U₁) (hU₁_conv : Convex ℝ U₁)
    (hU₂_closed : IsClosed U₂) (hU₂_conv : Convex ℝ U₂) (hdisj : Disjoint U₁ U₂)
    (hvisit₁ : HasProportionalBlockVisits u U₁ c₁)
    (hvisit₂ : HasProportionalBlockVisits u U₂ c₂) {s : ℕ} (hs : 1 ≤ s) (L : E) :
    ¬ Tendsto (fun n ↦ repeatedCesaroAvg u s n) atTop (𝓝 L) := fun htend ↦
  Set.disjoint_left.mp hdisj
    (mem_of_hasProportionalBlockVisits_of_tendsto_repeatedCesaroAvg hs hU₁_closed hU₁_conv hvisit₁
      htend)
    (mem_of_hasProportionalBlockVisits_of_tendsto_repeatedCesaroAvg hs hU₂_closed hU₂_conv hvisit₂
      htend)

/-- Existence-free divergence form under proportional block visits to disjoint closed convex sets
`U₁, U₂`. -/
theorem not_exists_tendsto_repeatedCesaroAvg_of_hasProportionalBlockVisits {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {U₁ U₂ : Set E} {c₁ c₂ : ℝ}
    (hU₁_closed : IsClosed U₁) (hU₁_conv : Convex ℝ U₁)
    (hU₂_closed : IsClosed U₂) (hU₂_conv : Convex ℝ U₂) (hdisj : Disjoint U₁ U₂)
    (hvisit₁ : HasProportionalBlockVisits u U₁ c₁)
    (hvisit₂ : HasProportionalBlockVisits u U₂ c₂) {s : ℕ} (hs : 1 ≤ s) :
    ¬ ∃ L : E, Tendsto (fun n ↦ repeatedCesaroAvg u s n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_repeatedCesaroAvg_of_hasProportionalBlockVisits hU₁_closed hU₁_conv hU₂_closed
    hU₂_conv hdisj hvisit₁ hvisit₂ hs L hL

/-- Trapping-escaping divergence theorem for sequences in a seminormed space: if `u` satisfies
`HasTrappingEscapingGap u U₁ lam mu` and stays in `U₂` whenever outside `U₁`, where `U₁, U₂` are
disjoint closed convex sets, then `repeatedCesaroAvg u s n` diverges for every `s ≥ 1`. -/
theorem not_tendsto_repeatedCesaroAvg_of_hasTrappingEscapingGap {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {U₁ U₂ : Set E} {lam mu : ℝ}
    (hU₁_closed : IsClosed U₁) (hU₁_conv : Convex ℝ U₁)
    (hU₂_closed : IsClosed U₂) (hU₂_conv : Convex ℝ U₂) (hdisj : Disjoint U₁ U₂)
    (hcompl : ∀ k, u k ∉ U₁ → u k ∈ U₂) (hgap : HasTrappingEscapingGap u U₁ lam mu)
    {s : ℕ} (hs : 1 ≤ s) (L : E) :
    ¬ Tendsto (fun n ↦ repeatedCesaroAvg u s n) atTop (𝓝 L) := by
  have hv₁ := hgap.hasProportionalBlockVisits (half_pos hgap.pos_left) (half_lt_self hgap.pos_left)
  have hv₂_c := hgap.hasProportionalBlockVisits_compl (half_pos hgap.pos_right)
    (half_lt_self hgap.pos_right)
  have hv₂ : HasProportionalBlockVisits u U₂ (mu / 2) := by
    refine ⟨hv₂_c.pos, fun N ↦ ?_⟩
    rcases hv₂_c.2 N with ⟨M, K, hNM, hK, hMK, hu⟩
    exact ⟨M, K, hNM, hK, hMK, fun k hk ↦ hcompl k (hu k hk)⟩
  exact not_tendsto_repeatedCesaroAvg_of_hasProportionalBlockVisits hU₁_closed hU₁_conv hU₂_closed
    hU₂_conv hdisj hv₁ hv₂ hs L

/-- Repeated Birkhoff average divergence from proportional block visits along an orbit to two sets
mapped into disjoint closed convex sets `U₁, U₂`. -/
theorem not_tendsto_repeatedBirkhoffAverage_of_hasProportionalBlockVisits {X E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : X → X} {φ : X → E} {x : X}
    {V₁ V₂ : Set X} {U₁ U₂ : Set E} {c₁ c₂ : ℝ}
    (hU₁_closed : IsClosed U₁) (hU₁_conv : Convex ℝ U₁)
    (hU₂_closed : IsClosed U₂) (hU₂_conv : Convex ℝ U₂) (hdisj : Disjoint U₁ U₂)
    (hmap₁ : Set.MapsTo φ V₁ U₁) (hmap₂ : Set.MapsTo φ V₂ U₂)
    (hvisit₁ : HasProportionalBlockVisits (fun k ↦ T^[k] x) V₁ c₁)
    (hvisit₂ : HasProportionalBlockVisits (fun k ↦ T^[k] x) V₂ c₂) {s : ℕ} (hs : 1 ≤ s)
    (L : E) : ¬ Tendsto (fun n ↦ repeatedBirkhoffAverage T φ s n x) atTop (𝓝 L) := by
  simp_rw [repeatedBirkhoffAverage_def]
  exact not_tendsto_repeatedCesaroAvg_of_hasProportionalBlockVisits hU₁_closed hU₁_conv hU₂_closed
    hU₂_conv hdisj (hvisit₁.comp hmap₁) (hvisit₂.comp hmap₂) hs L

/-- **Repeated-Average Divergence Theorem (Saburov, uniformly historic behavior)**: if the forward
orbit `k ↦ T^[k] x` satisfies `HasTrappingEscapingGap (fun k ↦ T^[k] x) U lam mu` and an
observable `φ : X → E` maps `U` into `U₁` and `Uᶜ` into `U₂` where `U₁, U₂` are disjoint closed
convex sets in `E`, then `repeatedBirkhoffAverage T φ s n x` diverges for every order `s ≥ 1`. -/
theorem not_tendsto_repeatedBirkhoffAverage_of_hasTrappingEscapingGap {X E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : X → X} {φ : X → E} {x : X}
    {U : Set X} {U₁ U₂ : Set E} {lam mu : ℝ}
    (hU₁_closed : IsClosed U₁) (hU₁_conv : Convex ℝ U₁)
    (hU₂_closed : IsClosed U₂) (hU₂_conv : Convex ℝ U₂) (hdisj : Disjoint U₁ U₂)
    (hmap₁ : Set.MapsTo φ U U₁) (hmap₂ : Set.MapsTo φ Uᶜ U₂)
    (hgap : HasTrappingEscapingGap (fun k ↦ T^[k] x) U lam mu) {s : ℕ} (hs : 1 ≤ s) (L : E) :
    ¬ Tendsto (fun n ↦ repeatedBirkhoffAverage T φ s n x) atTop (𝓝 L) :=
  not_tendsto_repeatedBirkhoffAverage_of_hasProportionalBlockVisits hU₁_closed hU₁_conv hU₂_closed
    hU₂_conv hdisj hmap₁ hmap₂
    (hgap.hasProportionalBlockVisits (half_pos hgap.pos_left) (half_lt_self hgap.pos_left))
    (hgap.hasProportionalBlockVisits_compl (half_pos hgap.pos_right) (half_lt_self hgap.pos_right))
    hs L

/-- Real-valued specialization of `not_tendsto_repeatedBirkhoffAverage_of_hasTrappingEscapingGap`
when `φ y ≤ a` on `U` and `b ≤ φ y` on `Uᶜ` with `a < b`. -/
theorem not_tendsto_repeatedBirkhoffAverage_of_hasTrappingEscapingGap_real {X : Type*}
    {T : X → X} {φ : X → ℝ} {x : X} {U : Set X} {a b lam mu : ℝ} (hab : a < b)
    (hlo : ∀ y ∈ U, φ y ≤ a) (hhi : ∀ y ∉ U, b ≤ φ y)
    (hgap : HasTrappingEscapingGap (fun k ↦ T^[k] x) U lam mu) {s : ℕ} (hs : 1 ≤ s) (L : ℝ) :
    ¬ Tendsto (fun n ↦ repeatedBirkhoffAverage T φ s n x) atTop (𝓝 L) := by
  have hdisj : Disjoint (Set.Iic a) (Set.Ici b) :=
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by linarith [Set.mem_Iic.mp hz₁, Set.mem_Ici.mp hz₂]
  exact not_tendsto_repeatedBirkhoffAverage_of_hasTrappingEscapingGap isClosed_Iic (convex_Iic a)
    isClosed_Ici (convex_Ici b) hdisj hlo hhi hgap hs L

/-- Order-`1` specialization linking `HasProportionalBlockVisits` to `birkhoffIrregularSet`. -/
theorem mem_birkhoffIrregularSet_of_hasProportionalBlockVisits {X E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : X → X} {φ : X → E} {x : X}
    {V₁ V₂ : Set X} {U₁ U₂ : Set E} {c₁ c₂ : ℝ}
    (hU₁_closed : IsClosed U₁) (hU₁_conv : Convex ℝ U₁)
    (hU₂_closed : IsClosed U₂) (hU₂_conv : Convex ℝ U₂) (hdisj : Disjoint U₁ U₂)
    (hmap₁ : Set.MapsTo φ V₁ U₁) (hmap₂ : Set.MapsTo φ V₂ U₂)
    (hvisit₁ : HasProportionalBlockVisits (fun k ↦ T^[k] x) V₁ c₁)
    (hvisit₂ : HasProportionalBlockVisits (fun k ↦ T^[k] x) V₂ c₂) :
    x ∈ birkhoffIrregularSet T φ := by
  rw [mem_birkhoffIrregularSet]
  intro L hL
  exact not_tendsto_repeatedBirkhoffAverage_of_hasProportionalBlockVisits hU₁_closed hU₁_conv
    hU₂_closed hU₂_conv hdisj hmap₁ hmap₂ hvisit₁ hvisit₂ (le_refl 1) L
    (by simpa only [repeatedBirkhoffAverage_one] using hL)

/-- Order-`1` specialization linking `HasTrappingEscapingGap` to `birkhoffIrregularSet`. -/
theorem mem_birkhoffIrregularSet_of_hasTrappingEscapingGap {X E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : X → X} {φ : X → E} {x : X}
    {U : Set X} {U₁ U₂ : Set E} {lam mu : ℝ}
    (hU₁_closed : IsClosed U₁) (hU₁_conv : Convex ℝ U₁)
    (hU₂_closed : IsClosed U₂) (hU₂_conv : Convex ℝ U₂) (hdisj : Disjoint U₁ U₂)
    (hmap₁ : Set.MapsTo φ U U₁) (hmap₂ : Set.MapsTo φ Uᶜ U₂)
    (hgap : HasTrappingEscapingGap (fun k ↦ T^[k] x) U lam mu) :
    x ∈ birkhoffIrregularSet T φ :=
  mem_birkhoffIrregularSet_of_hasProportionalBlockVisits hU₁_closed hU₁_conv hU₂_closed hU₂_conv
    hdisj hmap₁ hmap₂
    (hgap.hasProportionalBlockVisits (half_pos hgap.pos_left) (half_lt_self hgap.pos_left))
    (hgap.hasProportionalBlockVisits_compl (half_pos hgap.pos_right) (half_lt_self hgap.pos_right))

end RepeatedAverageDivergence

section ConcreteWitnesses

private def fouradicBlockLevel : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n + 1 < 4 then 0 else fouradicBlockLevel ((n + 1) / 4) + 1

private lemma fouradicBlockLevel_eq {n k : ℕ} (hlo : 4 ^ k ≤ n) (hhi : n < 4 ^ (k + 1)) :
    fouradicBlockLevel n = k := by
  induction k generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [pow_zero, zero_add, pow_one] at hlo hhi
    simp [fouradicBlockLevel, hhi]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hge4 : ¬ m + 1 < 4 := by
      have : 4 ≤ 4 ^ (k + 1) := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [fouradicBlockLevel, ite_eq_right hge4]
    refine congrArg (· + 1) (ih ?_ ?_)
    · rw [Nat.le_div_iff_mul_le (by norm_num)]; simpa [pow_succ] using hlo
    · rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simpa [pow_succ] using hhi

private lemma sum_fouradic_pairs (n : ℕ) :
    ∑ i ∈ Finset.range n, (3 * 4 ^ (2 * i) + 3 * 4 ^ (2 * i + 1)) = 4 ^ (2 * n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : 1 ≤ 4 ^ (2 * n) := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 4 ^ (2 * n + 1) = 4 * 4 ^ (2 * n) := by rw [pow_succ, mul_comm]
    have h2 : 4 ^ (2 * (n + 1)) = 4 * 4 ^ (2 * n + 1) := by
      rw [Nat.mul_succ, pow_succ, mul_comm]
    omega

private def fouradicBlockSeqReal (k : ℕ) : ℝ :=
  if fouradicBlockLevel (k + 1) % 2 = 0 then 0 else 1

private lemma hasTrappingEscapingGap_fouradicBlockSeqReal :
    HasTrappingEscapingGap fouradicBlockSeqReal (Set.Iic (0 : ℝ)) 3 3 := by
  refine ⟨by norm_num, by norm_num, 0, fun n ↦ 3 * 4 ^ (2 * n), fun n ↦ 3 * 4 ^ (2 * n + 1),
    ⟨fun n ↦ ⟨mul_pos (by norm_num) (pow_pos (by norm_num) _),
      mul_pos (by norm_num) (pow_pos (by norm_num) _)⟩, fun n ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩,
    ?_, ?_⟩
  · dsimp only at hk; rw [Set.mem_Ico, zero_add, sum_fouradic_pairs] at hk
    have hpow : 1 ≤ 4 ^ (2 * n) := Nat.one_le_pow _ _ (by norm_num)
    have h4 : 4 ^ (2 * n + 1) = 4 * 4 ^ (2 * n) := by rw [pow_succ, mul_comm]
    have hlog : fouradicBlockLevel (k + 1) = 2 * n := fouradicBlockLevel_eq (by omega) (by omega)
    simp [fouradicBlockSeqReal, hlog]
  · dsimp only at hk; rw [Set.mem_Ico, zero_add, sum_fouradic_pairs, sum_fouradic_pairs] at hk
    have hpow : 1 ≤ 4 ^ (2 * n) := Nat.one_le_pow _ _ (by norm_num)
    have h4 : 4 ^ (2 * n + 1) = 4 * 4 ^ (2 * n) := by rw [pow_succ, mul_comm]
    have h4' : 4 ^ (2 * (n + 1)) = 4 * 4 ^ (2 * n + 1) := by
      rw [Nat.mul_succ, pow_succ, mul_comm]
    have hlog : fouradicBlockLevel (k + 1) = 2 * n + 1 :=
      fouradicBlockLevel_eq (by omega) (by omega)
    simp [fouradicBlockSeqReal, hlog]
  · intro c hc
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    rw [zero_add, sum_fouradic_pairs]
    have hpow : 4 ≤ 4 ^ (2 * n) := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hden : (0 : ℝ) < ((4 ^ (2 * n) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 4 ^ (2 * n) - 1)
    rw [le_div_iff₀ hden]
    have hle : 3 * ((4 ^ (2 * n) - 1 : ℕ) : ℝ) ≤ ((3 * 4 ^ (2 * n) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * (4 ^ (2 * n) - 1) ≤ 3 * 4 ^ (2 * n))
    exact (mul_le_mul_of_nonneg_right hc.le hden.le).trans hle
  · intro d hd
    refine Eventually.of_forall fun n ↦ ?_
    rw [zero_add, sum_fouradic_pairs]
    have hpow1 : 1 ≤ 4 ^ (2 * n) := Nat.one_le_pow _ _ (by norm_num)
    have hpow4 : 4 ^ (2 * n + 1) = 4 * 4 ^ (2 * n) := by rw [pow_succ, mul_comm]
    rw [show 4 ^ (2 * n) - 1 + 3 * 4 ^ (2 * n) = 4 ^ (2 * n + 1) - 1 by omega]
    have hden : (0 : ℝ) < ((4 ^ (2 * n + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 4 ^ (2 * n + 1) - 1)
    rw [le_div_iff₀ hden]
    have hle : 3 * ((4 ^ (2 * n + 1) - 1 : ℕ) : ℝ) ≤ ((3 * 4 ^ (2 * n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * (4 ^ (2 * n + 1) - 1) ≤ 3 * 4 ^ (2 * n + 1))
    exact (mul_le_mul_of_nonneg_right hd.le hden.le).trans hle

/-- Positive non-vacuity witness on `ℝ`: there exists a sequence `u : ℕ → ℝ` taking values in
`Set.Iic 0` and `Set.Ici 1` with `HasTrappingEscapingGap u (Set.Iic 0) 3 3` whose iterated
Cesàro averages `repeatedCesaroAvg u s n` diverge for every order `s ≥ 1`. -/
theorem exists_not_tendsto_repeatedCesaroAvg_real :
    ∃ u : ℕ → ℝ, HasTrappingEscapingGap u (Set.Iic (0 : ℝ)) 3 3 ∧
      (∀ k, u k ∉ Set.Iic (0 : ℝ) → u k ∈ Set.Ici (1 : ℝ)) ∧
      ∀ {s : ℕ}, 1 ≤ s → ∀ L : ℝ, ¬ Tendsto (fun n ↦ repeatedCesaroAvg u s n) atTop (𝓝 L) := by
  refine ⟨fouradicBlockSeqReal, hasTrappingEscapingGap_fouradicBlockSeqReal, fun k hk ↦ ?_, ?_⟩
  · dsimp only [fouradicBlockSeqReal] at hk ⊢; split_ifs at hk ⊢ <;> simp_all
  · intro s hs L
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ici (1 : ℝ)) :=
      Set.disjoint_left.mpr fun z h1 h2 ↦ by linarith [Set.mem_Iic.mp h1, Set.mem_Ici.mp h2]
    refine not_tendsto_repeatedCesaroAvg_of_hasTrappingEscapingGap isClosed_Iic (convex_Iic 0)
      isClosed_Ici (convex_Ici 1) hdisj (fun k hk ↦ ?_)
      hasTrappingEscapingGap_fouradicBlockSeqReal hs L
    dsimp only [fouradicBlockSeqReal] at hk ⊢; split_ifs at hk ⊢ <;> simp_all

/-- Positive non-vacuity witness for uniformly historic behavior on the one-sided full shift over
`Bool`: there exists `x : ℕ → Bool` whose repeated Birkhoff averages of `y ↦ if y 0 then 1 else 0`
diverge at every order `s ≥ 1`. -/
theorem exists_not_tendsto_repeatedBirkhoffAverage_shift_bool :
    ∃ x : ℕ → Bool, ∀ {s : ℕ}, 1 ≤ s → ∀ L : ℝ,
      ¬ Tendsto (fun n ↦ repeatedBirkhoffAverage (fun (y : ℕ → Bool) (k : ℕ) ↦ y (k + 1))
        (fun y ↦ if y 0 then (1 : ℝ) else 0) s n x) atTop (𝓝 L) := by
  let x₀ : ℕ → Bool := fun k ↦ fouradicBlockLevel (k + 1) % 2 == 1
  refine ⟨x₀, fun {s} hs L htend ↦ ?_⟩
  have horbit : (fun k ↦ (if (((fun (y : ℕ → Bool) (m : ℕ) ↦ y (m + 1))^[k] x₀) 0)
      then (1 : ℝ) else 0)) = fouradicBlockSeqReal := by
    ext k
    have hshift : ∀ (m : ℕ) (z : ℕ → Bool) (j : ℕ),
        ((fun (y : ℕ → Bool) (i : ℕ) ↦ y (i + 1))^[m] z) j = z (j + m) := by
      intro m; induction m with
      | zero => intro z j; rfl
      | succ m ih =>
        intro z j; rw [Function.iterate_succ_apply, ih]; exact congrArg z (Nat.add_assoc j m 1)
    rw [hshift k x₀ 0, zero_add]; dsimp only [x₀, fouradicBlockSeqReal]
    by_cases hmod : fouradicBlockLevel (k + 1) % 2 = 0 <;> simp [hmod]
  simp_rw [repeatedBirkhoffAverage_def, horbit] at htend
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ici (1 : ℝ)) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by linarith [Set.mem_Iic.mp h1, Set.mem_Ici.mp h2]
  refine not_tendsto_repeatedCesaroAvg_of_hasTrappingEscapingGap isClosed_Iic (convex_Iic 0)
    isClosed_Ici (convex_Ici 1) hdisj (fun k hk ↦ ?_)
    hasTrappingEscapingGap_fouradicBlockSeqReal hs L htend
  dsimp only [fouradicBlockSeqReal] at hk ⊢; split_ifs at hk ⊢ <;> simp_all

/-- Negative non-vacuity witness on `ℝ`: the constant sequence `0` has convergent repeated Cesàro
averages at every order `s : ℕ`. -/
theorem tendsto_repeatedCesaroAvg_const_zero (s : ℕ) :
    Tendsto (fun n ↦ repeatedCesaroAvg (fun _ : ℕ ↦ (0 : ℝ)) s n) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hn ↦
    (repeatedCesaroAvg_const (0 : ℝ) s hn).symm)

/-- Negative non-vacuity witness on `ℝ`: the constant sequence `0` does not have proportional
block visits to `Set.Ici (1 : ℝ)`. -/
theorem not_hasProportionalBlockVisits_const_zero_Ici_one (c : ℝ) :
    ¬ HasProportionalBlockVisits (fun _ : ℕ ↦ (0 : ℝ)) (Set.Ici 1) c := by
  intro h; rcases h.2 0 with ⟨M, K, _, hK, _, hu⟩
  have hmem : (0 : ℝ) ∈ Set.Ici (1 : ℝ) := hu M ⟨le_refl M, Nat.lt_add_of_pos_right hK⟩
  norm_num at hmem

/-- Negative witness for `repeatedBirkhoffAverage` on the `Bool` shift: the constant `false`
sequence converges to `0` at every order `s : ℕ`. -/
theorem tendsto_repeatedBirkhoffAverage_shift_const_false (s : ℕ) :
    Tendsto (fun n ↦ repeatedBirkhoffAverage (fun (y : ℕ → Bool) (k : ℕ) ↦ y (k + 1))
      (fun y ↦ if y 0 then (1 : ℝ) else 0) s n (fun _ ↦ false)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hfix : Function.IsFixedPt (fun (y : ℕ → Bool) (k : ℕ) ↦ y (k + 1)) (fun _ ↦ false) := rfl
  simpa using (hfix.repeatedBirkhoffAverage_eq (fun y ↦ if y 0 then (1 : ℝ) else 0) s hn).symm

end ConcreteWitnesses

end Dynamics
