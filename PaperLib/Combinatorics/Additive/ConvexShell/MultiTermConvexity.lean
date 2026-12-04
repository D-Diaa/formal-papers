module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Term Bounded-Coefficient Barycenter Convexity, Sphere Shells, and Lacunary Thresholds

Following Ruzsa's theory of translation- and dilation-invariant linear equations of genus one
(Ruzsa 1993, §5), `S ⊆ ℤ` avoids nontrivial `r`-term bounded-coefficient barycenter relations up
to arity `rMax` and weight bound `L` when `∑ i : Fin r, c_i * s_i = (∑ i : Fin r, c_i) * s₀` with
`1 ≤ r ≤ rMax`, `1 ≤ c_i ≤ L`, and `s_i, s₀ ∈ S` forces `s_i = s₀` for all `i`.

1. **Bounded-box vs. bounded-simplex avoidance (`AvoidsMultiBoundedStar`,
   `AvoidsTotalWeightStar`)**: `@[scoped simp]` base cases, simultaneous antitone monotonicity,
   affine invariance (`x ↦ u * x + b`, `u ≠ 0`), three-variable specialization (`rMax = 2`), and
   multiplicity equivalence `AvoidsTotalWeightStar S M ↔ AvoidsMultiBoundedStar S M 1`.
2. **Self-contained carry-free sphere shells (`multiDigitShell`, `multiDigitEncode`,
   `multiDigitShellImage`)**: under `1 ≤ m`, `m ≤ B`, and `rMax * L * (m - 1) < B`,
   `multiDigitShellImage d m R B ⊆ Finset.Icc 1 (B ^ d)` avoids `(rMax, L)` relations with exact
   cardinality `#(multiDigitShell d m R)`, plus pigeonhole existence of a rich radius.
3. **Geometric-lacunary thresholds (`geomLacunarySet`)**: for `q ≥ 2` and `K ≥ 3`,
   `#(geomLacunarySet q K) = K`, `AvoidsTotalWeightStar (geomLacunarySet q K) M ↔ M ≤ q`, and
   `AvoidsMultiBoundedStar (geomLacunarySet q K) rMax L ↔ rMax * L < q + L`.
4. **Strict hierarchy witnesses**: explicit witnesses separating `L = 1` vs. `2` (`{1, 2, 4}`),
   `L = 3` vs. `5` (`{1, 4, 16}`, `{1, 5, 25}`), and every `L ≥ 1` (`rMax = 2`) and `rMax ≥ 2`
   (`L = 1`).

## Main declarations

* `Additive.ConvexShell.MultiTermConvexity.AvoidsMultiBoundedStar`,
  `Additive.ConvexShell.MultiTermConvexity.AvoidsTotalWeightStar`,
  `Additive.ConvexShell.MultiTermConvexity.avoidsTotalWeightStar_iff_avoidsMultiBoundedStar_one`.
* `Additive.ConvexShell.MultiTermConvexity.multiDigitShellImage`,
  `Additive.ConvexShell.MultiTermConvexity.avoidsMultiBoundedStar_multiDigitShellImage`.
* `Additive.ConvexShell.MultiTermConvexity.geomLacunarySet`,
  `Additive.ConvexShell.MultiTermConvexity.avoidsTotalWeightStar_geomLacunarySet_iff`,
  `Additive.ConvexShell.MultiTermConvexity.avoidsMultiBoundedStar_geomLacunarySet_iff`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive.ConvexShell.MultiTermConvexity

/-! ### 1. Multi-Term Bounded-Coefficient Barycenter Avoidance and Structural Invariance -/

/-- A finite integer set `S` avoids nontrivial `r`-term `L`-bounded-coefficient barycenter
relations up to arity `rMax` if for every `1 ≤ r ≤ rMax`, every weight vector `c : Fin r → ℕ`
with `1 ≤ c i ≤ L`, and all elements `s i, s₀ ∈ S`, the barycenter relation
`∑ i, c i * s i = (∑ i, c i) * s₀` forces `s i = s₀` for every `i : Fin r`. -/
def AvoidsMultiBoundedStar (S : Finset ℤ) (rMax L : ℕ) : Prop :=
  ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ rMax →
    ∀ c : Fin r → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ L) →
      ∀ s : Fin r → ℤ, (∀ i, s i ∈ S) → ∀ s₀ ∈ S,
        ∑ i : Fin r, (c i : ℤ) * s i = (∑ i : Fin r, (c i : ℤ)) * s₀ →
          ∀ i : Fin r, s i = s₀

/-- Definitional equality for `AvoidsMultiBoundedStar`. -/
lemma avoidsMultiBoundedStar_def (S : Finset ℤ) (rMax L : ℕ) :
    AvoidsMultiBoundedStar S rMax L =
      (∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ rMax → ∀ c : Fin r → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ L) →
        ∀ s : Fin r → ℤ, (∀ i, s i ∈ S) → ∀ s₀ ∈ S,
          ∑ i : Fin r, (c i : ℤ) * s i = (∑ i : Fin r, (c i : ℤ)) * s₀ →
            ∀ i : Fin r, s i = s₀) := rfl

/-- Unfolding equivalence for `AvoidsMultiBoundedStar`. -/
lemma avoidsMultiBoundedStar_iff {S : Finset ℤ} {rMax L : ℕ} :
    AvoidsMultiBoundedStar S rMax L ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ rMax → ∀ c : Fin r → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ L) →
        ∀ s : Fin r → ℤ, (∀ i, s i ∈ S) → ∀ s₀ ∈ S,
          ∑ i : Fin r, (c i : ℤ) * s i = (∑ i : Fin r, (c i : ℤ)) * s₀ →
            ∀ i : Fin r, s i = s₀ := Iff.rfl

private lemma sum_mul_eq_sum_mul_iff_centered {r : ℕ} (c : Fin r → ℕ) (s : Fin r → ℤ) (s₀ : ℤ) :
    ∑ i : Fin r, (c i : ℤ) * s i = (∑ i : Fin r, (c i : ℤ)) * s₀ ↔
      ∑ i : Fin r, (c i : ℤ) * (s i - s₀) = 0 := by
  have hsub : ∑ i : Fin r, (c i : ℤ) * (s i - s₀) =
      (∑ i : Fin r, (c i : ℤ) * s i) - (∑ i : Fin r, (c i : ℤ)) * s₀ := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsub, sub_eq_zero]

/-- Centered-difference characterization of `AvoidsMultiBoundedStar` via weighted zero-sum
deviations `∑ i, c i * (s i - s₀) = 0`. -/
lemma avoidsMultiBoundedStar_iff_centered {S : Finset ℤ} {rMax L : ℕ} :
    AvoidsMultiBoundedStar S rMax L ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ rMax →
        ∀ c : Fin r → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ L) →
          ∀ s : Fin r → ℤ, (∀ i, s i ∈ S) → ∀ s₀ ∈ S,
            ∑ i : Fin r, (c i : ℤ) * (s i - s₀) = 0 →
              ∀ i : Fin r, s i = s₀ := by
  refine ⟨fun h r hr1 hr2 c hc s hs s₀ hs₀ hz ↦ ?_, fun h r hr1 hr2 c hc s hs s₀ hs₀ heq ↦ ?_⟩
  · exact h hr1 hr2 c hc s hs s₀ hs₀ ((sum_mul_eq_sum_mul_iff_centered c s s₀).mpr hz)
  · exact h hr1 hr2 c hc s hs s₀ hs₀ ((sum_mul_eq_sum_mul_iff_centered c s s₀).mp heq)

/-- The empty set avoids all multi-term bounded-coefficient barycenter relations. -/
@[scoped simp]
lemma avoidsMultiBoundedStar_empty (rMax L : ℕ) :
    AvoidsMultiBoundedStar (∅ : Finset ℤ) rMax L :=
  fun _ _ _ _ _ _ _ s₀ hs₀ _ _ ↦ (Finset.notMem_empty s₀ hs₀).elim

/-- Every singleton `{a}` avoids all nontrivial multi-term bounded-coefficient relations. -/
@[scoped simp]
lemma avoidsMultiBoundedStar_singleton (a : ℤ) (rMax L : ℕ) :
    AvoidsMultiBoundedStar ({a} : Finset ℤ) rMax L := by
  intro r _ _ _ _ s hs s₀ hs₀ _ i
  rw [Finset.mem_singleton.mp (hs i), Finset.mem_singleton.mp hs₀]

/-- At arity bound `rMax = 0`, `AvoidsMultiBoundedStar` holds vacuously for every set `S`. -/
@[scoped simp]
lemma avoidsMultiBoundedStar_zero_left (S : Finset ℤ) (L : ℕ) : AvoidsMultiBoundedStar S 0 L :=
  fun _ hr1 hr0 ↦ by omega

/-- At coefficient bound `L = 0`, `AvoidsMultiBoundedStar` holds vacuously for every set `S`. -/
@[scoped simp]
lemma avoidsMultiBoundedStar_zero_right (S : Finset ℤ) (rMax : ℕ) :
    AvoidsMultiBoundedStar S rMax 0 := by
  intro r hr1 _ c hc
  have h0 := hc ⟨0, hr1⟩
  omega

/-- At arity bound `rMax = 1`, `AvoidsMultiBoundedStar` holds unconditionally for every set `S`
and every coefficient bound `L`. -/
@[scoped simp]
lemma avoidsMultiBoundedStar_one_left (S : Finset ℤ) (L : ℕ) :
    AvoidsMultiBoundedStar S 1 L := by
  intro r hr1 hr_le c hc s _ s₀ _ heq i
  have hr_eq : r = 1 := Nat.le_antisymm hr_le hr1
  subst hr_eq
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at heq
  have hc0_pos : (0 : ℤ) < (c 0 : ℤ) := Nat.cast_pos.mpr (hc 0).1
  exact mul_left_cancel₀ hc0_pos.ne' heq

/-- Subset heredity for `AvoidsMultiBoundedStar`. -/
lemma AvoidsMultiBoundedStar.subset {S₁ S₂ : Finset ℤ} {rMax L : ℕ}
    (hS₂ : AvoidsMultiBoundedStar S₂ rMax L) (hsub : S₁ ⊆ S₂) :
    AvoidsMultiBoundedStar S₁ rMax L :=
  fun _ hr1 hr2 c hc s hs s₀ hs₀ heq i ↦
    hS₂ hr1 hr2 c hc s (fun j ↦ hsub (hs j)) s₀ (hsub hs₀) heq i

/-- Simultaneous antitone monotonicity of `AvoidsMultiBoundedStar` in both `rMax` and `L`. -/
lemma AvoidsMultiBoundedStar.anti {S : Finset ℤ} {r₁ r₂ L₁ L₂ : ℕ}
    (h : AvoidsMultiBoundedStar S r₂ L₂) (hr : r₁ ≤ r₂) (hL : L₁ ≤ L₂) :
    AvoidsMultiBoundedStar S r₁ L₁ :=
  fun _ hr_pos hr_le c hc s hs s₀ hs₀ heq i ↦
    h hr_pos (hr_le.trans hr) c (fun j ↦ ⟨(hc j).1, (hc j).2.trans hL⟩) s hs s₀ hs₀ heq i

/-- Antitone monotonicity of `AvoidsMultiBoundedStar` in the maximum arity `rMax`. -/
lemma AvoidsMultiBoundedStar.anti_arity {S : Finset ℤ} {r₁ r₂ L : ℕ}
    (h : AvoidsMultiBoundedStar S r₂ L) (hr : r₁ ≤ r₂) :
    AvoidsMultiBoundedStar S r₁ L :=
  h.anti hr le_rfl

/-- Antitone monotonicity of `AvoidsMultiBoundedStar` in the coefficient bound `L`. -/
lemma AvoidsMultiBoundedStar.anti_coeff {S : Finset ℤ} {rMax L₁ L₂ : ℕ}
    (h : AvoidsMultiBoundedStar S rMax L₂) (hL : L₁ ≤ L₂) :
    AvoidsMultiBoundedStar S rMax L₁ :=
  h.anti le_rfl hL

private lemma sum_mul_affine_sub {r : ℕ} (c : Fin r → ℕ) (s : Fin r → ℤ) (s₀ u b : ℤ) :
    (∑ j : Fin r, (c j : ℤ) * (u * s j + b)) - (∑ j : Fin r, (c j : ℤ)) * (u * s₀ + b) =
      u * ((∑ j : Fin r, (c j : ℤ) * s j) - (∑ j : Fin r, (c j : ℤ)) * s₀) := by
  have hsum : ∑ j : Fin r, (c j : ℤ) * (u * s j + b) =
      u * (∑ j : Fin r, (c j : ℤ) * s j) + (∑ j : Fin r, (c j : ℤ)) * b := by
    calc ∑ j : Fin r, (c j : ℤ) * (u * s j + b)
        = ∑ j : Fin r, (u * ((c j : ℤ) * s j) + (c j : ℤ) * b) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = u * (∑ j : Fin r, (c j : ℤ) * s j) + (∑ j : Fin r, (c j : ℤ)) * b := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum]
  ring

/-- Forward invariance of `AvoidsMultiBoundedStar` under any nondegenerate affine map
`x ↦ u * x + b` with `u ≠ 0`. -/
lemma AvoidsMultiBoundedStar.image_affine {S : Finset ℤ} {rMax L : ℕ}
    (hS : AvoidsMultiBoundedStar S rMax L) {u : ℤ} (hu : u ≠ 0) (b : ℤ) :
    AvoidsMultiBoundedStar (S.image fun x ↦ u * x + b) rMax L := by
  intro r hr1 hr2 c hc s' hs' s₀' hs₀' heq i
  have hex : ∀ j : Fin r, ∃ x ∈ S, u * x + b = s' j := fun j ↦ Finset.mem_image.mp (hs' j)
  choose s hs hmap using hex
  obtain ⟨s₀, hs₀, hmap₀⟩ := Finset.mem_image.mp hs₀'
  have hscaled : u * ((∑ j : Fin r, (c j : ℤ) * s j) - (∑ j : Fin r, (c j : ℤ)) * s₀) = 0 := by
    rw [← sum_mul_affine_sub c s s₀ u b]
    simp_rw [hmap, hmap₀]
    exact sub_eq_zero.mpr heq
  have hinner : ∑ j : Fin r, (c j : ℤ) * s j = (∑ j : Fin r, (c j : ℤ)) * s₀ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left hu)
  rw [← hmap i, ← hmap₀, hS hr1 hr2 c hc s hs s₀ hs₀ hinner i]

/-- Exact invariance of `AvoidsMultiBoundedStar` under any nondegenerate affine transformation
`x ↦ u * x + b` (`u ≠ 0`). -/
theorem avoidsMultiBoundedStar_image_affine_iff {S : Finset ℤ} {rMax L : ℕ}
    {u : ℤ} (hu : u ≠ 0) (b : ℤ) :
    AvoidsMultiBoundedStar (S.image fun x ↦ u * x + b) rMax L ↔
      AvoidsMultiBoundedStar S rMax L := by
  refine ⟨fun himg r hr1 hr2 c hc s hs s₀ hs₀ heq i ↦ ?_, fun hS ↦ hS.image_affine hu b⟩
  let f : ℤ → ℤ := fun x ↦ u * x + b
  have hmem : ∀ j : Fin r, f (s j) ∈ S.image f := fun j ↦ Finset.mem_image_of_mem f (hs j)
  have hmem₀ : f s₀ ∈ S.image f := Finset.mem_image_of_mem f hs₀
  have heq_f : ∑ j : Fin r, (c j : ℤ) * f (s j) = (∑ j : Fin r, (c j : ℤ)) * f s₀ := by
    apply sub_eq_zero.mp
    dsimp only [f]
    rw [sum_mul_affine_sub, sub_eq_zero.mpr heq, mul_zero]
  have hfi : f (s i) = f s₀ := himg hr1 hr2 c hc (fun j ↦ f (s j)) hmem (f s₀) hmem₀ heq_f i
  dsimp only [f] at hfi
  exact mul_left_cancel₀ hu (add_right_cancel hfi)

/-- Translation invariance of `AvoidsMultiBoundedStar` under `x ↦ x + b`. -/
lemma avoidsMultiBoundedStar_image_add_right_iff (S : Finset ℤ) (rMax L : ℕ) (b : ℤ) :
    AvoidsMultiBoundedStar (S.image fun x ↦ x + b) rMax L ↔
      AvoidsMultiBoundedStar S rMax L := by
  have hfun : (fun x : ℤ ↦ x + b) = fun x : ℤ ↦ (1 : ℤ) * x + b := funext fun _ ↦ by ring
  rw [hfun]
  exact avoidsMultiBoundedStar_image_affine_iff one_ne_zero b

/-- Nonzero dilation invariance of `AvoidsMultiBoundedStar` under `x ↦ u * x` (`u ≠ 0`). -/
lemma avoidsMultiBoundedStar_image_mul_left_iff {S : Finset ℤ} {rMax L : ℕ}
    {u : ℤ} (hu : u ≠ 0) :
    AvoidsMultiBoundedStar (S.image fun x ↦ u * x) rMax L ↔
      AvoidsMultiBoundedStar S rMax L := by
  have hfun : (fun x : ℤ ↦ u * x) = fun x : ℤ ↦ u * x + 0 := funext fun _ ↦ by ring
  rw [hfun]
  exact avoidsMultiBoundedStar_image_affine_iff hu 0

/-- Reflection invariance of `AvoidsMultiBoundedStar` under `x ↦ -x`. -/
lemma avoidsMultiBoundedStar_image_neg_iff (S : Finset ℤ) (rMax L : ℕ) :
    AvoidsMultiBoundedStar (S.image fun x ↦ -x) rMax L ↔
      AvoidsMultiBoundedStar S rMax L := by
  have hfun : (fun x : ℤ ↦ -x) = fun x : ℤ ↦ (-1 : ℤ) * x + 0 := funext fun _ ↦ by ring
  rw [hfun]
  exact avoidsMultiBoundedStar_image_affine_iff (by norm_num) 0

/-- Specialization of `AvoidsMultiBoundedStar` at `2 ≤ rMax` to three-variable bounded-coefficient
barycenter equations `c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃`. -/
lemma AvoidsMultiBoundedStar.eq_of_three_var {S : Finset ℤ} {rMax L : ℕ}
    (hS : AvoidsMultiBoundedStar S rMax L) (hr : 2 ≤ rMax)
    {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁ ∧ c₁ ≤ L) (hc₂ : 1 ≤ c₂ ∧ c₂ ≤ L)
    {s₁ s₂ s₃ : ℤ} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hs₃ : s₃ ∈ S)
    (heq : (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ : ℤ) + (c₂ : ℤ)) * s₃) :
    s₁ = s₃ ∧ s₂ = s₃ := by
  let c : Fin 2 → ℕ := fun i ↦ if i = 0 then c₁ else c₂
  let s : Fin 2 → ℤ := fun i ↦ if i = 0 then s₁ else s₂
  have hc : ∀ i : Fin 2, 1 ≤ c i ∧ c i ≤ L := Fin.cases hc₁ (fun _ ↦ hc₂)
  have hs : ∀ i : Fin 2, s i ∈ S := Fin.cases hs₁ (fun _ ↦ hs₂)
  have hsum : ∑ i : Fin 2, (c i : ℤ) * s i = (∑ i : Fin 2, (c i : ℤ)) * s₃ := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simpa [c, s] using heq
  exact ⟨hS (by decide) hr c hc s hs s₃ hs₃ hsum 0,
    hS (by decide) hr c hc s hs s₃ hs₃ hsum 1⟩

/-- Exact characterization of `AvoidsMultiBoundedStar S 2 L` by three-variable bounded-coefficient
barycenter equations `c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` (`1 ≤ c₁, c₂ ≤ L`). -/
theorem avoidsMultiBoundedStar_two_iff {S : Finset ℤ} {L : ℕ} :
    AvoidsMultiBoundedStar S 2 L ↔
      ∀ ⦃c₁ c₂ : ℕ⦄, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        ∀ ⦃s₁ s₂ s₃ : ℤ⦄, s₁ ∈ S → s₂ ∈ S → s₃ ∈ S →
          (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ : ℤ) + (c₂ : ℤ)) * s₃ →
            s₁ = s₃ ∧ s₂ = s₃ := by
  constructor
  · intro hS c₁ c₂ hc₁_lo hc₁_hi hc₂_lo hc₂_hi s₁ s₂ s₃ hs₁ hs₂ hs₃ heq
    exact hS.eq_of_three_var le_rfl ⟨hc₁_lo, hc₁_hi⟩ ⟨hc₂_lo, hc₂_hi⟩ hs₁ hs₂ hs₃ heq
  · intro htwo r hr1 hr2 c hc s hs s₀ hs₀ heq i
    have hr_cases : r = 1 ∨ r = 2 := by omega
    rcases hr_cases with rfl | rfl
    · exact avoidsMultiBoundedStar_one_left S L le_rfl le_rfl c hc s hs s₀ hs₀ heq i
    · rw [Fin.sum_univ_two, Fin.sum_univ_two] at heq
      have hpair := htwo (hc 0).1 (hc 0).2 (hc 1).1 (hc 1).2 (hs 0) (hs 1) hs₀ heq
      refine Fin.cases hpair.1 (fun j ↦ ?_) i
      rw [Subsingleton.elim j 0]
      exact hpair.2

/-- Exact characterization of `AvoidsMultiBoundedStar S 2 1` as avoidance of nontrivial three-term
arithmetic progressions `s₁ + s₂ = 2 * s₃`. -/
theorem avoidsMultiBoundedStar_two_one_iff {S : Finset ℤ} :
    AvoidsMultiBoundedStar S 2 1 ↔
      ∀ ⦃s₁ s₂ s₃ : ℤ⦄, s₁ ∈ S → s₂ ∈ S → s₃ ∈ S →
        s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃ := by
  rw [avoidsMultiBoundedStar_two_iff]
  constructor
  · intro h s₁ s₂ s₃ hs₁ hs₂ hs₃ heq
    refine h le_rfl le_rfl le_rfl le_rfl hs₁ hs₂ hs₃ ?_
    push_cast
    linarith
  · intro h c₁ c₂ hc₁_lo hc₁_hi hc₂_lo hc₂_hi s₁ s₂ s₃ hs₁ hs₂ hs₃ heq
    have hc₁_eq : c₁ = 1 := Nat.le_antisymm hc₁_hi hc₁_lo
    have hc₂_eq : c₂ = 1 := Nat.le_antisymm hc₂_hi hc₂_lo
    subst hc₁_eq
    subst hc₂_eq
    push_cast at heq
    exact h hs₁ hs₂ hs₃ (by linarith)

/-! ### 2. Total-Weight Barycenter Relations and Multiplicity Equivalence -/

/-- A finite integer set `S` avoids nontrivial positive-coefficient barycenter relations of total
weight at most `M` if for every `r ≥ 1`, every positive weight vector `c : Fin r → ℕ` satisfying
`∀ i, 1 ≤ c i` and `∑ i, c i ≤ M`, and all elements `s i, s₀ ∈ S`, the relation
`∑ i, c i * s i = (∑ i, c i) * s₀` forces `s i = s₀` for all `i`. -/
def AvoidsTotalWeightStar (S : Finset ℤ) (M : ℕ) : Prop :=
  ∀ ⦃r : ℕ⦄, 1 ≤ r →
    ∀ c : Fin r → ℕ, (∀ i, 1 ≤ c i) → ∑ i : Fin r, c i ≤ M →
      ∀ s : Fin r → ℤ, (∀ i, s i ∈ S) → ∀ s₀ ∈ S,
        ∑ i : Fin r, (c i : ℤ) * s i = (∑ i : Fin r, (c i : ℤ)) * s₀ →
          ∀ i : Fin r, s i = s₀

/-- Definitional equality for `AvoidsTotalWeightStar`. -/
lemma avoidsTotalWeightStar_def (S : Finset ℤ) (M : ℕ) :
    AvoidsTotalWeightStar S M =
      (∀ ⦃r : ℕ⦄, 1 ≤ r →
        ∀ c : Fin r → ℕ, (∀ i, 1 ≤ c i) → ∑ i : Fin r, c i ≤ M →
          ∀ s : Fin r → ℤ, (∀ i, s i ∈ S) → ∀ s₀ ∈ S,
            ∑ i : Fin r, (c i : ℤ) * s i = (∑ i : Fin r, (c i : ℤ)) * s₀ →
              ∀ i : Fin r, s i = s₀) :=
  rfl

/-- Unfolding equivalence for `AvoidsTotalWeightStar`. -/
lemma avoidsTotalWeightStar_iff {S : Finset ℤ} {M : ℕ} :
    AvoidsTotalWeightStar S M ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r →
        ∀ c : Fin r → ℕ, (∀ i, 1 ≤ c i) → ∑ i : Fin r, c i ≤ M →
          ∀ s : Fin r → ℤ, (∀ i, s i ∈ S) → ∀ s₀ ∈ S,
            ∑ i : Fin r, (c i : ℤ) * s i = (∑ i : Fin r, (c i : ℤ)) * s₀ →
              ∀ i : Fin r, s i = s₀ :=
  Iff.rfl

/-- The empty set avoids total-weight barycenter relations at every weight bound `M`. -/
@[scoped simp]
lemma avoidsTotalWeightStar_empty (M : ℕ) :
    AvoidsTotalWeightStar (∅ : Finset ℤ) M :=
  fun _ _ _ _ _ _ _ s₀ hs₀ _ _ ↦ (Finset.notMem_empty s₀ hs₀).elim

/-- Every singleton `{a}` avoids nontrivial total-weight barycenter relations at every `M`. -/
@[scoped simp]
lemma avoidsTotalWeightStar_singleton (a : ℤ) (M : ℕ) :
    AvoidsTotalWeightStar ({a} : Finset ℤ) M := by
  intro r _ _ _ _ s hs s₀ hs₀ _ i
  rw [Finset.mem_singleton.mp (hs i), Finset.mem_singleton.mp hs₀]

/-- At weight bound `M = 0`, `AvoidsTotalWeightStar` holds vacuously for every set `S`. -/
@[scoped simp]
lemma avoidsTotalWeightStar_zero (S : Finset ℤ) :
    AvoidsTotalWeightStar S 0 := by
  intro r hr1 c hc hsum
  have hpos : 1 ≤ ∑ i : Fin r, c i :=
    (hc ⟨0, hr1⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  omega

/-- At weight bound `M = 1`, `AvoidsTotalWeightStar` holds unconditionally for every set `S`. -/
@[scoped simp]
lemma avoidsTotalWeightStar_one (S : Finset ℤ) :
    AvoidsTotalWeightStar S 1 := by
  intro r hr1 c hc hsum s hs s₀ hs₀ heq i
  have hr_le : r ≤ 1 := by
    calc r = ∑ _j : Fin r, 1 := by simp
      _ ≤ ∑ j : Fin r, c j := Finset.sum_le_sum fun j _ ↦ hc j
      _ ≤ 1 := hsum
  have hc_le : ∀ j : Fin r, 1 ≤ c j ∧ c j ≤ 1 := fun j ↦
    ⟨hc j, (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum⟩
  exact avoidsMultiBoundedStar_one_left S 1 hr1 hr_le c hc_le s hs s₀ hs₀ heq i

/-- Subset heredity for `AvoidsTotalWeightStar`. -/
lemma AvoidsTotalWeightStar.subset {S₁ S₂ : Finset ℤ} {M : ℕ}
    (hS₂ : AvoidsTotalWeightStar S₂ M) (hsub : S₁ ⊆ S₂) :
    AvoidsTotalWeightStar S₁ M :=
  fun _ hr1 c hc hsum s hs s₀ hs₀ heq i ↦
    hS₂ hr1 c hc hsum s (fun j ↦ hsub (hs j)) s₀ (hsub hs₀) heq i

/-- Antitone monotonicity of `AvoidsTotalWeightStar` in the total weight bound `M`. -/
lemma AvoidsTotalWeightStar.anti {S : Finset ℤ} {M₁ M₂ : ℕ}
    (h : AvoidsTotalWeightStar S M₂) (hM : M₁ ≤ M₂) :
    AvoidsTotalWeightStar S M₁ :=
  fun _ hr1 c hc hsum s hs s₀ hs₀ heq i ↦ h hr1 c hc (hsum.trans hM) s hs s₀ hs₀ heq i

/-- Exact multiplicity equivalence: `AvoidsTotalWeightStar S M` holds if and only if `S` avoids
unit-weight (`L = 1`) multi-term barycenter relations up to arity `M`
(`AvoidsMultiBoundedStar S M 1`), obtained by replicating each `s i` with multiplicity `c i` over
`Σ i : Fin r, Fin (c i)`. -/
theorem avoidsTotalWeightStar_iff_avoidsMultiBoundedStar_one {S : Finset ℤ} {M : ℕ} :
    AvoidsTotalWeightStar S M ↔ AvoidsMultiBoundedStar S M 1 := by
  constructor
  · intro hW r hr1 hrM c hc s hs s₀ hs₀ heq i
    have hsum : ∑ j : Fin r, c j ≤ M := by
      calc ∑ j : Fin r, c j ≤ ∑ _j : Fin r, 1 := Finset.sum_le_sum fun j _ ↦ (hc j).2
        _ = r := by simp
        _ ≤ M := hrM
    exact hW hr1 c (fun j ↦ (hc j).1) hsum s hs s₀ hs₀ heq i
  · intro hU r hr1 c hc hsum s hs s₀ hs₀ heq i
    set W : ℕ := ∑ j : Fin r, c j
    have hW_pos : 1 ≤ W :=
      (hc ⟨0, hr1⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
    have hcard : Fintype.card (Σ j : Fin r, Fin (c j)) = W := by simp [W]
    let e : (Σ j : Fin r, Fin (c j)) ≃ Fin W := Fintype.equivFinOfCardEq hcard
    let t : Fin W → ℤ := fun k ↦ s (e.symm k).1
    have ht_mem : ∀ k : Fin W, t k ∈ S := fun k ↦ hs (e.symm k).1
    have hc_unit : ∀ _k : Fin W, 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 1 := fun _ ↦ ⟨le_rfl, le_rfl⟩
    have hsum_t :
        ∑ k : Fin W, ((1 : ℕ) : ℤ) * t k = (∑ k : Fin W, ((1 : ℕ) : ℤ)) * s₀ := by
      have hlhs : ∑ k : Fin W, ((1 : ℕ) : ℤ) * t k = ∑ j : Fin r, (c j : ℤ) * s j := by
        calc ∑ k : Fin W, ((1 : ℕ) : ℤ) * t k
            = ∑ k : Fin W, s (e.symm k).1 := by simp [t]
          _ = ∑ p : (Σ j : Fin r, Fin (c j)), s p.1 :=
                Equiv.sum_comp e.symm (fun p : (Σ j : Fin r, Fin (c j)) ↦ s p.1)
          _ = ∑ j : Fin r, ∑ _u : Fin (c j), s j := by
                simpa using
                  (Finset.sum_sigma' (Finset.univ : Finset (Fin r))
                    (fun j ↦ (Finset.univ : Finset (Fin (c j))))
                    (fun j _ ↦ s j)).symm
          _ = ∑ j : Fin r, (c j : ℤ) * s j := Finset.sum_congr rfl fun j _ ↦ by simp
      have hrhs : (∑ k : Fin W, ((1 : ℕ) : ℤ)) = ∑ j : Fin r, (c j : ℤ) := by simp [W]
      rw [hlhs, hrhs]
      exact heq
    have ht_eq : ∀ k : Fin W, t k = s₀ := hU hW_pos hsum (fun _ ↦ 1) hc_unit t ht_mem s₀ hs₀ hsum_t
    let p : Σ j : Fin r, Fin (c j) := ⟨i, ⟨0, hc i⟩⟩
    simpa [t, p] using ht_eq (e p)

/-- When `rMax = M` and `L = M`, `AvoidsMultiBoundedStar S M M` implies
`AvoidsTotalWeightStar S M`, since `∀ i, 1 ≤ c i` and `∑ i, c i ≤ M` force `r ≤ M` and `c i ≤ M`. -/
lemma AvoidsMultiBoundedStar.avoidsTotalWeightStar {S : Finset ℤ} {M : ℕ}
    (hS : AvoidsMultiBoundedStar S M M) :
    AvoidsTotalWeightStar S M := by
  intro r hr1 c hc hsum s hs s₀ hs₀ heq i
  have hrM : r ≤ M := by
    calc r = ∑ _j : Fin r, 1 := by simp
      _ ≤ ∑ j : Fin r, c j := Finset.sum_le_sum fun j _ ↦ hc j
      _ ≤ M := hsum
  have hcM : ∀ j : Fin r, 1 ≤ c j ∧ c j ≤ M := fun j ↦
    ⟨hc j, (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum⟩
  exact hS hr1 hrM c hcM s hs s₀ hs₀ heq i

/-- Avoiding total-weight barycenter relations up to `rMax * L` implies
`AvoidsMultiBoundedStar S rMax L`, since `r ≤ rMax` and `c i ≤ L` yield `∑ i, c i ≤ rMax * L`. -/
lemma AvoidsTotalWeightStar.avoidsMultiBoundedStar {S : Finset ℤ} {rMax L : ℕ}
    (hS : AvoidsTotalWeightStar S (rMax * L)) :
    AvoidsMultiBoundedStar S rMax L := by
  intro r hr1 hr_le c hc s hs s₀ hs₀ heq i
  have hsum : ∑ j : Fin r, c j ≤ rMax * L := by
    calc ∑ j : Fin r, c j ≤ ∑ _j : Fin r, L := Finset.sum_le_sum fun j _ ↦ (hc j).2
      _ = r * L := by simp
      _ ≤ rMax * L := Nat.mul_le_mul_right L hr_le
  exact hS hr1 c (fun j ↦ (hc j).1) hsum s hs s₀ hs₀ heq i

/-- Avoiding `(rMax * L)`-term unit-weight relations implies `AvoidsMultiBoundedStar S rMax L`. -/
lemma AvoidsMultiBoundedStar.of_mul_arity_one {S : Finset ℤ} {rMax L : ℕ}
    (hS : AvoidsMultiBoundedStar S (rMax * L) 1) :
    AvoidsMultiBoundedStar S rMax L :=
  (avoidsTotalWeightStar_iff_avoidsMultiBoundedStar_one.mpr hS).avoidsMultiBoundedStar

/-- Two-sided sandwich linking `AvoidsTotalWeightStar` and `AvoidsMultiBoundedStar` at `(M, M)`
and `(M, 1)`. -/
theorem avoidsTotalWeightStar_sandwich {S : Finset ℤ} {M : ℕ} :
    (AvoidsTotalWeightStar S (M * M) → AvoidsMultiBoundedStar S M M) ∧
      (AvoidsMultiBoundedStar S M M → AvoidsTotalWeightStar S M) ∧
      (AvoidsTotalWeightStar S M ↔ AvoidsMultiBoundedStar S M 1) :=
  ⟨AvoidsTotalWeightStar.avoidsMultiBoundedStar,
    AvoidsMultiBoundedStar.avoidsTotalWeightStar,
    avoidsTotalWeightStar_iff_avoidsMultiBoundedStar_one⟩

/-- Exact affine invariance of `AvoidsTotalWeightStar` under `x ↦ u * x + b` (`u ≠ 0`). -/
theorem avoidsTotalWeightStar_image_affine_iff {S : Finset ℤ} {M : ℕ}
    {u : ℤ} (hu : u ≠ 0) (b : ℤ) :
    AvoidsTotalWeightStar (S.image fun x ↦ u * x + b) M ↔
      AvoidsTotalWeightStar S M := by
  rw [avoidsTotalWeightStar_iff_avoidsMultiBoundedStar_one,
    avoidsTotalWeightStar_iff_avoidsMultiBoundedStar_one]
  exact avoidsMultiBoundedStar_image_affine_iff hu b

/-! ### 3. Self-Contained Carry-Free Base-`B` Sphere Shell Construction -/

/-- The discrete Euclidean sphere shell in `{0, ..., m - 1}^d` of squared radius `R`. -/
def multiDigitShell (d m R : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range m).filter
    fun v ↦ ∑ j : Fin d, v j ^ 2 = R

/-- Shifted base-`B` digit evaluation `v ↦ 1 + ∑ j : Fin d, v j * B ^ j` into `ℤ`. -/
def multiDigitEncode (d B : ℕ) (v : Fin d → ℕ) : ℤ :=
  (1 : ℤ) + ∑ j : Fin d, (v j : ℤ) * (B : ℤ) ^ j.val

/-- The shifted base-`B` integer image of the discrete sphere shell `multiDigitShell d m R`. -/
def multiDigitShellImage (d m R B : ℕ) : Finset ℤ :=
  (multiDigitShell d m R).image (multiDigitEncode d B)

/-- Exact expansion of `multiDigitShellImage` as the base-`B` image of the filtered digit box. -/
lemma multiDigitShellImage_eq_image (d m R B : ℕ) :
    multiDigitShellImage d m R B =
      (((Fintype.piFinset fun _ : Fin d ↦ Finset.range m).filter
        fun v ↦ ∑ j : Fin d, v j ^ 2 = R).image
          fun v ↦ (1 : ℤ) + ∑ j : Fin d, (v j : ℤ) * (B : ℤ) ^ j.val) :=
  rfl

/-- Membership characterization for `multiDigitShell`. -/
@[scoped simp]
lemma mem_multiDigitShell {d m R : ℕ} {v : Fin d → ℕ} :
    v ∈ multiDigitShell d m R ↔ (∀ j : Fin d, v j < m) ∧ ∑ j : Fin d, v j ^ 2 = R := by
  simp [multiDigitShell, Fintype.mem_piFinset]

/-- Definitional unfolding of `multiDigitEncode`. -/
lemma multiDigitEncode_def (d B : ℕ) (v : Fin d → ℕ) :
    multiDigitEncode d B v = (1 : ℤ) + ∑ j : Fin d, (v j : ℤ) * (B : ℤ) ^ j.val :=
  rfl

/-- In dimension `d = 0`, `multiDigitEncode 0 B v = 1`. -/
@[scoped simp]
lemma multiDigitEncode_zero_dim (B : ℕ) (v : Fin 0 → ℕ) : multiDigitEncode 0 B v = 1 := by
  simp [multiDigitEncode]

/-- For `1 ≤ m`, the zero vector belongs to `multiDigitShell d m 0`. -/
lemma zero_mem_multiDigitShell_zero (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (fun _ : Fin d ↦ 0) ∈ multiDigitShell d m 0 :=
  mem_multiDigitShell.mpr ⟨fun _ ↦ hm, by simp⟩

/-- For `1 ≤ m`, `(1 : ℤ)` belongs to `multiDigitShellImage d m 0 B`. -/
lemma one_mem_multiDigitShellImage_zero (d B : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℤ) ∈ multiDigitShellImage d m 0 B :=
  Finset.mem_image.mpr ⟨fun _ ↦ 0, zero_mem_multiDigitShell_zero d hm, by simp [multiDigitEncode]⟩

/-- At `m = 0` and positive dimension `1 ≤ d`, `multiDigitShell d 0 R` is empty. -/
lemma multiDigitShell_zero_digit {d : ℕ} (hd : 1 ≤ d) (R : ℕ) :
    multiDigitShell d 0 R = ∅ := by
  ext v
  simp only [mem_multiDigitShell, Finset.notMem_empty, iff_false, not_and]
  exact fun hv ↦ (Nat.not_lt_zero _ (hv ⟨0, hd⟩)).elim

/-- Self-contained carry-free signed-digit uniqueness: if `∑ j : Fin d, z j * B ^ j = 0` and
`|z j| < B` for every `j : Fin d`, then every signed digit `z j` vanishes. -/
private lemma eq_zero_of_signed_digit_sum_eq_zero :
    ∀ {d B : ℕ} {z : Fin d → ℤ},
      (∀ j : Fin d, |z j| < (B : ℤ)) →
        ∑ j : Fin d, z j * (B : ℤ) ^ j.val = 0 →
          ∀ j : Fin d, z j = 0
  | 0, _, _, _, _, j => Fin.elim0 j
  | d + 1, B, z, hz, hsum, j => by
      have hB_pos : (0 : ℤ) < (B : ℤ) := lt_of_le_of_lt (abs_nonneg (z 0)) (hz 0)
      let tail : ℤ := ∑ k : Fin d, z k.succ * (B : ℤ) ^ k.val
      have hsplit : ∑ k : Fin (d + 1), z k * (B : ℤ) ^ k.val = z 0 + (B : ℤ) * tail := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
        congr 1
        dsimp only [tail]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit] at hsum
      have hdvd : (B : ℤ) ∣ z 0 := ⟨-tail, by linarith⟩
      have hz0 : z 0 = 0 := by
        rcases lt_trichotomy (z 0) 0 with hneg | hz_eq | hpos
        · have hle : (B : ℤ) ≤ -z 0 := Int.le_of_dvd (neg_pos.mpr hneg) hdvd.neg_right
          have hlt : -z 0 < (B : ℤ) := by simpa [abs_of_neg hneg] using hz 0
          omega
        · exact hz_eq
        · have hle : (B : ℤ) ≤ z 0 := Int.le_of_dvd hpos hdvd
          have hlt : z 0 < (B : ℤ) := by simpa [abs_of_pos hpos] using hz 0
          omega
      have htail_zero : tail = 0 :=
        (mul_eq_zero.mp (by linarith : (B : ℤ) * tail = 0)).resolve_left hB_pos.ne'
      have hrec : ∀ k : Fin d, z k.succ = 0 :=
        eq_zero_of_signed_digit_sum_eq_zero (fun k ↦ hz k.succ) htail_zero
      exact Fin.cases hz0 hrec j

/-- Every encoded vector `multiDigitEncode d B v` is at least `1`. -/
lemma one_le_multiDigitEncode (d B : ℕ) (v : Fin d → ℕ) :
    (1 : ℤ) ≤ multiDigitEncode d B v := by
  rw [multiDigitEncode_def]
  have hsum_nonneg : (0 : ℤ) ≤ ∑ j : Fin d, (v j : ℤ) * (B : ℤ) ^ j.val :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- Whenever `m ≤ B` and every coordinate satisfies `v j < m`, `multiDigitEncode d B v ≤ B ^ d`. -/
lemma multiDigitEncode_le_pow :
    ∀ {d m B : ℕ} {v : Fin d → ℕ},
      m ≤ B → (∀ j : Fin d, v j < m) → multiDigitEncode d B v ≤ (B : ℤ) ^ d
  | 0, _, _, _, _, _ => by simp [multiDigitEncode]
  | d + 1, m, B, v, hmB, hv => by
      have hv0_lt_B : v 0 < B := lt_of_lt_of_le (hv 0) hmB
      have hv0_le : (1 : ℤ) + (v 0 : ℤ) ≤ (B : ℤ) := by omega
      have hrec : multiDigitEncode d B (fun k : Fin d ↦ v k.succ) ≤ (B : ℤ) ^ d :=
        multiDigitEncode_le_pow hmB (fun k ↦ hv k.succ)
      rw [multiDigitEncode_def] at hrec ⊢
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      have hfactor : ∑ k : Fin d, (v k.succ : ℤ) * ((B : ℤ) * (B : ℤ) ^ k.val) =
          (B : ℤ) * ∑ k : Fin d, (v k.succ : ℤ) * (B : ℤ) ^ k.val := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor]
      have htail_le : ∑ k : Fin d, (v k.succ : ℤ) * (B : ℤ) ^ k.val ≤ (B : ℤ) ^ d - 1 := by
        linarith
      have hmul_le : (B : ℤ) * ∑ k : Fin d, (v k.succ : ℤ) * (B : ℤ) ^ k.val ≤
          (B : ℤ) * ((B : ℤ) ^ d - 1) :=
        mul_le_mul_of_nonneg_left htail_le (Nat.cast_nonneg B)
      have hpow_eq : (B : ℤ) + (B : ℤ) * ((B : ℤ) ^ d - 1) = (B : ℤ) ^ (d + 1) := by
        rw [pow_succ']
        ring
      linarith

/-- When `m ≤ B`, `multiDigitEncode d B` is injective on the digit box `{0, ..., m - 1}^d`. -/
lemma injOn_multiDigitEncode_piFinset {d m B : ℕ} (hmB : m ≤ B) :
    Set.InjOn (multiDigitEncode d B)
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range m : Set (Fin d → ℕ)) := by
  intro u hu v hv heq
  have hu_lt : ∀ j : Fin d, u j < m := by simpa [Fintype.mem_piFinset] using hu
  have hv_lt : ∀ j : Fin d, v j < m := by simpa [Fintype.mem_piFinset] using hv
  let z : Fin d → ℤ := fun j ↦ (u j : ℤ) - (v j : ℤ)
  have hz_lt : ∀ j : Fin d, |z j| < (B : ℤ) := by
    intro j
    have huB : u j < B := lt_of_lt_of_le (hu_lt j) hmB
    have hvB : v j < B := lt_of_lt_of_le (hv_lt j) hmB
    dsimp only [z]
    rw [abs_lt]
    omega
  have hz_sum : ∑ j : Fin d, z j * (B : ℤ) ^ j.val = 0 := by
    have hdiff : multiDigitEncode d B u - multiDigitEncode d B v = 0 := sub_eq_zero.mpr heq
    rw [multiDigitEncode_def, multiDigitEncode_def, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib] at hdiff
    convert hdiff using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [z]
    ring
  have hz_zero : ∀ j : Fin d, z j = 0 := eq_zero_of_signed_digit_sum_eq_zero hz_lt hz_sum
  funext j
  have hj := hz_zero j
  dsimp only [z] at hj
  omega


/-- When `m ≤ B`, `multiDigitEncode d B` is injective on `multiDigitShell d m R`. -/
lemma injOn_multiDigitEncode_multiDigitShell {d m R B : ℕ} (hmB : m ≤ B) :
    Set.InjOn (multiDigitEncode d B) (multiDigitShell d m R : Set (Fin d → ℕ)) :=
  (injOn_multiDigitEncode_piFinset hmB).mono fun _ hv ↦ (Finset.mem_filter.mp hv).1

/-- Whenever `m ≤ B`, the sphere shell image `multiDigitShellImage d m R B` is contained in the
discrete interval `Finset.Icc (1 : ℤ) (B ^ d)`. -/
theorem multiDigitShellImage_subset_Icc {d m R B : ℕ} (hmB : m ≤ B) :
    multiDigitShellImage d m R B ⊆ Finset.Icc (1 : ℤ) ((B : ℤ) ^ d) := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_Icc]
  exact ⟨one_le_multiDigitEncode d B v, multiDigitEncode_le_pow hmB (mem_multiDigitShell.mp hv).1⟩

/-- Whenever `m ≤ B`, `multiDigitShellImage d m R B` has exact cardinality equal to the discrete
sphere shell size `#(multiDigitShell d m R)`. -/
theorem card_multiDigitShellImage {d m R B : ℕ} (hmB : m ≤ B) :
    #(multiDigitShellImage d m R B) = #(multiDigitShell d m R) :=
  Finset.card_image_of_injOn (injOn_multiDigitEncode_multiDigitShell hmB)

/-- **Carry-free sphere shell theorem for total-weight barycenter relations**: whenever `1 ≤ m`
and `M * (m - 1) < B`, `multiDigitShellImage d m R B` avoids all nontrivial positive-weight
barycenter relations of total weight at most `M`. -/
theorem avoidsTotalWeightStar_multiDigitShellImage {d m R B M : ℕ}
    (hm : 1 ≤ m) (hcarry : M * (m - 1) < B) :
    AvoidsTotalWeightStar (multiDigitShellImage d m R B) M := by
  intro r hr1 c hc hW s hs s₀ hs₀ heq i₀
  have hex : ∀ i : Fin r, ∃ v ∈ multiDigitShell d m R, multiDigitEncode d B v = s i :=
    fun i ↦ Finset.mem_image.mp (hs i)
  choose v hv_mem hv_enc using hex
  obtain ⟨v₀, hv₀_mem, hv₀_enc⟩ := Finset.mem_image.mp hs₀
  let z : Fin d → ℤ := fun j ↦ ∑ i : Fin r, (c i : ℤ) * ((v i j : ℤ) - (v₀ j : ℤ))
  have hz_sum_pow : ∑ j : Fin d, z j * (B : ℤ) ^ j.val = 0 := by
    have henc_zero :
        ∑ i : Fin r, (c i : ℤ) * (multiDigitEncode d B (v i) - multiDigitEncode d B v₀) = 0 := by
      simp_rw [hv_enc, hv₀_enc]
      exact (sum_mul_eq_sum_mul_iff_centered c s s₀).mp heq
    have hexpand : ∀ i : Fin r,
        multiDigitEncode d B (v i) - multiDigitEncode d B v₀ =
          ∑ j : Fin d, ((v i j : ℤ) - (v₀ j : ℤ)) * (B : ℤ) ^ j.val := by
      intro i
      rw [multiDigitEncode_def, multiDigitEncode_def, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc ∑ j : Fin d, z j * (B : ℤ) ^ j.val
        = ∑ j : Fin d, ∑ i : Fin r,
            (c i : ℤ) * (((v i j : ℤ) - (v₀ j : ℤ)) * (B : ℤ) ^ j.val) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [z]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin r, (c i : ℤ) *
            ∑ j : Fin d, ((v i j : ℤ) - (v₀ j : ℤ)) * (B : ℤ) ^ j.val := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin r, (c i : ℤ) * (multiDigitEncode d B (v i) - multiDigitEncode d B v₀) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hexpand i]
      _ = 0 := henc_zero
  have hz_lt : ∀ j : Fin d, |z j| < (B : ℤ) := by
    intro j
    have hdiff_le : ∀ i : Fin r, |(v i j : ℤ) - (v₀ j : ℤ)| ≤ ((m - 1 : ℕ) : ℤ) := by
      intro i
      have h1 : v i j < m := (mem_multiDigitShell.mp (hv_mem i)).1 j
      have h2 : v₀ j < m := (mem_multiDigitShell.mp hv₀_mem).1 j
      rw [abs_le]
      omega
    have habs_le : |z j| ≤ ((M * (m - 1) : ℕ) : ℤ) := by
      calc |z j|
          ≤ ∑ i : Fin r, |(c i : ℤ) * ((v i j : ℤ) - (v₀ j : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin r, (c i : ℤ) * |(v i j : ℤ) - (v₀ j : ℤ)| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ∑ i : Fin r, (c i : ℤ) * ((m - 1 : ℕ) : ℤ) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hdiff_le i) (Nat.cast_nonneg _)
        _ = (∑ i : Fin r, (c i : ℤ)) * ((m - 1 : ℕ) : ℤ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (M : ℤ) * ((m - 1 : ℕ) : ℤ) := by
            have hW_int : ∑ i : Fin r, (c i : ℤ) ≤ (M : ℤ) := by exact_mod_cast hW
            exact mul_le_mul_of_nonneg_right hW_int (Nat.cast_nonneg _)
        _ = ((M * (m - 1) : ℕ) : ℤ) := (Nat.cast_mul M (m - 1)).symm
    have hlt_B : ((M * (m - 1) : ℕ) : ℤ) < (B : ℤ) := by exact_mod_cast hcarry
    exact lt_of_le_of_lt habs_le hlt_B
  have hz_zero : ∀ j : Fin d, z j = 0 := eq_zero_of_signed_digit_sum_eq_zero hz_lt hz_sum_pow
  have hv_sq : ∀ i : Fin r, ∑ j : Fin d, (v i j : ℤ) ^ 2 = (R : ℤ) :=
    fun i ↦ by exact_mod_cast (mem_multiDigitShell.mp (hv_mem i)).2
  have hv₀_sq : ∑ j : Fin d, (v₀ j : ℤ) ^ 2 = (R : ℤ) := by
    exact_mod_cast (mem_multiDigitShell.mp hv₀_mem).2
  have hvar_zero :
      ∑ i : Fin r, (c i : ℤ) * ∑ j : Fin d, ((v i j : ℤ) - (v₀ j : ℤ)) ^ 2 = 0 := by
    have hident :
        ∑ i : Fin r, (c i : ℤ) * ∑ j : Fin d, ((v i j : ℤ) - (v₀ j : ℤ)) ^ 2 =
          (∑ i : Fin r,
            (c i : ℤ) * (∑ j : Fin d, (v i j : ℤ) ^ 2 - ∑ j : Fin d, (v₀ j : ℤ) ^ 2)) -
          ∑ j : Fin d, 2 * (v₀ j : ℤ) * z j := by
      have hrow : ∀ i : Fin r,
          (c i : ℤ) * ∑ j : Fin d, ((v i j : ℤ) - (v₀ j : ℤ)) ^ 2 =
            (c i : ℤ) * (∑ j : Fin d, (v i j : ℤ) ^ 2 - ∑ j : Fin d, (v₀ j : ℤ) ^ 2) -
              ∑ j : Fin d, 2 * (v₀ j : ℤ) * ((c i : ℤ) * ((v i j : ℤ) - (v₀ j : ℤ))) := by
        intro i
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hrow, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [z]
      rw [Finset.mul_sum]
    rw [hident]
    have hrad : ∑ i : Fin r,
        (c i : ℤ) * (∑ j : Fin d, (v i j : ℤ) ^ 2 - ∑ j : Fin d, (v₀ j : ℤ) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hv_sq i, hv₀_sq, sub_self, mul_zero]
    have hlin : ∑ j : Fin d, 2 * (v₀ j : ℤ) * z j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hz_zero j, mul_zero]
    rw [hrad, hlin, sub_zero]
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      0 ≤ (c i : ℤ) * ∑ j : Fin d, ((v i j : ℤ) - (v₀ j : ℤ)) ^ 2 :=
    fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hi₀_term : (c i₀ : ℤ) * ∑ j : Fin d, ((v i₀ j : ℤ) - (v₀ j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hvar_zero i₀ (Finset.mem_univ i₀)
  have hc_pos : (0 : ℤ) < (c i₀ : ℤ) := Nat.cast_pos.mpr (hc i₀)
  have hsq_zero : ∑ j : Fin d, ((v i₀ j : ℤ) - (v₀ j : ℤ)) ^ 2 = 0 :=
    (mul_eq_zero.mp hi₀_term).resolve_left hc_pos.ne'
  have hv_eq : v i₀ = v₀ := by
    funext j
    have hj_sq : ((v i₀ j : ℤ) - (v₀ j : ℤ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq_zero j (Finset.mem_univ j)
    have hj_sub : (v i₀ j : ℤ) - (v₀ j : ℤ) = 0 := sq_eq_zero_iff.mp hj_sq
    omega
  rw [← hv_enc i₀, ← hv₀_enc, hv_eq]

/-- **Carry-free sphere shell theorem for `r`-term bounded-coefficient relations**: whenever
`1 ≤ m` and `rMax * L * (m - 1) < B`, `multiDigitShellImage d m R B` unconditionally satisfies
`AvoidsMultiBoundedStar` at `(rMax, L)`. -/
theorem avoidsMultiBoundedStar_multiDigitShellImage {d m R B rMax L : ℕ}
    (hm : 1 ≤ m) (hcarry : rMax * L * (m - 1) < B) :
    AvoidsMultiBoundedStar (multiDigitShellImage d m R B) rMax L :=
  (avoidsTotalWeightStar_multiDigitShellImage hm hcarry).avoidsMultiBoundedStar

/-- Combined sphere shell theorem under `1 ≤ m`, `m ≤ B`, and `rMax * L * (m - 1) < B`:
`multiDigitShellImage d m R B` avoids `(rMax, L)` relations, embeds into `[1, B ^ d]`, and has
exact cardinality `#(multiDigitShell d m R)`. -/
theorem multiDigitShellImage_avoids_and_subset_and_card {d m R B rMax L : ℕ}
    (hm : 1 ≤ m) (hmB : m ≤ B) (hcarry : rMax * L * (m - 1) < B) :
    AvoidsMultiBoundedStar (multiDigitShellImage d m R B) rMax L ∧
      multiDigitShellImage d m R B ⊆ Finset.Icc (1 : ℤ) ((B : ℤ) ^ d) ∧
      #(multiDigitShellImage d m R B) = #(multiDigitShell d m R) :=
  ⟨avoidsMultiBoundedStar_multiDigitShellImage hm hcarry,
    multiDigitShellImage_subset_Icc hmB, card_multiDigitShellImage hmB⟩

/-- Specialization at the canonical carry-free base `B = (rMax * L + 1) * m` for `1 ≤ m`. -/
theorem avoidsMultiBoundedStar_multiDigitShellImage_canonicalBase
    (d R rMax L : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    AvoidsMultiBoundedStar (multiDigitShellImage d m R ((rMax * L + 1) * m)) rMax L ∧
      multiDigitShellImage d m R ((rMax * L + 1) * m) ⊆
        Finset.Icc (1 : ℤ) (((rMax * L + 1) * m : ℕ) ^ d : ℤ) ∧
      #(multiDigitShellImage d m R ((rMax * L + 1) * m)) = #(multiDigitShell d m R) := by
  have hmB : m ≤ (rMax * L + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos (rMax * L))
  have hcarry : rMax * L * (m - 1) < (rMax * L + 1) * m := by
    calc rMax * L * (m - 1)
        ≤ rMax * L * m := Nat.mul_le_mul_left (rMax * L) (Nat.sub_le m 1)
      _ < rMax * L * m + m := Nat.lt_add_of_pos_right hm
      _ = (rMax * L + 1) * m := by ring
  refine ⟨avoidsMultiBoundedStar_multiDigitShellImage hm hcarry, ?_,
    card_multiDigitShellImage hmB⟩
  simpa using multiDigitShellImage_subset_Icc (d := d) (R := R) hmB

/-- Pigeonhole sphere-shell existence: for any `d`, `1 ≤ m`, `m ≤ B`, and `rMax * L * (m - 1) < B`,
there exists `R ≤ d * (m - 1) ^ 2` whose shell image lies in `[1, B ^ d]`, satisfies
`AvoidsMultiBoundedStar · rMax L`, and satisfies
`m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #(multiDigitShellImage d m R B)`. -/
theorem exists_radius_multiDigitShellImage_card_ge
    (d : ℕ) {m B rMax L : ℕ} (hm : 1 ≤ m) (hmB : m ≤ B)
    (hcarry : rMax * L * (m - 1) < B) :
    ∃ R ≤ d * (m - 1) ^ 2,
      multiDigitShellImage d m R B ⊆ Finset.Icc (1 : ℤ) ((B : ℤ) ^ d) ∧
        AvoidsMultiBoundedStar (multiDigitShellImage d m R B) rMax L ∧
        m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #(multiDigitShellImage d m R B) := by
  let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range m
  let Rmax : ℕ := d * (m - 1) ^ 2
  have hmaps : ∀ v ∈ box, (∑ j : Fin d, v j ^ 2) ∈ Finset.range (Rmax + 1) := by
    intro v hv
    have hv_lt : ∀ j : Fin d, v j < m := by simpa [box, Fintype.mem_piFinset] using hv
    have hsum_le : ∑ j : Fin d, v j ^ 2 ≤ Rmax := by
      calc ∑ j : Fin d, v j ^ 2
          ≤ ∑ _j : Fin d, (m - 1) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (hv_lt j)) 2
        _ = Rmax := by simp [Rmax]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hsum_le)
  have hpart : ∑ r ∈ Finset.range (Rmax + 1), #(multiDigitShell d m r) = m ^ d := by
    have hfib :=
      Finset.card_eq_sum_card_fiberwise (f := fun v : Fin d → ℕ ↦ ∑ j : Fin d, v j ^ 2) hmaps
    have hbox_card : #box = m ^ d := by simp [box]
    rw [hbox_card] at hfib
    exact hfib.symm
  obtain ⟨R, hR_mem, hR_max⟩ :=
    (Finset.range (Rmax + 1)).exists_max_image (fun r ↦ #(multiDigitShell d m r))
      Finset.nonempty_range_add_one
  refine ⟨R, Nat.lt_succ_iff.mp (Finset.mem_range.mp hR_mem), multiDigitShellImage_subset_Icc hmB,
    avoidsMultiBoundedStar_multiDigitShellImage hm hcarry, ?_⟩
  rw [card_multiDigitShellImage hmB]
  calc m ^ d = ∑ r ∈ Finset.range (Rmax + 1), #(multiDigitShell d m r) := hpart.symm
    _ ≤ ∑ _r ∈ Finset.range (Rmax + 1), #(multiDigitShell d m R) :=
        Finset.sum_le_sum fun r hr ↦ hR_max r hr
    _ = (Rmax + 1) * #(multiDigitShell d m R) := by simp

/-! ### 4. Geometric-Lacunary Sets and Exact Single-Integer Weight Thresholds -/

/-- The geometric-lacunary power set `{q ^ n : n < K}` in `ℤ`. -/
def geomLacunarySet (q K : ℕ) : Finset ℤ :=
  (Finset.range K).image fun n ↦ (q : ℤ) ^ n

/-- Definitional unfolding of `geomLacunarySet`. -/
lemma geomLacunarySet_def (q K : ℕ) :
    geomLacunarySet q K = (Finset.range K).image fun n ↦ (q : ℤ) ^ n :=
  rfl

/-- Membership characterization for `geomLacunarySet`. -/
@[scoped simp]
lemma mem_geomLacunarySet {q K : ℕ} {x : ℤ} :
    x ∈ geomLacunarySet q K ↔ ∃ n < K, (q : ℤ) ^ n = x := by simp [geomLacunarySet]

/-- At length `K = 0`, `geomLacunarySet q 0` is empty. -/
@[scoped simp]
lemma geomLacunarySet_zero_right (q : ℕ) : geomLacunarySet q 0 = ∅ := by simp [geomLacunarySet]

/-- At length `K = 1`, `geomLacunarySet q 1 = {1}`. -/
@[scoped simp]
lemma geomLacunarySet_one_right (q : ℕ) : geomLacunarySet q 1 = {1} := by simp [geomLacunarySet]

/-- Step expansion `geomLacunarySet q (K + 1) = insert (q ^ K) (geomLacunarySet q K)`. -/
lemma geomLacunarySet_succ (q K : ℕ) :
    geomLacunarySet q (K + 1) = insert ((q : ℤ) ^ K) (geomLacunarySet q K) := by
  rw [geomLacunarySet_def, Finset.range_add_one, Finset.image_insert, ← geomLacunarySet_def]

/-- Monotonicity of `geomLacunarySet q K` in the length parameter `K`. -/
lemma geomLacunarySet_mono {q K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    geomLacunarySet q K₁ ⊆ geomLacunarySet q K₂ :=
  Finset.image_subset_image (Finset.range_mono hK)

private lemma strictMono_int_pow_of_two_le {q : ℕ} (hq : 2 ≤ q) :
    StrictMono (fun n : ℕ ↦ (q : ℤ) ^ n) := by
  have hq1 : (1 : ℤ) < (q : ℤ) := by omega
  exact pow_right_strictMono₀ hq1

/-- For every base `q ≥ 2`, `geomLacunarySet q K` has exact cardinality `K`. -/
theorem card_geomLacunarySet {q : ℕ} (hq : 2 ≤ q) (K : ℕ) :
    #(geomLacunarySet q K) = K := by
  rw [geomLacunarySet_def,
    Finset.card_image_of_injective _ (strictMono_int_pow_of_two_le hq).injective,
    Finset.card_range]

/-- For `1 ≤ q` and `1 ≤ K`, `geomLacunarySet q K` lies inside `Finset.Icc 1 (q ^ (K - 1))`. -/
lemma geomLacunarySet_subset_Icc {q K : ℕ} (hq : 1 ≤ q) (hK : 1 ≤ K) :
    geomLacunarySet q K ⊆ Finset.Icc (1 : ℤ) ((q : ℤ) ^ (K - 1)) := by
  intro x hx
  obtain ⟨n, hn_lt, rfl⟩ := mem_geomLacunarySet.mp hx
  rw [Finset.mem_Icc]
  have hq_int : (1 : ℤ) ≤ (q : ℤ) := by omega
  exact ⟨one_le_pow₀ hq_int, pow_le_pow_right₀ hq_int (by omega)⟩

/-- Core minimal-exponent divisibility obstruction for barycenter relations on powers of `q ≥ 2`:
given `1 ≤ r`, positive weights `1 ≤ c i`, and exponents `e : Fin r → ℕ`, `e₀ : ℕ` satisfying
`∑ i, c i * q ^ (e i) = (∑ i, c i) * q ^ e₀`, either `e i = e₀` for all `i`, or there exists a
proper nonempty subset `A ⊂ Finset.univ` (`#A ≤ r - 1`) with `∑ i ∈ A, c i + 1 ≤ ∑ i, c i` and
`q ∣ ∑ i ∈ A, c i`. -/
private lemma eq_or_exists_proper_filter_dvd_of_pow_barycenter
    {q r : ℕ} (hq : 2 ≤ q) (hr1 : 1 ≤ r)
    (c : Fin r → ℕ) (hc : ∀ i, 1 ≤ c i)
    (e : Fin r → ℕ) (e₀ : ℕ)
    (heq : ∑ i : Fin r, (c i : ℤ) * (q : ℤ) ^ (e i) =
      (∑ i : Fin r, (c i : ℤ)) * (q : ℤ) ^ e₀) :
    (∀ i : Fin r, e i = e₀) ∨
      ∃ A : Finset (Fin r),
        A.Nonempty ∧ #A ≤ r - 1 ∧
          ∑ i ∈ A, c i + 1 ≤ ∑ i : Fin r, c i ∧
          q ∣ ∑ i ∈ A, c i := by
  have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr1⟩, Finset.mem_univ _⟩
  have himg_ne : (Finset.univ.image e).Nonempty := huniv_ne.image e
  let eMin : ℕ := (Finset.univ.image e).min' himg_ne
  have heMin_le : ∀ i : Fin r, eMin ≤ e i :=
    fun i ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem e (Finset.mem_univ i))
  obtain ⟨i_min, _, hi_min_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image e) himg_ne)
  have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
  have hq_ge1 : (1 : ℤ) ≤ (q : ℤ) := by omega
  rcases le_or_gt e₀ eMin with he₀_le | heMin_lt
  · left
    have hdiff_zero : ∑ i : Fin r, (c i : ℤ) * ((q : ℤ) ^ (e i) - (q : ℤ) ^ e₀) = 0 :=
      (sum_mul_eq_sum_mul_iff_centered c (fun i ↦ (q : ℤ) ^ (e i)) ((q : ℤ) ^ e₀)).mp heq
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ (c i : ℤ) * ((q : ℤ) ^ (e i) - (q : ℤ) ^ e₀) := fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr (pow_le_pow_right₀ hq_ge1 (he₀_le.trans (heMin_le i))))
    intro i
    have hi_zero : (c i : ℤ) * ((q : ℤ) ^ (e i) - (q : ℤ) ^ e₀) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero i (Finset.mem_univ i)
    have hci_pos : (0 : ℤ) < (c i : ℤ) := Nat.cast_pos.mpr (hc i)
    have hpow_eq : (q : ℤ) ^ (e i) = (q : ℤ) ^ e₀ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hi_zero).resolve_left hci_pos.ne')
    exact (strictMono_int_pow_of_two_le hq).injective hpow_eq
  · let A : Finset (Fin r) := Finset.univ.filter fun i ↦ e i = eMin
    let Bset : Finset (Fin r) := Finset.univ.filter fun i ↦ ¬ e i = eMin
    have hi_min_A : i_min ∈ A := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i_min, hi_min_eq⟩
    by_cases hB_empty : Bset = ∅
    · exfalso
      have hall_eq : ∀ i : Fin r, e i = eMin := by
        intro i
        by_contra hne
        have hiB : i ∈ Bset := by simp [Bset, hne]
        rw [hB_empty] at hiB
        exact Finset.notMem_empty i hiB
      have hlhs_const : ∑ i : Fin r, (c i : ℤ) * (q : ℤ) ^ (e i) =
          (∑ i : Fin r, (c i : ℤ)) * (q : ℤ) ^ eMin := by
        calc ∑ i : Fin r, (c i : ℤ) * (q : ℤ) ^ (e i)
            = ∑ i : Fin r, (c i : ℤ) * (q : ℤ) ^ eMin :=
                Finset.sum_congr rfl fun i _ ↦ by rw [hall_eq i]
          _ = (∑ i : Fin r, (c i : ℤ)) * (q : ℤ) ^ eMin := (Finset.sum_mul _ _ _).symm
      rw [hlhs_const] at heq
      have hW_pos : (0 : ℤ) < ∑ i : Fin r, (c i : ℤ) := by
        let idx0 : Fin r := ⟨0, hr1⟩
        have h0_le : (c idx0 : ℤ) ≤ ∑ i : Fin r, (c i : ℤ) :=
          Finset.single_le_sum (f := fun i : Fin r ↦ (c i : ℤ))
            (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ idx0)
        have hc0 : (0 : ℤ) < (c idx0 : ℤ) := Nat.cast_pos.mpr (hc idx0)
        linarith
      have hpow_eq : (q : ℤ) ^ eMin = (q : ℤ) ^ e₀ := mul_left_cancel₀ hW_pos.ne' heq
      have he_eq : eMin = e₀ := (strictMono_int_pow_of_two_le hq).injective hpow_eq
      omega
    · right
      obtain ⟨j₀, hj₀_B⟩ := Finset.nonempty_iff_ne_empty.mpr hB_empty
      have hj₀_notA : j₀ ∉ A := by
        simp only [A, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_B ⊢
        exact hj₀_B
      have hA_sub_erase : A ⊆ Finset.univ.erase j₀ := by
        intro i hi
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
        intro hij
        subst hij
        exact hj₀_notA hi
      have hcard_A : #A ≤ r - 1 := by
        calc #A ≤ #(Finset.univ.erase j₀) := Finset.card_le_card hA_sub_erase
          _ = r - 1 := by simp [Finset.card_erase_of_mem]
      have hsum_split_nat : ∑ i ∈ A, c i + ∑ i ∈ Bset, c i = ∑ i : Fin r, c i :=
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ e i = eMin) c
      have hB_pos : 1 ≤ ∑ i ∈ Bset, c i :=
        (hc j₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀_B)
      have hA_lt_total : ∑ i ∈ A, c i + 1 ≤ ∑ i : Fin r, c i := by omega
      have hfactor_lhs : ∑ i : Fin r, (c i : ℤ) * (q : ℤ) ^ (e i) =
          (q : ℤ) ^ eMin *
            ((∑ i ∈ A, (c i : ℤ)) +
              (q : ℤ) * ∑ i ∈ Bset, (c i : ℤ) * (q : ℤ) ^ (e i - (eMin + 1))) := by
        rw [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ e i = eMin)
          (fun i ↦ (c i : ℤ) * (q : ℤ) ^ (e i))).symm]
        have hpartA : ∑ i ∈ A, (c i : ℤ) * (q : ℤ) ^ (e i) =
            (q : ℤ) ^ eMin * ∑ i ∈ A, (c i : ℤ) := by
          calc ∑ i ∈ A, (c i : ℤ) * (q : ℤ) ^ (e i)
              = ∑ i ∈ A, (c i : ℤ) * (q : ℤ) ^ eMin :=
                  Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
            _ = (q : ℤ) ^ eMin * ∑ i ∈ A, (c i : ℤ) := by
                  rw [← Finset.sum_mul, mul_comm]
        have hpartB : ∑ i ∈ Bset, (c i : ℤ) * (q : ℤ) ^ (e i) =
            (q : ℤ) ^ eMin *
              ((q : ℤ) * ∑ i ∈ Bset, (c i : ℤ) * (q : ℤ) ^ (e i - (eMin + 1))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_ne : e i ≠ eMin := (Finset.mem_filter.mp hi).2
          have hi_le : eMin ≤ e i := heMin_le i
          have hexp : e i = eMin + 1 + (e i - (eMin + 1)) := by omega
          nth_rw 1 [hexp]
          rw [pow_add, pow_add, pow_one]
          ring
        rw [hpartA, hpartB, ← mul_add]
      have hfactor_rhs : (∑ i : Fin r, (c i : ℤ)) * (q : ℤ) ^ e₀ =
          (q : ℤ) ^ eMin *
            ((q : ℤ) * ((∑ i : Fin r, (c i : ℤ)) * (q : ℤ) ^ (e₀ - (eMin + 1)))) := by
        have hexp₀ : e₀ = eMin + 1 + (e₀ - (eMin + 1)) := by omega
        nth_rw 1 [hexp₀]
        rw [pow_add, pow_add, pow_one]
        ring
      rw [hfactor_lhs, hfactor_rhs] at heq
      have hcancel := mul_left_cancel₀ (pow_ne_zero eMin hq_pos.ne') heq
      have hdvd_int : (q : ℤ) ∣ ∑ i ∈ A, (c i : ℤ) :=
        ⟨(∑ i : Fin r, (c i : ℤ)) * (q : ℤ) ^ (e₀ - (eMin + 1)) -
          ∑ i ∈ Bset, (c i : ℤ) * (q : ℤ) ^ (e i - (eMin + 1)), by linarith⟩
      have hdvd_nat : q ∣ ∑ i ∈ A, c i := Int.natCast_dvd_natCast.mp (by simpa using hdvd_int)
      exact ⟨A, ⟨i_min, hi_min_A⟩, hcard_A, hA_lt_total, hdvd_nat⟩

/-- **Exact geometric-lacunary total-weight exclusion**: for every base `q ≥ 2`, every weight
bound `M ≤ q`, and every length `K`, `geomLacunarySet q K` avoids all nontrivial positive-weight
barycenter relations of total weight at most `M`. -/
theorem avoidsTotalWeightStar_geomLacunarySet {q M : ℕ} (hq : 2 ≤ q) (hM : M ≤ q) (K : ℕ) :
    AvoidsTotalWeightStar (geomLacunarySet q K) M := by
  intro r hr1 c hc hW s hs s₀ hs₀ heq i₀
  have hex : ∀ i : Fin r, ∃ n < K, (q : ℤ) ^ n = s i := fun i ↦ mem_geomLacunarySet.mp (hs i)
  choose e _ he_pow using hex
  obtain ⟨e₀, _, he₀_pow⟩ := mem_geomLacunarySet.mp hs₀
  have heq_pow : ∑ i : Fin r, (c i : ℤ) * (q : ℤ) ^ (e i) =
      (∑ i : Fin r, (c i : ℤ)) * (q : ℤ) ^ e₀ := by
    simpa [he_pow, he₀_pow] using heq
  rcases eq_or_exists_proper_filter_dvd_of_pow_barycenter hq hr1 c hc e e₀ heq_pow with
      hall | ⟨A, ⟨i_min, hi_min⟩, _, hA_lt, hdvd⟩
  · rw [← he_pow i₀, ← he₀_pow, hall i₀]
  · exfalso
    have hA_pos : 0 < ∑ i ∈ A, c i :=
      Nat.lt_of_lt_of_le (hc i_min) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi_min)
    have hq_le_A : q ≤ ∑ i ∈ A, c i := Nat.le_of_dvd hA_pos hdvd
    omega

/-- **Geometric-lacunary multi-bounded exclusion**: for every base `q ≥ 2`, whenever
`rMax * L < q + L` (equivalently `(rMax - 1) * L < q`), `geomLacunarySet q K` satisfies
`AvoidsMultiBoundedStar` at `(rMax, L)` for every length `K`. -/
theorem avoidsMultiBoundedStar_geomLacunarySet_of_pred_mul_lt
    {q rMax L : ℕ} (hq : 2 ≤ q) (hbound : rMax * L < q + L) (K : ℕ) :
    AvoidsMultiBoundedStar (geomLacunarySet q K) rMax L := by
  intro r hr1 hr_le c hc s hs s₀ hs₀ heq i₀
  have hex : ∀ i : Fin r, ∃ n < K, (q : ℤ) ^ n = s i := fun i ↦ mem_geomLacunarySet.mp (hs i)
  choose e _ he_pow using hex
  obtain ⟨e₀, _, he₀_pow⟩ := mem_geomLacunarySet.mp hs₀
  have heq_pow : ∑ i : Fin r, (c i : ℤ) * (q : ℤ) ^ (e i) =
      (∑ i : Fin r, (c i : ℤ)) * (q : ℤ) ^ e₀ := by
    simpa [he_pow, he₀_pow] using heq
  rcases eq_or_exists_proper_filter_dvd_of_pow_barycenter hq hr1 c (fun i ↦ (hc i).1) e e₀ heq_pow
      with hall | ⟨A, ⟨i_min, hi_min⟩, hcard_A, _, hdvd⟩
  · rw [← he_pow i₀, ← he₀_pow, hall i₀]
  · exfalso
    have hA_pos : 0 < ∑ i ∈ A, c i :=
      Nat.lt_of_lt_of_le (hc i_min).1 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi_min)
    have hA_add_le : ∑ i ∈ A, c i + L ≤ rMax * L := by
      calc ∑ i ∈ A, c i + L ≤ ∑ _i ∈ A, L + L :=
            Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ (hc i).2) L
        _ = (#A + 1) * L := by
            rw [Finset.sum_const, smul_eq_mul]
            ring
        _ ≤ r * L := Nat.mul_le_mul_right L (by omega)
        _ ≤ rMax * L := Nat.mul_le_mul_right L hr_le
    have hq_le_A : q ≤ ∑ i ∈ A, c i := Nat.le_of_dvd hA_pos hdvd
    omega

/-- Corollary: when `2 ≤ q` and `rMax * L ≤ q`, `geomLacunarySet q K` avoids `(rMax, L)` relations
for every `K`. -/
lemma avoidsMultiBoundedStar_geomLacunarySet_of_mul_le
    {q rMax L : ℕ} (hq : 2 ≤ q) (hbound : rMax * L ≤ q) (K : ℕ) :
    AvoidsMultiBoundedStar (geomLacunarySet q K) rMax L :=
  (avoidsTotalWeightStar_geomLacunarySet hq hbound K).avoidsMultiBoundedStar

/-- **Sharpness for `AvoidsMultiBoundedStar` when `q + L ≤ rMax * L`**: for `2 ≤ q` and `3 ≤ K`,
decomposing `q = k * L + rem` (`1 ≤ rem ≤ L`, `k + 2 ≤ rMax`) realizes the nontrivial relation
`k * (L * 1) + rem * 1 + 1 * q ^ 2 = (q + 1) * q` inside `geomLacunarySet q K`. -/
theorem not_avoidsMultiBoundedStar_geomLacunarySet_of_le_pred_mul
    {q K rMax L : ℕ} (hq : 2 ≤ q) (hK : 3 ≤ K) (hle : q + L ≤ rMax * L) :
    ¬ AvoidsMultiBoundedStar (geomLacunarySet q K) rMax L := by
  intro hS
  have hL_pos : 1 ≤ L := by
    by_contra hL0
    have hL_eq : L = 0 := by omega
    rw [hL_eq, Nat.mul_zero] at hle
    omega
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, k = (q - 1) / L := ⟨(q - 1) / L, rfl⟩
  obtain ⟨rem, hrem_eq⟩ : ∃ rem : ℕ, rem = (q - 1) % L + 1 := ⟨(q - 1) % L + 1, rfl⟩
  have hrem_lo : 1 ≤ rem := by omega
  have hrem_hi : rem ≤ L := by
    rw [hrem_eq]
    exact Nat.succ_le_of_lt (Nat.mod_lt (q - 1) hL_pos)
  have hdecomp : k * L + rem = q := by
    have hdiv : L * ((q - 1) / L) + (q - 1) % L = q - 1 := Nat.div_add_mod (q - 1) L
    rw [Nat.mul_comm, ← hk_eq] at hdiv
    omega
  have hr_le : k + 2 ≤ rMax := by
    by_contra hgt
    have hr_lt : rMax ≤ k + 1 := by omega
    have hmul_le : rMax * L ≤ (k + 1) * L := Nat.mul_le_mul_right L hr_lt
    have hexp : (k + 1) * L = k * L + L := by ring
    omega
  let c₀ : Fin k → ℕ := fun _ ↦ L
  let c₁ : Fin (k + 1) → ℕ := Fin.snoc c₀ rem
  let c : Fin (k + 2) → ℕ := Fin.snoc c₁ 1
  let s₀_vec : Fin k → ℤ := fun _ ↦ 1
  let s₁_vec : Fin (k + 1) → ℤ := Fin.snoc s₀_vec 1
  let s : Fin (k + 2) → ℤ := Fin.snoc s₁_vec ((q : ℤ) ^ 2)
  have hc_bounds : ∀ i : Fin (k + 2), 1 ≤ c i ∧ c i ≤ L := by
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_)
    · simpa [c] using hL_pos
    · simp only [c, c₁, Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨hrem_lo, hrem_hi⟩
    · simpa [c, c₁, c₀] using hL_pos
  have h1_mem : (1 : ℤ) ∈ geomLacunarySet q K := mem_geomLacunarySet.mpr ⟨0, by omega, by simp⟩
  have hq_mem : (q : ℤ) ∈ geomLacunarySet q K := mem_geomLacunarySet.mpr ⟨1, by omega, by simp⟩
  have hq2_mem : (q : ℤ) ^ 2 ∈ geomLacunarySet q K := mem_geomLacunarySet.mpr ⟨2, by omega, rfl⟩
  have hs_mem : ∀ i : Fin (k + 2), s i ∈ geomLacunarySet q K := by
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun _ ↦ ?_)
    · simpa [s] using hq2_mem
    · simpa [s, s₁_vec] using h1_mem
    · simpa [s, s₁_vec, s₀_vec] using h1_mem
  have hdecomp_int : (k : ℤ) * (L : ℤ) + (rem : ℤ) = (q : ℤ) := by exact_mod_cast hdecomp
  have hsum_c : ∑ i : Fin (k + 2), (c i : ℤ) = (q : ℤ) + 1 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [c, c₁, c₀, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hsum_cs : ∑ i : Fin (k + 2), (c i : ℤ) * s i = ((q : ℤ) + 1) * (q : ℤ) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [c, c₁, c₀, s, s₁_vec, s₀_vec, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_one,
      mul_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (k : ℤ) * (L : ℤ) + (rem : ℤ) + (q : ℤ) ^ 2
        = (q : ℤ) + (q : ℤ) ^ 2 := by rw [hdecomp_int]
      _ = ((q : ℤ) + 1) * (q : ℤ) := by ring
  have heq :
      ∑ i : Fin (k + 2), (c i : ℤ) * s i = (∑ i : Fin (k + 2), (c i : ℤ)) * (q : ℤ) := by
    rw [hsum_c, hsum_cs]
  let idx : Fin (k + 2) := Fin.castSucc (Fin.last k)
  have hidx_eq : s idx = (q : ℤ) :=
    hS (Nat.succ_pos (k + 1)) hr_le c hc_bounds s hs_mem (q : ℤ) hq_mem heq idx
  have hs_idx : s idx = 1 := by simp [idx, s, s₁_vec]
  rw [hs_idx] at hidx_eq
  omega

/-- **Sharpness at total weight `q + 1`**: for every base `q ≥ 2` and every `K ≥ 3`,
`geomLacunarySet q K` contains the nontrivial barycenter relation `q * 1 + 1 * q ^ 2 = (q + 1) * q`,
refuting `AvoidsTotalWeightStar (geomLacunarySet q K) (q + 1)`. -/
theorem not_avoidsTotalWeightStar_geomLacunarySet_succ
    {q K : ℕ} (hq : 2 ≤ q) (hK : 3 ≤ K) :
    ¬ AvoidsTotalWeightStar (geomLacunarySet q K) (q + 1) := by
  rw [avoidsTotalWeightStar_iff_avoidsMultiBoundedStar_one]
  exact not_avoidsMultiBoundedStar_geomLacunarySet_of_le_pred_mul hq hK (by simp)

/-- **Exact single-integer threshold for total-weight barycenter avoidance on geometric-lacunary
sets**: for `2 ≤ q` and `3 ≤ K`, `AvoidsTotalWeightStar (geomLacunarySet q K) M ↔ M ≤ q`. -/
theorem avoidsTotalWeightStar_geomLacunarySet_iff
    {q K M : ℕ} (hq : 2 ≤ q) (hK : 3 ≤ K) :
    AvoidsTotalWeightStar (geomLacunarySet q K) M ↔ M ≤ q := by
  constructor
  · intro hM
    by_contra hnot
    exact not_avoidsTotalWeightStar_geomLacunarySet_succ hq hK (hM.anti (by omega))
  · exact fun hle ↦ avoidsTotalWeightStar_geomLacunarySet hq hle K

/-- **Master biconditional for geometric-lacunary multi-bounded barycenter avoidance**: for every
base `q ≥ 2`, every length `K ≥ 3`, and all parameters `(rMax, L)`,
`AvoidsMultiBoundedStar (geomLacunarySet q K) rMax L ↔ rMax * L < q + L`. -/
theorem avoidsMultiBoundedStar_geomLacunarySet_iff
    {q K rMax L : ℕ} (hq : 2 ≤ q) (hK : 3 ≤ K) :
    AvoidsMultiBoundedStar (geomLacunarySet q K) rMax L ↔ rMax * L < q + L := by
  constructor
  · intro hS
    by_contra hnot
    exact not_avoidsMultiBoundedStar_geomLacunarySet_of_le_pred_mul hq hK (by omega) hS
  · exact fun hlt ↦ avoidsMultiBoundedStar_geomLacunarySet_of_pred_mul_lt hq hlt K

/-- Exact three-variable (`rMax = 2`) coefficient threshold on `geomLacunarySet q K` (`2 ≤ q`,
`3 ≤ K`): `AvoidsMultiBoundedStar (geomLacunarySet q K) 2 L ↔ L ≤ q - 1`. -/
theorem avoidsMultiBoundedStar_geomLacunarySet_two_iff
    {q K L : ℕ} (hq : 2 ≤ q) (hK : 3 ≤ K) :
    AvoidsMultiBoundedStar (geomLacunarySet q K) 2 L ↔ L ≤ q - 1 := by
  rw [avoidsMultiBoundedStar_geomLacunarySet_iff hq hK]
  omega

/-- Exact unit-weight (`L = 1`) arity threshold on `geomLacunarySet q K` (`2 ≤ q`, `3 ≤ K`):
`AvoidsMultiBoundedStar (geomLacunarySet q K) rMax 1 ↔ rMax ≤ q`. -/
theorem avoidsMultiBoundedStar_geomLacunarySet_one_iff
    {q K rMax : ℕ} (hq : 2 ≤ q) (hK : 3 ≤ K) :
    AvoidsMultiBoundedStar (geomLacunarySet q K) rMax 1 ↔ rMax ≤ q := by
  rw [← avoidsTotalWeightStar_iff_avoidsMultiBoundedStar_one,
    avoidsTotalWeightStar_geomLacunarySet_iff hq hK]

/-! ### 5. Strict Weight- and Arity-Hierarchy Witnesses -/

/-- Explicit evaluation `geomLacunarySet q 3 = {1, q, q ^ 2}`. -/
lemma geomLacunarySet_three_eq (q : ℕ) :
    geomLacunarySet q 3 = ({1, (q : ℤ), (q : ℤ) ^ 2} : Finset ℤ) := by
  rw [geomLacunarySet_succ, geomLacunarySet_succ, geomLacunarySet_one_right]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, pow_one]
  tauto

/-- Explicit evaluation `geomLacunarySet 2 3 = {1, 2, 4}`. -/
lemma geomLacunarySet_two_three : geomLacunarySet 2 3 = ({1, 2, 4} : Finset ℤ) := by
  simpa using geomLacunarySet_three_eq 2

/-- Explicit evaluation `geomLacunarySet 4 3 = {1, 4, 16}`. -/
lemma geomLacunarySet_four_three : geomLacunarySet 4 3 = ({1, 4, 16} : Finset ℤ) := by
  simpa using geomLacunarySet_three_eq 4

/-- Explicit evaluation `geomLacunarySet 5 3 = {1, 5, 25}`. -/
lemma geomLacunarySet_five_three : geomLacunarySet 5 3 = ({1, 5, 25} : Finset ℤ) := by
  simpa using geomLacunarySet_three_eq 5

/-- Positive witness at `(rMax, L) = (2, 1)`: `{1, 2, 4}` is `3`-AP-free. -/
theorem avoidsMultiBoundedStar_one_two_four_two_one :
    AvoidsMultiBoundedStar ({1, 2, 4} : Finset ℤ) 2 1 := by
  rw [← geomLacunarySet_two_three]
  exact (avoidsMultiBoundedStar_geomLacunarySet_two_iff (by decide) le_rfl).mpr (by decide)

/-- Negative witness at `(rMax, L) = (2, 2)`: `{1, 2, 4}` fails `AvoidsMultiBoundedStar · 2 2`
via `2 * 1 + 1 * 4 = 3 * 2`, strictly separating `L = 1` from `L = 2` and separating
`AvoidsTotalWeightStar · 2` from `AvoidsMultiBoundedStar · 2 2`. -/
theorem not_avoidsMultiBoundedStar_one_two_four_two_two :
    ¬ AvoidsMultiBoundedStar ({1, 2, 4} : Finset ℤ) 2 2 := by
  rw [← geomLacunarySet_two_three,
    avoidsMultiBoundedStar_geomLacunarySet_two_iff (by decide) le_rfl]
  decide

/-- `{1, 2, 4}` satisfies `AvoidsTotalWeightStar {1, 2, 4} 2`, showing that
`AvoidsTotalWeightStar S 2` is strictly weaker than `AvoidsMultiBoundedStar S 2 2`. -/
theorem avoidsTotalWeightStar_one_two_four_two :
    AvoidsTotalWeightStar ({1, 2, 4} : Finset ℤ) 2 :=
  geomLacunarySet_two_three ▸ avoidsTotalWeightStar_geomLacunarySet (by decide) le_rfl 3

/-- `{1, 2, 4}` fails `AvoidsTotalWeightStar {1, 2, 4} 3` via `2 * 1 + 1 * 4 = 3 * 2`. -/
theorem not_avoidsTotalWeightStar_one_two_four_three :
    ¬ AvoidsTotalWeightStar ({1, 2, 4} : Finset ℤ) 3 :=
  geomLacunarySet_two_three ▸ not_avoidsTotalWeightStar_geomLacunarySet_succ (by decide) le_rfl

/-- `{1, 2, 4}` fails `AvoidsMultiBoundedStar {1, 2, 4} 3 1` via `1 + 1 + 4 = 3 * 2`, strictly
separating arity `rMax = 2` from `rMax = 3` at `L = 1`. -/
theorem not_avoidsMultiBoundedStar_one_two_four_three_one :
    ¬ AvoidsMultiBoundedStar ({1, 2, 4} : Finset ℤ) 3 1 :=
  avoidsTotalWeightStar_iff_avoidsMultiBoundedStar_one.not.mp
    not_avoidsTotalWeightStar_one_two_four_three

/-- Positive witness at `(rMax, L) = (2, 3)`: `{1, 4, 16}` avoids all three-variable barycenter
relations with coefficients `1 ≤ c₁, c₂ ≤ 3`. -/
theorem avoidsMultiBoundedStar_one_four_sixteen_two_three :
    AvoidsMultiBoundedStar ({1, 4, 16} : Finset ℤ) 2 3 := by
  rw [← geomLacunarySet_four_three]
  exact (avoidsMultiBoundedStar_geomLacunarySet_two_iff (by decide) le_rfl).mpr (by decide)

/-- Negative witness at `(rMax, L) = (2, 5)`: `{1, 4, 16}` fails `AvoidsMultiBoundedStar · 2 5`
via `4 * 1 + 1 * 16 = 5 * 4`, strictly separating `L = 3` from `L = 5`. -/
theorem not_avoidsMultiBoundedStar_one_four_sixteen_two_five :
    ¬ AvoidsMultiBoundedStar ({1, 4, 16} : Finset ℤ) 2 5 := by
  rw [← geomLacunarySet_four_three,
    avoidsMultiBoundedStar_geomLacunarySet_two_iff (by decide) le_rfl]
  decide

/-- Positive witness at `(rMax, L) = (2, 4)`: `{1, 5, 25}` avoids all three-variable barycenter
relations with coefficients `1 ≤ c₁, c₂ ≤ 4` (hence also `L = 3`). -/
theorem avoidsMultiBoundedStar_one_five_twentyFive_two_four :
    AvoidsMultiBoundedStar ({1, 5, 25} : Finset ℤ) 2 4 := by
  rw [← geomLacunarySet_five_three]
  exact (avoidsMultiBoundedStar_geomLacunarySet_two_iff (by decide) le_rfl).mpr (by decide)

/-- Negative witness at `(rMax, L) = (2, 5)`: `{1, 5, 25}` fails `AvoidsMultiBoundedStar · 2 5`
via `5 * 1 + 1 * 25 = 6 * 5`, witnessing sharpness at the exact threshold `L = 5`. -/
theorem not_avoidsMultiBoundedStar_one_five_twentyFive_two_five :
    ¬ AvoidsMultiBoundedStar ({1, 5, 25} : Finset ℤ) 2 5 := by
  rw [← geomLacunarySet_five_three,
    avoidsMultiBoundedStar_geomLacunarySet_two_iff (by decide) le_rfl]
  decide

/-- **Infinite strict coefficient-weight hierarchy at `rMax = 2`**: for every `L ≥ 1`, the
three-element geometric set `{1, L + 1, (L + 1) ^ 2}` avoids `(2, L)` barycenter relations while
failing `(2, L + 1)` barycenter relations. -/
theorem exists_strict_coeff_hierarchy_witness {L : ℕ} (hL : 1 ≤ L) :
    ∃ S : Finset ℤ,
      #S = 3 ∧ AvoidsMultiBoundedStar S 2 L ∧ ¬ AvoidsMultiBoundedStar S 2 (L + 1) := by
  have hq : 2 ≤ L + 1 := by omega
  refine ⟨geomLacunarySet (L + 1) 3, card_geomLacunarySet hq 3,
    (avoidsMultiBoundedStar_geomLacunarySet_two_iff hq le_rfl).mpr (by omega), ?_⟩
  rw [avoidsMultiBoundedStar_geomLacunarySet_two_iff hq le_rfl]
  omega

/-- **Infinite strict arity hierarchy at `L = 1`**: for every `rMax ≥ 2`, the three-element
geometric set `{1, rMax, rMax ^ 2}` avoids `(rMax, 1)` unweighted barycenter relations while
failing `(rMax + 1, 1)` unweighted barycenter relations. -/
theorem exists_strict_arity_hierarchy_witness {rMax : ℕ} (hr : 2 ≤ rMax) :
    ∃ S : Finset ℤ,
      #S = 3 ∧ AvoidsMultiBoundedStar S rMax 1 ∧ ¬ AvoidsMultiBoundedStar S (rMax + 1) 1 := by
  refine ⟨geomLacunarySet rMax 3, card_geomLacunarySet hr 3,
    (avoidsMultiBoundedStar_geomLacunarySet_one_iff hr le_rfl).mpr le_rfl, ?_⟩
  rw [avoidsMultiBoundedStar_geomLacunarySet_one_iff hr le_rfl]
  omega

end Additive.ConvexShell.MultiTermConvexity
