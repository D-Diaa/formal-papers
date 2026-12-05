module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ruzsa's Genus Obstruction, Bounded Star Relations, and Sphere-Sidon Limits

This module develops the translation-invariant linear-equation semantics underlying Ruzsa's
(1993) classification of density regimes for linear equations, the bounded 3-variable star
relations `c₁ s₁ + c₂ s₂ = (c₁ + c₂) s₃` of genus one, Ruzsa's explicit 4-variable Euclidean
digit-sphere counterexample for `s₁ + s₂ = s₃ + s₄`, and the polynomial Sidon upper bound
contrasting genus-two equations with subexponential genus-one constructions.

## Main definitions and results

1. **Homogeneous linear relations and full affine invariance**
   (`IsLinearRelZero`, `IsConstVector`, `AvoidsNonconstRel`):
   homogeneous integer dot-product vanishing `∑ i, a i * s i = 0`, constant vectors, avoidance
   of nonconstant solutions on finite integer sets, full affine invariance under `x ↦ u * x + b`
   (`u ≠ 0`) whenever `∑ i, a i = 0`, and the vanishing-proper-subsum obstruction forcing
   `#S ≤ 1`.
2. **Bounded 3-variable star relations**
   (`AvoidsBoundedStarInt`, `AvoidsBoundedStarNat`):
   avoidance of `c₁ s₁ + c₂ s₂ = (c₁ + c₂) s₃` (`1 ≤ c₁, c₂ ≤ L`) over `ℤ` and `ℕ`, cast
   equivalence `avoidsBoundedStarNat_iff_map_int`, relation bridge
   `avoidsBoundedStarInt_iff_avoidsNonconstRel`, genus-one verification `subsum_star_coeff_ne_zero`,
   3-AP specialization at `L = 1`, full affine invariance, universal avoidance on 2-point sets,
   the 3-point gap-ratio criterion `avoidsBoundedStarInt_triple_iff`, and concrete 3-element
   witnesses `{1, 2, 4}`, `{1, 3, 8}`, `{1, 4, 10}`.
3. **Shifted base-`B` digit evaluations and Ruzsa's 4-variable sphere obstruction**
   (`shiftedRadixEval`, `ruzsaVec0`, `ruzsaVec1`, `ruzsaVec2`, `ruzsaVec3`, `ruzsaSphereVec`,
   `ruzsaSphereEval`, `ruzsaSphereFinset`):
   injectivity and interval bounds for `1 + ∑ j, v j * B ^ j`, and Ruzsa's four `{0, 1}` vectors
   on the sphere `∑ j, v_j^2 = 2` whose base-`B` evaluations (`B ≥ 2`) yield four strictly
   ordered integers `s₀ < s₂ < s₃ < s₁` in `[1, B^4]` satisfying `s₀ + s₁ = s₂ + s₃`.
4. **Trivial-partition distinction, Sidon polynomial upper bound, and `(N, L) = (3, 1)` sharpness**
   (`IsSidonFinsetInt`, `orderedSumPairsInt`, `sidon_upper_bound_tight_at_one_and_two`,
   `unshifted_star_bound_at_three_one`):
   pair-matching trivial solutions showing `¬ AvoidsNonconstRel S ![1, 1, -1, -1]` for `2 ≤ #S`,
   the Erdős-Turán-type polynomial bound `(#S : ℤ) * ((#S : ℤ) + 1) ≤ 4 * N - 2`,
   `(#S : ℝ) ^ 2 ≤ 4 * (N : ℝ)`, and `(#S : ℝ) ≤ 2 * Real.sqrt (N : ℝ)` for Sidon subsets of
   `[1, N]`, together with sharpness at `(N, L) = (3, 1)` showing no `L = 1` star-free subset of
   `{1, 2, 3}` has size `3` whereas the unshifted formula
   `(3 / 1) * exp (-C * √(log 3 * log 1))` equals `3` for every `C : ℝ`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive.ConvexShell.RuzsaGenusObstruction

/-! ### 1. Homogeneous linear relations, constant vectors, and full affine invariance -/

/-- The integer tuple `s : Fin k → ℤ` satisfies the homogeneous linear relation with coefficient
vector `a : Fin k → ℤ` when `∑ i : Fin k, a i * s i = 0`. -/
def IsLinearRelZero {k : ℕ} (a : Fin k → ℤ) (s : Fin k → ℤ) : Prop :=
  ∑ i : Fin k, a i * s i = 0

@[scoped simp] lemma isLinearRelZero_iff {k : ℕ} (a : Fin k → ℤ) (s : Fin k → ℤ) :
    IsLinearRelZero a s ↔ ∑ i : Fin k, a i * s i = 0 := Iff.rfl

@[scoped simp] lemma isLinearRelZero_zero_left {k : ℕ} (s : Fin k → ℤ) :
    IsLinearRelZero (0 : Fin k → ℤ) s := by
  simp only [isLinearRelZero_iff, Pi.zero_apply, zero_mul, sum_const_zero]

@[scoped simp] lemma isLinearRelZero_zero_right {k : ℕ} (a : Fin k → ℤ) :
    IsLinearRelZero a (0 : Fin k → ℤ) := by
  simp only [isLinearRelZero_iff, Pi.zero_apply, mul_zero, sum_const_zero]

lemma IsLinearRelZero.smul_left {k : ℕ} {a s : Fin k → ℤ} (c : ℤ) (h : IsLinearRelZero a s) :
    IsLinearRelZero (fun i => c * a i) s := by
  rw [isLinearRelZero_iff] at h ⊢
  have hsum : ∑ i : Fin k, c * a i * s i = c * ∑ i : Fin k, a i * s i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum, h, mul_zero]

/-- An integer vector `s : Fin k → ℤ` is constant when all coordinates agree. -/
def IsConstVector {k : ℕ} (s : Fin k → ℤ) : Prop :=
  ∀ i j : Fin k, s i = s j

@[scoped simp] lemma isConstVector_iff {k : ℕ} (s : Fin k → ℤ) :
    IsConstVector s ↔ ∀ i j : Fin k, s i = s j := Iff.rfl

@[scoped simp] lemma isConstVector_const {k : ℕ} (c : ℤ) :
    IsConstVector (fun _ : Fin k => c) := fun _ _ => rfl

lemma isConstVector_of_dim_le_one {k : ℕ} (hk : k ≤ 1) (s : Fin k → ℤ) :
    IsConstVector s := by
  intro i j
  have hij : i = j := Fin.ext (by omega)
  rw [hij]

lemma isConstVector_of_mem_singleton {k : ℕ} {x : ℤ} {s : Fin k → ℤ}
    (hs : ∀ i : Fin k, s i ∈ ({x} : Finset ℤ)) : IsConstVector s :=
  fun i j => (mem_singleton.mp (hs i)).trans (mem_singleton.mp (hs j)).symm

lemma isConstVector_fin_three_iff (s : Fin 3 → ℤ) :
    IsConstVector s ↔ s 0 = s 2 ∧ s 1 = s 2 := by
  refine ⟨fun hs => ⟨hs 0 2, hs 1 2⟩, fun ⟨h02, h12⟩ i j => ?_⟩
  fin_cases i
  · fin_cases j
    · rfl
    · exact h02.trans h12.symm
    · exact h02
  · fin_cases j
    · exact h12.trans h02.symm
    · rfl
    · exact h12
  · fin_cases j
    · exact h02.symm
    · exact h12.symm
    · rfl

lemma sum_mul_affine_eq {k : ℕ} (a s : Fin k → ℤ) (u b : ℤ) :
    ∑ i : Fin k, a i * (u * s i + b) =
      u * (∑ i : Fin k, a i * s i) + b * (∑ i : Fin k, a i) := by
  calc
    ∑ i : Fin k, a i * (u * s i + b)
        = ∑ i : Fin k, (u * (a i * s i) + b * a i) := sum_congr rfl fun _ _ => by ring
    _ = (∑ i : Fin k, u * (a i * s i)) + ∑ i : Fin k, b * a i := sum_add_distrib
    _ = u * (∑ i : Fin k, a i * s i) + b * (∑ i : Fin k, a i) := by rw [← mul_sum, ← mul_sum]

lemma isConstVector_affine_iff {k : ℕ} {u : ℤ} (hu : u ≠ 0) (b : ℤ) (s : Fin k → ℤ) :
    IsConstVector (fun i => u * s i + b) ↔ IsConstVector s := by
  refine ⟨fun h i j => ?_, fun h i j => ?_⟩
  · have hij : u * s i + b = u * s j + b := h i j
    exact mul_left_cancel₀ hu (by linarith)
  · dsimp only
    rw [h i j]

lemma isLinearRelZero_affine_iff {k : ℕ} {a : Fin k → ℤ}
    (ha : ∑ i : Fin k, a i = 0) {u : ℤ} (hu : u ≠ 0) (b : ℤ) (s : Fin k → ℤ) :
    IsLinearRelZero a (fun i => u * s i + b) ↔ IsLinearRelZero a s := by
  rw [isLinearRelZero_iff, isLinearRelZero_iff, sum_mul_affine_eq, ha, mul_zero, add_zero,
    mul_eq_zero]
  exact ⟨fun h => h.resolve_left hu, Or.inr⟩

/-- A finite integer set `S : Finset ℤ` avoids nonconstant solutions to the homogeneous linear
relation with coefficient vector `a : Fin k → ℤ` when every `S`-valued solution tuple is
constant. -/
def AvoidsNonconstRel {k : ℕ} (S : Finset ℤ) (a : Fin k → ℤ) : Prop :=
  ∀ s : Fin k → ℤ, (∀ i, s i ∈ S) → IsLinearRelZero a s → IsConstVector s

@[scoped simp] lemma avoidsNonconstRel_iff {k : ℕ} (S : Finset ℤ) (a : Fin k → ℤ) :
    AvoidsNonconstRel S a ↔
      ∀ s : Fin k → ℤ, (∀ i, s i ∈ S) → IsLinearRelZero a s → IsConstVector s := Iff.rfl

@[scoped simp] lemma avoidsNonconstRel_empty {k : ℕ} (a : Fin k → ℤ) :
    AvoidsNonconstRel (∅ : Finset ℤ) a :=
  fun s hs _ i => False.elim (notMem_empty (s i) (hs i))

@[scoped simp] lemma avoidsNonconstRel_singleton {k : ℕ} (x : ℤ) (a : Fin k → ℤ) :
    AvoidsNonconstRel ({x} : Finset ℤ) a :=
  fun _ hs _ => isConstVector_of_mem_singleton hs

lemma avoidsNonconstRel_of_card_le_one {k : ℕ} {S : Finset ℤ} (hS : #S ≤ 1) (a : Fin k → ℤ) :
    AvoidsNonconstRel S a :=
  fun s hs _ i j => Finset.card_le_one.mp hS (s i) (hs i) (s j) (hs j)

lemma avoidsNonconstRel_of_dim_le_one {k : ℕ} (hk : k ≤ 1) (S : Finset ℤ) (a : Fin k → ℤ) :
    AvoidsNonconstRel S a :=
  fun s _ _ => isConstVector_of_dim_le_one hk s

lemma AvoidsNonconstRel.mono {k : ℕ} {S T : Finset ℤ} (hST : S ⊆ T) {a : Fin k → ℤ}
    (hT : AvoidsNonconstRel T a) : AvoidsNonconstRel S a :=
  fun s hs hrel => hT s (fun i => hST (hs i)) hrel

lemma avoidsNonconstRel_smul_coeff_iff {k : ℕ} (S : Finset ℤ) (a : Fin k → ℤ)
    {c : ℤ} (hc : c ≠ 0) :
    AvoidsNonconstRel S (fun i => c * a i) ↔ AvoidsNonconstRel S a := by
  have hrel : ∀ s : Fin k → ℤ, IsLinearRelZero (fun i => c * a i) s ↔ IsLinearRelZero a s := by
    intro s
    refine ⟨fun h => ?_, IsLinearRelZero.smul_left c⟩
    rw [isLinearRelZero_iff] at h ⊢
    have hsum : ∑ i : Fin k, c * a i * s i = c * ∑ i : Fin k, a i * s i := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    exact (mul_eq_zero.mp (hsum ▸ h)).resolve_left hc
  exact ⟨fun h s hs ha => h s hs ((hrel s).mpr ha), fun h s hs hca => h s hs ((hrel s).mp hca)⟩

lemma avoidsNonconstRel_neg_coeff_iff {k : ℕ} (S : Finset ℤ) (a : Fin k → ℤ) :
    AvoidsNonconstRel S (-a) ↔ AvoidsNonconstRel S a := by
  have heq : (-a : Fin k → ℤ) = fun i => (-1 : ℤ) * a i := funext fun i => by
    simp only [Pi.neg_apply, neg_one_mul]
  rw [heq]
  exact avoidsNonconstRel_smul_coeff_iff S a (by norm_num)

/-- Full affine invariance of `AvoidsNonconstRel`: for any translation-invariant coefficient tuple
`a` (`∑ i, a i = 0`), any nonzero dilation factor `u ≠ 0`, and any shift `b : ℤ`, the affine image
`S.image (fun x => u * x + b)` avoids nonconstant solutions to `a` if and only if `S` does. -/
theorem avoidsNonconstRel_image_affine_iff {k : ℕ} (S : Finset ℤ) {a : Fin k → ℤ}
    (ha : ∑ i : Fin k, a i = 0) {u : ℤ} (hu : u ≠ 0) (b : ℤ) :
    AvoidsNonconstRel (S.image (fun x => u * x + b)) a ↔ AvoidsNonconstRel S a := by
  constructor
  · intro himg s hs hrel
    have himg_mem : ∀ i : Fin k, u * s i + b ∈ S.image (fun x => u * x + b) :=
      fun i => mem_image_of_mem (fun x => u * x + b) (hs i)
    have himg_rel := (isLinearRelZero_affine_iff ha hu b s).mpr hrel
    exact (isConstVector_affine_iff hu b s).mp (himg (fun i => u * s i + b) himg_mem himg_rel)
  · intro hS t ht hrel
    have hex : ∀ i : Fin k, ∃ x ∈ S, u * x + b = t i := fun i => by
      simpa only [mem_image] using ht i
    choose s hs_mem hs_eq using hex
    have ht_eq : t = fun i => u * s i + b := funext fun i => (hs_eq i).symm
    rw [ht_eq] at hrel ⊢
    exact (isConstVector_affine_iff hu b s).mpr
      (hS s hs_mem ((isLinearRelZero_affine_iff ha hu b s).mp hrel))

theorem AvoidsNonconstRel.image_affine {k : ℕ} {S : Finset ℤ} {a : Fin k → ℤ}
    (ha : ∑ i : Fin k, a i = 0) (hS : AvoidsNonconstRel S a) {u : ℤ} (hu : u ≠ 0) (b : ℤ) :
    AvoidsNonconstRel (S.image (fun x => u * x + b)) a :=
  (avoidsNonconstRel_image_affine_iff S ha hu b).mpr hS

lemma avoidsNonconstRel_image_add_right_iff {k : ℕ} (S : Finset ℤ) {a : Fin k → ℤ}
    (ha : ∑ i : Fin k, a i = 0) (b : ℤ) :
    AvoidsNonconstRel (S.image (fun x => x + b)) a ↔ AvoidsNonconstRel S a := by
  have hfun : (fun x : ℤ => x + b) = fun x : ℤ => (1 : ℤ) * x + b := funext fun _ => by ring
  rw [hfun]
  exact avoidsNonconstRel_image_affine_iff S ha one_ne_zero b

/-- General vanishing-subsum obstruction: if a translation-invariant equation `∑ i, a i = 0` admits
a nonempty proper subset `T` of indices with `∑ i ∈ T, a i = 0` (i.e., genus greater than one),
then every finite set `S` avoiding nonconstant solutions to `a` has `#S ≤ 1`. -/
theorem card_le_one_of_avoidsNonconstRel_of_subsum_eq_zero {k : ℕ} {S : Finset ℤ}
    {a : Fin k → ℤ} (ha : ∑ i : Fin k, a i = 0) {T : Finset (Fin k)}
    (hT_ne : T.Nonempty) (hT_ne_univ : T ≠ Finset.univ) (hT_sum : ∑ i ∈ T, a i = 0)
    (hS : AvoidsNonconstRel S a) : #S ≤ 1 := by
  by_contra hlt
  have hone_lt : 1 < #S := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hone_lt
  obtain ⟨i₀, hi₀⟩ := hT_ne
  have hcompl_ne : Tᶜ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hT_ne_univ
    ext i
    simp only [mem_univ, iff_true]
    by_contra hin
    exact notMem_empty i (hemp ▸ Finset.mem_compl.mpr hin)
  obtain ⟨j₀, hj₀⟩ := hcompl_ne
  have hj₀_not : j₀ ∉ T := Finset.mem_compl.mp hj₀
  let s : Fin k → ℤ := fun i => if i ∈ T then x else y
  have hs_mem : ∀ i : Fin k, s i ∈ S := fun i => by
    dsimp only [s]
    split_ifs
    · exact hx
    · exact hy
  have hcompl_sum : ∑ i ∈ Tᶜ, a i = 0 := by
    have hsplit := Finset.sum_add_sum_compl T a
    omega
  have hs_rel : IsLinearRelZero a s := by
    rw [isLinearRelZero_iff, ← Finset.sum_add_sum_compl T (fun i => a i * s i)]
    have hsumT : ∑ i ∈ T, a i * s i = (∑ i ∈ T, a i) * x := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp only [s, hi, ↓reduceIte]
    have hsumTc : ∑ i ∈ Tᶜ, a i * s i = (∑ i ∈ Tᶜ, a i) * y := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp only [s, Finset.mem_compl.mp hi, ↓reduceIte]
    rw [hsumT, hsumTc, hT_sum, hcompl_sum, zero_mul, zero_mul, add_zero]
  have hconst := hS s hs_mem hs_rel i₀ j₀
  simp only [s, hi₀, hj₀_not, ↓reduceIte] at hconst
  exact hxy hconst

/-! ### 2. Bounded 3-variable star relations (`c₁ s₁ + c₂ s₂ = (c₁ + c₂) s₃`) -/

/-- A finite integer set `S : Finset ℤ` avoids bounded 3-variable star relations up to weight `L`
when every solution to `c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` in `S` with integer weights
`1 ≤ c₁, c₂ ≤ L` satisfies `s₁ = s₃` and `s₂ = s₃`. -/
def AvoidsBoundedStarInt (S : Finset ℤ) (L : ℕ) : Prop :=
  ∀ ⦃c₁ c₂ : ℕ⦄, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
    ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
      (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ + c₂ : ℕ) : ℤ) * s₃ → s₁ = s₃ ∧ s₂ = s₃

@[scoped simp] lemma avoidsBoundedStarInt_iff (S : Finset ℤ) (L : ℕ) :
    AvoidsBoundedStarInt S L ↔
      ∀ ⦃c₁ c₂ : ℕ⦄, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
          (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ + c₂ : ℕ) : ℤ) * s₃ →
            s₁ = s₃ ∧ s₂ = s₃ := Iff.rfl

/-- A finite natural-number set `S : Finset ℕ` avoids bounded 3-variable star relations up to
weight `L` when every solution to `c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` in `S` with weights
`1 ≤ c₁, c₂ ≤ L` satisfies `s₁ = s₃` and `s₂ = s₃`. -/
def AvoidsBoundedStarNat (S : Finset ℕ) (L : ℕ) : Prop :=
  ∀ ⦃c₁ c₂ : ℕ⦄, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
    ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
      c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃ → s₁ = s₃ ∧ s₂ = s₃

@[scoped simp] lemma avoidsBoundedStarNat_iff (S : Finset ℕ) (L : ℕ) :
    AvoidsBoundedStarNat S L ↔
      ∀ ⦃c₁ c₂ : ℕ⦄, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
          c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃ → s₁ = s₃ ∧ s₂ = s₃ := Iff.rfl

@[scoped simp] lemma avoidsBoundedStarInt_zero (S : Finset ℤ) : AvoidsBoundedStarInt S 0 :=
  fun _ _ hc₁ hc₁0 => by omega

@[scoped simp] lemma avoidsBoundedStarNat_zero (S : Finset ℕ) : AvoidsBoundedStarNat S 0 :=
  fun _ _ hc₁ hc₁0 => by omega

@[scoped simp] lemma avoidsBoundedStarInt_empty (L : ℕ) : AvoidsBoundedStarInt (∅ : Finset ℤ) L :=
  fun _ _ _ _ _ _ s₁ hs₁ => False.elim (notMem_empty s₁ hs₁)

@[scoped simp] lemma avoidsBoundedStarNat_empty (L : ℕ) : AvoidsBoundedStarNat (∅ : Finset ℕ) L :=
  fun _ _ _ _ _ _ s₁ hs₁ => False.elim (notMem_empty s₁ hs₁)

@[scoped simp] lemma avoidsBoundedStarInt_singleton (x : ℤ) (L : ℕ) :
    AvoidsBoundedStarInt ({x} : Finset ℤ) L := by
  intro _ _ _ _ _ _ s₁ hs₁ s₂ hs₂ s₃ hs₃ _
  rw [mem_singleton.mp hs₁, mem_singleton.mp hs₂, mem_singleton.mp hs₃]
  exact ⟨rfl, rfl⟩

@[scoped simp] lemma avoidsBoundedStarNat_singleton (x : ℕ) (L : ℕ) :
    AvoidsBoundedStarNat ({x} : Finset ℕ) L := by
  intro _ _ _ _ _ _ s₁ hs₁ s₂ hs₂ s₃ hs₃ _
  rw [mem_singleton.mp hs₁, mem_singleton.mp hs₂, mem_singleton.mp hs₃]
  exact ⟨rfl, rfl⟩

lemma AvoidsBoundedStarInt.mono_finset {S T : Finset ℤ} (hST : S ⊆ T) {L : ℕ}
    (hT : AvoidsBoundedStarInt T L) : AvoidsBoundedStarInt S L :=
  fun _ _ hc₁ hc₁L hc₂ hc₂L s₁ hs₁ s₂ hs₂ s₃ hs₃ heq =>
    hT hc₁ hc₁L hc₂ hc₂L s₁ (hST hs₁) s₂ (hST hs₂) s₃ (hST hs₃) heq

lemma AvoidsBoundedStarNat.mono_finset {S T : Finset ℕ} (hST : S ⊆ T) {L : ℕ}
    (hT : AvoidsBoundedStarNat T L) : AvoidsBoundedStarNat S L :=
  fun _ _ hc₁ hc₁L hc₂ hc₂L s₁ hs₁ s₂ hs₂ s₃ hs₃ heq =>
    hT hc₁ hc₁L hc₂ hc₂L s₁ (hST hs₁) s₂ (hST hs₂) s₃ (hST hs₃) heq

lemma AvoidsBoundedStarInt.anti_bound {S : Finset ℤ} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (hS : AvoidsBoundedStarInt S L₂) : AvoidsBoundedStarInt S L₁ :=
  fun _ _ hc₁ hc₁L hc₂ hc₂L s₁ hs₁ s₂ hs₂ s₃ hs₃ heq =>
    hS hc₁ (le_trans hc₁L hL) hc₂ (le_trans hc₂L hL) s₁ hs₁ s₂ hs₂ s₃ hs₃ heq

lemma AvoidsBoundedStarNat.anti_bound {S : Finset ℕ} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (hS : AvoidsBoundedStarNat S L₂) : AvoidsBoundedStarNat S L₁ :=
  fun _ _ hc₁ hc₁L hc₂ hc₂L s₁ hs₁ s₂ hs₂ s₃ hs₃ heq =>
    hS hc₁ (le_trans hc₁L hL) hc₂ (le_trans hc₂L hL) s₁ hs₁ s₂ hs₂ s₃ hs₃ heq

/-- Cast equivalence between natural-number bounded-star avoidance on `S : Finset ℕ` and integer
bounded-star avoidance on `S.image Nat.cast`. -/
theorem avoidsBoundedStarNat_iff_map_int (S : Finset ℕ) (L : ℕ) :
    AvoidsBoundedStarNat S L ↔ AvoidsBoundedStarInt (S.image Nat.cast) L := by
  constructor
  · intro hS c₁ c₂ hc₁ hc₁L hc₂ hc₂L s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    rcases mem_image.mp hs₁ with ⟨n₁, hn₁, rfl⟩
    rcases mem_image.mp hs₂ with ⟨n₂, hn₂, rfl⟩
    rcases mem_image.mp hs₃ with ⟨n₃, hn₃, rfl⟩
    obtain ⟨h13, h23⟩ := hS hc₁ hc₁L hc₂ hc₂L n₁ hn₁ n₂ hn₂ n₃ hn₃ (by exact_mod_cast heq)
    exact ⟨congrArg Nat.cast h13, congrArg Nat.cast h23⟩
  · intro hS c₁ c₂ hc₁ hc₁L hc₂ hc₂L n₁ hn₁ n₂ hn₂ n₃ hn₃ heq
    obtain ⟨h13, h23⟩ :=
      hS hc₁ hc₁L hc₂ hc₂L (n₁ : ℤ) (mem_image_of_mem Nat.cast hn₁)
        (n₂ : ℤ) (mem_image_of_mem Nat.cast hn₂)
        (n₃ : ℤ) (mem_image_of_mem Nat.cast hn₃) (by exact_mod_cast heq)
    exact ⟨Nat.cast_injective h13, Nat.cast_injective h23⟩

/-- Equivalence between `AvoidsBoundedStarInt S L` and simultaneous `AvoidsNonconstRel` avoidance
for all 3-variable star coefficient vectors `![c₁, c₂, -(c₁ + c₂)]` with `1 ≤ c₁, c₂ ≤ L`. -/
theorem avoidsBoundedStarInt_iff_avoidsNonconstRel (S : Finset ℤ) (L : ℕ) :
    AvoidsBoundedStarInt S L ↔
      ∀ ⦃c₁ c₂ : ℕ⦄, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        AvoidsNonconstRel S ![(c₁ : ℤ), (c₂ : ℤ), -((c₁ + c₂ : ℕ) : ℤ)] := by
  constructor
  · intro hS c₁ c₂ hc₁ hc₁L hc₂ hc₂L s hs hrel
    rw [isLinearRelZero_iff, Fin.sum_univ_three] at hrel
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrel
    exact (isConstVector_fin_three_iff s).mpr
      (hS hc₁ hc₁L hc₂ hc₂L (s 0) (hs 0) (s 1) (hs 1) (s 2) (hs 2) (by linarith))
  · intro hrel c₁ c₂ hc₁ hc₁L hc₂ hc₂L s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    let s : Fin 3 → ℤ := ![s₁, s₂, s₃]
    have hs_mem : ∀ i : Fin 3, s i ∈ S := fun i => by
      fin_cases i
      · exact hs₁
      · exact hs₂
      · exact hs₃
    have hs_zero : IsLinearRelZero ![(c₁ : ℤ), (c₂ : ℤ), -((c₁ + c₂ : ℕ) : ℤ)] s := by
      rw [isLinearRelZero_iff, Fin.sum_univ_three]
      simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    have hconst := hrel hc₁ hc₁L hc₂ hc₂L s hs_mem hs_zero
    exact ⟨hconst 0 2, hconst 1 2⟩

lemma sum_star_coeff_eq_zero (c₁ c₂ : ℕ) :
    ∑ i : Fin 3, (![(c₁ : ℤ), (c₂ : ℤ), -((c₁ + c₂ : ℕ) : ℤ)] : Fin 3 → ℤ) i = 0 := by
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_add]
  ring

/-- Every 3-variable star equation `c₁ s₁ + c₂ s₂ - (c₁ + c₂) s₃ = 0` with positive weights
`1 ≤ c₁` and `1 ≤ c₂` has Ruzsa genus one: no nonempty proper subset of indices in `Fin 3` has
zero coefficient sum. -/
theorem subsum_star_coeff_ne_zero {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    {T : Finset (Fin 3)} (hT_ne : T.Nonempty) (hT_lt : T ≠ Finset.univ) :
    ∑ i ∈ T, (![(c₁ : ℤ), (c₂ : ℤ), -((c₁ + c₂ : ℕ) : ℤ)] : Fin 3 → ℤ) i ≠ 0 := by
  let a : Fin 3 → ℤ := ![(c₁ : ℤ), (c₂ : ℤ), -((c₁ + c₂ : ℕ) : ℤ)]
  have h0_eq : a 0 = (c₁ : ℤ) := rfl
  have h1_eq : a 1 = (c₂ : ℤ) := rfl
  have h2_eq : a 2 = -((c₁ + c₂ : ℕ) : ℤ) := rfl
  have ha0 : 1 ≤ a 0 := h0_eq ▸ by exact_mod_cast hc₁
  have ha1 : 1 ≤ a 1 := h1_eq ▸ by exact_mod_cast hc₂
  have hsum_all : a 0 + a 1 + a 2 = 0 := by
    rw [h0_eq, h1_eq, h2_eq, Nat.cast_add]
    ring
  have hsub : ∑ i ∈ T, a i =
      (if (0 : Fin 3) ∈ T then a 0 else 0) + (if (1 : Fin 3) ∈ T then a 1 else 0) +
      (if (2 : Fin 3) ∈ T then a 2 else 0) := by
    have hfilter : T = Finset.univ.filter (fun i : Fin 3 => i ∈ T) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
    conv_lhs => rw [hfilter]
    rw [Finset.sum_filter, Fin.sum_univ_three]
  change ∑ i ∈ T, a i ≠ 0
  rw [hsub]
  by_cases h0 : (0 : Fin 3) ∈ T
  · by_cases h1 : (1 : Fin 3) ∈ T
    · have h2 : (2 : Fin 3) ∉ T := fun h2in => hT_lt <| by
        ext i
        simp only [mem_univ, iff_true]
        fin_cases i
        · exact h0
        · exact h1
        · exact h2in
      simp only [h0, h1, h2, ↓reduceIte]
      omega
    · by_cases h2 : (2 : Fin 3) ∈ T
      · simp only [h0, h1, h2, ↓reduceIte]
        omega
      · simp only [h0, h1, h2, ↓reduceIte]
        omega
  · by_cases h1 : (1 : Fin 3) ∈ T
    · by_cases h2 : (2 : Fin 3) ∈ T
      · simp only [h0, h1, h2, ↓reduceIte]
        omega
      · simp only [h0, h1, h2, ↓reduceIte]
        omega
    · obtain ⟨i₀, hi₀⟩ := hT_ne
      have h2 : (2 : Fin 3) ∈ T := by
        fin_cases i₀
        · exact absurd hi₀ h0
        · exact absurd hi₀ h1
        · exact hi₀
      simp only [h0, h1, h2, ↓reduceIte]
      omega

/-- At `L = 1`, `AvoidsBoundedStarInt S 1` specializes to avoidance of nonconstant 3-term
arithmetic progressions `s₁ + s₂ = 2 * s₃`. -/
theorem avoidsBoundedStarInt_one_iff (S : Finset ℤ) :
    AvoidsBoundedStarInt S 1 ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃ := by
  constructor
  · intro hS s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    have heq' : ((1 : ℕ) : ℤ) * s₁ + ((1 : ℕ) : ℤ) * s₂ = ((1 + 1 : ℕ) : ℤ) * s₃ := by
      push_cast
      linarith
    exact hS le_rfl le_rfl le_rfl le_rfl s₁ hs₁ s₂ hs₂ s₃ hs₃ heq'
  · intro hS c₁ c₂ hc₁ hc₁1 hc₂ hc₂1 s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    have hc₁_eq : c₁ = 1 := le_antisymm hc₁1 hc₁
    have hc₂_eq : c₂ = 1 := le_antisymm hc₂1 hc₂
    subst hc₁_eq
    subst hc₂_eq
    push_cast at heq
    exact hS s₁ hs₁ s₂ hs₂ s₃ hs₃ (by linarith)

theorem avoidsBoundedStarNat_one_iff (S : Finset ℕ) :
    AvoidsBoundedStarNat S 1 ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃ := by
  constructor
  · intro hS s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    exact hS le_rfl le_rfl le_rfl le_rfl s₁ hs₁ s₂ hs₂ s₃ hs₃ (by omega)
  · intro hS c₁ c₂ hc₁ hc₁1 hc₂ hc₂1 s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    have hc₁_eq : c₁ = 1 := le_antisymm hc₁1 hc₁
    have hc₂_eq : c₂ = 1 := le_antisymm hc₂1 hc₂
    subst hc₁_eq
    subst hc₂_eq
    exact hS s₁ hs₁ s₂ hs₂ s₃ hs₃ (by omega)

theorem avoidsBoundedStarInt_one_iff_avoidsNonconstRel (S : Finset ℤ) :
    AvoidsBoundedStarInt S 1 ↔ AvoidsNonconstRel S ![1, 1, -2] := by
  have hvec : (![((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ), -((1 + 1 : ℕ) : ℤ)] : Fin 3 → ℤ) = ![1, 1, -2] := by
    norm_num
  rw [avoidsBoundedStarInt_iff_avoidsNonconstRel]
  constructor
  · intro h
    rw [← hvec]
    exact h le_rfl le_rfl le_rfl le_rfl
  · intro h c₁ c₂ hc₁ hc₁1 hc₂ hc₂1
    have hc₁_eq : c₁ = 1 := le_antisymm hc₁1 hc₁
    have hc₂_eq : c₂ = 1 := le_antisymm hc₂1 hc₂
    subst hc₁_eq
    subst hc₂_eq
    rwa [hvec]

/-- Full affine invariance of `AvoidsBoundedStarInt`: for every nonzero integer dilation `u ≠ 0`
and shift `b : ℤ`, `S.image (fun x => u * x + b)` avoids bounded star relations up to `L` if and
only if `S` does. -/
theorem avoidsBoundedStarInt_image_affine_iff (S : Finset ℤ) (L : ℕ) {u : ℤ} (hu : u ≠ 0)
    (b : ℤ) :
    AvoidsBoundedStarInt (S.image (fun x => u * x + b)) L ↔ AvoidsBoundedStarInt S L := by
  rw [avoidsBoundedStarInt_iff_avoidsNonconstRel, avoidsBoundedStarInt_iff_avoidsNonconstRel]
  exact ⟨fun h _ _ hc₁ hc₁L hc₂ hc₂L =>
      (avoidsNonconstRel_image_affine_iff S (sum_star_coeff_eq_zero _ _) hu b).mp
        (h hc₁ hc₁L hc₂ hc₂L),
    fun h _ _ hc₁ hc₁L hc₂ hc₂L =>
      (avoidsNonconstRel_image_affine_iff S (sum_star_coeff_eq_zero _ _) hu b).mpr
        (h hc₁ hc₁L hc₂ hc₂L)⟩

theorem AvoidsBoundedStarInt.image_affine {S : Finset ℤ} {L : ℕ}
    (hS : AvoidsBoundedStarInt S L) {u : ℤ} (hu : u ≠ 0) (b : ℤ) :
    AvoidsBoundedStarInt (S.image (fun x => u * x + b)) L :=
  (avoidsBoundedStarInt_image_affine_iff S L hu b).mpr hS

private lemma eq_of_pos_comb_ge {c₁ c₂ s₁ s₂ s₃ : ℤ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (h1 : s₃ ≤ s₁) (h2 : s₃ ≤ s₂) (hbal : c₁ * (s₁ - s₃) + c₂ * (s₂ - s₃) = 0) :
    s₁ = s₃ ∧ s₂ = s₃ := by
  have hd1 : 0 ≤ c₁ * (s₁ - s₃) := mul_nonneg (by omega) (by omega)
  have hd2 : 0 ≤ c₂ * (s₂ - s₃) := mul_nonneg (by omega) (by omega)
  have hz1 := mul_eq_zero.mp (by omega : c₁ * (s₁ - s₃) = 0)
  have hz2 := mul_eq_zero.mp (by omega : c₂ * (s₂ - s₃) = 0)
  omega

private lemma eq_of_pos_comb_le {c₁ c₂ s₁ s₂ s₃ : ℤ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (h1 : s₁ ≤ s₃) (h2 : s₂ ≤ s₃) (hbal : c₁ * (s₁ - s₃) + c₂ * (s₂ - s₃) = 0) :
    s₁ = s₃ ∧ s₂ = s₃ := by
  have hd1 : c₁ * (s₁ - s₃) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have hd2 : c₂ * (s₂ - s₃) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have hz1 := mul_eq_zero.mp (by omega : c₁ * (s₁ - s₃) = 0)
  have hz2 := mul_eq_zero.mp (by omega : c₂ * (s₂ - s₃) = 0)
  omega

/-- Every two-element integer set `{a, b}` avoids bounded star relations for arbitrary weight
bounds `L : ℕ`, since neither endpoint of an interval is a strict interior convex combination. -/
theorem avoidsBoundedStarInt_pair (a b : ℤ) (L : ℕ) :
    AvoidsBoundedStarInt ({a, b} : Finset ℤ) L := by
  intro c₁ c₂ hc₁ _ hc₂ _ s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
  have hc₁_pos : (1 : ℤ) ≤ (c₁ : ℤ) := by exact_mod_cast hc₁
  have hc₂_pos : (1 : ℤ) ≤ (c₂ : ℤ) := by exact_mod_cast hc₂
  have hbal : (c₁ : ℤ) * (s₁ - s₃) + (c₂ : ℤ) * (s₂ - s₃) = 0 := by
    push_cast at heq
    linarith
  simp only [mem_insert, mem_singleton] at hs₁ hs₂ hs₃
  rcases le_total a b with hab | hba
  · rcases hs₃ with h3a | h3b
    · exact eq_of_pos_comb_ge hc₁_pos hc₂_pos (by omega) (by omega) hbal
    · exact eq_of_pos_comb_le hc₁_pos hc₂_pos (by omega) (by omega) hbal
  · rcases hs₃ with h3a | h3b
    · exact eq_of_pos_comb_le hc₁_pos hc₂_pos (by omega) (by omega) hbal
    · exact eq_of_pos_comb_ge hc₁_pos hc₂_pos (by omega) (by omega) hbal

theorem avoidsBoundedStarInt_of_card_le_two {S : Finset ℤ} (hS : #S ≤ 2) (L : ℕ) :
    AvoidsBoundedStarInt S L := by
  have hcases : #S = 0 ∨ #S = 1 ∨ #S = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    exact avoidsBoundedStarInt_empty L
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact avoidsBoundedStarInt_singleton a L
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
    exact avoidsBoundedStarInt_pair a b L

theorem avoidsBoundedStarNat_pair (a b : ℕ) (L : ℕ) :
    AvoidsBoundedStarNat ({a, b} : Finset ℕ) L := by
  rw [avoidsBoundedStarNat_iff_map_int]
  simp only [image_insert, image_singleton]
  exact avoidsBoundedStarInt_pair (a : ℤ) (b : ℤ) L

theorem avoidsBoundedStarNat_of_card_le_two {S : Finset ℕ} (hS : #S ≤ 2) (L : ℕ) :
    AvoidsBoundedStarNat S L := by
  rw [avoidsBoundedStarNat_iff_map_int]
  exact avoidsBoundedStarInt_of_card_le_two (le_trans Finset.card_image_le hS) L

/-- Gap-ratio characterization of bounded-star avoidance on strictly ordered 3-element integer
sets `{x, y, z}` (`x < y < z`): `{x, y, z}` avoids star relations of weight `≤ L` if and only if
no positive weights `1 ≤ c₁, c₂ ≤ L` satisfy `c₁ * (y - x) = c₂ * (z - y)`. -/
theorem avoidsBoundedStarInt_triple_iff {x y z : ℤ} (hxy : x < y) (hyz : y < z) (L : ℕ) :
    AvoidsBoundedStarInt ({x, y, z} : Finset ℤ) L ↔
      ∀ ⦃c₁ c₂ : ℕ⦄, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
        (c₁ : ℤ) * (y - x) ≠ (c₂ : ℤ) * (z - y) := by
  constructor
  · intro hS c₁ c₂ hc₁ hc₁L hc₂ hc₂L hgap
    have heq : (c₁ : ℤ) * x + (c₂ : ℤ) * z = ((c₁ + c₂ : ℕ) : ℤ) * y := by
      push_cast
      linarith
    have hx_mem : x ∈ ({x, y, z} : Finset ℤ) := by simp only [mem_insert, true_or]
    have hy_mem : y ∈ ({x, y, z} : Finset ℤ) := by simp only [mem_insert, or_true, true_or]
    have hz_mem : z ∈ ({x, y, z} : Finset ℤ) := by simp only [mem_insert, mem_singleton, or_true]
    obtain ⟨hxy_eq, _⟩ := hS hc₁ hc₁L hc₂ hc₂L x hx_mem z hz_mem y hy_mem heq
    omega
  · intro hgap c₁ c₂ hc₁ hc₁L hc₂ hc₂L s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    have hc₁_pos : (1 : ℤ) ≤ (c₁ : ℤ) := by exact_mod_cast hc₁
    have hc₂_pos : (1 : ℤ) ≤ (c₂ : ℤ) := by exact_mod_cast hc₂
    have hbal : (c₁ : ℤ) * (s₁ - s₃) + (c₂ : ℤ) * (s₂ - s₃) = 0 := by
      push_cast at heq
      linarith
    simp only [mem_insert, mem_singleton] at hs₁ hs₂ hs₃
    rcases hs₃ with h3x | h3y | h3z
    · exact eq_of_pos_comb_ge hc₁_pos hc₂_pos (by omega) (by omega) hbal
    · subst h3y
      rcases hs₁ with rfl | rfl | rfl
      · rcases hs₂ with rfl | rfl | rfl
        · exact absurd (eq_of_pos_comb_le hc₁_pos hc₂_pos (by omega) (by omega) hbal).1 (by omega)
        · exact absurd (eq_of_pos_comb_le hc₁_pos hc₂_pos (by omega) le_rfl hbal).1 (by omega)
        · exact False.elim (hgap hc₁ hc₁L hc₂ hc₂L (by linarith))
      · rcases hs₂ with rfl | rfl | rfl
        · exact absurd (eq_of_pos_comb_le hc₁_pos hc₂_pos le_rfl (by omega) hbal).2 (by omega)
        · exact ⟨rfl, rfl⟩
        · exact absurd (eq_of_pos_comb_ge hc₁_pos hc₂_pos le_rfl (by omega) hbal).2 (by omega)
      · rcases hs₂ with rfl | rfl | rfl
        · exact False.elim (hgap hc₂ hc₂L hc₁ hc₁L (by linarith))
        · exact absurd (eq_of_pos_comb_ge hc₁_pos hc₂_pos (by omega) le_rfl hbal).1 (by omega)
        · exact absurd (eq_of_pos_comb_ge hc₁_pos hc₂_pos (by omega) (by omega) hbal).1 (by omega)
    · exact eq_of_pos_comb_le hc₁_pos hc₂_pos (by omega) (by omega) hbal

/-- Concrete 3-element star-avoidance witness `{1, 2, 4}` at `L = 1` (3-AP-free). -/
lemma avoidsBoundedStarInt_one_two_four :
    AvoidsBoundedStarInt ({1, 2, 4} : Finset ℤ) 1 := by
  rw [avoidsBoundedStarInt_triple_iff (by omega) (by omega)]
  intro c₁ c₂ hc₁ hc₁1 hc₂ hc₂1
  omega

lemma avoidsBoundedStarNat_one_two_four :
    AvoidsBoundedStarNat ({1, 2, 4} : Finset ℕ) 1 := by
  rw [avoidsBoundedStarNat_iff_map_int]
  simpa only [image_insert, image_singleton, Nat.cast_one, Nat.cast_ofNat] using
    avoidsBoundedStarInt_one_two_four

lemma not_avoidsBoundedStarInt_one_two_four_two :
    ¬ AvoidsBoundedStarInt ({1, 2, 4} : Finset ℤ) 2 := by
  rw [avoidsBoundedStarInt_triple_iff (by omega) (by omega)]
  intro h
  exact h (c₁ := 2) (c₂ := 1) (by omega) (by omega) (by omega) (by omega) (by norm_num)

lemma avoidsNonconstRel_three_ap_one_two_four :
    AvoidsNonconstRel ({1, 2, 4} : Finset ℤ) ![1, 1, -2] :=
  (avoidsBoundedStarInt_one_iff_avoidsNonconstRel ({1, 2, 4} : Finset ℤ)).mp
    avoidsBoundedStarInt_one_two_four

/-- Concrete 3-element star-avoidance witness `{1, 3, 8}` up to weight `L = 4` (with consecutive
gaps `2` and `5`, failing first at `L = 5` via `5 * 1 + 2 * 8 = 7 * 3`). -/
lemma avoidsBoundedStarInt_one_three_eight :
    AvoidsBoundedStarInt ({1, 3, 8} : Finset ℤ) 4 := by
  rw [avoidsBoundedStarInt_triple_iff (by omega) (by omega)]
  intro c₁ c₂ hc₁ hc₁4 hc₂ hc₂4
  omega

lemma avoidsBoundedStarNat_one_three_eight :
    AvoidsBoundedStarNat ({1, 3, 8} : Finset ℕ) 4 := by
  rw [avoidsBoundedStarNat_iff_map_int]
  simpa only [image_insert, image_singleton, Nat.cast_one, Nat.cast_ofNat] using
    avoidsBoundedStarInt_one_three_eight

lemma not_avoidsBoundedStarInt_one_three_eight_five :
    ¬ AvoidsBoundedStarInt ({1, 3, 8} : Finset ℤ) 5 := by
  rw [avoidsBoundedStarInt_triple_iff (by omega) (by omega)]
  intro h
  exact h (c₁ := 5) (c₂ := 2) (by omega) (by omega) (by omega) (by omega) (by norm_num)

lemma avoidsNonconstRel_three_ap_one_three_eight :
    AvoidsNonconstRel ({1, 3, 8} : Finset ℤ) ![1, 1, -2] :=
  (avoidsBoundedStarInt_one_iff_avoidsNonconstRel ({1, 3, 8} : Finset ℤ)).mp
    (avoidsBoundedStarInt_one_three_eight.anti_bound (by omega))

/-- Concrete 3-element star-avoidance witness `{1, 4, 10}` at `L = 1` (failing at `L = 2` via
`2 * 1 + 1 * 10 = 3 * 4`). -/
lemma avoidsBoundedStarInt_one_four_ten :
    AvoidsBoundedStarInt ({1, 4, 10} : Finset ℤ) 1 := by
  rw [avoidsBoundedStarInt_triple_iff (by omega) (by omega)]
  intro c₁ c₂ hc₁ hc₁1 hc₂ hc₂1
  omega

lemma avoidsBoundedStarNat_one_four_ten :
    AvoidsBoundedStarNat ({1, 4, 10} : Finset ℕ) 1 := by
  rw [avoidsBoundedStarNat_iff_map_int]
  simpa only [image_insert, image_singleton, Nat.cast_one, Nat.cast_ofNat] using
    avoidsBoundedStarInt_one_four_ten

lemma not_avoidsBoundedStarInt_one_four_ten_two :
    ¬ AvoidsBoundedStarInt ({1, 4, 10} : Finset ℤ) 2 := by
  rw [avoidsBoundedStarInt_triple_iff (by omega) (by omega)]
  intro h
  exact h (c₁ := 2) (c₂ := 1) (by omega) (by omega) (by omega) (by omega) (by norm_num)

/-! ### 3. Shifted base-`B` digit evaluations and Ruzsa's 4-variable sphere obstruction -/

/-- The 1-shifted base-`B` integer evaluation `1 + ∑ j : Fin n, (v j : ℤ) * (B : ℤ) ^ j.val` of a
digit vector `v : Fin n → ℕ`, mapping `{0, ..., B - 1}^n` bijectively into `[1, B^n]`. -/
def shiftedRadixEval {n : ℕ} (B : ℕ) (v : Fin n → ℕ) : ℤ :=
  1 + ∑ j : Fin n, (v j : ℤ) * (B : ℤ) ^ j.val

lemma shiftedRadixEval_def {n : ℕ} (B : ℕ) (v : Fin n → ℕ) :
    shiftedRadixEval B v = 1 + ∑ j : Fin n, (v j : ℤ) * (B : ℤ) ^ j.val := rfl

@[scoped simp]
lemma shiftedRadixEval_zero_vec {n : ℕ} (B : ℕ) :
    shiftedRadixEval B (0 : Fin n → ℕ) = 1 := by
  simp only [shiftedRadixEval_def, Pi.zero_apply, Nat.cast_zero, zero_mul, sum_const_zero,
    add_zero]

lemma shiftedRadixEval_succ {n : ℕ} (B : ℕ) (v : Fin (n + 1) → ℕ) :
    shiftedRadixEval B v =
      (v 0 : ℤ) + (B : ℤ) * shiftedRadixEval B (fun j : Fin n => v j.succ) + (1 - (B : ℤ)) := by
  rw [shiftedRadixEval_def, shiftedRadixEval_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  have htail : ∑ i : Fin n, (v i.succ : ℤ) * (B : ℤ) ^ (i.val + 1) =
      (B : ℤ) * ∑ i : Fin n, (v i.succ : ℤ) * (B : ℤ) ^ i.val := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [htail]
  ring

lemma one_le_shiftedRadixEval {n : ℕ} (B : ℕ) (v : Fin n → ℕ) : 1 ≤ shiftedRadixEval B v := by
  rw [shiftedRadixEval_def]
  have hnonneg : 0 ≤ ∑ j : Fin n, (v j : ℤ) * (B : ℤ) ^ j.val := sum_nonneg fun _ _ => by positivity
  linarith

lemma shiftedRadixEval_le_pow {n B : ℕ} {v : Fin n → ℕ} (hv : ∀ j : Fin n, v j < B) :
    shiftedRadixEval B v ≤ (B : ℤ) ^ n := by
  induction n with
  | zero => simp only [shiftedRadixEval_def, univ_eq_empty, sum_empty, add_zero, pow_zero, le_refl]
  | succ m ih =>
    rw [shiftedRadixEval_def, Fin.sum_univ_castSucc]
    have hprev :
        1 + ∑ i : Fin m, (v i.castSucc : ℤ) * (B : ℤ) ^ (i.castSucc).val ≤ (B : ℤ) ^ m := by
      simpa only [shiftedRadixEval_def, Fin.val_castSucc] using ih (fun i => hv i.castSucc)
    have hlast_lt : (v (Fin.last m) : ℤ) ≤ (B : ℤ) - 1 := by
      have hl := hv (Fin.last m)
      omega
    have hlast_mul :
        (v (Fin.last m) : ℤ) * (B : ℤ) ^ (Fin.last m).val ≤ ((B : ℤ) - 1) * (B : ℤ) ^ m := by
      rw [Fin.val_last]
      exact mul_le_mul_of_nonneg_right hlast_lt (by positivity)
    have hpow_succ : (B : ℤ) ^ (m + 1) = (B : ℤ) ^ m + ((B : ℤ) - 1) * (B : ℤ) ^ m := by ring
    linarith

lemma shiftedRadixEval_mem_Icc {n B : ℕ} {v : Fin n → ℕ} (hv : ∀ j : Fin n, v j < B) :
    shiftedRadixEval B v ∈ Finset.Icc (1 : ℤ) ((B : ℤ) ^ n) :=
  Finset.mem_Icc.mpr ⟨one_le_shiftedRadixEval B v, shiftedRadixEval_le_pow hv⟩

/-- Uniqueness of base-`B` expansions: `shiftedRadixEval B` is injective on digit vectors in
`{0, ..., B - 1}^n`. -/
theorem shiftedRadixEval_injective_of_lt {n B : ℕ} {u v : Fin n → ℕ}
    (hu : ∀ j : Fin n, u j < B) (hv : ∀ j : Fin n, v j < B)
    (heq : shiftedRadixEval B u = shiftedRadixEval B v) : u = v := by
  induction n with
  | zero => exact funext fun j => Fin.elim0 j
  | succ m ih =>
    have hu0 : (u 0 : ℤ) < (B : ℤ) := by exact_mod_cast hu 0
    have hv0 : (v 0 : ℤ) < (B : ℤ) := by exact_mod_cast hv 0
    have hu0_nn : 0 ≤ (u 0 : ℤ) := by positivity
    have hv0_nn : 0 ≤ (v 0 : ℤ) := by positivity
    rw [shiftedRadixEval_succ, shiftedRadixEval_succ] at heq
    set su := shiftedRadixEval B (fun j : Fin m => u j.succ)
    set sv := shiftedRadixEval B (fun j : Fin m => v j.succ)
    have hdiff : (u 0 : ℤ) - (v 0 : ℤ) = (B : ℤ) * (sv - su) := by linarith
    have htail_eq : sv - su = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : sv - su ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ sv - su := by omega
        nlinarith
    have hu0_eq : u 0 = v 0 := by
      rw [htail_eq, mul_zero] at hdiff
      exact_mod_cast (by linarith : (u 0 : ℤ) = (v 0 : ℤ))
    have hrec := ih (fun j => hu j.succ) (fun j => hv j.succ) (by linarith)
    exact funext (Fin.cases hu0_eq (congrFun hrec))

/-- Pointwise vector equality `u₁ + u₂ = w₁ + w₂` in `Fin n → ℕ` lifts directly to integer
equality `shiftedRadixEval B u₁ + shiftedRadixEval B u₂ = shiftedRadixEval B w₁ + ...` for every
radix `B`. -/
theorem shiftedRadixEval_add_eq_add_of_vec_add_eq {n : ℕ} (B : ℕ) {u₁ u₂ w₁ w₂ : Fin n → ℕ}
    (hadd : u₁ + u₂ = w₁ + w₂) :
    shiftedRadixEval B u₁ + shiftedRadixEval B u₂ =
      shiftedRadixEval B w₁ + shiftedRadixEval B w₂ := by
  have hcombine : ∀ x y : Fin n → ℕ, shiftedRadixEval B x + shiftedRadixEval B y =
      2 + ∑ j : Fin n, (((x + y) j : ℕ) : ℤ) * (B : ℤ) ^ j.val := fun x y => by
    rw [shiftedRadixEval_def, shiftedRadixEval_def]
    have hsum : (∑ j : Fin n, (x j : ℤ) * (B : ℤ) ^ j.val) +
        ∑ j : Fin n, (y j : ℤ) * (B : ℤ) ^ j.val =
        ∑ j : Fin n, (((x + y) j : ℕ) : ℤ) * (B : ℤ) ^ j.val := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Nat.cast_add]
      ring
    linarith
  rw [hcombine u₁ u₂, hcombine w₁ w₂, hadd]

/-- First `{0, 1}` vector `![1, 1, 0, 0]` in Ruzsa's 4-variable Euclidean sphere counterexample. -/
def ruzsaVec0 : Fin 4 → ℕ := ![1, 1, 0, 0]

/-- Second `{0, 1}` vector `![0, 0, 1, 1]` in Ruzsa's 4-variable Euclidean sphere counterexample. -/
def ruzsaVec1 : Fin 4 → ℕ := ![0, 0, 1, 1]

/-- Third `{0, 1}` vector `![1, 0, 1, 0]` in Ruzsa's 4-variable Euclidean sphere counterexample. -/
def ruzsaVec2 : Fin 4 → ℕ := ![1, 0, 1, 0]

/-- Fourth `{0, 1}` vector `![0, 1, 0, 1]` in Ruzsa's 4-variable Euclidean sphere counterexample. -/
def ruzsaVec3 : Fin 4 → ℕ := ![0, 1, 0, 1]

/-- The indexed family of Ruzsa's four `{0, 1}` digit vectors in `Fin 4 → ℕ` of squared Euclidean
norm `2`. -/
def ruzsaSphereVec : Fin 4 → Fin 4 → ℕ := ![ruzsaVec0, ruzsaVec1, ruzsaVec2, ruzsaVec3]

/-- The shifted base-`B` integer evaluations of Ruzsa's four `{0, 1}` sphere vectors. -/
def ruzsaSphereEval (B : ℕ) : Fin 4 → ℤ := fun i => shiftedRadixEval B (ruzsaSphereVec i)

/-- The finite integer subset formed by the shifted base-`B` evaluations of Ruzsa's four `{0, 1}`
sphere vectors. -/
def ruzsaSphereFinset (B : ℕ) : Finset ℤ := Finset.univ.image (ruzsaSphereEval B)

private lemma ruzsaSphereVec_eq_zero_or_one_all :
    ∀ i j : Fin 4, ruzsaSphereVec i j = 0 ∨ ruzsaSphereVec i j = 1 := by decide

lemma ruzsaSphereVec_eq_zero_or_one (i j : Fin 4) :
    ruzsaSphereVec i j = 0 ∨ ruzsaSphereVec i j = 1 := ruzsaSphereVec_eq_zero_or_one_all i j

lemma ruzsaSphereVec_le_one (i j : Fin 4) : ruzsaSphereVec i j ≤ 1 := by
  rcases ruzsaSphereVec_eq_zero_or_one i j with h0 | h1
  · omega
  · omega

lemma ruzsaSphereVec_lt_of_two_le {B : ℕ} (hB : 2 ≤ B) (i j : Fin 4) : ruzsaSphereVec i j < B := by
  have hle := ruzsaSphereVec_le_one i j
  omega

/-- All four Ruzsa vectors `v₀, v₁, v₂, v₃` lie on the same Euclidean digit sphere
`∑ j : Fin 4, (v j) ^ 2 = 2`. -/
theorem sum_sq_ruzsaSphereVec (i : Fin 4) : ∑ j : Fin 4, (ruzsaSphereVec i j) ^ 2 = 2 := by
  fin_cases i
  all_goals decide

/-- Vector-level additive collision `v₀ + v₁ = v₂ + v₃ = ![1, 1, 1, 1]` on the `{0, 1}` sphere of
squared radius `2`. -/
theorem ruzsaVec0_add_ruzsaVec1_eq : ruzsaVec0 + ruzsaVec1 = ruzsaVec2 + ruzsaVec3 := by
  ext j
  fin_cases j
  all_goals decide

lemma shiftedRadixEval_fin_four (B : ℕ) (v : Fin 4 → ℕ) :
    shiftedRadixEval B v = 1 + (v 0 : ℤ) + (v 1 : ℤ) * (B : ℤ) +
      (v 2 : ℤ) * (B : ℤ) ^ 2 + (v 3 : ℤ) ^ 1 * (B : ℤ) ^ 3 := by
  rw [shiftedRadixEval_def, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4).val) = 3 := rfl
  rw [h3]
  ring

@[scoped simp] lemma ruzsaSphereEval_zero (B : ℕ) : ruzsaSphereEval B 0 = 2 + (B : ℤ) := by
  change shiftedRadixEval B ruzsaVec0 = 2 + (B : ℤ)
  rw [shiftedRadixEval_fin_four]
  simp only [ruzsaVec0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

@[scoped simp] lemma ruzsaSphereEval_one (B : ℕ) :
    ruzsaSphereEval B 1 = 1 + (B : ℤ) ^ 2 + (B : ℤ) ^ 3 := by
  change shiftedRadixEval B ruzsaVec1 = 1 + (B : ℤ) ^ 2 + (B : ℤ) ^ 3
  rw [shiftedRadixEval_fin_four]
  simp only [ruzsaVec1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

@[scoped simp] lemma ruzsaSphereEval_two (B : ℕ) : ruzsaSphereEval B 2 = 2 + (B : ℤ) ^ 2 := by
  change shiftedRadixEval B ruzsaVec2 = 2 + (B : ℤ) ^ 2
  rw [shiftedRadixEval_fin_four]
  simp only [ruzsaVec2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

@[scoped simp] lemma ruzsaSphereEval_three (B : ℕ) :
    ruzsaSphereEval B 3 = 1 + (B : ℤ) + (B : ℤ) ^ 3 := by
  change shiftedRadixEval B ruzsaVec3 = 1 + (B : ℤ) + (B : ℤ) ^ 3
  rw [shiftedRadixEval_fin_four]
  simp only [ruzsaVec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Strict ordering `s₀ < s₂ < s₃ < s₁` of the four shifted base-`B` sphere evaluations for every
radix `B ≥ 2`. -/
theorem ruzsaSphereEval_strict_chain {B : ℕ} (hB : 2 ≤ B) :
    ruzsaSphereEval B 0 < ruzsaSphereEval B 2 ∧
      ruzsaSphereEval B 2 < ruzsaSphereEval B 3 ∧
      ruzsaSphereEval B 3 < ruzsaSphereEval B 1 := by
  have hBz : (2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  rw [ruzsaSphereEval_zero, ruzsaSphereEval_one, ruzsaSphereEval_two, ruzsaSphereEval_three]
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  have hdiff : (1 + (B : ℤ) + (B : ℤ) ^ 3) - (2 + (B : ℤ) ^ 2) =
      ((B : ℤ) ^ 2 + 1) * ((B : ℤ) - 1) := by ring
  nlinarith

private lemma ruzsaSphereVec_eq_iff :
    ∀ i₁ i₂ : Fin 4, (∀ j : Fin 4, ruzsaSphereVec i₁ j = ruzsaSphereVec i₂ j) → i₁ = i₂ := by
  decide

/-- Ruzsa's four `{0, 1}` vectors `v₀, v₁, v₂, v₃` are pairwise distinct in `Fin 4 → ℕ`. -/
theorem ruzsaSphereVec_injective : Function.Injective ruzsaSphereVec :=
  fun i₁ i₂ h => ruzsaSphereVec_eq_iff i₁ i₂ (congrFun h)

/-- For every radix `B ≥ 2`, the four shifted base-`B` sphere integers `ruzsaSphereEval B i`
(`i : Fin 4`) are pairwise distinct. -/
theorem ruzsaSphereEval_injective {B : ℕ} (hB : 2 ≤ B) :
    Function.Injective (ruzsaSphereEval B) := fun i₁ i₂ heq =>
  ruzsaSphereVec_injective
    (shiftedRadixEval_injective_of_lt
      (ruzsaSphereVec_lt_of_two_le hB i₁) (ruzsaSphereVec_lt_of_two_le hB i₂) heq)

theorem card_ruzsaSphereFinset {B : ℕ} (hB : 2 ≤ B) : #(ruzsaSphereFinset B) = 4 := by
  rw [ruzsaSphereFinset, Finset.card_image_of_injective Finset.univ (ruzsaSphereEval_injective hB),
    Finset.card_univ, Fintype.card_fin]

theorem ruzsaSphereFinset_subset_Icc {B : ℕ} (hB : 2 ≤ B) :
    ruzsaSphereFinset B ⊆ Finset.Icc (1 : ℤ) ((B : ℤ) ^ 4) := by
  intro x hx
  rcases mem_image.mp hx with ⟨i, _, rfl⟩
  exact shiftedRadixEval_mem_Icc (ruzsaSphereVec_lt_of_two_le hB i)

/-- For every radix `B : ℕ`, the shifted base-`B` evaluations of Ruzsa's four sphere vectors
satisfy `s₀ + s₁ = s₂ + s₃`. -/
theorem ruzsaSphereEval_add_eq (B : ℕ) :
    ruzsaSphereEval B 0 + ruzsaSphereEval B 1 =
      ruzsaSphereEval B 2 + ruzsaSphereEval B 3 :=
  shiftedRadixEval_add_eq_add_of_vec_add_eq B ruzsaVec0_add_ruzsaVec1_eq

theorem isLinearRelZero_ruzsaSphereEval (B : ℕ) :
    IsLinearRelZero ![1, 1, -1, -1] (ruzsaSphereEval B) := by
  rw [isLinearRelZero_iff, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hadd := ruzsaSphereEval_add_eq B
  linarith

/-- **Ruzsa's 4-variable Euclidean sphere failure**: for every radix `B ≥ 2`, Ruzsa's four `{0, 1}`
vectors `v₀, v₁, v₂, v₃` on the Euclidean sphere `∑ j, v_j^2 = 2` satisfy `v₀ + v₁ = v₂ + v₃`,
and their shifted base-`B` evaluations produce four pairwise distinct integers in `[1, B^4]`
satisfying `s₀ + s₁ = s₂ + s₃`. -/
theorem ruzsa_four_var_sphere_obstruction {B : ℕ} (hB : 2 ≤ B) :
    (∀ i j : Fin 4, ruzsaSphereVec i j ≤ 1) ∧
      (∀ i : Fin 4, ∑ j : Fin 4, (ruzsaSphereVec i j) ^ 2 = 2) ∧
      Function.Injective (ruzsaSphereEval B) ∧
      ruzsaSphereFinset B ⊆ Finset.Icc (1 : ℤ) ((B : ℤ) ^ 4) ∧
      ruzsaSphereEval B 0 + ruzsaSphereEval B 1 =
        ruzsaSphereEval B 2 + ruzsaSphereEval B 3 :=
  ⟨ruzsaSphereVec_le_one, sum_sq_ruzsaSphereVec, ruzsaSphereEval_injective hB,
   ruzsaSphereFinset_subset_Icc hB, ruzsaSphereEval_add_eq B⟩

/-! ### 4. Trivial-partition distinction and Sidon sets over `ℤ` -/

/-- Pair-matching tuple `![a, b, a, b]` always satisfies the symmetric 4-variable equation
`s₁ + s₂ - s₃ - s₄ = 0`. -/
lemma isLinearRelZero_four_symm_pair_match (a b : ℤ) :
    IsLinearRelZero ![1, 1, -1, -1] ![a, b, a, b] := by
  rw [isLinearRelZero_iff, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- In contrast, the block-repeated tuple `![a, a, b, b]` with `a ≠ b` does *not* satisfy
`s₁ + s₂ - s₃ - s₄ = 0`, since `a + a - b - b = 2 * (a - b) ≠ 0`. -/
lemma not_isLinearRelZero_four_symm_block_repeat {a b : ℤ} (hab : a ≠ b) :
    ¬ IsLinearRelZero ![1, 1, -1, -1] ![a, a, b, b] := by
  rw [isLinearRelZero_iff, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

/-- Ruzsa's trivial-partition distinction: no finite integer set `S` with `2 ≤ #S` satisfies
`AvoidsNonconstRel S ![1, 1, -1, -1]`, because any `a ≠ b` in `S` yield the nonconstant
pair-matching solution `![a, b, a, b]`. -/
theorem not_avoidsNonconstRel_four_symm_of_two_le_card {S : Finset ℤ} (hS : 2 ≤ #S) :
    ¬ AvoidsNonconstRel S ![1, 1, -1, -1] := by
  intro havoid
  have hsum : ∑ i : Fin 4, (![1, 1, -1, -1] : Fin 4 → ℤ) i = 0 := by decide
  let T : Finset (Fin 4) := {0, 2}
  have hT_ne : T.Nonempty := ⟨0, by simp only [T, mem_insert, true_or]⟩
  have hT_lt : T ≠ Finset.univ := fun hall => by
    have h1 : (1 : Fin 4) ∈ T := hall ▸ mem_univ 1
    revert h1
    decide
  have hT_sum : ∑ i ∈ T, (![1, 1, -1, -1] : Fin 4 → ℤ) i = 0 := by decide
  have hle := card_le_one_of_avoidsNonconstRel_of_subsum_eq_zero hsum hT_ne hT_lt hT_sum havoid
  omega

theorem avoidsNonconstRel_four_symm_iff_card_le_one (S : Finset ℤ) :
    AvoidsNonconstRel S ![1, 1, -1, -1] ↔ #S ≤ 1 :=
  ⟨fun h => by
      by_contra hlt
      exact not_avoidsNonconstRel_four_symm_of_two_le_card (by omega) h,
    fun hle => avoidsNonconstRel_of_card_le_one hle ![1, 1, -1, -1]⟩

/-- A finite integer set `S : Finset ℤ` is a Sidon set ($B_2$-set) when `a + b = c + d` for
ordered pairs `a ≤ b` and `c ≤ d` in `S` forces `a = c` and `b = d` (excluding only trivial
pair-matchings `{s₁, s₂} = {s₃, s₄}`). -/
def IsSidonFinsetInt (S : Finset ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d

@[scoped simp] lemma isSidonFinsetInt_iff (S : Finset ℤ) :
    IsSidonFinsetInt S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d := Iff.rfl

@[scoped simp] lemma isSidonFinsetInt_empty : IsSidonFinsetInt (∅ : Finset ℤ) :=
  fun a ha => False.elim (notMem_empty a ha)

@[scoped simp] lemma isSidonFinsetInt_singleton (x : ℤ) : IsSidonFinsetInt ({x} : Finset ℤ) := by
  intro a ha b hb c hc d hd _ _ _
  rw [mem_singleton.mp ha, mem_singleton.mp hb, mem_singleton.mp hc, mem_singleton.mp hd]
  exact ⟨rfl, rfl⟩

lemma IsSidonFinsetInt.mono {S T : Finset ℤ} (hST : S ⊆ T) (hT : IsSidonFinsetInt T) :
    IsSidonFinsetInt S :=
  fun a ha b hb c hc d hd hab hcd hsum =>
    hT a (hST ha) b (hST hb) c (hST hc) d (hST hd) hab hcd hsum

lemma isSidonFinsetInt_pair (x y : ℤ) : IsSidonFinsetInt ({x, y} : Finset ℤ) := by
  intro a ha b hb c hc d hd hab hcd hsum
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  omega

lemma isSidonFinsetInt_of_card_le_two {S : Finset ℤ} (hS : #S ≤ 2) : IsSidonFinsetInt S := by
  rcases (by omega : #S = 0 ∨ #S = 1 ∨ #S = 2) with h0 | h1 | h2
  · exact Finset.card_eq_zero.mp h0 ▸ isSidonFinsetInt_empty
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    exact isSidonFinsetInt_singleton x
  · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
    exact isSidonFinsetInt_pair x y

/-- Unordered pair-matching characterization of `IsSidonFinsetInt`: `S` is Sidon if and only if
every solution to `a + b = c + d` in `S` is a trivial pair-matching (`{a, b} = {c, d}`). -/
theorem isSidonFinsetInt_iff_eq_or_swap (S : Finset ℤ) :
    IsSidonFinsetInt S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro hSid a ha b hb c hc d hd hsum
    rcases le_total a b with hab | hba
    · rcases le_total c d with hcd | hdc
      · exact Or.inl (hSid a ha b hb c hc d hd hab hcd hsum)
      · exact Or.inr (hSid a ha b hb d hd c hc hab hdc (by linarith))
    · rcases le_total c d with hcd | hdc
      · obtain ⟨hbc, had⟩ := hSid b hb a ha c hc d hd hba hcd (by linarith)
        exact Or.inr ⟨had, hbc⟩
      · obtain ⟨hbd, hac⟩ := hSid b hb a ha d hd c hc hba hdc (by linarith)
        exact Or.inl ⟨hac, hbd⟩
  · intro hpair a ha b hb c hc d hd hab hcd hsum
    rcases hpair a ha b hb c hc d hd hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨by omega, by omega⟩

/-- Full affine invariance of `IsSidonFinsetInt`: for any nonzero dilation `u ≠ 0` and integer
shift `b : ℤ`, `S.image (fun x => u * x + b)` is Sidon if and only if `S` is Sidon. -/
theorem isSidonFinsetInt_image_affine_iff (S : Finset ℤ) {u : ℤ} (hu : u ≠ 0) (b : ℤ) :
    IsSidonFinsetInt (S.image (fun x => u * x + b)) ↔ IsSidonFinsetInt S := by
  rw [isSidonFinsetInt_iff_eq_or_swap, isSidonFinsetInt_iff_eq_or_swap]
  constructor
  · intro himg a ha b₀ hb₀ c hc d hd hsum
    have husum : (u * a + b) + (u * b₀ + b) = (u * c + b) + (u * d + b) := by
      have hlin : u * (a + b₀) = u * (c + d) := congrArg (u * ·) hsum
      linarith
    rcases himg (u * a + b) (mem_image_of_mem _ ha) (u * b₀ + b) (mem_image_of_mem _ hb₀)
        (u * c + b) (mem_image_of_mem _ hc) (u * d + b) (mem_image_of_mem _ hd) husum with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨mul_left_cancel₀ hu (by linarith), mul_left_cancel₀ hu (by linarith)⟩
    · exact Or.inr ⟨mul_left_cancel₀ hu (by linarith), mul_left_cancel₀ hu (by linarith)⟩
  · intro hS a' ha' b' hb' c' hc' d' hd' hsum'
    rcases mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases mem_image.mp hb' with ⟨b₀, hb₀, rfl⟩
    rcases mem_image.mp hc' with ⟨c, hc, rfl⟩
    rcases mem_image.mp hd' with ⟨d, hd, rfl⟩
    rcases hS a ha b₀ hb₀ c hc d hd (mul_left_cancel₀ hu (by linarith)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Every Sidon set avoids nonconstant 3-term arithmetic progressions (`AvoidsBoundedStarInt S 1`),
since `s₁ + s₂ = 2 * s₃` means `s₁ + s₂ = s₃ + s₃`. -/
theorem IsSidonFinsetInt.avoidsBoundedStarInt_one {S : Finset ℤ} (hS : IsSidonFinsetInt S) :
    AvoidsBoundedStarInt S 1 := by
  rw [avoidsBoundedStarInt_one_iff]
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
  rcases le_total s₁ s₂ with h12 | h21
  · exact hS s₁ hs₁ s₂ hs₂ s₃ hs₃ s₃ hs₃ h12 le_rfl (by linarith)
  · exact (hS s₂ hs₂ s₁ hs₁ s₃ hs₃ s₃ hs₃ h21 le_rfl (by linarith)).symm

/-- For every radix `B ≥ 2`, Ruzsa's 4-element sphere evaluation set `ruzsaSphereFinset B` is *not*
a Sidon set, because `s₀ < s₂ < s₃ < s₁` satisfy `s₀ + s₁ = s₂ + s₃` with `s₀ ≠ s₂`. -/
theorem not_isSidonFinsetInt_ruzsaSphereFinset {B : ℕ} (hB : 2 ≤ B) :
    ¬ IsSidonFinsetInt (ruzsaSphereFinset B) := by
  intro hSid
  obtain ⟨h02, h23, h31⟩ := ruzsaSphereEval_strict_chain hB
  have hmem : ∀ i : Fin 4, ruzsaSphereEval B i ∈ ruzsaSphereFinset B :=
    fun i => mem_image_of_mem (ruzsaSphereEval B) (mem_univ i)
  obtain ⟨heq02, _⟩ :=
    hSid (ruzsaSphereEval B 0) (hmem 0) (ruzsaSphereEval B 1) (hmem 1)
      (ruzsaSphereEval B 2) (hmem 2) (ruzsaSphereEval B 3) (hmem 3)
      (le_of_lt (lt_trans h02 (lt_trans h23 h31))) (le_of_lt h23) (ruzsaSphereEval_add_eq B)
  omega

/-- Strictly ordered 3-element Sidon criterion: for `x < y < z`, `{x, y, z}` is Sidon if and only
if it is not a 3-term arithmetic progression (`x + z ≠ 2 * y`). -/
theorem isSidonFinsetInt_triple_iff {x y z : ℤ} (hxy : x < y) (hyz : y < z) :
    IsSidonFinsetInt ({x, y, z} : Finset ℤ) ↔ x + z ≠ 2 * y := by
  constructor
  · intro hSid hmid
    have h1 := (avoidsBoundedStarInt_one_iff _).mp hSid.avoidsBoundedStarInt_one
    obtain ⟨hxy_eq, _⟩ := h1 x (by simp only [mem_insert, true_or])
      z (by simp only [mem_insert, mem_singleton, or_true])
      y (by simp only [mem_insert, or_true, true_or]) hmid
    omega
  · intro hmid a ha b hb c hc d hd hab hcd hsum
    simp only [mem_insert, mem_singleton] at ha hb hc hd
    omega

/-- Concrete 3-element Sidon witness `{1, 2, 4}`. -/
lemma isSidonFinsetInt_one_two_four : IsSidonFinsetInt ({1, 2, 4} : Finset ℤ) :=
  (isSidonFinsetInt_triple_iff (by omega) (by omega)).mpr (by omega)

/-- Concrete 3-element Sidon witness `{1, 3, 8}`. -/
lemma isSidonFinsetInt_one_three_eight : IsSidonFinsetInt ({1, 3, 8} : Finset ℤ) :=
  (isSidonFinsetInt_triple_iff (by omega) (by omega)).mpr (by omega)

/-- Concrete 3-element Sidon witness `{1, 4, 10}`. -/
lemma isSidonFinsetInt_one_four_ten : IsSidonFinsetInt ({1, 4, 10} : Finset ℤ) :=
  (isSidonFinsetInt_triple_iff (by omega) (by omega)).mpr (by omega)

/-- Concrete 4-element Sidon witness `{1, 2, 5, 7}` inside `[1, 7]`. -/
lemma isSidonFinsetInt_one_two_five_seven : IsSidonFinsetInt ({1, 2, 5, 7} : Finset ℤ) := by
  intro a ha b hb c hc d hd hab hcd hsum
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  omega

/-! ### 5. Polynomial Sidon upper bound (`#S ≤ 2 * √N`) and `(N, L) = (3, 1)` sharpness -/

/-- The upper-triangular ordered-pair set `{(a, b) ∈ S ×ˢ S | a ≤ b}` used to count distinct
unordered pairwise sums in a Sidon set `S`. -/
def orderedSumPairsInt (S : Finset ℤ) : Finset (ℤ × ℤ) :=
  (S ×ˢ S).filter (fun p => p.1 ≤ p.2)

@[scoped simp] lemma mem_orderedSumPairsInt {S : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ orderedSumPairsInt S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 := by
  simp only [orderedSumPairsInt, mem_filter, mem_product, and_assoc]

@[scoped simp] lemma orderedSumPairsInt_empty : orderedSumPairsInt (∅ : Finset ℤ) = ∅ := by
  ext p
  simp only [mem_orderedSumPairsInt, notMem_empty, false_and]

/-- Exact triangular-number identity: twice the cardinality of `{(a, b) ∈ S ×ˢ S | a ≤ b}` equals
`#S * (#S + 1)`. -/
theorem two_mul_card_orderedSumPairsInt (S : Finset ℤ) :
    2 * #(orderedSumPairsInt S) = #S * (#S + 1) := by
  let upper := orderedSumPairsInt S
  let lower := (S ×ˢ S).filter (fun p : ℤ × ℤ => p.2 ≤ p.1)
  have hunion : upper ∪ lower = S ×ˢ S := by
    ext p
    simp only [upper, lower, orderedSumPairsInt, mem_union, mem_filter, mem_product]
    exact ⟨fun h => h.elim And.left And.left, fun hp =>
      (le_total p.1 p.2).imp (And.intro hp) (And.intro hp)⟩
  have hinter : upper ∩ lower = S.image (fun x : ℤ => (x, x)) := by
    ext ⟨x, y⟩
    simp only [upper, lower, orderedSumPairsInt, mem_inter, mem_filter, mem_product, mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, _⟩, hxy⟩, ⟨_, hyx⟩⟩
      exact ⟨x, hx, rfl, by omega⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨⟨⟨hz, hz⟩, le_rfl⟩, ⟨⟨hz, hz⟩, le_rfl⟩⟩
  have hswap_img : upper.image Prod.swap = lower := by
    ext ⟨x, y⟩
    simp only [upper, lower, orderedSumPairsInt, mem_image, mem_filter, mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hab⟩
    · rintro ⟨⟨hx, hy⟩, hyx⟩
      exact ⟨y, x, ⟨⟨hy, hx⟩, hyx⟩, rfl, rfl⟩
  have hcard_eq : #upper = #lower :=
    hswap_img ▸ (Finset.card_image_of_injective upper Prod.swap_injective).symm
  have hcard_inter : #(upper ∩ lower) = #S :=
    hinter ▸ Finset.card_image_of_injective S (fun _ _ h => (Prod.mk.inj h).1)
  have hie := Finset.card_union_add_card_inter upper lower
  rw [hunion, Finset.card_product, hcard_inter, ← hcard_eq] at hie
  change 2 * #upper = #S * (#S + 1)
  linarith

/-- On a Sidon set `S`, the sum map `(a, b) ↦ a + b` is injective on `orderedSumPairsInt S`. -/
theorem injOn_add_orderedSumPairsInt {S : Finset ℤ} (hSid : IsSidonFinsetInt S) :
    Set.InjOn (fun p : ℤ × ℤ => p.1 + p.2) (orderedSumPairsInt S : Set (ℤ × ℤ)) := by
  intro p₁ hp₁ p₂ hp₂ hsum
  rw [mem_coe, mem_orderedSumPairsInt] at hp₁ hp₂
  obtain ⟨h1, h2⟩ := hSid p₁.1 hp₁.1 p₁.2 hp₁.2.1 p₂.1 hp₂.1 p₂.2 hp₂.2.1 hp₁.2.2 hp₂.2.2 hsum
  exact Prod.ext h1 h2

lemma image_add_orderedSumPairsInt_subset_Icc {S : Finset ℤ} {N : ℤ}
    (hsub : S ⊆ Finset.Icc 1 N) :
    (orderedSumPairsInt S).image (fun p : ℤ × ℤ => p.1 + p.2) ⊆ Finset.Icc 2 (2 * N) := by
  intro z hz
  rcases mem_image.mp hz with ⟨p, hp, rfl⟩
  rw [mem_orderedSumPairsInt] at hp
  have hp1 := Finset.mem_Icc.mp (hsub hp.1)
  have hp2 := Finset.mem_Icc.mp (hsub hp.2.1)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem card_orderedSumPairsInt_le_of_isSidonFinsetInt {S : Finset ℤ} {N : ℤ} (hN : 1 ≤ N)
    (hsub : S ⊆ Finset.Icc 1 N) (hSid : IsSidonFinsetInt S) :
    (#(orderedSumPairsInt S) : ℤ) ≤ 2 * N - 1 := by
  have hinj := Finset.card_image_of_injOn (injOn_add_orderedSumPairsInt hSid)
  have hle_icc := Finset.card_le_card (image_add_orderedSumPairsInt_subset_Icc hsub)
  rw [hinj, Int.card_Icc] at hle_icc
  have hle_z : (#(orderedSumPairsInt S) : ℤ) ≤ ((2 * N + 1 - 2).toNat : ℤ) := by
    exact_mod_cast hle_icc
  omega

/-- Discrete Erdős-Turán-type Sidon bound: every Sidon subset `S ⊆ Finset.Icc (1 : ℤ) N` (`1 ≤ N`)
satisfies `(#S : ℤ) * ((#S : ℤ) + 1) ≤ 4 * N - 2`. -/
theorem card_mul_succ_le_four_mul_sub_two_of_isSidonFinsetInt {S : Finset ℤ} {N : ℤ}
    (hN : 1 ≤ N) (hsub : S ⊆ Finset.Icc 1 N) (hSid : IsSidonFinsetInt S) :
    (#S : ℤ) * ((#S : ℤ) + 1) ≤ 4 * N - 2 := by
  have htri : (2 : ℤ) * (#(orderedSumPairsInt S) : ℤ) = (#S : ℤ) * ((#S : ℤ) + 1) := by
    exact_mod_cast two_mul_card_orderedSumPairsInt S
  have hbound := card_orderedSumPairsInt_le_of_isSidonFinsetInt hN hsub hSid
  linarith

theorem nat_card_mul_succ_add_two_le_of_isSidonFinsetInt {S : Finset ℤ} {N : ℕ}
    (hN : 1 ≤ N) (hsub : S ⊆ Finset.Icc 1 (N : ℤ)) (hSid : IsSidonFinsetInt S) :
    #S * (#S + 1) + 2 ≤ 4 * N := by
  have hz := card_mul_succ_le_four_mul_sub_two_of_isSidonFinsetInt (by exact_mod_cast hN) hsub hSid
  have hz' : ((#S * (#S + 1) + 2 : ℕ) : ℤ) ≤ ((4 * N : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hz'

/-- Exactness of `4 * N - 2` at `N = 1` (`S = {1}`) and `N = 2` (`S = {1, 2}`). -/
lemma sidon_upper_bound_tight_at_one_and_two :
    (#({1} : Finset ℤ) : ℤ) * ((#({1} : Finset ℤ) : ℤ) + 1) = 4 * (1 : ℤ) - 2 ∧
      (#({1, 2} : Finset ℤ) : ℤ) * ((#({1, 2} : Finset ℤ) : ℤ) + 1) = 4 * (2 : ℤ) - 2 := by
  decide

/-- Quadratic real upper bound for Sidon subsets of `[1, N]`: `(#S : ℝ) ^ 2 ≤ 4 * (N : ℝ)`. -/
theorem card_sq_le_four_mul_of_isSidonFinsetInt {S : Finset ℤ} {N : ℤ} (hN : 1 ≤ N)
    (hsub : S ⊆ Finset.Icc 1 N) (hSid : IsSidonFinsetInt S) :
    (#S : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by
  have hdisc := card_mul_succ_le_four_mul_sub_two_of_isSidonFinsetInt hN hsub hSid
  have hcard_nn : 0 ≤ (#S : ℤ) := Nat.cast_nonneg #S
  exact_mod_cast (by nlinarith : (#S : ℤ) ^ 2 ≤ 4 * N)

/-- Polynomial square-root density barrier for Sidon subsets of `[1, N]`: every Sidon set
`S ⊆ Finset.Icc (1 : ℤ) N` (`1 ≤ N`) satisfies `(#S : ℝ) ≤ 2 * Real.sqrt (N : ℝ)`. -/
theorem card_le_two_mul_sqrt_of_isSidonFinsetInt {S : Finset ℤ} {N : ℤ} (hN : 1 ≤ N)
    (hsub : S ⊆ Finset.Icc 1 N) (hSid : IsSidonFinsetInt S) :
    (#S : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ N)
  have hsq := card_sq_le_four_mul_of_isSidonFinsetInt hN hsub hSid
  have hrhs_sq : (2 * Real.sqrt (N : ℝ)) ^ 2 = 4 * (N : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hN_nn]
    norm_num
  rw [← hrhs_sq] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Nat.cast_nonneg #S), Real.sqrt_sq (by positivity)] at hsqrt

/-- The full 3-element interval `Finset.Icc (1 : ℤ) 3 = {1, 2, 3}` fails `AvoidsBoundedStarInt · 1`
because `1 + 3 = 2 * 2`. -/
theorem not_avoidsBoundedStarInt_Icc_one_three :
    ¬ AvoidsBoundedStarInt (Finset.Icc (1 : ℤ) 3) 1 := by
  rw [avoidsBoundedStarInt_one_iff]
  intro h
  obtain ⟨h12, _⟩ := h 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by norm_num)
  omega

/-- Every `L = 1` star-avoiding subset `S ⊆ Finset.Icc (1 : ℤ) 3` has cardinality at most `2`. -/
theorem card_le_two_of_subset_Icc_one_three {S : Finset ℤ}
    (hsub : S ⊆ Finset.Icc (1 : ℤ) 3) (hS : AvoidsBoundedStarInt S 1) : #S ≤ 2 := by
  by_contra hlt
  have hcard_icc : #(Finset.Icc (1 : ℤ) 3) = 3 := by decide
  exact not_avoidsBoundedStarInt_Icc_one_three
    (Finset.eq_of_subset_of_card_le hsub (by omega) ▸ hS)

/-- No subset `S ⊆ Finset.Icc (1 : ℤ) 3` satisfying `AvoidsBoundedStarInt S 1` has `3 ≤ #S`. -/
theorem not_three_le_card_of_subset_Icc_one_three {S : Finset ℤ}
    (hsub : S ⊆ Finset.Icc (1 : ℤ) 3) (hS : AvoidsBoundedStarInt S 1) : ¬ (3 ≤ #S) := by
  have hle := card_le_two_of_subset_Icc_one_three hsub hS
  omega

/-- Extremal attainment on `[1, 3]` at `L = 1`: `{1, 3} ⊆ Finset.Icc (1 : ℤ) 3` avoids `L = 1`
star relations and attains `#S = 2`. -/
theorem exists_subset_Icc_one_three_card_eq_two :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) 3 ∧ AvoidsBoundedStarInt S 1 ∧ #S = 2 := by
  refine ⟨({1, 3} : Finset ℤ), fun x hx => ?_, avoidsBoundedStarInt_pair 1 3 1, by decide⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- At `(N, L) = (3, 1)`, the unshifted Ruzsa-Elkin expression
`(3 / 1) * exp (-C * √(log 3 * log 1))` collapses identically to `3` for every constant `C : ℝ`,
because `log 1 = 0`. -/
theorem unshifted_star_bound_at_three_one (C : ℝ) :
    ((3 : ℝ) / (1 : ℝ)) * Real.exp (-C * Real.sqrt (Real.log 3 * Real.log 1)) = 3 := by
  simp only [Real.log_one, mul_zero, Real.sqrt_zero, Real.exp_zero, div_one, mul_one]

/-- Sharpness of the `L + 1` logarithmic shift at `(N, L) = (3, 1)`: for *every* real constant
`C : ℝ` and every subset `S ⊆ Finset.Icc (1 : ℤ) 3` avoiding `L = 1` star relations, `#S` is
strictly smaller than `(3 / 1) * exp (-C * √(log 3 * log 1)) = 3`. -/
theorem card_lt_unshifted_star_bound_at_three_one (C : ℝ) {S : Finset ℤ}
    (hsub : S ⊆ Finset.Icc (1 : ℤ) 3) (hS : AvoidsBoundedStarInt S 1) :
    (#S : ℝ) < ((3 : ℝ) / (1 : ℝ)) * Real.exp (-C * Real.sqrt (Real.log 3 * Real.log 1)) := by
  rw [unshifted_star_bound_at_three_one C]
  have hle : (#S : ℝ) ≤ 2 := by exact_mod_cast card_le_two_of_subset_Icc_one_three hsub hS
  linarith

end Additive.ConvexShell.RuzsaGenusObstruction
