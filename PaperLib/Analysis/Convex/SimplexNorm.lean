/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.Perm

/-!
# Simplex-Generated Absolute Norms

Saito–Kato–Takahashi / Cuong simplex-generated absolute norms on finite product spaces `ι → ℝ`,
parameterized by convex continuous generators `ψ` on the standard simplex
`Δ := Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)`.

## Main declarations

* `TauCeti.IsSimplexNormGenerator`, `TauCeti.IsPermSymmetricOnSimplex`, `TauCeti.simplexNorm`, and
  `TauCeti.simplexNormSeminorm`: simplex bounds, coordinatewise monotonicity, barycenter minimum
  under permutation symmetry, norm axioms, and Lipschitz/continuity regularity.
* `TauCeti.dualSimplexGenerator` and `TauCeti.dualSimplexNorm`: simplex attainment, Hölder duality,
  unit-ball variational formula, bidual generator theorem, and subdifferential characterizations on
  `ι → ℝ` and restricted to `Set.Ici (0 : ι → ℝ)`.
* `TauCeti.lpSimplexGenerator`, `TauCeti.linfSimplexGenerator`, primal/dual identities, and `Fin 2`
  non-vacuity and symmetry-sharpness witnesses.
-/

@[expose] public section
noncomputable section

open Set Finset Convexity

namespace TauCeti

/-! ### 1. Simplex-norm generators and permutation symmetry -/

section Generator
variable {ι : Type*}

/-- `ψ : (ι → ℝ) → ℝ` is a *simplex-norm generator* if on the standard simplex `Δ` it is convex and
continuous, maps each `Pi.single i 1` to `1`, and satisfies `(1 - t i) * ψ (t' / (1 - t i)) ≤ ψ t`
whenever `t ∈ Δ` and `t i < 1`. -/
def IsSimplexNormGenerator (ψ : (ι → ℝ) → ℝ) : Prop :=
  ConvexOn ℝ (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) ψ ∧
    ContinuousOn ψ (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) ∧
    (∀ i : ι, ψ (by classical exact Pi.single i 1) = 1) ∧
    ∀ t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights, ∀ i : ι, t i < 1 →
      (1 - t i) * ψ (by classical exact fun j ↦ if j = i then 0 else t j / (1 - t i)) ≤ ψ t

theorem isSimplexNormGenerator_def (ψ : (ι → ℝ) → ℝ) :
    IsSimplexNormGenerator ψ =
      (ConvexOn ℝ (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) ψ ∧
        ContinuousOn ψ (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) ∧
        (∀ i : ι, ψ (by classical exact Pi.single i 1) = 1) ∧
        ∀ t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights, ∀ i : ι, t i < 1 →
          (1 - t i) *
            ψ (by classical exact fun j ↦ if j = i then 0 else t j / (1 - t i)) ≤ ψ t) := rfl

@[simp, grind =] theorem isSimplexNormGenerator_iff (ψ : (ι → ℝ) → ℝ) :
    IsSimplexNormGenerator ψ ↔
      ConvexOn ℝ (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) ψ ∧
        ContinuousOn ψ (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) ∧
        (∀ i : ι, ψ (by classical exact Pi.single i 1) = 1) ∧
        ∀ t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights, ∀ i : ι, t i < 1 →
          (1 - t i) *
            ψ (by classical exact fun j ↦ if j = i then 0 else t j / (1 - t i)) ≤ ψ t := Iff.rfl

/-- `ψ` is *permutation-symmetric on the standard simplex* if `ψ (t ∘ σ) = ψ t` on `Δ`. -/
def IsPermSymmetricOnSimplex (ψ : (ι → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm ι), ∀ t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights, ψ (t ∘ σ) = ψ t

theorem isPermSymmetricOnSimplex_def (ψ : (ι → ℝ) → ℝ) :
    IsPermSymmetricOnSimplex ψ =
      (∀ (σ : Equiv.Perm ι), ∀ t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights, ψ (t ∘ σ) = ψ t) :=
  rfl

@[simp, grind =] theorem isPermSymmetricOnSimplex_iff (ψ : (ι → ℝ) → ℝ) :
    IsPermSymmetricOnSimplex ψ ↔
      ∀ (σ : Equiv.Perm ι), ∀ t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights, ψ (t ∘ σ) = ψ t :=
  Iff.rfl

namespace IsSimplexNormGenerator
variable {ψ : (ι → ℝ) → ℝ}

/-- A simplex-norm generator is convex on the standard simplex. -/
theorem convexOn (hψ : IsSimplexNormGenerator ψ) :
    ConvexOn ℝ (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) ψ := hψ.1

/-- A simplex-norm generator is continuous on the standard simplex. -/
theorem continuousOn (hψ : IsSimplexNormGenerator ψ) :
    ContinuousOn ψ (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) := hψ.2.1

/-- A simplex-norm generator evaluates to `1` at every standard basis vector `Pi.single i 1`. -/
theorem apply_single_one [DecidableEq ι] (hψ : IsSimplexNormGenerator ψ) (i : ι) :
    ψ (Pi.single i 1) = 1 := by
  convert hψ.2.2.1 i using 2; ext j; by_cases hji : j = i <;> simp [hji]

/-- Face-projection inequality for a simplex-norm generator. -/
theorem face_proj_le [DecidableEq ι] (hψ : IsSimplexNormGenerator ψ) {t : ι → ℝ}
    (ht : t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) {i : ι} (hti : t i < 1) :
    (1 - t i) * ψ (fun j ↦ if j = i then 0 else t j / (1 - t i)) ≤ ψ t := by
  convert hψ.2.2.2 t ht i hti using 3; ext j; by_cases hji : j = i <;> simp [hji]

end IsSimplexNormGenerator
end Generator

/-! ### 2. Primal simplex-generated norm and basic algebraic identities -/

section PrimalNorm
variable {ι : Type*}

private abbrev stdSimplexSet (ι : Type*) : Set (ι → ℝ) := range fun s : StdSimplex ℝ ι ↦ ⇑s.weights

private lemma single_one_mem_simplex [Finite ι] [DecidableEq ι] (i : ι) :
    (Pi.single i (1 : ℝ) : ι → ℝ) ∈ stdSimplexSet ι := by
  have := Fintype.ofFinite ι
  exact StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun j ↦ by by_cases hji : j = i <;> simp [hji], by simp⟩

private lemma sum_pi_single_mul [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (i : ι) :
    ∑ j, s j * (Pi.single i (1 : ℝ) : ι → ℝ) j = s i := by
  rw [sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

private lemma eq_pi_single_of_sum_erase_eq_zero [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    (hx0 : ∀ j, 0 ≤ x j) {i : ι} (h : ∑ j ∈ Finset.univ.erase i, x j = 0) :
    x = Pi.single i (x i) := funext fun j ↦ by
  by_cases hji : j = i; · subst hji; simp
  simp [Pi.single_eq_of_ne hji,
    (sum_eq_zero_iff_of_nonneg fun k _ ↦ hx0 k).mp h j (mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]

private lemma face_proj_mem_simplex [Finite ι] [DecidableEq ι] {t : ι → ℝ}
    (ht : t ∈ stdSimplexSet ι) {i : ι} (hti : t i < 1) :
    (fun j ↦ if j = i then 0 else t j / (1 - t i)) ∈ stdSimplexSet ι := by
  have := Fintype.ofFinite ι
  obtain ⟨ht0, ht1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp ht
  have hpos : 0 < 1 - t i := sub_pos.mpr hti
  refine StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun j ↦ by split_ifs; exacts [le_rfl, div_nonneg (ht0 j) hpos.le], ?_⟩
  rw [← sum_erase_add _ _ (Finset.mem_univ i), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_zero,
    sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hj).1, ← sum_div,
    show ∑ j ∈ Finset.univ.erase i, t j = 1 - t i by
      linarith [add_sum_erase Finset.univ t (Finset.mem_univ i)], div_self hpos.ne']

variable [Fintype ι]

/-- The absolute norm on `ι → ℝ` generated by `ψ`: `0` when `∑ i, |x i| = 0` and
`(∑ i, |x i|) * ψ (fun i ↦ |x i| / ∑ j, |x j|)` otherwise. -/
def simplexNorm (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  if ∑ i, |x i| = 0 then 0 else (∑ i, |x i|) * ψ (fun i ↦ |x i| / ∑ j, |x j|)

theorem simplexNorm_def (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    simplexNorm ψ x =
      if ∑ i, |x i| = 0 then 0 else (∑ i, |x i|) * ψ (fun i ↦ |x i| / ∑ j, |x j|) := rfl

@[simp] theorem simplexNorm_zero (ψ : (ι → ℝ) → ℝ) : simplexNorm ψ 0 = 0 := by simp [simplexNorm]

private lemma sum_abs_eq_zero_iff (x : ι → ℝ) : ∑ i, |x i| = 0 ↔ x = 0 :=
  (sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (x i)).trans
    ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp (h i (Finset.mem_univ i)), by rintro rfl i _; simp⟩

private lemma sum_abs_pos_iff (x : ι → ℝ) : 0 < ∑ i, |x i| ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (sum_nonneg fun i _ ↦ abs_nonneg (x i)), ne_comm, ne_eq,
    sum_abs_eq_zero_iff]

private lemma normalize_abs_mem_simplex {x : ι → ℝ} (hx : x ≠ 0) :
    (fun i ↦ |x i| / ∑ j, |x j|) ∈ stdSimplexSet ι := by
  have hpos : 0 < ∑ j, |x j| := (sum_abs_pos_iff x).mpr hx
  exact StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun i ↦ div_nonneg (abs_nonneg _) hpos.le, by rw [← sum_div, div_self hpos.ne']⟩

/-- Formula for `simplexNorm ψ x` when `x ≠ 0`. -/
theorem simplexNorm_of_ne_zero (ψ : (ι → ℝ) → ℝ) {x : ι → ℝ} (hx : x ≠ 0) :
    simplexNorm ψ x = (∑ i, |x i|) * ψ (fun i ↦ |x i| / ∑ j, |x j|) := by
  rw [simplexNorm_def, ite_eq_right_iff]; exact fun h ↦ absurd ((sum_abs_eq_zero_iff x).mp h) hx

@[simp] theorem simplexNorm_neg (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    simplexNorm ψ (-x) = simplexNorm ψ x := by simp only [simplexNorm_def, Pi.neg_apply, abs_neg]

/-- `simplexNorm ψ` depends only on the coordinatewise absolute values of its argument. -/
theorem simplexNorm_abs (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    simplexNorm ψ (fun i ↦ |x i|) = simplexNorm ψ x := by simp only [simplexNorm_def, abs_abs]

/-- Absolute homogeneity of `simplexNorm ψ`. -/
theorem simplexNorm_smul (ψ : (ι → ℝ) → ℝ) (c : ℝ) (x : ι → ℝ) :
    simplexNorm ψ (c • x) = |c| * simplexNorm ψ x := by
  by_cases hc : c = 0; · simp [hc]
  by_cases hx : x = 0; · simp [hx]
  rw [simplexNorm_of_ne_zero ψ (smul_ne_zero hc hx), simplexNorm_of_ne_zero ψ hx,
    show ∑ i, |(c • x) i| = |c| * ∑ i, |x i| by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum],
    show (fun i ↦ |(c • x) i| / (|c| * ∑ j, |x j|)) = fun i ↦ |x i| / ∑ j, |x j| from funext
      fun i ↦ by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_div_mul_left _ _ (abs_pos.mpr hc).ne'],
    mul_assoc]

/-- On the standard simplex, `simplexNorm ψ` coincides with `ψ`. -/
theorem simplexNorm_of_mem_simplex (ψ : (ι → ℝ) → ℝ) {t : ι → ℝ}
    (ht : t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) : simplexNorm ψ t = ψ t := by
  obtain ⟨ht0, ht1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp ht
  have hsum : ∑ i, |t i| = 1 := by simpa only [abs_of_nonneg (ht0 _)] using ht1
  rw [simplexNorm_def, hsum, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), one_mul]
  congr 1; ext i; rw [abs_of_nonneg (ht0 i), div_one]

/-- Evaluation of `simplexNorm ψ` on a single coordinate vector `Pi.single i c`. -/
theorem simplexNorm_single [DecidableEq ι] {ψ : (ι → ℝ) → ℝ} (hψ : IsSimplexNormGenerator ψ)
    (i : ι) (c : ℝ) : simplexNorm ψ (Pi.single i c) = |c| := by
  rw [show (Pi.single i c : ι → ℝ) = c • Pi.single i 1 from
    funext fun j ↦ by by_cases hji : j = i <;> simp [hji],
    simplexNorm_smul, simplexNorm_of_mem_simplex ψ (single_one_mem_simplex i),
    hψ.apply_single_one i, mul_one]

end PrimalNorm

/-! ### 3. Simplex bounds, coordinatewise monotonicity, symmetry, and norm structure -/

section Properties
variable {ι : Type*} {ψ : (ι → ℝ) → ℝ}

namespace IsSimplexNormGenerator

/-- Every coordinate `t i` of a simplex point `t` is bounded above by `ψ t`. -/
theorem apply_le_of_mem_simplex [Finite ι] (hψ : IsSimplexNormGenerator ψ) {t : ι → ℝ}
    (ht : t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) (i : ι) : t i ≤ ψ t := by
  classical
  have := Fintype.ofFinite ι
  have hmain : ∀ n : ℕ, ∀ s ∈ stdSimplexSet ι,
      (Finset.univ.filter fun j ↦ j ≠ i ∧ s j ≠ 0).card ≤ n → s i ≤ ψ s := by
    intro n; induction n with
    | zero =>
      intro s hs hcard
      obtain ⟨hs0, hs1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hs
      have hempty := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hrest : ∑ j ∈ Finset.univ.erase i, s j = 0 := sum_eq_zero fun j hj ↦ by
        by_contra hne
        exact notMem_empty j (hempty ▸ mem_filter.mpr ⟨Finset.mem_univ j, (mem_erase.mp hj).1, hne⟩)
      have hsi : s i = 1 := by linarith [add_sum_erase Finset.univ s (Finset.mem_univ i)]
      rw [eq_pi_single_of_sum_erase_eq_zero hs0 hrest, hsi, Pi.single_eq_same, hψ.apply_single_one]
    | succ n ih =>
      intro s hs hcard
      obtain ⟨hs0, hs1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hs
      obtain he | ⟨j, hjF⟩ := (Finset.univ.filter fun j ↦ j ≠ i ∧ s j ≠ 0).eq_empty_or_nonempty
      · exact ih s hs (by simp [he])
      obtain ⟨_, hji, _⟩ := mem_filter.mp hjF
      by_cases hsj1 : s j = 1
      · have hrest : ∑ q ∈ Finset.univ.erase j, s q = 0 := by
          linarith [add_sum_erase Finset.univ s (Finset.mem_univ j)]
        rw [eq_pi_single_of_sum_erase_eq_zero hs0 hrest, hsj1, Pi.single_eq_of_ne hji.symm,
          hψ.apply_single_one j]
        exact zero_le_one
      have hsj_lt :=
        lt_of_le_of_ne (hs1 ▸ single_le_sum (fun r _ ↦ hs0 r) (Finset.mem_univ j)) hsj1
      have hpos : 0 < 1 - s j := sub_pos.mpr hsj_lt
      let s' : ι → ℝ := fun r ↦ if r = j then 0 else s r / (1 - s j)
      have hsub : (Finset.univ.filter fun r ↦ r ≠ i ∧ s' r ≠ 0) ⊆
          (Finset.univ.filter fun r ↦ r ≠ i ∧ s r ≠ 0).erase j := fun r hr ↦ by
        obtain ⟨_, hri, hsr'⟩ := mem_filter.mp hr
        by_cases hrj : r = j; · simp [s', hrj] at hsr'
        exact mem_erase.mpr ⟨hrj, mem_filter.mpr ⟨Finset.mem_univ r, hri,
          fun hsr0 ↦ by simp [s', hrj, hsr0] at hsr'⟩⟩
      have hih := ih s' (face_proj_mem_simplex hs hsj_lt)
        (by have := Finset.card_le_card hsub; have := card_erase_add_one hjF; omega)
      calc s i = (1 - s j) * s' i := by simp [s', hji.symm, mul_div_cancel₀ _ hpos.ne']
        _ ≤ (1 - s j) * ψ s' := mul_le_mul_of_nonneg_left hih hpos.le
        _ ≤ ψ s := hψ.face_proj_le hs hsj_lt
  exact hmain _ t ht le_rfl

/-- On the standard simplex over a nonempty finite index type, `max_i t_i ≤ ψ t`. -/
theorem sup'_le_of_mem_simplex [Fintype ι] [Nonempty ι] (hψ : IsSimplexNormGenerator ψ) {t : ι → ℝ}
    (ht : t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) :
    Finset.univ.sup' univ_nonempty t ≤ ψ t :=
  sup'_le _ _ fun i _ ↦ hψ.apply_le_of_mem_simplex ht i

/-- On the standard simplex, `ψ t ≤ 1`. -/
theorem le_one_of_mem_simplex [Finite ι] (hψ : IsSimplexNormGenerator ψ) {t : ι → ℝ}
    (ht : t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) : ψ t ≤ 1 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ht0, ht1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp ht
  calc ψ t = ψ (∑ i : ι, t i • (Pi.single i (1 : ℝ) : ι → ℝ)) :=
        congrArg ψ (funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]).symm
    _ ≤ ∑ i : ι, t i * ψ (Pi.single i 1) :=
        hψ.convexOn.map_sum_le (fun i _ ↦ ht0 i) ht1 (fun i _ ↦ single_one_mem_simplex i)
    _ = 1 := by simpa [hψ.apply_single_one] using ht1

/-- On the standard simplex over a nonempty finite index type, `(card ι)⁻¹ ≤ ψ t`. -/
theorem inv_card_le_of_mem_simplex [Fintype ι] [Nonempty ι] (hψ : IsSimplexNormGenerator ψ)
    {t : ι → ℝ} (ht : t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) :
    (Fintype.card ι : ℝ)⁻¹ ≤ ψ t := by
  rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc (1 : ℝ) = ∑ i : ι, t i := (StdSimplex.mem_range_toFun_comp_weights_iff.mp ht).2.symm
    _ ≤ ∑ _i : ι, ψ t := sum_le_sum fun i _ ↦ hψ.apply_le_of_mem_simplex ht i
    _ = ψ t * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- A simplex-norm generator is strictly positive on the standard simplex. -/
theorem pos_of_mem_simplex [Finite ι] [Nonempty ι] (hψ : IsSimplexNormGenerator ψ) {t : ι → ℝ}
    (ht : t ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) : 0 < ψ t := by
  have := Fintype.ofFinite ι
  exact (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).trans_le
    (hψ.inv_card_le_of_mem_simplex ht)

variable [Fintype ι]

/-- Every coordinate `|x i|` is bounded above by `simplexNorm ψ x`. -/
theorem abs_le_simplexNorm (hψ : IsSimplexNormGenerator ψ) (x : ι → ℝ) (i : ι) :
    |x i| ≤ simplexNorm ψ x := by
  by_cases hx : x = 0; · simp [hx]
  have hsx : 0 < ∑ j, |x j| := (sum_abs_pos_iff x).mpr hx
  rw [simplexNorm_of_ne_zero ψ hx]
  exact (mul_div_cancel₀ |x i| hsx.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (hψ.apply_le_of_mem_simplex (normalize_abs_mem_simplex hx) i) hsx.le)

/-- `simplexNorm ψ` is nonnegative everywhere. -/
theorem simplexNorm_nonneg (hψ : IsSimplexNormGenerator ψ) (x : ι → ℝ) : 0 ≤ simplexNorm ψ x := by
  by_cases hne : Nonempty ι
  · obtain ⟨i⟩ := hne; exact (abs_nonneg (x i)).trans (hψ.abs_le_simplexNorm x i)
  · simp [show x = 0 from funext fun i ↦ (hne ⟨i⟩).elim]

private theorem simplexNorm_le_update_of_nonneg [DecidableEq ι] (hψ : IsSimplexNormGenerator ψ)
    {x : ι → ℝ} (hx0 : ∀ j, 0 ≤ x j) (i : ι) {r : ℝ} (hr : x i ≤ r) :
    simplexNorm ψ x ≤ simplexNorm ψ (Function.update x i r) := by
  by_cases hreq : r = x i
  · rw [show Function.update x i r = x from funext fun j ↦ by
      by_cases hji : j = i <;> simp [hji, hreq]]
  have hr_pos : 0 < r := lt_of_le_of_lt (hx0 i) (lt_of_le_of_ne hr (Ne.symm hreq))
  have hy0 : ∀ j, 0 ≤ Function.update x i r j := fun j ↦ by
    by_cases hji : j = i; · subst hji; simpa using hr_pos.le
    · simp [Function.update_of_ne hji, hx0 j]
  set s_rem : ℝ := ∑ j ∈ Finset.univ.erase i, x j
  by_cases hrest : s_rem = 0
  · have hy_rest : ∑ j ∈ Finset.univ.erase i, Function.update x i r j = 0 :=
      (sum_congr rfl fun j hj ↦ Function.update_of_ne (mem_erase.mp hj).1 _ _).trans hrest
    rw [eq_pi_single_of_sum_erase_eq_zero hy0 hy_rest, Function.update_self,
      eq_pi_single_of_sum_erase_eq_zero hx0 hrest, simplexNorm_single hψ, simplexNorm_single hψ,
      abs_of_nonneg (hx0 i), abs_of_pos hr_pos]
    exact hr
  have hs_rem : 0 < s_rem := lt_of_le_of_ne (sum_nonneg fun j _ ↦ hx0 j) (Ne.symm hrest)
  have hsum_x : ∑ j, |x j| = ∑ j, x j := sum_congr rfl fun j _ ↦ abs_of_nonneg (hx0 j)
  have hsum_y : ∑ j, |Function.update x i r j| = ∑ j, Function.update x i r j :=
    sum_congr rfl fun j _ ↦ abs_of_nonneg (hy0 j)
  set sx : ℝ := ∑ j, x j; set sy : ℝ := ∑ j, Function.update x i r j
  have hsx_eq : sx = x i + s_rem := (add_sum_erase Finset.univ x (Finset.mem_univ i)).symm
  have hsy_eq : sy = r + s_rem := by
    have h1 := add_sum_erase Finset.univ (Function.update x i r) (Finset.mem_univ i)
    rw [Function.update_self, sum_congr rfl fun j hj ↦
      Function.update_of_ne (mem_erase.mp hj).1 _ _] at h1
    exact h1.symm
  have hsx_pos : 0 < sx := by linarith [hx0 i]
  have hsy_pos : 0 < sy := by linarith
  have hxzero : x ≠ 0 := (sum_abs_pos_iff x).mp (hsum_x.symm ▸ hsx_pos)
  have hyzero : Function.update x i r ≠ 0 := (sum_abs_pos_iff _).mp (hsum_y.symm ▸ hsy_pos)
  let tx : ι → ℝ := fun j ↦ x j / sx; let ty : ι → ℝ := fun j ↦ Function.update x i r j / sy
  have hty_mem : ty ∈ stdSimplexSet ι := by
    convert normalize_abs_mem_simplex hyzero using 1; ext j; rw [hsum_y, abs_of_nonneg (hy0 j)]
  have h1sub : 1 - ty i = s_rem / sy := by
    rw [show ty i = r / sy by simp [ty]]; field_simp [hsy_pos.ne']; linarith
  have htyi_lt : ty i < 1 := sub_pos.mp (h1sub ▸ div_pos hs_rem hsy_pos)
  let p : ι → ℝ := fun j ↦ if j = i then 0 else ty j / (1 - ty i)
  let b : ℝ := (x i * sy) / (r * sx); let a : ℝ := 1 - b
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg (hx0 i) hsy_pos.le) (mul_pos hr_pos hsx_pos).le
  have ha_eq : a = ((r - x i) * s_rem) / (r * sx) := by
    dsimp [a, b]; field_simp [hr_pos.ne', hsx_pos.ne']; rw [hsx_eq, hsy_eq]; ring
  have ha0 : 0 ≤ a :=
    ha_eq ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr hr) hs_rem.le) (mul_pos hr_pos hsx_pos).le
  have hcomb : a • p + b • ty = tx := funext fun j ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp only [p, ite_true, mul_zero, zero_add, ty, tx, Function.update_self, b]
      field_simp [hsy_pos.ne', hr_pos.ne', hsx_pos.ne']
    · simp only [p, ite_eq_right_iff.mpr (fun h ↦ absurd h hji), ty, tx,
        Function.update_of_ne hji, h1sub, ha_eq, b]
      field_simp [hsy_pos.ne', hr_pos.ne', hsx_pos.ne', hs_rem.ne']; ring
  have hsy_sub : sy - sx * b = sy * (r - x i) / r := by
    dsimp [b]; field_simp [hr_pos.ne', hsx_pos.ne']
  have hbal : sx * a = (sy - sx * b) * (1 - ty i) := by
    rw [h1sub, ha_eq, hsy_sub]; field_simp [hr_pos.ne', hsx_pos.ne', hsy_pos.ne']
  have hsy_sub_nonneg : 0 ≤ sy - sx * b :=
    hsy_sub ▸ div_nonneg (mul_nonneg hsy_pos.le (sub_nonneg.mpr hr)) hr_pos.le
  have hconv : ψ tx ≤ a * ψ p + b * ψ ty := hcomb ▸
    hψ.convexOn.2 (face_proj_mem_simplex hty_mem htyi_lt) hty_mem ha0 hb0 (sub_add_cancel 1 b)
  have hface : (1 - ty i) * ψ p ≤ ψ ty := hψ.face_proj_le hty_mem htyi_lt
  rw [simplexNorm_of_ne_zero ψ hxzero, hsum_x, simplexNorm_of_ne_zero ψ hyzero, hsum_y,
    show (fun j ↦ |x j| / sx) = tx from funext fun j ↦ by rw [abs_of_nonneg (hx0 j)],
    show (fun j ↦ |Function.update x i r j| / sy) = ty from
      funext fun j ↦ by rw [abs_of_nonneg (hy0 j)]]
  calc sx * ψ tx ≤ sx * (a * ψ p + b * ψ ty) := mul_le_mul_of_nonneg_left hconv hsx_pos.le
    _ = (sy - sx * b) * ((1 - ty i) * ψ p) + (sx * b) * ψ ty := by
        rw [mul_add, ← mul_assoc, hbal]; ring
    _ ≤ (sy - sx * b) * ψ ty + (sx * b) * ψ ty := by gcongr
    _ = sy * ψ ty := by ring

/-- **Coordinatewise monotonicity** of `simplexNorm ψ`: `(∀ i, |x i| ≤ |y i|) → ‖x‖_ψ ≤ ‖y‖_ψ`. -/
theorem simplexNorm_le_of_abs_le (hψ : IsSimplexNormGenerator ψ) {x y : ι → ℝ}
    (hxy : ∀ i, |x i| ≤ |y i|) : simplexNorm ψ x ≤ simplexNorm ψ y := by
  classical
  rw [← simplexNorm_abs ψ x, ← simplexNorm_abs ψ y]
  have hstep : ∀ s : Finset ι, simplexNorm ψ (fun i ↦ |x i|) ≤
      simplexNorm ψ (fun j ↦ if j ∈ s then |y j| else |x j|) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      refine ih.trans ?_
      rw [show (fun j ↦ if j ∈ insert i s then |y j| else |x j|) =
        Function.update (fun j ↦ if j ∈ s then |y j| else |x j|) i |y i| from funext fun j ↦ by
          by_cases hji : j = i <;> simp [hji]]
      exact hψ.simplexNorm_le_update_of_nonneg (fun j ↦ by split_ifs <;> exact abs_nonneg _) i
        (by simp [hi, hxy i])
  simpa using hstep Finset.univ

/-- Coordinatewise monotonicity of `simplexNorm ψ` on nonnegative vectors. -/
theorem simplexNorm_le_of_nonneg_le (hψ : IsSimplexNormGenerator ψ) {α β : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hαβ : ∀ i, α i ≤ β i) : simplexNorm ψ α ≤ simplexNorm ψ β :=
  hψ.simplexNorm_le_of_abs_le fun i ↦ by
    rw [abs_of_nonneg (hα i), abs_of_nonneg ((hα i).trans (hαβ i))]; exact hαβ i

/-- Explicit normalized-sum form of coordinatewise monotonicity on the positive orthant. -/
theorem sum_mul_le_sum_mul_of_nonneg_le (hψ : IsSimplexNormGenerator ψ) {α β : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hαβ : ∀ i, α i ≤ β i) (hpos : 0 < ∑ i, α i) :
    (∑ i, α i) * ψ (fun i ↦ α i / ∑ j, α j) ≤ (∑ i, β i) * ψ (fun i ↦ β i / ∑ j, β j) := by
  have hβ : ∀ i, 0 ≤ β i := fun i ↦ (hα i).trans (hαβ i)
  have hposβ : 0 < ∑ i, β i := lt_of_lt_of_le hpos (sum_le_sum fun i _ ↦ hαβ i)
  have hle := hψ.simplexNorm_le_of_nonneg_le hα hαβ
  rw [simplexNorm_of_ne_zero ψ ((sum_abs_pos_iff α).mp (by simpa [abs_of_nonneg (hα _)])),
    simplexNorm_of_ne_zero ψ ((sum_abs_pos_iff β).mp (by simpa [abs_of_nonneg (hβ _)]))] at hle
  simpa only [abs_of_nonneg (hα _), abs_of_nonneg (hβ _)] using hle

/-- The barycenter `fun _ ↦ (Fintype.card ι : ℝ)⁻¹` belongs to the standard simplex. -/
theorem barycenter_mem_simplex [Nonempty ι] :
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ∈ range fun s : StdSimplex ℝ ι ↦ ⇑s.weights := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  exact StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun _ ↦ inv_nonneg.mpr hcard.le, by simp [hcard.ne']⟩

/-- A permutation-symmetric simplex-norm generator attains its minimum on `Δ` at the barycenter. -/
theorem isMinOn_barycenter [Nonempty ι] (hψ : IsSimplexNormGenerator ψ)
    (hsym : IsPermSymmetricOnSimplex ψ) :
    IsMinOn ψ (range fun s : StdSimplex ℝ ι ↦ ⇑s.weights) (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) := by
  classical
  intro t ht
  obtain ⟨ht0, ht1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp ht
  have hperm : ∀ σ : Equiv.Perm ι, (t ∘ σ) ∈ stdSimplexSet ι := fun σ ↦
    StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun i ↦ ht0 (σ i), Equiv.sum_comp σ t ▸ ht1⟩
  have hp_pos : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := Nat.cast_pos.mpr Fintype.card_pos
  have hi_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have havg : ∑ σ : Equiv.Perm ι, ((Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ • (t ∘ σ)) =
      fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹ := funext fun i ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← mul_sum]
    have hindep : ∀ k : ι, ∑ σ : Equiv.Perm ι, t (σ k) = ∑ σ : Equiv.Perm ι, t (σ i) := fun k ↦
      Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i k)) _ _ fun σ ↦ by simp
    rw [show ∑ σ : Equiv.Perm ι, t (σ i) =
      (Fintype.card (Equiv.Perm ι) : ℝ) / (Fintype.card ι : ℝ) by
        rw [eq_div_iff hi_pos.ne', mul_comm]
        calc (Fintype.card ι : ℝ) * (∑ σ : Equiv.Perm ι, t (σ i))
            = ∑ k : ι, ∑ σ : Equiv.Perm ι, t (σ k) := by simp [hindep]
          _ = ∑ σ : Equiv.Perm ι, ∑ k : ι, t (σ k) := sum_comm
          _ = (Fintype.card (Equiv.Perm ι) : ℝ) := by
            rw [sum_congr rfl fun σ _ ↦ Equiv.sum_comp σ t ▸ ht1]; simp,
      ← mul_div_assoc, inv_mul_cancel₀ hp_pos.ne', one_div]
  calc ψ (fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
        = ψ (∑ σ : Equiv.Perm ι, ((Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ • (t ∘ σ))) := by rw [havg]
    _ ≤ ∑ σ : Equiv.Perm ι, (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ψ (t ∘ σ) :=
      hψ.convexOn.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hp_pos.le)
        (by simp [hp_pos.ne']) (fun σ _ ↦ hperm σ)
    _ = ψ t := by rw [sum_congr rfl fun σ _ ↦ by rw [hsym σ t ht]]; simp [hp_pos.ne']

/-- Triangle inequality for `simplexNorm ψ`. -/
theorem simplexNorm_add_le (hψ : IsSimplexNormGenerator ψ) (x y : ι → ℝ) :
    simplexNorm ψ (x + y) ≤ simplexNorm ψ x + simplexNorm ψ y := by
  by_cases hx : x = 0; · simp [hx]
  by_cases hy : y = 0; · simp [hy]
  let z : ι → ℝ := fun i ↦ |x i| + |y i|
  have hz_abs : ∀ i, |z i| = |x i| + |y i| :=
    fun i ↦ abs_of_nonneg (add_nonneg (abs_nonneg (x i)) (abs_nonneg (y i)))
  refine (hψ.simplexNorm_le_of_abs_le fun i ↦
    (abs_add_le (x i) (y i)).trans_eq (hz_abs i).symm).trans ?_
  set sx : ℝ := ∑ i, |x i|; set sy : ℝ := ∑ i, |y i|
  have hsx : 0 < sx := (sum_abs_pos_iff x).mpr hx
  have hsy : 0 < sy := (sum_abs_pos_iff y).mpr hy
  have hsxy : 0 < sx + sy := add_pos hsx hsy
  have hz_sum : ∑ i, |z i| = sx + sy := by simp only [hz_abs, sum_add_distrib, sx, sy]
  let tx : ι → ℝ := fun i ↦ |x i| / sx; let ty : ι → ℝ := fun i ↦ |y i| / sy
  have hcomb : (sx / (sx + sy)) • tx + (sy / (sx + sy)) • ty = fun i ↦ |z i| / ∑ j, |z j| :=
    funext fun i ↦ by
      rw [hz_sum, hz_abs i]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tx, ty]
      field_simp [hsx.ne', hsy.ne', hsxy.ne']
  rw [simplexNorm_of_ne_zero ψ ((sum_abs_pos_iff z).mp (hz_sum.symm ▸ hsxy)),
    simplexNorm_of_ne_zero ψ hx, simplexNorm_of_ne_zero ψ hy, ← hcomb, hz_sum]
  exact (mul_le_mul_of_nonneg_left
    (hψ.convexOn.2 (normalize_abs_mem_simplex hx) (normalize_abs_mem_simplex hy)
      (div_nonneg hsx.le hsxy.le) (div_nonneg hsy.le hsxy.le) (by field_simp [hsxy.ne']))
    hsxy.le).trans_eq (by simp only [smul_eq_mul]; field_simp [hsxy.ne']; ring)

/-- `simplexNorm ψ x = 0` if and only if `x = 0`. -/
theorem simplexNorm_eq_zero_iff (hψ : IsSimplexNormGenerator ψ) (x : ι → ℝ) :
    simplexNorm ψ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ funext fun i ↦
    abs_eq_zero.mp (le_antisymm (h ▸ hψ.abs_le_simplexNorm x i) (abs_nonneg _)),
    fun h ↦ by simp [h]⟩

/-- `0 < simplexNorm ψ x` if and only if `x ≠ 0`. -/
theorem simplexNorm_pos_iff (hψ : IsSimplexNormGenerator ψ) (x : ι → ℝ) :
    0 < simplexNorm ψ x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (hψ.simplexNorm_nonneg x), ne_comm, ne_eq,
    hψ.simplexNorm_eq_zero_iff]

/-- On a nonempty finite index type, `max_i |x i| ≤ simplexNorm ψ x`. -/
theorem sup'_abs_le_simplexNorm [Nonempty ι] (hψ : IsSimplexNormGenerator ψ) (x : ι → ℝ) :
    Finset.univ.sup' univ_nonempty (fun i ↦ |x i|) ≤ simplexNorm ψ x :=
  sup'_le _ _ fun i _ ↦ hψ.abs_le_simplexNorm x i

/-- Upper bound `simplexNorm ψ x ≤ ∑ i, |x i|`. -/
theorem simplexNorm_le_sum_abs (hψ : IsSimplexNormGenerator ψ) (x : ι → ℝ) :
    simplexNorm ψ x ≤ ∑ i, |x i| := by
  by_cases hx : x = 0; · simp [hx]
  rw [simplexNorm_of_ne_zero ψ hx]
  exact (mul_le_mul_of_nonneg_left (hψ.le_one_of_mem_simplex (normalize_abs_mem_simplex hx))
    ((sum_abs_pos_iff x).mpr hx).le).trans_eq (mul_one _)

/-- `simplexNorm ψ` is convex on `Set.univ`. -/
theorem convexOn_simplexNorm (hψ : IsSimplexNormGenerator ψ) :
    ConvexOn ℝ Set.univ (simplexNorm ψ) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (hψ.simplexNorm_add_le _ _).trans_eq
    (by simp only [smul_eq_mul, simplexNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb])⟩

end IsSimplexNormGenerator

/-- The `Seminorm ℝ (ι → ℝ)` bundled from a simplex-norm generator `ψ`. -/
def simplexNormSeminorm [Fintype ι] (hψ : IsSimplexNormGenerator ψ) : Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (simplexNorm ψ) hψ.simplexNorm_add_le fun c x ↦ by
    rw [Real.norm_eq_abs, simplexNorm_smul]

@[simp] theorem simplexNormSeminorm_apply [Fintype ι] (hψ : IsSimplexNormGenerator ψ) (x : ι → ℝ) :
    simplexNormSeminorm hψ x = simplexNorm ψ x := rfl

namespace IsSimplexNormGenerator
variable [Fintype ι]

/-- `simplexNorm ψ` is `(Fintype.card ι)`-Lipschitz with respect to the sup-norm on `ι → ℝ`. -/
theorem lipschitzWith_simplexNorm (hψ : IsSimplexNormGenerator ψ) :
    LipschitzWith (Fintype.card ι : NNReal) (simplexNorm ψ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦
    ((Real.dist_eq _ _).trans_le (abs_sub_map_le_sub (simplexNormSeminorm hψ) x y)).trans
      ((hψ.simplexNorm_le_sum_abs (x - y)).trans <|
        (sum_le_sum fun i _ ↦ by
          simpa only [Pi.sub_apply, Real.dist_eq] using dist_le_pi_dist x y i).trans_eq (by simp))

/-- `simplexNorm ψ` is continuous on `ι → ℝ`. -/
theorem continuous_simplexNorm (hψ : IsSimplexNormGenerator ψ) : Continuous (simplexNorm ψ) :=
  hψ.lipschitzWith_simplexNorm.continuous

end IsSimplexNormGenerator
end Properties

/-! ### 4. Dual generator, dual norm, and subdifferential -/

section Dual
variable {ι : Type*}

private lemma isCompact_simplex_range [Finite ι] : IsCompact (stdSimplexSet ι) :=
  isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

private lemma nonempty_simplex_range [Finite ι] [Nonempty ι] : (stdSimplexSet ι).Nonempty := by
  have := Fintype.ofFinite ι
  exact ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, IsSimplexNormGenerator.barycenter_mem_simplex⟩

private lemma continuous_sum_univ {X : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have h : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih => simp_rw [sum_insert hi]; exact (hf i).add ih
  exact h Finset.univ

variable [Fintype ι]

private lemma dotProductBilin_sub_eq_sum (y u α : ι → ℝ) :
    dotProductBilin ℝ ℝ (y - u) α = ∑ i, α i * (y i - u i) := by
  simp only [dotProductBilin_apply_apply, dotProduct, Pi.sub_apply]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The dual simplex-norm generator `ψ* t = sSup { (∑ i, s i * t i) / ψ s | s ∈ Δ }`. -/
def dualSimplexGenerator (ψ : (ι → ℝ) → ℝ) (t : ι → ℝ) : ℝ :=
  sSup ((fun s : ι → ℝ ↦ (∑ i, s i * t i) / ψ s) '' range fun u : StdSimplex ℝ ι ↦ ⇑u.weights)

theorem dualSimplexGenerator_def (ψ : (ι → ℝ) → ℝ) (t : ι → ℝ) :
    dualSimplexGenerator ψ t =
      sSup ((fun s : ι → ℝ ↦ (∑ i, s i * t i) / ψ s) ''
        range fun u : StdSimplex ℝ ι ↦ ⇑u.weights) := rfl

/-- The dual norm `‖x‖_ψ* = sSup { (∑ i, s i * |x i|) / ψ s | s ∈ Δ }`. -/
def dualSimplexNorm (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  sSup ((fun s : ι → ℝ ↦ (∑ i, s i * |x i|) / ψ s) '' range fun u : StdSimplex ℝ ι ↦ ⇑u.weights)

theorem dualSimplexNorm_def (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    dualSimplexNorm ψ x =
      sSup ((fun s : ι → ℝ ↦ (∑ i, s i * |x i|) / ψ s) ''
        range fun u : StdSimplex ℝ ι ↦ ⇑u.weights) := rfl

@[simp] theorem dualSimplexNorm_neg (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    dualSimplexNorm ψ (-x) = dualSimplexNorm ψ x := by
  simp only [dualSimplexNorm_def, Pi.neg_apply, abs_neg]

/-- `dualSimplexNorm ψ` depends only on the coordinatewise absolute values of its argument. -/
theorem dualSimplexNorm_abs (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    dualSimplexNorm ψ (fun i ↦ |x i|) = dualSimplexNorm ψ x := by
  simp only [dualSimplexNorm_def, abs_abs]

private lemma dualSimplexGenerator_eq_dualSimplexNorm_of_nonneg (ψ : (ι → ℝ) → ℝ) {t : ι → ℝ}
    (ht : ∀ i, 0 ≤ t i) : dualSimplexGenerator ψ t = dualSimplexNorm ψ t := by
  simp only [dualSimplexGenerator_def, dualSimplexNorm_def, abs_of_nonneg (ht _)]

namespace IsSimplexNormGenerator
variable [Nonempty ι] {ψ : (ι → ℝ) → ℝ}

/-- The supremum defining `dualSimplexGenerator ψ t` is attained on the compact simplex `Δ`. -/
theorem isGreatest_dualSimplexGenerator (hψ : IsSimplexNormGenerator ψ) (t : ι → ℝ) :
    IsGreatest ((fun s : ι → ℝ ↦ (∑ i, s i * t i) / ψ s) ''
      range fun u : StdSimplex ℝ ι ↦ ⇑u.weights) (dualSimplexGenerator ψ t) := by
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_simplex_range.exists_isMaxOn nonempty_simplex_range
    (ContinuousOn.div
      (continuous_sum_univ (fun i (s : ι → ℝ) ↦ s i * t i) fun i ↦
        (continuous_apply i).mul continuous_const).continuousOn
      hψ.continuousOn fun s hs ↦ (hψ.pos_of_mem_simplex hs).ne')
  have hgr : IsGreatest ((fun s : ι → ℝ ↦ (∑ i, s i * t i) / ψ s) '' stdSimplexSet ι)
      ((∑ i, s₀ i * t i) / ψ s₀) := ⟨⟨s₀, hs₀, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmax hs⟩
  rw [dualSimplexGenerator_def, hgr.csSup_eq]; exact hgr

/-- The supremum defining `dualSimplexNorm ψ x` is attained on the compact simplex `Δ`. -/
theorem isGreatest_dualSimplexNorm (hψ : IsSimplexNormGenerator ψ) (x : ι → ℝ) :
    IsGreatest ((fun s : ι → ℝ ↦ (∑ i, s i * |x i|) / ψ s) ''
      range fun u : StdSimplex ℝ ι ↦ ⇑u.weights) (dualSimplexNorm ψ x) := by
  simpa only [dualSimplexNorm_def, dualSimplexGenerator_def] using
    hψ.isGreatest_dualSimplexGenerator (fun i ↦ |x i|)

private lemma div_le_dualSimplexNorm (hψ : IsSimplexNormGenerator ψ) {s : ι → ℝ}
    (hs : s ∈ stdSimplexSet ι) (x : ι → ℝ) : (∑ i, s i * |x i|) / ψ s ≤ dualSimplexNorm ψ x :=
  (hψ.isGreatest_dualSimplexNorm x).2 ⟨s, hs, rfl⟩

/-- **Dual generator theorem**: `dualSimplexGenerator ψ` is again a simplex-norm generator. -/
theorem isSimplexNormGenerator_dual (hψ : IsSimplexNormGenerator ψ) :
    IsSimplexNormGenerator (dualSimplexGenerator ψ) := by
  classical
  have h_le : ∀ s ∈ stdSimplexSet ι, ∀ t : ι → ℝ,
      (∑ i, s i * t i) / ψ s ≤ dualSimplexGenerator ψ t :=
    fun s hs t ↦ (hψ.isGreatest_dualSimplexGenerator t).2 ⟨s, hs, rfl⟩
  have hconv : ConvexOn ℝ (stdSimplexSet ι) (dualSimplexGenerator ψ) := by
    refine ⟨StdSimplex.convex_range_toFun_comp_weights ℝ ι, fun t₁ _ t₂ _ a b ha hb _ ↦ ?_⟩
    obtain ⟨⟨s, hs, hs_eq⟩, _⟩ := hψ.isGreatest_dualSimplexGenerator (a • t₁ + b • t₂)
    dsimp only at hs_eq; rw [← hs_eq, show ∑ i, s i * (a • t₁ + b • t₂) i =
        a * (∑ i, s i * t₁ i) + b * (∑ i, s i * t₂ i) by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> exact sum_congr rfl fun i _ ↦ by ring,
      add_div, mul_div_assoc, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (h_le s hs t₁) ha)
      (mul_le_mul_of_nonneg_left (h_le s hs t₂) hb)
  have hlip : LipschitzWith (Fintype.card ι : NNReal) (dualSimplexGenerator ψ) := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    have hsub : ∀ u v : ι → ℝ, dualSimplexGenerator ψ u - dualSimplexGenerator ψ v ≤
        (Fintype.card ι : ℝ) * dist u v := fun u v ↦ by
      obtain ⟨⟨s, hs, hs_eq⟩, _⟩ := hψ.isGreatest_dualSimplexGenerator u; dsimp only at hs_eq
      have hv := h_le s hs v; have hψs_pos : 0 < ψ s := hψ.pos_of_mem_simplex hs
      obtain ⟨hs0, hs1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hs
      have hnum : ∑ i, s i * u i - ∑ i, s i * v i ≤ dist u v := by
        rw [← sum_sub_distrib, sum_congr rfl fun i _ ↦ (mul_sub (s i) (u i) (v i)).symm]
        exact (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (by simpa [Real.dist_eq] using dist_le_pi_dist u v i))
          (hs0 i)).trans_eq (by rw [← sum_mul, hs1, one_mul])
      have hinv : (ψ s)⁻¹ ≤ (Fintype.card ι : ℝ) :=
        (inv_le_comm₀ hψs_pos (Nat.cast_pos.mpr Fintype.card_pos)).mpr
          (hψ.inv_card_le_of_mem_simplex hs)
      refine (by linarith [show (∑ i, s i * u i) / ψ s - (∑ i, s i * v i) / ψ s =
          (∑ i, s i * u i - ∑ i, s i * v i) * (ψ s)⁻¹ by ring] :
        dualSimplexGenerator ψ u - dualSimplexGenerator ψ v ≤
          (∑ i, s i * u i - ∑ i, s i * v i) * (ψ s)⁻¹).trans ?_
      by_cases h0 : 0 ≤ ∑ i, s i * u i - ∑ i, s i * v i
      · rw [mul_comm (Fintype.card ι : ℝ)]
        exact mul_le_mul hnum hinv (inv_nonneg.mpr hψs_pos.le) dist_nonneg
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h0)
          (inv_nonneg.mpr hψs_pos.le)).trans (mul_nonneg (by positivity) dist_nonneg)
    rw [Real.dist_eq, abs_le]
    exact ⟨by simpa [dist_comm t₁ t₂] using neg_le_neg (hsub t₂ t₁), by simpa using hsub t₁ t₂⟩
  have hsingle : ∀ i : ι, dualSimplexGenerator ψ (Pi.single i 1) = 1 := fun i ↦ le_antisymm
    (by obtain ⟨⟨s, hs, hs_eq⟩, _⟩ := hψ.isGreatest_dualSimplexGenerator (Pi.single i 1)
        dsimp only at hs_eq
        rw [← hs_eq, sum_pi_single_mul s i, div_le_one (hψ.pos_of_mem_simplex hs)]
        exact hψ.apply_le_of_mem_simplex hs i)
    (by simpa only [sum_pi_single_mul, hψ.apply_single_one i, Pi.single_eq_same, div_one] using
        h_le (Pi.single i 1) (single_one_mem_simplex i) (Pi.single i 1))
  refine ⟨hconv, hlip.continuous.continuousOn, hsingle, fun t ht i hti ↦ ?_⟩
  obtain ⟨ht0, _⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp ht
  have hpos : 0 < 1 - t i := sub_pos.mpr hti
  let t' : ι → ℝ := fun j ↦ if j = i then 0 else t j / (1 - t i)
  obtain ⟨⟨s, hs, hs_eq⟩, _⟩ := hψ.isGreatest_dualSimplexGenerator t'; dsimp only at hs_eq
  have hs0 := (StdSimplex.mem_range_toFun_comp_weights_iff.mp hs).1
  rw [← hs_eq]
  calc (1 - t i) * ((∑ j, s j * t' j) / ψ s)
        = (∑ j, s j * (if j = i then 0 else t j)) / ψ s := by
          rw [← mul_div_assoc, mul_sum]; congr 1
          exact sum_congr rfl fun j _ ↦ by
            dsimp [t']; split_ifs
            exacts [by simp, by rw [mul_left_comm, mul_div_cancel₀ _ hpos.ne']]
    _ ≤ (∑ j, s j * t j) / ψ s := div_le_div_of_nonneg_right
      (sum_le_sum fun j _ ↦ by
        split_ifs; exacts [by simpa using mul_nonneg (hs0 j) (ht0 j), le_rfl])
      (hψ.pos_of_mem_simplex hs).le
    _ ≤ dualSimplexGenerator ψ t := h_le s hs t

/-- **Dual norm representation**: `dualSimplexNorm ψ x = simplexNorm (dualSimplexGenerator ψ) x`. -/
theorem dualSimplexNorm_eq_simplexNorm_dual (hψ : IsSimplexNormGenerator ψ) (x : ι → ℝ) :
    dualSimplexNorm ψ x = simplexNorm (dualSimplexGenerator ψ) x := by
  by_cases hx : x = 0
  · subst hx; rw [simplexNorm_zero]
    obtain ⟨⟨s, hs, hs_eq⟩, hmax⟩ := hψ.isGreatest_dualSimplexNorm 0
    simp only [Pi.zero_apply, abs_zero, mul_zero, sum_const_zero, zero_div] at hs_eq
    exact le_antisymm hs_eq.symm.le (by simpa using hmax ⟨s, hs, rfl⟩)
  have hsx : 0 < ∑ j, |x j| := (sum_abs_pos_iff x).mpr hx
  rw [simplexNorm_of_ne_zero (dualSimplexGenerator ψ) hx]
  let t : ι → ℝ := fun i ↦ |x i| / ∑ j, |x j|
  obtain ⟨⟨s₁, hs₁, hs₁_eq⟩, hs₁_max⟩ := hψ.isGreatest_dualSimplexNorm x
  obtain ⟨⟨s₂, hs₂, hs₂_eq⟩, hs₂_max⟩ := hψ.isGreatest_dualSimplexGenerator t
  dsimp only at hs₁_eq hs₂_eq
  have hscale : ∀ s : ι → ℝ,
      (∑ i, s i * |x i|) / ψ s = (∑ j, |x j|) * ((∑ i, s i * t i) / ψ s) := fun s ↦ by
    rw [← mul_div_assoc, mul_sum]; congr 1
    exact sum_congr rfl fun i _ ↦ by dsimp [t]; rw [mul_left_comm, mul_div_cancel₀ _ hsx.ne']
  exact le_antisymm
    (by rw [← hs₁_eq, hscale s₁]; exact mul_le_mul_of_nonneg_left (hs₂_max ⟨s₁, hs₁, rfl⟩) hsx.le)
    (by rw [← hs₂_eq, ← hscale s₂]; exact hs₁_max ⟨s₂, hs₂, rfl⟩)

/-- `dualSimplexNorm ψ` is nonnegative everywhere. -/
theorem dualSimplexNorm_nonneg (hψ : IsSimplexNormGenerator ψ) (x : ι → ℝ) :
    0 ≤ dualSimplexNorm ψ x := by
  rw [hψ.dualSimplexNorm_eq_simplexNorm_dual]
  exact hψ.isSimplexNormGenerator_dual.simplexNorm_nonneg x

/-- `dualSimplexNorm ψ` vanishes at `0`. -/
theorem dualSimplexNorm_zero (hψ : IsSimplexNormGenerator ψ) : dualSimplexNorm ψ 0 = 0 := by
  rw [hψ.dualSimplexNorm_eq_simplexNorm_dual, simplexNorm_zero]

/-- **Generalized Hölder inequality**: `∑ i, x i * y i ≤ simplexNorm ψ x * dualSimplexNorm ψ y`. -/
theorem dot_le_simplexNorm_mul_dualSimplexNorm (hψ : IsSimplexNormGenerator ψ) (x y : ι → ℝ) :
    ∑ i, x i * y i ≤ simplexNorm ψ x * dualSimplexNorm ψ y := by
  by_cases hx : x = 0; · simp [hx]
  have hsx : 0 < ∑ j, |x j| := (sum_abs_pos_iff x).mpr hx
  let s : ι → ℝ := fun i ↦ |x i| / ∑ j, |x j|
  have hs := normalize_abs_mem_simplex hx
  have hmul : ∑ i, s i * |y i| ≤ ψ s * dualSimplexNorm ψ y := by
    have := (div_le_iff₀ (hψ.pos_of_mem_simplex hs)).mp (hψ.div_le_dualSimplexNorm hs y); linarith
  calc ∑ i, x i * y i ≤ ∑ i, |x i| * |y i| :=
      sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul (x i) (y i))
    _ = (∑ j, |x j|) * ∑ i, s i * |y i| := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by dsimp [s]; rw [← mul_assoc, mul_div_cancel₀ _ hsx.ne']
    _ ≤ (∑ j, |x j|) * (ψ s * dualSimplexNorm ψ y) := mul_le_mul_of_nonneg_left hmul hsx.le
    _ = simplexNorm ψ x * dualSimplexNorm ψ y := by rw [simplexNorm_of_ne_zero ψ hx]; ring

/-- **Dual norm attainment on the primal unit ball**: `dualSimplexNorm ψ y` is the greatest value
of `∑ i, x i * y i` over `{x | simplexNorm ψ x ≤ 1}`. -/
theorem isGreatest_dualSimplexNorm_unitBall (hψ : IsSimplexNormGenerator ψ) (y : ι → ℝ) :
    IsGreatest ((fun x : ι → ℝ ↦ ∑ i, x i * y i) '' {x | simplexNorm ψ x ≤ 1})
      (dualSimplexNorm ψ y) := by
  obtain ⟨⟨s₀, hs₀, hs₀_eq⟩, _⟩ := hψ.isGreatest_dualSimplexNorm y
  have hψs₀ : 0 < ψ s₀ := hψ.pos_of_mem_simplex hs₀
  have hs₀_nonneg := (StdSimplex.mem_range_toFun_comp_weights_iff.mp hs₀).1
  let x₀ : ι → ℝ := fun i ↦ (if 0 ≤ y i then 1 else -1) * (s₀ i / ψ s₀)
  have hx₀_norm : simplexNorm ψ x₀ = 1 := by
    rw [← simplexNorm_abs, show (fun i ↦ |x₀ i|) = (ψ s₀)⁻¹ • s₀ from funext fun i ↦ by
        simp only [x₀, Pi.smul_apply, smul_eq_mul, abs_mul, abs_div,
          abs_of_nonneg (hs₀_nonneg i), abs_of_pos hψs₀]
        split_ifs <;> simp [div_eq_inv_mul],
      simplexNorm_smul, abs_of_pos (inv_pos.mpr hψs₀), simplexNorm_of_mem_simplex ψ hs₀,
      inv_mul_cancel₀ hψs₀.ne']
  have hx₀_dot : ∑ i, x₀ i * y i = (∑ i, s₀ i * |y i|) / ψ s₀ := by
    rw [sum_div]; exact sum_congr rfl fun i _ ↦ by
      dsimp [x₀]; split_ifs with hy
      · rw [abs_of_nonneg hy]; ring
      · rw [abs_of_neg (not_le.mp hy)]; ring
  refine ⟨⟨x₀, hx₀_norm.le, hx₀_dot.trans hs₀_eq⟩, fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸
    (hψ.dot_le_simplexNorm_mul_dualSimplexNorm x y).trans
      (by simpa using mul_le_mul_of_nonneg_right hx (hψ.dualSimplexNorm_nonneg y))⟩

/-- Variational formula: `dualSimplexNorm ψ y = sup { ∑ i, x i * y i | simplexNorm ψ x ≤ 1 }`. -/
theorem dualSimplexNorm_eq_sSup_unitBall (hψ : IsSimplexNormGenerator ψ) (y : ι → ℝ) :
    dualSimplexNorm ψ y =
      sSup ((fun x : ι → ℝ ↦ ∑ i, x i * y i) '' {x | simplexNorm ψ x ≤ 1}) :=
  (hψ.isGreatest_dualSimplexNorm_unitBall y).csSup_eq.symm

/-- Explicit subgradient characterization of `simplexNorm ψ` on `ι → ℝ`. -/
theorem forall_add_dot_le_simplexNorm_iff (hψ : IsSimplexNormGenerator ψ) (u α : ι → ℝ) :
    (∀ y : ι → ℝ, simplexNorm ψ u + ∑ i, α i * (y i - u i) ≤ simplexNorm ψ y) ↔
      dualSimplexNorm ψ α ≤ 1 ∧ ∑ i, α i * u i = simplexNorm ψ u := by
  have hsub_dot : ∀ y : ι → ℝ, ∑ i, α i * (y i - u i) = ∑ i, y i * α i - ∑ i, α i * u i :=
    fun y ↦ by rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  constructor
  · intro h
    have h0 := h 0
    simp only [simplexNorm_zero, hsub_dot, Pi.zero_apply, zero_mul, sum_const_zero] at h0
    have h2 := h ((2 : ℝ) • u)
    rw [hsub_dot, show ∑ i, ((2 : ℝ) • u) i * α i = 2 * ∑ i, α i * u i by
      rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
      simplexNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have heq : ∑ i, α i * u i = simplexNorm ψ u := by linarith
    obtain ⟨⟨x₀, hx₀, hx₀_eq⟩, _⟩ := hψ.isGreatest_dualSimplexNorm_unitBall α
    dsimp only at hx₀_eq; have hx := h x₀; rw [hsub_dot, heq] at hx
    have hx₀' : simplexNorm ψ x₀ ≤ 1 := hx₀; exact ⟨by linarith, heq⟩
  · rintro ⟨hdual, heq⟩ y; rw [hsub_dot, heq]
    linarith [hψ.dot_le_simplexNorm_mul_dualSimplexNorm y α,
      show simplexNorm ψ y * dualSimplexNorm ψ α ≤ simplexNorm ψ y by
        simpa using mul_le_mul_of_nonneg_left hdual (hψ.simplexNorm_nonneg y)]

/-- Nonnegative-orthant subgradient characterization of `simplexNorm ψ`. -/
theorem forall_nonneg_add_dot_le_simplexNorm_iff (hψ : IsSimplexNormGenerator ψ) {u α : ι → ℝ}
    (hα : 0 ≤ α) :
    (∀ y : ι → ℝ, 0 ≤ y → simplexNorm ψ u + ∑ i, α i * (y i - u i) ≤ simplexNorm ψ y) ↔
      dualSimplexNorm ψ α ≤ 1 ∧ ∑ i, α i * u i = simplexNorm ψ u := by
  refine ⟨fun h ↦ (hψ.forall_add_dot_le_simplexNorm_iff u α).mp fun y ↦ ?_,
    fun h y _ ↦ (hψ.forall_add_dot_le_simplexNorm_iff u α).mpr h y⟩
  have hstep := h (fun i ↦ |y i|) fun i ↦ abs_nonneg (y i); rw [simplexNorm_abs] at hstep
  linarith [sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_right (le_abs_self (y i)) (u i)) (hα i)]

/-- Subdifferential of `simplexNorm ψ` in `TauCeti.subdifferential` wrt `dotProductBilin ℝ ℝ`. -/
theorem mem_subdifferential_simplexNorm_iff (hψ : IsSimplexNormGenerator ψ) (u α : ι → ℝ) :
    α ∈ subdifferential (dotProductBilin ℝ ℝ) (fun x ↦ (simplexNorm ψ x : EReal)) u ↔
      dualSimplexNorm ψ α ≤ 1 ∧ ∑ i, α i * u i = simplexNorm ψ u := by
  rw [mem_subdifferential_coe_iff, ← hψ.forall_add_dot_le_simplexNorm_iff u α]
  exact forall_congr' fun y ↦ by rw [dotProductBilin_sub_eq_sum]

/-- Subdifferential of `simplexNorm ψ` restricted to the nonnegative orthant `Set.Ici 0`. -/
theorem mem_subdifferential_simplexNorm_ite_Ici_iff [DecidablePred (· ∈ Set.Ici (0 : ι → ℝ))]
    (hψ : IsSimplexNormGenerator ψ) {u α : ι → ℝ} (hu : 0 ≤ u) (hα : 0 ≤ α) :
    α ∈ subdifferential (dotProductBilin ℝ ℝ)
        (fun x ↦ if x ∈ Set.Ici (0 : ι → ℝ) then (simplexNorm ψ x : EReal) else ⊤) u ↔
      dualSimplexNorm ψ α ≤ 1 ∧ ∑ i, α i * u i = simplexNorm ψ u := by
  have hu_mem : u ∈ Set.Ici (0 : ι → ℝ) := hu
  rw [mem_subdifferential_ite_iff (dotProductBilin ℝ ℝ) hu_mem,
    ← hψ.forall_nonneg_add_dot_le_simplexNorm_iff hα]
  exact forall_congr' fun y ↦ forall_congr' fun _ ↦ by rw [dotProductBilin_sub_eq_sum]

end IsSimplexNormGenerator
end Dual

/-! ### 5. Canonical `ℓ^p` and `ℓ^∞` simplex-norm generators -/

section LpExamples
variable {ι : Type*} [Fintype ι]

/-- The `ℓ^p` simplex-norm generator `ψ_p(t) = (∑ i, |t i| ^ p) ^ (1 / p)`. -/
def lpSimplexGenerator (p : ℝ) (t : ι → ℝ) : ℝ := (∑ i, |t i| ^ p) ^ (1 / p)

theorem lpSimplexGenerator_def (p : ℝ) (t : ι → ℝ) :
    lpSimplexGenerator p t = (∑ i, |t i| ^ p) ^ (1 / p) := rfl

@[simp, grind =] theorem lpSimplexGenerator_apply (p : ℝ) (t : ι → ℝ) :
    lpSimplexGenerator p t = (∑ i, |t i| ^ p) ^ (1 / p) := rfl

/-- The `ℓ^∞` simplex-norm generator `ψ_∞(t) = max_i |t i|`. -/
def linfSimplexGenerator [Nonempty ι] (t : ι → ℝ) : ℝ :=
  Finset.univ.sup' univ_nonempty fun i ↦ |t i|

theorem linfSimplexGenerator_def [Nonempty ι] (t : ι → ℝ) :
    linfSimplexGenerator t = Finset.univ.sup' univ_nonempty fun i ↦ |t i| := rfl

@[simp, grind =] theorem linfSimplexGenerator_apply [Nonempty ι] (t : ι → ℝ) :
    linfSimplexGenerator t = Finset.univ.sup' univ_nonempty fun i ↦ |t i| := rfl

private lemma lpSimplexGenerator_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (x : ι → ℝ) :
    lpSimplexGenerator p (c • x) = |c| * lpSimplexGenerator p x := by
  simp only [lpSimplexGenerator_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
  simp_rw [Real.mul_rpow (abs_nonneg c) (abs_nonneg _), ← mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma mul_sup'_eq_sup'_mul [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    c * Finset.univ.sup' univ_nonempty f = Finset.univ.sup' univ_nonempty fun i ↦ c * f i :=
  le_antisymm
    (by obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty f
        rw [hi]; exact le_sup' (fun j ↦ c * f j) (Finset.mem_univ i))
    (sup'_le _ _ fun i _ ↦ mul_le_mul_of_nonneg_left (le_sup' f (Finset.mem_univ i)) hc)

/-- For every `1 ≤ p`, `lpSimplexGenerator p` is a simplex-norm generator. -/
theorem isSimplexNormGenerator_lp {p : ℝ} (hp : 1 ≤ p) :
    IsSimplexNormGenerator (lpSimplexGenerator (ι := ι) p) := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine ⟨⟨StdSimplex.convex_range_toFun_comp_weights ℝ ι, fun x _ y _ a b ha hb _ ↦ ?_⟩,
    ((continuous_sum_univ (fun i (t : ι → ℝ) ↦ |t i| ^ p) fun i ↦
      (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦ Or.inr hp_pos.le).rpow_const
        fun _ ↦ Or.inr (one_div_nonneg.mpr hp_pos.le)).continuousOn,
    fun i ↦ ?_, fun t _ i hti ↦ ?_⟩
  · exact (show lpSimplexGenerator p (a • x + b • y) ≤
        lpSimplexGenerator p (a • x) + lpSimplexGenerator p (b • y) by
      simpa only [lpSimplexGenerator_apply, Pi.add_apply] using
        Real.Lp_add_le Finset.univ (a • x) (b • y) hp).trans_eq
      (by simp only [smul_eq_mul, lpSimplexGenerator_smul hp_pos, abs_of_nonneg ha,
        abs_of_nonneg hb])
  · simp only [lpSimplexGenerator_apply]
    rw [sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji, Real.zero_rpow hp_pos.ne'])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  · have hpos : 0 < 1 - t i := sub_pos.mpr hti
    let t' : ι → ℝ := fun j ↦ if j = i then 0 else t j / (1 - t i)
    rw [show (1 - t i) * lpSimplexGenerator p t' =
        lpSimplexGenerator p (fun j ↦ if j = i then 0 else t j) by
      rw [show (fun j ↦ if j = i then (0 : ℝ) else t j) = (1 - t i) • t' from funext fun j ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, t']
          split_ifs; exacts [by simp, (mul_div_cancel₀ _ hpos.ne').symm],
        lpSimplexGenerator_smul hp_pos, abs_of_pos hpos],
      lpSimplexGenerator_apply, lpSimplexGenerator_apply]
    refine Real.rpow_le_rpow (sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (sum_le_sum fun j _ ↦ ?_) (one_div_nonneg.mpr hp_pos.le)
    split_ifs
    · simp only [abs_zero, Real.zero_rpow hp_pos.ne']; exact Real.rpow_nonneg (abs_nonneg _) _
    · exact le_rfl

/-- `lpSimplexGenerator p` is permutation-symmetric on the standard simplex. -/
theorem isPermSymmetricOnSimplex_lp (p : ℝ) :
    IsPermSymmetricOnSimplex (lpSimplexGenerator (ι := ι) p) := fun σ t _ ↦ by
  simp only [lpSimplexGenerator_apply, Function.comp_apply]
  congr 1; exact Equiv.sum_comp σ fun i ↦ |t i| ^ p

/-- For `1 ≤ p`, `simplexNorm (lpSimplexGenerator p) x = (∑ i, |x i| ^ p) ^ (1 / p)`. -/
theorem simplexNorm_lp {p : ℝ} (hp : 1 ≤ p) (x : ι → ℝ) :
    simplexNorm (lpSimplexGenerator p) x = (∑ i, |x i| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases hx : x = 0
  · subst hx
    simp only [simplexNorm_zero, Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne',
      sum_const_zero, Real.zero_rpow (one_div_pos.mpr hp_pos).ne']
  have hsx : 0 < ∑ j, |x j| := (sum_abs_pos_iff x).mpr hx
  rw [simplexNorm_of_ne_zero _ hx,
    show (fun i ↦ |x i| / ∑ j, |x j|) = (∑ j, |x j|)⁻¹ • fun i ↦ |x i| from
      funext fun i ↦ by simp [div_eq_inv_mul],
    lpSimplexGenerator_smul hp_pos, abs_of_pos (inv_pos.mpr hsx),
    ← mul_assoc, mul_inv_cancel₀ hsx.ne', one_mul]
  simp only [lpSimplexGenerator_apply, abs_abs]

/-- Specialization `p = 1`: `simplexNorm (lpSimplexGenerator 1) x = ∑ i, |x i|`. -/
theorem simplexNorm_lp_one (x : ι → ℝ) :
    simplexNorm (lpSimplexGenerator 1) x = ∑ i, |x i| := by rw [simplexNorm_lp le_rfl]; simp

/-- `linfSimplexGenerator` is a simplex-norm generator on any nonempty finite index type. -/
theorem isSimplexNormGenerator_linf [Nonempty ι] :
    IsSimplexNormGenerator (linfSimplexGenerator (ι := ι)) := by
  classical
  refine ⟨⟨StdSimplex.convex_range_toFun_comp_weights ℝ ι, fun x _ y _ a b ha hb _ ↦ ?_⟩,
    (Continuous.finset_sup'_apply univ_nonempty fun i _ ↦
      continuous_abs.comp (continuous_apply i)).continuousOn,
    fun i ↦ ?_, fun t _ i hti ↦ ?_⟩
  · refine sup'_le _ _ fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (show |a * x i + b * y i| ≤ a * |x i| + b * |y i| by
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x i) (b * y i)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)) ha)
        (mul_le_mul_of_nonneg_left (le_sup' (fun j ↦ |y j|) (Finset.mem_univ i)) hb))
  · rw [linfSimplexGenerator_apply]
    exact le_antisymm (sup'_le _ _ fun j _ ↦ by by_cases hji : j = i <;> simp [hji])
      (by simpa only [Pi.single_eq_same, abs_one] using
        le_sup' (fun j ↦ |(Pi.single i (1 : ℝ) : ι → ℝ) j|) (Finset.mem_univ i))
  · have hpos : 0 < 1 - t i := sub_pos.mpr hti
    rw [linfSimplexGenerator_apply, mul_sup'_eq_sup'_mul hpos.le]
    refine sup'_le _ _ fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp only [ite_true, abs_zero, mul_zero]
      exact (abs_nonneg _).trans (le_sup' (fun k ↦ |t k|) (Finset.mem_univ j))
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hji), abs_div, abs_of_pos hpos,
        mul_div_cancel₀ _ hpos.ne']
      exact le_sup' (fun k ↦ |t k|) (Finset.mem_univ j)

/-- `linfSimplexGenerator` is permutation-symmetric on the standard simplex. -/
theorem isPermSymmetricOnSimplex_linf [Nonempty ι] :
    IsPermSymmetricOnSimplex (linfSimplexGenerator (ι := ι)) := fun σ t _ ↦ by
  simp only [linfSimplexGenerator_apply, Function.comp_apply]
  exact le_antisymm
    (sup'_le _ _ fun i _ ↦ le_sup' (fun j ↦ |t j|) (Finset.mem_univ (σ i)))
    (sup'_le _ _ fun j _ ↦ by
      simpa only [Equiv.apply_symm_apply] using
        le_sup' (fun i ↦ |t (σ i)|) (Finset.mem_univ (σ.symm j)))

/-- `simplexNorm linfSimplexGenerator x = max_i |x i|`. -/
theorem simplexNorm_linf [Nonempty ι] (x : ι → ℝ) :
    simplexNorm linfSimplexGenerator x = Finset.univ.sup' univ_nonempty fun i ↦ |x i| := by
  by_cases hx : x = 0
  · subst hx; rw [simplexNorm_zero]
    exact le_antisymm
      ((abs_nonneg (0 : ℝ)).trans (le_sup' (fun _ ↦ |(0 : ℝ)|)
        (Finset.mem_univ (Classical.arbitrary ι)))) (sup'_le _ _ fun _ _ ↦ by simp)
  have hsx : 0 < ∑ j, |x j| := (sum_abs_pos_iff x).mpr hx
  rw [simplexNorm_of_ne_zero _ hx, linfSimplexGenerator_apply, mul_sup'_eq_sup'_mul hsx.le]
  congr 1; ext i; rw [abs_div, abs_abs, abs_of_pos hsx, mul_div_cancel₀ _ hsx.ne']

/-- Dual norm of `ℓ¹` is `ℓ^∞`. -/
theorem dualSimplexNorm_lp_one [Nonempty ι] (x : ι → ℝ) :
    dualSimplexNorm (lpSimplexGenerator 1) x = simplexNorm linfSimplexGenerator x := by
  have h1 := isSimplexNormGenerator_lp (ι := ι) (p := 1) le_rfl
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨x₀, hx₀, hx₀_eq⟩, _⟩ := h1.isGreatest_dualSimplexNorm_unitBall x
    dsimp only at hx₀_eq; rw [← hx₀_eq]
    have hx₀' : ∑ i, |x₀ i| ≤ 1 := by simpa only [Set.mem_ofPred_eq, simplexNorm_lp_one] using hx₀
    exact ((sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)).trans
      (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (isSimplexNormGenerator_linf.abs_le_simplexNorm x i) (abs_nonneg _))).trans
      (by rw [← sum_mul]; simpa using mul_le_mul_of_nonneg_right hx₀'
            (isSimplexNormGenerator_linf.simplexNorm_nonneg x))
  · classical
    rw [simplexNorm_linf]; refine sup'_le _ _ fun i _ ↦ ?_
    simpa only [show ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j * |x j| = |x i| by
      simpa only [mul_comm] using sum_pi_single_mul (fun j ↦ |x j|) i,
      h1.apply_single_one i, div_one] using h1.div_le_dualSimplexNorm (single_one_mem_simplex i) x

/-- Dual norm of `ℓ^∞` is `ℓ¹`. -/
theorem dualSimplexNorm_linf [Nonempty ι] (x : ι → ℝ) :
    dualSimplexNorm linfSimplexGenerator x = simplexNorm (lpSimplexGenerator 1) x := by
  have hinf := isSimplexNormGenerator_linf (ι := ι)
  rw [simplexNorm_lp_one]
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨x₀, hx₀, hx₀_eq⟩, _⟩ := hinf.isGreatest_dualSimplexNorm_unitBall x
    dsimp only at hx₀_eq; rw [← hx₀_eq]; refine sum_le_sum fun i _ ↦ ?_
    have hi : |x₀ i| ≤ 1 := (hinf.abs_le_simplexNorm x₀ i).trans hx₀
    exact ((le_abs_self _).trans_eq (abs_mul _ _)).trans
      (by simpa using mul_le_mul_of_nonneg_right hi (abs_nonneg (x i)))
  · let x₀ : ι → ℝ := fun i ↦ if 0 ≤ x i then 1 else -1
    have hx₀ : simplexNorm linfSimplexGenerator x₀ ≤ 1 := by
      rw [simplexNorm_linf]; exact sup'_le _ _ fun i _ ↦ by dsimp [x₀]; split_ifs <;> norm_num
    have hdot : ∑ i, x₀ i * x i = ∑ i, |x i| := sum_congr rfl fun i _ ↦ by
      dsimp [x₀]; split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, not_le.mp, h]
    exact hdot ▸ (hinf.isGreatest_dualSimplexNorm_unitBall x).2 ⟨x₀, hx₀, rfl⟩

/-- For Hölder conjugate `p, q`, the dual norm of `lpSimplexGenerator p` is
`simplexNorm (lpSimplexGenerator q)`. -/
theorem dualSimplexNorm_lp [Nonempty ι] {p q : ℝ} (hpq : p.HolderConjugate q) (x : ι → ℝ) :
    dualSimplexNorm (lpSimplexGenerator p) x = simplexNorm (lpSimplexGenerator q) x := by
  have hq_pos : 0 < q := hpq.symm.pos
  have hgen := isSimplexNormGenerator_lp (ι := ι) hpq.lt.le
  rw [simplexNorm_lp hpq.symm.lt.le]
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨s, hs, hs_eq⟩, _⟩ := hgen.isGreatest_dualSimplexNorm x
    dsimp only at hs_eq; rw [← hs_eq, div_le_iff₀ (hgen.pos_of_mem_simplex hs)]
    have hs0 := (StdSimplex.mem_range_toFun_comp_weights_iff.mp hs).1
    simpa only [lpSimplexGenerator_apply, abs_of_nonneg (hs0 _), mul_comm] using
      Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (fun i _ ↦ hs0 i)
        (fun i _ ↦ abs_nonneg (x i))
  · by_cases hx : x = 0
    · subst hx
      simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hq_pos.ne', sum_const_zero,
        Real.zero_rpow (one_div_pos.mpr hq_pos).ne', hgen.dualSimplexNorm_zero, le_rfl]
    have hqm1 : 0 < q - 1 := sub_pos.mpr hpq.symm.lt
    obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    have hS : 0 < ∑ i, |x i| ^ q := lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi₀) q)
      (single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) q) (Finset.mem_univ i₀))
    let x₀ : ι → ℝ := fun i ↦ (if 0 ≤ x i then 1 else -1) *
      (|x i| ^ (q - 1) / (∑ j, |x j| ^ q) ^ (1 / p))
    have hx₀_pow : ∀ i, |x₀ i| ^ p = |x i| ^ q / ∑ j, |x j| ^ q := fun i ↦ by
      have hsign : |if 0 ≤ x i then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [show |x₀ i| = |x i| ^ (q - 1) / (∑ j, |x j| ^ q) ^ (1 / p) by
          simp only [x₀, abs_mul, hsign, one_mul, abs_div,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            abs_of_pos (Real.rpow_pos_of_pos hS _)],
        Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hS.le _) p,
        ← Real.rpow_mul (abs_nonneg _), hpq.symm.sub_one_mul_conj,
        ← Real.rpow_mul hS.le, one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
    have hx₀_norm : simplexNorm (lpSimplexGenerator p) x₀ ≤ 1 := by
      rw [simplexNorm_lp hpq.lt.le, sum_congr rfl fun i _ ↦ hx₀_pow i, ← sum_div,
        div_self hS.ne', Real.one_rpow]
    have hdot : ∑ i, x₀ i * x i = (∑ i, |x i| ^ q) ^ (1 / q) := by
      have hmul : ∀ i, x₀ i * x i = |x i| ^ q / (∑ j, |x j| ^ q) ^ (1 / p) := fun i ↦ by
        have hsign : (if 0 ≤ x i then (1 : ℝ) else -1) * x i = |x i| := by
          split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, not_le.mp, h]
        calc x₀ i * x i = ((if 0 ≤ x i then 1 else -1) * x i) *
              (|x i| ^ (q - 1) / (∑ j, |x j| ^ q) ^ (1 / p)) := by dsimp [x₀]; ring
          _ = (|x i| ^ (q - 1) * |x i|) / (∑ j, |x j| ^ q) ^ (1 / p) := by rw [hsign]; ring
          _ = |x i| ^ q / (∑ j, |x j| ^ q) ^ (1 / p) := by
            congr 1; by_cases hxi : x i = 0
            · simp [hxi, Real.zero_rpow hqm1.ne', Real.zero_rpow hq_pos.ne']
            · rw [← Real.rpow_add_one (abs_pos.mpr hxi).ne', sub_add_cancel]
      rw [sum_congr rfl fun i _ ↦ hmul i, ← sum_div,
        show (∑ i, |x i| ^ q) / (∑ i, |x i| ^ q) ^ (1 / p) =
          (∑ i, |x i| ^ q) ^ (1 - 1 / p) by rw [Real.rpow_sub hS, Real.rpow_one]]
      congr 1; have := (Real.holderConjugate_iff.mp hpq).2; linarith [one_div p, one_div q]
    exact hdot ▸ (hgen.isGreatest_dualSimplexNorm_unitBall x).2 ⟨x₀, hx₀_norm, rfl⟩

/-- Dual generator of `lpSimplexGenerator 1` on `Δ` is `linfSimplexGenerator`. -/
theorem dualSimplexGenerator_lp_one [Nonempty ι] {t : ι → ℝ}
    (ht : t ∈ range fun u : StdSimplex ℝ ι ↦ ⇑u.weights) :
    dualSimplexGenerator (lpSimplexGenerator 1) t = linfSimplexGenerator t := by
  rw [dualSimplexGenerator_eq_dualSimplexNorm_of_nonneg _
      (StdSimplex.mem_range_toFun_comp_weights_iff.mp ht).1,
    dualSimplexNorm_lp_one, simplexNorm_of_mem_simplex _ ht]

/-- Dual generator of `linfSimplexGenerator` on `Δ` is `lpSimplexGenerator 1`. -/
theorem dualSimplexGenerator_linf [Nonempty ι] {t : ι → ℝ}
    (ht : t ∈ range fun u : StdSimplex ℝ ι ↦ ⇑u.weights) :
    dualSimplexGenerator linfSimplexGenerator t = lpSimplexGenerator 1 t := by
  rw [dualSimplexGenerator_eq_dualSimplexNorm_of_nonneg _
      (StdSimplex.mem_range_toFun_comp_weights_iff.mp ht).1,
    dualSimplexNorm_linf, simplexNorm_of_mem_simplex _ ht]

/-- For Hölder conjugate `p, q`, the dual generator of `lpSimplexGenerator p` on `Δ` is
`lpSimplexGenerator q`. -/
theorem dualSimplexGenerator_lp [Nonempty ι] {p q : ℝ} (hpq : p.HolderConjugate q) {t : ι → ℝ}
    (ht : t ∈ range fun u : StdSimplex ℝ ι ↦ ⇑u.weights) :
    dualSimplexGenerator (lpSimplexGenerator p) t = lpSimplexGenerator q t := by
  rw [dualSimplexGenerator_eq_dualSimplexNorm_of_nonneg _
      (StdSimplex.mem_range_toFun_comp_weights_iff.mp ht).1,
    dualSimplexNorm_lp hpq, simplexNorm_of_mem_simplex _ ht]

end LpExamples

/-! ### 6. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2`: `lpSimplexGenerator 2` is a simplex-norm generator. -/
theorem isSimplexNormGenerator_lp_two_fin2 :
    IsSimplexNormGenerator (lpSimplexGenerator (ι := Fin 2) 2) :=
  isSimplexNormGenerator_lp (by norm_num)

/-- Positive symmetry witness on `Fin 2`: `lpSimplexGenerator 2` is permutation-symmetric. -/
theorem isPermSymmetricOnSimplex_lp_two_fin2 :
    IsPermSymmetricOnSimplex (lpSimplexGenerator (ι := Fin 2) 2) :=
  isPermSymmetricOnSimplex_lp 2

/-- Asymmetric witness on `Fin 2`: `t ↦ max (max (t 0) (t 1)) ((1 + t 0) / 2)` is a simplex-norm
generator. -/
theorem isSimplexNormGenerator_asym_fin2 :
    IsSimplexNormGenerator (fun t : Fin 2 → ℝ ↦ max (max (t 0) (t 1)) ((1 + t 0) / 2)) := by
  refine ⟨⟨StdSimplex.convex_range_toFun_comp_weights ℝ (Fin 2), fun x _ y _ a b ha hb _ ↦ ?_⟩,
    (((continuous_apply 0).max (continuous_apply 1)).max
      ((continuous_const.add (continuous_apply 0)).div_const 2)).continuousOn,
    fun i ↦ ?_, fun t ht i hti ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, max_le_iff]
    exact ⟨⟨add_le_add
        (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _)) ha)
        (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _)) hb),
      add_le_add
        (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_left _ _)) ha)
        (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_left _ _)) hb)⟩,
      (show (1 + (a * x 0 + b * y 0)) / 2 = a * ((1 + x 0) / 2) + b * ((1 + y 0) / 2) by
        linarith).trans_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))⟩
  · fin_cases i
    · dsimp only; simp
    · dsimp only; simp; norm_num
  · have hsum : t 0 + t 1 = 1 := by
      simpa [Fin.sum_univ_two] using (StdSimplex.mem_range_toFun_comp_weights_iff.mp ht).2
    fin_cases i
    · have hpos : 0 < 1 - t 0 := sub_pos.mpr hti; have ht1 : t 1 = 1 - t 0 := by linarith
      dsimp only
      simp only [Fin.zero_eta, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), ht1, div_self hpos.ne']
      rw [show max (max (0 : ℝ) 1) ((1 + 0) / 2) = 1 by norm_num, mul_one, ← ht1]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    · have hpos : 0 < 1 - t 1 := sub_pos.mpr hti; have ht0 : t 0 = 1 - t 1 := by linarith
      dsimp only
      simp only [Fin.mk_one, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), ht0, div_self hpos.ne']
      rw [show max (max (1 : ℝ) 0) ((1 + 1) / 2) = 1 by norm_num, mul_one, ← ht0]
      exact le_trans (le_max_left _ _) (le_max_left _ _)

/-- The asymmetric generator on `Fin 2` is not permutation-symmetric on the standard simplex. -/
theorem not_isPermSymmetricOnSimplex_asym_fin2 :
    ¬ IsPermSymmetricOnSimplex
      (fun t : Fin 2 → ℝ ↦ max (max (t 0) (t 1)) ((1 + t 0) / 2)) := fun hsym ↦ by
  let u : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have heq := hsym (Equiv.swap (0 : Fin 2) 1) u
    (StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [u], by simp [Fin.sum_univ_two, u]; norm_num⟩)
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, u,
    Matrix.cons_val_zero, Matrix.cons_val_one] at heq
  norm_num at heq

/-- Negative witness on `Fin 2`: the constant zero function is not a simplex-norm generator. -/
theorem not_isSimplexNormGenerator_zero_fin2 :
    ¬ IsSimplexNormGenerator (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) := fun h ↦ by
  have h1 := h.apply_single_one 0; norm_num at h1

end Witnesses
end TauCeti
