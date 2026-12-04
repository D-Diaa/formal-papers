/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Order.Domain.Kegelspitze
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Finite and Countable Subconvex Sums in Kegelspitzen

Finite subconvex sums `Order.PointedBarycentricAlgebra.finConvexSum` in pointed barycentric
algebras and countable subconvex sums `Order.Kegelspitze.countableConvexSum` in Kegelspitzen:
inductive unfolding lemmas, permutation invariance, linearity under `PointedBarycentricHom` and
`KegelspitzeHom`, evaluation in `Set.Icc (0 : ℝ) 1`, and Scott continuity of `finConvexSum` in
argument tuples. All proofs use standard Lean axioms only.

## Main definitions

* `Order.PointedBarycentricAlgebra.finConvexSum`: recursive finite subconvex combination
  `∑ i, r i · a i` in a pointed barycentric algebra for weights `r : Fin n → Set.Icc (0 : ℝ) 1`
  with `∑ i, (r i : ℝ) ≤ 1`.
* `Order.Kegelspitze.partialConvexSum`: the `n`-th finite partial sum of a countable subconvex
  combination in a Kegelspitze.
* `Order.Kegelspitze.countableConvexSum`: countable subconvex sum `∑' i, r i · a i` in a
  Kegelspitze, defined as the directed supremum of its finite partial sums.

## Main results

* `Order.PointedBarycentricAlgebra.finConvexSum_zero`, `finConvexSum_succ`, `finConvexSum_one`,
  `finConvexSum_two`, `finConvexSum_map`, `finConvexSum_congr`, `finConvexSum_perm`,
  `finConvexSum_unitInterval`: inductive unfolding, functoriality, congruence, permutation
  invariance, and unit-interval evaluation of finite subconvex sums.
* `Order.Kegelspitze.scottContinuous_finConvexSum`: Scott continuity of `finConvexSum` in the
  value tuple.
* `Order.Kegelspitze.partialConvexSum_mono`, `isLUB_countableConvexSum`,
  `partialConvexSum_le_countableConvexSum`, `countableConvexSum_le_iff`,
  `countableConvexSum_unitInterval`: monotonicity of partial sums, least-upper-bound
  characterizations, and unit-interval evaluation of countable subconvex sums.
* `Order.KegelspitzeHom.map_finConvexSum`, `Order.KegelspitzeHom.map_countableConvexSum`:
  preservation of finite and countable subconvex sums by Kegelspitze morphisms.

## References

* [K. Keimel and G. D. Plotkin, *Mixed powerdomains for probability and
  nondeterminism*][keimel_plotkin_2017], Logical Methods in Computer Science 13(1:2) (2017),
  DOI `10.23638/lmcs-13(1:2)2017`, `arXiv:1612.01005`.
* [J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*][goubault_larrecq_2013],
  Cambridge University Press (2013), DOI `10.1017/cbo9781139524438`.
* [S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum, *Handbook of Logic in Computer Science,
  Vol. 3: Semantic Structures*][abramsky_gabbay_maibaum_1994], Oxford: Clarendon Press (1994),
  ISBN `0-19-853762-X`, Zbl `0829.68111`.

## Tags

Kegelspitze, pointed barycentric algebra, subconvex sum, Scott continuity, domain theory
-/

public section

open PaperLib

namespace Order

/-! ### 1. Finite Subconvex Sums in Pointed Barycentric Algebras -/

namespace PointedBarycentricAlgebra

section FinConvexSum

variable {A : Type*} [PointedBarycentricAlgebra A]

/-- Tail subconvex weight `(r i.succ) / (1 - r 0)` lies in `[0, 1]` when `r 0 ≠ 1`. -/
theorem tailWeight_mem {k : ℕ} (r : Fin (k + 1) → Set.Icc (0 : ℝ) 1)
    (hr : ∑ i, (r i : ℝ) ≤ 1) (h1 : (r 0 : ℝ) ≠ 1) (i : Fin k) :
    (r i.succ : ℝ) / (1 - (r 0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < 1 - (r 0 : ℝ) := sub_pos.2 (lt_of_le_of_ne (r 0).2.2 h1)
  have hsum : ∑ j : Fin k, (r j.succ : ℝ) ≤ 1 - (r 0 : ℝ) := by
    rw [Fin.sum_univ_succ] at hr; linarith
  have hle : (r i.succ : ℝ) ≤ ∑ j : Fin k, (r j.succ : ℝ) :=
    Finset.single_le_sum (fun j _ ↦ (r j.succ).2.1) (Finset.mem_univ i)
  exact ⟨div_nonneg (r i.succ).2.1 hpos.le, (div_le_one hpos).2 (hle.trans hsum)⟩

/-- Sum of renormalized tail weights is at most `1`. -/
theorem tailWeight_sum_le {k : ℕ} (r : Fin (k + 1) → Set.Icc (0 : ℝ) 1)
    (hr : ∑ i, (r i : ℝ) ≤ 1) (h1 : (r 0 : ℝ) ≠ 1) :
    ∑ i : Fin k, (r i.succ : ℝ) / (1 - (r 0 : ℝ)) ≤ 1 := by
  have hpos : 0 < 1 - (r 0 : ℝ) := sub_pos.2 (lt_of_le_of_ne (r 0).2.2 h1)
  rw [← Finset.sum_div, div_le_one hpos]
  rw [Fin.sum_univ_succ] at hr; linarith

/-- Finite subconvex combination `∑ i, r i · a i` in a pointed barycentric algebra for weights
`r : Fin n → Set.Icc (0 : ℝ) 1` satisfying `∑ i, (r i : ℝ) ≤ 1`. -/
noncomputable def finConvexSum :
    (n : ℕ) → (r : Fin n → Set.Icc (0 : ℝ) 1) → (∑ i, (r i : ℝ) ≤ 1) → (Fin n → A) → A
  | 0, _, _, _ => ⊥
  | k + 1, r, hr, a =>
    @dite _ ((r 0 : ℝ) = 1) (Classical.propDecidable _) (fun _ ↦ a 0) fun h1 ↦
      BarycentricAlgebra.convComb (r 0) (a 0)
        (finConvexSum k
          (fun i ↦ ⟨(r i.succ : ℝ) / (1 - (r 0 : ℝ)), tailWeight_mem r hr h1 i⟩)
          (tailWeight_sum_le r hr h1)
          (fun i ↦ a i.succ))

/-- Empty finite convex sum equals `⊥`. -/
@[simp, grind =]
theorem finConvexSum_zero (r : Fin 0 → Set.Icc (0 : ℝ) 1) (hr : ∑ i, (r i : ℝ) ≤ 1)
    (a : Fin 0 → A) : finConvexSum 0 r hr a = ⊥ := by rfl

/-- Inductive unfolding of `finConvexSum` at `k + 1`. -/
theorem finConvexSum_succ {k : ℕ} (r : Fin (k + 1) → Set.Icc (0 : ℝ) 1)
    (hr : ∑ i, (r i : ℝ) ≤ 1) (a : Fin (k + 1) → A) :
    finConvexSum (k + 1) r hr a =
      @dite _ ((r 0 : ℝ) = 1) (Classical.propDecidable _) (fun _ ↦ a 0) fun h1 ↦
        BarycentricAlgebra.convComb (r 0) (a 0)
          (finConvexSum k
            (fun i ↦ ⟨(r i.succ : ℝ) / (1 - (r 0 : ℝ)), tailWeight_mem r hr h1 i⟩)
            (tailWeight_sum_le r hr h1)
            (fun i ↦ a i.succ)) := by rfl

/-- Singleton finite convex sum equals `smulUnit (r 0) (a 0)`. -/
@[simp, grind =]
theorem finConvexSum_one (r : Fin 1 → Set.Icc (0 : ℝ) 1) (hr : ∑ i, (r i : ℝ) ≤ 1)
    (a : Fin 1 → A) : finConvexSum 1 r hr a = smulUnit (r 0) (a 0) := by
  classical
  rw [finConvexSum_succ]; split_ifs with h1
  · rw [show r 0 = 1 from Subtype.ext h1, smulUnit_one]
  · rw [finConvexSum_zero, smulUnit_def]

/-- Binary finite convex sum with full weights `r 0 + r 1 = 1` equals `convComb`. -/
theorem finConvexSum_two (r : Fin 2 → Set.Icc (0 : ℝ) 1) (hr : ∑ i, (r i : ℝ) ≤ 1)
    (hfull : (r 0 : ℝ) + (r 1 : ℝ) = 1) (a : Fin 2 → A) :
    finConvexSum 2 r hr a = BarycentricAlgebra.convComb (r 0) (a 0) (a 1) := by
  classical
  rw [finConvexSum_succ]; split_ifs with h1
  · rw [show r 0 = 1 from Subtype.ext h1, BarycentricAlgebra.convComb_one]
  · rw [finConvexSum_one]
    have hw : (⟨(r (0 : Fin 1).succ : ℝ) / (1 - (r 0 : ℝ)),
        tailWeight_mem r hr h1 0⟩ : Set.Icc (0 : ℝ) 1) = 1 := by
      apply Subtype.ext; change (r 1 : ℝ) / (1 - (r 0 : ℝ)) = 1
      rw [div_eq_one_iff_eq (sub_ne_zero.2 (Ne.symm h1))]; linarith
    rw [hw, smulUnit_one]; rfl

/-- Every `PointedBarycentricHom` preserves `finConvexSum`. -/
theorem finConvexSum_map {B : Type*} [PointedBarycentricAlgebra B]
    (f : PointedBarycentricHom A B) :
    ∀ (n : ℕ) (r : Fin n → Set.Icc (0 : ℝ) 1) (hr : ∑ i, (r i : ℝ) ≤ 1) (a : Fin n → A),
      f (finConvexSum n r hr a) = finConvexSum n r hr (fun i ↦ f (a i))
  | 0, _, _, _ => f.map_bot
  | k + 1, r, hr, a => by
    classical
    rw [finConvexSum_succ, finConvexSum_succ]; split_ifs
    · rfl
    · rw [f.map_convComb, finConvexSum_map f k]

/-- Real value of `finConvexSum` on the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
@[simp, norm_cast]
theorem finConvexSum_unitInterval :
    ∀ (n : ℕ) (r : Fin n → Set.Icc (0 : ℝ) 1) (hr : ∑ i, (r i : ℝ) ≤ 1)
      (a : Fin n → Set.Icc (0 : ℝ) 1),
      ((finConvexSum n r hr a : Set.Icc (0 : ℝ) 1) : ℝ) = ∑ i, (r i : ℝ) * (a i : ℝ)
  | 0, _, _, _ => by simp
  | k + 1, r, hr, a => by
    classical
    rw [finConvexSum_succ]; split_ifs with h1
    · rw [Fin.sum_univ_succ, h1, one_mul]
      have htail : ∑ i : Fin k, (r i.succ : ℝ) = 0 := by
        rw [Fin.sum_univ_succ, h1] at hr
        exact le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ (r i.succ).2.1)
      have hzero : ∀ i : Fin k, (r i.succ : ℝ) = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (r j.succ).2.1)).1 htail i (Finset.mem_univ i)
      simp [hzero]
    · have hne : 1 - (r 0 : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      rw [BarycentricAlgebra.convComb_unitInterval, finConvexSum_unitInterval k,
        Fin.sum_univ_succ, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (1 - (r 0 : ℝ)) * ((r i.succ : ℝ) / (1 - (r 0 : ℝ)) * (a i.succ : ℝ)) =
        (r i.succ : ℝ) * (a i.succ : ℝ)
      field_simp [hne]

/-- Congruence of `finConvexSum` with respect to weights and values
(ignoring terms of weight `0`). -/
theorem finConvexSum_congr :
    ∀ {n : ℕ} {r₁ r₂ : Fin n → Set.Icc (0 : ℝ) 1}
      (hr₁ : ∑ i, (r₁ i : ℝ) ≤ 1) (hr₂ : ∑ i, (r₂ i : ℝ) ≤ 1) {a₁ a₂ : Fin n → A},
      (∀ i, r₁ i = r₂ i) → (∀ i, (r₁ i : ℝ) ≠ 0 → a₁ i = a₂ i) →
      finConvexSum n r₁ hr₁ a₁ = finConvexSum n r₂ hr₂ a₂
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k + 1, r₁, r₂, hr₁, hr₂, a₁, a₂, hr, ha => by
    classical
    have hreq : r₁ = r₂ := funext hr
    subst hreq
    rw [finConvexSum_succ, finConvexSum_succ]
    split_ifs with h1
    · exact ha 0 (by rw [h1]; exact one_ne_zero)
    · by_cases h0 : (r₁ 0 : ℝ) = 0
      · have hzero : r₁ 0 = 0 := Subtype.ext h0
        rw (occs := [1, 3]) [hzero]
        rw [BarycentricAlgebra.convComb_zero, BarycentricAlgebra.convComb_zero]
        exact finConvexSum_congr _ _ (fun _ ↦ rfl) fun i hne ↦ ha i.succ (fun h ↦ hne (by simp [h]))
      · rw [ha 0 h0]
        congr 1
        exact finConvexSum_congr _ _ (fun _ ↦ rfl) fun i hne ↦ ha i.succ (fun h ↦ hne (by simp [h]))

/-- Permuting indices preserves the upper bound `≤ 1` on weight sums. -/
theorem sum_comp_perm_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n → Set.Icc (0 : ℝ) 1)
    (hr : ∑ i, (r i : ℝ) ≤ 1) : ∑ i, ((r ∘ σ) i : ℝ) ≤ 1 := by
  simpa [Function.comp] using
    (Fintype.sum_equiv σ _ (fun i ↦ (r i : ℝ)) (fun _ ↦ rfl)).le.trans hr

private lemma finConvexSum_swap01_interior {k : ℕ} (r : Fin (k + 2) → Set.Icc (0 : ℝ) 1)
    (hr : ∑ i, (r i : ℝ) ≤ 1) (a : Fin (k + 2) → A) (h01 : (r 0 : ℝ) ≠ 1)
    (h11 : (r 1 : ℝ) ≠ 1) (hsum_lt : (r 0 : ℝ) + (r 1 : ℝ) < 1) :
    finConvexSum (k + 2) r hr a =
      finConvexSum (k + 2) (r ∘ Equiv.swap 0 1) (sum_comp_perm_le _ r hr)
        (a ∘ Equiv.swap 0 1) := by
  classical
  set σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 1
  have hr' : ∑ i, ((r ∘ σ) i : ℝ) ≤ 1 := sum_comp_perm_le σ r hr
  have hσ0 : σ 0 = 1 := Equiv.swap_apply_left 0 1
  have hσ1 : σ 1 = 0 := Equiv.swap_apply_right 0 1
  have hσs : ∀ i : Fin k, σ i.succ.succ = i.succ.succ := fun i ↦
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have hne0 : 1 - (r 0 : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm h01)
  have hne1 : 1 - (r 1 : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm h11)
  have hsub0 : (1 - (r 0 : ℝ)) - (r 1 : ℝ) ≠ 0 := by linarith
  have hw0 : (r 1 : ℝ) / (1 - (r 0 : ℝ)) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hne0]; linarith
  have hw1 : (r 0 : ℝ) / (1 - (r 1 : ℝ)) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hne1]; linarith
  rw [finConvexSum_succ, finConvexSum_succ]
  split_ifs with h01' h11' h11'
  · exact absurd h01' h01
  · exact absurd h01' h01
  · exact absurd (by simpa [hσ0] using h11') h11
  · rw [finConvexSum_succ, finConvexSum_succ]
    split_ifs with hw0' hw1' hw1'
    · exact absurd (by simpa [Fin.succ_zero_eq_one] using hw0') hw0
    · exact absurd (by simpa [Fin.succ_zero_eq_one] using hw0') hw0
    · exact absurd (by simpa [Function.comp_apply, hσ0, hσ1, Fin.succ_zero_eq_one] using hw1') hw1
    · simp only [Function.comp_apply, hσ0, hσ1, Fin.succ_zero_eq_one]
      set w0 : Set.Icc (0 : ℝ) 1 := ⟨(r 1 : ℝ) / (1 - (r 0 : ℝ)), tailWeight_mem r hr h01 0⟩
      set w1 : Set.Icc (0 : ℝ) 1 :=
        ⟨(r 0 : ℝ) / (1 - (r 1 : ℝ)), tailWeight_mem (r ∘ σ) hr' (by simpa [hσ0] using h11) 0⟩
      have hmul0 : (w0 : ℝ) * (1 - (r 0 : ℝ)) = (r 1 : ℝ) := by
        change ((r 1 : ℝ) / (1 - (r 0 : ℝ))) * (1 - (r 0 : ℝ)) = (r 1 : ℝ)
        field_simp [hne0]
      have hprod_lt0 : (w0 : ℝ) * ((unitInterval.symm (r 0) : Set.Icc (0 : ℝ) 1) : ℝ) < 1 := by
        simp only [unitInterval.coe_symm_eq, hmul0]; exact lt_of_le_of_ne (r 1).2.2 h11
      set q0 : Set.Icc (0 : ℝ) 1 :=
        ⟨((unitInterval.symm (r 0) : ℝ) - (w0 : ℝ) * (unitInterval.symm (r 0) : ℝ)) /
            (1 - (w0 : ℝ) * (unitInterval.symm (r 0) : ℝ)),
          ⟨div_nonneg (by nlinarith [(unitInterval.symm (r 0)).2.1, w0.2.2])
              (sub_pos.2 hprod_lt0).le,
            (div_le_one (sub_pos.2 hprod_lt0)).2 (by linarith [(unitInterval.symm (r 0)).2.2])⟩⟩
      have hq0_symm : unitInterval.symm q0 = w1 := by
        apply Subtype.ext
        simp only [unitInterval.coe_symm_eq, q0, hmul0]
        rw [one_sub_div hne1]
        change (((1 - (r 1 : ℝ)) - ((1 - (r 0 : ℝ)) - (r 1 : ℝ))) / (1 - (r 1 : ℝ))) =
          (r 0 : ℝ) / (1 - (r 1 : ℝ))
        ring
      rw [BarycentricAlgebra.convComb_symm (r 0), BarycentricAlgebra.convComb_assoc _ _ hprod_lt0]
      have hw_eq0 : w0 * unitInterval.symm (r 0) = r 1 :=
        Subtype.ext (by simpa [unitInterval.coe_symm_eq] using hmul0)
      rw [hw_eq0, BarycentricAlgebra.convComb_symm q0, hq0_symm]
      congr 1; congr 1
      refine finConvexSum_congr _ _ (fun i ↦ ?_) (fun i _ ↦ by rw [hσs i])
      apply Subtype.ext; dsimp only; rw [hσs i]
      have hd0 : 1 - (r 1 : ℝ) / (1 - (r 0 : ℝ)) =
          (1 - (r 0 : ℝ) - (r 1 : ℝ)) / (1 - (r 0 : ℝ)) := by field_simp [hne0]
      have hd1 : 1 - (r 0 : ℝ) / (1 - (r 1 : ℝ)) =
          (1 - (r 0 : ℝ) - (r 1 : ℝ)) / (1 - (r 1 : ℝ)) := by field_simp [hne1]; ring
      rw [hd0, hd1]; field_simp [hne0, hne1, hsub0]

/-- Swapping `0` and `1` leaves `finConvexSum (k + 2)` unchanged. -/
private lemma finConvexSum_swap01 :
    ∀ {k : ℕ} (r : Fin (k + 2) → Set.Icc (0 : ℝ) 1) (hr : ∑ i, (r i : ℝ) ≤ 1)
      (a : Fin (k + 2) → A),
      finConvexSum (k + 2) r hr a =
        finConvexSum (k + 2) (r ∘ Equiv.swap 0 1) (sum_comp_perm_le _ r hr)
          (a ∘ Equiv.swap 0 1) := by
  intro k r hr a
  classical
  set σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 1
  have hσ0 : σ 0 = 1 := Equiv.swap_apply_left 0 1
  have hσ1 : σ 1 = 0 := Equiv.swap_apply_right 0 1
  have hsum_le : (r 0 : ℝ) + (r 1 : ℝ) ≤ 1 := by
    have h01 : (r 0 : ℝ) + (r 1 : ℝ) ≤ ∑ i : Fin (k + 2), (r i : ℝ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
      have hnn : 0 ≤ ∑ i : Fin k, (r i.succ.succ : ℝ) := Finset.sum_nonneg fun i _ ↦ (r _).2.1
      linarith
    exact h01.trans hr
  -- Step 1: Handle the boundary cases `r 0 = 1` and `r 1 = 1`.
  by_cases h01 : (r 0 : ℝ) = 1
  · have h1z : (r 1 : ℝ) = 0 := le_antisymm (by linarith) (r 1).2.1
    have h1n : (r 1 : ℝ) ≠ 1 := by linarith
    rw [finConvexSum_succ, finConvexSum_succ]
    simp only [h01, dite_true, Function.comp_apply, hσ0, h1n, dite_false]
    rw [finConvexSum_succ]
    simp only [Fin.succ_zero_eq_one, hσ1, h01, h1z, sub_zero, div_one, dite_true]
    change a 0 = BarycentricAlgebra.convComb (r 1) (a 1) (a 0)
    rw [show r 1 = 0 from Subtype.ext h1z, BarycentricAlgebra.convComb_zero]
  · by_cases h11 : (r 1 : ℝ) = 1
    · have h0z : (r 0 : ℝ) = 0 := le_antisymm (by linarith) (r 0).2.1
      rw [finConvexSum_succ, finConvexSum_succ]
      simp only [h01, dite_false, Function.comp_apply, hσ0, h11, dite_true]
      rw [finConvexSum_succ]
      simp only [Fin.succ_zero_eq_one, h11, h0z, sub_zero, div_one, dite_true]
      rw [show r 0 = 0 from Subtype.ext h0z, BarycentricAlgebra.convComb_zero]
    · -- Step 2: Dispatch `r 0 + r 1 = 1` versus the interior case `r 0 + r 1 < 1`.
      by_cases hsum_eq : (r 0 : ℝ) + (r 1 : ℝ) = 1
      · have hne0 : 1 - (r 0 : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm h01)
        have hne1 : 1 - (r 1 : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm h11)
        have hw0 : (r 1 : ℝ) / (1 - (r 0 : ℝ)) = 1 := (div_eq_one_iff_eq hne0).2 (by linarith)
        have hw1 : (r 0 : ℝ) / (1 - (r 1 : ℝ)) = 1 := (div_eq_one_iff_eq hne1).2 (by linarith)
        rw [finConvexSum_succ, finConvexSum_succ]
        split_ifs with h01' h11' h11'
        · exact absurd h01' h01
        · exact absurd h01' h01
        · exact absurd (by simpa [hσ0] using h11') h11
        · rw [finConvexSum_succ, finConvexSum_succ]
          split_ifs with hw0' hw1' hw1'
          · simp only [Function.comp_apply, hσ0]
            rw [BarycentricAlgebra.convComb_symm]
            congr 1; apply Subtype.ext; simp [unitInterval.symm]; linarith
          · exact absurd (by simpa [Function.comp_apply, hσ0, hσ1, Fin.succ_zero_eq_one] using hw1)
              hw1'
          · exact absurd (by simpa [Fin.succ_zero_eq_one] using hw0) hw0'
          · exact absurd (by simpa [Fin.succ_zero_eq_one] using hw0) hw0'
      · exact finConvexSum_swap01_interior r hr a h01 h11 (lt_of_le_of_ne hsum_le hsum_eq)

private def liftPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (τ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (τ.symm i).succ)
  left_inv := Fin.cases rfl (fun i ↦ by simp)
  right_inv := Fin.cases rfl (fun i ↦ by simp)

private lemma liftPerm_zero {k : ℕ} (τ : Equiv.Perm (Fin k)) : liftPerm τ 0 = 0 := rfl

private lemma liftPerm_succ {k : ℕ} (τ : Equiv.Perm (Fin k)) (i : Fin k) :
    liftPerm τ i.succ = (τ i).succ := rfl

private lemma finConvexSum_perm_succ_of_ind {k : ℕ}
    (ih : ∀ (τ : Equiv.Perm (Fin k)) (r' : Fin k → Set.Icc (0 : ℝ) 1)
      (hr' : ∑ i, (r' i : ℝ) ≤ 1) (a' : Fin k → A),
      finConvexSum k (r' ∘ τ) (sum_comp_perm_le τ r' hr') (a' ∘ τ) = finConvexSum k r' hr' a')
    (τ : Equiv.Perm (Fin k)) (r : Fin (k + 1) → Set.Icc (0 : ℝ) 1) (hr : ∑ i, (r i : ℝ) ≤ 1)
    (a : Fin (k + 1) → A) :
    finConvexSum (k + 1) (r ∘ liftPerm τ) (sum_comp_perm_le _ r hr) (a ∘ liftPerm τ) =
      finConvexSum (k + 1) r hr a := by
  classical
  rw [finConvexSum_succ, finConvexSum_succ]
  split_ifs with h1' h1 h1
  · rfl
  · exact absurd h1' h1
  · exact absurd h1 h1'
  · refine congrArg (BarycentricAlgebra.convComb (r 0) (a 0)) ?_
    have htail_r : (fun i : Fin k ↦ (⟨((r ∘ liftPerm τ) i.succ : ℝ) /
        (1 - ((r ∘ liftPerm τ) 0 : ℝ)),
        tailWeight_mem (r ∘ liftPerm τ) (sum_comp_perm_le (liftPerm τ) r hr) h1' i⟩ :
          Set.Icc (0 : ℝ) 1)) =
        (fun i ↦ ⟨(r i.succ : ℝ) / (1 - (r 0 : ℝ)), tailWeight_mem r hr h1 i⟩) ∘ τ := by
      funext i; apply Subtype.ext; simp [liftPerm_succ τ i, liftPerm_zero]
    have htail_a : (fun i : Fin k ↦ (a ∘ liftPerm τ) i.succ) =
        (fun i : Fin k ↦ a i.succ) ∘ τ := by
      funext i; simp [liftPerm_succ τ i]
    rw [finConvexSum_congr _ (sum_comp_perm_le τ _ (tailWeight_sum_le r hr h1))
      (fun i ↦ congrFun htail_r i) (fun i _ ↦ congrFun htail_a i)]
    exact ih τ _ (tailWeight_sum_le r hr h1) _

private lemma swap_zero_succ_conj {k : ℕ} (j : Fin (k + 1)) (hj : j ≠ 0) :
    Equiv.swap (0 : Fin (k + 2)) j.succ =
      liftPerm (Equiv.swap 0 j) * Equiv.swap 0 1 * liftPerm (Equiv.swap 0 j) := by
  ext t; apply congrArg Fin.val; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨i, rfl⟩
  · change (Equiv.swap (0 : Fin (k + 2)) j.succ 0 : Fin (k + 2)) =
        liftPerm (Equiv.swap 0 j) (Equiv.swap 0 1 (liftPerm (Equiv.swap 0 j) 0))
    rw [Equiv.swap_apply_left, liftPerm_zero, Equiv.swap_apply_left, ← Fin.succ_zero_eq_one,
      liftPerm_succ, Equiv.swap_apply_left]
  · change (Equiv.swap (0 : Fin (k + 2)) j.succ i.succ : Fin (k + 2)) =
        liftPerm (Equiv.swap 0 j) (Equiv.swap 0 1 (liftPerm (Equiv.swap 0 j) i.succ))
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [liftPerm_succ, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.ne.mpr hj.symm),
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
          (by rw [← Fin.succ_zero_eq_one]; exact Fin.succ_inj.ne.mpr hj),
        liftPerm_succ, Equiv.swap_apply_right]
    · rcases eq_or_ne i j with rfl | hij
      · rw [Equiv.swap_apply_right, liftPerm_succ, Equiv.swap_apply_right, ← Fin.succ_zero_eq_one,
          Equiv.swap_apply_right, liftPerm_zero]
      · have hne : Equiv.swap 0 j i ≠ 0 := by
          rw [Equiv.swap_apply_of_ne_of_ne hi0 hij]; exact hi0
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) (Fin.succ_inj.ne.mpr hij),
          liftPerm_succ, Equiv.swap_apply_of_ne_of_ne hi0 hij,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (by rw [← Fin.succ_zero_eq_one]; exact Fin.succ_inj.ne.mpr hi0),
          liftPerm_succ, Equiv.swap_apply_of_ne_of_ne hi0 hij]

private lemma swap_succ_succ_eq_liftPerm {k : ℕ} (i j : Fin (k + 1)) :
    Equiv.swap i.succ j.succ = liftPerm (Equiv.swap i j) := by
  ext z; apply congrArg Fin.val; rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨t, rfl⟩
  · rw [liftPerm_zero, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm
      (Fin.succ_ne_zero j).symm]
  · rw [liftPerm_succ]
    rcases eq_or_ne t i with rfl | hti
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · rcases eq_or_ne t j with rfl | htj
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.ne.mpr hti) (Fin.succ_inj.ne.mpr htj),
          Equiv.swap_apply_of_ne_of_ne hti htj]

private lemma finConvexSum_swap_head_of_ind {k : ℕ}
    (ih : ∀ (τ : Equiv.Perm (Fin (k + 1))) (r' : Fin (k + 1) → Set.Icc (0 : ℝ) 1)
      (hr' : ∑ i, (r' i : ℝ) ≤ 1) (a' : Fin (k + 1) → A),
      finConvexSum (k + 1) (r' ∘ τ) (sum_comp_perm_le τ r' hr') (a' ∘ τ) =
        finConvexSum (k + 1) r' hr' a')
    (j : Fin (k + 1)) (r₀ : Fin (k + 2) → Set.Icc (0 : ℝ) 1)
    (hr₀ : ∑ i, (r₀ i : ℝ) ≤ 1) (a₀ : Fin (k + 2) → A) :
    finConvexSum (k + 2) (r₀ ∘ Equiv.swap 0 j.succ) (sum_comp_perm_le _ r₀ hr₀)
      (a₀ ∘ Equiv.swap 0 j.succ) = finConvexSum (k + 2) r₀ hr₀ a₀ := by
  by_cases hj : j = 0
  · subst hj; exact (finConvexSum_swap01 r₀ hr₀ a₀).symm
  · set τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j
    set π : Equiv.Perm (Fin (k + 2)) := liftPerm τ
    have hconj : Equiv.swap (0 : Fin (k + 2)) j.succ = π * Equiv.swap 0 1 * π :=
      swap_zero_succ_conj j hj
    have hr1 : ∑ i, ((r₀ ∘ π) i : ℝ) ≤ 1 := sum_comp_perm_le π r₀ hr₀
    have hr2 : ∑ i, (((r₀ ∘ π) ∘ Equiv.swap 0 1) i : ℝ) ≤ 1 := sum_comp_perm_le _ _ hr1
    have hstep1 : finConvexSum (k + 2) (r₀ ∘ ⇑(Equiv.swap (0 : Fin (k + 2)) j.succ))
          (sum_comp_perm_le _ r₀ hr₀) (a₀ ∘ ⇑(Equiv.swap (0 : Fin (k + 2)) j.succ)) =
        finConvexSum (k + 2) (((r₀ ∘ π) ∘ Equiv.swap 0 1) ∘ π)
          (sum_comp_perm_le π _ hr2) (((a₀ ∘ π) ∘ Equiv.swap 0 1) ∘ π) := by
      refine finConvexSum_congr _ _ (fun z ↦ ?_) (fun z _ ↦ ?_)
      · simp [hconj]
      · simp [hconj]
    have hstep2 :
        finConvexSum (k + 2) (((r₀ ∘ π) ∘ Equiv.swap 0 1) ∘ π) (sum_comp_perm_le π _ hr2)
          (((a₀ ∘ π) ∘ Equiv.swap 0 1) ∘ π) =
        finConvexSum (k + 2) ((r₀ ∘ π) ∘ Equiv.swap 0 1) hr2 ((a₀ ∘ π) ∘ Equiv.swap 0 1) :=
      finConvexSum_perm_succ_of_ind ih τ ((r₀ ∘ π) ∘ Equiv.swap 0 1) hr2
        ((a₀ ∘ π) ∘ Equiv.swap 0 1)
    rw [hstep1, hstep2, (finConvexSum_swap01 _ hr1 _).symm,
      finConvexSum_perm_succ_of_ind ih τ r₀ hr₀ a₀]

private lemma finConvexSum_swap_of_ind {k : ℕ}
    (ih : ∀ (τ : Equiv.Perm (Fin (k + 1))) (r' : Fin (k + 1) → Set.Icc (0 : ℝ) 1)
      (hr' : ∑ i, (r' i : ℝ) ≤ 1) (a' : Fin (k + 1) → A),
      finConvexSum (k + 1) (r' ∘ τ) (sum_comp_perm_le τ r' hr') (a' ∘ τ) =
        finConvexSum (k + 1) r' hr' a')
    (x y : Fin (k + 2)) (r₀ : Fin (k + 2) → Set.Icc (0 : ℝ) 1)
    (hr₀ : ∑ i, (r₀ i : ℝ) ≤ 1) (a₀ : Fin (k + 2) → A) :
    finConvexSum (k + 2) (r₀ ∘ Equiv.swap x y) (sum_comp_perm_le _ r₀ hr₀)
      (a₀ ∘ Equiv.swap x y) = finConvexSum (k + 2) r₀ hr₀ a₀ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨j, rfl⟩
      · exact absurd rfl hxy
      · exact finConvexSum_swap_head_of_ind ih j r₀ hr₀ a₀
    · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨j, rfl⟩
      · rw [finConvexSum_congr _ (sum_comp_perm_le (Equiv.swap 0 i.succ) r₀ hr₀)
          (fun z ↦ by simp only [Function.comp_apply]; rw [Equiv.swap_comm])
          (fun z _ ↦ by simp only [Function.comp_apply]; rw [Equiv.swap_comm])]
        exact finConvexSum_swap_head_of_ind ih i r₀ hr₀ a₀
      · have heq := swap_succ_succ_eq_liftPerm i j
        have heq_sum : finConvexSum (k + 2) (r₀ ∘ ⇑(Equiv.swap i.succ j.succ))
              (sum_comp_perm_le _ r₀ hr₀) (a₀ ∘ ⇑(Equiv.swap i.succ j.succ)) =
            finConvexSum (k + 2) (r₀ ∘ ⇑(liftPerm (Equiv.swap i j)))
              (sum_comp_perm_le (liftPerm (Equiv.swap i j)) r₀ hr₀)
              (a₀ ∘ ⇑(liftPerm (Equiv.swap i j))) :=
          finConvexSum_congr _ _ (fun z ↦ by dsimp; rw [heq]) (fun z _ ↦ by dsimp; rw [heq])
        rw [heq_sum]
        exact finConvexSum_perm_succ_of_ind ih (Equiv.swap i j) r₀ hr₀ a₀

/-- Permutation invariance of finite subconvex sums. -/
theorem finConvexSum_perm :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n → Set.Icc (0 : ℝ) 1)
      (hr : ∑ i, (r i : ℝ) ≤ 1) (a : Fin n → A),
      finConvexSum n (r ∘ σ) (sum_comp_perm_le σ r hr) (a ∘ σ) = finConvexSum n r hr a
  | 0, _, _, _, _ => rfl
  | 1, σ, r, hr, a => by
    rw [Subsingleton.elim σ 1]; rfl
  | k + 2, σ, r, hr, a => by
    refine Equiv.Perm.swap_induction_on σ (fun r₀ hr₀ a₀ ↦ by simp)
      (fun {σ₀ x y} _ hstep r₀ hr₀ a₀ ↦ ?_) r hr a
    have hmul : finConvexSum (k + 2) (r₀ ∘ ⇑(Equiv.swap x y * σ₀))
          (sum_comp_perm_le (Equiv.swap x y * σ₀) r₀ hr₀)
          (a₀ ∘ ⇑(Equiv.swap x y * σ₀)) =
        finConvexSum (k + 2) ((r₀ ∘ Equiv.swap x y) ∘ σ₀)
          (sum_comp_perm_le σ₀ (r₀ ∘ Equiv.swap x y) (sum_comp_perm_le _ r₀ hr₀))
          ((a₀ ∘ Equiv.swap x y) ∘ σ₀) :=
      finConvexSum_congr _ _ (fun z ↦ by simp) (fun z _ ↦ by simp)
    rw [hmul, hstep (r₀ ∘ Equiv.swap x y) (sum_comp_perm_le _ r₀ hr₀) (a₀ ∘ Equiv.swap x y)]
    exact finConvexSum_swap_of_ind (finConvexSum_perm (k + 1)) x y r₀ hr₀ a₀

end FinConvexSum

end PointedBarycentricAlgebra

/-! ### 2. Scott Continuity of Finite Subconvex Sums and Countable Subconvex Sums -/

namespace Kegelspitze

section ScottAndCountable

variable {K : Type*} [Kegelspitze K]

/-- Finite subconvex combinations in a Kegelspitze are Scott-continuous in the value tuple. -/
theorem scottContinuous_finConvexSum :
    ∀ (n : ℕ) (r : Fin n → Set.Icc (0 : ℝ) 1) (hr : ∑ i, (r i : ℝ) ≤ 1),
      ScottContinuous (fun a : Fin n → K ↦ PointedBarycentricAlgebra.finConvexSum n r hr a)
  | 0, r, hr => fun D hne _ x _ ↦ by
    have himg : (fun a : Fin 0 → K ↦ PointedBarycentricAlgebra.finConvexSum 0 r hr a) '' D =
        {(⊥ : K)} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff,
        PointedBarycentricAlgebra.finConvexSum_zero]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨d, hd⟩ := hne; ⟨d, hd, h.symm⟩⟩
    dsimp only; rw [himg, PointedBarycentricAlgebra.finConvexSum_zero r hr x]; exact isLUB_singleton
  | k + 1, r, hr => by
    classical
    by_cases h1 : (r 0 : ℝ) = 1
    · have hfun : (fun a : Fin (k + 1) → K ↦
          PointedBarycentricAlgebra.finConvexSum (k + 1) r hr a) = fun a ↦ a 0 := by
        funext a; rw [PointedBarycentricAlgebra.finConvexSum_succ]; simp [h1]
      rw [hfun]
      intro D _ _ u hu; exact isLUB_pi.1 hu 0
    · have hfun : (fun a : Fin (k + 1) → K ↦
          PointedBarycentricAlgebra.finConvexSum (k + 1) r hr a) =
          (fun p : K × K ↦ BarycentricAlgebra.convComb (r 0) p.1 p.2) ∘
            (fun a : Fin (k + 1) → K ↦ (a 0, PointedBarycentricAlgebra.finConvexSum k
              (fun i ↦ ⟨(r i.succ : ℝ) / (1 - (r 0 : ℝ)),
                PointedBarycentricAlgebra.tailWeight_mem r hr h1 i⟩)
              (PointedBarycentricAlgebra.tailWeight_sum_le r hr h1) (fun i ↦ a i.succ))) := by
        funext a; rw [PointedBarycentricAlgebra.finConvexSum_succ]; simp [h1]
      rw [hfun]
      have hsc0 : ScottContinuous (fun a : Fin (k + 1) → K ↦ a 0) :=
        fun D _ _ u hu ↦ isLUB_pi.1 hu 0
      have hsc_tail : ScottContinuous (fun a : Fin (k + 1) → K ↦ fun i : Fin k ↦ a i.succ) :=
        fun D hne hdir u hu ↦ isLUB_pi.2 fun i ↦ by
          have himg :
              Function.eval i '' ((fun a : Fin (k + 1) → K ↦ fun j : Fin k ↦ a j.succ) '' D) =
                Function.eval i.succ '' D := by
            ext y; simp [Set.mem_image]
          rw [himg]; exact isLUB_pi.1 hu i.succ
      exact (hsc0.prodMk (hsc_tail.comp (scottContinuous_finConvexSum k _ _))).comp
        (Kegelspitze.scottContinuous_convComb (r 0))

/-- Any finite partial sum of a countable subconvex weight sequence is at most `1`. -/
theorem partialSum_le_one (r : ℕ → Set.Icc (0 : ℝ) 1)
    (hr : Summable (fun i ↦ (r i : ℝ))) (hsum : ∑' i, (r i : ℝ) ≤ 1) (n : ℕ) :
    ∑ i : Fin n, (r i : ℝ) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (r i : ℝ)) n]
  exact (hr.sum_le_tsum (Finset.range n) (fun i _ ↦ (r i).2.1)).trans hsum

private lemma finConvexSum_le_extend :
    ∀ (n : ℕ) (r₁ : Fin n → Set.Icc (0 : ℝ) 1) (hr₁ : ∑ i, (r₁ i : ℝ) ≤ 1)
      (a₁ : Fin n → K) (r₂ : Fin (n + 1) → Set.Icc (0 : ℝ) 1) (hr₂ : ∑ i, (r₂ i : ℝ) ≤ 1)
      (a₂ : Fin (n + 1) → K),
      (∀ i : Fin n, r₂ i.castSucc = r₁ i) →
      (∀ i : Fin n, a₂ i.castSucc = a₁ i) →
      PointedBarycentricAlgebra.finConvexSum n r₁ hr₁ a₁ ≤
        PointedBarycentricAlgebra.finConvexSum (n + 1) r₂ hr₂ a₂
  | 0, _, _, _, _, _, _, _, _ => bot_le _
  | k + 1, r₁, hr₁, a₁, r₂, hr₂, a₂, hr_eq, ha_eq => by
    classical
    rw [PointedBarycentricAlgebra.finConvexSum_succ, PointedBarycentricAlgebra.finConvexSum_succ]
    have h0r : r₂ 0 = r₁ 0 := hr_eq 0
    have h0a : a₂ 0 = a₁ 0 := ha_eq 0
    split_ifs with h1 h1' h1'
    · rw [h0a]
    · exact absurd (h0r ▸ h1) h1'
    · exact absurd (h0r ▸ h1') h1
    · have ih := finConvexSum_le_extend k
        (fun i ↦ ⟨(r₁ i.succ : ℝ) / (1 - (r₁ 0 : ℝ)),
          PointedBarycentricAlgebra.tailWeight_mem r₁ hr₁ h1 i⟩)
        (PointedBarycentricAlgebra.tailWeight_sum_le r₁ hr₁ h1) (fun i ↦ a₁ i.succ)
        (fun i ↦ ⟨(r₂ i.succ : ℝ) / (1 - (r₂ 0 : ℝ)),
          PointedBarycentricAlgebra.tailWeight_mem r₂ hr₂ h1' i⟩)
        (PointedBarycentricAlgebra.tailWeight_sum_le r₂ hr₂ h1') (fun i ↦ a₂ i.succ)
        (fun i ↦ by
          apply Subtype.ext
          change (r₂ i.castSucc.succ : ℝ) / (1 - (r₂ 0 : ℝ)) = (r₁ i.succ : ℝ) / (1 - (r₁ 0 : ℝ))
          rw [h0r, Fin.succ_castSucc, hr_eq i.succ])
        (fun i ↦ by rw [Fin.succ_castSucc, ha_eq i.succ])
      refine (convComb_mono (r₁ 0) le_rfl ih).trans_eq ?_
      rw [← h0r, ← h0a]

/-- The `n`-th finite partial sum of a countable subconvex combination in a Kegelspitze. -/
noncomputable def partialConvexSum (r : ℕ → Set.Icc (0 : ℝ) 1)
    (hr : Summable (fun i ↦ (r i : ℝ))) (hsum : ∑' i, (r i : ℝ) ≤ 1)
    (a : ℕ → K) (n : ℕ) : K :=
  PointedBarycentricAlgebra.finConvexSum n (fun i : Fin n ↦ r i)
    (partialSum_le_one r hr hsum n) (fun i : Fin n ↦ a i)

/-- Definitional unfolding of `Kegelspitze.partialConvexSum`. -/
theorem partialConvexSum_def (r : ℕ → Set.Icc (0 : ℝ) 1)
    (hr : Summable (fun i ↦ (r i : ℝ))) (hsum : ∑' i, (r i : ℝ) ≤ 1)
    (a : ℕ → K) (n : ℕ) :
    partialConvexSum r hr hsum a n =
      PointedBarycentricAlgebra.finConvexSum n (fun i : Fin n ↦ r i)
        (partialSum_le_one r hr hsum n) (fun i : Fin n ↦ a i) := by rfl

/-- The finite partial sums `partialConvexSum r hr hsum a` form an increasing ω-chain. -/
theorem partialConvexSum_mono (r : ℕ → Set.Icc (0 : ℝ) 1)
    (hr : Summable (fun i ↦ (r i : ℝ))) (hsum : ∑' i, (r i : ℝ) ≤ 1) (a : ℕ → K) :
    Monotone (partialConvexSum r hr hsum a) :=
  monotone_nat_of_le_succ fun n ↦
    finConvexSum_le_extend n _ _ _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Countable subconvex sum `∑' i, r i · a i` in a Kegelspitze as the directed supremum of its
finite partial sums. -/
noncomputable def countableConvexSum (r : ℕ → Set.Icc (0 : ℝ) 1)
    (hr : Summable (fun i ↦ (r i : ℝ))) (hsum : ∑' i, (r i : ℝ) ≤ 1) (a : ℕ → K) : K :=
  Order.directedSup (Set.range (partialConvexSum r hr hsum a))
    (Set.range_nonempty _)
    (directedOn_range.2 (partialConvexSum_mono r hr hsum a).directed_le)

/-- Definitional unfolding of `Kegelspitze.countableConvexSum`. -/
theorem countableConvexSum_def (r : ℕ → Set.Icc (0 : ℝ) 1)
    (hr : Summable (fun i ↦ (r i : ℝ))) (hsum : ∑' i, (r i : ℝ) ≤ 1) (a : ℕ → K) :
    countableConvexSum r hr hsum a =
      Order.directedSup (Set.range (partialConvexSum r hr hsum a))
        (Set.range_nonempty _)
        (directedOn_range.2 (partialConvexSum_mono r hr hsum a).directed_le) := by rfl

/-- `countableConvexSum r hr hsum a` is the least upper bound of its finite partial sums. -/
theorem isLUB_countableConvexSum (r : ℕ → Set.Icc (0 : ℝ) 1)
    (hr : Summable (fun i ↦ (r i : ℝ))) (hsum : ∑' i, (r i : ℝ) ≤ 1) (a : ℕ → K) :
    IsLUB (Set.range (partialConvexSum r hr hsum a)) (countableConvexSum r hr hsum a) :=
  Order.isLUB_directedSup _ _

/-- Every finite partial sum is bounded above by the countable convex sum. -/
theorem partialConvexSum_le_countableConvexSum (r : ℕ → Set.Icc (0 : ℝ) 1)
    (hr : Summable (fun i ↦ (r i : ℝ))) (hsum : ∑' i, (r i : ℝ) ≤ 1) (a : ℕ → K) (n : ℕ) :
    partialConvexSum r hr hsum a n ≤ countableConvexSum r hr hsum a :=
  (isLUB_countableConvexSum r hr hsum a).1 ⟨n, rfl⟩

/-- Upper-bound characterization of `countableConvexSum`. -/
theorem countableConvexSum_le_iff {r : ℕ → Set.Icc (0 : ℝ) 1}
    {hr : Summable (fun i ↦ (r i : ℝ))} {hsum : ∑' i, (r i : ℝ) ≤ 1} {a : ℕ → K} {u : K} :
    countableConvexSum r hr hsum a ≤ u ↔ ∀ n, partialConvexSum r hr hsum a n ≤ u :=
  ⟨fun h n ↦ (partialConvexSum_le_countableConvexSum r hr hsum a n).trans h,
   fun h ↦ (isLUB_countableConvexSum r hr hsum a).2 (by rintro _ ⟨n, rfl⟩; exact h n)⟩

/-- Real value of `countableConvexSum` on the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
@[simp, norm_cast]
theorem countableConvexSum_unitInterval (r : ℕ → Set.Icc (0 : ℝ) 1)
    (hr : Summable (fun i ↦ (r i : ℝ))) (hsum : ∑' i, (r i : ℝ) ≤ 1)
    (a : ℕ → Set.Icc (0 : ℝ) 1) :
    ((countableConvexSum r hr hsum a : Set.Icc (0 : ℝ) 1) : ℝ) = ∑' i, (r i : ℝ) * (a i : ℝ) := by
  have hsum_ra : Summable (fun i ↦ (r i : ℝ) * (a i : ℝ)) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (r i).2.1 (a i).2.1)
      (fun i ↦ mul_le_of_le_one_right (r i).2.1 (a i).2.2) hr
  let s : Set.Icc (0 : ℝ) 1 := ⟨∑' i, (r i : ℝ) * (a i : ℝ),
    ⟨tsum_nonneg fun i ↦ mul_nonneg (r i).2.1 (a i).2.1,
     (hsum_ra.tsum_le_tsum (fun i ↦ mul_le_of_le_one_right (r i).2.1 (a i).2.2) hr).trans hsum⟩⟩
  have hpart : ∀ n, ((partialConvexSum r hr hsum a n : Set.Icc (0 : ℝ) 1) : ℝ) =
      ∑ i ∈ Finset.range n, (r i : ℝ) * (a i : ℝ) := fun n ↦ by
    rw [partialConvexSum_def, PointedBarycentricAlgebra.finConvexSum_unitInterval,
      Fin.sum_univ_eq_sum_range (fun i ↦ (r i : ℝ) * (a i : ℝ)) n]
  have hLUB : IsLUB (Set.range (partialConvexSum r hr hsum a)) s :=
    ⟨by rintro _ ⟨n, rfl⟩
        refine Subtype.coe_le_coe.1 ?_
        rw [hpart n]
        exact hsum_ra.sum_le_tsum (Finset.range n) (fun i _ ↦ mul_nonneg (r i).2.1 (a i).2.1),
     fun b hb ↦ Subtype.coe_le_coe.1 <|
        le_of_tendsto hsum_ra.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun n ↦ by
          rw [← hpart n]; exact Subtype.coe_le_coe.2 (hb ⟨n, rfl⟩))⟩
  exact congrArg Subtype.val ((isLUB_countableConvexSum r hr hsum a).unique hLUB)

end ScottAndCountable

end Kegelspitze

/-! ### 3. Preservation by Kegelspitze Morphisms -/

namespace KegelspitzeHom

variable {K L : Type*} [Kegelspitze K] [Kegelspitze L]

/-- Every `KegelspitzeHom` preserves finite subconvex sums. -/
theorem map_finConvexSum (f : KegelspitzeHom K L) (n : ℕ) (r : Fin n → Set.Icc (0 : ℝ) 1)
    (hr : ∑ i, (r i : ℝ) ≤ 1) (a : Fin n → K) :
    f (PointedBarycentricAlgebra.finConvexSum n r hr a) =
      PointedBarycentricAlgebra.finConvexSum n r hr (fun i ↦ f (a i)) :=
  PointedBarycentricAlgebra.finConvexSum_map f.toPointedBarycentricHom n r hr a

/-- Every `KegelspitzeHom` preserves countable subconvex sums. -/
theorem map_countableConvexSum (f : KegelspitzeHom K L) (r : ℕ → Set.Icc (0 : ℝ) 1)
    (hr : Summable (fun i ↦ (r i : ℝ))) (hsum : ∑' i, (r i : ℝ) ≤ 1) (a : ℕ → K) :
    f (Kegelspitze.countableConvexSum r hr hsum a) =
      Kegelspitze.countableConvexSum r hr hsum (fun i ↦ f (a i)) := by
  have h1 := f.scottContinuous (Set.range_nonempty _)
    (directedOn_range.2 (Kegelspitze.partialConvexSum_mono r hr hsum a).directed_le)
    (Kegelspitze.isLUB_countableConvexSum r hr hsum a)
  have himg : f '' Set.range (Kegelspitze.partialConvexSum r hr hsum a) =
      Set.range (Kegelspitze.partialConvexSum r hr hsum (fun i ↦ f (a i))) := by
    ext y; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, h⟩ ↦ ⟨n, h ▸ (f.map_finConvexSum n _ _ _).symm⟩,
      fun ⟨n, h⟩ ↦ ⟨Kegelspitze.partialConvexSum r hr hsum a n, ⟨n, rfl⟩,
        h ▸ f.map_finConvexSum n _ _ _⟩⟩
  rw [himg] at h1
  exact h1.unique (Kegelspitze.isLUB_countableConvexSum r hr hsum (fun i ↦ f (a i)))

end KegelspitzeHom

end Order
