/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.LozengeRonkinDuality
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.ToroidalFreeEnergy
public import Mathlib.Order.Filter.Basic

import PaperLib.Analysis.SpecialFunctions.TrigProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Toroidal Kasteleyn 4-Determinant Identity, Free-Energy Limit, and Fixed-Slope Entropy Asymptotics

Establishes the asymptotic thermodynamics of periodic lozenge tilings on `ZMod N × ZMod N`
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Kasteleyn 4-determinant sign identity and partition-function bounds**: expands
   `torusKasteleynDet N b₁ b₂ u v` over `TorusDimerCovering N`, proves the exact 4-determinant
   combination `torusPartitionFn_eq_kasteleyn_combination` for all `N ≥ 2`, and derives both
   `‖torusKasteleynDet N b₁ b₂ u v‖ ≤ torusPartitionFn N u v` and
   `torusPartitionFn N u v ≤ (1 / 2) * ∑ b₁, ∑ b₂, ‖torusKasteleynDet N b₁ b₂ u v‖`.
2. **Exact 1D product reduction and toroidal free-energy limit**: reduces each 2D Fourier product
   algebraically to a 1D product over `k ∈ Finset.range N` and proves
   `tendsto_torusFreeEnergy`: `(1 / N²) * log (torusPartitionFn N u v) → lozengeRonkin u v`.
3. **Fixed-slope torus entropy upper and lower bounds**: derives the uniform fixed-slope upper
   bound `eventually_torusFixedCount_log_le_surfaceTension` across `closedSlopeTriangle` and the
   liquid-slope lower bound `eventually_exists_torusFixedCount_ge_surfaceTension` via magnetic
   tilting and strict concavity of `lozengeSurfaceTension`.
4. **Concrete `N = 2` witnesses**: verifies `torusFixedCount 2 0 0 = 1`,
   `2 ≤ torusPartitionFn 2 0 0`, and the explicit `N = 2` 4-determinant identity.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Filter MeasureTheory Real Set Topology

/-! ### 1. Kasteleyn 4-Determinant Sign Identity and Partition-Function Bounds -/

private lemma zmod_sub_one_ne_self_of_two_le {N : ℕ} (hN : 2 ≤ N) (x : ZMod N) :
    x - 1 ≠ x := by
  intro h
  have h1 : (1 : ZMod N) = 0 := by linear_combination -h
  have h0 : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1)
  exact absurd (Nat.le_of_dvd one_pos h0) (by omega)

/-- Expansion of `(torusKasteleynMatrix N ζ₁ ζ₂ u v).det` as a signed sum over all toroidal dimer
coverings on `ZMod N × ZMod N` (`N ≥ 2`). -/
theorem torusKasteleynMatrix_det_eq_sum {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (ζ₁ ζ₂ : ℂ) (u v : ℝ) :
    (torusKasteleynMatrix N ζ₁ ζ₂ u v).det =
      ∑ M : TorusDimerCovering N,
        ((Equiv.Perm.sign M.perm : ℤ) : ℂ) *
          (Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)) : ℂ) *
          ζ₁ ^ (typeIICount M) * ζ₂ ^ (typeICount M + typeIICount M) := by
  classical
  have hne := zmod_sub_one_ne_self_of_two_le hN
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply]
  let P : Equiv.Perm (ZMod N × ZMod N) → Prop :=
    fun σ ↦ ∀ w : ZMod N × ZMod N, σ w = w ∨ σ w = (w.1, w.2 - 1) ∨ σ w = (w.1 - 1, w.2 - 1)
  have hzero : ∀ σ : Equiv.Perm (ZMod N × ZMod N), ¬ P σ →
      Equiv.Perm.sign σ •
        ∏ w : ZMod N × ZMod N, torusKasteleynMatrix N ζ₁ ζ₂ u v w (σ w) = 0 := by
    intro σ hnot
    simp only [P, not_forall, not_or] at hnot
    obtain ⟨w₀, h1, h2, h3⟩ := hnot
    have hprod0 : ∏ w : ZMod N × ZMod N, torusKasteleynMatrix N ζ₁ ζ₂ u v w (σ w) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w₀) (by simp [h1, h2, h3])
    rw [hprod0, smul_zero]
  rw [← Finset.sum_filter_of_ne (p := P) (fun σ _ hnz ↦ by_contra fun hnot ↦ hnz (hzero σ hnot))]
  refine Finset.sum_bij (fun σ hσ ↦ ⟨σ, (Finset.mem_filter.mp hσ).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg TorusDimerCovering.perm h)
    (fun M _ ↦ ⟨M.perm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.isValid⟩, rfl⟩)
    fun σ hσ ↦ ?_
  let M : TorusDimerCovering N := ⟨σ, (Finset.mem_filter.mp hσ).2⟩
  change Equiv.Perm.sign M.perm •
      ∏ w : ZMod N × ZMod N, torusKasteleynMatrix N ζ₁ ζ₂ u v w (M.perm w) =
    ((Equiv.Perm.sign M.perm : ℤ) : ℂ) *
      (Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)) : ℂ) *
      ζ₁ ^ (typeIICount M) * ζ₂ ^ (typeICount M + typeIICount M)
  rw [Units.smul_def, zsmul_eq_mul, mul_assoc, mul_assoc]; congr 1
  set S₁ := Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1, w.2 - 1)
  set S₂ := Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = (w.1 - 1, w.2 - 1)
  set S₃ := Finset.univ.filter fun w : ZMod N × ZMod N ↦ M.perm w = w
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne w.1 (congrArg Prod.fst (h2.symm.trans h1))
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun w h12 h3 ↦ by
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
    rcases h12 with h | h <;> exact hne w.2 (congrArg Prod.snd (h.symm.trans h3))
  have huniv : (S₁ ∪ S₂) ∪ S₃ = Finset.univ := by
    ext w
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases M.isValid w with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  rw [← huniv, Finset.prod_union hd123, Finset.prod_union hd12]
  have hp1 : ∏ w ∈ S₁, torusKasteleynMatrix N ζ₁ ζ₂ u v w (M.perm w) =
      ((Real.exp u : ℂ) * ζ₂) ^ (typeICount M) := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ (Real.exp u : ℂ) * ζ₂) fun w hw ↦ by
      have hmw : M.perm w = (w.1, w.2 - 1) := (Finset.mem_filter.mp hw).2
      have hne0 : (w.1, w.2 - 1) ≠ w := fun h ↦ hne w.2 (congrArg Prod.snd h)
      simp only [torusKasteleynMatrix_apply, hmw, hne0, ↓reduceIte], Finset.prod_const,
      typeICount_def]
  have hp2 : ∏ w ∈ S₂, torusKasteleynMatrix N ζ₁ ζ₂ u v w (M.perm w) =
      ((Real.exp v : ℂ) * ζ₁ * ζ₂) ^ (typeIICount M) := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ (Real.exp v : ℂ) * ζ₁ * ζ₂) fun w hw ↦ by
      have hmw : M.perm w = (w.1 - 1, w.2 - 1) := (Finset.mem_filter.mp hw).2
      have hne0 : (w.1 - 1, w.2 - 1) ≠ w := fun h ↦ hne w.2 (congrArg Prod.snd h)
      have hne1 : (w.1 - 1, w.2 - 1) ≠ (w.1, w.2 - 1) := fun h ↦ hne w.1 (congrArg Prod.fst h)
      simp only [torusKasteleynMatrix_apply, hmw, hne0, hne1, ↓reduceIte], Finset.prod_const,
      typeIICount_def]
  have hp3 : ∏ w ∈ S₃, torusKasteleynMatrix N ζ₁ ζ₂ u v w (M.perm w) = 1 :=
    Finset.prod_eq_one fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
  rw [hp1, hp2, hp3, mul_one, mul_pow, mul_pow, mul_pow, pow_add, Real.exp_add, Complex.ofReal_mul,
    mul_comm u, Real.exp_nat_mul, mul_comm v, Real.exp_nat_mul, Complex.ofReal_pow,
    Complex.ofReal_pow]
  ring

/-- Signed dimer-covering expansion of each twisted Kasteleyn determinant
`torusKasteleynDet N b₁ b₂ u v` (`N ≥ 2`). -/
theorem torusKasteleynDet_eq_sum {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (b₁ b₂ : Bool) (u v : ℝ) :
    torusKasteleynDet N b₁ b₂ u v =
      ∑ M : TorusDimerCovering N,
        ((Equiv.Perm.sign M.perm : ℤ) : ℂ) *
          (if b₁ then (-1 : ℂ) else 1) ^ (typeIICount M / N) *
          (if b₂ then (-1 : ℂ) else 1) ^ ((typeICount M + typeIICount M) / N) *
          (Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)) : ℂ) := by
  rw [torusKasteleynDet_def, torusKasteleynMatrix_det_eq_sum hN]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  obtain ⟨hd2, hd12⟩ := dvd_typeIICount_and_add hN M
  have h1 : (torusTwist N b₁) ^ (typeIICount M) =
      (if b₁ then (-1 : ℂ) else 1) ^ (typeIICount M / N) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd2]
    rw [pow_mul, torusTwist_pow]
  have h2 : (torusTwist N b₂) ^ (typeICount M + typeIICount M) =
      (if b₂ then (-1 : ℂ) else 1) ^ ((typeICount M + typeIICount M) / N) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd12]
    rw [pow_mul, torusTwist_pow]
  rw [h1, h2]; ring

private lemma kasteleyn_parity_identity (N A Q : ℕ) :
    (-1 : ℂ) ^ (N * Q + Nat.gcd A Q) *
      ((-1 : ℂ) ^ (N + 1) + (-1 : ℂ) ^ N * (-1 : ℂ) ^ Q +
        (-1 : ℂ) ^ A + (-1 : ℂ) ^ A * (-1 : ℂ) ^ Q) = 2 := by
  have hgcd : Even (Nat.gcd A Q) ↔ Even A ∧ Even Q := by
    simp only [even_iff_two_dvd, Nat.dvd_gcd_iff]
  have hodd_gcd : ¬ (Even A ∧ Even Q) → Odd (Nat.gcd A Q) := fun h ↦
    Nat.not_even_iff_odd.mp (fun he ↦ h (hgcd.mp he))
  rw [pow_add, pow_mul, pow_succ]
  rcases Nat.even_or_odd N with hN | hN <;>
  rcases Nat.even_or_odd A with hA | hA <;>
  rcases Nat.even_or_odd Q with hQ | hQ
  · rw [hN.neg_one_pow, hA.neg_one_pow, hQ.neg_one_pow, (hgcd.mpr ⟨hA, hQ⟩).neg_one_pow]; norm_num
  · have hG := hodd_gcd (fun h ↦ Nat.not_even_iff_odd.mpr hQ h.2)
    rw [hN.neg_one_pow, hA.neg_one_pow, hQ.neg_one_pow, hG.neg_one_pow]; norm_num
  · have hG := hodd_gcd (fun h ↦ Nat.not_even_iff_odd.mpr hA h.1)
    rw [hN.neg_one_pow, hA.neg_one_pow, hQ.neg_one_pow, hG.neg_one_pow]; norm_num
  · have hG := hodd_gcd (fun h ↦ Nat.not_even_iff_odd.mpr hA h.1)
    rw [hN.neg_one_pow, hA.neg_one_pow, hQ.neg_one_pow, hG.neg_one_pow]; norm_num
  · rw [hN.neg_one_pow, hA.neg_one_pow, hQ.neg_one_pow, (hgcd.mpr ⟨hA, hQ⟩).neg_one_pow]; norm_num
  · have hG := hodd_gcd (fun h ↦ Nat.not_even_iff_odd.mpr hQ h.2)
    rw [hN.neg_one_pow, hA.neg_one_pow, hQ.neg_one_pow, hG.neg_one_pow]; norm_num
  · have hG := hodd_gcd (fun h ↦ Nat.not_even_iff_odd.mpr hA h.1)
    rw [hN.neg_one_pow, hA.neg_one_pow, hQ.neg_one_pow, hG.neg_one_pow]; norm_num
  · have hG := hodd_gcd (fun h ↦ Nat.not_even_iff_odd.mpr hA h.1)
    rw [hN.neg_one_pow, hA.neg_one_pow, hQ.neg_one_pow, hG.neg_one_pow]; norm_num

/-- **Exact Kasteleyn 4-determinant identity** on the `N × N` torus (`N ≥ 2`):
`Z_N(u, v) = (1/2) * ((-1)^{N+1} D_{F,F} + (-1)^N D_{F,T} + D_{T,F} + D_{T,T})`.
In particular, for even `N` the minus sign sits on `D_{false,false}`, and for odd `N` on
`D_{false,true}`. -/
theorem torusPartitionFn_eq_kasteleyn_combination {N : ℕ} [NeZero N] (hN : 2 ≤ N) (u v : ℝ) :
    (torusPartitionFn N u v : ℂ) =
      (1 / 2 : ℂ) *
        ((-1 : ℂ) ^ (N + 1) * torusKasteleynDet N false false u v +
          (-1 : ℂ) ^ N * torusKasteleynDet N false true u v +
          torusKasteleynDet N true false u v +
          torusKasteleynDet N true true u v) := by
  rw [torusPartitionFn_of_neZero, Complex.ofReal_sum,
    torusKasteleynDet_eq_sum hN false false, torusKasteleynDet_eq_sum hN false true,
    torusKasteleynDet_eq_sum hN true false, torusKasteleynDet_eq_sum hN true true,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  simp only [Bool.false_eq_true, ↓reduceIte, one_pow, mul_one]
  set A := typeIICount M / N
  set Q := (typeICount M + typeIICount M) / N
  have hsign : ((Equiv.Perm.sign M.perm : ℤ) : ℂ) = (-1 : ℂ) ^ (N * Q + Nat.gcd A Q) := by
    rw [torusDimerCovering_sign_eq hN M, Nat.mul_div_cancel' (dvd_typeIICount_and_add hN M).2]
    push_cast; rfl
  rw [hsign]
  have hpar := kasteleyn_parity_identity N A Q
  calc (Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)) : ℂ)
      = (1 / 2 : ℂ) * (2 * (Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)) : ℂ)) := by
        ring
    _ = (1 / 2 : ℂ) * (((-1 : ℂ) ^ (N * Q + Nat.gcd A Q) *
          ((-1 : ℂ) ^ (N + 1) + (-1 : ℂ) ^ N * (-1 : ℂ) ^ Q +
            (-1 : ℂ) ^ A + (-1 : ℂ) ^ A * (-1 : ℂ) ^ Q)) *
          (Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)) : ℂ)) := by rw [hpar]
    _ = _ := by ring

/-- Even-`N` Kasteleyn 4-determinant sign identity (`N ≥ 2`, `Even N`). -/
theorem torusPartitionFn_eq_kasteleyn_combination_of_even {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (heven : Even N) (u v : ℝ) :
    (torusPartitionFn N u v : ℂ) =
      (1 / 2 : ℂ) *
        (-torusKasteleynDet N false false u v +
          torusKasteleynDet N false true u v +
          torusKasteleynDet N true false u v +
          torusKasteleynDet N true true u v) := by
  rw [torusPartitionFn_eq_kasteleyn_combination hN u v, heven.add_one.neg_one_pow,
    heven.neg_one_pow]
  ring

/-- Lower bound: each twisted Kasteleyn determinant has modulus at most `torusPartitionFn N u v`. -/
theorem norm_torusKasteleynDet_le_torusPartitionFn {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (b₁ b₂ : Bool) (u v : ℝ) :
    ‖torusKasteleynDet N b₁ b₂ u v‖ ≤ torusPartitionFn N u v := by
  rw [torusKasteleynDet_eq_sum hN, torusPartitionFn_of_neZero]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun M _ ↦ ?_)
  have hsign1 : ‖((Equiv.Perm.sign M.perm : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign M.perm) with h | h <;> simp [h]
  have hb1 : ‖(if b₁ then (-1 : ℂ) else 1) ^ (typeIICount M / N)‖ = 1 := by cases b₁ <;> simp
  have hb2 : ‖(if b₂ then (-1 : ℂ) else 1) ^ ((typeICount M + typeIICount M) / N)‖ = 1 := by
    cases b₂ <;> simp
  simp only [norm_mul, hsign1, hb1, hb2, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- Upper bound: `torusPartitionFn N u v` is bounded by half the sum of moduli of the four
twisted Kasteleyn determinants (`N ≥ 2`). -/
theorem torusPartitionFn_le_half_sum_norm_torusKasteleynDet {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (u v : ℝ) :
    torusPartitionFn N u v ≤
      (1 / 2 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool, ‖torusKasteleynDet N b₁ b₂ u v‖ := by
  have hnn : 0 ≤ torusPartitionFn N u v := by
    rw [torusPartitionFn_of_neZero]
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hnorm : ‖(torusPartitionFn N u v : ℂ)‖ = torusPartitionFn N u v := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [← hnorm, torusPartitionFn_eq_kasteleyn_combination hN u v, norm_mul,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := norm_add_le
    ((-1 : ℂ) ^ (N + 1) * torusKasteleynDet N false false u v +
      (-1 : ℂ) ^ N * torusKasteleynDet N false true u v +
      torusKasteleynDet N true false u v)
    (torusKasteleynDet N true true u v)
  have h2 := norm_add_le
    ((-1 : ℂ) ^ (N + 1) * torusKasteleynDet N false false u v +
      (-1 : ℂ) ^ N * torusKasteleynDet N false true u v)
    (torusKasteleynDet N true false u v)
  have h3 := norm_add_le
    ((-1 : ℂ) ^ (N + 1) * torusKasteleynDet N false false u v)
    ((-1 : ℂ) ^ N * torusKasteleynDet N false true u v)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h3
  have hsum : ∑ b₁ : Bool, ∑ b₂ : Bool, ‖torusKasteleynDet N b₁ b₂ u v‖ =
      ‖torusKasteleynDet N false false u v‖ + ‖torusKasteleynDet N false true u v‖ +
        ‖torusKasteleynDet N true false u v‖ + ‖torusKasteleynDet N true true u v‖ := by
    simp; ring
  linarith

private def frozenTypeIIICovering (N : ℕ) : TorusDimerCovering N := ⟨1, fun _ ↦ Or.inl rfl⟩

private def frozenTypeICovering (N : ℕ) : TorusDimerCovering N :=
  ⟨⟨fun w ↦ (w.1, w.2 - 1), fun w ↦ (w.1, w.2 + 1),
    fun w ↦ by ext <;> simp, fun w ↦ by ext <;> simp⟩,
   fun _ ↦ Or.inr (Or.inl rfl)⟩

private def frozenTypeIICovering (N : ℕ) : TorusDimerCovering N :=
  ⟨⟨fun w ↦ (w.1 - 1, w.2 - 1), fun w ↦ (w.1 + 1, w.2 + 1),
    fun w ↦ by ext <;> simp, fun w ↦ by ext <;> simp⟩,
   fun _ ↦ Or.inr (Or.inr rfl)⟩

/-- Strict positivity of `torusPartitionFn N u v` for all `N ≥ 1`. -/
theorem torusPartitionFn_pos (N : ℕ) [NeZero N] (u v : ℝ) : 0 < torusPartitionFn N u v := by
  rw [torusPartitionFn_of_neZero]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨frozenTypeIIICovering N, Finset.mem_univ _⟩

/-- Frozen phase-III lower bound: `1 ≤ torusPartitionFn N u v` (`N ≥ 2`). -/
theorem one_le_torusPartitionFn {N : ℕ} [NeZero N] (hN : 2 ≤ N) (u v : ℝ) :
    1 ≤ torusPartitionFn N u v := by
  have hne := zmod_sub_one_ne_self_of_two_le hN
  rw [torusPartitionFn_of_neZero]
  have h1 : typeICount (frozenTypeIIICovering N) = 0 := by
    rw [typeICount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w _ h ↦ hne w.2 (congrArg Prod.snd h).symm
  have h2 : typeIICount (frozenTypeIIICovering N) = 0 := by
    rw [typeIICount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w _ h ↦ hne w.2 (congrArg Prod.snd h).symm
  simpa [h1, h2] using Finset.single_le_sum (f := fun M : TorusDimerCovering N ↦
      Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (frozenTypeIIICovering N))

/-- Frozen phase-I lower bound: `exp (u * N²) ≤ torusPartitionFn N u v` (`N ≥ 2`). -/
theorem exp_mul_sq_le_torusPartitionFn_fst {N : ℕ} [NeZero N] (hN : 2 ≤ N) (u v : ℝ) :
    Real.exp (u * (N : ℝ) ^ 2) ≤ torusPartitionFn N u v := by
  have hne := zmod_sub_one_ne_self_of_two_le hN
  rw [torusPartitionFn_of_neZero]
  have h1 : typeICount (frozenTypeICovering N) = N ^ 2 := by
    rw [typeICount_def, show (Finset.univ.filter fun w : ZMod N × ZMod N ↦
        (frozenTypeICovering N).perm w = (w.1, w.2 - 1)) = Finset.univ by
      ext w; simp [frozenTypeICovering], Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  have h2 : typeIICount (frozenTypeICovering N) = 0 := by
    rw [typeIICount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w _ h ↦ hne w.1 (congrArg Prod.fst h).symm
  simpa [h1, h2] using Finset.single_le_sum (f := fun M : TorusDimerCovering N ↦
      Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (frozenTypeICovering N))

/-- Frozen phase-II lower bound: `exp (v * N²) ≤ torusPartitionFn N u v` (`N ≥ 2`). -/
theorem exp_mul_sq_le_torusPartitionFn_snd {N : ℕ} [NeZero N] (hN : 2 ≤ N) (u v : ℝ) :
    Real.exp (v * (N : ℝ) ^ 2) ≤ torusPartitionFn N u v := by
  have hne := zmod_sub_one_ne_self_of_two_le hN
  rw [torusPartitionFn_of_neZero]
  have h1 : typeICount (frozenTypeIICovering N) = 0 := by
    rw [typeICount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w _ h ↦ hne w.1 (congrArg Prod.fst h)
  have h2 : typeIICount (frozenTypeIICovering N) = N ^ 2 := by
    rw [typeIICount_def, show (Finset.univ.filter fun w : ZMod N × ZMod N ↦
        (frozenTypeIICovering N).perm w = (w.1 - 1, w.2 - 1)) = Finset.univ by
      ext w; simp [frozenTypeIICovering], Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  simpa [h1, h2] using Finset.single_le_sum (f := fun M : TorusDimerCovering N ↦
      Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (frozenTypeIICovering N))

/-! ### 2. Exact 1D Product Reduction and Toroidal Free-Energy Limit -/

private lemma prod_add_mul_exp_eq_pow_sub {N : ℕ} [NeZero N] (a c : ℂ) :
    ∏ j ∈ Finset.range N, (a + c * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / N)) =
      a ^ N - (-c) ^ N := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  by_cases hc : c = 0
  · subst hc; simp [zero_pow (NeZero.ne N)]
  · have heval := congrArg (Polynomial.eval (-a / c)) (Complex.X_pow_sub_one_eq_prod_exp N hN1)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have hmul : (-c) ^ N * ((-a / c) ^ N - 1) = a ^ N - (-c) ^ N := by
      rw [mul_sub, mul_one, ← mul_pow, show (-c) * (-a / c) = a by field_simp [hc]]
    have hconst : (-c) ^ N = ∏ _j ∈ Finset.range N, (-c) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [← hmul, heval, hconst, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hc]; ring

/-- **Exact 1D product reduction** of each twisted Kasteleyn determinant (`N ≥ 2`), obtained by
evaluating the inner Fourier product cyclotomically. -/
theorem torusKasteleynDet_eq_prod_1d {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (b₁ b₂ : Bool) (u v : ℝ) :
    torusKasteleynDet N b₁ b₂ u v =
      ∏ k ∈ Finset.range N,
        ((1 + (Real.exp u : ℂ) * torusTwist N b₂ *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N)) ^ N -
          (-1 : ℂ) ^ N * (if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1) *
            (Real.exp (N * v) : ℂ)) := by
  rw [torusKasteleynDet_def, det_torusKasteleynMatrix_eq_prod hN, Fintype.prod_prod_type,
    Finset.prod_comm]
  dsimp only
  let eN : ZMod N ≃ Fin N :=
    ⟨fun x ↦ ⟨x.val, x.val_lt⟩, fun k ↦ (k.val : ZMod N),
      fun x ↦ ZMod.natCast_zmod_val x, fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt)⟩
  have hprod_zmod : ∀ f : ℕ → ℂ, (∏ x : ZMod N, f x.val) = ∏ k ∈ Finset.range N, f k := fun f ↦
    (Fintype.prod_equiv eN (fun x : ZMod N ↦ f x.val) (fun k : Fin N ↦ f k.val)
      fun _ ↦ rfl).trans (Fin.prod_univ_eq_prod_range f N)
  rw [hprod_zmod (fun k ↦ ∏ x : ZMod N, (1 + (Real.exp u : ℂ) * torusTwist N b₂ *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) +
    (Real.exp v : ℂ) * torusTwist N b₁ * torusTwist N b₂ *
      Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / N)))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [hprod_zmod (fun j ↦ 1 + (Real.exp u : ℂ) * torusTwist N b₂ *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) +
    (Real.exp v : ℂ) * torusTwist N b₁ * torusTwist N b₂ *
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / N)), prod_add_mul_exp_eq_pow_sub]
  congr 1
  rw [neg_eq_neg_one_mul, mul_pow, mul_pow, mul_pow, torusTwist_pow, torusTwist_pow,
    ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  ring

private noncomputable def ronkinIntegrandAux (u v θ : ℝ) : ℝ :=
  (1 / 2) * Real.log (max (Real.exp (2 * v)) (1 + Real.exp (2 * u) + 2 * Real.exp u * Real.cos θ))

private lemma continuous_ronkinIntegrandAux (u v : ℝ) : Continuous (ronkinIntegrandAux u v) := by
  unfold ronkinIntegrandAux
  exact continuous_const.mul (Continuous.log (by fun_prop) fun θ ↦
    (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne')

private lemma norm_one_add_exp_sq_eq (u θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ ^ 2 =
      1 + Real.exp (2 * u) + 2 * Real.exp u * Real.cos θ := by
  have h1 : (1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ)) =
      ((1 + Real.exp u * Real.cos θ : ℝ) : ℂ) +
        ((Real.exp u * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    push_cast; ring
  rw [h1, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add]
  have hexp2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [hexp2]; nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma log_max_exp_norm_eq_ronkinIntegrandAux (u v θ : ℝ) :
    Real.log (max (Real.exp v) ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖) =
      ronkinIntegrandAux u v θ := by
  unfold ronkinIntegrandAux
  rw [← norm_one_add_exp_sq_eq u θ]
  have h2v : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hmax : max (Real.exp (2 * v))
      (‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ ^ 2) =
      (max (Real.exp v) ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖) ^ 2 := by
    rw [h2v]
    rcases le_total (Real.exp v) ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ with
      h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (Real.exp_pos v).le h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  rw [hmax, Real.log_pow, Nat.cast_ofNat]; ring

private lemma lozengeRonkin_eq_avg_ronkinIntegrandAux (u v : ℝ) :
    lozengeRonkin u v =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ronkinIntegrandAux u v θ := by
  rw [lozengeRonkin_def]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ θ ∂volume, θ ≠ Real.pi := by rw [ae_iff]; simp
  filter_upwards [hne] with θ hθ hmem
  rw [← log_max_exp_norm_eq_ronkinIntegrandAux u v θ]
  have hnz : (1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ)) ≠ 0 := by
    intro h0
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hmem
    have hexp : Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ)) = -1 := by linear_combination h0
    have hnorm : Real.exp u = 1 := by
      simpa [Complex.norm_exp] using congrArg (fun z : ℂ ↦ ‖z‖) hexp
    have hu : u = 0 := Real.exp_injective (hnorm.trans Real.exp_zero.symm)
    rw [hu, Complex.ofReal_zero, zero_add] at hexp
    have h1 : Complex.exp (Complex.I * (θ : ℂ) - (Real.pi : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_sub, hexp, Complex.exp_pi_mul_I, div_self (by norm_num)]
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
    have him : θ - Real.pi = (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1z : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast (show (0 : ℝ) < 2 * (k : ℝ) + 1 by
      nlinarith [hmem.1])
    have h2z : 2 * k + 1 ≤ 2 := by exact_mod_cast (show 2 * (k : ℝ) + 1 ≤ 2 by
      nlinarith [hmem.2])
    have hk0 : k = 0 := by omega
    subst hk0; apply hθ; simp at him; linarith
  have hpos : 0 < ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ := norm_pos_iff.mpr hnz
  rcases le_total (Real.exp v) ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ with h | h
  · have hlog : v ≤ Real.log ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos v) h
    rw [max_eq_right h, max_eq_right hlog]
  · have hlog : Real.log ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ : ℂ))‖ ≤ v := by
      simpa [Real.log_exp] using Real.log_le_log hpos h
    rw [max_eq_left h, max_eq_left hlog, Real.log_exp]

private lemma tendsto_riemannSum_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
      f (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ))) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn (s := Icc (0 : ℝ) (2 * Real.pi)))) (ε / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep : 2 * Real.pi / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hδ_pos).mp
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN)))
    linarith
  let a : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / (N : ℝ)
  have hlen : ∀ k : ℕ, a (k + 1) - a k = 2 * Real.pi / (N : ℝ) := fun k ↦ by
    dsimp [a]; push_cast; field_simp [hNpos.ne']; ring
  have hsum_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
      ∑ k ∈ Finset.range N, ∫ θ in a k..a (k + 1), f θ := by
    have h0 : a 0 = 0 := by simp [a]
    have hN' : a N = 2 * Real.pi := by dsimp [a]; field_simp [hNpos.ne']
    rw [← h0, ← hN']
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hf.intervalIntegrable _ _).symm
  have hdiff_sum :
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, f (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) -
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
      (1 / (2 * Real.pi)) * ∑ k ∈ Finset.range N,
        ∫ θ in a k..a (k + 1), (f (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) - f θ) := by
    have hrhs : ∑ k ∈ Finset.range N,
        ∫ θ in a k..a (k + 1), (f (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) - f θ) =
        ∑ k ∈ Finset.range N,
          ((a (k + 1) - a k) * f (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) -
            ∫ θ in a k..a (k + 1), f θ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul]
    rw [hrhs, Finset.sum_sub_distrib, ← hsum_int, mul_sub]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hlen]; field_simp [Real.pi_ne_zero, hNpos.ne']
  rw [Real.dist_eq, hdiff_sum, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hterm : ∀ k ∈ Finset.range N,
      |∫ θ in a k..a (k + 1), (f (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) - f θ)| ≤
        (ε / 2) * (2 * Real.pi / (N : ℝ)) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hle : a k ≤ a (k + 1) := by dsimp [a]; gcongr; exact_mod_cast Nat.le_succ k
    have hpt : 2 * Real.pi * ((k : ℝ) + s) / (N : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨by positivity, (div_le_iff₀ hNpos).mpr ?_⟩
      have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
      nlinarith [Real.pi_pos]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (a := a k) (b := a (k + 1)) (f := fun θ ↦ f (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) - f θ)
      fun θ hθ ↦ by
        rw [uIoc_of_le hle] at hθ
        have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
          refine ⟨le_trans (by dsimp [a]; positivity) hθ.1.le, le_trans hθ.2 ?_⟩
          dsimp [a]; rw [div_le_iff₀ hNpos]
          have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
          nlinarith [Real.pi_pos]
        have hdist : dist (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) θ < δ := by
          rw [Real.dist_eq, abs_lt]
          have hlo : a k ≤ 2 * Real.pi * ((k : ℝ) + s) / (N : ℝ) := by dsimp [a]; gcongr; linarith
          have hhi : 2 * Real.pi * ((k : ℝ) + s) / (N : ℝ) ≤ a (k + 1) := by
            dsimp [a]; push_cast; gcongr
          constructor <;> linarith [hθ.1, hθ.2, hlen k]
        simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ _ hpt _ hθ_mem hdist).le
    simpa [Real.norm_eq_abs, hlen k, abs_of_pos (show 0 < 2 * Real.pi / (N : ℝ) by positivity)]
      using hbd
  have hsum_le : |∑ k ∈ Finset.range N,
      ∫ θ in a k..a (k + 1), (f (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) - f θ)| ≤
      (ε / 2) * (2 * Real.pi) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hNpos.ne']))
  have hfinal : (1 / (2 * Real.pi)) * |∑ k ∈ Finset.range N,
      ∫ θ in a k..a (k + 1), (f (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) - f θ)| ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero])
  linarith

private lemma twist_mul_exp_eq (N : ℕ) (b : Bool) (u : ℝ) (k : ℕ) :
    (1 : ℂ) + (Real.exp u : ℂ) * torusTwist N b *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N) =
    (1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I *
      ((2 * Real.pi * ((k : ℝ) + if b then (1 / 2 : ℝ) else 0) / (N : ℝ) : ℝ) : ℂ)) := by
  congr 1; rw [Complex.exp_add, ← Complex.ofReal_exp, mul_assoc]; congr 1
  cases b
  · simp only [torusTwist_def, Bool.false_eq_true, ↓reduceIte, one_mul, add_zero]
    congr 1; push_cast; ring
  · simp only [torusTwist_def, ↓reduceIte, ← Complex.exp_add]
    congr 1; push_cast; ring

private lemma torusFreeEnergy_upper_bound {N : ℕ} [NeZero N] (hN : 2 ≤ N) (u v : ℝ) :
    (1 / (N : ℝ) ^ 2) * Real.log (torusPartitionFn N u v) ≤
      Real.log 2 / (N : ℝ) ^ 2 + Real.log 2 / (N : ℝ) +
        max ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
              ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + 0) / (N : ℝ)))
            ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
              ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + (1 / 2 : ℝ)) / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set R0 : ℝ := (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
    ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + 0) / (N : ℝ))
  set R1 : ℝ := (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
    ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + (1 / 2 : ℝ)) / (N : ℝ))
  have hdet_le : ∀ b₁ b₂ : Bool,
      ‖torusKasteleynDet N b₁ b₂ u v‖ ≤
        Real.exp ((N : ℝ) * Real.log 2 + (N : ℝ) ^ 2 * max R0 R1) := by
    intro b₁ b₂
    rw [torusKasteleynDet_eq_prod_1d hN, norm_prod]
    let s : ℝ := if b₂ then (1 / 2 : ℝ) else 0
    have hfactor : ∀ k ∈ Finset.range N,
        ‖(1 + (Real.exp u : ℂ) * torusTwist N b₂ *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N)) ^ N -
          (-1 : ℂ) ^ N * (if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1) *
            (Real.exp (N * v) : ℂ)‖ ≤
          2 * (max (Real.exp v)
            ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I *
              ((2 * Real.pi * ((k : ℝ) + s) / (N : ℝ) : ℝ) : ℂ))‖) ^ N := by
      intro k _
      rw [twist_mul_exp_eq N b₂ u k]
      set a := (1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I *
        ((2 * Real.pi * ((k : ℝ) + s) / (N : ℝ) : ℝ) : ℂ))
      set w := (-1 : ℂ) ^ N * (if b₁ then (-1 : ℂ) else 1) *
        (if b₂ then (-1 : ℂ) else 1) * (Real.exp (N * v) : ℂ)
      have hsign : ‖w‖ = Real.exp v ^ N := by
        have hb1 : ‖if b₁ then (-1 : ℂ) else 1‖ = 1 := by cases b₁ <;> simp
        have hb2 : ‖if b₂ then (-1 : ℂ) else 1‖ = 1 := by cases b₂ <;> simp
        simp only [w, norm_mul, norm_pow, norm_neg, norm_one, one_pow, hb1, hb2, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_nat_mul]
      have htri : ‖a ^ N - w‖ ≤ ‖a‖ ^ N + Real.exp v ^ N := by
        calc ‖a ^ N - w‖ ≤ ‖a ^ N‖ + ‖w‖ := norm_sub_le _ _
          _ = ‖a‖ ^ N + Real.exp v ^ N := by rw [norm_pow, hsign]
      have h1 : ‖a‖ ^ N ≤ (max (Real.exp v) ‖a‖) ^ N :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) N
      have h2 : Real.exp v ^ N ≤ (max (Real.exp v) ‖a‖) ^ N :=
        pow_le_pow_left₀ (Real.exp_pos v).le (le_max_left _ _) N
      linarith
    have hprod_le : (∏ k ∈ Finset.range N,
        ‖(1 + (Real.exp u : ℂ) * torusTwist N b₂ *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N)) ^ N -
          (-1 : ℂ) ^ N * (if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1) *
            (Real.exp (N * v) : ℂ)‖) ≤
        2 ^ N * ∏ k ∈ Finset.range N,
          (max (Real.exp v)
            ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I *
              ((2 * Real.pi * ((k : ℝ) + s) / (N : ℝ) : ℝ) : ℂ))‖) ^ N := by
      have hp : (∏ k ∈ Finset.range N,
          ‖(1 + (Real.exp u : ℂ) * torusTwist N b₂ *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / N)) ^ N -
            (-1 : ℂ) ^ N * (if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1) *
              (Real.exp (N * v) : ℂ)‖) ≤
          ∏ k ∈ Finset.range N,
            (2 * (max (Real.exp v)
              ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I *
                ((2 * Real.pi * ((k : ℝ) + s) / (N : ℝ) : ℝ) : ℂ))‖) ^ N) := by
        gcongr with k hk
        exact hfactor k hk
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hp
    have hexp_eq : 2 ^ N * ∏ k ∈ Finset.range N,
        (max (Real.exp v)
          ‖(1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I *
            ((2 * Real.pi * ((k : ℝ) + s) / (N : ℝ) : ℝ) : ℂ))‖) ^ N =
        Real.exp ((N : ℝ) * Real.log 2 + (N : ℝ) * ∑ k ∈ Finset.range N,
          ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ))) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos, Finset.mul_sum, Real.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Real.exp_nat_mul, ← log_max_exp_norm_eq_ronkinIntegrandAux u v,
        Real.exp_log (lt_of_lt_of_le (Real.exp_pos v) (le_max_left _ _))]
    refine hprod_le.trans (hexp_eq.le.trans (Real.exp_le_exp.mpr ?_))
    have hval : (N : ℝ) * ∑ k ∈ Finset.range N,
        ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) =
        (N : ℝ) ^ 2 * ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
          ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ))) := by
      field_simp [hNpos.ne']
    rw [hval]
    have hmax_le : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + s) / (N : ℝ)) ≤ max R0 R1 := by
      cases b₂
      · exact le_max_left R0 R1
      · exact le_max_right R0 R1
    nlinarith [sq_nonneg (N : ℝ)]
  have hZ_le : torusPartitionFn N u v ≤
      2 * Real.exp ((N : ℝ) * Real.log 2 + (N : ℝ) ^ 2 * max R0 R1) := by
    refine (torusPartitionFn_le_half_sum_norm_torusKasteleynDet hN u v).trans ?_
    have h4 : ∑ b₁ : Bool, ∑ b₂ : Bool, ‖torusKasteleynDet N b₁ b₂ u v‖ ≤
        4 * Real.exp ((N : ℝ) * Real.log 2 + (N : ℝ) ^ 2 * max R0 R1) := by
      simp only [Fintype.sum_bool]
      linarith [hdet_le false false, hdet_le false true, hdet_le true false, hdet_le true true]
    linarith
  have hlog := Real.log_le_log (torusPartitionFn_pos N u v) hZ_le
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
  calc (1 / (N : ℝ) ^ 2) * Real.log (torusPartitionFn N u v)
      ≤ (1 / (N : ℝ) ^ 2) * (Real.log 2 + ((N : ℝ) * Real.log 2 + (N : ℝ) ^ 2 * max R0 R1)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = Real.log 2 / (N : ℝ) ^ 2 + Real.log 2 / (N : ℝ) + max R0 R1 := by
        field_simp [hNpos.ne']; ring

private lemma abs_cos_sub_cos_ge_of_mem_Ioo {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi) :
    ∃ c > 0, ∀ φ ∈ Icc (0 : ℝ) Real.pi, c * |φ - θ₀| ≤ |Real.cos φ - Real.cos θ₀| := by
  have hpi := Real.pi_pos
  have h1 : 0 < Real.sin (θ₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1]) (by linarith [hθ₀.2])
  have h2 : 0 < Real.sin ((Real.pi + θ₀) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1]) (by linarith [hθ₀.2])
  set m : ℝ := min (Real.sin (θ₀ / 2)) (Real.sin ((Real.pi + θ₀) / 2))
  have hm : 0 < m := lt_min h1 h2
  refine ⟨(2 / Real.pi) * m, by positivity, fun φ hφ ↦ ?_⟩
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have hsum_sin : m ≤ |Real.sin ((φ + θ₀) / 2)| := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1, hθ₀.1])
      (by linarith [hφ.2, hθ₀.2]))]
    rcases le_total ((φ + θ₀) / 2) (Real.pi / 2) with hle | hge
    · exact (min_le_left _ _).trans (Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩ ⟨by linarith [hφ.1, hθ₀.1], hle⟩
        (by linarith [hφ.1]))
    · refine (min_le_right _ _).trans ?_
      rw [← Real.sin_pi_sub ((Real.pi + θ₀) / 2), ← Real.sin_pi_sub ((φ + θ₀) / 2)]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hθ₀.2], by linarith [hθ₀.1]⟩ ⟨by linarith [hφ.2, hθ₀.2], by linarith⟩
        (by linarith [hφ.2])
  have hdiff_sin : (1 / Real.pi) * |φ - θ₀| ≤ |Real.sin ((φ - θ₀) / 2)| := by
    have hhalf_le : |(φ - θ₀) / 2| ≤ Real.pi / 2 := by
      rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2, hθ₀.1, hθ₀.2]
    have hsin_abs : |Real.sin ((φ - θ₀) / 2)| = Real.sin |(φ - θ₀) / 2| := by
      rcases le_total 0 ((φ - θ₀) / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [hφ.2, hθ₀.1]))]
      · have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) (by linarith [hφ.1,
        hθ₀.2])
        rw [Real.sin_neg] at hsn
        rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by linarith)]
    rw [hsin_abs]
    have hmul := Real.mul_le_sin (abs_nonneg ((φ - θ₀) / 2)) hhalf_le
    calc (1 / Real.pi) * |φ - θ₀| = 2 / Real.pi * |(φ - θ₀) / 2| := by
          rw [abs_div, abs_two]; ring
      _ ≤ Real.sin |(φ - θ₀) / 2| := hmul
  calc (2 / Real.pi) * m * |φ - θ₀| = 2 * (m * ((1 / Real.pi) * |φ - θ₀|)) := by ring
    _ ≤ 2 * (|Real.sin ((φ + θ₀) / 2)| * |Real.sin ((φ - θ₀) / 2)|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hsum_sin hdiff_sin (by positivity) (abs_nonneg _))
        zero_le_two
    _ = 2 * |Real.sin ((φ + θ₀) / 2)| * |Real.sin ((φ - θ₀) / 2)| := by ring

private lemma far_factor_lower_bound {N : ℕ} (hNpos : (0 : ℝ) < (N : ℝ))
    {u v c_cos : ℝ} {θ₀ φ sgn : ℝ} {a : ℂ}
    (hc_cos_pos : 0 < c_cos) (hsgn : |sgn| = 1)
    (ha_top : ‖a‖ ≤ 1 + Real.exp u)
    (hnorm_sq : ‖a‖ ^ 2 - Real.exp (2 * v) = 2 * Real.exp u * (Real.cos φ - Real.cos θ₀))
    (hcos_lb : c_cos * |φ - θ₀| ≤ |Real.cos φ - Real.cos θ₀|)
    (hfar : Real.pi / (N : ℝ) ≤ |φ - θ₀|) :
    let M_top := 1 + Real.exp u + Real.exp v
    let c_gap := 2 * Real.exp u * c_cos * Real.pi / (M_top ^ 2)
    (1 - Real.exp (-c_gap)) * (max (Real.exp v) ‖a‖) ^ N ≤
      ‖a ^ N - ((sgn : ℂ) * (Real.exp (N * v) : ℂ))‖ := by
  intro M_top c_gap
  have hev : 0 < Real.exp v := Real.exp_pos v
  have h2v : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hM_top_pos : 0 < M_top := by positivity
  have habs_sq : 2 * Real.exp u * c_cos * (Real.pi / (N : ℝ)) ≤ |‖a‖ ^ 2 - Real.exp (2 * v)| := by
    rw [hnorm_sq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp u)]
    have h1 := mul_le_mul_of_nonneg_left hfar hc_cos_pos.le
    nlinarith [Real.exp_pos u, hcos_lb]
  have hdiff_ge : c_gap * M_top / (N : ℝ) ≤ |‖a‖ - Real.exp v| := by
    have hfac : |‖a‖ ^ 2 - Real.exp (2 * v)| = |‖a‖ - Real.exp v| * (‖a‖ + Real.exp v) := by
      rw [h2v, show ‖a‖ ^ 2 - Real.exp v ^ 2 = (‖a‖ - Real.exp v) * (‖a‖ + Real.exp v) by ring,
        abs_mul, abs_of_pos (show 0 < ‖a‖ + Real.exp v by linarith [norm_nonneg a])]
    rw [hfac] at habs_sq
    have h2' : c_gap * M_top / (N : ℝ) * M_top = 2 * Real.exp u * c_cos * (Real.pi / (N : ℝ)) := by
      dsimp [c_gap]; field_simp [hM_top_pos.ne', hNpos.ne']
    nlinarith [abs_nonneg (‖a‖ - Real.exp v)]
  set M : ℝ := max (Real.exp v) ‖a‖
  set m : ℝ := min (Real.exp v) ‖a‖
  have hM_pos : 0 < M := lt_of_lt_of_le hev (le_max_left _ _)
  have hm_nn : 0 ≤ m := le_min hev.le (norm_nonneg _)
  have hM_le_top : M ≤ M_top := max_le (by dsimp [M_top]; linarith [Real.exp_pos u]) (by
    dsimp [M_top]; linarith)
  have hMm_eq : M - m = |‖a‖ - Real.exp v| := by
    dsimp [M, m]
    rcases le_total (Real.exp v) ‖a‖ with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  have hratio_le : m / M ≤ Real.exp (-c_gap / (N : ℝ)) := by
    have h1' : c_gap / (N : ℝ) ≤ (M - m) / M := by
      rw [hMm_eq]
      calc c_gap / (N : ℝ) = (c_gap * M_top / (N : ℝ)) / M_top := by
            field_simp [hM_top_pos.ne', hNpos.ne']
        _ ≤ |‖a‖ - Real.exp v| / M_top := div_le_div_of_nonneg_right hdiff_ge hM_top_pos.le
        _ ≤ |‖a‖ - Real.exp v| / M := div_le_div_of_nonneg_left (abs_nonneg _) hM_pos hM_le_top
    have h2' : m / M = 1 - (M - m) / M := by field_simp [hM_pos.ne']; ring
    have h3' := Real.add_one_le_exp (-c_gap / (N : ℝ))
    rw [neg_div] at h3' ⊢
    linarith
  have hpow_ratio : (m / M) ^ N ≤ Real.exp (-c_gap) :=
    (pow_le_pow_left₀ (div_nonneg hm_nn hM_pos.le) hratio_le N).trans_eq
      (by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hNpos.ne'])
  have hrev_tri : |‖a‖ ^ N - Real.exp v ^ N| ≤
      ‖a ^ N - ((sgn : ℂ) * (Real.exp (N * v) : ℂ))‖ := by
    have h1 := abs_norm_sub_norm_le (a ^ N) ((sgn : ℂ) * (Real.exp (N * v) : ℂ))
    have h2 : ‖(sgn : ℂ) * (Real.exp (N * v) : ℂ)‖ = Real.exp v ^ N := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        hsgn, one_mul, abs_of_pos (Real.exp_pos _), Real.exp_nat_mul]
    rw [norm_pow, h2] at h1
    exact h1
  have hpow_abs : |‖a‖ ^ N - Real.exp v ^ N| = M ^ N - m ^ N := by
    dsimp [M, m]
    rcases le_total (Real.exp v) ‖a‖ with h | h
    · rw [max_eq_right h, min_eq_left h,
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hev.le h N))]
    · rw [max_eq_left h, min_eq_right h,
        abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h N))]; ring
  have hM_factor : (1 - Real.exp (-c_gap)) * M ^ N ≤ M ^ N - m ^ N := by
    rw [show m ^ N =
      (m / M) ^ N * M ^ N by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero N hM_pos.ne')]]
    have := mul_le_mul_of_nonneg_right (show 1 - Real.exp (-c_gap) ≤ 1 - (m / M) ^ N by linarith)
      (pow_nonneg hM_pos.le N)
    linarith
  exact hM_factor.trans (hpow_abs ▸ hrev_tri)

private lemma near_factor_lower_bound {N : ℕ} (hNpos : (0 : ℝ) < (N : ℝ))
    {u v θ₀ φ sgn : ℝ} {a : ℂ}
    (hsgn : |sgn| = 1) (hre_sign : sgn * (a ^ N).re ≤ 0)
    (hnorm_sq : ‖a‖ ^ 2 - Real.exp (2 * v) = 2 * Real.exp u * (Real.cos φ - Real.cos θ₀))
    (hnear : |φ - θ₀| < Real.pi / (N : ℝ)) :
    let c_near := Real.exp u * Real.pi / (Real.exp (2 * v))
    Real.exp (-c_near) * (max (Real.exp v) ‖a‖) ^ N ≤
      ‖a ^ N - ((sgn : ℂ) * (Real.exp (N * v) : ℂ))‖ := by
  intro c_near
  have heu : 0 < Real.exp u := Real.exp_pos u
  have hev : 0 < Real.exp v := Real.exp_pos v
  have h2v : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hc_near_pos : 0 < c_near := by positivity
  have hge_ev : Real.exp v ^ N ≤ ‖a ^ N - ((sgn : ℂ) * (Real.exp (N * v) : ℂ))‖ := by
    have hre_le := Complex.abs_re_le_norm (a ^ N - ((sgn : ℂ) * (Real.exp (N * v) : ℂ)))
    have hre_calc : (a ^ N - ((sgn : ℂ) * (Real.exp (N * v) : ℂ))).re =
        (a ^ N).re - sgn * Real.exp (N * v) := by
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hre_calc] at hre_le
    rw [← Real.exp_nat_mul]
    have hs1 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
    have hdiff_sq : ((a ^ N).re - sgn * Real.exp (N * v)) ^ 2 - Real.exp (N * v) ^ 2 =
        (a ^ N).re ^ 2 - 2 * (sgn * (a ^ N).re) * Real.exp (N * v) := by
      linear_combination (Real.exp (N * v) ^ 2) * hs1
    have hsq : Real.exp (N * v) ^ 2 ≤ ((a ^ N).re - sgn * Real.exp (N * v)) ^ 2 := by
      nlinarith [sq_nonneg (a ^ N).re, Real.exp_pos ((N : ℝ) * v)]
    have habs : Real.exp (N * v) ≤ |(a ^ N).re - sgn * Real.exp (N * v)| := by
      nlinarith [sq_abs ((a ^ N).re - sgn * Real.exp (N * v)),
        abs_nonneg ((a ^ N).re - sgn * Real.exp (N * v)), Real.exp_pos ((N : ℝ) * v)]
    exact habs.trans hre_le
  have hcos_lip : |Real.cos φ - Real.cos θ₀| ≤ |φ - θ₀| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul φ θ₀
  have hnorm_upper : (max (Real.exp v) ‖a‖) ^ 2 ≤
      Real.exp (2 * v) * (1 + 2 * c_near / (N : ℝ)) := by
    have h2' : Real.exp (2 * v) * (2 * c_near / (N : ℝ)) =
      2 * Real.exp u * (Real.pi / (N : ℝ)) := by
      dsimp [c_near]; field_simp [(Real.exp_pos (2 * v)).ne', hNpos.ne']
    have ha_sq : ‖a‖ ^ 2 ≤ Real.exp (2 * v) * (1 + 2 * c_near / (N : ℝ)) := by
      have := le_abs_self (Real.cos φ - Real.cos θ₀)
      nlinarith [hnorm_sq, hcos_lip, hnear]
    rcases le_total (Real.exp v) ‖a‖ with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h, ← h2v]
      have hpos_t : 0 ≤ Real.exp (2 * v) * (2 * c_near / (N : ℝ)) := by positivity
      linarith
  have hmax_le : max (Real.exp v) ‖a‖ ≤ Real.exp v * Real.exp (c_near / (N : ℝ)) := by
    have hsq_le : (max (Real.exp v) ‖a‖) ^ 2 ≤ (Real.exp v * Real.exp (c_near / (N : ℝ))) ^ 2 := by
      rw [mul_pow, ← h2v, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (c_near / (N : ℝ)) = 2 * c_near / (N : ℝ) by push_cast; ring]
      exact hnorm_upper.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (2 * c_near / (N : ℝ))]) (Real.exp_pos _).le)
    nlinarith [le_max_left (Real.exp v) ‖a‖, mul_pos hev (Real.exp_pos (c_near / (N : ℝ)))]
  have hpow_le : (max (Real.exp v) ‖a‖) ^ N ≤ Real.exp v ^ N * Real.exp c_near :=
    (pow_le_pow_left₀ (lt_of_lt_of_le hev (le_max_left _ _)).le hmax_le N).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul (c_near / (N : ℝ)) N, mul_div_cancel₀ _ hNpos.ne'])
  have hmul_le : Real.exp (-c_near) * (max (Real.exp v) ‖a‖) ^ N ≤ Real.exp v ^ N :=
    (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
  exact hmul_le.trans hge_ev

private lemma torusFreeEnergy_lower_bound_liquid {u v : ℝ} (huv : (u, v) ∈ liquidAmoeba) :
    ∃ C : ℝ, ∀ N : ℕ, [NeZero N] → 2 ≤ N →
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + (1 / 2 : ℝ)) / (N : ℝ)) - C / (N : ℝ) ≤
      (1 / (N : ℝ) ^ 2) * Real.log (torusPartitionFn N u v) := by
  rw [mem_liquidAmoeba] at huv
  rcases huv with ⟨h1, h2, h3⟩
  have heu : 0 < Real.exp u := Real.exp_pos u
  have hev : 0 < Real.exp v := Real.exp_pos v
  have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2v : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
  set r : ℝ := (Real.exp (2 * v) - 1 - Real.exp (2 * u)) / (2 * Real.exp u)
  have hr_lo : -1 < r := by dsimp [r]; rw [h2u, h2v, lt_div_iff₀ (by positivity)]; nlinarith
  have hr_hi : r < 1 := by dsimp [r]; rw [h2u, h2v, div_lt_iff₀ (by positivity)]; nlinarith
  set θ₀ : ℝ := Real.arccos r
  have hcosθ₀ : Real.cos θ₀ = r := Real.cos_arccos hr_lo.le hr_hi.le
  obtain ⟨c_cos, hc_cos_pos, hc_cos⟩ :=
    abs_cos_sub_cos_ge_of_mem_Ioo ⟨Real.arccos_pos.mpr hr_hi, Real.arccos_lt_pi.mpr hr_lo⟩
  set M_top : ℝ := 1 + Real.exp u + Real.exp v
  set c_gap : ℝ := 2 * Real.exp u * c_cos * Real.pi / (M_top ^ 2)
  set c_near : ℝ := Real.exp u * Real.pi / (Real.exp (2 * v))
  have hc_gap_pos : 0 < c_gap := by positivity
  set κ : ℝ := min (Real.exp (-c_near)) (1 - Real.exp (-c_gap))
  have hκ_pos : 0 < κ :=
    lt_min (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  refine ⟨max 0 (-Real.log κ), fun N _ hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let θ : ℕ → ℝ := fun k ↦ 2 * Real.pi * ((k : ℝ) + (1 / 2 : ℝ)) / (N : ℝ)
  let a : ℕ → ℂ := fun k ↦ (1 : ℂ) + Complex.exp ((u : ℂ) + Complex.I * (θ k : ℂ))
  have hmirror : ∀ k < N, a (N - 1 - k) = starRingEnd ℂ (a k) := fun k hk ↦ by
    have hθ_eq : θ (N - 1 - k) = 2 * Real.pi - θ k := by
      dsimp [θ]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hNpos.ne']; ring
    dsimp [a]
    rw [map_add, map_one, ← Complex.exp_conj, map_add, Complex.conj_ofReal, map_mul,
      Complex.conj_I, Complex.conj_ofReal, hθ_eq,
      show (u : ℂ) + Complex.I * ((2 * Real.pi - θ k : ℝ) : ℂ) =
        ((u : ℂ) + -Complex.I * (θ k : ℂ)) + (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  let S_half : Finset ℕ := (Finset.range N).filter fun k ↦ θ k ≤ Real.pi ∧ |θ k - θ₀| < Real.pi / N
  have hcard_half : S_half.card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
    have h1 := (Finset.mem_filter.mp hk₁).2.2
    have h2 := (Finset.mem_filter.mp hk₂).2.2
    have h2pi : Real.pi / (N : ℝ) + Real.pi / (N : ℝ) = 2 * Real.pi / (N : ℝ) := by ring
    have hdiff : |θ k₁ - θ k₂| < 2 * Real.pi / (N : ℝ) := by
      have htri : |θ k₁ - θ k₂| ≤ |θ k₁ - θ₀| + |θ k₂ - θ₀| := by
        simpa [sub_sub_sub_cancel_right] using abs_sub (θ k₁ - θ₀) (θ k₂ - θ₀)
      linarith
    have hval : |θ k₁ - θ k₂| = 2 * Real.pi / (N : ℝ) * |(k₁ : ℝ) - (k₂ : ℝ)| := by
      rw [show θ k₁ - θ k₂ = (2 * Real.pi / (N : ℝ)) * ((k₁ : ℝ) - (k₂ : ℝ)) by dsimp [θ]; ring,
        abs_mul, abs_of_pos (by positivity)]
    have hlt1 : |(k₁ : ℝ) - (k₂ : ℝ)| < 1 := by
      rw [hval] at hdiff; nlinarith [show (0 : ℝ) < 2 * Real.pi / (N : ℝ) by positivity]
    have hlt1z : |(k₁ : ℤ) - (k₂ : ℤ)| < 1 := by exact_mod_cast hlt1
    rw [abs_lt] at hlt1z; omega
  let wantPos : Bool :=
    if h : S_half.Nonempty then decide (0 ≤ (a h.choose ^ N).re) else true
  let sgn : Bool → ℝ := fun b₁ ↦ (-1 : ℝ) ^ N * (if b₁ then -1 else 1) * (-1)
  have hex_b₁ : ∃ b₁ : Bool, (wantPos = true → sgn b₁ = -1) ∧ (wantPos = false → sgn b₁ = 1) := by
    have hpair : sgn false = -sgn true ∧ (sgn false = 1 ∨ sgn false = -1) := by
      dsimp [sgn]; rcases Nat.even_or_odd N with h | h <;> (rw [h.neg_one_pow]; norm_num)
    cases wantPos
    · rcases hpair.2 with h | h
      · exact ⟨false, by simp, fun _ ↦ h⟩
      · exact ⟨true, by simp, fun _ ↦ by linarith [hpair.1]⟩
    · rcases hpair.2 with h | h
      · exact ⟨true, fun _ ↦ by linarith [hpair.1], by simp⟩
      · exact ⟨false, fun _ ↦ h, by simp⟩
  obtain ⟨b₁, hb₁_pos, hb₁_neg⟩ := hex_b₁
  have hsgn_abs : |sgn b₁| = 1 := by
    cases hwp : wantPos
    · rw [hb₁_neg hwp]; norm_num
    · rw [hb₁_pos hwp]; norm_num
  have hdet_factor : ∀ k ∈ Finset.range N,
      κ * (max (Real.exp v) ‖a k‖) ^ N ≤
        ‖(a k) ^ N - ((sgn b₁ : ℂ) * (Real.exp (N * v) : ℂ))‖ := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    set φ : ℝ := min (θ k) (2 * Real.pi - θ k)
    have hθ_pos : 0 < θ k := by dsimp [θ]; positivity
    have hθ_lt : θ k < 2 * Real.pi := by
      dsimp [θ]; rw [div_lt_iff₀ hNpos]
      have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
      nlinarith [Real.pi_pos]
    have hφ_mem : φ ∈ Icc (0 : ℝ) Real.pi := ⟨le_min hθ_pos.le (by linarith), by
      rcases le_total (θ k) Real.pi with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)⟩
    have hcos_φ : Real.cos (θ k) = Real.cos φ := by
      dsimp [φ]
      rcases le_total (θ k) (2 * Real.pi - θ k) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, Real.cos_two_pi_sub]
    have hnorm_sq : ‖a k‖ ^ 2 - Real.exp (2 * v) = 2 * Real.exp u * (Real.cos φ - Real.cos θ₀) := by
      dsimp [a]; rw [norm_one_add_exp_sq_eq u (θ k), hcos_φ, hcosθ₀]
      dsimp [r]; field_simp [heu.ne']; ring
    by_cases hnear : |φ - θ₀| < Real.pi / (N : ℝ)
    · have hre_sign : sgn b₁ * ((a k) ^ N).re ≤ 0 := by
        have hex_mem : ∃ k' ∈ S_half, ((a k) ^ N).re = ((a k') ^ N).re := by
          rcases le_total (θ k) Real.pi with hle | hgt
          · rw [show φ = θ k from min_eq_left (by linarith)] at hnear
            exact ⟨k, Finset.mem_filter.mpr ⟨hk, hle, hnear⟩, rfl⟩
          · have hφeq : φ = 2 * Real.pi - θ k := min_eq_right (by linarith)
            have hθm : θ (N - 1 - k) = 2 * Real.pi - θ k := by
              dsimp [θ]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
              field_simp [hNpos.ne']; ring
            exact ⟨N - 1 - k, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), by linarith, by rwa [hθm, ← hφeq]⟩,
              by rw [hmirror k hkN, ← map_pow, Complex.conj_re]⟩
        obtain ⟨k', hk', hre_eq⟩ := hex_mem
        have hne_S : S_half.Nonempty := ⟨k', hk'⟩
        have hk'_eq : k' = hne_S.choose :=
          Finset.card_le_one.mp hcard_half k' hk' hne_S.choose hne_S.choose_spec
        rw [hre_eq, hk'_eq]
        by_cases hre0 : 0 ≤ ((a hne_S.choose) ^ N).re
        · rw [hb₁_pos (by simp [wantPos, hne_S, hre0])]; linarith
        · push Not at hre0; rw [hb₁_neg (by simp [wantPos, hne_S, hre0.not_ge])]; linarith
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (pow_nonneg (lt_of_lt_of_le hev (le_max_left _ _)).le N)).trans
        (near_factor_lower_bound hNpos hsgn_abs hre_sign hnorm_sq hnear)
    · push Not at hnear
      have ha_top : ‖a k‖ ≤ 1 + Real.exp u := (norm_add_le _ _).trans (by
        rw [norm_one, Complex.norm_exp]; simp [Complex.mul_re])
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (pow_nonneg (lt_of_lt_of_le hev (le_max_left _ _)).le N)).trans
        (far_factor_lower_bound hNpos hc_cos_pos hsgn_abs ha_top hnorm_sq (hc_cos φ hφ_mem) hnear)
  have hdet_lower : κ ^ N * ∏ k ∈ Finset.range N, (max (Real.exp v) ‖a k‖) ^ N ≤
      ‖torusKasteleynDet N b₁ true u v‖ := by
    rw [torusKasteleynDet_eq_prod_1d hN, norm_prod]
    have hconst : κ ^ N = ∏ _k ∈ Finset.range N, κ := by rw [Finset.prod_const, Finset.card_range]
    rw [hconst, ← Finset.prod_mul_distrib]
    gcongr with k hk
    have hsgn_eq : (-1 : ℂ) ^ N * (if b₁ then (-1 : ℂ) else 1) * (if true then (-1 : ℂ) else 1) *
        (Real.exp (N * v) : ℂ) = (sgn b₁ : ℂ) * (Real.exp (N * v) : ℂ) := by
      dsimp [sgn]; cases b₁ <;> (simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring)
    rw [twist_mul_exp_eq N true u k, hsgn_eq]
    exact hdet_factor k hk
  have hZ_lower := hdet_lower.trans (norm_torusKasteleynDet_le_torusPartitionFn hN b₁ true u v)
  have hprod_pos : 0 < ∏ k ∈ Finset.range N, (max (Real.exp v) ‖a k‖) ^ N :=
    Finset.prod_pos fun k _ ↦ pow_pos (lt_of_lt_of_le hev (le_max_left _ _)) N
  have hlog := Real.log_le_log (mul_pos (pow_pos hκ_pos N) hprod_pos) hZ_lower
  rw [Real.log_mul (pow_pos hκ_pos N).ne' hprod_pos.ne', Real.log_pow,
    Real.log_prod fun k _ ↦ (pow_pos (lt_of_lt_of_le hev (le_max_left _ _)) N).ne'] at hlog
  have hsum_eq : ∑ k ∈ Finset.range N, Real.log ((max (Real.exp v) ‖a k‖) ^ N) =
      (N : ℝ) * ∑ k ∈ Finset.range N, ronkinIntegrandAux u v (θ k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.log_pow,
      log_max_exp_norm_eq_ronkinIntegrandAux]
  rw [hsum_eq] at hlog
  have hdiv := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 by positivity)
  rw [show (1 / (N : ℝ) ^ 2) * ((N : ℝ) * Real.log κ +
        (N : ℝ) * ∑ k ∈ Finset.range N, ronkinIntegrandAux u v (θ k)) =
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ronkinIntegrandAux u v (θ k) +
        Real.log κ / (N : ℝ) by field_simp [hNpos.ne']; ring] at hdiv
  have hC : -(max 0 (-Real.log κ)) / (N : ℝ) ≤ Real.log κ / (N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [le_max_right (0 : ℝ) (-Real.log κ)]) hNpos.le
  dsimp only [θ] at hdiv
  rw [neg_div] at hC
  linarith

/-- **Toroidal free-energy limit**: for all `(u, v) : ℝ × ℝ`, the scaled log toroidal partition
function converges to the Ronkin function `lozengeRonkin u v`:
`(1 / N²) * log (torusPartitionFn N u v) → lozengeRonkin u v` as `N → ∞`. -/
theorem tendsto_torusFreeEnergy (u v : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * Real.log (torusPartitionFn N u v))
      atTop (𝓝 (lozengeRonkin u v)) := by
  have hR0 : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
      ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + 0) / (N : ℝ)))
      atTop (𝓝 (lozengeRonkin u v)) := by
    rw [lozengeRonkin_eq_avg_ronkinIntegrandAux u v]
    exact tendsto_riemannSum_of_continuous (continuous_ronkinIntegrandAux u v) 0 le_rfl zero_le_one
  have hR1 : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
      ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + (1 / 2 : ℝ)) / (N : ℝ)))
      atTop (𝓝 (lozengeRonkin u v)) := by
    rw [lozengeRonkin_eq_avg_ronkinIntegrandAux u v]
    exact tendsto_riemannSum_of_continuous (continuous_ronkinIntegrandAux u v) (1 / 2)
      (by norm_num) (by norm_num)
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper_lim : Tendsto (fun N : ℕ ↦ Real.log 2 / (N : ℝ) ^ 2 + Real.log 2 / (N : ℝ) +
      max ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
            ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + 0) / (N : ℝ)))
          ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
            ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + (1 / 2 : ℝ)) / (N : ℝ))))
      atTop (𝓝 (lozengeRonkin u v)) := by
    have h1 : Tendsto (fun N : ℕ ↦ Real.log 2 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, inv_pow] using (tendsto_const_nhds (x := Real.log 2)).mul (hinv.pow 2)
    have h2 : Tendsto (fun N : ℕ ↦ Real.log 2 / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log 2)).mul hinv
    simpa using (h1.add h2).add (hR0.max hR1)
  have hupper_ev : ∀ᶠ N : ℕ in atTop,
      (1 / (N : ℝ) ^ 2) * Real.log (torusPartitionFn N u v) ≤
      Real.log 2 / (N : ℝ) ^ 2 + Real.log 2 / (N : ℝ) +
      max ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
            ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + 0) / (N : ℝ)))
          ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
            ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + (1 / 2 : ℝ)) / (N : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have : NeZero N := ⟨by omega⟩
    exact torusFreeEnergy_upper_bound hN u v
  by_cases h1 : Real.exp u + Real.exp v ≤ 1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ hupper_ev
    rw [lozengeRonkin_eq_zero_of_exp_add_exp_le_one h1]
    filter_upwards [eventually_ge_atTop 2] with N hN
    have : NeZero N := ⟨by omega⟩
    exact mul_nonneg (by positivity) (Real.log_nonneg (one_le_torusPartitionFn hN u v))
  · push Not at h1
    by_cases h2 : 1 + Real.exp v ≤ Real.exp u
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ hupper_ev
      rw [lozengeRonkin_eq_fst_of_one_add_exp_le_exp h2]
      filter_upwards [eventually_ge_atTop 2] with N hN
      have : NeZero N := ⟨by omega⟩
      have hlog := Real.log_le_log (Real.exp_pos _) (exp_mul_sq_le_torusPartitionFn_fst hN u v)
      rw [Real.log_exp] at hlog
      have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      calc u = (1 / (N : ℝ) ^ 2) * (u * (N : ℝ) ^ 2) := by field_simp [hN2.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
    · push Not at h2
      by_cases h3 : 1 + Real.exp u ≤ Real.exp v
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ hupper_ev
        rw [lozengeRonkin_eq_snd_of_one_add_exp_le_exp h3]
        filter_upwards [eventually_ge_atTop 2] with N hN
        have : NeZero N := ⟨by omega⟩
        have hlog := Real.log_le_log (Real.exp_pos _) (exp_mul_sq_le_torusPartitionFn_snd hN u v)
        rw [Real.log_exp] at hlog
        have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
        calc v = (1 / (N : ℝ) ^ 2) * (v * (N : ℝ) ^ 2) := by field_simp [hN2.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
      · push Not at h3
        obtain ⟨C, hC⟩ := torusFreeEnergy_lower_bound_liquid (mem_liquidAmoeba.mpr ⟨h1, h2, h3⟩)
        have hlower_lim : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
            ronkinIntegrandAux u v (2 * Real.pi * ((k : ℝ) + (1 / 2 : ℝ)) / (N : ℝ)) -
            C / (N : ℝ)) atTop (𝓝 (lozengeRonkin u v)) := by
          have hC0 : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul hinv
          simpa using hR1.sub hC0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ hupper_ev
        filter_upwards [eventually_ge_atTop 2] with N hN
        have : NeZero N := ⟨by omega⟩
        exact hC N hN

/-! ### 3. Fixed-Slope Torus Entropy Upper and Lower Bounds -/

/-- Markov tilting upper bound: for all `N ≥ 1`, `c₁ c₂ : ℕ`, and `u v : ℝ`,
`torusFixedCount N c₁ c₂ * exp (u * c₁ + v * c₂) ≤ torusPartitionFn N u v`. -/
theorem torusFixedCount_mul_exp_le_torusPartitionFn {N : ℕ} [NeZero N] (c₁ c₂ : ℕ) (u v : ℝ) :
    (torusFixedCount N c₁ c₂ : ℝ) * Real.exp (u * (c₁ : ℝ) + v * (c₂ : ℝ)) ≤
      torusPartitionFn N u v := by
  classical
  rw [torusFixedCount_of_neZero, torusPartitionFn_of_neZero, Fintype.card_subtype]
  let S : Finset (TorusDimerCovering N) :=
    Finset.univ.filter fun M ↦ typeICount M = c₁ ∧ typeIICount M = c₂
  calc (S.card : ℝ) * Real.exp (u * (c₁ : ℝ) + v * (c₂ : ℝ))
      = ∑ _M ∈ S, Real.exp (u * (c₁ : ℝ) + v * (c₂ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ M ∈ S, Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)) :=
        Finset.sum_congr rfl fun M hM ↦ by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hM).2; rw [h1, h2]
    _ ≤ ∑ M : TorusDimerCovering N,
          Real.exp (u * (typeICount M : ℝ) + v * (typeIICount M : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ (Real.exp_pos _).le

/-- Exact decomposition of `torusPartitionFn N u v` by fixed type-I and type-II counts (`N ≥ 2`). -/
theorem torusPartitionFn_eq_sum_torusFixedCount {N : ℕ} [NeZero N] (hN : 2 ≤ N) (u v : ℝ) :
    torusPartitionFn N u v =
      ∑ c₁ ∈ Finset.range (N ^ 2 + 1), ∑ c₂ ∈ Finset.range (N ^ 2 + 1),
        (torusFixedCount N c₁ c₂ : ℝ) * Real.exp (u * (c₁ : ℝ) + v * (c₂ : ℝ)) := by
  classical
  rw [torusPartitionFn_of_neZero, ← Finset.sum_product']
  have hmaps : ∀ M ∈ (Finset.univ : Finset (TorusDimerCovering N)),
      (typeICount M, typeIICount M) ∈
        Finset.range (N ^ 2 + 1) ×ˢ Finset.range (N ^ 2 + 1) := fun M _ ↦ by
    have hsum := typeICount_add_typeIICount_add_typeIIICount hN M
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [torusFixedCount_of_neZero, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun M : TorusDimerCovering N ↦
      (typeICount M, typeIICount M) = c) =
      Finset.univ.filter fun M : TorusDimerCovering N ↦
        typeICount M = c.1 ∧ typeIICount M = c.2 := by ext M; simp [Prod.ext_iff]
  rw [hfilt, Finset.sum_congr rfl fun M hM ↦ by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hM).2; rw [h1, h2], Finset.sum_const, nsmul_eq_mul]

private lemma isCompact_closedSlopeTriangle : IsCompact closedSlopeTriangle :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closedSlopeTriangle fun p hp ↦ by
    rw [mem_closedSlopeTriangle] at hp
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩

/-- **Uniform fixed-slope torus entropy upper bound**: for every `ε > 0`, eventually for all `N`
and every `(c₁, c₂)` with `0 < torusFixedCount N c₁ c₂`,
`(1 / N²) * log (torusFixedCount N c₁ c₂) ≤ lozengeSurfaceTension (1 - c₁ / N², -c₂ / N²) + ε`. -/
theorem eventually_torusFixedCount_log_le_surfaceTension {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ c₁ c₂ : ℕ, 0 < torusFixedCount N c₁ c₂ →
      (1 / (N : ℝ) ^ 2) * Real.log (torusFixedCount N c₁ c₂ : ℝ) ≤
        lozengeSurfaceTension (1 - (c₁ : ℝ) / (N : ℝ) ^ 2, -((c₂ : ℝ) / (N : ℝ) ^ 2)) + ε := by
  classical
  have hcover : ∀ p ∈ closedSlopeTriangle,
      ∃ (u v : ℝ) (U : Set (ℝ × ℝ)), IsOpen U ∧ p ∈ U ∧
        ∀ q ∈ U, lozengeRonkin u v - (1 - q.1) * u - (-q.2) * v <
          lozengeSurfaceTension q + 2 * ε / 3 := by
    intro p hp
    set S : Set ℝ := {r : ℝ | ∃ u v : ℝ, r = lozengeRonkin u v - (1 - p.1) * u - (-p.2) * v}
    have hlt : sInf S < lozengeSurfaceTension p + ε / 3 := by
      rw [← lozengeSurfaceTension_eq_sInf_lozengeRonkin hp]; linarith
    have hSne : S.Nonempty := ⟨lozengeRonkin 0 0 - (1 - p.1) * 0 - (-p.2) * 0, 0, 0, rfl⟩
    obtain ⟨r, ⟨u, v, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hSne hlt
    let U : Set (ℝ × ℝ) := {q : ℝ × ℝ |
      lozengeRonkin u v - (1 - q.1) * u - (-q.2) * v < lozengeSurfaceTension q + 2 * ε / 3}
    exact ⟨u, v, U, isOpen_lt (by fun_prop) (continuous_lozengeSurfaceTension.add continuous_const),
      by dsimp [U]; linarith, fun _ hq ↦ hq⟩
  choose uOf vOf UOf hU_open hU_mem hU_bd using fun p : closedSlopeTriangle ↦ hcover p.1 p.2
  obtain ⟨t, ht⟩ :=
    isCompact_closedSlopeTriangle.elim_finite_subcover (fun p : closedSlopeTriangle ↦
    UOf p) (fun p ↦ hU_open p) (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, hU_mem ⟨p, hp⟩⟩)
  have hev_all : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ ∀ p ∈ t,
      (1 / (N : ℝ) ^ 2) * Real.log (torusPartitionFn N (uOf p) (vOf p)) ≤
        lozengeRonkin (uOf p) (vOf p) + ε / 3 :=
    (eventually_ge_atTop 2).and ((Filter.eventually_all_finset t).mpr fun p _ ↦
      ((tendsto_order.mp (tendsto_torusFreeEnergy (uOf p) (vOf p))).2
        (lozengeRonkin (uOf p) (vOf p) + ε / 3) (by linarith)).mono fun _ h ↦ h.le)
  filter_upwards [hev_all] with N ⟨hN2, hN_free⟩ c₁ c₂ hpos
  have : NeZero N := ⟨by omega⟩
  have hpos' : 0 < Fintype.card {M : TorusDimerCovering N //
      typeICount M = c₁ ∧ typeIICount M = c₂} := by rwa [← torusFixedCount_of_neZero N c₁ c₂]
  obtain ⟨⟨M, hM1, hM2⟩⟩ := Fintype.card_pos_iff.mp hpos'
  set q : ℝ × ℝ := (1 - (c₁ : ℝ) / (N : ℝ) ^ 2, -((c₂ : ℝ) / (N : ℝ) ^ 2))
  have hq_mem : q ∈ closedSlopeTriangle := by
    have hmq := torusSlope_mem_closedSlopeTriangle hN2 M
    rwa [torusSlope_def, hM1, hM2] at hmq
  obtain ⟨p, hp_t, hq_U⟩ := mem_iUnion₂.mp (ht hq_mem)
  have hlog := Real.log_le_log (mul_pos (Nat.cast_pos.mpr hpos) (Real.exp_pos _))
    (torusFixedCount_mul_exp_le_torusPartitionFn (N := N) c₁ c₂ (uOf p) (vOf p))
  rw [Real.log_mul (Nat.cast_pos.mpr hpos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hdiv : (1 / (N : ℝ) ^ 2) * Real.log (torusFixedCount N c₁ c₂ : ℝ) +
      ((1 - q.1) * uOf p + (-q.2) * vOf p) ≤
      (1 / (N : ℝ) ^ 2) * Real.log (torusPartitionFn N (uOf p) (vOf p)) := by
    have hlin : (1 / (N : ℝ) ^ 2) * (uOf p * (c₁ : ℝ) + vOf p * (c₂ : ℝ)) =
        (1 - q.1) * uOf p + (-q.2) * vOf p := by dsimp [q]; field_simp [hN2pos.ne']; ring
    have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 by positivity)
    rwa [mul_add, hlin] at this
  linarith [hN_free p hp_t, hU_bd p q hq_U]

private lemma strict_gap_off_ball {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle)
    {δ : ℝ} (hδ : 0 < δ) :
    let u := Real.log (Real.sin (Real.pi * (1 - p.1)) / Real.sin (Real.pi * (p.1 + p.2)))
    let v := Real.log (Real.sin (-Real.pi * p.2) / Real.sin (Real.pi * (p.1 + p.2)))
    ∃ η > 0, ∀ q ∈ closedSlopeTriangle, δ ≤ ‖q - p‖ →
      lozengeSurfaceTension q + (1 - q.1) * u + (-q.2) * v ≤ lozengeRonkin u v - η := by
  intro u v
  let K : Set (ℝ × ℝ) := closedSlopeTriangle \ Metric.ball p δ
  have hK_comp : IsCompact K := isCompact_closedSlopeTriangle.diff Metric.isOpen_ball
  let gap : ℝ × ℝ → ℝ := fun q ↦
    lozengeRonkin u v - (lozengeSurfaceTension q + (1 - q.1) * u + (-q.2) * v)
  have hgap_pos : ∀ q ∈ K, 0 < gap q := fun q ⟨hq_tri, hq_out⟩ ↦ by
    have hne : q ≠ p := fun h ↦ hq_out (h ▸ Metric.mem_ball_self hδ)
    refine sub_pos.mpr
      (lt_of_le_of_ne (lozengeSurfaceTension_add_linear_le_lozengeRonkin u v hq_tri) fun heq ↦ ?_)
    have hmid : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p ∈ liquidSlopeTriangle :=
      convex_comb_mem_liquidSlopeTriangle hq_tri hp (by norm_num) (by norm_num) (by norm_num)
    have hstrict := lozengeSurfaceTension_strict_concave_of_comb_mem_liquidSlopeTriangle
      hq_tri (liquidSlopeTriangle_subset_closedSlopeTriangle hp) hne (by norm_num) (by norm_num)
      (by norm_num) hmid
    have hdu := lozengeRonkin_eq_surfaceTension_add_linear hp
    dsimp only at hdu
    have hmid_le := lozengeSurfaceTension_add_linear_le_lozengeRonkin u v
      (liquidSlopeTriangle_subset_closedSlopeTriangle hmid)
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hmid_le
    linarith
  by_cases hKe : K.Nonempty
  · have hcont : Continuous gap :=
      continuous_const.sub ((continuous_lozengeSurfaceTension.add (by fun_prop)).add (by fun_prop))
    obtain ⟨q₀, hq₀_K, hq₀_min⟩ := hK_comp.exists_isMinOn hKe hcont.continuousOn
    refine ⟨gap q₀, hgap_pos q₀ hq₀_K, fun q hq_tri hq_dist ↦ ?_⟩
    have hmin := hq₀_min ⟨hq_tri, by simp [Metric.mem_ball, dist_eq_norm, hq_dist]⟩
    dsimp [gap] at hmin; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKe
    refine ⟨1, one_pos, fun q hq_tri hq_dist ↦ False.elim ?_⟩
    have hq_K : q ∈ K := ⟨hq_tri, by simp [Metric.mem_ball, dist_eq_norm, hq_dist]⟩
    rwa [hKe] at hq_K

private lemma tendsto_log_poly_div_sq :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * Real.log (2 * (((N : ℝ) ^ 2 + 1) ^ 2)))
      atTop (𝓝 0) := by
  have hlog_le : ∀ᶠ N : ℕ in atTop,
      (0 : ℝ) ≤ (1 / (N : ℝ) ^ 2) * Real.log (2 * (((N : ℝ) ^ 2 + 1) ^ 2)) ∧
      (1 / (N : ℝ) ^ 2) * Real.log (2 * (((N : ℝ) ^ 2 + 1) ^ 2)) ≤ 8 / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    refine ⟨mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith)), ?_⟩
    have hbound : 2 * (((N : ℝ) ^ 2 + 1) ^ 2) ≤ (2 * (N : ℝ)) ^ 4 := by
      have : (N : ℝ) ^ 2 + 1 ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hlog1 : Real.log (2 * (((N : ℝ) ^ 2 + 1) ^ 2)) ≤ 4 * Real.log (2 * (N : ℝ)) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hbound
    have hlog2 : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (N : ℝ))]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h8N : Real.log (2 * (((N : ℝ) ^ 2 + 1) ^ 2)) ≤ 8 * (N : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_left h8N (by positivity)).trans_eq (by field_simp [hNpos.ne'])
  have h8 : Tendsto (fun N : ℕ ↦ (8 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (8 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8
    (hlog_le.mono fun _ h ↦ h.1) (hlog_le.mono fun _ h ↦ h.2)

/-- **Fixed-slope torus entropy lower bound for liquid slopes**: for every interior slope
`p ∈ liquidSlopeTriangle`, every radius `δ > 0`, and every tolerance `ε > 0`, eventually for all
`N` there exist counts `(c₁, c₂)` whose slope lies within `δ` of `p` and whose log-cardinality
density is at least `lozengeSurfaceTension p - ε`. -/
theorem eventually_exists_torusFixedCount_ge_surfaceTension {p : ℝ × ℝ}
    (hp : p ∈ liquidSlopeTriangle) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ c₁ c₂ : ℕ,
      ‖(1 - (c₁ : ℝ) / (N : ℝ) ^ 2, -((c₂ : ℝ) / (N : ℝ) ^ 2)) - p‖ < δ ∧
      lozengeSurfaceTension p - ε ≤ (1 / (N : ℝ) ^ 2) * Real.log (torusFixedCount N c₁ c₂ : ℝ) := by
  classical
  set u : ℝ := Real.log (Real.sin (Real.pi * (1 - p.1)) / Real.sin (Real.pi * (p.1 + p.2)))
  set v : ℝ := Real.log (Real.sin (-Real.pi * p.2) / Real.sin (Real.pi * (p.1 + p.2)))
  have hdu : lozengeRonkin u v = lozengeSurfaceTension p + (1 - p.1) * u + (-p.2) * v :=
    lozengeRonkin_eq_surfaceTension_add_linear hp
  set δ' : ℝ := min δ (ε / (4 * (|u| + |v| + 1)))
  have hδ'_pos : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨η, hη_pos, hη⟩ := strict_gap_off_ball hp hδ'_pos
  set γ : ℝ := min (η / 4) (ε / 4)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by linarith)
  have hev_upper := eventually_torusFixedCount_log_le_surfaceTension hγ_pos
  have hev_free : ∀ᶠ N : ℕ in atTop,
      lozengeRonkin u v - γ ≤ (1 / (N : ℝ) ^ 2) * Real.log (torusPartitionFn N u v) :=
    ((tendsto_order.mp (tendsto_torusFreeEnergy u v)).1 (lozengeRonkin u v - γ)
      (by linarith)).mono fun _ h ↦ h.le
  have hev_poly : ∀ᶠ N : ℕ in atTop,
      (1 / (N : ℝ) ^ 2) * Real.log (2 * (((N : ℝ) ^ 2 + 1) ^ 2)) ≤ γ :=
    ((tendsto_order.mp tendsto_log_poly_div_sq).2 γ hγ_pos).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 2, hev_upper, hev_free, hev_poly] with
    N hN2 hN_up hN_free hN_poly
  have : NeZero N := ⟨by omega⟩
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  let slopeOf : ℕ × ℕ → ℝ × ℝ := fun c ↦
    (1 - (c.1 : ℝ) / (N : ℝ) ^ 2, -((c.2 : ℝ) / (N : ℝ) ^ 2))
  let term : ℕ × ℕ → ℝ := fun c ↦
    (torusFixedCount N c.1 c.2 : ℝ) * Real.exp (u * (c.1 : ℝ) + v * (c.2 : ℝ))
  let Grid : Finset (ℕ × ℕ) := Finset.range (N ^ 2 + 1) ×ˢ Finset.range (N ^ 2 + 1)
  let Near : Finset (ℕ × ℕ) := Grid.filter fun c ↦ ‖slopeOf c - p‖ < δ'
  let Far : Finset (ℕ × ℕ) := Grid.filter fun c ↦ ¬ (‖slopeOf c - p‖ < δ')
  have hGrid_card : Grid.card = (N ^ 2 + 1) ^ 2 := by
    dsimp [Grid]; rw [Finset.card_product, Finset.card_range]; ring
  have hZ_split : torusPartitionFn N u v = (∑ c ∈ Near, term c) + ∑ c ∈ Far, term c := by
    rw [torusPartitionFn_eq_sum_torusFixedCount hN2 u v, ← Finset.sum_product']
    exact (Finset.sum_filter_add_sum_filter_not Grid (fun c ↦ ‖slopeOf c - p‖ < δ') term).symm
  have hZ_ge : Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - γ)) ≤ torusPartitionFn N u v := by
    have h1 : (N : ℝ) ^ 2 * (lozengeRonkin u v - γ) ≤ Real.log (torusPartitionFn N u v) := by
      have := mul_le_mul_of_nonneg_left hN_free hN2pos.le
      rwa [← mul_assoc, mul_one_div_cancel hN2pos.ne', one_mul] at this
    exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (torusPartitionFn_pos N u v))
  have hpoly_bound : 2 * (((N : ℝ) ^ 2 + 1) ^ 2) ≤ Real.exp ((N : ℝ) ^ 2 * γ) := by
    have h1 : Real.log (2 * (((N : ℝ) ^ 2 + 1) ^ 2)) ≤ (N : ℝ) ^ 2 * γ := by
      have := mul_le_mul_of_nonneg_left hN_poly hN2pos.le
      rwa [← mul_assoc, mul_one_div_cancel hN2pos.ne', one_mul] at this
    exact (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h1)
  have hfar_term : ∀ c ∈ Far,
      term c ≤ Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - η + γ)) := fun c hc ↦ by
    by_cases hcnt : torusFixedCount N c.1 c.2 = 0
    · dsimp [term]; rw [hcnt, Nat.cast_zero, zero_mul]; exact (Real.exp_pos _).le
    · have hpos : 0 < torusFixedCount N c.1 c.2 := Nat.pos_of_ne_zero hcnt
      have hpos' : 0 < Fintype.card {M : TorusDimerCovering N //
          typeICount M = c.1 ∧ typeIICount M = c.2} := by
            rwa [← torusFixedCount_of_neZero N c.1 c.2]
      obtain ⟨⟨M, hM1, hM2⟩⟩ := Fintype.card_pos_iff.mp hpos'
      have hq_tri : slopeOf c ∈ closedSlopeTriangle := by
        have := torusSlope_mem_closedSlopeTriangle hN2 M; rwa [torusSlope_def, hM1, hM2] at this
      have hgap := hη (slopeOf c) hq_tri (not_lt.mp (Finset.mem_filter.mp hc).2)
      have hlog_le : Real.log (torusFixedCount N c.1 c.2 : ℝ) ≤
          (N : ℝ) ^ 2 * (lozengeSurfaceTension (slopeOf c) + γ) := by
        have := mul_le_mul_of_nonneg_left (hN_up c.1 c.2 hpos) hN2pos.le
        rwa [← mul_assoc, mul_one_div_cancel hN2pos.ne', one_mul] at this
      have hlin_eq : u * (c.1 : ℝ) + v * (c.2 : ℝ) =
          (N : ℝ) ^ 2 * ((1 - (slopeOf c).1) * u + (-(slopeOf c).2) * v) := by
        dsimp [slopeOf]; field_simp [hN2pos.ne']; ring
      dsimp [term]
      rw [← Real.exp_log (Nat.cast_pos.mpr hpos), ← Real.exp_add, hlin_eq]
      exact Real.exp_le_exp.mpr (by nlinarith)
  have hfar_sum : ∑ c ∈ Far, term c ≤ (1 / 2 : ℝ) * torusPartitionFn N u v := by
    have hcard_le : (Far.card : ℝ) ≤ ((N : ℝ) ^ 2 + 1) ^ 2 := by
      have h1 : Far.card ≤ (N ^ 2 + 1) ^ 2 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hGrid_card
      exact_mod_cast h1
    have h3γ : 3 * γ ≤ η := by linarith [min_le_left (η / 4) (ε / 4)]
    calc ∑ c ∈ Far, term c
        ≤ (Far.card : ℝ) * Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - η + γ)) :=
          (Finset.sum_le_sum hfar_term).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ((1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ 2 * γ)) *
            Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - η + γ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - η + 2 * γ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - γ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      _ ≤ (1 / 2 : ℝ) * torusPartitionFn N u v :=
          mul_le_mul_of_nonneg_left hZ_ge (by positivity)
  have hnear_sum : (1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - γ)) ≤
      ∑ c ∈ Near, term c := by linarith [hZ_split, hfar_sum, hZ_ge]
  have hnear_ne : Near.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hnear_sum
    linarith [Real.exp_pos ((N : ℝ) ^ 2 * (lozengeRonkin u v - γ))]
  obtain ⟨c₀, hc₀_near, hc₀_max⟩ := Finset.exists_max_image Near term hnear_ne
  have hnear_card : (Near.card : ℝ) ≤ ((N : ℝ) ^ 2 + 1) ^ 2 := by
    have h1 : Near.card ≤ (N ^ 2 + 1) ^ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hGrid_card
    exact_mod_cast h1
  have hterm_ge : Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - 2 * γ)) ≤ term c₀ := by
    have hsum_le : ∑ c ∈ Near, term c ≤ (Near.card : ℝ) * term c₀ :=
      (Finset.sum_le_sum hc₀_max).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hterm_pos : 0 < term c₀ := by
      have : (0 : ℝ) < (Near.card : ℝ) := Nat.cast_pos.mpr hnear_ne.card_pos
      nlinarith [Real.exp_pos ((N : ℝ) ^ 2 * (lozengeRonkin u v - γ))]
    have h1 : (1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - γ)) ≤
        (((N : ℝ) ^ 2 + 1) ^ 2) * term c₀ :=
      hnear_sum.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hnear_card hterm_pos.le))
    have h2 : Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - γ)) ≤
        Real.exp ((N : ℝ) ^ 2 * γ) * term c₀ :=
      (show _ ≤ 2 * (((N : ℝ) ^ 2 + 1) ^ 2) * term c₀ by linarith).trans
        (mul_le_mul_of_nonneg_right hpoly_bound hterm_pos.le)
    calc Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - 2 * γ))
        = Real.exp (-((N : ℝ) ^ 2 * γ)) * Real.exp ((N : ℝ) ^ 2 * (lozengeRonkin u v - γ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((N : ℝ) ^ 2 * γ)) * (Real.exp ((N : ℝ) ^ 2 * γ) * term c₀) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = term c₀ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hcnt_pos : (0 : ℝ) < (torusFixedCount N c₀.1 c₀.2 : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (torusFixedCount N c₀.1 c₀.2 : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    dsimp [term] at hterm_ge; rw [h0, zero_mul] at hterm_ge
    linarith [Real.exp_pos ((N : ℝ) ^ 2 * (lozengeRonkin u v - 2 * γ))]
  have hc₀_dist : ‖slopeOf c₀ - p‖ < δ' := (Finset.mem_filter.mp hc₀_near).2
  refine ⟨c₀.1, c₀.2, lt_of_lt_of_le hc₀_dist (min_le_left _ _), ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos _) hterm_ge
  rw [Real.log_exp] at hlog; dsimp only [term] at hlog
  rw [Real.log_mul hcnt_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    show u * (c₀.1 : ℝ) + v * (c₀.2 : ℝ) =
      (N : ℝ) ^ 2 * ((1 - (slopeOf c₀).1) * u + (-(slopeOf c₀).2) * v) by
      dsimp [slopeOf]; field_simp [hN2pos.ne']; ring] at hlog
  have hdiv : lozengeRonkin u v - 2 * γ ≤
      (1 / (N : ℝ) ^ 2) * Real.log (torusFixedCount N c₀.1 c₀.2 : ℝ) +
      ((1 - (slopeOf c₀).1) * u + (-(slopeOf c₀).2) * v) := by
    have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 by positivity)
    rwa [mul_add, ← mul_assoc, one_div_mul_cancel hN2pos.ne', one_mul,
      ← mul_assoc, one_div_mul_cancel hN2pos.ne', one_mul] at this
  have hcoord1 : |(slopeOf c₀).1 - p.1| ≤ ‖slopeOf c₀ - p‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (slopeOf c₀ - p)
  have hcoord2 : |(slopeOf c₀).2 - p.2| ≤ ‖slopeOf c₀ - p‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le (slopeOf c₀ - p)
  have hlin_diff : ((1 - (slopeOf c₀).1) * u + (-(slopeOf c₀).2) * v) -
      ((1 - p.1) * u + (-p.2) * v) ≤ ε / 4 := by
    have hrew : ((1 - (slopeOf c₀).1) * u + (-(slopeOf c₀).2) * v) -
        ((1 - p.1) * u + (-p.2) * v) =
        -((slopeOf c₀).1 - p.1) * u - ((slopeOf c₀).2 - p.2) * v := by ring
    have hmul_δ : δ' * (|u| + |v| + 1) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [(by positivity : |u| + |v| + 1 ≠ 0)])
    have habs : |-((slopeOf c₀).1 - p.1) * u - ((slopeOf c₀).2 - p.2) * v| ≤
        ‖slopeOf c₀ - p‖ * (|u| + |v| + 1) := by
      have h1 := abs_sub (-((slopeOf c₀).1 - p.1) * u) (((slopeOf c₀).2 - p.2) * v)
      rw [abs_mul, abs_neg, abs_mul] at h1
      nlinarith [norm_nonneg (slopeOf c₀ - p), abs_nonneg u, abs_nonneg v]
    rw [hrew]
    exact (le_abs_self _).trans (habs.trans ((mul_le_mul_of_nonneg_right hc₀_dist.le
      (by positivity)).trans hmul_δ))
  have hγ_le : γ ≤ ε / 4 := min_le_right _ _
  linarith

/-! ### 4. Concrete Non-Degenerate `N = 2` Witnesses -/

/-- On the `2 × 2` torus, the unique toroidal dimer covering with `c₁ = c₂ = 0` is the all-type-III
identity covering. -/
theorem torusFixedCount_two_zero_zero : torusFixedCount 2 0 0 = 1 := by
  rw [torusFixedCount_of_neZero, Fintype.card_eq_one_iff]
  have hne := zmod_sub_one_ne_self_of_two_le (N := 2) (by decide)
  have h0_1 : typeICount (frozenTypeIIICovering 2) = 0 := by
    rw [typeICount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w _ h ↦ hne w.2 (congrArg Prod.snd h).symm
  have h0_2 : typeIICount (frozenTypeIIICovering 2) = 0 := by
    rw [typeIICount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w _ h ↦ hne w.2 (congrArg Prod.snd h).symm
  refine ⟨⟨frozenTypeIIICovering 2, h0_1, h0_2⟩, fun ⟨M, hM1, hM2⟩ ↦
    Subtype.ext (TorusDimerCovering.ext (Equiv.ext fun w ↦ ?_))⟩
  have hsum := typeICount_add_typeIICount_add_typeIIICount (N := 2) (by decide) M
  rw [hM1, hM2] at hsum
  have h3 : typeIIICount M = 4 := by omega
  rw [typeIIICount_def] at h3
  have hall : (Finset.univ.filter fun u : ZMod 2 × ZMod 2 ↦ M.perm u = u) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using h3)
  have hw : w ∈ Finset.univ.filter fun u : ZMod 2 × ZMod 2 ↦ M.perm u = u := by
    rw [hall]; exact Finset.mem_univ w
  exact (Finset.mem_filter.mp hw).2

/-- Concrete non-degenerate `N = 2` witness: `torusFixedCount 2 0 0 = 1`,
`2 ≤ torusPartitionFn 2 0 0`, and the exact even-`N` 4-determinant identity holds at `N = 2`. -/
private theorem torusPartitionFn_two_zero_zero_witness :
    torusFixedCount 2 0 0 = 1 ∧
      2 ≤ torusPartitionFn 2 0 0 ∧
      (torusPartitionFn 2 0 0 : ℂ) =
        (1 / 2 : ℂ) *
          (-torusKasteleynDet 2 false false 0 0 +
            torusKasteleynDet 2 false true 0 0 +
            torusKasteleynDet 2 true false 0 0 +
            torusKasteleynDet 2 true true 0 0) := by
  refine ⟨torusFixedCount_two_zero_zero, ?_,
    torusPartitionFn_eq_kasteleyn_combination_of_even (N := 2) (by decide) ⟨1, rfl⟩ 0 0⟩
  rw [torusPartitionFn_of_neZero]
  have hne : frozenTypeIIICovering 2 ≠ frozenTypeICovering 2 := fun h ↦ by
    have h0 := congrArg (fun M : TorusDimerCovering 2 ↦ (M.perm (0, 0)).2) h
    simp [frozenTypeIIICovering, frozenTypeICovering] at h0
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({frozenTypeIIICovering 2, frozenTypeICovering 2} :
      Finset (TorusDimerCovering 2)))
    (f := fun M : TorusDimerCovering 2 ↦
      Real.exp (0 * (typeICount M : ℝ) + 0 * (typeIICount M : ℝ)))
    (fun _ _ _ ↦ (Real.exp_pos _).le)
  rw [Finset.sum_pair hne] at hle
  have htwo : Real.exp (0 * (typeICount (frozenTypeIIICovering 2) : ℝ) +
      0 * (typeIICount (frozenTypeIIICovering 2) : ℝ)) +
      Real.exp (0 * (typeICount (frozenTypeICovering 2) : ℝ) +
      0 * (typeIICount (frozenTypeICovering 2) : ℝ)) = 2 := by norm_num
  linarith

end PaperLib.Combinatorics.LozengeTiling
