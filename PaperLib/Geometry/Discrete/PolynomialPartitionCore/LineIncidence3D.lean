module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.RuledSurfaceLines
public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.PachSharir

import PaperLib.Geometry.Discrete.PolynomialPartitionCore.HamSandwich
import PaperLib.Geometry.Discrete.PolynomialPartitionCore.SurfaceIncidenceDecomposition
import PaperLib.Geometry.Discrete.PolynomialPartitionCore.LineIncidenceRegimes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Guth–Katz 3D Line-Incidence Bound and Distinct-Distance Theorem

Develops the 3D line-incidence and distinct-distance core unconditionally under standard Lean
axioms:
1. `IsDoublyRuledConstraint` and `card_plane_richPointCount_le`: planar Szemerédi–Trotter
   rich-point bound for lines in a plane `H ⊆ ℝ³`, proved via
   `PachSharir.pach_sharir_real_irr_curve_incidences_core 1 2`.
2. `guth_katz_3d_line_incidences_core`: polynomial-partitioning Guth–Katz 3D line-incidence
   bound `O_B(n^{3/2} / k² + n / k)` for lines with at most `M ≤ B √n` lines in any plane or
   doubly-ruled quadric surface.
3. `sum_lineDegree_mul_sub_one_le` and `guth_katz_distinctDistances_core`: unconditional proof of
   the Guth–Katz `Ω(|P| / log |P|)` distinct-distance lower bound in `ℝ²`.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset Filter Set
open _root_.MvPolynomial (C X eval totalDegree totalDegree_mul_of_isDomain
  isUnit_iff_totalDegree_eq_zero totalDegree_eq_zero_iff_eq_C)
open AffineSubspace (vadd_mem_of_mem_direction vsub_mem_direction)

/-! ### 1. Doubly-Ruled Quadric Constraint and Planar Incidence Bound -/

/-- A finite line family `L` satisfies the doubly-ruled quadric constraint with parameter `M` if
every irreducible quadric surface `{y | eval y P = 0}` whose real lines do not all share a single
direction and split into two families of pairwise disjoint lines contains at most `M` lines
of `L`. -/
def IsDoublyRuledConstraint (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (M : ℕ) : Prop :=
  ∀ (P : MvPolynomial (Fin 3) ℝ), Irreducible P → P.totalDegree = 2 →
    (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
      ∀ ℓ ∈ linesInZeroLocus P, ℓ.direction = Submodule.span ℝ {v}) →
    (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
      (∀ ℓ ∈ linesInZeroLocus P, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
      (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
      (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
      (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
      (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
    ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0}],
    (L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0}).card ≤ M

/-- Definitional equality for `IsDoublyRuledConstraint`. -/
theorem isDoublyRuledConstraint_def (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (M : ℕ) :
    IsDoublyRuledConstraint L M =
      (∀ (P : MvPolynomial (Fin 3) ℝ), Irreducible P → P.totalDegree = 2 →
        (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
          ∀ ℓ ∈ linesInZeroLocus P, ℓ.direction = Submodule.span ℝ {v}) →
        (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
          (∀ ℓ ∈ linesInZeroLocus P, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
          (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
          (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
          (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
          (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
        ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0}],
        (L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0}).card ≤ M) := by
  unfold IsDoublyRuledConstraint; rfl

/-- Characterization of `IsDoublyRuledConstraint`. -/
theorem isDoublyRuledConstraint_iff (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (M : ℕ) :
    IsDoublyRuledConstraint L M ↔
      (∀ (P : MvPolynomial (Fin 3) ℝ), Irreducible P → P.totalDegree = 2 →
        (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
          ∀ ℓ ∈ linesInZeroLocus P, ℓ.direction = Submodule.span ℝ {v}) →
        (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
          (∀ ℓ ∈ linesInZeroLocus P, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
          (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
          (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
          (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
          (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
        ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0}],
        (L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0}).card ≤ M) := by
  unfold IsDoublyRuledConstraint; exact Iff.rfl

private lemma irreducible_of_totalDegree_eq_one {d : ℕ} {g : MvPolynomial (Fin d) ℝ}
    (hg : g.totalDegree = 1) : Irreducible g := by
  have hg0 : g ≠ 0 := fun h ↦ by rw [h, MvPolynomial.totalDegree_zero] at hg; omega
  refine ⟨fun hu ↦ by rw [(isUnit_iff_totalDegree_eq_zero hg0).mp hu] at hg; omega,
    fun {a b} hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hg0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hg0)
  have hd : a.totalDegree + b.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, hg]
  rcases Nat.eq_zero_or_pos a.totalDegree with ha | ha
  · exact Or.inl ((isUnit_iff_totalDegree_eq_zero ha0).mpr ha)
  · have hb : b.totalDegree = 0 := by omega
    exact Or.inr ((isUnit_iff_totalDegree_eq_zero hb0).mpr hb)

private lemma plane_line_isIrredAlgebraicPlaneCurve
    (p₂ v₂ : Fin 2 → ℝ) (hv₂ : v₂ ≠ 0) :
    IsIrredAlgebraicPlaneCurve ℝ 1
      {y : Fin 2 → ℝ | ∃ t : ℝ, y = fun i ↦ p₂ i + t * v₂ i} := by
  let a : ℝ := -v₂ 1
  let b : ℝ := v₂ 0
  let c : ℝ := v₂ 1 * p₂ 0 - v₂ 0 * p₂ 1
  let g : MvPolynomial (Fin 2) ℝ := C a * X 0 + C b * X 1 + C c
  have hle : g.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp))))
      (by simp))
  have hg_deg : g.totalDegree = 1 := by
    by_contra hne
    have hg0 : g.totalDegree = 0 := by omega
    have hgC := totalDegree_eq_zero_iff_eq_C.mp hg0
    have hev (u : Fin 2 → ℝ) : eval u g = g.coeff 0 := by
      have := congrArg (eval u) hgC
      simpa only [MvPolynomial.eval_C] using this
    have ha0 : a = 0 := by
      have h1 := hev ![1, 0]; have h0 := hev ![0, 0]
      simp only [g, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h1 h0
      linarith
    have hb0 : b = 0 := by
      have h1 := hev ![0, 1]; have h0 := hev ![0, 0]
      simp only [g, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h1 h0
      linarith
    apply hv₂; ext i; simp only [Pi.zero_apply]
    fin_cases i
    · exact hb0
    · exact neg_eq_zero.mp ha0
  rw [isIrredAlgebraicPlaneCurve_iff]
  refine ⟨g, irreducible_of_totalDegree_eq_one hg_deg, hle, ?_⟩
  rw [MvPolynomial.zeroLocus_span]
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, MvPolynomial.aeval_eq_eval]
  have hev : eval y g = -v₂ 1 * (y 0 - p₂ 0) + v₂ 0 * (y 1 - p₂ 1) := by
    simp only [g, a, b, c, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  rw [hev]
  constructor
  · rintro ⟨t, rfl⟩; dsimp; ring
  · intro hz
    by_cases hv0 : v₂ 0 ≠ 0
    · refine ⟨(y 0 - p₂ 0) / v₂ 0, funext fun i ↦ ?_⟩
      fin_cases i
      · dsimp; rw [div_mul_cancel₀ _ hv0]; ring
      · dsimp
        have hcross : v₂ 0 * (y 1 - p₂ 1) = v₂ 1 * (y 0 - p₂ 0) := by linarith
        have heq : (y 1 - p₂ 1) = ((y 0 - p₂ 0) / v₂ 0) * v₂ 1 := by
          field_simp [hv0]; linarith
        linarith
    · have hv1 : v₂ 1 ≠ 0 := fun h1 ↦ hv₂ (funext fun i ↦ by
        fin_cases i <;> [exact not_ne_iff.mp hv0; exact h1])
      refine ⟨(y 1 - p₂ 1) / v₂ 1, funext fun i ↦ ?_⟩
      fin_cases i
      · dsimp
        have hcross : v₂ 1 * (y 0 - p₂ 0) = v₂ 0 * (y 1 - p₂ 1) := by linarith
        have heq : (y 0 - p₂ 0) = ((y 1 - p₂ 1) / v₂ 1) * v₂ 0 := by
          field_simp [hv1]; linarith
        linarith
      · dsimp; rw [div_mul_cancel₀ _ hv1]; ring

private lemma plane_curve_alg_bound {C : ℝ} (hC1 : 1 ≤ C) {S L_c k : ℝ}
    (hk_gt : 2 * C < k) (hL_nn : 0 ≤ L_c) (hS_nn : 0 ≤ S)
    (hinc : k * S ≤ C * (S ^ (2 / 3 : ℝ) * L_c ^ (2 / 3 : ℝ) + S + L_c)) :
    S ≤ 64 * C ^ 3 * (L_c ^ 2 / k ^ 3 + L_c / k) := by
  have hk_pos : 0 < k := by linarith
  have hCS : C * S ≤ (1 / 2 : ℝ) * (k * S) := by nlinarith
  have hhalf : k * S ≤ 2 * C * (S ^ (2 / 3 : ℝ) * L_c ^ (2 / 3 : ℝ)) + 2 * C * L_c := by
    nlinarith
  by_cases hcmp : L_c ≤ S ^ (2 / 3 : ℝ) * L_c ^ (2 / 3 : ℝ)
  · have hkS : k * S ≤ 4 * C * S ^ (2 / 3 : ℝ) * L_c ^ (2 / 3 : ℝ) := by
      have hC_nn : 0 ≤ C := by linarith
      have : 2 * C * L_c ≤ 2 * C * (S ^ (2 / 3 : ℝ) * L_c ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcmp (by positivity)
      linarith
    rcases eq_or_lt_of_le hS_nn with rfl | hS_pos
    · positivity
    have hcube : (k * S) ^ 3 ≤ (4 * C * S ^ (2 / 3 : ℝ) * L_c ^ (2 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hkS 3
    have hS23 : (S ^ (2 / 3 : ℝ)) ^ 3 = S ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]; norm_num
    have hL23 : (L_c ^ (2 / 3 : ℝ)) ^ 3 = L_c ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_nn]; norm_num
    have hmul : (4 * C * S ^ (2 / 3 : ℝ) * L_c ^ (2 / 3 : ℝ)) ^ 3 =
        64 * C ^ 3 * L_c ^ 2 * S ^ 2 := by
      calc (4 * C * S ^ (2 / 3 : ℝ) * L_c ^ (2 / 3 : ℝ)) ^ 3
          = 64 * C ^ 3 * (S ^ (2 / 3 : ℝ)) ^ 3 * (L_c ^ (2 / 3 : ℝ)) ^ 3 := by ring
        _ = 64 * C ^ 3 * L_c ^ 2 * S ^ 2 := by rw [hS23, hL23]; ring
    rw [hmul] at hcube
    have hS_bd : S * k ^ 3 ≤ 64 * C ^ 3 * L_c ^ 2 := by
      have h1 : S * k ^ 3 * S ^ 2 ≤ (64 * C ^ 3 * L_c ^ 2) * S ^ 2 := by
        linarith [show (k * S) ^ 3 = S * k ^ 3 * S ^ 2 by ring]
      exact le_of_mul_le_mul_right h1 (pow_pos hS_pos 2)
    have hdiv : S ≤ 64 * C ^ 3 * (L_c ^ 2 / k ^ 3) := by
      rw [← mul_div_assoc]; exact (le_div_iff₀ (pow_pos hk_pos 3)).mpr hS_bd
    exact hdiv.trans (by
      have : 0 ≤ 64 * C ^ 3 * (L_c / k) := by positivity
      linarith)
  · have hcmp' : S ^ (2 / 3 : ℝ) * L_c ^ (2 / 3 : ℝ) ≤ L_c := le_of_not_ge hcmp
    have hkS : S * k ≤ 4 * C * L_c := by
      have : 2 * C * (S ^ (2 / 3 : ℝ) * L_c ^ (2 / 3 : ℝ)) ≤ 2 * C * L_c :=
        mul_le_mul_of_nonneg_left hcmp' (by positivity)
      linarith [show S * k = k * S by ring]
    have h4C : 4 * C ≤ 64 * C ^ 3 := by nlinarith [hC1, sq_nonneg C]
    have hdiv : S ≤ 4 * C * (L_c / k) := by
      rw [← mul_div_assoc]; exact (le_div_iff₀ hk_pos).mpr hkS
    calc S ≤ 4 * C * (L_c / k) := hdiv
      _ ≤ 64 * C ^ 3 * (L_c / k) := by gcongr
      _ ≤ 64 * C ^ 3 * (L_c ^ 2 / k ^ 3 + L_c / k) := by
          have : 0 ≤ 64 * C ^ 3 * (L_c ^ 2 / k ^ 3) := by positivity
          linarith

/-- Planar Szemerédi–Trotter rich-point bound for lines inside an affine plane `H ⊆ ℝ³`,
derived via affine equivalence `H ≃ ℝ²` and `pach_sharir_real_irr_curve_incidences_core 1 2`. -/
theorem card_plane_richPointCount_le :
    ∃ C_ST : ℝ, 0 < C_ST ∧
      ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ (L_H : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
        (∀ ℓ ∈ L_H, Module.finrank ℝ ℓ.direction = 1 ∧ ℓ ≤ H) →
        ∀ k : ℕ, 2 ≤ k →
          (richPointCount L_H k : ℝ) ≤
            C_ST * ((L_H.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L_H.card : ℝ) / (k : ℝ)) := by
  classical
  obtain ⟨C₀, _, hPS⟩ := pach_sharir_real_irr_curve_incidences_core 1 2
  let C : ℝ := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC_ge : C₀ ≤ C := le_max_left _ _
  refine ⟨64 * C ^ 3, by positivity, fun H hH L_H hL_H k hk ↦ ?_⟩
  by_cases hL0 : L_H.card ≤ 1
  · have hrc0 : richPointCount L_H k = 0 := by
      rw [richPointCount_def, Finset.card_eq_zero]
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ hdeg; rw [lineDegree_def] at hdeg
      have := Finset.card_filter_le L_H (fun ℓ ↦ x ∈ ℓ); omega
    rw [hrc0, Nat.cast_zero]; positivity
  by_cases hk_small : (k : ℝ) ≤ 2 * C
  · have hrc_le : (richPointCount L_H k : ℝ) ≤ (L_H.card : ℝ) ^ 2 := by
      have h1 : richPointCount L_H k ≤ (intersectionPoints L_H).card := by
        rw [richPointCount_def]; exact Finset.card_filter_le _ _
      exact_mod_cast h1.trans (card_intersectionPoints_le_sq fun ℓ hℓ ↦ (hL_H ℓ hℓ).1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk3_le : (k : ℝ) ^ 3 ≤ 64 * C ^ 3 :=
      (pow_le_pow_left₀ hk_pos.le hk_small 3).trans (by
        nlinarith [pow_nonneg (by linarith : 0 ≤ C) 3])
    calc (richPointCount L_H k : ℝ) ≤ (L_H.card : ℝ) ^ 2 := hrc_le
      _ = (k : ℝ) ^ 3 * ((L_H.card : ℝ) ^ 2 / (k : ℝ) ^ 3) := by field_simp
      _ ≤ 64 * C ^ 3 * ((L_H.card : ℝ) ^ 2 / (k : ℝ) ^ 3) := by gcongr
      _ ≤ 64 * C ^ 3 * ((L_H.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L_H.card : ℝ) / (k : ℝ)) := by
          have : 0 ≤ 64 * C ^ 3 * ((L_H.card : ℝ) / (k : ℝ)) := by positivity
          linarith
  have hk_gt : 2 * C < (k : ℝ) := lt_of_not_ge hk_small
  obtain ⟨p₀, hp₀⟩ : (H : Set (Fin 3 → ℝ)).Nonempty := by_contra fun h ↦ by
    rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at h
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hH; omega
  let eDir : H.direction ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearEquiv.ofFinrankEq H.direction (Fin 2 → ℝ) (by rw [hH, Module.finrank_fin_fun])
  let π : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun x ↦
    if hx : x ∈ H then eDir ⟨x -ᵥ p₀, vsub_mem_direction hx hp₀⟩ else 0
  let ι : (Fin 2 → ℝ) → Fin 3 → ℝ := fun y ↦ (eDir.symm y).1 + p₀
  have hι_mem (y : Fin 2 → ℝ) : ι y ∈ H := by
    simpa [ι, vadd_eq_add] using vadd_mem_of_mem_direction (eDir.symm y).2 hp₀
  have hπ_ι (y : Fin 2 → ℝ) : π (ι y) = y := by
    simp only [π, hι_mem y, ↓reduceDIte]
    have heq : (⟨ι y -ᵥ p₀, vsub_mem_direction (hι_mem y) hp₀⟩ : H.direction) = eDir.symm y :=
      Subtype.ext (by simp [ι, vsub_eq_sub])
    rw [heq, LinearEquiv.apply_symm_apply]
  have hι_π {x : Fin 3 → ℝ} (hx : x ∈ H) : ι (π x) = x := by
    simp only [π, hx, ↓reduceDIte, ι, LinearEquiv.symm_apply_apply, vsub_eq_sub, sub_add_cancel]
  have hι_inj : Function.Injective ι := fun y₁ y₂ h ↦ by
    simpa [hπ_ι] using congrArg π h
  let S_H : Finset (Fin 3 → ℝ) :=
    (intersectionPoints L_H).filter fun x ↦ 2 ≤ k ∧ k ≤ lineDegree L_H x
  have hS_H_mem {x : Fin 3 → ℝ} (hx : x ∈ S_H) : x ∈ H := by
    have hdeg := (Finset.mem_filter.mp hx).2.2
    rw [lineDegree_def] at hdeg
    obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (by omega : 0 < (L_H.filter fun ℓ ↦ x ∈ ℓ).card)
    exact (hL_H ℓ (Finset.mem_filter.mp hℓ).1).2 (Finset.mem_filter.mp hℓ).2
  let S₂ : Finset (Fin 2 → ℝ) := S_H.image π
  have hS₂_card : S₂.card = S_H.card := Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦
    calc x₁ = ι (π x₁) := (hι_π (hS_H_mem hx₁)).symm
      _ = ι (π x₂) := congrArg ι heq
      _ = x₂ := hι_π (hS_H_mem hx₂)
  let toCurve : AffineSubspace ℝ (Fin 3 → ℝ) → Set (Fin 2 → ℝ) := fun ℓ ↦ {y | ι y ∈ ℓ}
  have htoCurve_inj : Set.InjOn toCurve (L_H : Set (AffineSubspace ℝ (Fin 3 → ℝ))) :=
    fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ by
      ext x; constructor
      · intro hx1
        have hy : π x ∈ toCurve ℓ₁ := by change ι (π x) ∈ ℓ₁; rwa [hι_π ((hL_H ℓ₁ hℓ₁).2 hx1)]
        rw [heq] at hy; simpa [toCurve, hι_π ((hL_H ℓ₁ hℓ₁).2 hx1)] using hy
      · intro hx2
        have hy : π x ∈ toCurve ℓ₂ := by change ι (π x) ∈ ℓ₂; rwa [hι_π ((hL_H ℓ₂ hℓ₂).2 hx2)]
        rw [← heq] at hy; simpa [toCurve, hι_π ((hL_H ℓ₂ hℓ₂).2 hx2)] using hy
  let 𝒞 : Finset (Set (Fin 2 → ℝ)) := L_H.image toCurve
  have h𝒞_card : 𝒞.card = L_H.card := Finset.card_image_of_injOn htoCurve_inj
  have h𝒞_irred : ∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve ℝ 1 γ := by
    intro γ hγ; obtain ⟨ℓ, hℓ_mem, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨hℓ_dim, hℓ_sub⟩ := hL_H ℓ hℓ_mem
    obtain ⟨p, v, hpℓ, _, hv_ne, hline⟩ := exists_point_dir_of_finrank_one hℓ_dim
    have hpH : p ∈ H := hℓ_sub hpℓ
    have hvH : v ∈ H.direction := by
      have hv1 : p + v ∈ ℓ := (hline (p + v)).mpr ⟨1, funext fun i ↦ by simp⟩
      simpa [vsub_eq_sub] using vsub_mem_direction (hℓ_sub hv1) hpH
    let p₂ : Fin 2 → ℝ := π p
    let v₂ : Fin 2 → ℝ := eDir ⟨v, hvH⟩
    have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hv_ne <| by
      have hsub := congrArg (fun w : H.direction ↦ w.1) (by
        simpa [v₂] using congrArg eDir.symm h0 : (⟨v, hvH⟩ : H.direction) = 0)
      exact hsub
    have hset : toCurve ℓ = {y : Fin 2 → ℝ | ∃ t : ℝ, y = fun i ↦ p₂ i + t * v₂ i} := by
      ext y; change ι y ∈ ℓ ↔ _; rw [hline (ι y)]; constructor
      · rintro ⟨t, ht⟩; refine ⟨t, funext fun i ↦ ?_⟩
        have hpy : π (ι y) = π (fun j ↦ p j + t * v j) := congrArg π ht
        rw [hπ_ι] at hpy
        have hmem_rhs : (fun j ↦ p j + t * v j) ∈ H := by
          rw [show (fun j ↦ p j + t * v j) = t • v +ᵥ p by ext j; simp [add_comm]]
          exact vadd_mem_of_mem_direction (Submodule.smul_mem _ t hvH) hpH
        have hπ_rhs : π (fun j ↦ p j + t * v j) = fun j ↦ p₂ j + t * v₂ j := by
          simp only [π, hmem_rhs, ↓reduceDIte]
          have hdir_eq : (⟨(fun j ↦ p j + t * v j) -ᵥ p₀,
              vsub_mem_direction hmem_rhs hp₀⟩ : H.direction) =
              ⟨p -ᵥ p₀, vsub_mem_direction hpH hp₀⟩ + t • ⟨v, hvH⟩ :=
            Subtype.ext (by ext j; simp [vsub_eq_sub]; ring)
          rw [hdir_eq, map_add, map_smul]; ext j; simp [p₂, v₂, π, hpH]
        rw [hπ_rhs] at hpy; exact congrFun hpy i
      · rintro ⟨t, rfl⟩; refine ⟨t, funext fun j ↦ ?_⟩
        have h1 : (eDir.symm (fun i ↦ p₂ i + t * v₂ i)).1 = (p -ᵥ p₀) + t • v := by
          have heq : (fun i ↦ p₂ i + t * v₂ i) =
              eDir (⟨p -ᵥ p₀, vsub_mem_direction hpH hp₀⟩ + t • ⟨v, hvH⟩) := by
            rw [map_add, map_smul]; ext i; simp [p₂, v₂, π, hpH]
          rw [heq, LinearEquiv.symm_apply_apply]; simp
        simp only [ι, congrFun h1 j, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub,
          Pi.sub_apply]
        ring
    rw [hset]; exact plane_line_isIrredAlgebraicPlaneCurve p₂ v₂ hv₂_ne
  have hK22 : ¬ HasBipartiteSubgraph S₂ 𝒞 2 2 := by
    rw [hasBipartiteSubgraph_iff]
    rintro ⟨A, B, _, hBC, hA2, hB2, hinc⟩
    obtain ⟨y₁, hy₁A, y₂, hy₂A, hy_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    obtain ⟨γ₁, hγ₁B, γ₂, hγ₂B, hγ_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    obtain ⟨ℓ₁, hℓ₁L, rfl⟩ := Finset.mem_image.mp (hBC hγ₁B)
    obtain ⟨ℓ₂, hℓ₂L, rfl⟩ := Finset.mem_image.mp (hBC hγ₂B)
    exact hγ_ne (congrArg toCurve (eq_of_two_mem_finrank_one (hL_H ℓ₁ hℓ₁L).1
      (hL_H ℓ₂ hℓ₂L).1 (fun h ↦ hy_ne (hι_inj h))
      (hinc y₁ hy₁A (toCurve ℓ₁) hγ₁B) (hinc y₂ hy₂A (toCurve ℓ₁) hγ₁B)
      (hinc y₁ hy₁A (toCurve ℓ₂) hγ₂B) (hinc y₂ hy₂A (toCurve ℓ₂) hγ₂B)))
  have hinc_lb : k * S₂.card ≤ curvePointIncidences S₂ 𝒞 := by
    rw [curvePointIncidences_eq_sum_points]
    have hpt (y : Fin 2 → ℝ) (hy : y ∈ S₂) : k ≤ (𝒞.filter fun γ ↦ y ∈ γ).card := by
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
      have hxH := hS_H_mem hxS
      have hdeg := (Finset.mem_filter.mp hxS).2.2
      rw [lineDegree_def] at hdeg
      refine hdeg.trans ?_
      rw [← Finset.card_image_of_injOn (htoCurve_inj.mono (Finset.filter_subset _ _))]
      refine Finset.card_le_card fun γ hγ ↦ ?_
      obtain ⟨ℓ, hℓf, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨hℓL, hxℓ⟩ := Finset.mem_filter.mp hℓf
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ℓ, hℓL, rfl⟩, ?_⟩
      change ι (π x) ∈ ℓ; rwa [hι_π hxH]
    calc k * S₂.card = ∑ _y ∈ S₂, k := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ S₂, (𝒞.filter fun γ ↦ y ∈ γ).card := Finset.sum_le_sum hpt
  have h1 : (k : ℝ) * (S₂.card : ℝ) ≤
      C * ((S₂.card : ℝ) ^ (2 / 3 : ℝ) * (L_H.card : ℝ) ^ (2 / 3 : ℝ) +
        (S₂.card : ℝ) + (L_H.card : ℝ)) := by
    have hcast : (k : ℝ) * (S₂.card : ℝ) ≤ (curvePointIncidences S₂ 𝒞 : ℝ) := by
      exact_mod_cast hinc_lb
    have hPS_app := hPS S₂ 𝒞 h𝒞_irred hK22
    rw [h𝒞_card] at hPS_app
    exact hcast.trans (hPS_app.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity)))
  have hres := plane_curve_alg_bound hC1 hk_gt (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1
  rw [richPointCount_def]
  change (S_H.card : ℝ) ≤ _
  rwa [← hS₂_card]

/-! ### 2. Guth–Katz 3D Line-Incidence Core -/

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hx_pos, Real.rpow_one]

private lemma guth_katz_3d_line_incidences_univ :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
        (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) →
        ∀ (M : ℕ),
        (∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
          ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
            (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M) →
        IsDoublyRuledConstraint L M →
        ∀ k : ℕ, 2 ≤ k →
          (richPointCount L k : ℝ) ≤
            C * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
              (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
  classical
  obtain ⟨C_ST, hC_ST_pos, hST⟩ := card_plane_richPointCount_le
  obtain ⟨C₁_pt, hC₁_pt_ge, hPart_pt⟩ := guth_point_polynomial_partitioning 3
  obtain ⟨C₁_ln, hC₁_ln_ge, hPart_ln⟩ := guth_line_polynomial_partitioning_fin_three
  let K₀ : ℕ := Nat.ceil (160 * Real.sqrt C₁_pt) + 20
  let C_base : ℝ := 950 * Real.sqrt C₁_pt + 80 * C_ST +
    4350 * C₁_ln ^ 2 * (K₀ : ℝ) ^ 2 + C_ST + (K₀ : ℝ) ^ 2
  let C_main : ℝ := max 128000 (2 * C_base)
  have hC_pos : 0 < C_main := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC_128 : (128000 : ℝ) ≤ C_main := le_max_left _ _
  have hC_lg : 950 * Real.sqrt C₁_pt + 80 * C_ST ≤ (1 / 2 : ℝ) * C_main := by
    have h2 : 2 * C_base ≤ C_main := le_max_right _ _
    have hnn : 0 ≤ 4350 * C₁_ln ^ 2 * (K₀ : ℝ) ^ 2 + C_ST + (K₀ : ℝ) ^ 2 := by positivity
    linarith only [h2, hnn]
  have hC_sm : 4350 * C₁_ln ^ 2 * (K₀ : ℝ) ^ 2 + C_ST + (K₀ : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * C_main := by
    have h2 : 2 * C_base ≤ C_main := le_max_right _ _
    have hnn : 0 ≤ 950 * Real.sqrt C₁_pt + 80 * C_ST := by positivity
    linarith only [h2, hnn]
  have hind : ∀ n : ℕ, ∀ (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))), L.card = n →
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) →
      ∀ (M : ℕ),
      (∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
        ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
          (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M) →
      IsDoublyRuledConstraint L M →
      ∀ k : ℕ, 2 ≤ k →
        (richPointCount L k : ℝ) ≤
          C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
            (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hLn hL M hpl hDR k hk
      by_cases hkst : 2 * Real.sqrt (L.card : ℝ) ≤ (k : ℝ)
      · let S := (intersectionPoints L).filter fun x ↦ 2 ≤ k ∧ k ≤ lineDegree L x
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hS_bd := dual_kst_finset_le hL hk_pos
          (fun x hx ↦ by exact_mod_cast (Finset.mem_filter.mp hx).2.2 :
            ∀ x ∈ S, (k : ℝ) ≤ (lineDegree L x : ℝ)) hkst
        have hS_eq : (richPointCount L k : ℝ) = (S.card : ℝ) := by rw [richPointCount_def]
        have hT_nn : 0 ≤ (L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
            (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 := by positivity
        rw [hS_eq]
        calc (S.card : ℝ) ≤ 2 * (L.card : ℝ) / (k : ℝ) := hS_bd
          _ = 2 * ((L.card : ℝ) / (k : ℝ)) := by ring
          _ ≤ C_main * ((L.card : ℝ) / (k : ℝ)) := by
              gcongr; linarith only [hC_128]
          _ ≤ C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
                (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
              nlinarith only [hC_pos, hT_nn]
      · have hk_lt_sqrt : (k : ℝ) < 2 * Real.sqrt (L.card : ℝ) := lt_of_not_ge hkst
        by_cases hn1600 : L.card ≤ 1600
        · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hsqrt_le : Real.sqrt (L.card : ℝ) ≤ 40 := by
            have hle : (L.card : ℝ) ≤ (40 : ℝ) ^ 2 := by exact_mod_cast (by omega : L.card ≤ 1600)
            calc Real.sqrt (L.card : ℝ) ≤ Real.sqrt ((40 : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
              _ = 40 := Real.sqrt_sq (by norm_num)
          have hk_lt_80 : (k : ℝ) < 80 := by linarith only [hk_lt_sqrt, hsqrt_le]
          have hrc_sq : (richPointCount L k : ℝ) ≤ (L.card : ℝ) ^ 2 := by
            rw [richPointCount_def]
            exact_mod_cast (Finset.card_filter_le _ _).trans (card_intersectionPoints_le_sq hL)
          have hL_le_1600 : (L.card : ℝ) ≤ 1600 := by exact_mod_cast hn1600
          have h128 : (L.card : ℝ) ^ 2 ≤ 128000 * ((L.card : ℝ) / (k : ℝ)) := by
            rw [show 128000 * ((L.card : ℝ) / (k : ℝ)) = 128000 * (L.card : ℝ) / (k : ℝ) by ring,
              le_div_iff₀ hk_pos]
            have hL_nn : 0 ≤ (L.card : ℝ) := Nat.cast_nonneg _
            nlinarith only [hL_nn, hL_le_1600, hk_lt_80, hk_pos]
          have hT_nn : 0 ≤ (L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
              (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 := by positivity
          calc (richPointCount L k : ℝ) ≤ (L.card : ℝ) ^ 2 := hrc_sq
            _ ≤ 128000 * ((L.card : ℝ) / (k : ℝ)) := h128
            _ ≤ C_main * ((L.card : ℝ) / (k : ℝ)) := by gcongr
            _ ≤ C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
                  (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
                nlinarith only [hC_pos, hT_nn]
        · have hn_gt : 1600 < L.card := lt_of_not_ge hn1600
          have hih : ∀ (L' : Finset (AffineSubspace ℝ (Fin 3 → ℝ))), L'.card < L.card →
              (∀ ℓ ∈ L', Module.finrank ℝ ℓ.direction = 1) →
              (∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
                ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
                  (L'.filter fun ℓ ↦ ℓ ≤ H).card ≤ M) →
              (∀ (Q : MvPolynomial (Fin 3) ℝ), Irreducible Q → Q.totalDegree = 2 →
                (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
                  ∀ ℓ ∈ linesInZeroLocus Q, ℓ.direction = Submodule.span ℝ {v}) →
                (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
                  (∀ ℓ ∈ linesInZeroLocus Q, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
                  (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
                  (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
                  (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
                  (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
                ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
                  (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}],
                (L'.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
                  (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}).card ≤ M) →
              ∀ k' : ℕ, 2 ≤ k' →
                (richPointCount L' k' : ℝ) ≤
                  C_main * ((L'.card : ℝ) * Real.sqrt (L'.card : ℝ) / (k' : ℝ) ^ 2 +
                    (M : ℝ) * (L'.card : ℝ) / (k' : ℝ) ^ 2 + (L'.card : ℝ) / (k' : ℝ)) :=
            fun L' hlt hL' hpl' hDR' ↦
              ih L'.card (hLn ▸ hlt) L' rfl hL' M hpl' ((isDoublyRuledConstraint_iff L' M).mpr hDR')
          by_cases hk_K₀ : K₀ ≤ k
          · exact regime_large_k_incidence_step hC_ST_pos hC₁_pt_ge hC_pos hC_lg hST hPart_pt
              hn_gt hL hpl ((isDoublyRuledConstraint_iff L M).mp hDR) hk_lt_sqrt hk_K₀ hih
          · exact regime_small_k_incidence_step hC_ST_pos hC₁_ln_ge hC_pos hC_sm hST hPart_ln
              hn_gt hL hpl ((isDoublyRuledConstraint_iff L M).mp hDR) hk (lt_of_not_ge hk_K₀) hih
  exact ⟨C_main, hC_pos, fun L hL M hpl hDR k hk ↦ hind L.card L rfl hL M hpl hDR k hk⟩

/-- **Guth–Katz 3D Line-Incidence Bound**: for any `B ≥ 0`, there is a constant `C > 0` such that
every finite family `L` of lines in `ℝ³` with at most `M ≤ B √|L|` lines in any affine plane or
doubly-ruled quadric surface has at most `C (|L|^{3/2} / k² + |L| / k)` points of multiplicity
at least `k ≥ 2`. -/
theorem guth_katz_3d_line_incidences_core (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
        (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) →
        ∀ (M : ℕ), (M : ℝ) ≤ B * (L.card : ℝ) ^ (1 / 2 : ℝ) →
        (∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
          ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
            (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M) →
        IsDoublyRuledConstraint L M →
        ∀ k : ℕ, 2 ≤ k →
          (richPointCount L k : ℝ) ≤
            C * ((L.card : ℝ) ^ (3 / 2 : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
  obtain ⟨C₀, hC₀, huniv⟩ := guth_katz_3d_line_incidences_univ
  refine ⟨C₀ * (1 + B), by positivity, fun L hL M hM hpl hDR k hk ↦ ?_⟩
  have h1 := huniv L hL M hpl hDR k hk
  have hL_nn : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
  have hhalf : (L.card : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (L.card : ℝ) := (Real.sqrt_eq_rpow _).symm
  have h32 : (L.card : ℝ) ^ (3 / 2 : ℝ) = (L.card : ℝ) * Real.sqrt (L.card : ℝ) :=
    rpow_three_halves_eq_mul_sqrt hL_nn
  have hM_bd : (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 ≤
      B * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) := by
    rw [← hhalf]
    calc (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2
        ≤ (B * (L.card : ℝ) ^ (1 / 2 : ℝ)) * (L.card : ℝ) / (k : ℝ) ^ 2 := by gcongr
      _ = B * ((L.card : ℝ) * (L.card : ℝ) ^ (1 / 2 : ℝ) / (k : ℝ) ^ 2) := by ring
  rw [h32]
  have hk_nn : 0 ≤ (L.card : ℝ) / (k : ℝ) := by positivity
  have hL32_nn : 0 ≤ (L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 := by positivity
  calc (richPointCount L k : ℝ)
      ≤ C₀ * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
          (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := h1
    _ ≤ C₀ * ((1 + B) * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) +
          (1 + B) * ((L.card : ℝ) / (k : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀.le
        nlinarith only [hB, hk_nn, hL32_nn, hM_bd]
    _ = C₀ * (1 + B) * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
          (L.card : ℝ) / (k : ℝ)) := by ring

/-! ### 3. Distance Energy Summation and Guth–Katz Distinct-Distance Bound -/

private lemma mul_sub_one_eq_sum_Icc : ∀ d : ℕ, d * (d - 1) = ∑ k ∈ Finset.Icc 2 d, 2 * (k - 1)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := mul_sub_one_eq_sum_Icc (n + 1)
    rw [Finset.sum_Icc_succ_top (by omega), ← ih,
      show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
    ring

private lemma sum_inv_Icc_le_log : ∀ N : ℕ, 1 ≤ N →
    ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := sum_inv_Icc_le_log (n + 1) (by omega)
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hlog_div : Real.log (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) =
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log ((n + 2 : ℕ) : ℝ) :=
      Real.log_div (by positivity) (by positivity)
    have hdiv_eq : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = - (1 / ((n + 2 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    linarith only [ih, hlog, hlog_div, hdiv_eq]

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hinv : Real.log (1 / 2 : ℝ) = - Real.log 2 := by rw [one_div, Real.log_inv]
  linarith only [hlog, hinv]

/-- **Guth–Katz incidence energy summation**: for any finite planar point set `Q` with `2 ≤ |Q|`,
the Elekes–Sharir line family satisfies
`∑_{x ∈ intersectionPoints (elekesSharirLines Q)} d(x) (d(x) - 1) ≤ C₀ |Q|³ log |Q|`. -/
theorem sum_lineDegree_mul_sub_one_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ Q.card →
        (∑ x ∈ intersectionPoints (elekesSharirLines Q),
          lineDegree (elekesSharirLines Q) x *
            (lineDegree (elekesSharirLines Q) x - 1) : ℝ) ≤
          C₀ * (Q.card : ℝ) ^ 3 * Real.log (Q.card : ℝ) := by
  obtain ⟨C, hC_pos, hGK⟩ := guth_katz_3d_line_incidences_core 4 (by norm_num)
  refine ⟨6 * C, by positivity, fun Q hQ ↦ ?_⟩
  classical
  let L := elekesSharirLines Q
  have hL_lines : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 := fun ℓ hℓ ↦ by
    obtain ⟨p, _, q, _, rfl⟩ := mem_elekesSharirLines_iff.mp hℓ
    exact finrank_direction_elekesSharirLine p q
  have hL_card : L.card = Q.card ^ 2 := card_elekesSharirLines Q
  let M : ℕ := 4 * Q.card
  have hM_bd : (M : ℝ) ≤ 4 * (L.card : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hL_card, ← Real.sqrt_eq_rpow]
    have hsq : ((Q.card ^ 2 : ℕ) : ℝ) = (Q.card : ℝ) ^ 2 := by push_cast; ring
    rw [hsq, Real.sqrt_sq (Nat.cast_nonneg _)]
    dsimp only [M]; push_cast; linarith
  have hpl : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
        (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M := fun H hH _ ↦
    (card_elekesSharirLines_subset_plane_le Q H hH).trans (by omega)
  have hDR : IsDoublyRuledConstraint L M :=
    (isDoublyRuledConstraint_iff L M).mpr fun P hP hdeg _ _ _ ↦
      card_elekesSharirLines_subset_quadric_le hP hdeg Q
  have hdeg_le : ∀ x : Fin 3 → ℝ, lineDegree L x ≤ Q.card := fun x ↦ by
    rw [lineDegree_def]; exact card_elekesSharirLines_through_point_le Q x
  have hsum_eq : ∑ x ∈ intersectionPoints L, lineDegree L x * (lineDegree L x - 1) =
      ∑ k ∈ Finset.Icc 2 Q.card, 2 * (k - 1) * richPointCount L k := by
    calc ∑ x ∈ intersectionPoints L, lineDegree L x * (lineDegree L x - 1)
        = ∑ x ∈ intersectionPoints L, ∑ k ∈ Finset.Icc 2 (lineDegree L x), 2 * (k - 1) :=
            Finset.sum_congr rfl fun x _ ↦ mul_sub_one_eq_sum_Icc _
      _ = ∑ x ∈ intersectionPoints L, ∑ k ∈ Finset.Icc 2 Q.card,
            (if k ≤ lineDegree L x then 2 * (k - 1) else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext k; simp only [Finset.mem_Icc, Finset.mem_filter]
            exact ⟨fun hk ↦ ⟨⟨hk.1, hk.2.trans (hdeg_le x)⟩, hk.2⟩,
              fun ⟨hk, hkx⟩ ↦ ⟨hk.1, hkx⟩⟩
      _ = ∑ k ∈ Finset.Icc 2 Q.card, ∑ x ∈ intersectionPoints L,
            (if k ≤ lineDegree L x then 2 * (k - 1) else 0) := Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 2 Q.card, 2 * (k - 1) * richPointCount L k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, richPointCount_def, mul_comm]
            congr 2
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun h ↦ ⟨h.1, hk2, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  have hL32 : (L.card : ℝ) ^ (3 / 2 : ℝ) = (Q.card : ℝ) ^ 3 := by
    rw [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg _), hL_card]
    have hsq : ((Q.card ^ 2 : ℕ) : ℝ) = (Q.card : ℝ) ^ 2 := by push_cast; ring
    rw [hsq, Real.sqrt_sq (Nat.cast_nonneg _)]
    ring
  have hL_cast : (L.card : ℝ) = (Q.card : ℝ) ^ 2 := by rw [hL_card]; push_cast; ring
  have hterm : ∀ k ∈ Finset.Icc 2 Q.card,
      ((2 * (k - 1) * richPointCount L k : ℕ) : ℝ) ≤
        2 * C * ((Q.card : ℝ) ^ 3 * (1 / (k : ℝ)) + (Q.card : ℝ) ^ 2) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hgk := hGK L hL_lines M hM_bd hpl hDR k hk2
    rw [hL32, hL_cast] at hgk
    have hcast : ((2 * (k - 1) * richPointCount L k : ℕ) : ℝ) =
        2 * ((k - 1 : ℕ) : ℝ) * (richPointCount L k : ℝ) := by push_cast; ring
    rw [hcast]
    calc 2 * ((k - 1 : ℕ) : ℝ) * (richPointCount L k : ℝ)
        ≤ 2 * (k : ℝ) * (C * ((Q.card : ℝ) ^ 3 / (k : ℝ) ^ 2 + (Q.card : ℝ) ^ 2 / (k : ℝ))) := by
            gcongr
      _ = 2 * C * ((Q.card : ℝ) ^ 3 * (1 / (k : ℝ)) + (Q.card : ℝ) ^ 2) := by
            field_simp [hk_pos.ne']
  have hlog_lb : (1 / 2 : ℝ) ≤ Real.log (Q.card : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hQ))
  have hcard_Icc : ((Finset.Icc 2 Q.card).card : ℝ) ≤ (Q.card : ℝ) := by
    have h1 : (Finset.Icc 2 Q.card).card ≤ Q.card := by rw [Nat.card_Icc]; omega
    exact_mod_cast h1
  have hQ3_nn : 0 ≤ (Q.card : ℝ) ^ 3 := by positivity
  have hsum_cast :
      (∑ x ∈ intersectionPoints L, (lineDegree L x : ℝ) * ((lineDegree L x : ℝ) - 1)) =
      ∑ k ∈ Finset.Icc 2 Q.card, ((2 * (k - 1) * richPointCount L k : ℕ) : ℝ) := by
    calc (∑ x ∈ intersectionPoints L, (lineDegree L x : ℝ) * ((lineDegree L x : ℝ) - 1))
        = ∑ x ∈ intersectionPoints L, (lineDegree L x : ℝ) * ((lineDegree L x - 1 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hx2 : 2 ≤ lineDegree L x := (mem_intersectionPoints_iff hL_lines).mp hx
            rw [Nat.cast_sub (by omega), Nat.cast_one]
      _ = ((∑ x ∈ intersectionPoints L, lineDegree L x * (lineDegree L x - 1) : ℕ) : ℝ) := by
            simp only [Nat.cast_sum, Nat.cast_mul]
      _ = ((∑ k ∈ Finset.Icc 2 Q.card, 2 * (k - 1) * richPointCount L k : ℕ) : ℝ) := by
            rw [hsum_eq]
      _ = ∑ k ∈ Finset.Icc 2 Q.card, ((2 * (k - 1) * richPointCount L k : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
  calc (∑ x ∈ intersectionPoints L, (lineDegree L x : ℝ) * ((lineDegree L x : ℝ) - 1))
      = ∑ k ∈ Finset.Icc 2 Q.card, ((2 * (k - 1) * richPointCount L k : ℕ) : ℝ) := hsum_cast
    _ ≤ ∑ k ∈ Finset.Icc 2 Q.card,
          2 * C * ((Q.card : ℝ) ^ 3 * (1 / (k : ℝ)) + (Q.card : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
    _ = 2 * C * ((Q.card : ℝ) ^ 3 * (∑ k ∈ Finset.Icc 2 Q.card, (1 : ℝ) / (k : ℝ)) +
          ((Finset.Icc 2 Q.card).card : ℝ) * (Q.card : ℝ) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]
    _ ≤ 2 * C * ((Q.card : ℝ) ^ 3 * Real.log (Q.card : ℝ) + (Q.card : ℝ) * (Q.card : ℝ) ^ 2) := by
          gcongr; exact sum_inv_Icc_le_log Q.card (by omega)
    _ = 2 * C * ((Q.card : ℝ) ^ 3 * Real.log (Q.card : ℝ) + (Q.card : ℝ) ^ 3) := by ring
    _ ≤ 2 * C * ((Q.card : ℝ) ^ 3 * Real.log (Q.card : ℝ) +
          2 * (Q.card : ℝ) ^ 3 * Real.log (Q.card : ℝ)) := by
          gcongr; calc (Q.card : ℝ) ^ 3 = 2 * (Q.card : ℝ) ^ 3 * (1 / 2 : ℝ) := by ring
            _ ≤ 2 * (Q.card : ℝ) ^ 3 * Real.log (Q.card : ℝ) := by gcongr
    _ = 6 * C * (Q.card : ℝ) ^ 3 * Real.log (Q.card : ℝ) := by ring

/-- **Guth–Katz Distinct-Distance Theorem**: there exists an absolute constant `c > 0` such that
every finite set `P ⊆ ℝ²` with `2 ≤ |P|` determines at least `c |P| / log |P|` distinct
distances. -/
theorem guth_katz_distinctDistances_core :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
        c * (P.card : ℝ) / Real.log (P.card : ℝ) ≤ (P.distinctDistances.card : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hsum_bd⟩ := sum_lineDegree_mul_sub_one_le
  let C₁ : ℝ := C₀ + 2
  have hC₁_pos : 0 < C₁ := by linarith only [hC₀_pos]
  refine ⟨1 / (4 * C₁), by positivity, fun P hP ↦ ?_⟩
  have hlog_lb : (1 / 2 : ℝ) ≤ Real.log (P.card : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hP))
  have hL_lines : ∀ ℓ ∈ elekesSharirLines P, Module.finrank ℝ ℓ.direction = 1 := fun ℓ hℓ ↦ by
    obtain ⟨p, _, q, _, rfl⟩ := mem_elekesSharirLines_iff.mp hℓ
    exact finrank_direction_elekesSharirLine p q
  have hE_nat : (P.distanceEnergy 2 : ℝ) ≤ (P.card : ℝ) ^ 3 +
      (∑ x ∈ intersectionPoints (elekesSharirLines P),
        lineDegree (elekesSharirLines P) x * (lineDegree (elekesSharirLines P) x - 1) : ℝ) := by
    have h1 : (P.distanceEnergy 2 : ℝ) ≤ ((P.card ^ 3 +
        ∑ x ∈ intersectionPoints (elekesSharirLines P),
          lineDegree (elekesSharirLines P) x *
            (lineDegree (elekesSharirLines P) x - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (distanceEnergy_le_cube_add_richPoints P)
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sum] at h1
    refine h1.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx2 : 2 ≤ lineDegree (elekesSharirLines P) x :=
      (mem_intersectionPoints_iff hL_lines).mp hx
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hP3_nn : 0 ≤ (P.card : ℝ) ^ 3 := by positivity
  have hP3_log : (P.card : ℝ) ^ 3 ≤ 2 * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by
    calc (P.card : ℝ) ^ 3 = 2 * (P.card : ℝ) ^ 3 * (1 / 2 : ℝ) := by ring
      _ ≤ 2 * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by gcongr
  have hE : (P.distanceEnergy 2 : ℝ) ≤ C₁ * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by
    have hsum := hsum_bd P hP
    calc (P.distanceEnergy 2 : ℝ)
        ≤ (P.card : ℝ) ^ 3 +
            C₀ * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by linarith only [hE_nat, hsum]
      _ ≤ 2 * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) +
            C₀ * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by linarith only [hP3_log]
      _ = C₁ * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ) := by simp only [C₁]; ring
  exact card_distinctDistances_ge_of_energy_bound hP hC₁_pos hE

/-! ### 4. Non-Degenerate Sharpness Witness Family -/

example (r : ℕ) (hr : 2 ≤ r) :
    ∃ (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (M k : ℕ),
      L.card = 16 * r ^ 4 ∧
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧
      M = 16 * r ^ 2 ∧
      (M : ℝ) ≤ 4 * (L.card : ℝ) ^ (1 / 2 : ℝ) ∧
      (∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
        ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
          (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M) ∧
      IsDoublyRuledConstraint L M ∧
      k = r ^ 2 ∧
      2 ≤ k ∧
      r ^ 2 ≤ richPointCount L k := by
  classical
  let pt : ℕ × ℕ → EuclideanSpace ℝ (Fin 2) := fun ab ↦
    WithLp.toLp 2 ![(ab.1 : ℝ), (ab.2 : ℝ)]
  have hpt0 (a b : ℕ) : pt (a, b) 0 = (a : ℝ) := rfl
  have hpt1 (a b : ℕ) : pt (a, b) 1 = (b : ℝ) := rfl
  have hpt_inj : Function.Injective pt := fun a b h ↦ by
    have h0 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 : (a.2 : ℝ) = (b.2 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    exact Prod.ext (Nat.cast_injective h0) (Nat.cast_injective h1)
  let G := Finset.range (2 * r) ×ˢ Finset.range (2 * r)
  let Q := G.image pt
  have hQ_card : Q.card = 4 * r ^ 2 := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_product, Finset.card_range]
    ring
  let L := elekesSharirLines Q
  have hL_card : L.card = 16 * r ^ 4 := by rw [card_elekesSharirLines, hQ_card]; ring
  have hL_lines : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 := fun ℓ hℓ ↦ by
    obtain ⟨p, _, q, _, rfl⟩ := mem_elekesSharirLines_iff.mp hℓ
    exact finrank_direction_elekesSharirLine p q
  have hL_sqrt : (L.card : ℝ) ^ (1 / 2 : ℝ) = 4 * (r : ℝ) ^ 2 := by
    rw [hL_card, ← Real.sqrt_eq_rpow]
    have heq : ((16 * r ^ 4 : ℕ) : ℝ) = (4 * (r : ℝ) ^ 2) ^ 2 := by push_cast; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hk2 : 2 ≤ r ^ 2 := by nlinarith only [hr]
  let R := Finset.range r ×ˢ Finset.range r
  have hR_card : R.card = r ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring
  let mid : ℕ × ℕ → Fin 3 → ℝ := fun uv ↦
    ![((uv.1 + r : ℕ) : ℝ) / 2, ((uv.2 + r : ℕ) : ℝ) / 2, 0]
  have hmid0 (a b : ℕ) : mid (a, b) 0 = ((a + r : ℕ) : ℝ) / 2 := rfl
  have hmid1 (a b : ℕ) : mid (a, b) 1 = ((b + r : ℕ) : ℝ) / 2 := rfl
  have hmid2 (a b : ℕ) : mid (a, b) 2 = 0 := rfl
  have hmid_inj : Function.Injective mid := fun a b h ↦ by
    have h0 : ((a.1 + r : ℕ) : ℝ) / 2 = ((b.1 + r : ℕ) : ℝ) / 2 := congrFun h 0
    have h1 : ((a.2 + r : ℕ) : ℝ) / 2 = ((b.2 + r : ℕ) : ℝ) / 2 := congrFun h 1
    have h0' : ((a.1 + r : ℕ) : ℝ) = ((b.1 + r : ℕ) : ℝ) := by linarith only [h0]
    have h1' : ((a.2 + r : ℕ) : ℝ) = ((b.2 + r : ℕ) : ℝ) := by linarith only [h1]
    have ha0 : a.1 + r = b.1 + r := Nat.cast_injective h0'
    have ha1 : a.2 + r = b.2 + r := Nat.cast_injective h1'
    exact Prod.ext (by omega) (by omega)
  have hrich : r ^ 2 ≤ richPointCount L (r ^ 2) := by
    rw [richPointCount_def]
    have hsub : R.image mid ⊆ (intersectionPoints L).filter fun x ↦ 2 ≤ r ^ 2 ∧
        r ^ 2 ≤ lineDegree L x := by
      intro x hx
      obtain ⟨uv, huvR, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu_lt, hv_lt⟩ := Finset.mem_range.mp (Finset.mem_product.mp huvR).1,
        Finset.mem_range.mp (Finset.mem_product.mp huvR).2
      let lineOf : ℕ × ℕ → AffineSubspace ℝ (Fin 3 → ℝ) := fun ij ↦
        elekesSharirLine (pt ij) (pt (uv.1 + r - ij.1, uv.2 + r - ij.2))
      have hline_inj : Function.Injective lineOf := fun a b h ↦ by
        have h1 := elekesSharirLine_injective
          (a₁ := (pt a, pt (uv.1 + r - a.1, uv.2 + r - a.2)))
          (a₂ := (pt b, pt (uv.1 + r - b.1, uv.2 + r - b.2))) h
        exact hpt_inj (congrArg Prod.fst h1)
      have hline_sub : R.image lineOf ⊆ L.filter fun ℓ ↦ mid uv ∈ ℓ := by
        intro ℓ hℓ
        obtain ⟨ij, hijR, rfl⟩ := Finset.mem_image.mp hℓ
        obtain ⟨hi_lt, hj_lt⟩ := Finset.mem_range.mp (Finset.mem_product.mp hijR).1,
          Finset.mem_range.mp (Finset.mem_product.mp hijR).2
        have hpQ : pt ij ∈ Q := Finset.mem_image_of_mem _
          (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩)
        have hqQ : pt (uv.1 + r - ij.1, uv.2 + r - ij.2) ∈ Q := Finset.mem_image_of_mem _
          (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩)
        refine Finset.mem_filter.mpr ⟨mem_elekesSharirLines_iff.mpr ⟨_, hpQ, _, hqQ, rfl⟩, ?_⟩
        rw [mem_elekesSharirLine_iff]
        have hi_le : ij.1 ≤ uv.1 + r := by omega
        have hj_le : ij.2 ≤ uv.2 + r := by omega
        rw [show mid uv = mid (uv.1, uv.2) by rfl, hmid0, hmid1, hmid2,
          show pt ij = pt (ij.1, ij.2) by rfl, hpt0, hpt1, hpt0, hpt1,
          Nat.cast_sub hi_le, Nat.cast_sub hj_le, Nat.cast_add, Nat.cast_add]
        constructor <;> ring
      have hdeg_ge : r ^ 2 ≤ lineDegree L (mid uv) := by
        rw [lineDegree_def, ← hR_card, ← Finset.card_image_of_injective R hline_inj]
        exact Finset.card_le_card hline_sub
      exact Finset.mem_filter.mpr
        ⟨(mem_intersectionPoints_iff hL_lines).mpr (hk2.trans hdeg_ge), hk2, hdeg_ge⟩
    calc r ^ 2 = (R.image mid).card := by rw [Finset.card_image_of_injective _ hmid_inj, hR_card]
      _ ≤ _ := Finset.card_le_card hsub
  refine ⟨L, 16 * r ^ 2, r ^ 2, hL_card, hL_lines, rfl, ?_, ?_, ?_, rfl, hk2, hrich⟩
  · rw [hL_sqrt]; push_cast; linarith
  · intro H hH _; exact (card_elekesSharirLines_subset_plane_le Q H hH).trans (by omega)
  · rw [isDoublyRuledConstraint_iff]
    intro P hP hdeg _ _ _
    exact (card_elekesSharirLines_subset_quadric_le hP hdeg Q).trans (by omega)

end PaperLib.PlanarIncidence.PolynomialPartitionCore
