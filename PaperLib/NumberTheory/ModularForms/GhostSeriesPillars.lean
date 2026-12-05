/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostSeries
public import Mathlib.Algebra.Quaternion
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.IntegralOrder.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.ModularForms.GhostCongruentDuality
import PaperLib.NumberTheory.ModularForms.GhostDegreeGrowth
import PaperLib.NumberTheory.ModularForms.GhostGouveaBound
import PaperLib.NumberTheory.ModularForms.GhostGouveaMazur
import PaperLib.NumberTheory.ModularForms.GhostPolygonVertices
import PaperLib.NumberTheory.ModularForms.GhostSlopeAsymptotics
import PaperLib.NumberTheory.ModularForms.NearSteinbergExclusion
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Published Ghost-Series Slope Theorems and Quaternionic Spectral-Halo Decomposition

This module formalizes the analytic and combinatorial results governing the Newton polygons of
Bergdall–Pollack ghost power series and the boundary spectral halo of definite quaternionic
eigencurves, paired with unconditional base-case evaluations and rational quaternionic tame-order
witnesses:

1. **Boundary weight annulus, tame quaternion orders, and base/sharpness witnesses**
   (`PaperLib.ModularForm.GhostSeries.HaloBand`,
   `PaperLib.ModularForm.GhostSeries.IsWeightBoundaryPoint`,
   `PaperLib.ModularForm.GhostSeries.isWeightBoundaryPoint_iff_padicNormAddVal`,
   `PaperLib.ModularForm.GhostSeries.IsRatQuatTameOrder`,
   `PaperLib.ModularForm.GhostSeries.splitQuatMatOrder`,
   `PaperLib.ModularForm.GhostSeries.fiveScaledQuatOrder`,
   `PaperLib.ModularForm.GhostSeries.isRatQuatTameOrder_splitQuatMatOrder`,
   `PaperLib.ModularForm.GhostSeries.not_isRatQuatTameOrder_fiveScaledQuatOrder_one`,
   `PaperLib.ModularForm.GhostSeries.natDegree_ghostCoeffPoly_seven_two_four_one`,
   `PaperLib.ModularForm.GhostSeries.natDegree_ghostCoeffPoly_seven_two_zero_two`): proves under
   standard Lean axioms that `p⁻¹ < ‖w_⋆‖ < 1` is equivalent to `0 < v_p(w_⋆) < 1`, verifies
   that the split `M_2(ℤ)` order is tame of level `1` while `ℤ · 1 + 5 · M_2(ℤ)` fails tameness
   at level `1` (`ℓ = 5`), checks `deg g_2^{(1 × ω^2)} = 3` at `(p, a) = (7, 2)`, and refutes
   `deg g_1 = 0` at `s = 4` (`deg g_1^{(ω^2 × 1)} = 1`).
2. **Liu–Truong–Xiao–Zhao ghost degree, Gouvêa bound, duality, and integrality theorems**
   (`PaperLib.ModularForm.GhostSeries.ltxz_ghost_degree_and_gouvea_bound`, proved unconditionally
   under standard Lean axioms from `GhostDegreeGrowth` and `GhostGouveaBound`, together with
   `PaperLib.ModularForm.GhostSeries.ltxz_ghost_gouvea_bound_corollary` and the proved duality,
   `p`-stabilization, theta shift, and slope integrality theorem
   `PaperLib.ModularForm.GhostSeries.ltxz_ghost_duality_and_integrality`, assembled from
   `GhostCongruentDuality`, `GhostDegreeGrowth`, and `GhostPolygonVertices`).
3. **Ren's Gouvêa–Mazur local constancy for ghost series**
   (`PaperLib.ModularForm.GhostSeries.ren_ghost_gouvea_mazur`, proved unconditionally under
   standard Lean axioms from `GhostGouveaMazur`; *Math. Ann.* **390** (2024), 3969–3993).
4. **Bergdall–Pollack logarithmic slope asymptotics and Gouvêa measure convergence**
   (`PaperLib.ModularForm.GhostSeries.bergdall_pollack_ghost_unramified_slope_asymptotics`,
   `PaperLib.ModularForm.GhostSeries.bergdall_pollack_ghost_slope_distribution`, proved
   unconditionally under standard Lean axioms from `GhostSlopeAsymptotics`; *Trans. Amer. Math.
   Soc.* **372** (2019), 357–388).
5. **Unconditional boundary spectral-halo band partition**
   (`PaperLib.ModularForm.GhostSeries.HaloBand.ofSlopeRatio`,
   `PaperLib.ModularForm.GhostSeries.HaloBand.memInterval_ofSlopeRatio`,
   `PaperLib.ModularForm.GhostSeries.HaloBand.eq_of_memInterval`,
   `PaperLib.ModularForm.GhostSeries.EntireFredholmFamily.haloPiece`,
   `PaperLib.ModularForm.GhostSeries.EntireFredholmFamily.pairwise_disjoint_haloPiece`, and
   `EntireFredholmFamily.nonnegBoundarySpectralLocus_eq_iUnion_haloPiece`): proves under standard
   Lean axioms that nonnegative boundary spectral points of any entire Fredholm family partition
   into pairwise disjoint slope-ratio bands `v_p(a_p) / ((p - 1) v_p(w_⋆)) ∈ I`.

## Main definitions

* `PaperLib.ModularForm.GhostSeries.HaloBand`,
  `PaperLib.ModularForm.GhostSeries.HaloBand.memInterval`,
  `PaperLib.ModularForm.GhostSeries.HaloBand.ofSlopeRatio`.
* `PaperLib.ModularForm.GhostSeries.IsWeightBoundaryPoint`,
  `PaperLib.ModularForm.GhostSeries.EntireFredholmFamily`,
  `PaperLib.ModularForm.GhostSeries.EntireFredholmFamily.boundarySpectralLocus`,
  `PaperLib.ModularForm.GhostSeries.EntireFredholmFamily.haloPiece`,
  `PaperLib.ModularForm.GhostSeries.IsRatQuatTameOrder`,
  `PaperLib.ModularForm.GhostSeries.splitQuatMatOrder`,
  `PaperLib.ModularForm.GhostSeries.fiveScaledQuatOrder`.

## Main results

* `PaperLib.ModularForm.GhostSeries.isWeightBoundaryPoint_iff_padicNormAddVal`,
  `PaperLib.ModularForm.GhostSeries.isRatQuatTameOrder_iff`,
  `PaperLib.ModularForm.GhostSeries.mem_splitQuatMatOrder_iff`,
  `PaperLib.ModularForm.GhostSeries.mem_fiveScaledQuatOrder_iff`,
  `PaperLib.ModularForm.GhostSeries.isRatQuatTameOrder_splitQuatMatOrder`,
  `PaperLib.ModularForm.GhostSeries.not_isRatQuatTameOrder_fiveScaledQuatOrder_one`,
  `PaperLib.ModularForm.GhostSeries.natDegree_ghostCoeffPoly_seven_two_four_one`,
  `PaperLib.ModularForm.GhostSeries.natDegree_ghostCoeffPoly_seven_two_zero_two`.
* `PaperLib.ModularForm.GhostSeries.ltxz_ghost_degree_and_gouvea_bound`,
  `PaperLib.ModularForm.GhostSeries.ltxz_ghost_gouvea_bound_corollary`,
  `PaperLib.ModularForm.GhostSeries.ltxz_ghost_duality_and_integrality`,
  `PaperLib.ModularForm.GhostSeries.ren_ghost_gouvea_mazur`,
  `PaperLib.ModularForm.GhostSeries.bergdall_pollack_ghost_unramified_slope_asymptotics`,
  `PaperLib.ModularForm.GhostSeries.bergdall_pollack_ghost_slope_distribution`.
* `PaperLib.ModularForm.GhostSeries.HaloBand.memInterval_ofSlopeRatio`,
  `PaperLib.ModularForm.GhostSeries.HaloBand.eq_of_memInterval`,
  `PaperLib.ModularForm.GhostSeries.EntireFredholmFamily.pairwise_disjoint_haloPiece`, and (in
  `PaperLib.ModularForm.GhostSeries`)
  `EntireFredholmFamily.nonnegBoundarySpectralLocus_eq_iUnion_haloPiece`.

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344.
* R. Ren, "The localized Gouvêa–Mazur conjecture", *Math. Ann.* **390** (2024), 3969–3993.
* J. Bergdall and R. Pollack, "Slopes of modular forms and the ghost conjecture, II", *Trans.
  Amer. Math. Soc.* **372** (2019), 357–388.
-/

public section

open Filter ModularForm.GhostSeries Polynomial Topology
open scoped BigOperators Quaternion TensorProduct

namespace PaperLib.ModularForm.GhostSeries

/-! ### 1. Halo carriers, tame-order witnesses, and unconditional base/sharpness cases -/

/-- Index type `ℕ ⊕ ℕ` for boundary spectral-halo bands: `Sum.inl n` represents the singleton
`[n, n]` and `Sum.inr n` represents the open interval `(n, n + 1)`. -/
abbrev HaloBand : Type := ℕ ⊕ ℕ

/-- Membership of a real slope ratio in the halo band `I` (`[n, n]` or `(n, n + 1)`). -/
def HaloBand.memInterval (I : HaloBand) (x : ℝ) : Prop :=
  match I with
  | .inl n => x = (n : ℝ)
  | .inr n => (n : ℝ) < x ∧ x < (n : ℝ) + 1

@[simp]
theorem HaloBand.memInterval_inl (n : ℕ) (x : ℝ) :
    HaloBand.memInterval (.inl n) x ↔ x = (n : ℝ) :=
  Iff.rfl

theorem HaloBand.memInterval_inr (n : ℕ) (x : ℝ) :
    HaloBand.memInterval (.inr n) x ↔ (n : ℝ) < x ∧ x < (n : ℝ) + 1 :=
  Iff.rfl

/-- Boundary annulus condition `p⁻¹ < ‖w_⋆‖ < 1` on `ℂ_[p]`. -/
def IsWeightBoundaryPoint (p : ℕ) [Fact p.Prime] (w_star : ℂ_[p]) : Prop :=
  (p : ℝ)⁻¹ < ‖w_star‖ ∧ ‖w_star‖ < 1

/-- Equivalence of `p⁻¹ < ‖w_⋆‖ < 1` with `0 < v_p(w_⋆) < 1` in `ℂ_[p]` (under standard Lean
axioms). -/
theorem isWeightBoundaryPoint_iff_padicNormAddVal {p : ℕ} [Fact p.Prime] (w_star : ℂ_[p]) :
    IsWeightBoundaryPoint p w_star ↔
      w_star ≠ 0 ∧ 0 < (padicNormAddVal p ℂ_[p] w_star).untop₀ ∧
        (padicNormAddVal p ℂ_[p] w_star).untop₀ < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  constructor
  · rintro ⟨hlow, hhigh⟩
    have hw0 : w_star ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlow
      linarith [inv_pos.mpr hp0]
    refine ⟨hw0, ?_, ?_⟩
    · rw [padicNormAddVal_apply_of_ne_zero hw0, WithTop.untop₀_coe, div_pos_iff_of_pos_right hlogp,
        neg_pos]
      exact Real.log_neg (norm_pos_iff.mpr hw0) hhigh
    · rw [padicNormAddVal_apply_of_ne_zero hw0, WithTop.untop₀_coe, div_lt_one hlogp]
      have hlog_gt : Real.log ((p : ℝ)⁻¹) < Real.log ‖w_star‖ :=
        Real.log_lt_log (inv_pos.mpr hp0) hlow
      rw [Real.log_inv] at hlog_gt
      linarith
  · rintro ⟨hw0, hv_pos, hv_lt⟩
    rw [IsWeightBoundaryPoint, norm_eq_rpow_padicNormAddVal (p := p) hw0]
    refine ⟨?_, ?_⟩
    · rw [← Real.rpow_neg_one (p : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
    · exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

/-- An entire Fredholm power series family over the open `p`-adic weight unit disc `{‖w_⋆‖ < 1}` in
`ℂ_[p]`, assigning to each `w_⋆` a power series `F w_⋆ ∈ ℂ_[p]⟦t⟧` with constant term `1` that
converges on all of `ℂ_[p]`. -/
@[ext]
structure EntireFredholmFamily (p : ℕ) [Fact p.Prime] where
  /-- Power series specialization at `w_⋆ ∈ ℂ_[p]`. -/
  series : ℂ_[p] → PowerSeries ℂ_[p]
  /-- Constant coefficient normalization `F(w_⋆, 0) = 1`. -/
  constantCoeff_eq_one : ∀ w_star : ℂ_[p], ‖w_star‖ < 1 →
    PowerSeries.constantCoeff (series w_star) = 1
  /-- Entirety in `t` for every `w_⋆` in the open unit disc. -/
  summable_at : ∀ w_star : ℂ_[p], ‖w_star‖ < 1 → ∀ t : ℂ_[p],
    Summable fun n : ℕ ↦ PowerSeries.coeff n (series w_star) * t ^ n

/-- Boundary spectral zero locus `Spc_{(0, 1)}(F) ⊆ ℂ_[p] × ℂ_[p]ˣ` consisting of pairs
`(w_⋆, a_p)` with `w_⋆ ∈ W_{(0, 1)}` and `F(w_⋆, a_p⁻¹) = 0`. -/
def EntireFredholmFamily.boundarySpectralLocus {p : ℕ} [Fact p.Prime]
    (F : EntireFredholmFamily p) : Set (ℂ_[p] × ℂ_[p]ˣ) :=
  {pt | IsWeightBoundaryPoint p pt.1 ∧
    ∑' n : ℕ, PowerSeries.coeff n (F.series pt.1) * ((pt.2⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ^ n = 0}

theorem EntireFredholmFamily.mem_boundarySpectralLocus_iff {p : ℕ} [Fact p.Prime]
    (F : EntireFredholmFamily p) (pt : ℂ_[p] × ℂ_[p]ˣ) :
    pt ∈ F.boundarySpectralLocus ↔
      IsWeightBoundaryPoint p pt.1 ∧
        ∑' n : ℕ, PowerSeries.coeff n (F.series pt.1) * ((pt.2⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ^ n = 0 :=
  Iff.rfl

/-- Global `ℤ`-order `Λ ⊆ ℍ[ℚ, q₁, q₂]` of tame level `N ≥ 1`: `Λ` is a `ℤ`-order in the quaternion
algebra `ℍ[ℚ, q₁, q₂]` and at every prime `ℓ ∤ N`, `ℍ[ℚ, q₁, q₂]` splits over `ℚ_[ℓ]` via an
isomorphism mapping `Λ` into `M_2(ℤ_[ℓ])` whose `ℤ_[ℓ]`-span equals all of `M_2(ℤ_[ℓ])`. -/
def IsRatQuatTameOrder (q₁ q₂ : ℚˣ)
    (Λ : Subalgebra ℤ ℍ[ℚ,(q₁ : ℚ),(q₂ : ℚ)]) (N : ℕ) : Prop :=
  TauCeti.IntegralOrder.IsOrder ℚ Λ ∧ 1 ≤ N ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ N →
      ∃ φ : ℚ_[ℓ] ⊗[ℚ] ℍ[ℚ,(q₁ : ℚ),(q₂ : ℚ)] ≃ₐ[ℚ_[ℓ]] Matrix (Fin 2) (Fin 2) ℚ_[ℓ],
        (∀ x ∈ Λ, ∀ i j : Fin 2,
          ‖φ (1 ⊗ₜ[ℚ] (x : ℍ[ℚ,(q₁ : ℚ),(q₂ : ℚ)])) i j‖ ≤ 1) ∧
        ∀ M : Matrix (Fin 2) (Fin 2) ℚ_[ℓ], (∀ i j : Fin 2, ‖M i j‖ ≤ 1) →
          M ∈ Submodule.span ℤ_[ℓ]
            ((fun x : ℍ[ℚ,(q₁ : ℚ),(q₂ : ℚ)] ↦ φ (1 ⊗ₜ[ℚ] x)) ''
              (Λ : Set ℍ[ℚ,(q₁ : ℚ),(q₂ : ℚ)]))

theorem isRatQuatTameOrder_iff (q₁ q₂ : ℚˣ)
    (Λ : Subalgebra ℤ ℍ[ℚ,(q₁ : ℚ),(q₂ : ℚ)]) (N : ℕ) :
    IsRatQuatTameOrder q₁ q₂ Λ N ↔
      TauCeti.IntegralOrder.IsOrder ℚ Λ ∧ 1 ≤ N ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ N →
          ∃ φ : ℚ_[ℓ] ⊗[ℚ] ℍ[ℚ,(q₁ : ℚ),(q₂ : ℚ)] ≃ₐ[ℚ_[ℓ]] Matrix (Fin 2) (Fin 2) ℚ_[ℓ],
            (∀ x ∈ Λ, ∀ i j : Fin 2,
              ‖φ (1 ⊗ₜ[ℚ] (x : ℍ[ℚ,(q₁ : ℚ),(q₂ : ℚ)])) i j‖ ≤ 1) ∧
            ∀ M : Matrix (Fin 2) (Fin 2) ℚ_[ℓ], (∀ i j : Fin 2, ‖M i j‖ ≤ 1) →
              M ∈ Submodule.span ℤ_[ℓ]
                ((fun x : ℍ[ℚ,(q₁ : ℚ),(q₂ : ℚ)] ↦ φ (1 ⊗ₜ[ℚ] x)) ''
                  (Λ : Set ℍ[ℚ,(q₁ : ℚ),(q₂ : ℚ)])) :=
  Iff.rfl

private def splitQuatToMatQ :
    ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun q := !![q.re + q.imI, q.imJ + q.imK; q.imJ - q.imK, q.re - q.imI]
  invFun M :=
    ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2, (M 0 1 + M 1 0) / 2, (M 0 1 - M 1 0) / 2⟩
  left_inv q := by ext <;> simp
  right_inv M := by
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> ring
  map_mul' a b := by
    rw [Matrix.mul_fin_two]
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
  map_add' a b := by
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> ring
  commutes' r := by
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [Algebra.algebraMap_eq_smul_one]

/-- Maximal split `ℤ`-order `M_2(ℤ)` inside `ℍ[ℚ, 1, 1]`, realized as the quaternions
`q ∈ ℍ[ℚ, 1, 1]` whose matrix image `!![q.re + q.imI, q.imJ + q.imK; q.imJ - q.imK, q.re - q.imI]`
has integer entries. -/
def splitQuatMatOrder : Subalgebra ℤ ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] where
  carrier := {q | ∃ z₀₀ z₀₁ z₁₀ z₁₁ : ℤ,
    q.re + q.imI = z₀₀ ∧ q.imJ + q.imK = z₀₁ ∧ q.imJ - q.imK = z₁₀ ∧ q.re - q.imI = z₁₁}
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨a₀₀, a₀₁, a₁₀, a₁₁, ha₀₀, ha₀₁, ha₁₀, ha₁₁⟩
    rcases hb with ⟨b₀₀, b₀₁, b₁₀, b₁₁, hb₀₀, hb₀₁, hb₁₀, hb₁₁⟩
    have h00 : (a * b).re + (a * b).imI =
        (a.re + a.imI) * (b.re + b.imI) + (a.imJ + a.imK) * (b.imJ - b.imK) := by
      simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul]; ring
    have h01 : (a * b).imJ + (a * b).imK =
        (a.re + a.imI) * (b.imJ + b.imK) + (a.imJ + a.imK) * (b.re - b.imI) := by
      simp [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]; ring
    have h10 : (a * b).imJ - (a * b).imK =
        (a.imJ - a.imK) * (b.re + b.imI) + (a.re - a.imI) * (b.imJ - b.imK) := by
      simp [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]; ring
    have h11 : (a * b).re - (a * b).imI =
        (a.imJ - a.imK) * (b.imJ + b.imK) + (a.re - a.imI) * (b.re - b.imI) := by
      simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul]; ring
    refine ⟨a₀₀ * b₀₀ + a₀₁ * b₁₀, a₀₀ * b₀₁ + a₀₁ * b₁₁,
      a₁₀ * b₀₀ + a₁₁ * b₁₀, a₁₀ * b₀₁ + a₁₁ * b₁₁, ?_, ?_, ?_, ?_⟩
    · rw [h00, ha₀₀, ha₀₁, hb₀₀, hb₁₀]; push_cast; ring
    · rw [h01, ha₀₀, ha₀₁, hb₀₁, hb₁₁]; push_cast; ring
    · rw [h10, ha₁₀, ha₁₁, hb₀₀, hb₁₀]; push_cast; ring
    · rw [h11, ha₁₀, ha₁₁, hb₀₁, hb₁₁]; push_cast; ring
  one_mem' := ⟨1, 0, 0, 1, by simp, by simp, by simp, by simp⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨a₀₀, a₀₁, a₁₀, a₁₁, ha₀₀, ha₀₁, ha₁₀, ha₁₁⟩
    rcases hb with ⟨b₀₀, b₀₁, b₁₀, b₁₁, hb₀₀, hb₀₁, hb₁₀, hb₁₁⟩
    refine ⟨a₀₀ + b₀₀, a₀₁ + b₀₁, a₁₀ + b₁₀, a₁₁ + b₁₁, ?_, ?_, ?_, ?_⟩
    · simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add]; push_cast; linarith
    · simp only [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]; push_cast; linarith
    · simp only [QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]; push_cast; linarith
    · simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add]; push_cast; linarith
  zero_mem' := ⟨0, 0, 0, 0, by simp, by simp, by simp, by simp⟩
  algebraMap_mem' r := ⟨r, 0, 0, r,
    by simp [eq_intCast], by simp [eq_intCast], by simp [eq_intCast], by simp [eq_intCast]⟩

theorem mem_splitQuatMatOrder_iff (q : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)]) :
    q ∈ splitQuatMatOrder ↔
      ∃ z₀₀ z₀₁ z₁₀ z₁₁ : ℤ,
        q.re + q.imI = z₀₀ ∧ q.imJ + q.imK = z₀₁ ∧
          q.imJ - q.imK = z₁₀ ∧ q.re - q.imI = z₁₁ :=
  Iff.rfl

/-- Non-maximal `ℤ`-order `ℤ · 1 + 5 · M_2(ℤ)` inside `ℍ[ℚ, 1, 1]`, whose elements have
commutators divisible by `25` in `M_2(ℤ)` and which therefore fails tame-order surjectivity at
`ℓ = 5`. -/
def fiveScaledQuatOrder : Subalgebra ℤ ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] where
  carrier := {q | ∃ c : ℤ, ∃ y ∈ splitQuatMatOrder, q = (c : ℚ) • 1 + (5 : ℚ) • y}
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨c₁, y₁, hy₁, rfl⟩
    rcases hb with ⟨c₂, y₂, hy₂, rfl⟩
    refine ⟨c₁ * c₂,
      c₁ • y₂ + c₂ • y₁ + (5 : ℤ) • (y₁ * y₂),
      splitQuatMatOrder.add_mem
        (splitQuatMatOrder.add_mem (splitQuatMatOrder.smul_mem hy₂ c₁)
          (splitQuatMatOrder.smul_mem hy₁ c₂))
        (splitQuatMatOrder.smul_mem (splitQuatMatOrder.mul_mem hy₁ hy₂) 5),
      ?_⟩
    simp only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_mul, Int.cast_ofNat, mul_add, add_mul,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
    simp only [smul_smul, mul_comm (c₂ : ℚ) (c₁ : ℚ), mul_comm (c₂ : ℚ) 5]
    abel
  one_mem' := ⟨1, 0, splitQuatMatOrder.zero_mem, by simp⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨c₁, y₁, hy₁, rfl⟩
    rcases hb with ⟨c₂, y₂, hy₂, rfl⟩
    refine ⟨c₁ + c₂, y₁ + y₂, splitQuatMatOrder.add_mem hy₁ hy₂, ?_⟩
    push_cast
    simp only [add_smul, smul_add]
    abel
  zero_mem' := ⟨0, 0, splitQuatMatOrder.zero_mem, by simp⟩
  algebraMap_mem' r := ⟨r, 0, splitQuatMatOrder.zero_mem, by
    ext <;> simp [eq_intCast]⟩

theorem mem_fiveScaledQuatOrder_iff (q : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)]) :
    q ∈ fiveScaledQuatOrder ↔
      ∃ c : ℤ, ∃ y ∈ splitQuatMatOrder, q = (c : ℚ) • 1 + (5 : ℚ) • y :=
  Iff.rfl

private noncomputable def splitQuatToPadicMat (ℓ : ℕ) [Fact ℓ.Prime] :
    ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ_[ℓ] where
  toRingHom := (RingHom.mapMatrix (algebraMap ℚ ℚ_[ℓ])).comp splitQuatToMatQ.toRingHom
  commutes' r := by
    change Matrix.map (splitQuatToMatQ (algebraMap ℚ _ r)) (algebraMap ℚ ℚ_[ℓ]) = _
    rw [splitQuatToMatQ.commutes r]
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp

private def splitE₀₀ : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] := ⟨1 / 2, 1 / 2, 0, 0⟩

private def splitE₀₁ : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] := ⟨0, 0, 1 / 2, 1 / 2⟩

private def splitE₁₀ : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] := ⟨0, 0, 1 / 2, -1 / 2⟩

private def splitE₁₁ : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] := ⟨1 / 2, -1 / 2, 0, 0⟩

private lemma splitE₀₀_mem : splitE₀₀ ∈ splitQuatMatOrder :=
  ⟨1, 0, 0, 0, by norm_num [splitE₀₀], by norm_num [splitE₀₀],
    by norm_num [splitE₀₀], by norm_num [splitE₀₀]⟩

private lemma splitE₀₁_mem : splitE₀₁ ∈ splitQuatMatOrder :=
  ⟨0, 1, 0, 0, by norm_num [splitE₀₁], by norm_num [splitE₀₁],
    by norm_num [splitE₀₁], by norm_num [splitE₀₁]⟩

private lemma splitE₁₀_mem : splitE₁₀ ∈ splitQuatMatOrder :=
  ⟨0, 0, 1, 0, by norm_num [splitE₁₀], by norm_num [splitE₁₀],
    by norm_num [splitE₁₀], by norm_num [splitE₁₀]⟩

private lemma splitE₁₁_mem : splitE₁₁ ∈ splitQuatMatOrder :=
  ⟨0, 0, 0, 1, by norm_num [splitE₁₁], by norm_num [splitE₁₁],
    by norm_num [splitE₁₁], by norm_num [splitE₁₁]⟩

private lemma splitQuat_decomp (q : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)]) :
    q = (q.re + q.imI) • splitE₀₀ + (q.imJ + q.imK) • splitE₀₁ +
      (q.imJ - q.imK) • splitE₁₀ + (q.re - q.imI) • splitE₁₁ := by
  ext <;> simp [splitE₀₀, splitE₀₁, splitE₁₀, splitE₁₁] <;> ring

private lemma splitE_add : splitE₀₀ + splitE₁₁ = 1 := by
  ext <;> norm_num [splitE₀₀, splitE₁₁]

private lemma splitE_mul_table :
    splitE₀₀ * splitE₀₀ = splitE₀₀ ∧ splitE₀₀ * splitE₀₁ = splitE₀₁ ∧
    splitE₀₀ * splitE₁₀ = 0 ∧ splitE₀₀ * splitE₁₁ = 0 ∧
    splitE₀₁ * splitE₀₀ = 0 ∧ splitE₀₁ * splitE₀₁ = 0 ∧
    splitE₀₁ * splitE₁₀ = splitE₀₀ ∧ splitE₀₁ * splitE₁₁ = splitE₀₁ ∧
    splitE₁₀ * splitE₀₀ = splitE₁₀ ∧ splitE₁₀ * splitE₀₁ = splitE₁₁ ∧
    splitE₁₀ * splitE₁₀ = 0 ∧ splitE₁₀ * splitE₁₁ = 0 ∧
    splitE₁₁ * splitE₀₀ = 0 ∧ splitE₁₁ * splitE₀₁ = 0 ∧
    splitE₁₁ * splitE₁₀ = splitE₁₀ ∧ splitE₁₁ * splitE₁₁ = splitE₁₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> norm_num [splitE₀₀, splitE₀₁, splitE₁₀, splitE₁₁,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul])

private noncomputable def splitQuatBaseChangeToFun (ℓ : ℕ) [Fact ℓ.Prime] :
    ℚ_[ℓ] ⊗[ℚ] ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] →ₐ[ℚ_[ℓ]] Matrix (Fin 2) (Fin 2) ℚ_[ℓ] :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ_[ℓ] (Matrix (Fin 2) (Fin 2) ℚ_[ℓ]))
    (splitQuatToPadicMat ℓ)
    (fun c q ↦ show Commute (Algebra.ofId ℚ_[ℓ] (Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) c)
      (splitQuatToPadicMat ℓ q) from Algebra.commutes c (splitQuatToPadicMat ℓ q))

private lemma splitQuatBaseChangeToFun_tmul (ℓ : ℕ) [Fact ℓ.Prime] (c : ℚ_[ℓ])
    (q : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)]) :
    splitQuatBaseChangeToFun ℓ (c ⊗ₜ[ℚ] q) = c • splitQuatToPadicMat ℓ q := by
  rw [splitQuatBaseChangeToFun, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
    Algebra.smul_def]

private lemma splitQuatBaseChangeToFun_one_tmul (ℓ : ℕ) [Fact ℓ.Prime]
    (q : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)]) :
    splitQuatBaseChangeToFun ℓ (1 ⊗ₜ[ℚ] q) = splitQuatToPadicMat ℓ q := by
  rw [splitQuatBaseChangeToFun_tmul, one_smul]

private lemma splitQuatBaseChangeToFun_splitE (ℓ : ℕ) [Fact ℓ.Prime] :
    splitQuatBaseChangeToFun ℓ (1 ⊗ₜ[ℚ] splitE₀₀) = Matrix.single 0 0 (1 : ℚ_[ℓ]) ∧
    splitQuatBaseChangeToFun ℓ (1 ⊗ₜ[ℚ] splitE₀₁) = Matrix.single 0 1 (1 : ℚ_[ℓ]) ∧
    splitQuatBaseChangeToFun ℓ (1 ⊗ₜ[ℚ] splitE₁₀) = Matrix.single 1 0 (1 : ℚ_[ℓ]) ∧
    splitQuatBaseChangeToFun ℓ (1 ⊗ₜ[ℚ] splitE₁₁) = Matrix.single 1 1 (1 : ℚ_[ℓ]) := by
  simp only [splitQuatBaseChangeToFun_one_tmul]
  have hhalf : (2 : ℚ_[ℓ])⁻¹ + (2 : ℚ_[ℓ])⁻¹ = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply Matrix.ext
      rw [Fin.forall_fin_two]
      simp only [Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp [splitQuatToPadicMat, splitQuatToMatQ, splitE₀₀, splitE₀₁, splitE₁₀, splitE₁₁,
          neg_div, hhalf]

private noncomputable def splitQuatBaseChangeEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    ℚ_[ℓ] ⊗[ℚ] ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] ≃ₐ[ℚ_[ℓ]] Matrix (Fin 2) (Fin 2) ℚ_[ℓ] :=
  let invFun : Matrix (Fin 2) (Fin 2) ℚ_[ℓ] →ₐ[ℚ_[ℓ]]
      ℚ_[ℓ] ⊗[ℚ] ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] :=
    { toFun := fun M ↦
        M 0 0 ⊗ₜ[ℚ] splitE₀₀ + M 0 1 ⊗ₜ[ℚ] splitE₀₁ +
          M 1 0 ⊗ₜ[ℚ] splitE₁₀ + M 1 1 ⊗ₜ[ℚ] splitE₁₁
      map_one' := by
        simp only [Matrix.one_apply, Fin.reduceEq, ↓reduceIte, TensorProduct.zero_tmul, add_zero,
          ← TensorProduct.tmul_add, splitE_add, Algebra.TensorProduct.one_def]
      map_mul' := fun A B ↦ by
        obtain ⟨h00_00, h00_01, h00_10, h00_11, h01_00, h01_01, h01_10, h01_11,
          h10_00, h10_01, h10_10, h10_11, h11_00, h11_01, h11_10, h11_11⟩ := splitE_mul_table
        simp only [Matrix.mul_apply, Fin.sum_univ_two, add_mul, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, h00_00, h00_01, h00_10, h00_11,
          h01_00, h01_01, h01_10, h01_11, h10_00, h10_01, h10_10, h10_11,
          h11_00, h11_01, h11_10, h11_11, TensorProduct.tmul_zero, TensorProduct.add_tmul,
          add_zero, zero_add]
        abel
      map_zero' := by simp
      map_add' := fun A B ↦ by
        simp only [Matrix.add_apply, TensorProduct.add_tmul]
        abel
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
          Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, TensorProduct.zero_tmul,
          add_zero, ← TensorProduct.tmul_add, splitE_add]
        rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one] }
  AlgEquiv.ofAlgHom (splitQuatBaseChangeToFun ℓ) invFun
    (AlgHom.ext fun M ↦ by
      obtain ⟨he00, he01, he10, he11⟩ := splitQuatBaseChangeToFun_splitE ℓ
      have hlift : ∀ (c : ℚ_[ℓ]) (e : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)]),
          splitQuatBaseChangeToFun ℓ (c ⊗ₜ[ℚ] e) =
            c • splitQuatBaseChangeToFun ℓ (1 ⊗ₜ[ℚ] e) := fun c e ↦ by
        rw [splitQuatBaseChangeToFun_tmul, splitQuatBaseChangeToFun_one_tmul]
      have k00 : splitQuatBaseChangeToFun ℓ (M 0 0 ⊗ₜ[ℚ] splitE₀₀) =
          M 0 0 • Matrix.single 0 0 1 := by rw [hlift, he00]
      have k01 : splitQuatBaseChangeToFun ℓ (M 0 1 ⊗ₜ[ℚ] splitE₀₁) =
          M 0 1 • Matrix.single 0 1 1 := by rw [hlift, he01]
      have k10 : splitQuatBaseChangeToFun ℓ (M 1 0 ⊗ₜ[ℚ] splitE₁₀) =
          M 1 0 • Matrix.single 1 0 1 := by rw [hlift, he10]
      have k11 : splitQuatBaseChangeToFun ℓ (M 1 1 ⊗ₜ[ℚ] splitE₁₁) =
          M 1 1 • Matrix.single 1 1 1 := by rw [hlift, he11]
      change splitQuatBaseChangeToFun ℓ (M 0 0 ⊗ₜ[ℚ] splitE₀₀ + M 0 1 ⊗ₜ[ℚ] splitE₀₁ +
        M 1 0 ⊗ₜ[ℚ] splitE₁₀ + M 1 1 ⊗ₜ[ℚ] splitE₁₁) = M
      rw [map_add, map_add, map_add, k00, k01, k10, k11]
      apply Matrix.ext; rw [Fin.forall_fin_two]; simp only [Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp)
    (Algebra.TensorProduct.ext
      (AlgHom.ext fun c ↦ by
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply,
          splitQuatBaseChangeToFun_tmul, map_one, Algebra.smul_def, mul_one]
        change invFun (algebraMap ℚ_[ℓ] (Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) c) = c ⊗ₜ[ℚ] 1
        rw [invFun.commutes c, Algebra.TensorProduct.algebraMap_apply]
        rfl)
      (AlgHom.ext fun q ↦ by
        simp only [AlgHom.coe_restrictScalars', AlgHom.comp_apply,
          Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply,
          splitQuatBaseChangeToFun_one_tmul]
        change (splitQuatToPadicMat ℓ q 0 0) ⊗ₜ[ℚ] splitE₀₀ +
          (splitQuatToPadicMat ℓ q 0 1) ⊗ₜ[ℚ] splitE₀₁ +
          (splitQuatToPadicMat ℓ q 1 0) ⊗ₜ[ℚ] splitE₁₀ +
          (splitQuatToPadicMat ℓ q 1 1) ⊗ₜ[ℚ] splitE₁₁ = 1 ⊗ₜ[ℚ] q
        have htmul : ∀ (r : ℚ) (e : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)]),
            (algebraMap ℚ ℚ_[ℓ] r) ⊗ₜ[ℚ] e = 1 ⊗ₜ[ℚ] (r • e) := fun r e ↦ by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        have h00 : splitQuatToPadicMat ℓ q 0 0 = algebraMap ℚ ℚ_[ℓ] (q.re + q.imI) := rfl
        have h01 : splitQuatToPadicMat ℓ q 0 1 = algebraMap ℚ ℚ_[ℓ] (q.imJ + q.imK) := rfl
        have h10 : splitQuatToPadicMat ℓ q 1 0 = algebraMap ℚ ℚ_[ℓ] (q.imJ - q.imK) := rfl
        have h11 : splitQuatToPadicMat ℓ q 1 1 = algebraMap ℚ ℚ_[ℓ] (q.re - q.imI) := rfl
        rw [h00, h01, h10, h11, htmul, htmul, htmul, htmul, ← TensorProduct.tmul_add,
          ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← splitQuat_decomp q]))

/-- **Positive tame-order witness** (under standard Lean axioms): the maximal split order
`splitQuatMatOrder ⊆ ℍ[ℚ, 1, 1]` is a rational quaternionic tame order of level `N = 1`. -/
theorem isRatQuatTameOrder_splitQuatMatOrder :
    IsRatQuatTameOrder 1 1 splitQuatMatOrder 1 := by
  refine ⟨?_, le_rfl, fun ℓ _ _ ↦ ?_⟩
  · rw [TauCeti.IntegralOrder.isOrder_iff]
    refine ⟨?_, ?_⟩
    · let f : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ↥splitQuatMatOrder :=
        { toFun := fun M ↦
            ⟨(M 0 0 : ℚ) • splitE₀₀ + (M 0 1 : ℚ) • splitE₀₁ +
              (M 1 0 : ℚ) • splitE₁₀ + (M 1 1 : ℚ) • splitE₁₁,
              ⟨M 0 0, M 0 1, M 1 0, M 1 1,
                by simp [splitE₀₀, splitE₀₁, splitE₁₀, splitE₁₁]; ring,
                by simp [splitE₀₀, splitE₀₁, splitE₁₀, splitE₁₁]; ring,
                by simp [splitE₀₀, splitE₀₁, splitE₁₀, splitE₁₁]; ring,
                by simp [splitE₀₀, splitE₀₁, splitE₁₀, splitE₁₁]; ring⟩⟩
          map_add' := fun A B ↦ by
            apply Subtype.ext
            change _ = ((A 0 0 : ℚ) • splitE₀₀ + (A 0 1 : ℚ) • splitE₀₁ +
                (A 1 0 : ℚ) • splitE₁₀ + (A 1 1 : ℚ) • splitE₁₁) +
              ((B 0 0 : ℚ) • splitE₀₀ + (B 0 1 : ℚ) • splitE₀₁ +
                (B 1 0 : ℚ) • splitE₁₀ + (B 1 1 : ℚ) • splitE₁₁)
            simp only [Matrix.add_apply, Int.cast_add, add_smul]
            abel
          map_smul' := fun c A ↦ by
            apply Subtype.ext
            change ((c * A 0 0 : ℤ) : ℚ) • splitE₀₀ + ((c * A 0 1 : ℤ) : ℚ) • splitE₀₁ +
                ((c * A 1 0 : ℤ) : ℚ) • splitE₁₀ + ((c * A 1 1 : ℤ) : ℚ) • splitE₁₁ =
              c • ((A 0 0 : ℚ) • splitE₀₀ + (A 0 1 : ℚ) • splitE₀₁ +
                (A 1 0 : ℚ) • splitE₁₀ + (A 1 1 : ℚ) • splitE₁₁)
            rw [← Int.cast_smul_eq_zsmul ℚ]
            simp only [Int.cast_mul, smul_add, mul_smul] }
      refine Module.Finite.of_surjective f fun ⟨q, hq⟩ ↦ ?_
      rcases hq with ⟨z₀₀, z₀₁, z₁₀, z₁₁, h₀₀, h₀₁, h₁₀, h₁₁⟩
      refine ⟨!![z₀₀, z₀₁; z₁₀, z₁₁], Subtype.ext ?_⟩
      change (z₀₀ : ℚ) • splitE₀₀ + (z₀₁ : ℚ) • splitE₀₁ +
        (z₁₀ : ℚ) • splitE₁₀ + (z₁₁ : ℚ) • splitE₁₁ = q
      rw [← h₀₀, ← h₀₁, ← h₁₀, ← h₁₁, ← splitQuat_decomp q]
    · rw [eq_top_iff]
      intro q _
      rw [splitQuat_decomp q]
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span splitE₀₀_mem))
            (Submodule.smul_mem _ _ (Submodule.subset_span splitE₀₁_mem)))
          (Submodule.smul_mem _ _ (Submodule.subset_span splitE₁₀_mem)))
        (Submodule.smul_mem _ _ (Submodule.subset_span splitE₁₁_mem))
  · refine ⟨splitQuatBaseChangeEquiv ℓ, fun x hx i j ↦ ?_, fun M hM ↦ ?_⟩
    · rcases hx with ⟨z₀₀, z₀₁, z₁₀, z₁₁, h₀₀, h₀₁, h₁₀, h₁₁⟩
      have hφ : splitQuatBaseChangeEquiv ℓ (1 ⊗ₜ[ℚ] x) = splitQuatToPadicMat ℓ x :=
        splitQuatBaseChangeToFun_one_tmul ℓ x
      rw [hφ]
      revert i j
      rw [Fin.forall_fin_two]
      simp only [Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · change ‖algebraMap ℚ ℚ_[ℓ] (x.re + x.imI)‖ ≤ 1
        rw [h₀₀, map_intCast]; exact Padic.norm_int_le_one z₀₀
      · change ‖algebraMap ℚ ℚ_[ℓ] (x.imJ + x.imK)‖ ≤ 1
        rw [h₀₁, map_intCast]; exact Padic.norm_int_le_one z₀₁
      · change ‖algebraMap ℚ ℚ_[ℓ] (x.imJ - x.imK)‖ ≤ 1
        rw [h₁₀, map_intCast]; exact Padic.norm_int_le_one z₁₀
      · change ‖algebraMap ℚ ℚ_[ℓ] (x.re - x.imI)‖ ≤ 1
        rw [h₁₁, map_intCast]; exact Padic.norm_int_le_one z₁₁
    · obtain ⟨h00, h01, h10, h11⟩ := splitQuatBaseChangeToFun_splitE ℓ
      change splitQuatBaseChangeEquiv ℓ (1 ⊗ₜ[ℚ] splitE₀₀) = Matrix.single 0 0 1 at h00
      change splitQuatBaseChangeEquiv ℓ (1 ⊗ₜ[ℚ] splitE₀₁) = Matrix.single 0 1 1 at h01
      change splitQuatBaseChangeEquiv ℓ (1 ⊗ₜ[ℚ] splitE₁₀) = Matrix.single 1 0 1 at h10
      change splitQuatBaseChangeEquiv ℓ (1 ⊗ₜ[ℚ] splitE₁₁) = Matrix.single 1 1 1 at h11
      have hsmul : ∀ (c : ℚ_[ℓ]) (hc : ‖c‖ ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]),
          (⟨c, hc⟩ : ℤ_[ℓ]) • A = c • A := fun _ _ _ ↦ rfl
      have hM_eq : M =
          (⟨M 0 0, hM 0 0⟩ : ℤ_[ℓ]) • splitQuatBaseChangeEquiv ℓ (1 ⊗ₜ[ℚ] splitE₀₀) +
          (⟨M 0 1, hM 0 1⟩ : ℤ_[ℓ]) • splitQuatBaseChangeEquiv ℓ (1 ⊗ₜ[ℚ] splitE₀₁) +
          (⟨M 1 0, hM 1 0⟩ : ℤ_[ℓ]) • splitQuatBaseChangeEquiv ℓ (1 ⊗ₜ[ℚ] splitE₁₀) +
          (⟨M 1 1, hM 1 1⟩ : ℤ_[ℓ]) • splitQuatBaseChangeEquiv ℓ (1 ⊗ₜ[ℚ] splitE₁₁) := by
        rw [h00, h01, h10, h11, hsmul, hsmul, hsmul, hsmul]
        apply Matrix.ext; rw [Fin.forall_fin_two]; simp only [Fin.forall_fin_two]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp
      rw [hM_eq]
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨splitE₀₀, splitE₀₀_mem, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨splitE₀₁, splitE₀₁_mem, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨splitE₁₀, splitE₁₀_mem, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨splitE₁₁, splitE₁₁_mem, rfl⟩))

private lemma norm_linearMap_le_of_mem_span {p : ℕ} [Fact p.Prime] {r : ℝ} (hr : 0 ≤ r)
    {S : Set (Matrix (Fin 2) (Fin 2) ℚ_[p])}
    (L : Matrix (Fin 2) (Fin 2) ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p])
    (hS : ∀ m ∈ S, ‖L m‖ ≤ r) {m : Matrix (Fin 2) (Fin 2) ℚ_[p]}
    (hm : m ∈ Submodule.span ℤ_[p] S) : ‖L m‖ ≤ r := by
  induction hm using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simpa using hr
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    change ‖L ((a : ℚ_[p]) • x)‖ ≤ r
    rw [map_smul, smul_eq_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (PadicInt.norm_le_one a) (norm_nonneg _)).trans
      (by simpa using hx)

/-- **Negative sharpness witness** (under standard Lean axioms): the scaled order
`fiveScaledQuatOrder = ℤ · 1 + 5 · M_2(ℤ)` fails `IsRatQuatTameOrder 1 1 fiveScaledQuatOrder 1`
at the unramified prime `ℓ = 5`. -/
theorem not_isRatQuatTameOrder_fiveScaledQuatOrder_one :
    ¬ IsRatQuatTameOrder 1 1 fiveScaledQuatOrder 1 := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨φ, h_int, h_surj⟩ := h.2.2 5 (by decide)
  set S : Set (Matrix (Fin 2) (Fin 2) ℚ_[5]) :=
    (fun x : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] ↦ φ (1 ⊗ₜ[ℚ] x)) ''
      (fiveScaledQuatOrder : Set ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)])
  have hS_norm : ∀ A ∈ S, ∀ i j : Fin 2, ‖A i j‖ ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩ i j
    exact h_int x hx i j
  have hgen : ∀ g ∈ S, ∀ h_m ∈ S, ∀ k ∈ S,
      ‖(g * (h_m * k - k * h_m)).trace‖ ≤ (5 : ℝ)⁻¹ := by
    rintro g hg _ ⟨y, ⟨c₁, u, hu, rfl⟩, rfl⟩ _ ⟨z, ⟨c₂, v, hv, rfl⟩, rfl⟩
    let w : ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] := (5 : ℚ) • (u * v - v * u)
    have hw_mem : w ∈ fiveScaledQuatOrder :=
      ⟨0, u * v - v * u, splitQuatMatOrder.sub_mem (splitQuatMatOrder.mul_mem hu hv)
        (splitQuatMatOrder.mul_mem hv hu), by simp [w]⟩
    have hcomm_q :
        ((c₁ : ℚ) • 1 + (5 : ℚ) • u) * ((c₂ : ℚ) • 1 + (5 : ℚ) • v) -
          ((c₂ : ℚ) • 1 + (5 : ℚ) • v) * ((c₁ : ℚ) • 1 + (5 : ℚ) • u) = (5 : ℕ) • w := by
      rw [← Nat.cast_smul_eq_nsmul ℚ]
      ext <;>
        simp [w, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
        ring
    have hcomm_M :
        φ (1 ⊗ₜ[ℚ] ((c₁ : ℚ) • 1 + (5 : ℚ) • u)) *
          φ (1 ⊗ₜ[ℚ] ((c₂ : ℚ) • 1 + (5 : ℚ) • v)) -
        φ (1 ⊗ₜ[ℚ] ((c₂ : ℚ) • 1 + (5 : ℚ) • v)) *
          φ (1 ⊗ₜ[ℚ] ((c₁ : ℚ) • 1 + (5 : ℚ) • u)) =
          (5 : ℚ_[5]) • φ (1 ⊗ₜ[ℚ] w) := by
      have h5w : (1 : ℚ_[5]) ⊗ₜ[ℚ] ((5 : ℕ) • w) = (5 : ℕ) • ((1 : ℚ_[5]) ⊗ₜ[ℚ] w) :=
        map_nsmul (TensorProduct.mk ℚ ℚ_[5] ℍ[ℚ,((1 : ℚˣ) : ℚ),((1 : ℚˣ) : ℚ)] 1) 5 w
      rw [← map_mul, ← map_mul, ← map_sub, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.tmul_sub, hcomm_q,
        h5w, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[5], Nat.cast_ofNat]
    rw [hcomm_M, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul, norm_mul,
      show ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ by simpa using (Padic.norm_p (p := 5))]
    have hmul_le : ∀ i j : Fin 2, ‖(g * φ (1 ⊗ₜ[ℚ] w)) i j‖ ≤ 1 := fun i j ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;>
        · rw [norm_mul]
          simpa using mul_le_mul (hS_norm g hg _ _) (h_int w hw_mem _ _) (norm_nonneg _) zero_le_one
    have htr_le : ‖(g * φ (1 ⊗ₜ[ℚ] w)).trace‖ ≤ 1 := by
      change ‖∑ i : Fin 2, (g * φ (1 ⊗ₜ[ℚ] w)) i i‖ ≤ 1
      rw [Fin.sum_univ_two]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hmul_le 0 0) (hmul_le 1 1))
    simpa using mul_le_mul_of_nonneg_left htr_le (by norm_num : (0 : ℝ) ≤ (5 : ℝ)⁻¹)
  have hspan1 : ∀ g ∈ S, ∀ h_m ∈ S, ∀ C ∈ Submodule.span ℤ_[5] S,
      ‖(g * (h_m * C - C * h_m)).trace‖ ≤ (5 : ℝ)⁻¹ := fun g hg h_m hh C hC ↦
    norm_linearMap_le_of_mem_span (by norm_num)
      { toFun := fun X ↦ (g * (h_m * X - X * h_m)).trace
        map_add' := fun X Y ↦ by
          rw [← Matrix.trace_add]; congr 1
          simp only [mul_add, add_mul, mul_sub]; abel
        map_smul' := fun r X ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc, ← smul_sub, Matrix.trace_smul] }
      (hgen g hg h_m hh) hC
  have hspan2 : ∀ g ∈ S, ∀ B ∈ Submodule.span ℤ_[5] S, ∀ C ∈ Submodule.span ℤ_[5] S,
      ‖(g * (B * C - C * B)).trace‖ ≤ (5 : ℝ)⁻¹ := fun g hg B hB C hC ↦
    norm_linearMap_le_of_mem_span (by norm_num)
      { toFun := fun X ↦ (g * (X * C - C * X)).trace
        map_add' := fun X Y ↦ by
          rw [← Matrix.trace_add]; congr 1
          simp only [mul_add, add_mul, mul_sub]; abel
        map_smul' := fun r X ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc, ← smul_sub, Matrix.trace_smul] }
      (fun h_m hh ↦ hspan1 g hg h_m hh C hC) hB
  have hspan3 : ∀ A ∈ Submodule.span ℤ_[5] S, ∀ B ∈ Submodule.span ℤ_[5] S,
      ∀ C ∈ Submodule.span ℤ_[5] S, ‖(A * (B * C - C * B)).trace‖ ≤ (5 : ℝ)⁻¹ :=
    fun A hA B hB C hC ↦
      norm_linearMap_le_of_mem_span (by norm_num)
        { toFun := fun X ↦ (X * (B * C - C * B)).trace
          map_add' := fun X Y ↦ by rw [← Matrix.trace_add, add_mul]
          map_smul' := fun r X ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, Algebra.smul_mul_assoc, Matrix.trace_smul] }
        (fun g hg ↦ hspan2 g hg B hB C hC) hA
  have hE_norm : ∀ i j : Fin 2, ∀ a b : Fin 2, ‖Matrix.single i j (1 : ℚ_[5]) a b‖ ≤ 1 := by
    intro i j a b
    rw [Matrix.single_apply]
    split_ifs <;> simp
  have hE00 : Matrix.single (0 : Fin 2) 0 (1 : ℚ_[5]) ∈ Submodule.span ℤ_[5] S :=
    h_surj _ (hE_norm 0 0)
  have hE01 : Matrix.single (0 : Fin 2) 1 (1 : ℚ_[5]) ∈ Submodule.span ℤ_[5] S :=
    h_surj _ (hE_norm 0 1)
  have hE10 : Matrix.single (1 : Fin 2) 0 (1 : ℚ_[5]) ∈ Submodule.span ℤ_[5] S :=
    h_surj _ (hE_norm 1 0)
  have hbound := hspan3 _ hE00 _ hE01 _ hE10
  have heval :
      ((Matrix.single (0 : Fin 2) 0 (1 : ℚ_[5]) *
        (Matrix.single (0 : Fin 2) 1 (1 : ℚ_[5]) * Matrix.single (1 : Fin 2) 0 (1 : ℚ_[5]) -
         Matrix.single (1 : Fin 2) 0 (1 : ℚ_[5]) * Matrix.single (0 : Fin 2) 1 (1 : ℚ_[5]))) :
          Matrix (Fin 2) (Fin 2) ℚ_[5]).trace = 1 := by
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul, mul_sub,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ (by decide),
      one_mul, sub_zero]
    change ∑ i : Fin 2, Matrix.single (0 : Fin 2) 0 (1 : ℚ_[5]) i i = 1
    rw [Fin.sum_univ_two]
    simp
  rw [heval, norm_one] at hbound
  norm_num at hbound

/-- **Single-hypothesis sharpness witness** (`s ≠ 0` at `n = 1`, under standard Lean axioms): at
`(p, a, s, n) = (7, 2, 4, 1)` (`ε = ω^2 × 1`), `(ghostCoeffPoly 7 2 4 1).natDegree = 1 ≠ 0`,
showing the hypothesis `s = 0` in the degree-zero characterization cannot be dropped. -/
theorem natDegree_ghostCoeffPoly_seven_two_four_one {p : ℕ} [Fact p.Prime] (hp : p = 7) :
    (ghostCoeffPoly p 2 4 1).natDegree = 1 := by
  subst hp
  rw [natDegree_ghostCoeffPoly, ghostSupportBound_eq]
  simp only [ghostExp_eq, unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq,
    modSubOne_eq]
  decide

/-- **Unconditional degree-`3` base case** (`(p, a, s, n) = (7, 2, 0, 2)`, under standard Lean
axioms): `(ghostCoeffPoly 7 2 0 2).natDegree = 3`. -/
theorem natDegree_ghostCoeffPoly_seven_two_zero_two {p : ℕ} [Fact p.Prime] (hp : p = 7) :
    (ghostCoeffPoly p 2 0 2).natDegree = 3 := by
  subst hp
  rw [natDegree_ghostCoeffPoly, ghostSupportBound_eq]
  simp only [ghostExp_eq, unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq,
    modSubOne_eq]
  decide

/-! ### 2. Ghost-series theorems under standard Lean axioms -/

/-- **Liu–Truong–Xiao–Zhao ghost degree monotonicity and Gouvêa bound** (proved unconditionally
under standard Lean axioms from `GhostDegreeGrowth` and `GhostGouveaBound`): for `p ≥ 7`,
`1 ≤ a ≤ p - 4`, and `s < p - 1`:
1. the degree increments `deg g_{n+1} - deg g_n` are strictly increasing in `n`;
2. for `n ≥ 1`, `deg g_n = 0` holds if and only if `s = 0` and `n = 1`;
3. at every weight `k = k_ε + (p - 1) k_•`, the first `d_k^ur` unit slopes of `NP(G(w_k, -))` are
   bounded above by `⌊(k - 1 - min(a + 1, p - 2 - a)) / (p + 1)⌋`.

Published source: R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost
conjecture of Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Propositions 4.11 and
4.28. -/
theorem ltxz_ghost_degree_and_gouvea_bound
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    (StrictMono fun n : ℕ ↦
      ((ghostCoeffPoly p a s (n + 1)).natDegree : ℤ) - (ghostCoeffPoly p a s n).natDegree) ∧
    (∀ n : ℕ, 1 ≤ n → ((ghostCoeffPoly p a s n).natDegree = 0 ↔ s = 0 ∧ n = 1)) ∧
    (∀ k_bullet i : ℕ, (i : ℤ) < unramifiedClassicalRank p a s k_bullet →
      ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i ≤
        ((((ghostWeight p a s k_bullet : ℤ) - 1 -
          min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ))) / ((p : ℤ) + 1) : ℤ) : ℝ)) :=
  ⟨ghostCoeffPoly_natDegree_increment_strictMono p hp ha1 ha2 hs,
   ghostCoeffPoly_natDegree_eq_zero_iff p hp ha1 ha2 hs,
   fun k_bullet i hi ↦
     (ghostGouveaSharpBound p hp ha1 ha2 hs k_bullet i hi).1.trans
       (ghostGouveaSharpBound p hp ha1 ha2 hs k_bullet i hi).2⟩

/-- Specialization extracting Gouvêa's `⌊(k - 1 - min(a + 1, p - 2 - a)) / (p + 1)⌋` bound on
unramified ghost slopes (under standard Lean axioms). -/
theorem ltxz_ghost_gouvea_bound_corollary
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k_bullet i : ℕ) (hi : (i : ℤ) < unramifiedClassicalRank p a s k_bullet) :
    ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i ≤
      ((((ghostWeight p a s k_bullet : ℤ) - 1 -
        min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ))) / ((p : ℤ) + 1) : ℤ) : ℝ) :=
  (ltxz_ghost_degree_and_gouvea_bound p hp ha1 ha2 hs).2.2 k_bullet i hi

private lemma ghostClassicalSlope_finite_level_set {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k : ℤ) (μ : ℝ) :
    ∃ N : ℕ, ∀ j : ℕ, ghostClassicalSlope p a s k j = μ → j < N := by
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
  set w_k : ℚ_[p] := ((weightPoint p k : ℤ_[p]) : ℚ_[p])
  have hwk_le : ‖w_k‖ ≤ (p : ℝ)⁻¹ := norm_weightPoint_le hp2_ne k
  have hwk_le1 : ‖w_k‖ ≤ 1 := hwk_le.trans (inv_le_one_of_one_le₀ hp1_r.le)
  let ι : ℤ_[p] →+* ℚ_[p] := (algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])
  set seq : ℕ → WithTop ℝ := fun n ↦ padicNormAddVal p ℚ_[p]
    (Polynomial.eval₂ ι w_k (ghostCoeffPoly p a s n))
  have hval_ge_deg :
      ∀ n : ℕ, (((ghostCoeffPoly p a s n).natDegree : ℝ) : WithTop ℝ) ≤ seq n := by
    intro n
    dsimp only [seq]
    set cn := Polynomial.eval₂ ι w_k (ghostCoeffPoly p a s n)
    by_cases hcn : cn = 0
    · simp [hcn]
    · rw [padicNormAddVal_apply_of_ne_zero hcn, WithTop.coe_le_coe]
      have hcn_norm : ‖cn‖ ≤ ((p : ℝ)⁻¹) ^ (ghostCoeffPoly p a s n).natDegree := by
        dsimp [cn]
        rw [natDegree_ghostCoeffPoly, ghostCoeffPoly_eq]
        let φ := Polynomial.eval₂RingHom ι w_k
        change ‖φ _‖ ≤ _
        rw [map_prod, norm_prod]
        have h1 : ∀ S : Finset ℕ,
            (∏ kb ∈ S, ‖φ ((Polynomial.X -
                Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
                  ghostExp p a s n kb)‖) ≤
              ((p : ℝ)⁻¹) ^ (∑ kb ∈ S, ghostExp p a s n kb) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert kb S hkb ih =>
            rw [Finset.prod_insert hkb, Finset.sum_insert hkb, pow_add]
            have hfk : ‖φ ((Polynomial.X -
                Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
                  ghostExp p a s n kb)‖ ≤ ((p : ℝ)⁻¹) ^ ghostExp p a s n kb := by
              dsimp [φ, ι]
              simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
                Polynomial.eval₂_C, RingHom.comp_apply, RingHom.id_apply, norm_pow]
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
              rw [sub_eq_add_neg]
              refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hwk_le ?_)
              rw [norm_neg]
              exact norm_weightPoint_le hp2_ne _
            exact mul_le_mul hfk ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        exact h1 _
      rw [le_div_iff₀ hlogp]
      have hlog_le := Real.log_le_log (norm_pos_iff.mpr hcn) hcn_norm
      rw [Real.log_pow, Real.log_inv] at hlog_le
      linarith
  have hstrict := ghostCoeffPoly_natDegree_increment_strictMono p hp ha1 ha2 hs
  have hf_conv : TauCeti.IsConvexSeq
      (fun n : ℕ ↦ (((ghostCoeffPoly p a s n).natDegree : ℝ) : WithTop ℝ)) := by
    rw [TauCeti.isConvexSeq_iff_two_mul_le]
    have hdom : {n : ℕ | (((ghostCoeffPoly p a s n).natDegree : ℝ) : WithTop ℝ) ≠ ⊤} =
        Set.univ := Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top
    refine ⟨hdom ▸ Set.ordConnected_univ, fun n _ _ ↦ ?_⟩
    have hlt : ((ghostCoeffPoly p a s (n + 1)).natDegree : ℤ) -
        (ghostCoeffPoly p a s n).natDegree + 1 ≤
        ((ghostCoeffPoly p a s (n + 2)).natDegree : ℤ) -
        (ghostCoeffPoly p a s (n + 1)).natDegree := hstrict (Nat.lt_succ_self n)
    have hdeg_z :
        2 * ((ghostCoeffPoly p a s (n + 1)).natDegree : ℤ) ≤
          ((ghostCoeffPoly p a s n).natDegree : ℤ) +
            ((ghostCoeffPoly p a s (n + 2)).natDegree : ℤ) := by omega
    change (2 : ℝ) * ((ghostCoeffPoly p a s (n + 1)).natDegree : ℝ) ≤
      ((ghostCoeffPoly p a s n).natDegree : ℝ) + ((ghostCoeffPoly p a s (n + 2)).natDegree : ℝ)
    exact_mod_cast hdeg_z
  have hseq_eq : (fun n : ℕ ↦
      padicNormAddVal p ℚ_[p] (PowerSeries.coeff n (evalGhostSeries p a s ι w_k))) = seq := by
    ext n; rw [coeff_evalGhostSeries]
  have hfin : ∀ j : ℕ, ghostNewtonPolygon p a s w_k j ≠ ⊤ :=
    ghostNewtonPolygon_ne_top hp2 (by omega) hs hwk_le1
  have hNP_ge_deg : ∀ j : ℕ,
      ((ghostCoeffPoly p a s j).natDegree : ℝ) ≤ (ghostNewtonPolygon p a s w_k j).untop₀ := by
    intro j
    have hle := TauCeti.le_lowerConvexEnvelope hf_conv hval_ge_deg j
    have hnp_eq : ghostNewtonPolygon p a s w_k j = TauCeti.lowerConvexEnvelope seq j := by
      rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def, hseq_eq]
    rw [← hnp_eq, ← WithTop.coe_untop₀_of_ne_top (hfin j), WithTop.coe_le_coe] at hle
    exact hle
  have hNP0 : (ghostNewtonPolygon p a s w_k 0).untop₀ = 0 := by
    have hadm : TauCeti.IsAdmissible seq := TauCeti.isAdmissible_iff.mpr
      ⟨0, 0, fun n ↦ (WithTop.coe_le_coe.mpr (by simp)).trans (hval_ge_deg n)⟩
    rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def, hseq_eq,
      TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm (fun i hi ↦ by omega)]
    simp [seq, ghostCoeffPoly_zero]
  have hconv : TauCeti.IsConvexSeq (ghostNewtonPolygon p a s w_k) := by
    rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
    exact TauCeti.isConvexSeq_lowerConvexEnvelope _
  have hmono : ∀ i j : ℕ, i ≤ j →
      ghostClassicalSlope p a s k i ≤ ghostClassicalSlope p a s k j := by
    intro i j hij
    induction j with
    | zero => rw [show i = 0 by omega]
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · refine (ih (by omega)).trans ?_
        rw [ghostClassicalSlope_eq, ghostClassicalSlope_eq, TauCeti.unitSlope_def,
          TauCeti.unitSlope_def]
        have htwo := (TauCeti.isConvexSeq_iff_two_mul_le.mp hconv).2 m (hfin m) (hfin (m + 2))
        linarith
  have hNP_sum_le : ∀ j : ℕ,
      ghostClassicalSlope p a s k j ≤ μ →
        (ghostNewtonPolygon p a s w_k j).untop₀ ≤ (j : ℝ) * μ := by
    intro j
    induction j with
    | zero => intro _; rw [hNP0]; simp
    | succ m ih =>
      intro hm1
      have hm_le : ghostClassicalSlope p a s k m ≤ μ :=
        (hmono m (m + 1) (Nat.le_succ m)).trans hm1
      have ih' := ih hm_le
      have hslope_m : (ghostNewtonPolygon p a s w_k (m + 1)).untop₀ -
          (ghostNewtonPolygon p a s w_k m).untop₀ ≤ μ := by
        simpa [ghostClassicalSlope_eq, TauCeti.unitSlope_def] using hm_le
      push_cast
      linarith
  have hinc_ge : ∀ m : ℕ,
      (m : ℤ) ≤ ((ghostCoeffPoly p a s (m + 1)).natDegree : ℤ) -
        (ghostCoeffPoly p a s m).natDegree := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      have hlt : ((ghostCoeffPoly p a s (r + 1)).natDegree : ℤ) -
          (ghostCoeffPoly p a s r).natDegree + 1 ≤
          ((ghostCoeffPoly p a s (r + 1 + 1)).natDegree : ℤ) -
          (ghostCoeffPoly p a s (r + 1)).natDegree := hstrict (Nat.lt_succ_self r)
      omega
  have hdeg_quad : ∀ j : ℕ,
      (j : ℝ) * ((j : ℝ) - 1) ≤ 2 * ((ghostCoeffPoly p a s j).natDegree : ℝ) := by
    intro j
    have hz : (j : ℤ) * ((j : ℤ) - 1) ≤ 2 * ((ghostCoeffPoly p a s j).natDegree : ℤ) := by
      induction j with
      | zero => simp
      | succ m ih =>
        have hstep := hinc_ge m
        push_cast
        linarith
    exact_mod_cast hz
  refine ⟨Nat.ceil (max 0 (2 * μ + 2)) + 1, fun j hj ↦ ?_⟩
  by_contra hge
  have hj_ge : Nat.ceil (max 0 (2 * μ + 2)) + 1 ≤ j := Nat.le_of_not_lt hge
  have hceil : max 0 (2 * μ + 2) ≤ (Nat.ceil (max 0 (2 * μ + 2)) : ℝ) := Nat.le_ceil _
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hj_gt : 2 * μ + 1 < (j : ℝ) := by
    have hj_r : (Nat.ceil (max 0 (2 * μ + 2)) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj_ge
    linarith [le_max_right (0 : ℝ) (2 * μ + 2)]
  have h1 := hdeg_quad j
  have h2 := hNP_ge_deg j
  have h3 := hNP_sum_le j hj.le
  nlinarith

/-- **Liu–Truong–Xiao–Zhao ghost duality, `p`-stabilization, theta shift, and slope integrality**
(proved from `GhostCongruentDuality`, `GhostDegreeGrowth`, and
`ltxz_ghost_slope_multiplicity_parity`): for `p ≥ 7`, `1 ≤ a ≤ p - 4`, and `s < p - 1`:
1. on the newform range `d_k^ur ≤ i < d_k^Iw - d_k^ur` at `k = k_ε + (p - 1) k_•`, the `i`-th
   ghost slope equals `(k - 2) / 2`;
2. on `0 ≤ i < d_k^ur`, the `i`-th and `(d_k^Iw - 1 - i)`-th ghost slopes sum to `k - 1`;
3. for every `k₀ ≥ 2` and `i ≥ 0`, the `(d_{k₀}^Iw + i)`-th slope at `w_{k₀}` equals `(k₀ - 1)` plus
   the `i`-th slope at `w_{2 - k₀}` for `s' = {s + 1 - k₀}`;
4. for every `k ∈ ℤ` and `i ∈ ℕ`, `ghostClassicalSlope p a s k i` lies in `ℤ ∪ (a / 2 + ℤ)`. -/
theorem ltxz_ghost_duality_and_integrality
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    (∀ k_bullet i : ℕ,
      unramifiedClassicalRank p a s k_bullet ≤ (i : ℤ) →
      (i : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
        unramifiedClassicalRank p a s k_bullet →
      ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i =
        ((ghostWeight p a s k_bullet : ℝ) - 2) / 2) ∧
    (∀ k_bullet i : ℕ, (i : ℤ) < unramifiedClassicalRank p a s k_bullet →
      ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i +
        ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ)
          ((2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat - 1 - i) =
        (ghostWeight p a s k_bullet : ℝ) - 1) ∧
    (∀ (k₀ : ℤ) (i : ℕ), 2 ≤ k₀ →
      ghostClassicalSlope p a s k₀ ((iwahoriClassicalRank p a s k₀).toNat + i) =
        (k₀ : ℝ) - 1 + ghostClassicalSlope p a (modSubOne p ((s : ℤ) + 1 - k₀)) (2 - k₀) i) ∧
    (∀ (k : ℤ) (i : ℕ),
      (∃ m : ℤ, ghostClassicalSlope p a s k i = (m : ℝ)) ∨
        (∃ m : ℤ, ghostClassicalSlope p a s k i = (a : ℝ) / 2 + (m : ℝ))) :=
  ⟨ghostNewformClassicalSlope p hp ha1 ha2 hs,
   ghostCongruentAtkinLehnerPairing p hp ha1 ha2 hs,
   ghostThetaShift p hp ha1 ha2 hs,
   fun k i ↦ by
     set μ : ℝ := ghostClassicalSlope p a s k i
     obtain ⟨N, hN⟩ := ghostClassicalSlope_finite_level_set hp ha1 ha2 hs k μ
     set S_mult : Finset ℕ := (Finset.range N).filter fun j ↦ ghostClassicalSlope p a s k j = μ
     have hS_iff : ∀ j : ℕ, j ∈ S_mult ↔ ghostClassicalSlope p a s k j = μ := fun j ↦ by
       simp only [S_mult, Finset.mem_filter, Finset.mem_range]
       exact ⟨fun h ↦ h.2, fun h ↦ ⟨hN j h, h⟩⟩
     have hi_mem : i ∈ S_mult := (hS_iff i).mpr rfl
     have hcard : 1 ≤ S_mult.card := Finset.card_pos.mpr ⟨i, hi_mem⟩
     have hpar :=
       (ltxz_ghost_slope_multiplicity_parity p hp ha1 ha2 hs).1 k μ S_mult hS_iff hcard
     rcases eq_or_lt_of_le hcard with h1 | h2
     · exact Or.inl (hpar.1 h1.symm)
     · exact Or.inr (hpar.2 h2).2⟩

/-- **Ren's Gouvêa–Mazur theorem for ghost series**: for `p ≥ 11`, `2 ≤ a ≤ p - 5`, `s < p - 1`,
`m ≥ 4`, and classical weights `k₁, k₂ ≥ m - 2` satisfying `p^m ∣ |k₁ - k₂|`, the ghost slopes at
`w_{k₁}` and `w_{k₂}` coincide at every index `i` where either slope is at most `m - 4`.

Proved unconditionally under standard Lean axioms in `GhostGouveaMazur`.
Published source: R. Ren, "The localized Gouvêa–Mazur conjecture", *Math. Ann.* **390**
(2024), 3969–3993, Theorem 1.4. -/
theorem ren_ghost_gouvea_mazur
    (p : ℕ) [Fact p.Prime] {a s m k₁ k₂ : ℕ} (hp : 11 ≤ p) (ha1 : 2 ≤ a) (ha2 : a ≤ p - 5)
    (hs : s < p - 1) (hm : 4 ≤ m) (hk₁ : m - 2 ≤ k₁) (hk₂ : m - 2 ≤ k₂)
    (hcong : p ^ m ∣ Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))) (i : ℕ)
    (hslope : ghostClassicalSlope p a s (k₁ : ℤ) i ≤ (m : ℝ) - 4 ∨
      ghostClassicalSlope p a s (k₂ : ℤ) i ≤ (m : ℝ) - 4) :
    ghostClassicalSlope p a s (k₁ : ℤ) i = ghostClassicalSlope p a s (k₂ : ℤ) i :=
  ren_ghost_gouvea_mazur_proved p hp ha1 ha2 hs hm hk₁ hk₂ hcong i hslope

/-- **Bergdall–Pollack logarithmic asymptotics for unramified ghost slopes**: for `p ≥ 5`,
`1 ≤ a ≤ p - 4`, and `s < p - 1`, there exists `C ≥ 0` such that for all `k_• ≥ 1` and
`0 ≤ i < d_k^ur`, the `i`-th ghost slope at `k = k_ε + (p - 1) k_•` differs from
`((p - 1) / 2) * (i + 1)` by at most `C * log k`.

Proved unconditionally under standard Lean axioms in `GhostSlopeAsymptotics`.
Published source: J. Bergdall and R. Pollack, "Slopes of modular forms and the ghost conjecture,
II", *Trans. Amer. Math. Soc.* **372** (2019), 357–388, Theorem 3.1. -/
theorem bergdall_pollack_ghost_unramified_slope_asymptotics
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k_bullet : ℕ, 1 ≤ k_bullet → ∀ i : ℕ,
      (i : ℤ) < unramifiedClassicalRank p a s k_bullet →
      |ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i -
        ((p : ℝ) - 1) / 2 * ((i : ℝ) + 1)| ≤
          C * Real.log (ghostWeight p a s k_bullet : ℝ) :=
  bergdall_pollack_ghost_unramified_slope_asymptotics_proved p hp ha1 ha2 hs

/-- **Bergdall–Pollack Gouvêa slope distribution for ghost series**: for `p ≥ 5`, `1 ≤ a ≤ p - 4`,
and `s < p - 1`, as `k_• → ∞`, the normalized empirical probability measures of the `d_k^Iw`
classical ghost slopes at `w_{k(k_•)}` converge weakly to `gouveaLimitProbMeasure p`.

Proved unconditionally under standard Lean axioms in `GhostSlopeAsymptotics`.
Published source: J. Bergdall and R. Pollack, "Slopes of modular forms and the ghost conjecture,
II", *Trans. Amer. Math. Soc.* **372** (2019), 357–388, Corollary 3.2. -/
theorem bergdall_pollack_ghost_slope_distribution
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    Tendsto
      (fun k_bullet : ℕ ↦
        normalizedSlopeProbMeasure (ghostWeight p a s k_bullet)
          (Multiset.ofList (List.ofFn fun i :
              Fin (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat ↦
            ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i.1)))
      atTop (𝓝 (gouveaLimitProbMeasure p (Nat.Prime.one_le Fact.out))) :=
  bergdall_pollack_ghost_slope_distribution_proved p hp ha1 ha2 hs

/-- Canonical halo-band classifier sending a nonnegative slope ratio `x ≥ 0` to `[⌊x⌋₊, ⌊x⌋₊]` when
`x = ⌊x⌋₊` and to `(⌊x⌋₊, ⌊x⌋₊ + 1)` otherwise. -/
noncomputable def HaloBand.ofSlopeRatio (x : ℝ) : HaloBand :=
  if x = (⌊x⌋₊ : ℝ) then .inl ⌊x⌋₊ else .inr ⌊x⌋₊

/-- Every nonnegative real `x ≥ 0` belongs to `HaloBand.ofSlopeRatio x` (proved under standard Lean
axioms). -/
theorem HaloBand.memInterval_ofSlopeRatio {x : ℝ} (hx : 0 ≤ x) :
    (HaloBand.ofSlopeRatio x).memInterval x := by
  unfold HaloBand.ofSlopeRatio
  split_ifs with h
  · exact h
  · exact ⟨lt_of_le_of_ne (Nat.floor_le hx) (Ne.symm h), Nat.lt_floor_add_one x⟩

/-- Distinct halo bands `[m, m]` and `(n, n + 1)` are pairwise disjoint on `ℝ` (proved under
standard Lean axioms). -/
theorem HaloBand.eq_of_memInterval {I J : HaloBand} {x : ℝ}
    (hI : I.memInterval x) (hJ : J.memInterval x) : I = J := by
  cases I with
  | inl m =>
    cases J with
    | inl n =>
      exact congrArg Sum.inl (Nat.cast_inj.mp (hI.symm.trans hJ))
    | inr n =>
      rw [HaloBand.memInterval_inl] at hI
      rw [HaloBand.memInterval_inr, hI] at hJ
      have h1 : n < m := Nat.cast_lt.mp hJ.1
      have h2 : m < n + 1 := by exact_mod_cast hJ.2
      omega
  | inr m =>
    cases J with
    | inl n =>
      rw [HaloBand.memInterval_inr] at hI
      rw [HaloBand.memInterval_inl] at hJ
      rw [hJ] at hI
      have h1 : m < n := Nat.cast_lt.mp hI.1
      have h2 : n < m + 1 := by exact_mod_cast hI.2
      omega
    | inr n =>
      rw [HaloBand.memInterval_inr] at hI hJ
      have h1 : m < n + 1 := by
        have hlt : (m : ℝ) < (n : ℝ) + 1 := hI.1.trans hJ.2
        exact_mod_cast hlt
      have h2 : n < m + 1 := by
        have hlt : (n : ℝ) < (m : ℝ) + 1 := hJ.1.trans hI.2
        exact_mod_cast hlt
      exact congrArg Sum.inr (by omega)

/-- Boundary spectral-halo piece `X_I(F)` consisting of nonnegative-slope boundary spectral points
`(w_⋆, a_p) ∈ Spc_{(0, 1)}(F)` with `v_p(a_p) / ((p - 1) v_p(w_⋆)) ∈ I`. -/
def EntireFredholmFamily.haloPiece {p : ℕ} [Fact p.Prime] (F : EntireFredholmFamily p)
    (I : HaloBand) : Set (ℂ_[p] × ℂ_[p]ˣ) :=
  {pt ∈ F.boundarySpectralLocus |
    0 ≤ (padicNormAddVal p ℂ_[p] (pt.2 : ℂ_[p])).untop₀ ∧
      I.memInterval ((padicNormAddVal p ℂ_[p] (pt.2 : ℂ_[p])).untop₀ /
        (((p : ℝ) - 1) * (padicNormAddVal p ℂ_[p] pt.1).untop₀))}

theorem EntireFredholmFamily.mem_haloPiece_iff {p : ℕ} [Fact p.Prime] (F : EntireFredholmFamily p)
    (I : HaloBand) (pt : ℂ_[p] × ℂ_[p]ˣ) :
    pt ∈ F.haloPiece I ↔
      pt ∈ F.boundarySpectralLocus ∧
        0 ≤ (padicNormAddVal p ℂ_[p] (pt.2 : ℂ_[p])).untop₀ ∧
          I.memInterval ((padicNormAddVal p ℂ_[p] (pt.2 : ℂ_[p])).untop₀ /
            (((p : ℝ) - 1) * (padicNormAddVal p ℂ_[p] pt.1).untop₀)) :=
  Iff.rfl

/-- **Unconditional boundary spectral-halo band union** (proved under standard Lean axioms): for
every prime `p` and every `F : EntireFredholmFamily p`, the nonnegative-slope boundary spectral
locus `{pt ∈ Spc_{(0, 1)}(F) | 0 ≤ v_p(a_p)}` equals `⋃ I : HaloBand, F.haloPiece I`. -/
theorem EntireFredholmFamily.nonnegBoundarySpectralLocus_eq_iUnion_haloPiece
    {p : ℕ} [Fact p.Prime] (F : EntireFredholmFamily p) :
    {pt ∈ F.boundarySpectralLocus | 0 ≤ (padicNormAddVal p ℂ_[p] (pt.2 : ℂ_[p])).untop₀} =
      ⋃ I : HaloBand, F.haloPiece I := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  ext pt
  simp only [Set.mem_iUnion, EntireFredholmFamily.mem_haloPiece_iff]
  change (pt ∈ F.boundarySpectralLocus ∧
      0 ≤ (padicNormAddVal p ℂ_[p] (pt.2 : ℂ_[p])).untop₀) ↔ _
  constructor
  · rintro ⟨hmem, hnonneg⟩
    have hbnd := (EntireFredholmFamily.mem_boundarySpectralLocus_iff F pt).mp hmem |>.1
    have hv_pos : 0 < (padicNormAddVal p ℂ_[p] pt.1).untop₀ :=
      ((isWeightBoundaryPoint_iff_padicNormAddVal pt.1).mp hbnd).2.1
    have hden_pos : 0 < ((p : ℝ) - 1) * (padicNormAddVal p ℂ_[p] pt.1).untop₀ :=
      mul_pos (by linarith) hv_pos
    set r : ℝ := (padicNormAddVal p ℂ_[p] (pt.2 : ℂ_[p])).untop₀ /
      (((p : ℝ) - 1) * (padicNormAddVal p ℂ_[p] pt.1).untop₀)
    exact ⟨HaloBand.ofSlopeRatio r, hmem, hnonneg,
      HaloBand.memInterval_ofSlopeRatio (div_nonneg hnonneg hden_pos.le)⟩
  · rintro ⟨_, hmem, hnonneg, _⟩
    exact ⟨hmem, hnonneg⟩

/-- **Unconditional pairwise disjointness of boundary spectral-halo pieces** (proved under standard
Lean axioms): `F.haloPiece I` and `F.haloPiece J` are disjoint whenever `I ≠ J`. -/
theorem EntireFredholmFamily.pairwise_disjoint_haloPiece
    {p : ℕ} [Fact p.Prime] (F : EntireFredholmFamily p) :
    Pairwise fun I J ↦ Disjoint (F.haloPiece I) (F.haloPiece J) := by
  intro I J hne
  rw [Set.disjoint_left]
  intro pt hI hJ
  exact hne (HaloBand.eq_of_memInterval hI.2.2 hJ.2.2)

end PaperLib.ModularForm.GhostSeries
