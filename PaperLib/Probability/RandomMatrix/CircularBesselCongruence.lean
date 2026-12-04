module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import PaperLib.Probability.RandomMatrix.SuperbosonizationConst

import PaperLib.Probability.RandomMatrix.CalogeroSelfAdjoint
import PaperLib.Probability.RandomMatrix.CalogeroSutherlandTorus
import PaperLib.Probability.RandomMatrix.DysonBesselCalogero
import PaperLib.Probability.RandomMatrix.DysonBesselSymmetry
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Unconditional Circular Matrix Bessel Congruence Invariance

This module proves circular matrix Bessel congruence invariance unconditionally under standard
Lean axioms across all three Dyson symmetry classes $\beta \in \{1, 2, 4\}$ (`DysonIndex`), all
parameter vectors $q : \mathrm{Fin}\,d \to \mathbb{C}$, and all $c \le a$:

1. `ProbabilityTheory.circular_matrixBessel_congruence_beta`: unconditional circular congruence
   invariance via power-series expansion of `matrixBessel`, Fourier mode selection on $[0, 2\pi]^d$,
   Calogero--Sutherland duality (`calogeroSuthOp_dysonBesselMomentPoly_symm`), torus
   self-adjointness (`calogeroSuthOp_selfAdjoint_torus`), and eigenspace rigidity
   (`eq_smul_prod_pow_of_calogeroSuthOp_eq`).
2. `ProbabilityTheory.circular_matrixBessel_congruence_beta_const`: congruence scaling of the
   circular Dyson--Selberg exponential integral at uniform parameters $q_n = z$.
3. `ProbabilityTheory.circular_matrixBessel_congruence_beta_dim_one`: explicit closed-form
   evaluation in dimension $d = 1$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix

namespace ProbabilityTheory

/-! ### Section 1: Torus Geometry, Periodicity, and Coordinate-Shift Invariance -/

private abbrev torusSet (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi))

private abbrev torusZ {d : ℕ} (φ : Fin d → ℝ) : Fin d → ℂ :=
  fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))

private abbrev thetaOfBeta (β : DysonIndex) : ℝ := 2 / (β : ℝ)

private abbrev torusWeight (β : DysonIndex) (d : ℕ) (φ : Fin d → ℝ) : ℂ :=
  ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
    (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * thetaOfBeta β) : ℝ) : ℂ)

private abbrev prodX (d m : ℕ) : MvPolynomial (Fin d) ℂ :=
  (∏ a : Fin d, MvPolynomial.X a) ^ m

private lemma isCompact_torusSet (d : ℕ) : IsCompact (torusSet d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma measurableSet_torusSet (d : ℕ) : MeasurableSet (torusSet d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma thetaOfBeta_ge_half (β : DysonIndex) : 1 / 2 ≤ thetaOfBeta β := by
  rcases β.eq_cases with rfl | rfl | rfl <;> norm_num [thetaOfBeta]

private lemma thetaOfBeta_pos (β : DysonIndex) : 0 < thetaOfBeta β := by
  linarith [thetaOfBeta_ge_half β]

private lemma two_mul_thetaOfBeta_eq_nat (β : DysonIndex) :
    2 * thetaOfBeta β = ((4 / (β : ℕ) : ℕ) : ℝ) := by
  rcases β.eq_cases with rfl | rfl | rfl <;> norm_num [thetaOfBeta]

private lemma continuous_torusZ (d : ℕ) : Continuous (torusZ (d := d)) :=
  continuous_pi fun n ↦
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply n)))

private lemma continuous_mvPolynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Continuous (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P a hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hP.mul (continuous_apply a)

private lemma norm_torusZ_le_one {d : ℕ} (φ : Fin d → ℝ) : ‖torusZ φ‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro n
  rw [torusZ, mul_comm Complex.I (φ n : ℂ), Complex.norm_exp_ofReal_mul_I]

private lemma torusZ_add_single {d : ℕ} (φ : Fin d → ℝ) (j : Fin d) :
    torusZ (φ + Pi.single j (2 * Real.pi)) = torusZ φ := by
  ext n
  by_cases hnj : n = j
  · subst hnj
    simp only [torusZ, Pi.add_apply, Pi.single_eq_same, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_add, Complex.exp_add]
    have h2pi : Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I := by ring
    rw [h2pi, Complex.exp_two_pi_mul_I, mul_one]
  · simp [torusZ, hnj]

private lemma continuous_torusWeight (β : DysonIndex) (d : ℕ) : Continuous (torusWeight β d) := by
  have hθ : 0 ≤ 2 * thetaOfBeta β := by linarith [thetaOfBeta_pos β]
  refine Complex.continuous_ofReal.comp ?_
  refine continuous_finsetProd Finset.univ fun a _ ↦
    continuous_finsetProd (Finset.Ioi a) fun b _ ↦ ?_
  have hsin : Continuous fun φ : Fin d → ℝ ↦ 2 * |Real.sin ((φ a - φ b) / 2)| :=
    continuous_const.mul
      (continuous_abs.comp
        (Real.continuous_sin.comp (((continuous_apply a).sub (continuous_apply b)).div_const 2)))
  exact hsin.rpow_const fun _ ↦ Or.inr hθ

private lemma norm_torusWeight_le (β : DysonIndex) (d : ℕ) (φ : Fin d → ℝ) :
    ‖torusWeight β d φ‖ ≤ (2 : ℝ) ^ ((4 / (β : ℕ)) * (d * d)) := by
  have hpow : torusWeight β d φ =
      ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
        (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (4 / (β : ℕ)) : ℝ) : ℂ) := by
    dsimp only [torusWeight]
    congr 1
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [two_mul_thetaOfBeta_eq_nat, Real.rpow_natCast]
  rw [hpow, Complex.norm_real]
  have hnn : 0 ≤ ∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
      (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (4 / (β : ℕ)) :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg hnn]
  have hterm : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      ∏ b ∈ Finset.Ioi a, (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (4 / (β : ℕ)) ≤
        ∏ _b ∈ Finset.Ioi a, (2 : ℝ) ^ (4 / (β : ℕ)) := by
    intro a _
    refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (by positivity) _) fun b _ ↦ ?_
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith [Real.abs_sin_le_one ((φ a - φ b) / 2)]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _)
    hterm).trans ?_
  simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← pow_mul, ← Finset.mul_sum]
  refine pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ ?_)
  calc ∑ a : Fin d, (Finset.Ioi a).card ≤ ∑ _a : Fin d, d :=
        Finset.sum_le_sum fun a _ ↦ le_trans (Finset.card_le_univ _) (by simp)
    _ = d * d := by simp [smul_eq_mul]

private lemma torusWeight_add_single (β : DysonIndex) (d : ℕ) (φ : Fin d → ℝ) (j : Fin d) :
    torusWeight β d (φ + Pi.single j (2 * Real.pi)) = torusWeight β d φ := by
  dsimp only [torusWeight]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  have hab : a ≠ b := ne_of_lt (Finset.mem_Ioi.mp hb)
  congr 1; congr 1
  by_cases haj : a = j
  · subst haj
    have hbj : b ≠ a := hab.symm
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hbj, add_zero]
    rw [show (φ a + 2 * Real.pi - φ b) / 2 = (φ a - φ b) / 2 + Real.pi by ring,
      Real.sin_add_pi, abs_neg]
  · by_cases hbj : b = j
    · subst hbj
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne haj, add_zero]
      rw [show (φ a - (φ b + 2 * Real.pi)) / 2 = (φ a - φ b) / 2 - Real.pi by ring,
        Real.sin_sub_pi, abs_neg]
    · simp [haj, hbj]

private lemma torusWeight_add_const (β : DysonIndex) (d : ℕ) (φ : Fin d → ℝ) (v₀ : ℝ) :
    torusWeight β d (φ + fun _ ↦ v₀) = torusWeight β d φ := by
  dsimp only [torusWeight]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [Pi.add_apply]
  rw [show (φ a + v₀ - (φ b + v₀)) / 2 = (φ a - φ b) / 2 by ring]

private lemma setIntegral_torusSet_succ {n : ℕ} (j : Fin (n + 1))
    {F : (Fin (n + 1) → ℝ) → ℂ} (hF : Continuous F) :
    ∫ φ in torusSet (n + 1), F φ =
      ∫ y in torusSet n, ∫ t in (0 : ℝ)..(2 * Real.pi),
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm (t, y)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  let I : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have hpre : e ⁻¹' (I ×ˢ torusSet n) = torusSet (n + 1) := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_prod, torusSet, Set.mem_pi, Set.mem_univ, true_implies,
      e, MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨hj, hrest⟩ i
      by_cases hij : i = j
      · rw [hij]; exact hj
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
        rw [← hk]
        exact hrest k
    · intro h
      exact ⟨h j, fun k ↦ h (j.succAbove k)⟩
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_pi_iff]
    intro i
    by_cases hij : i = j
    · rw [hij]
      have hfn : (fun p : ℝ × (Fin n → ℝ) ↦ e.symm p j) = Prod.fst := by
        ext p
        exact congrArg Prod.fst (e.apply_symm_apply p)
      rw [hfn]
      exact continuous_fst
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
      rw [← hk]
      have hfn : (fun p : ℝ × (Fin n → ℝ) ↦ e.symm p (j.succAbove k)) = fun p ↦ p.2 k := by
        ext p
        exact congrFun (congrArg Prod.snd (e.apply_symm_apply p)) k
      rw [hfn]
      exact (continuous_apply k).comp continuous_snd
  have h_eq1 : ∫ φ in torusSet (n + 1), F φ = ∫ p in I ×ˢ torusSet n, F (e.symm p) := by
    rw [← hpre]
    have h := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ F (e.symm p))
      (I ×ˢ torusSet n)
    simpa using h
  have h_eq2 : ∫ p in I ×ˢ torusSet n, F (e.symm p) =
      ∫ y in torusSet n, ∫ t in I, F (e.symm (t, y)) := by
    have hvol : (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume :=
      MeasureTheory.Measure.volume_eq_prod ℝ (Fin n → ℝ)
    have hswap := MeasureTheory.setIntegral_prod_swap I (torusSet n)
      (fun p : ℝ × (Fin n → ℝ) ↦ F (e.symm p)) (μ := volume) (ν := volume)
    rw [hvol, ← hswap]
    have hF_int_swap : IntegrableOn (fun q : (Fin n → ℝ) × ℝ ↦ F (e.symm q.swap))
        (torusSet n ×ˢ I) :=
      (hF.comp (he_symm_cont.comp continuous_swap)).continuousOn.integrableOn_compact
        ((isCompact_torusSet n).prod isCompact_Icc)
    exact MeasureTheory.setIntegral_prod (fun q : (Fin n → ℝ) × ℝ ↦ F (e.symm q.swap))
      hF_int_swap
  rw [h_eq1, h_eq2]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusSet n) fun y _ ↦ ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

private lemma setIntegral_torusSet_add_single {d : ℕ} (j : Fin d)
    {G : (Fin d → ℝ) → ℂ} (hG_cont : Continuous G)
    (hG_per : ∀ φ : Fin d → ℝ, G (φ + Pi.single j (2 * Real.pi)) = G φ) (r : ℝ) :
    ∫ φ in torusSet d, G (φ + Pi.single j r) = ∫ φ in torusSet d, G φ := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
    have hshift : ∀ (s u : ℝ) (y : Fin n → ℝ),
        e.symm (s, y) + Pi.single j u = e.symm (s + u, y) := by
      intro s u y
      ext i
      by_cases hij : i = j
      · subst hij
        have h1 : e.symm (s, y) i = s := congrArg Prod.fst (e.apply_symm_apply (s, y))
        have h2 : e.symm (s + u, y) i = s + u := congrArg Prod.fst (e.apply_symm_apply (s + u, y))
        simp [h1, h2]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        have h1 : e.symm (s, y) (j.succAbove k) = y k :=
          congrFun (congrArg Prod.snd (e.apply_symm_apply (s, y))) k
        have h2 : e.symm (s + u, y) (j.succAbove k) = y k :=
          congrFun (congrArg Prod.snd (e.apply_symm_apply (s + u, y))) k
        rw [Pi.add_apply, h1, h2, Pi.single_eq_of_ne (Fin.succAbove_ne j k), add_zero]
    have hG_shift_cont : Continuous (fun φ : Fin (n + 1) → ℝ ↦ G (φ + Pi.single j r)) :=
      hG_cont.comp (continuous_id.add continuous_const)
    rw [setIntegral_torusSet_succ j hG_shift_cont, setIntegral_torusSet_succ j hG_cont]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusSet n) fun y _ ↦ ?_
    have hper_y : Function.Periodic (fun t : ℝ ↦ G (e.symm (t, y))) (2 * Real.pi) := by
      intro t
      dsimp only
      rw [← hshift t (2 * Real.pi) y, hG_per]
    calc ∫ t in (0 : ℝ)..(2 * Real.pi), G (e.symm (t, y) + Pi.single j r)
        = ∫ t in (0 : ℝ)..(2 * Real.pi), G (e.symm (t + r, y)) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [hshift t r y]
      _ = ∫ t in (0 + r)..(2 * Real.pi + r), G (e.symm (t, y)) :=
          intervalIntegral.integral_comp_add_right (fun t ↦ G (e.symm (t, y))) r
      _ = ∫ t in r..(r + 2 * Real.pi), G (e.symm (t, y)) := by
          rw [zero_add, add_comm (2 * Real.pi) r]
      _ = ∫ t in (0 : ℝ)..(0 + 2 * Real.pi), G (e.symm (t, y)) :=
          hper_y.intervalIntegral_add_eq r 0
      _ = ∫ t in (0 : ℝ)..(2 * Real.pi), G (e.symm (t, y)) := by rw [zero_add]

private lemma setIntegral_torusSet_add {d : ℕ} {G : (Fin d → ℝ) → ℂ} (hG_cont : Continuous G)
    (hG_per : ∀ (φ : Fin d → ℝ) (j : Fin d), G (φ + Pi.single j (2 * Real.pi)) = G φ)
    (v : Fin d → ℝ) :
    ∫ φ in torusSet d, G (φ + v) = ∫ φ in torusSet d, G φ := by
  have hv : v = ∑ j : Fin d, Pi.single j (v j) := by
    ext i; simp [Pi.single_apply]
  rw [hv]
  classical
  have hfin : ∀ s : Finset (Fin d),
      ∫ φ in torusSet d, G (φ + ∑ j ∈ s, Pi.single j (v j)) = ∫ φ in torusSet d, G φ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs]
      let G' : (Fin d → ℝ) → ℂ := fun φ ↦
        G (φ + ∑ i ∈ s, Pi.single (M := fun _ : Fin d ↦ ℝ) i (v i))
      have hG'_cont : Continuous G' := hG_cont.comp (continuous_id.add continuous_const)
      have hG'_per : ∀ φ : Fin d → ℝ, G' (φ + Pi.single j (2 * Real.pi)) = G' φ := by
        intro φ
        dsimp only [G']
        rw [add_right_comm, hG_per]
      have hstep := setIntegral_torusSet_add_single j hG'_cont hG'_per (v j)
      have hadd : (fun φ : Fin d → ℝ ↦
          G (φ + (Pi.single (M := fun _ : Fin d ↦ ℝ) j (v j) +
            ∑ i ∈ s, Pi.single (M := fun _ : Fin d ↦ ℝ) i (v i)))) =
          fun φ ↦ G' (φ + Pi.single j (v j)) := by
        ext φ
        dsimp only [G']
        congr 1
        abel
      rw [hadd, hstep, ih]
  exact hfin Finset.univ

/-! ### Section 2: Integrand Factorization and Power-Series Expansion -/

private lemma conj_eval_prodX (d m : ℕ) (φ : Fin d → ℝ) :
    starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) =
      ∏ n : Fin d, Complex.exp (-Complex.I * (m : ℂ) * (φ n : ℂ)) := by
  simp only [prodX, map_pow, map_prod, MvPolynomial.eval_X, torusZ, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma integrand_eq_torusWeight {β : DysonIndex} {a c d : ℕ} (hca : c ≤ a)
    (q : Fin d → ℂ) {φ : Fin d → ℝ} (hφ : φ ∈ torusSet d) :
    matrixBessel β.dual d (torusZ φ) q * signedUnitCircleVandermonde β d φ *
        (∏ n : Fin d, Complex.exp (Complex.I *
          ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
          (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) =
      (Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) / (2 * Real.pi : ℂ) ^ d) *
        (matrixBessel β.dual d (torusZ φ) q *
          starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d (a - c))) *
          torusWeight β d φ) := by
  have hmem : ∀ n : Fin d, φ n ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := fun n ↦ hφ n (Set.mem_univ n)
  have hkap : (1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) =
      -((a - c : ℕ) : ℝ) - 2 * ((d : ℝ) - 1) / (β : ℝ) := by
    rw [gamma1_mul_superbosonizationKappa, Nat.cast_sub hca]; ring
  have hsin_pow :
      (∏ n : Fin d, ∏ k ∈ Finset.Ioi n,
        ((2 * |Real.sin ((φ n - φ k) / 2)| : ℝ) : ℂ) ^ (4 / (β : ℕ))) =
      torusWeight β d φ := by
    dsimp only [torusWeight]
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [two_mul_thetaOfBeta_eq_nat, Real.rpow_natCast, Complex.ofReal_pow]
  have hphase :
      Complex.exp (Complex.I * (2 * ((d : ℝ) - 1) / (β : ℝ)) * ∑ n : Fin d, (φ n : ℂ)) *
        (∏ n : Fin d, Complex.exp (Complex.I *
          ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) * (φ n : ℂ))) =
      starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d (a - c))) := by
    rw [conj_eval_prodX, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [← Complex.exp_add, hkap]
    congr 1; push_cast; ring
  rw [signedUnitCircleVandermonde_eq_of_mem_Icc β d φ hmem, hsin_pow]
  calc matrixBessel β.dual d (torusZ φ) q *
        (Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) *
          Complex.exp (Complex.I * (2 * ((d : ℝ) - 1) / (β : ℝ)) * ∑ n : Fin d, (φ n : ℂ)) *
          torusWeight β d φ) *
        (∏ n : Fin d, Complex.exp (Complex.I *
          ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) * (φ n : ℂ))) /
        ((2 * Real.pi : ℂ) ^ d)
      = (Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) / (2 * Real.pi : ℂ) ^ d) *
          (matrixBessel β.dual d (torusZ φ) q *
            (Complex.exp (Complex.I * (2 * ((d : ℝ) - 1) / (β : ℝ)) * ∑ n : Fin d, (φ n : ℂ)) *
              (∏ n : Fin d, Complex.exp (Complex.I *
                ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) * (φ n : ℂ)))) *
            torusWeight β d φ) := by ring
    _ = (Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) / (2 * Real.pi : ℂ) ^ d) *
          (matrixBessel β.dual d (torusZ φ) q *
            starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d (a - c))) *
            torusWeight β d φ) := by rw [hphase]

private abbrev besselRawTrace (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (z q : Fin d → ℂ) : ℂ :=
  Matrix.trace
    (dysonDiagBlock βtilde z *
      (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
      dysonDiagBlock βtilde q *
      star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ))

private lemma besselRawTrace_eq_sum (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (z q : Fin d → ℂ) :
    besselRawTrace βtilde U z q =
      ∑ i : Fin (βtilde.gamma2 * d), ∑ j : Fin (βtilde.gamma2 * d),
        let hd : 0 < d :=
          Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
        (U : Matrix _ _ ℂ) i j * star (U : Matrix _ _ ℂ) j i *
          z ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ * q ⟨j.1 % d, Nat.mod_lt j.1 hd⟩ := by
  dsimp only [besselRawTrace]
  rw [dysonDiagBlock_def, dysonDiagBlock_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Matrix.diag]
  simp only [Matrix.mul_assoc, Matrix.diagonal_mul]
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diagonal_mul]
  ring

private lemma norm_besselRawTrace_le (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (z q : Fin d → ℂ) :
    ‖besselRawTrace βtilde U z q‖ ≤ ((βtilde.gamma2 * d : ℕ) : ℝ) ^ 2 * ‖z‖ * ‖q‖ := by
  rw [besselRawTrace_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin (βtilde.gamma2 * d))),
      ‖∑ j : Fin (βtilde.gamma2 * d),
        let hd : 0 < d :=
          Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
        (U : Matrix _ _ ℂ) i j * star (U : Matrix _ _ ℂ) j i *
          z ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ * q ⟨j.1 % d, Nat.mod_lt j.1 hd⟩‖ ≤
      ((βtilde.gamma2 * d : ℕ) : ℝ) * (‖z‖ * ‖q‖) := by
    intro i _
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (‖z‖ * ‖q‖) fun j _ ↦ ?_).trans
      (by simp [nsmul_eq_mul])
    dsimp only
    simp only [norm_mul]
    have hU1 : ‖(U : Matrix _ _ ℂ) i j‖ ≤ 1 :=
      entry_norm_bound_of_unitary (DysonUnitaryGroup.mem_unitaryGroup U) i j
    have hU2 : ‖star (U : Matrix _ _ ℂ) j i‖ ≤ 1 := by
      simpa using entry_norm_bound_of_unitary (DysonUnitaryGroup.mem_unitaryGroup U) i j
    have hd : 0 < d :=
      Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
    have hz : ‖z ⟨i.1 % d, Nat.mod_lt i.1 hd⟩‖ ≤ ‖z‖ := norm_le_pi_norm z _
    have hq : ‖q ⟨j.1 % d, Nat.mod_lt j.1 hd⟩‖ ≤ ‖q‖ := norm_le_pi_norm q _
    calc ‖(U : Matrix _ _ ℂ) i j‖ * ‖star (U : Matrix _ _ ℂ) j i‖ *
          ‖z ⟨i.1 % d, Nat.mod_lt i.1 hd⟩‖ * ‖q ⟨j.1 % d, Nat.mod_lt j.1 hd⟩‖
        ≤ 1 * 1 * ‖z‖ * ‖q‖ := by gcongr
      _ = ‖z‖ * ‖q‖ := by ring
  refine (Finset.sum_le_card_nsmul _ _ _ hrow).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [show ((βtilde.gamma2 * d : ℕ) : ℝ) * (((βtilde.gamma2 * d : ℕ) : ℝ) * (‖z‖ * ‖q‖)) =
    ((βtilde.gamma2 * d : ℕ) : ℝ) ^ 2 * ‖z‖ * ‖q‖ by ring]

private lemma continuous_besselRawTrace (βtilde : DysonIndex) {d : ℕ} (z q : Fin d → ℂ) :
    Continuous (fun U : DysonUnitaryGroup βtilde d ↦ besselRawTrace βtilde U z q) :=
  Continuous.matrix_trace (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
    continuous_subtype_val.star)

private lemma norm_dysonBesselMoment_le (β : DysonIndex) (d k : ℕ) (z q : Fin d → ℂ) :
    ‖dysonBesselMoment β d k z q‖ ≤ (((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2 * ‖z‖ * ‖q‖) ^ k := by
  rw [dysonBesselMoment_def]
  set C : ℝ := ((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2 * ‖z‖ * ‖q‖
  have hC0 : 0 ≤ C := by positivity
  refine (MeasureTheory.norm_integral_le_of_norm_le (integrable_const (C ^ k))
    (ae_of_all _ fun U ↦ ?_)).trans_eq (by simp)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_besselRawTrace_le β.dual U z q) k

private lemma matrixBessel_eq_tsum (β : DysonIndex) (d : ℕ) (z q : Fin d → ℂ) :
    matrixBessel β.dual d z q =
      ∑' k : ℕ, (Complex.I ^ k / (k.factorial : ℂ)) * dysonBesselMoment β d k z q := by
  let μ := dysonUnitaryHaarMeasure β.dual d
  let term : ℕ → DysonUnitaryGroup β.dual d → ℂ := fun k U ↦
    (Complex.I ^ k / (k.factorial : ℂ)) * (besselRawTrace β.dual U z q) ^ k
  have hsum_pt : ∀ U : DysonUnitaryGroup β.dual d,
      Complex.exp (Complex.I * besselRawTrace β.dual U z q) = ∑' k : ℕ, term k U := by
    intro U
    have hexp := (NormedSpace.expSeries_div_hasSum_exp
      (Complex.I * besselRawTrace β.dual U z q)).tsum_eq
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    rw [← hexp]
    refine tsum_congr fun k ↦ ?_
    dsimp only [term]
    rw [mul_pow, mul_div_right_comm]
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (term k) μ := fun k ↦
    (continuous_const.mul ((continuous_besselRawTrace β.dual z q).pow k)).aestronglyMeasurable
  set C : ℝ := ((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2 * ‖z‖ * ‖q‖
  have hnorm_sum : ∑' k : ℕ, ∫⁻ U : DysonUnitaryGroup β.dual d, ‖term k U‖ₑ ∂μ ≠ ⊤ := by
    have hterm_le : ∀ k : ℕ, (∫⁻ U : DysonUnitaryGroup β.dual d, ‖term k U‖ₑ ∂μ) ≤
        ENNReal.ofReal (C ^ k / (k.factorial : ℝ)) := by
      intro k
      have hpt : ∀ U : DysonUnitaryGroup β.dual d,
          ‖term k U‖ₑ ≤ ENNReal.ofReal (C ^ k / (k.factorial : ℝ)) := by
        intro U
        dsimp only [term]
        rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_I, one_pow,
          Complex.norm_natCast, one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_besselRawTrace_le β.dual U z q) k)
          (Nat.cast_nonneg _)
      exact (lintegral_mono hpt).trans_eq (by simp)
    refine ne_of_lt ((tsum_le_tsum hterm_le).trans_lt ?_)
    rw [lt_top_iff_ne_top]
    exact (Real.summable_pow_div_factorial C).tsum_ofReal_ne_top
  rw [matrixBessel_def]
  have hcongr :
      (∫ U : DysonUnitaryGroup β.dual d, Complex.exp (Complex.I * besselRawTrace β.dual U z q) ∂μ) =
      ∫ U : DysonUnitaryGroup β.dual d, ∑' k : ℕ, term k U ∂μ :=
    integral_congr_ae (Eventually.of_forall hsum_pt)
  rw [hcongr, MeasureTheory.integral_tsum hmeas hnorm_sum]
  refine tsum_congr fun k ↦ ?_
  dsimp only [term]
  rw [integral_const_mul, dysonBesselMoment_def]

private abbrev momentIntegral (β : DysonIndex) (d m k : ℕ) (q : Fin d → ℂ) : ℂ :=
  ∫ φ in torusSet d,
    dysonBesselMoment β d k (torusZ φ) q *
      starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) *
      torusWeight β d φ

private lemma continuous_dysonBesselMoment_torusZ (β : DysonIndex) (d k : ℕ) (q : Fin d → ℂ) :
    Continuous (fun φ : Fin d → ℝ ↦ dysonBesselMoment β d k (torusZ φ) q) := by
  have heq : (fun φ : Fin d → ℝ ↦ dysonBesselMoment β d k (torusZ φ) q) =
      fun φ ↦ MvPolynomial.eval (torusZ φ) (dysonBesselMomentPoly β d k q) := by
    ext φ
    exact dysonBesselMoment_eq_eval β d k (torusZ φ) q
  rw [heq]
  exact (continuous_mvPolynomial_eval (dysonBesselMomentPoly β d k q)).comp (continuous_torusZ d)

private lemma continuous_conjEval_prodX (d m : ℕ) :
    Continuous (fun φ : Fin d → ℝ ↦ starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m))) :=
  Complex.continuous_conj.comp
    ((continuous_mvPolynomial_eval (prodX d m)).comp (continuous_torusZ d))

private lemma torusIntegral_eq_tsum (β : DysonIndex) (d m : ℕ) (q : Fin d → ℂ) :
    ∫ φ in torusSet d,
      matrixBessel β.dual d (torusZ φ) q *
        starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) *
        torusWeight β d φ =
    ∑' k : ℕ, (Complex.I ^ k / (k.factorial : ℂ)) * momentIntegral β d m k q := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (torusSet d)
  let term : ℕ → (Fin d → ℝ) → ℂ := fun k φ ↦
    (Complex.I ^ k / (k.factorial : ℂ)) *
      (dysonBesselMoment β d k (torusZ φ) q *
        starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) *
        torusWeight β d φ)
  have hsum_pt : ∀ φ : Fin d → ℝ,
      matrixBessel β.dual d (torusZ φ) q *
        starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) *
        torusWeight β d φ = ∑' k : ℕ, term k φ := by
    intro φ
    rw [matrixBessel_eq_tsum β d (torusZ φ) q, ← tsum_mul_right, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by dsimp only [term]; ring
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (term k) μ := fun k ↦
    (continuous_const.mul
      (((continuous_dysonBesselMoment_torusZ β d k q).mul (continuous_conjEval_prodX d m)).mul
        (continuous_torusWeight β d))).aestronglyMeasurable
  let Cq : ℝ := ((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2 * ‖q‖
  let Cw : ℝ := (2 : ℝ) ^ ((4 / (β : ℕ)) * (d * d))
  have hS_lt_top : volume (torusSet d) < ⊤ := (isCompact_torusSet d).measure_lt_top
  have hnorm_sum : ∑' k : ℕ, ∫⁻ φ : Fin d → ℝ, ‖term k φ‖ₑ ∂μ ≠ ⊤ := by
    have hterm_le : ∀ k : ℕ, (∫⁻ φ : Fin d → ℝ, ‖term k φ‖ₑ ∂μ) ≤
        ENNReal.ofReal (Cw * (Cq ^ k / (k.factorial : ℝ))) * volume (torusSet d) := by
      intro k
      have hpt : ∀ φ : Fin d → ℝ,
          ‖term k φ‖ₑ ≤ ENNReal.ofReal (Cw * (Cq ^ k / (k.factorial : ℝ))) := by
        intro φ
        dsimp only [term]
        rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmom : ‖dysonBesselMoment β d k (torusZ φ) q‖ ≤ Cq ^ k := by
          refine (norm_dysonBesselMoment_le β d k (torusZ φ) q).trans ?_
          refine pow_le_pow_left₀ (by positivity) ?_ k
          have hzn := norm_torusZ_le_one φ
          calc ((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2 * ‖torusZ φ‖ * ‖q‖
              ≤ ((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2 * 1 * ‖q‖ := by gcongr
            _ = Cq := by simp [Cq]
        have hconj : ‖starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m))‖ = 1 := by
          rw [conj_eval_prodX, norm_prod]
          refine Finset.prod_eq_one fun n _ ↦ ?_
          rw [show -Complex.I * (m : ℂ) * (φ n : ℂ) = (((-(m : ℝ) * φ n : ℝ) : ℂ) * Complex.I) by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hw := norm_torusWeight_le β d φ
        rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow,
          Complex.norm_natCast, hconj, mul_one, one_div]
        calc (k.factorial : ℝ)⁻¹ * (‖dysonBesselMoment β d k (torusZ φ) q‖ * ‖torusWeight β d φ‖)
            ≤ (k.factorial : ℝ)⁻¹ * (Cq ^ k * Cw) := by gcongr
          _ = Cw * (Cq ^ k / (k.factorial : ℝ)) := by ring
      exact (lintegral_mono hpt).trans_eq (by simp [μ])
    refine ne_of_lt ((tsum_le_tsum hterm_le).trans_lt ?_)
    have hCw_ne : ENNReal.ofReal Cw ≠ ⊤ := ENNReal.ofReal_ne_top
    have hS_ne : volume (torusSet d) ≠ ⊤ := hS_lt_top.ne
    have hsum_ne : ∑' k : ℕ, ENNReal.ofReal (Cq ^ k / (k.factorial : ℝ)) ≠ ⊤ :=
      (Real.summable_pow_div_factorial Cq).tsum_ofReal_ne_top
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Cw)]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, lt_top_iff_ne_top]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hCw_ne hsum_ne) hS_ne
  have hcongr :
      (∫ φ in torusSet d,
        matrixBessel β.dual d (torusZ φ) q *
          starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) *
          torusWeight β d φ) =
      ∫ φ : Fin d → ℝ, ∑' k : ℕ, term k φ ∂μ :=
    integral_congr_ae (Eventually.of_forall hsum_pt)
  rw [hcongr, MeasureTheory.integral_tsum hmeas hnorm_sum]
  refine tsum_congr fun k ↦ ?_
  dsimp only [term]
  rw [integral_const_mul]

/-! ### Section 3: Fourier Mode Selection and Calogero--Sutherland Rigidity -/

private lemma momentIntegral_eq_zero_of_ne (β : DysonIndex) (d m k : ℕ) (hk : k ≠ m * d)
    (q : Fin d → ℂ) :
    momentIntegral β d m k q = 0 := by
  let G : (Fin d → ℝ) → ℂ := fun φ ↦
    dysonBesselMoment β d k (torusZ φ) q *
      starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) *
      torusWeight β d φ
  have hG_cont : Continuous G :=
    ((continuous_dysonBesselMoment_torusZ β d k q).mul (continuous_conjEval_prodX d m)).mul
      (continuous_torusWeight β d)
  have hG_per : ∀ (φ : Fin d → ℝ) (j : Fin d), G (φ + Pi.single j (2 * Real.pi)) = G φ := by
    intro φ j
    dsimp only [G]
    rw [torusZ_add_single, torusWeight_add_single]
  let v₀ : ℝ := Real.pi / ((k : ℝ) - ((m * d : ℕ) : ℝ))
  have hne_R : (k : ℝ) - ((m * d : ℕ) : ℝ) ≠ 0 := by
    exact sub_ne_zero.mpr (Nat.cast_injective.ne hk)
  have hv₀ : ((k : ℝ) - ((m * d : ℕ) : ℝ)) * v₀ = Real.pi :=
    mul_div_cancel₀ Real.pi hne_R
  have hG_shift : ∀ φ : Fin d → ℝ, G (φ + fun _ ↦ v₀) = -G φ := by
    intro φ
    have hz_smul : torusZ (φ + fun _ ↦ v₀) = Complex.exp (Complex.I * (v₀ : ℂ)) • torusZ φ := by
      ext n
      simp only [torusZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, mul_add,
        Complex.exp_add]
      ring
    have hmom : dysonBesselMoment β d k (torusZ (φ + fun _ ↦ v₀)) q =
        Complex.exp ((k : ℂ) * Complex.I * (v₀ : ℂ)) * dysonBesselMoment β d k (torusZ φ) q := by
      rw [hz_smul, dysonBesselMoment_smul_left, ← Complex.exp_nat_mul]
      congr 2; ring
    have hconj : starRingEnd ℂ (MvPolynomial.eval (torusZ (φ + fun _ ↦ v₀)) (prodX d m)) =
        Complex.exp (-((m * d : ℕ) : ℂ) * Complex.I * (v₀ : ℂ)) *
          starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) := by
      rw [hz_smul]
      simp only [prodX, map_pow, map_prod, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [map_mul, mul_pow, map_pow, ← pow_mul, mul_comm d m, ← Complex.exp_conj,
        ← Complex.exp_nat_mul]
      congr 1
      · congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      · rw [map_prod]
    have hphase : Complex.exp ((k : ℂ) * Complex.I * (v₀ : ℂ)) *
        Complex.exp (-((m * d : ℕ) : ℂ) * Complex.I * (v₀ : ℂ)) = -1 := by
      rw [← Complex.exp_add]
      have hexp : (k : ℂ) * Complex.I * (v₀ : ℂ) +
          -((m * d : ℕ) : ℂ) * Complex.I * (v₀ : ℂ) =
          (Real.pi : ℂ) * Complex.I := by
        have hvC : (((k : ℂ) - ((m * d : ℕ) : ℂ)) * (v₀ : ℂ)) = (Real.pi : ℂ) := by
          exact_mod_cast hv₀
        linear_combination Complex.I * hvC
      rw [hexp, Complex.exp_pi_mul_I]
    dsimp only [G]
    rw [hmom, hconj, torusWeight_add_const]
    calc (Complex.exp ((k : ℂ) * Complex.I * (v₀ : ℂ)) * dysonBesselMoment β d k (torusZ φ) q) *
          (Complex.exp (-((m * d : ℕ) : ℂ) * Complex.I * (v₀ : ℂ)) *
            starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m))) * torusWeight β d φ
        = (Complex.exp ((k : ℂ) * Complex.I * (v₀ : ℂ)) *
            Complex.exp (-((m * d : ℕ) : ℂ) * Complex.I * (v₀ : ℂ))) *
          (dysonBesselMoment β d k (torusZ φ) q *
            starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ) := by
          ring
      _ = -(dysonBesselMoment β d k (torusZ φ) q *
            starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ) := by
          rw [hphase]; ring
  have hshift_int := setIntegral_torusSet_add hG_cont hG_per (fun _ ↦ v₀)
  have hneg : ∫ φ in torusSet d, G (φ + fun _ ↦ v₀) = -∫ φ in torusSet d, G φ := by
    simp_rw [hG_shift]
    exact integral_neg G
  have heq : momentIntegral β d m k q = -momentIntegral β d m k q := calc
    momentIntegral β d m k q = ∫ φ in torusSet d, G (φ + fun _ ↦ v₀) := hshift_int.symm
    _ = -∫ φ in torusSet d, G φ := hneg
    _ = -momentIntegral β d m k q := rfl
  exact CharZero.eq_neg_self_iff.mp heq

private def momentCoeff (β : DysonIndex) (d k : ℕ) (f : Fin k → Fin d)
    (z : Fin d → ℂ) : ℂ :=
  ∫ U : DysonUnitaryGroup β.dual d,
    (∏ j : Fin k, besselRawTrace β.dual U (Pi.single (f j) 1) z)
    ∂(dysonUnitaryHaarMeasure β.dual d)

private lemma continuous_momentCoeff_torusZ (β : DysonIndex) (d k : ℕ) (f : Fin k → Fin d) :
    Continuous (fun φ : Fin d → ℝ ↦ momentCoeff β d k f (torusZ φ)) := by
  rw [continuous_iff_continuousAt]
  intro φ₀
  let μ := dysonUnitaryHaarMeasure β.dual d
  let F : (Fin d → ℝ) → DysonUnitaryGroup β.dual d → ℂ := fun φ U ↦
    ∏ j : Fin k, besselRawTrace β.dual U (Pi.single (f j) 1) (torusZ φ)
  have hF_cont_U : ∀ φ : Fin d → ℝ, Continuous (F φ) := fun φ ↦
    continuous_finsetProd Finset.univ fun j _ ↦ continuous_besselRawTrace β.dual _ _
  have hF_cont_φ : ∀ U : DysonUnitaryGroup β.dual d, Continuous (fun φ ↦ F φ U) := fun U ↦ by
    refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
    rw [show (fun φ : Fin d → ℝ ↦ besselRawTrace β.dual U (Pi.single (f j) 1) (torusZ φ)) =
        fun φ ↦ ∑ a : Fin (β.dual.gamma2 * d), ∑ b : Fin (β.dual.gamma2 * d),
          let hd : 0 < d :=
            Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero a.1 (by simpa [h] using a.isLt)
          (U : Matrix _ _ ℂ) a b * star (U : Matrix _ _ ℂ) b a *
            (Pi.single (M := fun _ : Fin d ↦ ℂ) (f j) 1) ⟨a.1 % d, Nat.mod_lt a.1 hd⟩ *
            torusZ φ ⟨b.1 % d, Nat.mod_lt b.1 hd⟩ from
      funext fun φ ↦ besselRawTrace_eq_sum β.dual U _ _]
    refine continuous_finsetSum Finset.univ fun a _ ↦
      continuous_finsetSum Finset.univ fun b _ ↦ ?_
    exact continuous_const.mul ((continuous_apply _).comp (continuous_torusZ d))
  let B : ℝ := (((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2) ^ k
  have hbound : ∀ᶠ φ in 𝓝 φ₀, ∀ᵐ U ∂μ, ‖F φ U‖ ≤ B := by
    refine Eventually.of_forall fun φ ↦ Eventually.of_forall fun U ↦ ?_
    have hB : B = ∏ _j : Fin k, ((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2 := by simp [B]
    dsimp only [F]
    rw [norm_prod, hB]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    have htr := norm_besselRawTrace_le β.dual U (Pi.single (f j) 1) (torusZ φ)
    have hp : ‖(Pi.single (M := fun _ : Fin d ↦ ℂ) (f j) (1 : ℂ))‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      by_cases hi : i = f j <;> simp [hi]
    have hz := norm_torusZ_le_one φ
    calc ‖besselRawTrace β.dual U (Pi.single (f j) 1) (torusZ φ)‖
        ≤ ((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2 *
            ‖(Pi.single (M := fun _ : Fin d ↦ ℂ) (f j) (1 : ℂ))‖ * ‖torusZ φ‖ := htr
      _ ≤ ((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2 * 1 * 1 := by gcongr
      _ = ((β.dual.gamma2 * d : ℕ) : ℝ) ^ 2 := by ring
  exact continuousAt_of_dominated (Eventually.of_forall fun φ ↦ (hF_cont_U φ).aestronglyMeasurable)
    hbound (integrable_const B) (Eventually.of_forall fun U ↦ (hF_cont_φ U).continuousAt)

private lemma isSymmetric_prodX (d m : ℕ) : (prodX d m).IsSymmetric := by
  intro σ
  simp only [prodX, map_pow, map_prod, MvPolynomial.rename_X]
  congr 1
  exact Equiv.prod_comp σ fun a ↦ (MvPolynomial.X a : MvPolynomial (Fin d) ℂ)

private lemma momentIntegral_eq_prod_pow_mul (β : DysonIndex) (d m : ℕ) (q : Fin d → ℂ) :
    momentIntegral β d m (m * d) q =
      (∏ n : Fin d, q n) ^ m * momentIntegral β d m (m * d) (fun _ ↦ 1) := by
  let k₀ : ℕ := m * d
  let P_int : MvPolynomial (Fin d) ℂ :=
    ∑ f : Fin k₀ → Fin d,
      MvPolynomial.C (∫ φ in torusSet d, momentCoeff β d k₀ f (torusZ φ) *
        starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ) *
        ∏ j : Fin k₀, MvPolynomial.X (f j)
  have hEval : ∀ u : Fin d → ℂ, MvPolynomial.eval u P_int = momentIntegral β d m k₀ u := by
    intro u
    rw [MvPolynomial.eval_sum]
    have hterm : ∀ f : Fin k₀ → Fin d,
        MvPolynomial.eval u
          (MvPolynomial.C (∫ φ in torusSet d, momentCoeff β d k₀ f (torusZ φ) *
            starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ) *
            ∏ j : Fin k₀, MvPolynomial.X (f j)) =
        ∫ φ in torusSet d,
          (momentCoeff β d k₀ f (torusZ φ) * ∏ j : Fin k₀, u (f j)) *
            starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ := by
      intro f
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
      simp_rw [MvPolynomial.eval_X, ← integral_mul_const]
      refine setIntegral_congr_fun (measurableSet_torusSet d) fun φ _ ↦ ?_
      ring
    simp_rw [hterm]
    have hint : ∀ f ∈ (Finset.univ : Finset (Fin k₀ → Fin d)),
        IntegrableOn (fun φ : Fin d → ℝ ↦
          (momentCoeff β d k₀ f (torusZ φ) * ∏ j : Fin k₀, u (f j)) *
            starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ)
          (torusSet d) := by
      intro f _
      exact ((((continuous_momentCoeff_torusZ β d k₀ f).mul continuous_const).mul
        (continuous_conjEval_prodX d m)).mul
        (continuous_torusWeight β d)).continuousOn.integrableOn_compact (isCompact_torusSet d)
    rw [← MeasureTheory.integral_finsetSum Finset.univ hint]
    refine setIntegral_congr_fun (measurableSet_torusSet d) fun φ _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    congr 2
    have hpoly : ∑ f : Fin k₀ → Fin d, momentCoeff β d k₀ f (torusZ φ) * ∏ j : Fin k₀, u (f j) =
        MvPolynomial.eval u (dysonBesselMomentPoly β d k₀ (torusZ φ)) := by
      rw [dysonBesselMomentPoly_def, MvPolynomial.eval_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
      simp [momentCoeff]
    rw [hpoly, ← dysonBesselMoment_eq_eval, dysonBesselMoment_comm]
  have hP_hom : P_int.IsHomogeneous k₀ := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun f _ ↦ ?_
    refine MvPolynomial.IsHomogeneous.C_mul ?_ _
    have hprod : (∏ j : Fin k₀, (MvPolynomial.X (R := ℂ) (f j))).IsHomogeneous
        (∑ _j : Fin k₀, 1) :=
      MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun j _ ↦
        MvPolynomial.isHomogeneous_X (R := ℂ) (f j)
    simpa using hprod
  have hP_symm : P_int.IsSymmetric := by
    intro σ
    refine MvPolynomial.funext fun u ↦ ?_
    rw [MvPolynomial.eval_rename, hEval (u ∘ σ), hEval u]
    refine setIntegral_congr_fun (measurableSet_torusSet d) fun φ _ ↦ ?_
    rw [dysonBesselMoment_comm β d k₀ (torusZ φ) (u ∘ σ), dysonBesselMoment_comp_perm,
      dysonBesselMoment_comm]
  have hP_eig : calogeroSuthOp d (thetaOfBeta β : ℂ) P_int = ((d : ℂ) * (m : ℂ) ^ 2) • P_int := by
    refine MvPolynomial.funext fun u ↦ ?_
    have hL : MvPolynomial.eval u (calogeroSuthOp d (thetaOfBeta β : ℂ) P_int) =
        ∫ φ in torusSet d,
          MvPolynomial.eval (torusZ φ)
            (calogeroSuthOp d (thetaOfBeta β : ℂ) (dysonBesselMomentPoly β d k₀ u)) *
          starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ := by
      have hP_sum : P_int = ∑ f : Fin k₀ → Fin d,
          (∫ φ in torusSet d, momentCoeff β d k₀ f (torusZ φ) *
            starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ) •
            ∏ j : Fin k₀, MvPolynomial.X (f j) := by
        dsimp only [P_int]
        simp_rw [MvPolynomial.smul_eq_C_mul]
      conv_lhs => rw [hP_sum, map_sum, MvPolynomial.eval_sum]
      have hterm_op : ∀ f : Fin k₀ → Fin d,
          MvPolynomial.eval u (calogeroSuthOp d (thetaOfBeta β : ℂ)
            ((∫ φ in torusSet d, momentCoeff β d k₀ f (torusZ φ) *
              starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ) •
              ∏ j : Fin k₀, MvPolynomial.X (f j))) =
          ∫ φ in torusSet d,
            (momentCoeff β d k₀ f (torusZ φ) *
              MvPolynomial.eval u
                (calogeroSuthOp d (thetaOfBeta β : ℂ) (∏ j : Fin k₀, MvPolynomial.X (f j)))) *
              starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ := by
        intro f
        rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          ← integral_mul_const]
        refine setIntegral_congr_fun (measurableSet_torusSet d) fun φ _ ↦ ?_
        ring
      simp_rw [hterm_op]
      have hint_op : ∀ f ∈ (Finset.univ : Finset (Fin k₀ → Fin d)),
          IntegrableOn (fun φ : Fin d → ℝ ↦
            (momentCoeff β d k₀ f (torusZ φ) *
              MvPolynomial.eval u
                (calogeroSuthOp d (thetaOfBeta β : ℂ) (∏ j : Fin k₀, MvPolynomial.X (f j)))) *
              starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ)
            (torusSet d) := by
        intro f _
        exact ((((continuous_momentCoeff_torusZ β d k₀ f).mul continuous_const).mul
          (continuous_conjEval_prodX d m)).mul
          (continuous_torusWeight β d)).continuousOn.integrableOn_compact (isCompact_torusSet d)
      rw [← MeasureTheory.integral_finsetSum Finset.univ hint_op]
      refine setIntegral_congr_fun (measurableSet_torusSet d) fun φ _ ↦ ?_
      simp_rw [← Finset.sum_mul]
      congr 2
      have hθ_eq : (thetaOfBeta β : ℂ) = 2 / (β : ℂ) := by
        dsimp only [thetaOfBeta]
        push_cast
        rfl
      have hre : (∑ f : Fin k₀ → Fin d, momentCoeff β d k₀ f (torusZ φ) *
            MvPolynomial.eval u
              (calogeroSuthOp d (thetaOfBeta β : ℂ) (∏ j : Fin k₀, MvPolynomial.X (f j)))) =
          MvPolynomial.eval u (calogeroSuthOp d (2 / (β : ℂ))
            (dysonBesselMomentPoly β d k₀ (torusZ φ))) := by
        rw [dysonBesselMomentPoly_def]
        simp_rw [← MvPolynomial.smul_eq_C_mul]
        rw [map_sum, MvPolynomial.eval_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hθ_eq]
        have hmc : momentCoeff β d k₀ f (torusZ φ) = ∫ U : DysonUnitaryGroup β.dual d,
            (∏ j : Fin k₀, Matrix.trace
              (dysonDiagBlock β.dual (Pi.single (f j) 1) *
                (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
                dysonDiagBlock β.dual (torusZ φ) *
                star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)))
            ∂(dysonUnitaryHaarMeasure β.dual d) := rfl
        rw [hmc]
      rw [hre, calogeroSuthOp_dysonBesselMomentPoly_symm, hθ_eq]
    rw [hL, calogeroSuthOp_selfAdjoint_torus d (thetaOfBeta_ge_half β)
      (isSymmetric_dysonBesselMomentPoly β d k₀ u) (isSymmetric_prodX d m)]
    have hR_int :
        (∫ φ in torusSet d,
          MvPolynomial.eval (torusZ φ) (dysonBesselMomentPoly β d k₀ u) *
            starRingEnd ℂ (MvPolynomial.eval (torusZ φ)
              (calogeroSuthOp d (thetaOfBeta β : ℂ) (prodX d m))) * torusWeight β d φ) =
        ((d : ℂ) * (m : ℂ) ^ 2) * MvPolynomial.eval u P_int := by
      have hcongr :
          (∫ φ in torusSet d,
            MvPolynomial.eval (torusZ φ) (dysonBesselMomentPoly β d k₀ u) *
              starRingEnd ℂ (MvPolynomial.eval (torusZ φ)
                (calogeroSuthOp d (thetaOfBeta β : ℂ) (prodX d m))) * torusWeight β d φ) =
          ∫ φ in torusSet d,
            ((d : ℂ) * (m : ℂ) ^ 2) * (dysonBesselMoment β d k₀ (torusZ φ) u *
              starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d m)) * torusWeight β d φ) := by
        refine setIntegral_congr_fun (measurableSet_torusSet d) fun φ _ ↦ ?_
        rw [← dysonBesselMoment_eq_eval, calogeroSuthOp_prod_X_pow, MvPolynomial.smul_eq_C_mul,
          map_mul, MvPolynomial.eval_C, map_mul]
        have hconj_real : starRingEnd ℂ ((d : ℂ) * (m : ℂ) ^ 2) = (d : ℂ) * (m : ℂ) ^ 2 := by
          simp only [map_mul, map_pow, Complex.conj_natCast]
        rw [hconj_real]
        ring
      rw [hcongr, integral_const_mul, hEval u]
    rw [hR_int, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  obtain ⟨c, hc⟩ := eq_smul_prod_pow_of_calogeroSuthOp_eq (thetaOfBeta_pos β) hP_symm hP_hom hP_eig
  have hq : momentIntegral β d m k₀ q = c * (∏ n : Fin d, q n) ^ m := by
    rw [← hEval q, hc, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    simp
  have h1 : momentIntegral β d m k₀ (fun _ ↦ 1) = c := by
    rw [← hEval (fun _ ↦ 1), hc, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    simp
  rw [hq, h1, mul_comm]

private lemma circular_integral_eq_momentIntegral (β : DysonIndex) {a c d : ℕ} (hca : c ≤ a)
    (q : Fin d → ℂ) :
    ∫ φ in torusSet d,
      matrixBessel β.dual d (torusZ φ) q *
        signedUnitCircleVandermonde β d φ *
        (∏ n : Fin d, Complex.exp (Complex.I *
          ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
          (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) =
    (Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) / (2 * Real.pi : ℂ) ^ d) *
      ((Complex.I ^ ((a - c) * d) / (((a - c) * d).factorial : ℂ)) *
        momentIntegral β d (a - c) ((a - c) * d) q) := by
  have hcongr :
      (∫ φ in torusSet d,
        matrixBessel β.dual d (torusZ φ) q * signedUnitCircleVandermonde β d φ *
          (∏ n : Fin d, Complex.exp (Complex.I *
            ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
            (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d)) =
      ∫ φ in torusSet d,
        (Complex.I ^ (2 * d * (d - 1) / (β : ℕ)) / (2 * Real.pi : ℂ) ^ d) *
          (matrixBessel β.dual d (torusZ φ) q *
            starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX d (a - c))) *
            torusWeight β d φ) :=
    setIntegral_congr_fun (measurableSet_torusSet d) fun _ hφ ↦
      integrand_eq_torusWeight hca q hφ
  rw [hcongr, integral_const_mul, torusIntegral_eq_tsum β d (a - c) q]
  congr 1
  refine tsum_eq_single ((a - c) * d) fun k hk ↦ ?_
  rw [momentIntegral_eq_zero_of_ne β d (a - c) k hk q, mul_zero]

/-! ### Section 4: Unconditional Circular Matrix Bessel Congruence Theorems -/

/-- Circular matrix Bessel congruence invariance for all parameter vectors `q : Fin d → ℂ`
and all `a c : ℕ` with `c ≤ a`, proved unconditionally under standard Lean axioms via
Fourier mode selection, Calogero--Sutherland duality of matrix Bessel moments, torus
self-adjointness, and eigenspace rigidity. -/
theorem circular_matrixBessel_congruence_beta
    (β : DysonIndex) {a c d : ℕ} (hca : c ≤ a) (q : Fin d → ℂ) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      matrixBessel β.dual d (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) q *
        signedUnitCircleVandermonde β d φ *
        (∏ n : Fin d, Complex.exp (Complex.I *
          ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
          (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) =
    (∏ n : Fin d, q n) ^ (a - c) *
      ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        matrixBessel β.dual d (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))
          (fun _ ↦ 1) *
          signedUnitCircleVandermonde β d φ *
          (∏ n : Fin d, Complex.exp (Complex.I *
            ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
            (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) := by
  by_cases hd : d = 0
  · subst hd
    have hq : q = fun _ ↦ 1 := Subsingleton.elim q (fun _ ↦ 1)
    subst hq
    simp
  · rw [circular_integral_eq_momentIntegral β hca q,
      circular_integral_eq_momentIntegral β hca (fun _ ↦ 1),
      momentIntegral_eq_prod_pow_mul β d (a - c) q]
    ring

/-- Congruence scaling of the circular Dyson--Selberg exponential integral at uniform parameters
$q_n = z$, deduced unconditionally from `circular_matrixBessel_congruence_beta`. -/
theorem circular_matrixBessel_congruence_beta_const
    (β : DysonIndex) {a c d : ℕ} (hca : c ≤ a) (z : ℂ) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      Complex.exp (Complex.I * (β.gamma1 : ℂ) * z *
          ∑ n : Fin d, Complex.exp (Complex.I * (φ n : ℂ))) *
        signedUnitCircleVandermonde β d φ *
        (∏ n : Fin d, Complex.exp (Complex.I *
          ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
          (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) =
    z ^ ((a - c) * d) *
      ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
        Complex.exp (Complex.I * (β.gamma1 : ℂ) *
            ∑ n : Fin d, Complex.exp (Complex.I * (φ n : ℂ))) *
          signedUnitCircleVandermonde β d φ *
          (∏ n : Fin d, Complex.exp (Complex.I *
            ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c d : ℝ) : ℂ) *
            (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ d) := by
  have hconst : ∀ r : Fin d → ℂ,
      matrixBessel β.dual d r (fun _ ↦ z) =
        Complex.exp (Complex.I * (β.gamma1 : ℂ) * z * ∑ n : Fin d, r n) := by
    intro r
    rw [matrixBessel_def]
    have hdiag_z : dysonDiagBlock β.dual (fun _ : Fin d ↦ z) = z • (1 : Matrix _ _ ℂ) := by
      ext i j
      rw [dysonDiagBlock_def]
      by_cases hij : i = j <;> simp [hij]
    have hcon : ∀ U : DysonUnitaryGroup β.dual d,
        Complex.exp (Complex.I * Matrix.trace
          (dysonDiagBlock β.dual r * (U : Matrix _ _ ℂ) *
            dysonDiagBlock β.dual (fun _ ↦ z) * star (U : Matrix _ _ ℂ))) =
        Complex.exp (Complex.I * (β.gamma1 : ℂ) * z * ∑ n : Fin d, r n) := by
      intro U
      rw [hdiag_z, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc,
        DysonUnitaryGroup.mul_star_self U, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        trace_dysonDiagBlock, β.gamma2_dual]
      congr 1; ring
    simp_rw [hcon]
    simp
  have hcongr := circular_matrixBessel_congruence_beta β hca (fun _ : Fin d ↦ z)
  simp_rw [hconst, matrixBessel_one_right, β.gamma2_dual] at hcongr
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d (a - c)]
    at hcongr
  exact hcongr

/-- Exact dimension-one ($d = 1$) evaluation of the circular matrix Bessel integral under
standard Lean axioms. -/
theorem circular_matrixBessel_congruence_beta_dim_one
    (β : DysonIndex) {a c : ℕ} (hca : c ≤ a) (q : Fin 1 → ℂ) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      matrixBessel β.dual 1 (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) q *
        signedUnitCircleVandermonde β 1 φ *
        (∏ n : Fin 1, Complex.exp (Complex.I *
          ((1 - (β.gamma1 : ℝ) * superbosonizationKappa β a c 1 : ℝ) : ℂ) *
          (φ n : ℂ))) / ((2 * Real.pi : ℂ) ^ 1) =
    (q 0) ^ (a - c) * ((Complex.I * (β.gamma1 : ℂ)) ^ (a - c) / ((a - c).factorial : ℂ)) := by
  rw [circular_integral_eq_momentIntegral β hca q, momentIntegral_eq_prod_pow_mul β 1 (a - c) q]
  have h1 : momentIntegral β 1 (a - c) ((a - c) * 1) (fun _ ↦ 1) =
      (2 * Real.pi : ℂ) * (β.gamma1 : ℂ) ^ (a - c) := by
    have hintegrand : ∀ φ : Fin 1 → ℝ,
        dysonBesselMoment β 1 ((a - c) * 1) (torusZ φ) (fun _ ↦ 1) *
          starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX 1 (a - c))) *
          torusWeight β 1 φ = (β.gamma1 : ℂ) ^ (a - c) := by
      intro φ
      have hmom : dysonBesselMoment β 1 ((a - c) * 1) (torusZ φ) (fun _ ↦ 1) =
          ((β.gamma1 : ℂ) * torusZ φ 0) ^ (a - c) := by
        have hmul : (a - c) * 1 = a - c := mul_one _
        rw [hmul, dysonBesselMoment_def]
        have hcon : ∀ U : DysonUnitaryGroup β.dual 1,
            (Matrix.trace (dysonDiagBlock β.dual (torusZ φ) * (U : Matrix _ _ ℂ) *
              dysonDiagBlock β.dual (fun _ ↦ 1) * star (U : Matrix _ _ ℂ))) ^ (a - c) =
            ((β.gamma1 : ℂ) * torusZ φ 0) ^ (a - c) := by
          intro U
          rw [dysonDiagBlock_one, Matrix.mul_one, Matrix.mul_assoc,
            DysonUnitaryGroup.mul_star_self U, Matrix.mul_one, trace_dysonDiagBlock,
            β.gamma2_dual, Fin.sum_univ_one]
        simp_rw [hcon]
        simp
      have hw : torusWeight β 1 φ = 1 := by
        have hIoi : ∀ a : Fin 1, Finset.Ioi a = ∅ := fun a ↦ by
          ext j; simp [Fin.eq_zero a, Fin.eq_zero j]
        simp [hIoi]
      have hconj : starRingEnd ℂ (MvPolynomial.eval (torusZ φ) (prodX 1 (a - c))) =
          Complex.exp (-Complex.I * (φ 0 : ℂ)) ^ (a - c) := by
        rw [conj_eval_prodX, Fin.prod_univ_one]
        have hpow : Complex.exp (-Complex.I * (φ 0 : ℂ)) ^ (a - c) =
            Complex.exp (-Complex.I * ((a - c : ℕ) : ℂ) * (φ 0 : ℂ)) := by
          rw [← Complex.exp_nat_mul]
          congr 1; ring
        exact hpow.symm
      rw [hmom, hw, mul_one, hconj, mul_pow, mul_assoc, ← mul_pow, torusZ, ← Complex.exp_add]
      have hzero : Complex.I * (φ 0 : ℂ) + -Complex.I * (φ 0 : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero, one_pow, mul_one]
    rw [momentIntegral, setIntegral_congr_fun (measurableSet_torusSet 1) fun φ _ ↦ hintegrand φ,
      setIntegral_const]
    have hvol : (volume : Measure (Fin 1 → ℝ)).real (torusSet 1) = 2 * Real.pi := by
      have hpi : volume (torusSet 1) = ENNReal.ofReal (2 * Real.pi) := by
        rw [torusSet, MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Icc, sub_zero]
      rw [Measure.real, hpi, ENNReal.toReal_ofReal (by positivity)]
    rw [hvol, Complex.real_smul]; push_cast; rfl
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  rw [h1]
  simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, pow_one, mul_one, Fin.prod_univ_one]
  field_simp [hpi_ne]
  rw [mul_pow]
  ring

end ProbabilityTheory

end
