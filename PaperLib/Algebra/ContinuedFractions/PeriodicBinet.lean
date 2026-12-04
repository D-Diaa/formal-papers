module

public import PaperLib.Algebra.ContinuedFractions.PeriodicMatrix
public import PaperLib.Dynamics.Circle.ConvergentError

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Exact Binet Formulas, Logarithmic Asymptotics, and Quadratic Irrationality

Develops exact Binet formulas, logarithmic `O(1)` asymptotic bounds, and Euler's quadratic
irrationality theorem for eventually periodic positive regular continued fractions:

1. **Exact Binet formulas**: `binetMainCoeff`, `binetConjCoeff`, `binetErrCoeff`, strict
   positivity (`binetMainCoeff_pos`, `binetErrCoeff_pos`), exact formulas for
   `cfDenSeq a (s + k * m + r)`, `|q_{s + k * m + r} α - p_{s + k * m + r}|`, `Real.distInt`,
   `Dynamics.convDen`, and `PaperLib.Dynamics.cfApproxDist`.
2. **Logarithmic growth bounds and Euler's quadratic irrationality theorem**: two-sided exponential
   bounds (`cfDenSeq_periodic_bounds`), `O(1)` logarithmic deviation
   `log_cfDenSeq_periodic_sub_mul_bound`, `log_convDen_periodic_sub_mul_bound`, asymptotic limits
   (`tendsto_cfDenSeq_periodic_div_pow`, `tendsto_cfApproxDist_periodic_mul_pow`), and quadratic
   equations over `ℤ` (`exists_quad_eq_zero_of_isEventuallyPeriodicFrom`,
   `exists_rat_add_rat_mul_sqrt_of_isEventuallyPeriodicFrom`).

## Main declarations

- `GenContFract.binetMainCoeff`, `GenContFract.binetConjCoeff`, `GenContFract.binetErrCoeff`
- `GenContFract.binetMainCoeff_pos`, `GenContFract.binetErrCoeff_pos`
- `GenContFract.cfDenSeq_periodic_eq`, `GenContFract.cfDenSeq_periodic_eq_of_even`
- `GenContFract.cfDenSeq_mul_sub_cfNumSeqInt_periodic_eq`,
  `GenContFract.abs_cfDenSeq_mul_sub_cfNumSeqInt_periodic_eq`
- `GenContFract.distInt_cfDenSeq_periodic_eq`, `GenContFract.distInt_cfDenSeq_periodic_eq_of_one_le`
- `GenContFract.convDen_periodic_eq`, `GenContFract.convDen_periodic_eq_of_even`,
  `GenContFract.cfApproxDist_periodic_eq`
- `GenContFract.log_cfDenSeq_periodic_sub_mul_bound`,
  `GenContFract.log_convDen_periodic_sub_mul_bound`
- `GenContFract.exists_quad_eq_zero_of_isEventuallyPeriodicFrom`,
  `GenContFract.exists_rat_add_rat_mul_sqrt_of_isEventuallyPeriodicFrom`
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace GenContFract

/-! ### 1. Exact Binet Formulas for Denominators and Approximation Errors -/

section BinetFormulas

/-- Dominant Binet coefficient `E r` in `q_{s + k * m + r} = E r * η ^ k + F r * ((-1)^m * η⁻¹)^k`.
-/
noncomputable def binetMainCoeff (a : ℕ → ℕ) (s m r : ℕ) : ℝ :=
  let M := periodMatrix a s m; let η := periodEigenvalue M
  let t := infEvalInt 0 (fun i ↦ a (s + i))
  let y := (((-1 : ℝ) ^ m * η⁻¹) - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
  let u₀ := continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ))
  let u₁ := continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) 1 0
  ((cfDenSeq a s : ℝ) + (cfDenSeqPred a s : ℝ) * t) * ((u₁ - y * u₀) / (t - y))

theorem binetMainCoeff_def (a : ℕ → ℕ) (s m r : ℕ) :
    binetMainCoeff a s m r =
      (let M := periodMatrix a s m; let η := periodEigenvalue M
       let t := infEvalInt 0 (fun i ↦ a (s + i))
       let y := (((-1 : ℝ) ^ m * η⁻¹) - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
       let u₀ := continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ))
       let u₁ := continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) 1 0
       ((cfDenSeq a s : ℝ) + (cfDenSeqPred a s : ℝ) * t) * ((u₁ - y * u₀) / (t - y))) := rfl

/-- Conjugate Binet coefficient `F r` in `q_{s + k * m + r} = E r * η ^ k + F r * ((-1)^m * η⁻¹)^k`.
-/
noncomputable def binetConjCoeff (a : ℕ → ℕ) (s m r : ℕ) : ℝ :=
  let M := periodMatrix a s m; let η := periodEigenvalue M
  let t := infEvalInt 0 (fun i ↦ a (s + i))
  let y := (((-1 : ℝ) ^ m * η⁻¹) - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
  let u₀ := continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ))
  let u₁ := continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) 1 0
  ((cfDenSeq a s : ℝ) + (cfDenSeqPred a s : ℝ) * y) * ((t * u₀ - u₁) / (t - y))

theorem binetConjCoeff_def (a : ℕ → ℕ) (s m r : ℕ) :
    binetConjCoeff a s m r =
      (let M := periodMatrix a s m; let η := periodEigenvalue M
       let t := infEvalInt 0 (fun i ↦ a (s + i))
       let y := (((-1 : ℝ) ^ m * η⁻¹) - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
       let u₀ := continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ))
       let u₁ := continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) 1 0
       ((cfDenSeq a s : ℝ) + (cfDenSeqPred a s : ℝ) * y) * ((t * u₀ - u₁) / (t - y))) := rfl

/-- Linear-form error Binet coefficient `G r` in
`|q_{s + k * m + r} α - p_{s + k * m + r}| = G r * η ^ (-k)`. -/
noncomputable def binetErrCoeff (a₀ : ℤ) (a : ℕ → ℕ) (s r : ℕ) : ℝ :=
  let t := infEvalInt 0 (fun i ↦ a (s + i))
  let u₀ := continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ))
  let u₁ := continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) 1 0
  |(cfDenSeqPred a s : ℝ) * infEvalInt a₀ a - (cfNumSeqIntPred a₀ a s : ℝ)| * |u₁ - u₀ * t|

theorem binetErrCoeff_def (a₀ : ℤ) (a : ℕ → ℕ) (s r : ℕ) :
    binetErrCoeff a₀ a s r =
      (let t := infEvalInt 0 (fun i ↦ a (s + i))
       let u₀ := continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ))
       let u₁ := continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) 1 0
       |(cfDenSeqPred a s : ℝ) * infEvalInt a₀ a - (cfNumSeqIntPred a₀ a s : ℝ)| *
         |u₁ - u₀ * t|) := rfl

private lemma remBlock_nonneg_and_pos {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n) (s r : ℕ) :
    1 ≤ continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) ∧
      0 ≤ continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) 1 0 := by
  have h1 : ∀ x ∈ (List.range r).map (fun i ↦ (a (s + 1 + i) : ℝ)), (1 : ℝ) ≤ x := by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact_mod_cast ha (s + 1 + i) (by omega)
  exact ⟨one_le_continuant h1, continuantMatrix_nonneg (fun x hx ↦ zero_le_one.trans (h1 x hx)) 1 0⟩

/-- Strict positivity `0 < binetMainCoeff a s m r` of the dominant Binet coefficient. -/
theorem binetMainCoeff_pos {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (r : ℕ) : 0 < binetMainCoeff a s m r := by
  rw [binetMainCoeff_def]; dsimp only
  have hqs : (1 : ℝ) ≤ cfDenSeq a s :=
    by exact_mod_cast one_le_cfDenSeq (a := a) (n := s) fun j hj _ ↦ ha j hj
  have hqp : (0 : ℝ) ≤ cfDenSeqPred a s := Nat.cast_nonneg _
  have ht : 0 < infEvalInt 0 (fun i ↦ a (s + i)) :=
    infEvalInt_zero_pos fun i hi ↦ ha (s + i) (by omega)
  have hy := periodMatrix_conjSlope_neg ha hper
  have hΔ := periodEigenBasis_gap_pos ha hper
  obtain ⟨hu0, hu1⟩ := remBlock_nonneg_and_pos ha s r
  exact mul_pos (by nlinarith) (div_pos (by nlinarith) hΔ)

/-- Strict positivity `0 < binetErrCoeff a₀ a s r` of the error Binet coefficient. -/
theorem binetErrCoeff_pos (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n) (s r : ℕ) :
    0 < binetErrCoeff a₀ a s r := by
  rw [binetErrCoeff_def]; dsimp only
  set α := infEvalInt a₀ a; set b : ℕ → ℕ := fun i ↦ a (s + i)
  have hb : ∀ i, 1 ≤ i → 1 ≤ b i := fun i hi ↦ ha (s + i) (by omega)
  set t := infEvalInt 0 b
  have hf1 : (cfDenSeqPred a s : ℝ) * α - (cfNumSeqIntPred a₀ a s : ℝ) ≠ 0 := by
    cases s with
    | zero => simp
    | succ s' =>
      rw [cfDenSeqPred_succ, cfNumSeqIntPred_succ]
      have hq_pos : (0 : ℝ) < cfDenSeq a s' :=
        by exact_mod_cast one_le_cfDenSeq (a := a) (n := s') fun j hj _ ↦ ha j hj
      intro heq
      exact irrational_infEvalInt a₀ ha ⟨(cfNumSeqInt a₀ a s' : ℚ) / cfDenSeq a s',
        by push_cast; rw [div_eq_iff hq_pos.ne']; linarith⟩
  have hf2 : continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) 1 0 -
      continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) * t ≠ 0 := by
    have hL_eq : (List.range r).map (fun i ↦ (a (s + 1 + i) : ℝ)) =
        (List.range r).map (fun i ↦ (b (i + 1) : ℝ)) := by
      refine List.map_congr_left fun i _ ↦ ?_; dsimp only [b]; rw [Nat.add_assoc, Nat.add_comm 1 i]
    obtain ⟨h00, _, h10, _⟩ := continuantMatrix_shift_entries b r
    rw [← hL_eq] at h00 h10
    rw [← continuantMatrix_zero_zero ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)), h00, h10]
    have hqb_pos : (0 : ℝ) < cfDenSeq b r :=
      by exact_mod_cast one_le_cfDenSeq (a := b) (n := r) fun j hj _ ↦ hb j hj
    intro heq
    exact irrational_infEvalInt 0 hb ⟨(cfNumSeqInt 0 b r : ℚ) / cfDenSeq b r,
      by push_cast; rw [div_eq_iff hqb_pos.ne']; linarith⟩
  exact mul_pos (abs_pos.mpr hf1) (abs_pos.mpr hf2)

/-- **Exact Binet formula for continuant denominators of eventually periodic continued fractions**:
`q_{s + k * m + r} = E r * η ^ k + F r * ((-1)^m * η⁻¹) ^ k` for all `k, r : ℕ`. -/
theorem cfDenSeq_periodic_eq {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (k r : ℕ) :
    (cfDenSeq a (s + k * m + r) : ℝ) =
      binetMainCoeff a s m r * periodEigenvalue (periodMatrix a s m) ^ k +
        binetConjCoeff a s m r *
          ((-1 : ℝ) ^ m * (periodEigenvalue (periodMatrix a s m))⁻¹) ^ k := by
  set M := periodMatrix a s m; set η := periodEigenvalue M; set η₂ : ℝ := (-1 : ℝ) ^ m * η⁻¹
  set A := continuantMatrix ((List.range s).map fun i ↦ (a (i + 1) : ℝ))
  set B := continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ))
  set P := periodEigenBasis a s m; set Pinv := periodEigenBasisInv a s m
  have hden_eq : (cfDenSeq a (s + k * m + r) : ℝ) =
      (A * P * Matrix.diagonal ![η ^ k, η₂ ^ k] * (Pinv * B)) 0 0 := by
    rw [cfDenSeq_natCast_eq_continuant (R := ℝ), ← continuantMatrix_zero_zero,
      continuantMatrix_periodic_split hper k r, periodMatrix_pow_eq_diagonal ha hper k]
    simp only [A, B, M, η, η₂, P, Pinv, Matrix.mul_assoc]
  rw [hden_eq, binetMainCoeff_def, binetConjCoeff_def]; dsimp only
  obtain ⟨hA00, hA01, _, _⟩ := continuantMatrix_shift_entries a s
  have hB00 : (continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ))) 0 0 =
      continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) := continuantMatrix_zero_zero _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
  dsimp only [A, B, P, Pinv]
  simp only [periodEigenBasis_def, periodEigenBasisInv_def, Matrix.of_apply]
  rw [hA00, hA01, hB00]; ring

/-- **Even-period Binet formula for continuant denominators**: when `m` is even,
`q_{s + k * m + r} = E r * η ^ k + F r * η ^ (-k)` for all `k, r : ℕ`. -/
theorem cfDenSeq_periodic_eq_of_even {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (heven : Even m) (k r : ℕ) :
    (cfDenSeq a (s + k * m + r) : ℝ) =
      binetMainCoeff a s m r * periodEigenvalue (periodMatrix a s m) ^ k +
        binetConjCoeff a s m r * periodEigenvalue (periodMatrix a s m) ^ (-(k : ℤ)) := by
  simpa [heven.neg_one_pow, _root_.zpow_neg] using cfDenSeq_periodic_eq ha hper k r

private lemma prefix_err_tail_relation (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n) (s : ℕ) :
    ((cfDenSeq a s : ℝ) * infEvalInt a₀ a - (cfNumSeqInt a₀ a s : ℝ)) =
      -infEvalInt 0 (fun i ↦ a (s + i)) *
        ((cfDenSeqPred a s : ℝ) * infEvalInt a₀ a - (cfNumSeqIntPred a₀ a s : ℝ)) := by
  cases s with
  | zero => simp [infEvalInt_eq_add a₀ ha]
  | succ s' =>
    rw [cfDenSeqPred_succ, cfNumSeqIntPred_succ]
    set α := infEvalInt a₀ a; set t := infEvalInt 0 (fun i ↦ a (s' + 1 + i))
    have hmob := infEvalInt_eq_mobius_tail a₀ ha (n := s' + 1) (by omega)
    rw [Nat.add_sub_cancel] at hmob
    have hq_pos : (0 : ℝ) < cfDenSeq a (s' + 1) :=
      by exact_mod_cast one_le_cfDenSeq (a := a) (n := s' + 1) fun j hj _ ↦ ha j hj
    have ht_pos : 0 < t := infEvalInt_zero_pos fun i hi ↦ ha (s' + 1 + i) (by omega)
    have hden_pos : 0 < (cfDenSeq a (s' + 1) : ℝ) + t * (cfDenSeq a s' : ℝ) := by positivity
    have hcross : α * ((cfDenSeq a (s' + 1) : ℝ) + t * (cfDenSeq a s' : ℝ)) =
        (cfNumSeqInt a₀ a (s' + 1) : ℝ) + t * (cfNumSeqInt a₀ a s' : ℝ) := by
      have hm := congrArg (· * ((cfDenSeq a (s' + 1) : ℝ) + t * (cfDenSeq a s' : ℝ))) hmob
      rwa [div_mul_cancel₀ _ hden_pos.ne'] at hm
    linear_combination hcross

/-- **Exact signed linear-form error identity** for eventually periodic continued fractions. -/
theorem cfDenSeq_mul_sub_cfNumSeqInt_periodic_eq (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n) {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (k r : ℕ) :
    (cfDenSeq a (s + k * m + r) : ℝ) * infEvalInt a₀ a -
        (cfNumSeqInt a₀ a (s + k * m + r) : ℝ) =
      ((cfDenSeqPred a s : ℝ) * infEvalInt a₀ a - (cfNumSeqIntPred a₀ a s : ℝ)) *
        (continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) 1 0 -
          continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) *
            infEvalInt 0 (fun i ↦ a (s + i))) *
        ((-1 : ℝ) ^ m * (periodEigenvalue (periodMatrix a s m))⁻¹) ^ k := by
  set α := infEvalInt a₀ a; set t := infEvalInt 0 (fun i ↦ a (s + i))
  set M := periodMatrix a s m; set η₂ : ℝ := (-1 : ℝ) ^ m * (periodEigenvalue M)⁻¹
  set Nn := simpStepMatrix (a₀ : ℝ) *
    continuantMatrix ((List.range (s + k * m + r)).map fun i ↦ (a (i + 1) : ℝ))
  set Ns := simpStepMatrix (a₀ : ℝ) *
    continuantMatrix ((List.range s).map fun i ↦ (a (i + 1) : ℝ))
  set B := continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ))
  have hNn := simpStepMatrix_mul_continuantMatrix_prefix a₀ a (s + k * m + r)
  have hNs := simpStepMatrix_mul_continuantMatrix_prefix a₀ a s
  have hlin : (cfDenSeq a (s + k * m + r) : ℝ) * α - (cfNumSeqInt a₀ a (s + k * m + r) : ℝ) =
      (![-1, α] ᵥ* Nn) 0 := by
    dsimp only [Nn]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hNn.1, hNn.2.2.1]; ring
  have hNn_split : Nn = Ns * (M.map (Int.cast : ℤ → ℝ)) ^ k * B := by
    dsimp [Nn, Ns, M, B]; rw [continuantMatrix_periodic_split hper k r]
    simp only [Matrix.mul_assoc]
  have hrow_s : ![-1, α] ᵥ* Ns =
      ((cfDenSeqPred a s : ℝ) * α - (cfNumSeqIntPred a₀ a s : ℝ)) • ![-t, 1] := by
    have hrel := prefix_err_tail_relation a₀ ha s
    ext j; fin_cases j
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      change -1 * (simpStepMatrix (a₀ : ℝ) *
        continuantMatrix ((List.range s).map fun i ↦ (a (i + 1) : ℝ))) 0 0 +
        α * (simpStepMatrix (a₀ : ℝ) *
          continuantMatrix ((List.range s).map fun i ↦ (a (i + 1) : ℝ))) 1 0 =
        ((cfDenSeqPred a s : ℝ) * α - (cfNumSeqIntPred a₀ a s : ℝ)) * -t
      rw [hNs.1, hNs.2.2.1]; linear_combination hrel
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      change -1 * (simpStepMatrix (a₀ : ℝ) *
        continuantMatrix ((List.range s).map fun i ↦ (a (i + 1) : ℝ))) 0 1 +
        α * (simpStepMatrix (a₀ : ℝ) *
          continuantMatrix ((List.range s).map fun i ↦ (a (i + 1) : ℝ))) 1 1 =
        ((cfDenSeqPred a s : ℝ) * α - (cfNumSeqIntPred a₀ a s : ℝ)) * 1
      rw [hNs.2.1, hNs.2.2.2]; ring
  have hvec_pow : ∀ j : ℕ, ![-t, 1] ᵥ* (M.map (Int.cast : ℤ → ℝ)) ^ j = η₂ ^ j • ![-t, 1] := by
    have h1 : ![-t, 1] ᵥ* M.map (Int.cast : ℤ → ℝ) = η₂ • ![-t, 1] :=
      vecMul_periodMatrix_left ha hper
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', ← Matrix.vecMul_vecMul, h1, Matrix.smul_vecMul, ih, smul_smul, ← pow_succ']
  rw [hlin, hNn_split]
  calc ((![-1, α] ᵥ* (Ns * (M.map (Int.cast : ℤ → ℝ)) ^ k * B)) 0)
      = (((((![-1, α] ᵥ* Ns) ᵥ* (M.map (Int.cast : ℤ → ℝ)) ^ k) ᵥ* B)) 0) := by
        simp only [Matrix.vecMul_vecMul]
    _ = (((((cfDenSeqPred a s : ℝ) * α - (cfNumSeqIntPred a₀ a s : ℝ)) •
          (![-t, 1] ᵥ* (M.map (Int.cast : ℤ → ℝ)) ^ k)) ᵥ* B) 0) := by
        rw [hrow_s, Matrix.smul_vecMul]
    _ = ((((cfDenSeqPred a s : ℝ) * α - (cfNumSeqIntPred a₀ a s : ℝ)) * η₂ ^ k) •
          (![-t, 1] ᵥ* B)) 0 := by
        rw [hvec_pow k, smul_smul, Matrix.smul_vecMul]
    _ = ((cfDenSeqPred a s : ℝ) * α - (cfNumSeqIntPred a₀ a s : ℝ)) *
          (B 1 0 - continuant ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) * t) * η₂ ^ k := by
        rw [← continuantMatrix_zero_zero ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ))]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- **Exact exponential decay formula for `|q_{s + k * m + r} α - p_{s + k * m + r}|`**. -/
theorem abs_cfDenSeq_mul_sub_cfNumSeqInt_periodic_eq (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n) {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (k r : ℕ) :
    |(cfDenSeq a (s + k * m + r) : ℝ) * infEvalInt a₀ a -
        (cfNumSeqInt a₀ a (s + k * m + r) : ℝ)| =
      binetErrCoeff a₀ a s r * periodEigenvalue (periodMatrix a s m) ^ (-(k : ℤ)) := by
  have hη_pos : 0 < periodEigenvalue (periodMatrix a s m) :=
    zero_lt_one.trans (one_lt_periodEigenvalue ha s hper.1)
  simpa [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hη_pos), _root_.zpow_neg, binetErrCoeff_def]
    using congrArg abs (cfDenSeq_mul_sub_cfNumSeqInt_periodic_eq a₀ ha hper k r)

/-- Bridge between nearest-integer distance `Real.distInt (qₙ α)` and `|qₙ α - pₙ|`. -/
theorem distInt_cfDenSeq_mul_infEvalInt_eq (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {n : ℕ} (hq : 2 ≤ cfDenSeq a (n + 1)) :
    Real.distInt ((cfDenSeq a n : ℝ) * infEvalInt a₀ a) =
      |(cfDenSeq a n : ℝ) * infEvalInt a₀ a - (cfNumSeqInt a₀ a n : ℝ)| := by
  have hqn_pos : (0 : ℝ) < cfDenSeq a n :=
    by exact_mod_cast one_le_cfDenSeq (a := a) (n := n) fun j hj _ ↦ ha j hj
  have hqn1_pos : (0 : ℝ) < cfDenSeq a (n + 1) :=
    by exact_mod_cast one_le_cfDenSeq (a := a) (n := n + 1) fun j hj _ ↦ ha j hj
  have herr : |(cfDenSeq a n : ℝ) * infEvalInt a₀ a - (cfNumSeqInt a₀ a n : ℝ)| <
      1 / (cfDenSeq a (n + 1) : ℝ) := by
    have hlt := abs_infEvalInt_sub_finEvalInt_lt a₀ ha n
    rw [finEvalInt_eq_div a₀ fun j hj _ ↦ ha j hj] at hlt
    have hmul : (cfDenSeq a n : ℝ) * |infEvalInt a₀ a - (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n| <
        (cfDenSeq a n : ℝ) * (1 / ((cfDenSeq a n : ℝ) * cfDenSeq a (n + 1))) :=
      mul_lt_mul_of_pos_left hlt hqn_pos
    have hleft : (cfDenSeq a n : ℝ) * |infEvalInt a₀ a - (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n| =
        |(cfDenSeq a n : ℝ) * infEvalInt a₀ a - (cfNumSeqInt a₀ a n : ℝ)| :=
      calc (cfDenSeq a n : ℝ) * |infEvalInt a₀ a - (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n|
          = |(cfDenSeq a n : ℝ)| * |infEvalInt a₀ a - (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n| := by
              rw [abs_of_pos hqn_pos]
        _ = |(cfDenSeq a n : ℝ) * (infEvalInt a₀ a - (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n)| :=
              (abs_mul _ _).symm
        _ = |(cfDenSeq a n : ℝ) * infEvalInt a₀ a - (cfNumSeqInt a₀ a n : ℝ)| := by
              rw [mul_sub, mul_div_cancel₀ _ hqn_pos.ne']
    have hright : (cfDenSeq a n : ℝ) * (1 / ((cfDenSeq a n : ℝ) * cfDenSeq a (n + 1))) =
        1 / (cfDenSeq a (n + 1) : ℝ) := by field_simp [hqn_pos.ne', hqn1_pos.ne']
    linarith
  exact PaperLib.Real.distInt_eq_abs_sub_int_of_le_half
    (herr.le.trans (one_div_le_one_div_of_le two_pos (by exact_mod_cast hq)))

/-- Exact exponential decay of `Real.distInt (q_{s + k * m + r} α)` whenever `1 ≤ s + k * m + r`.
-/
theorem distInt_cfDenSeq_periodic_eq (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) {k r : ℕ} (hpos : 1 ≤ s + k * m + r) :
    Real.distInt ((cfDenSeq a (s + k * m + r) : ℝ) * infEvalInt a₀ a) =
      binetErrCoeff a₀ a s r * periodEigenvalue (periodMatrix a s m) ^ (-(k : ℤ)) := by
  have hq : 2 ≤ cfDenSeq a (s + k * m + r + 1) := by
    have hlin := le_cfDenSeq (a := a) (n := s + k * m + r + 1) fun j hj _ ↦ ha j hj; omega
  rw [distInt_cfDenSeq_mul_infEvalInt_eq a₀ ha hq,
    abs_cfDenSeq_mul_sub_cfNumSeqInt_periodic_eq a₀ ha hper k r]

/-- Exact exponential decay of `Real.distInt (q_{s + k * m + r} α)` for `k ≥ 1`. -/
theorem distInt_cfDenSeq_periodic_eq_of_one_le (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Real.distInt ((cfDenSeq a (s + k * m + r) : ℝ) * infEvalInt a₀ a) =
      binetErrCoeff a₀ a s r * periodEigenvalue (periodMatrix a s m) ^ (-(k : ℤ)) :=
  distInt_cfDenSeq_periodic_eq a₀ ha hper (by nlinarith [hper.1])

/-- When `2 ≤ a 1`, `Real.distInt (q_{s + k * m + r} α) = G r * η ^ (-k)` for all `k, r`. -/
theorem distInt_cfDenSeq_periodic_eq_of_two_le_first (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n) (ha1 : 2 ≤ a 1) {s m : ℕ}
    (hper : IsEventuallyPeriodicFrom a s m) (k r : ℕ) :
    Real.distInt ((cfDenSeq a (s + k * m + r) : ℝ) * infEvalInt a₀ a) =
      binetErrCoeff a₀ a s r * periodEigenvalue (periodMatrix a s m) ^ (-(k : ℤ)) := by
  have hq : 2 ≤ cfDenSeq a (s + k * m + r + 1) := by
    have hmono := cfDenSeq_mono (a := a) (n := s + k * m + r + 1) (m := 1)
      (fun j hj _ ↦ ha j hj) (by omega)
    rw [cfDenSeq_one] at hmono; omega
  rw [distInt_cfDenSeq_mul_infEvalInt_eq a₀ ha hq,
    abs_cfDenSeq_mul_sub_cfNumSeqInt_periodic_eq a₀ ha hper k r]

/-- Bridge identifying `Dynamics.convDen (infEvalInt a₀ a) n` with `cfDenSeq a n`. -/
@[simp] theorem convDen_infEvalInt (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n) (n : ℕ) :
    Dynamics.convDen (infEvalInt a₀ a) n = cfDenSeq a n := by
  rw [Dynamics.convDen_def, cfDenSeq_def]; refine cfDen_congr fun j _ ↦ ?_
  rw [Dynamics.cfPartQuotNat_succ, infEvalInt_eq_add a₀ ha, Int.fract_intCast_add,
    Int.fract_eq_self.mpr ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩,
    ← cfDigit_succ, cfDigit_infEvalInt_zero ha (by omega)]

/-- Bridge identifying `PaperLib.Dynamics.convNum (infEvalInt a₀ a) n` with
`cfNumSeqInt a₀ a n`. -/
@[simp] theorem convNum_infEvalInt (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n) (n : ℕ) :
    PaperLib.Dynamics.convNum (infEvalInt a₀ a) n = cfNumSeqInt a₀ a n := by
  have hpart0 : Dynamics.cfPartQuot (infEvalInt a₀ a) 0 = a₀ := by
    rw [Dynamics.cfPartQuot_zero, infEvalInt_eq_add a₀ ha, Int.floor_intCast_add,
      Int.floor_eq_zero_iff.mpr ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩, add_zero]
  have hpart_succ : ∀ j : ℕ, Dynamics.cfPartQuot (infEvalInt a₀ a) (j + 1) = (a (j + 1) : ℤ) :=
    fun j ↦ by
      rw [Dynamics.cfPartQuot_succ, infEvalInt_eq_add a₀ ha, Int.fract_intCast_add,
        Int.fract_eq_self.mpr ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩,
        ← cfDigit_succ_cast_int ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩ j,
        cfDigit_infEvalInt_zero ha (by omega)]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [hpart0]
    · simp [hpart0, hpart_succ 0, mul_comm]
    · rw [PaperLib.Dynamics.convNum_add_two, cfNumSeqInt_add_two, hpart_succ (k + 1),
        ih (k + 1) (by omega), ih k (by omega)]

/-- Bridge identifying `PaperLib.Dynamics.cfApproxDist (infEvalInt a₀ a) n` with
`|qₙ α - pₙ|`. -/
@[simp] theorem cfApproxDist_infEvalInt (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n) (n : ℕ) :
    PaperLib.Dynamics.cfApproxDist (infEvalInt a₀ a) n =
      |(cfDenSeq a n : ℝ) * infEvalInt a₀ a - (cfNumSeqInt a₀ a n : ℝ)| := by
  rw [PaperLib.Dynamics.cfApproxDist_def, convDen_infEvalInt a₀ ha n, convNum_infEvalInt a₀ ha n]

/-- **Binet formula for `Dynamics.convDen`** along an eventually periodic continued fraction. -/
theorem convDen_periodic_eq (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (k r : ℕ) :
    (Dynamics.convDen (infEvalInt a₀ a) (s + k * m + r) : ℝ) =
      binetMainCoeff a s m r * periodEigenvalue (periodMatrix a s m) ^ k +
        binetConjCoeff a s m r *
          ((-1 : ℝ) ^ m * (periodEigenvalue (periodMatrix a s m))⁻¹) ^ k := by
  rw [convDen_infEvalInt a₀ ha]; exact cfDenSeq_periodic_eq ha hper k r

/-- **Even-period Binet formula for `Dynamics.convDen`**. -/
theorem convDen_periodic_eq_of_even (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (heven : Even m) (k r : ℕ) :
    (Dynamics.convDen (infEvalInt a₀ a) (s + k * m + r) : ℝ) =
      binetMainCoeff a s m r * periodEigenvalue (periodMatrix a s m) ^ k +
        binetConjCoeff a s m r * periodEigenvalue (periodMatrix a s m) ^ (-(k : ℤ)) := by
  rw [convDen_infEvalInt a₀ ha]; exact cfDenSeq_periodic_eq_of_even ha hper heven k r

/-- **Exact exponential decay of `PaperLib.Dynamics.cfApproxDist`**. -/
theorem cfApproxDist_periodic_eq (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (k r : ℕ) :
    PaperLib.Dynamics.cfApproxDist (infEvalInt a₀ a) (s + k * m + r) =
      binetErrCoeff a₀ a s r * periodEigenvalue (periodMatrix a s m) ^ (-(k : ℤ)) := by
  rw [cfApproxDist_infEvalInt a₀ ha]
  exact abs_cfDenSeq_mul_sub_cfNumSeqInt_periodic_eq a₀ ha hper k r

end BinetFormulas

/-! ### 2. Logarithmic Asymptotics and Quadratic Irrationality -/

section AsymptoticsAndQuadratic

/-- Explicit two-sided multiplicative bounds `c₁ * η ^ k ≤ q_{s + k * m + r} ≤ c₂ * η ^ k`. -/
theorem cfDenSeq_periodic_bounds {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (r : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k : ℕ,
      c₁ * periodEigenvalue (periodMatrix a s m) ^ k ≤ (cfDenSeq a (s + k * m + r) : ℝ) ∧
        (cfDenSeq a (s + k * m + r) : ℝ) ≤
          c₂ * periodEigenvalue (periodMatrix a s m) ^ k := by
  set M := periodMatrix a s m; set η := periodEigenvalue M; set η₂ : ℝ := (-1 : ℝ) ^ m * η⁻¹
  set t := infEvalInt 0 (fun i ↦ a (s + i)); set y : ℝ := (η₂ - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
  have hη1 : 1 < η := one_lt_periodEigenvalue ha s hper.1
  have hη_pos : 0 < η := zero_lt_one.trans hη1
  have ht_pos : 0 < t := infEvalInt_zero_pos fun i hi ↦ ha (s + i) (by omega)
  have hΔ : 0 < t - y := periodEigenBasis_gap_pos ha hper
  obtain ⟨_, h01, _, _, h11_lt_00⟩ := one_le_periodMatrix_entries ha s hper.1
  have h01_pos : (0 : ℝ) < M 0 1 := by exact_mod_cast h01
  obtain ⟨hη₂_tr, _, _⟩ := periodMatrix_eigen_relations ha s hper.1
  have hη_eq : η = (M 0 0 : ℝ) + (M 0 1 : ℝ) * t := periodEigenvalue_eq_add_mul_tail ha hper
  have htr_mat : (M.trace : ℝ) = (M 0 0 : ℝ) + (M 1 1 : ℝ) := by
    rw [Matrix.trace_fin_two]; push_cast; ring
  have hy_mul : (M 0 1 : ℝ) * y = η₂ - (M 0 0 : ℝ) := by dsimp [y]; field_simp [h01_pos.ne']
  have hltR : (M 1 1 : ℝ) < (M 0 0 : ℝ) := by exact_mod_cast h11_lt_00
  have hneg_y_gt_t : t < -y := by
    have hmul : 0 < (M 0 1 : ℝ) * (-y - t) := by
      calc (M 0 1 : ℝ) * (-y - t) = -((M 0 1 : ℝ) * y) - (M 0 1 : ℝ) * t := by ring
        _ = (M 0 0 : ℝ) - (M 1 1 : ℝ) := by linarith
        _ > 0 := sub_pos.mpr hltR
    linarith [pos_of_mul_pos_right hmul h01_pos.le]
  set c₁ : ℝ := (-y - t) / (t - y)
  have hc₁ : 0 < c₁ := div_pos (by linarith) hΔ
  set c₂ : ℝ := binetMainCoeff a s m r + |binetConjCoeff a s m r|
  have hc₂ : 0 < c₂ := add_pos_of_pos_of_nonneg (binetMainCoeff_pos ha hper r) (abs_nonneg _)
  have hη₂_pow_le : ∀ k : ℕ, |η₂ ^ k| ≤ η ^ k := fun k ↦ by
    rw [abs_pow, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (inv_pos.mpr hη_pos)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le)
      ((inv_lt_one_of_one_lt₀ hη1).le.trans hη1.le) k
  refine ⟨c₁, c₂, hc₁, hc₂, fun k ↦ ⟨?_, ?_⟩⟩
  · have hmono : (cfDenSeq a (s + k * m) : ℝ) ≤ (cfDenSeq a (s + k * m + r) : ℝ) :=
      Nat.cast_le.mpr (cfDenSeq_mono (fun j hj _ ↦ ha j hj) (by omega))
    have hbin0 := cfDenSeq_periodic_eq ha hper k 0; rw [add_zero] at hbin0
    have hE0 : binetMainCoeff a s m 0 = ((cfDenSeq a s : ℝ) + (cfDenSeqPred a s : ℝ) * t) *
        (-y / (t - y)) := by rw [binetMainCoeff_def]; simp [M, η, η₂, t, y]
    have hF0 : binetConjCoeff a s m 0 = ((cfDenSeq a s : ℝ) + (cfDenSeqPred a s : ℝ) * y) *
        (t / (t - y)) := by rw [binetConjCoeff_def]; simp [M, η, η₂, t, y]
    have hqs : (1 : ℝ) ≤ cfDenSeq a s :=
      by exact_mod_cast one_le_cfDenSeq (a := a) (n := s) fun j hj _ ↦ ha j hj
    have hqs_nonneg : (0 : ℝ) ≤ cfDenSeq a s := Nat.cast_nonneg _
    have hqp : (0 : ℝ) ≤ cfDenSeqPred a s := Nat.cast_nonneg _
    have hsub_nonneg : 0 ≤ -y - t := by linarith
    have hneg_y_nonneg : 0 ≤ -y := by linarith
    have hcomb : ((cfDenSeq a s : ℝ) * (-y) + (cfDenSeqPred a s : ℝ) * t * (-y)) * η ^ k +
        ((cfDenSeq a s : ℝ) * t + (cfDenSeqPred a s : ℝ) * y * t) * η₂ ^ k ≥ (-y - t) * η ^ k := by
      have h1 : (cfDenSeq a s : ℝ) * (-y) * η ^ k + (cfDenSeq a s : ℝ) * t * η₂ ^ k ≥
          (cfDenSeq a s : ℝ) * (-y - t) * η ^ k := by
        linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hη₂_pow_le k)).1
          (mul_nonneg hqs_nonneg ht_pos.le)]
      have h2 : (cfDenSeq a s : ℝ) * (-y - t) * η ^ k ≥ (-y - t) * η ^ k := by
        simpa using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hqs hsub_nonneg) (pow_nonneg hη_pos.le k)
      have h3 : (cfDenSeqPred a s : ℝ) * t * (-y) * η ^ k +
          (cfDenSeqPred a s : ℝ) * y * t * η₂ ^ k =
          (cfDenSeqPred a s : ℝ) * t * (-y) * (η ^ k - η₂ ^ k) := by ring
      have h4 : 0 ≤ (cfDenSeqPred a s : ℝ) * t * (-y) * (η ^ k - η₂ ^ k) :=
        mul_nonneg (mul_nonneg (mul_nonneg hqp ht_pos.le) hneg_y_nonneg)
          (by linarith [(abs_le.mp (hη₂_pow_le k)).2])
      linarith
    have hlow0 : c₁ * η ^ k ≤ (cfDenSeq a (s + k * m) : ℝ) := by
      rw [hbin0, hE0, hF0]; change ((-y - t) / (t - y)) * η ^ k ≤ _
      have hdiv_eq : ((cfDenSeq a s : ℝ) + (cfDenSeqPred a s : ℝ) * t) * (-y / (t - y)) * η ^ k +
          ((cfDenSeq a s : ℝ) + (cfDenSeqPred a s : ℝ) * y) * (t / (t - y)) * η₂ ^ k =
          (((cfDenSeq a s : ℝ) * (-y) + (cfDenSeqPred a s : ℝ) * t * (-y)) * η ^ k +
            ((cfDenSeq a s : ℝ) * t + (cfDenSeqPred a s : ℝ) * y * t) * η₂ ^ k) / (t - y) := by
        ring
      rw [hdiv_eq, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hcomb hΔ.le
    exact hlow0.trans hmono
  · rw [cfDenSeq_periodic_eq ha hper k r]
    have hterm2 : binetConjCoeff a s m r * η₂ ^ k ≤ |binetConjCoeff a s m r| * η ^ k :=
      (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hη₂_pow_le k) (abs_nonneg _))
    change binetMainCoeff a s m r * η ^ k + binetConjCoeff a s m r * η₂ ^ k ≤
      (binetMainCoeff a s m r + |binetConjCoeff a s m r|) * η ^ k; linarith

/-- **Logarithmic `O(1)` asymptotic bound** for `q_{s + k * m + r}`. -/
theorem log_cfDenSeq_periodic_add_sub_mul_bound {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (r : ℕ) :
    ∃ C : ℝ, ∀ k : ℕ, |Real.log (cfDenSeq a (s + k * m + r) : ℝ) -
        (k : ℝ) * Real.log (periodEigenvalue (periodMatrix a s m))| ≤ C := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := cfDenSeq_periodic_bounds ha hper r
  set η := periodEigenvalue (periodMatrix a s m)
  have hη_pos : 0 < η := zero_lt_one.trans (one_lt_periodEigenvalue ha s hper.1)
  refine ⟨max |Real.log c₁| |Real.log c₂|, fun k ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd k; have hηk_pos : 0 < η ^ k := pow_pos hη_pos k
  have hqk_pos : (0 : ℝ) < cfDenSeq a (s + k * m + r) :=
    by exact_mod_cast one_le_cfDenSeq (a := a) (n := s + k * m + r) fun j hj _ ↦ ha j hj
  have hlog_lo :
      Real.log c₁ ≤ Real.log (cfDenSeq a (s + k * m + r) : ℝ) - (k : ℝ) * Real.log η := by
    have h := Real.log_le_log (mul_pos hc₁ hηk_pos) hlo
    rw [Real.log_mul hc₁.ne' hηk_pos.ne', Real.log_pow] at h; linarith
  have hlog_hi :
      Real.log (cfDenSeq a (s + k * m + r) : ℝ) - (k : ℝ) * Real.log η ≤ Real.log c₂ := by
    have h := Real.log_le_log hqk_pos hhi
    rw [Real.log_mul hc₂.ne' hηk_pos.ne', Real.log_pow] at h; linarith
  exact abs_le.mpr
    ⟨(neg_le_neg (le_max_left |Real.log c₁| |Real.log c₂|)).trans
        ((neg_abs_le (Real.log c₁)).trans hlog_lo),
      hlog_hi.trans ((le_abs_self (Real.log c₂)).trans (le_max_right |Real.log c₁| |Real.log c₂|))⟩

/-- **Logarithmic `O(1)` asymptotic bound** for `q_{s + k * m}`. -/
theorem log_cfDenSeq_periodic_sub_mul_bound {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    ∃ C : ℝ, ∀ k : ℕ, |Real.log (cfDenSeq a (s + k * m) : ℝ) -
        (k : ℝ) * Real.log (periodEigenvalue (periodMatrix a s m))| ≤ C := by
  simpa using log_cfDenSeq_periodic_add_sub_mul_bound ha hper 0

/-- **Logarithmic `O(1)` asymptotic bound for `Dynamics.convDen`**. -/
theorem log_convDen_periodic_sub_mul_bound (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    ∃ C : ℝ, ∀ k : ℕ, |Real.log (Dynamics.convDen (infEvalInt a₀ a) (s + k * m) : ℝ) -
        (k : ℝ) * Real.log (periodEigenvalue (periodMatrix a s m))| ≤ C := by
  simpa [convDen_infEvalInt a₀ ha] using log_cfDenSeq_periodic_sub_mul_bound ha hper

/-- Limit `q_{s + k * m + r} / η ^ k → binetMainCoeff a s m r` as `k → ∞`. -/
theorem tendsto_cfDenSeq_periodic_div_pow {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (r : ℕ) :
    Tendsto (fun k : ℕ ↦
        (cfDenSeq a (s + k * m + r) : ℝ) / periodEigenvalue (periodMatrix a s m) ^ k)
      atTop (𝓝 (binetMainCoeff a s m r)) := by
  set η := periodEigenvalue (periodMatrix a s m)
  have hη1 : 1 < η := one_lt_periodEigenvalue ha s hper.1
  have hη_pos : 0 < η := zero_lt_one.trans hη1
  have heq : (fun k : ℕ ↦ (cfDenSeq a (s + k * m + r) : ℝ) / η ^ k) =
      fun k : ℕ ↦ binetMainCoeff a s m r +
        binetConjCoeff a s m r * (((-1 : ℝ) ^ m * η⁻¹) / η) ^ k := by
    ext k; dsimp only [η]; rw [cfDenSeq_periodic_eq ha hper k r]
    have hηk : periodEigenvalue (periodMatrix a s m) ^ k ≠ 0 := (pow_pos hη_pos k).ne'
    rw [div_pow]; field_simp [hηk]
  rw [heq]
  have hnorm : ‖((-1 : ℝ) ^ m * η⁻¹) / η‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (inv_pos.mpr hη_pos), abs_of_pos hη_pos, div_lt_one hη_pos]
    exact (inv_lt_one_of_one_lt₀ hη1).trans hη1
  simpa using tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm))

/-- Limit `cfApproxDist α (s + k * m + r) * η ^ k → binetErrCoeff a₀ a s r` as `k → ∞`. -/
theorem tendsto_cfApproxDist_periodic_mul_pow (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (r : ℕ) :
    Tendsto (fun k : ℕ ↦ PaperLib.Dynamics.cfApproxDist (infEvalInt a₀ a) (s + k * m + r) *
        periodEigenvalue (periodMatrix a s m) ^ k)
      atTop (𝓝 (binetErrCoeff a₀ a s r)) := by
  have hη_pos : 0 < periodEigenvalue (periodMatrix a s m) :=
    zero_lt_one.trans (one_lt_periodEigenvalue ha s hper.1)
  have heq : (fun k : ℕ ↦ PaperLib.Dynamics.cfApproxDist (infEvalInt a₀ a) (s + k * m + r) *
        periodEigenvalue (periodMatrix a s m) ^ k) = fun _ : ℕ ↦ binetErrCoeff a₀ a s r := by
    ext k; rw [cfApproxDist_periodic_eq a₀ ha hper k r, mul_assoc, _root_.zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_pos hη_pos k).ne', mul_one]
  rw [heq]; exact tendsto_const_nhds

/-- **Euler's quadratic irrationality theorem**: every eventually periodic positive continued
fraction satisfies a nonzero integer quadratic equation with discriminant `charDisc M`. -/
theorem exists_quad_eq_zero_of_isEventuallyPeriodicFrom (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n) {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    ∃ A B C : ℤ, A ≠ 0 ∧ B ^ 2 - 4 * A * C = charDisc (periodMatrix a s m) ∧
      (A : ℝ) * infEvalInt a₀ a ^ 2 + (B : ℝ) * infEvalInt a₀ a + (C : ℝ) = 0 := by
  set M := periodMatrix a s m; set α := infEvalInt a₀ a; set t := infEvalInt 0 (fun i ↦ a (s + i))
  set A₀ : ℤ := M 0 1; set B₀ : ℤ := M 0 0 - M 1 1; set C₀ : ℤ := -M 1 0
  set p : ℤ := cfNumSeqInt a₀ a s; set p' : ℤ := cfNumSeqIntPred a₀ a s
  set q : ℤ := (cfDenSeq a s : ℤ); set q' : ℤ := (cfDenSeqPred a s : ℤ)
  set A : ℤ := A₀ * q ^ 2 - B₀ * q * q' + C₀ * q' ^ 2
  set B : ℤ := -2 * A₀ * p * q + B₀ * (p * q' + q * p') - 2 * C₀ * p' * q'
  set C : ℤ := A₀ * p ^ 2 - B₀ * p * p' + C₀ * p' ^ 2
  have hdisc₀ : B₀ ^ 2 - 4 * A₀ * C₀ = charDisc M := by
    rw [charDisc_def, Matrix.trace_fin_two, Matrix.det_fin_two]; dsimp [A₀, B₀, C₀]; ring
  have hdet_pq : (q * p' - p * q') ^ 2 = 1 := by
    cases s with
    | zero => simp [q, p', p, q']
    | succ s' =>
      have hcas := cfNumSeqInt_mul_cfDenSeq_sub a₀ a s'
      have hqp_eq : q * p' - p * q' = (-1 : ℤ) ^ (s' + 1) := by
        change (cfDenSeq a (s' + 1) : ℤ) * cfNumSeqInt a₀ a s' -
          cfNumSeqInt a₀ a (s' + 1) * (cfDenSeq a s' : ℤ) = (-1 : ℤ) ^ (s' + 1)
        linear_combination hcas
      rw [hqp_eq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hdisc : B ^ 2 - 4 * A * C = charDisc M := by
    calc B ^ 2 - 4 * A * C = (B₀ ^ 2 - 4 * A₀ * C₀) * (q * p' - p * q') ^ 2 := by
          dsimp [A, B, C]; ring
      _ = charDisc M := by rw [hdisc₀, hdet_pq, mul_one]
  have hA_ne : A ≠ 0 := by
    intro hA0; have hsq : charDisc M = B ^ 2 := by rw [← hdisc, hA0]; ring
    exact ((hasRealIrrationalSpectrum_def _).mp
      (hasRealIrrationalSpectrum_periodMatrix ha s hper.1)).2.2 ⟨B, by rw [sq] at hsq; exact hsq⟩
  obtain ⟨hmob, _⟩ := tail_mobius_eq ha hper
  obtain ⟨h00, h01, _, _, _⟩ := one_le_periodMatrix_entries ha s hper.1
  have ht_pos : 0 < t := infEvalInt_zero_pos fun i hi ↦ ha (s + i) (by omega)
  have h00_pos : (0 : ℝ) < M 0 0 := by exact_mod_cast h00
  have h01_pos : (0 : ℝ) < M 0 1 := by exact_mod_cast h01
  have hden_pos : 0 < (M 0 0 : ℝ) + (M 0 1 : ℝ) * t := by positivity
  have ht_quad : (A₀ : ℝ) * t ^ 2 + (B₀ : ℝ) * t + (C₀ : ℝ) = 0 := by
    have hmul := congrArg (· * ((M 0 0 : ℝ) + (M 0 1 : ℝ) * t)) hmob
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul; dsimp [A₀, B₀, C₀]; push_cast
    linear_combination hmul
  have hrel : ((p' : ℝ) - (q' : ℝ) * α) * t = (q : ℝ) * α - (p : ℝ) := by
    have h := prefix_err_tail_relation a₀ ha s; dsimp [p, p', q, q', α, t]; push_cast
    linear_combination -h
  have hquad : (A : ℝ) * α ^ 2 + (B : ℝ) * α + (C : ℝ) = 0 := by
    have hpoly : (A : ℝ) * α ^ 2 + (B : ℝ) * α + (C : ℝ) =
        (A₀ : ℝ) * ((q : ℝ) * α - (p : ℝ)) ^ 2 +
          (B₀ : ℝ) * ((q : ℝ) * α - (p : ℝ)) * ((p' : ℝ) - (q' : ℝ) * α) +
          (C₀ : ℝ) * ((p' : ℝ) - (q' : ℝ) * α) ^ 2 := by dsimp [A, B, C]; push_cast; ring
    rw [hpoly, ← hrel]
    calc (A₀ : ℝ) * (((p' : ℝ) - (q' : ℝ) * α) * t) ^ 2 +
          (B₀ : ℝ) * (((p' : ℝ) - (q' : ℝ) * α) * t) * ((p' : ℝ) - (q' : ℝ) * α) +
          (C₀ : ℝ) * ((p' : ℝ) - (q' : ℝ) * α) ^ 2
        = ((p' : ℝ) - (q' : ℝ) * α) ^ 2 * ((A₀ : ℝ) * t ^ 2 + (B₀ : ℝ) * t + (C₀ : ℝ)) := by ring
      _ = 0 := by rw [ht_quad, mul_zero]
  exact ⟨A, B, C, hA_ne, hdisc, hquad⟩

/-- Every eventually periodic positive regular continued fraction lies in `ℚ(√Δ) \ ℚ`. -/
theorem exists_rat_add_rat_mul_sqrt_of_isEventuallyPeriodicFrom (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n) {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    ∃ u v : ℚ, v ≠ 0 ∧
      infEvalInt a₀ a = (u : ℝ) + (v : ℝ) * √(charDisc (periodMatrix a s m) : ℝ) := by
  obtain ⟨A, B, C, hA, hdisc, hquad⟩ := exists_quad_eq_zero_of_isEventuallyPeriodicFrom a₀ ha hper
  set Δ := charDisc (periodMatrix a s m)
  have hdisc_nn : 0 ≤ Δ := ((hasRealIrrationalSpectrum_def _).mp
    (hasRealIrrationalSpectrum_periodMatrix ha s hper.1)).2.1.le
  have hsq : (2 * (A : ℝ) * infEvalInt a₀ a + (B : ℝ)) ^ 2 = √(Δ : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by exact_mod_cast hdisc_nn), ← hdisc]
    push_cast; linear_combination 4 * (A : ℝ) * hquad
  have hAR : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · refine ⟨(-B : ℚ) / (2 * A), 1 / (2 * A), by positivity, ?_⟩
    push_cast; field_simp [hAR]; linear_combination hpos
  · refine ⟨(-B : ℚ) / (2 * A), -1 / (2 * A), ?_, ?_⟩
    · intro h0
      have hA0 : (A : ℚ) = 0 := by
        by_contra hne
        exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hne) h0
      exact hA (Int.cast_injective hA0)
    · push_cast; field_simp [hAR]; linear_combination hneg

end AsymptoticsAndQuadratic

end GenContFract
