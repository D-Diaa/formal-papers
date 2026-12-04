module

public import PaperLib.Probability.RandomMatrixUniversality.BulkPoissonLimit
public import PaperLib.Probability.RandomMatrixUniversality.BGG.LindebergSwap

import PaperLib.Probability.RandomMatrixUniversality.InterpCumulantEngine
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Multi-Point Bulk Resolvent Product Observable

Defines `bulkResolventProd` and establishes continuity, entrywise Lipschitz bounds, and
uniform rank-2 iterated derivative bounds along `Matrix.symmElementary`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Multi-point resolvent product observable and entrywise bounds -/

section ResolventProduct

/-- Product of normalized resolvent imaginary parts `∏ r, N⁻¹ Im tr((A - z r • 1)⁻¹)`. -/
def bulkResolventProd {N k : ℕ} (z : Fin k → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∏ r : Fin k, ((N : ℝ)⁻¹ * (((A - z r • 1)⁻¹).trace).im)

theorem bulkResolventProd_def {N k : ℕ} (z : Fin k → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    bulkResolventProd z A =
      ∏ r : Fin k, ((N : ℝ)⁻¹ * (((A - z r • 1)⁻¹).trace).im) := (rfl)

theorem bulkResolventProd_eq_spectralMeasure {N k : ℕ} [Nonempty (Fin N)]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : Fin k → ℂ} (hz : ∀ r, (z r).im ≠ 0) :
    (∏ r : Fin k, (resolventTransform (A.spectralMeasure hA : Measure ℝ) (z r)).im) =
      bulkResolventProd z A := by
  rw [bulkResolventProd_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have htr := Matrix.resolventTransform_spectralMeasure A hA
    (hA.notMem_spectrum_of_im_ne_zero (hz r))
  rw [Fintype.card_fin] at htr
  rw [htr, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem continuous_bulkResolventProd_hermitian {N k : ℕ} {z : Fin k → ℂ}
    (hz : ∀ r, 0 < (z r).im) :
    Continuous (fun A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      bulkResolventProd z A.1) := by
  refine continuous_finsetProd Finset.univ fun r _ ↦ continuous_const.mul ?_
  refine Complex.continuous_im.comp (continuous_finsetSum Finset.univ fun a _ ↦ ?_)
  have hfn : (fun A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      (A.1 - z r • 1)⁻¹ a a) =
      fun A ↦ (hermPart A.1 - z r • 1)⁻¹ a a := by
    funext A
    have hself : hermPart A.1 = A.1 := by
      ext i j; rw [hermPart_def, Matrix.smul_apply, Matrix.add_apply, A.2.eq, smul_eq_mul]
      push_cast; ring
    rw [hself]
  simp only [Matrix.diag_apply]
  rw [hfn]
  exact ((continuous_apply a).comp ((continuous_apply a).comp
    (continuous_resolvent_hermPart (hz r).ne'))).comp continuous_subtype_val

theorem continuous_bulkResolventProd_symMatrixOfUpper {N k : ℕ} {z : Fin k → ℂ}
    (hz : ∀ r, 0 < (z r).im) :
    Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      bulkResolventProd z (symMatrixOfUpper x)) := by
  refine continuous_finsetProd Finset.univ fun r _ ↦ continuous_const.mul ?_
  refine Complex.continuous_im.comp (continuous_finsetSum Finset.univ fun a _ ↦ ?_)
  exact (continuous_apply a).comp ((continuous_apply a).comp
    (continuous_resolvent_symMatrixOfUpper (hz r)))

theorem abs_inv_mul_trace_im_le {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    |(N : ℝ)⁻¹ * (((A - z • 1)⁻¹).trace).im| ≤ z.im⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos), Matrix.trace]
  simp only [Matrix.diag_apply, Complex.im_sum]
  calc (N : ℝ)⁻¹ * |∑ a : Fin N, ((A - z • 1)⁻¹ a a).im|
      ≤ (N : ℝ)⁻¹ * ∑ a : Fin N, |((A - z • 1)⁻¹ a a).im| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _a : Fin N, z.im⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)
        exact (Complex.abs_im_le_norm _).trans (norm_resolvent_apply_le hA hz a a)
    _ = z.im⁻¹ := by simp [hN_pos.ne']

theorem abs_bulkResolventProd_le {N k : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : Fin k → ℂ} {B : ℝ} (_hB : 0 ≤ B)
    (hz : ∀ r, 0 < (z r).im) (hbd : ∀ r, (z r).im⁻¹ ≤ B) :
    |bulkResolventProd z A| ≤ B ^ k := by
  rw [bulkResolventProd_def, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦
    (abs_inv_mul_trace_im_le hN hA (hz r)).trans (hbd r)).trans_eq ?_
  simp

private lemma abs_prod_sub_prod_le_of_bd {k : ℕ} (f g : Fin k → ℝ) {B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hf : ∀ r, |f r| ≤ B) (hg : ∀ r, |g r| ≤ B)
    (hfg : ∀ r, |f r - g r| ≤ d) :
    |∏ r : Fin k, f r - ∏ r : Fin k, g r| ≤ (k : ℝ) * B ^ (k - 1) * d := by
  classical
  have aux : ∀ (s : Finset (Fin k)),
      |∏ r ∈ s, f r - ∏ r ∈ s, g r| ≤ (s.card : ℝ) * B ^ (s.card - 1) * d := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
      have hprod_f : |∏ r ∈ t, f r| ≤ B ^ t.card := by
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ hf r).trans (by simp)
      have hdecomp : f a * ∏ r ∈ t, f r - g a * ∏ r ∈ t, g r =
          (f a - g a) * ∏ r ∈ t, f r + g a * (∏ r ∈ t, f r - ∏ r ∈ t, g r) := by ring
      rw [hdecomp]
      have h1 : |(f a - g a) * ∏ r ∈ t, f r| ≤ d * B ^ t.card := by
        rw [abs_mul]; exact mul_le_mul (hfg a) hprod_f (abs_nonneg _) hd
      have h2 : |g a * (∏ r ∈ t, f r - ∏ r ∈ t, g r)| ≤
          B * ((t.card : ℝ) * B ^ (t.card - 1) * d) := by
        rw [abs_mul]; exact mul_le_mul (hg a) ih (abs_nonneg _) hB
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      cases ht : t.card with
      | zero =>
        simp
      | succ m =>
        have hpow : B * B ^ m = B ^ (m + 1) := (pow_succ' B m).symm
        calc d * B ^ (m + 1) + B * (((m + 1 : ℕ) : ℝ) * B ^ m * d)
            = (((m + 1 : ℕ) : ℝ) + 1) * B ^ (m + 1) * d := by
              rw [← hpow]; push_cast; ring
          _ = (((m + 1 + 1 : ℕ) : ℝ)) * B ^ (m + 1 + 1 - 1) * d := by
              simp [Nat.cast_add, Nat.cast_one]
  simpa using aux Finset.univ

theorem abs_bulkResolventProd_sub_le {N k : ℕ} (hN : 1 ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {z : Fin k → ℂ} {M_z ε : ℝ} (hMz : 0 ≤ M_z) (hε : 0 ≤ ε)
    (hz : ∀ r, 0 < (z r).im) (hbd : ∀ r, (z r).im⁻¹ ≤ M_z)
    (hdiff : ∀ p q : Fin N, ‖A p q - B p q‖ ≤ ε) :
    |bulkResolventProd z A - bulkResolventProd z B| ≤
      (k : ℝ) * M_z ^ (k + 1) * (N : ℝ) ^ 2 * ε := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have him_diff (r : Fin k) :
      |(N : ℝ)⁻¹ * (((A - z r • 1)⁻¹).trace).im -
        (N : ℝ)⁻¹ * (((B - z r • 1)⁻¹).trace).im| ≤
        M_z ^ 2 * (N : ℝ) ^ 2 * ε := by
    set GA := (A - z r • 1)⁻¹
    set GB := (B - z r • 1)⁻¹
    have huA := (Matrix.isUnit_iff_isUnit_det _).mp
      (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using (hz r).ne'))
    have huB := (Matrix.isUnit_iff_isUnit_det _).mp
      (hB.isUnit_sub_smul_one_of_im_ne_zero (by simpa using (hz r).ne'))
    have hres : GA - GB = GA * (B - A) * GB := by
      have hmul : (A - z r • 1) * (GA - GB) = (B - A) * GB := by
        calc (A - z r • 1) * (GA - GB)
            = (A - z r • 1) * GA - (A - z r • 1) * GB := mul_sub _ _ _
          _ = 1 - (A - z r • 1) * GB := by rw [Matrix.mul_nonsing_inv _ huA]
          _ = (B - z r • 1) * GB - (A - z r • 1) * GB := by rw [Matrix.mul_nonsing_inv _ huB]
          _ = ((B - z r • 1) - (A - z r • 1)) * GB := (sub_mul _ _ _).symm
          _ = (B - A) * GB := by ext a b; simp [Matrix.mul_apply, sub_sub_sub_cancel_right]
      calc GA - GB = 1 * (GA - GB) := (Matrix.one_mul _).symm
        _ = (GA * (A - z r • 1)) * (GA - GB) := by rw [Matrix.nonsing_inv_mul _ huA]
        _ = GA * ((A - z r • 1) * (GA - GB)) := Matrix.mul_assoc _ _ _
        _ = GA * ((B - A) * GB) := by rw [hmul]
        _ = GA * (B - A) * GB := (Matrix.mul_assoc _ _ _).symm
    have htr_eq : ((N : ℝ)⁻¹ * (GA.trace).im - (N : ℝ)⁻¹ * (GB.trace).im) =
        (N : ℝ)⁻¹ * ∑ p : Fin N, ((GA - GB) p p).im := by
      rw [← mul_sub, Matrix.trace, Matrix.trace]
      simp only [Matrix.diag_apply, Complex.im_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [htr_eq, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    have hpt (p : Fin N) : |((GA - GB) p p).im| ≤ M_z ^ 2 * (N : ℝ) ^ 2 * ε := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [hres]
      have hexp : (GA * (B - A) * GB) p p =
          ∑ u : Fin N, ∑ v : Fin N, GA p u * (B u v - A u v) * GB v p := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.sub_apply]
        rw [Finset.sum_comm]
      rw [hexp]
      calc ‖∑ u : Fin N, ∑ v : Fin N, GA p u * (B u v - A u v) * GB v p‖
          ≤ ∑ u : Fin N, ∑ v : Fin N, ‖GA p u * (B u v - A u v) * GB v p‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _u : Fin N, ∑ _v : Fin N, M_z * ε * M_z := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
            rw [norm_mul, norm_mul]
            have h1 : ‖GA p u‖ ≤ M_z := (norm_resolvent_apply_le hA (hz r) p u).trans (hbd r)
            have h2 : ‖B u v - A u v‖ ≤ ε := by rw [norm_sub_rev]; exact hdiff u v
            have h3 : ‖GB v p‖ ≤ M_z := (norm_resolvent_apply_le hB (hz r) v p).trans (hbd r)
            exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hMz) h3 (norm_nonneg _)
              (mul_nonneg hMz hε)
        _ = M_z ^ 2 * (N : ℝ) ^ 2 * ε := by simp; ring
    calc (N : ℝ)⁻¹ * |∑ p : Fin N, ((GA - GB) p p).im|
        ≤ (N : ℝ)⁻¹ * ∑ p : Fin N, |((GA - GB) p p).im| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _p : Fin N, (M_z ^ 2 * (N : ℝ) ^ 2 * ε) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (by positivity)
      _ = M_z ^ 2 * (N : ℝ) ^ 2 * ε := by simp [hN_pos.ne']
  rw [bulkResolventProd_def, bulkResolventProd_def]
  have h1 := abs_prod_sub_prod_le_of_bd
    (fun r ↦ (N : ℝ)⁻¹ * (((A - z r • 1)⁻¹).trace).im)
    (fun r ↦ (N : ℝ)⁻¹ * (((B - z r • 1)⁻¹).trace).im)
    hMz (by positivity)
    (fun r ↦ (abs_inv_mul_trace_im_le hN hA (hz r)).trans (hbd r))
    (fun r ↦ (abs_inv_mul_trace_im_le hN hB (hz r)).trans (hbd r))
    him_diff
  refine h1.trans_eq ?_
  cases k with
  | zero => simp
  | succ m =>
    have hpow : M_z ^ m * M_z ^ 2 = M_z ^ (m + 1 + 1) := by
      rw [← pow_add]
    calc ((m + 1 : ℕ) : ℝ) * M_z ^ (m + 1 - 1) * (M_z ^ 2 * (N : ℝ) ^ 2 * ε)
        = ((m + 1 : ℕ) : ℝ) * (M_z ^ m * M_z ^ 2) * (N : ℝ) ^ 2 * ε := by
          simp; ring
      _ = ((m + 1 : ℕ) : ℝ) * M_z ^ (m + 1 + 1) * (N : ℝ) ^ 2 * ε := by rw [hpow]

end ResolventProduct

/-! ### 2. Rank-2 iterated derivative bounds along `symmElementary` -/

section ProductDerivatives

private lemma symmElementary_mul_row_bd {N : ℕ} (a b : Fin N) (R : Matrix (Fin N) (Fin N) ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hR : ∀ p q : Fin N, ‖R p q‖ ≤ M) :
    (∀ p q : Fin N, p ∉ ({a, b} : Finset (Fin N)) →
      (Matrix.symmElementary a b * R) p q = 0) ∧
    (∀ p q : Fin N, ‖(Matrix.symmElementary a b * R) p q‖ ≤ M) := by
  have hrow_zero (p : Fin N) (hp : p ∉ ({a, b} : Finset (Fin N))) (r : Fin N) :
      Matrix.symmElementary a b p r = 0 := by
    have hpa : p ≠ a := fun h ↦ hp (by simp [h])
    have hpb : p ≠ b := fun h ↦ hp (by simp [h])
    by_cases hab : a = b
    · subst hab; simp [hpa.symm]
    · simp [Matrix.symmElementary_of_ne hab, hpa.symm, hpb.symm]
  have hrow_sum (p : Fin N) : ∑ r : Fin N, ‖Matrix.symmElementary a b p r‖ ≤ 1 := by
    by_cases hab : a = b
    · subst hab
      rw [Matrix.symmElementary_self]
      by_cases hpa : p = a
      · subst hpa
        rw [Fintype.sum_eq_single p fun r hr ↦ by simp [hr.symm]]
        norm_num [Matrix.single_apply]
      · rw [Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hpa]]
        norm_num
    · rw [Matrix.symmElementary_of_ne hab]
      by_cases hpa : p = a
      · subst hpa
        rw [Fintype.sum_eq_single b fun r hr ↦ by simp [hr.symm, Ne.symm hab]]
        norm_num [Matrix.single_apply, hab]
      · by_cases hpb : p = b
        · subst hpb
          rw [Fintype.sum_eq_single a fun r hr ↦ by simp [hr.symm, hab]]
          norm_num [Matrix.single_apply, Ne.symm hab]
        · rw [Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hpa, Ne.symm hpb]]
          norm_num
  refine ⟨fun p q hp ↦ ?_, fun p q ↦ ?_⟩
  · rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun r _ ↦ by rw [hrow_zero p hp r, zero_mul]
  · rw [Matrix.mul_apply]
    calc ‖∑ r : Fin N, Matrix.symmElementary a b p r * R r q‖
        ≤ ∑ r : Fin N, ‖Matrix.symmElementary a b p r * R r q‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin N, ‖Matrix.symmElementary a b p r‖ * M :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hR r q) (norm_nonneg _)
      _ = (∑ r : Fin N, ‖Matrix.symmElementary a b p r‖) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (hrow_sum p) hM
      _ = M := one_mul M

private lemma pow_symmElementary_mul_bd {N : ℕ} (a b : Fin N) (R : Matrix (Fin N) (Fin N) ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hR : ∀ p q : Fin N, ‖R p q‖ ≤ M) :
    ∀ k : ℕ,
      (∀ p q : Fin N, p ∉ ({a, b} : Finset (Fin N)) →
        ((Matrix.symmElementary a b * R) ^ (k + 1)) p q = 0) ∧
      (∀ p q : Fin N,
        ‖((Matrix.symmElementary a b * R) ^ (k + 1)) p q‖ ≤ 2 ^ k * M ^ (k + 1))
  | 0 => by simpa using symmElementary_mul_row_bd a b R hM hR
  | k + 1 => by
      obtain ⟨h0_1, hbd_1⟩ := symmElementary_mul_row_bd a b R hM hR
      obtain ⟨h0_k, hbd_k⟩ := pow_symmElementary_mul_bd a b R hM hR k
      set X := Matrix.symmElementary a b * R
      have hcard : ({a, b} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
      refine ⟨fun p q hp ↦ ?_, fun p q ↦ ?_⟩
      · rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [h0_1 p r hp, zero_mul]
      · rw [pow_succ', Matrix.mul_apply]
        have hsum_sub : ∑ r : Fin N, X p r * (X ^ (k + 1)) r q =
            ∑ r ∈ ({a, b} : Finset (Fin N)), X p r * (X ^ (k + 1)) r q := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦
            by rw [h0_k r q hr, mul_zero]
        rw [hsum_sub]
        calc ‖∑ r ∈ ({a, b} : Finset (Fin N)), X p r * (X ^ (k + 1)) r q‖
            ≤ ∑ r ∈ ({a, b} : Finset (Fin N)), ‖X p r * (X ^ (k + 1)) r q‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _r ∈ ({a, b} : Finset (Fin N)), M * (2 ^ k * M ^ (k + 1)) :=
              Finset.sum_le_sum fun r _ ↦ by
                rw [norm_mul]; exact mul_le_mul (hbd_1 p r) (hbd_k r q) (norm_nonneg _) hM
          _ = (({a, b} : Finset (Fin N)).card : ℝ) * (M * (2 ^ k * M ^ (k + 1))) := by simp
          _ ≤ 2 * (M * (2 ^ k * M ^ (k + 1))) := by gcongr; exact_mod_cast hcard
          _ = 2 ^ (k + 1) * M ^ (k + 2) := by ring

theorem abs_iteratedDeriv_resolventTrace_im_le {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (a b : Fin N) {z : ℂ} (hz : 0 < z.im) {t M : ℝ} (hM : 0 ≤ M)
    (hR : ∀ p q : Fin N, ‖(A + t • Matrix.symmElementary a b - z • 1)⁻¹ p q‖ ≤ M)
    (j : ℕ) :
    |iteratedDeriv j (fun s : ℝ ↦
        (Matrix.perturbedResolventTrace A (Matrix.symmElementary a b) z s).im) t| ≤
      M * (j.factorial : ℝ) * (2 * M) ^ j := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set B := Matrix.symmElementary a b
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary a b
  have hz_ne : z.im ≠ 0 := hz.ne'
  have hcd := Matrix.contDiff_perturbedResolventTrace hA hB hz_ne
  cases j with
  | zero =>
    rw [iteratedDeriv_zero, Matrix.perturbedResolventTrace_def, Fintype.card_fin]
    have hre : (((N : ℂ)⁻¹ * (Matrix.perturbedResolvent A B z t).trace).im) =
        (N : ℝ)⁻¹ * (((A + t • B - z • 1)⁻¹).trace).im := by
      rw [show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Matrix.perturbedResolvent_def]
    rw [hre, abs_mul, abs_of_pos (inv_pos.mpr hN_pos), Matrix.trace]
    simp only [Matrix.diag_apply, Complex.im_sum]
    calc (N : ℝ)⁻¹ * |∑ p : Fin N, ((A + t • B - z • 1)⁻¹ p p).im|
        ≤ (N : ℝ)⁻¹ * ∑ p : Fin N, |((A + t • B - z • 1)⁻¹ p p).im| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _p : Fin N, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
            (Complex.abs_im_le_norm _).trans (hR p p)) (by positivity)
      _ = M * ((Nat.factorial 0 : ℕ) : ℝ) * (2 * M) ^ 0 := by simp [hN_pos.ne']
  | succ m =>
    have hc := Complex.imCLM.iteratedDeriv_comp_left (hcd.contDiffAt (x := t)) (i := m + 1)
      (by exact_mod_cast le_top)
    have hid_eq : iteratedDeriv (m + 1) (fun s : ℝ ↦
        (Matrix.perturbedResolventTrace A B z s).im) t =
        (iteratedDeriv (m + 1) (Matrix.perturbedResolventTrace A B z) t).im := by
      simpa [Function.comp_def] using hc
    rw [hid_eq, Matrix.iteratedDeriv_perturbedResolventTrace hA hB hz_ne (m + 1) t,
      Fintype.card_fin]
    set R := Matrix.perturbedResolvent A B z t
    have hR_bd : ∀ p q : Fin N, ‖R p q‖ ≤ M := fun p q ↦ by
      dsimp only [R]; rw [Matrix.perturbedResolvent_def]; exact hR p q
    have htr_comm : (R * (B * R) ^ (m + 1)).trace = ((B * R) ^ (m + 1) * R).trace :=
      Matrix.trace_mul_comm _ _
    obtain ⟨h0, hbd⟩ := pow_symmElementary_mul_bd a b R hM hR_bd m
    have hcard : ({a, b} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
    have htr_bd :
        ‖((B * R) ^ (m + 1) * R).trace‖ ≤ (N : ℝ) * 2 ^ (m + 1) * M ^ (m + 2) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply]
      have hsub : ∑ p : Fin N, ((B * R) ^ (m + 1) * R) p p =
          ∑ p ∈ ({a, b} : Finset (Fin N)), ((B * R) ^ (m + 1) * R) p p := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [h0 p r hp, zero_mul]
      rw [hsub]
      have hentry (p : Fin N) : ‖((B * R) ^ (m + 1) * R) p p‖ ≤
          (N : ℝ) * (2 ^ m * M ^ (m + 2)) := by
        rw [Matrix.mul_apply]
        calc ‖∑ r : Fin N, ((B * R) ^ (m + 1)) p r * R r p‖
            ≤ ∑ r : Fin N, ‖((B * R) ^ (m + 1)) p r * R r p‖ := norm_sum_le _ _
          _ ≤ ∑ _r : Fin N, (2 ^ m * M ^ (m + 1)) * M :=
              Finset.sum_le_sum fun r _ ↦ by
                rw [norm_mul]
                exact mul_le_mul (hbd p r) (hR_bd r p) (norm_nonneg _) (by positivity)
          _ = (N : ℝ) * (2 ^ m * M ^ (m + 2)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc ‖∑ p ∈ ({a, b} : Finset (Fin N)), ((B * R) ^ (m + 1) * R) p p‖
          ≤ ∑ p ∈ ({a, b} : Finset (Fin N)), ‖((B * R) ^ (m + 1) * R) p p‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _p ∈ ({a, b} : Finset (Fin N)), (N : ℝ) * (2 ^ m * M ^ (m + 2)) :=
            Finset.sum_le_sum fun p _ ↦ hentry p
        _ = (({a, b} : Finset (Fin N)).card : ℝ) * ((N : ℝ) * (2 ^ m * M ^ (m + 2))) := by simp
        _ ≤ 2 * ((N : ℝ) * (2 ^ m * M ^ (m + 2))) := by gcongr; exact_mod_cast hcard
        _ = (N : ℝ) * 2 ^ (m + 1) * M ^ (m + 2) := by rw [pow_succ]; ring
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, show ‖((N : ℂ)⁻¹)‖ = (N : ℝ)⁻¹ by simp, htr_comm]
    calc ((m + 1).factorial : ℝ) * ((N : ℝ)⁻¹ * ‖((B * R) ^ (m + 1) * R).trace‖)
        ≤ ((m + 1).factorial : ℝ) *
            ((N : ℝ)⁻¹ * ((N : ℝ) * 2 ^ (m + 1) * M ^ (m + 2))) := by gcongr
      _ = M * ((m + 1).factorial : ℝ) * (2 * M) ^ (m + 1) := by
          rw [mul_pow, pow_succ M (m + 1)]
          field_simp [hN_pos.ne']

private lemma contDiff_fin_prod' : ∀ {d : ℕ} {h : Fin d → ℝ → ℝ},
    (∀ r, ContDiff ℝ ∞ (h r)) → ContDiff ℝ ∞ (fun s : ℝ ↦ ∏ r : Fin d, h r s)
  | 0, _, _ => by simpa only [Finset.univ_eq_empty, Finset.prod_empty] using contDiff_const
  | d + 1, h, hcd => by
      have hsplit : (fun s : ℝ ↦ ∏ r : Fin (d + 1), h r s) =
          (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) * h (Fin.last d) := by
        funext s; exact Fin.prod_univ_castSucc (fun r ↦ h r s)
      rw [hsplit]
      exact (contDiff_fin_prod' fun r ↦ hcd r.castSucc).mul (hcd (Fin.last d))

private lemma abs_iteratedDeriv_fin_prod_le' {k : ℕ} {C L t : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L) :
    ∀ (d : ℕ) (h : Fin d → ℝ → ℝ),
      (∀ r : Fin d, ContDiff ℝ ∞ (h r)) →
      (∀ r : Fin d, ∀ j ≤ k,
        |iteratedDeriv j (h r) t| ≤ C * (j.factorial : ℝ) * L ^ j) →
      ∀ j ≤ k, |iteratedDeriv j (fun s : ℝ ↦ ∏ r : Fin d, h r s) t| ≤
        ((k + 1 : ℝ) * C) ^ d * (j.factorial : ℝ) * L ^ j
  | 0, h, _, _, j, _ => by
      have hfn : (fun s : ℝ ↦ ∏ r : Fin 0, h r s) = fun _ ↦ (1 : ℝ) := by funext s; simp
      rw [hfn]
      have hconst : ∀ n : ℕ, ∀ x : ℝ,
          iteratedDeriv (n + 1) (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
        intro n
        induction n with
        | zero => intro x; rw [iteratedDeriv_succ]; simp
        | succ n ih =>
          intro x
          rw [iteratedDeriv_succ, show iteratedDeriv (n + 1) (fun _ : ℝ ↦ (1 : ℝ)) = 0 from
            funext ih]
          simp
      cases j with
      | zero => simp
      | succ j' => rw [hconst j' t, abs_zero]; positivity
  | d + 1, h, hcd, hbd, j, hj => by
      have hsplit : (fun s : ℝ ↦ ∏ r : Fin (d + 1), h r s) =
          (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) * h (Fin.last d) := by
        funext s; exact Fin.prod_univ_castSucc (fun r ↦ h r s)
      have hcd_u : ContDiff ℝ ∞ (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) :=
        contDiff_fin_prod' fun r ↦ hcd r.castSucc
      have hih := abs_iteratedDeriv_fin_prod_le' hC hL d (fun r ↦ h r.castSucc)
        (fun r ↦ hcd r.castSucc) (fun r ↦ hbd r.castSucc)
      rw [hsplit, iteratedDeriv_mul (hcd_u.contDiffAt.of_le (by exact_mod_cast le_top))
        ((hcd (Fin.last d)).contDiffAt.of_le (by exact_mod_cast le_top))]
      calc |∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) *
                iteratedDeriv i (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) t *
                iteratedDeriv (j - i) (h (Fin.last d)) t|
          ≤ ∑ i ∈ Finset.range (j + 1),
              |(j.choose i : ℝ) *
                iteratedDeriv i (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) t *
                iteratedDeriv (j - i) (h (Fin.last d)) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (j + 1),
              ((k + 1 : ℝ) * C) ^ d * C * (j.factorial : ℝ) * L ^ j := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 := hih i (hi_le.trans hj)
            have h2 := hbd (Fin.last d) (j - i) ((Nat.sub_le j i).trans hj)
            have hcomb : (j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ) =
                (j.factorial : ℝ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
            have hpow : L ^ i * L ^ (j - i) = L ^ j := by
              rw [← pow_add, Nat.add_sub_cancel' hi_le]
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            calc (j.choose i : ℝ) *
                    |iteratedDeriv i (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) t| *
                    |iteratedDeriv (j - i) (h (Fin.last d)) t|
                ≤ (j.choose i : ℝ) * (((k + 1 : ℝ) * C) ^ d * (i.factorial : ℝ) * L ^ i) *
                    (C * ((j - i).factorial : ℝ) * L ^ (j - i)) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                    (abs_nonneg _) (by positivity)
              _ = ((k + 1 : ℝ) * C) ^ d * C *
                    ((j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ)) *
                    (L ^ i * L ^ (j - i)) := by ring
              _ = ((k + 1 : ℝ) * C) ^ d * C * (j.factorial : ℝ) * L ^ j := by
                  rw [hcomb, hpow]
        _ = (j + 1 : ℝ) * (((k + 1 : ℝ) * C) ^ d * C * (j.factorial : ℝ) * L ^ j) := by
            simp [Nat.cast_add, Nat.cast_one]
        _ ≤ (k + 1 : ℝ) * (((k + 1 : ℝ) * C) ^ d * C * (j.factorial : ℝ) * L ^ j) := by
            gcongr
        _ = ((k + 1 : ℝ) * C) ^ (d + 1) * (j.factorial : ℝ) * L ^ j := by rw [pow_succ]; ring

theorem contDiff_and_iteratedDeriv_bulkResolventProd {N k : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (a b : Fin N) {z : Fin k → ℂ} (hz : ∀ r, 0 < (z r).im)
    {t M : ℝ} (hM : 1 ≤ M)
    (hR : ∀ r : Fin k, ∀ p q : Fin N,
      ‖(A + t • Matrix.symmElementary a b - z r • 1)⁻¹ p q‖ ≤ M) :
    ContDiff ℝ ∞ (fun s : ℝ ↦
      bulkResolventProd z (A + s • Matrix.symmElementary a b)) ∧
    ∀ j ≤ 5,
      |iteratedDeriv j (fun s : ℝ ↦
        bulkResolventProd z (A + s • Matrix.symmElementary a b)) t| ≤
        (6 * M) ^ k * (j.factorial : ℝ) * (2 * M) ^ j := by
  set B := Matrix.symmElementary a b
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary a b
  let h : Fin k → ℝ → ℝ := fun r s ↦ (Matrix.perturbedResolventTrace A B (z r) s).im
  have hfn : (fun s : ℝ ↦ bulkResolventProd z (A + s • B)) =
      fun s ↦ ∏ r : Fin k, h r s := by
    funext s
    rw [bulkResolventProd_def]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    dsimp only [h]
    rw [Matrix.perturbedResolventTrace_def, Matrix.perturbedResolvent_def, Fintype.card_fin,
      show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hcd : ∀ r : Fin k, ContDiff ℝ ∞ (h r) := fun r ↦
    Matrix.contDiff_perturbedResolventTrace_im hA hB (hz r).ne'
  have hbd : ∀ r : Fin k, ∀ j ≤ 5,
      |iteratedDeriv j (h r) t| ≤ M * (j.factorial : ℝ) * (2 * M) ^ j :=
    fun r j _ ↦ abs_iteratedDeriv_resolventTrace_im_le hN hA a b (hz r) (by linarith) (hR r) j
  rw [hfn]
  refine ⟨contDiff_fin_prod' hcd, fun j hj ↦ ?_⟩
  have hres := abs_iteratedDeriv_fin_prod_le' hM (by linarith) k h hcd hbd j hj
  convert hres using 2
  norm_num

end ProductDerivatives

end ProbabilityTheory
