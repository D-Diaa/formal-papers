module

public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.FannesAudenaert
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Analysis.Matrix.PosSemidefProjection
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Quantum and Conditional Fannes–Audenaert Continuity Inequalities

This module develops trace-distance continuity inequalities for von Neumann entropy (natural-log
and base-2) and classical maximal-coupling continuity inequalities for conditional Shannon entropy
and mutual information:

1. **Mirsky's $\ell^1$ eigenvalue contraction (`Matrix`)**:
   For Hermitian matrices $A, B \in \mathrm{Mat}_{m \times m}(\mathbb{K})$ with
   $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
   $\sum_{k} |\lambda_k^\downarrow(A) - \lambda_k^\downarrow(B)| \le \|A - B\|_1$.
2. **Quantum Fannes–Audenaert continuity (`Matrix`)**:
   For density matrices $\rho, \sigma \in \mathrm{Mat}_{m \times m}(\mathbb{K})$ with
   trace distance $T(\rho, \sigma) = \frac{1}{2}\|\rho - \sigma\|_1$:
   - Sharp regime ($T(\rho, \sigma) \le 1/2$, $|m| \ge 2$):
     $|S(\rho) - S(\sigma)| \le T(\rho, \sigma)\log(|m| - 1) + h_2(T(\rho, \sigma))$
     and its base-2 analogue
     $|S_2(\rho) - S_2(\sigma)| \le T(\rho, \sigma)\log_2(|m| - 1) + h_2(T(\rho, \sigma))/\log 2$.
   - Weak regime ($T(\rho, \sigma) \le 1/2$, arbitrary $m$):
     $|S(\rho) - S(\sigma)| \le T(\rho, \sigma)\log|m| + h_2(T(\rho, \sigma))$.
   - Uniform regime (all density matrices):
     $|S(\rho) - S(\sigma)| \le T(\rho, \sigma)\log|m| + \log 2$ and
     $|S_2(\rho) - S_2(\sigma)| \le T(\rho, \sigma)\log_2|m| + 1$.
3. **Classical maximal-coupling conditional-entropy & mutual-information continuity
   (`InformationTheory`)**:
   For probability mass functions $p, q$ on a finite product $X \times Y$ with total variation
   distance $s = d_{\mathrm{TV}}(p, q)$,
   $|H_{\mathrm{cond}}(p) - H_{\mathrm{cond}}(q)| \le s \log|X| + h_2(s) \le s \log|X| + \log 2$,
   together with mutual-information continuity bounds when the $X$-marginal or $Y$-marginal agrees
   (both in nats with $h_2(s)$ and in bits with $+ 1$).

## Main declarations

- `Matrix.IsHermitian.sum_abs_eigenvalues₀_sub_le_schattenNorm_one`
- `Matrix.IsDensityMatrix.abs_vonNeumannEntropy_sub_le_binEntropy`
- `Matrix.IsDensityMatrix.abs_vonNeumannEntropy_sub_le_mul_log_card_add_binEntropy`
- `Matrix.IsDensityMatrix.abs_vonNeumannEntropy_sub_le`
- `Matrix.IsDensityMatrix.abs_vonNeumannEntropyTwo_sub_le_binEntropy`
- `Matrix.IsDensityMatrix.abs_vonNeumannEntropyTwo_sub_le`
- `InformationTheory.abs_condEntropyReal_sub_le_of_pmf`
- `InformationTheory.abs_condEntropyReal_sub_le_add_log_two_of_pmf`
- `InformationTheory.abs_toReal_mutualInfo_sub_le_of_fst_eq`
- `InformationTheory.abs_toReal_mutualInfo_sub_le_of_snd_eq`
- `InformationTheory.abs_toReal_mutualInfo_div_log_two_sub_le_of_fst_eq`
- `InformationTheory.abs_toReal_mutualInfo_div_log_two_sub_le_of_snd_eq`
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder ENNReal NNReal MatrixOrder

namespace Matrix

/-! ### Section 1: Mirsky Eigenvalue Contraction and Quantum Fannes–Audenaert -/

section Mirsky

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma eigenvalues₀_le_of_posSemidef_sub [Nonempty m] {X Y : Matrix m m 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hYX : (Y - X).PosSemidef)
    (k : Fin (Fintype.card m)) :
    hX.eigenvalues₀ k ≤ hY.eigenvalues₀ k := by
  obtain ⟨P, rfl⟩ : ∃ P, Y = X + P := ⟨Y - X, (add_sub_cancel X Y).symm⟩
  rw [add_sub_cancel_left] at hYX
  let j : Fin (Fintype.card m) := ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hk : (k : ℕ) + Fintype.card m ≤ (k : ℕ) + (j : ℕ) + 1 := by
    have hc : 0 < Fintype.card m := Fintype.card_pos
    dsimp only [j]
    omega
  have heq : (hX.add hYX.isHermitian).eigenvalues₀ k = hY.eigenvalues₀ k := rfl
  linarith [hX.le_eigenvalues₀_add hYX.isHermitian hk, hYX.eigenvalues₀_nonneg j]

private lemma schattenNorm_one_eq_re_trace_pos_add_neg {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) :
    schattenNorm 1 H =
      RCLike.re hH.posSemidefPart.trace + RCLike.re hH.neg.posSemidefPart.trace := by
  let S : Matrix m m 𝕜 := hH.posSemidefPart + hH.neg.posSemidefPart
  have hS : S.PosSemidef := hH.posSemidef_posSemidefPart.add hH.neg.posSemidef_posSemidefPart
  have hsq : Hᴴ * H = S * S := by
    dsimp only [S]
    conv_lhs => rw [hH.eq, ← hH.posSemidefPart_sub_neg]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_mul, hH.posSemidefPart_mul_neg, hH.neg_mul_posSemidefPart]
    abel
  have hsqrt : CFC.sqrt (Hᴴ * H) = S := by
    rw [hsq]
    exact CFC.sqrt_mul_self S hS.nonneg
  rw [schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, hsqrt]
  simp only [S, trace_add, map_add]

/-- **Mirsky's $\ell^1$ contraction inequality for Hermitian eigenvalues**: for all Hermitian
matrices `A, B : Matrix m m 𝕜`, `∑ k, |λ_k↓(A) - λ_k↓(B)| ≤ ‖A - B‖_1`. -/
theorem IsHermitian.sum_abs_eigenvalues₀_sub_le_schattenNorm_one {A B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ k : Fin (Fintype.card m), |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤
      schattenNorm 1 (A - B) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · have hcard : Fintype.card m = 0 := Fintype.card_eq_zero
    have : IsEmpty (Fin (Fintype.card m)) := hcard ▸ Fin.isEmpty
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact schattenNorm_nonneg 1 (A - B)
  · have hΔ : (A - B).IsHermitian := hA.sub hB
    let R : Matrix m m 𝕜 := A + hΔ.neg.posSemidefPart
    have hR : R.IsHermitian := hA.add hΔ.neg.isHermitian_posSemidefPart
    have hRA_eq : R - A = hΔ.neg.posSemidefPart := add_sub_cancel_left A _
    have hRA : (R - A).PosSemidef := hRA_eq ▸ hΔ.neg.posSemidef_posSemidefPart
    have hRB_eq : R - B = hΔ.posSemidefPart := by
      dsimp only [R]
      calc A + hΔ.neg.posSemidefPart - B = (A - B) + hΔ.neg.posSemidefPart := by abel
        _ = hΔ.posSemidefPart := eq_sub_iff_add_eq.mp hΔ.posSemidefPart_sub_neg.symm
    have hRB : (R - B).PosSemidef := hRB_eq ▸ hΔ.posSemidef_posSemidefPart
    have hterm (k : Fin (Fintype.card m)) :
        |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤
          (hR.eigenvalues₀ k - hA.eigenvalues₀ k) +
            (hR.eigenvalues₀ k - hB.eigenvalues₀ k) := by
      rw [abs_le]
      constructor <;>
        linarith [eigenvalues₀_le_of_posSemidef_sub hA hR hRA k,
          eigenvalues₀_le_of_posSemidef_sub hB hR hRB k]
    calc ∑ k : Fin (Fintype.card m), |hA.eigenvalues₀ k - hB.eigenvalues₀ k|
        ≤ ∑ k : Fin (Fintype.card m), ((hR.eigenvalues₀ k - hA.eigenvalues₀ k) +
            (hR.eigenvalues₀ k - hB.eigenvalues₀ k)) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (RCLike.re R.trace - RCLike.re A.trace) +
            (RCLike.re R.trace - RCLike.re B.trace) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            hR.sum_eigenvalues₀_eq_re_trace, hA.sum_eigenvalues₀_eq_re_trace,
            hB.sum_eigenvalues₀_eq_re_trace]
      _ = RCLike.re hΔ.posSemidefPart.trace + RCLike.re hΔ.neg.posSemidefPart.trace := by
          rw [← map_sub, ← trace_sub, hRA_eq, ← map_sub, ← trace_sub, hRB_eq, add_comm]
      _ = schattenNorm 1 (A - B) := (schattenNorm_one_eq_re_trace_pos_add_neg hΔ).symm

end Mirsky

section QuantumFannesAudenaert

private lemma isHermitian_diagonal_real {ι : Type*} [DecidableEq ι] (v : ι → ℝ) :
    (diagonal v).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma vonNeumannEntropy_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) :
    (diagonal v).vonNeumannEntropy = ∑ k : ι, Real.negMulLog (v k) := by
  have hcfc : cfc Real.negMulLog (diagonal v) = diagonal (fun k ↦ Real.negMulLog (v k)) := by
    refine toEuclideanLin.injective ((EuclideanSpace.basisFun ι ℝ).toBasis.ext fun k ↦ ?_)
    have heig : toEuclideanLin (diagonal v) (EuclideanSpace.basisFun ι ℝ k) =
        v k • EuclideanSpace.basisFun ι ℝ k := by
      ext j
      by_cases hjk : j = k <;>
        simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.basisFun_apply, hjk]
    simp only [OrthonormalBasis.coe_toBasis]
    rw [(isHermitian_diagonal_real v).toEuclideanLin_cfc_apply_of_apply_eq_smul
      Real.negMulLog heig]
    ext j
    by_cases hjk : j = k <;>
      simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.basisFun_apply, hjk]
  rw [vonNeumannEntropy_def, hcfc, trace_diagonal, RCLike.re_to_real]

private lemma sum_negMulLog_le_log_sub_one_of_exists_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {v : Fin d → ℝ} (hv_nn : ∀ k, 0 ≤ v k) (hv_sum : ∑ k : Fin d, v k = 1)
    (hzero : ∃ k₀ : Fin d, v k₀ = 0) :
    ∑ k : Fin d, Real.negMulLog (v k) ≤ Real.log ((d : ℝ) - 1) := by
  obtain ⟨k₀, hk₀⟩ := hzero
  let S := {k : Fin d // k ≠ k₀}
  let v' : S → ℝ := fun k ↦ v k.1
  have hv'_psd : (diagonal v').PosSemidef := posSemidef_diagonal_iff.mpr fun k ↦ hv_nn k.1
  have hv'_tr : (diagonal v').trace = 1 := by
    rw [trace_diagonal, ← Finset.sum_subtype (Finset.univ.erase k₀) (by simp) v]
    linarith [Finset.add_sum_erase Finset.univ v (Finset.mem_univ k₀)]
  have hv'_dm : (diagonal v').IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hv'_psd, hv'_tr⟩
  have hent_eq : (diagonal v').vonNeumannEntropy = ∑ k : Fin d, Real.negMulLog (v k) := by
    rw [vonNeumannEntropy_diagonal_real,
      ← Finset.sum_subtype (Finset.univ.erase k₀) (by simp) (fun k ↦ Real.negMulLog (v k)),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ Real.negMulLog (v k)) (Finset.mem_univ k₀),
      hk₀, Real.negMulLog_zero, zero_add]
  have hcard : (Fintype.card S : ℝ) = (d : ℝ) - 1 := by
    have hc : Fintype.card S = d - 1 := by
      simp [S, Fintype.card_subtype_compl, Fintype.card_fin]
    rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hent_eq, ← hcard]
  exact hv'_dm.vonNeumannEntropy_le_log_card

private lemma sum_negMulLog_sub_le {d : ℕ} (hd : 2 ≤ d) {p q : Fin d → ℝ}
    (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (hq_nn : ∀ k, 0 ≤ q k) (hq_sum : ∑ k, q k = 1) :
    let s := (1 / 2 : ℝ) * ∑ k : Fin d, |p k - q k|
    ∑ k, Real.negMulLog (p k) - ∑ k, Real.negMulLog (q k) ≤
      s * Real.log ((d : ℝ) - 1) + Real.binEntropy s := by
  intro s
  let r : Fin d → ℝ := fun k ↦ min (p k) (q k)
  have hr_nn (k : Fin d) : 0 ≤ r k := le_min (hp_nn k) (hq_nn k)
  have habs_min (k : Fin d) : |p k - q k| = p k + q k - 2 * r k := by
    dsimp only [r]
    rcases le_total (p k) (q k) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hr_sum : ∑ k : Fin d, r k = 1 - s := by
    have hsum_abs : ∑ k : Fin d, |p k - q k| = 2 - 2 * ∑ k : Fin d, r k := by
      simp_rw [habs_min]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hq_sum]
      ring
    dsimp only [s]
    linarith
  have hs_nn : 0 ≤ s := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
  have hs_le_one : s ≤ 1 := by
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hr_nn k]
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · have hpq (k : Fin d) : p k = q k := by
      have hsum0 : ∑ j : Fin d, |p j - q j| = 0 := by dsimp only [s] at hs0; linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).mp
          hsum0 k (Finset.mem_univ k)))
    simp_rw [hpq, ← hs0]
    simp
  rcases hs_le_one.eq_or_lt with hs1 | hs_lt_one
  · have hr_k (k : Fin d) : min (p k) (q k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hr_nn j).mp
        (by linarith) k (Finset.mem_univ k)
    have hp_zero : ∃ k₀ : Fin d, p k₀ = 0 := by
      by_contra! hall
      have hq_all (k : Fin d) : q k = 0 := (min_choice (p k) (q k)).elim
        (fun hm ↦ absurd (hm.symm.trans (hr_k k)) (hall k))
        (fun hm ↦ hm.symm.trans (hr_k k))
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun k _ ↦ hq_all k]
    have hp_le := sum_negMulLog_le_log_sub_one_of_exists_eq_zero hd hp_nn hp_sum hp_zero
    have hq_ge : 0 ≤ ∑ k : Fin d, Real.negMulLog (q k) := by
      rw [← vonNeumannEntropy_diagonal_real]
      exact (posSemidef_diagonal_iff.mpr hq_nn).vonNeumannEntropy_nonneg
        (by rw [trace_diagonal, RCLike.re_to_real, hq_sum])
    rw [hs1, Real.binEntropy_one, add_zero, one_mul]
    linarith
  · have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt_one
    let u : Fin d → ℝ := fun k ↦ (1 - s)⁻¹ * r k
    let v : Fin d → ℝ := fun k ↦ s⁻¹ * (p k - r k)
    let w : Fin d → ℝ := fun k ↦ s⁻¹ * (q k - r k)
    have hu_nn (k : Fin d) : 0 ≤ u k := mul_nonneg (inv_nonneg.mpr h1s_pos.le) (hr_nn k)
    have hv_nn (k : Fin d) : 0 ≤ v k :=
      mul_nonneg (inv_nonneg.mpr hs_pos.le) (sub_nonneg.mpr (min_le_left _ _))
    have hw_nn (k : Fin d) : 0 ≤ w k :=
      mul_nonneg (inv_nonneg.mpr hs_pos.le) (sub_nonneg.mpr (min_le_right _ _))
    have hu_sum : ∑ k : Fin d, u k = 1 := by
      dsimp only [u]; rw [← Finset.mul_sum, hr_sum, inv_mul_cancel₀ h1s_pos.ne']
    have hv_sum : ∑ k : Fin d, v k = 1 := by
      dsimp only [v]; rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp_sum, hr_sum,
        sub_sub_cancel, inv_mul_cancel₀ hs_pos.ne']
    have hw_sum : ∑ k : Fin d, w k = 1 := by
      dsimp only [w]; rw [← Finset.mul_sum, Finset.sum_sub_distrib, hq_sum, hr_sum,
        sub_sub_cancel, inv_mul_cancel₀ hs_pos.ne']
    have hmix_eq (y z : Fin d → ℝ) (hz : ∀ k, z k = s⁻¹ * (y k - r k)) :
        ∑ i : Fin 2, (![1 - s, s] i) • ![diagonal u, diagonal z] i = diagonal y := by
      rw [Fin.sum_univ_two]; ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
          Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, u, hz]
        field_simp [h1s_pos.ne', hs_pos.ne']; ring
      · simp [diagonal_apply_ne _ hij]
    have hupper : (diagonal p).vonNeumannEntropy ≤
        (1 - s) * (diagonal u).vonNeumannEntropy +
          s * (diagonal v).vonNeumannEntropy + Real.binEntropy s := by
      have h := vonNeumannEntropy_sum_smul_le (s := Finset.univ)
        (p := ![1 - s, s]) (ρ := ![diagonal u, diagonal v])
        (fun i _ ↦ by fin_cases i <;> simp [h1s_pos.le, hs_pos.le])
        (fun i _ ↦ by fin_cases i <;> exact posSemidef_diagonal_iff.mpr (by assumption))
      rw [hmix_eq p v (fun _ ↦ rfl), Fin.sum_univ_two] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, trace_diagonal, RCLike.re_to_real,
        hu_sum, hv_sum, mul_one] at h
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      linarith
    have hlower : (1 - s) * (diagonal u).vonNeumannEntropy +
        s * (diagonal w).vonNeumannEntropy ≤ (diagonal q).vonNeumannEntropy := by
      have h := sum_mul_vonNeumannEntropy_le (s := Finset.univ)
        (p := ![1 - s, s]) (ρ := ![diagonal u, diagonal w])
        (fun i _ ↦ by fin_cases i <;> simp [h1s_pos.le, hs_pos.le])
        (by rw [Fin.sum_univ_two]; simp)
        (fun i _ ↦ by fin_cases i <;> exact posSemidef_diagonal_iff.mpr (by assumption))
      rw [hmix_eq q w (fun _ ↦ rfl), Fin.sum_univ_two] at h
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using h
    have hv_zero : ∃ k₀ : Fin d, v k₀ = 0 := by
      by_contra! hall
      have hqp (k : Fin d) : q k < p k := by
        have hlt_min : min (p k) (q k) < p k := sub_pos.mp
          ((mul_pos_iff_of_pos_left (inv_pos.mpr hs_pos)).mp
            (lt_of_le_of_ne (hv_nn k) (Ne.symm (hall k))))
        exact (le_or_gt (p k) (q k)).elim
          (fun hle ↦ absurd (min_eq_left hle ▸ hlt_min) (lt_irrefl _)) id
      have : NeZero d := ⟨by omega⟩
      linarith [Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hqp k]
    have hv_ent_le : (diagonal v).vonNeumannEntropy ≤ Real.log ((d : ℝ) - 1) := by
      rw [vonNeumannEntropy_diagonal_real]
      exact sum_negMulLog_le_log_sub_one_of_exists_eq_zero hd hv_nn hv_sum hv_zero
    have hw_ent_nn : 0 ≤ (diagonal w).vonNeumannEntropy :=
      (posSemidef_diagonal_iff.mpr hw_nn).vonNeumannEntropy_nonneg
        (by rw [trace_diagonal, RCLike.re_to_real, hw_sum])
    rw [← vonNeumannEntropy_diagonal_real p, ← vonNeumannEntropy_diagonal_real q]
    linarith [mul_le_mul_of_nonneg_left (show (diagonal v).vonNeumannEntropy -
      (diagonal w).vonNeumannEntropy ≤ Real.log ((d : ℝ) - 1) by linarith) hs_pos.le]

private lemma eq_of_isDensityMatrix_of_card_lt_two {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hm : Fintype.card m < 2) : ρ = σ := by
  have : Subsingleton m := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  ext i j
  rw [Subsingleton.elim j i]
  have htrρ : ρ.trace = ρ i i := Fintype.sum_subsingleton (fun k ↦ ρ k k) i
  have htrσ : σ.trace = σ i i := Fintype.sum_subsingleton (fun k ↦ σ k k) i
  exact (htrρ.symm.trans hρ.trace).trans (hσ.trace.symm.trans htrσ)

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma exists_eigenvalue_tv_bound {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hm : 2 ≤ Fintype.card m) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ traceDist ρ σ ∧ |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      s * Real.log ((Fintype.card m : ℝ) - 1) + Real.binEntropy s := by
  let p := hρ.isHermitian.eigenvalues₀
  let q := hσ.isHermitian.eigenvalues₀
  let s := (1 / 2 : ℝ) * ∑ k : Fin (Fintype.card m), |p k - q k|
  have hs_nn : 0 ≤ s := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hs_le_t : s ≤ traceDist ρ σ := by
    rw [traceDist_def, div_eq_mul_inv, mul_comm _ (2⁻¹ : ℝ), ← one_div]
    exact mul_le_mul_of_nonneg_left
      (hρ.isHermitian.sum_abs_eigenvalues₀_sub_le_schattenNorm_one hσ.isHermitian) (by positivity)
  have hent_eq {τ : Matrix m m 𝕜} (hτ : τ.IsHermitian) :
      τ.vonNeumannEntropy = ∑ k : Fin (Fintype.card m), Real.negMulLog (hτ.eigenvalues₀ k) := by
    rw [hτ.vonNeumannEntropy_eq_sum_negMulLog]
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm
      (fun i : m ↦ Real.negMulLog (hτ.eigenvalues i))
      (fun k : Fin (Fintype.card m) ↦ Real.negMulLog (hτ.eigenvalues₀ k))
      fun i ↦ by simp only [← hτ.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]
  have hp_sum := hρ.isHermitian.sum_eigenvalues₀_eq_re_trace.trans hρ.re_trace
  have hq_sum := hσ.isHermitian.sum_eigenvalues₀_eq_re_trace.trans hσ.re_trace
  have h1 := sum_negMulLog_sub_le hm hρ.posSemidef.eigenvalues₀_nonneg hp_sum
    hσ.posSemidef.eigenvalues₀_nonneg hq_sum
  have h2 := sum_negMulLog_sub_le hm hσ.posSemidef.eigenvalues₀_nonneg hq_sum
    hρ.posSemidef.eigenvalues₀_nonneg hp_sum
  have hsymm : (1 / 2 : ℝ) * ∑ k : Fin (Fintype.card m), |q k - p k| = s := by
    dsimp only [s]
    simp_rw [abs_sub_comm]
  dsimp only at h1 h2
  rw [hsymm] at h2
  refine ⟨s, hs_nn, hs_le_t, ?_⟩
  rw [hent_eq hρ.isHermitian, hent_eq hσ.isHermitian, abs_le]
  exact ⟨by linarith, h1⟩

/-- **Sharp quantum Fannes–Audenaert continuity bound (`t ≤ 1 / 2`, `card m ≥ 2`)**: for density
matrices `ρ, σ : Matrix m m 𝕜` on an index set of size `2 ≤ card m` with `traceDist ρ σ ≤ 1 / 2`,
`|S(ρ) - S(σ)| ≤ traceDist ρ σ * log (card m - 1) + binEntropy (traceDist ρ σ)`. -/
theorem IsDensityMatrix.abs_vonNeumannEntropy_sub_le_binEntropy {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hm : 2 ≤ Fintype.card m)
    (ht : traceDist ρ σ ≤ 1 / 2) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      traceDist ρ σ * Real.log ((Fintype.card m : ℝ) - 1) + Real.binEntropy (traceDist ρ σ) := by
  obtain ⟨s, hs_nn, hs_le_t, hbase⟩ := exists_eigenvalue_tv_bound hρ hσ hm
  have hm_cast : (2 : ℝ) ≤ Fintype.card m := by exact_mod_cast hm
  have hbin : Real.binEntropy s ≤ Real.binEntropy (traceDist ρ σ) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hs_nn, hs_le_t.trans (by linarith)⟩
      ⟨traceDist_nonneg ρ σ, by linarith⟩ hs_le_t
  exact hbase.trans (add_le_add
    (mul_le_mul_of_nonneg_right hs_le_t (Real.log_nonneg (by linarith))) hbin)

/-- **Quantum Fannes continuity bound (`t ≤ 1 / 2`)**: for density matrices `ρ, σ : Matrix m m 𝕜`
with `traceDist ρ σ ≤ 1 / 2`,
`|S(ρ) - S(σ)| ≤ traceDist ρ σ * log (card m) + binEntropy (traceDist ρ σ)`. -/
theorem IsDensityMatrix.abs_vonNeumannEntropy_sub_le_mul_log_card_add_binEntropy
    {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (ht : traceDist ρ σ ≤ 1 / 2) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      traceDist ρ σ * Real.log (Fintype.card m) + Real.binEntropy (traceDist ρ σ) := by
  rcases le_or_gt 2 (Fintype.card m) with hm | hm
  · refine (hρ.abs_vonNeumannEntropy_sub_le_binEntropy hσ hm ht).trans ?_
    have hm_cast : (2 : ℝ) ≤ Fintype.card m := by exact_mod_cast hm
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (by linarith)) (traceDist_nonneg ρ σ)) _
  · obtain rfl := eq_of_isDensityMatrix_of_card_lt_two hρ hσ hm
    simp

/-- **Uniform quantum Fannes–Audenaert continuity bound**: for all density matrices
`ρ, σ : Matrix m m 𝕜`,
`|S(ρ) - S(σ)| ≤ traceDist ρ σ * log (card m) + log 2`. -/
theorem IsDensityMatrix.abs_vonNeumannEntropy_sub_le {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    |ρ.vonNeumannEntropy - σ.vonNeumannEntropy| ≤
      traceDist ρ σ * Real.log (Fintype.card m) + Real.log 2 := by
  rcases le_or_gt 2 (Fintype.card m) with hm | hm
  · obtain ⟨s, _, hs_le_t, hbase⟩ := exists_eigenvalue_tv_bound hρ hσ hm
    have hm_cast : (2 : ℝ) ≤ Fintype.card m := by exact_mod_cast hm
    have hmul : s * Real.log ((Fintype.card m : ℝ) - 1) ≤
        traceDist ρ σ * Real.log (Fintype.card m) :=
      mul_le_mul hs_le_t (Real.log_le_log (by linarith) (by linarith))
        (Real.log_nonneg (by linarith)) (traceDist_nonneg ρ σ)
    exact hbase.trans (add_le_add hmul Real.binEntropy_le_log_two)
  · obtain rfl := eq_of_isDensityMatrix_of_card_lt_two hρ hσ hm
    simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-- **Sharp base-2 quantum Fannes–Audenaert continuity bound (`t ≤ 1 / 2`, `card m ≥ 2`)**: for
density matrices `ρ, σ : Matrix m m 𝕜` on an index set of size `2 ≤ card m` with
`traceDist ρ σ ≤ 1 / 2`,
`|S₂(ρ) - S₂(σ)| ≤ traceDist ρ σ * logb 2 (card m - 1) + binEntropy (traceDist ρ σ) / log 2`. -/
theorem IsDensityMatrix.abs_vonNeumannEntropyTwo_sub_le_binEntropy {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hm : 2 ≤ Fintype.card m)
    (ht : traceDist ρ σ ≤ 1 / 2) :
    |ρ.vonNeumannEntropyTwo - σ.vonNeumannEntropyTwo| ≤
      traceDist ρ σ * Real.logb 2 ((Fintype.card m : ℝ) - 1) +
        Real.binEntropy (traceDist ρ σ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [vonNeumannEntropyTwo_def, vonNeumannEntropyTwo_def, ← sub_div, abs_div,
    abs_of_pos hlog2, div_le_iff₀ hlog2]
  calc |ρ.vonNeumannEntropy - σ.vonNeumannEntropy|
      ≤ traceDist ρ σ * Real.log ((Fintype.card m : ℝ) - 1) +
          Real.binEntropy (traceDist ρ σ) :=
        hρ.abs_vonNeumannEntropy_sub_le_binEntropy hσ hm ht
    _ = (traceDist ρ σ * Real.logb 2 ((Fintype.card m : ℝ) - 1) +
          Real.binEntropy (traceDist ρ σ) / Real.log 2) * Real.log 2 := by
        rw [Real.logb]
        field_simp [hlog2.ne']

/-- **Uniform base-2 quantum Fannes–Audenaert continuity bound**: for all density matrices
`ρ, σ : Matrix m m 𝕜`, `|S₂(ρ) - S₂(σ)| ≤ traceDist ρ σ * logb 2 (card m) + 1`. -/
theorem IsDensityMatrix.abs_vonNeumannEntropyTwo_sub_le {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    |ρ.vonNeumannEntropyTwo - σ.vonNeumannEntropyTwo| ≤
      traceDist ρ σ * Real.logb 2 (Fintype.card m) + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [vonNeumannEntropyTwo_def, vonNeumannEntropyTwo_def, ← sub_div, abs_div,
    abs_of_pos hlog2, div_le_iff₀ hlog2]
  calc |ρ.vonNeumannEntropy - σ.vonNeumannEntropy|
      ≤ traceDist ρ σ * Real.log (Fintype.card m) + Real.log 2 :=
        hρ.abs_vonNeumannEntropy_sub_le hσ
    _ = (traceDist ρ σ * Real.logb 2 (Fintype.card m) + 1) * Real.log 2 := by
        rw [Real.logb]
        field_simp [hlog2.ne']

end QuantumFannesAudenaert

end Matrix

/-! ### Section 2: Classical Maximal-Coupling Conditional-Entropy and Mutual-Information Bounds -/

namespace InformationTheory

open MeasureTheory ProbabilityTheory

section ClassicalConditionalFannesAudenaert

variable {X Y : Type*}

private lemma condEntropyReal_le_log_card [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    condEntropyReal ρ ≤ Real.log (Fintype.card X) := by
  have hle := condEntropyRVReal_le_shannonEntropyRVReal (Ω := X × Y) (U := Prod.fst)
    (V := Prod.snd) (P := ρ) measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hcond : condEntropyRVReal (Prod.fst : X × Y → X) Prod.snd ρ = condEntropyReal ρ := by
    rw [condEntropyRVReal_def]
    exact congrArg condEntropyReal Measure.map_id
  have hsh : shannonEntropyRVReal (Prod.fst : X × Y → X) ρ = shannonEntropyReal ρ.fst := rfl
  rw [hcond, hsh] at hle
  exact hle.trans (shannonEntropyReal_le_log_card ρ.fst)

private lemma pmf_snd_real_singleton_eq_sum [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (q : PMF (X × Y)) (y : Y) :
    q.toMeasure.snd.real {y} = ∑ x : X, q.toMeasure.real {(x, y)} := by
  have hsnd : q.toMeasure.snd = (q.map Prod.snd).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd q measurable_snd]
  rw [Measure.real, hsnd,
    (q.map Prod.snd).toMeasure_apply_singleton y (measurableSet_singleton y),
    PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x _ ↦ q.apply_ne_top (x, y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, q.toMeasure_apply_singleton (x, y) (measurableSet_singleton (x, y))]

private lemma condEntropyReal_convex_decomp_bounds [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (p r u : PMF (X × Y))
    (hmix : ∀ z : X × Y, (p z).toReal = (1 - s) * (r z).toReal + s * (u z).toReal) :
    (1 - s) * condEntropyReal r.toMeasure + s * condEntropyReal u.toMeasure ≤
      condEntropyReal p.toMeasure ∧
    condEntropyReal p.toMeasure ≤
      (1 - s) * condEntropyReal r.toMeasure + s * condEntropyReal u.toMeasure +
        Real.binEntropy s := by
  classical
  have h1s0 : 0 < 1 - s := sub_pos.mpr hs1
  let w : Bool × (X × Y) → ℝ≥0∞ := fun ω ↦
    if ω.1 then ENNReal.ofReal s * u ω.2 else ENNReal.ofReal (1 - s) * r ω.2
  have htrue : ∑ z : X × Y, w (true, z) = ENNReal.ofReal s := by
    simp only [w, ↓reduceIte, ← Finset.mul_sum]
    have hu1 : ∑ z : X × Y, u z = 1 := by
      rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_sum fun z _ ↦ u.apply_ne_top z,
        PMF.sum_toReal_eq_one]
    rw [hu1, mul_one]
  have hfalse : ∑ z : X × Y, w (false, z) = ENNReal.ofReal (1 - s) := by
    simp only [w, Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum]
    have hr1 : ∑ z : X × Y, r z = 1 := by
      rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_sum fun z _ ↦ r.apply_ne_top z,
        PMF.sum_toReal_eq_one]
    rw [hr1, mul_one]
  have hw_sum : ∑ ω : Bool × (X × Y), w ω = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, htrue, hfalse,
      ← ENNReal.ofReal_add hs0.le h1s0.le, add_sub_cancel, ENNReal.ofReal_one]
  let P_pmf : PMF (Bool × (X × Y)) := PMF.ofFintype w hw_sum
  let P : Measure (Bool × (X × Y)) := P_pmf.toMeasure
  let Z : Bool × (X × Y) → Bool := Prod.fst
  let Xrv : Bool × (X × Y) → X := fun ω ↦ ω.2.1
  let Yrv : Bool × (X × Y) → Y := fun ω ↦ ω.2.2
  have hZ : Measurable Z := measurable_fst
  have hX : Measurable Xrv := measurable_fst.comp measurable_snd
  have hY : Measurable Yrv := measurable_snd.comp measurable_snd
  have hP_xy : P.map (fun ω ↦ (Xrv ω, Yrv ω)) = p.toMeasure := by
    have hmap_snd : P_pmf.map Prod.snd = p := by
      ext z
      refine (ENNReal.toReal_eq_toReal_iff' ((P_pmf.map Prod.snd).apply_ne_top z)
        (p.apply_ne_top z)).mp ?_
      rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun b _ ↦ P_pmf.apply_ne_top (b, z),
        Fintype.sum_bool]
      simp only [P_pmf, PMF.ofFintype_apply, w, ↓reduceIte, Bool.false_eq_true,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofReal h1s0.le]
      rw [hmix z, add_comm]
    have hfun : (fun ω : Bool × (X × Y) ↦ (Xrv ω, Yrv ω)) = Prod.snd := rfl
    calc P.map (fun ω ↦ (Xrv ω, Yrv ω)) = P_pmf.toMeasure.map Prod.snd := by rw [hfun]
      _ = (P_pmf.map Prod.snd).toMeasure := PMF.toMeasure_map Prod.snd P_pmf measurable_snd
      _ = p.toMeasure := by rw [hmap_snd]
  have hcond_xy : condEntropyRVReal Xrv Yrv P = condEntropyReal p.toMeasure := by
    rw [condEntropyRVReal_def, hP_xy]
  have hsh_z : shannonEntropyRVReal Z P = Real.binEntropy s := by
    have hmap_Z : P.map Z = (P_pmf.map Prod.fst).toMeasure :=
      PMF.toMeasure_map Prod.fst P_pmf measurable_fst
    have hZ_true : (P.map Z).real {true} = s := by
      rw [hmap_Z, Measure.real,
        (P_pmf.map Prod.fst).toMeasure_apply_singleton true (measurableSet_singleton true),
        PMF.map_fst_apply_fintype]
      change (∑ z : X × Y, w (true, z)).toReal = s
      rw [htrue, ENNReal.toReal_ofReal hs0.le]
    have hZ_false : (P.map Z).real {false} = 1 - s := by
      rw [hmap_Z, Measure.real,
        (P_pmf.map Prod.fst).toMeasure_apply_singleton false (measurableSet_singleton false),
        PMF.map_fst_apply_fintype]
      change (∑ z : X × Y, w (false, z)).toReal = 1 - s
      rw [hfalse, ENNReal.toReal_ofReal h1s0.le]
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool, hZ_true, hZ_false,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hcond_zy : condEntropyRVReal Xrv (fun ω ↦ (Z ω, Yrv ω)) P =
      (1 - s) * condEntropyReal r.toMeasure + s * condEntropyReal u.toMeasure := by
    let f : Bool × (X × Y) → X × (Bool × Y) := fun ω ↦ (ω.2.1, (ω.1, ω.2.2))
    have hf : Measurable f := hX.prodMk (hZ.prodMk hY)
    let μ_pmf : PMF (X × (Bool × Y)) := P_pmf.map f
    let μ : Measure (X × (Bool × Y)) := μ_pmf.toMeasure
    have hμ_eq : P.map f = μ := PMF.toMeasure_map f P_pmf hf
    have hμ_pmf_apply (x : X) (b : Bool) (y : Y) : μ_pmf (x, (b, y)) = P_pmf (b, (x, y)) := by
      rw [PMF.map_apply, tsum_eq_single (b, (x, y))]
      · simp [f]
      · rintro ⟨b', ⟨x', y'⟩⟩ hne
        have hif : ¬((x, (b, y)) = f (b', (x', y'))) := by
          intro heq
          apply hne
          simp only [f, Prod.ext_iff] at heq
          exact Prod.ext heq.2.1.symm (Prod.ext heq.1.symm heq.2.2.symm)
        split_ifs with heq
        · exact absurd heq hif
        · rfl
    have hμ_true (x : X) (y : Y) : μ.real {(x, (true, y))} = s * u.toMeasure.real {(x, y)} := by
      rw [Measure.real, μ_pmf.toMeasure_apply_singleton _ (measurableSet_singleton _),
        hμ_pmf_apply, Measure.real, u.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      simp only [P_pmf, PMF.ofFintype_apply, w, ↓reduceIte, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hs0.le]
    have hμ_false (x : X) (y : Y) :
        μ.real {(x, (false, y))} = (1 - s) * r.toMeasure.real {(x, y)} := by
      rw [Measure.real, μ_pmf.toMeasure_apply_singleton _ (measurableSet_singleton _),
        hμ_pmf_apply, Measure.real, r.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      simp only [P_pmf, PMF.ofFintype_apply, w, Bool.false_eq_true, ↓reduceIte,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal h1s0.le]
    have hμ_snd_true (y : Y) : μ.snd.real {(true, y)} = s * u.toMeasure.snd.real {y} := by
      rw [pmf_snd_real_singleton_eq_sum μ_pmf (true, y)]
      have hsum : ∑ x : X, μ_pmf.toMeasure.real {(x, (true, y))} =
          ∑ x : X, s * u.toMeasure.real {(x, y)} :=
        Finset.sum_congr rfl fun x _ ↦ hμ_true x y
      rw [hsum, ← Finset.mul_sum, ← pmf_snd_real_singleton_eq_sum u y]
    have hμ_snd_false (y : Y) : μ.snd.real {(false, y)} = (1 - s) * r.toMeasure.snd.real {y} := by
      rw [pmf_snd_real_singleton_eq_sum μ_pmf (false, y)]
      have hsum : ∑ x : X, μ_pmf.toMeasure.real {(x, (false, y))} =
          ∑ x : X, (1 - s) * r.toMeasure.real {(x, y)} :=
        Finset.sum_congr rfl fun x _ ↦ hμ_false x y
      rw [hsum, ← Finset.mul_sum, ← pmf_snd_real_singleton_eq_sum r y]
    change condEntropyReal (P.map f) = _
    rw [hμ_eq, condEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_bool]
    have hsum_true :
        ∑ y : Y, ∑ x : X,
            μ.real {(x, (true, y))} *
              Real.log (μ.snd.real {(true, y)} / μ.real {(x, (true, y))}) =
          s * condEntropyReal u.toMeasure := by
      simp_rw [hμ_true, hμ_snd_true, mul_div_mul_left _ _ hs0.ne', mul_assoc, ← Finset.mul_sum]
      rw [condEntropyReal_def]
    have hsum_false :
        ∑ y : Y, ∑ x : X,
            μ.real {(x, (false, y))} *
              Real.log (μ.snd.real {(false, y)} / μ.real {(x, (false, y))}) =
          (1 - s) * condEntropyReal r.toMeasure := by
      simp_rw [hμ_false, hμ_snd_false, mul_div_mul_left _ _ h1s0.ne', mul_assoc, ← Finset.mul_sum]
      rw [condEntropyReal_def]
    rw [hsum_true, hsum_false, add_comm]
  have hlow := condEntropyRVReal_prod_right_le (P := P) hX.aemeasurable hZ.aemeasurable
    hY.aemeasurable
  rw [hcond_xy, hcond_zy] at hlow
  refine ⟨hlow, ?_⟩
  have hcmi1 := condMutualInfoRVReal_eq_cond_sub (P := P) hX.aemeasurable hZ.aemeasurable
    hY.aemeasurable
  have hcmi2 := condMutualInfoRVReal_eq_cond_sub (P := P) hZ.aemeasurable hX.aemeasurable
    hY.aemeasurable
  have hcomm := condMutualInfoRVReal_comm (P := P) hX.aemeasurable hZ.aemeasurable hY.aemeasurable
  have hnonneg := condEntropyRVReal_nonneg Z (fun ω ↦ (Xrv ω, Yrv ω)) P
  have hle := condEntropyRVReal_le_shannonEntropyRVReal (P := P) hZ.aemeasurable hY.aemeasurable
  rw [hcond_xy, hcond_zy] at hcmi1
  rw [hsh_z] at hle
  have hdiff : condEntropyReal p.toMeasure -
      ((1 - s) * condEntropyReal r.toMeasure + s * condEntropyReal u.toMeasure) ≤
      Real.binEntropy s := by
    calc condEntropyReal p.toMeasure -
          ((1 - s) * condEntropyReal r.toMeasure + s * condEntropyReal u.toMeasure)
        = condMutualInfoRVReal Xrv Z Yrv P := hcmi1.symm
      _ = condMutualInfoRVReal Z Xrv Yrv P := hcomm
      _ = condEntropyRVReal Z Yrv P - condEntropyRVReal Z (fun ω ↦ (Xrv ω, Yrv ω)) P := hcmi2
      _ ≤ Real.binEntropy s - 0 := sub_le_sub hle hnonneg
      _ = Real.binEntropy s := sub_zero _
  linarith

private lemma condEntropyReal_sub_le_of_pmf [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p q : PMF (X × Y)) :
    condEntropyReal p.toMeasure - condEntropyReal q.toMeasure ≤
      pmfTVDist p q * Real.log (Fintype.card X) + Real.binEntropy (pmfTVDist p q) := by
  classical
  let s : ℝ := pmfTVDist p q
  have hs_nn : 0 ≤ s := pmfTVDist_nonneg p q
  have hs_le_one : s ≤ 1 := pmfTVDist_le_one p q
  rcases hs_nn.eq_or_lt with hs0 | hs0
  · have hpq : p = q := (pmfTVDist_eq_zero_iff p q).mp hs0.symm
    subst hpq
    simp
  rcases hs_le_one.eq_or_lt with hs1 | hs1
  · have hp0 : 0 ≤ condEntropyReal p.toMeasure := condEntropyReal_nonneg p.toMeasure
    have hq0 : 0 ≤ condEntropyReal q.toMeasure := condEntropyReal_nonneg q.toMeasure
    have hp_le : condEntropyReal p.toMeasure ≤ Real.log (Fintype.card X) :=
      condEntropyReal_le_log_card p.toMeasure
    change condEntropyReal p.toMeasure - condEntropyReal q.toMeasure ≤
      s * Real.log (Fintype.card X) + Real.binEntropy s
    rw [hs1, Real.binEntropy_one, add_zero, one_mul]
    linarith
  · have h1s0 : 0 < 1 - s := sub_pos.mpr hs1
    let m : X × Y → ℝ := fun z ↦ min (p z).toReal (q z).toReal
    have hm_nn (z : X × Y) : 0 ≤ m z := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hpm_nn (z : X × Y) : 0 ≤ (p z).toReal - m z := sub_nonneg.mpr (min_le_left _ _)
    have hqm_nn (z : X × Y) : 0 ≤ (q z).toReal - m z := sub_nonneg.mpr (min_le_right _ _)
    have habs (z : X × Y) :
        |(p z).toReal - (q z).toReal| = (p z).toReal + (q z).toReal - 2 * m z := by
      dsimp only [m]
      rcases le_total (p z).toReal (q z).toReal with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have hm_sum : ∑ z : X × Y, m z = 1 - s := by
      have hsum_abs : ∑ z : X × Y, |(p z).toReal - (q z).toReal| = 2 - 2 * ∑ z : X × Y, m z := by
        simp_rw [habs]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          PMF.sum_toReal_eq_one p, PMF.sum_toReal_eq_one q]
        ring
      have h2s : 2 * s = ∑ z : X × Y, |(p z).toReal - (q z).toReal| := by
        dsimp only [s]; rw [pmfTVDist_def]; ring
      linarith
    have hpm_sum : ∑ z : X × Y, ((p z).toReal - m z) = s := by
      rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one p, hm_sum]; ring
    have hqm_sum : ∑ z : X × Y, ((q z).toReal - m z) = s := by
      rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one q, hm_sum]; ring
    let r : PMF (X × Y) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (m z / (1 - s))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ div_nonneg (hm_nn z) h1s0.le,
        ← Finset.sum_div, hm_sum, div_self h1s0.ne', ENNReal.ofReal_one])
    let u : PMF (X × Y) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (((p z).toReal - m z) / s)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ div_nonneg (hpm_nn z) hs0.le,
        ← Finset.sum_div, hpm_sum, div_self hs0.ne', ENNReal.ofReal_one])
    let v : PMF (X × Y) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (((q z).toReal - m z) / s)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ div_nonneg (hqm_nn z) hs0.le,
        ← Finset.sum_div, hqm_sum, div_self hs0.ne', ENNReal.ofReal_one])
    have hmix_p (z : X × Y) : (p z).toReal = (1 - s) * (r z).toReal + s * (u z).toReal := by
      simp only [r, u, PMF.ofFintype_apply]
      rw [ENNReal.toReal_ofReal (div_nonneg (hm_nn z) h1s0.le),
        ENNReal.toReal_ofReal (div_nonneg (hpm_nn z) hs0.le),
        mul_div_cancel₀ _ h1s0.ne', mul_div_cancel₀ _ hs0.ne']
      ring
    have hmix_q (z : X × Y) : (q z).toReal = (1 - s) * (r z).toReal + s * (v z).toReal := by
      simp only [r, v, PMF.ofFintype_apply]
      rw [ENNReal.toReal_ofReal (div_nonneg (hm_nn z) h1s0.le),
        ENNReal.toReal_ofReal (div_nonneg (hqm_nn z) hs0.le),
        mul_div_cancel₀ _ h1s0.ne', mul_div_cancel₀ _ hs0.ne']
      ring
    have hp_ub := (condEntropyReal_convex_decomp_bounds hs0 hs1 p r u hmix_p).2
    have hq_lb := (condEntropyReal_convex_decomp_bounds hs0 hs1 q r v hmix_q).1
    have hu_le : condEntropyReal u.toMeasure ≤ Real.log (Fintype.card X) :=
      condEntropyReal_le_log_card u.toMeasure
    have hv_ge : 0 ≤ condEntropyReal v.toMeasure := condEntropyReal_nonneg v.toMeasure
    have hdiff_le : s * condEntropyReal u.toMeasure - s * condEntropyReal v.toMeasure ≤
        s * Real.log (Fintype.card X) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) hs0.le
    linarith

/-- **Conditional Fannes–Audenaert continuity inequality (PMF form)**: for probability mass
functions `p, q : PMF (X × Y)` on finite measurable singleton spaces,
`|H(X | Y)_p - H(X | Y)_q| ≤ d_TV(p, q) * log |X| + binEntropy (d_TV(p, q))`. -/
theorem abs_condEntropyReal_sub_le_of_pmf [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p q : PMF (X × Y)) :
    |condEntropyReal p.toMeasure - condEntropyReal q.toMeasure| ≤
      pmfTVDist p q * Real.log (Fintype.card X) + Real.binEntropy (pmfTVDist p q) := by
  rw [abs_sub_le_iff]
  refine ⟨condEntropyReal_sub_le_of_pmf p q, ?_⟩
  rw [pmfTVDist_comm p q]
  exact condEntropyReal_sub_le_of_pmf q p

/-- **Uniform conditional Fannes–Audenaert continuity inequality (PMF form)**: for probability
mass functions `p, q : PMF (X × Y)` on finite measurable singleton spaces,
`|H(X | Y)_p - H(X | Y)_q| ≤ d_TV(p, q) * log |X| + log 2`. -/
theorem abs_condEntropyReal_sub_le_add_log_two_of_pmf [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p q : PMF (X × Y)) :
    |condEntropyReal p.toMeasure - condEntropyReal q.toMeasure| ≤
      pmfTVDist p q * Real.log (Fintype.card X) + Real.log 2 :=
  (abs_condEntropyReal_sub_le_of_pmf p q).trans (add_le_add le_rfl Real.binEntropy_le_log_two)

/-- **Mutual-information continuity under matching first marginal**: if
`p.toMeasure.fst = q.toMeasure.fst`, then
`|I(X : Y)_p - I(X : Y)_q| ≤ d_TV(p, q) * log |X| + binEntropy (d_TV(p, q))`. -/
theorem abs_toReal_mutualInfo_sub_le_of_fst_eq [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {p q : PMF (X × Y)} (hfst : p.toMeasure.fst = q.toMeasure.fst) :
    |(mutualInfo p.toMeasure).toReal - (mutualInfo q.toMeasure).toReal| ≤
      pmfTVDist p q * Real.log (Fintype.card X) + Real.binEntropy (pmfTVDist p q) := by
  have hmi (r : PMF (X × Y)) :
      (mutualInfo r.toMeasure).toReal =
        shannonEntropyReal r.toMeasure.fst - condEntropyReal r.toMeasure := by
    rw [toReal_mutualInfo_eq r.toMeasure,
      shannonEntropyReal_eq_snd_add_condEntropyReal r.toMeasure]
    ring
  rw [hmi p, hmi q, hfst]
  have hsub :
      (shannonEntropyReal q.toMeasure.fst - condEntropyReal p.toMeasure) -
          (shannonEntropyReal q.toMeasure.fst - condEntropyReal q.toMeasure) =
        -(condEntropyReal p.toMeasure - condEntropyReal q.toMeasure) := by ring
  rw [hsub, abs_neg]
  exact abs_condEntropyReal_sub_le_of_pmf p q

/-- **Mutual-information continuity under matching second marginal**: if
`p.toMeasure.snd = q.toMeasure.snd`, then
`|I(X : Y)_p - I(X : Y)_q| ≤ d_TV(p, q) * log |Y| + binEntropy (d_TV(p, q))`. -/
theorem abs_toReal_mutualInfo_sub_le_of_snd_eq [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {p q : PMF (X × Y)} (hsnd : p.toMeasure.snd = q.toMeasure.snd) :
    |(mutualInfo p.toMeasure).toReal - (mutualInfo q.toMeasure).toReal| ≤
      pmfTVDist p q * Real.log (Fintype.card Y) + Real.binEntropy (pmfTVDist p q) := by
  let p' : PMF (Y × X) := p.map Prod.swap
  let q' : PMF (Y × X) := q.map Prod.swap
  have hp'_meas : p'.toMeasure = p.toMeasure.map Prod.swap :=
    (PMF.toMeasure_map Prod.swap p measurable_swap).symm
  have hq'_meas : q'.toMeasure = q.toMeasure.map Prod.swap :=
    (PMF.toMeasure_map Prod.swap q measurable_swap).symm
  have hfst' : p'.toMeasure.fst = q'.toMeasure.fst := by
    rw [hp'_meas, hq'_meas, Measure.fst_map_swap, Measure.fst_map_swap, hsnd]
  have hmi_p' : mutualInfo p'.toMeasure = mutualInfo p.toMeasure := by
    rw [hp'_meas, mutualInfo_swap]
  have hmi_q' : mutualInfo q'.toMeasure = mutualInfo q.toMeasure := by
    rw [hq'_meas, mutualInfo_swap]
  have htv' : pmfTVDist p' q' = pmfTVDist p q := by
    have hmap_apply (r : PMF (X × Y)) (y : Y) (x : X) : (r.map Prod.swap) (y, x) = r (x, y) := by
      rw [PMF.map_apply, tsum_eq_single (x, y)]
      · simp
      · rintro ⟨a, b⟩ hne
        have hif : ¬((y, x) = Prod.swap (a, b)) := by
          intro h
          apply hne
          simp only [Prod.swap_prod_mk, Prod.ext_iff] at h
          exact Prod.ext h.2.symm h.1.symm
        split_ifs with heq
        · exact absurd heq hif
        · rfl
    rw [pmfTVDist_def, pmfTVDist_def]
    congr 1
    calc ∑ z : Y × X, |(p' z).toReal - (q' z).toReal|
        = ∑ z : Y × X, |(p ((Equiv.prodComm X Y).symm z)).toReal -
            (q ((Equiv.prodComm X Y).symm z)).toReal| := by
          refine Finset.sum_congr rfl fun ⟨y, x⟩ _ ↦ ?_
          simp only [p', q', hmap_apply]
          rfl
      _ = ∑ z : X × Y, |(p z).toReal - (q z).toReal| :=
          (Equiv.prodComm X Y).symm.sum_comp (fun z : X × Y ↦ |(p z).toReal - (q z).toReal|)
  simpa only [hmi_p', hmi_q', htv'] using abs_toReal_mutualInfo_sub_le_of_fst_eq hfst'

/-- **Base-2 mutual-information continuity under matching first marginal**: if
`p.toMeasure.fst = q.toMeasure.fst`, then
`|I(X : Y)_p / log 2 - I(X : Y)_q / log 2| ≤ d_TV(p, q) * logb 2 |X| + 1`. -/
theorem abs_toReal_mutualInfo_div_log_two_sub_le_of_fst_eq [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {p q : PMF (X × Y)} (hfst : p.toMeasure.fst = q.toMeasure.fst) :
    |(mutualInfo p.toMeasure).toReal / Real.log 2 -
        (mutualInfo q.toMeasure).toReal / Real.log 2| ≤
      pmfTVDist p q * Real.logb 2 (Fintype.card X) + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← sub_div, abs_div, abs_of_pos hlog2, div_le_iff₀ hlog2]
  calc |(mutualInfo p.toMeasure).toReal - (mutualInfo q.toMeasure).toReal|
      ≤ pmfTVDist p q * Real.log (Fintype.card X) + Real.binEntropy (pmfTVDist p q) :=
        abs_toReal_mutualInfo_sub_le_of_fst_eq hfst
    _ ≤ pmfTVDist p q * Real.log (Fintype.card X) + Real.log 2 :=
        add_le_add le_rfl Real.binEntropy_le_log_two
    _ = (pmfTVDist p q * Real.logb 2 (Fintype.card X) + 1) * Real.log 2 := by
        rw [Real.logb]
        field_simp [hlog2.ne']

/-- **Base-2 mutual-information continuity under matching second marginal**: if
`p.toMeasure.snd = q.toMeasure.snd`, then
`|I(X : Y)_p / log 2 - I(X : Y)_q / log 2| ≤ d_TV(p, q) * logb 2 |Y| + 1`. -/
theorem abs_toReal_mutualInfo_div_log_two_sub_le_of_snd_eq [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {p q : PMF (X × Y)} (hsnd : p.toMeasure.snd = q.toMeasure.snd) :
    |(mutualInfo p.toMeasure).toReal / Real.log 2 -
        (mutualInfo q.toMeasure).toReal / Real.log 2| ≤
      pmfTVDist p q * Real.logb 2 (Fintype.card Y) + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← sub_div, abs_div, abs_of_pos hlog2, div_le_iff₀ hlog2]
  calc |(mutualInfo p.toMeasure).toReal - (mutualInfo q.toMeasure).toReal|
      ≤ pmfTVDist p q * Real.log (Fintype.card Y) + Real.binEntropy (pmfTVDist p q) :=
        abs_toReal_mutualInfo_sub_le_of_snd_eq hsnd
    _ ≤ pmfTVDist p q * Real.log (Fintype.card Y) + Real.log 2 :=
        add_le_add le_rfl Real.binEntropy_le_log_two
    _ = (pmfTVDist p q * Real.logb 2 (Fintype.card Y) + 1) * Real.log 2 := by
        rw [Real.logb]
        field_simp [hlog2.ne']

end ClassicalConditionalFannesAudenaert

end InformationTheory
