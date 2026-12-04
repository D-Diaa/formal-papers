/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LagrangianPhase.Concavity
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import PaperLib.Analysis.NonlinearPotentialPDE.InteriorEvansKrylov
import PaperLib.Analysis.PDE.LagrangianPhase.Regularity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Critical-Phase (`δ = 0`) Exponential Concavity and Interior $C^{2,\gamma}$ Regularity for `3 ≤ n`

Extends Yuan's exponential concavity transform and (under standard Lean axioms) interior
Evans–Krylov $C^{2,\gamma}$ regularity to the **critical phase**
`lagrangianPhase (D²u) ≥ (n - 2) * (π / 2)` (`δ = 0`) in all dimensions `n = m + 3 ≥ 3`:

1. **Critical-phase eigenvalue-angle gap (`yuanCriticalExponent`,
   `yuan_critical_quadratic_nonneg`)**:
   when `3 ≤ n`, `|λ_i| ≤ R`, and `∑_i arctan λ_i ≥ (n - 2) * (π / 2) - ε` with small slack
   `ε ≤ (2 * arctan (1 / R) - arctan (2 / R)) / 2`, at most one eigenvalue `λ_k` is nonpositive,
   every off-diagonal sum `λ_i + λ_j` (`i ≠ j`) is nonnegative, and strict concavity of `arctan`
   on `[0, ∞)` across the `n - 1 ≥ 2` positive eigenvalues yields a quantitative inverse-sum gap
   `(|λ_k| + sin δ₀) * ∑_{i ≠ k} λ_i⁻¹ ≤ 1 - |λ_k| * sin δ₀`.
2. **Critical exponential concavity (`concaveOn_neg_exp_lagrangianPhase_critical_of_three_le`)**:
   for `3 ≤ n`, `0 ≤ R`, and `μ ≥ yuanCriticalExponent R`, the smooth operator
   `M ↦ -Real.exp (-μ * lagrangianPhase M)` is concave on the bounded critical cone.
3. **Critical interior Evans–Krylov regularity
   (`exists_critical_lagrangianPhase_evansKrylov_holder_of_three_le`)**:
   thickening the closed convex critical cone `K_{R'}` in `Bilin(ℝ^{m+3})` by a small metric ball
   of radius `η(m, R') > 0` yields an open convex neighborhood `U` on which
   `yuanTransformedOperator μ` is smooth, concave, and uniformly elliptic, establishing the
   scale-invariant interior $C^{2,\gamma}$ estimate for critical solutions (`δ = 0`) in all
   dimensions `m + 3 ≥ 3`.

## Main declarations

- `PaperLib.PDE.yuanCriticalExponent`, `PaperLib.PDE.yuanCriticalExponent_def`,
  `PaperLib.PDE.yuanCriticalExponent_nonneg`, `PaperLib.PDE.yuanCriticalExponent_pos`
- `PaperLib.PDE.concaveOn_neg_exp_lagrangianPhase_critical_of_three_le`
- `PaperLib.PDE.exists_critical_lagrangianPhase_evansKrylov_holder_of_three_le`

## References

- Y. Yuan, *A Bernstein problem for special Lagrangian equations*, Invent. Math. **150** (2002),
  117–125, `doi:10.1007/s00222-002-0232-0`.
- Y. Yuan, *Global solutions to special Lagrangian equations*, Proc. Amer. Math. Soc. **134**
  (2006), 1355–1358, `doi:10.1090/s0002-9939-05-08081-0`.
- M. Warren and Y. Yuan, *Hessian estimates for the sigma-2 equation in dimension 3*, Comm. Pure
  Appl. Math. **62** (2009), 305–321, `doi:10.1002/cpa.20250`.
- D. Wang and Y. Yuan, *Hessian estimates for special Lagrangian equations with critical and
  supercritical phases in general dimensions*, Amer. J. Math. **136** (2014), 481–499,
  `doi:10.1353/ajm.2014.0009`.
- L. C. Evans, *Classical solutions of fully nonlinear, convex, second-order elliptic equations*,
  Comm. Pure Appl. Math. **35** (1982), 333–363, `doi:10.1002/cpa.3160350303`.
- L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloq. Publ. **43**, Amer.
  Math. Soc., 1995, `doi:10.1090/coll/043`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open PaperLib.Analysis.PDE
open Filter InnerProductSpace Matrix Metric Set TopologicalSpace
open TauCeti.PDE (basisBilin basisBilin_apply coefficientSymmetricPart
  coefficientSymmetricPart_apply coefficientSymmetricPart_eq_self_of_isSymm
  coefficientSymmetricPart_isSymm exists_interior_evansKrylov_holder gradMat gradMat_apply)
open scoped ContDiff ENNReal Matrix Matrix.Norms.Elementwise NNReal RealInnerProductSpace Topology

/-! ### 1. Critical-Phase Eigenvalue-Angle Gap and Quadratic-Form Nonnegativity -/

section CriticalEigenvalueGap

private lemma arctan_add_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.arctan (a + b) ≤ Real.arctan a + Real.arctan b := by
  have hanti : AntitoneOn (deriv Real.arctan) (Ici (0 : ℝ)) := fun x hx y hy hxy ↦ by
    rw [Real.deriv_arctan]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy])
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) Real.arctan :=
    (hanti.mono interior_subset).concaveOn_of_deriv (convex_Ici 0)
      Real.continuous_arctan.continuousOn
      (Real.differentiable_arctan.differentiableOn.mono interior_subset)
  by_cases hsum0 : a + b = 0
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hsum0)
    have h1 := hconc.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) (div_nonneg hb hpos.le)
      (div_nonneg ha hpos.le) (by rw [← add_div, add_comm b a, div_self hpos.ne'])
    have h2 := hconc.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) (div_nonneg ha hpos.le)
      (div_nonneg hb hpos.le) (by rw [← add_div, div_self hpos.ne'])
    rw [show (b / (a + b)) • (0 : ℝ) + (a / (a + b)) • (a + b) = a by
        simp [smul_eq_mul, div_mul_cancel₀ a hpos.ne'],
      Real.arctan_zero, smul_zero, zero_add, smul_eq_mul] at h1
    rw [show (a / (a + b)) • (0 : ℝ) + (b / (a + b)) • (a + b) = b by
        simp [smul_eq_mul, div_mul_cancel₀ b hpos.ne'],
      Real.arctan_zero, smul_zero, zero_add, smul_eq_mul] at h2
    have hsum := add_le_add h1 h2
    rwa [show a / (a + b) * Real.arctan (a + b) + b / (a + b) * Real.arctan (a + b) =
        Real.arctan (a + b) by rw [← add_mul, ← add_div, div_self hpos.ne', one_mul]] at hsum

private lemma arctan_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.arctan (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.arctan (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (arctan_add_le_of_nonneg (hf a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans
        (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma hasDerivAt_arctan_sub_arctan_add (t y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.arctan s - Real.arctan (s + y))
      ((1 + t ^ 2)⁻¹ - (1 + (t + y) ^ 2)⁻¹) t := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_arctan' t).fun_sub
      ((Real.hasDerivAt_arctan' (t + y)).comp t ((hasDerivAt_id t).add_const y))

private lemma monotoneOn_arctan_sub_arctan_add {y : ℝ} (hy : 0 ≤ y) :
    MonotoneOn (fun t : ℝ ↦ Real.arctan t - Real.arctan (t + y)) (Ici (0 : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (Real.continuous_arctan.sub
      (Real.continuous_arctan.comp (continuous_id.add continuous_const))).continuousOn
    (Real.differentiable_arctan.sub
      (Real.differentiable_arctan.comp (differentiable_id.add_const y))).differentiableOn
    fun t ht ↦ ?_
  rw [interior_Ici] at ht; have ht0 : 0 ≤ t := ht.le
  rw [(hasDerivAt_arctan_sub_arctan_add t y).deriv]
  exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by nlinarith))

private lemma arctan_sub_arctan_add_ge_of_le {r a b : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hrb : r ≤ b) :
    2 * Real.arctan r - Real.arctan (2 * r) ≤
      Real.arctan a + Real.arctan b - Real.arctan (a + b) := by
  have h1 := monotoneOn_arctan_sub_arctan_add (hr.trans hrb)
    (mem_Ici.mpr hr) (mem_Ici.mpr (hr.trans hra)) hra
  have h2 := monotoneOn_arctan_sub_arctan_add hr (mem_Ici.mpr hr) (mem_Ici.mpr (hr.trans hrb)) hrb
  dsimp only at h1 h2; rw [add_comm b r, show r + r = 2 * r by ring] at h2; linarith

private lemma strict_arctan_gap_pos {r : ℝ} (hr : 0 < r) :
    0 < (2 * Real.arctan r - Real.arctan (2 * r)) / 2 := by
  have hstrict : StrictMonoOn (fun t : ℝ ↦ Real.arctan t - Real.arctan (t + r)) (Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Real.continuous_arctan.sub
        (Real.continuous_arctan.comp (continuous_id.add continuous_const))).continuousOn
      fun t ht ↦ ?_
    rw [interior_Ici] at ht; have ht0 : 0 ≤ t := ht.le
    rw [(hasDerivAt_arctan_sub_arctan_add t r).deriv]
    exact sub_pos.mpr (inv_strictAnti₀ (by positivity) (by nlinarith))
  have hcmp := hstrict (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr
  simp only [Real.arctan_zero, zero_sub, zero_add, show r + r = 2 * r by ring] at hcmp; linarith

private lemma critical_gap_bounds {R : ℝ} (hR : 0 < R) :
    let δ := (2 * Real.arctan (1 / R) - Real.arctan (2 / R)) / 2
    0 < δ ∧ δ < Real.arctan (1 / R) / 2 ∧ δ ≤ Real.pi / 2 := by
  intro δ
  have hpos : 0 < δ := by
    simpa only [δ, show 2 * (1 / R) = 2 / R by ring] using
      strict_arctan_gap_pos (div_pos one_pos hR)
  have harc_lt : Real.arctan (1 / R) < Real.arctan (2 / R) :=
    Real.arctan_lt_arctan_iff.mpr (div_lt_div_of_pos_right one_lt_two hR)
  have hlt_half : δ < Real.arctan (1 / R) / 2 := by dsimp only [δ]; linarith
  exact ⟨hpos, hlt_half, hlt_half.le.trans (by linarith [Real.arctan_lt_pi_div_two (1 / R)])⟩

/-- Explicit critical-phase exponential concavity exponent for dimensions `3 ≤ n` and eigenvalue
bound `R`:
`yuanCriticalExponent R = yuanConcavityExponent R ((2 * arctan (1 / R) - arctan (2 / R)) / 2)`. -/
@[expose] def yuanCriticalExponent (R : ℝ) : ℝ :=
  yuanConcavityExponent R ((2 * Real.arctan (1 / R) - Real.arctan (2 / R)) / 2)

/-- Definitional unfolding of `yuanCriticalExponent`. -/
theorem yuanCriticalExponent_def (R : ℝ) :
    yuanCriticalExponent R =
      yuanConcavityExponent R ((2 * Real.arctan (1 / R) - Real.arctan (2 / R)) / 2) := rfl

/-- Nonnegativity of `yuanCriticalExponent R` for `0 ≤ R`. -/
theorem yuanCriticalExponent_nonneg {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ yuanCriticalExponent R := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · rw [yuanCriticalExponent_def, yuanConcavityExponent_def]; simp
  · obtain ⟨hδ0, _, hδ_le⟩ := critical_gap_bounds hR_pos
    rw [yuanCriticalExponent_def]; exact yuanConcavityExponent_nonneg hR_pos.le hδ0 hδ_le

/-- Positivity of `yuanCriticalExponent R` for `0 < R`. -/
theorem yuanCriticalExponent_pos {R : ℝ} (hR : 0 < R) :
    0 < yuanCriticalExponent R := by
  obtain ⟨hδ0, _, hδ_le⟩ := critical_gap_bounds hR
  rw [yuanCriticalExponent_def]; exact yuanConcavityExponent_pos hR hδ0 hδ_le

private lemma sum_compl_two_arctan_le {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {lam : Fin n → ℝ} (hlam_bd : ∀ i : Fin n, |lam i| ≤ R) {a b : Fin n} (hab : a ≠ b) :
    ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b, Real.arctan (lam j) ≤
      ((n : ℝ) - 2) * (Real.pi / 2 - Real.arctan (1 / R)) := by
  have hcard : (((Finset.univ : Finset (Fin n)).erase a).erase b).card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
  have hinv_R : Real.arctan (1 / R) = Real.pi / 2 - Real.arctan R := by
    simpa only [one_div] using Real.arctan_inv_of_pos hR
  calc ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b, Real.arctan (lam j)
      ≤ ∑ _j ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b,
          (Real.pi / 2 - Real.arctan (1 / R)) :=
        Finset.sum_le_sum fun j _ ↦ by
          linarith [Real.arctan_mono ((le_abs_self _).trans (hlam_bd j))]
    _ = ((n : ℝ) - 2) * (Real.pi / 2 - Real.arctan (1 / R)) := by
        simp [hcard, Nat.cast_sub hn]; ring

private lemma sum_inv_mul_le_one_of_critical_phase_sub {n : ℕ} (hn : 3 ≤ n) {R ε : ℝ}
    (hR : 0 < R) (hε_le : ε ≤ (2 * Real.arctan (1 / R) - Real.arctan (2 / R)) / 2)
    {lam : Fin n → ℝ} (hlam_bd : ∀ i : Fin n, |lam i| ≤ R)
    (hphase : ((n : ℝ) - 2) * (Real.pi / 2) - ε ≤ ∑ i : Fin n, Real.arctan (lam i))
    {k : Fin n} (hk : lam k < 0) :
    let δ₀ := (2 * Real.arctan (1 / R) - Real.arctan (2 / R)) / 2
    (∀ i : Fin n, i ≠ k → 0 < lam i ∧ 0 ≤ lam k + lam i) ∧
    (|lam k| + Real.sin δ₀) * ∑ i ∈ (Finset.univ : Finset (Fin n)).erase k, (lam i)⁻¹ ≤
      1 - |lam k| * Real.sin δ₀ := by
  intro δ₀
  obtain ⟨hδ0_pos, hδ0_lt_half, hδ0_le⟩ := critical_gap_bounds hR
  change 0 < δ₀ at hδ0_pos; change δ₀ < Real.arctan (1 / R) / 2 at hδ0_lt_half
  change δ₀ ≤ Real.pi / 2 at hδ0_le
  have hε_δ : ε ≤ δ₀ := hε_le
  have harc_R_pos : 0 < Real.arctan (1 / R) := Real.arctan_pos.mpr (by positivity)
  have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hε_lt_excl : ε < ((n : ℝ) - 2) * Real.arctan (1 / R) := by
    have h2 : Real.arctan (1 / R) ≤ ((n : ℝ) - 2) * Real.arctan (1 / R) :=
      le_mul_of_one_le_left harc_R_pos.le hn2_ge1
    linarith [hδ0_lt_half, harc_R_pos]
  have hsplit_pair : ∀ j : Fin n, j ≠ k → ∑ i : Fin n, Real.arctan (lam i) =
      Real.arctan (lam k) + Real.arctan (lam j) +
        ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase k).erase j, Real.arctan (lam i) :=
    fun j hjk ↦ by
    have h1 := (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i ↦ Real.arctan (lam i)) (Finset.mem_univ k)).symm
    have h2 := (Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase k)
      (fun i ↦ Real.arctan (lam i)) (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)).symm
    linarith
  have hpos_other : ∀ i : Fin n, i ≠ k → 0 < lam i := fun i hik ↦ by
    by_contra hle; push Not at hle
    have hrest := sum_compl_two_arctan_le (by omega : 2 ≤ n) hR hlam_bd hik.symm
    have harc_k : Real.arctan (lam k) ≤ 0 := (Real.arctan_mono hk.le).trans_eq Real.arctan_zero
    have harc_i : Real.arctan (lam i) ≤ 0 := (Real.arctan_mono hle).trans_eq Real.arctan_zero
    linarith [hsplit_pair i hik]
  have hpair_add : ∀ j : Fin n, j ≠ k → 0 ≤ lam k + lam j := fun j hjk ↦ by
    have hrest := sum_compl_two_arctan_le (by omega : 2 ≤ n) hR hlam_bd hjk.symm
    have hpair_arc : 0 ≤ Real.arctan (lam k) + Real.arctan (lam j) := by
      linarith [hsplit_pair j hjk]
    simpa only [Real.sin_zero] using sin_le_add_of_le_arctan_add le_rfl (by positivity) hpair_arc
  refine ⟨fun i hik ↦ ⟨hpos_other i hik, hpair_add i hik⟩, ?_⟩
  let s : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase k
  have hcard_s : s.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  obtain ⟨p, hp_s, q, hq_s, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  have hpk : p ≠ k := (Finset.mem_erase.mp hp_s).1
  have hqk : q ≠ k := (Finset.mem_erase.mp hq_s).1
  let s' : Finset (Fin n) := (s.erase p).erase q
  set Sinv : ℝ := ∑ i ∈ s, (lam i)⁻¹
  have hSinv_pos : 0 < Sinv :=
    Finset.sum_pos (fun i hi ↦ inv_pos.mpr (hpos_other i (Finset.mem_erase.mp hi).1)) ⟨p, hp_s⟩
  have hSinv_split : Sinv = ((lam p)⁻¹ + (lam q)⁻¹) + ∑ i ∈ s', (lam i)⁻¹ := by
    have h1 := (Finset.add_sum_erase s (fun i ↦ (lam i)⁻¹) hp_s).symm
    have h2 := (Finset.add_sum_erase (s.erase p) (fun i ↦ (lam i)⁻¹)
      (Finset.mem_erase.mpr ⟨hpq.symm, hq_s⟩)).symm
    rw [show Sinv = ∑ i ∈ s, (lam i)⁻¹ from rfl]; linarith
  have hp_inv_ge : 1 / R ≤ (lam p)⁻¹ :=
    one_div R ▸ inv_anti₀ (hpos_other p hpk) ((le_abs_self _).trans (hlam_bd p))
  have hq_inv_ge : 1 / R ≤ (lam q)⁻¹ :=
    one_div R ▸ inv_anti₀ (hpos_other q hqk) ((le_abs_self _).trans (hlam_bd q))
  have hs'_nn : ∀ i ∈ s', 0 ≤ (lam i)⁻¹ := fun i hi ↦ (inv_pos.mpr (hpos_other i
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1)).le
  set α : ℝ := Real.arctan |lam k|
  set β : ℝ := Real.arctan Sinv
  have hgap2 : 2 * δ₀ ≤ Real.arctan (lam p)⁻¹ + Real.arctan (lam q)⁻¹ -
      Real.arctan ((lam p)⁻¹ + (lam q)⁻¹) := by
    have h := arctan_sub_arctan_add_ge_of_le (by positivity : 0 ≤ 1 / R) hp_inv_ge hq_inv_ge
    rw [show 2 * (1 / R) = 2 / R by ring] at h; dsimp only [δ₀]; linarith
  have hsum_inv_split : ∑ i ∈ s, Real.arctan (lam i)⁻¹ =
      Real.arctan (lam p)⁻¹ + Real.arctan (lam q)⁻¹ + ∑ i ∈ s', Real.arctan (lam i)⁻¹ := by
    have h1 := (Finset.add_sum_erase s (fun i ↦ Real.arctan (lam i)⁻¹) hp_s).symm
    have h2 := (Finset.add_sum_erase (s.erase p) (fun i ↦ Real.arctan (lam i)⁻¹)
      (Finset.mem_erase.mpr ⟨hpq.symm, hq_s⟩)).symm
    linarith
  have hβ_le_sum : β ≤ ∑ i ∈ s, Real.arctan (lam i)⁻¹ - 2 * δ₀ := by
    dsimp only [β]; rw [hSinv_split]
    have hsub1 := arctan_add_le_of_nonneg (add_nonneg (inv_pos.mpr (hpos_other p hpk)).le
      (inv_pos.mpr (hpos_other q hqk)).le) (Finset.sum_nonneg hs'_nn)
    have hsub2 := arctan_finset_sum_le s' (fun i ↦ (lam i)⁻¹) hs'_nn
    linarith
  have hcompl : ∑ i ∈ s, Real.arctan (lam i)⁻¹ =
      ((n : ℝ) - 1) * (Real.pi / 2) - ∑ i ∈ s, Real.arctan (lam i) := by
    rw [Finset.sum_congr rfl fun i hi ↦ Real.arctan_inv_of_pos
        (hpos_other i (Finset.mem_erase.mp hi).1),
      Finset.sum_sub_distrib, Finset.sum_const, hcard_s, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsplit_all : ∑ i : Fin n, Real.arctan (lam i) =
      Real.arctan (lam k) + ∑ i ∈ s, Real.arctan (lam i) :=
    (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i ↦ Real.arctan (lam i)) (Finset.mem_univ k)).symm
  have hα_eq : Real.arctan (lam k) = -α := by
    rw [show lam k = -|lam k| by rw [abs_of_neg hk, neg_neg], Real.arctan_neg]
  have hsum_inv_angle : β ≤ Real.pi / 2 - α - δ₀ := by linarith
  have hα_pos : 0 < α := Real.arctan_pos.mpr (abs_pos.mpr hk.ne)
  have hβ_pos : 0 < β := Real.arctan_pos.mpr hSinv_pos
  have hcos_nonneg : 0 ≤ Real.cos (α + β + δ₀) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [hsum_inv_angle]⟩
  have hcos_ab_nonneg : 0 ≤ Real.cos (α + β) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [hsum_inv_angle]⟩
  have hcosα_pos : 0 < Real.cos α := Real.cos_arctan_pos |lam k|
  have hcosβ_pos : 0 < Real.cos β := Real.cos_arctan_pos Sinv
  have hexp := Real.cos_add (α + β) δ₀
  have hle_cos1 := mul_le_of_le_one_right hcos_ab_nonneg (Real.cos_le_one δ₀)
  have hsin_le_cos : Real.sin (α + β) * Real.sin δ₀ ≤ Real.cos (α + β) := by linarith
  have htan_α : Real.sin α / Real.cos α = |lam k| := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have htan_β : Real.sin β / Real.cos β = Sinv := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hdiv_sin : Real.sin (α + β) / (Real.cos α * Real.cos β) = |lam k| + Sinv := by
    rw [Real.sin_add, ← htan_α, ← htan_β]; field_simp [hcosα_pos.ne', hcosβ_pos.ne']
  have hdiv_cos : Real.cos (α + β) / (Real.cos α * Real.cos β) = 1 - |lam k| * Sinv := by
    rw [Real.cos_add, ← htan_α, ← htan_β]; field_simp [hcosα_pos.ne', hcosβ_pos.ne']
  have hdiv_ineq : (Real.sin (α + β) / (Real.cos α * Real.cos β)) * Real.sin δ₀ ≤
      Real.cos (α + β) / (Real.cos α * Real.cos β) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsin_le_cos (mul_pos hcosα_pos hcosβ_pos).le
  rw [hdiv_sin, hdiv_cos] at hdiv_ineq
  have hsin_nn : 0 ≤ Real.sin δ₀ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0_pos.le (by linarith [Real.pi_pos])
  linarith [hdiv_ineq, hsin_nn]

private lemma sq_sum_le_sum_inv_mul_sum_sq {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, d i) ^ 2 ≤ (∑ i ∈ s, (w i)⁻¹) * ∑ i ∈ s, w i * (d i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (w i)⁻¹) (fun i ↦ Real.sqrt (w i) * d i)
  have hlhs : ∑ i ∈ s, Real.sqrt (w i)⁻¹ * (Real.sqrt (w i) * d i) = ∑ i ∈ s, d i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Real.sqrt_inv, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw i hi)).ne', one_mul]
  have hr1 : ∑ i ∈ s, (Real.sqrt (w i)⁻¹) ^ 2 = ∑ i ∈ s, (w i)⁻¹ :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (inv_pos.mpr (hw i hi)).le
  have hr2 : ∑ i ∈ s, (Real.sqrt (w i) * d i) ^ 2 = ∑ i ∈ s, w i * (d i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  rwa [hlhs, hr1, hr2] at hcs

private lemma yuan_critical_quadratic_nonneg {n : ℕ} (hn : 3 ≤ n) {R ε μ : ℝ}
    (hR : 0 < R) (hε_le : ε ≤ (2 * Real.arctan (1 / R) - Real.arctan (2 / R)) / 2)
    (hμ : yuanCriticalExponent R ≤ μ)
    {lam : Fin n → ℝ} (hlam_bd : ∀ i : Fin n, |lam i| ≤ R)
    (hphase : ((n : ℝ) - 2) * (Real.pi / 2) - ε ≤ ∑ i : Fin n, Real.arctan (lam i))
    (H : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ μ * (∑ i : Fin n, H i i / (1 + lam i ^ 2)) ^ 2 +
      ∑ i : Fin n, ∑ j : Fin n,
        (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2 := by
  let δ₀ : ℝ := (2 * Real.arctan (1 / R) - Real.arctan (2 / R)) / 2
  obtain ⟨hδ0_pos, _, hδ0_le⟩ := critical_gap_bounds hR
  change 0 < δ₀ at hδ0_pos; change δ₀ ≤ Real.pi / 2 at hδ0_le
  have hsin_pos : 0 < Real.sin δ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0_pos (by linarith [Real.pi_pos])
  have hμ_nn : 0 ≤ μ := (yuanCriticalExponent_nonneg hR.le).trans hμ
  let d : Fin n → ℝ := fun i ↦ H i i / (1 + lam i ^ 2)
  have hdiag_le : (∀ i j : Fin n, i ≠ j → 0 ≤ lam i + lam j) →
      ∑ i : Fin n, 2 * lam i * (d i) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n,
          (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2 := fun hoff ↦
    Finset.sum_le_sum fun i _ ↦ by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ i)]
      have hdiag_eq : 2 * lam i * (d i) ^ 2 =
          (lam i + lam i) / ((1 + lam i ^ 2) * (1 + lam i ^ 2)) * (H i i) ^ 2 := by
        dsimp only [d]; have hden : (1 + lam i ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hden]; ring
      rw [← hdiag_eq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj ↦
        mul_nonneg (div_nonneg (hoff i j (Finset.mem_erase.mp hj).1.symm) (by positivity))
          (sq_nonneg _))
  by_cases hall : ∀ i : Fin n, 0 ≤ lam i
  · exact (add_nonneg (mul_nonneg hμ_nn (sq_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ by positivity [hall i])).trans
      (add_le_add le_rfl (hdiag_le fun i j _ ↦ add_nonneg (hall i) (hall j)))
  · push Not at hall; obtain ⟨k, hk⟩ := hall
    obtain ⟨hother, hinv_bd⟩ :=
      sum_inv_mul_le_one_of_critical_phase_sub hn hR hε_le hlam_bd hphase hk
    have hoff : ∀ i j : Fin n, i ≠ j → 0 ≤ lam i + lam j := fun i j hij ↦ by
      by_cases hik : i = k
      · subst hik; exact (hother j hij.symm).2
      · by_cases hjk : j = k
        · subst hjk; rw [add_comm]; exact (hother i hik).2
        · exact add_nonneg (hother i hik).1.le (hother j hjk).1.le
    suffices hdiag_goal : 0 ≤ μ * (∑ i : Fin n, d i) ^ 2 + ∑ i : Fin n, 2 * lam i * (d i) ^ 2 from
      hdiag_goal.trans (add_le_add le_rfl (hdiag_le hoff))
    let s : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase k
    have hw_pos : ∀ i ∈ s, 0 < lam i := fun i hi ↦ (hother i (Finset.mem_erase.mp hi).1).1
    have hcs := sq_sum_le_sum_inv_mul_sum_sq s lam d hw_pos
    set σ : ℝ := ∑ i : Fin n, d i; set S : ℝ := ∑ i ∈ s, d i
    have hdk : d k = σ - S := by
      linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin n)) d (Finset.mem_univ k)]
    have hS_bound : (|lam k| + Real.sin δ₀) * S ^ 2 ≤ ∑ i ∈ s, lam i * (d i) ^ 2 := by
      have h1_le : (|lam k| + Real.sin δ₀) * ∑ i ∈ s, (lam i)⁻¹ ≤ 1 :=
        hinv_bd.trans (by nlinarith [abs_nonneg (lam k), hsin_pos.le])
      refine (mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ |lam k| + Real.sin δ₀)).trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left
        (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_pos i hi).le (sq_nonneg _)) h1_le
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i ↦ 2 * lam i * (d i) ^ 2) (Finset.mem_univ k)).symm
    have hs_eq : ∑ i ∈ s, 2 * lam i * (d i) ^ 2 = 2 * ∑ i ∈ s, lam i * (d i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hlk : lam k = -|lam k| := by rw [abs_of_neg hk, neg_neg]
    have hμ_low : 2 * |lam k| + 2 * |lam k| ^ 2 / Real.sin δ₀ ≤ μ := by
      refine le_trans ?_ hμ; rw [yuanCriticalExponent_def, yuanConcavityExponent_def]
      exact add_le_add (by linarith [hlam_bd k]) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hlam_bd k) 2) (by norm_num))
        hsin_pos.le)
    have hsq_id : μ * σ ^ 2 + 2 * (-|lam k|) * (σ - S) ^ 2 +
        2 * ((|lam k| + Real.sin δ₀) * S ^ 2) =
        2 * Real.sin δ₀ * (S + (|lam k| / Real.sin δ₀) * σ) ^ 2 +
          (μ - (2 * |lam k| + 2 * |lam k| ^ 2 / Real.sin δ₀)) * σ ^ 2 := by
      field_simp [hsin_pos.ne']; ring
    have hquad_nn : 0 ≤ μ * σ ^ 2 + 2 * (-|lam k|) * (σ - S) ^ 2 +
        2 * ((|lam k| + Real.sin δ₀) * S ^ 2) := by
      rw [hsq_id]; exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hμ_low) (sq_nonneg _))
    rw [hsplit, hs_eq, hlk, hdk]; linarith [hS_bound, hquad_nn]

end CriticalEigenvalueGap

/-! ### 2. Concavity on the Bounded Critical Cone (`3 ≤ n`) -/

section CriticalMatrixConcavity

private lemma eigenvalue_eq_rayleigh_symm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    let hS := isHermitian_coefficientSymmetricPart M
    ‖hS.eigenvectorBasis i‖ = 1 ∧
      hS.eigenvalues i =
        ⟪hS.eigenvectorBasis i, (coefficientSymmetricPart M).toEuclideanLin
          (hS.eigenvectorBasis i)⟫_ℝ := by
  intro hS; have hn : ‖hS.eigenvectorBasis i‖ = 1 := hS.eigenvectorBasis.orthonormal.1 i
  refine ⟨hn, ?_⟩
  rw [hS.toEuclideanLin_eigenvectorBasis i, RCLike.ofReal_real_eq_id, id_eq,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]

private lemma rayleigh_abs_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    {b : ℝ} (hBeig : ∀ j : Fin n, |hB.eigenvalues j| ≤ b) (v : EuclideanSpace ℝ (Fin n)) :
    |⟪v, B.toEuclideanLin v⟫_ℝ| ≤ b * ‖v‖ ^ 2 := by
  have hv_exp : v = ∑ j : Fin n, ⟪hB.eigenvectorBasis j, v⟫_ℝ • hB.eigenvectorBasis j :=
    (hB.eigenvectorBasis.sum_repr' v).symm
  have hparseval : ∑ j : Fin n, ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖ ^ 2 = ‖v‖ ^ 2 :=
    hB.eigenvectorBasis.sum_sq_norm_inner_right v
  conv_lhs => rw [hv_exp, hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  calc |∑ j : Fin n, hB.eigenvalues j * ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖ ^ 2|
      ≤ ∑ j : Fin n, |hB.eigenvalues j * ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖ ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |hB.eigenvalues j| * ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖)]
    _ ≤ ∑ j : Fin n, b * ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hBeig j) (sq_nonneg _)
    _ = b * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, hparseval]

private lemma spectral_add_smul_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) (c : ℝ) :
    M + c • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ hM.eigenvalues i + c) *
        (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hM.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem
  have hd_const : Matrix.diagonal (fun _ : Fin n ↦ c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext p q; by_cases hpq : p = q <;> simp [hpq]
  have h1U : c • (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ : Fin n ↦ c) * Uᵀ := by
    rw [hd_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  calc M + c • (1 : Matrix (Fin n) (Fin n) ℝ)
      = U * Matrix.diagonal hM.eigenvalues * Uᵀ +
          U * Matrix.diagonal (fun _ : Fin n ↦ c) * Uᵀ := congrArg₂ (· + ·) hspec h1U
    _ = U * (Matrix.diagonal hM.eigenvalues + Matrix.diagonal (fun _ : Fin n ↦ c)) * Uᵀ := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
    _ = U * Matrix.diagonal (fun i ↦ hM.eigenvalues i + c) * Uᵀ := by rw [Matrix.diagonal_add]

private lemma deriv2_neg_exp_lagrangianPhase_nonpos_of_critical {n : ℕ} (hn : 3 ≤ n)
    {R ε μ : ℝ} (hR : 0 < R) (hε_le : ε ≤ (2 * Real.arctan (1 / R) - Real.arctan (2 / R)) / 2)
    (hμ : yuanCriticalExponent R ≤ μ)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_bd : ∀ i : Fin n, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R)
    (hM_phase : ((n : ℝ) - 2) * (Real.pi / 2) - ε ≤ lagrangianPhase M)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    deriv (deriv (fun t : ℝ ↦ -Real.exp (-μ * lagrangianPhase (M + t • H)))) 0 ≤ 0 := by
  let φ : ℝ → ℝ := fun t ↦ lagrangianPhase (M + t • H)
  have hφ_c2 : ContDiff ℝ 2 φ :=
    (contDiff_lagrangianPhase.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hφ_d1 : ∀ t : ℝ, HasDerivAt φ (deriv φ t) t := fun t ↦
    (hφ_c2.differentiable (by norm_num)) t |>.hasDerivAt
  have hφ_d2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
    ((contDiff_succ_iff_deriv.mp hφ_c2).2.2.differentiable one_ne_zero 0).hasDerivAt
  let ψ : ℝ → ℝ := fun t ↦ -Real.exp (-μ * φ t)
  have hψ_d1 : ∀ t : ℝ, HasDerivAt ψ (μ * Real.exp (-μ * φ t) * deriv φ t) t := fun t ↦ by
    have h1 := ((hφ_d1 t).const_mul (-μ)).exp.neg; convert h1 using 1; ring
  have hψ_d2 : HasDerivAt (deriv ψ)
      (-μ * Real.exp (-μ * φ 0) * (μ * (deriv φ 0) ^ 2 - deriv (deriv φ) 0)) 0 := by
    rw [show deriv ψ = fun t ↦ μ * Real.exp (-μ * φ t) * deriv φ t from
      funext fun t ↦ (hψ_d1 t).deriv]
    convert ((((hφ_d1 0).const_mul (-μ)).exp).const_mul μ).mul hφ_d2 using 1; ring
  change deriv (deriv ψ) 0 ≤ 0; rw [hψ_d2.deriv]
  have hμ_nn : 0 ≤ μ := (yuanCriticalExponent_nonneg hR.le).trans hμ
  set hM := isHermitian_coefficientSymmetricPart M
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hM.eigenvectorUnitary
  set Hs : Matrix (Fin n) (Fin n) ℝ := Uᵀ * coefficientSymmetricPart H * U
  have hd1_eq : deriv φ 0 = ∑ i : Fin n, Hs i i / (1 + hM.eigenvalues i ^ 2) := by
    have hUU : U * Uᵀ = 1 := by
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
    have hspec : coefficientSymmetricPart M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem
    have hHs_conj : coefficientSymmetricPart H = U * Hs * Uᵀ := by
      calc coefficientSymmetricPart H = (U * Uᵀ) * coefficientSymmetricPart H * (U * Uᵀ) := by
            rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = U * Hs * Uᵀ := by simp [Hs, Matrix.mul_assoc]
    have hfun_eq : φ = fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal hM.eigenvalues + t • Hs) :=
      funext fun t ↦ by
        have hsym_lin : coefficientSymmetricPart (M + t • H) =
            U * (Matrix.diagonal hM.eigenvalues + t • Hs) * Uᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hspec, ← hHs_conj]
          ext i j; simp only [coefficientSymmetricPart_apply, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul]; ring
        dsimp only [φ]; rw [← lagrangianPhase_coefficientSymmetricPart (M + t • H), hsym_lin,
          lagrangianPhase_conj_orthogonal _ U hUU]
    rw [hfun_eq]; exact (hasDerivAt_lagrangianPhase_diagonal hM.eigenvalues Hs).deriv
  have hd2_eq : deriv (deriv φ) 0 =
      -∑ i : Fin n, ∑ j : Fin n,
        (hM.eigenvalues i + hM.eigenvalues j) /
          ((1 + hM.eigenvalues i ^ 2) * (1 + hM.eigenvalues j ^ 2)) * (Hs i j) ^ 2 :=
    secondDeriv_lagrangianPhase_eq_spectral M H
  have hphase_eig : ((n : ℝ) - 2) * (Real.pi / 2) - ε ≤
      ∑ i : Fin n, Real.arctan (hM.eigenvalues i) := by
    rwa [← lagrangianPhase_coefficientSymmetricPart M, lagrangianPhase_eq_sum_eigenvalues hM]
      at hM_phase
  have hbrack_nn : 0 ≤ μ * (deriv φ 0) ^ 2 - deriv (deriv φ) 0 := by
    rw [hd1_eq, hd2_eq, sub_neg_eq_add]
    exact yuan_critical_quadratic_nonneg hn hR hε_le hμ hM_bd hphase_eig Hs
  have hnonneg : 0 ≤ μ * Real.exp (-μ * φ 0) * (μ * (deriv φ 0) ^ 2 - deriv (deriv φ) 0) :=
    mul_nonneg (mul_nonneg hμ_nn (Real.exp_pos _).le) hbrack_nn
  linarith

private lemma concaveOn_of_line_deriv2_nonpos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : Set V} (hD : Convex ℝ D) {g : V → ℝ}
    (hc2 : ∀ x ∈ D, ∀ y ∈ D, ContDiff ℝ 2 (fun t : ℝ ↦ g (x + t • (y - x))))
    (hd2 : ∀ x ∈ D, ∀ v : V, deriv (deriv (fun t : ℝ ↦ g (x + t • v))) 0 ≤ 0) :
    ConcaveOn ℝ D g := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hf_c2 : ContDiff ℝ 2 f := hc2 x hx y hy
  have hf_d1 : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have hf_d2 : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp hf_c2).2.2.differentiable one_ne_zero
  have hf_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) f := by
    refine concaveOn_of_deriv2_nonpos' (convex_Icc 0 1) hf_d1.differentiableOn
      hf_d2.differentiableOn fun t₀ ht₀ ↦ ?_
    have hshift : (fun s : ℝ ↦ f (t₀ + s)) =
        fun s : ℝ ↦ g ((x + t₀ • (y - x)) + s • (y - x)) := funext fun s ↦ by
      dsimp only [f]; congr 1; rw [add_smul, add_assoc]
    have hd1_shift : ∀ s : ℝ, deriv (fun u : ℝ ↦ f (t₀ + u)) s = deriv f (t₀ + s) := fun s ↦ by
      have hc := HasDerivAt.comp s (hf_d1 (t₀ + s)).hasDerivAt ((hasDerivAt_id s).const_add t₀)
      rw [mul_one] at hc; exact hc.deriv
    have hd2_shift : deriv (deriv (fun u : ℝ ↦ f (t₀ + u))) 0 = deriv (deriv f) t₀ := by
      rw [funext hd1_shift]
      have hc := HasDerivAt.comp (0 : ℝ) (hf_d2 (t₀ + 0)).hasDerivAt
        ((hasDerivAt_id (0 : ℝ)).const_add t₀)
      rw [add_zero, mul_one] at hc; exact hc.deriv
    have hmem_t₀ : x + t₀ • (y - x) ∈ D := by
      rw [show x + t₀ • (y - x) = (1 - t₀) • x + t₀ • y by rw [sub_smul, one_smul, smul_sub]; abel]
      exact hD hx hy (sub_nonneg.mpr ht₀.2) ht₀.1 (by ring)
    change deriv (deriv f) t₀ ≤ 0; rw [← hd2_shift, hshift]
    exact hd2 (x + t₀ • (y - x)) hmem_t₀ (y - x)
  have hseg := hf_conc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have hb_pt : f (a • (0 : ℝ) + b • (1 : ℝ)) = g (a • x + b • y) := by
    dsimp only [f]; congr 1
    rw [show a • (0 : ℝ) + b • (1 : ℝ) = b by simp,
      show x + b • (y - x) = (1 - b) • x + b • y by rw [sub_smul, one_smul, smul_sub]; abel,
      show 1 - b = a by linarith]
  rwa [show f 0 = g x by simp [f], show f 1 = g y by simp [f], hb_pt] at hseg

private lemma convex_eigenvalues_le {n : ℕ} (R : ℝ) :
    Convex ℝ {M : Matrix (Fin n) (Fin n) ℝ |
      ∀ i : Fin n, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R} := by
  intro M₀ hM₀ M₁ hM₁ a b ha hb hab i
  set hS := isHermitian_coefficientSymmetricPart (a • M₀ + b • M₁)
  have hlin : coefficientSymmetricPart (a • M₀ + b • M₁) =
      a • coefficientSymmetricPart M₀ + b • coefficientSymmetricPart M₁ := by
    ext p q; simp only [coefficientSymmetricPart_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  obtain ⟨hv_norm, hRayleigh⟩ := eigenvalue_eq_rayleigh_symm (a • M₀ + b • M₁) i
  set v := hS.eigenvectorBasis i
  have h0 := rayleigh_abs_le _ (isHermitian_coefficientSymmetricPart M₀) hM₀ v
  have h1 := rayleigh_abs_le _ (isHermitian_coefficientSymmetricPart M₁) hM₁ v
  rw [hv_norm, one_pow, mul_one] at h0 h1
  rw [hRayleigh, hlin, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc |a * ⟪v, (coefficientSymmetricPart M₀).toEuclideanLin v⟫_ℝ +
          b * ⟪v, (coefficientSymmetricPart M₁).toEuclideanLin v⟫_ℝ|
      ≤ a * |⟪v, (coefficientSymmetricPart M₀).toEuclideanLin v⟫_ℝ| +
          b * |⟪v, (coefficientSymmetricPart M₁).toEuclideanLin v⟫_ℝ| := by
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
          abs_add_le (a * ⟪v, (coefficientSymmetricPart M₀).toEuclideanLin v⟫_ℝ)
            (b * ⟪v, (coefficientSymmetricPart M₁).toEuclideanLin v⟫_ℝ)
    _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left h0 ha)
        (mul_le_mul_of_nonneg_left h1 hb)
    _ = R := by rw [← add_mul, hab, one_mul]

/-- **Yuan's critical-phase (`δ = 0`) exponential concavity theorem in dimensions `3 ≤ n`**:
for `3 ≤ n`, `0 ≤ R`, and `yuanCriticalExponent R ≤ μ`, the bounded critical cone
`{M | (∀ i, |λ_i(M_sym)| ≤ R) ∧ ((n : ℝ) - 2) * (π / 2) ≤ lagrangianPhase M}`
is convex and `M ↦ -Real.exp (-μ * lagrangianPhase M)` is concave on it. -/
theorem concaveOn_neg_exp_lagrangianPhase_critical_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {R μ : ℝ} (hR : 0 ≤ R) (hμ : yuanCriticalExponent R ≤ μ) :
    ConcaveOn ℝ
      {M : Matrix (Fin n) (Fin n) ℝ |
        (∀ i : Fin n, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R) ∧
        ((n : ℝ) - 2) * (Real.pi / 2) ≤ lagrangianPhase M}
      (fun M ↦ -Real.exp (-μ * lagrangianPhase M)) := by
  have hconv : Convex ℝ
      {M : Matrix (Fin n) (Fin n) ℝ |
        (∀ i : Fin n, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R) ∧
        ((n : ℝ) - 2) * (Real.pi / 2) ≤ lagrangianPhase M} := by
    rw [Set.ofPred_and]
    exact (convex_eigenvalues_le R).inter
      (convex_superlevel_lagrangianPhase (by omega : 2 ≤ n) le_rfl)
  rcases hR.eq_or_lt with rfl | hR_pos
  · refine ⟨hconv, fun M hM ↦ ?_⟩; exfalso
    have h0 : lagrangianPhase M = 0 := by
      rw [← lagrangianPhase_coefficientSymmetricPart M,
        lagrangianPhase_eq_sum_eigenvalues (isHermitian_coefficientSymmetricPart M)]
      simp [fun i ↦ abs_nonpos_iff.mp (hM.1 i)]
    have hge : Real.pi / 2 ≤ ((n : ℝ) - 2) * (Real.pi / 2) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    linarith [hM.2, Real.pi_pos]
  · refine concaveOn_of_line_deriv2_nonpos hconv (fun M _ N _ ↦ ?_) (fun M hM H ↦ ?_)
    · have hφ : ContDiff ℝ 2 (fun t : ℝ ↦ lagrangianPhase (M + t • (N - M))) :=
        (contDiff_lagrangianPhase.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
          (contDiff_const.add (contDiff_id.smul contDiff_const))
      exact ((contDiff_const.mul hφ).exp).neg
    · obtain ⟨hδ0, _, _⟩ := critical_gap_bounds hR_pos
      exact deriv2_neg_exp_lagrangianPhase_nonpos_of_critical hn hR_pos hδ0.le hμ
        hM.1 (by simpa only [sub_zero] using hM.2) H

end CriticalMatrixConcavity

/-! ### 3. Open Convex Thickening, Uniform Ellipticity, and Critical Evans–Krylov Regularity -/

section CriticalEvansKrylov

private lemma isBoundedLinearMap_bilinToMatrix {n : ℕ} :
    @IsBoundedLinearMap ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (Matrix (Fin n) (Fin n) ℝ) _
      NormedAddCommGroup.toSeminormedAddCommGroup NormedSpace.toModule
      NormedAddCommGroup.toSeminormedAddCommGroup NormedSpace.toModule
      (fun A ↦ bilinToMatrix A) :=
  { map_add := bilinToMatrix.map_add
    map_smul := bilinToMatrix.map_smul
    bound := ⟨1, one_pos, fun B ↦ by simpa using norm_bilinToMatrix_le B⟩ }

private lemma contDiff_lagrangianPhase_bilinToMatrix {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ lagrangianPhase (bilinToMatrix B)) :=
  contDiff_lagrangianPhase.comp isBoundedLinearMap_bilinToMatrix.contDiff

private lemma fderiv_lagrangianPhase_eq_spectral {n : ℕ} (M H : Matrix (Fin n) (Fin n) ℝ) :
    let hM := isHermitian_coefficientSymmetricPart M
    let U : Matrix (Fin n) (Fin n) ℝ := ↑hM.eigenvectorUnitary
    fderiv ℝ lagrangianPhase M H =
      ∑ k : Fin n,
        ((Uᵀ * coefficientSymmetricPart H * U) k k) / (1 + hM.eigenvalues k ^ 2) := by
  intro hM U
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := coefficientSymmetricPart
        map_add' := fun A B ↦ by
          ext i j; simp only [coefficientSymmetricPart_apply, Matrix.add_apply]; ring
        map_smul' := fun c A ↦ by
          ext i j; simp only [coefficientSymmetricPart_apply, Matrix.smul_apply,
            RingHom.id_apply, smul_eq_mul]; ring }
  have hdL := HasFDerivAt.comp M (differentiable_lagrangianPhase (L M)).hasFDerivAt L.hasFDerivAt
  have hfdL : (fderiv ℝ lagrangianPhase (L M)).comp L = fderiv ℝ lagrangianPhase M :=
    hdL.fderiv.symm.trans
      (congrArg (fun f ↦ fderiv ℝ f M) (funext lagrangianPhase_coefficientSymmetricPart))
  have hsym : fderiv ℝ lagrangianPhase M H =
      fderiv ℝ lagrangianPhase (coefficientSymmetricPart M) (coefficientSymmetricPart H) := by
    simpa [L] using (DFunLike.congr_fun hfdL H).symm
  rw [hsym, fderiv_lagrangianPhase_isHermitian hM]

private lemma bilin_gradMat_dot_eq_spectral {m : ℕ}
    (B : EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ)
    (η ξ : EuclideanSpace ℝ (Fin (m + 3))) :
    let F_op := fun A : EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ ↦ lagrangianPhase (bilinToMatrix A)
    let hM := isHermitian_coefficientSymmetricPart (bilinToMatrix B)
    let U : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ := ↑hM.eigenvectorUnitary
    η ⬝ᵥ (gradMat F_op B *ᵥ ξ) =
      ∑ k : Fin (m + 3),
        (∑ i : Fin (m + 3), η i * U i k) * (∑ j : Fin (m + 3), ξ j * U j k) /
          (1 + hM.eigenvalues k ^ 2) := by
  intro F_op hM U
  let Rηξ : EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ :=
    ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), (η i * ξ j) • basisBilin i j
  have hdot_eq : η ⬝ᵥ (gradMat F_op B *ᵥ ξ) = fderiv ℝ F_op B Rηξ := by
    simp only [dotProduct, mulVec, Rηξ, map_sum, map_smul, smul_eq_mul, gradMat_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hF_fd : fderiv ℝ F_op B Rηξ =
      fderiv ℝ lagrangianPhase (bilinToMatrix B) (bilinToMatrix Rηξ) := by
    have hcomp := (differentiable_lagrangianPhase (bilinToMatrix B)).hasFDerivAt.comp B
      (isBoundedLinearMap_bilinToMatrix.hasFDerivAt (x := B))
    rw [show F_op = lagrangianPhase ∘ (fun A ↦ bilinToMatrix A) from rfl, hcomp.fderiv]; rfl
  have hR_mat : ∀ p q : Fin (m + 3), bilinToMatrix Rηξ p q = η p * ξ q := fun p q ↦ by
    rw [bilinToMatrix_apply]
    simp only [Rηξ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, basisBilin_apply]
    have hp : ∀ i : Fin (m + 3),
        (EuclideanSpace.single p (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 3))).ofLp i =
          if i = p then 1 else 0 := fun i ↦ by rw [PiLp.ofLp_single, Pi.single_apply]
    have hq : ∀ j : Fin (m + 3),
        (EuclideanSpace.single q (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 3))).ofLp j =
          if j = q then 1 else 0 := fun j ↦ by rw [PiLp.ofLp_single, Pi.single_apply]
    simp_rw [hp, hq]; simp
  rw [hdot_eq, hF_fd, fderiv_lagrangianPhase_eq_spectral]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coefficientSymmetricPart_apply, hR_mat]
  calc ∑ i : Fin (m + 3),
          (∑ p : Fin (m + 3), U p k * ((η p * ξ i + η i * ξ p) / 2)) * U i k
      = ∑ i : Fin (m + 3), ∑ p : Fin (m + 3),
          (η p * U p k * (ξ i * U i k) + η i * U i k * (ξ p * U p k)) / 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ = ((∑ p : Fin (m + 3), η p * U p k) * (∑ i : Fin (m + 3), ξ i * U i k) +
         (∑ i : Fin (m + 3), η i * U i k) * (∑ p : Fin (m + 3), ξ p * U p k)) / 2 := by
        simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div,
          ← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ i : Fin (m + 3), η i * U i k) * (∑ j : Fin (m + 3), ξ j * U j k) := by ring

private lemma uniformElliptic_yuanTransformedOperator_three_le {m : ℕ} {R μ : ℝ} (hμ : 0 < μ) :
    let lam : ℝ := μ * Real.exp (-μ * ((m + 3 : ℝ) * (Real.pi / 2))) / (1 + R ^ 2)
    let Lam : ℝ := (m + 3 : ℝ) * μ * Real.exp (μ * ((m + 3 : ℝ) * (Real.pi / 2)))
    0 < lam ∧ lam ≤ Lam ∧
    ∀ B : EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ,
      (∀ i : Fin (m + 3),
        |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| ≤ R) →
      (∀ ξ : EuclideanSpace ℝ (Fin (m + 3)),
        lam * ‖ξ‖ ^ 2 ≤ (gradMat (yuanTransformedOperator μ) B).toQuadraticForm' ξ) ∧
      (∀ η ξ : EuclideanSpace ℝ (Fin (m + 3)),
        |η ⬝ᵥ (gradMat (yuanTransformedOperator μ) B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) := by
  intro lam Lam
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hlam_le_Lam : lam ≤ Lam := by
    dsimp only [lam, Lam]
    have hpos_arg : 0 < (m + 3 : ℝ) * (Real.pi / 2) := by positivity [Real.pi_pos]
    have hexp_le := Real.exp_le_exp.mpr
      (by nlinarith : -μ * ((m + 3 : ℝ) * (Real.pi / 2)) ≤ μ * ((m + 3 : ℝ) * (Real.pi / 2)))
    have hdiv_le : μ * Real.exp (-μ * ((m + 3 : ℝ) * (Real.pi / 2))) / (1 + R ^ 2) ≤
        μ * Real.exp (-μ * ((m + 3 : ℝ) * (Real.pi / 2))) :=
      div_le_self (by positivity) (by nlinarith)
    have hm1 : (1 : ℝ) ≤ (m + 3 : ℝ) := by norm_cast; omega
    calc μ * Real.exp (-μ * ((m + 3 : ℝ) * (Real.pi / 2))) / (1 + R ^ 2)
        ≤ 1 * (μ * Real.exp (μ * ((m + 3 : ℝ) * (Real.pi / 2)))) := by
          linarith [hdiv_le, mul_le_mul_of_nonneg_left hexp_le hμ.le]
      _ ≤ (m + 3 : ℝ) * (μ * Real.exp (μ * ((m + 3 : ℝ) * (Real.pi / 2)))) :=
          mul_le_mul_of_nonneg_right hm1 (by positivity)
      _ = (m + 3 : ℝ) * μ * Real.exp (μ * ((m + 3 : ℝ) * (Real.pi / 2))) := by ring
  refine ⟨hlam_pos, hlam_le_Lam, fun B hB_eig ↦ ?_⟩
  let F_op := fun A : EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ]
    EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ ↦ lagrangianPhase (bilinToMatrix A)
  have hF_fd : HasFDerivAt F_op (fderiv ℝ F_op B) B :=
    (contDiff_lagrangianPhase_bilinToMatrix.differentiable (by simp) B).hasFDerivAt
  have hG_fderiv : fderiv ℝ (yuanTransformedOperator μ) B =
      (μ * Real.exp (-μ * F_op B)) • fderiv ℝ F_op B := by
    have hG_eq : yuanTransformedOperator (n := m + 3) μ = -(fun A ↦ Real.exp (-μ * F_op A)) :=
      funext fun A ↦ yuanTransformedOperator_def μ A
    have h3 := (HasFDerivAt.exp (HasFDerivAt.const_mul (a := F_op) hF_fd (-μ))).neg
    rw [hG_eq, h3.fderiv]; ext H; simp only [neg_apply, smul_apply, smul_eq_mul]; ring
  have hgrad_scale : gradMat (yuanTransformedOperator μ) B =
      (μ * Real.exp (-μ * F_op B)) • gradMat F_op B := by
    ext i j; simp [gradMat_apply, hG_fderiv]
  have hF_abs : |F_op B| ≤ (m + 3 : ℝ) * (Real.pi / 2) := by
    have hup := lagrangianPhase_lt_mul_pi_div_two (by omega) (bilinToMatrix B)
    have hlo := neg_mul_pi_div_two_lt_lagrangianPhase (by omega) (bilinToMatrix B)
    rw [Nat.cast_add, Nat.cast_ofNat] at hup hlo; exact abs_le.mpr ⟨hlo.le, hup.le⟩
  set fac : ℝ := μ * Real.exp (-μ * F_op B)
  have hfac_pos : 0 < fac := by positivity
  have hfac_low : μ * Real.exp (-μ * ((m + 3 : ℝ) * (Real.pi / 2))) ≤ fac :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hF_abs).2])) hμ.le
  have hfac_high : fac ≤ μ * Real.exp (μ * ((m + 3 : ℝ) * (Real.pi / 2))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hF_abs).1])) hμ.le
  set hM := isHermitian_coefficientSymmetricPart (bilinToMatrix B)
  set U : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ := ↑hM.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
  have horth_norm : ∀ ξ : EuclideanSpace ℝ (Fin (m + 3)),
      ∑ k : Fin (m + 3), (∑ i : Fin (m + 3), ξ i * U i k) ^ 2 = ‖ξ‖ ^ 2 := fun ξ ↦ by
    have hnorm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin (m + 3), (ξ i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (ξ i) ▸ sq_abs (ξ i)
    rw [hnorm_sq]
    have hUT_sq : ∑ k : Fin (m + 3), (∑ i : Fin (m + 3), ξ i * U i k) ^ 2 =
        ∑ i : Fin (m + 3), ∑ j : Fin (m + 3), ξ i * ξ j * ∑ k : Fin (m + 3), U i k * U j k := by
      simp_rw [sq, Finset.sum_mul]
      conv_lhs => arg 2; ext k; arg 2; ext i; rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hUT_sq]
    have hrow : ∀ i j : Fin (m + 3),
        ∑ k : Fin (m + 3), U i k * U j k = if i = j then 1 else 0 := fun i j ↦ by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hUU i) j
    simp_rw [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · rw [hgrad_scale, Matrix.toQuadraticForm'_smul, smul_apply, smul_eq_mul,
      Matrix.toQuadraticForm'_apply, bilin_gradMat_dot_eq_spectral]
    have hlow_F : (1 / (1 + R ^ 2)) * ‖ξ‖ ^ 2 ≤
        ∑ k : Fin (m + 3), (∑ i : Fin (m + 3), ξ i * U i k) *
          (∑ j : Fin (m + 3), ξ j * U j k) / (1 + hM.eigenvalues k ^ 2) := by
      rw [← horth_norm ξ, one_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have heig_sq : hM.eigenvalues k ^ 2 ≤ R ^ 2 :=
        sq_abs (hM.eigenvalues k) ▸ pow_le_pow_left₀ (abs_nonneg _) (hB_eig k) 2
      rw [← div_eq_inv_mul, ← sq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    exact (show lam * ‖ξ‖ ^ 2 = (μ * Real.exp (-μ * ((m + 3 : ℝ) * (Real.pi / 2)))) *
      ((1 / (1 + R ^ 2)) * ‖ξ‖ ^ 2) by dsimp only [lam]; ring).symm ▸
      mul_le_mul hfac_low hlow_F (by positivity) hfac_pos.le
  · rw [hgrad_scale, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
      abs_of_pos hfac_pos, bilin_gradMat_dot_eq_spectral]
    have hcoord : ∀ (v : EuclideanSpace ℝ (Fin (m + 3))) (k : Fin (m + 3)),
        |∑ i : Fin (m + 3), v i * U i k| ≤ ‖v‖ := fun v k ↦ by
      have hsq_le : |∑ i : Fin (m + 3), v i * U i k| ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [sq_abs, ← horth_norm v]
        exact Finset.single_le_sum (f := fun l ↦ (∑ i : Fin (m + 3), v i * U i l) ^ 2)
          (fun l _ ↦ sq_nonneg _) (Finset.mem_univ k)
      exact (abs_le_of_sq_le_sq' hsq_le (norm_nonneg v)).2
    have hhi : |∑ k : Fin (m + 3), (∑ i : Fin (m + 3), η i * U i k) *
          (∑ j : Fin (m + 3), ξ j * U j k) / (1 + hM.eigenvalues k ^ 2)| ≤
        (m + 3 : ℝ) * ‖η‖ * ‖ξ‖ := by
      calc |∑ k : Fin (m + 3), (∑ i : Fin (m + 3), η i * U i k) *
              (∑ j : Fin (m + 3), ξ j * U j k) / (1 + hM.eigenvalues k ^ 2)|
          ≤ ∑ k : Fin (m + 3), |(∑ i : Fin (m + 3), η i * U i k) *
              (∑ j : Fin (m + 3), ξ j * U j k) / (1 + hM.eigenvalues k ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin (m + 3), (‖η‖ * ‖ξ‖) := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + hM.eigenvalues k ^ 2)]
            exact (div_le_self (by positivity) (by nlinarith)).trans
              (mul_le_mul (hcoord η k) (hcoord ξ k) (abs_nonneg _) (norm_nonneg η))
        _ = (m + 3 : ℝ) * ‖η‖ * ‖ξ‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_ofNat]; ring
    exact (mul_le_mul hfac_high hhi (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp only [Lam]; ring)

private def criticalClosedCone (m : ℕ) (R' : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ) :=
  {B | (∀ i : Fin (m + 3),
      |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| ≤ R') ∧
    ((m + 1 : ℝ) * (Real.pi / 2)) ≤ lagrangianPhase (bilinToMatrix B)}

private def criticalThickening (m : ℕ) (R' η : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ) :=
  {B | ∃ B₀ ∈ criticalClosedCone m R', dist B B₀ < η}

private lemma abs_eigenvalues_bilinToMatrix_le {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : Fin n) :
    |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| ≤ (n : ℝ) * ‖B‖ := by
  set A := bilinToMatrix B
  have hent : ∀ p q : Fin n, ‖coefficientSymmetricPart A p q‖ ≤ ‖A‖ := fun p q ↦ by
    rw [coefficientSymmetricPart_apply, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hpq : |A p q| ≤ ‖A‖ := by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm A
    have hqp : |A q p| ≤ ‖A‖ := by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm A
    linarith [abs_add_le (A p q) (A q p)]
  have h0 := (isHermitian_coefficientSymmetricPart A).abs_eigenvalues₀_le_of_entry_le hent
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i)
  have h1 : |(isHermitian_coefficientSymmetricPart A).eigenvalues i| ≤ (n : ℝ) * ‖A‖ := by
    simpa [Matrix.IsHermitian.eigenvalues, Fintype.card_fin] using h0
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_bilinToMatrix_le B) (Nat.cast_nonneg n))

private lemma perturbation_eigenvalues_and_phase {n : ℕ} {R' c : ℝ}
    (hc : 0 ≤ c) (M₀ M : Matrix (Fin n) (Fin n) ℝ)
    (hM₀_bd : ∀ i : Fin n, |(isHermitian_coefficientSymmetricPart M₀).eigenvalues i| ≤ R')
    (hΔ_bd : ∀ i : Fin n, |(isHermitian_coefficientSymmetricPart (M - M₀)).eigenvalues i| ≤ c) :
    (∀ i : Fin n, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R' + c) ∧
    lagrangianPhase M₀ - (n : ℝ) * c ≤ lagrangianPhase M := by
  set hS₀ := isHermitian_coefficientSymmetricPart M₀
  set hS := isHermitian_coefficientSymmetricPart M
  set hΔ := isHermitian_coefficientSymmetricPart (M - M₀)
  have hsplit_sym : coefficientSymmetricPart M =
      coefficientSymmetricPart M₀ + coefficientSymmetricPart (M - M₀) := by
    ext p q; simp only [coefficientSymmetricPart_apply, Matrix.add_apply, Matrix.sub_apply]; ring
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨hv_norm, hRayleigh⟩ := eigenvalue_eq_rayleigh_symm M i
    set v := hS.eigenvectorBasis i
    have h1 := rayleigh_abs_le _ hS₀ hM₀_bd v
    have h2 := rayleigh_abs_le _ hΔ hΔ_bd v
    rw [hv_norm, one_pow, mul_one] at h1 h2
    rw [hRayleigh, hsplit_sym, map_add, LinearMap.add_apply, inner_add_right]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · set U₀ : Matrix (Fin n) (Fin n) ℝ := ↑hS₀.eigenvectorUnitary
    have hUU₀ : U₀ * U₀ᵀ = 1 := by
      simpa [U₀, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hS₀.eigenvectorUnitary.prop
    have hdiag_shift : coefficientSymmetricPart M₀ - c • (1 : Matrix (Fin n) (Fin n) ℝ) =
        U₀ * Matrix.diagonal (fun i ↦ hS₀.eigenvalues i - c) * U₀ᵀ := by
      rw [sub_eq_add_neg, ← neg_smul, spectral_add_smul_one _ hS₀ (-c)]
      dsimp only [U₀]; simp_rw [← sub_eq_add_neg]
    set UΔ : Matrix (Fin n) (Fin n) ℝ := ↑hΔ.eigenvectorUnitary
    have hpsd : (coefficientSymmetricPart M -
        (coefficientSymmetricPart M₀ - c • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef := by
      have hdiff_eq : coefficientSymmetricPart M -
          (coefficientSymmetricPart M₀ - c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
          UΔ * Matrix.diagonal (fun i ↦ hΔ.eigenvalues i + c) * UΔᵀ := by
        rw [show coefficientSymmetricPart M -
            (coefficientSymmetricPart M₀ - c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
            coefficientSymmetricPart (M - M₀) + c • (1 : Matrix (Fin n) (Fin n) ℝ) by
          rw [hsplit_sym]; abel]
        exact spectral_add_smul_one _ hΔ c
      rw [hdiff_eq]
      have heig_nn : ∀ i : Fin n, 0 ≤ hΔ.eigenvalues i + c := fun i ↦ by
        linarith [neg_abs_le (hΔ.eigenvalues i), hΔ_bd i]
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (Matrix.PosSemidef.diagonal heig_nn).mul_mul_conjTranspose_same UΔ
    have hshift_herm :
        (coefficientSymmetricPart M₀ - c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      exact (coefficientSymmetricPart_isSymm M₀).sub (Matrix.isSymm_one.smul c)
    have hmono := lagrangianPhase_le_of_posSemidef_sub hshift_herm hS hpsd
    rw [lagrangianPhase_coefficientSymmetricPart] at hmono
    have hp₀ : lagrangianPhase M₀ = ∑ i : Fin n, Real.arctan (hS₀.eigenvalues i) := by
      rw [← lagrangianPhase_coefficientSymmetricPart M₀, lagrangianPhase_eq_sum_eigenvalues hS₀]
    have hpsh : lagrangianPhase (coefficientSymmetricPart M₀ - c • 1) =
        ∑ i : Fin n, Real.arctan (hS₀.eigenvalues i - c) := by
      rw [hdiag_shift, lagrangianPhase_conj_orthogonal _ U₀ hUU₀, lagrangianPhase_diagonal]
    have hsub_le : lagrangianPhase M₀ - lagrangianPhase (coefficientSymmetricPart M₀ - c • 1) ≤
        (n : ℝ) * c := by
      rw [hp₀, hpsh, ← Finset.sum_sub_distrib]
      calc ∑ i : Fin n, (Real.arctan (hS₀.eigenvalues i) - Real.arctan (hS₀.eigenvalues i - c))
          ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ ↦ by
            have hlip1 := Convex.norm_image_sub_le_of_norm_deriv_le
              (f := Real.arctan) (s := univ) (x := hS₀.eigenvalues i - c)
              (y := hS₀.eigenvalues i) (C := 1) (fun x _ ↦ Real.differentiable_arctan x)
              (fun x _ ↦ by
                rw [Real.deriv_arctan, Real.norm_of_nonneg (by positivity)]
                exact div_le_one_of_le₀ (by nlinarith) (by positivity))
              convex_univ (mem_univ _) (mem_univ _)
            rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel, one_mul,
              abs_of_nonneg hc] at hlip1
            exact (le_abs_self _).trans hlip1
        _ = (n : ℝ) * c := by simp
    linarith

private lemma convex_criticalClosedCone (m : ℕ) (R' : ℝ) :
    Convex ℝ (criticalClosedCone m R') := by
  intro B₀ hB₀ B₁ hB₁ a b ha hb hab
  have hM_eig := convex_eigenvalues_le (n := m + 3) R' hB₀.1 hB₁.1 ha hb hab
  have hM_ph := convex_superlevel_lagrangianPhase (n := m + 3) (by omega)
    (c := (m + 1 : ℝ) * (Real.pi / 2)) (by push_cast; linarith) hB₀.2 hB₁.2 ha hb hab
  change (∀ i : Fin (m + 3),
      |(isHermitian_coefficientSymmetricPart (bilinToMatrix (a • B₀ + b • B₁))).eigenvalues i| ≤
        R') ∧
    ((m + 1 : ℝ) * (Real.pi / 2)) ≤ lagrangianPhase (bilinToMatrix (a • B₀ + b • B₁))
  simpa only [map_add, map_smul] using ⟨hM_eig, hM_ph⟩

private lemma isOpen_criticalThickening (m : ℕ) (R' η : ℝ) :
    IsOpen (criticalThickening m R' η) := by
  have hU_eq : criticalThickening m R' η =
      ⋃ B₀ ∈ criticalClosedCone m R', Metric.ball B₀ η := by
    ext B
    constructor
    · rintro ⟨B₀, hB₀, hdist⟩
      exact Set.mem_iUnion₂.mpr ⟨B₀, hB₀, hdist⟩
    · intro hB
      rcases Set.mem_iUnion₂.mp hB with ⟨B₀, hB₀, hdist⟩
      exact ⟨B₀, hB₀, hdist⟩
  rw [hU_eq]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

private lemma convex_criticalThickening (m : ℕ) (R' η : ℝ) :
    Convex ℝ (criticalThickening m R' η) := by
  rintro B₁ ⟨B₀₁, hB₀₁, hdist₁⟩ B₂ ⟨B₀₂, hB₀₂, hdist₂⟩ a b ha hb hab
  refine ⟨a • B₀₁ + b • B₀₂, convex_criticalClosedCone m R' hB₀₁ hB₀₂ ha hb hab, ?_⟩
  change dist (a • B₁ + b • B₂) (a • B₀₁ + b • B₀₂) < η
  have hdist₁' : ‖B₁ - B₀₁‖ < η := (dist_eq_norm B₁ B₀₁).symm.trans_lt hdist₁
  have hdist₂' : ‖B₂ - B₀₂‖ < η := (dist_eq_norm B₂ B₀₂).symm.trans_lt hdist₂
  refine (dist_eq_norm (a • B₁ + b • B₂) (a • B₀₁ + b • B₀₂)).trans_lt ?_
  rw [show a • B₁ + b • B₂ - (a • B₀₁ + b • B₀₂) =
      a • (B₁ - B₀₁) + b • (B₂ - B₀₂) by ext x y; simp; ring]
  have hsmul_le : ∀ (c : ℝ) (D : EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ), 0 ≤ c → ‖c • D‖ ≤ c * ‖D‖ := fun c D hc ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg D)) fun x ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hc (norm_nonneg D)) (norm_nonneg x)) fun y ↦ ?_
    simp only [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
    calc c * |D x y|
        ≤ c * (‖D x‖ * ‖y‖) := mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs _).symm ▸ (D x).le_opNorm y) hc
      _ ≤ c * ((‖D‖ * ‖x‖) * ‖y‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (D.le_opNorm x) (norm_nonneg y)) hc
      _ = c * ‖D‖ * ‖x‖ * ‖y‖ := by ring
  have h1 := hsmul_le a (B₁ - B₀₁) ha
  have h2 := hsmul_le b (B₂ - B₀₂) hb
  have htri : ‖a • (B₁ - B₀₁) + b • (B₂ - B₀₂)‖ ≤ a * ‖B₁ - B₀₁‖ + b * ‖B₂ - B₀₂‖ :=
    le_trans (ContinuousLinearMap.opNorm_add_le _ _) (add_le_add h1 h2)
  have hlt_sum : a * ‖B₁ - B₀₁‖ + b * ‖B₂ - B₀₂‖ < η := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hdist₂'
    · have hb_le : b * ‖B₂ - B₀₂‖ ≤ b * η := mul_le_mul_of_nonneg_left hdist₂'.le hb
      have ha_lt : a * ‖B₁ - B₀₁‖ < a * η := mul_lt_mul_of_pos_left hdist₁' ha_pos
      linarith [show a * η + b * η = η by rw [← add_mul, hab, one_mul]]
  exact htri.trans_lt hlt_sum

private lemma criticalThickening_bounds {m : ℕ} {R' : ℝ} (hR' : 0 ≤ R')
    {B : EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ}
    (hB : B ∈ criticalThickening m R'
      (min (1 / (m + 3 : ℝ))
        (((2 * Real.arctan (1 / (R' + 1)) - Real.arctan (2 / (R' + 1))) / 2) /
          (m + 3 : ℝ) ^ 2))) :
    (∀ i : Fin (m + 3),
      |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| ≤ R' + 1) ∧
    ((m + 1 : ℝ) * (Real.pi / 2) -
      ((2 * Real.arctan (1 / (R' + 1)) - Real.arctan (2 / (R' + 1))) / 2) ≤
        lagrangianPhase (bilinToMatrix B)) := by
  set R_eig : ℝ := R' + 1
  set δ₀ : ℝ := (2 * Real.arctan (1 / R_eig) - Real.arctan (2 / R_eig)) / 2
  set η : ℝ := min (1 / (m + 3 : ℝ)) (δ₀ / (m + 3 : ℝ) ^ 2)
  have hR_pos : 0 < R_eig := by dsimp only [R_eig]; linarith
  obtain ⟨hδ0_pos, _, _⟩ := critical_gap_bounds hR_pos
  have _hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨B₀, hB₀, hdist⟩ := hB
  have hdist' : ‖B - B₀‖ < η := (dist_eq_norm B B₀).symm.trans_lt hdist
  set c : ℝ := (m + 3 : ℝ) * η
  have hΔ_bd : ∀ i : Fin (m + 3),
      |(isHermitian_coefficientSymmetricPart
        (bilinToMatrix B - bilinToMatrix B₀)).eigenvalues i| ≤ c := fun i ↦ by
    rw [← map_sub]
    refine (abs_eigenvalues_bilinToMatrix_le (B - B₀) i).trans ?_
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hdist'.le (by positivity)
  obtain ⟨heig, hph⟩ := perturbation_eigenvalues_and_phase (by positivity)
    (bilinToMatrix B₀) (bilinToMatrix B) hB₀.1 hΔ_bd
  have hc_le1 : c ≤ 1 := by
    have hm_pos : (0 : ℝ) < m + 3 := by positivity
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hm_pos.le).trans_eq
      (mul_one_div_cancel hm_pos.ne')
  have hnc_le_δ : ((m + 3 : ℕ) : ℝ) * c ≤ δ₀ := by
    have hm2_pos : (0 : ℝ) < (m + 3 : ℝ) ^ 2 := by positivity
    calc ((m + 3 : ℕ) : ℝ) * c = (m + 3 : ℝ) ^ 2 * η := by push_cast; dsimp only [c]; ring
      _ ≤ (m + 3 : ℝ) ^ 2 * (δ₀ / (m + 3 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hm2_pos.le
      _ = δ₀ := mul_div_cancel₀ δ₀ hm2_pos.ne'
  refine ⟨fun i ↦ (heig i).trans (by dsimp only [R_eig]; linarith), ?_⟩
  have hB₀_ph : (m + 1 : ℝ) * (Real.pi / 2) ≤ lagrangianPhase (bilinToMatrix B₀) := hB₀.2
  linarith

private lemma concaveOn_yuanTransformedOperator_of_bounds {m : ℕ} {R_eig δ₀ μ : ℝ}
    (hR : 0 < R_eig)
    (hδ₀ : δ₀ ≤ (2 * Real.arctan (1 / R_eig) - Real.arctan (2 / R_eig)) / 2)
    (hμ : yuanCriticalExponent R_eig ≤ μ)
    {U : Set (EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] ℝ)}
    (hU_conv : Convex ℝ U)
    (hU_bd : ∀ B ∈ U,
      (∀ i : Fin (m + 3),
        |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| ≤ R_eig) ∧
      ((m + 1 : ℝ) * (Real.pi / 2) - δ₀ ≤ lagrangianPhase (bilinToMatrix B))) :
    ConcaveOn ℝ U (yuanTransformedOperator μ) := by
  let D : Set (Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) := bilinToMatrix '' U
  have hD_conv : Convex ℝ D := by
    rintro M₀ ⟨B₀, hB₀, rfl⟩ M₁ ⟨B₁, hB₁, rfl⟩ a b ha hb hab
    exact ⟨a • B₀ + b • B₁, hU_conv hB₀ hB₁ ha hb hab, by rw [map_add, map_smul, map_smul]⟩
  have hD_conc : ConcaveOn ℝ D (fun M ↦ -Real.exp (-μ * lagrangianPhase M)) := by
    refine concaveOn_of_line_deriv2_nonpos hD_conv (fun M _ N _ ↦ ?_) (fun M hM H ↦ ?_)
    · have hφ : ContDiff ℝ 2 (fun t : ℝ ↦ lagrangianPhase (M + t • (N - M))) :=
        (contDiff_lagrangianPhase.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
          (contDiff_const.add (contDiff_id.smul contDiff_const))
      exact ((contDiff_const.mul hφ).exp).neg
    · rcases hM with ⟨B, hB, rfl⟩
      have hbd := hU_bd B hB
      have hB_ph : (((m + 3 : ℕ) : ℝ) - 2) * (Real.pi / 2) - δ₀ ≤
          lagrangianPhase (bilinToMatrix B) := by
        rw [show ((m + 3 : ℕ) : ℝ) - 2 = (m + 1 : ℝ) by push_cast; ring]; exact hbd.2
      exact deriv2_neg_exp_lagrangianPhase_nonpos_of_critical (n := m + 3) (by omega)
        hR hδ₀ hμ hbd.1 hB_ph H
  refine ⟨hU_conv, fun B₀ hB₀ B₁ hB₁ a b ha hb hab ↦ ?_⟩
  have hineq := hD_conc.2 ⟨B₀, hB₀, rfl⟩ ⟨B₁, hB₁, rfl⟩ ha hb hab
  simp only [smul_eq_mul, yuanTransformedOperator_def, map_add, map_smul] at hineq ⊢
  exact hineq

/-- **Scale-invariant interior Evans–Krylov $C^{2,\gamma}$ estimate at the critical phase (`δ = 0`)
in all dimensions `n = m + 3 ≥ 3`**: for every Hessian bound `M₂ ≥ 0`, there exist universal
constants `γ ∈ (0, 1)` and `C_EK > 0` depending only on `(m, M₂)` such that for every ball
`ball x₀ r` (`r > 0`), `C⁴` function `u`, and `C²` phase `ψ` satisfying `‖D²u‖ ≤ M₂` on
`closedBall x₀ r`, `(m + 1) * (π / 2) ≤ ψ x`, `‖Dψ‖ ≤ Mψ₁`, `‖D²ψ‖ ≤ Mψ₂`, and
`lagrangianPhase (coordHessianMatrix u x) = ψ x` on `ball x₀ r`, one has on `closedBall x₀ (r / 2)`:
`‖D²u(x) - D²u(y)‖ ≤ C_EK * (M₂ + r * Mψ₁ + (r * Mψ₁) ^ 2 + r ^ 2 * Mψ₂) * (‖x - y‖ / r) ^ γ`. -/
theorem exists_critical_lagrangianPhase_evansKrylov_holder_of_three_le (m : ℕ) {M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) :
    ∃ (γ C_EK : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C_EK ∧
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (m + 3))⦄ ⦃r Mψ₁ Mψ₂ : ℝ⦄
        ⦃u ψ : EuclideanSpace ℝ (Fin (m + 3)) → ℝ⦄,
        0 < r → 0 ≤ Mψ₁ → 0 ≤ Mψ₂ →
        ContDiffOn ℝ 4 u (ball x₀ r) →
        ContinuousOn (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ r) →
        (∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂) →
        ContDiffOn ℝ 2 ψ (ball x₀ r) →
        (∀ x ∈ ball x₀ r, ((m + 1 : ℝ) * (Real.pi / 2)) ≤ ψ x) →
        (∀ x ∈ ball x₀ r, ‖fderiv ℝ ψ x‖ ≤ Mψ₁) →
        (∀ x ∈ ball x₀ r, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ Mψ₂) →
        (∀ x ∈ ball x₀ r, lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ∀ x ∈ closedBall x₀ (r / 2), ∀ y ∈ closedBall x₀ (r / 2),
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            C_EK * (M₂ + r * Mψ₁ + (r * Mψ₁) ^ 2 + r ^ 2 * Mψ₂) * (‖x - y‖ / r) ^ γ := by
  set R' : ℝ := (m + 3 : ℝ) * M₂; have hR' : 0 ≤ R' := by positivity
  set R_eig : ℝ := R' + 1
  set δ₀ : ℝ := (2 * Real.arctan (1 / R_eig) - Real.arctan (2 / R_eig)) / 2
  set η : ℝ := min (1 / (m + 3 : ℝ)) (δ₀ / (m + 3 : ℝ) ^ 2)
  set μ : ℝ := yuanCriticalExponent R_eig
  set U := criticalThickening m R' η
  have hR_pos : 0 < R_eig := by dsimp only [R_eig]; linarith
  obtain ⟨hδ0_pos, _, _⟩ := critical_gap_bounds hR_pos
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hμ_pos : 0 < μ := yuanCriticalExponent_pos hR_pos
  have hU_open : IsOpen U := isOpen_criticalThickening m R' η
  have hU_conv : Convex ℝ U := convex_criticalThickening m R' η
  have hU_bd : ∀ B ∈ U,
      (∀ i : Fin (m + 3),
        |(isHermitian_coefficientSymmetricPart (bilinToMatrix B)).eigenvalues i| ≤ R_eig) ∧
      ((m + 1 : ℝ) * (Real.pi / 2) - δ₀ ≤ lagrangianPhase (bilinToMatrix B)) :=
    fun B hB ↦ criticalThickening_bounds hR' hB
  have hU_conc : ConcaveOn ℝ U (yuanTransformedOperator μ) :=
    concaveOn_yuanTransformedOperator_of_bounds hR_pos le_rfl (le_refl _) hU_conv hU_bd
  obtain ⟨hlam_pos, hlam_le_Lam, hell⟩ :=
    uniformElliptic_yuanTransformedOperator_three_le (m := m) (R := R_eig) hμ_pos
  obtain ⟨γ, cEK, hγ0, hγ1, hcEK, hEK⟩ :=
    exists_interior_evansKrylov_holder (n := m + 2) hlam_pos hlam_le_Lam
  set E_max : ℝ := Real.exp (μ * ((m + 3 : ℝ) * (Real.pi / 2)))
  set K_fac : ℝ := max 1 (max (μ * E_max) (μ ^ 2 * E_max))
  refine ⟨γ, cEK * K_fac, hγ0, hγ1, mul_pos hcEK (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    ?_⟩
  intro x₀ r Mψ₁ Mψ₂ u ψ hr hMψ₁ hMψ₂ hu4 hD2u_cont hD2u_bd hψ2 hψ_crit hDψ₁ hDψ₂ hpde
  let g : EuclideanSpace ℝ (Fin (m + 3)) → ℝ := fun x ↦ -Real.exp (-μ * ψ x)
  have hg_c2 : ContDiffOn ℝ 2 g (ball x₀ r) :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hψ2)).neg
  have hu_img : ∀ x ∈ ball x₀ r, fderiv ℝ (fderiv ℝ u) x ∈ U := fun x hx ↦ by
    have hu2_at : ContDiffAt ℝ 2 u x :=
      (hu4.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
    refine ⟨fderiv ℝ (fderiv ℝ u) x, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · refine (abs_eigenvalues_bilinToMatrix_le (fderiv ℝ (fderiv ℝ u) x) i).trans ?_
      rw [Nat.cast_add, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (hD2u_bd x (ball_subset_closedBall hx)) (by positivity)
    · rw [bilinToMatrix_fderiv_fderiv_eq_hessianMatrix hu2_at, hpde x hx]; exact hψ_crit x hx
    · change dist (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) x) < η
      rw [dist_self]
      exact hη_pos
  have hψ_abs : ∀ x ∈ ball x₀ r, |ψ x| ≤ (m + 3 : ℝ) * (Real.pi / 2) := fun x hx ↦ by
    rw [← hpde x hx]
    have hup := lagrangianPhase_lt_mul_pi_div_two (by omega) (coordHessianMatrix u x)
    have hlo := neg_mul_pi_div_two_lt_lagrangianPhase (by omega) (coordHessianMatrix u x)
    rw [Nat.cast_add, Nat.cast_ofNat] at hup hlo; exact abs_le.mpr ⟨hlo.le, hup.le⟩
  have hexp_ψ_le : ∀ x ∈ ball x₀ r, Real.exp (-μ * ψ x) ≤ E_max := fun x hx ↦ by
    dsimp only [E_max]; exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hψ_abs x hx)).1])
  have hg_d1_eq : ∀ x ∈ ball x₀ r,
      fderiv ℝ g x = (μ * Real.exp (-μ * ψ x)) • fderiv ℝ ψ x := fun x hx ↦ by
    have hψ_at : DifferentiableAt ℝ ψ x :=
      (hψ2.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
    have h2 := (HasFDerivAt.exp (hψ_at.hasFDerivAt.const_mul (-μ))).neg
    dsimp only [g]
    rw [show (fun x ↦ -Real.exp (-μ * ψ x)) = -(fun x ↦ Real.exp (-μ * ψ x)) from rfl, h2.fderiv]
    ext v; simp only [neg_apply, smul_apply, smul_eq_mul]; ring
  have hg_d1_bd : ∀ x ∈ ball x₀ r, ‖fderiv ℝ g x‖ ≤ (μ * E_max) * Mψ₁ := fun x hx ↦ by
    rw [hg_d1_eq x hx, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp_ψ_le x hx) hμ_pos.le)
      (hDψ₁ x hx) (norm_nonneg _) (by positivity)
  have hg_d2_bd : ∀ x ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ (μ * E_max) * Mψ₂ + (μ ^ 2 * E_max) * Mψ₁ ^ 2 := fun x hx ↦ by
    have hev : fderiv ℝ g =ᶠ[𝓝 x] fun y ↦ (μ * Real.exp (-μ * ψ y)) • fderiv ℝ ψ y :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ hg_d1_eq y hy
    rw [hev.fderiv_eq]
    have hψ_c2_at : ContDiffAt ℝ 2 ψ x := hψ2.contDiffAt (isOpen_ball.mem_nhds hx)
    have hψ_d1_at : DifferentiableAt ℝ ψ x := hψ_c2_at.differentiableAt (by norm_num)
    have hDψ_d1_at : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      (hψ_c2_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsc : HasFDerivAt (fun y ↦ μ * Real.exp (-μ * ψ y))
        ((-μ ^ 2 * Real.exp (-μ * ψ x)) • fderiv ℝ ψ x) x := by
      convert ((hψ_d1_at.hasFDerivAt.const_mul (-μ)).exp).const_mul μ using 1
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    rw [(hsc.fun_smul hDψ_d1_at.hasFDerivAt).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    calc ‖(μ * Real.exp (-μ * ψ x)) • fderiv ℝ (fderiv ℝ ψ) x v +
            ((-μ ^ 2 * Real.exp (-μ * ψ x)) * fderiv ℝ ψ x v) • fderiv ℝ ψ x‖
        ≤ ‖(μ * Real.exp (-μ * ψ x)) • fderiv ℝ (fderiv ℝ ψ) x v‖ +
            ‖((-μ ^ 2 * Real.exp (-μ * ψ x)) * fderiv ℝ ψ x v) • fderiv ℝ ψ x‖ := norm_add_le _ _
      _ ≤ (μ * E_max) * (Mψ₂ * ‖v‖) + (μ ^ 2 * E_max) * (Mψ₁ * ‖v‖) * Mψ₁ := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp_ψ_le x hx) hμ_pos.le)
              ((ContinuousLinearMap.le_opNorm _ v).trans
                (mul_le_mul_of_nonneg_right (hDψ₂ x hx) (norm_nonneg v)))
              (norm_nonneg _) (by positivity)
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
              show |-μ ^ 2| = μ ^ 2 by rw [abs_neg, abs_of_pos (sq_pos_of_pos hμ_pos)],
              abs_of_pos (Real.exp_pos _)]
            have hv2 : |fderiv ℝ ψ x v| ≤ Mψ₁ * ‖v‖ := Real.norm_eq_abs _ ▸
              (ContinuousLinearMap.le_opNorm _ v).trans
                (mul_le_mul_of_nonneg_right (hDψ₁ x hx) (norm_nonneg v))
            exact mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_left (hexp_ψ_le x hx) (by positivity))
              hv2 (abs_nonneg _) (by positivity)) (hDψ₁ x hx) (norm_nonneg _) (by positivity)
      _ = ((μ * E_max) * Mψ₂ + (μ ^ 2 * E_max) * Mψ₁ ^ 2) * ‖v‖ := by ring
  have hpde_G : ∀ x ∈ ball x₀ r,
      yuanTransformedOperator μ (fderiv ℝ (fderiv ℝ u) x) = g x := fun x hx ↦ by
    have hu2_at : ContDiffAt ℝ 2 u x :=
      (hu4.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
    rw [yuanTransformedOperator_def, bilinToMatrix_fderiv_fderiv_eq_hessianMatrix hu2_at, hpde x hx]
  have hres := hEK hU_open hU_conv
    ((contDiff_yuanTransformedOperator μ).differentiable (by simp)).differentiableOn hU_conc
    (fun B hB ↦ hell B (hU_bd B hB).1) hr hM₂ (by positivity : 0 ≤ (μ * E_max) * Mψ₁)
    (by positivity : 0 ≤ (μ * E_max) * Mψ₂ + (μ ^ 2 * E_max) * Mψ₁ ^ 2)
    hu4 hD2u_cont hD2u_bd hu_img hg_c2 hg_d1_bd hg_d2_bd hpde_G
  intro x hx y hy
  refine (hres x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hK1 : 1 ≤ K_fac := le_max_left _ _
  have hK2 : μ * E_max ≤ K_fac := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : μ ^ 2 * E_max ≤ K_fac := (le_max_right _ _).trans (le_max_right _ _)
  calc cEK * (M₂ + r * (μ * E_max * Mψ₁) +
          r ^ 2 * (μ * E_max * Mψ₂ + μ ^ 2 * E_max * Mψ₁ ^ 2))
      = cEK * (1 * M₂ + (μ * E_max) * (r * Mψ₁) +
          (μ ^ 2 * E_max) * (r * Mψ₁) ^ 2 + (μ * E_max) * (r ^ 2 * Mψ₂)) := by ring
    _ ≤ cEK * (K_fac * M₂ + K_fac * (r * Mψ₁) +
          K_fac * (r * Mψ₁) ^ 2 + K_fac * (r ^ 2 * Mψ₂)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hK1 hM₂) (mul_le_mul_of_nonneg_right hK2 (by positivity)))
          (mul_le_mul_of_nonneg_right hK3 (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right hK2 (by positivity))) hcEK.le
    _ = (cEK * K_fac) * (M₂ + r * Mψ₁ + (r * Mψ₁) ^ 2 + r ^ 2 * Mψ₂) := by ring

end CriticalEvansKrylov

/-! ### 4. Non-Vacuity and Dimension-Sharpness Witness -/

section Witness

private lemma abs_eigenvalues_diagonal_le {n : ℕ} (d : Fin n → ℝ) {b : ℝ}
    (hb : ∀ j : Fin n, |d j| ≤ b) (i : Fin n) :
    |(isHermitian_coefficientSymmetricPart (Matrix.diagonal d)).eigenvalues i| ≤ b := by
  set hS := isHermitian_coefficientSymmetricPart (Matrix.diagonal d)
  have hsym : coefficientSymmetricPart (Matrix.diagonal d) = Matrix.diagonal d :=
    coefficientSymmetricPart_eq_self_of_isSymm (Matrix.isSymm_diagonal d)
  have h1 : (Matrix.diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 : (coefficientSymmetricPart (Matrix.diagonal d)).charpoly.roots =
      Multiset.map hS.eigenvalues Finset.univ.val := by
    simpa [Function.comp_def] using hS.roots_charpoly_eq_eigenvalues
  have h2' : (Matrix.diagonal d).charpoly.roots = Multiset.map hS.eigenvalues Finset.univ.val :=
    (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.charpoly.roots) hsym).symm.trans h2
  rw [h1] at h2'
  have hmem : hS.eigenvalues i ∈ Multiset.map d Finset.univ.val := by
    rw [h2']; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem; rw [← hj]; exact hb j

/-- Non-vacuity and sharpness witness for critical-phase (`δ = 0`) exponential concavity and
Evans–Krylov regularity:
1. `0 < yuanCriticalExponent 1`;
2. `Matrix.diagonal ![1, 1, 0]` lies on the critical boundary `lagrangianPhase M = π / 2` with
   eigenvalues in `[-1, 1]`;
3. `exists_critical_lagrangianPhase_evansKrylov_holder_of_three_le` produces valid constants in
   `ℝ³`;
4. Dimension `3 ≤ n` is sharp for `concaveOn_neg_exp_lagrangianPhase_critical_of_three_le`: in
   dimension `n = 2`, `-Real.exp (-μ * lagrangianPhase M)` fails concavity on
   `{M | (∀ i, |λ_i(M_sym)| ≤ 1) ∧ 0 ≤ lagrangianPhase M}` for every `μ > 0`. -/
private theorem criticalLagrangianPhase_witness :
    0 < yuanCriticalExponent 1 ∧
    (let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
     (∀ i : Fin 3, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ 1) ∧
     lagrangianPhase M = Real.pi / 2) ∧
    (∃ γ C_EK : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < C_EK) ∧
    ∀ μ : ℝ, 0 < μ →
      ¬ ConcaveOn ℝ
        {M : Matrix (Fin 2) (Fin 2) ℝ |
          (∀ i : Fin 2, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ 1) ∧
          (0 : ℝ) ≤ lagrangianPhase M}
        (fun M ↦ -Real.exp (-μ * lagrangianPhase M)) := by
  obtain ⟨γ, C_EK, hγ0, hγ1, hCEK, _⟩ :=
    exists_critical_lagrangianPhase_evansKrylov_holder_of_three_le 0 (M₂ := 1) zero_le_one
  refine ⟨yuanCriticalExponent_pos one_pos, ?_, ⟨γ, C_EK, hγ0, hγ1, hCEK⟩, fun μ hμ hconc ↦ ?_⟩
  · refine ⟨abs_eigenvalues_diagonal_le ![1, 1, (0 : ℝ)] fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    rw [lagrangianPhase_diagonal]; simp [Fin.sum_univ_three, Real.arctan_one]; ring
  · set η : ℝ := min (1 / 2 : ℝ) (1 / μ)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    have hμη_le : μ * η ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hμ.le).trans_eq (mul_one_div_cancel hμ.ne')
    let M0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-(1 - η), 1 + η]
    let γm : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ M0 + t • H
    have hγ_diag : ∀ t : ℝ, γm t = Matrix.diagonal ![1 - t * (1 - η), -1 + t * (1 + η)] :=
      fun t ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [γm, M0, H]; ring
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) (1 / 2), γm t ∈
        {M : Matrix (Fin 2) (Fin 2) ℝ |
          (∀ i : Fin 2, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ 1) ∧
          (0 : ℝ) ≤ lagrangianPhase M} := fun t ht ↦ by
      rw [hγ_diag t]; refine ⟨abs_eigenvalues_diagonal_le _ fun j ↦ ?_, ?_⟩
      · fin_cases j <;> dsimp <;> rw [abs_le] <;> constructor <;>
          nlinarith [ht.1, ht.2, hη_pos, hη_le]
      · rw [lagrangianPhase_diagonal]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        have harc := Real.arctan_mono (by nlinarith [ht.1] : -(-1 + t * (1 + η)) ≤ 1 - t * (1 - η))
        rw [Real.arctan_neg] at harc; linarith
    let f : ℝ → ℝ := fun t ↦ -Real.exp (-μ * lagrangianPhase (γm t))
    have hφ_line : ContDiff ℝ 2 (fun t : ℝ ↦ lagrangianPhase (γm t)) :=
      (contDiff_lagrangianPhase.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hf_c2 : ContDiff ℝ 2 f := (contDiff_const.mul hφ_line).exp.neg
    have hf_conc : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), (f t - f 0) / t ≤ deriv f 0 := fun t ht ↦ by
      have hderiv0 : HasDerivAt f (deriv f 0) 0 := (hf_c2.differentiable (by norm_num) 0).hasDerivAt
      have hmul : Tendsto (fun s : ℝ ↦ s * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont : Continuous (fun s : ℝ ↦ s * t) := continuous_id.mul continuous_const
          simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs; exact mul_pos hs ht.1
      have hslope : Tendsto (fun s : ℝ ↦ (f (s * t) - f 0) / (s * t)) (𝓝[>] (0 : ℝ))
          (𝓝 (deriv f 0)) := by
        simpa [Function.comp_def, zero_add, smul_eq_mul, div_eq_inv_mul] using
          hderiv0.tendsto_slope_zero_right.comp hmul
      have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), (f t - f 0) / t ≤ (f (s * t) - f 0) / (s * t) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        have hineq := hconc.2 (hγ_mem 0 ⟨le_rfl, by norm_num⟩) (hγ_mem t ⟨ht.1.le, ht.2.le⟩)
          (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
        have hcomb : (1 - s) • γm 0 + s • γm t = γm (s * t) := by
          ext i j; simp [γm, M0, H]; ring
        rw [hcomb] at hineq; change (1 - s) * f 0 + s * f t ≤ f (s * t) at hineq
        rw [div_le_div_iff₀ ht.1 (mul_pos hs.1 ht.1)]
        calc (f t - f 0) * (s * t) = (s * (f t - f 0)) * t := by ring
          _ ≤ (f (s * t) - f 0) * t := mul_le_mul_of_nonneg_right (by linarith) ht.1.le
      exact ge_of_tendsto hslope hbound
    have hphase_eq : (fun t : ℝ ↦ lagrangianPhase (γm t)) =
        fun t : ℝ ↦ Real.arctan (1 - t * (1 - η)) + Real.arctan (-1 + t * (1 + η)) :=
      funext fun t ↦ by rw [hγ_diag t, lagrangianPhase_diagonal]; simp [Fin.sum_univ_two]
    have h0_phase : lagrangianPhase (γm 0) = 0 := by rw [congrFun hphase_eq 0]; simp
    have hd_phase0 : HasDerivAt (fun t : ℝ ↦ lagrangianPhase (γm t)) η 0 := by
      rw [hphase_eq]
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.arctan (1 - t * (1 - η)))
          ((1 + (1 : ℝ) ^ 2)⁻¹ * -(1 - η)) 0 := by
        have ha : HasDerivAt (fun t : ℝ ↦ 1 - t * (1 - η)) (-(1 - η)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (1 - η)).const_sub 1
        have hc := (Real.hasDerivAt_arctan' (1 - (0 : ℝ) * (1 - η))).comp (0 : ℝ) ha
        simp only [zero_mul, sub_zero] at hc; exact hc
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (-1 + t * (1 + η)))
          ((1 + (-1 : ℝ) ^ 2)⁻¹ * (1 + η)) 0 := by
        have hb : HasDerivAt (fun t : ℝ ↦ -1 + t * (1 + η)) (1 + η) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (1 + η)).const_add (-1)
        have hc := (Real.hasDerivAt_arctan' (-1 + (0 : ℝ) * (1 + η))).comp (0 : ℝ) hb
        simp only [zero_mul, add_zero] at hc; exact hc
      convert h1.fun_add h2 using 1; ring
    have hd_f : ∀ t : ℝ, HasDerivAt f
        (μ * Real.exp (-μ * lagrangianPhase (γm t)) *
          deriv (fun s : ℝ ↦ lagrangianPhase (γm s)) t) t := fun t ↦ by
      convert ((hφ_line.differentiable (by norm_num) t).hasDerivAt.const_mul (-μ)).exp.neg using 1
      ring
    have hdd_phase0 : deriv (deriv (fun t : ℝ ↦ lagrangianPhase (γm t))) 0 = 2 * η := by
      change deriv (deriv (fun t : ℝ ↦ lagrangianPhase (M0 + t • H))) 0 = 2 * η
      rw [secondDeriv_lagrangianPhase_diagonal ![1, -1] (Matrix.isSymm_diagonal _)]
      simp [Fin.sum_univ_two]; ring
    have hdd_f0 : HasDerivAt (deriv f) (μ * η * (2 - μ * η)) 0 := by
      rw [show deriv f = fun t ↦ μ * Real.exp (-μ * lagrangianPhase (γm t)) *
          deriv (fun s : ℝ ↦ lagrangianPhase (γm s)) t from funext fun t ↦ (hd_f t).deriv]
      have h_d2 :=
        ((contDiff_succ_iff_deriv.mp hφ_line).2.2.differentiable one_ne_zero 0).hasDerivAt
      have hprod := (((hd_phase0.const_mul (-μ)).exp).const_mul μ).mul h_d2
      rw [h0_phase, hd_phase0.deriv, hdd_phase0] at hprod
      convert hprod using 1; simp; ring
    have hdd_pos : 0 < μ * η * (2 - μ * η) := mul_pos (mul_pos hμ hη_pos) (by linarith)
    have hlt_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv f 0 < deriv f t := by
      have hev := hdd_f0.tendsto_slope_zero_right.eventually (lt_mem_nhds hdd_pos)
      filter_upwards [hev, self_mem_nhdsWithin] with t ht ht_pos
      have ht_pos' : 0 < t := ht_pos
      rw [zero_add, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ ht_pos'] at ht; linarith
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hlt_nhds)
    set t₀ : ℝ := min (δ / 2) (1 / 4)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) (by norm_num)
    have ht₀_half : t₀ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht₀_pos
      (hf_c2.continuous.continuousOn) fun s _ ↦ (hf_c2.differentiable (by norm_num) s).hasDerivAt
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      exact hc.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
    have hc_gt : deriv f 0 < deriv f c := hδ_sub hc_dist hc.1
    rw [sub_zero] at hslope_eq; linarith [hf_conc t₀ ⟨ht₀_pos, ht₀_half⟩]

end Witness

end PaperLib.PDE
