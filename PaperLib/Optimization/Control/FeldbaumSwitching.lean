module

public import PaperLib.Optimization.OptimalControl.TimeOptimalControl.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol

import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import PaperLib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Feldbaum Real-Spectrum Switching and Uniqueness Theorem

Establishes Feldbaum's zero-counting theorem, global bounded null-controllability under real
nonpositive spectra, and uniqueness of time-optimal scalar bang-bang controls for
$\dot{x}(t) = A x(t) + b u(t)$ ($u(t) \in [-1, 1]$) when $A \in M_n(\mathbb{R})$ has split real
characteristic polynomial and $(A, b)$ is Kalman controllable.

## Main Results

- `Matrix.switchingFunction_ne_zero_of_isControllable` and
  `Matrix.ncard_zeros_switchingFunction_le`:
  nonzero costates generate nonzero switching functions $\varphi(t) = c \cdot e^{-t A} b$ with
  finitely many real zeros and at most $n - 1$ zeros.
- `Matrix.unbounded_integral_abs_switchingFunction_of_real_nonpos_spectrum`,
  `Matrix.exists_unitBoxControl_steer_zero_of_real_nonpos_spectrum`, and
  `Matrix.exists_unitBoxControl_steer_zero_of_isNilpotent`: unbounded $L^1$ norm of switching
  functions and global bounded null-controllability under real nonpositive (or nilpotent) spectra.
- `Matrix.HasAtMostNSwitchIntervals`,
  `Matrix.timeOptimal_scalar_realSpectrum_of_controllable_to_zero`,
  `Matrix.timeOptimal_scalar_realNonposSpectrum`, and `Matrix.timeOptimal_scalar_isNilpotent`:
  Pontryagin–Feldbaum existence, at-most-$(n-1)$-switch alternating bang-bang structure, and a.e.
  uniqueness of time-optimal controls.
- `Matrix.not_exists_unitBoxControl_steer_zero_fin_one_pos_eigenvalue` and
  `Matrix.timeOptimal_fin_one_integrator_witness`: sharpness and base-case examples.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory Filter Polynomial
open scoped Topology Matrix.Norms.L2Operator

namespace Matrix

open PaperLib.Matrix

/-! ### Section 1: Factored differential operators, Rolle zero-counting, and non-integrability -/

section FactoredDiffOp

/-- Apply the factored first-order differential operator `∏_{r ∈ l} (d/dt + r)` to `φ : ℝ → ℝ`. -/
private noncomputable def applyDiffFactors : List ℝ → (ℝ → ℝ) → (ℝ → ℝ)
  | [], φ => φ
  | r :: l, φ => applyDiffFactors l (fun t ↦ deriv φ t + r * φ t)

private lemma applyDiffFactors_neg (l : List ℝ) (φ : ℝ → ℝ) :
    applyDiffFactors l (-φ) = -applyDiffFactors l φ := by
  induction l generalizing φ with
  | nil => rfl
  | cons r l ih =>
    simp only [applyDiffFactors]
    have hfun : (fun t ↦ deriv (-φ) t + r * (-φ) t) = -(fun t ↦ deriv φ t + r * φ t) := by
      funext t; simp [deriv.neg', Pi.neg_apply]; ring
    rw [hfun, ih]

private lemma deriv_exp_mul_eq (r : ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (r * s) * φ s)
      (Real.exp (r * t) * (deriv φ t + r * φ t)) t := by
  have h1 : HasDerivAt (fun s ↦ Real.exp (r * s)) (Real.exp (r * t) * r) t :=
    (by simpa using (hasDerivAt_id t).const_mul r : HasDerivAt (fun s : ℝ ↦ r * s) r t).exp
  refine (h1.mul (hφ t).hasDerivAt).congr_deriv ?_; ring

private lemma eq_const_mul_exp_neg_of_deriv_add_mul_eq_zero {r : ℝ} {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hzero : ∀ t : ℝ, deriv φ t + r * φ t = 0) :
    ∀ t : ℝ, φ t = φ 0 * Real.exp ((-r) * t) := by
  have hconst := is_const_of_deriv_eq_zero
    (fun t ↦ (deriv_exp_mul_eq r hφ t).differentiableAt)
    (fun t ↦ by rw [(deriv_exp_mul_eq r hφ t).deriv, hzero t, mul_zero])
  intro t
  have h0 : Real.exp (r * t) * φ t = φ 0 := by simpa using hconst t 0
  calc φ t = Real.exp (-(r * t)) * (Real.exp (r * t) * φ t) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = φ 0 * Real.exp ((-r) * t) := by rw [h0, mul_comm, neg_mul]

private lemma zeros_empty_of_deriv_add_mul_eq_zero {r : ℝ} {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hne : φ ≠ 0) (hzero : ∀ t : ℝ, deriv φ t + r * φ t = 0) :
    {t : ℝ | φ t = 0} = ∅ := by
  have hform := eq_const_mul_exp_neg_of_deriv_add_mul_eq_zero hφ hzero
  have hφ0 : φ 0 ≠ 0 := fun h0 ↦ hne (funext fun t ↦ by simp [hform t, h0])
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [hform t]; exact mul_ne_zero hφ0 (Real.exp_pos _).ne'

private lemma finite_and_ncard_le_of_forall_finset_card_le {S : Set ℝ} {K : ℕ}
    (hK : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ S → F.card ≤ K) :
    S.Finite ∧ S.ncard ≤ K := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (K + 1)
    have := hK F hFS; omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact hK hfin.toFinset (by simp [hfin.coe_toFinset])

private lemma contDiff_deriv_add_const_mul (r : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ deriv φ t + r * φ t) :=
  (contDiff_infty_iff_deriv.mp hφ).2.add (contDiff_const.mul hφ)

/-- **Rolle zero-counting lemma**: a nonzero smooth solution of `∏_{r ∈ l} (d/dt + r) φ = 0` has
finitely many real zeros, and at most `l.length - 1`. -/
private lemma rolle_zero_count_of_applyDiffFactors (l : List ℝ) :
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → φ ≠ 0 → applyDiffFactors l φ = 0 →
      {t : ℝ | φ t = 0}.Finite ∧ {t : ℝ | φ t = 0}.ncard ≤ l.length - 1 := by
  induction l with
  | nil => intro φ _ hne hzero; exact absurd hzero hne
  | cons r l ih =>
    intro φ hφ hne hzero
    have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
    let ψ : ℝ → ℝ := fun t ↦ deriv φ t + r * φ t
    by_cases hψ0 : ψ = 0
    · simp [zeros_empty_of_deriv_add_mul_eq_zero hdiff hne (fun t ↦ congrFun hψ0 t)]
    · have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_deriv_add_const_mul r hφ
      obtain ⟨hZψ_fin, hZψ_card⟩ := ih hψ_smooth hψ0 hzero
      have hlen : 1 ≤ l.length := by
        cases l with | nil => exact absurd hzero hψ0 | cons _ _ => simp
      refine finite_and_ncard_le_of_forall_finset_card_le (K := l.length) fun F hFS ↦ ?_
      by_contra hgt; push Not at hgt
      let m := F.card; let e : Fin m ↪o ℝ := F.orderEmbOfFin rfl
      have hrolle : ∀ i : Fin (m - 1),
          ∃ ξ ∈ Set.Ioo (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩), ψ ξ = 0 := fun i ↦ by
        have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ :=
          e.strictMono (by exact Nat.lt_succ_self i.1)
        have hm1 : φ (e ⟨i.1, by omega⟩) = 0 := hFS (F.orderEmbOfFin_mem rfl ⟨i.1, by omega⟩)
        have hm2 : φ (e ⟨i.1 + 1, by omega⟩) = 0 :=
          hFS (F.orderEmbOfFin_mem rfl ⟨i.1 + 1, by omega⟩)
        let g : ℝ → ℝ := fun s ↦ Real.exp (r * s) * φ s
        have hg_cont : ContinuousOn g (Set.Icc (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩)) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            hdiff.continuous).continuousOn
        obtain ⟨ξ, hξ_Ioo, hξ_deriv⟩ := exists_deriv_eq_zero hlt hg_cont (by simp [g, hm1, hm2])
        have hd := (deriv_exp_mul_eq r hdiff ξ).deriv
        rw [hξ_deriv] at hd
        exact ⟨ξ, hξ_Ioo, (mul_eq_zero.mp hd.symm).resolve_left (Real.exp_pos _).ne'⟩
      choose ξ hξ_Ioo hξ_zero using hrolle
      have hξ_inj : Function.Injective ξ := fun i j hij ↦ by
        by_contra hne_ij
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt'
        · have hle : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨j.1, by omega⟩ :=
            e.monotone (show (⟨i.1 + 1, by omega⟩ : Fin m) ≤ ⟨j.1, by omega⟩ from hlt)
          linarith [(hξ_Ioo i).2, (hξ_Ioo j).1, hij]
        · have hle : e ⟨j.1 + 1, by omega⟩ ≤ e ⟨i.1, by omega⟩ :=
            e.monotone (show (⟨j.1 + 1, by omega⟩ : Fin m) ≤ ⟨i.1, by omega⟩ from hgt')
          linarith [(hξ_Ioo j).2, (hξ_Ioo i).1, hij]
      have hcard_le : m - 1 ≤ {t : ℝ | ψ t = 0}.ncard := by
        have hsub : Set.range ξ ⊆ {t : ℝ | ψ t = 0} := by rintro _ ⟨i, rfl⟩; exact hξ_zero i
        have hnc := Set.ncard_le_ncard hsub hZψ_fin
        rwa [Set.ncard_range_of_injective hξ_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hnc
      omega

/-- Any nonzero smooth solution of `∏_{r ∈ l} (d/dt + r) φ = 0` with all `r ≤ 0` has unbounded
`L¹` integral `∫_0^T |φ(t)| dt` as `T → ∞`. -/
private lemma unbounded_integral_abs_of_applyDiffFactors (l : List ℝ) :
    (∀ r ∈ l, r ≤ 0) → ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → φ ≠ 0 →
      applyDiffFactors l φ = 0 → ∀ M : ℝ, ∃ T : ℝ, 0 ≤ T ∧ M < ∫ t in (0 : ℝ)..T, |φ t| := by
  induction l with
  | nil => intro _ φ _ hne hzero; exact absurd hzero hne
  | cons r l ih =>
    intro hl φ hφ hne hzero M
    have hr : r ≤ 0 := hl r (List.mem_cons_self ..)
    have hl' : ∀ s ∈ l, s ≤ 0 := fun s hs ↦ hl s (List.mem_cons_of_mem r hs)
    have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
    let ψ : ℝ → ℝ := fun t ↦ deriv φ t + r * φ t
    by_cases hψ0 : ψ = 0
    · have hform := eq_const_mul_exp_neg_of_deriv_add_mul_eq_zero hdiff (fun t ↦ congrFun hψ0 t)
      have hφ0 : φ 0 ≠ 0 := fun h0 ↦ hne (funext fun t ↦ by simp [hform t, h0])
      have habs_pos : 0 < |φ 0| := abs_pos.mpr hφ0
      let T : ℝ := max 0 ((max 0 M + 1) / |φ 0|)
      have hT_nn : 0 ≤ T := le_max_left _ _
      refine ⟨T, hT_nn, ?_⟩
      have hint_ge : ∫ _ in (0 : ℝ)..T, |φ 0| ≤ ∫ t in (0 : ℝ)..T, |φ t| :=
        intervalIntegral.integral_mono_on hT_nn intervalIntegrable_const
          (hdiff.continuous.abs.intervalIntegrable 0 T) fun t ht ↦ by
            rw [hform t, abs_mul, abs_of_pos (Real.exp_pos _)]
            nlinarith [Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hr) ht.1)]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
      have hmul : max 0 M + 1 ≤ T * |φ 0| := by
        linarith [(div_le_iff₀ habs_pos).mp (le_max_right (0 : ℝ) ((max 0 M + 1) / |φ 0|))]
      linarith [le_max_right (0 : ℝ) M]
    · have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_deriv_add_const_mul r hφ
      obtain ⟨hZψ_fin, _⟩ := rolle_zero_count_of_applyDiffFactors l hψ_smooth hψ0 hzero
      obtain ⟨T₀, hT₀_nn, hT₀_ne⟩ : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t ≥ T₀, ψ t ≠ 0 := by
        by_cases hempty : hZψ_fin.toFinset.Nonempty
        · refine ⟨max 0 (hZψ_fin.toFinset.max' hempty + 1), le_max_left _ _, fun t ht h0 ↦ ?_⟩
          have hle := Finset.le_max' _ t (hZψ_fin.mem_toFinset.mpr h0)
          linarith [le_max_right (0 : ℝ) (hZψ_fin.toFinset.max' hempty + 1)]
        · rw [Finset.not_nonempty_iff_eq_empty] at hempty
          exact ⟨0, le_rfl, fun t _ h0 ↦
            Finset.notMem_empty t (hempty ▸ hZψ_fin.mem_toFinset.mpr h0)⟩
      have hsign_const : (∀ t ≥ T₀, 0 < ψ t) ∨ (∀ t ≥ T₀, ψ t < 0) := by
        rcases lt_or_gt_of_ne (hT₀_ne T₀ le_rfl) with hneg | hpos
        · right; intro t ht; by_contra hge; push Not at hge
          obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc ht hψ_smooth.continuous.continuousOn
            ⟨hneg.le, (lt_of_le_of_ne hge (hT₀_ne t ht).symm).le⟩
          exact hT₀_ne ξ hξ.1 hξ0
        · left; intro t ht; by_contra hle; push Not at hle
          obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' ht hψ_smooth.continuous.continuousOn
            ⟨(lt_of_le_of_ne hle (hT₀_ne t ht)).le, hpos.le⟩
          exact hT₀_ne ξ hξ.1 hξ0
      have hcore : ∀ (φ₁ ψ₁ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ₁ →
          (∀ t, ψ₁ t = deriv φ₁ t + r * φ₁ t) → (∀ t ≥ T₀, 0 < ψ₁ t) →
          (∀ K : ℝ, ∃ T ≥ 0, K < ∫ t in (0 : ℝ)..T, |ψ₁ t|) →
          ∃ T ≥ 0, M < ∫ t in (0 : ℝ)..T, |φ₁ t| := by
        intro φ₁ ψ₁ hφ₁ hψ₁_eq hψ₁_pos hψ₁_unb
        by_contra hbdd; push Not at hbdd
        have hφ₁_diff : Differentiable ℝ φ₁ := hφ₁.differentiable (by simp)
        have hψ₁_cont : Continuous ψ₁ :=
          (funext hψ₁_eq : ψ₁ = fun t ↦ deriv φ₁ t + r * φ₁ t) ▸
            (contDiff_deriv_add_const_mul r hφ₁).continuous
        let M₀ : ℝ := max 0 M
        let I₀ : ℝ := ∫ t in (0 : ℝ)..T₀, |ψ₁ t|
        let K : ℝ := I₀ + |φ₁ T₀| + |r| * M₀ + 1
        obtain ⟨T₁, hT₁_nn, hT₁_gt⟩ := hψ₁_unb K
        have hT₀_lt_T₁ : T₀ < T₁ := by
          by_contra hle; push Not at hle
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hψ₁_cont.abs.intervalIntegrable (μ := volume) 0 T₁)
            (hψ₁_cont.abs.intervalIntegrable (μ := volume) T₁ T₀)
          have hnn : 0 ≤ ∫ t in T₁..T₀, |ψ₁ t| :=
            intervalIntegral.integral_nonneg hle fun _ _ ↦ abs_nonneg _
          have hrM : 0 ≤ |r| * M₀ := mul_nonneg (abs_nonneg r) (le_max_left 0 M)
          dsimp [K, I₀] at hT₁_gt; linarith [abs_nonneg (φ₁ T₀)]
        have hφ₁_ge_one : ∀ T ≥ T₁, 1 ≤ φ₁ T := fun T hT ↦ by
          have hT₀_le_T : T₀ ≤ T := hT₀_lt_T₁.le.trans hT
          have hint_ψ_gt : |φ₁ T₀| + |r| * M₀ + 1 < ∫ t in T₀..T, ψ₁ t := by
            have hcongr : ∫ t in T₀..T, ψ₁ t = ∫ t in T₀..T, |ψ₁ t| :=
              intervalIntegral.integral_congr fun t ht ↦ by
                rw [Set.uIcc_of_le hT₀_le_T] at ht; exact (abs_of_pos (hψ₁_pos t ht.1)).symm
            rw [hcongr]
            have hsp1 := intervalIntegral.integral_add_adjacent_intervals
              (hψ₁_cont.abs.intervalIntegrable (μ := volume) 0 T₀)
              (hψ₁_cont.abs.intervalIntegrable (μ := volume) T₀ T₁)
            have hsp2 := intervalIntegral.integral_add_adjacent_intervals
              (hψ₁_cont.abs.intervalIntegrable (μ := volume) T₀ T₁)
              (hψ₁_cont.abs.intervalIntegrable (μ := volume) T₁ T)
            have hnn2 : 0 ≤ ∫ t in T₁..T, |ψ₁ t| :=
              intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _
            dsimp [K, I₀] at hT₁_gt; linarith
          have hftc : ∫ t in T₀..T, deriv φ₁ t = φ₁ T - φ₁ T₀ :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t _ ↦ (hφ₁_diff t).hasDerivAt)
              ((contDiff_infty_iff_deriv.mp hφ₁).2.continuous.intervalIntegrable T₀ T)
          have hdecomp : ∫ t in T₀..T, ψ₁ t = (φ₁ T - φ₁ T₀) + r * ∫ t in T₀..T, φ₁ t := by
            have hrφ : IntervalIntegrable (fun t ↦ r * φ₁ t) volume T₀ T :=
              (continuous_const.mul hφ₁_diff.continuous).intervalIntegrable T₀ T
            rw [intervalIntegral.integral_congr fun t _ ↦ hψ₁_eq t,
              intervalIntegral.integral_add
                ((contDiff_infty_iff_deriv.mp hφ₁).2.continuous.intervalIntegrable T₀ T) hrφ,
              intervalIntegral.integral_const_mul, hftc]
          have htail_le : |r * ∫ t in T₀..T, φ₁ t| ≤ |r| * M₀ := by
            rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
            have hsub : ∫ t in T₀..T, |φ₁ t| ≤ ∫ t in (0 : ℝ)..T, |φ₁ t| := by
              have hsp := intervalIntegral.integral_add_adjacent_intervals
                (hφ₁_diff.continuous.abs.intervalIntegrable (μ := volume) 0 T₀)
                (hφ₁_diff.continuous.abs.intervalIntegrable (μ := volume) T₀ T)
              have hnn : 0 ≤ ∫ t in (0 : ℝ)..T₀, |φ₁ t| :=
                intervalIntegral.integral_nonneg hT₀_nn fun _ _ ↦ abs_nonneg _
              linarith
            exact ((intervalIntegral.abs_integral_le_integral_abs hT₀_le_T).trans hsub).trans
              ((hbdd T (hT₀_nn.trans hT₀_le_T)).trans (le_max_right 0 M))
          linarith [(abs_le.mp htail_le).2, neg_abs_le (φ₁ T₀)]
        let T₂ : ℝ := T₁ + M₀ + 1
        have hT₁_le_T₂ : T₁ ≤ T₂ := by dsimp [T₂, M₀]; linarith [le_max_left (0 : ℝ) M]
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hφ₁_diff.continuous.abs.intervalIntegrable (μ := volume) 0 T₁)
          (hφ₁_diff.continuous.abs.intervalIntegrable (μ := volume) T₁ T₂)
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..T₁, |φ₁ t| :=
          intervalIntegral.integral_nonneg hT₁_nn fun _ _ ↦ abs_nonneg _
        have hmono : ∫ _ in T₁..T₂, (1 : ℝ) ≤ ∫ t in T₁..T₂, |φ₁ t| :=
          intervalIntegral.integral_mono_on hT₁_le_T₂ intervalIntegrable_const
            (hφ₁_diff.continuous.abs.intervalIntegrable T₁ T₂)
            fun t ht ↦ (hφ₁_ge_one t ht.1).trans (le_abs_self _)
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
        dsimp [T₂] at hmono
        linarith [hbdd T₂ (hT₁_nn.trans hT₁_le_T₂), le_max_right (0 : ℝ) M]
      rcases hsign_const with hpos | hneg
      · exact hcore φ ψ hφ (fun _ ↦ rfl) hpos (ih hl' hψ_smooth hψ0 hzero)
      · obtain ⟨T, hT, hgt⟩ := hcore (-φ) (-ψ) hφ.neg
          (fun t ↦ by simp [ψ, deriv.neg']; ring) (fun t ht ↦ by simp [hneg t ht])
          (fun K ↦ by
            obtain ⟨T, hT, hgt⟩ := ih hl' hψ_smooth hψ0 hzero K
            exact ⟨T, hT, by simpa only [Pi.neg_apply, abs_neg] using hgt⟩)
        exact ⟨T, hT, by simpa only [Pi.neg_apply, abs_neg] using hgt⟩

end FactoredDiffOp

/-! ### Section 2: Real-spectrum switching functions -/

section SwitchingFunction

private noncomputable def dotCLM {n : ℕ} (c : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ c ⬝ᵥ v
      map_add' := dotProduct_add c
      map_smul' := fun r v ↦ by simp [dotProduct_smul] }

private lemma continuous_exp_smul_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma hasDerivAt_exp_neg_smul_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *ᵥ v)
      (-(NormedSpace.exp ((-t) • A) *ᵥ (A *ᵥ v))) t := by
  have hd := HasDerivAt.scomp t (hasDerivAt_exp_smul_mulVec_right A v (-t)) (hasDerivAt_neg t)
  refine hd.congr_deriv ?_; simp [mulVec_mulVec]

private lemma hasDerivAt_dot_exp_neg_smul_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ v))
      (-(c ⬝ᵥ (NormedSpace.exp ((-t) • A) *ᵥ (A *ᵥ v)))) t := by
  have hd := (dotCLM c).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_neg_smul_mulVec A v t)
  refine hd.congr_deriv ?_
  change (dotCLM c) (-(NormedSpace.exp ((-t) • A) *ᵥ (A *ᵥ v))) = _
  simp [dotCLM]

private lemma contDiff_dot_exp_neg_smul_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c v : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ v)) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing v with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (dotCLM c).continuous.comp
      (((continuous_exp_smul_mat A).comp continuous_neg).matrix_mulVec continuous_const)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_dot_exp_neg_smul_mulVec A c v t).differentiableAt,
      fun h ↦ by simp at h, ?_⟩
    have hderiv : deriv (fun s : ℝ ↦ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ v)) =
        fun s : ℝ ↦ -(c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ v))) :=
      funext fun t ↦ (hasDerivAt_dot_exp_neg_smul_mulVec A c v t).deriv
    rw [hderiv]; exact (ih (A *ᵥ v)).neg

private lemma iteratedDeriv_dot_exp_neg_smul_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c v : Fin n → ℝ) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ ↦ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ v)) =
      fun s : ℝ ↦ (-1 : ℝ) ^ k * (c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ ((A ^ k) *ᵥ v))) := by
  induction k with
  | zero => ext s; simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; funext t
    have hd := (hasDerivAt_dot_exp_neg_smul_mulVec A c ((A ^ k) *ᵥ v) t).const_mul ((-1 : ℝ) ^ k)
    have hpow : A *ᵥ ((A ^ k) *ᵥ v) = (A ^ (k + 1)) *ᵥ v := by rw [mulVec_mulVec, ← pow_succ']
    rw [hd.deriv, hpow, pow_succ]; ring

private lemma iteratedDeriv_zero_const (k : ℕ) : iteratedDeriv k (0 : ℝ → ℝ) = 0 := by
  induction k with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ, ih]; funext t; simp

private lemma applyDiffFactors_dot_exp_neg_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (l : List ℝ) :
    ∀ (v : Fin n → ℝ),
      applyDiffFactors l (fun s : ℝ ↦ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ v)) =
        fun s : ℝ ↦ (-1 : ℝ) ^ l.length *
          (c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ
            (aeval A ((l.map fun r ↦ X - C r).prod) *ᵥ v))) := by
  induction l with
  | nil => intro v; funext s; simp [applyDiffFactors]
  | cons r l ih =>
    intro v; simp only [applyDiffFactors]
    have hstep : (fun t : ℝ ↦
        deriv (fun s : ℝ ↦ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ v)) t +
          r * (c ⬝ᵥ (NormedSpace.exp ((-t) • A) *ᵥ v))) =
        -(fun t : ℝ ↦ c ⬝ᵥ (NormedSpace.exp ((-t) • A) *ᵥ
          ((A - r • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v))) := by
      funext t
      rw [(hasDerivAt_dot_exp_neg_smul_mulVec A c v t).deriv]
      simp only [Pi.neg_apply, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    rw [hstep, applyDiffFactors_neg, ih]; funext s
    have hlin : (A - r • (1 : Matrix (Fin n) (Fin n) ℝ)) = aeval A (X - C r) := by
      simp [Algebra.algebraMap_eq_smul_one]
    have hmul : aeval A ((l.map fun r ↦ X - C r).prod) *ᵥ (aeval A (X - C r) *ᵥ v) =
        aeval A (((r :: l).map fun r ↦ X - C r).prod) *ᵥ v := by
      rw [mulVec_mulVec, ← map_mul, mul_comm, List.map_cons, List.prod_cons]
    simp only [Pi.neg_apply, List.length_cons, pow_succ]
    rw [hlin, hmul]; ring

private lemma applyDiffFactors_charpoly_roots_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsplit : A.charpoly.Splits) (c b : Fin n → ℝ) :
    applyDiffFactors A.charpoly.roots.toList
      (fun s : ℝ ↦ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b)) = 0 := by
  rw [applyDiffFactors_dot_exp_neg_smul]
  have hprod : ((A.charpoly.roots.toList.map fun r ↦ X - C r).prod : ℝ[X]) = A.charpoly := by
    rw [show (A.charpoly.roots.toList.map fun r ↦ X - C r).prod =
        (A.charpoly.roots.map fun r ↦ X - C r).prod by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]]
    exact (hsplit.eq_prod_roots_of_monic A.charpoly_monic).symm
  funext s
  rw [hprod, Matrix.aeval_self_charpoly, zero_mulVec, mulVec_zero, dotProduct_zero, mul_zero]; rfl

/-- Under Kalman controllability of `(A, b)`, every nonzero costate `c` induces a switching
function `t ↦ c ⬝ᵥ (exp ((-t) • A) *ᵥ b)` that is not identically zero. -/
theorem switchingFunction_ne_zero_of_isControllable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    {c : Fin n → ℝ} (hc : c ≠ 0) :
    (fun t : ℝ ↦ c ⬝ᵥ (NormedSpace.exp ((-t) • A) *ᵥ b)) ≠ 0 := by
  intro hzero
  have hdot_zero : ∀ k : ℕ, c ⬝ᵥ ((A ^ k) *ᵥ b) = 0 := fun k ↦ by
    have hd := congrFun (iteratedDeriv_dot_exp_neg_smul_mulVec A c b k) 0
    rw [hzero, iteratedDeriv_zero_const] at hd
    simp only [Pi.zero_apply, neg_zero, zero_smul, NormedSpace.exp_zero, one_mulVec] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (pow_ne_zero k (by norm_num))
  have hrange_top : LinearMap.range (controllabilityVectorMatrix A b).mulVecLin = ⊤ := by
    rw [← controllabilitySubspace_replicateCol_eq_range_controllabilityVectorMatrix]
    exact (controllabilityRank_eq_card_iff_subspace_eq_top A _).mp
      ((controllabilityRank_eq_card_iff_isControllable A _).mpr hctrl)
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp
    (show c ∈ LinearMap.range (controllabilityVectorMatrix A b).mulVecLin by
      rw [hrange_top]; trivial)
  have hc_eq : c = ∑ k : Fin (Fintype.card (Fin n)), v k • ((A ^ (k : ℕ)) *ᵥ b) := by
    ext i; have hvi := congrFun hv i
    simp only [mulVecLin_apply, mulVec, dotProduct, controllabilityVectorMatrix_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvi ⊢
    simpa [mul_comm] using hvi.symm
  have hcc : c ⬝ᵥ c = 0 := by
    conv_rhs => rw [← Finset.sum_const_zero
      (s := (Finset.univ : Finset (Fin (Fintype.card (Fin n)))))]
    conv_lhs => rhs; rw [hc_eq]
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, hdot_zero k, mul_zero]
  exact hc (funext fun i ↦ mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (c j)).mp hcc i (Finset.mem_univ i))

/-- **Feldbaum's zero-counting theorem**: if `A ∈ M_n(ℝ)` has real split characteristic
polynomial and `(A, b)` is Kalman controllable, then for every nonzero costate `c ∈ ℝ^n`, the
switching function `t ↦ c ⬝ᵥ (exp ((-t) • A) *ᵥ b)` has finitely many real zeros and at most
`n - 1` real zeros. -/
theorem ncard_zeros_switchingFunction_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hsplit : A.charpoly.Splits)
    (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    {c : Fin n → ℝ} (hc : c ≠ 0) :
    ({t : ℝ | c ⬝ᵥ (NormedSpace.exp ((-t) • A) *ᵥ b) = 0}).Finite ∧
      ({t : ℝ | c ⬝ᵥ (NormedSpace.exp ((-t) • A) *ᵥ b) = 0}).ncard ≤ n - 1 := by
  obtain ⟨hfin, hcard⟩ := rolle_zero_count_of_applyDiffFactors _
    (contDiff_dot_exp_neg_smul_mulVec A c b)
    (switchingFunction_ne_zero_of_isControllable hctrl hc)
    (applyDiffFactors_charpoly_roots_eq_zero hsplit c b)
  have hlen : A.charpoly.roots.toList.length = n := by
    rw [Multiset.length_toList, ← Polynomial.Splits.natDegree_eq_card_roots hsplit,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [hlen] at hcard
  exact ⟨hfin, hcard⟩

/-- When `A ∈ M_n(ℝ)` has real split characteristic polynomial with all roots `≤ 0` and `(A, b)` is
controllable, the `L¹` norm `∫_0^T |c ⬝ᵥ (exp ((-t) • A) *ᵥ b)| dt` is unbounded as `T → ∞` for
every nonzero costate `c`. -/
theorem unbounded_integral_abs_switchingFunction_of_real_nonpos_spectrum {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} (hsplit : A.charpoly.Splits)
    (hnonpos : ∀ r ∈ A.charpoly.roots, r ≤ 0)
    (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    {c : Fin n → ℝ} (hc : c ≠ 0) :
    ∀ M : ℝ, ∃ T : ℝ, 0 ≤ T ∧
      M ≤ ∫ t in (0 : ℝ)..T, |c ⬝ᵥ (NormedSpace.exp ((-t) • A) *ᵥ b)| := by
  intro M
  obtain ⟨T, hT, hgt⟩ := unbounded_integral_abs_of_applyDiffFactors _
    (fun r hr ↦ hnonpos r (Multiset.mem_toList.mp hr))
    (contDiff_dot_exp_neg_smul_mulVec A c b)
    (switchingFunction_ne_zero_of_isControllable hctrl hc)
    (applyDiffFactors_charpoly_roots_eq_zero hsplit c b) M
  exact ⟨T, hT, hgt.le⟩

end SwitchingFunction

/-! ### Section 3: Reachable integral sets and global null-controllability -/

section GlobalNullControllability

private abbrev unitScalarBox : Set (Fin 1 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1

private lemma unitScalarBox_eq_boxControlConstraint :
    unitScalarBox = boxControlConstraint (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  rw [boxControlConstraint_def]

private lemma mem_unitScalarBox_iff {w : Fin 1 → ℝ} : w ∈ unitScalarBox ↔ |w 0| ≤ 1 := by
  rw [unitScalarBox_eq_boxControlConstraint, mem_boxControlConstraint_iff_abs]
  exact ⟨fun h ↦ h 0, fun h j ↦ by fin_cases j; exact h⟩

private lemma zero_mem_unitScalarBox : (0 : Fin 1 → ℝ) ∈ unitScalarBox :=
  mem_unitScalarBox_iff.mpr (by simp)

private lemma isCompact_unitScalarBox : IsCompact unitScalarBox :=
  unitScalarBox_eq_boxControlConstraint ▸ isCompact_boxControlConstraint _

private lemma convex_unitScalarBox : Convex ℝ unitScalarBox :=
  unitScalarBox_eq_boxControlConstraint ▸ convex_boxControlConstraint _

private lemma replicateCol_mulVec_eq_smul {n : ℕ} (b : Fin n → ℝ) (w : Fin 1 → ℝ) :
    Matrix.replicateCol (Fin 1) b *ᵥ w = w 0 • b := by
  ext i; simp [mulVec, dotProduct, Matrix.replicateCol_apply, mul_comm]

private lemma intervalIntegrable_exp_neg_smul_ctrl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) {u : ℝ → Fin 1 → ℝ} (hu : IsMeasurableControlOnIci unitScalarBox u)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *ᵥ
      (Matrix.replicateCol (Fin 1) b *ᵥ u s)) volume 0 T := by
  have h1 := hu.intervalIntegrable_mulVec (Matrix.replicateCol (Fin 1) b)
    isCompact_unitScalarBox.isBounded hT
  have haes : AEStronglyMeasurable
      (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ u s))
      (volume.restrict (Set.Ioc 0 T)) :=
    (continuous_fst.matrix_mulVec continuous_snd).comp_aestronglyMeasurable
      ((((continuous_exp_smul_mat A).comp continuous_neg).aestronglyMeasurable).prodMk
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp h1).1)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((((continuous_exp_smul_mat A).comp continuous_neg).matrix_mulVec
      continuous_const).continuousOn (s := Set.Icc 0 T))
  refine Integrable.mono' (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)) haes ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun s hs ↦ ?_
  rw [replicateCol_mulVec_eq_smul, mulVec_smul, norm_smul, Real.norm_eq_abs]
  have hu_le : |u s 0| ≤ 1 :=
    mem_unitScalarBox_iff.mp ((isMeasurableControlOnIci_iff.mp hu).2 s hs.1.le)
  calc |u s 0| * ‖NormedSpace.exp ((-s) • A) *ᵥ b‖
      ≤ 1 * M := mul_le_mul hu_le (hM s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) zero_le_one
    _ = M := one_mul _

private lemma linearVariationOfConstants_eq_zero_iff_integral {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) {u : ℝ → Fin 1 → ℝ}
    (hu : IsMeasurableControlOnIci unitScalarBox u) (x : Fin n → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    linearVariationOfConstants A (fun s ↦ Matrix.replicateCol (Fin 1) b *ᵥ u s) 0 x T = 0 ↔
      (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ
        (Matrix.replicateCol (Fin 1) b *ᵥ u s)) = -x := by
  have hint := intervalIntegrable_exp_neg_smul_ctrl A b hu hT
  have hcomm : NormedSpace.exp (T • A) *ᵥ
      (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ u s)) =
      ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) *ᵥ
        (Matrix.replicateCol (Fin 1) b *ᵥ u s) := by
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      (NormedSpace.exp (T • A)).mulVecLin.toContinuousLinearMap
    have hL := L.intervalIntegral_comp_comm hint
    dsimp [L] at hL
    rw [← hL]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mulVec_mulVec, ← Matrix.exp_add_of_commute (T • A) ((-s) • A)
      (((Commute.refl A).smul_left T).smul_right (-s)), ← add_smul, ← sub_eq_add_neg]
  rw [linearVariationOfConstants_def, sub_zero, ← hcomm, ← mulVec_add]
  constructor
  · intro h0
    have hmul := congrArg (NormedSpace.exp ((-T) • A) *ᵥ ·) h0
    rw [mulVec_zero, mulVec_mulVec, ← Matrix.exp_add_of_commute ((-T) • A) (T • A)
      (((Commute.refl A).smul_left (-T)).smul_right T), ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, one_mulVec] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  · intro h; rw [h, add_neg_cancel, mulVec_zero]

private def reachableIntegralSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (T : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ u : ℝ → Fin 1 → ℝ, IsMeasurableControlOnIci unitScalarBox u ∧
    (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ
      (Matrix.replicateCol (Fin 1) b *ᵥ u s)) = y}

private lemma convex_reachableIntegralSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    {T : ℝ} (hT : 0 ≤ T) : Convex ℝ (reachableIntegralSet A b T) := by
  rintro y₁ ⟨u₁, hu₁, rfl⟩ y₂ ⟨u₂, hu₂, rfl⟩ α β hα hβ hαβ
  let u : ℝ → Fin 1 → ℝ := fun s ↦ α • u₁ s + β • u₂ s
  have hu : IsMeasurableControlOnIci unitScalarBox u := by
    rw [isMeasurableControlOnIci_iff]
    refine ⟨fun j ↦ (measurable_const.mul ((isMeasurableControlOnIci_iff.mp hu₁).1 j)).add
        (measurable_const.mul ((isMeasurableControlOnIci_iff.mp hu₂).1 j)),
      fun s hs ↦ convex_unitScalarBox ((isMeasurableControlOnIci_iff.mp hu₁).2 s hs)
        ((isMeasurableControlOnIci_iff.mp hu₂).2 s hs) hα hβ hαβ⟩
  refine ⟨u, hu, ?_⟩
  have h1 : IntervalIntegrable
      (fun s ↦ α • (NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ u₁ s)))
      volume 0 T := (intervalIntegrable_exp_neg_smul_ctrl A b hu₁ hT).smul α
  have h2 : IntervalIntegrable
      (fun s ↦ β • (NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ u₂ s)))
      volume 0 T := (intervalIntegrable_exp_neg_smul_ctrl A b hu₂ hT).smul β
  have hcongr : (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ
      (Matrix.replicateCol (Fin 1) b *ᵥ u s)) =
      ∫ s in (0 : ℝ)..T,
        (α • (NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ u₁ s)) +
          β • (NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ u₂ s))) :=
    intervalIntegral.integral_congr fun s _ ↦ by simp [u, mulVec_add, mulVec_smul]
  rw [hcongr, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul]

private lemma reachableIntegralSet_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hle : T₁ ≤ T₂) :
    reachableIntegralSet A b T₁ ⊆ reachableIntegralSet A b T₂ := by
  rintro y ⟨u, hu, rfl⟩
  let u' : ℝ → Fin 1 → ℝ := fun s ↦ if s < T₁ then u s else 0
  have hu' : IsMeasurableControlOnIci unitScalarBox u' :=
    hu.ite_lt T₁ (isMeasurableControlOnIci_const zero_mem_unitScalarBox)
  refine ⟨u', hu', ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_neg_smul_ctrl A b hu' hT₁)
    ((intervalIntegrable_exp_neg_smul_ctrl A b hu' (hT₁.trans hle)).mono_set
      (by rw [Set.uIcc_of_le hle, Set.uIcc_of_le (hT₁.trans hle)]
          exact Set.Icc_subset_Icc_left hT₁))]
  have h1 : (∫ s in (0 : ℝ)..T₁, NormedSpace.exp ((-s) • A) *ᵥ
      (Matrix.replicateCol (Fin 1) b *ᵥ u' s)) =
      ∫ s in (0 : ℝ)..T₁, NormedSpace.exp ((-s) • A) *ᵥ
        (Matrix.replicateCol (Fin 1) b *ᵥ u s) := by
    rw [intervalIntegral.integral_of_le hT₁, intervalIntegral.integral_of_le hT₁]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ s ∂volume, s ≠ T₁ := by rw [ae_iff]; simp
    filter_upwards [hne] with s hs_ne hs_Ioc
    simp [u', lt_of_le_of_ne hs_Ioc.2 hs_ne]
  have h2 : (∫ s in T₁..T₂, NormedSpace.exp ((-s) • A) *ᵥ
      (Matrix.replicateCol (Fin 1) b *ᵥ u' s)) = 0 := by
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [u', not_lt.mpr hs.1.le]
  rw [h1, h2, add_zero]

/-- Gramian steering lemma: if `(A, b)` is controllable and `0 < T`, then for some `C ≥ 0`, every
`z ∈ ℝ^n` admits a piecewise continuous scalar control `v` supported on `[0, T]` with
`sup_{[0, T]} |v| ≤ C * ‖z‖` and `∫_0^T exp(-s A) (b * v(s)) ds = z`. -/
private lemma exists_gramian_control {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b)) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin n → ℝ,
      ∃ v : ℝ → Fin 1 → ℝ,
        (∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun s ↦ v s j))) ∧
        (∀ s, 0 ≤ s → s ≤ T → |v s 0| ≤ C * ‖z‖) ∧
        (∀ s, T < s → v s = 0) ∧
        (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ
          (Matrix.replicateCol (Fin 1) b *ᵥ v s)) = z := by
  let B := Matrix.replicateCol (Fin 1) b
  let W := weightedControllabilityGramian A B (fun _ ↦ 1) 0 T
  have hW_unit : IsUnit W := isUnit_weightedControllabilityGramian_of_isControllable hctrl hT
    continuousOn_const (fun _ _ ↦ zero_le_one) ⟨T / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩
  let Winv : Matrix (Fin n) (Fin n) ℝ := (hW_unit.unit⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ)
  have hWW : W * Winv = 1 := hW_unit.mul_val_inv
  let g : ℝ → Fin n → ℝ := fun s ↦ Winvᵀ *ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b)
  have hg_cont : Continuous g :=
    continuous_const.matrix_mulVec
      (((continuous_exp_smul_mat A).comp continuous_neg).matrix_mulVec continuous_const)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Set.Icc 0 T))
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT.le⟩)
  refine ⟨(n : ℝ) * C, by positivity, fun z ↦ ?_⟩
  let v : ℝ → Fin 1 → ℝ := fun s _ ↦ if s ≤ T then g s ⬝ᵥ z else 0
  refine ⟨v, fun j ↦ ?_, fun s hs0 hsT ↦ ?_, fun s hsT ↦ ?_, ?_⟩
  · exact Measurable.ite (measurable_subtype_coe measurableSet_Iic)
      ((hg_cont.dotProduct continuous_const).measurable.comp measurable_subtype_coe)
      measurable_const
  · simp only [v, hsT, ↓reduceIte]
    calc |g s ⬝ᵥ z| ≤ ∑ i : Fin n, |g s i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, C * ‖z‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul ((norm_le_pi_norm (g s) i).trans (hC s ⟨hs0, hsT⟩))
            (norm_le_pi_norm z i) (abs_nonneg _) hC_nn
      _ = (n : ℝ) * C * ‖z‖ := by simp [mul_assoc]
  · ext j; simp [v, not_le.mpr hsT]
  · have hv_eq : ∀ s ≤ T, v s = Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ (Winv *ᵥ z)) := by
      intro s hsT; ext j; fin_cases j
      change (if s ≤ T then g s ⬝ᵥ z else 0) =
        (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ (Winv *ᵥ z))) 0
      simp only [hsT, ↓reduceIte, g]
      have hBT : (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ (Winv *ᵥ z))) 0 =
          b ⬝ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ (Winv *ᵥ z)) := by
        simp [B, mulVec, dotProduct, Matrix.replicateCol_apply]
      rw [hBT]
      calc (Winvᵀ *ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b)) ⬝ᵥ z
          = (NormedSpace.exp ((-s) • A) *ᵥ b) ⬝ᵥ (Winv *ᵥ z) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              transpose_transpose, dotProduct_comm]
        _ = b ⬝ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ (Winv *ᵥ z)) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              ← Matrix.exp_transpose, Matrix.transpose_smul, dotProduct_comm]
    have hcongr : (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ v s)) =
        ∫ s in (0 : ℝ)..T,
          (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) *ᵥ (Winv *ᵥ z) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hT.le] at hs; rw [hv_eq s hs.2]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hcongr]
    let evalCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M *ᵥ (Winv *ᵥ z)
          map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ _
          map_smul' := fun r M ↦ by simp [smul_mulVec] }
    have hcont_mat : Continuous
        (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) := by
      have h1 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
        (continuous_exp_smul_mat A).comp continuous_neg
      have h2 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • Aᵀ)) :=
        (continuous_exp_smul_mat Aᵀ).comp continuous_neg
      exact ((h1.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul h2
    have hcomm :=
      evalCLM.intervalIntegral_comp_comm (hcont_mat.intervalIntegrable (μ := volume) 0 T)
    change (∫ s in (0 : ℝ)..T,
      evalCLM (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))) = z
    rw [hcomm]
    change (∫ s in (0 : ℝ)..T,
      NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) *ᵥ (Winv *ᵥ z) = z
    have hW_eq : (∫ s in (0 : ℝ)..T,
        NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) = W := by
      dsimp only [W]; rw [weightedControllabilityGramian_def]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp
    rw [hW_eq, mulVec_mulVec, hWW, one_mulVec]

private lemma zero_mem_interior_reachableIntegralSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    {T : ℝ} (hT : 0 < T) :
    (0 : Fin n → ℝ) ∈ interior (reachableIntegralSet A b T) := by
  obtain ⟨C, hC_nn, hgram⟩ := exists_gramian_control hctrl hT
  rw [mem_interior]
  refine ⟨Metric.ball 0 (1 / (C + 1)), fun z hz ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity)⟩
  obtain ⟨v, hv_meas, hv_le, hv_gt, hv_int⟩ := hgram z
  have hz_lt : ‖z‖ < 1 / (C + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hz
  refine ⟨v, (isMeasurableControlOnIci_iff.mpr ⟨hv_meas, fun s hs ↦ mem_unitScalarBox_iff.mpr ?_⟩),
    hv_int⟩
  by_cases hsT : s ≤ T
  · calc |v s 0| ≤ C * ‖z‖ := hv_le s hs hsT
      _ ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hz_lt.le hC_nn
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  · rw [hv_gt s (not_le.mp hsT)]; simp

private lemma linearMap_eq_dotProduct {n : ℕ} (f : StrongDual ℝ (Fin n → ℝ)) :
    ∃ c : Fin n → ℝ, (∀ y, f y = c ⬝ᵥ y) ∧ (f ≠ 0 → c ≠ 0) := by
  let c : Fin n → ℝ := fun i ↦ f (Pi.single i 1)
  have hf_eq : ∀ y : Fin n → ℝ, f y = c ⬝ᵥ y := fun y ↦ by
    conv_lhs => rw [show y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [dotProduct, map_sum, map_smul, c, mul_comm]
  exact ⟨c, hf_eq, fun hf hc0 ↦ hf (ContinuousLinearMap.ext fun y ↦ by simp [hf_eq y, hc0])⟩

private lemma measurable_signControl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c b : Fin n → ℝ) :
    IsMeasurableControlOnIci unitScalarBox
      (fun s (_ : Fin 1) ↦ if 0 ≤ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b) then (1 : ℝ) else -1) := by
  rw [isMeasurableControlOnIci_iff]
  have hcont : Continuous (fun s : ℝ ↦ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b)) :=
    (dotCLM c).continuous.comp
      (((continuous_exp_smul_mat A).comp continuous_neg).matrix_mulVec continuous_const)
  refine ⟨fun _ ↦ Measurable.ite (measurableSet_le measurable_const
      (hcont.measurable.comp measurable_subtype_coe)) measurable_const measurable_const,
    fun s _ ↦ mem_unitScalarBox_iff.mpr (by split_ifs <;> norm_num)⟩

private lemma dotProduct_integral_ctrl_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    {u : ℝ → Fin 1 → ℝ} (hu : IsMeasurableControlOnIci unitScalarBox u) {T : ℝ} (hT : 0 ≤ T) :
    c ⬝ᵥ (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ
      (Matrix.replicateCol (Fin 1) b *ᵥ u s)) =
      ∫ s in (0 : ℝ)..T, (c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b)) * u s 0 := by
  have hcomm :=
    (dotCLM c).intervalIntegral_comp_comm (intervalIntegrable_exp_neg_smul_ctrl A b hu hT)
  change (dotCLM c) (∫ s in (0 : ℝ)..T, _) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ u s)) = _
  rw [replicateCol_mulVec_eq_smul, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]

private lemma intervalIntegrable_switching_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) {u : ℝ → Fin 1 → ℝ} (hu : IsMeasurableControlOnIci unitScalarBox u)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s : ℝ ↦ (c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b)) * u s 0)
      volume 0 T := by
  have h1 := intervalIntegrable_exp_neg_smul_ctrl A b hu hT
  have h2 : IntervalIntegrable (fun s ↦ (dotCLM c) (NormedSpace.exp ((-s) • A) *ᵥ
      (Matrix.replicateCol (Fin 1) b *ᵥ u s))) volume 0 T :=
    ⟨(dotCLM c).integrable_comp h1.1, (dotCLM c).integrable_comp h1.2⟩
  exact h2.congr_ae (Eventually.of_forall fun s ↦ by
    change c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ u s)) = _
    rw [replicateCol_mulVec_eq_smul, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm])

/-- **Global bounded null-controllability under real nonpositive spectrum**: if `A ∈ M_n(ℝ)` has
real split characteristic polynomial with all roots `≤ 0` and `(A, b)` is Kalman controllable,
then every state `x ∈ ℝ^n` can be steered to `0` in finite nonnegative time by a measurable
`[-1, 1]`-valued scalar control. -/
theorem exists_unitBoxControl_steer_zero_of_real_nonpos_spectrum {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} (hsplit : A.charpoly.Splits)
    (hnonpos : ∀ r ∈ A.charpoly.roots, r ≤ 0)
    (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b)) (x : Fin n → ℝ) :
    ∃ (T : ℝ) (u : ℝ → Fin 1 → ℝ), 0 ≤ T ∧
      IsMeasurableControlOnIci (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) u ∧
      linearVariationOfConstants A (fun s ↦ Matrix.replicateCol (Fin 1) b *ᵥ u s) 0 x T = 0 := by
  let Rinf : Set (Fin n → ℝ) := ⋃ T ∈ Set.Ici (0 : ℝ), reachableIntegralSet A b T
  have hRinf_conv : Convex ℝ Rinf := by
    intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ
    obtain ⟨T₁, hT₁, hy₁_m⟩ := Set.mem_iUnion₂.mp hy₁
    obtain ⟨T₂, hT₂, hy₂_m⟩ := Set.mem_iUnion₂.mp hy₂
    have hT : 0 ≤ max T₁ T₂ := le_trans hT₁ (le_max_left _ _)
    exact Set.mem_iUnion₂.mpr ⟨max T₁ T₂, hT, convex_reachableIntegralSet A b hT
      (reachableIntegralSet_mono A b hT₁ (le_max_left _ _) hy₁_m)
      (reachableIntegralSet_mono A b hT₂ (le_max_right _ _) hy₂_m) hα hβ hαβ⟩
  have hRinf_int_ne : (interior Rinf).Nonempty :=
    ⟨0, interior_mono (Set.subset_biUnion_of_mem (u := fun T ↦ reachableIntegralSet A b T)
      (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num))
      (zero_mem_interior_reachableIntegralSet hctrl zero_lt_one)⟩
  have hmem_Rinf : -x ∈ Rinf := by
    by_contra hnot
    obtain ⟨f, hf_ne, hf_max⟩ := geometric_hahn_banach_of_nonempty_interior_point
      hRinf_conv (fun h ↦ hnot (interior_subset h)) hRinf_int_ne
    obtain ⟨c, hf_eq, hc_ne⟩ := linearMap_eq_dotProduct f
    let uc : ℝ → Fin 1 → ℝ :=
      fun s _ ↦ if 0 ≤ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b) then (1 : ℝ) else -1
    have huc := measurable_signControl A c b
    obtain ⟨T, hT, hgt⟩ := unbounded_integral_abs_switchingFunction_of_real_nonpos_spectrum
      hsplit hnonpos hctrl (hc_ne hf_ne) (c ⬝ᵥ (-x) + 1)
    let yT : Fin n → ℝ :=
      ∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ uc s)
    have hle : c ⬝ᵥ yT ≤ c ⬝ᵥ (-x) := by
      have := hf_max yT (Set.mem_iUnion₂.mpr ⟨T, hT, uc, huc, rfl⟩)
      rwa [hf_eq, hf_eq] at this
    have hdot_eq : c ⬝ᵥ yT = ∫ s in (0 : ℝ)..T, |c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b)| := by
      rw [dotProduct_integral_ctrl_eq A b c huc hT]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    linarith
  obtain ⟨T, hT, u, hu, hint⟩ := Set.mem_iUnion₂.mp hmem_Rinf
  exact ⟨T, u, hT, hu, (linearVariationOfConstants_eq_zero_iff_integral A b hu x hT).mpr hint⟩

/-- Nilpotent specialization of global bounded null-controllability: every controllable nilpotent
system `(A, b)` is globally null-controllable with scalar controls in `[-1, 1]`. -/
theorem exists_unitBoxControl_steer_zero_of_isNilpotent {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} (hA : IsNilpotent A)
    (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b)) (x : Fin n → ℝ) :
    ∃ (T : ℝ) (u : ℝ → Fin 1 → ℝ), 0 ≤ T ∧
      IsMeasurableControlOnIci (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) u ∧
      linearVariationOfConstants A (fun s ↦ Matrix.replicateCol (Fin 1) b *ᵥ u s) 0 x T = 0 := by
  have hchar : A.charpoly = X ^ n := by
    simpa [Fintype.card_fin] using (Matrix.isNilpotent_iff_charpoly_eq_X_pow (A := A)).mp hA
  exact exists_unitBoxControl_steer_zero_of_real_nonpos_spectrum
    (by rw [hchar]; exact Polynomial.Splits.X_pow n)
    (fun r hr ↦ by rw [hchar, Polynomial.roots_X_pow] at hr; simp at hr; linarith) hctrl x

end GlobalNullControllability

/-! ### Section 4: Canonical `n`-interval alternating parametrization and Pontryagin–Feldbaum -/

section PontryaginFeldbaum

/-- A scalar control `u : ℝ → Fin 1 → ℝ` on `(0, T)` has **at most `n` alternating bang-bang
switch intervals** if there exist an initial sign `u₀ ∈ {1, -1}` and `n` nonnegative durations
`t : Fin n → ℝ` summing to `T` such that `u s 0 = (-1)^i * u₀` a.e. on the `i`-th interval
`(∑_{j < i} t j, ∑_{j ≤ i} t j)`. -/
def HasAtMostNSwitchIntervals (n : ℕ) (T : ℝ) (u : ℝ → Fin 1 → ℝ) : Prop :=
  ∃ (u₀ : ℝ) (t : Fin n → ℝ), (u₀ = 1 ∨ u₀ = -1) ∧ (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = T ∧
    ∀ i : Fin n, ∀ᵐ s ∂(volume.restrict
      (Set.Ioo (∑ j : Fin n with j < i, t j) (∑ j : Fin n with j ≤ i, t j))),
      u s 0 = (-1 : ℝ) ^ (i : ℕ) * u₀

/-- Definitional unfolding of `Matrix.HasAtMostNSwitchIntervals`. -/
theorem hasAtMostNSwitchIntervals_def (n : ℕ) (T : ℝ) (u : ℝ → Fin 1 → ℝ) :
    HasAtMostNSwitchIntervals n T u =
      (∃ (u₀ : ℝ) (t : Fin n → ℝ), (u₀ = 1 ∨ u₀ = -1) ∧ (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = T ∧
        ∀ i : Fin n, ∀ᵐ s ∂(volume.restrict
          (Set.Ioo (∑ j : Fin n with j < i, t j) (∑ j : Fin n with j ≤ i, t j))),
          u s 0 = (-1 : ℝ) ^ (i : ℕ) * u₀) := by rfl

/-- Equivalence characterization of `Matrix.HasAtMostNSwitchIntervals`. -/
theorem hasAtMostNSwitchIntervals_iff {n : ℕ} {T : ℝ} {u : ℝ → Fin 1 → ℝ} :
    HasAtMostNSwitchIntervals n T u ↔
      ∃ (u₀ : ℝ) (t : Fin n → ℝ), (u₀ = 1 ∨ u₀ = -1) ∧ (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = T ∧
        ∀ i : Fin n, ∀ᵐ s ∂(volume.restrict
          (Set.Ioo (∑ j : Fin n with j < i, t j) (∑ j : Fin n with j ≤ i, t j))),
          u s 0 = (-1 : ℝ) ^ (i : ℕ) * u₀ := Iff.rfl

private lemma ae_Ioo_union_of_le {a b c : ℝ} {P : ℝ → Prop}
    (h1 : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), P s)
    (h2 : ∀ᵐ s ∂(volume.restrict (Set.Ioo b c)), P s) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioo a c)), P s := by
  rw [ae_restrict_iff' measurableSet_Ioo] at h1 h2 ⊢
  have hne : ∀ᵐ s ∂volume, s ≠ b := by rw [ae_iff]; simp
  filter_upwards [h1, h2, hne] with s hs1 hs2 hsb hsac
  rcases lt_or_gt_of_ne hsb with hlt | hgt
  · exact hs1 ⟨hsac.1, hlt⟩
  · exact hs2 ⟨hgt, hsac.2⟩

private lemma hasAtMostNSwitchIntervals_snoc {n : ℕ} {T₁ T₂ σ : ℝ} {u : ℝ → Fin 1 → ℝ}
    (hT : T₁ ≤ T₂) (h1 : HasAtMostNSwitchIntervals n T₁ u) (hσ : σ = 1 ∨ σ = -1)
    (h2 : ∀ᵐ s ∂(volume.restrict (Set.Ioo T₁ T₂)), u s 0 = σ) (hn : 1 ≤ n) :
    HasAtMostNSwitchIntervals (n + 1) T₂ u := by
  obtain ⟨u₀, d, hu₀, hd_nn, hd_sum, hd_ae⟩ := h1
  let L : ℝ := T₂ - T₁
  have hL_nn : 0 ≤ L := sub_nonneg.mpr hT
  have hsnoc_map : ∀ {S : Finset (Fin (n + 1))} {S' : Finset (Fin n)} (f : Fin n → ℝ) (a : ℝ),
      S = S'.map Fin.castSuccEmb → ∑ j ∈ S, Fin.snoc f a j = ∑ j ∈ S', f j := fun f a hS ↦ by
    rw [hS, Finset.sum_map]; simp
  have hsnoc_lt : ∀ (f : Fin n → ℝ) (a : ℝ) (i₀ : Fin n),
      (∑ j : Fin (n + 1) with j < i₀.castSucc, Fin.snoc f a j) = ∑ j : Fin n with j < i₀, f j :=
    fun f a i₀ ↦ hsnoc_map f a (by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.1, lt_trans hj i₀.2⟩, hj, rfl⟩, fun ⟨k, hk, heq⟩ ↦ heq ▸ hk⟩)
  have hsnoc_le : ∀ (f : Fin n → ℝ) (a : ℝ) (i₀ : Fin n),
      (∑ j : Fin (n + 1) with j ≤ i₀.castSucc, Fin.snoc f a j) = ∑ j : Fin n with j ≤ i₀, f j :=
    fun f a i₀ ↦ hsnoc_map f a (by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.1, lt_of_le_of_lt hj i₀.2⟩, hj, rfl⟩, fun ⟨k, hk, heq⟩ ↦ heq ▸ hk⟩)
  have hsnoc_lt_last : ∀ (f : Fin n → ℝ) (a : ℝ),
      (∑ j : Fin (n + 1) with j < Fin.last n, Fin.snoc f a j) = ∑ j : Fin n, f j :=
    fun f a ↦ hsnoc_map f a (by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, heq⟩ ↦ heq ▸ k.2⟩)
  have hsnoc_le_last : ∀ (f : Fin n → ℝ) (a : ℝ),
      (∑ j : Fin (n + 1) with j ≤ Fin.last n, Fin.snoc f a j) = (∑ j : Fin n, f j) + a :=
    fun f a ↦ by
      rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦ j ≤ Fin.last n) = Finset.univ by
        ext j; simp [Fin.le_last], Fin.sum_univ_castSucc]; simp
  by_cases hsame : σ = (-1 : ℝ) ^ (n - 1) * u₀
  · let lastIdx : Fin n := ⟨n - 1, by omega⟩
    let d' : Fin n → ℝ := fun i ↦ if i = lastIdx then d i + L else d i
    have hd'_sum : ∑ i : Fin n, d' i = T₂ := by
      have hite : ∀ i : Fin n, d' i = d i + if i = lastIdx then L else 0 := fun i ↦ by
        dsimp [d']; split_ifs <;> ring
      simp_rw [hite]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hd_sum, L]
    refine ⟨u₀, Fin.snoc d' 0, hu₀, fun i ↦ Fin.lastCases (by simp)
      (fun j ↦ by simp only [Fin.snoc_castSucc, d']; split_ifs <;> linarith [hd_nn j]) i,
      by rw [Fin.sum_univ_castSucc]; simp [hd'_sum], fun i ↦ Fin.lastCases ?_ (fun i₀ ↦ ?_) i⟩
    · rw [hsnoc_lt_last, hsnoc_le_last, add_zero, Set.Ioo_self, Measure.restrict_empty]; simp
    · rw [hsnoc_lt, hsnoc_le]
      have hlt_eq : (∑ j : Fin n with j < i₀, d' j) = ∑ j : Fin n with j < i₀, d j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj_ne : j ≠ lastIdx := fun heq ↦ by
            have hlt : j.1 < i₀.1 := (Finset.mem_filter.mp hj).2
            have hi₀_lt : i₀.1 < n := i₀.2
            subst heq; dsimp [lastIdx] at hlt; omega
          simp [d', hj_ne]
      rw [hlt_eq]
      by_cases hil : i₀ = lastIdx
      · subst hil
        have hle_all : (Finset.univ.filter fun j : Fin n ↦ j ≤ lastIdx) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Fin.le_def.mpr (by dsimp [lastIdx]; omega)
        have h1' := hd_ae lastIdx
        rw [hle_all, hd_sum] at h1'
        rw [hle_all, hd'_sum]
        refine ae_Ioo_union_of_le h1' ?_
        simpa [hsame, lastIdx] using h2
      · have hle_eq : (∑ j : Fin n with j ≤ i₀, d' j) = ∑ j : Fin n with j ≤ i₀, d j :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj_ne : j ≠ lastIdx := fun heq ↦ by
              have hle : j.1 ≤ i₀.1 := (Finset.mem_filter.mp hj).2
              have hi₀_lt : i₀.1 < n := i₀.2
              have hi₀_ne : i₀.1 ≠ n - 1 := fun h ↦ hil (Fin.ext h)
              subst heq; dsimp [lastIdx] at hle; omega
            simp [d', hj_ne]
        rw [hle_eq]; simpa using hd_ae i₀
  · have hsign_new : σ = (-1 : ℝ) ^ n * u₀ := by
      have hpow : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow, neg_mul]
      have hpm : (-1 : ℝ) ^ (n - 1) * u₀ = 1 ∨ (-1 : ℝ) ^ (n - 1) * u₀ = -1 := by
        rcases neg_one_pow_eq_or ℝ (n - 1) with h1 | h1 <;> rcases hu₀ with h2 | h2 <;>
          simp [h1, h2]
      rcases hσ with h1 | h1 <;> rcases hpm with h2 | h2
      · exact absurd (h1.trans h2.symm) hsame
      · linarith
      · linarith
      · exact absurd (h1.trans h2.symm) hsame
    refine ⟨u₀, Fin.snoc d L, hu₀, fun i ↦ Fin.lastCases (by simpa using hL_nn)
      (fun j ↦ by simpa using hd_nn j) i,
      by rw [Fin.sum_univ_castSucc]; simp [hd_sum, L], fun i ↦ Fin.lastCases ?_ (fun i₀ ↦ ?_) i⟩
    · rw [hsnoc_lt_last, hsnoc_le_last, hd_sum, show T₁ + L = T₂ by dsimp [L]; ring]
      simpa [hsign_new] using h2
    · rw [hsnoc_lt, hsnoc_le]; simpa using hd_ae i₀

private lemma const_sign_of_no_zeros_Ioo {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hno : ∀ s ∈ Set.Ioo a b, φ s ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ Set.Ioo a b, (if 0 < φ s then (1 : ℝ) else -1) = σ := by
  let mid : ℝ := (a + b) / 2
  have hmid : mid ∈ Set.Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  refine ⟨if 0 < φ mid then 1 else -1, by split_ifs <;> simp, fun s hs ↦ ?_⟩
  have hsame : 0 < φ s ↔ 0 < φ mid := by
    constructor <;> intro hpos
    · by_contra hle; push Not at hle
      have hneg : φ mid < 0 := lt_of_le_of_ne hle (hno mid hmid)
      rcases le_total s mid with hsm | hms
      · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hsm hφ_cont.continuousOn ⟨hneg.le, hpos.le⟩
        exact hno ξ ⟨lt_of_lt_of_le hs.1 hξ.1, lt_of_le_of_lt hξ.2 hmid.2⟩ hξ0
      · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc hms hφ_cont.continuousOn ⟨hneg.le, hpos.le⟩
        exact hno ξ ⟨lt_of_lt_of_le hmid.1 hξ.1, lt_of_le_of_lt hξ.2 hs.2⟩ hξ0
    · by_contra hle; push Not at hle
      have hneg : φ s < 0 := lt_of_le_of_ne hle (hno s hs)
      rcases le_total s mid with hsm | hms
      · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc hsm hφ_cont.continuousOn ⟨hneg.le, hpos.le⟩
        exact hno ξ ⟨lt_of_lt_of_le hs.1 hξ.1, lt_of_le_of_lt hξ.2 hmid.2⟩ hξ0
      · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hms hφ_cont.continuousOn ⟨hneg.le, hpos.le⟩
        exact hno ξ ⟨lt_of_lt_of_le hmid.1 hξ.1, lt_of_le_of_lt hξ.2 hs.2⟩ hξ0
  by_cases h : 0 < φ s
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hsame.mp h) hn)]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      ite_eq_right_iff.mpr (fun hp ↦ absurd (hsame.mpr hp) h)]

/-- Build `HasAtMostNSwitchIntervals n T u` by induction on `n` from a continuous switching
function `φ` with at most `n - 1` zeros on `(0, T)`. -/
private lemma hasAtMostNSwitchIntervals_of_switching :
    ∀ {n : ℕ} (_hn : 1 ≤ n) {T : ℝ} (_hT : 0 < T) {φ : ℝ → ℝ} (_hφ : Continuous φ)
      (_hZ_fin : {s ∈ Set.Ioo 0 T | φ s = 0}.Finite)
      (_hZ_card : {s ∈ Set.Ioo 0 T | φ s = 0}.ncard ≤ n - 1) {u : ℝ → Fin 1 → ℝ},
      (∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), u s 0 = if 0 < φ s then 1 else -1) →
      HasAtMostNSwitchIntervals n T u := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro _ T hT φ hφ hZ_fin hZ_card u hae
    by_cases hne : hZ_fin.toFinset.Nonempty
    · have hn1 : 1 ≤ n := by
        have hpos : 0 < hZ_fin.toFinset.card := Finset.card_pos.mpr hne
        rw [← Set.ncard_eq_toFinset_card _ hZ_fin] at hpos; omega
      let T₁ : ℝ := hZ_fin.toFinset.max' hne
      have hT₁_mem : T₁ ∈ Set.Ioo 0 T ∧ φ T₁ = 0 :=
        hZ_fin.mem_toFinset.mp (Finset.max'_mem _ hne)
      have hZ1_sub : {s ∈ Set.Ioo 0 T₁ | φ s = 0} ⊆ {s ∈ Set.Ioo 0 T | φ s = 0} \ {T₁} :=
        fun s hs ↦ ⟨⟨⟨hs.1.1, hs.1.2.trans hT₁_mem.1.2⟩, hs.2⟩, ne_of_lt hs.1.2⟩
      have hZ1_fin : {s ∈ Set.Ioo 0 T₁ | φ s = 0}.Finite :=
        hZ_fin.subset fun s hs ↦ (hZ1_sub hs).1
      have hZ1_card : {s ∈ Set.Ioo 0 T₁ | φ s = 0}.ncard ≤ n - 1 := by
        rw [Set.ncard_eq_toFinset_card _ hZ1_fin]
        have hsub : hZ1_fin.toFinset ⊆ hZ_fin.toFinset.erase T₁ := fun s hs ↦ by
          have hs' := hZ1_sub (hZ1_fin.mem_toFinset.mp hs)
          exact Finset.mem_erase.mpr ⟨hs'.2, hZ_fin.mem_toFinset.mpr hs'.1⟩
        have hcard_le : hZ1_fin.toFinset.card ≤ (hZ_fin.toFinset.erase T₁).card :=
          Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.max'_mem _ hne),
          ← Set.ncard_eq_toFinset_card _ hZ_fin] at hcard_le
        omega
      have h1 : HasAtMostNSwitchIntervals n T₁ u :=
        ih hn1 hT₁_mem.1.1 hφ hZ1_fin hZ1_card
          (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hT₁_mem.1.2.le) hae)
      have hno : ∀ s ∈ Set.Ioo T₁ T, φ s ≠ 0 := fun s hs h0 ↦ by
        have hmem : s ∈ hZ_fin.toFinset :=
          hZ_fin.mem_toFinset.mpr ⟨⟨hT₁_mem.1.1.trans hs.1, hs.2⟩, h0⟩
        exact absurd (Finset.le_max' _ s hmem) (not_le.mpr hs.1)
      obtain ⟨σ, hσ, hsign⟩ := const_sign_of_no_zeros_Ioo hT₁_mem.1.2 hφ hno
      have h2 : ∀ᵐ s ∂(volume.restrict (Set.Ioo T₁ T)), u s 0 = σ := by
        have hae2 := ae_restrict_of_ae_restrict_of_subset
          (Set.Ioo_subset_Ioo_left hT₁_mem.1.1.le) hae
        rw [ae_restrict_iff' measurableSet_Ioo] at hae2 ⊢
        filter_upwards [hae2] with s hs hsIoo
        rw [hs hsIoo, hsign s hsIoo]
      exact hasAtMostNSwitchIntervals_snoc hT₁_mem.1.2.le h1 hσ h2 hn1
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hno : ∀ s ∈ Set.Ioo 0 T, φ s ≠ 0 := fun s hs h0 ↦
        Finset.notMem_empty s (hne ▸ hZ_fin.mem_toFinset.mpr ⟨hs, h0⟩)
      obtain ⟨σ, hσ, hsign⟩ := const_sign_of_no_zeros_Ioo hT hφ hno
      let t : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then T else 0
      refine ⟨σ, t, hσ, fun i ↦ by dsimp [t]; split_ifs <;> linarith,
        by simp [t, Finset.sum_ite_eq'], fun i ↦ ?_⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hlt0 : (∑ j : Fin (n + 1) with j < (0 : Fin (n + 1)), t j) = 0 := by simp
        have hle0 : (∑ j : Fin (n + 1) with j ≤ (0 : Fin (n + 1)), t j) = T := by
          have : (Finset.univ.filter fun j : Fin (n + 1) ↦ j ≤ 0) = {0} := by
            ext j; simp
          rw [this, Finset.sum_singleton]; simp [t]
        rw [hlt0, hle0, Fin.val_zero, pow_zero, one_mul, ae_restrict_iff' measurableSet_Ioo]
        rw [ae_restrict_iff' measurableSet_Ioo] at hae
        filter_upwards [hae] with s hs hsIoo
        rw [hs hsIoo, hsign s hsIoo]
      · have hti : t i = 0 := by simp [t, hi0]
        have heq : (∑ j : Fin (n + 1) with j ≤ i, t j) = ∑ j : Fin (n + 1) with j < i, t j := by
          have hset : (Finset.univ.filter fun j : Fin (n + 1) ↦ j ≤ i) =
              insert i (Finset.univ.filter fun j : Fin (n + 1) ↦ j < i) := by
            ext j; simp [le_iff_eq_or_lt]
          rw [hset, Finset.sum_insert (by simp), hti, zero_add]
        rw [heq, Set.Ioo_self, Measure.restrict_empty]; simp

/-- If `T > 0` is time-optimal for steering `x` to `0` under controllable `(A, b)`, then
`-x ∉ interior (reachableIntegralSet A b T)`. -/
private lemma not_mem_interior_reachableIntegralSet_of_timeOptimal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b)) {x : Fin n → ℝ} {T : ℝ}
    (hT_pos : 0 < T) {u : ℝ → Fin 1 → ℝ}
    (hopt : IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b) unitScalarBox x T u) :
    -x ∉ interior (reachableIntegralSet A b T) := by
  intro hx_int
  have hcont_scale : ContinuousAt (fun ε : ℝ ↦ (1 + ε) • (-x)) 0 :=
    ((continuous_const.add continuous_id).smul continuous_const).continuousAt
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont_scale.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hx_int)))
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨v, hv_adm, hv_int⟩ := interior_subset (hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith))
  let r : ℝ := (1 + ε)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let w : ℝ → Fin 1 → ℝ := fun s ↦ r • v s
  have hw_le : ∀ s ≥ 0, |w s 0| ≤ r := fun s hs ↦ by
    have hv_le := mem_unitScalarBox_iff.mp ((isMeasurableControlOnIci_iff.mp hv_adm).2 s hs)
    change |r * v s 0| ≤ r; rw [abs_mul, abs_of_pos hr_pos]; nlinarith
  have hw_adm : IsMeasurableControlOnIci unitScalarBox w :=
    isMeasurableControlOnIci_iff.mpr
      ⟨fun j ↦ measurable_const.mul ((isMeasurableControlOnIci_iff.mp hv_adm).1 j),
        fun s hs ↦ mem_unitScalarBox_iff.mpr ((hw_le s hs).trans hr_lt.le)⟩
  have hw_int : (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ
      (Matrix.replicateCol (Fin 1) b *ᵥ w s)) = -x := by
    have hcongr : (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ
        (Matrix.replicateCol (Fin 1) b *ᵥ w s)) =
        ∫ s in (0 : ℝ)..T, r • (NormedSpace.exp ((-s) • A) *ᵥ
          (Matrix.replicateCol (Fin 1) b *ᵥ v s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by simp [w, mulVec_smul]
    rw [hcongr, intervalIntegral.integral_smul, hv_int, smul_smul,
      inv_mul_cancel₀ (by linarith), one_smul]
  obtain ⟨C, hC_nn, hgram⟩ := exists_gramian_control hctrl (half_pos hT_pos)
  let y : ℝ → Fin n → ℝ := fun t ↦
    ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ w s)
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := by
    rw [← Set.uIcc_of_le hT_pos.le]
    exact intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le hT_pos.le]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).mp
            (intervalIntegrable_exp_neg_smul_ctrl A b hw_adm hT_pos.le))
  have hy_tend : Tendsto (fun t ↦ -x - y t) (𝓝[Set.Icc 0 T] T) (𝓝 0) := by
    have hlim : Tendsto y (𝓝[Set.Icc 0 T] T) (𝓝 (-x)) := by
      have hcw : Tendsto y (𝓝[Set.Icc 0 T] T) (𝓝 (y T)) :=
        hy_cont.continuousWithinAt ⟨hT_pos.le, le_rfl⟩
      rw [show y T = -x from hw_int] at hcw; exact hcw
    simpa only [sub_self] using (tendsto_const_nhds (x := -x)).sub hlim
  obtain ⟨γ, hγ_pos, hγ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hy_tend (Metric.ball_mem_nhds 0 (show 0 < (1 - r) / (C + 1) by positivity)))
  let t₁ : ℝ := max (T / 2) (T - γ / 2)
  have ht₁_ge : T / 2 ≤ t₁ := le_max_left _ _
  have ht₁_nn : 0 ≤ t₁ := (half_pos hT_pos).le.trans ht₁_ge
  have ht₁_lt : t₁ < T := max_lt (by linarith) (by linarith)
  have hz_small : ‖-x - y t₁‖ < (1 - r) / (C + 1) := by
    have hdist : dist t₁ T < γ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt), neg_sub]
      linarith [le_max_right (T / 2) (T - γ / 2)]
    simpa [Metric.mem_ball, dist_zero_right] using hγ_ball ⟨hdist, ht₁_nn, ht₁_lt.le⟩
  obtain ⟨vc, hvc_meas, hvc_le, hvc_gt, hvc_int⟩ := hgram (-x - y t₁)
  have hvc_bd : C * ‖-x - y t₁‖ ≤ 1 - r := by
    calc C * ‖-x - y t₁‖ ≤ C * ((1 - r) / (C + 1)) :=
          mul_le_mul_of_nonneg_left hz_small.le hC_nn
      _ = (C / (C + 1)) * (1 - r) := by ring
      _ ≤ 1 * (1 - r) := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).mpr (by linarith)) (by linarith)
      _ = 1 - r := one_mul _
  let uNew : ℝ → Fin 1 → ℝ := fun s ↦ w s + vc s
  have hvc_box : IsMeasurableControlOnIci unitScalarBox vc :=
    isMeasurableControlOnIci_iff.mpr ⟨hvc_meas, fun s hs ↦ mem_unitScalarBox_iff.mpr <| by
      by_cases hs_half : s ≤ T / 2
      · linarith [hvc_le s hs hs_half]
      · rw [hvc_gt s (not_le.mp hs_half)]; simp⟩
  have huNew_adm : IsMeasurableControlOnIci unitScalarBox uNew :=
    isMeasurableControlOnIci_iff.mpr
      ⟨fun j ↦ ((isMeasurableControlOnIci_iff.mp hw_adm).1 j).add (hvc_meas j),
        fun s hs ↦ mem_unitScalarBox_iff.mpr <| by
          change |w s 0 + vc s 0| ≤ 1
          by_cases hs_half : s ≤ T / 2
          · calc |w s 0 + vc s 0| ≤ |w s 0| + |vc s 0| := abs_add_le _ _
              _ ≤ r + (1 - r) := add_le_add (hw_le s hs) ((hvc_le s hs hs_half).trans hvc_bd)
              _ = 1 := by ring
          · rw [hvc_gt s (not_le.mp hs_half)]; simp only [Pi.zero_apply, add_zero]
            exact (hw_le s hs).trans hr_lt.le⟩
  have huNew_int : (∫ s in (0 : ℝ)..t₁, NormedSpace.exp ((-s) • A) *ᵥ
      (Matrix.replicateCol (Fin 1) b *ᵥ uNew s)) = -x := by
    have hcongr : (∫ s in (0 : ℝ)..t₁, NormedSpace.exp ((-s) • A) *ᵥ
        (Matrix.replicateCol (Fin 1) b *ᵥ uNew s)) =
        ∫ s in (0 : ℝ)..t₁,
          (NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ w s) +
            NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ vc s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by simp [uNew, mulVec_add]
    rw [hcongr, intervalIntegral.integral_add
        (intervalIntegrable_exp_neg_smul_ctrl A b hw_adm ht₁_nn)
        (intervalIntegrable_exp_neg_smul_ctrl A b hvc_box ht₁_nn)]
    have hvc_split := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_neg_smul_ctrl A b hvc_box (half_pos hT_pos).le)
      ((intervalIntegrable_exp_neg_smul_ctrl A b hvc_box ht₁_nn).mono_set
        (by rw [Set.uIcc_of_le ht₁_ge, Set.uIcc_of_le ht₁_nn]
            exact Set.Icc_subset_Icc_left (half_pos hT_pos).le))
    have hvc_tail : (∫ s in (T / 2)..t₁, NormedSpace.exp ((-s) • A) *ᵥ
        (Matrix.replicateCol (Fin 1) b *ᵥ vc s)) = 0 := by
      rw [intervalIntegral.integral_of_le ht₁_ge]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [hvc_gt s hs.1, mulVec_zero, mulVec_zero]
    rw [← hvc_split, hvc_int, hvc_tail, add_zero]
    change y t₁ + (-x - y t₁) = -x; abel
  have hle_T := (isTimeOptimalLinearControl_iff.mp hopt).2.2.2 t₁ ht₁_nn uNew huNew_adm
    ((linearVariationOfConstants_eq_zero_iff_integral A b huNew_adm x ht₁_nn).mpr huNew_int)
  linarith

/-- **Pontryagin–Feldbaum theorem (conditional version)**: for any controllable real-spectrum
scalar system `(A, b)` (`n ≥ 1`), whenever `x` is null-controllable with `[-1, 1]`-valued controls,
there exists a time-optimal control `(T, u)` which is bang-bang a.e. on `(0, T)`, has at most `n`
alternating switch intervals (at most `n - 1` switches), and is unique (same optimal time `T` and
equal a.e. on `(0, T)`). -/
theorem timeOptimal_scalar_realSpectrum_of_controllable_to_zero {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} (hsplit : A.charpoly.Splits)
    (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b)) {x : Fin n → ℝ}
    (hreach : ∃ (T : ℝ) (u : ℝ → Fin 1 → ℝ), 0 ≤ T ∧
      IsMeasurableControlOnIci (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) u ∧
      linearVariationOfConstants A (fun s ↦ Matrix.replicateCol (Fin 1) b *ᵥ u s) 0 x T = 0) :
    ∃ (T : ℝ) (u : ℝ → Fin 1 → ℝ),
      IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b)
        (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) x T u ∧
      HasAtMostNSwitchIntervals n T u ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), u s 0 = 1 ∨ u s 0 = -1) ∧
      (∀ T' u', IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b)
        (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) x T' u' →
        T' = T ∧ ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), u' s = u s) := by
  obtain ⟨T, u, hopt⟩ := (exists_isLeast_timeOptimal_linearVariationOfConstants A
    (Matrix.replicateCol (Fin 1) b) ⟨0, zero_mem_unitScalarBox⟩ isCompact_unitScalarBox
    convex_unitScalarBox x).mpr hreach
  have hT_nn : 0 ≤ T := (isTimeOptimalLinearControl_iff.mp hopt).2.1
  have hT_uniq : ∀ T' u', IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b)
      unitScalarBox x T' u' → T' = T := fun T' u' hopt' ↦
    le_antisymm
      ((isTimeOptimalLinearControl_iff.mp hopt').2.2.2 T hT_nn u
        (isTimeOptimalLinearControl_iff.mp hopt).1 (isTimeOptimalLinearControl_iff.mp hopt).2.2.1)
      ((isTimeOptimalLinearControl_iff.mp hopt).2.2.2 T'
        (isTimeOptimalLinearControl_iff.mp hopt').2.1 u'
        (isTimeOptimalLinearControl_iff.mp hopt').1 (isTimeOptimalLinearControl_iff.mp hopt').2.2.1)
  rcases hT_nn.eq_or_lt with hT0 | hT_pos
  · subst hT0
    refine ⟨0, u, hopt,
      ⟨1, fun _ ↦ 0, Or.inl rfl, fun _ ↦ le_rfl, by simp, fun _ ↦ by simp [Measure.restrict_empty]⟩,
      by simp [Measure.restrict_empty],
      fun T' u' hopt' ↦ ⟨hT_uniq T' u' hopt', by simp [Measure.restrict_empty]⟩⟩
  · obtain ⟨f, hf_ne, hf_max⟩ := geometric_hahn_banach_of_nonempty_interior_point
      (convex_reachableIntegralSet A b hT_pos.le)
      (not_mem_interior_reachableIntegralSet_of_timeOptimal hctrl hT_pos hopt)
      ⟨0, zero_mem_interior_reachableIntegralSet hctrl hT_pos⟩
    obtain ⟨c, hf_eq, hc_ne⟩ := linearMap_eq_dotProduct f
    let φ : ℝ → ℝ := fun s ↦ c ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b)
    have hφ_cont : Continuous φ := (dotCLM c).continuous.comp
      (((continuous_exp_smul_mat A).comp continuous_neg).matrix_mulVec continuous_const)
    obtain ⟨hZ_fin, hZ_card⟩ := ncard_zeros_switchingFunction_le hsplit hctrl (hc_ne hf_ne)
    have hae_sign : ∀ v : ℝ → Fin 1 → ℝ,
        IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b) unitScalarBox x T v →
        ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), v s 0 = if 0 < φ s then 1 else -1 := by
      intro v hv_opt
      have hv_adm := (isTimeOptimalLinearControl_iff.mp hv_opt).1
      have hv_int := (linearVariationOfConstants_eq_zero_iff_integral A b hv_adm x hT_pos.le).mp
        (isTimeOptimalLinearControl_iff.mp hv_opt).2.2.1
      let uc : ℝ → Fin 1 → ℝ := fun s _ ↦ if 0 ≤ φ s then 1 else -1
      have huc := measurable_signControl A c b
      let y_uc : Fin n → ℝ := ∫ s in (0 : ℝ)..T,
        NormedSpace.exp ((-s) • A) *ᵥ (Matrix.replicateCol (Fin 1) b *ᵥ uc s)
      have hmax_le : c ⬝ᵥ y_uc ≤ c ⬝ᵥ (-x) := by
        have := hf_max y_uc ⟨uc, huc, rfl⟩; rwa [hf_eq, hf_eq] at this
      have hdot_uc : c ⬝ᵥ y_uc = ∫ s in (0 : ℝ)..T, |φ s| := by
        rw [dotProduct_integral_ctrl_eq A b c huc hT_pos.le]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        split_ifs with h
        · rw [mul_one, abs_of_nonneg h]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
      have hdot_v : c ⬝ᵥ (-x) = ∫ s in (0 : ℝ)..T, φ s * v s 0 := by
        rw [← hv_int, dotProduct_integral_ctrl_eq A b c hv_adm hT_pos.le]
      have hφv_int : IntervalIntegrable (fun s ↦ φ s * v s 0) volume 0 T :=
        intervalIntegrable_switching_mul A b c hv_adm hT_pos.le
      have hdiff_int : IntegrableOn (fun s ↦ |φ s| - φ s * v s 0) (Set.Ioc 0 T) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp
          ((hφ_cont.abs.intervalIntegrable 0 T).sub hφv_int)
      have hdiff_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)] (fun s ↦ |φ s| - φ s * v s 0) := by
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun s hs ↦ ?_
        have hv_le :=
          mem_unitScalarBox_iff.mp ((isMeasurableControlOnIci_iff.mp hv_adm).2 s hs.1.le)
        have hmul_le : φ s * v s 0 ≤ |φ s| := calc
          φ s * v s 0 ≤ |φ s * v s 0| := le_abs_self _
          _ = |φ s| * |v s 0| := abs_mul _ _
          _ ≤ |φ s| * 1 := mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)
          _ = |φ s| := mul_one _
        change (0 : ℝ) ≤ |φ s| - φ s * v s 0; linarith
      have hint_zero : ∫ s in Set.Ioc 0 T, (|φ s| - φ s * v s 0) = 0 :=
        le_antisymm (by
          rw [← intervalIntegral.integral_of_le hT_pos.le,
            intervalIntegral.integral_sub (hφ_cont.abs.intervalIntegrable 0 T) hφv_int]
          linarith) (setIntegral_nonneg_ae measurableSet_Ioc
            (by rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc] at hdiff_nn; exact hdiff_nn))
      have hae_eq0 := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self
        ((integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hint_zero)
      have hae_nz : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), φ s ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simpa [φ] using hZ_fin.countable.measure_zero volume)
      filter_upwards [hae_eq0, hae_nz] with s hs_eq hs_nz
      have hmul : φ s * v s 0 = |φ s| := by
        have : |φ s| - φ s * v s 0 = 0 := hs_eq; linarith
      rcases lt_or_gt_of_ne hs_nz with hneg | hpos
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_lt.mpr hneg.le)),
          abs_of_neg hneg] at *
        nlinarith
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hpos hn), abs_of_pos hpos] at *
        nlinarith
    have hae_u := hae_sign u hopt
    have hZ0_sub : {s ∈ Set.Ioo 0 T | φ s = 0} ⊆ {s : ℝ | φ s = 0} := fun _ h ↦ h.2
    have hZ0_fin : {s ∈ Set.Ioo 0 T | φ s = 0}.Finite := hZ_fin.subset hZ0_sub
    have hZ0_card : {s ∈ Set.Ioo 0 T | φ s = 0}.ncard ≤ n - 1 :=
      (Set.ncard_le_ncard hZ0_sub hZ_fin).trans hZ_card
    refine ⟨T, u, hopt,
      hasAtMostNSwitchIntervals_of_switching hn hT_pos hφ_cont hZ0_fin hZ0_card hae_u,
      by filter_upwards [hae_u] with s hs; rw [hs]; split_ifs <;> simp,
      fun T' u' hopt' ↦ ?_⟩
    have hTeq := hT_uniq T' u' hopt'
    refine ⟨hTeq, ?_⟩
    filter_upwards [hae_u, hae_sign u' (hTeq ▸ hopt')] with s hsu hsu'
    ext j; fin_cases j; change u' s 0 = u s 0; rw [hsu', hsu]

/-- **Pontryagin–Feldbaum theorem (global version)**: if `A ∈ M_n(ℝ)` (`n ≥ 1`) has real split
characteristic polynomial with all roots `≤ 0` and `(A, b)` is Kalman controllable, then every
state `x ∈ ℝ^n` admits a unique time-optimal `[-1, 1]`-valued control `(T, u)`, which is bang-bang
a.e. on `(0, T)` and has at most `n` alternating switch intervals (at most `n - 1` switches). -/
theorem timeOptimal_scalar_realNonposSpectrum {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} (hsplit : A.charpoly.Splits)
    (hnonpos : ∀ r ∈ A.charpoly.roots, r ≤ 0)
    (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b)) (x : Fin n → ℝ) :
    ∃ (T : ℝ) (u : ℝ → Fin 1 → ℝ),
      IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b)
        (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) x T u ∧
      HasAtMostNSwitchIntervals n T u ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), u s 0 = 1 ∨ u s 0 = -1) ∧
      (∀ T' u', IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b)
        (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) x T' u' →
        T' = T ∧ ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), u' s = u s) :=
  timeOptimal_scalar_realSpectrum_of_controllable_to_zero hn hsplit hctrl
    (exists_unitBoxControl_steer_zero_of_real_nonpos_spectrum hsplit hnonpos hctrl x)

/-- **Pontryagin–Feldbaum theorem (nilpotent specialization)**: every controllable nilpotent scalar
system `(A, b)` (`n ≥ 1`) admits a unique time-optimal `[-1, 1]`-valued control from every state
`x ∈ ℝ^n`, which is bang-bang a.e. and has at most `n - 1` switchings. -/
theorem timeOptimal_scalar_isNilpotent {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} (hA : IsNilpotent A)
    (hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b)) (x : Fin n → ℝ) :
    ∃ (T : ℝ) (u : ℝ → Fin 1 → ℝ),
      IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b)
        (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) x T u ∧
      HasAtMostNSwitchIntervals n T u ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), u s 0 = 1 ∨ u s 0 = -1) ∧
      (∀ T' u', IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b)
        (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) x T' u' →
        T' = T ∧ ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), u' s = u s) := by
  have hchar : A.charpoly = X ^ n := by
    simpa [Fintype.card_fin] using (Matrix.isNilpotent_iff_charpoly_eq_X_pow (A := A)).mp hA
  exact timeOptimal_scalar_realNonposSpectrum hn
    (by rw [hchar]; exact Polynomial.Splits.X_pow n)
    (fun r hr ↦ by rw [hchar, Polynomial.roots_X_pow] at hr; simp at hr; linarith) hctrl x

end PontryaginFeldbaum

/-! ### Section 5: Sharpness and base-case witnesses -/

section Witnesses

private lemma isControllable_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    A.IsControllable (Matrix.replicateCol (Fin 1) (![1] : Fin 1 → ℝ)) := by
  rw [← controllabilityRank_eq_card_iff_isControllable,
    controllabilityRank_eq_card_iff_subspace_eq_top,
    controllabilitySubspace_replicateCol_eq_range_controllabilityVectorMatrix, eq_top_iff]
  intro v _
  refine LinearMap.mem_range.mpr ⟨fun _ ↦ v 0, ?_⟩
  ext i; fin_cases i
  simp only [mulVecLin_apply, mulVec, dotProduct, controllabilityVectorMatrix_apply]
  rw [Fintype.sum_eq_single (⟨0, by simp⟩ : Fin (Fintype.card (Fin 1))) (fun k hk ↦ by
    have hk1 : k.1 < 1 := by simpa using k.2
    exact absurd (Fin.ext (show k.1 = 0 by omega)) hk)]
  simp

/-- **Sharpness witness**: for `n = 1`, `A = !![(1 : ℝ)]`, `b = ![1]`, `x = ![2]`, `A` has real
split characteristic polynomial and `(A, b)` is controllable, yet `x` cannot be steered to `0` by
any measurable `[-1, 1]`-valued control. -/
theorem not_exists_unitBoxControl_steer_zero_fin_one_pos_eigenvalue :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    let b : Fin 1 → ℝ := ![1]
    let x : Fin 1 → ℝ := ![2]
    A.charpoly.Splits ∧
    A.IsControllable (Matrix.replicateCol (Fin 1) b) ∧
    ¬ ∃ (T : ℝ) (u : ℝ → Fin 1 → ℝ), 0 ≤ T ∧
      IsMeasurableControlOnIci (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) u ∧
      linearVariationOfConstants A (fun s ↦ Matrix.replicateCol (Fin 1) b *ᵥ u s) 0 x T = 0 := by
  intro A b x
  have hA1 : A = 1 := by ext i j; fin_cases i; fin_cases j; simp [A]
  refine ⟨by rw [hA1, Matrix.charpoly_one]; simp [show (X - 1 : ℝ[X]) = X - C 1 by simp,
    Polynomial.Splits.X_sub_C], isControllable_fin_one A, ?_⟩
  rintro ⟨T, u, hT, hu, hsteer⟩
  have hdot := dotProduct_integral_ctrl_eq A b (![1] : Fin 1 → ℝ) hu hT
  rw [(linearVariationOfConstants_eq_zero_iff_integral A b hu x hT).mp hsteer] at hdot
  have hexp : ∀ s : ℝ, (![1] : Fin 1 → ℝ) ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b) =
      Real.exp (-s) := fun s ↦ by
    have hdiag : (-s) • A = Matrix.diagonal (fun _ : Fin 1 ↦ -s) := by
      ext i j; fin_cases i; fin_cases j; simp [hA1]
    rw [hdiag, Matrix.exp_diagonal]; simp [dotProduct, mulVec, b, Real.exp_eq_exp_ℝ]
  rw [show (![1] : Fin 1 → ℝ) ⬝ᵥ (-x) = -2 by simp [dotProduct, x],
    intervalIntegral.integral_congr fun s _ ↦ by rw [hexp s]] at hdot
  have hprod_int : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s) * u s 0) volume 0 T :=
    (intervalIntegrable_switching_mul A b (![1] : Fin 1 → ℝ) hu hT).congr_ae
      (Eventually.of_forall fun s ↦ by dsimp only; rw [hexp s])
  have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-s)) := Real.continuous_exp.comp continuous_neg
  have habs_le : |∫ s in (0 : ℝ)..T, Real.exp (-s) * u s 0| ≤
      ∫ s in (0 : ℝ)..T, Real.exp (-s) :=
    (intervalIntegral.abs_integral_le_integral_abs hT).trans <|
      intervalIntegral.integral_mono_on hT hprod_int.abs (hcont_exp.intervalIntegrable 0 T)
        fun s hs ↦ by
          have hu_le := mem_unitScalarBox_iff.mp ((isMeasurableControlOnIci_iff.mp hu).2 s hs.1)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]; nlinarith [Real.exp_pos (-s)]
  have hexp_int : (∫ s in (0 : ℝ)..T, Real.exp (-s)) = 1 - Real.exp (-T) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (((hasDerivAt_neg s).exp).neg).congr_deriv (by ring))
      (hcont_exp.intervalIntegrable 0 T)]
    simp; ring
  rw [← hdot, hexp_int] at habs_le; norm_num at habs_le; linarith [Real.exp_pos (-T)]

/-- **Base-case witness**: for the 1D integrator `n = 1`, `A = 0`, `b = ![1]`, `x = ![2]`, the
unique time-optimal control has optimal time `T = 2`, constant control `u(t) = -1` a.e. on
`(0, 2)`, and satisfies `HasAtMostNSwitchIntervals 1 2 u`. -/
theorem timeOptimal_fin_one_integrator_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b : Fin 1 → ℝ := ![1]
    let x : Fin 1 → ℝ := ![2]
    let u₀ : ℝ → Fin 1 → ℝ := fun _ _ ↦ -1
    IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b)
      (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) x 2 u₀ ∧
    HasAtMostNSwitchIntervals 1 2 u₀ ∧
    ∀ T' u', IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b)
      (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) x T' u' →
      T' = 2 ∧ ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 2)), u' s = u₀ s := by
  intro A b x u₀
  have hctrl : A.IsControllable (Matrix.replicateCol (Fin 1) b) := isControllable_fin_one A
  have hu₀_adm : IsMeasurableControlOnIci unitScalarBox u₀ :=
    isMeasurableControlOnIci_const (mem_unitScalarBox_iff.mpr (by norm_num [u₀]))
  have hu₀_steer : linearVariationOfConstants A
      (fun s ↦ Matrix.replicateCol (Fin 1) b *ᵥ u₀ s) 0 x 2 = 0 := by
    rw [linearVariationOfConstants_eq_zero_iff_integral A b hu₀_adm x (by norm_num)]
    ext i; fin_cases i
    rw [intervalIntegral.integral_congr fun s _ ↦ show NormedSpace.exp ((-s) • A) *ᵥ
        (Matrix.replicateCol (Fin 1) b *ᵥ u₀ s) = (![-1] : Fin 1 → ℝ) by
      ext j; fin_cases j; simp [A, b, u₀, mulVec, dotProduct, Matrix.replicateCol_apply],
      intervalIntegral.integral_const]
    simp [x]
  have hopt_u₀ : IsTimeOptimalLinearControl A (Matrix.replicateCol (Fin 1) b)
      unitScalarBox x 2 u₀ := by
    rw [isTimeOptimalLinearControl_iff]
    refine ⟨hu₀_adm, by norm_num, hu₀_steer, fun t ht u hu hsteer ↦ ?_⟩
    have hdot := dotProduct_integral_ctrl_eq A b (![1] : Fin 1 → ℝ) hu ht
    have hcongr_u : (∫ s in (0 : ℝ)..t,
        ((![1] : Fin 1 → ℝ) ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ b)) * u s 0) =
        ∫ s in (0 : ℝ)..t, u s 0 :=
      intervalIntegral.integral_congr fun s _ ↦ by simp [A, b, dotProduct]
    rw [(linearVariationOfConstants_eq_zero_iff_integral A b hu x ht).mp hsteer,
      show (![1] : Fin 1 → ℝ) ⬝ᵥ (-x) = -2 by simp [dotProduct, x], hcongr_u] at hdot
    have hu_int : IntervalIntegrable (fun s : ℝ ↦ u s 0) volume 0 t :=
      (intervalIntegrable_switching_mul A b (![1] : Fin 1 → ℝ) hu ht).congr_ae
        (Eventually.of_forall fun s ↦ by simp [A, b, dotProduct])
    have hle : |∫ s in (0 : ℝ)..t, u s 0| ≤ t :=
      (intervalIntegral.abs_integral_le_integral_abs ht).trans <|
        (intervalIntegral.integral_mono_on ht hu_int.abs intervalIntegrable_const fun s hs ↦
          mem_unitScalarBox_iff.mp ((isMeasurableControlOnIci_iff.mp hu).2 s hs.1)).trans
          (by simp)
    rw [← hdot] at hle; norm_num at hle; exact hle
  have hsw : HasAtMostNSwitchIntervals 1 2 u₀ :=
    ⟨-1, fun _ ↦ 2, Or.inr rfl, fun _ ↦ by norm_num, by simp, fun i ↦ by
      fin_cases i; exact Eventually.of_forall fun _ ↦ by simp [u₀]⟩
  obtain ⟨T, u, _, _, _, huniq⟩ :=
    timeOptimal_scalar_isNilpotent (n := 1) le_rfl (IsNilpotent.zero : IsNilpotent A) hctrl x
  obtain ⟨h2T, hae_u0⟩ := huniq 2 u₀ hopt_u₀
  refine ⟨hopt_u₀, hsw, fun T' u' hopt' ↦ ?_⟩
  obtain ⟨hT'T, hae_u'⟩ := huniq T' u' hopt'
  refine ⟨hT'T.trans h2T.symm, ?_⟩
  rw [← h2T] at hae_u0 hae_u'
  filter_upwards [hae_u', hae_u0] with s hs' hs0
  exact hs'.trans hs0.symm

end Witnesses

end Matrix
