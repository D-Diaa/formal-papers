module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellFrobenius

import PaperLib.Analysis.Analytic.PartialDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.LeviForm

/-!
# Pluriharmonic Subtraction Along Levi-Flat Generic CR Graphs

Given a real-analytic function `uFn : (Fin (p + q) → ℂ) → ℝ` on a ball around `0` whose full
Levi form vanishes identically along a real-analytic generic CR graph
`packCRGraph h` (`h 0 = 0`, `fderiv ℝ h 0 = 0`), this module
constructs a local holomorphic function `F` near `0` such that `uFn - Re F` and its full real
differential vanish identically along the graph `packCRGraph h` near `0`.

## Main declarations

* `Complex.exists_pluriharmonic_subtraction_on_cr_graph`: local holomorphic function `F` such that
  `uFn - Re F = 0` and `fderiv ℝ (uFn - Re F) = 0` along `packCRGraph h` near `0`.
-/

open Set Metric Filter Topology Matrix
open scoped BigOperators ContDiff NNReal ENNReal

namespace Complex

open PaperLib.Analysis.Analytic PaperLib.Analysis.SeveralComplexVariablesDbar

public section

/-- The `j`-th complex Wirtinger derivative `∂f/∂z_j = (∂_{x_j} f - i ∂_{y_j} f) / 2`. -/
private noncomputable def wirtingerDeriv {d : ℕ} (f : (Fin d → ℂ) → ℝ)
    (z : Fin d → ℂ) (j : Fin d) : ℂ :=
  ((fderiv ℝ f z (Pi.single j (1 : ℂ)) : ℂ) -
    I * (fderiv ℝ f z (I • Pi.single j (1 : ℂ)) : ℂ)) / 2

/-! ### Part 1: Wirtinger derivatives and Levi form identities -/

private lemma analyticAt_wirtingerDeriv {d : ℕ} {f : (Fin d → ℂ) → ℝ} {z : Fin d → ℂ}
    (hf : AnalyticAt ℝ f z) (j : Fin d) :
    AnalyticAt ℝ (fun w ↦ wirtingerDeriv f w j) z := by
  have hfd : AnalyticAt ℝ (fderiv ℝ f) z := hf.fderiv
  let ev1 : ((Fin d → ℂ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℂ))
  let ev2 : ((Fin d → ℂ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (I • Pi.single j (1 : ℂ))
  have hc1 : AnalyticAt ℝ (fun w ↦ (fderiv ℝ f w (Pi.single j (1 : ℂ)) : ℂ)) z :=
    ((Complex.ofRealCLM.comp ev1).analyticAt _).comp hfd
  have hc2 : AnalyticAt ℝ (fun w ↦ (fderiv ℝ f w (I • Pi.single j (1 : ℂ)) : ℂ)) z :=
    ((Complex.ofRealCLM.comp ev2).analyticAt _).comp hfd
  exact (hc1.sub (analyticAt_const.mul hc2)).div analyticAt_const (by norm_num)

private lemma hasFDerivAt_wirtingerDeriv {d : ℕ} {f : (Fin d → ℂ) → ℝ} {z : Fin d → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j : Fin d) :
    HasFDerivAt (fun w ↦ wirtingerDeriv f w j)
      (((1 / 2 : ℂ) : ℂ) •
        (Complex.ofRealCLM.comp
            ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℂ))).comp
              (fderiv ℝ (fderiv ℝ f) z)) -
          (I • Complex.ofRealCLM).comp
            ((ContinuousLinearMap.apply ℝ ℝ (I • Pi.single j (1 : ℂ))).comp
              (fderiv ℝ (fderiv ℝ f) z)))) z := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let ev1 : ((Fin d → ℂ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℂ))
  let ev2 : ((Fin d → ℂ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (I • Pi.single j (1 : ℂ))
  have h1 : HasFDerivAt (fun w ↦ (fderiv ℝ f w (Pi.single j (1 : ℂ)) : ℂ))
      (Complex.ofRealCLM.comp (ev1.comp (fderiv ℝ (fderiv ℝ f) z))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (ev1.hasFDerivAt.comp z hfd_diff.hasFDerivAt)
  have h2 : HasFDerivAt (fun w ↦ I * (fderiv ℝ f w (I • Pi.single j (1 : ℂ)) : ℂ))
      ((I • Complex.ofRealCLM).comp (ev2.comp (fderiv ℝ (fderiv ℝ f) z))) z :=
    (I • Complex.ofRealCLM).hasFDerivAt.comp z (ev2.hasFDerivAt.comp z hfd_diff.hasFDerivAt)
  convert (h1.sub h2).const_smul (1 / 2 : ℂ) using 1
  ext w; simp [wirtingerDeriv, div_eq_inv_mul]

private lemma fderiv_wirtingerDeriv_apply {d : ℕ} {f : (Fin d → ℂ) → ℝ}
    {z : Fin d → ℂ} (hf : ContDiffAt ℝ 2 f z) (j : Fin d) (v : Fin d → ℂ) :
    fderiv ℝ (fun w ↦ wirtingerDeriv f w j) z v =
      ((fderiv ℝ (fderiv ℝ f) z v (Pi.single j (1 : ℂ)) : ℂ) -
        I * (fderiv ℝ (fderiv ℝ f) z v (I • Pi.single j (1 : ℂ)) : ℂ)) / 2 := by
  rw [(hasFDerivAt_wirtingerDeriv hf j).fderiv]; simp [div_eq_inv_mul]

private lemma fderiv_wirtingerDeriv_I_smul_sub {d : ℕ} {f : (Fin d → ℂ) → ℝ}
    {z : Fin d → ℂ} (hf : ContDiffAt ℝ 2 f z) (j : Fin d) (v : Fin d → ℂ) :
    fderiv ℝ (fun w ↦ wirtingerDeriv f w j) z (I • v) -
        I * fderiv ℝ (fun w ↦ wirtingerDeriv f w j) z v =
      -2 * I * TauCeti.leviForm f z v (Pi.single j (1 : ℂ)) := by
  rw [fderiv_wirtingerDeriv_apply hf j (I • v), fderiv_wirtingerDeriv_apply hf j v]
  apply Complex.ext <;> simp [TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply] <;> ring

private lemma fderiv_wirtingerDeriv_comm {d : ℕ} {f : (Fin d → ℂ) → ℝ} {z : Fin d → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j k : Fin d) :
    fderiv ℝ (fun w ↦ wirtingerDeriv f w j) z (Pi.single k (1 : ℂ)) -
        fderiv ℝ (fun w ↦ wirtingerDeriv f w k) z (Pi.single j (1 : ℂ)) =
      2 * I * (TauCeti.leviForm f z (Pi.single k (1 : ℂ)) (Pi.single j (1 : ℂ))).im := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have h1 := hsym.eq (Pi.single k (1 : ℂ) : Fin d → ℂ) (Pi.single j (1 : ℂ) : Fin d → ℂ)
  have h2 := hsym.eq (Pi.single j (1 : ℂ) : Fin d → ℂ)
    (I • (Pi.single k (1 : ℂ) : Fin d → ℂ))
  rw [fderiv_wirtingerDeriv_apply hf j _, fderiv_wirtingerDeriv_apply hf k _,
    TauCeti.im_leviForm_apply, h1, h2]
  apply Complex.ext <;> simp; ring

private lemma wirtingerDeriv_re_holomorphic {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    {z : Fin d → ℂ} (hF : DifferentiableAt ℂ F z) (j : Fin d) :
    wirtingerDeriv (fun w ↦ (F w).re) z j = fderiv ℂ F z (Pi.single j (1 : ℂ)) / 2 := by
  have hfd : fderiv ℝ (fun w ↦ (F w).re) z =
      Complex.reCLM.comp ((fderiv ℂ F z).restrictScalars ℝ) :=
    (Complex.reCLM.hasFDerivAt.comp z (hF.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [wirtingerDeriv, hfd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Complex.reCLM_apply, map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub]
  apply Complex.ext <;> simp
private lemma wirtingerDeriv_sub {d : ℕ} {f g : (Fin d → ℂ) → ℝ} {z : Fin d → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin d) :
    wirtingerDeriv (fun w ↦ f w - g w) z j = wirtingerDeriv f z j - wirtingerDeriv g z j := by
  have hfd : fderiv ℝ (fun w ↦ f w - g w) z = fderiv ℝ f z - fderiv ℝ g z :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [wirtingerDeriv, wirtingerDeriv, wirtingerDeriv, hfd]
  simp only [sub_apply, Complex.ofReal_sub]; ring
private lemma fderiv_eq_zero_of_wirtingerDeriv_eq_zero {d : ℕ} {f : (Fin d → ℂ) → ℝ}
    {z : Fin d → ℂ} (h0 : ∀ j : Fin d, wirtingerDeriv f z j = 0) :
    fderiv ℝ f z = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = ∑ j : Fin d,
      ((v j).re • (Pi.single j (1 : ℂ) : Fin d → ℂ) +
        (v j).im • (I • (Pi.single j (1 : ℂ) : Fin d → ℂ))) := by
    ext k; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    rw [Finset.sum_eq_single k]
    · apply Complex.ext <;> simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hv, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := h0 j; rw [wirtingerDeriv, div_eq_zero_iff] at hj
  have hnum : ((fderiv ℝ f z (Pi.single j (1 : ℂ)) : ℂ) -
      I * (fderiv ℝ f z (I • Pi.single j (1 : ℂ)) : ℂ)) = 0 :=
    hj.resolve_right (by norm_num)
  have hre : fderiv ℝ f z (Pi.single j (1 : ℂ)) = 0 := by
    simpa using congrArg Complex.re hnum
  have him : fderiv ℝ f z (I • Pi.single j (1 : ℂ)) = 0 := by
    simpa using congrArg Complex.im hnum
  rw [map_add, map_smul, map_smul, hre, him, smul_zero, smul_zero, add_zero]
/-! ### Part 2: Pure power-series holomorphic Poincaré lemma on a ball -/
private lemma formalMultilinearSeries_apply_cast {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : FormalMultilinearSeries 𝕜 E F) {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (f : Fin k₁ → E) : p k₁ f = p k₂ (f ∘ Fin.cast h.symm) := by subst h; rfl
private lemma derivSeries_apply_eq_sum_update {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ) (x v : E) :
    p.derivSeries n (fun _ ↦ x) v =
      ∑ r : Fin (n + 1), p (n + 1) (Function.update (fun _ : Fin (n + 1) ↦ x) r v) := by
  simp only [FormalMultilinearSeries.derivSeries,
    ContinuousLinearMap.compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.changeOriginSeries,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_coe, Function.comp_apply, map_sum, sum_apply,
    continuousMultilinearCurryFin1_apply, Matrix.zero_empty, Fin.snoc_zero]
  symm
  refine Finset.sum_bij (fun (r : Fin (n + 1)) _ ↦
      ⟨Finset.univ.erase (Fin.cast (add_comm 1 n).symm r), by
        simp [Finset.card_erase_of_mem, add_comm]⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ _ r₂ _ hEq
    have hset : Finset.univ.erase (Fin.cast (add_comm 1 n).symm r₁) =
        Finset.univ.erase (Fin.cast (add_comm 1 n).symm r₂) := congrArg Subtype.val hEq
    have hnot : Fin.cast (add_comm 1 n).symm r₁ ∉
        Finset.univ.erase (Fin.cast (add_comm 1 n).symm r₂) := by
      rw [← hset]; exact Finset.notMem_erase _ _
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hnot
    exact (Fin.cast_injective _) hnot
  · intro s _
    have hcard : s.1ᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    refine ⟨Fin.cast (add_comm 1 n) a, Finset.mem_univ _, Subtype.ext ?_⟩
    ext i
    have hmem : i ∈ s.1ᶜ ↔ i = a := by rw [ha, Finset.mem_singleton]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Fin.cast_cast, Fin.cast_eq_self]
    rw [← not_iff_not, ← Finset.mem_compl, hmem]; exact not_ne_iff
  · intro r _
    rw [show p.changeOriginSeriesTerm 1 n (Finset.univ.erase (Fin.cast (add_comm 1 n).symm r)) _
        (fun _ ↦ x) (fun _ ↦ v) =
      p (1 + n) ((Finset.univ.erase (Fin.cast (add_comm 1 n).symm r)).piecewise
        (fun _ ↦ x) (fun _ ↦ v)) from p.changeOriginSeriesTerm_apply 1 n _ _ x v,
      formalMultilinearSeries_apply_cast p (add_comm 1 n)]
    congr 1; ext i
    simp only [Function.comp_apply, Finset.piecewise, Finset.mem_erase, Finset.mem_univ, and_true,
      Function.update]
    by_cases hir : i = r
    · subst hir; simp
    · have hne : Fin.cast (add_comm 1 n).symm i ≠ Fin.cast (add_comm 1 n).symm r :=
        fun h ↦ hir ((Fin.cast_injective _) h)
      simp [hir, hne]

private noncomputable def poincareTermAtom {d : ℕ}
    (p : Fin d → FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ) (n : ℕ) (j : Fin d) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) ↦ Fin d → ℂ) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun w : Fin (n + 1) → (Fin d → ℂ) ↦
        w 0 j * p j n (fun i : Fin n ↦ w i.succ)
      map_update_add' := fun w r a b ↦ by
        refine Fin.cases ?_ (fun i ↦ ?_) r
        · have hu : ∀ c : Fin d → ℂ,
              (fun m : Fin n ↦ Function.update w 0 c m.succ) = fun m ↦ w m.succ :=
            fun c ↦ funext fun m ↦ Function.update_of_ne (Fin.succ_ne_zero m) _ _
          simp only [Function.update_self, Pi.add_apply, hu, add_mul]
        · have hu : ∀ c : Fin d → ℂ,
              (fun m : Fin n ↦ Function.update w i.succ c m.succ) =
                Function.update (fun m : Fin n ↦ w m.succ) i c := fun c ↦ by
            ext m k; by_cases hmi : m = i
            · subst hmi; simp
            · simp [Function.update_of_ne hmi,
                Function.update_of_ne (Fin.succ_injective _ |>.ne hmi)]
          simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm, hu,
            ContinuousMultilinearMap.map_update_add, mul_add]
      map_update_smul' := fun w r c a ↦ by
        refine Fin.cases ?_ (fun i ↦ ?_) r
        · have hu : ∀ u : Fin d → ℂ,
              (fun m : Fin n ↦ Function.update w 0 u m.succ) = fun m ↦ w m.succ :=
            fun u ↦ funext fun m ↦ Function.update_of_ne (Fin.succ_ne_zero m) _ _
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, hu, RingHom.id_apply,
            mul_assoc]
        · have hu : ∀ u : Fin d → ℂ,
              (fun m : Fin n ↦ Function.update w i.succ u m.succ) =
                Function.update (fun m : Fin n ↦ w m.succ) i u := fun u ↦ by
            ext m k; by_cases hmi : m = i
            · subst hmi; simp
            · simp [Function.update_of_ne hmi,
                Function.update_of_ne (Fin.succ_injective _ |>.ne hmi)]
          simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm, hu,
            ContinuousMultilinearMap.map_update_smul, RingHom.id_apply, smul_eq_mul]
          ring }
    ‖p j n‖
    (fun w ↦ by
      calc ‖w 0 j * p j n (fun i : Fin n ↦ w i.succ)‖
          = ‖w 0 j‖ * ‖p j n (fun i : Fin n ↦ w i.succ)‖ := norm_mul _ _
        _ ≤ ‖w 0‖ * (‖p j n‖ * ∏ i : Fin n, ‖w i.succ‖) :=
            mul_le_mul (norm_le_pi_norm (w 0) j) ((p j n).le_opNorm _)
              (norm_nonneg _) (norm_nonneg _)
        _ = ‖p j n‖ * ∏ i : Fin (n + 1), ‖w i‖ := by rw [Fin.prod_univ_succ]; ring)

private noncomputable def poincareTerm {d : ℕ}
    (p : Fin d → FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ) (c₀ : ℂ) :
    FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ
  | 0 => ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 ↦ Fin d → ℂ) c₀
  | n + 1 => ((2 : ℂ) / ((n + 1 : ℕ) : ℂ)) • ∑ j : Fin d, poincareTermAtom p n j

private lemma poincareTerm_succ_apply {d : ℕ}
    (p : Fin d → FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ) (c₀ : ℂ) (n : ℕ)
    (w : Fin (n + 1) → (Fin d → ℂ)) :
    poincareTerm p c₀ (n + 1) w =
      ((2 : ℂ) / ((n + 1 : ℕ) : ℂ)) *
        ∑ j : Fin d, w 0 j * p j n (fun i : Fin n ↦ w i.succ) := by
  simp [poincareTerm, poincareTermAtom, sum_apply, smul_eq_mul]

private lemma norm_poincareTerm_succ_le {d : ℕ}
    (p : Fin d → FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ) (c₀ : ℂ) (n : ℕ) :
    ‖poincareTerm p c₀ (n + 1)‖ ≤ 2 * ∑ j : Fin d, ‖p j n‖ := by
  dsimp only [poincareTerm]
  rw [norm_smul, norm_div, Complex.norm_ofNat, Complex.norm_natCast]
  have h1 : (2 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 :=
    div_le_self (by norm_num) (by exact_mod_cast Nat.succ_pos n)
  have h2 : ‖∑ j : Fin d, poincareTermAtom p n j‖ ≤ ∑ j : Fin d, ‖p j n‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)
  exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)

private lemma holomorphic_poincare_ball {d : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {h : Fin d → (Fin d → ℂ) → ℂ}
    (hh : ∀ j, AnalyticOnNhd ℂ (h j) (ball (0 : Fin d → ℂ) r₀))
    (hclosed : ∀ z ∈ ball (0 : Fin d → ℂ) r₀, ∀ j k : Fin d,
      fderiv ℂ (h j) z (Pi.single k 1) = fderiv ℂ (h k) z (Pi.single j 1))
    (c₀ : ℂ) :
    ∃ (r : ℝ) (F : (Fin d → ℂ) → ℂ),
      0 < r ∧ r ≤ r₀ ∧ AnalyticOnNhd ℂ F (ball (0 : Fin d → ℂ) r) ∧ F 0 = c₀ ∧
      ∀ z ∈ ball (0 : Fin d → ℂ) r, ∀ j : Fin d,
        fderiv ℂ F z (Pi.single j 1) = 2 * h j z := by
  have hser : ∀ j : Fin d,
      ∃ (pj : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ) (Rj : ℝ≥0∞),
        HasFPowerSeriesOnBall (h j) pj 0 Rj := fun j ↦ by
    obtain ⟨pj, Rj, hRj⟩ := hh j 0 (mem_ball_self hr₀)
    exact ⟨pj, Rj, hRj⟩
  choose p R hp using hser
  have hrj_ex : ∀ j : Fin d,
      ∃ rj : ℝ≥0, 0 < rj ∧ (rj : ℝ≥0∞) < R j ∧ (rj : ℝ) ≤ r₀ := fun j ↦ by
    have hpos : (0 : ℝ≥0∞) < min (R j) (ENNReal.ofReal r₀) :=
      lt_min (hp j).r_pos (ENNReal.ofReal_pos.mpr hr₀)
    obtain ⟨rj, hrj_pos, hrj_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
    refine ⟨rj, by exact_mod_cast hrj_pos, hrj_lt.trans_le (min_le_left _ _), ?_⟩
    have hle : (rj : ℝ≥0∞) ≤ ENNReal.ofReal r₀ := hrj_lt.le.trans (min_le_right _ _)
    exact (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal_iff hr₀.le).mp hle
  choose rj hrj_pos hrj_ltR hrj_ler0 using hrj_ex
  let r₀_nn : ℝ≥0 := ⟨r₀, hr₀.le⟩
  let r_min : ℝ≥0 := Finset.univ.fold min r₀_nn rj
  have hr_min_pos : 0 < r_min := by
    have hfold : ∀ (s : Finset (Fin d)), 0 < s.fold min r₀_nn rj := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact hr₀
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact lt_min (hrj_pos a) ih
    exact hfold Finset.univ
  have hr_min_ler0 : (r_min : ℝ) ≤ r₀ := by
    have hfold : ∀ (s : Finset (Fin d)), s.fold min r₀_nn rj ≤ r₀_nn := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact le_rfl
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact (min_le_right _ _).trans ih
    exact hfold Finset.univ
  have hr_min_le : ∀ j : Fin d, r_min ≤ rj j := fun j ↦ by
    have hfold : ∀ s : Finset (Fin d), j ∈ s → s.fold min r₀_nn rj ≤ rj j := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h (Finset.notMem_empty _)
      | insert a s ha ih =>
        intro hj; rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hj')
    exact hfold Finset.univ (Finset.mem_univ j)
  have hp_sym : ∀ (n : ℕ) (z : Fin d → ℂ) (j k : Fin d),
      (p j).derivSeries n (fun _ ↦ z) (Pi.single k 1) =
        (p k).derivSeries n (fun _ ↦ z) (Pi.single j 1) := by
    intro n z j k
    let Lz : ℂ →L[ℂ] (Fin d → ℂ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) z
    have hfp_d : ∀ j k : Fin d,
        HasFPowerSeriesAt (fun t : ℂ ↦ fderiv ℂ (h j) (t • z) (Pi.single k 1))
          (((ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)).compFormalMultilinearSeries
            (p j).derivSeries).compContinuousLinearMap Lz) 0 := fun j k ↦ by
      let evk : ((Fin d → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)
      have hfd : HasFPowerSeriesAt (evk ∘ fderiv ℂ (h j))
          (evk.compFormalMultilinearSeries (p j).derivSeries) (Lz 0) := by
        rw [map_zero]; exact ⟨R j, evk.comp_hasFPowerSeriesOnBall (hp j).fderiv⟩
      exact hfd.compContinuousLinearMap
    have hev : (fun t : ℂ ↦ fderiv ℂ (h j) (t • z) (Pi.single k 1)) =ᶠ[𝓝 (0 : ℂ)]
        (fun t : ℂ ↦ fderiv ℂ (h k) (t • z) (Pi.single j 1)) := by
      have hrad : 0 < r₀ / (‖z‖ + 1) := div_pos hr₀ (by positivity)
      filter_upwards [ball_mem_nhds (0 : ℂ) hrad] with t ht
      have htz : t • z ∈ ball (0 : Fin d → ℂ) r₀ := by
        rw [mem_ball_zero_iff, norm_smul]; rw [mem_ball_zero_iff] at ht
        exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans_lt
          ((lt_div_iff₀ (by positivity)).mp ht)
      exact hclosed (t • z) htz j k
    have hv := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n (fun _ ↦ (1 : ℂ)))
      ((hfp_d j k).eq_formalMultilinearSeries_of_eventually (hfp_d k j) hev)
    simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply,
      ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def,
      ContinuousLinearMap.apply_apply, Lz, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul] using hv
  let P := poincareTerm p c₀
  have hP_rad : (r_min : ℝ≥0∞) ≤ P.radius := by
    have hbd_j : ∀ j : Fin d, ∃ Cj : ℝ, ∀ n : ℕ, ‖p j n‖ * (r_min : ℝ) ^ n ≤ Cj :=
      fun j ↦ by
      have hlt : (r_min : ℝ≥0∞) < (p j).radius :=
        ((ENNReal.coe_le_coe.mpr (hr_min_le j)).trans_lt (hrj_ltR j)).trans_le (hp j).r_le
      obtain ⟨Cj, _, hCj⟩ := (p j).norm_mul_pow_le_of_lt_radius hlt
      exact ⟨Cj, hCj⟩
    choose Cj hCj using hbd_j
    let C : ℝ := max ‖c₀‖ (2 * (r_min : ℝ) * ∑ j : Fin d, max (Cj j) 0)
    refine P.le_radius_of_bound C fun m ↦ ?_
    cases m with
    | zero =>
      simp only [P, poincareTerm, ContinuousMultilinearMap.norm_constOfIsEmpty, pow_zero, mul_one]
      exact le_max_left _ _
    | succ n =>
      calc ‖P (n + 1)‖ * (r_min : ℝ) ^ (n + 1)
          ≤ (2 * ∑ j : Fin d, ‖p j n‖) * ((r_min : ℝ) ^ n * (r_min : ℝ)) := by
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_right (norm_poincareTerm_succ_le p c₀ n) (by positivity)
        _ = 2 * (r_min : ℝ) * ∑ j : Fin d, ‖p j n‖ * (r_min : ℝ) ^ n := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ 2 * (r_min : ℝ) * ∑ j : Fin d, max (Cj j) 0 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ (hCj j n).trans (le_max_left _ _)) (by positivity)
        _ ≤ C := le_max_right _ _
  have hP_deriv : ∀ (n : ℕ) (z : Fin d → ℂ) (k : Fin d),
      P.derivSeries n (fun _ ↦ z) (Pi.single k 1) = 2 * p k n (fun _ ↦ z) := by
    intro n z k
    rw [derivSeries_apply_eq_sum_update]
    dsimp only [P]; simp_rw [poincareTerm_succ_apply]
    rw [← Finset.mul_sum, Fin.sum_univ_succ]
    have h0 : ∑ j : Fin d,
        Function.update (fun _ : Fin (n + 1) ↦ z) 0 (Pi.single k 1) 0 j *
          p j n (fun i : Fin n ↦
            Function.update (fun _ : Fin (n + 1) ↦ z) 0 (Pi.single k 1) i.succ) =
        p k n (fun _ ↦ z) := by
      have htail : ∀ j : Fin d,
          p j n (fun i : Fin n ↦
            Function.update (fun _ : Fin (n + 1) ↦ z) 0 (Pi.single k 1) i.succ) =
          p j n (fun _ ↦ z) := fun j ↦
        congrArg (p j n) (funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _)
      simp_rw [Function.update_self, htail]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hrest : ∑ r' : Fin n, ∑ j : Fin d,
        Function.update (fun _ : Fin (n + 1) ↦ z) r'.succ (Pi.single k 1) 0 j *
          p j n (fun i : Fin n ↦
            Function.update (fun _ : Fin (n + 1) ↦ z) r'.succ (Pi.single k 1) i.succ) =
        (n : ℂ) * p k n (fun _ ↦ z) := by
      cases n with
      | zero => simp
      | succ m =>
        have hrew : ∀ (r' : Fin (m + 1)) (j : Fin d),
            Function.update (fun _ : Fin (m + 2) ↦ z) r'.succ (Pi.single k 1) 0 j *
              p j (m + 1) (fun i : Fin (m + 1) ↦
                Function.update (fun _ : Fin (m + 2) ↦ z) r'.succ (Pi.single k 1) i.succ) =
            z j * p j (m + 1) (Function.update (fun _ ↦ z) r' (Pi.single k 1)) := fun r' j ↦ by
          rw [Function.update_of_ne (Fin.succ_ne_zero r').symm]; congr 2; ext i l
          by_cases hir : i = r'
          · subst hir; simp
          · simp [Function.update_of_ne hir,
              Function.update_of_ne ((Fin.succ_injective _).ne hir)]
        simp_rw [hrew]; rw [Finset.sum_comm]
        have hinner : ∀ j : Fin d,
            ∑ r' : Fin (m + 1),
              z j * p j (m + 1) (Function.update (fun _ ↦ z) r' (Pi.single k 1)) =
            z j * (p k).derivSeries m (fun _ ↦ z) (Pi.single j 1) := fun j ↦ by
          rw [← Finset.mul_sum, ← derivSeries_apply_eq_sum_update, hp_sym m z j k]
        simp_rw [hinner]
        have hz_exp : z = ∑ j : Fin d, z j • Pi.single j (1 : ℂ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hlin : ∑ j : Fin d, z j * (p k).derivSeries m (fun _ ↦ z) (Pi.single j 1) =
            (p k).derivSeries m (fun _ ↦ z) z := by
          calc ∑ j : Fin d, z j * (p k).derivSeries m (fun _ ↦ z) (Pi.single j 1)
              = ∑ j : Fin d, (p k).derivSeries m (fun _ ↦ z) (z j • Pi.single j 1) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
            _ = (p k).derivSeries m (fun _ ↦ z) (∑ j : Fin d, z j • Pi.single j 1) :=
                (map_sum _ _ _).symm
            _ = (p k).derivSeries m (fun _ ↦ z) z := by rw [← hz_exp]
        rw [hlin, FormalMultilinearSeries.derivSeries_apply_diag, nsmul_eq_mul]
    rw [h0, hrest]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast; field_simp [hne]; ring
  refine ⟨(r_min : ℝ), P.sum, hr_min_pos, hr_min_ler0, ?_, ?_, ?_⟩
  · have hfp : HasFPowerSeriesOnBall P.sum P 0 (r_min : ℝ≥0∞) :=
      (P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hr_min_pos) hP_rad)).mono
        (by exact_mod_cast hr_min_pos) hP_rad
    intro z hz; refine hfp.analyticAt_of_mem ?_
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr_min_pos)]
    simpa [Metric.mem_ball, dist_zero_right] using hz
  · rw [FormalMultilinearSeries.sum, tsum_eq_single 0]
    · simp [P, poincareTerm]
    · intro n hn; exact (P n).map_coord_zero ⟨0, Nat.pos_of_ne_zero hn⟩ rfl
  · intro z hz j
    have hzn : ‖z‖ₑ < (r_min : ℝ≥0∞) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr_min_pos)]
      simpa [Metric.mem_ball, dist_zero_right] using hz
    have hzp : ‖z‖ₑ < P.radius := hzn.trans_le hP_rad
    have hzpd : ‖z‖ₑ < P.derivSeries.radius := hzp.trans_le P.radius_le_radius_derivSeries
    rw [FormalMultilinearSeries.fderiv_sum hzp, FormalMultilinearSeries.sum]
    have hsumm : Summable (fun n ↦ P.derivSeries n (fun _ ↦ z)) :=
      P.derivSeries.summable (by simpa [Metric.mem_eball, edist_zero_right] using hzpd)
    let evj : ((Fin d → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1)
    change evj (∑' n, P.derivSeries n fun _ ↦ z) = _
    rw [evj.map_tsum hsumm]
    simp_rw [evj, ContinuousLinearMap.apply_apply, hP_deriv, tsum_mul_left]
    have hzR : z ∈ Metric.eball (0 : Fin d → ℂ) (R j) := by
      rw [Metric.mem_eball, edist_zero_right]
      exact hzn.trans ((ENNReal.coe_le_coe.mpr (hr_min_le j)).trans_lt (hrj_ltR j))
    rw [((hp j).hasSum hzR).tsum_eq, zero_add]

/-! ### Part 3: Flatness along `{y = 0}` and `y`-derivative induction -/

private abbrev CRDom (p q : ℕ) := (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)

private def eX {p q : ℕ} (a : Fin p) : CRDom p q := (Pi.single a 1, 0, 0)
private def eY {p q : ℕ} (a : Fin p) : CRDom p q := (0, Pi.single a 1, 0)
private def eU {p q : ℕ} (b : Fin q) : CRDom p q := (0, 0, Pi.single b 1)

private noncomputable def iterYDeriv {p q : ℕ} :
    List (Fin p) → (CRDom p q → ℂ) → (CRDom p q → ℂ)
  | [], φ => φ
  | a :: l, φ => iterYDeriv l (fun t ↦ fderiv ℝ φ t (eY a))

private def FlatOnSlice {p q : ℕ} (r : ℝ) (n : ℕ) (φ : CRDom p q → ℂ) : Prop :=
  ∀ l : List (Fin p), l.length ≤ n → ∀ (x : Fin p → ℝ) (u : Fin q → ℝ),
    ((x, 0, u) : CRDom p q) ∈ ball (0 : CRDom p q) r → iterYDeriv l φ (x, 0, u) = 0

private lemma analyticOnNhd_dirDeriv {p q : ℕ} {r : ℝ} {φ : CRDom p q → ℂ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : CRDom p q) r)) (v : CRDom p q) :
    AnalyticOnNhd ℝ (fun t ↦ fderiv ℝ φ t v) (ball (0 : CRDom p q) r) :=
  fun t ht ↦ ((ContinuousLinearMap.apply ℝ ℂ v).analyticAt _).comp (hφ t ht).fderiv

private lemma analyticOnNhd_iterYDeriv {p q : ℕ} {r : ℝ} :
    ∀ (l : List (Fin p)) {φ : CRDom p q → ℂ},
      AnalyticOnNhd ℝ φ (ball (0 : CRDom p q) r) →
      AnalyticOnNhd ℝ (iterYDeriv l φ) (ball (0 : CRDom p q) r)
  | [], _, hφ => hφ
  | a :: l, _, hφ => analyticOnNhd_iterYDeriv l (analyticOnNhd_dirDeriv hφ (eY a))

private lemma iterYDeriv_congr {p q : ℕ} {r : ℝ} :
    ∀ (l : List (Fin p)) {φ ψ : CRDom p q → ℂ},
      (∀ t ∈ ball (0 : CRDom p q) r, φ t = ψ t) →
      ∀ t ∈ ball (0 : CRDom p q) r, iterYDeriv l φ t = iterYDeriv l ψ t
  | [], _, _, hfg, t, ht => hfg t ht
  | a :: l, φ, ψ, hfg, t, ht => by
    refine iterYDeriv_congr l (fun s hs ↦ ?_) t ht
    have hev : φ =ᶠ[𝓝 s] ψ := by
      filter_upwards [isOpen_ball.mem_nhds hs] with u hu; exact hfg u hu
    rw [hev.fderiv_eq]

private lemma iterYDeriv_add {p q : ℕ} {r : ℝ} :
    ∀ (l : List (Fin p)) {φ ψ : CRDom p q → ℂ},
      AnalyticOnNhd ℝ φ (ball (0 : CRDom p q) r) →
      AnalyticOnNhd ℝ ψ (ball (0 : CRDom p q) r) →
      ∀ t ∈ ball (0 : CRDom p q) r,
        iterYDeriv l (fun s ↦ φ s + ψ s) t = iterYDeriv l φ t + iterYDeriv l ψ t
  | [], _, _, _, _, _, _ => rfl
  | a :: l, φ, ψ, hφ, hψ, t, ht => by
    have hsum : ∀ s ∈ ball (0 : CRDom p q) r,
        fderiv ℝ (fun u ↦ φ u + ψ u) s (eY a) =
          fderiv ℝ φ s (eY a) + fderiv ℝ ψ s (eY a) := fun s hs ↦ by
      have hd := (hφ s hs).differentiableAt.hasFDerivAt.add
        (hψ s hs).differentiableAt.hasFDerivAt
      exact congrArg (fun L ↦ L (eY a)) hd.fderiv
    rw [iterYDeriv, iterYDeriv_congr l hsum t ht,
      iterYDeriv_add l (analyticOnNhd_dirDeriv hφ _) (analyticOnNhd_dirDeriv hψ _) t ht]
    rfl

private lemma iterYDeriv_const_mul {p q : ℕ} {r : ℝ} (c : ℂ) :
    ∀ (l : List (Fin p)) {φ : CRDom p q → ℂ},
      AnalyticOnNhd ℝ φ (ball (0 : CRDom p q) r) →
      ∀ t ∈ ball (0 : CRDom p q) r,
        iterYDeriv l (fun s ↦ c * φ s) t = c * iterYDeriv l φ t
  | [], _, _, _, _ => rfl
  | a :: l, φ, hφ, t, ht => by
    have hmul : ∀ s ∈ ball (0 : CRDom p q) r,
        fderiv ℝ (fun u ↦ c * φ u) s (eY a) = c * fderiv ℝ φ s (eY a) := fun s hs ↦ by
      have hd := (hφ s hs).differentiableAt.hasFDerivAt.const_smul c
      have hfd : fderiv ℝ (fun u ↦ c * φ u) s = c • fderiv ℝ φ s := by
        simpa [Pi.smul_def, smul_eq_mul] using hd.fderiv
      simpa [smul_eq_mul] using congrArg (fun L ↦ L (eY a)) hfd
    rw [iterYDeriv, iterYDeriv_congr l hmul t ht,
      iterYDeriv_const_mul c l (analyticOnNhd_dirDeriv hφ _) t ht]
    rfl

private lemma iterYDeriv_sum {p q : ℕ} {ι : Type*} (S : Finset ι) {r : ℝ} (l : List (Fin p))
    {φ : ι → CRDom p q → ℂ}
    (hφ : ∀ i ∈ S, AnalyticOnNhd ℝ (φ i) (ball (0 : CRDom p q) r))
    {t : CRDom p q} (ht : t ∈ ball (0 : CRDom p q) r) :
    iterYDeriv l (fun s ↦ ∑ i ∈ S, φ i s) t = ∑ i ∈ S, iterYDeriv l (φ i) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    clear hφ
    induction l generalizing t with
    | nil => rfl
    | cons a l ih =>
      have hz : ∀ s ∈ ball (0 : CRDom p q) r,
          fderiv ℝ (fun _ : CRDom p q ↦ (0 : ℂ)) s (eY a) = 0 := fun s _ ↦ by simp
      rw [iterYDeriv, iterYDeriv_congr l hz t ht]
      exact ih ht
  | insert i S hi ih =>
    have hS_an : AnalyticOnNhd ℝ (fun s ↦ ∑ j ∈ S, φ j s) (ball (0 : CRDom p q) r) :=
      fun s hs ↦ Finset.analyticAt_fun_sum S fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj) s hs
    have hi_an : AnalyticOnNhd ℝ (φ i) (ball (0 : CRDom p q) r) :=
      hφ i (Finset.mem_insert_self i S)
    have hEq : ∀ s ∈ ball (0 : CRDom p q) r,
        (∑ j ∈ insert i S, φ j s) = φ i s + ∑ j ∈ S, φ j s :=
      fun s _ ↦ Finset.sum_insert hi
    rw [iterYDeriv_congr l hEq t ht, iterYDeriv_add l hi_an hS_an t ht,
      ih (fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

private lemma flatOnSlice_step {p q : ℕ} {r : ℝ} {n : ℕ} {φ : CRDom p q → ℂ}
    (hφ : FlatOnSlice r (n + 1) φ) (a : Fin p) :
    FlatOnSlice r n (fun t ↦ fderiv ℝ φ t (eY a)) :=
  fun l hl x u hxu ↦ hφ (a :: l) (by simp; omega) x u hxu

private lemma flatOnSlice_mono {p q : ℕ} {r : ℝ} {m n : ℕ} (hmn : m ≤ n)
    {φ : CRDom p q → ℂ} (hφ : FlatOnSlice r n φ) : FlatOnSlice r m φ :=
  fun l hl x u hxu ↦ hφ l (hl.trans hmn) x u hxu

private lemma flatOnSlice_mul {p q : ℕ} {r : ℝ} :
    ∀ (n : ℕ) {α ψ : CRDom p q → ℂ},
      AnalyticOnNhd ℝ α (ball (0 : CRDom p q) r) →
      AnalyticOnNhd ℝ ψ (ball (0 : CRDom p q) r) →
      FlatOnSlice r n ψ →
      FlatOnSlice r n (fun t ↦ α t * ψ t)
  | 0, α, ψ, _, _, hψ => fun l hl x u hxu ↦ by
    cases l with
    | nil =>
      have h0 : ψ (x, 0, u) = 0 := hψ [] le_rfl x u hxu
      simp [iterYDeriv, h0]
    | cons _ _ => simp at hl
  | n + 1, α, ψ, hα, hψ_an, hψ => fun l hl x u hxu ↦ by
    cases l with
    | nil =>
      have h0 : ψ (x, 0, u) = 0 := hψ [] (Nat.zero_le _) x u hxu
      simp [iterYDeriv, h0]
    | cons a l₀ =>
      have hl₀ : l₀.length ≤ n := by simp at hl; omega
      have hprod : ∀ s ∈ ball (0 : CRDom p q) r,
          fderiv ℝ (fun t ↦ α t * ψ t) s (eY a) =
            fderiv ℝ α s (eY a) * ψ s + α s * fderiv ℝ ψ s (eY a) := fun s hs ↦ by
        have hd := (hα s hs).differentiableAt.hasFDerivAt.mul
          (hψ_an s hs).differentiableAt.hasFDerivAt
        change fderiv ℝ (α * ψ) s (eY a) = _
        simpa [mul_comm, add_comm] using congrArg (fun L ↦ L (eY a)) hd.fderiv
      have h1_an : AnalyticOnNhd ℝ (fun s ↦ fderiv ℝ α s (eY a) * ψ s) (ball 0 r) :=
        fun s hs ↦ (analyticOnNhd_dirDeriv hα (eY a) s hs).mul (hψ_an s hs)
      have h2_an : AnalyticOnNhd ℝ (fun s ↦ α s * fderiv ℝ ψ s (eY a)) (ball 0 r) :=
        fun s hs ↦ (hα s hs).mul (analyticOnNhd_dirDeriv hψ_an (eY a) s hs)
      rw [iterYDeriv, iterYDeriv_congr l₀ hprod _ hxu, iterYDeriv_add l₀ h1_an h2_an _ hxu]
      have h1 := flatOnSlice_mul n (analyticOnNhd_dirDeriv hα (eY a)) hψ_an
        (flatOnSlice_mono (Nat.le_succ n) hψ) l₀ hl₀ x u hxu
      have h2 := flatOnSlice_mul n hα (analyticOnNhd_dirDeriv hψ_an (eY a))
        (flatOnSlice_step hψ a) l₀ hl₀ x u hxu
      rw [h1, h2, add_zero]

private lemma flatOnSlice_tangentDeriv {p q : ℕ} {r : ℝ} {v : CRDom p q} (hv : v.2.1 = 0) :
    ∀ (n : ℕ) {φ : CRDom p q → ℂ},
      AnalyticOnNhd ℝ φ (ball (0 : CRDom p q) r) →
      FlatOnSlice r n φ →
      FlatOnSlice r n (fun t ↦ fderiv ℝ φ t v)
  | 0, φ, hφ, hflat => fun l hl x u hxu ↦ by
    cases l with
    | nil =>
      simp only [iterYDeriv]
      have hline : HasDerivAt (fun s : ℝ ↦ φ ((x, 0, u) + s • v))
          (fderiv ℝ φ (x, 0, u) v) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (x, 0, u) + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((x, 0, u) : CRDom p q)
        have h2 : HasFDerivAt φ (fderiv ℝ φ (x, 0, u)) ((x, 0, u) + (0 : ℝ) • v) := by
          simpa using (hφ (x, 0, u) hxu).differentiableAt.hasFDerivAt
        exact h2.comp_hasDerivAt 0 h1
      have hzero : (fun s : ℝ ↦ φ ((x, 0, u) + s • v)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        have hcont : ContinuousAt (fun s : ℝ ↦ (x, 0, u) + s • v) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have hmem : ∀ᶠ s : ℝ in 𝓝 0, (x, 0, u) + s • v ∈ ball (0 : CRDom p q) r :=
          hcont.eventually (by dsimp only; rw [zero_smul, add_zero]; exact isOpen_ball.mem_nhds hxu)
        filter_upwards [hmem] with s hs
        have hpt : (x, 0, u) + s • v = (x + s • v.1, 0, u + s • v.2.2) := by
          ext1; · rfl
          · ext1; · simp [hv]
            · rfl
        rw [hpt] at hs ⊢
        exact hflat [] le_rfl (x + s • v.1) (u + s • v.2.2) hs
      exact (hline.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const 0 (0 : ℂ))
    | cons _ _ => simp at hl
  | n + 1, φ, hφ, hflat => fun l hl x u hxu ↦ by
    cases l with
    | nil =>
      exact flatOnSlice_tangentDeriv hv 0 hφ (flatOnSlice_mono (Nat.zero_le _) hflat)
        [] le_rfl x u hxu
    | cons a l₀ =>
      have hl₀ : l₀.length ≤ n := by simp at hl; omega
      have hcomm : ∀ s ∈ ball (0 : CRDom p q) r,
          fderiv ℝ (fun t ↦ fderiv ℝ φ t v) s (eY a) =
            fderiv ℝ (fun t ↦ fderiv ℝ φ t (eY a)) s v := fun s hs ↦ by
        have hc2 : ContDiffAt ℝ 2 φ s := (hφ s hs).contDiffAt
        have hsym := hc2.isSymmSndFDerivAt (by simp)
        have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) s :=
          (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        let ev1 : (CRDom p q →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
        let ev2 : (CRDom p q →L[ℝ] ℂ) →L[ℝ] ℂ :=
          ContinuousLinearMap.apply ℝ ℂ (eY a)
        have hd1 : fderiv ℝ (fun t ↦ fderiv ℝ φ t v) s =
            ev1.comp (fderiv ℝ (fderiv ℝ φ) s) :=
          (ev1.hasFDerivAt.comp s hfd_diff.hasFDerivAt).fderiv
        have hd2 : fderiv ℝ (fun t ↦ fderiv ℝ φ t (eY a)) s =
            ev2.comp (fderiv ℝ (fderiv ℝ φ) s) :=
          (ev2.hasFDerivAt.comp s hfd_diff.hasFDerivAt).fderiv
        rw [hd1, hd2]; simpa [ev1, ev2] using hsym.eq (eY a) v
      rw [iterYDeriv, iterYDeriv_congr l₀ hcomm _ hxu]
      exact flatOnSlice_tangentDeriv hv n (analyticOnNhd_dirDeriv hφ (eY a))
        (flatOnSlice_step hflat a) l₀ hl₀ x u hxu
private lemma iteratedDeriv_line_eq_zero_of_flat {p q : ℕ} {r : ℝ}
    {x : Fin p → ℝ} {y : Fin p → ℝ} {u : Fin q → ℝ}
    (h0 : ((x, 0, u) : CRDom p q) ∈ ball (0 : CRDom p q) r) :
    ∀ (n : ℕ) {φ : CRDom p q → ℂ},
      AnalyticOnNhd ℝ φ (ball (0 : CRDom p q) r) →
      (∀ m, FlatOnSlice r m φ) →
      iteratedDeriv n (fun s : ℝ ↦ φ (x, s • y, u)) 0 = 0
  | 0, φ, _, hflat => by simp only [iteratedDeriv_zero, zero_smul]; exact hflat 0 [] le_rfl x u h0
  | n + 1, φ, hφ, hflat => by
    rw [iteratedDeriv_succ']
    have hcont : ContinuousAt (fun s : ℝ ↦ ((x, s • y, u) : CRDom p q)) 0 :=
      continuousAt_const.prodMk
        ((continuousAt_id.smul continuousAt_const).prodMk continuousAt_const)
    have hmem : ∀ᶠ s : ℝ in 𝓝 0,
        ((x, s • y, u) : CRDom p q) ∈ ball (0 : CRDom p q) r :=
      hcont.eventually (by dsimp only; rw [zero_smul]; exact isOpen_ball.mem_nhds h0)
    have hderiv_ev : deriv (fun s : ℝ ↦ φ (x, s • y, u)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ ↦ ∑ a : Fin p, (y a : ℂ) * fderiv ℝ φ (x, s • y, u) (eY a)) := by
      filter_upwards [hmem] with s hs
      have h1 : HasDerivAt (fun s' : ℝ ↦ s' • y) y s := by
        simpa using (hasDerivAt_id s).smul_const y
      have hline : HasDerivAt (fun s' : ℝ ↦ ((x, s' • y, u) : CRDom p q)) (0, y, 0) s :=
        (hasDerivAt_const s x).prodMk (h1.prodMk (hasDerivAt_const s u))
      have hd := ((hφ _ hs).differentiableAt.hasFDerivAt.comp_hasDerivAt s hline).deriv
      change deriv (φ ∘ fun s' : ℝ ↦ ((x, s' • y, u) : CRDom p q)) s = _
      rw [hd]
      have hy_dec : ((0, y, 0) : CRDom p q) = ∑ a : Fin p, y a • eY a := by
        ext1; · simp [eY, Prod.fst_sum]
        · ext1
          · funext a; simp [eY, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
          · simp [eY, Prod.snd_sum]
      rw [hy_dec, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, Complex.real_smul]
    rw [hderiv_ev.iteratedDeriv_eq n]
    have hline_an : AnalyticAt ℝ (fun s : ℝ ↦ ((x, s • y, u) : CRDom p q)) 0 := by
      let Ly : ℝ →L[ℝ] CRDom p q :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (0, y, 0)
      have heq : (fun s : ℝ ↦ ((x, s • y, u) : CRDom p q)) = fun s ↦ (x, 0, u) + Ly s := by
        ext s <;> simp [Ly]
      rw [heq]; exact analyticAt_const.add (Ly.analyticAt 0)
    have hsum_eq : ∀ S : Finset (Fin p),
        iteratedDeriv n
            (fun s : ℝ ↦ ∑ a ∈ S, (y a : ℂ) * fderiv ℝ φ (x, s • y, u) (eY a)) 0 =
          ∑ a ∈ S, (y a : ℂ) *
            iteratedDeriv n (fun s : ℝ ↦ fderiv ℝ φ (x, s • y, u) (eY a)) 0 := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simp [iteratedDeriv_fun_const_zero]
      | insert a S ha ih =>
        have hterm_an : ∀ b : Fin p,
            AnalyticAt ℝ (fun s : ℝ ↦ (y b : ℂ) * fderiv ℝ φ (x, s • y, u) (eY b)) 0 :=
          fun b ↦ analyticAt_const.mul
            ((analyticOnNhd_dirDeriv hφ (eY b) _ h0).comp_of_eq hline_an (by simp))
        have h2_an : AnalyticAt ℝ (fun s : ℝ ↦ ∑ b ∈ S,
            (y b : ℂ) * fderiv ℝ φ (x, s • y, u) (eY b)) 0 :=
          Finset.analyticAt_fun_sum S fun b _ ↦ hterm_an b
        simp_rw [Finset.sum_insert ha]
        rw [iteratedDeriv_fun_add (hterm_an a).contDiffAt h2_an.contDiffAt, ih]
        congr 1; exact iteratedDeriv_const_smul_field (y a : ℂ) _
    rw [hsum_eq Finset.univ]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [iteratedDeriv_line_eq_zero_of_flat h0 n (analyticOnNhd_dirDeriv hφ (eY a))
      (fun m ↦ flatOnSlice_step (hflat (m + 1)) a), mul_zero]
private lemma iteratedDeriv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∀ (n : ℕ) {f : ℝ → E} {x : ℝ}, AnalyticAt ℝ f x →
      iteratedDeriv n (L ∘ f) x = L (iteratedDeriv n f x)
  | 0, _, _, _ => rfl
  | n + 1, f, x, hf => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hev : deriv (L ∘ f) =ᶠ[𝓝 x] (L ∘ deriv f) := by
      filter_upwards [hf.eventually_analyticAt] with y hy
      exact (L.hasFDerivAt.comp_hasDerivAt y hy.differentiableAt.hasDerivAt).deriv
    rw [hev.iteratedDeriv_eq n]
    have hfd : AnalyticAt ℝ (deriv f) x := by
      have : deriv f = fun y ↦ fderiv ℝ f y 1 := by ext y; rfl
      rw [this]; exact ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).analyticAt _).comp hf.fderiv
    exact iteratedDeriv_comp_clm L n hfd
private lemma eq_zero_on_ball_of_all_flatOnSlice {p q : ℕ} {r : ℝ} {φ : CRDom p q → ℂ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : CRDom p q) r))
    (hflat : ∀ n, FlatOnSlice r n φ) :
    ∀ t ∈ ball (0 : CRDom p q) r, φ t = 0 := by
  intro ⟨x, y, u⟩ ht
  have ht_norm : ‖((x, y, u) : CRDom p q)‖ < r := by simpa [mem_ball, dist_zero_right] using ht
  have h0_mem : ((x, 0, u) : CRDom p q) ∈ ball (0 : CRDom p q) r := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def] at ht ⊢
    simp only [norm_zero, max_lt_iff] at ht ⊢
    exact ⟨ht.1, by linarith [norm_nonneg y], ht.2.2⟩
  by_cases hy : y = 0
  · subst hy; exact hflat 0 [] le_rfl x u h0_mem
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hyn_lt : ‖y‖ < r := by
      rw [Prod.norm_def, Prod.norm_def] at ht_norm
      exact (le_max_left _ _ |>.trans (le_max_right _ _)).trans_lt ht_norm
    let R : ℝ := (r / ‖y‖ + 1) / 2
    have h1_lt_R : 1 < R := by
      have : 1 < r / ‖y‖ := (one_lt_div hy_pos).mpr hyn_lt
      dsimp only [R]; linarith
    have hR_lt : R * ‖y‖ < r := by
      have : r / ‖y‖ * ‖y‖ = r := div_mul_cancel₀ r hy_pos.ne'
      dsimp only [R]; nlinarith
    have hmap : ∀ s ∈ ball (0 : ℝ) R,
        ((x, s • y, u) : CRDom p q) ∈ ball (0 : CRDom p q) r := by
      intro s hs
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      rw [mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def] at ht ⊢
      rw [max_lt_iff, max_lt_iff] at ht ⊢
      refine ⟨ht.1, ?_, ht.2.2⟩
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_right hs hy_pos).trans hR_lt
    let γ : ℝ → ℂ := fun s ↦ φ (x, s • y, u)
    have hγ_an : AnalyticOnNhd ℝ γ (ball (0 : ℝ) R) := fun s hs ↦ by
      let Ly : ℝ →L[ℝ] CRDom p q :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (0, y, 0)
      have hline : AnalyticAt ℝ (fun s' : ℝ ↦ ((x, s' • y, u) : CRDom p q)) s := by
        have heq : (fun s' : ℝ ↦ ((x, s' • y, u) : CRDom p q)) =
            fun s' ↦ (x, 0, u) + Ly s' := by ext s' <;> simp [Ly]
        rw [heq]; exact analyticAt_const.add (Ly.analyticAt s)
      exact (hφ _ (hmap s hs)).comp_of_eq hline rfl
    have hiter0 : ∀ n : ℕ, iteratedDeriv n γ 0 = 0 := fun n ↦
      iteratedDeriv_line_eq_zero_of_flat h0_mem n hφ hflat
    have hcomp_0 : ∀ L : ℂ →L[ℝ] ℝ, L (γ 1) = 0 := fun L ↦ by
      have hL_an : AnalyticOnNhd ℝ (L ∘ γ) (ball (0 : ℝ) R) :=
        fun s hs ↦ (L.analyticAt _).comp (hγ_an s hs)
      have hL_it : ∀ n : ℕ, iteratedDeriv n (L ∘ γ) 0 = 0 := fun n ↦ by
        rw [iteratedDeriv_comp_clm L n (hγ_an 0 (mem_ball_self (by linarith))),
          hiter0 n, map_zero]
      have hfp := (hL_an 0 (mem_ball_self (by linarith))).hasFPowerSeriesAt
      have hev : (L ∘ γ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        have hzero_p : FormalMultilinearSeries.ofScalars ℝ
            (fun n ↦ iteratedDeriv n (L ∘ γ) 0 / (n.factorial : ℝ)) = 0 := by
          ext n; simp [hL_it n]
        rw [hzero_p] at hfp
        exact hfp.eventually_eq_zero
      exact hL_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℝ) R).isPreconnected (mem_ball_self (by linarith)) hev
        (by simpa [mem_ball, dist_zero_right] using h1_lt_R)
    have hγ1 : γ 1 = 0 := Complex.ext (hcomp_0 Complex.reCLM) (hcomp_0 Complex.imCLM)
    simpa [γ] using hγ1

/-! ### Part 4: Main pluriharmonic subtraction theorem on a generic CR graph -/

/-- Partial derivative formula for `packCRGraph h` at any point where `h` is differentiable. -/
private lemma hasFDerivAt_packCRGraph {p q : ℕ}
    {h : CRDom p q → (Fin q → ℝ)} {t : CRDom p q} (hh : DifferentiableAt ℝ h t) :
    HasFDerivAt (packCRGraph h)
      (ContinuousLinearMap.pi fun j : Fin (p + q) ↦
        Fin.addCases
          (fun a ↦ Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) a).comp
              (ContinuousLinearMap.fst ℝ _ _)) +
            (I • Complex.ofRealCLM).comp ((ContinuousLinearMap.proj (R := ℝ) a).comp
              ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
          (fun b ↦ Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) b).comp
              ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
            (I • Complex.ofRealCLM).comp
              ((ContinuousLinearMap.proj (R := ℝ) b).comp (fderiv ℝ h t))) j) t := by
  rw [hasFDerivAt_pi]
  intro j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · rw [Fin.addCases_left]
    let L1 : CRDom p q →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) a).comp
        (ContinuousLinearMap.fst ℝ _ _))
    let L2 : CRDom p q →L[ℝ] ℂ :=
      (I • Complex.ofRealCLM).comp ((ContinuousLinearMap.proj (R := ℝ) a).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    convert L1.hasFDerivAt.add L2.hasFDerivAt using 1
    ext t'; simp [L1, L2, packCRGraph_castAdd]
  · rw [Fin.addCases_right]
    let L1 : CRDom p q →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) b).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    have hb : HasFDerivAt (fun t' : CRDom p q ↦ h t' b)
        ((ContinuousLinearMap.proj (R := ℝ) b).comp (fderiv ℝ h t)) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) b).hasFDerivAt.comp t
        hh.hasFDerivAt
    have h2 : HasFDerivAt (fun t' : CRDom p q ↦ I * (h t' b : ℂ))
        ((I • Complex.ofRealCLM).comp
          ((ContinuousLinearMap.proj (R := ℝ) b).comp (fderiv ℝ h t))) t :=
      (I • Complex.ofRealCLM).hasFDerivAt.comp t hb
    convert L1.hasFDerivAt.add h2 using 1
    ext t'; simp [L1, packCRGraph_natAdd]

private lemma analyticAt_packCRGraph {p q : ℕ}
    {h : CRDom p q → (Fin q → ℝ)} {t : CRDom p q} (hh : AnalyticAt ℝ h t) :
    AnalyticAt ℝ (packCRGraph h) t := by
  have hcoord : ∀ j : Fin (p + q), AnalyticAt ℝ (fun t' ↦ packCRGraph h t' j) t := by
    intro j
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · have heq : (fun t' : CRDom p q ↦ packCRGraph h t' (Fin.castAdd q a)) =
          fun t' : CRDom p q ↦ (t'.1 a : ℂ) + I * (t'.2.1 a : ℂ) :=
        funext fun t' ↦ packCRGraph_castAdd h t' a
      rw [heq]
      let L1 : CRDom p q →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) a).comp
          (ContinuousLinearMap.fst ℝ _ _))
      let L2 : CRDom p q →L[ℝ] ℂ :=
        (I • Complex.ofRealCLM).comp ((ContinuousLinearMap.proj (R := ℝ) a).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      exact (L1.analyticAt t).add (L2.analyticAt t)
    · have heq : (fun t' : CRDom p q ↦ packCRGraph h t' (Fin.natAdd p b)) =
          fun t' : CRDom p q ↦ (t'.2.2 b : ℂ) + I * (h t' b : ℂ) :=
        funext fun t' ↦ packCRGraph_natAdd h t' b
      rw [heq]
      let L1 : CRDom p q →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) b).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      let pr : (Fin q → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b
      exact (L1.analyticAt t).add
        (((I • Complex.ofRealCLM).analyticAt _).comp ((pr.analyticAt _).comp hh))
  have hsum : packCRGraph h = fun t' ↦ ∑ j : Fin (p + q),
      ContinuousLinearMap.single ℝ (fun _ : Fin (p + q) ↦ ℂ) j (packCRGraph h t' j) := by
    ext t' k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
    ((ContinuousLinearMap.single ℝ (fun _ : Fin (p + q) ↦ ℂ) j).analyticAt _).comp (hcoord j)

/-- Steps 1–2 of pluriharmonic subtraction: complexify the totally real slice `{y = 0}` and
construct a closed holomorphic 1-form `h_hol` agreeing with `∂uFn/∂z_j` on `{y = 0}`. -/
private lemma exists_closed_holomorphic_wirtinger_form {p q : ℕ} {r_u r_h : ℝ}
    (hr_u : 0 < r_u) (hr_h : 0 < r_h)
    {uFn : (Fin (p + q) → ℂ) → ℝ}
    (hu_an : AnalyticOnNhd ℝ uFn (ball (0 : Fin (p + q) → ℂ) r_u))
    {h : CRDom p q → (Fin q → ℝ)}
    (hh_an : AnalyticOnNhd ℝ h (ball (0 : CRDom p q) r_h))
    (hh0 : h 0 = 0) (hDh0 : fderiv ℝ h 0 = 0)
    (hlevi : ∀ t ∈ ball (0 : CRDom p q) r_h,
      packCRGraph h t ∈ ball (0 : Fin (p + q) → ℂ) r_u ∧
      ∀ v w : Fin (p + q) → ℂ, TauCeti.leviForm uFn (packCRGraph h t) v w = 0) :
    ∃ (r₀ r_w : ℝ) (h_hol : Fin (p + q) → (Fin (p + q) → ℂ) → ℂ),
      0 < r₀ ∧ 0 < r_w ∧ r₀ ≤ r_u ∧ r_w ≤ r_h ∧
      (∀ j, AnalyticOnNhd ℂ (h_hol j) (ball (0 : Fin (p + q) → ℂ) r₀)) ∧
      (∀ z ∈ ball (0 : Fin (p + q) → ℂ) r₀, ∀ j k,
        fderiv ℂ (h_hol j) z (Pi.single k 1) = fderiv ℂ (h_hol k) z (Pi.single j 1)) ∧
      (∀ (x : Fin p → ℝ) (u : Fin q → ℝ),
        ((x, 0, u) : CRDom p q) ∈ ball (0 : CRDom p q) r_w →
        ∀ j, h_hol j (packCRGraph h (x, 0, u)) =
          wirtingerDeriv uFn (packCRGraph h (x, 0, u)) j) := by
  let d : ℕ := p + q
  have hof0 : ofRealPi (0 : Fin d → ℝ) = 0 := by ext j; simp
  let hincCLM : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)
  have hinc_eq : ∀ s : Fin d → ℝ, hincCLM s = ofRealPi s := fun s ↦ by ext j; simp [hincCLM]
  let sliceMap : (Fin d → ℝ) →L[ℝ] CRDom p q :=
    (ContinuousLinearMap.pi fun a : Fin p ↦
      ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd q a)).prod
      ((0 : (Fin d → ℝ) →L[ℝ] (Fin p → ℝ)).prod
        (ContinuousLinearMap.pi fun b : Fin q ↦
          ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd p b)))
  have hslice_norm : ∀ s : Fin d → ℝ, ‖sliceMap s‖ ≤ ‖s‖ := fun s ↦ by
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
    refine ⟨?_, by simp [sliceMap, norm_nonneg], ?_⟩
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro a; exact norm_le_pi_norm s (Fin.castAdd q a)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro b; exact norm_le_pi_norm s (Fin.natAdd p b)
  let σ : (Fin d → ℝ) → (Fin d → ℂ) := fun s ↦ packCRGraph h (sliceMap s)
  have hσ_an : AnalyticOnNhd ℝ σ (ball (0 : Fin d → ℝ) r_h) := fun s hs ↦ by
    have hsm : sliceMap s ∈ ball (0 : CRDom p q) r_h := by
      rw [mem_ball, dist_zero_right] at hs ⊢
      exact (hslice_norm s).trans_lt hs
    exact (analyticAt_packCRGraph (hh_an _ hsm)).comp (sliceMap.analyticAt s)
  have hσ0 : σ 0 = 0 := by
    change packCRGraph h (sliceMap 0) = 0
    rw [map_zero, packCRGraph_zero hh0]
  have hDσ0 : ∀ v : Fin d → ℝ, fderiv ℝ σ 0 v = ofRealPi v := fun v ↦ by
    have hpack_hd := hasFDerivAt_packCRGraph (hh_an 0 (mem_ball_self hr_h)).differentiableAt
    have hcomp :=
      hpack_hd.comp (0 : Fin d → ℝ) (sliceMap.hasFDerivAt (x := (0 : Fin d → ℝ)))
    have hfd : fderiv ℝ σ 0 = _ := hcomp.fderiv
    rw [hfd]
    ext j
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · simp [sliceMap, ContinuousLinearMap.prod_apply]
    · simp [sliceMap, ContinuousLinearMap.prod_apply, hDh0]
  obtain ⟨R_σ, σℂ, hR_σ, hσℂ_an, hσℂ_real⟩ :=
    exists_complexification_of_analyticAt (hσ_an 0 (mem_ball_self hr_h))
  rw [hof0] at hσℂ_an
  have hσℂ0 : σℂ 0 = 0 := by
    have h := hσℂ_real 0 (mem_ball_self hR_σ)
    simpa [hσ0] using h
  have hDσℂ0 : fderiv ℂ σℂ 0 = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hreal : ∀ v : Fin d → ℝ, fderiv ℂ σℂ 0 (ofRealPi v) = ofRealPi v := fun v ↦ by
      have hev : (fun s ↦ σℂ (hincCLM s)) =ᶠ[𝓝 (0 : Fin d → ℝ)] σ := by
        filter_upwards [ball_mem_nhds (0 : Fin d → ℝ) hR_σ] with s hs
        rw [hinc_eq]; exact hσℂ_real s hs
      have h0 : HasFDerivAt σℂ ((fderiv ℂ σℂ 0).restrictScalars ℝ) (hincCLM 0) := by
        rw [map_zero]
        exact (hσℂ_an 0 (mem_ball_self hR_σ)).differentiableAt.hasFDerivAt.restrictScalars ℝ
      have h1 := h0.comp (0 : Fin d → ℝ) hincCLM.hasFDerivAt
      have h2 := (hσ_an 0 (mem_ball_self hr_h)).differentiableAt.hasFDerivAt
      have hu := (h1.congr_of_eventuallyEq hev.symm).unique h2
      have hv := congrArg (fun L ↦ L v) hu
      simpa [hinc_eq, hDσ0 v] using hv
    have hz : z = ofRealPi (fun j ↦ (z j).re) + I • ofRealPi (fun j ↦ (z j).im) := by
      ext j; simpa [mul_comm] using (Complex.re_add_im (z j)).symm
    conv_lhs => rw [hz, map_add, map_smul, hreal, hreal]
    simpa using hz.symm
  have hσℂ_strict :
      HasStrictFDerivAt σℂ (ContinuousLinearEquiv.refl ℂ (Fin d → ℂ) :
        (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0 := by
    have hs := (hσℂ_an 0 (mem_ball_self hR_σ)).hasStrictFDerivAt
    rwa [hDσℂ0] at hs
  let σℂ_inv :=
    hσℂ_strict.localInverse σℂ (ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)) 0
  have hσinv_an0 : AnalyticAt ℂ σℂ_inv 0 := by
    simpa [hσℂ0] using hσℂ_strict.analyticAt_localInverse (hσℂ_an 0 (mem_ball_self hR_σ))
  have hσinv0 : σℂ_inv 0 = 0 := by
    simpa [hσℂ0] using hσℂ_strict.localInverse_apply_image
  have hσ_right_inv : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), σℂ (σℂ_inv z) = z := by
    simpa [hσℂ0] using hσℂ_strict.eventually_right_inverse
  have hσ_left_inv : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), σℂ_inv (σℂ w) = w :=
    hσℂ_strict.eventually_left_inverse
  -- Complexify `g_j ∘ σ` and pull back by `σℂ_inv`.
  let g : Fin d → (Fin d → ℂ) → ℂ := fun j z ↦ wirtingerDeriv uFn z j
  have hg_an : ∀ j, AnalyticOnNhd ℝ (g j) (ball (0 : Fin d → ℂ) r_u) :=
    fun j z hz ↦ analyticAt_wirtingerDeriv (hu_an z hz) j
  have hG_ex : ∀ j : Fin d, ∃ (Rj : ℝ) (Gj : (Fin d → ℂ) → ℂ),
      0 < Rj ∧ AnalyticOnNhd ℂ Gj (ball (0 : Fin d → ℂ) Rj) ∧
      ∀ s ∈ ball (0 : Fin d → ℝ) Rj, Gj (ofRealPi s) = g j (σ s) := fun j ↦ by
    obtain ⟨Rj, Gj, hRj, hGj_an, hGj_real⟩ := exists_complexification_of_analyticAt
      ((hg_an j 0 (mem_ball_self hr_u)).comp_of_eq (hσ_an 0 (mem_ball_self hr_h)) hσ0)
    rw [hof0] at hGj_an
    exact ⟨Rj, Gj, hRj, hGj_an, hGj_real⟩
  choose RG G hRG_pos hG_an hG_real using hG_ex
  let h_hol : Fin d → (Fin d → ℂ) → ℂ := fun j z ↦ G j (σℂ_inv z)
  have h_hol_an0 : ∀ j : Fin d, AnalyticAt ℂ (h_hol j) 0 := fun j ↦
    (hG_an j 0 (mem_ball_self (hRG_pos j))).comp_of_eq hσinv_an0 hσinv0
  have hnhd_z : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ),
      σℂ (σℂ_inv z) = z ∧ σℂ_inv z ∈ ball (0 : Fin d → ℂ) R_σ ∧
      AnalyticAt ℂ σℂ_inv z ∧ ∀ j : Fin d, AnalyticAt ℂ (h_hol j) z := by
    have h1 : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), σℂ_inv z ∈ ball (0 : Fin d → ℂ) R_σ :=
      hσinv_an0.continuousAt.eventually (by rw [hσinv0]; exact ball_mem_nhds 0 hR_σ)
    have h2 : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), ∀ j : Fin d, AnalyticAt ℂ (h_hol j) z :=
      Filter.eventually_all.mpr fun j ↦ (h_hol_an0 j).eventually_analyticAt
    exact hσ_right_inv.and (h1.and (hσinv_an0.eventually_analyticAt.and h2))
  obtain ⟨r_H, hr_H, hr_H_prop⟩ := Metric.eventually_nhds_iff_ball.mp hnhd_z
  have hnhd_w : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      w ∈ ball (0 : Fin d → ℂ) (min r_h R_σ) ∧
      (∀ j : Fin d, w ∈ ball (0 : Fin d → ℂ) (RG j)) ∧
      σℂ_inv (σℂ w) = w ∧ σℂ w ∈ ball (0 : Fin d → ℂ) r_H := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), w ∈ ball (0 : Fin d → ℂ) (min r_h R_σ) :=
      ball_mem_nhds 0 (lt_min hr_h hR_σ)
    have h2 : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
        ∀ j : Fin d, w ∈ ball (0 : Fin d → ℂ) (RG j) :=
      Filter.eventually_all.mpr fun j ↦ ball_mem_nhds 0 (hRG_pos j)
    have h3 : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), σℂ w ∈ ball (0 : Fin d → ℂ) r_H :=
      (hσℂ_an 0 (mem_ball_self hR_σ)).continuousAt.eventually
        (by rw [hσℂ0]; exact ball_mem_nhds 0 hr_H)
    exact h1.and (h2.and (hσ_left_inv.and h3))
  obtain ⟨r_w, hr_w, hr_w_prop⟩ := Metric.eventually_nhds_iff_ball.mp hnhd_w
  have hh_eq_g_slice : ∀ s ∈ ball (0 : Fin d → ℝ) r_w, ∀ j : Fin d,
      h_hol j (σ s) = g j (σ s) := by
    intro s hs j
    have hws : ofRealPi s ∈ ball (0 : Fin d → ℂ) r_w := by simpa [mem_ball] using hs
    have hp := hr_w_prop (ofRealPi s) hws
    have hs_Rσ : s ∈ ball (0 : Fin d → ℝ) R_σ :=
      ball_subset_ball (min_le_right _ _) (by simpa [mem_ball] using hp.1)
    have hs_RG : s ∈ ball (0 : Fin d → ℝ) (RG j) := by simpa [mem_ball] using hp.2.1 j
    dsimp only [h_hol]
    conv_lhs => rw [← hσℂ_real s hs_Rσ]
    rw [hp.2.2.1, hG_real j s hs_RG]
  have hDh_eq_Dg_slice : ∀ s ∈ ball (0 : Fin d → ℝ) r_w,
      ∀ (j : Fin d) (v : Fin d → ℂ),
      fderiv ℂ (h_hol j) (σ s) v = fderiv ℝ (g j) (σ s) v := by
    intro s hs j v
    have hws : ofRealPi s ∈ ball (0 : Fin d → ℂ) r_w := by simpa [mem_ball] using hs
    have hp := hr_w_prop (ofRealPi s) hws
    have hs_rh : s ∈ ball (0 : Fin d → ℝ) r_h :=
      ball_subset_ball (min_le_left _ _) (by simpa [mem_ball] using hp.1)
    have hs_Rσ : s ∈ ball (0 : Fin d → ℝ) R_σ :=
      ball_subset_ball (min_le_right _ _) (by simpa [mem_ball] using hp.1)
    have hσs_rH : σ s ∈ ball (0 : Fin d → ℂ) r_H := by
      rw [← hσℂ_real s hs_Rσ]; exact hp.2.2.2
    have hsm_rh : sliceMap s ∈ ball (0 : CRDom p q) r_h := by
      rw [mem_ball, dist_zero_right] at hs_rh ⊢
      exact (hslice_norm s).trans_lt hs_rh
    have hσs_ru : σ s ∈ ball (0 : Fin d → ℂ) r_u := (hlevi (sliceMap s) hsm_rh).1
    have hDg_C : ∀ u : Fin d → ℂ,
        fderiv ℝ (g j) (σ s) (I • u) = I * fderiv ℝ (g j) (σ s) u := fun u ↦ by
      have h := fderiv_wirtingerDeriv_I_smul_sub (hu_an (σ s) hσs_ru).contDiffAt j u
      rw [(hlevi (sliceMap s) hsm_rh).2 u (Pi.single j 1), mul_zero] at h
      exact sub_eq_zero.mp h
    have hagree_real : ∀ τ : Fin d → ℝ,
        fderiv ℂ (h_hol j) (σ s) (fderiv ℂ σℂ (ofRealPi s) (ofRealPi τ)) =
          fderiv ℝ (g j) (σ s) (fderiv ℂ σℂ (ofRealPi s) (ofRealPi τ)) := fun τ ↦ by
      have hev1 : (fun s' ↦ h_hol j (σ s')) =ᶠ[𝓝 s] (fun s' ↦ g j (σ s')) := by
        filter_upwards [isOpen_ball.mem_nhds hs] with s' hs'; exact hh_eq_g_slice s' hs' j
      have hd_h : HasFDerivAt (fun s' ↦ h_hol j (σ s'))
          (((fderiv ℂ (h_hol j) (σ s)).restrictScalars ℝ).comp (fderiv ℝ σ s)) s :=
        ((hr_H_prop (σ s) hσs_rH).2.2.2 j).differentiableAt.hasFDerivAt.restrictScalars ℝ
          |>.comp s (hσ_an s hs_rh).differentiableAt.hasFDerivAt
      have hd_g : HasFDerivAt (fun s' ↦ g j (σ s'))
          ((fderiv ℝ (g j) (σ s)).comp (fderiv ℝ σ s)) s :=
        (hg_an j (σ s) hσs_ru).differentiableAt.hasFDerivAt.comp s
          (hσ_an s hs_rh).differentiableAt.hasFDerivAt
      have hu := (hd_h.congr_of_eventuallyEq hev1.symm).unique hd_g
      have hDσ_eq : fderiv ℝ σ s τ = fderiv ℂ σℂ (ofRealPi s) (ofRealPi τ) := by
        have hevσ : (fun s' ↦ σℂ (hincCLM s')) =ᶠ[𝓝 s] σ := by
          filter_upwards [isOpen_ball.mem_nhds hs_Rσ] with s' hs'
          rw [hinc_eq]; exact hσℂ_real s' hs'
        have hs_Rσℂ : hincCLM s ∈ ball (0 : Fin d → ℂ) R_σ := by
          rw [hinc_eq]; simpa [mem_ball] using hs_Rσ
        have h1 : HasFDerivAt (fun s' ↦ σℂ (hincCLM s'))
            (((fderiv ℂ σℂ (hincCLM s)).restrictScalars ℝ).comp hincCLM) s :=
          ((hσℂ_an _ hs_Rσℂ).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp s
            hincCLM.hasFDerivAt
        have hu2 := (h1.congr_of_eventuallyEq hevσ.symm).unique
          (hσ_an s hs_rh).differentiableAt.hasFDerivAt
        simpa [hinc_eq] using (congrArg (fun L ↦ L τ) hu2).symm
      rw [← hDσ_eq]
      simpa using congrArg (fun L ↦ L τ) hu
    have hsurj : fderiv ℂ σℂ (ofRealPi s) (fderiv ℂ σℂ_inv (σ s) v) = v := by
      have hev_r : (fun z ↦ σℂ (σℂ_inv z)) =ᶠ[𝓝 (σ s)] id := by
        filter_upwards [isOpen_ball.mem_nhds hσs_rH] with z hz; exact (hr_H_prop z hz).1
      have hs_Rσℂ : ofRealPi s ∈ ball (0 : Fin d → ℂ) R_σ := by
        simpa [mem_ball] using hs_Rσ
      have h1 : HasFDerivAt σℂ (fderiv ℂ σℂ (ofRealPi s)) (σℂ_inv (σ s)) := by
        rw [← hσℂ_real s hs_Rσ, hp.2.2.1]
        exact (hσℂ_an _ hs_Rσℂ).differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt σℂ_inv (fderiv ℂ σℂ_inv (σ s)) (σ s) :=
        (hr_H_prop (σ s) hσs_rH).2.2.1.differentiableAt.hasFDerivAt
      have hu := ((h1.comp (σ s) h2).congr_of_eventuallyEq hev_r.symm).unique
        (hasFDerivAt_id (σ s))
      simpa using congrArg (fun L ↦ L v) hu
    let w₀ : Fin d → ℂ := fderiv ℂ σℂ_inv (σ s) v
    have hw₀ :
        w₀ = ofRealPi (fun i ↦ (w₀ i).re) + I • ofRealPi (fun i ↦ (w₀ i).im) := by
      ext i; simpa [mul_comm] using (Complex.re_add_im (w₀ i)).symm
    rw [← hsurj]
    change fderiv ℂ (h_hol j) (σ s) (fderiv ℂ σℂ (ofRealPi s) w₀) =
      fderiv ℝ (g j) (σ s) (fderiv ℂ σℂ (ofRealPi s) w₀)
    conv_lhs => rw [hw₀, map_add, map_smul, map_add, map_smul]
    conv_rhs => rw [hw₀, map_add, map_smul, map_add, hDg_C]
    rw [hagree_real, hagree_real, smul_eq_mul]
  have hclosed_w : ∀ w ∈ ball (0 : Fin d → ℂ) r_w, ∀ j k : Fin d,
      fderiv ℂ (h_hol j) (σℂ w) (Pi.single k 1) =
        fderiv ℂ (h_hol k) (σℂ w) (Pi.single j 1) := by
    intro w hw j k
    let ψ : (Fin d → ℂ) → ℂ := fun z ↦
      fderiv ℂ (h_hol j) (σℂ z) (Pi.single k 1) -
        fderiv ℂ (h_hol k) (σℂ z) (Pi.single j 1)
    have hψ_an : AnalyticOnNhd ℂ ψ (ball (0 : Fin d → ℂ) r_w) := fun z hz ↦ by
      have hpz := hr_w_prop z hz
      have hσ_an_z : AnalyticAt ℂ σℂ z :=
        hσℂ_an z (ball_subset_ball (min_le_right _ _) hpz.1)
      let evk : ((Fin d → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)
      let evj : ((Fin d → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1)
      have h1 : AnalyticAt ℂ (fun z' ↦ fderiv ℂ (h_hol j) (σℂ z') (Pi.single k 1)) z :=
        (evk.analyticAt _).comp (((hr_H_prop (σℂ z) hpz.2.2.2).2.2.2 j).fderiv.comp hσ_an_z)
      have h2 : AnalyticAt ℂ (fun z' ↦ fderiv ℂ (h_hol k) (σℂ z') (Pi.single j 1)) z :=
        (evj.analyticAt _).comp (((hr_H_prop (σℂ z) hpz.2.2.2).2.2.2 k).fderiv.comp hσ_an_z)
      exact h1.sub h2
    have hψ_real : ∀ s ∈ ball (0 : Fin d → ℝ) r_w, ψ (ofRealPi s) = 0 := fun s hs ↦ by
      have hps := hr_w_prop (ofRealPi s) (by simpa [mem_ball] using hs)
      have hs_rh : s ∈ ball (0 : Fin d → ℝ) r_h :=
        ball_subset_ball (min_le_left _ _) (by simpa [mem_ball] using hps.1)
      have hs_Rσ : s ∈ ball (0 : Fin d → ℝ) R_σ :=
        ball_subset_ball (min_le_right _ _) (by simpa [mem_ball] using hps.1)
      have hsm_rh : sliceMap s ∈ ball (0 : CRDom p q) r_h := by
        rw [mem_ball, dist_zero_right] at hs_rh ⊢; exact (hslice_norm s).trans_lt hs_rh
      dsimp only [ψ]
      rw [hσℂ_real s hs_Rσ, hDh_eq_Dg_slice s hs j _, hDh_eq_Dg_slice s hs k _,
        fderiv_wirtingerDeriv_comm (hu_an _ (hlevi _ hsm_rh).1).contDiffAt j k,
        (hlevi _ hsm_rh).2 _ _, Complex.zero_im, Complex.ofReal_zero, mul_zero]
    rw [← hof0] at hψ_an hw
    exact sub_eq_zero.mp (analyticOnNhd_eqOn_zero_of_realSlice hr_w hψ_an hψ_real w hw)
  have hnhd_z0 : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ),
      z ∈ ball (0 : Fin d → ℂ) (min r_u r_H) ∧
      σℂ_inv z ∈ ball (0 : Fin d → ℂ) r_w := by
    have h1 : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), z ∈ ball (0 : Fin d → ℂ) (min r_u r_H) :=
      ball_mem_nhds 0 (lt_min hr_u hr_H)
    exact h1.and
      (hσinv_an0.continuousAt.eventually (by rw [hσinv0]; exact ball_mem_nhds 0 hr_w))
  obtain ⟨r₀, hr₀, hr₀_prop⟩ := Metric.eventually_nhds_iff_ball.mp hnhd_z0
  let r₀' : ℝ := min r₀ r_u
  let r_w' : ℝ := min r_w r_h
  refine ⟨r₀', r_w', h_hol, lt_min hr₀ hr_u, lt_min hr_w hr_h,
    min_le_right _ _, min_le_right _ _, ?_, ?_, ?_⟩
  · exact fun j z hz ↦ (hr_H_prop z (ball_subset_ball (min_le_right _ _)
      (hr₀_prop z (ball_subset_ball (min_le_left _ _) hz)).1)).2.2.2 j
  · intro z hz j k
    have hpz := hr₀_prop z (ball_subset_ball (min_le_left _ _) hz)
    have hinv := (hr_H_prop z (ball_subset_ball (min_le_right _ _) hpz.1)).1
    have h := hclosed_w (σℂ_inv z) hpz.2 j k; rwa [hinv] at h
  · intro x u hxu j
    let s : Fin d → ℝ := Fin.append x u
    have hs_eq : ((x, 0, u) : CRDom p q) = sliceMap s := by
      ext1; · funext a; simp [sliceMap, s, Fin.append_left]
      · ext1; · rfl
        · funext b; simp [sliceMap, s, Fin.append_right]
    have hs_rw : s ∈ ball (0 : Fin d → ℝ) r_w := by
      rw [mem_ball, dist_zero_right] at hxu ⊢
      have hs_norm : ‖s‖ ≤ ‖((x, 0, u) : CRDom p q)‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp only [s, Fin.append_left]; exact (norm_le_pi_norm x a).trans (le_max_left _ _)
        · simp only [s, Fin.append_right]
          exact (norm_le_pi_norm u b).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact hs_norm.trans_lt (hxu.trans_le (min_le_left _ _))
    rw [hs_eq]; exact hh_eq_g_slice s hs_rw j

/-- Step 4 of pluriharmonic subtraction: once `∂(uFn - Re F)/∂z_j = 0` on the real slice
`{y = 0}`, the Levi-flat CR PDE propagates vanishing to all `y`-derivatives and hence to a
full ball around `0` in `CRDom p q`. -/
private lemma wirtingerDeriv_vanish_on_cr_graph {p q : ℕ} {r_u r_h r₁ r_w : ℝ}
    (hr_h : 0 < r_h) (hr₁ : 0 < r₁) (hr_w : 0 < r_w) (hr₁_ru : r₁ ≤ r_u)
    {uFn : (Fin (p + q) → ℂ) → ℝ}
    (hu_an : AnalyticOnNhd ℝ uFn (ball (0 : Fin (p + q) → ℂ) r_u))
    {h : CRDom p q → (Fin q → ℝ)}
    (hh_an : AnalyticOnNhd ℝ h (ball (0 : CRDom p q) r_h))
    (hh0 : h 0 = 0) (hDh0 : fderiv ℝ h 0 = 0)
    (hlevi : ∀ t ∈ ball (0 : CRDom p q) r_h,
      packCRGraph h t ∈ ball (0 : Fin (p + q) → ℂ) r_u ∧
      ∀ v w : Fin (p + q) → ℂ, TauCeti.leviForm uFn (packCRGraph h t) v w = 0)
    {F : (Fin (p + q) → ℂ) → ℂ}
    (hF_an : AnalyticOnNhd ℂ F (ball (0 : Fin (p + q) → ℂ) r₁))
    (hslice : ∀ (x : Fin p → ℝ) (u : Fin q → ℝ),
      ((x, 0, u) : CRDom p q) ∈ ball (0 : CRDom p q) r_w →
      packCRGraph h (x, 0, u) ∈ ball (0 : Fin (p + q) → ℂ) r₁ →
      ∀ j, wirtingerDeriv (fun z ↦ uFn z - (F z).re) (packCRGraph h (x, 0, u)) j = 0) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r_h ∧
      ∀ t ∈ ball (0 : CRDom p q) r₂,
        packCRGraph h t ∈ ball (0 : Fin (p + q) → ℂ) r₁ ∧
        fderiv ℝ (fun z ↦ uFn z - (F z).re) (packCRGraph h t) = 0 := by
  let d : ℕ := p + q
  let vFn : (Fin d → ℂ) → ℝ := fun z ↦ uFn z - (F z).re
  have hv_an : AnalyticOnNhd ℝ vFn (ball (0 : Fin d → ℂ) r₁) := fun z hz ↦
    (hu_an z (ball_subset_ball hr₁_ru hz)).sub
      ((Complex.reCLM.analyticAt _).comp (hF_an z hz).restrictScalars)
  let M_mat (t : CRDom p q) : Matrix (Fin q) (Fin q) ℂ :=
    Matrix.of fun b' b ↦ (if b' = b then (1 : ℂ) else 0) + I * (fderiv ℝ h t (eU b) b' : ℂ)
  have hM_an : ∀ b' b : Fin q,
      AnalyticOnNhd ℝ (fun t ↦ M_mat t b' b) (ball (0 : CRDom p q) r_h) := fun b' b t ht ↦ by
    let evU : (CRDom p q →L[ℝ] (Fin q → ℝ)) →L[ℝ] (Fin q → ℝ) :=
      ContinuousLinearMap.apply ℝ (Fin q → ℝ) (eU b)
    let pr : (Fin q → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b'
    have hfd : AnalyticAt ℝ (fun t' ↦ fderiv ℝ h t' (eU b) b') t :=
      ((pr.comp evU).analyticAt _).comp (hh_an t ht).fderiv
    exact analyticAt_const.add (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp hfd))
  have hdet_an : AnalyticOnNhd ℝ (fun t ↦ (M_mat t).det) (ball (0 : CRDom p q) r_h) := by
    intro t ht
    have hdet_eq : (fun s ↦ (M_mat s).det) =
        fun s ↦ ∑ π : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ b : Fin q, M_mat s (π b) b := by
      ext s; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    exact Finset.analyticAt_fun_sum Finset.univ fun π _ ↦
      analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun b _ ↦ hM_an (π b) b t ht)
  have hdet0 : (M_mat 0).det = 1 := by
    have hM0 : M_mat 0 = 1 := by ext b' b; simp [M_mat, hDh0, Matrix.one_apply]
    rw [hM0, Matrix.det_one]
  have hnhd_t : ∀ᶠ t in 𝓝 (0 : CRDom p q),
      t ∈ ball (0 : CRDom p q) (min r_h r_w) ∧
      packCRGraph h t ∈ ball (0 : Fin d → ℂ) r₁ ∧ (M_mat t).det ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : CRDom p q), t ∈ ball (0 : CRDom p q) (min r_h r_w) :=
      ball_mem_nhds (0 : CRDom p q) (lt_min hr_h hr_w)
    have h2 : ∀ᶠ t in 𝓝 (0 : CRDom p q), packCRGraph h t ∈ ball (0 : Fin d → ℂ) r₁ :=
      (analyticAt_packCRGraph (hh_an 0 (mem_ball_self hr_h))).continuousAt.eventually
        (by rw [packCRGraph_zero hh0]; exact ball_mem_nhds 0 hr₁)
    have h3 : ∀ᶠ t in 𝓝 (0 : CRDom p q), (M_mat t).det ≠ 0 :=
      (hdet_an 0 (mem_ball_self hr_h)).continuousAt.eventually
        (isOpen_ne.mem_nhds (show (M_mat 0).det ≠ 0 by rw [hdet0]; exact one_ne_zero))
    exact h1.and (h2.and h3)
  obtain ⟨r₂, hr₂, hr₂_prop⟩ := Metric.eventually_nhds_iff_ball.mp hnhd_t
  let r₂' : ℝ := min r₂ (min r_h r_w)
  have hr₂' : 0 < r₂' := lt_min hr₂ (lt_min hr_h hr_w)
  have hr₂'_rh : r₂' ≤ r_h := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂'_rw : r₂' ≤ r_w := (min_le_right _ _).trans (min_le_right _ _)
  have hr₂'_prop : ∀ t ∈ ball (0 : CRDom p q) r₂',
      t ∈ ball (0 : CRDom p q) r_h ∧ packCRGraph h t ∈ ball (0 : Fin d → ℂ) r₁ ∧
      (M_mat t).det ≠ 0 := fun t ht ↦
    have hp := hr₂_prop t (ball_subset_ball (min_le_left _ _) ht)
    ⟨ball_subset_ball (min_le_left _ _) hp.1, hp.2.1, hp.2.2⟩
  let δ : Fin d → CRDom p q → ℂ := fun j t ↦ wirtingerDeriv vFn (packCRGraph h t) j
  have hδ_an : ∀ j, AnalyticOnNhd ℝ (δ j) (ball (0 : CRDom p q) r₂') := fun j t ht ↦
    (analyticAt_wirtingerDeriv (hv_an _ (hr₂'_prop t ht).2.1) j).comp
      (analyticAt_packCRGraph (hh_an t (hr₂'_prop t ht).1))
  let wVec (a : Fin p) (t : CRDom p q) (b' : Fin q) : ℂ :=
    I * (fderiv ℝ h t (eY a) b' : ℂ) + (fderiv ℝ h t (eX a) b' : ℂ)
  let cCoeff (a : Fin p) (b : Fin q) (t : CRDom p q) : ℂ :=
    (M_mat t).det⁻¹ * ∑ b' : Fin q, (M_mat t).adjugate b b' * wVec a t b'
  have hc_an : ∀ a b, AnalyticOnNhd ℝ (cCoeff a b) (ball (0 : CRDom p q) r₂') := by
    intro a b t ht
    have htrh := (hr₂'_prop t ht).1
    have hadj_an : ∀ b' : Fin q,
        AnalyticAt ℝ (fun s ↦ (M_mat s).adjugate b b') t := fun b' ↦ by
      have heq : (fun s ↦ (M_mat s).adjugate b b') =
          fun s ↦ ∑ π : Equiv.Perm (Fin q),
            ((Equiv.Perm.sign π : ℤ) : ℂ) *
              ∏ i : Fin q, (M_mat s).updateRow b' (Pi.single b 1) (π i) i := by
        ext s; simp [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine Finset.analyticAt_fun_sum Finset.univ fun π _ ↦
        analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_)
      by_cases hrow : π i = b'
      · have hconst : (fun s ↦ (M_mat s).updateRow b' (Pi.single b 1) (π i) i) =
            fun _ ↦ (Pi.single b (1 : ℂ) : Fin q → ℂ) i := by
          ext s; rw [hrow, Matrix.updateRow_self]
        rw [hconst]; exact analyticAt_const
      · have hvar : (fun s ↦ (M_mat s).updateRow b' (Pi.single b 1) (π i) i) =
            fun s ↦ M_mat s (π i) i := by
          ext s; rw [Matrix.updateRow_ne hrow]
        rw [hvar]; exact hM_an (π i) i t htrh
    have hw_an : ∀ b' : Fin q, AnalyticAt ℝ (fun s ↦ wVec a s b') t := fun b' ↦ by
      let evY : (CRDom p q →L[ℝ] (Fin q → ℝ)) →L[ℝ] (Fin q → ℝ) :=
        ContinuousLinearMap.apply ℝ (Fin q → ℝ) (eY a)
      let evX : (CRDom p q →L[ℝ] (Fin q → ℝ)) →L[ℝ] (Fin q → ℝ) :=
        ContinuousLinearMap.apply ℝ (Fin q → ℝ) (eX a)
      let pr : (Fin q → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b'
      have hY : AnalyticAt ℝ (fun s ↦ fderiv ℝ h s (eY a) b') t :=
        ((pr.comp evY).analyticAt _).comp (hh_an t htrh).fderiv
      have hX : AnalyticAt ℝ (fun s ↦ fderiv ℝ h s (eX a) b') t :=
        ((pr.comp evX).analyticAt _).comp (hh_an t htrh).fderiv
      exact (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp hY)).add
        ((Complex.ofRealCLM.analyticAt _).comp hX)
    exact ((hdet_an t htrh).inv (hr₂'_prop t ht).2.2).mul
      (Finset.analyticAt_fun_sum Finset.univ fun b' _ ↦ (hadj_an b').mul (hw_an b'))
  have hδ_pde : ∀ (j : Fin d) (a : Fin p), ∀ t ∈ ball (0 : CRDom p q) r₂',
      fderiv ℝ (δ j) t (eY a) =
        I * fderiv ℝ (δ j) t (eX a) +
          ∑ b : Fin q, cCoeff a b t * fderiv ℝ (δ j) t (eU b) := by
    intro j a t ht
    have hpt := hr₂'_prop t ht
    have hpack_fd := (hasFDerivAt_packCRGraph (hh_an t hpt.1).differentiableAt).fderiv
    have hT_rel : fderiv ℝ (packCRGraph h) t (eY a) - I • fderiv ℝ (packCRGraph h) t (eX a) =
        ∑ b : Fin q, cCoeff a b t • fderiv ℝ (packCRGraph h) t (eU b) := by
      ext k; rw [hpack_fd]
      refine Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) k
      · simp [eX, eY, eU, Finset.sum_apply]
      · have hM_mul : ∑ b : Fin q, M_mat t b' b * cCoeff a b t = wVec a t b' := by
          have h1 : ∑ b : Fin q, M_mat t b' b * cCoeff a b t =
              (M_mat t).det⁻¹ * ∑ b'₁ : Fin q,
                ((M_mat t * (M_mat t).adjugate) b' b'₁) * wVec a t b'₁ := by
            simp only [cCoeff, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b'₁ _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
          rw [h1, Matrix.mul_adjugate]
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
            mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [← mul_assoc, inv_mul_cancel₀ hpt.2.2, one_mul]
        have hLHS : (fderiv ℝ (packCRGraph h) t (eY a) -
            I • fderiv ℝ (packCRGraph h) t (eX a)) (Fin.natAdd p b') = wVec a t b' := by
          rw [hpack_fd]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.pi_apply,
            Fin.addCases_right, add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
            smul_apply, Complex.ofRealCLM_apply, eX, eY, Pi.zero_apply,
            Complex.ofReal_zero, zero_add, wVec]
          ring_nf; rw [Complex.I_sq]; ring
        rw [← hpack_fd, hLHS, ← hM_mul]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hpack_fd]
        simp only [ContinuousLinearMap.pi_apply, Fin.addCases_right,
          add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
          smul_apply, Complex.ofRealCLM_apply,
          eU, M_mat, Matrix.of_apply, Pi.single_apply, smul_eq_mul]
        by_cases hbb : b' = b <;> simp [hbb, mul_comm]
    have hlevi_v : ∀ v w : Fin d → ℂ, TauCeti.leviForm vFn (packCRGraph h t) v w = 0 := by
      intro v w
      have hu2 : ContDiffAt ℝ 2 uFn (packCRGraph h t) :=
        (hu_an _ (ball_subset_ball hr₁_ru hpt.2.1)).contDiffAt
      have hF2 : ContDiffAt ℝ 2 (fun z ↦ (F z).re) (packCRGraph h t) :=
        ((Complex.reCLM.analyticAt _).comp (hF_an _ hpt.2.1).restrictScalars).contDiffAt
      have hneg : TauCeti.leviForm (fun z ↦ -(F z).re) (packCRGraph h t) v w = 0 := by
        change TauCeti.leviForm (-(fun z ↦ (F z).re)) (packCRGraph h t) v w = 0
        rw [TauCeti.leviForm_neg, TauCeti.leviForm_re_eq_zero (hF_an _ hpt.2.1).contDiffAt]
        simp
      have hsub_eq : vFn = uFn + (fun z ↦ -(F z).re) := funext fun _ ↦ sub_eq_add_neg _ _
      rw [hsub_eq, TauCeti.leviForm_add hu2 hF2.neg]
      simp [(hlevi t hpt.1).2 v w, hneg]
    have hL_C : ∀ (α : ℂ) (v : Fin d → ℂ),
        fderiv ℝ (fun z ↦ wirtingerDeriv vFn z j) (packCRGraph h t) (α • v) =
          α * fderiv ℝ (fun z ↦ wirtingerDeriv vFn z j) (packCRGraph h t) v := fun α v ↦ by
      have hI : fderiv ℝ (fun z ↦ wirtingerDeriv vFn z j) (packCRGraph h t) (I • v) =
          I * fderiv ℝ (fun z ↦ wirtingerDeriv vFn z j) (packCRGraph h t) v := by
        have h := fderiv_wirtingerDeriv_I_smul_sub (hv_an _ hpt.2.1).contDiffAt j v
        rw [hlevi_v v (Pi.single j 1), mul_zero] at h
        exact sub_eq_zero.mp h
      have hdec : α • v = α.re • v + α.im • (I • v) := by
        ext k; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
        apply Complex.ext <;> simp; ring
      rw [hdec, map_add, map_smul, map_smul, hI]
      simp only [Complex.real_smul]
      apply Complex.ext <;> simp; ring
    have hchain : ∀ τ : CRDom p q,
        fderiv ℝ (δ j) t τ =
          fderiv ℝ (fun z ↦ wirtingerDeriv vFn z j) (packCRGraph h t)
            (fderiv ℝ (packCRGraph h) t τ) := fun τ ↦ by
      have hd := ((analyticAt_wirtingerDeriv (hv_an _ hpt.2.1) j).differentiableAt.hasFDerivAt
        |>.comp t (analyticAt_packCRGraph (hh_an t hpt.1)).differentiableAt.hasFDerivAt).fderiv
      exact congrArg (fun L ↦ L τ) hd
    have happ :=
      congrArg (fderiv ℝ (fun z ↦ wirtingerDeriv vFn z j) (packCRGraph h t)) hT_rel
    rw [map_sub, hL_C I _, map_sum] at happ
    simp_rw [hL_C, ← hchain] at happ
    exact sub_eq_iff_eq_add'.mp happ
  have hδ_base : ∀ j : Fin d, FlatOnSlice r₂' 0 (δ j) := by
    intro j l hl x u hxu
    cases l with
    | cons _ _ => simp at hl
    | nil =>
      exact hslice x u (ball_subset_ball hr₂'_rw hxu) (hr₂'_prop _ hxu).2.1 j
  have hδ_flat : ∀ (n : ℕ) (j : Fin d), FlatOnSlice r₂' n (δ j) := by
    intro n
    induction n with
    | zero => exact hδ_base
    | succ n ih =>
      intro j l hl x u hxu
      cases l with
      | nil => exact hδ_base j [] le_rfl x u hxu
      | cons a l₀ =>
        have hl₀ : l₀.length ≤ n := by simp at hl; omega
        rw [iterYDeriv, iterYDeriv_congr l₀ (hδ_pde j a) _ hxu]
        have hX_an : AnalyticOnNhd ℝ (fun t ↦ fderiv ℝ (δ j) t (eX a)) (ball 0 r₂') :=
          analyticOnNhd_dirDeriv (hδ_an j) (eX a)
        have hIX_an : AnalyticOnNhd ℝ (fun t ↦ I * fderiv ℝ (δ j) t (eX a)) (ball 0 r₂') :=
          fun t ht ↦ analyticAt_const.mul (hX_an t ht)
        have hU_an : ∀ b : Fin q,
            AnalyticOnNhd ℝ (fun t ↦ cCoeff a b t * fderiv ℝ (δ j) t (eU b)) (ball 0 r₂') :=
          fun b t ht ↦ (hc_an a b t ht).mul (analyticOnNhd_dirDeriv (hδ_an j) (eU b) t ht)
        have hsum_an : AnalyticOnNhd ℝ
            (fun t ↦ ∑ b : Fin q, cCoeff a b t * fderiv ℝ (δ j) t (eU b)) (ball 0 r₂') :=
          fun t ht ↦ Finset.analyticAt_fun_sum Finset.univ fun b _ ↦ hU_an b t ht
        rw [iterYDeriv_add l₀ hIX_an hsum_an _ hxu, iterYDeriv_const_mul I l₀ hX_an _ hxu,
          iterYDeriv_sum Finset.univ l₀ (fun b _ ↦ hU_an b) hxu]
        have hX0 : iterYDeriv l₀ (fun t ↦ fderiv ℝ (δ j) t (eX a)) (x, 0, u) = 0 :=
          flatOnSlice_tangentDeriv (v := eX a) rfl n (hδ_an j) (ih j) l₀ hl₀ x u hxu
        have hU0 : ∀ b : Fin q,
            iterYDeriv l₀ (fun t ↦ cCoeff a b t * fderiv ℝ (δ j) t (eU b)) (x, 0, u) = 0 :=
          fun b ↦ flatOnSlice_mul n (hc_an a b) (analyticOnNhd_dirDeriv (hδ_an j) (eU b))
            (flatOnSlice_tangentDeriv (v := eU b) rfl n (hδ_an j) (ih j)) l₀ hl₀ x u hxu
        simp [hX0, hU0]
  refine ⟨r₂', hr₂', hr₂'_rh, fun t ht ↦ ⟨(hr₂'_prop t ht).2.1, ?_⟩⟩
  exact fderiv_eq_zero_of_wirtingerDeriv_eq_zero fun j ↦
    eq_zero_on_ball_of_all_flatOnSlice (hδ_an j) (fun n ↦ hδ_flat n j) t ht

/-- Main theorem of `NoellPluriharmonic`: if a real-analytic function `uFn` near `0 ∈ ℂ^{p + q}`
has identically vanishing Levi form along a real-analytic generic CR graph `packCRGraph h`
(`h 0 = 0`, `fderiv ℝ h 0 = 0`), then there exists a local holomorphic function `F` near `0`
such that `uFn - Re F` and its full real differential vanish along `packCRGraph h` near `0`. -/
theorem exists_pluriharmonic_subtraction_on_cr_graph {p q : ℕ} {r_u r_h : ℝ}
    (hr_u : 0 < r_u) (hr_h : 0 < r_h)
    {uFn : (Fin (p + q) → ℂ) → ℝ}
    (hu_an : AnalyticOnNhd ℝ uFn (ball (0 : Fin (p + q) → ℂ) r_u))
    {h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ)}
    (hh_an : AnalyticOnNhd ℝ h
      (ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r_h))
    (hh0 : h 0 = 0) (hDh0 : fderiv ℝ h 0 = 0)
    (hlevi : ∀ t ∈ ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r_h,
      packCRGraph h t ∈ ball (0 : Fin (p + q) → ℂ) r_u ∧
      ∀ v w : Fin (p + q) → ℂ, TauCeti.leviForm uFn (packCRGraph h t) v w = 0) :
    ∃ (r₁ r₂ : ℝ) (F : (Fin (p + q) → ℂ) → ℂ),
      0 < r₁ ∧ 0 < r₂ ∧ r₁ ≤ r_u ∧ r₂ ≤ r_h ∧
      AnalyticOnNhd ℂ F (ball (0 : Fin (p + q) → ℂ) r₁) ∧
      ∀ t ∈ ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r₂,
        packCRGraph h t ∈ ball (0 : Fin (p + q) → ℂ) r₁ ∧
        uFn (packCRGraph h t) - (F (packCRGraph h t)).re = 0 ∧
        fderiv ℝ (fun z ↦ uFn z - (F z).re) (packCRGraph h t) = 0 := by
  obtain ⟨r₀, r_w, h_hol, hr₀, hr_w, hr₀_ru, _, hh_an0, hclosed0, hslice_hol⟩ :=
    exists_closed_holomorphic_wirtinger_form hr_u hr_h hu_an hh_an hh0 hDh0 hlevi
  obtain ⟨r₁, F, hr₁, hr₁_le, hF_an, hF0, hDF⟩ :=
    holomorphic_poincare_ball hr₀ hh_an0 hclosed0 (uFn 0 : ℂ)
  have hr₁_ru : r₁ ≤ r_u := hr₁_le.trans hr₀_ru
  have hslice_v : ∀ (x : Fin p → ℝ) (u : Fin q → ℝ),
      ((x, 0, u) : CRDom p q) ∈ ball (0 : CRDom p q) r_w →
      packCRGraph h (x, 0, u) ∈ ball (0 : Fin (p + q) → ℂ) r₁ →
      ∀ j, wirtingerDeriv (fun z ↦ uFn z - (F z).re) (packCRGraph h (x, 0, u)) j = 0 := by
    intro x u hxu hz_r1 j
    have hFre_d : DifferentiableAt ℝ (fun z ↦ (F z).re) (packCRGraph h (x, 0, u)) :=
      ((Complex.reCLM.analyticAt _).comp (hF_an _ hz_r1).restrictScalars).differentiableAt
    rw [wirtingerDeriv_sub (hu_an _ (ball_subset_ball hr₁_ru hz_r1)).differentiableAt hFre_d,
      wirtingerDeriv_re_holomorphic (hF_an _ hz_r1).differentiableAt,
      hDF _ hz_r1 j, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0),
      hslice_hol x u hxu j, sub_self]
  obtain ⟨r₂, hr₂, hr₂_rh, hvanish⟩ := wirtingerDeriv_vanish_on_cr_graph hr_h hr₁ hr_w hr₁_ru
    hu_an hh_an hh0 hDh0 hlevi hF_an hslice_v
  refine ⟨r₁, r₂, F, hr₁, hr₂, hr₁_ru, hr₂_rh, hF_an, fun t ht ↦
    ⟨(hvanish t ht).1, ?_, (hvanish t ht).2⟩⟩
  let vFn : (Fin (p + q) → ℂ) → ℝ := fun z ↦ uFn z - (F z).re
  have hv_an : AnalyticOnNhd ℝ vFn (ball (0 : Fin (p + q) → ℂ) r₁) := fun z hz ↦
    (hu_an z (ball_subset_ball hr₁_ru hz)).sub
      ((Complex.reCLM.analyticAt _).comp (hF_an z hz).restrictScalars)
  have hv0 : vFn (packCRGraph h 0) = 0 := by rw [packCRGraph_zero hh0]; simp [vFn, hF0]
  let γ : ℝ → ℝ := fun s ↦ vFn (packCRGraph h (s • t))
  have hγ_hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ 0 s := fun s hs ↦ by
    have hst : s • t ∈ ball (0 : CRDom p q) r₂ := by
      rw [mem_ball, dist_zero_right] at ht ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg t) hs.2).trans_lt ht
    have h1 : HasDerivAt (fun s' : ℝ ↦ s' • t) t s := by simpa using (hasDerivAt_id s).smul_const t
    have h2 := (analyticAt_packCRGraph (hh_an _ (ball_subset_ball hr₂_rh hst))).differentiableAt
    have hd := (hv_an _ (hvanish _ hst).1).differentiableAt.hasFDerivAt.comp_hasDerivAt s
      (h2.hasFDerivAt.comp_hasDerivAt s h1)
    rwa [(hvanish (s • t) hst).2, zero_apply] at hd
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope γ (fun _ ↦ 0) zero_lt_one
    (fun s hs ↦ (hγ_hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hγ_hd s (Ioo_subset_Icc_self hs))
  have hconst : γ 1 = γ 0 := by simp at hc; linarith
  simpa [γ, vFn, hv0] using hconst

end

end Complex
