/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight.MumfordMatrixMetric
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.LogChernIntersection
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.LogArithmeticChow
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mumford Good Hermitian Metrics and Chern--Weil Current Representation

Building on `MumfordMatrixMetric`, this module proves local $L^1$-integrability of Chern--Weil
densities, vanishing shrinking-tube boundary residues, Mumford's analytic Chern--Weil current
representation theorem (`goodMetric_chernWeil_represents_class`, Mumford 1977, Thm. 1.4) via
$L^1$ Bott--Chern transgression and Stokes, multi-branch top-intersection integral equalities,
Arakelov bridges to `LogArithmeticChow` and `LogChernIntersection`, closed Petersson and
non-commuting $2 \times 2$ unipotent cusp realizations, and analytic sharpness counterexamples.
-/

public section

namespace PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight.MumfordGoodMetric

open Filter MeasureTheory Matrix
open scoped Topology
open AlgebraicGeometry.Arakelov.ToroidalHeight.GoodHermitianBundle
open AlgebraicGeometry.Arakelov.ToroidalHeight.LogChernIntersection
open AlgebraicGeometry.Arakelov.ToroidalHeight.LogArithmeticChow
open PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight.MumfordMatrixMetric

section LocalHelpers
variable {r : ℕ}

private lemma mem_openPolydisk {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) : t ∈ openPolydisk r :=
  fun i _ ↦ ht.mem_Ioo_exp_neg_one i

private lemma upd_mem_openPolydisk {t : Fin r → ℝ} (ht : t ∈ openPolydisk r) (j : Fin r) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) : Function.update t j s ∈ openPolydisk r :=
  fun i _ ↦ by by_cases h : i = j <;> simp [h, hs, ht i (Set.mem_univ _)]

private lemma one_le_logInv_pt {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r) :
    1 ≤ logInv (t j) :=
  (Real.one_lt_exp_iff.mpr one_pos).le.trans (exp_one_le_logInv (ht j).1 (ht j).2)

private lemma logInv_pos_pt {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r) :
    0 < logInv (t j) := zero_lt_one.trans_le (one_le_logInv_pt ht j)

private lemma closed_sum {α κ : Type*} {P : (α → ℝ) → Prop} (h0 : P 0)
    (hadd : ∀ {f g}, P f → P g → P (f + g)) (s : Finset κ) (f : κ → α → ℝ)
    (hf : ∀ i ∈ s, P (f i)) : P (fun t ↦ ∑ i ∈ s, f i t) :=
  (show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i from funext fun _ ↦ (Finset.sum_apply ..).symm) ▸
    Finset.sum_induction f P (fun _ _ ↦ hadd) h0 hf

private lemma continuousOn_sum {α : Type*} [Fintype α] {s : Set ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ a, ContinuousOn (f a) s) : ContinuousOn (fun x ↦ ∑ a, f a x) s :=
  closed_sum (P := fun g ↦ ContinuousOn g s) continuousOn_const (fun h₁ h₂ ↦ h₁.add h₂)
    Finset.univ f fun a _ ↦ hf a

private lemma poincareBdd_add {f g : (Fin r → ℝ) → ℝ} (hf : IsPoincareUniformBounded r f)
    (hg : IsPoincareUniformBounded r g) : IsPoincareUniformBounded r (f + g) :=
  let ⟨C₁, h₁, b₁⟩ := hf; let ⟨C₂, h₂, b₂⟩ := hg
  ⟨C₁ + C₂, add_nonneg h₁ h₂, fun t ht ↦ (abs_add_le _ _).trans (add_le_add (b₁ t ht) (b₂ t ht))⟩

private lemma logPoly_congr {f g : (Fin r → ℝ) → ℝ} (h : ∀ t, IsPolydiskPoint r t → f t = g t)
    (hf : IsLogPolyBounded r f) : IsLogPolyBounded r g :=
  let ⟨N, C, hC, hb⟩ := hf; ⟨N, C, hC, fun t ht ↦ h t ht ▸ hb t ht⟩

private lemma logPoly_const (r : ℕ) (c : ℝ) : IsLogPolyBounded r (fun _ ↦ c) :=
  ⟨0, |c|, abs_nonneg c, fun _ _ ↦ by simp [logPolyEnvelope_apply]⟩

private lemma logPoly_add {f g : (Fin r → ℝ) → ℝ} (hf : IsLogPolyBounded r f)
    (hg : IsLogPolyBounded r g) : IsLogPolyBounded r (f + g) :=
  let ⟨N₁, C₁, h₁, b₁⟩ := hf; let ⟨N₂, C₂, h₂, b₂⟩ := hg
  ⟨max N₁ N₂, C₁ + C₂, add_nonneg h₁ h₂, fun t ht ↦ by
    have hmono : ∀ {K₁ K₂}, K₁ ≤ K₂ → logPolyEnvelope r K₁ t ≤ logPolyEnvelope r K₂ t :=
      fun hK ↦ by
        rw [logPolyEnvelope_apply, logPolyEnvelope_apply]
        exact Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (logInv_pos_pt ht j).le _)
          fun j _ ↦ pow_le_pow_right₀ (one_le_logInv_pt ht j) hK
    rw [Pi.add_apply]; linarith [abs_add_le (f t) (g t), b₁ t ht, b₂ t ht,
      mul_le_mul_of_nonneg_left (hmono (le_max_left N₁ N₂)) h₁,
      mul_le_mul_of_nonneg_left (hmono (le_max_right N₁ N₂)) h₂]⟩

private lemma inv_fin1_apply (x : ℝ) : (Matrix.of fun (_ _ : Fin 1) ↦ x)⁻¹ 0 0 = x⁻¹ := by
  rw [Matrix.inv_def, show (Matrix.of fun (_ _ : Fin 1) ↦ x).det = x by simp, Ring.inverse_eq_inv',
    Matrix.adjugate_fin_one]; simp

private lemma posDef_fin1 {x : ℝ} (hx : 0 < x) : (Matrix.of fun (_ _ : Fin 1) ↦ x).PosDef := by
  rw [show Matrix.of (fun (_ _ : Fin 1) ↦ x) = Matrix.diagonal fun _ ↦ x by
    ext a b; simp [Subsingleton.elim a b], Matrix.posDef_diagonal_iff]; exact fun _ ↦ hx

end LocalHelpers

/-! ### Section 3: Chern--Weil Forms, Unconditional Local $L^1$, and Zero Boundary Residues -/

section AnalyticChern
variable {r : ℕ} {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Total Chern--Weil characteristic polynomial $\det(I + X \cdot A) \in \mathbb{R}[X]$. -/
@[expose] noncomputable def chernPoly (A : Matrix ι ι ℝ) : Polynomial ℝ :=
  ((1 : Matrix ι ι (Polynomial ℝ)) + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det

/-- Degree-$k$ Chern--Weil invariant polynomial $c_k(A) = [X^k]\det(I + X \cdot A)$. -/
@[expose] noncomputable def chernFormCoeff (k : ℕ) (A : Matrix ι ι ℝ) : ℝ := (chernPoly A).coeff k

/-- First Chern--Weil form identity $c_1(A) = \mathrm{tr}(A)$. -/
@[simp] theorem chernFormCoeff_one_eq_trace (A : Matrix ι ι ℝ) : chernFormCoeff 1 A = A.trace := by
  have hjac := hasDerivAt_det_jacobi (fun u ↦ (1 : Matrix ι ι ℝ) + u • A) (fun _ ↦ A) 0 fun a b ↦ by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (A a b)).const_add ((1 : Matrix ι ι ℝ) a b)
  rw [show (fun u ↦ ((1 : Matrix ι ι ℝ) + u • A).det) = fun u ↦ (chernPoly A).eval u from
    funext fun u ↦ by
      rw [chernPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1; ext a b; by_cases h : a = b <;> simp [h] <;> ring] at hjac
  have h2 := hjac.deriv
  rw [(Polynomial.hasDerivAt (chernPoly A) 0).deriv, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative, zero_smul, add_zero, Matrix.adjugate_one, one_mul] at h2
  simpa [chernFormCoeff] using h2

/-- Poincaré radial area kernel $K_{\mathrm{Poin}}(s) = \frac{1}{s (\log(1/s))^2}$. -/
@[expose] noncomputable def poincareAreaKernel (s : ℝ) : ℝ := 1 / (s * (logInv s) ^ 2)

private lemma hasDerivAt_logInv_pt {s : ℝ} (hs : s ≠ 0) : HasDerivAt logInv (-s⁻¹) s :=
  (Real.hasDerivAt_log hs).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ show logInv u = -Real.log u from logInv_eq_neg_log u)

private lemma shrinkSeq_props {R : ℝ} (hR0 : 0 < R) :
    Tendsto (fun n : ℕ ↦ R / ((n : ℝ) + 2)) atTop (𝓝 0) ∧
      (∀ n : ℕ, 0 < R / ((n : ℝ) + 2)) ∧ (∀ n : ℕ, R / ((n : ℝ) + 2) ≤ R) :=
  ⟨by simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
   fun _ ↦ div_pos hR0 (by positivity),
   fun n ↦ div_le_self hR0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private lemma tendsto_integral_Ioc_shrink {R : ℝ} (hR0 : 0 < R) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 R) volume) :
    Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioc (R / ((n : ℝ) + 2)) R, f s) atTop
      (𝓝 (∫ s in Set.Ioc 0 R, f s)) := by
  rcases shrinkSeq_props hR0 with ⟨ha, hε_pos, _⟩
  exact ((aecover_Ioc_of_Ioc (μ := volume) ha (tendsto_const_nhds (x := R))
    ).integral_tendsto_of_countably_generated hf).congr fun n ↦ by
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (hε_pos n).le)]

/-- **Exact Local $L^1$-Integrability of the Poincaré Area Kernel** on $(0, R]$. -/
theorem integral_poincareAreaKernel_Ioc {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ polydiskCutoff) :
    IntegrableOn poincareAreaKernel (Set.Ioc 0 R) volume ∧
      ∫ s in Set.Ioc 0 R, poincareAreaKernel s = 1 / logInv R := by
  have hR_lt := hR1.trans_lt polydiskCutoff_lt_exp_neg_one
  have hcont : ∀ ε, 0 < ε → ε ≤ R → ContinuousOn poincareAreaKernel (Set.Icc ε R) :=
    fun ε hε _ ↦ continuousOn_const.div (continuousOn_id.mul
      (((ContinuousOn.log (continuousOn_id' (Set.Icc ε R)) fun s hs ↦
        (hε.trans_le hs.1).ne').neg.congr fun s _ ↦ logInv_eq_neg_log s).pow 2)) fun s hs ↦
      mul_ne_zero (hε.trans_le hs.1).ne'
        (pow_ne_zero 2 (logInv_pos_of_mem_Ioo ⟨hε.trans_le hs.1, hs.2.trans_lt hR_lt⟩).ne')
  have hftc : ∀ ε, 0 < ε → ε ≤ R →
      ∫ s in Set.Ioc ε R, poincareAreaKernel s = (logInv R)⁻¹ - (logInv ε)⁻¹ := fun ε hε hεR ↦ by
    rw [← intervalIntegral.integral_of_le hεR]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ (logInv u)⁻¹) (fun s hs ↦ by
      rw [Set.uIcc_of_le hεR] at hs; have hs0 := hε.trans_le hs.1
      have hl := (logInv_pos_of_mem_Ioo ⟨hs0, hs.2.trans_lt hR_lt⟩).ne'
      exact ((hasDerivAt_logInv_pt hs0.ne').inv hl).congr_deriv
        (by unfold poincareAreaKernel; field_simp [hs0.ne', hl]))
      ((hcont ε hε hεR).intervalIntegrable_of_Icc hεR)
  rcases shrinkSeq_props hR0 with ⟨ha, hε_pos, hε_le⟩
  have hint : IntegrableOn poincareAreaKernel (Set.Ioc 0 R) volume :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := (logInv R)⁻¹) (a := _) (l := atTop)
      (fun n ↦ ((hcont _ (hε_pos n) (hε_le n)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      ha (Filter.Eventually.of_forall fun n ↦ by
        rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ Real.norm_of_nonneg <| by
            have := logInv_pos_of_mem_Ioo ⟨(hε_pos n).trans hs.1, hs.2.trans_lt hR_lt⟩
            have := (hε_pos n).trans hs.1; unfold poincareAreaKernel; positivity,
          hftc _ (hε_pos n) (hε_le n)]
        linarith [inv_pos.mpr (logInv_pos_of_mem_Ioo ⟨hε_pos n, (hε_le n).trans_lt hR_lt⟩)])
  exact ⟨hint, by
    have ht2 := (tendsto_const_nhds (x := (logInv R)⁻¹)).sub (tendsto_inv_atTop_zero.comp
      (tendsto_logInv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha
        (Filter.Eventually.of_forall hε_pos))))
    simpa [one_div] using tendsto_nhds_unique
      ((tendsto_integral_Ioc_shrink hR0 hint).congr fun n ↦ hftc _ (hε_pos n) (hε_le n)) ht2⟩

/-- **Multi-Branch Polydisc Product $L^1$-Integrability** on $(0, R]^k$. -/
theorem integrableOn_polydiscPoincareProduct (k : ℕ) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R ≤ polydiskCutoff) :
    IntegrableOn (fun x : Fin k → ℝ ↦ ∏ i : Fin k, poincareAreaKernel (x i))
      (Set.univ.pi fun _ ↦ Set.Ioc 0 R) volume ∧
    ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioc 0 R), ∏ i : Fin k, poincareAreaKernel (x i) =
      (1 / logInv R) ^ k := by
  have h1 := integral_poincareAreaKernel_Ioc hR0 hR1
  have hpi : (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioc 0 R) =
      Measure.pi fun _ ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 R) :=
    Measure.restrict_pi_pi (fun _ : Fin k ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioc 0 R)
  exact ⟨by unfold IntegrableOn; rw [hpi]; exact Integrable.fintype_prod fun _ ↦ h1.1,
    by rw [hpi, integral_fintype_prod_eq_pow, Fintype.card_fin, h1.2]⟩

/-- Radial first Chern--Weil area density $2\pi s\,c_1(\Omega_j(h)(t[j \mapsto s]))$. -/
@[expose] noncomputable def chernBranchDensity (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) (s : ℝ) : ℝ :=
  2 * Real.pi * s * chernFormCoeff 1 (chernWeilCurvMatrix j h (Function.update t j s))

/-- Shrinking-tube boundary residue $\frac{1}{2}\varphi(\varepsilon)\varepsilon\,
\mathrm{tr}(\theta_j(h)(t[j \mapsto \varepsilon]))$. -/
@[expose] noncomputable def tubeBoundaryResidue (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) (φ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  (1 / 2) * φ ε * ε * (chernConnection j h (Function.update t j ε)).trace

private lemma continuousOn_upd_maps {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r)
    {R : ℝ} (hR1 : R ≤ polydiskCutoff) : ContinuousOn (Function.update t j) (Set.Ioc 0 R) ∧
      Set.MapsTo (Function.update t j) (Set.Ioc 0 R) (openPolydisk r) :=
  ⟨continuousOn_pi.mpr fun i ↦ by
      by_cases h : i = j
      · subst h; simpa using continuousOn_id' (Set.Ioc 0 R)
      · simpa [Function.update_of_ne h] using continuousOn_const,
   fun _ hs ↦ upd_mem_openPolydisk (mem_openPolydisk ht) j
     ⟨hs.1, (hs.2.trans hR1).trans_lt polydiskCutoff_lt_exp_neg_one⟩⟩

private lemma continuousOn_chernBranchDensity {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hpos : IsSlicePosDef r h) (hsm : IsMatrixRadialSmooth r h) {t : Fin r → ℝ}
    (ht : IsPolydiskPoint r t) (j : Fin r) {R : ℝ} (hR1 : R ≤ polydiskCutoff) :
    ContinuousOn (chernBranchDensity j h t) (Set.Ioc 0 R) := by
  have hu := continuousOn_upd_maps ht j hR1
  have htr : ContinuousOn (fun s ↦ (chernCurvature j h (Function.update t j s)).trace)
      (Set.Ioc 0 R) := continuousOn_sum fun a ↦
    (((contDiffOn_radialPartial 0 (contDiffOn_chernConnection hpos hsm j a a) j).continuousOn).add
      (((continuous_apply j).continuousOn.inv₀ fun x hx ↦ (hx j (Set.mem_univ _)).1.ne').mul
        (contDiffOn_chernConnection hpos hsm j a a).continuousOn)).comp hu.1 hu.2
  exact ((continuousOn_const (c := 2 * Real.pi).mul continuousOn_id).mul
    (continuousOn_const (c := -(1 / (4 * Real.pi))).mul htr)).congr fun s _ ↦ by
      simp [chernBranchDensity, chernWeilCurvMatrix_eq]

private lemma poincareConnTrace_bdd {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hh : IsMumfordGoodMetric r h) (j : Fin r) :
    IsPoincareUniformBounded r (fun x ↦ (poincareConnection j h x).trace) := by
  simpa [Matrix.trace, Matrix.diag] using closed_sum ⟨0, le_rfl, fun _ _ ↦ by simp⟩
    poincareBdd_add Finset.univ (fun a x ↦ poincareConnection j h x a a)
    (fun a _ ↦ hh.2.2.2.2.1 j a a)

private lemma tubeResidue_abs_le {h : (Fin r → ℝ) → Matrix ι ι ℝ} {t : Fin r → ℝ}
    (ht : IsPolydiskPoint r t) (j : Fin r) {R C M : ℝ} (hR1 : R ≤ polydiskCutoff)
    (hb : ∀ x, IsPolydiskPoint r x → |(poincareConnection j h x).trace| ≤ C)
    {φ : ℝ → ℝ} (hM : 0 ≤ M) (hφ : ∀ s ∈ Set.Ioc 0 R, |φ s| ≤ M) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 R) :
    |tubeBoundaryResidue j h t φ s| ≤ ((1 / 2) * M * C) * (logInv s)⁻¹ := by
  have ht' := ht.update j hs.1 (hs.2.trans hR1)
  have hlp : 0 < logInv s := by simpa [Function.update_self] using logInv_pos_pt ht' j
  rw [show tubeBoundaryResidue j h t φ s =
      (1 / 2) * φ s * (poincareConnection j h (Function.update t j s)).trace * (logInv s)⁻¹ by
    simp only [tubeBoundaryResidue, poincareConnection_eq, Matrix.trace_smul, smul_eq_mul,
      Function.update_self]; field_simp [hlp.ne'], abs_mul, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (inv_pos.mpr hlp)]
  have := mul_le_mul (hφ s hs) (hb _ ht') (abs_nonneg _) hM; nlinarith [inv_pos.mpr hlp]

/-- **Unconditional Poincaré Domination and Local $L^1$-Integrability of Chern--Weil Densities**. -/
theorem chernWeilBranch_bound_and_integrable {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hh : IsMumfordGoodMetric r h) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ polydiskCutoff) :
    (∃ C ≥ 0, ∀ s ∈ Set.Ioc 0 R, |chernBranchDensity j h t s| ≤ C * poincareAreaKernel s) ∧
      IntegrableOn (chernBranchDensity j h t) (Set.Ioc 0 R) volume := by
  rcases (show IsPoincareUniformBounded r (fun x ↦ (poincareMixedCurvature j j h x).trace) by
    simpa [Matrix.trace, Matrix.diag] using closed_sum ⟨0, le_rfl, fun _ _ ↦ by simp⟩
      poincareBdd_add Finset.univ (fun a x ↦ poincareMixedCurvature j j h x a a)
      fun a _ ↦ hh.2.2.2.2.2 j j a a) with ⟨C, hC, hbnd⟩
  have hdom : ∀ s ∈ Set.Ioc 0 R, |chernBranchDensity j h t s| ≤ (C / 2) * poincareAreaKernel s := by
    intro s hs; have ht' := ht.update j hs.1 (hs.2.trans hR1)
    have hlp : 0 < logInv s := by simpa [Function.update_self] using logInv_pos_pt ht' j
    have hpk : 0 < poincareAreaKernel s := one_div_pos.mpr (mul_pos hs.1 (pow_pos hlp 2))
    rw [show chernBranchDensity j h t s =
        -(1 / 2) * (poincareMixedCurvature j j h (Function.update t j s)).trace *
          poincareAreaKernel s by
      simp only [chernBranchDensity, chernFormCoeff_one_eq_trace, chernWeilCurvMatrix_eq,
        poincareMixedCurvature_eq, mixedChernCurvature_self, Matrix.trace_smul, smul_eq_mul,
        Function.update_self, poincareAreaKernel]
      field_simp [hs.1.ne', hlp.ne', Real.pi_ne_zero]; ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hpk]
    have htr := hbnd _ ht'; dsimp only at htr; nlinarith
  exact ⟨⟨C / 2, by positivity, hdom⟩,
    ((integral_poincareAreaKernel_Ioc hR0 hR1).1.const_mul (C / 2)).mono'
      ((continuousOn_chernBranchDensity hh.1 hh.2.1 ht j hR1).aestronglyMeasurable
        measurableSet_Ioc) (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                               simpa [Real.norm_eq_abs] using hdom s hs)⟩

/-- **Zero Shrinking-Tube Boundary Residue Theorem** (Mumford 1977, Prop. 1.1). -/
theorem tendsto_tubeBoundaryResidue_zero {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hh : IsMumfordGoodMetric r h) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r)
    {φ : ℝ → ℝ} {R M : ℝ} (hR0 : 0 < R) (hR1 : R ≤ polydiskCutoff) (hM : 0 ≤ M)
    (hφ : ∀ s ∈ Set.Ioc 0 R, |φ s| ≤ M) :
    Tendsto (tubeBoundaryResidue j h t φ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rcases poincareConnTrace_bdd hh j with ⟨C, _, hbnd⟩
  have hlim : Tendsto (fun s : ℝ ↦ ((1 / 2) * M * C) * (logInv s)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_logInv_nhdsGT_zero).const_mul ((1 / 2) * M * C)
  have habs : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |tubeBoundaryResidue j h t φ s| ≤ ((1 / 2) * M * C) * (logInv s)⁻¹ := by
    filter_upwards [Ioc_mem_nhdsGT hR0] with s hs
    exact tubeResidue_abs_le ht j hR1 hbnd hM hφ hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim
    (habs.mono fun _ ↦ neg_le_of_abs_le) (habs.mono fun _ ↦ le_of_abs_le)

/-- **Exact Stokes Integration-by-Parts Identity on $[\varepsilon, R]$**. -/
theorem stokes_annulus_chernTrace_pairing {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hpos : IsSlicePosDef r h) (hsm : IsMatrixRadialSmooth r h) {t : Fin r → ℝ}
    (ht : IsPolydiskPoint r t) (j : Fin r) {ε R : ℝ} (hε0 : 0 < ε) (hεR : ε ≤ R)
    (hR1 : R ≤ polydiskCutoff) {φ φ' : ℝ → ℝ} (hφ : ∀ s ∈ Set.Icc ε R, HasDerivAt φ (φ' s) s)
    (hint₁ : IntervalIntegrable (fun s ↦ φ s * chernBranchDensity j h t s) volume ε R)
    (hint₂ : IntervalIntegrable (fun s ↦ (1 / 2) * φ' s * s *
      (chernConnection j h (Function.update t j s)).trace) volume ε R) :
    ∫ s in ε..R, φ s * chernBranchDensity j h t s =
      tubeBoundaryResidue j h t φ ε - tubeBoundaryResidue j h t φ R +
        ∫ s in ε..R, (1 / 2) * φ' s * s * (chernConnection j h (Function.update t j s)).trace := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u ↦ -tubeBoundaryResidue j h t φ u) (fun s hs ↦ by
      rw [Set.uIcc_of_le hεR] at hs
      have ht' := mem_openPolydisk (ht.update j (hε0.trans_le hs.1) (hs.2.trans hR1))
      have hstr : HasDerivAt (fun u ↦ u * (chernConnection j h (Function.update t j u)).trace)
          (s * (chernCurvature j h (Function.update t j s)).trace) s := by
        simpa [Matrix.trace, Matrix.diag, Finset.mul_sum] using
          HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦ by
            have hd := hasDerivAt_mul_chernConnection hpos hsm ht' j a a
            simp only [Function.update_self, Function.update_idem] at hd; exact hd
      rw [show (fun u ↦ -tubeBoundaryResidue j h t φ u) =
          fun u ↦ -(1 / 2 : ℝ) * φ u * (u * (chernConnection j h (Function.update t j u)).trace)
        from funext fun u ↦ by unfold tubeBoundaryResidue; ring]
      refine (((hφ s hs).const_mul (-(1 / 2 : ℝ))).fun_mul hstr).congr_deriv ?_
      simp only [chernBranchDensity, chernFormCoeff_one_eq_trace, chernWeilCurvMatrix_eq,
        Matrix.trace_smul, smul_eq_mul]; field_simp [Real.pi_ne_zero]; ring) (hint₁.sub hint₂)
  rw [intervalIntegral.integral_sub hint₁ hint₂] at hftc; linarith

/-! ### Section 4: Analytic Mumford Theorem 1.4 Current Representation & Arakelov Bridges -/

/-- Distributional Chern--Weil current pairing $\int_{(0, R]} \varphi(s)\,\rho_{j,h,t}(s)\,ds$. -/
@[expose] noncomputable def chernCurrentPairing (j : Fin r) (h : (Fin r → ℝ) → Matrix ι ι ℝ)
    (t : Fin r → ℝ) (R : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 R, φ s * chernBranchDensity j h t s

/-- Analytic Bott--Chern radial transgression $\frac{1}{2} s\,(\mathrm{tr}(\theta_j(h_1)) -
\mathrm{tr}(\theta_j(h_2)))$. -/
@[expose] noncomputable def bottChernTransgression (j : Fin r) (h₁ : (Fin r → ℝ) → Matrix ι₁ ι₁ ℝ)
    (h₂ : (Fin r → ℝ) → Matrix ι₂ ι₂ ℝ) (t : Fin r → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * s * ((chernConnection j h₁ (Function.update t j s)).trace -
    (chernConnection j h₂ (Function.update t j s)).trace)

/-- Distributional Bott--Chern pairing $\int_{(0, R]} \varphi'(s)\,\eta_j(h_1,h_2)(s)\,ds$. -/
@[expose] noncomputable def transgressionPairing (j : Fin r) (h₁ : (Fin r → ℝ) → Matrix ι₁ ι₁ ℝ)
    (h₂ : (Fin r → ℝ) → Matrix ι₂ ι₂ ℝ) (t : Fin r → ℝ) (R : ℝ) (φ' : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 R, φ' s * bottChernTransgression j h₁ h₂ t s

/-- **Analytic Current Stokes Theorem for a Mumford Good Metric**: derives $L^1$ integrability, zero
shrinking-tube residue, and distributional Stokes directly from `IsMumfordGoodMetric r h`. -/
theorem goodMetric_chernCurrent_stokes {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hh : IsMumfordGoodMetric r h) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ polydiskCutoff) {φ φ' : ℝ → ℝ}
    (hφc : ContinuousOn φ (Set.Icc 0 R)) (hφ'c : ContinuousOn φ' (Set.Icc 0 R))
    (hφd : ∀ s ∈ Set.Ioc 0 R, HasDerivAt φ (φ' s) s) :
    IntegrableOn (fun s ↦ φ s * chernBranchDensity j h t s) (Set.Ioc 0 R) volume ∧
    IntegrableOn (fun s ↦ (1 / 2) * φ' s * s *
      (chernConnection j h (Function.update t j s)).trace) (Set.Ioc 0 R) volume ∧
    Tendsto (tubeBoundaryResidue j h t φ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    chernCurrentPairing j h t R φ = -tubeBoundaryResidue j h t φ R +
      ∫ s in Set.Ioc 0 R, (1 / 2) * φ' s * s *
        (chernConnection j h (Function.update t j s)).trace := by
  have hbdd : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc 0 R) →
      ∃ M ≥ 0, ∀ s ∈ Set.Ioc 0 R, |g s| ≤ M := fun hg ↦
    let ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    ⟨max M 0, le_max_right _ _, fun s hs ↦
      le_trans (by simpa [Real.norm_eq_abs] using hM s ⟨hs.1.le, hs.2⟩) (le_max_left _ _)⟩
  rcases hbdd hφc with ⟨M, hM, hφM⟩; rcases hbdd hφ'c with ⟨M', hM', hφ'M⟩
  have hint_c : IntegrableOn (fun s ↦ φ s * chernBranchDensity j h t s) (Set.Ioc 0 R) volume :=
    ((chernWeilBranch_bound_and_integrable hh ht j hR0 hR1).2.norm.const_mul M).mono'
      (((hφc.mono Set.Ioc_subset_Icc_self).mul (continuousOn_chernBranchDensity hh.1 hh.2.1 ht j
        hR1)).aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          simpa [Real.norm_eq_abs, abs_mul] using
            mul_le_mul_of_nonneg_right (hφM s hs) (abs_nonneg _))
  rcases poincareConnTrace_bdd hh j with ⟨C, hC, hbnd⟩; have hu := continuousOn_upd_maps ht j hR1
  have hint_t : IntegrableOn (fun s ↦ (1 / 2) * φ' s * s *
      (chernConnection j h (Function.update t j s)).trace) (Set.Ioc 0 R) volume :=
    (integrableOn_const (C := (1 / 2) * M' * C) (hs := measure_Ioc_lt_top.ne)).mono'
      ((((continuousOn_const (c := (1 / 2 : ℝ)).mul (hφ'c.mono Set.Ioc_subset_Icc_self)).mul
        continuousOn_id).mul (continuousOn_sum fun a ↦
          (contDiffOn_chernConnection hh.1 hh.2.1 j a a).continuousOn.comp hu.1 hu.2)
          ).aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hlp : 1 ≤ logInv s := by
            simpa [Function.update_self] using
              one_le_logInv_pt (ht.update j hs.1 (hs.2.trans hR1)) j
          rw [Real.norm_eq_abs]
          exact (tubeResidue_abs_le ht j hR1 hbnd hM' hφ'M hs).trans
            (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hlp)))
  have hres := tendsto_tubeBoundaryResidue_zero hh ht j hR0 hR1 hM hφM
  rcases shrinkSeq_props hR0 with ⟨ha, hε_pos, hε_le⟩
  refine ⟨hint_c, hint_t, hres, ?_⟩
  have htR := ((hres.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha
    (Filter.Eventually.of_forall hε_pos))).sub
    (tendsto_const_nhds (x := tubeBoundaryResidue j h t φ R))).add
    (tendsto_integral_Ioc_shrink hR0 hint_t)
  simpa [chernCurrentPairing] using tendsto_nhds_unique
    ((tendsto_integral_Ioc_shrink hR0 hint_c).congr fun n ↦ by
      have hst := stokes_annulus_chernTrace_pairing hh.1 hh.2.1 ht j (hε_pos n) (hε_le n) hR1
        (fun s hs ↦ hφd s ⟨(hε_pos n).trans_le hs.1, hs.2⟩)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_le n)).mpr
          (hint_c.mono_set (Set.Ioc_subset_Ioc_left (hε_pos n).le)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_le n)).mpr
          (hint_t.mono_set (Set.Ioc_subset_Ioc_left (hε_pos n).le)))
      rwa [intervalIntegral.integral_of_le (hε_le n),
        intervalIntegral.integral_of_le (hε_le n)] at hst) htR

/-- **Closedness & Zero-Residue Disc Integral for Mumford Good Metrics**. -/
theorem goodMetric_chernTrace_integral_eq_boundary {h : (Fin r → ℝ) → Matrix ι ι ℝ}
    (hh : IsMumfordGoodMetric r h) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ polydiskCutoff) :
    ∫ s in Set.Ioc 0 R, chernBranchDensity j h t s =
      -(1 / 2) * R * (chernConnection j h (Function.update t j R)).trace := by
  simpa [chernCurrentPairing, tubeBoundaryResidue] using (goodMetric_chernCurrent_stokes hh ht j
    hR0 hR1 (φ := fun _ ↦ 1) (φ' := fun _ ↦ 0) continuousOn_const continuousOn_const
    fun s _ ↦ hasDerivAt_const s 1).2.2.2

/-- **Mumford's Chern--Weil Current Representation Theorem** (Mumford 1977, Thm. 1.4): any two
Mumford good metrics `h` and `h_can` have zero boundary residues, their currents differ by the
distributional derivative of the $L^1$ Bott--Chern transgression on compactly supported $C^1$ test
functions (`φ R = 0`), and matching collar traces at `R` yields equal global integrals. -/
theorem goodMetric_chernWeil_represents_class {h : (Fin r → ℝ) → Matrix ι₁ ι₁ ℝ}
    {h_can : (Fin r → ℝ) → Matrix ι₂ ι₂ ℝ} (hh : IsMumfordGoodMetric r h)
    (hh_can : IsMumfordGoodMetric r h_can) {t : Fin r → ℝ} (ht : IsPolydiskPoint r t) (j : Fin r)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ polydiskCutoff) :
    (∀ (φ φ' : ℝ → ℝ), ContinuousOn φ (Set.Icc 0 R) → ContinuousOn φ' (Set.Icc 0 R) →
      (∀ s ∈ Set.Ioc 0 R, HasDerivAt φ (φ' s) s) → φ R = 0 →
        Tendsto (tubeBoundaryResidue j h t φ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (tubeBoundaryResidue j h_can t φ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        IntegrableOn (fun s ↦ φ' s * bottChernTransgression j h h_can t s) (Set.Ioc 0 R) volume ∧
        chernCurrentPairing j h t R φ - chernCurrentPairing j h_can t R φ =
          transgressionPairing j h h_can t R φ') ∧
    ((chernConnection j h (Function.update t j R)).trace =
        (chernConnection j h_can (Function.update t j R)).trace →
      ∫ s in Set.Ioc 0 R, chernBranchDensity j h t s =
        ∫ s in Set.Ioc 0 R, chernBranchDensity j h_can t s) := by
  refine ⟨fun φ φ' hφc hφ'c hφd hφR ↦ ?_, fun hcol ↦ by
    rw [goodMetric_chernTrace_integral_eq_boundary hh ht j hR0 hR1,
      goodMetric_chernTrace_integral_eq_boundary hh_can ht j hR0 hR1, hcol]⟩
  rcases goodMetric_chernCurrent_stokes hh ht j hR0 hR1 hφc hφ'c hφd with ⟨_, ht1, hr1, heq1⟩
  rcases goodMetric_chernCurrent_stokes hh_can ht j hR0 hR1 hφc hφ'c hφd with ⟨_, ht2, hr2, heq2⟩
  have hfun : (fun s ↦ φ' s * bottChernTransgression j h h_can t s) =
      fun s ↦ (1 / 2) * φ' s * s * (chernConnection j h (Function.update t j s)).trace -
        (1 / 2) * φ' s * s * (chernConnection j h_can (Function.update t j s)).trace :=
    funext fun s ↦ by unfold bottChernTransgression; ring
  exact ⟨hr1, hr2, hfun ▸ ht1.sub ht2, by
    rw [heq1, heq2, transgressionPairing, hfun, integral_sub ht1 ht2]
    simp [tubeBoundaryResidue, hφR]⟩

/-- **Multi-Branch Polydisc Top-Intersection & Characteristic Polynomial Integral Equality**. -/
theorem goodMetric_chernPoly_topIntegral_eq {m : ℕ} (h h_can : Fin m → (Fin r → ℝ) → Matrix ι ι ℝ)
    (hh : ∀ i : Fin m, IsMumfordGoodMetric r (h i))
    (hh_can : ∀ i : Fin m, IsMumfordGoodMetric r (h_can i)) {t : Fin r → ℝ}
    (ht : IsPolydiskPoint r t) (j : Fin m → Fin r) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ polydiskCutoff)
    (hcol : ∀ i : Fin m, (chernConnection (j i) (h i) (Function.update t (j i) R)).trace =
      (chernConnection (j i) (h_can i) (Function.update t (j i) R)).trace) :
    IntegrableOn (fun x : Fin m → ℝ ↦ ∏ i : Fin m, chernBranchDensity (j i) (h i) t (x i))
      (Set.univ.pi fun _ ↦ Set.Ioc 0 R) volume ∧
    (∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioc 0 R),
      ∏ i : Fin m, chernBranchDensity (j i) (h i) t (x i)) =
      (∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioc 0 R),
        ∏ i : Fin m, chernBranchDensity (j i) (h_can i) t (x i)) ∧
    (∀ P : MvPolynomial (Fin m) ℝ,
      MvPolynomial.aeval (fun i ↦ ∫ s in Set.Ioc 0 R, chernBranchDensity (j i) (h i) t s) P =
      MvPolynomial.aeval
        (fun i ↦ ∫ s in Set.Ioc 0 R, chernBranchDensity (j i) (h_can i) t s) P) := by
  have heq_i : ∀ i : Fin m, ∫ s in Set.Ioc 0 R, chernBranchDensity (j i) (h i) t s =
      ∫ s in Set.Ioc 0 R, chernBranchDensity (j i) (h_can i) t s := fun i ↦
    (goodMetric_chernWeil_represents_class (hh i) (hh_can i) ht (j i) hR0 hR1).2 (hcol i)
  have hpi : (volume : Measure (Fin m → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioc 0 R) =
      Measure.pi fun _ ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 R) :=
    Measure.restrict_pi_pi (fun _ : Fin m ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioc 0 R)
  exact ⟨by unfold IntegrableOn; rw [hpi]; exact Integrable.fintype_prod fun i ↦
        (chernWeilBranch_bound_and_integrable (hh i) ht (j i) hR0 hR1).2,
    by rw [hpi, integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]
       exact Finset.prod_congr rfl fun i _ ↦ heq_i i,
    fun P ↦ by simp_rw [heq_i]⟩

end AnalyticChern

/-- **Bridge to `LogArithmeticChow`**: cohomologous logarithmic Chern forms yield equal
`openComplexVol` in every arithmetic dimension $n$. -/
theorem openComplexVol_eq_of_cohomologous_chernForm {R Ω : Type*} [CommRing R] [Algebra ℝ R]
    [CommRing Ω] [Algebra ℝ Ω] (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ) (exactIdeal : Ideal Ω)
    (hstokes : ∀ ω ∈ exactIdeal, openInt ω = 0) {L L_can : R}
    (hcoh : chernLog L - chernLog L_can ∈ exactIdeal) (n : ℕ) :
    openComplexVol chernLog openInt n L = openComplexVol chernLog openInt n L_can := by
  cases n with | zero => rfl | succ d =>
    simp only [openComplexVol_succ]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hstokes _ (Ideal.Quotient.eq.mp (by
      rw [map_pow, map_pow, Ideal.Quotient.eq.mpr hcoh])))

/-- **Bridge to `LogChernIntersection`**: cohomologous good-metric Chern classes shift
`toroidalSelfHeight` by the canonical extension's geometric degree. -/
theorem toroidalSelfHeight_metricTwist_eq_canDeg {R : Type*} [CommRing R] [Algebra ℝ R]
    (C : LogChernPairingRing R) (exactIdeal : Ideal R) (hstokes : ∀ y ∈ exactIdeal, C.geomDeg y = 0)
    (d : ℕ) (Z x x_can : R) (c : ℝ) (hcoh : x - x_can ∈ exactIdeal) :
    toroidalSelfHeight d C.arithDeg Z (x + C.constClass c) - toroidalSelfHeight d C.arithDeg Z x =
      ((d + 1 : ℝ) * c / 2) * C.geomDeg (Z * x_can ^ d) := by
  have hdeg : C.geomDeg (Z * x ^ d) = C.geomDeg (Z * x_can ^ d) := sub_eq_zero.mp (by
    rw [← map_sub]; exact hstokes _ (Ideal.Quotient.eq.mp (by
      rw [map_mul, map_mul, map_pow, map_pow, Ideal.Quotient.eq.mpr hcoh])))
  rw [toroidalSelfHeight_metricTwist C d Z x c, hdeg]; ring

/-! ### Section 5: Concrete Closed Analytic Realizations and Sharpness Counterexamples -/

/-- Rank-$1$ Petersson modular cusp metric $h_{\mathrm{Pet}, k}(t) = [(2\log(1/t_0))^k]$. -/
@[expose] noncomputable def peterssonMatrixMetric (k : ℕ) (t : Fin 1 → ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 * logInv (t 0)) ^ k

private lemma rank1_conn_curv (h : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) {f f' θ : ℝ → ℝ}
    {θ' : ℝ} {t : Fin 1 → ℝ} (ht : t ∈ openPolydisk 1)
    (hh : ∀ x, h x = Matrix.of fun _ _ ↦ f (x 0))
    (hf' : ∀ s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), HasDerivAt f (f' s) s)
    (hθ : ∀ s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), (f s)⁻¹ * f' s = θ s)
    (hθ' : HasDerivAt θ θ' (t 0)) :
    chernConnection 0 h t 0 0 = θ (t 0) ∧ chernCurvature 0 h t 0 0 = θ' + (t 0)⁻¹ * θ (t 0) := by
  have hcc := mixedChernCurvature_of_conn_eq h (fun x ↦ Matrix.of fun _ _ ↦ θ (x 0)) 0 0 ht
    fun x hx ↦ by
      ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0, chernConnection_eq,
        Matrix.mul_apply, Fin.sum_univ_one, hh x, inv_fin1_apply, matRadialPartial_apply,
        show (fun u ↦ h (Function.update x 0 u) 0 0) = f from funext fun _ ↦ by simp [hh],
        (hf' (x 0) (hx 0 (Set.mem_univ _))).deriv, hθ (x 0) (hx 0 (Set.mem_univ _))]; simp
  exact ⟨congrFun (congrFun hcc.1 0) 0, by
    simpa [mixedChernCurvature_self, matRadialPartial_apply, hθ'.deriv] using
      congrFun (congrFun hcc.2 0) 0⟩

private lemma isMumfordGoodMetric_rank1 (h : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) {f : ℝ → ℝ}
    (hh : ∀ x, h x = Matrix.of fun _ _ ↦ f (x 0))
    (hpos : ∀ s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), 0 < f s)
    (hsm : ContDiffOn ℝ 2 (fun t : Fin 1 → ℝ ↦ f (t 0)) (openPolydisk 1))
    (hbd : IsLogPolyBounded 1 (fun t ↦ f (t 0))) (hinv : IsLogPolyBounded 1 (fun t ↦ (f (t 0))⁻¹))
    (hconn : IsPoincareUniformBounded 1 (fun t ↦ poincareConnection 0 h t 0 0))
    (hcurv : IsPoincareUniformBounded 1 (fun t ↦ poincareMixedCurvature 0 0 h t 0 0)) :
    IsMumfordGoodMetric 1 h :=
  ⟨fun t ht ↦ hh t ▸ posDef_fin1 (hpos _ (ht 0 (Set.mem_univ _))),
    fun a b ↦ hsm.congr fun t _ ↦ by simp [hh],
    fun a b ↦ logPoly_congr (fun t _ ↦ by simp [hh]) hbd,
    fun a b ↦ logPoly_congr (fun t _ ↦ by
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, hh, inv_fin1_apply]) hinv,
    fun j a b ↦ by rwa [Subsingleton.elim j 0, Subsingleton.elim a 0, Subsingleton.elim b 0],
    fun j l a b ↦ by
      rwa [Subsingleton.elim j 0, Subsingleton.elim l 0, Subsingleton.elim a 0,
        Subsingleton.elim b 0]⟩

private lemma petersson_deriv (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    HasDerivAt (fun u ↦ (2 * logInv u) ^ k) (-(k : ℝ) * (2 * logInv s) ^ k / (s * logInv s)) s :=
  ((hasDerivAt_pow k _).comp s ((hasDerivAt_logInv_pt hs.1.ne').const_mul 2)).congr_deriv <| by
    cases k with | zero => simp | succ m =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      field_simp [hs.1.ne', (logInv_pos_of_mem_Ioo hs).ne']

/-- Exact connection and curvature formulas for `peterssonMatrixMetric k`. -/
theorem peterssonMatrixMetric_conn_curv (k : ℕ) {t : Fin 1 → ℝ} (ht : t ∈ openPolydisk 1) :
    chernConnection 0 (peterssonMatrixMetric k) t 0 0 = -(k : ℝ) / (t 0 * logInv (t 0)) ∧
      chernCurvature 0 (peterssonMatrixMetric k) t 0 0 =
        -(k : ℝ) / ((t 0) ^ 2 * (logInv (t 0)) ^ 2) := by
  have ht0 := ht 0 (Set.mem_univ _); have hlp := (logInv_pos_of_mem_Ioo ht0).ne'
  have hrc := rank1_conn_curv (peterssonMatrixMetric k) ht (fun _ ↦ rfl)
    (fun _ hs ↦ petersson_deriv k hs)
    (fun s hs ↦ by field_simp [(pow_pos (mul_pos two_pos (logInv_pos_of_mem_Ioo hs)) k).ne',
      hs.1.ne', (logInv_pos_of_mem_Ioo hs).ne']) ((hasDerivAt_const (t 0) (-(k : ℝ))).fun_div
      ((hasDerivAt_id' (t 0)).fun_mul (hasDerivAt_logInv_pt ht0.1.ne')) (mul_ne_zero ht0.1.ne' hlp))
  exact ⟨hrc.1, by rw [hrc.2]; field_simp [ht0.1.ne', hlp]; ring⟩

/-- Every weight-$k$ Petersson modular cusp metric ($k \in \mathbb{N}$) is Mumford good. -/
theorem isMumfordGoodMetric_peterssonMatrixMetric (k : ℕ) :
    IsMumfordGoodMetric 1 (peterssonMatrixMetric k) :=
  isMumfordGoodMetric_rank1 (peterssonMatrixMetric k) (fun _ ↦ rfl)
    (fun _ hs ↦ pow_pos (mul_pos two_pos (logInv_pos_of_mem_Ioo hs)) k)
    (((contDiffOn_const (c := (2 : ℝ))).mul ((((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0
      ).contDiffOn.log fun t ht ↦ (ht 0 (Set.mem_univ _)).1.ne').neg).congr
        fun t _ ↦ logInv_eq_neg_log (t 0))).pow k)
    ⟨k, (2 : ℝ) ^ k, by positivity, fun t ht ↦ by
      simp [logPolyEnvelope_apply, mul_pow, abs_of_pos (logInv_pos_pt ht 0)]⟩
    ⟨0, 1, zero_le_one, fun t ht ↦ by
      rw [abs_of_pos (inv_pos.mpr (pow_pos (mul_pos two_pos (logInv_pos_pt ht 0)) k))]
      simpa [logPolyEnvelope_apply] using inv_le_one_of_one_le₀
        (one_le_pow₀ (by linarith [one_le_logInv_pt ht 0]))⟩
    ⟨k, Nat.cast_nonneg k, fun t ht ↦ by
      simp [poincareConnection_eq, (peterssonMatrixMetric_conn_curv k (mem_openPolydisk ht)).1,
        mul_div_cancel₀ _ (mul_ne_zero (ht 0).1.ne' (logInv_pos_pt ht 0).ne')]⟩
    ⟨k, Nat.cast_nonneg k, fun t ht ↦ by
      simp only [poincareMixedCurvature_eq, mixedChernCurvature_self, Matrix.smul_apply,
        smul_eq_mul, (peterssonMatrixMetric_conn_curv k (mem_openPolydisk ht)).2]
      rw [show t 0 * logInv (t 0) * (t 0 * logInv (t 0)) * (-(k : ℝ) / ((t 0) ^ 2 *
        (logInv (t 0)) ^ 2)) = -(k : ℝ) by field_simp [(ht 0).1.ne', (logInv_pos_pt ht 0).ne']]
      simp⟩

private lemma logInv_polydiskCutoff : logInv polydiskCutoff = Real.exp 1 := by
  rw [logInv_eq_neg_log, show Real.log polydiskCutoff = -Real.exp 1 from Real.log_exp _, neg_neg]

/-- Exact Lebesgue Chern integral for weight-$k$ Petersson metrics on $(0, e^{-e}]$. -/
theorem integral_chernWeil_peterssonMatrixMetric (k : ℕ) :
    IntegrableOn (chernBranchDensity 0 (peterssonMatrixMetric k) (basePolydiskPoint 1))
      (Set.Ioc 0 polydiskCutoff) volume ∧
    ∫ s in Set.Ioc 0 polydiskCutoff, chernBranchDensity 0 (peterssonMatrixMetric k)
      (basePolydiskPoint 1) s = (k : ℝ) / (2 * Real.exp 1) := by
  have hg := isMumfordGoodMetric_peterssonMatrixMetric k
  have ht0 := isPolydiskPoint_basePolydiskPoint 1
  exact ⟨(chernWeilBranch_bound_and_integrable hg ht0 0 polydiskCutoff_pos le_rfl).2, by
    rw [goodMetric_chernTrace_integral_eq_boundary hg ht0 0 polydiskCutoff_pos le_rfl,
      Matrix.trace_fin_one, (peterssonMatrixMetric_conn_curv k (mem_openPolydisk
        (ht0.update 0 polydiskCutoff_pos le_rfl))).1, Function.update_self, logInv_polydiskCutoff]
    field_simp [polydiskCutoff_pos.ne', (Real.exp_pos 1).ne']⟩

/-- **Closed Realization 1 (Modular Cusp Bundle, All 5 Closures & Exact Chern Integrals)**. -/
theorem modularCuspBundle_chernIntegral_and_closures :
    let p := peterssonMatrixMetric; let t₀ := basePolydiskPoint 1; let R := polydiskCutoff
    let hSum := directSumMetric (p 2) (p 12)
    IsMumfordGoodMetric 1 (p 2) ∧ IntegrableOn (chernBranchDensity 0 (p 2) t₀) (Set.Ioc 0 R) volume
    ∧ (∫ s in Set.Ioc 0 R, chernBranchDensity 0 (p 2) t₀ s) = 1 / Real.exp 1 ∧
    Tendsto (tubeBoundaryResidue 0 (p 2) t₀ (fun _ ↦ 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    IsMumfordGoodMetric 1 hSum ∧ IsMumfordGoodMetric 1 (detMetric hSum) ∧
    IsMumfordGoodMetric 1 (dualMetric (p 2)) ∧ IsMumfordGoodMetric 1 (tensorProductMetric (p 2)
      (p 12)) ∧ IsMumfordGoodMetric 1 (pullbackMetric ![2] (p 2)) ∧
    (∫ s in Set.Ioc 0 R, chernBranchDensity 0 hSum t₀ s) = 7 / Real.exp 1 := by
  intro p t₀ R hSum; have hg2 := isMumfordGoodMetric_peterssonMatrixMetric 2
  have hg12 := isMumfordGoodMetric_peterssonMatrixMetric 12
  have h2 := integral_chernWeil_peterssonMatrixMetric 2
  have ht0 := isPolydiskPoint_basePolydiskPoint 1
  have htR := mem_openPolydisk (ht0.update 0 polydiskCutoff_pos le_rfl)
  exact ⟨hg2, h2.1, by dsimp only [p, t₀, R]; rw [h2.2]; push_cast; ring,
    tendsto_tubeBoundaryResidue_zero hg2 ht0 0 polydiskCutoff_pos le_rfl zero_le_one
      fun _ _ ↦ by norm_num,
    hg2.directSum hg12, (hg2.directSum hg12).det, hg2.dual, hg2.tensorProduct hg12,
    hg2.pullback ![2] (fun i ↦ by fin_cases i; norm_num), by
      rw [goodMetric_chernTrace_integral_eq_boundary (hg2.directSum hg12) ht0 0 polydiskCutoff_pos
        le_rfl, (chernConnCurv_directSumMetric hg2.1 hg12.1 htR 0 0).1]
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fin.sum_univ_one,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
        (peterssonMatrixMetric_conn_curv 2 htR).1, (peterssonMatrixMetric_conn_curv 12 htR).1,
        Function.update_self, logInv_polydiskCutoff]
      push_cast; field_simp [polydiskCutoff_pos.ne', (Real.exp_pos 1).ne']; ring⟩

/-- Non-diagonal, non-commuting rank-$2$ unipotent cusp metric $h_{\mathrm{uni}}(t)$. -/
@[expose] noncomputable def unipotentCuspMetric (t : Fin 1 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p := (2 * logInv (t 0)) ^ 2; Matrix.of ![![p, p], ![p, p + 1]]

/-- Smooth Gaussian canonical-extension rank-$1$ metric
$h_{\mathrm{can}}(t) = [\exp(-t_0^2 / (R^2 e))]$. -/
@[expose] noncomputable def smoothCanonicalMetric (t : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.exp (-(1 / (polydiskCutoff ^ 2 * Real.exp 1)) * (t 0) ^ 2)

/-- Exact radial Chern connection and constant bounded Chern curvature of `smoothCanonicalMetric`
on the open punctured disc. -/
theorem smoothCanonicalMetric_conn_curv {t : Fin 1 → ℝ} (ht : t ∈ openPolydisk 1) :
    chernConnection 0 smoothCanonicalMetric t 0 0 =
        -(2 / (polydiskCutoff ^ 2 * Real.exp 1)) * t 0 ∧
      chernCurvature 0 smoothCanonicalMetric t 0 0 =
        -(4 / (polydiskCutoff ^ 2 * Real.exp 1)) := by
  let a := 1 / (polydiskCutoff ^ 2 * Real.exp 1)
  have hrc := rank1_conn_curv smoothCanonicalMetric (f := fun u ↦ Real.exp (-a * u ^ 2))
    (f' := fun u ↦ (-2 * a * u) * Real.exp (-a * u ^ 2)) (θ := fun u ↦ -(2 * a) * u) ht
    (fun _ ↦ rfl)
    (fun s _ ↦ (((hasDerivAt_pow 2 s).const_mul (-a)).exp).congr_deriv (by simp; ring))
    (fun s _ ↦ by field_simp [(Real.exp_pos _).ne'])
    ((hasDerivAt_id' (t 0)).const_mul (-(2 * a)))
  refine ⟨by rw [hrc.1]; dsimp only [a]; ring, ?_⟩
  rw [hrc.2]; dsimp only [a]; field_simp [(ht 0 (Set.mem_univ _)).1.ne']; ring

private lemma isMumfordGoodMetric_smoothCanonicalMetric :
    IsMumfordGoodMetric 1 smoothCanonicalMetric := by
  let a := 1 / (polydiskCutoff ^ 2 * Real.exp 1)
  have ha0 : 0 < a := div_pos one_pos (mul_pos (pow_pos polydiskCutoff_pos 2) (Real.exp_pos 1))
  have hle_s : ∀ s, 0 < s → s ≤ polydiskCutoff → s * (logInv s) ^ 2 ≤ 4 := fun s hs0 hs1 ↦ by
    have h1 := exp_one_le_logInv hs0 hs1; have h2 := Real.one_lt_exp_iff.mpr one_pos
    have hex : (logInv s / 2) ^ 2 ≤ s⁻¹ := (pow_le_pow_left₀ (by linarith)
      (by linarith [Real.add_one_le_exp (logInv s / 2)] :
        logInv s / 2 ≤ Real.exp (logInv s / 2)) 2).trans_eq
        (by rw [sq, ← Real.exp_add, add_halves, logInv_eq_neg_log, Real.exp_neg, Real.exp_log hs0])
    have := mul_le_mul_of_nonneg_left hex hs0.le; rw [mul_inv_cancel₀ hs0.ne'] at this; linarith
  exact isMumfordGoodMetric_rank1 smoothCanonicalMetric
    (f := fun u ↦ Real.exp (-a * u ^ 2)) (fun _ ↦ rfl) (fun _ _ ↦ Real.exp_pos _)
    ((contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).contDiffOn.pow 2)).exp)
    ⟨0, 1, zero_le_one, fun t ht ↦ by
      rw [abs_of_pos (Real.exp_pos _), show (1 : ℝ) * logPolyEnvelope 1 0 t = 1 by
        simp [logPolyEnvelope_apply]]
      exact Real.exp_le_one_iff.mpr (by nlinarith [ha0, sq_nonneg (t 0)])⟩
    ⟨0, Real.exp (a * polydiskCutoff ^ 2), (Real.exp_pos _).le, fun t ht ↦ by
      rw [abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← Real.exp_neg]
      have hsq : (t 0) ^ 2 ≤ polydiskCutoff ^ 2 := by nlinarith [(ht 0).1, (ht 0).2]
      simpa [logPolyEnvelope_apply] using Real.exp_le_exp.mpr (by nlinarith [ha0, hsq])⟩
    ⟨8 * a * polydiskCutoff, mul_nonneg (mul_nonneg (by norm_num) ha0.le) polydiskCutoff_pos.le,
      fun t ht ↦ by
        simp only [poincareConnection_eq, Matrix.smul_apply, smul_eq_mul,
          (smoothCanonicalMetric_conn_curv (mem_openPolydisk ht)).1]
        rw [show t 0 * logInv (t 0) * (-(2 / (polydiskCutoff ^ 2 * Real.exp 1)) * t 0) =
            -(2 * a * (t 0 * (t 0 * logInv (t 0)))) by dsimp only [a]; ring, abs_neg,
          abs_of_pos (mul_pos (mul_pos two_pos ha0)
            (mul_pos (ht 0).1 (mul_pos (ht 0).1 (logInv_pos_pt ht 0))))]
        have h1 : t 0 * logInv (t 0) ≤ 4 := by
          nlinarith [hle_s (t 0) (ht 0).1 (ht 0).2, one_le_logInv_pt ht 0, (ht 0).1]
        have h2 : t 0 * (t 0 * logInv (t 0)) ≤ polydiskCutoff * 4 := by
          nlinarith [(ht 0).1, (ht 0).2, logInv_pos_pt ht 0]
        nlinarith [ha0, h2]⟩
    ⟨16 * a * polydiskCutoff, mul_nonneg (mul_nonneg (by norm_num) ha0.le) polydiskCutoff_pos.le,
      fun t ht ↦ by
        simp only [poincareMixedCurvature_eq, mixedChernCurvature_self, Matrix.smul_apply,
          smul_eq_mul, (smoothCanonicalMetric_conn_curv (mem_openPolydisk ht)).2]
        rw [show t 0 * logInv (t 0) * (t 0 * logInv (t 0)) *
            -(4 / (polydiskCutoff ^ 2 * Real.exp 1)) =
            -(4 * a * (t 0 * (t 0 * (logInv (t 0)) ^ 2))) by dsimp only [a]; ring, abs_neg,
          abs_of_pos (mul_pos (mul_pos (by norm_num) ha0)
            (mul_pos (ht 0).1 (mul_pos (ht 0).1 (pow_pos (logInv_pos_pt ht 0) 2))))]
        have h2 : t 0 * (t 0 * (logInv (t 0)) ^ 2) ≤ polydiskCutoff * 4 := by
          nlinarith [hle_s (t 0) (ht 0).1 (ht 0).2, (ht 0).1, (ht 0).2, sq_nonneg (logInv (t 0))]
        nlinarith [ha0, h2]⟩

/-- **Closed Realization 2**: Non-commuting $2\times 2$ unipotent cusp vs. smooth canonical
extension metric via analytic Mumford Theorem 1.4. -/
theorem unipotentCusp_vs_smoothCanonical_represents_class :
    let u := unipotentCuspMetric; let c := smoothCanonicalMetric
    let t₀ := basePolydiskPoint 1; let R := polydiskCutoff
    IsMumfordGoodMetric 1 u ∧ IsMumfordGoodMetric 1 c ∧
    u t₀ * matRadialPartial 0 u t₀ ≠ matRadialPartial 0 u t₀ * u t₀ ∧
    chernBranchDensity 0 u t₀ R ≠ chernBranchDensity 0 c t₀ R ∧
    bottChernTransgression 0 u c t₀ (R ^ 2) ≠ 0 ∧
    (∀ (φ φ' : ℝ → ℝ), ContinuousOn φ (Set.Icc 0 R) → ContinuousOn φ' (Set.Icc 0 R) →
      (∀ s ∈ Set.Ioc 0 R, HasDerivAt φ (φ' s) s) → φ R = 0 →
        chernCurrentPairing 0 u t₀ R φ - chernCurrentPairing 0 c t₀ R φ =
          transgressionPairing 0 u c t₀ R φ') ∧
    (∫ s in Set.Ioc 0 R, chernBranchDensity 0 u t₀ s) = 1 / Real.exp 1 ∧
    (∫ s in Set.Ioc 0 R, chernBranchDensity 0 c t₀ s) = 1 / Real.exp 1 := by
  intro u c t₀ R; have hg2 := isMumfordGoodMetric_peterssonMatrixMetric 2
  have hinv_u : ∀ x ∈ openPolydisk 1, (u x)⁻¹ =
      Matrix.of ![![((2 * logInv (x 0)) ^ 2)⁻¹ + 1, -1], ![-1, 1]] := fun x hx ↦
    Matrix.inv_eq_right_inv <| by
      have hl := (logInv_pos_of_mem_Ioo (hx 0 (Set.mem_univ _))).ne'
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [u, unipotentCuspMetric, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [hl] <;> ring
  have hcc_u : ∀ x ∈ openPolydisk 1,
      chernConnection 0 u x = Matrix.of ![![chernConnection 0 (peterssonMatrixMetric 2) x 0 0,
        chernConnection 0 (peterssonMatrixMetric 2) x 0 0], ![0, 0]] ∧
      chernCurvature 0 u x = Matrix.of ![![chernCurvature 0 (peterssonMatrixMetric 2) x 0 0,
        chernCurvature 0 (peterssonMatrixMetric 2) x 0 0], ![0, 0]] := fun x hx ↦ by
    have hm := mixedChernCurvature_of_conn_eq u (fun y ↦ Matrix.of ![![chernConnection 0
      (peterssonMatrixMetric 2) y 0 0, chernConnection 0 (peterssonMatrixMetric 2) y 0 0], ![0, 0]])
      0 0 hx fun y hy ↦ by
      have hy0 := hy 0 (Set.mem_univ _); have hl := (logInv_pos_of_mem_Ioo hy0).ne'
      rw [chernConnection_eq, hinv_u y hy, (peterssonMatrixMetric_conn_curv 2 hy).1]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [u, unipotentCuspMetric, Matrix.mul_apply, Fin.sum_univ_two, matRadialPartial_apply,
          deriv_add_const', (petersson_deriv 2 hy0).deriv] <;> field_simp [hy0.1.ne', hl] <;> ring
    refine ⟨hm.1, ?_⟩; have h2 := hm.2; rw [mixedChernCurvature_self] at h2; rw [h2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [chernCurvature_eq, matRadialPartial_apply, smul_eq_mul]
  have hgU : IsMumfordGoodMetric 1 u :=
    ⟨fun x hx ↦ Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [u, unipotentCuspMetric], fun v hv ↦ by
          have hp := pow_pos (mul_pos two_pos (logInv_pos_of_mem_Ioo (hx 0 (Set.mem_univ _)))) 2
          rw [show star v ⬝ᵥ (u x *ᵥ v) = (2 * logInv (x 0)) ^ 2 * (v 0 + v 1) ^ 2 + (v 1) ^ 2 by
            simp [u, unipotentCuspMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
          by_cases hv1 : v 1 = 0
          · rw [hv1]; nlinarith [mul_self_pos.mpr (show v 0 ≠ 0 from
              fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption))]
          · nlinarith [mul_self_pos.mpr hv1, sq_nonneg (v 0 + v 1)]⟩,
      fun a b ↦ by fin_cases a <;> fin_cases b <;>
        first | exact hg2.2.1 0 0 | exact (hg2.2.1 0 0).add contDiffOn_const,
      fun a b ↦ by fin_cases a <;> fin_cases b <;>
        first | exact hg2.2.2.1 0 0 | exact logPoly_add (hg2.2.2.1 0 0) (logPoly_const 1 1),
      fun a b ↦ ⟨0, 2, by norm_num, fun x hx ↦ by
        have hle : ((2 * logInv (x 0)) ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [one_le_logInv_pt hx 0]))
        dsimp only; rw [hinv_u x (mem_openPolydisk hx)]
        fin_cases a <;> fin_cases b <;>
          simp [logPolyEnvelope_apply, abs_of_pos (by positivity :
            0 < ((2 * logInv (x 0)) ^ 2)⁻¹ + 1),
            show ((2 * logInv (x 0)) ^ 2)⁻¹ + 1 ≤ 2 by linarith]⟩,
      fun j a b ↦ ⟨2, by norm_num, fun x hx ↦ by
        dsimp only; rw [Subsingleton.elim j 0, poincareConnection_eq,
          (hcc_u x (mem_openPolydisk hx)).1, (peterssonMatrixMetric_conn_curv 2
            (mem_openPolydisk hx)).1]
        have hne := mul_ne_zero (hx 0).1.ne' (logInv_pos_pt hx 0).ne'
        fin_cases a <;> fin_cases b <;> simp [mul_div_cancel₀ _ hne]⟩,
      fun j k a b ↦ ⟨2, by norm_num, fun x hx ↦ by
        dsimp only; rw [Subsingleton.elim j 0, Subsingleton.elim k 0, poincareMixedCurvature_eq,
          mixedChernCurvature_self, (hcc_u x (mem_openPolydisk hx)).2,
          (peterssonMatrixMetric_conn_curv 2 (mem_openPolydisk hx)).2]
        have heq : x 0 * logInv (x 0) * (x 0 * logInv (x 0)) * (-(2 : ℝ) / ((x 0) ^ 2 *
            (logInv (x 0)) ^ 2)) = -2 := by field_simp [(hx 0).1.ne', (logInv_pos_pt hx 0).ne']
        fin_cases a <;> fin_cases b <;> simp [heq]⟩⟩
  have hgC := isMumfordGoodMetric_smoothCanonicalMetric
  have ht0 := isPolydiskPoint_basePolydiskPoint 1
  have hrep := goodMetric_chernWeil_represents_class hgU hgC ht0 0 polydiskCutoff_pos le_rfl
  have htrU : ∀ s ∈ Set.Ioc 0 R, (chernConnection 0 u (Function.update t₀ 0 s)).trace =
      -2 / (s * logInv s) := fun s hs ↦ by
    have hpt := mem_openPolydisk (ht0.update 0 hs.1 hs.2)
    rw [(hcc_u _ hpt).1]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      (peterssonMatrixMetric_conn_curv 2 hpt).1]
  have hcol : (chernConnection 0 u (Function.update t₀ 0 R)).trace =
      (chernConnection 0 c (Function.update t₀ 0 R)).trace := by
    rw [htrU R ⟨polydiskCutoff_pos, le_rfl⟩, Matrix.trace_fin_one,
      (smoothCanonicalMetric_conn_curv (mem_openPolydisk (ht0.update 0 polydiskCutoff_pos
        le_rfl))).1, Function.update_self, logInv_polydiskCutoff]
    dsimp only [R]; field_simp [polydiskCutoff_pos.ne', (Real.exp_pos 1).ne']
  have hintU : ∫ s in Set.Ioc 0 R, chernBranchDensity 0 u t₀ s = 1 / Real.exp 1 := by
    rw [goodMetric_chernTrace_integral_eq_boundary hgU ht0 0 polydiskCutoff_pos le_rfl,
      htrU R ⟨polydiskCutoff_pos, le_rfl⟩, logInv_polydiskCutoff]; dsimp only [R]
    field_simp [polydiskCutoff_pos.ne', (Real.exp_pos 1).ne']
  refine ⟨hgU, hgC, ?_, ?_, ?_, fun φ φ' hc hc' hd hR ↦ (hrep.1 φ φ' hc hc' hd hR).2.2.2,
    hintU, (hrep.2 hcol).symm.trans hintU⟩
  · intro hcomm; have h0 := congrFun (congrFun hcomm 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, matRadialPartial_apply, u, unipotentCuspMetric,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Function.update_self,
      deriv_add_const'] at h0
    dsimp only [t₀] at h0; rw [(petersson_deriv 2 (ht0.mem_Ioo_exp_neg_one 0)).deriv] at h0
    have hp := pow_pos (mul_pos two_pos (logInv_pos_pt ht0 0)) 2
    have hneg : -((2 : ℕ) : ℝ) * (2 * logInv (t₀ 0)) ^ 2 / (t₀ 0 * logInv (t₀ 0)) < 0 :=
      div_neg_of_neg_of_pos (by push_cast; linarith) (mul_pos (ht0 0).1 (logInv_pos_pt ht0 0))
    dsimp only [t₀] at hneg; nlinarith
  · have htR := mem_openPolydisk (ht0.update 0 polydiskCutoff_pos le_rfl)
    intro heq; dsimp only [R] at heq
    rw [chernBranchDensity, chernBranchDensity, chernFormCoeff_one_eq_trace,
      chernFormCoeff_one_eq_trace, chernWeilCurvMatrix_eq, chernWeilCurvMatrix_eq,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      (hcc_u _ htR).2, (peterssonMatrixMetric_conn_curv 2 htR).2, Matrix.trace_fin_one,
      (smoothCanonicalMetric_conn_curv htR).2] at heq
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, Function.update_self, logInv_polydiskCutoff] at heq
    have hmul := congrArg (· * (polydiskCutoff * Real.exp 1 ^ 2)) heq
    field_simp [polydiskCutoff_pos.ne', (Real.exp_pos 1).ne', Real.pi_ne_zero] at hmul
    push_cast at hmul; linarith [Real.one_lt_exp_iff.mpr one_pos]
  · have hq : R ^ 2 ∈ Set.Ioc 0 R :=
      ⟨pow_pos polydiskCutoff_pos 2, by nlinarith [polydiskCutoff_pos, polydiskCutoff_lt_half]⟩
    have hlogq : logInv (R ^ 2) = 2 * Real.exp 1 := by
      rw [logInv_eq_neg_log, Real.log_pow, Nat.cast_ofNat,
        show -((2 : ℝ) * Real.log R) = 2 * logInv polydiskCutoff by rw [logInv_eq_neg_log]; ring,
        logInv_polydiskCutoff]
    unfold bottChernTransgression
    rw [htrU _ hq, Matrix.trace_fin_one,
      (smoothCanonicalMetric_conn_curv (mem_openPolydisk (ht0.update 0 hq.1 hq.2))).1,
      Function.update_self, hlogq]
    intro heq; dsimp only [R] at heq
    have hmul := congrArg (· * Real.exp 1) heq
    field_simp [polydiskCutoff_pos.ne', (Real.exp_pos 1).ne'] at hmul
    nlinarith [polydiskCutoff_pos, polydiskCutoff_lt_half]

/-! #### Analytic Sharpness Counterexamples -/

private lemma expNeg_polydisk {r : ℕ} {L : ℝ} (hL : Real.exp 1 ≤ L) :
    IsPolydiskPoint r (fun _ ↦ Real.exp (-L)) ∧ logInv (Real.exp (-L)) = L :=
  ⟨fun _ ↦ ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith)⟩,
   by rw [logInv_eq_neg_log, Real.log_exp, neg_neg]⟩

/-- Non-good power-singularity rank-$1$ metric $h_\alpha(t) = [t_0^{2\alpha}]$. -/
@[expose] noncomputable def powerSingularityMetric (α : ℝ) (t : Fin 1 → ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (t 0) ^ (2 * α)

private lemma powerSing_conn_curv (α : ℝ) {t : Fin 1 → ℝ} (ht : IsPolydiskPoint 1 t) :
    chernConnection 0 (powerSingularityMetric α) t 0 0 = 2 * α * (t 0)⁻¹ ∧
      chernCurvature 0 (powerSingularityMetric α) t 0 0 = 0 := by
  have hrc := rank1_conn_curv (powerSingularityMetric α) (f := fun u : ℝ ↦ u ^ (2 * α))
    (θ := fun u ↦ 2 * α * u⁻¹) (mem_openPolydisk ht) (fun _ ↦ rfl)
    (fun _ hs ↦ Real.hasDerivAt_rpow_const (p := 2 * α) (Or.inl hs.1.ne'))
    (fun s hs ↦ by rw [sub_eq_add_neg, Real.rpow_add hs.1, Real.rpow_neg_one]
                   field_simp [(Real.rpow_pos_of_pos hs.1 _).ne', hs.1.ne'])
    ((hasDerivAt_inv (ht 0).1.ne').const_mul (2 * α))
  exact ⟨hrc.1, by rw [hrc.2]; field_simp [(ht 0).1.ne']; ring⟩

/-- **Analytic Sharpness Counterexample**: for $\alpha \neq 0$, $h_\alpha(t) = [t_0^{2\alpha}]$
violates `IsMumfordGoodMetric`, has residue $\alpha \neq 0$, and breaks current & Stokes laws. -/
theorem powerSingularityMetric_sharpness {α : ℝ} (hα : α ≠ 0) :
    let h := powerSingularityMetric α; let t₀ := basePolydiskPoint 1; let R := polydiskCutoff
    ¬ IsMumfordGoodMetric 1 h ∧ (∫ s in Set.Ioc 0 R, chernBranchDensity 0 h t₀ s) = 0 ∧
    Tendsto (tubeBoundaryResidue 0 h t₀ (fun _ ↦ 1)) (𝓝[>] 0) (𝓝 α) ∧
    chernCurrentPairing 0 h t₀ R (fun s ↦ 1 - s / R) ≠ ∫ s in Set.Ioc 0 R,
      (1 / 2) * (-1 / R) * s * (chernConnection 0 h (Function.update t₀ 0 s)).trace ∧
    (∫ s in Set.Ioc 0 R, chernBranchDensity 0 h t₀ s) ≠
      -(1 / 2) * R * (chernConnection 0 h (Function.update t₀ 0 R)).trace := by
  intro h t₀ R; have ht0 := isPolydiskPoint_basePolydiskPoint 1
  have hzero : ∀ s ∈ Set.Ioc 0 R, chernBranchDensity 0 h t₀ s = 0 := fun s hs ↦ by
    rw [chernBranchDensity, chernFormCoeff_one_eq_trace, chernWeilCurvMatrix_eq, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_fin_one, (powerSing_conn_curv α (ht0.update 0 hs.1 hs.2)).2]; ring
  have hint0 : ∫ s in Set.Ioc 0 R, chernBranchDensity 0 h t₀ s = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
  refine ⟨fun hgood ↦ ?_, hint0, tendsto_const_nhds.congr' (by
      filter_upwards [Ioc_mem_nhdsGT polydiskCutoff_pos] with ε hε
      rw [tubeBoundaryResidue, Matrix.trace_fin_one,
        (powerSing_conn_curv α (ht0.update 0 hε.1 hε.2)).1, Function.update_self]
      field_simp [hε.1.ne']), ?_, ?_⟩
  · rcases hgood.2.2.2.2.1 0 0 0 with ⟨C, _, hbnd⟩
    let L := max (Real.exp 1) ((C + 1) / (2 * |α|))
    rcases expNeg_polydisk (r := 1) (le_max_left (Real.exp 1) ((C + 1) / (2 * |α|))) with ⟨hx₀, hL⟩
    have hpc := hbnd _ hx₀; dsimp only at hpc
    rw [poincareConnection_eq, Matrix.smul_apply, smul_eq_mul, (powerSing_conn_curv α hx₀).1, hL,
      show Real.exp (-L) * L * (2 * α * (Real.exp (-L))⁻¹) = 2 * α * L by
        field_simp [(Real.exp_pos (-L)).ne'], abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos ((Real.exp_pos 1).trans_le (le_max_left _ _))] at hpc
    linarith [(div_le_iff₀ (mul_pos two_pos (abs_pos.mpr hα))).mp
      (le_max_right (Real.exp 1) ((C + 1) / (2 * |α|)))]
  · rw [chernCurrentPairing, setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ by
        rw [hzero s hs, mul_zero]), integral_zero, setIntegral_congr_fun measurableSet_Ioc
      (fun s hs ↦ show (1 / 2) * (-1 / R) * s * (chernConnection 0 h (Function.update t₀ 0 s)).trace
        = -(α / R) by rw [Matrix.trace_fin_one, (powerSing_conn_curv α (ht0.update 0 hs.1 hs.2)).1,
          Function.update_self]; dsimp only [R]; field_simp [hs.1.ne', polydiskCutoff_pos.ne']),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le polydiskCutoff_pos.le, sub_zero,
      show R * -(α / R) = -α by dsimp only [R]; field_simp [polydiskCutoff_pos.ne']]
    exact fun h ↦ hα (by linarith)
  · rw [hint0, Matrix.trace_fin_one, (powerSing_conn_curv α (ht0.update 0 polydiskCutoff_pos
      le_rfl)).1, Function.update_self, show -(1 / 2) * R * (2 * α * R⁻¹) = -α by
        dsimp only [R]; field_simp [polydiskCutoff_pos.ne']]
    exact fun h ↦ hα (by linarith)

/-- **Closed Analytic Sharpness ($\alpha = 1$)**: $h_1(t) = [t_0^2]$ breaks `IsMumfordGoodMetric`
and both the distributional current and global Stokes identities with unit residue $1$. -/
theorem unitPowerSingularity_nonGood_unitResidue :
    let h := powerSingularityMetric 1; let t₀ := basePolydiskPoint 1; let R := polydiskCutoff
    ¬ IsMumfordGoodMetric 1 h ∧ (∫ s in Set.Ioc 0 R, chernBranchDensity 0 h t₀ s) = 0 ∧
    Tendsto (tubeBoundaryResidue 0 h t₀ (fun _ ↦ 1)) (𝓝[>] 0) (𝓝 1) ∧
    chernCurrentPairing 0 h t₀ R (fun s ↦ 1 - s / R) ≠ ∫ s in Set.Ioc 0 R,
      (1 / 2) * (-1 / R) * s * (chernConnection 0 h (Function.update t₀ 0 s)).trace ∧
    (∫ s in Set.Ioc 0 R, chernBranchDensity 0 h t₀ s) ≠
      -(1 / 2) * R * (chernConnection 0 h (Function.update t₀ 0 R)).trace :=
  powerSingularityMetric_sharpness one_ne_zero

/-- Two-branch mixed-log rank-$1$ metric $h_{\mathrm{mix}}(t) = [\exp(\log(1/t_0)\log(1/t_1))]$. -/
@[expose] noncomputable def mixedLogMetric (t : Fin 2 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.exp (logInv (t 0) * logInv (t 1))

/-- **Mixed-Branch Sharpness (`r = 2`)**: `mixedLogMetric` has $\Theta_{0,0}=\Theta_{1,1}=0$ yet
unbounded mixed Poincaré curvature $\log(1/t_0)\log(1/t_1)$, falsifying `IsMumfordGoodMetric 2`. -/
theorem mixedLogMetric_zeroDiagCurv_unboundedMixedCurv :
    let h := mixedLogMetric
    (∀ t, IsPolydiskPoint 2 t → chernCurvature 0 h t 0 0 = 0 ∧ chernCurvature 1 h t 0 0 = 0) ∧
    (∀ t, IsPolydiskPoint 2 t → poincareMixedCurvature 0 1 h t 0 0 = logInv (t 0) * logInv (t 1)) ∧
    ¬ IsMumfordGoodMetric 2 h := by
  intro h; have hc : ∀ (i : Fin 2) x, x ∈ openPolydisk 2 →
      chernConnection i h x 0 0 = -logInv (x (i + 1)) * (x i)⁻¹ := fun i x hx ↦ by
    have hxi := (hx i (Set.mem_univ _)).1
    rw [chernConnection_eq, Matrix.mul_apply, Fin.sum_univ_one, matRadialPartial_apply,
      show (fun s ↦ h (Function.update x i s) 0 0) =
        fun s ↦ Real.exp (logInv s * logInv (x (i + 1))) from
          funext fun _ ↦ by fin_cases i <;> simp [h, mixedLogMetric, mul_comm],
      show h x = Matrix.of fun _ _ ↦ Real.exp (logInv (x 0) * logInv (x 1)) from rfl,
      inv_fin1_apply, (((hasDerivAt_logInv_pt hxi.ne').mul_const (logInv (x (i + 1)))).exp).deriv,
      show Real.exp (logInv (x 0) * logInv (x 1)) =
        Real.exp (logInv (x i) * logInv (x (i + 1))) by fin_cases i <;> simp [mul_comm]]
    field_simp [(Real.exp_pos _).ne', hxi.ne']
  have hdiag : ∀ (i : Fin 2) t, IsPolydiskPoint 2 t → chernCurvature i h t 0 0 = 0 :=
    fun i t ht ↦ by
      have hne : i + 1 ≠ i := by fin_cases i <;> decide
      simp only [chernCurvature_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        matRadialPartial_apply, hc i t (mem_openPolydisk ht)]
      rw [Filter.EventuallyEq.deriv_eq (by
          filter_upwards [isOpen_Ioo.mem_nhds (ht.mem_Ioo_exp_neg_one i)] with s hs
          simpa [Function.update_of_ne hne] using hc i _ (upd_mem_openPolydisk (mem_openPolydisk ht)
            i hs)), deriv.fun_neg,
        ((hasDerivAt_inv (ht i).1.ne').const_mul (logInv (t (i + 1)))).deriv]
      field_simp [(ht i).1.ne']; ring
  have hmix : ∀ t, IsPolydiskPoint 2 t →
      poincareMixedCurvature 0 1 h t 0 0 = logInv (t 0) * logInv (t 1) := fun t ht ↦ by
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [poincareMixedCurvature_eq, mixedChernCurvature_of_ne h01,
      Matrix.smul_apply, smul_eq_mul, matRadialPartial_apply]
    rw [Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds (ht.mem_Ioo_exp_neg_one 1)] with s hs
        simpa using hc 0 _ (upd_mem_openPolydisk (mem_openPolydisk ht) 1 hs)), deriv.fun_neg,
      ((hasDerivAt_logInv_pt (ht 1).1.ne').mul_const ((t 0)⁻¹)).deriv]
    field_simp [(ht 0).1.ne', (ht 1).1.ne']
  refine ⟨fun t ht ↦ ⟨hdiag 0 t ht, hdiag 1 t ht⟩, hmix, fun hgood ↦ ?_⟩
  rcases hgood.2.2.2.2.2 0 1 0 0 with ⟨C, _, hbnd⟩
  let L := max (Real.exp 1) (C + 1)
  rcases expNeg_polydisk (r := 2) (le_max_left (Real.exp 1) (C + 1)) with ⟨hx₀, hL⟩
  have h1 := hbnd _ hx₀; dsimp only at h1; rw [hmix _ hx₀, hL,
    abs_of_pos (mul_pos ((Real.exp_pos 1).trans_le (le_max_left _ _))
      ((Real.exp_pos 1).trans_le (le_max_left _ _)))] at h1
  nlinarith [(Real.one_lt_exp_iff.mpr one_pos).le.trans (le_max_left (Real.exp 1) (C + 1)),
    le_max_right (Real.exp 1) (C + 1)]

end PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight.MumfordGoodMetric
