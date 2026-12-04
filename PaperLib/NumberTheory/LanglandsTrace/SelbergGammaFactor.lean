/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LanglandsTrace.BarnesDoubleGamma

import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Selberg Geometric-Parabolic Gamma Factor and Contour Identity

This module constructs the meromorphic Selberg gamma factor $H_{g, h, \mathrm{ell}}(s)$ for
arbitrary genus $g \in \mathbb{N}$, cusp count $h \in \mathbb{N}$, and elliptic cone orders
`ell` ($m \ge 2$), proves its logarithmic-derivative functional-equation identity
$\mathrm{logDeriv}(H_{g, h, \mathrm{ell}}(1 - \cdot) / H_{g, h, \mathrm{ell}}) =
-\mathcal{C}_{g, h, \mathrm{ell}}$, and derives the half-rectangle contour identity for
`selbergTraceKernel g h ell` and `PaperLib.AutomorphicForm.selbergCFunction g ell`.

## Main Definitions
- `PaperLib.AutomorphicForm.selbergBaseFactor`,
  `PaperLib.AutomorphicForm.selbergParabolicFactor`,
  `PaperLib.AutomorphicForm.ellipticGammaFactor`,
  `PaperLib.AutomorphicForm.selbergGaussBonnetVolume`,
  `PaperLib.AutomorphicForm.selbergTraceKernel`,
  `PaperLib.AutomorphicForm.selbergGammaFactor`.

## Main Results
- `PaperLib.AutomorphicForm.meromorphic_selbergGammaFactor`,
  `PaperLib.AutomorphicForm.analyticAt_and_ne_zero_selbergGammaFactor`,
  `PaperLib.AutomorphicForm.meromorphicOrderAt_selbergGammaFactor_zero`.
- `PaperLib.AutomorphicForm.logDeriv_selbergGammaFactor_ratio`.
- `PaperLib.AutomorphicForm.polygonalContourIntegral_selbergTraceKernel`,
  `PaperLib.AutomorphicForm.polygonalContourIntegral_selbergCFunction`.
-/

public section

namespace PaperLib.AutomorphicForm

open _root_.AutomorphicForm Complex Filter Topology MeasureTheory Set
open scoped ComplexConjugate

/-! ### Components of the Selberg gamma factor $H_{g, h, \mathrm{ell}}(s)$ -/

/-- Base hyperbolic gamma factor $H_{\mathrm{base}}(u) = (2\pi)^u / (G(u) G(1 + u))$. -/
noncomputable def selbergBaseFactor (u : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ u / (barnesG u * barnesG (1 + u))

/-- Defining formula for `PaperLib.AutomorphicForm.selbergBaseFactor`. -/
lemma selbergBaseFactor_def (u : ℂ) :
    selbergBaseFactor u = (2 * (Real.pi : ℂ)) ^ u / (barnesG u * barnesG (1 + u)) := by
  rw [selbergBaseFactor]

/-- Parabolic cusp gamma factor $H_{\mathrm{par}}(s) = 2^s \Gamma(1 / 2 + s)$. -/
noncomputable def selbergParabolicFactor (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * Complex.Gamma (1 / 2 + s)

/-- Defining formula for `PaperLib.AutomorphicForm.selbergParabolicFactor`. -/
lemma selbergParabolicFactor_def (s : ℂ) :
    selbergParabolicFactor s = (2 : ℂ) ^ s * Complex.Gamma (1 / 2 + s) := by
  rw [selbergParabolicFactor]

/-- Elliptic cone gamma factor $E_m(s)$, explicitly desingularized at $s = 0$ via `barnesGZero`
so that it is analytic and nonvanishing on all of $\{\mathrm{Re}(s) > -1\}$. -/
noncomputable def ellipticGammaFactor (m : ℕ) (s : ℂ) : ℂ :=
  (barnesGZero s * barnesG (1 + s)) /
    ((barnesGZero (s / (m : ℂ)) * barnesG (1 + s / (m : ℂ))) *
      ∏ r ∈ Finset.Ico 1 m,
        (barnesG ((s + (r : ℂ)) / (m : ℂ)) * barnesG (1 + (s + (r : ℂ)) / (m : ℂ))))

/-- Defining formula for `PaperLib.AutomorphicForm.ellipticGammaFactor`. -/
lemma ellipticGammaFactor_def (m : ℕ) (s : ℂ) :
    ellipticGammaFactor m s =
      (barnesGZero s * barnesG (1 + s)) /
        ((barnesGZero (s / (m : ℂ)) * barnesG (1 + s / (m : ℂ))) *
          ∏ r ∈ Finset.Ico 1 m,
            (barnesG ((s + (r : ℂ)) / (m : ℂ)) *
              barnesG (1 + (s + (r : ℂ)) / (m : ℂ)))) := by
  rw [ellipticGammaFactor]

/-- Gauss–Bonnet hyperbolic area
$2\pi\bigl(2g - 2 + h + \sum_{m \in \mathrm{ell}} (1 - 1 / m)\bigr)$ for genus $g$, $h$ cusps, and
elliptic cone orders `ell`. -/
noncomputable def selbergGaussBonnetVolume (g h : ℕ) (ell : List ℕ) : ℝ :=
  2 * Real.pi * (2 * (g : ℝ) - 2 + (h : ℝ) + (ell.map fun m : ℕ ↦ 1 - 1 / (m : ℝ)).sum)

/-- Defining formula for `PaperLib.AutomorphicForm.selbergGaussBonnetVolume`. -/
lemma selbergGaussBonnetVolume_def (g h : ℕ) (ell : List ℕ) :
    selbergGaussBonnetVolume g h ell =
      2 * Real.pi *
        (2 * (g : ℝ) - 2 + (h : ℝ) + (ell.map fun m : ℕ ↦ 1 - 1 / (m : ℝ)).sum) := by
  rw [selbergGaussBonnetVolume]

/-- For $h = 1$ cusp, `selbergGaussBonnetVolume` reduces to `oneCuspGaussBonnetVolume`. -/
@[simp] theorem selbergGaussBonnetVolume_one (g : ℕ) (ell : List ℕ) :
    selbergGaussBonnetVolume g 1 ell = oneCuspGaussBonnetVolume g ell := by
  rw [selbergGaussBonnetVolume_def, oneCuspGaussBonnetVolume_def]; push_cast; ring_nf

/-- General Selberg geometric-parabolic trace kernel $\mathcal{C}_{g, h, \mathrm{ell}}(s)$ for
genus $g$, $h$ cusps, and elliptic cone orders `ell`. -/
noncomputable def selbergTraceKernel (g h : ℕ) (ell : List ℕ) (s : ℂ) : ℂ :=
  (selbergGaussBonnetVolume g h ell : ℂ) * (s - 1 / 2) *
      Complex.tan ((Real.pi : ℂ) * (s - 1 / 2)) -
    (ell.map fun m : ℕ ↦ ellipticCKernelTerm m s).sum +
    (h : ℂ) * (2 * Complex.log 2 + Complex.digamma (1 / 2 + s) + Complex.digamma (3 / 2 - s))

/-- Defining formula for `PaperLib.AutomorphicForm.selbergTraceKernel`. -/
lemma selbergTraceKernel_def (g h : ℕ) (ell : List ℕ) (s : ℂ) :
    selbergTraceKernel g h ell s =
      (selbergGaussBonnetVolume g h ell : ℂ) * (s - 1 / 2) *
          Complex.tan ((Real.pi : ℂ) * (s - 1 / 2)) -
        (ell.map fun m : ℕ ↦ ellipticCKernelTerm m s).sum +
        (h : ℂ) *
          (2 * Complex.log 2 + Complex.digamma (1 / 2 + s) + Complex.digamma (3 / 2 - s)) := by
  rw [selbergTraceKernel]

/-- For $h = 1$ cusp, `selbergTraceKernel` reduces to
`PaperLib.AutomorphicForm.selbergCFunction`. -/
@[simp] theorem selbergTraceKernel_one (g : ℕ) (ell : List ℕ) (s : ℂ) :
    selbergTraceKernel g 1 ell s = selbergCFunction g ell s := by
  rw [selbergTraceKernel_def, selbergGaussBonnetVolume_one, selbergCFunction_apply]
  simp only [Nat.cast_one, one_mul]; ring

/-- Full geometric-parabolic Selberg gamma factor $H_{g, h, \mathrm{ell}}(s)$ for a signature
of genus $g$, $h$ cusps, and elliptic cone orders `ell`. -/
noncomputable def selbergGammaFactor (g h : ℕ) (ell : List ℕ) (s : ℂ) : ℂ :=
  selbergBaseFactor s ^ (2 - 2 * (g : ℤ) - (h : ℤ)) *
    selbergParabolicFactor s ^ h *
    (ell.map fun m : ℕ ↦ ellipticGammaFactor m s).prod

/-- Defining formula for `PaperLib.AutomorphicForm.selbergGammaFactor`. -/
lemma selbergGammaFactor_def (g h : ℕ) (ell : List ℕ) (s : ℂ) :
    selbergGammaFactor g h ell s =
      selbergBaseFactor s ^ (2 - 2 * (g : ℤ) - (h : ℤ)) *
        selbergParabolicFactor s ^ h *
        (ell.map fun m : ℕ ↦ ellipticGammaFactor m s).prod := by
  rw [selbergGammaFactor]

/-- When there are no elliptic points, `selbergGammaFactor g h []` reduces to the base and
parabolic factors. -/
@[simp] theorem selbergGammaFactor_nil (g h : ℕ) (s : ℂ) :
    selbergGammaFactor g h [] s =
      selbergBaseFactor s ^ (2 - 2 * (g : ℤ) - (h : ℤ)) * selbergParabolicFactor s ^ h := by
  rw [selbergGammaFactor_def, List.map_nil, List.prod_nil, mul_one]

/-! ### Meromorphy, regularity, nonvanishing, and conjugation symmetry -/

private lemma differentiable_twoPi_cpow :
    Differentiable ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ z) := by
  rw [show (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ z) = fun z : ℂ ↦ (((2 * Real.pi : ℝ) : ℂ)) ^ z from
    funext fun z ↦ by push_cast; rfl]
  exact differentiable_ofReal_cpow (by positivity)

private lemma twoPi_cpow_ne_zero (z : ℂ) : (2 * (Real.pi : ℂ)) ^ z ≠ 0 := by
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))]
  exact Complex.exp_ne_zero _

private lemma meromorphic_selbergBaseFactor : Meromorphic selbergBaseFactor := fun s ↦
  ((analyticOnNhd_univ_iff_differentiable.mpr
      differentiable_twoPi_cpow) s trivial).meromorphicAt.div
    ((analyticOnNhd_univ_iff_differentiable.mpr (differentiable_barnesG.mul
      (differentiable_barnesG.comp (differentiable_const 1 |>.add differentiable_id))))
      s trivial).meromorphicAt

private lemma meromorphicAt_Gamma (w : ℂ) : MeromorphicAt Complex.Gamma w :=
  (((analyticOnNhd_univ_iff_differentiable.mpr Complex.differentiable_one_div_Gamma)
    w trivial).meromorphicAt.inv).congr (Eventually.of_forall fun z ↦ inv_inv (Complex.Gamma z))

private lemma meromorphic_selbergParabolicFactor : Meromorphic selbergParabolicFactor := fun s ↦
  (analyticAt_natCast_cpow (by norm_num) s).meromorphicAt.mul
    ((meromorphicAt_Gamma (1 / 2 + s)).comp_analyticAt (analyticAt_const.add analyticAt_id))

private lemma analyticAt_Gamma_of_nonpole {w : ℂ} (hw : ∀ k : ℕ, w ≠ -(k : ℂ)) :
    AnalyticAt ℂ Complex.Gamma w :=
  (((analyticOnNhd_univ_iff_differentiable.mpr Complex.differentiable_one_div_Gamma) w trivial).inv
    (inv_ne_zero (Complex.Gamma_ne_zero hw))).congr
    (Eventually.of_forall fun z ↦ inv_inv (Complex.Gamma z))

private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (x : ℂ) (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun z ↦ ∏ i ∈ S, f i z) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_ellipticGamma_parts (m : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ barnesGZero z * barnesG (1 + z)) ∧
    Differentiable ℂ (fun z : ℂ ↦
      (barnesGZero (z / (m : ℂ)) * barnesG (1 + z / (m : ℂ))) *
        ∏ r ∈ Finset.Ico 1 m,
          (barnesG ((z + (r : ℂ)) / (m : ℂ)) * barnesG (1 + (z + (r : ℂ)) / (m : ℂ)))) := by
  refine ⟨differentiable_barnesGZero.mul
      (differentiable_barnesG.comp (differentiable_const 1 |>.add differentiable_id)), ?_⟩
  have hden1 : Differentiable ℂ
      (fun z : ℂ ↦ barnesGZero (z / (m : ℂ)) * barnesG (1 + z / (m : ℂ))) :=
    (differentiable_barnesGZero.comp (differentiable_id.div_const (m : ℂ))).mul
      (differentiable_barnesG.comp
        ((differentiable_const 1).add (differentiable_id.div_const (m : ℂ))))
  have hden2 : Differentiable ℂ (fun z : ℂ ↦
      ∏ r ∈ Finset.Ico 1 m,
        (barnesG ((z + (r : ℂ)) / (m : ℂ)) * barnesG (1 + (z + (r : ℂ)) / (m : ℂ)))) :=
    fun z ↦ differentiableAt_finset_prod _ _ z fun r _ ↦
      ((differentiable_barnesG.comp
        ((differentiable_id.add_const (r : ℂ)).div_const (m : ℂ))) z).mul
        ((differentiable_barnesG.comp
          ((differentiable_const 1).add
            ((differentiable_id.add_const (r : ℂ)).div_const (m : ℂ)))) z)
  exact hden1.mul hden2

private lemma meromorphic_ellipticGammaFactor (m : ℕ) : Meromorphic (ellipticGammaFactor m) := by
  intro s
  have hd := differentiable_ellipticGamma_parts m
  exact ((analyticOnNhd_univ_iff_differentiable.mpr hd.1) s trivial).meromorphicAt.div
    ((analyticOnNhd_univ_iff_differentiable.mpr hd.2) s trivial).meromorphicAt

private lemma meromorphicAt_zpow {f : ℂ → ℂ} {s : ℂ} (hf : MeromorphicAt f s) (k : ℤ) :
    MeromorphicAt (fun z : ℂ ↦ f z ^ k) s := by
  have hpow (n : ℕ) : MeromorphicAt (fun z : ℂ ↦ f z ^ n) s := by
    induction n with
    | zero => simp [analyticAt_const.meromorphicAt]
    | succ n ih => exact (ih.mul hf).congr (Eventually.of_forall fun z ↦ by simp [pow_succ])
  cases k with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    exact (hpow (n + 1)).inv.congr (Eventually.of_forall fun z ↦ by simp [zpow_negSucc])

private lemma analyticAt_zpow {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s) (hne : f s ≠ 0)
    (k : ℤ) : AnalyticAt ℂ (fun z : ℂ ↦ f z ^ k) s := by
  have hpow (n : ℕ) : AnalyticAt ℂ (fun z : ℂ ↦ f z ^ n) s := by
    induction n with
    | zero => simp [analyticAt_const]
    | succ n ih => simp only [pow_succ]; exact ih.mul hf
  cases k with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    exact ((analyticAt_const (v := (1 : ℂ))).div (hpow (n + 1)) (pow_ne_zero (n + 1) hne)).congr
      (Eventually.of_forall fun z ↦ by simp [zpow_negSucc, one_div])

/-- `selbergGammaFactor g h ell` is globally meromorphic on $\mathbb{C}$. -/
theorem meromorphic_selbergGammaFactor (g h : ℕ) (ell : List ℕ) :
    Meromorphic (selbergGammaFactor g h ell) := fun s ↦ by
  have hprod :
      MeromorphicAt (fun z : ℂ ↦ (ell.map fun m : ℕ ↦ ellipticGammaFactor m z).prod) s := by
    induction ell with
    | nil => exact (analyticAt_const (v := (1 : ℂ))).meromorphicAt
    | cons m tl ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (meromorphic_ellipticGammaFactor m s).mul ih
  have hbase := meromorphicAt_zpow (meromorphic_selbergBaseFactor s) (2 - 2 * (g : ℤ) - (h : ℤ))
  have hpar := meromorphicAt_zpow (meromorphic_selbergParabolicFactor s) (h : ℤ)
  exact ((hbase.mul hpar).mul hprod).congr
    (Eventually.of_forall fun z ↦ by simp [selbergGammaFactor_def, zpow_natCast])

private lemma analyticAt_and_ne_zero_ellipticGammaFactor {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hs : -1 < s.re) :
    AnalyticAt ℂ (ellipticGammaFactor m) s ∧ ellipticGammaFactor m s ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd := differentiable_ellipticGamma_parts m
  have hsm_gt : -1 < (s / (m : ℂ)).re := by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, lt_div_iff₀ hm_pos]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have hnum_ne : barnesGZero s * barnesG (1 + s) ≠ 0 :=
    mul_ne_zero (barnesGZero_ne_zero_of_neg_one_lt_re hs)
      (barnesG_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith))
  have hden1_ne : barnesGZero (s / (m : ℂ)) * barnesG (1 + s / (m : ℂ)) ≠ 0 :=
    mul_ne_zero (barnesGZero_ne_zero_of_neg_one_lt_re hsm_gt)
      (barnesG_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith))
  have hden2_ne : (∏ r ∈ Finset.Ico 1 m,
      (barnesG ((s + (r : ℂ)) / (m : ℂ)) * barnesG (1 + (s + (r : ℂ)) / (m : ℂ)))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hr).1
    have hre : 0 < ((s + (r : ℂ)) / (m : ℂ)).re := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
        Complex.add_re, Complex.natCast_re]
      exact div_pos (by linarith) hm_pos
    exact mul_ne_zero (barnesG_ne_zero_of_re_pos hre)
      (barnesG_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith))
  have hden_ne := mul_ne_zero hden1_ne hden2_ne
  refine ⟨((analyticOnNhd_univ_iff_differentiable.mpr hd.1) s trivial).div
    ((analyticOnNhd_univ_iff_differentiable.mpr hd.2) s trivial) hden_ne,
    div_ne_zero hnum_ne hden_ne⟩

private lemma analyticAt_and_ne_zero_parabolic {s : ℂ} (hre : -1 / 2 < s.re) :
    AnalyticAt ℂ selbergParabolicFactor s ∧ selbergParabolicFactor s ≠ 0 := by
  have h12s_pos : 0 < (1 / 2 + s).re := by simp only [add_re, div_ofNat_re, one_re]; linarith
  have h12s_np : ∀ k : ℕ, 1 / 2 + s ≠ -(k : ℂ) := fun k hk ↦ by
    have : (1 / 2 + s).re = -(k : ℝ) := by rw [hk]; simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact ⟨(analyticAt_natCast_cpow (by norm_num) s).mul
      ((analyticAt_Gamma_of_nonpole h12s_np).comp (analyticAt_const.add analyticAt_id)),
    mul_ne_zero (natCast_cpow_ne_zero (by norm_num) s) (Complex.Gamma_ne_zero h12s_np)⟩

private lemma analyticAt_and_ne_zero_ellipticProd {ell : List ℕ} (hell : ∀ m ∈ ell, 2 ≤ m)
    {s : ℂ} (hre : -1 < s.re) :
    AnalyticAt ℂ (fun z : ℂ ↦ (ell.map fun m : ℕ ↦ ellipticGammaFactor m z).prod) s ∧
      (ell.map fun m : ℕ ↦ ellipticGammaFactor m s).prod ≠ 0 := by
  induction ell with
  | nil => exact ⟨analyticAt_const, one_ne_zero⟩
  | cons m tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hm := analyticAt_and_ne_zero_ellipticGammaFactor (hell m List.mem_cons_self) hre
    have htl := ih (fun k hk ↦ hell k (List.mem_cons_of_mem m hk))
    exact ⟨hm.1.mul htl.1, mul_ne_zero hm.2 htl.2⟩

/-- On $\{\mathrm{Re}(s) > -1 / 2\} \setminus \{0\}$, `selbergGammaFactor g h ell` is analytic and
nonvanishing whenever all elliptic orders satisfy $m \ge 2$. -/
theorem analyticAt_and_ne_zero_selbergGammaFactor {g h : ℕ} {ell : List ℕ}
    (hell : ∀ m ∈ ell, 2 ≤ m) {s : ℂ} (hre : -1 / 2 < s.re) (hs0 : s ≠ 0) :
    AnalyticAt ℂ (selbergGammaFactor g h ell) s ∧ selbergGammaFactor g h ell s ≠ 0 := by
  have hre1 : -1 < s.re := by linarith
  have hbase_den_ne : barnesG s * barnesG (1 + s) ≠ 0 := by
    rw [barnesG_eq_mul_barnesGZero s]
    exact mul_ne_zero (mul_ne_zero hs0 (barnesGZero_ne_zero_of_neg_one_lt_re hre1))
      (barnesG_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith))
  have hbase_an : AnalyticAt ℂ selbergBaseFactor s :=
    ((analyticOnNhd_univ_iff_differentiable.mpr differentiable_twoPi_cpow) s trivial).div
      ((analyticOnNhd_univ_iff_differentiable.mpr
        (differentiable_barnesG.mul
          (differentiable_barnesG.comp (differentiable_const 1 |>.add differentiable_id))))
        s trivial) hbase_den_ne
  have hbase_ne : selbergBaseFactor s ≠ 0 := div_ne_zero (twoPi_cpow_ne_zero s) hbase_den_ne
  have hpar := analyticAt_and_ne_zero_parabolic hre
  have hprod := analyticAt_and_ne_zero_ellipticProd hell hre1
  have hbase_pow_an := analyticAt_zpow hbase_an hbase_ne (2 - 2 * (g : ℤ) - (h : ℤ))
  have hpar_pow_an : AnalyticAt ℂ (fun z : ℂ ↦ selbergParabolicFactor z ^ h) s := by
    simpa only [zpow_natCast] using analyticAt_zpow hpar.1 hpar.2 (h : ℤ)
  exact ⟨(hbase_pow_an.mul hpar_pow_an).mul hprod.1,
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hbase_ne) (pow_ne_zero h hpar.2)) hprod.2⟩

/-- `selbergGammaFactor g h ell` does not vanish identically anywhere (its meromorphic order is
finite at every point). -/
theorem meromorphicOrderAt_selbergGammaFactor_ne_top {g h : ℕ} {ell : List ℕ}
    (hell : ∀ m ∈ ell, 2 ≤ m) (s : ℂ) :
    meromorphicOrderAt (selbergGammaFactor g h ell) s ≠ ⊤ := by
  have h1 := analyticAt_and_ne_zero_selbergGammaFactor (g := g) (h := h) hell
    (by norm_num) one_ne_zero
  have hord1 : meromorphicOrderAt (selbergGammaFactor g h ell) 1 ≠ ⊤ := by
    rw [h1.1.meromorphicOrderAt_eq, h1.1.analyticOrderAt_eq_zero.mpr h1.2]
    exact WithTop.coe_ne_top
  have hm := meromorphicOn_univ.mpr (meromorphic_selbergGammaFactor g h ell)
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) hord1

private lemma exists_selbergGammaFactor_zero_cofactor {g h : ℕ} {ell : List ℕ}
    (hell : ∀ m ∈ ell, 2 ≤ m) :
    ∃ F : ℂ → ℂ,
      (∀ᶠ z in 𝓝[≠] 0, selbergGammaFactor g h ell z = z ^ (2 * (g : ℤ) + (h : ℤ) - 2) * F z) ∧
      AnalyticAt ℂ F 0 ∧ F 0 ≠ 0 := by
  let g₀ : ℂ → ℂ := fun z ↦ (2 * (Real.pi : ℂ)) ^ z / (barnesGZero z * barnesG (1 + z))
  have hden_ne : barnesGZero 0 * barnesG (1 + 0) ≠ 0 :=
    mul_ne_zero (barnesGZero_ne_zero_of_neg_one_lt_re (by norm_num))
      (barnesG_ne_zero_of_re_pos (by norm_num))
  have hg₀_an : AnalyticAt ℂ g₀ 0 :=
    ((analyticOnNhd_univ_iff_differentiable.mpr differentiable_twoPi_cpow) 0 trivial).div
      ((analyticOnNhd_univ_iff_differentiable.mpr
        (differentiable_barnesGZero.mul
          (differentiable_barnesG.comp (differentiable_const 1 |>.add differentiable_id))))
        0 trivial) hden_ne
  have hg₀_ne : g₀ 0 ≠ 0 := div_ne_zero (twoPi_cpow_ne_zero 0) hden_ne
  have hpar := analyticAt_and_ne_zero_parabolic (s := 0) (by norm_num)
  have hprod := analyticAt_and_ne_zero_ellipticProd hell (s := 0) (by norm_num)
  let k : ℤ := 2 - 2 * (g : ℤ) - (h : ℤ)
  let F : ℂ → ℂ := fun z ↦
    g₀ z ^ k * selbergParabolicFactor z ^ h *
      (ell.map fun m : ℕ ↦ ellipticGammaFactor m z).prod
  refine ⟨F, ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z _
    have hbase : selbergBaseFactor z = z⁻¹ * g₀ z := by
      rw [selbergBaseFactor_def, barnesG_eq_mul_barnesGZero z]; dsimp only [g₀]; ring
    rw [selbergGammaFactor_def, hbase, mul_zpow, inv_zpow, ← zpow_neg]
    have hnegk : -k = 2 * (g : ℤ) + (h : ℤ) - 2 := by dsimp only [k]; ring
    dsimp only [F]
    rw [show 2 - 2 * (g : ℤ) - (h : ℤ) = k from rfl, hnegk]; ring
  · have hpar_pow_an : AnalyticAt ℂ (fun z : ℂ ↦ selbergParabolicFactor z ^ h) 0 := by
      simpa only [zpow_natCast] using analyticAt_zpow hpar.1 hpar.2 (h : ℤ)
    exact ((analyticAt_zpow hg₀_an hg₀_ne k).mul hpar_pow_an).mul hprod.1
  · exact mul_ne_zero (mul_ne_zero (zpow_ne_zero k hg₀_ne) (pow_ne_zero h hpar.2)) hprod.2

private lemma analyticAt_and_ne_zero_selbergGammaFactor_zero_of_chi_zero {g h : ℕ}
    {ell : List ℕ} (hell : ∀ m ∈ ell, 2 ≤ m) (hchi : 2 - 2 * (g : ℤ) - (h : ℤ) = 0) :
    AnalyticAt ℂ (selbergGammaFactor g h ell) 0 ∧ selbergGammaFactor g h ell 0 ≠ 0 := by
  have heq : selbergGammaFactor g h ell = fun z : ℂ ↦
      selbergParabolicFactor z ^ h * (ell.map fun m : ℕ ↦ ellipticGammaFactor m z).prod :=
    funext fun z ↦ by rw [selbergGammaFactor_def, hchi, zpow_zero, one_mul]
  have hpar := analyticAt_and_ne_zero_parabolic (s := 0) (by norm_num)
  have hprod := analyticAt_and_ne_zero_ellipticProd hell (s := 0) (by norm_num)
  have hpar_pow_an : AnalyticAt ℂ (fun z : ℂ ↦ selbergParabolicFactor z ^ h) 0 := by
    simpa only [zpow_natCast] using analyticAt_zpow hpar.1 hpar.2 (h : ℤ)
  rw [heq]
  exact ⟨hpar_pow_an.mul hprod.1, mul_ne_zero (pow_ne_zero h hpar.2) hprod.2⟩

/-- At $s = 0$, `selbergGammaFactor g h ell` has meromorphic order $2g + h - 2$. -/
theorem meromorphicOrderAt_selbergGammaFactor_zero {g h : ℕ} {ell : List ℕ}
    (hell : ∀ m ∈ ell, 2 ≤ m) :
    meromorphicOrderAt (selbergGammaFactor g h ell) 0 =
      ((2 * (g : ℤ) + (h : ℤ) - 2 : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (meromorphic_selbergGammaFactor g h ell 0)]
  obtain ⟨F, hsplit, hF_an, hF_ne⟩ := exists_selbergGammaFactor_zero_cofactor (g := g) (h := h) hell
  refine ⟨F, hF_an, hF_ne, ?_⟩
  filter_upwards [hsplit] with z hz
  rw [hz, sub_zero, smul_eq_mul]

/-- Conjugation symmetry of `selbergGammaFactor g h ell`. -/
theorem selbergGammaFactor_conj (g h : ℕ) (ell : List ℕ) (s : ℂ) :
    selbergGammaFactor g h ell (conj s) = conj (selbergGammaFactor g h ell s) := by
  have h1s : 1 + conj s = conj (1 + s) := by simp [map_add, map_one]
  have hbase : selbergBaseFactor (conj s) = conj (selbergBaseFactor s) := by
    rw [selbergBaseFactor_def, selbergBaseFactor_def,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ofReal_cpow_conj (by positivity), h1s, barnesG_conj, barnesG_conj, map_div₀, map_mul]
  have hpar : selbergParabolicFactor (conj s) = conj (selbergParabolicFactor s) := by
    rw [selbergParabolicFactor_def, selbergParabolicFactor_def,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ofReal_cpow_conj (by norm_num),
      show (1 / ((2 : ℝ) : ℂ) + conj s) = conj (1 / ((2 : ℝ) : ℂ) + s) by
        simp only [map_add, map_div₀, map_one, Complex.conj_ofReal],
      Complex.Gamma_conj, map_mul]
  have hell_fac (m : ℕ) : ellipticGammaFactor m (conj s) = conj (ellipticGammaFactor m s) := by
    rw [ellipticGammaFactor_def, ellipticGammaFactor_def]
    have hsm : conj s / (m : ℂ) = conj (s / (m : ℂ)) := by simp [map_div₀, map_natCast]
    have h1sm : 1 + conj s / (m : ℂ) = conj (1 + s / (m : ℂ)) := by
      rw [hsm]; simp [map_add, map_one]
    have hprod : (∏ r ∈ Finset.Ico 1 m,
        (barnesG ((conj s + (r : ℂ)) / (m : ℂ)) *
          barnesG (1 + (conj s + (r : ℂ)) / (m : ℂ)))) =
        conj (∏ r ∈ Finset.Ico 1 m,
          (barnesG ((s + (r : ℂ)) / (m : ℂ)) *
            barnesG (1 + (s + (r : ℂ)) / (m : ℂ)))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hsr : (conj s + (r : ℂ)) / (m : ℂ) = conj ((s + (r : ℂ)) / (m : ℂ)) := by
        simp [map_div₀, map_add, map_natCast]
      have h1sr : 1 + (conj s + (r : ℂ)) / (m : ℂ) = conj (1 + (s + (r : ℂ)) / (m : ℂ)) := by
        rw [hsr]; simp [map_add, map_one]
      rw [h1sr, hsr, barnesG_conj, barnesG_conj, map_mul]
    rw [h1s, h1sm, hsm, hprod, barnesGZero_conj, barnesG_conj, barnesGZero_conj, barnesG_conj,
      map_div₀, map_mul, map_mul, map_mul]
  have hprod : (ell.map fun m : ℕ ↦ ellipticGammaFactor m (conj s)).prod =
      conj ((ell.map fun m : ℕ ↦ ellipticGammaFactor m s).prod) := by
    induction ell with
    | nil => simp
    | cons m tl ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]; rw [hell_fac, ih]
  rw [selbergGammaFactor_def, selbergGammaFactor_def, hbase, hpar, hprod, map_mul, map_mul,
    map_zpow₀, map_pow]

/-! ### Logarithmic-derivative reflection identities -/

private lemma tan_pi_sub_half (u : ℂ) :
    Complex.tan ((Real.pi : ℂ) * (u - 1 / 2)) = -Complex.cot ((Real.pi : ℂ) * u) := by
  rw [Complex.tan_eq_sin_div_cos, Complex.cot,
    show (Real.pi : ℂ) * (u - 1 / 2) = (Real.pi : ℂ) * u - (Real.pi : ℂ) / 2 by ring,
    Complex.sin_sub_pi_div_two, Complex.cos_sub_pi_div_two, neg_div]

private lemma barnesG_ne_zero_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : barnesG w ≠ 0 := fun h0 ↦ by
  obtain ⟨k, hk⟩ := (barnesG_eq_zero_iff w).mp h0; exact hw (by rw [hk]; simp)

private lemma barnesGZero_ne_zero_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : barnesGZero w ≠ 0 :=
  fun h0 ↦ barnesG_ne_zero_of_im_ne_zero hw (by rw [barnesG_eq_mul_barnesGZero, h0, mul_zero])

private lemma add_div_nat_im_ne_zero {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : w.im ≠ 0) (r : ℕ) :
    ((w + (r : ℂ)) / (m : ℂ)).im ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im, Complex.add_im,
    Complex.natCast_im, add_zero]
  exact div_ne_zero hw hm_pos.ne'

private lemma sum_range_cast {m : ℕ} (hm : 1 ≤ m) :
    (∑ r ∈ Finset.range m, (r : ℂ)) = (m : ℂ) * ((m : ℂ) - 1) / 2 := by
  have hcast : ((∑ r ∈ Finset.range m, r : ℕ) : ℂ) = ((m * (m - 1) / 2 : ℕ) : ℂ) := by
    rw [Finset.sum_range_id]
  rw [Nat.cast_sum] at hcast
  rw [hcast, Nat.cast_div (Nat.even_mul_pred_self m).two_dvd (by norm_num), Nat.cast_mul,
    Nat.cast_sub hm]
  push_cast; ring

private lemma logDeriv_const_cpow {c : ℂ} (hc : c ≠ 0) (v : ℂ) :
    logDeriv (fun z : ℂ ↦ c ^ z) v = Complex.log c := by
  have hcp : (fun z : ℂ ↦ c ^ z) = fun z : ℂ ↦ Complex.exp (Complex.log c * z) :=
    funext (Complex.cpow_def_of_ne_zero hc)
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.log c * z))
      (Complex.exp (Complex.log c * v) * Complex.log c) v := by
    simpa using ((hasDerivAt_id v).const_mul (Complex.log c)).cexp
  rw [hcp, logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

private lemma differentiableAt_and_ne_zero_base_of_im_ne_zero {v : ℂ} (hv : v.im ≠ 0) :
    DifferentiableAt ℂ selbergBaseFactor v ∧ selbergBaseFactor v ≠ 0 := by
  have hden_ne : barnesG v * barnesG (1 + v) ≠ 0 :=
    mul_ne_zero (barnesG_ne_zero_of_im_ne_zero hv)
      (barnesG_ne_zero_of_im_ne_zero (by simpa using hv))
  have hden_d : DifferentiableAt ℂ (fun w : ℂ ↦ barnesG w * barnesG (1 + w)) v :=
    (differentiable_barnesG v).mul ((differentiable_barnesG (1 + v)).comp v
      (differentiableAt_const 1 |>.add differentiableAt_fun_id))
  exact ⟨(differentiable_twoPi_cpow v).div hden_d hden_ne,
    div_ne_zero (twoPi_cpow_ne_zero v) hden_ne⟩

private lemma logDeriv_selbergBaseFactor_ratio {u : ℂ} (hu : ∀ n : ℤ, u ≠ n) :
    logDeriv (fun z : ℂ ↦ selbergBaseFactor (1 - z) / selbergBaseFactor z) u =
      -(Real.pi : ℂ) * (2 * u - 1) * Complex.cot ((Real.pi : ℂ) * u) := by
  have hu_nat : ∀ m : ℕ, u ≠ -(m : ℂ) := fun m hm ↦ hu (-m) (by push_cast; exact hm)
  have h1u_nat : ∀ m : ℕ, 1 - u ≠ -(m : ℂ) := fun m hm ↦
    hu (m + 1) (by push_cast; linear_combination -hm)
  have hbase_ld (v : ℂ) (hv : ∀ m : ℕ, v ≠ -(m : ℂ)) :
      DifferentiableAt ℂ selbergBaseFactor v ∧ selbergBaseFactor v ≠ 0 ∧
        logDeriv selbergBaseFactor v = (2 * v - 1) * (1 - Complex.digamma v) := by
    have hGv : barnesG v ≠ 0 := fun h0 ↦ by
      obtain ⟨m, hm⟩ := (barnesG_eq_zero_iff v).mp h0; exact hv m hm
    have hG1v : barnesG (1 + v) ≠ 0 := fun h0 ↦ by
      obtain ⟨m, hm⟩ := (barnesG_eq_zero_iff (1 + v)).mp h0
      cases m with
      | zero => exact hv 1 (by push_cast; linear_combination hm)
      | succ k => exact hv (k + 2) (by push_cast at hm ⊢; linear_combination hm)
    have hden_d : DifferentiableAt ℂ (fun z : ℂ ↦ barnesG z * barnesG (1 + z)) v :=
      (differentiable_barnesG v).mul
        ((differentiable_barnesG (1 + v)).comp v
          (differentiableAt_const 1 |>.add differentiableAt_fun_id))
    refine ⟨(differentiable_twoPi_cpow v).div hden_d (mul_ne_zero hGv hG1v),
      div_ne_zero (twoPi_cpow_ne_zero v) (mul_ne_zero hGv hG1v), ?_⟩
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have heq : selbergBaseFactor = fun z : ℂ ↦
        (2 * (Real.pi : ℂ)) ^ z / (barnesG z * barnesG (1 + z)) := funext selbergBaseFactor_def
    rw [heq, logDeriv_fun_div (f := fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ z)
      (g := fun z : ℂ ↦ barnesG z * barnesG (1 + z)) v
      (twoPi_cpow_ne_zero v) (mul_ne_zero hGv hG1v) (differentiable_twoPi_cpow v) hden_d,
      logDeriv_fun_mul (f := barnesG) (g := fun z : ℂ ↦ barnesG (1 + z)) v hGv hG1v
        (differentiable_barnesG v)
        ((differentiable_barnesG (1 + v)).comp v
          (differentiableAt_const 1 |>.add differentiableAt_fun_id)),
      logDeriv_const_cpow h2pi_ne v,
      logDeriv_fun_comp (f := barnesG) (g := fun z : ℂ ↦ 1 + z)
        (differentiable_barnesG (1 + v))
        (differentiableAt_const (1 : ℂ) |>.add differentiableAt_fun_id)]
    simp [logDeriv_barnesG_add_shift hv]; ring
  have h1 := hbase_ld u hu_nat
  have h2 := hbase_ld (1 - u) h1u_nat
  rw [logDeriv_fun_div (f := fun z : ℂ ↦ selbergBaseFactor (1 - z)) (g := selbergBaseFactor) u
    h2.2.1 h1.2.1 (h2.1.comp u (differentiableAt_const 1 |>.sub differentiableAt_fun_id)) h1.1,
    logDeriv_apply, deriv_comp_const_sub, neg_div, ← logDeriv_apply,
    h2.2.2, h1.2.2, Complex.digamma_one_sub hu]
  ring

private lemma logDeriv_selbergParabolicFactor_ratio {s : ℂ} (hs : s.im ≠ 0) :
    logDeriv (fun z : ℂ ↦ selbergParabolicFactor (1 - z) / selbergParabolicFactor z) s =
      -(2 * Complex.log 2 + Complex.digamma (1 / 2 + s) + Complex.digamma (3 / 2 - s)) := by
  have hnp1 : ∀ k : ℕ, 1 / 2 + s ≠ -(k : ℂ) := fun k hk ↦ by
    have : (1 / 2 + s).im = 0 := by rw [hk]; simp
    simp only [add_im, div_ofNat_im, one_im, zero_div, zero_add] at this; exact hs this
  have hnp2 : ∀ k : ℕ, 1 / 2 + (1 - s) ≠ -(k : ℂ) := fun k hk ↦ by
    have : (1 / 2 + (1 - s)).im = 0 := by rw [hk]; simp
    simp only [add_im, div_ofNat_im, one_im, sub_im, zero_div, zero_add, zero_sub,
      neg_eq_zero] at this
    exact hs this
  have hpar_ld (v : ℂ) (hv : ∀ k : ℕ, 1 / 2 + v ≠ -(k : ℂ)) :
      DifferentiableAt ℂ selbergParabolicFactor v ∧ selbergParabolicFactor v ≠ 0 ∧
        logDeriv selbergParabolicFactor v = Complex.log 2 + Complex.digamma (1 / 2 + v) := by
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) v :=
      (analyticAt_natCast_cpow (by norm_num) v).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 / 2 + z)) v :=
      (Complex.differentiableAt_Gamma _ hv).comp v
        (differentiableAt_const _ |>.add differentiableAt_fun_id)
    have hne1 : (2 : ℂ) ^ v ≠ 0 := natCast_cpow_ne_zero (by norm_num) v
    have hne2 : Complex.Gamma (1 / 2 + v) ≠ 0 := Complex.Gamma_ne_zero hv
    refine ⟨hd1.mul hd2, mul_ne_zero hne1 hne2, ?_⟩
    have heq : selbergParabolicFactor = fun z : ℂ ↦ (2 : ℂ) ^ z * Complex.Gamma (1 / 2 + z) :=
      funext selbergParabolicFactor_def
    rw [heq, logDeriv_fun_mul (f := fun z : ℂ ↦ (2 : ℂ) ^ z)
      (g := fun z : ℂ ↦ Complex.Gamma (1 / 2 + z)) v hne1 hne2 hd1 hd2,
      logDeriv_const_cpow (by norm_num) v,
      logDeriv_fun_comp (f := Complex.Gamma) (g := fun z : ℂ ↦ 1 / 2 + z)
        (Complex.differentiableAt_Gamma _ hv)
        (differentiableAt_const _ |>.add differentiableAt_fun_id), Complex.digamma_def]
    simp
  have h1 := hpar_ld s hnp1
  have h2 := hpar_ld (1 - s) hnp2
  rw [logDeriv_fun_div (f := fun z : ℂ ↦ selbergParabolicFactor (1 - z))
    (g := selbergParabolicFactor) s h2.2.1 h1.2.1
    (h2.1.comp s (differentiableAt_const 1 |>.sub differentiableAt_fun_id)) h1.1,
    logDeriv_apply, deriv_comp_const_sub, neg_div, ← logDeriv_apply, h2.2.2, h1.2.2,
    show (1 / 2 : ℂ) + (1 - s) = 3 / 2 - s by ring]
  ring

private lemma ellipticGammaFactor_ratio_eq_base_ratio {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : z.im ≠ 0) :
    ellipticGammaFactor m (1 - z) / ellipticGammaFactor m z =
      (∏ r ∈ Finset.range m,
        selbergBaseFactor (1 - (z + (r : ℂ)) / (m : ℂ)) /
          selbergBaseFactor ((z + (r : ℂ)) / (m : ℂ))) /
        (selbergBaseFactor (1 - z) / selbergBaseFactor z) := by
  have hm0 : 0 < m := by omega
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h_express (w : ℂ) (hw : w.im ≠ 0) :
      ellipticGammaFactor m w =
        (((m : ℂ) * (2 * (Real.pi : ℂ)) ^ (((m : ℂ) - 1) / 2))⁻¹) *
          ((∏ r ∈ Finset.range m, selbergBaseFactor ((w + (r : ℂ)) / (m : ℂ))) /
            selbergBaseFactor w) := by
    have hw0 : w ≠ 0 := fun h0 ↦ hw (by rw [h0, zero_im])
    have hwm_im : (w / (m : ℂ)).im ≠ 0 := by
      simpa using add_div_nat_im_ne_zero hm0 hw 0
    have hsum_exp : (∑ r ∈ Finset.range m, (w + (r : ℂ)) / (m : ℂ)) =
        w + ((m : ℂ) - 1) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, sum_range_cast (by omega)]
      field_simp [hmC]
    have hpow_prod : (∏ r ∈ Finset.range m, (2 * (Real.pi : ℂ)) ^ ((w + (r : ℂ)) / (m : ℂ))) =
        (2 * (Real.pi : ℂ)) ^ (w + ((m : ℂ) - 1) / 2) := by
      rw [← hsum_exp]
      induction Finset.range m using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Complex.cpow_add _ _ h2pi_ne]
    have hsplit_range : (∏ r ∈ Finset.range m,
          (barnesG ((w + (r : ℂ)) / (m : ℂ)) * barnesG (1 + (w + (r : ℂ)) / (m : ℂ)))) =
        (barnesG (w / (m : ℂ)) * barnesG (1 + w / (m : ℂ))) *
          ∏ r ∈ Finset.Ico 1 m,
            (barnesG ((w + (r : ℂ)) / (m : ℂ)) * barnesG (1 + (w + (r : ℂ)) / (m : ℂ))) := by
      have hru : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hru, Finset.prod_insert (by simp)]; simp only [Nat.cast_zero, add_zero]
    have hprod_div : (∏ r ∈ Finset.range m, selbergBaseFactor ((w + (r : ℂ)) / (m : ℂ))) =
        (2 * (Real.pi : ℂ)) ^ (w + ((m : ℂ) - 1) / 2) /
          ((barnesG (w / (m : ℂ)) * barnesG (1 + w / (m : ℂ))) *
            ∏ r ∈ Finset.Ico 1 m,
              (barnesG ((w + (r : ℂ)) / (m : ℂ)) * barnesG (1 + (w + (r : ℂ)) / (m : ℂ)))) := by
      simp_rw [selbergBaseFactor_def]
      rw [Finset.prod_div_distrib, hpow_prod, hsplit_range]
    rw [ellipticGammaFactor_def, hprod_div, selbergBaseFactor_def,
      Complex.cpow_add _ _ h2pi_ne, barnesG_eq_mul_barnesGZero w,
      barnesG_eq_mul_barnesGZero (w / (m : ℂ))]
    have hprod_ne : (∏ r ∈ Finset.Ico 1 m,
        (barnesG ((w + (r : ℂ)) / (m : ℂ)) * barnesG (1 + (w + (r : ℂ)) / (m : ℂ)))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦
        mul_ne_zero (barnesG_ne_zero_of_im_ne_zero (add_div_nat_im_ne_zero hm0 hw r))
          (barnesG_ne_zero_of_im_ne_zero (by simpa using add_div_nat_im_ne_zero hm0 hw r))
    have hG1w : barnesG (1 + w) ≠ 0 := barnesG_ne_zero_of_im_ne_zero (by simpa using hw)
    have hG1wm : barnesG (1 + w / (m : ℂ)) ≠ 0 :=
      barnesG_ne_zero_of_im_ne_zero (by rw [Complex.add_im, Complex.one_im, zero_add]; exact hwm_im)
    field_simp [hmC, hw0, twoPi_cpow_ne_zero w, twoPi_cpow_ne_zero (((m : ℂ) - 1) / 2),
      barnesGZero_ne_zero_of_im_ne_zero hw, barnesGZero_ne_zero_of_im_ne_zero hwm_im,
      hG1w, hG1wm, hprod_ne]
  have h1z_im : (1 - z).im ≠ 0 := by
    simp only [sub_im, one_im, zero_sub, neg_ne_zero]; exact hz
  rw [h_express (1 - z) h1z_im, h_express z hz,
    mul_div_mul_left _ _ (inv_ne_zero (mul_ne_zero hmC (twoPi_cpow_ne_zero _)))]
  have hrefl : (∏ r ∈ Finset.range m, selbergBaseFactor ((1 - z + (r : ℂ)) / (m : ℂ))) =
      ∏ r ∈ Finset.range m, selbergBaseFactor (1 - (z + (r : ℂ)) / (m : ℂ)) := by
    rw [← Finset.prod_range_reflect (fun r ↦ selbergBaseFactor ((1 - z + (r : ℂ)) / (m : ℂ))) m]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrm : r + 1 ≤ m := Finset.mem_range.mp hr
    congr 1
    rw [Nat.cast_sub (by omega : r ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp [hmC]; ring
  rw [hrefl, div_div_div_comm, Finset.prod_div_distrib]

/-! ### General elliptic trigonometric identity for $m \ge 2$ -/

private lemma sin_eq_exp (w : ℂ) :
    Complex.sin w = (Complex.exp (w * I) - Complex.exp (-(w * I))) / (2 * I) := by
  have h1 := Complex.exp_mul_I w
  have h2 := Complex.exp_mul_I (-w)
  rw [Complex.cos_neg, Complex.sin_neg, neg_mul] at h2
  rw [show Complex.exp (w * I) - Complex.exp (-(w * I)) = 2 * I * Complex.sin w by
    linear_combination h1 - h2]
  field_simp [Complex.I_ne_zero]

private lemma cos_eq_exp (w : ℂ) :
    Complex.cos w = (Complex.exp (w * I) + Complex.exp (-(w * I))) / 2 := by
  have h1 := Complex.exp_mul_I w
  have h2 := Complex.exp_mul_I (-w)
  rw [Complex.cos_neg, Complex.sin_neg, neg_mul] at h2
  linear_combination -(h1 + h2) / 2

private lemma cot_eq_exp {w : ℂ} (hw : Complex.exp (2 * w * I) ≠ 1) :
    Complex.cot w = I * (1 + 2 / (Complex.exp (2 * w * I) - 1)) := by
  have he2 : Complex.exp (2 * w * I) = Complex.exp (w * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hne_sub : Complex.exp (w * I) - (Complex.exp (w * I))⁻¹ ≠ 0 := fun h0 ↦ by
    have hmul := congr_arg (fun z : ℂ ↦ z * Complex.exp (w * I)) h0
    simp only [sub_mul, inv_mul_cancel₀ (Complex.exp_ne_zero _), zero_mul] at hmul
    exact hw (by rw [he2, sq]; exact sub_eq_zero.mp hmul)
  rw [Complex.cot, cos_eq_exp, sin_eq_exp, Complex.exp_neg, he2]
  field_simp [Complex.I_ne_zero, Complex.exp_ne_zero _, hne_sub,
    show Complex.exp (w * I) ^ 2 - 1 ≠ 0 by rwa [← he2, sub_ne_zero]]
  ring

private lemma geom_sum_mul_sub_one (a : ℂ) (m : ℕ) :
    (a - 1) * ∑ j ∈ Finset.range m, a ^ j = a ^ m - 1 := by
  rw [Finset.mul_sum]
  have h : (∑ j ∈ Finset.range m, (a - 1) * a ^ j) =
      ∑ j ∈ Finset.range m, (a ^ (j + 1) - a ^ j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']; ring
  rw [h, Finset.sum_range_sub (fun j ↦ a ^ j) m, pow_zero]

private lemma weighted_root_sum {m : ℕ} {w : ℂ} (hm : w ^ m = 1) (hw : w ≠ 1) :
    (w - 1) * ∑ r ∈ Finset.range m, (r : ℂ) * w ^ r = (m : ℂ) := by
  have hsum0 : ∑ r ∈ Finset.range m, w ^ r = 0 := by
    have h := geom_sum_mul_sub_one w m
    rw [hm, sub_self, mul_eq_zero] at h
    exact h.resolve_left (sub_ne_zero.mpr hw)
  have h1 : (w - 1) * ∑ r ∈ Finset.range m, (r : ℂ) * w ^ r =
      (∑ r ∈ Finset.range m, (((r + 1 : ℕ) : ℂ) * w ^ (r + 1) - (r : ℂ) * w ^ r)) -
        w * ∑ r ∈ Finset.range m, w ^ r := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast; rw [pow_succ']; ring
  rw [h1, Finset.sum_range_sub (fun r ↦ (r : ℂ) * w ^ r) m, hsum0, mul_zero, sub_zero,
    Nat.cast_zero, zero_mul, sub_zero, hm, mul_one]

private lemma trig_cot_identity {m : ℕ} (hm : 2 ≤ m) {s : ℂ} (hs : s.im ≠ 0) :
    (1 / (m : ℂ)) * ∑ r ∈ Finset.range m,
        (-(Real.pi : ℂ) * (2 * ((s + (r : ℂ)) / (m : ℂ)) - 1) *
          Complex.cot ((Real.pi : ℂ) * ((s + (r : ℂ)) / (m : ℂ)))) -
      (-(Real.pi : ℂ) * (2 * s - 1) * Complex.cot ((Real.pi : ℂ) * s)) =
      ellipticCKernelTerm m s -
        2 * (Real.pi : ℂ) * (1 - 1 / (m : ℂ)) * (s - 1 / 2) *
          Complex.tan ((Real.pi : ℂ) * (s - 1 / 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set x : ℂ := (Real.pi : ℂ) * s / (m : ℂ)
  set q : ℂ := Complex.exp (2 * x * I)
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) / (m : ℂ) * I)
  have hζm : ζ ^ m = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul,
      show (m : ℂ) * (2 * (Real.pi : ℂ) / (m : ℂ) * I) = 2 * (Real.pi : ℂ) * I by
        field_simp [hmC],
      Complex.exp_two_pi_mul_I]
  have hqm_exp : q ^ m = Complex.exp (2 * ((Real.pi : ℂ) * s) * I) := by
    dsimp only [q, x]; rw [← Complex.exp_nat_mul]; congr 1; field_simp [hmC]
  have hqm_ne : q ^ m ≠ 1 := fun h1 ↦ by
    have hnorm := congr_arg norm h1
    rw [hqm_exp, Complex.norm_exp, norm_one] at hnorm
    have hre0 : (2 * ((Real.pi : ℂ) * s) * I).re = 0 :=
      Real.exp_injective (by rw [hnorm, Real.exp_zero])
    rw [show (2 * ((Real.pi : ℂ) * s) * I).re = -2 * Real.pi * s.im by
      simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
        re_ofNat, im_ofNat, add_zero, mul_im, mul_one]; ring] at hre0
    exact hs ((mul_eq_zero.mp hre0).resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hqm_sub_ne : q ^ m - 1 ≠ 0 := sub_ne_zero.mpr hqm_ne
  have hqr_ne (r : ℕ) : q * ζ ^ r ≠ 1 := fun h1 ↦ hqm_ne <| by
    have hp := congr_arg (fun z : ℂ ↦ z ^ m) h1
    rwa [mul_pow, ← pow_mul, mul_comm r m, pow_mul, hζm, one_pow, mul_one, one_pow] at hp
  have hζj_ne {j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) : ζ ^ j ≠ 1 := fun h1 ↦ by
    dsimp only [ζ] at h1
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2piI : 2 * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hrat : (j : ℂ) / (m : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI <| by
      calc ((j : ℂ) / (m : ℂ)) * (2 * (Real.pi : ℂ) * I)
          = (j : ℂ) * (2 * (Real.pi : ℂ) / (m : ℂ) * I) := by ring
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
    have hreal : (j : ℝ) / (m : ℝ) = (k : ℝ) := by
      have hre := congr_arg Complex.re hrat
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re] at hre
      simpa using hre
    have hk_pos : (0 : ℤ) < k := by
      exact_mod_cast (show (0 : ℝ) < (k : ℝ) by
        rw [← hreal]; exact div_pos (by exact_mod_cast (by omega : 0 < j)) hm_pos)
    have hk_lt : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < 1 by rw [← hreal, div_lt_one hm_pos]; exact_mod_cast hjm)
    omega
  have hinv_expand (r : ℕ) :
      (q * ζ ^ r - 1)⁻¹ = (q ^ m - 1)⁻¹ * ∑ j ∈ Finset.range m, q ^ j * ζ ^ (r * j) := by
    have hsub := geom_sum_mul_sub_one (q * ζ ^ r) m
    rw [mul_pow, ← pow_mul, mul_comm r m, pow_mul, hζm, one_pow, mul_one,
      show ∑ j ∈ Finset.range m, (q * ζ ^ r) ^ j =
          ∑ j ∈ Finset.range m, q ^ j * ζ ^ (r * j) from
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, ← pow_mul]] at hsub
    have hne := sub_ne_zero.mpr (hqr_ne r)
    exact mul_left_cancel₀ hne <| by
      rw [mul_inv_cancel₀ hne, ← mul_assoc, mul_comm (q * ζ ^ r - 1) (q ^ m - 1)⁻¹, mul_assoc,
        hsub, inv_mul_cancel₀ hqm_sub_ne]
  have hcot_r (r : ℕ) :
      Complex.cot (x + (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) =
        I * (1 + 2 * ((q ^ m - 1)⁻¹ * ∑ j ∈ Finset.range m, q ^ j * ζ ^ (r * j))) := by
    have hexp : Complex.exp (2 * (x + (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) * I) = q * ζ ^ r := by
      dsimp only [q, ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    rw [cot_eq_exp (by rw [hexp]; exact hqr_ne r), hexp, div_eq_mul_inv, hinv_expand r]
  have hsum_zero_j {j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) :
      ∑ r ∈ Finset.range m, ζ ^ (r * j) = 0 := by
    have h1 : ∑ r ∈ Finset.range m, ζ ^ (r * j) = ∑ r ∈ Finset.range m, (ζ ^ j) ^ r :=
      Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
    have h2 := geom_sum_mul_sub_one (ζ ^ j) m
    rw [← pow_mul, mul_comm j m, pow_mul, hζm, one_pow, sub_self, mul_eq_zero] at h2
    rw [h1]; exact h2.resolve_left (sub_ne_zero.mpr (hζj_ne hj1 hjm))
  have hlin_zero : ∑ r ∈ Finset.range m, (2 * (r : ℂ) + 1 - (m : ℂ)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_cast (by omega : 1 ≤ m)]
    ring
  have hsplit_sum (f : ℕ → ℂ) : ∑ j ∈ Finset.range m, f j = f 0 + ∑ j ∈ Finset.Ico 1 m, f j := by
    rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  have hcot_sum :
      ∑ r ∈ Finset.range m, Complex.cot (x + (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) =
        (m : ℂ) * Complex.cot ((m : ℂ) * x) := by
    simp_rw [hcot_r, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hdouble : (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range m, q ^ j * ζ ^ (r * j)) = (m : ℂ) := by
      rw [Finset.sum_comm, hsplit_sum]
      have htail : (∑ j ∈ Finset.Ico 1 m, ∑ r ∈ Finset.range m, q ^ j * ζ ^ (r * j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [← Finset.mul_sum, hsum_zero_j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2,
            mul_zero]
      rw [htail, add_zero]
      simp only [pow_zero, mul_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hmx_eq : Complex.exp (2 * ((m : ℂ) * x) * I) = q ^ m := by
      rw [hqm_exp]; dsimp only [x]; congr 1; field_simp [hmC]
    rw [hdouble, cot_eq_exp (by rw [hmx_eq]; exact hqm_ne), hmx_eq]; ring
  have hcot_weighted :
      -(Real.pi : ℂ) / (m : ℂ) ^ 2 *
          ∑ r ∈ Finset.range m, (2 * (r : ℂ) + 1 - (m : ℂ)) *
            Complex.cot (x + (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) =
        ellipticCKernelTerm m s := by
    have hterm_expand :
        (∑ r ∈ Finset.range m, (2 * (r : ℂ) + 1 - (m : ℂ)) *
            Complex.cot (x + (Real.pi : ℂ) * (r : ℂ) / (m : ℂ))) =
          2 * I * (q ^ m - 1)⁻¹ *
            ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range m,
              (2 * (r : ℂ) + 1 - (m : ℂ)) * (q ^ j * ζ ^ (r * j)) := by
      simp_rw [hcot_r]
      have h1 (r : ℕ) : (2 * (r : ℂ) + 1 - (m : ℂ)) *
          (I * (1 + 2 * ((q ^ m - 1)⁻¹ * ∑ j ∈ Finset.range m, q ^ j * ζ ^ (r * j)))) =
          I * (2 * (r : ℂ) + 1 - (m : ℂ)) + 2 * I * (q ^ m - 1)⁻¹ *
            ∑ j ∈ Finset.range m, (2 * (r : ℂ) + 1 - (m : ℂ)) * (q ^ j * ζ ^ (r * j)) := by
        calc (2 * (r : ℂ) + 1 - (m : ℂ)) *
              (I * (1 + 2 * ((q ^ m - 1)⁻¹ * ∑ j ∈ Finset.range m, q ^ j * ζ ^ (r * j))))
            = I * (2 * (r : ℂ) + 1 - (m : ℂ)) + 2 * I * (q ^ m - 1)⁻¹ *
                ((2 * (r : ℂ) + 1 - (m : ℂ)) * ∑ j ∈ Finset.range m, q ^ j * ζ ^ (r * j)) := by ring
          _ = _ := by rw [Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hlin_zero, mul_zero, zero_add]
    have hswap :
        (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range m,
            (2 * (r : ℂ) + 1 - (m : ℂ)) * (q ^ j * ζ ^ (r * j))) =
          ∑ j ∈ Finset.Ico 1 m, q ^ j * (2 * (m : ℂ) / (ζ ^ j - 1)) := by
      rw [Finset.sum_comm, hsplit_sum]
      have h0 : ∑ r ∈ Finset.range m, (2 * (r : ℂ) + 1 - (m : ℂ)) * (q ^ 0 * ζ ^ (r * 0)) = 0 := by
        simpa only [pow_zero, mul_zero, mul_one] using hlin_zero
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
      have hw : (ζ ^ j) ^ m = 1 := by rw [← pow_mul, mul_comm j m, pow_mul, hζm, one_pow]
      have hw1 : ζ ^ j ≠ 1 := hζj_ne hj1 hjm
      have hws' : ∑ r ∈ Finset.range m, (r : ℂ) * (ζ ^ j) ^ r = (m : ℂ) / (ζ ^ j - 1) := by
        rw [← weighted_root_sum hw hw1]; field_simp [sub_ne_zero.mpr hw1]
      have hz0 : ∑ r ∈ Finset.range m, (ζ ^ j) ^ r = 0 := by
        rw [← hsum_zero_j hj1 hjm]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
      have hsep : (∑ r ∈ Finset.range m, (2 * (r : ℂ) + 1 - (m : ℂ)) * (ζ ^ j) ^ r) =
          2 * (∑ r ∈ Finset.range m, (r : ℂ) * (ζ ^ j) ^ r) +
            (1 - (m : ℂ)) * ∑ r ∈ Finset.range m, (ζ ^ j) ^ r := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      calc ∑ r ∈ Finset.range m, (2 * (r : ℂ) + 1 - (m : ℂ)) * (q ^ j * ζ ^ (r * j))
          = q ^ j * ∑ r ∈ Finset.range m, (2 * (r : ℂ) + 1 - (m : ℂ)) * (ζ ^ j) ^ r := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm r j]; ring
        _ = q ^ j * (2 * (m : ℂ) / (ζ ^ j - 1)) := by
            rw [hsep, hz0, mul_zero, add_zero, hws']; ring
    rw [hterm_expand, hswap]
    have hlhs_simp :
        -(Real.pi : ℂ) / (m : ℂ) ^ 2 *
            (2 * I * (q ^ m - 1)⁻¹ * ∑ j ∈ Finset.Ico 1 m, q ^ j * (2 * (m : ℂ) / (ζ ^ j - 1))) =
          ((Real.pi : ℂ) / (m : ℂ)) *
            ((-4 * I / (q ^ m - 1)) * ∑ j ∈ Finset.Ico 1 m, q ^ j / (ζ ^ j - 1)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hmC]; ring
    set u : ℂ := Complex.exp (x * I)
    set v : ℂ := Complex.exp ((Real.pi : ℂ) / (m : ℂ) * I)
    have hu2 : u ^ 2 = q := by
      dsimp only [u, q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hv2 : v ^ 2 = ζ := by
      dsimp only [v, ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hrhs_term (j : ℕ) (hj : j ∈ Finset.Ico 1 m) :
        ((Real.pi : ℂ) / ((m : ℂ) * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ))) *
            (Complex.cos ((Real.pi : ℂ) * (2 * (j : ℂ) / (m : ℂ) - 1) * (s - 1 / 2)) /
              Complex.cos ((Real.pi : ℂ) * (s - 1 / 2))) =
          ((Real.pi : ℂ) / (m : ℂ)) * ((-2 * I / (q ^ m - 1)) *
            (q ^ j / (ζ ^ j - 1) - q ^ (m - j) * ζ ^ j / (ζ ^ j - 1))) := by
      have ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
      have hum_ne : u ^ m ≠ 0 := pow_ne_zero m (Complex.exp_ne_zero _)
      have hvj_ne : v ^ j ≠ 0 := pow_ne_zero j (Complex.exp_ne_zero _)
      have hsin_j : (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) =
          (ζ ^ j - 1) / (2 * I * v ^ j) := by
        rw [show (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ) =
            Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (m : ℂ)) by simp [Complex.ofReal_sin],
          sin_eq_exp, Complex.exp_neg,
          show Complex.exp ((Real.pi : ℂ) * (j : ℂ) / (m : ℂ) * I) = v ^ j by
            dsimp only [v]; rw [← Complex.exp_nat_mul]; congr 1; ring,
          ← hv2, ← pow_mul, show 2 * j = j + j by omega, pow_add]
        field_simp [Complex.I_ne_zero, hvj_ne]
      have hcos_s : Complex.cos ((Real.pi : ℂ) * (s - 1 / 2)) = (q ^ m - 1) / (2 * I * u ^ m) := by
        rw [show (Real.pi : ℂ) * (s - 1 / 2) = (Real.pi : ℂ) * s - (Real.pi : ℂ) / 2 by ring,
          Complex.cos_sub_pi_div_two, sin_eq_exp, Complex.exp_neg,
          show Complex.exp ((Real.pi : ℂ) * s * I) = u ^ m by
            dsimp only [u, x]; rw [← Complex.exp_nat_mul]; congr 1; field_simp [hmC],
          ← hu2, ← pow_mul, show 2 * m = m + m by omega, pow_add]
        field_simp [Complex.I_ne_zero, hum_ne]
      set α : ℂ := (2 * (j : ℂ) - (m : ℂ)) * x - (Real.pi : ℂ) * (j : ℂ) / (m : ℂ)
      have hcos_num : Complex.cos ((Real.pi : ℂ) * (2 * (j : ℂ) / (m : ℂ) - 1) * (s - 1 / 2)) =
          I * (Complex.exp (α * I) - Complex.exp (-(α * I))) / 2 := by
        rw [show (Real.pi : ℂ) * (2 * (j : ℂ) / (m : ℂ) - 1) * (s - 1 / 2) =
            α + (Real.pi : ℂ) / 2 by dsimp only [α, x]; field_simp [hmC]; ring,
          Complex.cos_add_pi_div_two, sin_eq_exp]
        field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      have hex_plus : Complex.exp (α * I) * (u ^ m * v ^ j) = q ^ j := by
        dsimp only [α, u, v, q]
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_nat_mul]
        congr 1; ring
      have hex_minus : Complex.exp (-(α * I)) * (u ^ m * v ^ j) = q ^ (m - j) * ζ ^ j := by
        dsimp only [α, u, v, q, ζ]
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
          Nat.cast_sub (le_of_lt hjm)]
        congr 1; ring
      have hcos_eq : Complex.cos ((Real.pi : ℂ) * (2 * (j : ℂ) / (m : ℂ) - 1) * (s - 1 / 2)) =
          I * (q ^ j - q ^ (m - j) * ζ ^ j) / (2 * (u ^ m * v ^ j)) := by
        have hmul : Complex.cos ((Real.pi : ℂ) * (2 * (j : ℂ) / (m : ℂ) - 1) * (s - 1 / 2)) *
            (u ^ m * v ^ j) = I * (q ^ j - q ^ (m - j) * ζ ^ j) / 2 := by
          rw [hcos_num, div_mul_eq_mul_div, mul_assoc, sub_mul, hex_plus, hex_minus]
        rw [← div_div, ← hmul, mul_div_cancel_right₀ _ (mul_ne_zero hum_ne hvj_ne)]
      rw [hsin_j, hcos_s, hcos_eq]
      field_simp [hmC, Complex.I_ne_zero, hum_ne, hvj_ne, hqm_sub_ne,
        sub_ne_zero.mpr (hζj_ne hj1 hjm)]
      rw [Complex.I_sq]; ring
    have hrhs_refl : (∑ j ∈ Finset.Ico 1 m, q ^ (m - j) * ζ ^ j / (ζ ^ j - 1)) =
        -(∑ j ∈ Finset.Ico 1 m, q ^ j / (ζ ^ j - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ m - j)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hj; omega,
          by have := Finset.mem_Ico.mp hj; omega⟩)
        (fun a ha b hb _ ↦ by
          have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
        (fun j hj ↦ ⟨m - j, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hj; omega,
          by have := Finset.mem_Ico.mp hj; omega⟩, by have := Finset.mem_Ico.mp hj; omega⟩)
        (fun j hj ↦ ?_)
      have ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
      have hprodζ : ζ ^ (m - j) * ζ ^ j = 1 := by
        rw [← pow_add, show m - j + j = m by omega, hζm]
      rw [← neg_div, div_eq_div_iff (sub_ne_zero.mpr (hζj_ne hj1 hjm))
        (sub_ne_zero.mpr (hζj_ne (by omega) (by omega)))]
      linear_combination q ^ (m - j) * hprodζ
    rw [hlhs_simp, ellipticCKernelTerm_def, Finset.sum_congr rfl hrhs_term, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, hrhs_refl]; ring
  have hsum_split :
      (1 / (m : ℂ)) * ∑ r ∈ Finset.range m,
          (-(Real.pi : ℂ) * (2 * ((s + (r : ℂ)) / (m : ℂ)) - 1) *
            Complex.cot ((Real.pi : ℂ) * ((s + (r : ℂ)) / (m : ℂ)))) =
        -(Real.pi : ℂ) * (2 * s - 1) / (m : ℂ) ^ 2 *
            ∑ r ∈ Finset.range m, Complex.cot (x + (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) +
          -(Real.pi : ℂ) / (m : ℂ) ^ 2 *
            ∑ r ∈ Finset.range m, (2 * (r : ℂ) + 1 - (m : ℂ)) *
              Complex.cot (x + (Real.pi : ℂ) * (r : ℂ) / (m : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (Real.pi : ℂ) * ((s + (r : ℂ)) / (m : ℂ)) = x + (Real.pi : ℂ) * (r : ℂ) / (m : ℂ) by
      dsimp only [x]; ring]
    field_simp [hmC]; ring
  rw [hsum_split, hcot_sum, hcot_weighted,
    show (m : ℂ) * x = (Real.pi : ℂ) * s by dsimp only [x]; field_simp [hmC], tan_pi_sub_half]
  field_simp [hmC]; ring

private lemma logDeriv_ellipticGammaFactor_ratio {m : ℕ} (hm : 2 ≤ m) {s : ℂ} (hs : s.im ≠ 0) :
    logDeriv (fun z : ℂ ↦ ellipticGammaFactor m (1 - z) / ellipticGammaFactor m z) s =
      ellipticCKernelTerm m s -
        2 * (Real.pi : ℂ) * (1 - 1 / (m : ℂ)) * (s - 1 / 2) *
          Complex.tan ((Real.pi : ℂ) * (s - 1 / 2)) := by
  have hev : (fun z : ℂ ↦ ellipticGammaFactor m (1 - z) / ellipticGammaFactor m z) =ᶠ[𝓝 s]
      fun z : ℂ ↦ (∏ r ∈ Finset.range m,
        selbergBaseFactor (1 - (z + (r : ℂ)) / (m : ℂ)) /
          selbergBaseFactor ((z + (r : ℂ)) / (m : ℂ))) /
        (selbergBaseFactor (1 - z) / selbergBaseFactor z) := by
    filter_upwards [(isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hs] with z hz
    exact ellipticGammaFactor_ratio_eq_base_ratio hm hz
  have hld_eq : logDeriv (fun z : ℂ ↦ ellipticGammaFactor m (1 - z) / ellipticGammaFactor m z) s =
      logDeriv (fun z : ℂ ↦ (∏ r ∈ Finset.range m,
        selbergBaseFactor (1 - (z + (r : ℂ)) / (m : ℂ)) /
          selbergBaseFactor ((z + (r : ℂ)) / (m : ℂ))) /
        (selbergBaseFactor (1 - z) / selbergBaseFactor z)) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hbase_reg (u : ℂ) (hu : u.im ≠ 0) :
      DifferentiableAt ℂ (fun v : ℂ ↦ selbergBaseFactor (1 - v) / selbergBaseFactor v) u ∧
        selbergBaseFactor (1 - u) / selbergBaseFactor u ≠ 0 ∧ (∀ n : ℤ, u ≠ n) := by
    have h1 := differentiableAt_and_ne_zero_base_of_im_ne_zero hu
    have h2 := differentiableAt_and_ne_zero_base_of_im_ne_zero (v := 1 - u)
      (by simp only [sub_im, one_im, zero_sub, neg_ne_zero]; exact hu)
    exact ⟨(h2.1.comp u (differentiableAt_const 1 |>.sub differentiableAt_fun_id)).div h1.1 h1.2,
      div_ne_zero h2.2 h1.2, fun n hn ↦ hu (by rw [hn]; simp)⟩
  have hfac_reg (r : ℕ) :
      DifferentiableAt ℂ (fun z : ℂ ↦
          selbergBaseFactor (1 - (z + (r : ℂ)) / (m : ℂ)) /
            selbergBaseFactor ((z + (r : ℂ)) / (m : ℂ))) s ∧
        selbergBaseFactor (1 - (s + (r : ℂ)) / (m : ℂ)) /
          selbergBaseFactor ((s + (r : ℂ)) / (m : ℂ)) ≠ 0 ∧
        logDeriv (fun z : ℂ ↦
          selbergBaseFactor (1 - (z + (r : ℂ)) / (m : ℂ)) /
            selbergBaseFactor ((z + (r : ℂ)) / (m : ℂ))) s =
          (1 / (m : ℂ)) * (-(Real.pi : ℂ) * (2 * ((s + (r : ℂ)) / (m : ℂ)) - 1) *
            Complex.cot ((Real.pi : ℂ) * ((s + (r : ℂ)) / (m : ℂ)))) := by
    have hr := hbase_reg ((s + (r : ℂ)) / (m : ℂ)) (add_div_nat_im_ne_zero (by omega) hs r)
    have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ (z + (r : ℂ)) / (m : ℂ)) s :=
      (differentiableAt_fun_id.add_const (r : ℂ)).div_const (m : ℂ)
    refine ⟨by simpa only [Function.comp_def] using DifferentiableAt.comp s hr.1 hlin, hr.2.1, ?_⟩
    rw [logDeriv_fun_comp (f := fun v : ℂ ↦ selbergBaseFactor (1 - v) / selbergBaseFactor v)
      (g := fun z : ℂ ↦ (z + (r : ℂ)) / (m : ℂ)) hr.1 hlin,
      logDeriv_selbergBaseFactor_ratio hr.2.2,
      (((hasDerivAt_id' s).add_const (r : ℂ)).div_const (m : ℂ)).deriv, mul_comm]
  have hs_reg := hbase_reg s hs
  rw [hld_eq, logDeriv_fun_div
    (f := fun z : ℂ ↦ ∏ r ∈ Finset.range m,
      selbergBaseFactor (1 - (z + (r : ℂ)) / (m : ℂ)) /
        selbergBaseFactor ((z + (r : ℂ)) / (m : ℂ)))
    (g := fun z : ℂ ↦ selbergBaseFactor (1 - z) / selbergBaseFactor z)
    s (Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hfac_reg r).2.1) hs_reg.2.1
    (differentiableAt_finset_prod _ _ s fun r _ ↦ (hfac_reg r).1) hs_reg.1,
    logDeriv_fun_prod (fun r _ ↦ (hfac_reg r).2.1) (fun r _ ↦ (hfac_reg r).1),
    logDeriv_selbergBaseFactor_ratio hs_reg.2.2]
  simp_rw [(hfac_reg _).2.2, ← Finset.mul_sum]; exact trig_cot_identity hm hs

private lemma differentiableAt_zpow {f : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ f s)
    (hne : f s ≠ 0) (k : ℤ) : DifferentiableAt ℂ (fun z : ℂ ↦ f z ^ k) s := by
  have hpow (n : ℕ) : DifferentiableAt ℂ (fun z : ℂ ↦ f z ^ n) s := by
    induction n with
    | zero => simp [differentiableAt_const]
    | succ n ih => simp only [pow_succ]; exact ih.mul hf
  cases k with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    rw [show (fun z : ℂ ↦ f z ^ Int.negSucc n) = fun z ↦ (1 : ℂ) / f z ^ (n + 1) from
      funext fun z ↦ by rw [zpow_negSucc, one_div]]
    exact (differentiableAt_const (1 : ℂ)).div (hpow (n + 1)) (pow_ne_zero (n + 1) hne)

private lemma logDeriv_fun_zpow {f : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ f s)
    (hne : f s ≠ 0) (k : ℤ) :
    logDeriv (fun z : ℂ ↦ f z ^ k) s = (k : ℂ) * logDeriv f s := by
  have hpow_d (n : ℕ) : DifferentiableAt ℂ (fun z : ℂ ↦ f z ^ n) s := by
    simpa only [zpow_natCast] using differentiableAt_zpow hf hne (n : ℤ)
  have hpow_ld (n : ℕ) : logDeriv (fun z : ℂ ↦ f z ^ n) s = (n : ℂ) * logDeriv f s := by
    induction n with
    | zero => simp [logDeriv_const]
    | succ n ih =>
      simp_rw [pow_succ]
      rw [logDeriv_fun_mul (f := fun z : ℂ ↦ f z ^ n) (g := f) s
        (pow_ne_zero n hne) hne (hpow_d n) hf, ih]; push_cast; ring
  cases k with
  | ofNat n => simpa using hpow_ld n
  | negSucc n =>
    rw [show (fun z : ℂ ↦ f z ^ Int.negSucc n) = fun z ↦ (1 : ℂ) / f z ^ (n + 1) from
      funext fun z ↦ by rw [zpow_negSucc, one_div],
      logDeriv_fun_div (f := fun _ : ℂ ↦ (1 : ℂ)) (g := fun z ↦ f z ^ (n + 1)) s
        one_ne_zero (pow_ne_zero (n + 1) hne) (differentiableAt_const (1 : ℂ)) (hpow_d (n + 1)),
      logDeriv_const, Pi.zero_apply, zero_sub, hpow_ld (n + 1)]
    push_cast; ring

private lemma logDeriv_selbergGammaFactor_ratio_of_im_ne_zero {g h : ℕ} {ell : List ℕ}
    (hell : ∀ m ∈ ell, 2 ≤ m) {s : ℂ} (hs : s.im ≠ 0) :
    logDeriv (fun z : ℂ ↦ selbergGammaFactor g h ell (1 - z) / selbergGammaFactor g h ell z) s =
      -selbergTraceKernel g h ell s := by
  have h1s_im : (1 - s).im ≠ 0 := by
    simp only [sub_im, one_im, zero_sub, neg_ne_zero]; exact hs
  have hpar_d_ne (v : ℂ) (hv : v.im ≠ 0) :
      DifferentiableAt ℂ selbergParabolicFactor v ∧ selbergParabolicFactor v ≠ 0 := by
    have hnp : ∀ k : ℕ, 1 / 2 + v ≠ -(k : ℂ) := fun k hk ↦ by
      have : (1 / 2 + v).im = 0 := by rw [hk]; simp
      simp only [add_im, div_ofNat_im, one_im, zero_div, zero_add] at this; exact hv this
    exact ⟨(analyticAt_natCast_cpow (by norm_num) v).differentiableAt.mul
        ((Complex.differentiableAt_Gamma _ hnp).comp v
          (differentiableAt_const _ |>.add differentiableAt_fun_id)),
      mul_ne_zero (natCast_cpow_ne_zero (by norm_num) v) (Complex.Gamma_ne_zero hnp)⟩
  have hell_d_ne (m : ℕ) (hm : 2 ≤ m) (v : ℂ) (hv : v.im ≠ 0) :
      DifferentiableAt ℂ (ellipticGammaFactor m) v ∧ ellipticGammaFactor m v ≠ 0 := by
    have hm0 : 0 < m := by omega
    have hvm : (v / (m : ℂ)).im ≠ 0 := by simpa using add_div_nat_im_ne_zero hm0 hv 0
    have hden_ne : (barnesGZero (v / (m : ℂ)) * barnesG (1 + v / (m : ℂ))) *
        (∏ r ∈ Finset.Ico 1 m,
          (barnesG ((v + (r : ℂ)) / (m : ℂ)) * barnesG (1 + (v + (r : ℂ)) / (m : ℂ)))) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (barnesGZero_ne_zero_of_im_ne_zero hvm)
          (barnesG_ne_zero_of_im_ne_zero (by simpa using hvm)))
        (Finset.prod_ne_zero_iff.mpr fun r _ ↦
          mul_ne_zero (barnesG_ne_zero_of_im_ne_zero (add_div_nat_im_ne_zero hm0 hv r))
            (barnesG_ne_zero_of_im_ne_zero (by simpa using add_div_nat_im_ne_zero hm0 hv r)))
    have hnum_ne : barnesGZero v * barnesG (1 + v) ≠ 0 :=
      mul_ne_zero (barnesGZero_ne_zero_of_im_ne_zero hv)
        (barnesG_ne_zero_of_im_ne_zero (by simpa using hv))
    exact ⟨((differentiable_ellipticGamma_parts m).1 v).div
        ((differentiable_ellipticGamma_parts m).2 v) hden_ne, div_ne_zero hnum_ne hden_ne⟩
  have hprod_ratio (L : List ℕ) (hL : ∀ m ∈ L, 2 ≤ m) :
      DifferentiableAt ℂ (fun z : ℂ ↦
        (L.map fun m : ℕ ↦ ellipticGammaFactor m (1 - z)).prod /
          (L.map fun m : ℕ ↦ ellipticGammaFactor m z).prod) s ∧
      ((L.map fun m : ℕ ↦ ellipticGammaFactor m (1 - s)).prod /
          (L.map fun m : ℕ ↦ ellipticGammaFactor m s).prod) ≠ 0 ∧
      logDeriv (fun z : ℂ ↦
        (L.map fun m : ℕ ↦ ellipticGammaFactor m (1 - z)).prod /
          (L.map fun m : ℕ ↦ ellipticGammaFactor m z).prod) s =
        (L.map fun m : ℕ ↦ ellipticCKernelTerm m s).sum -
          2 * (Real.pi : ℂ) * ((L.map fun m : ℕ ↦ (1 - 1 / (m : ℂ))).sum) *
            (s - 1 / 2) * Complex.tan ((Real.pi : ℂ) * (s - 1 / 2)) := by
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, div_one, List.sum_nil]
      exact ⟨differentiableAt_const (1 : ℂ), one_ne_zero, by simp [logDeriv_const]⟩
    | cons m tl ih =>
      have hm := hL m List.mem_cons_self
      have htl := ih (fun k hk ↦ hL k (List.mem_cons_of_mem m hk))
      have hm_s := hell_d_ne m hm s hs
      have hm_1s := hell_d_ne m hm (1 - s) h1s_im
      have hm_rat_d : DifferentiableAt ℂ
          (fun z : ℂ ↦ ellipticGammaFactor m (1 - z) / ellipticGammaFactor m z) s :=
        (hm_1s.1.comp s (differentiableAt_const 1 |>.sub differentiableAt_fun_id)).div hm_s.1 hm_s.2
      have hm_rat_ne : ellipticGammaFactor m (1 - s) / ellipticGammaFactor m s ≠ 0 :=
        div_ne_zero hm_1s.2 hm_s.2
      have hsplit : (fun z : ℂ ↦
          ((m :: tl).map fun k : ℕ ↦ ellipticGammaFactor k (1 - z)).prod /
            ((m :: tl).map fun k : ℕ ↦ ellipticGammaFactor k z).prod) =
          fun z : ℂ ↦ (ellipticGammaFactor m (1 - z) / ellipticGammaFactor m z) *
            ((tl.map fun k : ℕ ↦ ellipticGammaFactor k (1 - z)).prod /
              (tl.map fun k : ℕ ↦ ellipticGammaFactor k z).prod) :=
        funext fun z ↦ by simp only [List.map_cons, List.prod_cons]; ring
      rw [hsplit, congr_fun hsplit s]
      refine ⟨hm_rat_d.mul htl.1, mul_ne_zero hm_rat_ne htl.2.1, ?_⟩
      rw [logDeriv_fun_mul
        (f := fun z : ℂ ↦ ellipticGammaFactor m (1 - z) / ellipticGammaFactor m z)
        (g := fun z : ℂ ↦ (tl.map fun k : ℕ ↦ ellipticGammaFactor k (1 - z)).prod /
          (tl.map fun k : ℕ ↦ ellipticGammaFactor k z).prod)
        s hm_rat_ne htl.2.1 hm_rat_d htl.1,
        logDeriv_ellipticGammaFactor_ratio hm hs, htl.2.2]
      simp only [List.map_cons, List.sum_cons]; ring
  let k : ℤ := 2 - 2 * (g : ℤ) - (h : ℤ)
  have hbase_s := differentiableAt_and_ne_zero_base_of_im_ne_zero hs
  have hbase_1s := differentiableAt_and_ne_zero_base_of_im_ne_zero h1s_im
  have hbase_r_d : DifferentiableAt ℂ
      (fun z : ℂ ↦ selbergBaseFactor (1 - z) / selbergBaseFactor z) s :=
    (hbase_1s.1.comp s (differentiableAt_const 1 |>.sub differentiableAt_fun_id)).div
      hbase_s.1 hbase_s.2
  have hbase_r_ne : selbergBaseFactor (1 - s) / selbergBaseFactor s ≠ 0 :=
    div_ne_zero hbase_1s.2 hbase_s.2
  have hbase_pow_d := differentiableAt_zpow hbase_r_d hbase_r_ne k
  have hpar_r_d : DifferentiableAt ℂ
      (fun z : ℂ ↦ selbergParabolicFactor (1 - z) / selbergParabolicFactor z) s :=
    ((hpar_d_ne (1 - s) h1s_im).1.comp s
      (differentiableAt_const 1 |>.sub differentiableAt_fun_id)).div
      (hpar_d_ne s hs).1 (hpar_d_ne s hs).2
  have hpar_r_ne : selbergParabolicFactor (1 - s) / selbergParabolicFactor s ≠ 0 :=
    div_ne_zero (hpar_d_ne (1 - s) h1s_im).2 (hpar_d_ne s hs).2
  have hpar_pow_d : DifferentiableAt ℂ
      (fun z : ℂ ↦ (selbergParabolicFactor (1 - z) / selbergParabolicFactor z) ^ h) s := by
    simpa only [zpow_natCast] using differentiableAt_zpow hpar_r_d hpar_r_ne (h : ℤ)
  have hpr := hprod_ratio ell hell
  have hsplit : (fun z : ℂ ↦ selbergGammaFactor g h ell (1 - z) / selbergGammaFactor g h ell z) =
      fun z : ℂ ↦ ((selbergBaseFactor (1 - z) / selbergBaseFactor z) ^ k *
        (selbergParabolicFactor (1 - z) / selbergParabolicFactor z) ^ h) *
        ((ell.map fun m : ℕ ↦ ellipticGammaFactor m (1 - z)).prod /
          (ell.map fun m : ℕ ↦ ellipticGammaFactor m z).prod) :=
    funext fun z ↦ by
      simp only [selbergGammaFactor_def, show 2 - 2 * (g : ℤ) - (h : ℤ) = k from rfl,
        div_zpow, div_pow]; ring
  rw [hsplit,
    logDeriv_fun_mul
      (f := fun z : ℂ ↦ (selbergBaseFactor (1 - z) / selbergBaseFactor z) ^ k *
        (selbergParabolicFactor (1 - z) / selbergParabolicFactor z) ^ h)
      (g := fun z : ℂ ↦ (ell.map fun m : ℕ ↦ ellipticGammaFactor m (1 - z)).prod /
        (ell.map fun m : ℕ ↦ ellipticGammaFactor m z).prod)
      s (mul_ne_zero (zpow_ne_zero k hbase_r_ne) (pow_ne_zero h hpar_r_ne))
      hpr.2.1 (hbase_pow_d.mul hpar_pow_d) hpr.1,
    logDeriv_fun_mul
      (f := fun z : ℂ ↦ (selbergBaseFactor (1 - z) / selbergBaseFactor z) ^ k)
      (g := fun z : ℂ ↦ (selbergParabolicFactor (1 - z) / selbergParabolicFactor z) ^ h)
      s (zpow_ne_zero k hbase_r_ne) (pow_ne_zero h hpar_r_ne) hbase_pow_d hpar_pow_d,
    logDeriv_fun_zpow hbase_r_d hbase_r_ne k,
    show logDeriv (fun z : ℂ ↦ (selbergParabolicFactor (1 - z) / selbergParabolicFactor z) ^ h) s =
        (h : ℂ) * logDeriv (fun z : ℂ ↦ selbergParabolicFactor (1 - z) /
          selbergParabolicFactor z) s by
      simpa only [zpow_natCast, Int.cast_natCast] using
        logDeriv_fun_zpow hpar_r_d hpar_r_ne (h : ℤ),
    logDeriv_selbergBaseFactor_ratio (fun n hn ↦ hs (by rw [hn]; simp)),
    logDeriv_selbergParabolicFactor_ratio hs, hpr.2.2,
    show -(Real.pi : ℂ) * (2 * s - 1) * Complex.cot ((Real.pi : ℂ) * s) =
        2 * (Real.pi : ℂ) * (s - 1 / 2) * Complex.tan ((Real.pi : ℂ) * (s - 1 / 2)) by
      rw [tan_pi_sub_half]; ring,
    selbergTraceKernel_def, selbergGaussBonnetVolume_def]
  have hsum_cast : ∀ L : List ℕ, (((L.map fun m : ℕ ↦ (1 - 1 / (m : ℝ))).sum : ℝ) : ℂ) =
      (L.map fun m : ℕ ↦ (1 - 1 / (m : ℂ))).sum := fun L ↦ by
    induction L with
    | nil => simp
    | cons m tl ih =>
      simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast, ih]
  rw [show (k : ℂ) = 2 - 2 * (g : ℂ) - (h : ℂ) by dsimp only [k]; push_cast; ring]
  push_cast [hsum_cast ell]; ring

/-- The logarithmic derivative of the functional-equation ratio
$z \mapsto H_{g, h, \mathrm{ell}}(1 - z) / H_{g, h, \mathrm{ell}}(z)$ equals
$-\mathcal{C}_{g, h, \mathrm{ell}}(s)$ everywhere off the real axis as well as in
$(-1/2, 3/2) \setminus \{0, 1\}$. -/
theorem logDeriv_selbergGammaFactor_ratio {g h : ℕ} {ell : List ℕ}
    (hell : ∀ m ∈ ell, 2 ≤ m) {s : ℂ}
    (hs : s.im ≠ 0 ∨ (-1 / 2 < s.re ∧ s.re < 3 / 2 ∧ s ≠ 0 ∧ s ≠ 1)) :
    logDeriv (fun z : ℂ ↦ selbergGammaFactor g h ell (1 - z) / selbergGammaFactor g h ell z) s =
      -selbergTraceKernel g h ell s := by
  by_cases him : s.im ≠ 0
  · exact logDeriv_selbergGammaFactor_ratio_of_im_ne_zero hell him
  · push Not at him
    have hstrip := hs.resolve_left (not_not.mpr him)
    have hs_reg := analyticAt_and_ne_zero_selbergGammaFactor (g := g) (h := h) hell
      hstrip.1 hstrip.2.2.1
    have h1s_reg := analyticAt_and_ne_zero_selbergGammaFactor (g := g) (h := h) hell
      (by simp only [sub_re, one_re]; linarith) (sub_ne_zero.mpr (Ne.symm hstrip.2.2.2))
    have hrat_an : AnalyticAt ℂ
        (fun z : ℂ ↦ selbergGammaFactor g h ell (1 - z) / selbergGammaFactor g h ell z) s :=
      (h1s_reg.1.comp (analyticAt_const.sub analyticAt_id)).div hs_reg.1 hs_reg.2
    have hcont_lhs : ContinuousAt
        (logDeriv (fun z : ℂ ↦
          selbergGammaFactor g h ell (1 - z) / selbergGammaFactor g h ell z)) s := by
      rw [show logDeriv (fun z : ℂ ↦ selbergGammaFactor g h ell (1 - z) /
            selbergGammaFactor g h ell z) = fun z : ℂ ↦
          deriv (fun w : ℂ ↦ selbergGammaFactor g h ell (1 - w) /
            selbergGammaFactor g h ell w) z /
          (selbergGammaFactor g h ell (1 - z) / selbergGammaFactor g h ell z) from
        funext fun z ↦ logDeriv_apply _ z]
      exact hrat_an.deriv.continuousAt.div hrat_an.continuousAt (div_ne_zero h1s_reg.2 hs_reg.2)
    have hcont_rhs : ContinuousAt (fun z : ℂ ↦ -selbergTraceKernel g h ell z) s := by
      refine ContinuousAt.neg ?_
      have hcos_ne : Complex.cos ((Real.pi : ℂ) * (s - 1 / 2)) ≠ 0 := by
        rw [show (Real.pi : ℂ) * (s - 1 / 2) = (Real.pi : ℂ) * s - (Real.pi : ℂ) / 2 by ring,
          Complex.cos_sub_pi_div_two]
        intro h0
        obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
        have hs_k : s = (k : ℂ) := mul_left_cancel₀
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by linear_combination hk)
        have hre : s.re = (k : ℝ) := by rw [hs_k]; simp
        have hk0 : k ≠ 0 := fun h0 ↦ hstrip.2.2.1 (by rw [hs_k, h0, Int.cast_zero])
        have hk1 : k ≠ 1 := fun h1 ↦ hstrip.2.2.2 (by rw [hs_k, h1, Int.cast_one])
        have hk_ge : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
        have hk_le : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by linarith)
        omega
      have hdig_cont (w : ℂ) (hw : ∀ k : ℕ, w ≠ -(k : ℂ)) : ContinuousAt Complex.digamma w := by
        rw [Complex.digamma_def]
        exact (analyticAt_Gamma_of_nonpole hw).deriv.continuousAt.div
          (analyticAt_Gamma_of_nonpole hw).continuousAt (Complex.Gamma_ne_zero hw)
      have h12_np : ∀ k : ℕ, 1 / 2 + s ≠ -(k : ℂ) := fun k hk ↦ by
        have : (1 / 2 + s).re = -(k : ℝ) := by rw [hk]; simp
        simp only [add_re, div_ofNat_re, one_re] at this; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h32_np : ∀ k : ℕ, 3 / 2 - s ≠ -(k : ℂ) := fun k hk ↦ by
        have : (3 / 2 - s).re = -(k : ℝ) := by rw [hk]; simp
        rw [Complex.sub_re, show ((3 / 2 : ℂ)).re = 3 / 2 by norm_num] at this
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hcos_c : ContinuousAt (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * (z - 1 / 2))) s :=
        (Complex.continuous_cos.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
      rw [show selbergTraceKernel g h ell = fun z : ℂ ↦
          (selbergGaussBonnetVolume g h ell : ℂ) * (z - 1 / 2) *
              (Complex.sin ((Real.pi : ℂ) * (z - 1 / 2)) /
                Complex.cos ((Real.pi : ℂ) * (z - 1 / 2))) -
            (ell.map fun m : ℕ ↦ ellipticCKernelTerm m z).sum +
            (h : ℂ) * (2 * Complex.log 2 + Complex.digamma (1 / 2 + z) +
              Complex.digamma (3 / 2 - z)) from
        funext fun z ↦ by rw [selbergTraceKernel_def, Complex.tan_eq_sin_div_cos]]
      have hell_c : ∀ L : List ℕ, ContinuousAt
          (fun z : ℂ ↦ (L.map fun m : ℕ ↦ ellipticCKernelTerm m z).sum) s := fun L ↦ by
        induction L with
        | nil => exact continuousAt_const
        | cons m tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hm_c : ContinuousAt (ellipticCKernelTerm m) s := by
            rw [show ellipticCKernelTerm m = fun z : ℂ ↦ ∑ j ∈ Finset.Ico 1 m,
                ((Real.pi : ℂ) / ((m : ℂ) * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ))) *
                  (Complex.cos ((Real.pi : ℂ) * (2 * (j : ℂ) / (m : ℂ) - 1) * (z - 1 / 2)) /
                    Complex.cos ((Real.pi : ℂ) * (z - 1 / 2))) from
              funext (ellipticCKernelTerm_def m)]
            refine Finset.induction_on (Finset.Ico 1 m) (by simpa using continuousAt_const)
              fun j S hj ih' ↦ by
                simp_rw [Finset.sum_insert hj]
                exact (continuousAt_const.mul ((Complex.continuous_cos.comp
                  (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt.div
                  hcos_c hcos_ne)).add ih'
          exact hm_c.add ih
      exact (((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
          ((Complex.continuous_sin.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt.div
            hcos_c hcos_ne)).sub (hell_c ell)).add
        (continuousAt_const.mul ((continuousAt_const.add
          ((hdig_cont (1 / 2 + s) h12_np).comp (continuousAt_const.add continuousAt_id))).add
          ((hdig_cont (3 / 2 - s) h32_np).comp (continuousAt_const.sub continuousAt_id))))
    let u : ℕ → ℂ := fun n ↦ s + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I
    have hu_lim : Tendsto u atTop (𝓝 s) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero] using
        (tendsto_const_nhds (x := s)).add
          ((Complex.continuous_ofReal.tendsto 0 |>.comp hinv).mul_const I)
    have hu_eq (n : ℕ) :
        logDeriv (fun z : ℂ ↦
          selbergGammaFactor g h ell (1 - z) / selbergGammaFactor g h ell z) (u n) =
          -selbergTraceKernel g h ell (u n) :=
      logDeriv_selbergGammaFactor_ratio_of_im_ne_zero hell <| by
        simp only [u, Complex.add_im, him, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
        exact inv_ne_zero (by positivity)
    exact tendsto_nhds_unique (hcont_lhs.tendsto.comp hu_lim)
      ((hcont_rhs.tendsto.comp hu_lim).congr fun n ↦ (hu_eq n).symm)

/-! ### Half-rectangle contour integral of $\mathcal{C}_{g, h, \mathrm{ell}}(s)$ -/

/-- Exact half-rectangle contour identity for $\mathcal{C}_{g, h, \mathrm{ell}}$ with arbitrary
genus $g$, cusp count $h$, and elliptic cone orders $m \ge 2$:
$\frac{1}{4\pi i} \int_{C_{A, T}} \mathcal{C}_{g, h, \mathrm{ell}}(s)\,ds =
\frac{2 - 2g - h}{2} + \frac{1}{4\pi} \int_{-T}^T
\mathcal{C}_{g, h, \mathrm{ell}}(1/2 + it)\,dt$. -/
theorem polygonalContourIntegral_selbergTraceKernel {g h : ℕ} {ell : List ℕ}
    (hell : ∀ m ∈ ell, 2 ≤ m) {A T : ℝ}
    (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T) :
    (1 / (4 * (Real.pi : ℂ) * I)) *
        polygonalContourIntegral (selbergTraceKernel g h ell) A T =
      (2 - 2 * (g : ℂ) - (h : ℂ)) / 2 + (1 / (4 * (Real.pi : ℂ))) *
        ∫ t : ℝ in (-T)..T, selbergTraceKernel g h ell ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  let f : ℂ → ℂ := (fun u ↦ selbergGammaFactor g h ell (1 - u)) / selbergGammaFactor g h ell
  let z : ℂ := (1 / 2 : ℂ) - (T : ℂ) * I
  let w : ℂ := (A : ℂ) + (T : ℂ) * I
  have hre : z.re ≤ w.re := by simp [z, w]; linarith
  have him : z.im ≤ w.im := by simp [z, w]; linarith
  have hfr_eq : frontier (Complex.Rectangle z w) = halfRectBoundary A T :=
    frontier_rectangle_halfRect (by linarith) hT.le
  have hf_mer : Meromorphic f := fun u ↦
    ((meromorphic_selbergGammaFactor g h ell (1 - u)).comp_analyticAt
      (analyticAt_const.sub analyticAt_id)).div (meromorphic_selbergGammaFactor g h ell u)
  have hf_reg_strip {u : ℂ} (hu_lo : -1 / 2 < u.re) (hu_hi : u.re < 3 / 2)
      (hu0 : u ≠ 0) (hu1 : u ≠ 1) : AnalyticAt ℂ f u ∧ f u ≠ 0 := by
    have h1 := analyticAt_and_ne_zero_selbergGammaFactor (g := g) (h := h) hell hu_lo hu0
    have h2 := analyticAt_and_ne_zero_selbergGammaFactor (g := g) (h := h) hell
      (by simp only [sub_re, one_re]; linarith) (sub_ne_zero.mpr (Ne.symm hu1))
    exact ⟨(h2.1.comp (analyticAt_const.sub analyticAt_id)).div h1.1 h1.2, div_ne_zero h2.2 h1.2⟩
  have hf_ne_top : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u ↦ by
    have hhalf := hf_reg_strip (u := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hord_half : meromorphicOrderAt f (1 / 2) ≠ ⊤ := by
      rw [hhalf.1.meromorphicOrderAt_eq, hhalf.1.analyticOrderAt_eq_zero.mpr hhalf.2]
      exact WithTop.coe_ne_top
    exact (meromorphicOn_univ.mpr hf_mer).meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ (1 / 2)) (Set.mem_univ u) hord_half
  have hbd_strip : ∀ u ∈ halfRectBoundary A T,
      -1 / 2 < u.re ∧ u.re < 3 / 2 ∧ u ≠ 0 ∧ u ≠ 1 := fun u hu ↦ by
    rw [mem_halfRectBoundary_iff] at hu
    have hu_re_lo : 1 / 2 ≤ u.re := by rcases hu with ⟨⟨h1, _⟩, _⟩ | ⟨h1 | h1, _⟩ <;> linarith
    have hu_re_hi : u.re ≤ A := by rcases hu with ⟨⟨_, h2⟩, _⟩ | ⟨h2 | h2, _⟩ <;> linarith
    refine ⟨by linarith, by linarith, fun h0 ↦ by rw [h0, zero_re] at hu_re_lo; linarith,
      fun h1 ↦ ?_⟩
    rcases hu with ⟨_, him' | him'⟩ | ⟨hre' | hre', _⟩
    · rw [h1, one_im] at him'; linarith
    · rw [h1, one_im] at him'; linarith
    · rw [h1, one_re] at hre'; linarith
    · rw [h1, one_re] at hre'; linarith
  have hf_fr : ∀ u ∈ frontier (Complex.Rectangle z w), AnalyticAt ℂ f u ∧ f u ≠ 0 := fun u hu ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hbd_strip u (by rwa [← hfr_eq])
    exact hf_reg_strip h1 h2 h3 h4
  have hld_fr : ∀ u ∈ halfRectBoundary A T, logDeriv f u = -selbergTraceKernel g h ell u :=
    fun u hu ↦ logDeriv_selbergGammaFactor_ratio hell (Or.inr (hbd_strip u hu))
  have hcont_ld : ContinuousOn (logDeriv f) (halfRectBoundary A T) := fun u hu ↦ by
    have hreg := hf_fr u (by rwa [hfr_eq])
    rw [show logDeriv f = fun v ↦ deriv f v / f v from funext fun v ↦ logDeriv_apply f v]
    exact (hreg.1.deriv.continuousAt.div hreg.1.continuousAt hreg.2).continuousWithinAt
  have hord1 : meromorphicOrderAt f 1 = ((2 * (g : ℤ) + (h : ℤ) - 2 : ℤ) : WithTop ℤ) := by
    have h1_reg := analyticAt_and_ne_zero_selbergGammaFactor (g := g) (h := h) hell
      (by norm_num) one_ne_zero
    have hord_den : meromorphicOrderAt (selbergGammaFactor g h ell) 1 = 0 := by
      rw [h1_reg.1.meromorphicOrderAt_eq, h1_reg.1.analyticOrderAt_eq_zero.mpr h1_reg.2]; rfl
    have hm1 : MeromorphicAt (fun v : ℂ ↦ selbergGammaFactor g h ell (1 - v)) 1 :=
      (meromorphic_selbergGammaFactor g h ell (1 - 1)).comp_analyticAt
        (analyticAt_const.sub analyticAt_id)
    have hord_num :
        meromorphicOrderAt (fun v : ℂ ↦ selbergGammaFactor g h ell (1 - v)) 1 =
          ((2 * (g : ℤ) + (h : ℤ) - 2 : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff hm1]
      obtain ⟨F, hF_eq, hF_an, hF_ne⟩ := exists_selbergGammaFactor_zero_cofactor (g := g) (h := h)
        hell
      have hF_at0 : AnalyticAt ℂ F ((fun v : ℂ ↦ 1 - v) 1) := by simpa using hF_an
      let sgn : ℂ := (-1 : ℂ) ^ (2 * (g : ℤ) + (h : ℤ) - 2)
      refine ⟨fun v ↦ sgn * F (1 - v),
        analyticAt_const.mul (hF_at0.comp (analyticAt_const.sub analyticAt_id)),
        mul_ne_zero (zpow_ne_zero _ (by norm_num)) (by rwa [sub_self]), ?_⟩
      have htend : Tendsto (fun v : ℂ ↦ 1 - v) (𝓝[≠] 1) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa [sub_self] using
              ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_id (x := 𝓝 (1 : ℂ)))).mono_left
                (nhdsWithin_le_nhds (s := ({(1 : ℂ)}ᶜ))),
            eventually_nhdsWithin_of_forall fun v (hv : v ≠ 1) ↦ sub_ne_zero.mpr (Ne.symm hv)⟩
      filter_upwards [htend hF_eq] with v hv
      rw [hv, show (1 - v) ^ (2 * (g : ℤ) + (h : ℤ) - 2) =
          sgn * (v - 1) ^ (2 * (g : ℤ) + (h : ℤ) - 2) by
        rw [show (1 : ℂ) - v = (-1 : ℂ) * (v - 1) by ring, mul_zpow], smul_eq_mul]; ring
    dsimp only [f]
    rw [meromorphicOrderAt_div hm1 (meromorphic_selbergGammaFactor g h ell 1), hord_num, hord_den,
      sub_zero]
  have hrect_re {u : ℂ} (hu : u ∈ Complex.Rectangle z w) : 1 / 2 ≤ u.re ∧ u.re ≤ A := by
    rw [Complex.Rectangle, mem_reProdIm, Set.uIcc_of_le hre, Set.uIcc_of_le him] at hu
    simpa [z, w] using hu.1
  have hclean : ∀ x ∈ Complex.Rectangle z w, x ∉ (∅ : Finset ℂ) →
      meromorphicOrderAt f x = 0 → AnalyticAt ℂ f x ∧ f x ≠ 0 := fun x hx _ hord ↦ by
    by_cases hx1 : x = 1
    · subst hx1
      by_cases hchi : 2 * (g : ℤ) + (h : ℤ) - 2 = 0
      · have h0 := analyticAt_and_ne_zero_selbergGammaFactor_zero_of_chi_zero hell
          (by omega : 2 - 2 * (g : ℤ) - (h : ℤ) = 0)
        have h1 := analyticAt_and_ne_zero_selbergGammaFactor (g := g) (h := h) hell
          (by norm_num) one_ne_zero
        have h0' : AnalyticAt ℂ (selbergGammaFactor g h ell) ((fun v : ℂ ↦ 1 - v) 1) := by
          simpa using h0.1
        exact ⟨(h0'.comp (analyticAt_const.sub analyticAt_id)).div h1.1 h1.2,
          div_ne_zero (by simpa using h0.2) h1.2⟩
      · rw [hord1] at hord; exact absurd (WithTop.coe_inj.mp hord) hchi
    · have ⟨hlo, hhi⟩ := hrect_re hx
      exact hf_reg_strip (by linarith) (by linarith)
        (fun h0 ↦ by rw [h0, zero_re] at hlo; linarith) hx1
  have hap := argumentPrinciple_rectBoundary_of_meromorphic (f := f) hre him hf_mer hf_ne_top
    ((isRegularNonvanishingOn_iff _ _).mpr hf_fr) ∅ (by simp) hclean
  rw [integral_rectBoundary_halfRect (by linarith) hT.le hcont_ld] at hap
  have h1_mem : (1 : ℂ) ∈ Complex.Rectangle z w := by
    rw [Complex.Rectangle, mem_reProdIm, Set.uIcc_of_le hre, Set.uIcc_of_le him]
    simpa [z, w] using (⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ :
      ((1 / 2 : ℝ) ≤ 1 ∧ 1 ≤ A) ∧ (-T ≤ 0 ∧ 0 ≤ T))
  have hsum_eq : (∑ᶠ s : ℂ, Set.indicator (Complex.Rectangle z w)
      (fun u ↦ ((meromorphicOrderAt f u).untop₀ : ℂ)) s) = (2 * (g : ℂ) + (h : ℂ) - 2) := by
    rw [finsum_eq_single _ (1 : ℂ)]
    · rw [Set.indicator_of_mem h1_mem, hord1, WithTop.untop₀_coe]; push_cast; ring
    · intro u hu1
      by_cases hmem : u ∈ Complex.Rectangle z w
      · rw [Set.indicator_of_mem hmem]
        have ⟨hlo, hhi⟩ := hrect_re hmem
        have hreg := hf_reg_strip (by linarith) (by linarith)
          (fun h0 ↦ by rw [h0, zero_re] at hlo; linarith) hu1
        have hord0 : meromorphicOrderAt f u = 0 := by
          rw [hreg.1.meromorphicOrderAt_eq, hreg.1.analyticOrderAt_eq_zero.mpr hreg.2]; rfl
        rw [hord0]; simp
      · exact Set.indicator_of_notMem hmem _
  have hseg {a b : ℝ} (γ : ℝ → ℂ) (hγ : ∀ t ∈ Set.uIcc a b, γ t ∈ halfRectBoundary A T) :
      (∫ t : ℝ in a..b, logDeriv f (γ t)) =
        -(∫ t : ℝ in a..b, selbergTraceKernel g h ell (γ t)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t ht ↦ hld_fr (γ t) (hγ t ht)
  have hP_eq : polygonalContourIntegral (logDeriv f) A T =
      -polygonalContourIntegral (selbergTraceKernel g h ell) A T := by
    rw [polygonalContourIntegral_def, polygonalContourIntegral_def,
      hseg (fun σ ↦ (σ : ℂ) - (T : ℂ) * I) (fun σ hσ ↦ by
        rw [Set.uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ A)] at hσ
        rw [mem_halfRectBoundary_iff]; left; exact ⟨by simpa using hσ, Or.inl (by simp)⟩),
      hseg (fun σ ↦ (σ : ℂ) + (T : ℂ) * I) (fun σ hσ ↦ by
        rw [Set.uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ A)] at hσ
        rw [mem_halfRectBoundary_iff]; left; exact ⟨by simpa using hσ, Or.inr (by simp)⟩),
      hseg (fun t ↦ (A : ℂ) + (t : ℂ) * I) (fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
        rw [mem_halfRectBoundary_iff]; right; refine ⟨Or.inr ?_, ?_⟩ <;> simp [ht])]; ring
  have hV_eq : (∫ t : ℝ in (-T)..T, logDeriv f ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      -(∫ t : ℝ in (-T)..T, selbergTraceKernel g h ell ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
    hseg (fun t ↦ (1 / 2 : ℂ) + (t : ℂ) * I) (fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
      rw [mem_halfRectBoundary_iff]; right; refine ⟨Or.inl ?_, ?_⟩ <;> simp [ht])
  rw [hsum_eq, hP_eq, hV_eq] at hap
  set P : ℂ := polygonalContourIntegral (selbergTraceKernel g h ell) A T
  set V : ℂ := ∫ t : ℝ in (-T)..T, selbergTraceKernel g h ell ((1 / 2 : ℂ) + (t : ℂ) * I)
  rw [show P = 2 * (Real.pi : ℂ) * I * (2 - 2 * (g : ℂ) - (h : ℂ)) + I * V by
    linear_combination -hap]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]; ring

/-- Specialization of `polygonalContourIntegral_selbergTraceKernel` to $h = 1$ cusp
(`PaperLib.AutomorphicForm.selbergCFunction g ell`). -/
theorem polygonalContourIntegral_selbergCFunction {g : ℕ} {ell : List ℕ}
    (hell : ∀ m ∈ ell, 2 ≤ m) {A T : ℝ}
    (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T) :
    (1 / (4 * (Real.pi : ℂ) * I)) *
        polygonalContourIntegral (selbergCFunction g ell) A T =
      (1 / 2 - (g : ℂ)) + (1 / (4 * (Real.pi : ℂ))) *
        ∫ t : ℝ in (-T)..T, selbergCFunction g ell ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hker := polygonalContourIntegral_selbergTraceKernel (g := g) (h := 1) hell hA1 hA32 hT
  rw [show selbergTraceKernel g 1 ell = selbergCFunction g ell from
    funext (selbergTraceKernel_one g ell)] at hker
  rw [hker]; simp only [Nat.cast_one]; ring

end PaperLib.AutomorphicForm
