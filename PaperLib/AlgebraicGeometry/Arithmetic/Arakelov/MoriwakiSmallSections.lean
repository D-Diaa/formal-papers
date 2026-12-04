/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticSiuBigness
public import PaperLib.AlgebraicGeometry.Arakelov.ProjectiveHilbertSamuel
public import PaperLib.AlgebraicGeometry.Arithmetic.ArithmeticHodgeHilbertSamuel.ArakelovHilbertSamuel
public import PaperLib.AlgebraicGeometry.Arithmetic.ArithmeticHodgeHilbertSamuel.HilbertSamuelAsymptotic
public import PaperLib.AlgebraicGeometry.Arakelov.CovectorVolume.MinimaDuality
public import PaperLib.AlgebraicGeometry.Arakelov.CovectorVolume.LogCardCovolume
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SmallSectionBounds

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Moriwaki–Yuan Arithmetic Small Sections, Bigness, and Cusp Log-Integrability
Standalone textbook module for higher-dimensional Arakelov small-section theory, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `GradedHermitianSectionRing`: graded adelic Hermitian lattices $H^0_n$ over a number field $K$,
   arithmetic volume lower bounds, exponential small-section counts, eventual nonzero small
   sections, Euclidean Minkowski norm bounds, dual slope bounds, and a `LogCardCovolume` bridge.
2. `ArakelovIntersectionPairing`: conjugate-invariant semipositive nef intersection systems of
   arithmetic dimension $d+1$, Moriwaki volume lower bounds, Yuan's nef Siu difference inequality
   (zero continuity on volume), exact constant-metric twist covariance, sharp minimal twists
   producing $\ge \exp(\alpha n^{d+1})$ small sections, and dual slope / transference bounds.
3. `cuspLogPlus`: layer-cake bound $\int_Z \max(0,\log(r/\lambda_1))\,d\mu \le
   (1+\log C_{\mathrm{pack}})/\alpha$, Siegel–Minkowski specialization ($\le 3$), and $L^1$
   Hodge–Petersson metric potential bounds.
4. Concrete $d = 1, 2$ Fubini–Study realizations, $\mathrm{Spec}\,\mathbb{Z}$ section ring,
   negatively twisted Fubini–Study collapse, $\alpha = 0$ heavy-tail counterexample, and
   Yuan–Siu $d + 1$ sharpness.
Companion 1-to-1 exposition
(`\label{sec:moriwaki-small-sections}`).

## References
* H. Gillet, C. Soulé, *Invent. Math.* **110** (1992), 473–543 (MR1189489, Zbl 0777.14008).
* S. Zhang, *J. Amer. Math. Soc.* **8** (1995), 187–221 (MR1254133, Zbl 0861.14018).
* A. Moriwaki, *Invent. Math.* **140** (2000), 101–142 (MR1779799, Zbl 1007.11042);
  *J. Algebraic Geom.* **18** (2009), 407–457 (MR2496453, Zbl 1167.14014).
* X. Yuan, *Invent. Math.* **173** (2008), 603–649 (MR2425137, Zbl 1146.14016).
* C. L. Siegel, *Ann. of Math.* (2) **46** (1945), 340–347 (MR0012093, Zbl 0063.07011).
* W. M. Schmidt, *Duke Math. J.* **35** (1968), 327–339 (MR0224562, Zbl 0172.06304).
-/

public section

open Filter MeasureTheory Module NumberField NumberField.InfinitePlace Set Submodule
open AlgebraicGeometry.Arakelov PaperLib.AlgebraicGeometry.Arakelov
open PaperLib.AlgebraicGeometry.Hermitian
open scoped BigOperators ENNReal Nat Pointwise Topology

namespace PaperLib.AlgebraicGeometry.Arithmetic.Arakelov

/-! ### Section 1: Graded Hermitian Section Rings, Arithmetic Volume, and Small Sections -/

section GradedSectionRings

private lemma gamma_half_add_one_le_factorial :
    ∀ r : ℕ, Real.Gamma ((r : ℝ) / 2 + 1) ≤ (r.factorial : ℝ)
  | 0 => by simp
  | 1 => by
      rw [Nat.cast_one, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
        Real.Gamma_one_half_eq, Nat.factorial_one, Nat.cast_one]
      have hsq : Real.sqrt Real.pi ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
      linarith
  | r + 2 => by
      have ih := gamma_half_add_one_le_factorial r
      rw [show (((r + 2 : ℕ) : ℝ) / 2 + 1) = ((r : ℝ) / 2 + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.factorial_succ,
        show (((r + 2) * ((r + 1) * r.factorial) : ℕ) : ℝ) =
          (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (r.factorial : ℝ) by push_cast; ring]
      exact mul_le_mul (by have := Nat.cast_nonneg (α := ℝ) r; push_cast; nlinarith)
        ih (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
private lemma neg_log_polydiscVolumeFactor_le (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    -Real.log (polydiscVolumeFactor K r) ≤
      (Module.finrank ℚ K : ℝ) * (r : ℝ) * Real.log ((r : ℝ) + 1) := by
  have hfac_le : (r.factorial : ℝ) ≤ ((r : ℝ) + 1) ^ r := by
    exact_mod_cast (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (Nat.le_succ r) r)
  have hgam_pos : 0 < Real.Gamma ((r : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hinv_pos : 0 < (((r : ℝ) + 1) ^ r)⁻¹ := by positivity
  have hreal_lb : (((r : ℝ) + 1) ^ r)⁻¹ ≤
      Real.pi ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2 + 1) := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le hgam_pos
      ((gamma_half_add_one_le_factorial r).trans hfac_le)).trans (div_le_div_of_nonneg_right
        (Real.one_le_rpow (by linarith [Real.two_le_pi]) (by positivity)) hgam_pos.le)
  have hcplx_lb : (((r : ℝ) + 1) ^ r)⁻¹ ≤ (2 * Real.pi) ^ r / (r.factorial : ℝ) := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le hfac_pos hfac_le).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ (by linarith [Real.two_le_pi])) hfac_pos.le)
  have hprod_lb : (((r : ℝ) + 1) ^ r)⁻¹ ^ Module.finrank ℚ K ≤ polydiscVolumeFactor K r := by
    rw [polydiscVolumeFactor_def]
    calc (((r : ℝ) + 1) ^ r)⁻¹ ^ Module.finrank ℚ K
        ≤ (((r : ℝ) + 1) ^ r)⁻¹ ^ (nrRealPlaces K + nrComplexPlaces K) :=
          pow_le_pow_of_le_one hinv_pos.le
            (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])))
            (by have := InfinitePlace.card_add_two_mul_card_eq_rank (K := K); omega)
      _ = (((r : ℝ) + 1) ^ r)⁻¹ ^ nrRealPlaces K * (((r : ℝ) + 1) ^ r)⁻¹ ^ nrComplexPlaces K :=
          pow_add _ _ _
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hinv_pos.le hreal_lb _)
          (pow_le_pow_left₀ hinv_pos.le hcplx_lb _) (pow_nonneg hinv_pos.le _)
          (pow_nonneg (div_nonneg (Real.rpow_nonneg Real.pi_nonneg _) hgam_pos.le) _)
  have hlog := Real.log_le_log (pow_pos hinv_pos _) hprod_lb
  rw [Real.log_pow, Real.log_inv, Real.log_pow] at hlog; linarith
private lemma tendsto_log_add_two_div_self :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (show Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
    rw [add_zero] at hinv
    refine hinv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    field_simp [(show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn).ne']
  have hprod := h1.mul h2; rw [zero_mul] at hprod
  refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  field_simp [hn_pos.ne', (show (0 : ℝ) < (n : ℝ) + 2 by linarith).ne']
/-- Graded family of finite-dimensional adelic Hermitian section lattices $H^0_n$ over a number
field `K` in relative dimension `d`, with submultiplicative supremum norm compared to archimedean
place norms via distortion `distort n ≥ 1` and rank growth
$\mathrm{rk}_K(H^0_n) = (c_0 / d!) n^d + O(n^{d - 1})$. -/
structure GradedHermitianSectionRing (K : Type*) [Field K] [NumberField K] (d : ℕ)
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)] where
  /-- Adelic Hermitian section lattice $H^0_n$ at degree $n$. -/
  H0 : ∀ n : ℕ, HermitianLattice K (V n)
  /-- Graded $K$-bilinear section multiplication $V_m \times V_n \to V_{m + n}$. -/
  mul : ∀ m n : ℕ, V m →ₗ[K] V n →ₗ[K] V (m + n)
  /-- Integral sections are closed under `mul`. -/
  mul_mem_lattice : ∀ m n, ∀ x ∈ (H0 m).lattice, ∀ y ∈ (H0 n).lattice,
    mul m n x y ∈ (H0 (m + n)).lattice
  /-- Archimedean supremum norm $\lVert \cdot \rVert_{\sup}$ on $V_n$. -/
  supNorm : ∀ n : ℕ, V n → ℝ
  /-- Nonnegativity of `supNorm`. -/
  supNorm_nonneg : ∀ n x, 0 ≤ supNorm n x
  /-- Vanishing of `supNorm` at zero. -/
  supNorm_zero : ∀ n, supNorm n 0 = 0
  /-- Submultiplicativity of `supNorm` under graded multiplication `mul`. -/
  supNorm_submul : ∀ m n x y, supNorm (m + n) (mul m n x y) ≤ supNorm m x * supNorm n y
  /-- $L^2$-to-sup distortion factor $C_n \ge 1$. -/
  distort : ℕ → ℝ
  /-- Lower bound $1 \le C_n$. -/
  one_le_distort : ∀ n, 1 ≤ distort n
  /-- Upper comparison from uniform place-norm bounds to `supNorm`. -/
  supNorm_le_distort : ∀ n (x : V n) (R : ℝ),
    (∀ w : InfinitePlace K, (H0 n).placeNorm w x ≤ R) → supNorm n x ≤ distort n * R
  /-- Lower comparison from `supNorm` to each archimedean place norm. -/
  placeNorm_le_distort_supNorm : ∀ n (w : InfinitePlace K) (x : V n),
    (H0 n).placeNorm w x ≤ distort n * supNorm n x
  /-- Leading Hilbert rank coefficient $c_0 \ge 0$. -/
  leadRankCoeff : ℝ
  /-- Nonnegativity of `leadRankCoeff`. -/
  leadRankCoeff_nonneg : 0 ≤ leadRankCoeff
  /-- Remainder constant for the $O(n^{d - 1})$ rank error. -/
  rankErrConst : ℝ
  /-- Nonnegativity of `rankErrConst`. -/
  rankErrConst_nonneg : 0 ≤ rankErrConst
  /-- Rank expansion $|\mathrm{rk}_K(H^0_n) - (c_0/d!) n^d| \le C_{\mathrm{rk}} n^{d-1}$. -/
  rank_growth : ∀ n : ℕ, 1 ≤ n →
    |((H0 n).rank : ℝ) - (leadRankCoeff / (d.factorial : ℝ)) * (n : ℝ) ^ d| ≤
      rankErrConst * (n : ℝ) ^ (d - 1)

namespace GradedHermitianSectionRing

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}
variable {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
variable [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]
/-- Integral sections in $H^0_n$ of supremum norm at most $R$. -/
@[expose] noncomputable def supSmallSections (G : GradedHermitianSectionRing K d V) (n : ℕ)
    (R : ℝ) : Set (G.H0 n).lattice := {s : (G.H0 n).lattice | G.supNorm n (s : V n) ≤ R}
/-- Cardinality $\#\{s \in H^0_n : \lVert s \rVert_{\sup} \le R\}$. -/
@[expose] noncomputable def supSmallSectionCount (G : GradedHermitianSectionRing K d V) (n : ℕ)
    (R : ℝ) : ℕ := Set.ncard (G.supSmallSections n R)
/-- Logarithmic unit-ball count $\log \#\{s \in H^0_n : \lVert s \rVert_{\sup} \le 1\}$. -/
@[expose] noncomputable def logSupSmallSectionCount (G : GradedHermitianSectionRing K d V)
    (n : ℕ) : ℝ := Real.log (G.supSmallSectionCount n 1 : ℝ)
/-- Normalized volume sequence $\log \#\{s \in H^0_n : \lVert s \rVert_{\sup} \le 1\} /
(n^{d + 1} / (d + 1)!)$. -/
@[expose] noncomputable def arithVolSeq (G : GradedHermitianSectionRing K d V) (n : ℕ) : ℝ :=
  G.logSupSmallSectionCount n / ((n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ))
/-- Real-valued arithmetic volume $\widehat{\mathrm{vol}}(H^0) := \limsup \mathrm{arithVolSeq}$. -/
@[expose] noncomputable def arithVol (G : GradedHermitianSectionRing K d V) : ℝ :=
  Filter.limsup G.arithVolSeq Filter.atTop
/-- Extended-real arithmetic volume in `EReal`. -/
@[expose] noncomputable def arithVolEReal (G : GradedHermitianSectionRing K d V) : EReal :=
  Filter.limsup (fun n : ℕ ↦ (G.arithVolSeq n : EReal)) Filter.atTop
/-- Membership characterization for `G.supSmallSections n R`. -/
@[simp] theorem mem_supSmallSections_iff (G : GradedHermitianSectionRing K d V) (n : ℕ) (R : ℝ)
    (s : (G.H0 n).lattice) : s ∈ G.supSmallSections n R ↔ G.supNorm n (s : V n) ≤ R := Iff.rfl
/-- Submultiplicativity on small sections of radii $R_1, R_2 \ge 0$. -/
theorem mul_mem_supSmallSections (G : GradedHermitianSectionRing K d V) {m n : ℕ}
    {R₁ R₂ : ℝ} {s : (G.H0 m).lattice} {t : (G.H0 n).lattice}
    (hs : s ∈ G.supSmallSections m R₁) (ht : t ∈ G.supSmallSections n R₂) :
    (⟨G.mul m n s.1 t.1, G.mul_mem_lattice m n s.1 s.2 t.1 t.2⟩ : (G.H0 (m + n)).lattice) ∈
      G.supSmallSections (m + n) (R₁ * R₂) :=
  (G.supNorm_submul m n s.1 t.1).trans
    (mul_le_mul hs ht (G.supNorm_nonneg n t.1) ((G.supNorm_nonneg m s.1).trans hs))
/-- Finiteness of `G.supSmallSections n R` for every degree `n` and radius `R`. -/
theorem finite_supSmallSections (G : GradedHermitianSectionRing K d V) (n : ℕ) (R : ℝ) :
    (G.supSmallSections n R).Finite :=
  ((G.H0 n).finite_smallSections (G.distort n * R)).subset fun s hs ↦
    ((G.H0 n).mem_smallSections (G.distort n * R) s).mpr fun w ↦
      (G.placeNorm_le_distort_supNorm n w (s : V n)).trans
        (mul_le_mul_of_nonneg_left hs (zero_le_one.trans (G.one_le_distort n)))
/-- Nonnegativity of `G.logSupSmallSectionCount n` (since $0$ lies in the unit ball). -/
theorem logSupSmallSectionCount_nonneg (G : GradedHermitianSectionRing K d V) (n : ℕ) :
    0 ≤ G.logSupSmallSectionCount n := by
  have h1 : 1 ≤ G.supSmallSectionCount n 1 := by
    rw [supSmallSectionCount, ← Set.ncard_singleton (0 : (G.H0 n).lattice)]
    refine Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ?_) (G.finite_supSmallSections n 1)
    rw [mem_supSmallSections_iff, ZeroMemClass.coe_zero, G.supNorm_zero n]; exact zero_le_one
  exact Real.log_nonneg (by exact_mod_cast h1)
/-- Place-norm small sections at radius `(G.distort n)⁻¹` embed into `G.supSmallSections n 1`. -/
theorem logSmallSectionCount_inv_distort_le_logSupSmallSectionCount
    (G : GradedHermitianSectionRing K d V) (n : ℕ) :
    (G.H0 n).logSmallSectionCount (G.distort n)⁻¹ ≤ G.logSupSmallSectionCount n := by
  have hd_pos : 0 < G.distort n := lt_of_lt_of_le zero_lt_one (G.one_le_distort n)
  have hsub : (G.H0 n).smallSections (G.distort n)⁻¹ ⊆ G.supSmallSections n 1 := fun s hs ↦
    (G.supNorm_le_distort n (s : V n) (G.distort n)⁻¹
      (((G.H0 n).mem_smallSections _ s).mp hs)).trans_eq (mul_inv_cancel₀ hd_pos.ne')
  rw [(G.H0 n).logSmallSectionCount_def, logSupSmallSectionCount]
  refine Real.log_le_log
    (by exact_mod_cast (G.H0 n).smallSectionCount_pos (inv_nonneg.mpr hd_pos.le)) ?_
  rw [(G.H0 n).smallSectionCount_def, supSmallSectionCount]
  exact_mod_cast Set.ncard_le_ncard hsub (G.finite_supSmallSections n 1)
/-- **Finite-Degree Arakelov Degree Lower Bound on Supremum-Small Sections** via
`SmallSectionBounds.arakelovDeg_le_logSmallSectionCount_add`. -/
theorem arakelovDeg_le_logSupSmallSectionCount_add
    (G : GradedHermitianSectionRing K d V) (n : ℕ) :
    (G.H0 n).arakelovDeg ≤ G.logSupSmallSectionCount n +
      ((G.H0 n).rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) +
      ((Module.finrank ℚ K * (G.H0 n).rank : ℕ) : ℝ) * Real.log (2 * G.distort n) +
      (Module.finrank ℚ K : ℝ) * ((G.H0 n).rank : ℝ) * Real.log (((G.H0 n).rank : ℝ) + 1) := by
  have hd_pos : 0 < G.distort n := lt_of_lt_of_le zero_lt_one (G.one_le_distort n)
  have hvc := (G.H0 n).arakelovDeg_le_logSmallSectionCount_add (inv_pos.mpr hd_pos)
  rw [div_inv_eq_mul] at hvc
  linarith [G.logSmallSectionCount_inv_distort_le_logSupSmallSectionCount n,
    neg_log_polydiscVolumeFactor_le K (G.H0 n).rank]
/-- Unit-distortion bridge from `arakelovDeg` to `logSupSmallSectionCount` and `h0Hat` via
`arakelovDeg_le_logSmallSectionCount_one_add` and `logSmallSectionCount_one_sub_le_h0Hat`. -/
theorem arakelovDeg_le_h0Hat_add_of_distort_one (G : GradedHermitianSectionRing K d V)
    {n : ℕ} (h1 : G.distort n = 1) :
    (G.H0 n).arakelovDeg ≤ G.logSupSmallSectionCount n +
        ((G.H0 n).rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) +
        ((Module.finrank ℚ K * (G.H0 n).rank : ℕ) : ℝ) * Real.log 2 -
        Real.log (polydiscVolumeFactor K (G.H0 n).rank) ∧
      (G.H0 n).arakelovDeg ≤ (G.H0 n).h0Hat + Real.pi * (Module.finrank ℚ K : ℝ) +
        ((G.H0 n).rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) +
        ((Module.finrank ℚ K * (G.H0 n).rank : ℕ) : ℝ) * Real.log 2 -
        Real.log (polydiscVolumeFactor K (G.H0 n).rank) := by
  have hcmp : (G.H0 n).logSmallSectionCount 1 ≤ G.logSupSmallSectionCount n := by
    have h := G.logSmallSectionCount_inv_distort_le_logSupSmallSectionCount n
    rwa [h1, inv_one] at h
  exact ⟨by linarith [(G.H0 n).arakelovDeg_le_logSmallSectionCount_one_add],
    by linarith [(G.H0 n).arakelovDeg_le_logSmallSectionCount_one_add,
      (G.H0 n).logSmallSectionCount_one_sub_le_h0Hat]⟩
/-- Uniform $O(n^d)$ rank bound for all $n \ge 1$. -/
theorem rank_le_linear_pow (G : GradedHermitianSectionRing K d V) {n : ℕ} (hn : 1 ≤ n) :
    ((G.H0 n).rank : ℝ) ≤ (G.leadRankCoeff / (d.factorial : ℝ) + G.rankErrConst) * (n : ℝ) ^ d := by
  have hrg := (abs_le.mp (G.rank_growth n hn)).2
  have hpow : (n : ℝ) ^ (d - 1) ≤ (n : ℝ) ^ d :=
    pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.sub_le d 1)
  linarith [mul_le_mul_of_nonneg_left hpow G.rankErrConst_nonneg]
/-- For $d \ge 1$, $d!\,\mathrm{rk}_K(H^0_n) / n^d \to c_0$. -/
theorem tendsto_rank_div_pow (G : GradedHermitianSectionRing K d V) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ (d.factorial : ℝ) * ((G.H0 n).rank : ℝ) / (n : ℝ) ^ d)
      atTop (𝓝 G.leadRankCoeff) := by
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hdiff : Tendsto (fun n : ℕ ↦
      (d.factorial : ℝ) * ((G.H0 n).rank : ℝ) / (n : ℝ) ^ d - G.leadRankCoeff) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_div_atTop_nhds_zero_nat ((d.factorial : ℝ) * G.rankErrConst))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hn_pos d
    rw [Real.norm_eq_abs, show (d.factorial : ℝ) * ((G.H0 n).rank : ℝ) / (n : ℝ) ^ d -
        G.leadRankCoeff = (d.factorial : ℝ) * (((G.H0 n).rank : ℝ) -
          (G.leadRankCoeff / (d.factorial : ℝ)) * (n : ℝ) ^ d) / (n : ℝ) ^ d by
        field_simp [hfac_pos.ne', hpow_pos.ne'], abs_div, abs_mul, abs_of_pos hfac_pos,
      abs_of_pos hpow_pos]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (G.rank_growth n hn) hfac_pos.le) hpow_pos.le).trans_eq ?_
    rw [show (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * (n : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hd]]
    have hne : (n : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hn_pos (d - 1)).ne'
    field_simp [hn_pos.ne', hne]
  simpa using hdiff.add_const G.leadRankCoeff
/-- **Asymptotic Lower Bound on `arithVolSeq`**: if
$\widehat{\deg}(H^0_n) \ge \frac{v_0}{(d + 1)!}\,n^{d + 1} - C_{\mathrm{err}}\,n^d \log(n + 2)$
eventually and $\log(\mathrm{distort}_n) / n \to 0$, then
$(v_0 : \mathrm{EReal}) \le \liminf_{n \to \infty} \mathrm{arithVolSeq}(n)$. -/
theorem liminf_arithVolSeq_ge_of_arakelovDeg_lower
    (G : GradedHermitianSectionRing K d V) {v₀ C_err : ℝ}
    (hdist : Tendsto (fun n : ℕ ↦ Real.log (G.distort n) / (n : ℝ)) atTop (𝓝 0))
    (hdeg : ∀ᶠ n : ℕ in atTop,
      (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) -
          C_err * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) ≤ (G.H0 n).arakelovDeg) :
    (v₀ : EReal) ≤ Filter.liminf (fun n : ℕ ↦ (G.arithVolSeq n : EReal)) atTop := by
  let A : ℝ := G.leadRankCoeff / (d.factorial : ℝ) + G.rankErrConst + 1
  have hA_ge1 : 1 ≤ A := by
    have := div_nonneg G.leadRankCoeff_nonneg (Nat.cast_nonneg (α := ℝ) d.factorial)
    have := G.rankErrConst_nonneg; dsimp only [A]; linarith
  let Kdeg : ℝ := (Module.finrank ℚ K : ℝ); let lD : ℝ := Real.log |(NumberField.discr K : ℝ)|
  let cConst : ℝ := (1 / 2 : ℝ) * |lD| + Kdeg * Real.log 2 + Kdeg * Real.log (A + 1)
  let errSeq : ℕ → ℝ := fun n ↦ ((d + 1).factorial : ℝ) *
      ((|C_err| + A * Kdeg * (d : ℝ)) * (Real.log ((n : ℝ) + 2) / (n : ℝ)) +
        A * Kdeg * (Real.log (G.distort n) / (n : ℝ)) + (A * cConst) / (n : ℝ))
  have herr_zero : Tendsto errSeq atTop (𝓝 0) := by
    have h1 := (tendsto_log_add_two_div_self.const_mul (|C_err| + A * Kdeg * (d : ℝ))).add
      (hdist.const_mul (A * Kdeg))
    simpa [errSeq] using (h1.add (tendsto_const_div_atTop_nhds_zero_nat (A * cConst))).const_mul
      (((d + 1).factorial : ℕ) : ℝ)
  have hev_lb : ∀ᶠ n : ℕ in atTop, v₀ - errSeq n ≤ G.arithVolSeq n := by
    filter_upwards [hdeg, eventually_ge_atTop 1] with n hn_deg hn1
    set rk : ℝ := ((G.H0 n).rank : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpowd_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hn_pos d
    have hrk_le : rk ≤ A * (n : ℝ) ^ d := (G.rank_le_linear_pow hn1).trans
      (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hpowd_pos.le)
    have hlog_rk : Real.log (rk + 1) ≤ Real.log (A + 1) + (d : ℝ) * Real.log ((n : ℝ) + 2) := by
      have hnd_ge : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hn1)
      have hlog := Real.log_le_log (by positivity) (show rk + 1 ≤ (A + 1) * ((n : ℝ) + 2) ^ d by
        have := pow_le_pow_left₀ hn_pos.le (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) d; nlinarith)
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have hvc := G.arakelovDeg_le_logSupSmallSectionCount_add n
    rw [Nat.cast_mul, Real.log_mul two_ne_zero
      (lt_of_lt_of_le zero_lt_one (G.one_le_distort n)).ne'] at hvc
    have hlogn2_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    set B : ℝ := cConst + Kdeg * Real.log (G.distort n) + Kdeg * (d : ℝ) * Real.log ((n : ℝ) + 2)
    have hB_nn : 0 ≤ B := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      have := Real.log_nonneg (show (1 : ℝ) ≤ A + 1 by linarith)
      have := Real.log_nonneg (G.one_le_distort n); dsimp only [B, cConst]; positivity
    have hterm_rk : rk * ((1 / 2 : ℝ) * lD) + Kdeg * rk * (Real.log 2 + Real.log (G.distort n)) +
        Kdeg * rk * Real.log (rk + 1) ≤ A * (n : ℝ) ^ d * B := by
      rw [show rk * ((1 / 2 : ℝ) * lD) + Kdeg * rk * (Real.log 2 + Real.log (G.distort n)) +
          Kdeg * rk * Real.log (rk + 1) = rk * ((1 / 2 : ℝ) * lD +
            Kdeg * (Real.log 2 + Real.log (G.distort n)) + Kdeg * Real.log (rk + 1)) by ring]
      exact (mul_le_mul_of_nonneg_left (by
        dsimp only [B, cConst]
        linarith [le_abs_self lD,
          mul_le_mul_of_nonneg_left hlog_rk (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K))])
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hrk_le hB_nn)
    have hlog_lb : (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) -
        (|C_err| * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) + A * (n : ℝ) ^ d * B) ≤
        G.logSupSmallSectionCount n := by
      change (G.H0 n).arakelovDeg ≤ G.logSupSmallSectionCount n + rk * ((1 / 2 : ℝ) * lD) +
        Kdeg * rk * (Real.log 2 + Real.log (G.distort n)) + Kdeg * rk * Real.log (rk + 1) at hvc
      have := le_abs_self C_err; have := mul_nonneg hpowd_pos.le hlogn2_nn; nlinarith
    rw [arithVolSeq, div_div_eq_mul_div, mul_comm, le_div_iff₀ (pow_pos hn_pos (d + 1)),
      show (v₀ - errSeq n) * (n : ℝ) ^ (d + 1) = ((d + 1).factorial : ℝ) *
        ((v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) -
          (|C_err| * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) + A * (n : ℝ) ^ d * B)) by
        dsimp only [errSeq, B]; rw [pow_succ]; field_simp [hfac_pos.ne', hn_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_left hlog_lb hfac_pos.le
  have hsub : Tendsto (fun n : ℕ ↦ ((v₀ - errSeq n : ℝ) : EReal)) atTop (𝓝 (v₀ : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
      (by simpa using herr_zero.const_sub v₀)
  rw [← hsub.liminf_eq]
  exact Filter.liminf_le_liminf (hev_lb.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn)
/-- **Arithmetic Volume Lower Bound (`EReal` and `ℝ`)**: under the degree-$(d+1)$ Arakelov degree
lower bound and subexponential distortion, $(v_0 : \mathrm{EReal}) \le \widehat{\mathrm{vol}}(H^0)$
unconditionally, and $v_0 \le \widehat{\mathrm{vol}}(H^0)$ whenever `G.arithVolSeq` is bounded
above. -/
theorem arithVol_ge_of_arakelovDeg_lower (G : GradedHermitianSectionRing K d V) {v₀ C_err : ℝ}
    (hdist : Tendsto (fun n : ℕ ↦ Real.log (G.distort n) / (n : ℝ)) atTop (𝓝 0))
    (hdeg : ∀ᶠ n : ℕ in atTop,
      (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) -
          C_err * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) ≤ (G.H0 n).arakelovDeg) :
    (v₀ : EReal) ≤ G.arithVolEReal ∧
      (atTop.IsBoundedUnder (· ≤ ·) G.arithVolSeq → v₀ ≤ G.arithVol) := by
  have hlim := G.liminf_arithVolSeq_ge_of_arakelovDeg_lower hdist hdeg
  refine ⟨hlim.trans Filter.liminf_le_limsup, fun hub ↦ ?_⟩
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ Filter.le_limsup_of_le hub fun _ hb ↦ ?_
  have hev : ∀ᶠ n : ℕ in atTop, y ≤ G.arithVolSeq n :=
    (Filter.eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hy) hlim)).mono fun _ hn ↦
        (EReal.coe_lt_coe_iff.mp hn).le
  obtain ⟨_, hyn, hnb⟩ := (hev.and hb).exists; exact hyn.trans hnb
/-- **Exponential Small-Section Count Lower Bound**: for every $\varepsilon > 0$, eventually
$\log \#\{s \in H^0_n : \lVert s \rVert_{\sup} \le 1\} \ge
\frac{v_0 - \varepsilon}{(d + 1)!}\,n^{d + 1}$. -/
theorem eventually_logSupSmallSectionCount_ge_of_arakelovDeg_lower
    (G : GradedHermitianSectionRing K d V) {v₀ C_err : ℝ}
    (hdist : Tendsto (fun n : ℕ ↦ Real.log (G.distort n) / (n : ℝ)) atTop (𝓝 0))
    (hdeg : ∀ᶠ n : ℕ in atTop,
      (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) -
          C_err * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) ≤ (G.H0 n).arakelovDeg)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((v₀ - ε) / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) ≤ G.logSupSmallSectionCount n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (((Filter.eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith : v₀ - ε < v₀))
      (G.liminf_arithVolSeq_ge_of_arakelovDeg_lower hdist hdeg))).mono
        fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn).and (eventually_ge_atTop 1))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hlt_n, hn1⟩ := hn₀ n hn
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
  rw [arithVolSeq, div_div_eq_mul_div, mul_comm,
    lt_div_iff₀ (pow_pos (by exact_mod_cast hn1) (d + 1))] at hlt_n
  rw [div_mul_eq_mul_div, div_le_iff₀ hfac_pos]; linarith
/-- **Existence of Nonzero Supremum-Small Sections**: whenever $v_0 > 0$, every sufficiently large
$n$ admits a nonzero section $0 \ne s \in H^0_n$ with $\lVert s \rVert_{\sup} \le 1$. -/
theorem eventually_exists_nonzero_supSmallSection_of_pos
    (G : GradedHermitianSectionRing K d V) {v₀ C_err : ℝ} (hv₀ : 0 < v₀)
    (hdist : Tendsto (fun n : ℕ ↦ Real.log (G.distort n) / (n : ℝ)) atTop (𝓝 0))
    (hdeg : ∀ᶠ n : ℕ in atTop,
      (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) -
          C_err * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) ≤ (G.H0 n).arakelovDeg) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ s : (G.H0 n).lattice, (s : V n) ≠ 0 ∧ G.supNorm n (s : V n) ≤ 1 := by
  obtain ⟨n₁, hn₁⟩ := G.eventually_logSupSmallSectionCount_ge_of_arakelovDeg_lower hdist hdeg
    (half_pos hv₀)
  refine ⟨max n₁ 1, fun n hn ↦ ?_⟩
  have hlog_pos : 0 < G.logSupSmallSectionCount n := by
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (d + 1) :=
      pow_pos (by exact_mod_cast le_trans (le_max_right _ _) hn) (d + 1)
    have hhalf : 0 < v₀ - v₀ / 2 := by linarith
    exact (by positivity : 0 < ((v₀ - v₀ / 2) / ((d + 1).factorial : ℝ)) *
      (n : ℝ) ^ (d + 1)).trans_le (hn₁ n (le_trans (le_max_left _ _) hn))
  have hcard_gt : 1 < G.supSmallSectionCount n 1 := by
    by_contra hle; push Not at hle; rw [logSupSmallSectionCount] at hlog_pos
    linarith [Real.log_nonpos (Nat.cast_nonneg (α := ℝ) (G.supSmallSectionCount n 1))
      (by exact_mod_cast hle)]
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (G.finite_supSmallSections n 1)).mp hcard_gt
  by_cases ha0 : (a : V n) = 0
  · exact ⟨b, fun hb0 ↦ hab (Subtype.ext (ha0.trans hb0.symm)), hb⟩
  · exact ⟨a, ha0, ha⟩
/-- **Euclidean Minkowski Small-Section Norm Bound** via
`SmallSectionBounds.exists_nonzero_mem_lattice_globalNormSq_le_arakelovDeg`. -/
theorem exists_nonzero_supSmallSection_globalNormSq_bound
    (G : GradedHermitianSectionRing K d V) {n : ℕ} (hrk : 0 < (G.H0 n).rank) :
    ∃ s ∈ (G.H0 n).lattice, s ≠ 0 ∧ (G.H0 n).globalNormSq s ≤
      ((Module.finrank ℚ K * (G.H0 n).rank : ℕ) : ℝ) *
        Real.exp (-2 * (G.H0 n).muHat / (Module.finrank ℚ K : ℝ)) *
        |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
  (G.H0 n).exists_nonzero_mem_lattice_globalNormSq_le_arakelovDeg hrk
/-- **Quantitative Dual Arakelov Slope Bound**: for $d \ge 1$ and $c_0 > 0$,
$\widehat{\mu}((H^0_n)^\vee) \le -\bigl(\frac{v_0}{(d + 1) c_0} - \varepsilon\bigr) n$
eventually. -/
theorem eventually_dual_muHat_le_of_arakelovDeg_lower
    (G : GradedHermitianSectionRing K d V) (hd : 1 ≤ d) (hc₀ : 0 < G.leadRankCoeff)
    {v₀ C_err : ℝ}
    (hdeg : ∀ᶠ n : ℕ in atTop,
      (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) -
          C_err * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) ≤ (G.H0 n).arakelovDeg)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (G.H0 n).dual.muHat ≤ -(v₀ / (((d + 1 : ℕ) : ℝ) * G.leadRankCoeff) - ε) * (n : ℝ) := by
  have hrk_lim := G.tendsto_rank_div_pow hd
  have hnum : Tendsto (fun n : ℕ ↦ v₀ / ((d + 1 : ℕ) : ℝ) -
      (d.factorial : ℝ) * C_err * (Real.log ((n : ℝ) + 2) / (n : ℝ)))
      atTop (𝓝 (v₀ / ((d + 1 : ℕ) : ℝ))) := by
    simpa using (tendsto_log_add_two_div_self.const_mul
      ((d.factorial : ℝ) * C_err)).const_sub (v₀ / ((d + 1 : ℕ) : ℝ))
  have hratio_lim : Tendsto (fun n : ℕ ↦
      (v₀ / ((d + 1 : ℕ) : ℝ) - (d.factorial : ℝ) * C_err * (Real.log ((n : ℝ) + 2) / (n : ℝ))) /
        ((d.factorial : ℝ) * ((G.H0 n).rank : ℝ) / (n : ℝ) ^ d))
      atTop (𝓝 (v₀ / (((d + 1 : ℕ) : ℝ) * G.leadRankCoeff))) := by
    have hdiv := hnum.div hrk_lim hc₀.ne'; rw [div_div] at hdiv; exact hdiv
  have hev_rk_pos : ∀ᶠ n : ℕ in atTop, 0 < (G.H0 n).rank := by
    filter_upwards [hrk_lim.eventually (lt_mem_nhds hc₀)] with n hn
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, mul_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (((hdeg.and (hratio_lim.eventually
    (lt_mem_nhds (sub_lt_self (v₀ / (((d + 1 : ℕ) : ℝ) * G.leadRankCoeff)) hε)))).and
    hev_rk_pos).and (eventually_ge_atTop 1))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨⟨⟨hdeg_n, hrat_n⟩, hrk_n⟩, hn1⟩ := hn₀ n hn
  have _ : FiniteDimensional K (V n) := Module.Finite.of_isFullLattice (G.H0 n).lattice
  rw [HermitianLattice.muHat_def, HermitianLattice.arakelovDeg_dual,
    show (G.H0 n).dual.rank = (G.H0 n).rank by
      rw [HermitianLattice.rank_def, HermitianLattice.rank_def, Subspace.dual_finrank_eq],
    neg_div, neg_mul, neg_le_neg_iff]
  have hrk_pos : (0 : ℝ) < ((G.H0 n).rank : ℝ) := by exact_mod_cast hrk_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hpowd_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hn_pos d
  rw [le_div_iff₀ hrk_pos, show (v₀ / (((d + 1 : ℕ) : ℝ) * G.leadRankCoeff) - ε) * (n : ℝ) *
      ((G.H0 n).rank : ℝ) = ((v₀ / (((d + 1 : ℕ) : ℝ) * G.leadRankCoeff) - ε) *
        ((d.factorial : ℝ) * ((G.H0 n).rank : ℝ) / (n : ℝ) ^ d)) *
        ((n : ℝ) ^ (d + 1) / (d.factorial : ℝ)) by
      rw [pow_succ]; field_simp [hfac_pos.ne', hpowd_pos.ne']]
  refine (mul_le_mul_of_nonneg_right ((lt_div_iff₀ (by positivity)).mp hrat_n).le
    (div_nonneg (pow_nonneg hn_pos.le (d + 1)) hfac_pos.le)).trans_eq ?_ |>.trans hdeg_n
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; field_simp [hfac_pos.ne', hn_pos.ne']
/-- **Diagonal-Frame Covolume-to-Volume Bridge** via `CovectorVolume.LogCardCovolume`:
for positive weights `w n i ≤ 1`, a degree-$(d + 1)$ lower bound on `weightedArithChi (w n)`
yields `v₀ ≤ arithSectionVolEReal d (weightedLogCard (w ·) 1)` and exact dual-slope negation. -/
theorem weightedBox_arithVol_ge_of_weightedArithChi_lower {d : ℕ}
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (w : ∀ n, ι n → ℝ)
    (hw : ∀ n i, 0 < w n i ∧ w n i ≤ 1) {v₀ C_err : ℝ}
    (hchi : ∀ᶠ n : ℕ in atTop,
      (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) -
          C_err * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) ≤
        CovectorVolume.weightedArithChi (w n)) :
    (v₀ : EReal) ≤ GradedSectionLattice.arithSectionVolEReal d
        (fun n ↦ CovectorVolume.weightedLogCard (w n) 1) ∧
      ∀ n, CovectorVolume.weightedArithSlope (fun i ↦ (w n i)⁻¹) =
        -CovectorVolume.weightedArithSlope (w n) := by
  refine ⟨?_, fun n ↦ CovectorVolume.weightedArithSlope_inv (w n)⟩
  rw [GradedSectionLattice.arithSectionVolEReal_def]
  have hsub : Tendsto (fun n : ℕ ↦ ((v₀ - ((d + 1).factorial : ℝ) * |C_err| *
      (Real.log ((n : ℝ) + 2) / (n : ℝ)) : ℝ) : EReal)) atTop (𝓝 (v₀ : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
      (by simpa using (tendsto_log_add_two_div_self.const_mul
        (((d + 1).factorial : ℝ) * |C_err|)).const_sub v₀)
  refine (hsub.liminf_eq.symm.le.trans (Filter.liminf_le_liminf ?_)).trans Filter.liminf_le_limsup
  filter_upwards [hchi, eventually_ge_atTop 1] with n hn hn1
  rw [EReal.coe_le_coe_iff, GradedSectionLattice.rescaledH0Seq_eq_div]
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hmul := mul_le_mul_of_nonneg_left (show (v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) -
      |C_err| * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2) ≤ CovectorVolume.weightedLogCard (w n) 1 by
    have := le_abs_self C_err
    have := mul_nonneg (pow_nonneg hn_pos.le d) (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + 2))
    nlinarith [CovectorVolume.weightedArithChi_le_weightedLogCard_one (hw n)])
    (div_nonneg hfac_pos.le (pow_pos hn_pos (d + 1)).le)
  rwa [show ((d + 1).factorial : ℝ) / (n : ℝ) ^ (d + 1) *
      ((v₀ / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ (d + 1) -
        |C_err| * (n : ℝ) ^ d * Real.log ((n : ℝ) + 2)) =
      v₀ - ((d + 1).factorial : ℝ) * |C_err| * (Real.log ((n : ℝ) + 2) / (n : ℝ)) by
    rw [pow_succ]; field_simp [hfac_pos.ne', hn_pos.ne']] at hmul

end GradedHermitianSectionRing

end GradedSectionRings

/-! ### Section 2: Moriwaki–Yuan Bigness, Siu Difference Inequality, and Metric Twist Control -/

section MoriwakiYuanSystems

/-- Conjugate-invariant semipositive nef Hermitian line-bundle intersection system of arithmetic
dimension `d + 1`, coupling an `IsArithmeticPairing`, its semipositive `IsArithNefCone`, and a
complex-conjugation involution `conjInv` preserving the pairing, twists, and nef cone. -/
structure ArakelovIntersectionPairing (d : ℕ) (P PK : Type*)
    [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK] where
  /-- Symmetric `(d + 1)`-linear arithmetic intersection pairing. -/
  B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ
  /-- Symmetric `d`-linear generic-fiber intersection pairing. -/
  BK : (Fin d → PK) →ₘₗ[ℝ] ℝ
  /-- Generic-fiber restriction map. -/
  res : P →ₗ[ℝ] PK
  /-- Constant-metric twist embedding $c \mapsto \overline{\mathcal{O}}(c)$. -/
  constTwist : ℝ →ₗ[ℝ] P
  /-- Complex-conjugation involution on arithmetic line-bundle classes. -/
  conjInv : P ≃ₗ[ℝ] P
  /-- Semipositive arithmetic nef cone. -/
  nefCone : ConvexCone ℝ P
  /-- Deligne arithmetic intersection pairing axioms. -/
  isPairing : IsArithmeticPairing d B BK res constTwist
  /-- Nef-cone nonnegativity and monotonicity axioms. -/
  isNefCone : IsArithNefCone d B BK res constTwist nefCone
  /-- Complex conjugation is an involution. -/
  conjInv_involutive : ∀ x : P, conjInv (conjInv x) = x
  /-- Arithmetic intersection numbers are conjugate-invariant. -/
  B_conjInv : ∀ L : Fin (d + 1) → P, B (conjInv ∘ L) = B L
  /-- Constant-metric twists are fixed by complex conjugation. -/
  conjInv_constTwist : ∀ c : ℝ, conjInv (constTwist c) = constTwist c
  /-- The semipositive nef cone is stable under complex conjugation. -/
  conjInv_mem_nefCone : ∀ {L : P}, L ∈ nefCone → conjInv L ∈ nefCone

namespace ArakelovIntersectionPairing

variable {d : ℕ} {P PK : Type*}
variable [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]
/-- Top arithmetic self-intersection $\widehat{c}_1(\overline{L})^{d + 1}$. -/
@[expose] def selfIntersection (S : ArakelovIntersectionPairing d P PK) (L : P) : ℝ :=
  S.B.evalDiag L
/-- Mixed intersection $\widehat{c}_1(\overline{A})^d \cdot \widehat{c}_1(\overline{B})$. -/
@[expose] def mixedIntersection (S : ArakelovIntersectionPairing d P PK) (A B : P) : ℝ :=
  S.B (Fin.cons B (fun _ : Fin d ↦ A))
/-- Generic-fiber degree $\deg(L) = c_1(L)^d$. -/
@[expose] def genericDeg (S : ArakelovIntersectionPairing d P PK) (L : P) : ℝ :=
  S.BK.evalDiag (S.res L)
/-- Constant-metric twist $\overline{L}(c) := \overline{L} + \overline{\mathcal{O}}(c)$. -/
@[expose] def twist (S : ArakelovIntersectionPairing d P PK) (L : P) (c : ℝ) : P :=
  L + S.constTwist c
/-- Yuan's Siu difference $\widehat{c}_1(\overline{A})^{d + 1} - (d + 1)\,
\widehat{c}_1(\overline{A})^d \cdot \widehat{c}_1(\overline{B})$. -/
@[expose] def siuDiff (S : ArakelovIntersectionPairing d P PK) (A B : P) : ℝ :=
  S.selfIntersection A - ((d + 1 : ℕ) : ℝ) * S.mixedIntersection A B
/-- Conjugate-invariance predicate `S.conjInv L = L`. -/
@[expose] def IsConjInvariant (S : ArakelovIntersectionPairing d P PK) (L : P) : Prop :=
  S.conjInv L = L
/-- Critical constant-metric twist threshold
$(\alpha (d + 1)! - \widehat{c}_1(\overline{A})^{d + 1}) / ((d + 1)\,\deg(A))$. -/
@[expose] noncomputable def minimalTwistThreshold (S : ArakelovIntersectionPairing d P PK) (A : P)
    (α : ℝ) : ℝ :=
  (α * ((d + 1).factorial : ℝ) - S.selfIntersection A) / (((d + 1 : ℕ) : ℝ) * S.genericDeg A)
/-- Conjugate-invariance of top self-intersection and twist stability of `IsConjInvariant`. -/
theorem selfIntersection_conjInv_and_twist (S : ArakelovIntersectionPairing d P PK) (L : P)
    (c : ℝ) : S.selfIntersection (S.conjInv L) = S.selfIntersection L ∧
      (S.IsConjInvariant L → S.IsConjInvariant (S.twist L c)) :=
  ⟨by
    rw [selfIntersection, selfIntersection, MultilinearMap.evalDiag_apply,
      MultilinearMap.evalDiag_apply]
    exact S.B_conjInv _,
    fun hL ↦ by rw [IsConjInvariant, twist, map_add, hL, S.conjInv_constTwist]⟩
/-- Exact constant-metric twist covariance on top arithmetic self-intersection. -/
theorem selfIntersection_twist (S : ArakelovIntersectionPairing d P PK) (L : P) (c : ℝ) :
    S.selfIntersection (S.twist L c) =
      S.selfIntersection L + ((d + 1 : ℕ) : ℝ) * c * S.genericDeg L :=
  evalDiag_add_constTwist S.isPairing L c
/-- **Moriwaki Arithmetic Volume Evaluation, Nef Nonnegativity, and Monotone Lower Bound** via
`ArakelovHilbertSamuel.arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt`. -/
theorem moriwaki_arithVolume_eq_and_lower (S : ArakelovIntersectionPairing d P PK) {A : P}
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d S.B A r Λ K) :
    arithVolume d (fun m ↦ h0Hat (Λ m) (K m)) = S.selfIntersection A ∧
      (A ∈ S.nefCone → 0 ≤ arithVolume d (fun m ↦ h0Hat (Λ m) (K m))) ∧
      (∀ h : ℕ → ℝ, (∀ᶠ m : ℕ in atTop, h0Hat (Λ m) (K m) ≤ h m) →
        atTop.IsBoundedUnder (· ≤ ·) (arithVolumeSeq d h) →
        S.selfIntersection A ≤ arithVolume d h) := by
  refine ⟨arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHS,
    fun hA ↦ arithVolume_nonneg_of_mem_arithNefCone S.isNefCone hA hHS, fun h hdom hub ↦ ?_⟩
  have hlim' : Tendsto (arithVolumeSeq d (fun m ↦ h0Hat (Λ m) (K m))) atTop
      (𝓝 (S.selfIntersection A)) :=
    (tendsto_h0Hat_eq_evalDiag_of_hasArithHilbertSamuelAt hHS).congr fun m ↦
      (arithVolumeSeq_def d (fun k ↦ h0Hat (Λ k) (K k)) m).symm
  rw [← hlim'.limsup_eq, arithVolume_def]
  refine Filter.limsup_le_limsup (hdom.mono fun m hm ↦ ?_)
    hlim'.isBoundedUnder_ge.isCoboundedUnder_le hub
  rw [arithVolumeSeq_def, arithVolumeSeq_def]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) (by positivity)
/-- **Moriwaki's Arithmetic Volume Lower Bound (`EReal`, Zero Upper Successive-Minima
Hypothesis)**: polynomial rank growth $r(m) = O(m^d)$, subexponential Gromov comparison, and
$\liminf \frac{(d + 1)!}{m^{d + 1}}\widehat{\chi}(\Lambda_m) \ge \widehat{c}_1(\overline{A})^{d+1}$
imply $\widehat{\mathrm{vol}}(\overline{A}) \ge \widehat{c}_1(\overline{A})^{d + 1}$. -/
theorem moriwaki_arithVolumeEReal_ge_selfIntersection (S : ArakelovIntersectionPairing d P PK)
    (A : P) {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))} {C_g : ℕ → ℝ} {M_g : ℝ}
    (hr_growth : ∃ C_r > 0, ∀ᶠ m in atTop, (r m : ℝ) ≤ C_r * (m : ℝ) ^ d)
    (hC_pos : ∀ᶠ m in atTop, 0 < C_g m) (hM_pos : 0 < M_g)
    (hgromov : ∀ᶠ m in atTop, (C_g m)⁻¹ • euclideanUnitBall (r m) ≤ K m ∧
      K m ≤ M_g • euclideanUnitBall (r m))
    (hC_subexp : Tendsto (fun m : ℕ ↦ Real.log (C_g m) / (m : ℝ)) atTop (𝓝 0))
    (hchi_lim : (S.selfIntersection A : EReal) ≤
      Filter.liminf (fun m : ℕ ↦
        (arithVolumeSeq d (fun k ↦ arithEulerChar (Λ k) volume) m : EReal)) atTop) :
    (S.selfIntersection A : EReal) ≤
      GradedSectionLattice.arithSectionVolEReal d (fun m ↦ h0Hat (Λ m) (K m)) := by
  obtain ⟨C_r, _, hCr⟩ := hr_growth
  let Bm : ℕ → ℝ := fun m ↦ Real.log (max (C_g m) 1) +
      (1 / 2 : ℝ) * (Real.log (max C_r 1) + (d : ℝ) * Real.log ((m : ℝ) + 2))
  let err : ℕ → ℝ := fun m ↦ ((d + 1).factorial : ℝ) * C_r * (Bm m / (m : ℝ))
  have herr_zero : Tendsto err atTop (𝓝 0) := by
    have hlogC : Tendsto (fun m : ℕ ↦ Real.log (max (C_g m) 1) / (m : ℝ)) atTop (𝓝 0) := by
      have hmax : Tendsto (fun m : ℕ ↦ max (Real.log (C_g m) / (m : ℝ)) 0) atTop (𝓝 0) := by
        simpa using hC_subexp.max (tendsto_const_nhds (x := (0 : ℝ)))
      refine hmax.congr' ?_
      filter_upwards [hC_pos, eventually_gt_atTop 0] with m hmpos hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rcases le_total (C_g m) 1 with hle | hle
      · rw [max_eq_right hle, Real.log_one, zero_div,
          max_eq_right (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hmpos.le hle) hm_pos.le)]
      · rw [max_eq_left hle, max_eq_left (div_nonneg (Real.log_nonneg hle) hm_pos.le)]
    have hlogr : Tendsto (fun m : ℕ ↦
        (Real.log (max C_r 1) + (d : ℝ) * Real.log ((m : ℝ) + 2)) / (m : ℝ)) atTop (𝓝 0) := by
      simpa [add_div, mul_div_assoc] using (tendsto_const_div_atTop_nhds_zero_nat
        (Real.log (max C_r 1))).add (tendsto_log_add_two_div_self.const_mul (d : ℝ))
    simpa [err, Bm, add_div, mul_div_assoc] using
      (hlogC.add (hlogr.const_mul (1 / 2 : ℝ))).const_mul (((d + 1).factorial : ℝ) * C_r)
  have hev_ineq : ∀ᶠ m : ℕ in atTop,
      arithVolumeSeq d (fun k ↦ arithEulerChar (Λ k) volume) m - err m ≤
        GradedSectionLattice.rescaledH0Seq d (fun k ↦ h0Hat (Λ k) (K k)) m := by
    filter_upwards [hCr, hC_pos, hgromov, eventually_ge_atTop 1] with m hmCr hmC hgm hm1
    have hlb := (h0Hat_gromov_distortion_bounds (Λ m) (K m) hmC hM_pos hgm.1 hgm.2).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hlogC_le : Real.log (C_g m) ≤ Real.log (max (C_g m) 1) :=
      Real.log_le_log hmC (le_max_left _ _)
    have hlogr_le : Real.log (r m : ℝ) ≤
        Real.log (max C_r 1) + (d : ℝ) * Real.log ((m : ℝ) + 2) := by
      rcases Nat.eq_zero_or_pos (r m) with h0 | hrp
      · rw [h0, Nat.cast_zero, Real.log_zero]
        have := Real.log_nonneg (le_max_right C_r 1)
        have := Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) + 2 by linarith); positivity
      · have hlog := Real.log_le_log (by exact_mod_cast hrp) (hmCr.trans (mul_le_mul
          (le_max_left C_r 1)
          (pow_le_pow_left₀ hm_pos.le (show (m : ℝ) ≤ (m : ℝ) + 2 by linarith) d)
          (by positivity) (le_trans zero_le_one (le_max_right C_r 1))))
        rwa [Real.log_mul (lt_max_of_lt_right zero_lt_one).ne' (by positivity),
          Real.log_pow] at hlog
    have hloss : (r m : ℝ) * (Real.log (C_g m) + (1 / 2 : ℝ) * Real.log (r m : ℝ)) ≤
        C_r * (m : ℝ) ^ d * Bm m := by
      have hBm_nn : 0 ≤ Bm m := by
        have := Real.log_nonneg (le_max_right (C_g m) 1)
        have := Real.log_nonneg (le_max_right C_r 1)
        have := Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) + 2 by linarith)
        dsimp only [Bm]; positivity
      exact (mul_le_mul_of_nonneg_left (by dsimp only [Bm]; linarith) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hmCr hBm_nn)
    rw [GradedSectionLattice.rescaledH0Seq_eq_div, arithVolumeSeq_def, div_mul_eq_mul_div,
      show err m = ((d + 1).factorial : ℝ) * (C_r * (m : ℝ) ^ d * Bm m) / (m : ℝ) ^ (d + 1) by
        dsimp only [err]; rw [pow_succ]; field_simp [hm_pos.ne'], ← sub_div, ← mul_sub]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hfac_pos.le)
      (pow_pos hm_pos (d + 1)).le
  rw [GradedSectionLattice.arithSectionVolEReal_def]
  refine (le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_).trans Filter.liminf_le_limsup
  induction y using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hy not_top_lt
  | coe r =>
    have hr_lt : r < S.selfIntersection A := EReal.coe_lt_coe_iff.mp hy
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(Filter.eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith :
        (r + S.selfIntersection A) / 2 < S.selfIntersection A)) hchi_lim)).mono fun _ hm ↦
          EReal.coe_lt_coe_iff.mp hm,
      herr_zero.eventually (gt_mem_nhds (by linarith : 0 < (S.selfIntersection A - r) / 2)),
      hev_ineq] with _ hm_chi hm_err hm_in
    exact EReal.coe_le_coe_iff.mpr (by linarith)
/-- **Chow-Ring Bridge** identifying the multilinear Siu difference with
`ArithmeticSiuBigness.siuIntersectionDiff_eq_arithVol_sub`. -/
theorem chow_siuDiff_eq_siuIntersectionDiff {R : Type*} [CommRing R] [Algebra ℝ R]
    (arithDeg : R →ₗ[ℝ] ℝ) (L M : R) :
    (chowArithmeticPairing d arithDeg).evalDiag L -
        ((d + 1 : ℕ) : ℝ) * chowArithmeticPairing d arithDeg (Fin.cons M (fun _ : Fin d ↦ L)) =
      FiltrationPigeonhole.siuIntersectionDiff arithDeg d L M := by
  rw [ArithmeticSiuBigness.siuIntersectionDiff_eq_arithVol_sub, chowArithmeticPairing_apply,
    MultilinearMap.evalDiag_apply, chowArithmeticPairing_apply, arithVol_def,
    show (∏ _ : Fin (d + 1), L) = L ^ (d + 1) by simp,
    show (∏ i : Fin (d + 1), Fin.cons M (fun _ : Fin d ↦ L) i) = L ^ d * M by
      rw [Fin.prod_univ_succ, Fin.cons_zero]; simp [mul_comm],
    Nat.cast_add, Nat.cast_one]
private lemma pairing_add_smul_tendsto (B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ) (u v : Fin (d + 1) → P) :
    Tendsto (fun ε : ℝ ↦ B (fun i ↦ u i + ε • v i)) (𝓝 0) (𝓝 (B u)) := by
  have hexp : ∀ ε : ℝ, B (fun i ↦ u i + ε • v i) =
      ∑ s : Finset (Fin (d + 1)), ε ^ s.card * B (fun i ↦ if i ∈ s then v i else u i) := fun ε ↦ by
    rw [show (fun i ↦ u i + ε • v i) = fun i ↦ ε • v i + u i by ext i; rw [add_comm],
      pairing_add_eq_sum_finset]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show (fun i ↦ if i ∈ s then ε • v i else u i) =
      fun i ↦ (if i ∈ s then ε else 1) • (if i ∈ s then v i else u i) by ext i; split_ifs <;> simp,
      B.map_smul_univ, smul_eq_mul]; simp
  simp_rw [hexp]
  have hcont : Continuous fun ε : ℝ ↦
      ∑ s : Finset (Fin (d + 1)), ε ^ s.card * B (fun i ↦ if i ∈ s then v i else u i) := by
    fun_prop
  have hval : (∑ s : Finset (Fin (d + 1)),
      (0 : ℝ) ^ s.card * B (fun i ↦ if i ∈ s then v i else u i)) = B u :=
    (Finset.sum_eq_single ∅ (fun s _ hs ↦ by
      rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ ∅) h)).trans (by simp)
  simpa [hval] using hcont.tendsto 0
private lemma siuDiff_add_smul_tendsto (S : ArakelovIntersectionPairing d P PK) (A B H : P) :
    Tendsto (fun ε : ℝ ↦ S.siuDiff (A + ε • H) (B + ε • H)) (𝓝 0) (𝓝 (S.siuDiff A B)) := by
  have hself : Tendsto (fun ε : ℝ ↦ S.selfIntersection (A + ε • H)) (𝓝 0)
      (𝓝 (S.selfIntersection A)) := by
    rw [selfIntersection, MultilinearMap.evalDiag_apply]
    exact (pairing_add_smul_tendsto S.B (fun _ ↦ A) (fun _ ↦ H)).congr fun ε ↦
      (MultilinearMap.evalDiag_apply S.B (A + ε • H)).symm
  have hmix : Tendsto (fun ε : ℝ ↦ S.mixedIntersection (A + ε • H) (B + ε • H)) (𝓝 0)
      (𝓝 (S.mixedIntersection A B)) :=
    (pairing_add_smul_tendsto S.B (Fin.cons B (fun _ : Fin d ↦ A)) (fun _ ↦ H)).congr fun ε ↦ by
      rw [mixedIntersection]; congr 1; ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  exact hself.sub (hmix.const_mul ((d + 1 : ℕ) : ℝ))
/-- **Yuan's Arithmetic Siu Difference Inequality (`EReal`-Valued, Zero Continuity on `V`)**
(Yuan 2008, Theorem 2.2): on `S.nefCone × S.nefCone`,
$\widehat{c}_1(\overline{A})^{d + 1} - (d + 1)\,\widehat{c}_1(\overline{A})^d \cdot
\widehat{c}_1(\overline{B}) \le V(\overline{A} - \overline{B})$. -/
theorem yuan_nef_siu_difference_inequality_ereal (S : ArakelovIntersectionPairing d P PK)
    (V : P → EReal) (Ample : Set P) (H : P)
    (hPert : ∀ X ∈ S.nefCone, ∀ ε : ℝ, 0 < ε → X + ε • H ∈ Ample)
    (hAmpleSiu : ∀ X ∈ Ample, ∀ Y ∈ Ample, (S.siuDiff X Y : EReal) ≤ V (X - Y))
    {A B : P} (hA : A ∈ S.nefCone) (hB : B ∈ S.nefCone) :
    (S.siuDiff A B : EReal) ≤ V (A - B) := by
  have htend : Tendsto (fun n : ℕ ↦ ((S.siuDiff (A + (1 / ((n : ℝ) + 1)) • H)
      (B + (1 / ((n : ℝ) + 1)) • H) : ℝ) : EReal)) atTop (𝓝 (S.siuDiff A B : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
      ((S.siuDiff_add_smul_tendsto A B H).comp
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hsub : (A + (1 / ((n : ℝ) + 1)) • H) - (B + (1 / ((n : ℝ) + 1)) • H) = A - B := by abel
  simpa [hsub] using hAmpleSiu _ (hPert A hA (1 / ((n : ℝ) + 1)) hpos) _
    (hPert B hB (1 / ((n : ℝ) + 1)) hpos)
/-- **Yuan's Arithmetic Siu Difference Inequality (`ℝ`-Valued, Zero Continuity on `V`)** and
strict-positivity bigness criterion on `S.nefCone × S.nefCone`. -/
theorem yuan_nef_siu_difference_inequality (S : ArakelovIntersectionPairing d P PK)
    (V : P → ℝ) (Ample : Set P) (H : P)
    (hPert : ∀ X ∈ S.nefCone, ∀ ε : ℝ, 0 < ε → X + ε • H ∈ Ample)
    (hAmpleSiu : ∀ X ∈ Ample, ∀ Y ∈ Ample, S.siuDiff X Y ≤ V (X - Y))
    {A B : P} (hA : A ∈ S.nefCone) (hB : B ∈ S.nefCone) :
    S.siuDiff A B ≤ V (A - B) ∧
      (((d + 1 : ℕ) : ℝ) * S.mixedIntersection A B < S.selfIntersection A → 0 < V (A - B)) := by
  have hle : S.siuDiff A B ≤ V (A - B) := EReal.coe_le_coe_iff.mp <|
    S.yuan_nef_siu_difference_inequality_ereal (fun X ↦ (V X : EReal)) Ample H hPert
      (fun X hX Y hY ↦ EReal.coe_le_coe_iff.mpr (hAmpleSiu X hX Y hY)) hA hB
  exact ⟨hle, fun hlt ↦ (sub_pos.mpr hlt).trans_le hle⟩
/-- **Exact Constant-Metric Twist Covariance** via `ArakelovHilbertSamuel`:
$\widehat{\mathrm{vol}}(\overline{A}(c)) = \widehat{\mathrm{vol}}(\overline{A}) +
(d + 1) c\,\deg(A)$. -/
theorem arithVolume_twist_eq_add_mul_genericDeg (S : ArakelovIntersectionPairing d P PK)
    {A : P} {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d S.B A r Λ K) {c : ℝ} (hc : 0 ≤ c)
    (hr : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / ((m : ℝ) ^ d))
      atTop (𝓝 (S.genericDeg A))) :
    arithVolume d (fun m ↦ h0Hat (Real.exp (-(m : ℝ) * c) • Λ m) (K m)) =
      arithVolume d (fun m ↦ h0Hat (Λ m) (K m)) + ((d + 1 : ℕ) : ℝ) * c * S.genericDeg A := by
  have htw := arithVolume_add_constTwist_eq S.isPairing hHS hc hr
  rw [htw.1, htw.2, arithVolume_eq_evalDiag_of_hasArithHilbertSamuelAt hHS, genericDeg]
/-- **Sharp Minimal Constant-Metric Twist Threshold for Exponential Small Sections**:
for $\deg(A) > 0$ and $\alpha > 0$, any twist $c \ge 0$ exceeding
$c_{\min}(A, \alpha) := S.\mathrm{minimalTwistThreshold}\; A\; \alpha$ (in particular
$c = \max(0, c_{\min}(A, \alpha)) + \delta$, $\delta > 0$) eventually yields at least
$\exp(\alpha m^{d + 1})$ small sections and a nonzero small section, whereas any
$0 \le c' < c_{\min}(A, \alpha)$ eventually falls strictly below $\exp(\alpha m^{d + 1})$. -/
theorem minimalTwist_exp_smallSections_bounds (S : ArakelovIntersectionPairing d P PK)
    {A : P} {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d S.B A r Λ K) (hdeg_pos : 0 < S.genericDeg A)
    (hr : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / ((m : ℝ) ^ d))
      atTop (𝓝 (S.genericDeg A))) {α : ℝ} (hα : 0 < α) :
    (∀ c : ℝ, 0 ≤ c → S.minimalTwistThreshold A α < c →
      (∀ᶠ m : ℕ in atTop, Real.exp (α * (m : ℝ) ^ (d + 1)) ≤
          (smallSectionCount (Real.exp (-(m : ℝ) * c) • Λ m) (K m) : ℝ)) ∧
        (∀ᶠ m : ℕ in atTop, ∃ s : EuclideanSpace ℝ (Fin (r m)),
          s ∈ smallSectionSet (Real.exp (-(m : ℝ) * c) • Λ m) (K m) ∧ s ≠ 0)) ∧
    (∀ c' : ℝ, 0 ≤ c' → c' < S.minimalTwistThreshold A α → ∀ᶠ m : ℕ in atTop,
      (smallSectionCount (Real.exp (-(m : ℝ) * c') • Λ m) (K m) : ℝ) <
        Real.exp (α * (m : ℝ) ^ (d + 1))) := by
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
  refine ⟨fun c hc hgt ↦ ?_, fun c' hc' hlt ↦ ?_⟩
  · let Λc : ∀ m : ℕ, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))) :=
      fun m ↦ Real.exp (-(m : ℝ) * c) • Λ m
    have : ∀ m, NeZero (Real.exp (-(m : ℝ) * c)) := fun m ↦ ⟨(Real.exp_pos _).ne'⟩
    have _ : ∀ m, DiscreteTopology (Λc m) := fun m ↦ inferInstance
    have _ : ∀ m, IsZLattice ℝ (Λc m) := fun m ↦ inferInstance
    have hHSc : HasArithHilbertSamuelAt d S.B (S.twist A c) r Λc K :=
      hasArithHilbertSamuelAt_add_constTwist S.isPairing hHS hc hr
    have hvol_gt : α * ((d + 1).factorial : ℝ) < S.B.evalDiag (S.twist A c) := by
      have hmul := (div_lt_iff₀ (by positivity : 0 < ((d + 1 : ℕ) : ℝ) * S.genericDeg A)).mp hgt
      have heq := S.selfIntersection_twist A c; rw [selfIntersection] at heq; linarith
    refine ⟨?_, eventually_exists_nonzero_smallSection_of_evalDiag_pos hHSc
      (by linarith [mul_pos hα hfac_pos])⟩
    filter_upwards [eventually_exp_le_smallSectionCount_of_evalDiag_pos hHSc
      (sub_pos.mpr hvol_gt)] with m hm
    rwa [show (S.B.evalDiag (S.twist A c) -
        (S.B.evalDiag (S.twist A c) - α * ((d + 1).factorial : ℝ))) *
        (m : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) = α * (m : ℝ) ^ (d + 1) by
      field_simp [hfac_pos.ne']; ring] at hm
  · let Λc' : ∀ m : ℕ, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))) :=
      fun m ↦ Real.exp (-(m : ℝ) * c') • Λ m
    have : ∀ m, NeZero (Real.exp (-(m : ℝ) * c')) := fun m ↦ ⟨(Real.exp_pos _).ne'⟩
    have _ : ∀ m, DiscreteTopology (Λc' m) := fun m ↦ inferInstance
    have _ : ∀ m, IsZLattice ℝ (Λc' m) := fun m ↦ inferInstance
    have hHSc' : HasArithHilbertSamuelAt d S.B (S.twist A c') r Λc' K :=
      hasArithHilbertSamuelAt_add_constTwist S.isPairing hHS hc' hr
    have hvol_lt : S.B.evalDiag (S.twist A c') < α * ((d + 1).factorial : ℝ) := by
      have hmul := (lt_div_iff₀ (by positivity : 0 < ((d + 1 : ℕ) : ℝ) * S.genericDeg A)).mp hlt
      have heq := S.selfIntersection_twist A c'; rw [selfIntersection] at heq; linarith
    filter_upwards [(tendsto_h0Hat_eq_evalDiag_of_hasArithHilbertSamuelAt hHSc').eventually
      (gt_mem_nhds hvol_lt), eventually_ge_atTop 1] with m hm hm1
    have hcnt_pos : (0 : ℝ) < (smallSectionCount (Λc' m) (K m) : ℝ) := by
      exact_mod_cast smallSectionCount_pos (Λc' m) ((hasArithHilbertSamuelAt_iff.mp hHSc').1 m)
    have hexp := Real.exp_lt_exp.mpr (show h0Hat (Λc' m) (K m) < α * (m : ℝ) ^ (d + 1) by
      have := (div_lt_iff₀ (pow_pos (by exact_mod_cast hm1 : (0 : ℝ) < (m : ℝ)) (d + 1))).mp hm
      nlinarith)
    rwa [h0Hat_def, Real.exp_log hcnt_pos] at hexp
/-- **Quantitative Upper Bound on Twisted Dual Arakelov Slopes** ($c \ge 0$) and asymptotic slope
$\widehat{\chi}(\Lambda_m^\vee)/(m r(m)) \to -\widehat{c}_1(\overline{A})^{d+1}/((d+1)\deg(A))$. -/
theorem dual_arithEulerChar_slope_and_twist_bound (S : ArakelovIntersectionPairing d P PK) {A : P}
    {r : ℕ → ℕ} {Λ : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m)))}
    [∀ m, DiscreteTopology (Λ m)] [∀ m, IsZLattice ℝ (Λ m)]
    {K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (r m)))}
    (hHS : HasArithHilbertSamuelAt d S.B A r Λ K) (hdeg_pos : 0 < S.genericDeg A)
    (hr : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / ((m : ℝ) ^ d))
      atTop (𝓝 (S.genericDeg A))) :
    Tendsto (fun m : ℕ ↦ (arithEulerChar (ZLattice.dual (Λ m)) volume / (r m : ℝ)) / (m : ℝ))
      atTop (𝓝 (-(S.selfIntersection A / (((d + 1 : ℕ) : ℝ) * S.genericDeg A)))) ∧
    ∀ {c ε : ℝ}, 0 ≤ c → 0 < ε → ∀ᶠ m : ℕ in atTop,
      arithEulerChar (ZLattice.dual (Real.exp (-(m : ℝ) * c) • Λ m)) volume /
          (r m : ℝ) ≤
        -(S.selfIntersection A / (((d + 1 : ℕ) : ℝ) * S.genericDeg A) + c - ε) * (m : ℝ) := by
  have hbase : ∀ (A' : P) (Λ' : ∀ m, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))))
      [∀ m, DiscreteTopology (Λ' m)] [∀ m, IsZLattice ℝ (Λ' m)],
      HasArithHilbertSamuelAt d S.B A' r Λ' K → 0 < S.genericDeg A' →
      Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (r m : ℝ) / ((m : ℝ) ^ d))
        atTop (𝓝 (S.genericDeg A')) →
      Tendsto (fun m : ℕ ↦ (arithEulerChar (ZLattice.dual (Λ' m)) volume / (r m : ℝ)) / (m : ℝ))
        atTop (𝓝 (-(S.selfIntersection A' / (((d + 1 : ℕ) : ℝ) * S.genericDeg A')))) := by
    intro A' Λ' _ _ hHS' hdp' hr'
    have hquot := ((hasArithHilbertSamuelAt_iff.mp hHS').2.2.2.2.2.neg).div
      (hr'.const_mul ((d + 1 : ℕ) : ℝ)) (by positivity : ((d + 1 : ℕ) : ℝ) * S.genericDeg A' ≠ 0)
    rw [neg_div] at hquot; refine hquot.congr' ?_
    filter_upwards [hr'.eventually (lt_mem_nhds hdp'), eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hr_pos : (0 : ℝ) < (r m : ℝ) := by
      by_contra hle; push Not at hle
      rw [le_antisymm hle (Nat.cast_nonneg _), mul_zero, zero_div] at hm; exact lt_irrefl 0 hm
    dsimp only [Pi.div_apply]
    rw [show arithEulerChar (ZLattice.dual (Λ' m)) volume = -arithEulerChar (Λ' m) volume by
        rw [arithEulerChar_def, arithEulerChar_def, ZLattice.covolume_dual, Real.log_inv, neg_neg],
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hm_pos.ne', hfac_pos.ne', (pow_pos hm_pos d).ne', hr_pos.ne']
  refine ⟨hbase A Λ hHS hdeg_pos hr, fun {c ε} hc hε ↦ ?_⟩
  let Λc : ∀ m : ℕ, Submodule ℤ (EuclideanSpace ℝ (Fin (r m))) :=
    fun m ↦ Real.exp (-(m : ℝ) * c) • Λ m
  have : ∀ m, NeZero (Real.exp (-(m : ℝ) * c)) := fun m ↦ ⟨(Real.exp_pos _).ne'⟩
  have _ : ∀ m, DiscreteTopology (Λc m) := fun m ↦ inferInstance
  have _ : ∀ m, IsZLattice ℝ (Λc m) := fun m ↦ inferInstance
  have hdeg_eq : S.genericDeg (S.twist A c) = S.genericDeg A := by
    rw [genericDeg, genericDeg, twist, S.isPairing.res_add_constTwist]
  have hlim := hbase (S.twist A c) Λc
    (hasArithHilbertSamuelAt_add_constTwist S.isPairing hHS hc hr)
    (hdeg_eq ▸ hdeg_pos) (hdeg_eq ▸ hr)
  rw [show -(S.selfIntersection (S.twist A c) /
      (((d + 1 : ℕ) : ℝ) * S.genericDeg (S.twist A c))) =
      -(S.selfIntersection A / (((d + 1 : ℕ) : ℝ) * S.genericDeg A) + c) by
    rw [S.selfIntersection_twist, hdeg_eq]
    have hden_ne : ((d + 1 : ℕ) : ℝ) * S.genericDeg A ≠ 0 := by positivity
    field_simp [hden_ne]] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by linarith :
    -(S.selfIntersection A / (((d + 1 : ℕ) : ℝ) * S.genericDeg A) + c) <
      -(S.selfIntersection A / (((d + 1 : ℕ) : ℝ) * S.genericDeg A) + c - ε))),
    eventually_ge_atTop 1] with m hm hm1
  exact ((div_lt_iff₀ (by exact_mod_cast hm1 : (0 : ℝ) < (m : ℝ))).mp hm).le
/-- **Mahler–Banaszczyk Dual Minima Transference** via `CovectorVolume.MinimaDuality`. -/
theorem dual_firstMinima_product_bound {r : ℕ} (hr : 0 < r)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    let i0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) :=
      ⟨0, by simpa [finrank_euclideanSpace_fin] using hr⟩
    1 ≤ CovectorVolume.euclideanMinima Λ i0 * CovectorVolume.euclideanMinima (ZLattice.dual Λ)
        ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1 - i0.1, by omega⟩ ∧
      CovectorVolume.euclideanMinima Λ i0 * CovectorVolume.euclideanMinima (ZLattice.dual Λ)
        ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1 - i0.1, by omega⟩ ≤
        (2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) /
          CovectorVolume.unitBallVolume (EuclideanSpace ℝ (Fin r))) ^ 2 :=
  CovectorVolume.transference_two_sided_bounds Λ ⟨0, by simpa [finrank_euclideanSpace_fin] using hr⟩

end ArakelovIntersectionPairing

end MoriwakiYuanSystems

/-! ### Section 3: Minkowski First-Minimum Log-Reciprocal Integrability on Cusp Neighborhoods -/

section CuspLogIntegrability

variable {Z : Type*}
/-- Positive logarithmic cusp height $\log^+(r / \lambda_1(z)) = \max(0, \log(r/\lambda_1(z)))$. -/
@[expose] noncomputable def cuspLogPlus (r : ℝ) (lambda₁ : Z → ℝ) (z : Z) : ℝ :=
  max 0 (Real.log (r / lambda₁ z))
/-- Nonnegativity of `cuspLogPlus`. -/
theorem cuspLogPlus_nonneg (r : ℝ) (lambda₁ : Z → ℝ) (z : Z) : 0 ≤ cuspLogPlus r lambda₁ z :=
  le_max_left 0 _
/-- Tail-event equivalence: for $r, u, \lambda_1(z) > 0$,
$u \le \log^+(r / \lambda_1(z)) \iff \lambda_1(z) \le r e^{-u}$. -/
theorem cuspLogPlus_ge_iff {r u : ℝ} (hr : 0 < r) (hu : 0 < u) {lambda₁ : Z → ℝ} {z : Z}
    (hlam : 0 < lambda₁ z) : u ≤ cuspLogPlus r lambda₁ z ↔ lambda₁ z ≤ r * Real.exp (-u) := by
  rw [cuspLogPlus, le_max_iff]; simp only [not_le.mpr hu, false_or]
  rw [Real.le_log_iff_exp_le (div_pos hr hlam), le_div_iff₀ hlam, Real.exp_neg,
    ← le_div_iff₀' (Real.exp_pos u), div_eq_mul_inv]

variable [MeasurableSpace Z]
/-- Measurability of `cuspLogPlus r lambda₁`. -/
theorem measurable_cuspLogPlus (r : ℝ) {lambda₁ : Z → ℝ} (hmeas : Measurable lambda₁) :
    Measurable (cuspLogPlus r lambda₁) := measurable_const.max ((measurable_const.div hmeas).log)
private lemma lintegral_exp_neg_mul_Ioi {α u₀ : ℝ} (hα : 0 < α) :
    ∫⁻ u in Set.Ioi u₀, ENNReal.ofReal (Real.exp (-α * u)) =
      ENNReal.ofReal (Real.exp (-α * u₀) / α) := by
  have hint := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) u₀
  have hlim : Tendsto (fun x : ℝ ↦ -(Real.exp (-α * x) / α)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)).div_const α).neg
  have hval : ∫ u in Set.Ioi u₀, Real.exp (-α * u) = Real.exp (-α * u₀) / α := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x)) (-α * Real.exp (-α * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-α)).exp
      convert (hd.div_const α).neg using 1; field_simp [hα.ne']) hint hlim
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
/-- **Exact Layer-Cake Lebesgue Integral Bound on Cusp Log-Reciprocal Heights** (Siegel 1945,
Schmidt 1968): under $\mu\{\lambda_1 \le t\} \le C_{\mathrm{pack}} (t / r)^\alpha$ on $(0, r]$,
$\int_Z \mathrm{ofReal}(\log^+(r / \lambda_1))\,d\mu \le
\mathrm{ofReal}((1 + \log C_{\mathrm{pack}}) / \alpha)$. -/
theorem lintegral_cuspLogPlus_le_of_tail_bound (μ : Measure Z) [IsProbabilityMeasure μ]
    {lambda₁ : Z → ℝ} (hmeas : Measurable lambda₁) (hpos : ∀ᵐ z ∂μ, 0 < lambda₁ z)
    {r α C_pack : ℝ} (hr : 0 < r) (hα : 0 < α) (hC : 1 ≤ C_pack)
    (htail : ∀ t ∈ Set.Ioc 0 r, μ {z : Z | lambda₁ z ≤ t} ≤
      ENNReal.ofReal (C_pack * (t / r) ^ α)) :
    ∫⁻ z, ENNReal.ofReal (cuspLogPlus r lambda₁ z) ∂μ ≤
      ENNReal.ofReal ((1 + Real.log C_pack) / α) := by
  have hC_pos : 0 < C_pack := lt_of_lt_of_le zero_lt_one hC
  let u₀ : ℝ := Real.log C_pack / α
  have hu₀_nn : 0 ≤ u₀ := div_nonneg (Real.log_nonneg hC) hα.le
  rw [lintegral_eq_lintegral_meas_le μ (Eventually.of_forall (cuspLogPlus_nonneg r lambda₁))
    (measurable_cuspLogPlus r hmeas).aemeasurable, (Set.Ioc_union_Ioi_eq_Ioi hu₀_nn).symm,
    lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  have hpart1 : ∫⁻ u in Set.Ioc 0 u₀, μ {z : Z | u ≤ cuspLogPlus r lambda₁ z} ≤
      ENNReal.ofReal u₀ := (lintegral_mono fun _ ↦ prob_le_one).trans_eq (by simp [Real.volume_Ioc])
  have hpart2 : ∫⁻ u in Set.Ioi u₀, μ {z : Z | u ≤ cuspLogPlus r lambda₁ z} ≤
      ENNReal.ofReal (1 / α) := by
    calc _ ≤ ∫⁻ u in Set.Ioi u₀, ENNReal.ofReal C_pack * ENNReal.ofReal (Real.exp (-α * u)) :=
          setLIntegral_mono' measurableSet_Ioi fun u hu ↦ by
            have hu_pos : 0 < u := lt_of_le_of_lt hu₀_nn hu
            have hmeas_eq : μ {z : Z | u ≤ cuspLogPlus r lambda₁ z} =
                μ {z : Z | lambda₁ z ≤ r * Real.exp (-u)} :=
              measure_congr (hpos.mono fun _ hz ↦ cuspLogPlus_ge_iff hr hu_pos hz)
            rw [hmeas_eq]
            refine (htail (r * Real.exp (-u)) ⟨mul_pos hr (Real.exp_pos (-u)),
              by nlinarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]⟩).trans_eq ?_
            rw [show (r * Real.exp (-u) / r) ^ α = Real.exp (-α * u) by
              rw [mul_div_cancel_left₀ _ hr.ne', ← Real.exp_mul]; congr 1; ring,
              ENNReal.ofReal_mul hC_pos.le]
      _ = ENNReal.ofReal C_pack * ENNReal.ofReal (Real.exp (-α * u₀) / α) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_Ioi hα]
      _ = ENNReal.ofReal (1 / α) := by
          rw [← ENNReal.ofReal_mul hC_pos.le]; congr 1
          rw [show Real.exp (-α * u₀) = C_pack⁻¹ by
            dsimp only [u₀]
            rw [show -α * (Real.log C_pack / α) = -Real.log C_pack by field_simp [hα.ne'],
              Real.exp_neg, Real.exp_log hC_pos]]
          field_simp [hC_pos.ne', hα.ne']
  calc _ ≤ ENNReal.ofReal u₀ + ENNReal.ofReal (1 / α) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((1 + Real.log C_pack) / α) := by
        rw [← ENNReal.ofReal_add hu₀_nn (by positivity)]; congr 1; dsimp only [u₀]; ring
/-- **Exact Cusp Log-Plus Integrability and Integral Bound**: under
$\mu\{\lambda_1 \le t\} \le C_{\mathrm{pack}} (t / r)^\alpha$ on $(0, r]$,
`cuspLogPlus r lambda₁` is $L^1$-integrable with
$\int_Z \max(0, \log(r / \lambda_1(z)))\,d\mu(z) \le (1 + \log C_{\mathrm{pack}}) / \alpha$. -/
theorem integrable_and_integral_cuspLogPlus_le_of_tail_bound (μ : Measure Z)
    [IsProbabilityMeasure μ] {lambda₁ : Z → ℝ} (hmeas : Measurable lambda₁)
    (hpos : ∀ᵐ z ∂μ, 0 < lambda₁ z) {r α C_pack : ℝ} (hr : 0 < r) (hα : 0 < α) (hC : 1 ≤ C_pack)
    (htail : ∀ t ∈ Set.Ioc 0 r, μ {z : Z | lambda₁ z ≤ t} ≤
      ENNReal.ofReal (C_pack * (t / r) ^ α)) :
    Integrable (cuspLogPlus r lambda₁) μ ∧
      ∫ z, max 0 (Real.log (r / lambda₁ z)) ∂μ ≤ (1 + Real.log C_pack) / α := by
  have hlin := lintegral_cuspLogPlus_le_of_tail_bound μ hmeas hpos hr hα hC htail
  refine ⟨⟨(measurable_cuspLogPlus r hmeas).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [HasFiniteIntegral, lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (cuspLogPlus_nonneg r _ z)]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  · change ∫ z, cuspLogPlus r lambda₁ z ∂μ ≤ _
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (cuspLogPlus_nonneg r lambda₁))
      (measurable_cuspLogPlus r hmeas).aestronglyMeasurable]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    rwa [ENNReal.toReal_ofReal (div_nonneg (by linarith [Real.log_nonneg hC]) hα.le)] at htr
/-- **Canonical Siegel–Minkowski Cusp Specialization**: for $\alpha \ge 1$ and
$1 \le C_{\mathrm{pack}} \le e^2$, $\int_Z \max(0, \log(r / \lambda_1))\,d\mu \le 3$. -/
theorem siegel_minkowski_cusp_log_integral_le_three (μ : Measure Z) [IsProbabilityMeasure μ]
    {lambda₁ : Z → ℝ} (hmeas : Measurable lambda₁) (hpos : ∀ᵐ z ∂μ, 0 < lambda₁ z)
    {r α C_pack : ℝ} (hr : 0 < r) (hα : 1 ≤ α) (hC1 : 1 ≤ C_pack) (hC2 : C_pack ≤ Real.exp 2)
    (htail : ∀ t ∈ Set.Ioc 0 r, μ {z : Z | lambda₁ z ≤ t} ≤
      ENNReal.ofReal (C_pack * (t / r) ^ α)) :
    Integrable (cuspLogPlus r lambda₁) μ ∧ ∫ z, max 0 (Real.log (r / lambda₁ z)) ∂μ ≤ 3 := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hlogC : Real.log C_pack ≤ 2 := by
    simpa [Real.log_exp] using Real.log_le_log (lt_of_lt_of_le zero_lt_one hC1) hC2
  obtain ⟨hint, hbd⟩ := integrable_and_integral_cuspLogPlus_le_of_tail_bound μ hmeas hpos hr
    hα_pos hC1 htail
  exact ⟨hint, hbd.trans ((div_le_iff₀ hα_pos).mpr (by linarith))⟩
/-- **$L^1$ Cusp-Singularity Bound for Hodge–Petersson Metric Potentials** (general & Siegel
$\alpha \ge 1, C_{\mathrm{pack}} \le e^2$ specialization $\le A + 3 B$). -/
theorem hodgePetersson_potential_integrable_and_l1_bound (μ : Measure Z) [IsProbabilityMeasure μ]
    {lambda₁ phi : Z → ℝ} (hmeas : Measurable lambda₁) (hpos : ∀ᵐ z ∂μ, 0 < lambda₁ z)
    (hphi_meas : AEStronglyMeasurable phi μ)
    {r α C_pack A B : ℝ} (hr : 0 < r) (hα : 0 < α) (hC : 1 ≤ C_pack) (hB : 0 ≤ B)
    (htail : ∀ t ∈ Set.Ioc 0 r, μ {z : Z | lambda₁ z ≤ t} ≤
      ENNReal.ofReal (C_pack * (t / r) ^ α))
    (hdom : ∀ᵐ z ∂μ, |phi z| ≤ A + B * max 0 (Real.log (r / lambda₁ z))) :
    Integrable phi μ ∧
      ∫ z, |phi z| ∂μ ≤ A + B * ((1 + Real.log C_pack) / α) ∧
      |∫ z, phi z ∂μ| ≤ A + B * ((1 + Real.log C_pack) / α) ∧
      (1 ≤ α → C_pack ≤ Real.exp 2 → ∫ z, |phi z| ∂μ ≤ A + 3 * B) := by
  obtain ⟨hint_log, hbd_log⟩ := integrable_and_integral_cuspLogPlus_le_of_tail_bound μ hmeas hpos
    hr hα hC htail
  have hint_dom : Integrable (fun z ↦ A + B * cuspLogPlus r lambda₁ z) μ :=
    (integrable_const A).add (hint_log.const_mul B)
  have hint_phi : Integrable phi μ := hint_dom.mono' hphi_meas
    (hdom.mono fun _ hz ↦ by simpa [Real.norm_eq_abs, cuspLogPlus] using hz)
  have hl1 : ∫ z, |phi z| ∂μ ≤ A + B * ((1 + Real.log C_pack) / α) := by
    calc ∫ z, |phi z| ∂μ ≤ ∫ z, (A + B * cuspLogPlus r lambda₁ z) ∂μ :=
          integral_mono_ae hint_phi.abs hint_dom hdom
      _ = A + B * ∫ z, max 0 (Real.log (r / lambda₁ z)) ∂μ := by
          rw [integral_add (integrable_const A) (hint_log.const_mul B), integral_const_mul]
          simp [cuspLogPlus]
      _ ≤ A + B * ((1 + Real.log C_pack) / α) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hbd_log hB)
  have habs_int : |∫ z, phi z ∂μ| ≤ ∫ z, |phi z| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm phi
  refine ⟨hint_phi, hl1, habs_int.trans hl1, fun hα1 hC2 ↦ ?_⟩
  have hlogC : Real.log C_pack ≤ 2 := by
    simpa [Real.log_exp] using Real.log_le_log (lt_of_lt_of_le zero_lt_one hC) hC2
  have hdiv : (1 + Real.log C_pack) / α ≤ 3 := (div_le_iff₀ hα).mpr (by linarith)
  exact hl1.trans (by nlinarith)

end CuspLogIntegrability

/-! ### Section 4: Concrete Ground Realizations and Drop-One Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

/-- Concrete projective arithmetic intersection system on $\mathbb{P}^d_{\mathbb{Z}}$ for every
relative dimension $d \in \mathbb{N}$ (arithmetic dimension $d + 1$). -/
@[expose] noncomputable def projectiveArakelovPairing (d : ℕ) :
    ArakelovIntersectionPairing d
      (ProjectiveArithChowRing (d + 1)) (TruncatedFormRing (d + 1)) where
  B := chowArithmeticPairing d (projectiveArithDeg (d + 1) 0)
  BK := chowGenericPairing d (truncatedComplexInt (d + 1))
  res := (projectiveChern (d + 1)).toLinearMap
  constTwist := constMetricLinearMap (projectivePureArchClosed (d + 1))
  conjInv := LinearEquiv.refl ℝ (ProjectiveArithChowRing (d + 1))
  nefCone := fubiniStudyNefCone d
  isPairing := isArithmeticPairing_projective d
  isNefCone := isArithNefCone_fubiniStudyNefCone d
  conjInv_involutive := fun _ ↦ rfl
  B_conjInv := fun _ ↦ rfl
  conjInv_constTwist := fun _ ↦ rfl
  conjInv_mem_nefCone := fun h ↦ h
/-- Bost–Gillet–Soulé self-intersection evaluation for `projectiveArakelovPairing d` via
`ProjectiveHilbertSamuel.arithVol_fsArithHyperplane_eq_bgsSelfIntersection`. -/
theorem projectiveArakelovPairing_selfIntersection_fsArithHyperplane (d : ℕ) (lam : ℝ) :
    (projectiveArakelovPairing d).selfIntersection (AmpleAsymptotics.fsArithHyperplane d lam) =
      AmpleAsymptotics.bgsSelfIntersection d + ((d + 1 : ℕ) : ℝ) * lam := by
  rw [ArakelovIntersectionPairing.selfIntersection, projectiveArakelovPairing,
    MultilinearMap.evalDiag_apply, chowArithmeticPairing_apply]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hev := arithVol_fsArithHyperplane_eq_bgsSelfIntersection d lam
  rw [arithVol_def] at hev; simpa [Nat.cast_add, Nat.cast_one] using hev
private lemma rat_placeNorm_trivial (w : InfinitePlace ℚ) (q : ℚ) :
    (HermitianLattice.trivial ℚ).placeNorm w q = |(q : ℝ)| := by
  have hw : w.IsReal := by
    have hsum : ∑ u : InfinitePlace ℚ, u.mult = 1 := by
      rw [InfinitePlace.sum_mult_eq, Module.finrank_self]
    have hw_le : w.mult ≤ ∑ u : InfinitePlace ℚ, u.mult :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
    rcases w.isReal_or_isComplex with hr | hc
    · exact hr
    · have hm := InfinitePlace.mult_isComplex ⟨w, hc⟩; change w.mult = 2 at hm; omega
  rw [HermitianLattice.trivial_def, HermitianLattice.placeNorm_ofArakelovDivisor,
    ArakelovDivisor.zero_archNormAt, ← InfinitePlace.norm_embedding_of_isReal hw q]
  have hq : w.embedding_of_isReal hw q = (q : ℝ) := map_ratCast (w.embedding_of_isReal hw) q
  rw [hq, Real.norm_eq_abs]
/-- Concrete $\mathrm{Spec}\,\mathbb{Z}$ ($d = 0$) realization of `GradedHermitianSectionRing`,
with $H^0_n = \overline{\mathcal{O}}(n\lambda)$ and archimedean metric $e^{-n\lambda}|\cdot|$. -/
@[expose] noncomputable def specZGradedSectionRing (lam : ℝ) :
    GradedHermitianSectionRing ℚ 0 (fun _ ↦ ℚ) where
  H0 n := (HermitianLattice.trivial ℚ).scaleMetric (fun _ ↦ Real.exp (-(n : ℝ) * lam))
    (fun _ ↦ Real.exp_pos _)
  mul _ _ := LinearMap.mul ℚ ℚ
  mul_mem_lattice _ _ x hx y hy := by
    simp only [HermitianLattice.scaleMetric_lattice, HermitianLattice.trivial_def,
      HermitianLattice.ofArakelovDivisor_lattice, ArakelovDivisor.fractionalIdeal_zero,
      Units.val_one, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff] at hx hy ⊢
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, map_mul _ a b⟩
  supNorm n q := Real.exp (-(n : ℝ) * lam) * |(q : ℝ)|
  supNorm_nonneg _ _ := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  supNorm_zero _ := by simp
  supNorm_submul m n x y := by
    simp only [LinearMap.mul_apply', Rat.cast_mul, abs_mul]; push_cast
    rw [show -((m : ℝ) + (n : ℝ)) * lam = -(m : ℝ) * lam + -(n : ℝ) * lam by ring, Real.exp_add]
    exact le_of_eq (by ring)
  distort _ := 1
  one_le_distort _ := le_rfl
  supNorm_le_distort _ _ _ hR := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
    have hw := hR w; rw [HermitianLattice.placeNorm_scaleMetric, rat_placeNorm_trivial] at hw
    simpa [one_mul] using hw
  placeNorm_le_distort_supNorm _ _ _ := by
    rw [HermitianLattice.placeNorm_scaleMetric, rat_placeNorm_trivial, one_mul]
  leadRankCoeff := 1
  leadRankCoeff_nonneg := zero_le_one
  rankErrConst := 0
  rankErrConst_nonneg := le_rfl
  rank_growth _ _ := by simp [HermitianLattice.rank_def, Module.finrank_self]
/-- **Concrete $d = 1, 2$ Projective Fubini–Study Realizations** via `ProjectiveHilbertSamuel` and
`ArakelovHilbertSamuel`: attaining $\widehat{\mathrm{vol}}(\overline{\mathcal{O}(1)}_\lambda) =
\widehat{c}_1(\overline{\mathcal{O}(1)}_\lambda)^{d + 1}$ ($1/2 + 2\lambda$ for $d = 1$,
$5/4 + 3\lambda$ for $d = 2$, and $1/2$ untwisted for $d = 1$). -/
theorem fubiniStudy_projective_arithVol_dimOne_dimTwo {lam : ℝ} (hlam : 0 < lam) :
    (Filter.limsup (AmpleAsymptotics.hilbertSamuelRatio 1
        (fun k ↦ Real.log ((ampleSupSmallSections 1 k lam).card : ℝ))) atTop =
      (projectiveArakelovPairing 1).selfIntersection (AmpleAsymptotics.fsArithHyperplane 1 lam) ∧
      (projectiveArakelovPairing 1).selfIntersection (AmpleAsymptotics.fsArithHyperplane 1 lam) =
        1 / 2 + 2 * lam) ∧
    (Filter.limsup (AmpleAsymptotics.hilbertSamuelRatio 2
        (fun k ↦ Real.log ((ampleSupSmallSections 2 k lam).card : ℝ))) atTop =
      (projectiveArakelovPairing 2).selfIntersection (AmpleAsymptotics.fsArithHyperplane 2 lam) ∧
      (projectiveArakelovPairing 2).selfIntersection (AmpleAsymptotics.fsArithHyperplane 2 lam) =
        5 / 4 + 3 * lam) ∧
    arithVolume 1 (fun m ↦ h0Hat (fubiniStudyMonomialLattice m) (euclideanUnitBall (m + 1))) =
      1 / 2 := by
  have h1 : (projectiveArakelovPairing 1).selfIntersection
      (AmpleAsymptotics.fsArithHyperplane 1 lam) = 1 / 2 + 2 * lam := by
    rw [ArakelovIntersectionPairing.selfIntersection, projectiveArakelovPairing,
      MultilinearMap.evalDiag_apply, chowArithmeticPairing_apply]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hev := AmpleAsymptotics.arithVol_fsArithHyperplane_dimOne lam
    rw [arithVol_def] at hev; exact hev
  have h2 : (projectiveArakelovPairing 2).selfIntersection
      (AmpleAsymptotics.fsArithHyperplane 2 lam) = 5 / 4 + 3 * lam := by
    rw [ArakelovIntersectionPairing.selfIntersection, projectiveArakelovPairing,
      MultilinearMap.evalDiag_apply, chowArithmeticPairing_apply]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hev := AmpleAsymptotics.arithVol_fsArithHyperplane_dimTwo lam
    rw [arithVol_def] at hev; exact hev
  exact ⟨⟨(tendsto_ampleSupSmallSections_dimOne hlam).limsup_eq.trans h1.symm, h1⟩,
    ⟨(tendsto_ampleSupSmallSections_dimTwo hlam).limsup_eq.trans h2.symm, h2⟩,
    p1_fubiniStudy_volume_eq_selfIntersection.1.trans p1_fubiniStudy_volume_eq_selfIntersection.2⟩
/-- **Concrete Projective Yuan Arithmetic Bigness Realization** via
`ArithmeticSiuBigness.yuan_bigness_projective_corollary`. -/
theorem yuan_bigness_projective_realization {d : ℕ} (hd : 1 ≤ d) {a₁ a₂ : ℤ} {c₁ c₂ : ℝ}
    (h₁ : ProjectiveToricVolume.IsProjNef a₁ c₁) (h₂ : ProjectiveToricVolume.IsProjNef a₂ c₂)
    (hlt : (d + 1 : ℝ) * ((a₁ : ℝ) ^ d * c₂ + (d : ℝ) * (a₁ : ℝ) ^ (d - 1) * (a₂ : ℝ) * c₁) <
      (d + 1 : ℝ) * (a₁ : ℝ) ^ d * c₁) :
    0 < ProjectiveToricVolume.projArithSectionVol d (a₁ - a₂) (c₁ - c₂) ∧
      GradedSectionLattice.IsArithBig d (fun m ↦ Real.log (Nat.card
        (ProjectiveToricVolume.projSmallSections d (a₁ - a₂) (c₁ - c₂) m) : ℝ)) :=
  ArithmeticSiuBigness.yuan_bigness_projective_corollary hd h₁ h₂ hlt
/-- **Drop-One Sharpness (b): Negatively Twisted Fubini–Study Collapse**: whenever
$c > \max(\mathrm{fsHeightSlope}\; d,\; \frac{1}{2}\log(d + 1))$,
$\widehat{c}_1(\overline{\mathcal{O}(1)}(-c))^{d + 1} < 0$ and zero nonzero supremum-small
sections exist for every $n \ge 1$. -/
theorem fubiniStudy_negTwist_zero_nonzero_smallSections (d : ℕ) {c : ℝ}
    (hc : max (AmpleAsymptotics.fsHeightSlope d)
        ((1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) < c) :
    arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (AmpleAsymptotics.fsArithHyperplane d (-c)) < 0 ∧
      (∀ n : ℕ, 1 ≤ n → ampleSupSmallSections d n (-c) = {0}) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ P : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℤ n,
        P ≠ 0 → 1 < twistedSectionSupNorm d n (-c) P) := by
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hc
  have hlt_min : -c < min (-AmpleAsymptotics.fsHeightSlope d)
      (-(1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) := lt_min_iff.mpr ⟨by linarith, by linarith⟩
  have hcol := ampleSupSmallSections_collapse_and_chi_separation_of_lt d hlt_min
  exact ⟨hcol.2.2.2.1, hcol.1, fun _ hn _ hP0 ↦
    one_lt_twistedSectionSupNorm_of_lt (lt_of_lt_of_le hlt_min (min_le_right _ _)) hn hP0⟩
/-- Lebesgue probability measure supported on `(0, 1]`. -/
@[expose] noncomputable def unitIntervalProbMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)
/-- `unitIntervalProbMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_unitIntervalProbMeasure :
    IsProbabilityMeasure unitIntervalProbMeasure :=
  ⟨by rw [unitIntervalProbMeasure, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one]⟩
/-- Heavy-tail ($\alpha = 0$) first-minimum function $\lambda_1(z) = r\exp(1 - z^{-1})$ on
$(0, 1]$ and $r$ outside. -/
@[expose] noncomputable def heavyTailFirstMin (r : ℝ) (z : ℝ) : ℝ :=
  if z ∈ Set.Ioc (0 : ℝ) 1 then r * Real.exp (1 - z⁻¹) else r
/-- **Drop-One Sharpness (c): Heavy-Tail ($\alpha = 0$) Non-Integrability Counterexample**:
$\mu\{\lambda_1 \le t\} \ge 1 / \log(e r / t)$ for all $t \in (0, r]$, yet
$\int_{\mathbb{R}} \max(0, \log(r / \lambda_1))\,d\mu = +\infty$. -/
theorem heavyTailFirstMin_counterexample {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure unitIntervalProbMeasure ∧ Measurable (heavyTailFirstMin r) ∧
      (∀ z : ℝ, 0 < heavyTailFirstMin r z) ∧
      (∀ t ∈ Set.Ioc 0 r, ENNReal.ofReal (1 / Real.log (Real.exp 1 * r / t)) ≤
        unitIntervalProbMeasure {z : ℝ | heavyTailFirstMin r z ≤ t}) ∧
      ∫⁻ z, ENNReal.ofReal (cuspLogPlus r (heavyTailFirstMin r) z) ∂unitIntervalProbMeasure = ⊤ ∧
      ¬ Integrable (cuspLogPlus r (heavyTailFirstMin r)) unitIntervalProbMeasure := by
  have hmeas : Measurable (heavyTailFirstMin r) := Measurable.ite measurableSet_Ioc
    (measurable_const.mul ((measurable_const.sub measurable_id.inv).exp)) measurable_const
  have hpos : ∀ z : ℝ, 0 < heavyTailFirstMin r z := fun z ↦ by
    unfold heavyTailFirstMin; split_ifs
    · exact mul_pos hr (Real.exp_pos _)
    · exact hr
  have htail : ∀ t ∈ Set.Ioc 0 r, ENNReal.ofReal (1 / Real.log (Real.exp 1 * r / t)) ≤
      unitIntervalProbMeasure {z : ℝ | heavyTailFirstMin r z ≤ t} := by
    intro t ⟨ht0, htr⟩
    have hlog_ge : 1 ≤ Real.log (Real.exp 1 * r / t) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
        ((le_div_iff₀ ht0).mpr (by nlinarith [Real.exp_pos (1 : ℝ)]))
    have hlog_pos : 0 < Real.log (Real.exp 1 * r / t) := lt_of_lt_of_le zero_lt_one hlog_ge
    let b : ℝ := 1 / Real.log (Real.exp 1 * r / t)
    have hsub : Set.Ioc (0 : ℝ) b ⊆ {z : ℝ | heavyTailFirstMin r z ≤ t} ∩ Set.Ioc 0 1 := by
      intro z ⟨hz0, hzb⟩
      have hz1 : z ∈ Set.Ioc (0 : ℝ) 1 := ⟨hz0, hzb.trans ((div_le_one hlog_pos).mpr hlog_ge)⟩
      refine ⟨?_, hz1⟩; change heavyTailFirstMin r z ≤ t
      simp only [heavyTailFirstMin, hz1, ↓reduceIte]
      have hinv : Real.log (Real.exp 1 * r / t) ≤ z⁻¹ :=
        (le_inv_comm₀ hlog_pos hz0).mpr (by simpa [b, one_div] using hzb)
      have hlog_eq : Real.log (Real.exp 1 * r / t) = 1 - Real.log (t / r) := by
        rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hr ht0).ne',
          Real.log_exp, ← inv_div t r, Real.log_inv]; ring
      have hexp_le : Real.exp (1 - z⁻¹) ≤ t / r := by
        simpa [Real.exp_log (div_pos ht0 hr)] using
          Real.exp_le_exp.mpr (by linarith : 1 - z⁻¹ ≤ Real.log (t / r))
      exact (mul_le_mul_of_nonneg_left hexp_le hr.le).trans_eq (mul_div_cancel₀ t hr.ne')
    calc ENNReal.ofReal b = volume (Set.Ioc (0 : ℝ) b) := by rw [Real.volume_Ioc, sub_zero]
      _ ≤ volume ({z : ℝ | heavyTailFirstMin r z ≤ t} ∩ Set.Ioc 0 1) := measure_mono hsub
      _ = unitIntervalProbMeasure {z : ℝ | heavyTailFirstMin r z ≤ t} := by
          rw [unitIntervalProbMeasure, Measure.restrict_apply' measurableSet_Ioc]
  have htop : ∫⁻ z, ENNReal.ofReal (cuspLogPlus r (heavyTailFirstMin r) z)
      ∂unitIntervalProbMeasure = ⊤ := by
    rw [lintegral_eq_lintegral_meas_le unitIntervalProbMeasure
      (Eventually.of_forall (cuspLogPlus_nonneg r (heavyTailFirstMin r)))
      (measurable_cuspLogPlus r hmeas).aemeasurable, eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    let M : ℝ := max c.toReal 0; let T : ℝ := Real.exp M - 1
    have hT_nn : 0 ≤ T := by dsimp only [T]; linarith [Real.one_le_exp (le_max_right c.toReal 0)]
    have hc_le : c ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal hc.ne]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) T, ENNReal.ofReal (1 / (u + 1)) ≤
        unitIntervalProbMeasure {z : ℝ | u ≤ cuspLogPlus r (heavyTailFirstMin r) z} := by
      intro u ⟨hu0, _⟩
      rw [show {z : ℝ | u ≤ cuspLogPlus r (heavyTailFirstMin r) z} =
        {z : ℝ | heavyTailFirstMin r z ≤ r * Real.exp (-u)} by
          ext z; exact cuspLogPlus_ge_iff hr hu0 (hpos z)]
      have hlog_eq : Real.log (Real.exp 1 * r / (r * Real.exp (-u))) = u + 1 := by
        rw [show Real.exp 1 * r / (r * Real.exp (-u)) = Real.exp (u + 1) by
          rw [Real.exp_add, Real.exp_neg]; field_simp [hr.ne', (Real.exp_pos u).ne'], Real.log_exp]
      simpa [hlog_eq] using htail (r * Real.exp (-u)) ⟨mul_pos hr (Real.exp_pos (-u)),
        by nlinarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]⟩
    have hint_iv : IntervalIntegrable (fun u : ℝ ↦ (1 / (u + 1) : ℝ)) volume 0 T :=
      ContinuousOn.intervalIntegrable fun u hu ↦ by
        rw [Set.uIcc_of_le hT_nn] at hu
        exact (continuousAt_const.div (continuousAt_id.add continuousAt_const)
          (show u + 1 ≠ 0 by linarith [hu.1])).continuousWithinAt
    have hlint_eq : ∫⁻ u in Set.Ioc 0 T, ENNReal.ofReal (1 / (u + 1)) = ENNReal.ofReal M := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_iv.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by have := hu.1; positivity),
        ← intervalIntegral.integral_of_le hT_nn,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
          rw [Set.uIcc_of_le hT_nn] at hu
          simpa [one_div] using ((hasDerivAt_id u).add_const (1 : ℝ)).log
            (show u + 1 ≠ 0 by linarith [hu.1])) hint_iv, zero_add, Real.log_one, sub_zero]
      dsimp only [T]; rw [sub_add_cancel, Real.log_exp]
    exact hc_le.trans (hlint_eq.symm.le.trans ((setLIntegral_mono' measurableSet_Ioc hpt).trans
      (lintegral_mono_set fun _ hx ↦ hx.1)))
  refine ⟨isProbabilityMeasure_unitIntervalProbMeasure, hmeas, hpos, htail, htop, fun hint ↦ ?_⟩
  have hfin := hint.2
  rw [HasFiniteIntegral, lintegral_congr fun z ↦
    Real.eNorm_eq_ofReal (cuspLogPlus_nonneg r _ z), htop] at hfin
  exact lt_irrefl ⊤ hfin
/-- **Drop-One Sharpness (d): Exactness of the Yuan–Siu Factor `d + 1`** via
`ArithmeticSiuBigness.sharp_yuan_siu_constant_projective`. -/
theorem sharp_yuan_siu_factor_projective {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : c < (d + 1 : ℝ)) :
    ProjectiveToricVolume.IsProjNef 1 1 ∧ ProjectiveToricVolume.IsProjNef 0 1 ∧
      ProjectiveToricVolume.projArithSectionVol d (1 - 0) (1 - 1) = 0 ∧
      arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
        (ProjectiveToricVolume.projTwistedBundle d 1 1) = (d + 1 : ℝ) ∧
      projectiveArithDeg (d + 1) 0 (ProjectiveToricVolume.projTwistedBundle d 1 1 ^ d *
        ProjectiveToricVolume.projTwistedBundle d 0 1) = 1 ∧
      ProjectiveToricVolume.projArithSectionVol d (1 - 0) (1 - 1) <
        arithVol (projectiveArithDeg (d + 1) 0) (d + 1)
          (ProjectiveToricVolume.projTwistedBundle d 1 1) -
        c * projectiveArithDeg (d + 1) 0 (ProjectiveToricVolume.projTwistedBundle d 1 1 ^ d *
          ProjectiveToricVolume.projTwistedBundle d 0 1) :=
  ArithmeticSiuBigness.sharp_yuan_siu_constant_projective hd hc

end ConcreteRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
