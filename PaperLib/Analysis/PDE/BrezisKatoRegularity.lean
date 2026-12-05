module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LpDecay
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.PDE.Yamabe.Bubble.Energy
import TauCeti.Analysis.PDE.Yamabe.Bubble.Moments
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Topology.MetricSpace.Holder

/-!
# Brezis--Kato Regularity for Critical Two-Power Semilinear Elliptic Equations

Global $L^\infty$ boundedness, classical $C^2(\mathbb{R}^N)$ regularity, decay at infinity, and
strong-maximum-principle strict positivity for whole-space weak solutions
$u \in W^{1,2}(\mathbb{R}^N)$ ($N \ge 3$) of the autonomous two-power semilinear elliptic equation
$$-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u \quad \text{in }
\mathbb{R}^N,$$
with $\kappa \neq 0$, $\lambda, c_1, c_2 \in \mathbb{R}$, and $p, q \in (2, 2^*]$ including the
Sobolev critical exponent $2^* = 2N / (N - 2)$.

Following Brezis--Kato (1979, *J. Math. Pures Appl.* 58, 137--151), Stampacchia (1965), and
Gilbarg--Trudinger (2001), the critical growth term is absorbed into an $L^{N/2}(\mathbb{R}^N)$
potential split at a high level $K$ into a bounded piece and a small-$L^{N/2}$ tail. Testing with
$C^1$ integral truncations upgrades $L^{2\beta}$ to $L^{\beta 2^*}$ for every $\beta \ge 1$;
iterating from $2\beta_0 = 2^*$ yields $L^s(\mathbb{R}^N)$ for all finite $s \ge 2$. Local
De Giorgi--Stampacchia boundedness gives global $L^\infty(\mathbb{R}^N)$, interior De Giorgi
Hölder and Schauder Hessian regularity yield a classical $C^2(\mathbb{R}^N)$ representative
vanishing at infinity, and Hopf's strong minimum principle yields global strict positivity when
$\kappa > 0$ and $c_1, c_2 \ge 0$.
-/

public section
noncomputable section

namespace EllipticPDE

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped Distributions ENNReal Gradient InnerProductSpace Laplacian NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H¹(" N ")" => W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤Ω[N] 2
local notation "H₀¹(" N ")" => W1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤Ω[N] 2

private local instance instFactOneLeTwo : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma ae_eq_volume_of_restrict_top {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g) : f =ᵐ[volume] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma ae_eq_restrict_top_of_volume {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume] g) : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma setIntegral_top_eq {N : ℕ} (f : ℝ^[N] → ℝ) :
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), f x) = ∫ x : ℝ^[N], f x := by
  rw [Opens.coe_top, setIntegral_univ]

private lemma inner_L2_top_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : Lp E 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) :
    ⟪f, g⟫_ℝ = ∫ x : ℝ^[N], ⟪f x, g x⟫_ℝ := by
  rw [L2.inner_def, setIntegral_top_eq]

private lemma value_zero_ae {N : ℕ} : (W1p.value (0 : H¹(N)) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
  rw [show W1p.value (0 : H¹(N)) = 0 by rw [← W1p.valueL_apply, map_zero]]
  exact ae_eq_volume_of_restrict_top (Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])))

private lemma gradient_zero_ae {N : ℕ} :
    (W1p.gradient (0 : H¹(N)) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] 0 := by
  rw [show W1p.gradient (0 : H¹(N)) = 0 by rw [← W1p.gradientL_apply, map_zero]]
  exact ae_eq_volume_of_restrict_top (Lp.coeFn_zero ℝ^[N] 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])))

private lemma memLp_value_two {N : ℕ} (u : H¹(N)) :
    MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal 2) volume := by
  simpa only [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] using W1p.memLp_value u

/-! ### Critical Sobolev exponent and automatic $L^r$ integrability -/

section SobolevExponent

/-- The critical Sobolev exponent $2^* = \frac{2N}{N - 2}$ for $W^{1,2}(\mathbb{R}^N)$. -/
def sobolevCritExp (N : ℕ) : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)

/-- Definitional equality for `EllipticPDE.sobolevCritExp`. -/
theorem sobolevCritExp_def (N : ℕ) : sobolevCritExp N = 2 * (N : ℝ) / ((N : ℝ) - 2) := by rfl

/-- For every dimension $N \ge 3$, the critical Sobolev exponent satisfies $2 < 2^*$. -/
theorem two_lt_sobolevCritExp {N : ℕ} (hN : 3 ≤ N) : 2 < sobolevCritExp N := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [sobolevCritExp_def, lt_div_iff₀ (by linarith)]; linarith

/-- For every dimension $N \ge 3$, the critical Sobolev exponent is positive. -/
theorem sobolevCritExp_pos {N : ℕ} (hN : 3 ≤ N) : 0 < sobolevCritExp N :=
  lt_trans zero_lt_two (two_lt_sobolevCritExp hN)

/-- In dimension $N = 3$, the critical Sobolev exponent equals $6$. -/
@[simp, grind =] theorem sobolevCritExp_three : sobolevCritExp 3 = 6 := by
  norm_num [sobolevCritExp_def]

private lemma lintegral_enorm_rpow_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {q : ℝ} (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) < ∞ := by
  have hlt := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le] at hlt
  exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp hlt

private lemma memLp_of_lintegral_enorm_rpow_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {q : ℝ} (hq : 0 < q) (hm : AEStronglyMeasurable f μ)
    (hlt : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) < ∞) : MemLp f (ENNReal.ofReal q) μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hq.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma memLp_of_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {q₁ q q₂ : ℝ} (hq₁ : 0 < q₁) (h1 : q₁ ≤ q) (h2 : q ≤ q₂)
    (hf1 : MemLp f (ENNReal.ofReal q₁) μ) (hf2 : MemLp f (ENNReal.ofReal q₂) μ) :
    MemLp f (ENNReal.ofReal q) μ := by
  have hq : 0 < q := lt_of_lt_of_le hq₁ h1
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq h2
  refine memLp_of_lintegral_enorm_rpow_lt_top hq hf1.aestronglyMeasurable ?_
  have hle : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ≤ (∫⁻ x, ‖f x‖ₑ ^ q₁ ∂μ) + (∫⁻ x, ‖f x‖ₑ ^ q₂ ∂μ) := by
    rw [← lintegral_add_left' (hf1.aestronglyMeasurable.eNorm.pow_const q₁)]
    refine lintegral_mono fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq₁.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq₂.le,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx0 : |f x| = 0
    · simp [hx0, Real.zero_rpow hq.ne', Real.zero_rpow hq₁.ne', Real.zero_rpow hq₂.ne']
    · by_cases hx1 : |f x| ≤ 1
      · exact (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx0))
          hx1 h1).trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
      · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) h2).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨lintegral_enorm_rpow_lt_top hq₁ hf1, lintegral_enorm_rpow_lt_top hq₂ hf2⟩)

private lemma abs_abs_rpow_sub_two_mul {r : ℝ} (hr2 : 2 ≤ r) (t : ℝ) :
    |(|t| ^ (r - 2) * t)| = |t| ^ (r - 1) := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  by_cases ht : t = 0
  · by_cases hr : r - 2 = 0
    · simp [ht, hr, Real.zero_rpow (by linarith : r - 1 ≠ 0)]
    · simp [ht, Real.zero_rpow hr, Real.zero_rpow (by linarith : r - 1 ≠ 0)]
  · rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add (abs_pos.mpr ht), Real.rpow_one]

private lemma memLp_abs_rpow_mul_self_conj {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {r : ℝ} (hr2 : 2 ≤ r) (hf : MemLp f (ENNReal.ofReal r) μ) :
    MemLp (fun x ↦ |f x| ^ (r - 2) * f x) (ENNReal.ofReal (r / (r - 1))) μ := by
  have hr_pos : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  refine memLp_of_lintegral_enorm_rpow_lt_top (div_pos hr_pos hr1)
    (((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      continuous_id).comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  have heq : (∫⁻ x, ‖|f x| ^ (r - 2) * f x‖ₑ ^ (r / (r - 1)) ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs_rpow_sub_two_mul hr2,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr1.le, ← ENNReal.rpow_mul,
        mul_div_cancel₀ r hr1.ne']
  rw [heq]; exact lintegral_enorm_rpow_lt_top hr_pos hf

private lemma sobolev_crit_exp_conj {N : ℕ} (hN : 3 ≤ N) :
    (ENNReal.ofReal (sobolevCritExp N))⁻¹ + (Module.finrank ℝ ℝ^[N] : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_inv_of_pos (sobolevCritExp_pos hN),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by linarith : (0 : ℝ) < N),
    ← ENNReal.ofReal_add (inv_nonneg.mpr (sobolevCritExp_pos hN).le) (inv_nonneg.mpr (by linarith)),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1; rw [sobolevCritExp_def]; field_simp; ring

private lemma sobolev_top_bound {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : H¹(N),
      MemLp (W1p.value z : ℝ^[N] → ℝ) (ENNReal.ofReal (sobolevCritExp N)) volume ∧
      eLpNorm (W1p.value z : ℝ^[N] → ℝ) (ENNReal.ofReal (sobolevCritExp N)) volume ≤
        ENNReal.ofReal C * ‖W1p.gradient z‖ₑ := by
  have hexp := sobolev_crit_exp_conj hN
  refine ⟨max 0 (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℝ^[N])
    (2 : ℝ≥0∞).toReal), le_max_left _ _, fun z ↦ ?_⟩
  let S := W1p.sobolevEmbeddingTopL (mu := volume) (p := (2 : ℝ≥0∞))
    (pstar := ENNReal.ofReal (sobolevCritExp N)) ENNReal.ofReal_ne_top hexp
  have hae : (S z : ℝ^[N] → ℝ) =ᵐ[volume] W1p.value z :=
    ae_eq_volume_of_restrict_top (W1p.coeFn_sobolevEmbeddingTopL ENNReal.ofReal_ne_top hexp z)
  have hSz : MemLp (S z : ℝ^[N] → ℝ) (ENNReal.ofReal (sobolevCritExp N)) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (S z)
  refine ⟨hSz.ae_eq hae, ?_⟩
  have hnorm_eq : eLpNorm (W1p.value z : ℝ^[N] → ℝ) (ENNReal.ofReal (sobolevCritExp N)) volume =
      ENNReal.ofReal ‖S z‖ := by
    rw [← eLpNorm_congr_ae hae, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (S z)).ne]
    simp only [Opens.coe_top, Measure.restrict_univ]
  rw [hnorm_eq, ← ofReal_norm, ← ENNReal.ofReal_mul (le_max_left _ _)]
  exact ENNReal.ofReal_le_ofReal ((W1p.norm_sobolevEmbeddingTopL_le (mu := volume)
    (p := (2 : ℝ≥0∞)) (pstar := ENNReal.ofReal (sobolevCritExp N)) ENNReal.ofReal_ne_top hexp z)
    |>.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- For $N \ge 3$ and any exponent $r \in [2, 2^*]$, every $u \in W^{1,2}(\mathbb{R}^N)$ satisfies
$u \in L^r(\mathbb{R}^N)$, $|u|^r \in L^1(\mathbb{R}^N)$, and $|u|^{r - 2} u \varphi \in
L^1(\mathbb{R}^N)$ for every $\varphi \in W^{1,2}(\mathbb{R}^N)$. -/
theorem integrable_abs_value_rpow_of_two_le_le_crit {N : ℕ} (hN : 3 ≤ N) {r : ℝ}
    (hr2 : 2 ≤ r) (hr_crit : r ≤ sobolevCritExp N) (u : H¹(N)) :
    MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal r) volume ∧
      Integrable (fun x ↦ |W1p.value u x| ^ r) volume ∧
      ∀ φ : H¹(N),
        Integrable (fun x ↦ |W1p.value u x| ^ (r - 2) * W1p.value u x * W1p.value φ x) volume := by
  obtain ⟨_, _, hsob⟩ := sobolev_top_bound hN
  have hr_pos : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hu_r := memLp_of_le_of_le zero_lt_two hr2 hr_crit (memLp_value_two u) (hsob u).1
  refine ⟨hu_r, by simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr_pos.le] using
    hu_r.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top, fun φ ↦ ?_⟩
  have hconj : (ENNReal.ofReal (r / (r - 1))).HolderConjugate (ENNReal.ofReal r) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (div_pos hr_pos hr1),
      ← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (r / (r - 1))⁻¹ + r⁻¹ = 1 by field_simp; ring, ENNReal.ofReal_one]
  let _ : ENNReal.HolderTriple (ENNReal.ofReal (r / (r - 1))) (ENNReal.ofReal r) 1 :=
    ⟨by simpa using hconj.inv_add_inv_eq_one⟩
  exact (memLp_abs_rpow_mul_self_conj hr2 hu_r).integrable_mul
    (memLp_of_le_of_le zero_lt_two hr2 hr_crit (memLp_value_two φ) (hsob φ).1)

end SobolevExponent

/-! ### Weak two-power semilinear elliptic solutions -/

section WeakSolution

/-- A weak solution $u \in W^{1,2}(\mathbb{R}^N)$ of the autonomous two-power semilinear elliptic
equation $-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u$ on
$\mathbb{R}^N$. -/
def IsWeakTwoPowerSol {N : ℕ} (κ lam c₁ c₂ p q : ℝ) (u : H¹(N)) : Prop :=
  Integrable (fun x ↦ |W1p.value u x| ^ p) volume ∧
  Integrable (fun x ↦ |W1p.value u x| ^ q) volume ∧
  ∀ φ : H¹(N),
    κ * ∫ x, ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ =
      lam * (∫ x, W1p.value u x * W1p.value φ x) +
      c₁ * (∫ x, |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value φ x) +
      c₂ * (∫ x, |W1p.value u x| ^ (q - 2) * W1p.value u x * W1p.value φ x)

/-- Definitional equality for `EllipticPDE.IsWeakTwoPowerSol`. -/
theorem isWeakTwoPowerSol_def {N : ℕ} (κ lam c₁ c₂ p q : ℝ) (u : H¹(N)) :
    IsWeakTwoPowerSol κ lam c₁ c₂ p q u =
      (Integrable (fun x ↦ |W1p.value u x| ^ p) volume ∧
       Integrable (fun x ↦ |W1p.value u x| ^ q) volume ∧
       ∀ φ : H¹(N),
         κ * ∫ x, ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ =
           lam * (∫ x, W1p.value u x * W1p.value φ x) +
           c₁ * (∫ x, |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value φ x) +
           c₂ * (∫ x, |W1p.value u x| ^ (q - 2) * W1p.value u x * W1p.value φ x)) := by rfl

/-- Characterization of `EllipticPDE.IsWeakTwoPowerSol`. -/
@[simp, grind =] theorem isWeakTwoPowerSol_iff {N : ℕ} {κ lam c₁ c₂ p q : ℝ} {u : H¹(N)} :
    IsWeakTwoPowerSol κ lam c₁ c₂ p q u ↔
      Integrable (fun x ↦ |W1p.value u x| ^ p) volume ∧
      Integrable (fun x ↦ |W1p.value u x| ^ q) volume ∧
      ∀ φ : H¹(N),
        κ * ∫ x, ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ =
          lam * (∫ x, W1p.value u x * W1p.value φ x) +
          c₁ * (∫ x, |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value φ x) +
          c₂ * (∫ x, |W1p.value u x| ^ (q - 2) * W1p.value u x * W1p.value φ x) := by rfl

/-- The zero function $0 \in W^{1,2}(\mathbb{R}^N)$ is a weak two-power solution whenever
$p > 0$ and $q > 0$. -/
theorem IsWeakTwoPowerSol.zero {N : ℕ} (κ lam c₁ c₂ : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IsWeakTwoPowerSol κ lam c₁ c₂ p q (0 : H¹(N)) := by
  have hz := value_zero_ae (N := N)
  have hgz := gradient_zero_ae (N := N)
  have hpow0 : ∀ r : ℝ, 0 < r → (fun x ↦ |W1p.value (0 : H¹(N)) x| ^ r) =ᵐ[volume] 0 := fun r hr ↦
    hz.mono fun _ hx ↦ by
      change |W1p.value (0 : H¹(N)) _| ^ r = 0
      rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hr.ne']
  refine ⟨(integrable_zero _ _ _).congr (hpow0 p hp).symm,
    (integrable_zero _ _ _).congr (hpow0 q hq).symm, fun φ ↦ ?_⟩
  have h1 : (fun x ↦ ⟪W1p.gradient (0 : H¹(N)) x, W1p.gradient φ x⟫_ℝ) =ᵐ[volume] 0 :=
    hgz.mono fun _ hx ↦ by change ⟪_, _⟫_ℝ = 0; rw [hx, Pi.zero_apply, inner_zero_left]
  have h2 : (fun x ↦ W1p.value (0 : H¹(N)) x * W1p.value φ x) =ᵐ[volume] 0 :=
    hz.mono fun _ hx ↦ by change _ * _ = 0; rw [hx, Pi.zero_apply, zero_mul]
  have h3 : ∀ r : ℝ, (fun x ↦ |W1p.value (0 : H¹(N)) x| ^ (r - 2) * W1p.value (0 : H¹(N)) x *
      W1p.value φ x) =ᵐ[volume] 0 := fun _ ↦
    hz.mono fun _ hx ↦ by change _ * _ * _ = 0; rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  rw [integral_congr_ae h1, integral_congr_ae h2, integral_congr_ae (h3 p),
    integral_congr_ae (h3 q)]
  simp only [Pi.zero_def, integral_zero, mul_zero, add_zero]

/-- Negation invariance of `EllipticPDE.IsWeakTwoPowerSol`. -/
theorem IsWeakTwoPowerSol.neg {N : ℕ} {κ lam c₁ c₂ p q : ℝ} {u : H¹(N)}
    (h : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) : IsWeakTwoPowerSol κ lam c₁ c₂ p q (-u) := by
  have hv : ∀ᵐ x : ℝ^[N], W1p.value (-u) x = -W1p.value u x :=
    (ae_eq_volume_of_restrict_top (W1p.value_neg_ae u)).mono fun _ hx ↦ by
      simpa only [Pi.neg_apply] using hx
  have hg : ∀ᵐ x : ℝ^[N], W1p.gradient (-u) x = -W1p.gradient u x := by
    rw [W1p.gradient_neg]
    exact (ae_eq_volume_of_restrict_top (Lp.coeFn_neg (W1p.gradient u))).mono fun _ hx ↦ by
      simpa only [Pi.neg_apply] using hx
  refine ⟨h.1.congr (hv.mono fun _ hx ↦ by dsimp only; rw [hx, abs_neg]),
    h.2.1.congr (hv.mono fun _ hx ↦ by dsimp only; rw [hx, abs_neg]), fun φ ↦ ?_⟩
  have h1 : (∫ x, ⟪W1p.gradient (-u) x, W1p.gradient φ x⟫_ℝ) =
      -(∫ x, ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ) := by
    rw [← integral_neg]
    exact integral_congr_ae (hg.mono fun _ hx ↦ by dsimp only; rw [hx, inner_neg_left])
  have h2 : (∫ x, W1p.value (-u) x * W1p.value φ x) =
      -(∫ x, W1p.value u x * W1p.value φ x) := by
    rw [← integral_neg]; exact integral_congr_ae (hv.mono fun _ hx ↦ by dsimp; rw [hx, neg_mul])
  have hpow : ∀ r : ℝ, (∫ x, |W1p.value (-u) x| ^ (r - 2) * W1p.value (-u) x * W1p.value φ x) =
      -(∫ x, |W1p.value u x| ^ (r - 2) * W1p.value u x * W1p.value φ x) := fun _ ↦ by
    rw [← integral_neg]
    exact integral_congr_ae (hv.mono fun _ hx ↦ by dsimp only; rw [hx, abs_neg]; ring)
  rw [h1, h2, hpow p, hpow q]; linarith [h.2.2 φ]

/-- Dividing by $\kappa \neq 0$ normalizes a weak two-power solution to the unit-diffusion equation
$-\Delta u = (\lambda / \kappa) u + (c_1 / \kappa) |u|^{p - 2} u + (c_2 / \kappa) |u|^{q - 2} u$. -/
theorem IsWeakTwoPowerSol.scale_kappa {N : ℕ} {κ lam c₁ c₂ p q : ℝ} {u : H¹(N)}
    (hκ : κ ≠ 0) (h : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    IsWeakTwoPowerSol 1 (lam / κ) (c₁ / κ) (c₂ / κ) p q u := by
  refine ⟨h.1, h.2.1, fun φ ↦ ?_⟩
  have hφ := h.2.2 φ; rw [one_mul]; field_simp [hκ]; linarith

end WeakSolution

/-! ### Brezis--Kato $L^{N/2}$-potential Moser bootstrap to $L^\infty(\mathbb{R}^N)$ -/

section BrezisKatoBootstrap

private def truncDeriv (β L t : ℝ) : ℝ := (min |t| L) ^ (β - 1)

private def truncPsi (β L t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, truncDeriv β L r

private def truncPhi (β L t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, (truncDeriv β L r) ^ 2

private lemma continuous_truncDeriv {β L : ℝ} (hβ : 1 ≤ β) : Continuous (truncDeriv β L) := by
  rcases eq_or_lt_of_le hβ with rfl | hβlt
  · rw [show truncDeriv 1 L = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp [truncDeriv]]
    exact continuous_const
  · exact (continuous_abs.min continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)

private lemma truncDeriv_nonneg {β L : ℝ} (hL : 0 ≤ L) (t : ℝ) : 0 ≤ truncDeriv β L t :=
  Real.rpow_nonneg (le_min (abs_nonneg t) hL) _

private lemma integral_even_odd {f : ℝ → ℝ} (heven : ∀ r, f (-r) = f r) (t : ℝ) :
    (∫ r in (0 : ℝ)..(-t), f r) = -(∫ r in (0 : ℝ)..t, f r) := by
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) f
  simp only [neg_zero, heven] at h1; rw [intervalIntegral.integral_symm (a := -t) (b := 0), ← h1]

private lemma hasDerivAt_integral_cont {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, f r) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt

private lemma contDiff_one_integral_cont {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 1 (fun x ↦ ∫ r in (0 : ℝ)..x, f r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_integral_cont hf t).differentiableAt, ?_⟩
  rwa [show deriv (fun x ↦ ∫ r in (0 : ℝ)..x, f r) = f from
    funext fun t ↦ (hasDerivAt_integral_cont hf t).deriv]

private lemma hasDerivAt_truncPsi {β L : ℝ} (hβ : 1 ≤ β) (t : ℝ) :
    HasDerivAt (truncPsi β L) (truncDeriv β L t) t :=
  hasDerivAt_integral_cont (continuous_truncDeriv hβ) t

private lemma hasDerivAt_truncPhi {β L : ℝ} (hβ : 1 ≤ β) (t : ℝ) :
    HasDerivAt (truncPhi β L) ((truncDeriv β L t) ^ 2) t :=
  hasDerivAt_integral_cont ((continuous_truncDeriv hβ).pow 2) t

private lemma nnnorm_deriv_truncPsi_le {β L : ℝ} (hβ : 1 ≤ β) (hL : 0 ≤ L) (t : ℝ) :
    ‖deriv (truncPsi β L) t‖₊ ≤ (L ^ (β - 1)).toNNReal := by
  rw [(hasDerivAt_truncPsi hβ t).deriv]; change |truncDeriv β L t| ≤ ((L ^ (β - 1)).toNNReal : ℝ)
  rw [abs_of_nonneg (truncDeriv_nonneg hL t), Real.coe_toNNReal _ (Real.rpow_nonneg hL _)]
  exact Real.rpow_le_rpow (le_min (abs_nonneg t) hL) (min_le_right _ _) (by linarith)

private lemma nnnorm_deriv_truncPhi_le {β L : ℝ} (hβ : 1 ≤ β) (hL : 0 ≤ L) (t : ℝ) :
    ‖deriv (truncPhi β L) t‖₊ ≤ ((L ^ (β - 1)) ^ 2).toNNReal := by
  rw [(hasDerivAt_truncPhi hβ t).deriv]
  change |(truncDeriv β L t) ^ 2| ≤ (((L ^ (β - 1)) ^ 2).toNNReal : ℝ)
  rw [abs_of_nonneg (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _)]
  exact pow_le_pow_left₀ (truncDeriv_nonneg hL t)
    (Real.rpow_le_rpow (le_min (abs_nonneg t) hL) (min_le_right _ _) (by linarith)) 2

private lemma abs_truncPhi_le {β L : ℝ} (hβ : 1 ≤ β) (hL : 0 ≤ L) (t : ℝ) :
    |truncPhi β L t| ≤ |t| ^ (2 * β - 1) := by
  have hbound : ∀ r ∈ Set.uIoc (0 : ℝ) t, ‖(truncDeriv β L r) ^ 2‖ ≤ |t| ^ (2 * β - 2) :=
    fun r hr ↦ by
      have hr_le : |r| ≤ |t| := by
        rcases le_or_gt 0 t with ht | ht
        · rw [Set.uIoc_of_le ht] at hr; rw [abs_of_pos hr.1, abs_of_nonneg ht]; exact hr.2
        · rw [Set.uIoc_of_ge ht.le] at hr; rw [abs_of_nonpos hr.2, abs_of_neg ht]; linarith [hr.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc (truncDeriv β L r) ^ 2
          ≤ (|r| ^ (β - 1)) ^ 2 := pow_le_pow_left₀ (truncDeriv_nonneg hL r)
            (Real.rpow_le_rpow (le_min (abs_nonneg r) hL) (min_le_left _ _) (by linarith)) 2
        _ = |r| ^ (2 * β - 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg r)]; congr 1; push_cast; ring
        _ ≤ |t| ^ (2 * β - 2) := Real.rpow_le_rpow (abs_nonneg r) hr_le (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero] at hint; refine hint.trans_eq ?_
  by_cases ht : t = 0
  · simp [ht, Real.zero_rpow (by linarith : 2 * β - 1 ≠ 0)]
  · rw [show |t| ^ (2 * β - 2) * |t| = |t| ^ (2 * β - 2) * |t| ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add (abs_pos.mpr ht)]; congr 1; ring

private lemma truncPsi_of_nonneg_le {β L u : ℝ} (hβ : 1 ≤ β) (hu : 0 ≤ u) (huL : u ≤ L) :
    truncPsi β L u = u ^ β / β := by
  have hcongr : Set.EqOn (truncDeriv β L) (fun r ↦ r ^ (β - 1)) (Set.uIcc 0 u) := fun r hr ↦ by
    rw [Set.uIcc_of_le hu] at hr
    simp only [truncDeriv, abs_of_nonneg hr.1, min_eq_left (hr.2.trans huL)]
  rw [truncPsi, intervalIntegral.integral_congr hcongr,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β - 1)),
    show β - 1 + 1 = β by ring, Real.zero_rpow (by linarith : β ≠ 0), sub_zero]

private lemma abs_truncPsi_of_le {β L t : ℝ} (hβ : 1 ≤ β) (hLt : |t| ≤ L) :
    |truncPsi β L t| = |t| ^ β / β := by
  have hβ_pos : 0 < β := by linarith
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hLt ⊢
    rw [truncPsi_of_nonneg_le hβ ht hLt,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht _) hβ_pos.le)]
  · have hneg : truncPsi β L t = -truncPsi β L (-t) := by
      have h := integral_even_odd (f := truncDeriv β L) (fun _ ↦ by simp [truncDeriv]) (-t)
      rwa [neg_neg] at h
    rw [hneg, abs_neg, truncPsi_of_nonneg_le hβ (by linarith) (by rwa [abs_of_neg ht] at hLt),
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _) hβ_pos.le), abs_of_neg ht]

private lemma abs_mul_truncPhi_le_sq_truncPsi {β L : ℝ} (hβ : 1 ≤ β) (hL : 0 ≤ L) (t : ℝ) :
    |t| * |truncPhi β L t| ≤ β ^ 2 * (truncPsi β L t) ^ 2 := by
  have hβ_pos : 0 < β := by linarith
  have hstep_pos : ∀ u : ℝ, 0 ≤ u →
      u * truncPhi β L u ≤ β ^ 2 * (truncPsi β L u) ^ 2 ∧ 0 ≤ truncPhi β L u := fun u hu ↦ by
    have hphi_nn : 0 ≤ truncPhi β L u :=
      intervalIntegral.integral_nonneg hu fun _ _ ↦ sq_nonneg _
    have hpsi_nn : 0 ≤ truncPsi β L u :=
      intervalIntegral.integral_nonneg hu fun r _ ↦ truncDeriv_nonneg hL r
    refine ⟨?_, hphi_nn⟩
    have hkey : u * truncDeriv β L u ≤ β * truncPsi β L u := by
      rcases le_or_gt u L with huL | hLu
      · rw [truncPsi_of_nonneg_le hβ hu huL, mul_div_cancel₀ _ hβ_pos.ne', truncDeriv,
          abs_of_nonneg hu, min_eq_left huL]
        by_cases hu0 : u = 0
        · simp [hu0, Real.zero_rpow hβ_pos.ne']
        · rw [show u * u ^ (β - 1) = u ^ (1 : ℝ) * u ^ (β - 1) by rw [Real.rpow_one],
            ← Real.rpow_add (lt_of_le_of_ne hu (Ne.symm hu0)), show 1 + (β - 1) = β by ring]
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((continuous_truncDeriv (L := L) hβ).intervalIntegrable (μ := volume) 0 L)
          ((continuous_truncDeriv (L := L) hβ).intervalIntegrable (μ := volume) L u)
        have h2 : ∫ s in L..u, truncDeriv β L s = (u - L) * L ^ (β - 1) := by
          have hc : Set.EqOn (truncDeriv β L) (fun _ ↦ L ^ (β - 1)) (Set.uIcc L u) := fun s hs ↦ by
            rw [Set.uIcc_of_le hLu.le] at hs
            simp only [truncDeriv, abs_of_nonneg (hL.trans hs.1), min_eq_right hs.1]
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]
        have hpsi_val : truncPsi β L u = L ^ β / β + (u - L) * L ^ (β - 1) := by
          rw [truncPsi, ← hsplit, ← truncPsi, truncPsi_of_nonneg_le hβ hL le_rfl, h2]
        have hLpow : L * L ^ (β - 1) = L ^ β := by
          rcases eq_or_lt_of_le hL with rfl | hLpos
          · simp [Real.zero_rpow hβ_pos.ne']
          · rw [show L * L ^ (β - 1) = L ^ (1 : ℝ) * L ^ (β - 1) by rw [Real.rpow_one],
              ← Real.rpow_add hLpos, show 1 + (β - 1) = β by ring]
        rw [truncDeriv, abs_of_nonneg hu, min_eq_right hLu.le, hpsi_val, mul_add,
          mul_div_cancel₀ _ hβ_pos.ne', ← hLpow]
        have hnn : 0 ≤ (β - 1) * (u - L) * L ^ (β - 1) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hL _)
        linarith
    have hphi_le : truncPhi β L u ≤ truncDeriv β L u * truncPsi β L u := by
      rw [truncPhi, truncPsi, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hu
        (((continuous_truncDeriv hβ).pow 2).intervalIntegrable 0 u)
        (((continuous_truncDeriv hβ).const_mul _).intervalIntegrable 0 u) fun r hr ↦ by
          rw [sq]; refine mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (le_min (abs_nonneg r) hL) ?_ (by linarith)) (truncDeriv_nonneg hL r)
          rw [abs_of_nonneg hr.1, abs_of_nonneg hu]; exact min_le_min hr.2 le_rfl
    have h1 := mul_le_mul_of_nonneg_left hphi_le hu
    have h2 := mul_le_mul_of_nonneg_right hkey hpsi_nn
    have : 0 ≤ (truncPsi β L u) ^ 2 := sq_nonneg _
    have : β ≤ β ^ 2 := by nlinarith
    nlinarith
  rcases le_or_gt 0 t with ht | ht
  · obtain ⟨hmain, hphi_nn⟩ := hstep_pos t ht
    rw [abs_of_nonneg ht, abs_of_nonneg hphi_nn]; exact hmain
  · have hphi_odd : truncPhi β L t = -truncPhi β L (-t) := by
      have h := integral_even_odd (f := fun r ↦ (truncDeriv β L r) ^ 2)
        (fun _ ↦ by simp [truncDeriv]) (-t); rwa [neg_neg] at h
    have hpsi_odd : truncPsi β L t = -truncPsi β L (-t) := by
      have h := integral_even_odd (f := truncDeriv β L)
        (fun _ ↦ by simp [truncDeriv]) (-t); rwa [neg_neg] at h
    obtain ⟨hmain, hphi_nn⟩ := hstep_pos (-t) (by linarith)
    rw [abs_of_neg ht, hphi_odd, abs_neg, abs_of_nonneg hphi_nn, hpsi_odd, neg_sq]; exact hmain

private lemma abs_rpow_sub_two_le_one_add_crit {N : ℕ} {r : ℝ} (hr2 : 2 < r)
    (hr_crit : r ≤ sobolevCritExp N) (t : ℝ) :
    |t| ^ (r - 2) ≤ 1 + |t| ^ (sobolevCritExp N - 2) := by
  by_cases ht1 : |t| ≤ 1
  · have h1 : |t| ^ (r - 2) ≤ 1 :=
      (Real.rpow_le_rpow (abs_nonneg t) ht1 (by linarith)).trans_eq (Real.one_rpow _)
    linarith [Real.rpow_nonneg (abs_nonneg t) (sobolevCritExp N - 2)]
  · linarith [Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht1) (by linarith : r - 2 ≤
      sobolevCritExp N - 2)]

private lemma tail_rpow_tendsto_zero {N : ℕ} (hN : 3 ≤ N) {u : ℝ^[N] → ℝ}
    (hu_crit : MemLp u (ENNReal.ofReal (sobolevCritExp N)) volume) :
    Tendsto (fun K : ℕ ↦
      (∫ x, Set.indicator {y | (K : ℝ) < |u y| ^ (sobolevCritExp N - 2)}
        (fun y ↦ |u y| ^ (sobolevCritExp N)) x) ^ (1 / ((N : ℝ) / 2))) atTop (𝓝 0) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpstar_pos := sobolevCritExp_pos hN
  have hpstar_gt2 := two_lt_sobolevCritExp hN
  have hint_crit : Integrable (fun x ↦ |u x| ^ (sobolevCritExp N)) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hpstar_pos.le] using
      hu_crit.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpstar_pos).ne' ENNReal.ofReal_ne_top
  have hmeas_a : AEMeasurable (fun y ↦ |u y| ^ (sobolevCritExp N - 2)) volume :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      hu_crit.aestronglyMeasurable).aemeasurable
  have hint_zero : Tendsto (fun K : ℕ ↦
      ∫ x, Set.indicator {y | (K : ℝ) < |u y| ^ (sobolevCritExp N - 2)}
        (fun y ↦ |u y| ^ (sobolevCritExp N)) x) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ^[N], (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |u x| ^ (sobolevCritExp N))
      (fun _ ↦ hint_crit.aestronglyMeasurable.indicator₀
        (hmeas_a.nullMeasurable measurableSet_Ioi))
      hint_crit (fun K ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ {y | (K : ℝ) < |u y| ^ (sobolevCritExp N - 2)}
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact Real.rpow_nonneg (abs_nonneg _) _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop
        (Nat.ceil (|u x| ^ (sobolevCritExp N - 2)))] with K hK
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_lt]
                                      exact (Nat.le_ceil _).trans (by exact_mod_cast hK))]
  have hcont := Real.continuousAt_rpow_const 0 (1 / ((N : ℝ) / 2)) (Or.inr (by positivity))
  simpa only [Function.comp_def, Real.zero_rpow (by positivity : (1 / ((N : ℝ) / 2) : ℝ) ≠ 0)] using
    hcont.tendsto.comp hint_zero

private def twoPowerRhs {N : ℕ} (lam c₁ c₂ p q : ℝ) (g : ℝ^[N] → ℝ) (x : ℝ^[N]) : ℝ :=
  lam * g x + c₁ * (|g x| ^ (p - 2) * g x) + c₂ * (|g x| ^ (q - 2) * g x)

private lemma twoPower_truncPhi_pointwise {N : ℕ} {κ lam c₁ c₂ p q β L : ℝ} {K : ℕ}
    (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N) (hq2 : 2 < q)
    (hq_crit : q ≤ sobolevCritExp N) (hβ : 1 ≤ β) (hL : 0 ≤ L) (t : ℝ) :
    (lam / κ * t + c₁ / κ * (|t| ^ (p - 2) * t) + c₂ / κ * (|t| ^ (q - 2) * t)) *
        truncPhi β L t ≤
      ((|lam / κ| + |c₁ / κ| + |c₂ / κ|) + (|c₁ / κ| + |c₂ / κ|) * (K : ℝ)) * |t| ^ (2 * β) +
      ((|c₁ / κ| + |c₂ / κ|) * β ^ 2) *
        ((if (K : ℝ) < |t| ^ (sobolevCritExp N - 2) then |t| ^ (sobolevCritExp N - 2) else 0) *
          (truncPsi β L t) ^ 2) := by
  set μ0 : ℝ := |lam / κ| + |c₁ / κ| + |c₂ / κ|
  set μ1 : ℝ := |c₁ / κ| + |c₂ / κ|
  have hμ0_nn : 0 ≤ μ0 := by positivity
  have hμ1_nn : 0 ≤ μ1 := by positivity
  have hpow : ∀ c r : ℝ, 2 < r → r ≤ sobolevCritExp N →
      c * (|t| ^ (r - 2) * t) * truncPhi β L t ≤
        |c| * (1 + |t| ^ (sobolevCritExp N - 2)) * (|t| * |truncPhi β L t|) := fun c r hr2 hrc ↦ by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc |c| * (|t| ^ (r - 2) * |t|) * |truncPhi β L t|
        = |c| * |t| ^ (r - 2) * (|t| * |truncPhi β L t|) := by ring
      _ ≤ |c| * (1 + |t| ^ (sobolevCritExp N - 2)) * (|t| * |truncPhi β L t|) := by
          gcongr; exact abs_rpow_sub_two_le_one_add_crit hr2 hrc t
  have hA : lam / κ * t * truncPhi β L t ≤ |lam / κ| * (|t| * |truncPhi β L t|) := by
    refine (le_abs_self _).trans ?_; rw [abs_mul, abs_mul]; ring_nf; rfl
  have htri :
      (lam / κ * t + c₁ / κ * (|t| ^ (p - 2) * t) + c₂ / κ * (|t| ^ (q - 2) * t)) *
          truncPhi β L t ≤
        (μ0 + μ1 * |t| ^ (sobolevCritExp N - 2)) * (|t| * |truncPhi β L t|) := by
    have := hpow (c₁ / κ) p hp2 hp_crit; have := hpow (c₂ / κ) q hq2 hq_crit
    dsimp only [μ0, μ1]; linarith
  have h2β_bd : |t| * |truncPhi β L t| ≤ |t| ^ (2 * β) := by
    calc |t| * |truncPhi β L t|
        ≤ |t| * |t| ^ (2 * β - 1) :=
          mul_le_mul_of_nonneg_left (abs_truncPhi_le hβ hL t) (abs_nonneg t)
      _ = |t| ^ (2 * β) := by
          by_cases ht0 : t = 0
          · simp [ht0, Real.zero_rpow (by linarith : 2 * β ≠ 0)]
          · rw [show |t| * |t| ^ (2 * β - 1) = |t| ^ (1 : ℝ) * |t| ^ (2 * β - 1) by
                rw [Real.rpow_one], ← Real.rpow_add (abs_pos.mpr ht0),
              show 1 + (2 * β - 1) = 2 * β by ring]
  refine htri.trans ?_
  by_cases hxK : (K : ℝ) < |t| ^ (sobolevCritExp N - 2)
  · simp only [hxK, ↓reduceIte]
    have h1 : μ0 * (|t| * |truncPhi β L t|) ≤ (μ0 + μ1 * (K : ℝ)) * |t| ^ (2 * β) :=
      (mul_le_mul_of_nonneg_left h2β_bd hμ0_nn).trans (mul_le_mul_of_nonneg_right
        (by linarith [mul_nonneg hμ1_nn (Nat.cast_nonneg (α := ℝ) K)])
        (Real.rpow_nonneg (abs_nonneg _) _))
    have h2 : μ1 * |t| ^ (sobolevCritExp N - 2) * (|t| * |truncPhi β L t|) ≤
        μ1 * β ^ 2 * (|t| ^ (sobolevCritExp N - 2) * (truncPsi β L t) ^ 2) := by
      have := mul_le_mul_of_nonneg_left (abs_mul_truncPhi_le_sq_truncPsi hβ hL t)
        (mul_nonneg hμ1_nn (Real.rpow_nonneg (abs_nonneg t) (sobolevCritExp N - 2)))
      linarith
    linarith
  · simp only [hxK, ↓reduceIte, zero_mul, mul_zero, add_zero]
    calc (μ0 + μ1 * |t| ^ (sobolevCritExp N - 2)) * (|t| * |truncPhi β L t|)
        ≤ (μ0 + μ1 * (K : ℝ)) * (|t| * |truncPhi β L t|) := by gcongr; exact not_lt.mp hxK
      _ ≤ (μ0 + μ1 * (K : ℝ)) * |t| ^ (2 * β) := mul_le_mul_of_nonneg_left h2β_bd (by positivity)

private lemma weak_twoPower_combined {N : ℕ} {κ lam c₁ c₂ p q : ℝ} (hN : 3 ≤ N) (hκ : κ ≠ 0)
    (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N) (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N)
    {u : H¹(N)} (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) (φ : H¹(N)) :
    Integrable (fun x ↦ twoPowerRhs (lam / κ) (c₁ / κ) (c₂ / κ) p q (W1p.value u) x *
        W1p.value φ x) volume ∧
    (∫ x, ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ) =
      ∫ x, twoPowerRhs (lam / κ) (c₁ / κ) (c₂ / κ) p q (W1p.value u) x * W1p.value φ x := by
  have h1 : Integrable (fun x ↦ lam / κ * (W1p.value u x * W1p.value φ x)) volume :=
    ((W1p.memLp_value u).integrable_mul (W1p.memLp_value φ)).const_mul _
  have h2 : Integrable (fun x ↦ c₁ / κ *
      (|W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value φ x)) volume :=
    ((integrable_abs_value_rpow_of_two_le_le_crit hN hp2.le hp_crit u).2.2 φ).const_mul _
  have h3 : Integrable (fun x ↦ c₂ / κ *
      (|W1p.value u x| ^ (q - 2) * W1p.value u x * W1p.value φ x)) volume :=
    ((integrable_abs_value_rpow_of_two_le_le_crit hN hq2.le hq_crit u).2.2 φ).const_mul _
  have hfun : (fun x ↦ twoPowerRhs (lam / κ) (c₁ / κ) (c₂ / κ) p q (W1p.value u) x *
      W1p.value φ x) =
      ((fun x ↦ lam / κ * (W1p.value u x * W1p.value φ x)) +
       (fun x ↦ c₁ / κ * (|W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value φ x))) +
       (fun x ↦ c₂ / κ * (|W1p.value u x| ^ (q - 2) * W1p.value u x * W1p.value φ x)) := by
    funext x; dsimp only [Pi.add_apply, twoPowerRhs]; ring
  refine ⟨hfun ▸ (h1.add h2).add h3, ?_⟩
  have hφ := (hsol.scale_kappa hκ).2.2 φ; rw [one_mul] at hφ
  have hR := integral_add (h1.add h2) h3
  simp only [Pi.add_apply] at hR
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul] at hR
  exact hφ.trans (hR.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only [twoPowerRhs]; ring)))

private lemma lintegral_truncPsi_rpow_le {N : ℕ} (hN : 3 ≤ N)
    {κ lam c₁ c₂ p q β Csob : ℝ} {K : ℕ} (hκ : κ ≠ 0) (hp2 : 2 < p)
    (hp_crit : p ≤ sobolevCritExp N) (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N)
    (hβ : 1 ≤ β) (hCsob_nn : 0 ≤ Csob) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u)
    (hsob : ∀ z : H¹(N),
      MemLp (W1p.value z : ℝ^[N] → ℝ) (ENNReal.ofReal (sobolevCritExp N)) volume ∧
      eLpNorm (W1p.value z : ℝ^[N] → ℝ) (ENNReal.ofReal (sobolevCritExp N)) volume ≤
        ENNReal.ofReal Csob * ‖W1p.gradient z‖ₑ)
    (hint_2β : Integrable (fun x ↦ |W1p.value u x| ^ (2 * β)) volume)
    (hK : (∫ x, Set.indicator {y | (K : ℝ) < |W1p.value u y| ^ (sobolevCritExp N - 2)}
        (fun y ↦ |W1p.value u y| ^ (sobolevCritExp N)) x) ^ (1 / ((N : ℝ) / 2)) <
      1 / (2 * ((|c₁ / κ| + |c₂ / κ|) * β ^ 2 * Csob ^ 2 + 1)))
    {L : ℝ} (hL : 0 ≤ L) :
    let μ0 : ℝ := |lam / κ| + |c₁ / κ| + |c₂ / κ|
    let μ1 : ℝ := |c₁ / κ| + |c₂ / κ|
    let M₀ : ℝ := 2 * (μ0 + μ1 * (K : ℝ)) * ∫ x, |W1p.value u x| ^ (2 * β)
    ∫⁻ x, ‖truncPsi β L (W1p.value u x)‖ₑ ^ (sobolevCritExp N) ∂volume ≤
      (ENNReal.ofReal (Csob * √M₀)) ^ (sobolevCritExp N) := by
  intro μ0 μ1 M₀
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set pstar : ℝ := sobolevCritExp N
  have hpstar_gt2 : 2 < pstar := two_lt_sobolevCritExp hN
  have hpstar_pos : 0 < pstar := sobolevCritExp_pos hN
  set qN : ℝ := (N : ℝ) / 2
  set rN : ℝ := (N : ℝ) / ((N : ℝ) - 2)
  have hqN_pos : 0 < qN := by dsimp only [qN]; linarith
  have hrN_pos : 0 < rN := div_pos (by linarith) (by linarith)
  have hconj : qN.HolderConjugate rN := by
    rw [Real.holderConjugate_iff]
    exact ⟨by dsimp only [qN]; linarith, by dsimp only [qN, rN]; field_simp; ring⟩
  have hrN_mul2 : 2 * rN = pstar := by dsimp only [rN, pstar]; rw [sobolevCritExp_def]; ring
  have hpstar_sub2_mul_qN : (pstar - 2) * qN = pstar := by
    have : (N : ℝ) - 2 ≠ 0 := by linarith
    dsimp only [qN, pstar]; rw [sobolevCritExp_def]; field_simp; ring
  have hu_meas := (memLp_value_two u).aestronglyMeasurable
  have hcdPsi : ContDiff ℝ 1 (truncPsi β L) := contDiff_one_integral_cont (continuous_truncDeriv hβ)
  have hcdPhi : ContDiff ℝ 1 (truncPhi β L) :=
    contDiff_one_integral_cont ((continuous_truncDeriv hβ).pow 2)
  let zL : H¹(N) := W1p.contDiffComp (by simp : (2 : ℝ≥0∞) ≠ ∞)
    hcdPsi (nnnorm_deriv_truncPsi_le hβ hL) intervalIntegral.integral_same u
  let wL : H¹(N) := W1p.contDiffComp (by simp : (2 : ℝ≥0∞) ≠ ∞)
    hcdPhi (nnnorm_deriv_truncPhi_le hβ hL) intervalIntegral.integral_same u
  have hz_val : (W1p.value zL : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ truncPsi β L (W1p.value u x) :=
    ae_eq_volume_of_restrict_top (W1p.value_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ∞)
      hcdPsi (nnnorm_deriv_truncPsi_le hβ hL) intervalIntegral.integral_same u)
  have hz_grad : (W1p.gradient zL : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ truncDeriv β L (W1p.value u x) • W1p.gradient u x :=
    (ae_eq_volume_of_restrict_top (W1p.gradient_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ∞)
      hcdPsi (nnnorm_deriv_truncPsi_le hβ hL) intervalIntegral.integral_same u)).mono
      fun x hx ↦ hx.trans (by dsimp only; rw [(hasDerivAt_truncPsi hβ _).deriv])
  have hw_val : (W1p.value wL : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ truncPhi β L (W1p.value u x) :=
    ae_eq_volume_of_restrict_top (W1p.value_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ∞)
      hcdPhi (nnnorm_deriv_truncPhi_le hβ hL) intervalIntegral.integral_same u)
  have hw_grad : (W1p.gradient wL : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ (truncDeriv β L (W1p.value u x)) ^ 2 • W1p.gradient u x :=
    (ae_eq_volume_of_restrict_top (W1p.gradient_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ∞)
      hcdPhi (nnnorm_deriv_truncPhi_le hβ hL) intervalIntegral.integral_same u)).mono
      fun x hx ↦ hx.trans (by dsimp only; rw [(hasDerivAt_truncPhi hβ _).deriv])
  have hgrad_eq : ‖W1p.gradient zL‖ ^ 2 = ∫ x, ⟪W1p.gradient u x, W1p.gradient wL x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_L2_top_eq]; refine integral_congr_ae ?_
    filter_upwards [hz_grad, hw_grad] with x hzx hwx
    rw [hzx, hwx, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]; ring
  set AK : Set ℝ^[N] := {y | (K : ℝ) < |W1p.value u y| ^ (pstar - 2)}
  let aTail : ℝ^[N] → ℝ := AK.indicator (fun x ↦ |W1p.value u x| ^ (pstar - 2))
  have hz_mem_crit : MemLp (fun x ↦ truncPsi β L (W1p.value u x)) (ENNReal.ofReal pstar) volume :=
    (hsob zL).1.ae_eq hz_val
  have hsq_enorm : ∀ t : ℝ, (|t ^ 2|) ^ rN = |t| ^ pstar := fun t ↦ by
    rw [abs_sq, ← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg t), hrN_mul2]
  have hz_sq_mem : MemLp (fun x ↦ (truncPsi β L (W1p.value u x)) ^ 2)
      (ENNReal.ofReal rN) volume := by
    refine memLp_of_lintegral_enorm_rpow_lt_top hrN_pos (hz_mem_crit.aestronglyMeasurable.pow 2) ?_
    have heq : (∫⁻ x, ‖(truncPsi β L (W1p.value u x)) ^ 2‖ₑ ^ rN ∂volume) =
        ∫⁻ x, ‖truncPsi β L (W1p.value u x)‖ₑ ^ pstar ∂volume :=
      lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hrN_pos.le,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpstar_pos.le, hsq_enorm]
    rw [heq]; exact lintegral_enorm_rpow_lt_top hpstar_pos hz_mem_crit
  have haTail_mem : MemLp aTail (ENNReal.ofReal qN) volume := by
    have ha_m : AEStronglyMeasurable (fun x ↦ |W1p.value u x| ^ (pstar - 2)) volume :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable hu_meas
    refine memLp_of_lintegral_enorm_rpow_lt_top hqN_pos
      (ha_m.indicator₀ (ha_m.aemeasurable.nullMeasurable measurableSet_Ioi)) ?_
    refine (lintegral_mono fun x ↦ ?_).trans_lt (lintegral_enorm_rpow_lt_top hpstar_pos (hsob u).1)
    dsimp only [aTail]
    by_cases hx : x ∈ AK
    · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith),
        ← ENNReal.rpow_mul, hpstar_sub2_mul_qN]
    · rw [Set.indicator_of_notMem hx, eNorm_zero, ENNReal.zero_rpow_of_pos hqN_pos]; exact zero_le
  have hholder_int : Integrable (fun x ↦ aTail x * (truncPsi β L (W1p.value u x)) ^ 2) volume := by
    let _ : ENNReal.HolderTriple (ENNReal.ofReal qN) (ENNReal.ofReal rN) 1 :=
      ⟨by rw [← ENNReal.ofReal_inv_of_pos hqN_pos, ← ENNReal.ofReal_inv_of_pos hrN_pos,
            ← ENNReal.ofReal_add (by positivity) (by positivity), hconj.inv_add_inv_eq_one,
            ENNReal.ofReal_one, inv_one]⟩
    exact haTail_mem.integrable_mul hz_sq_mem
  have hholder_le := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) haTail_mem hz_sq_mem
  have haTail_pow_eq : (∫ x, aTail x ^ qN) =
      ∫ x, AK.indicator (fun y ↦ |W1p.value u y| ^ pstar) x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [aTail]; by_cases hx : x ∈ AK
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← Real.rpow_mul (abs_nonneg _),
          hpstar_sub2_mul_qN]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Real.zero_rpow hqN_pos.ne'])
  have hsob_z : eLpNorm (fun x ↦ truncPsi β L (W1p.value u x)) (ENNReal.ofReal pstar) volume ≤
      ENNReal.ofReal Csob * ‖W1p.gradient zL‖ₑ := by
    rw [← eLpNorm_congr_ae hz_val]; exact (hsob zL).2
  have hz_factor_le : (∫ x, ((truncPsi β L (W1p.value u x)) ^ 2) ^ rN) ^ (1 / rN) ≤
      Csob ^ 2 * ‖W1p.gradient zL‖ ^ 2 := by
    have hsob_toReal :
        (eLpNorm (fun x ↦ truncPsi β L (W1p.value u x)) (ENNReal.ofReal pstar) volume).toReal ≤
          Csob * ‖W1p.gradient zL‖ := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hsob_z
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCsob_nn, toReal_eNorm] at h
    have hsq_eq : (∫ x, ((truncPsi β L (W1p.value u x)) ^ 2) ^ rN) ^ (1 / rN) =
        ((eLpNorm (fun x ↦ truncPsi β L (W1p.value u x))
          (ENNReal.ofReal pstar) volume).toReal) ^ 2 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
        ENNReal.ofReal_ne_top hz_mem_crit.aestronglyMeasurable,
        ENNReal.toReal_ofReal hpstar_pos.le, ← ENNReal.toReal_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
        show 1 / pstar * ((2 : ℕ) : ℝ) = 1 / rN by push_cast; rw [← hrN_mul2]; field_simp]
      congr 1
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
        ((hz_mem_crit.aestronglyMeasurable.pow 2).aemeasurable.pow_const rN).aestronglyMeasurable]
      congr 1; exact lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpstar_pos.le,
          ← hsq_enorm, abs_of_nonneg (sq_nonneg _)]
    rw [hsq_eq]; exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hsob_toReal 2).trans_eq (by ring)
  have hweak_rhs : ‖W1p.gradient zL‖ ^ 2 ≤
      (μ0 + μ1 * (K : ℝ)) * (∫ x, |W1p.value u x| ^ (2 * β)) +
      (μ1 * β ^ 2) * ∫ x, aTail x * (truncPsi β L (W1p.value u x)) ^ 2 := by
    obtain ⟨hint_lhs, hcomb⟩ := weak_twoPower_combined hN hκ hp2 hp_crit hq2 hq_crit hsol wL
    rw [hgrad_eq, hcomb, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_2β.const_mul _) (hholder_int.const_mul _)]
    refine integral_mono_ae hint_lhs ((hint_2β.const_mul _).add (hholder_int.const_mul _)) ?_
    filter_upwards [hw_val] with x hwx
    have haTail_eq : aTail x = if (K : ℝ) < |W1p.value u x| ^ (pstar - 2) then
        |W1p.value u x| ^ (pstar - 2) else 0 := by
      dsimp only [aTail, AK]; by_cases hx : (K : ℝ) < |W1p.value u x| ^ (pstar - 2)
      · rw [Set.indicator_of_mem hx]; simp only [hx, ↓reduceIte]
      · rw [Set.indicator_of_notMem hx]; simp only [hx, ↓reduceIte]
    rw [hwx, haTail_eq]
    exact twoPower_truncPhi_pointwise (κ := κ) (lam := lam) (c₁ := c₁) (c₂ := c₂) (K := K)
      hp2 hp_crit hq2 hq_crit hβ hL (W1p.value u x)
  set D : ℝ := μ1 * β ^ 2 * Csob ^ 2 + 1
  have hD_pos : 0 < D := by positivity
  have htail_abs : (μ1 * β ^ 2) * ∫ x, aTail x * (truncPsi β L (W1p.value u x)) ^ 2 ≤
      (1 / 2 : ℝ) * ‖W1p.gradient zL‖ ^ 2 := by
    have hK_le : (∫ x, aTail x ^ qN) ^ (1 / qN) ≤ 1 / (2 * D) := by rw [haTail_pow_eq]; exact hK.le
    have hprod := mul_le_mul hK_le hz_factor_le
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _) _)
      (by positivity)
    have hcoeff : μ1 * β ^ 2 * (1 / (2 * D) * Csob ^ 2) ≤ 1 / 2 := by
      have h1 : μ1 * β ^ 2 * Csob ^ 2 / (2 * D) ≤ D / (2 * D) :=
        div_le_div_of_nonneg_right (by dsimp only [D]; linarith) (by positivity)
      have h2 : D / (2 * D) = 1 / 2 := by field_simp [hD_pos.ne']
      linarith [show μ1 * β ^ 2 * (1 / (2 * D) * Csob ^ 2) =
        μ1 * β ^ 2 * Csob ^ 2 / (2 * D) by ring]
    calc (μ1 * β ^ 2) * ∫ x, aTail x * (truncPsi β L (W1p.value u x)) ^ 2
        ≤ (μ1 * β ^ 2) * ((1 / (2 * D)) * (Csob ^ 2 * ‖W1p.gradient zL‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hholder_le.trans hprod) (by positivity)
      _ = (μ1 * β ^ 2 * (1 / (2 * D) * Csob ^ 2)) * ‖W1p.gradient zL‖ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * ‖W1p.gradient zL‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hsob_le : eLpNorm (fun x ↦ truncPsi β L (W1p.value u x))
      (ENNReal.ofReal pstar) volume ≤ ENNReal.ofReal (Csob * √M₀) := by
    refine hsob_z.trans ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hCsob_nn]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by dsimp only [M₀]; linarith)) hCsob_nn)
  have hpow := ENNReal.rpow_le_rpow hsob_le hpstar_pos.le
  rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
    ENNReal.ofReal_ne_top hz_mem_crit.aestronglyMeasurable, ENNReal.toReal_ofReal hpstar_pos.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hpstar_pos.ne', ENNReal.rpow_one] at hpow

/-- Single Brezis--Kato bootstrap step: for $N \ge 3$, $\kappa \neq 0$, $p, q \in (2, 2^*]$,
and $\beta \ge 1$, any weak solution $u \in W^{1,2}(\mathbb{R}^N)$ of the two-power equation with
$u \in L^{2\beta}(\mathbb{R}^N)$ satisfies $u \in L^{\beta 2^*}(\mathbb{R}^N)$. -/
theorem memLp_mul_crit_of_memLp_isWeakTwoPowerSol {N : ℕ} (hN : 3 ≤ N)
    {κ lam c₁ c₂ p q β : ℝ} (hκ : κ ≠ 0) (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N)
    (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N) (hβ : 1 ≤ β) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u)
    (hu2β : MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal (2 * β)) volume) :
    MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal (β * sobolevCritExp N)) volume := by
  set pstar : ℝ := sobolevCritExp N
  have hpstar_pos : 0 < pstar := sobolevCritExp_pos hN
  have hβ_pos : 0 < β := by linarith
  obtain ⟨Csob, hCsob_nn, hsob⟩ := sobolev_top_bound hN
  have hu_meas := (memLp_value_two u).aestronglyMeasurable
  set D : ℝ := (|c₁ / κ| + |c₂ / κ|) * β ^ 2 * Csob ^ 2 + 1
  obtain ⟨K, hK⟩ := ((tail_rpow_tendsto_zero hN (hsob u).1).eventually
    (Iio_mem_nhds (by positivity : 0 < 1 / (2 * D)))).exists
  have hint_2β : Integrable (fun x ↦ |W1p.value u x| ^ (2 * β)) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * β)] using
      hu2β.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
  set M₀ : ℝ := 2 * ((|lam / κ| + |c₁ / κ| + |c₂ / κ|) + (|c₁ / κ| + |c₂ / κ|) * (K : ℝ)) *
    ∫ x, |W1p.value u x| ^ (2 * β)
  have hlim : ∀ x : ℝ^[N], ‖|W1p.value u x| ^ β / β‖ₑ ^ pstar =
      Filter.liminf (fun n : ℕ ↦ ‖truncPsi β ((n : ℝ) + 1) (W1p.value u x)‖ₑ ^ pstar) atTop :=
    fun x ↦ by
      have hev : ∀ᶠ n : ℕ in atTop,
          ‖truncPsi β ((n : ℝ) + 1) (W1p.value u x)‖ₑ ^ pstar =
            ‖|W1p.value u x| ^ β / β‖ₑ ^ pstar := by
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |W1p.value u x|)] with n hn
        have hle : |W1p.value u x| ≤ (n : ℝ) + 1 := by
          have : |W1p.value u x| ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
          linarith
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_truncPsi_of_le hβ hle,
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hβ_pos.le)]
      exact (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))).symm
  have hfatou : (∫⁻ x, ‖|W1p.value u x| ^ β / β‖ₑ ^ pstar ∂volume) ≤
      (ENNReal.ofReal (Csob * √M₀)) ^ pstar := by
    calc ∫⁻ x, ‖|W1p.value u x| ^ β / β‖ₑ ^ pstar ∂volume
        = ∫⁻ x, Filter.liminf (fun n : ℕ ↦
            ‖truncPsi β ((n : ℝ) + 1) (W1p.value u x)‖ₑ ^ pstar) atTop ∂volume :=
          lintegral_congr hlim
      _ ≤ Filter.liminf (fun n : ℕ ↦
            ∫⁻ x, ‖truncPsi β ((n : ℝ) + 1) (W1p.value u x)‖ₑ ^ pstar ∂volume) atTop :=
          lintegral_liminf_le' fun _ ↦
            ((contDiff_one_integral_cont (continuous_truncDeriv hβ)).continuous
              |>.comp_aestronglyMeasurable hu_meas).eNorm.pow_const _
      _ ≤ (ENNReal.ofReal (Csob * √M₀)) ^ pstar :=
          Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun n : ℕ ↦
            lintegral_truncPsi_rpow_le hN hκ hp2 hp_crit hq2 hq_crit hβ hCsob_nn hsol hsob
              hint_2β hK (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).frequently
  have hscale : ∀ x : ℝ^[N], ‖W1p.value u x‖ₑ ^ (β * pstar) =
      (ENNReal.ofReal β) ^ pstar * ‖|W1p.value u x| ^ β / β‖ₑ ^ pstar := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hβ_pos.le),
      ← ENNReal.mul_rpow_of_nonneg _ _ hpstar_pos.le,
      ← ENNReal.ofReal_mul hβ_pos.le, mul_div_cancel₀ _ hβ_pos.ne',
      ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ_pos.le]
  refine memLp_of_lintegral_enorm_rpow_lt_top (mul_pos hβ_pos hpstar_pos) hu_meas ?_
  calc ∫⁻ x, ‖W1p.value u x‖ₑ ^ (β * pstar) ∂volume
      = (ENNReal.ofReal β) ^ pstar * ∫⁻ x, ‖|W1p.value u x| ^ β / β‖ₑ ^ pstar ∂volume := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpstar_pos.le
          ENNReal.ofReal_ne_top)]
        exact lintegral_congr hscale
    _ ≤ (ENNReal.ofReal β) ^ pstar * (ENNReal.ofReal (Csob * √M₀)) ^ pstar := by gcongr
    _ < ∞ := ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hpstar_pos.le ENNReal.ofReal_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg hpstar_pos.le ENNReal.ofReal_ne_top)

/-- **Brezis--Kato $L^s(\mathbb{R}^N)$ regularity**: every weak solution
$u \in W^{1,2}(\mathbb{R}^N)$ ($N \ge 3$) of
$-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u$ with $\kappa \neq 0$ and
$p, q \in (2, 2^*]$ belongs to $L^s(\mathbb{R}^N)$ for every finite $s \ge 2$. -/
theorem memLp_of_two_le_of_isWeakTwoPowerSol {N : ℕ} (hN : 3 ≤ N)
    {κ lam c₁ c₂ p q s : ℝ} (hκ : κ ≠ 0) (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N)
    (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N) (hs : 2 ≤ s) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal s) volume := by
  set pstar : ℝ := sobolevCritExp N
  set θ : ℝ := pstar / 2
  have hθ_gt1 : 1 < θ := by dsimp only [θ, pstar]; linarith [two_lt_sobolevCritExp hN]
  obtain ⟨_, _, hsob⟩ := sobolev_top_bound hN
  have hpow : ∀ m : ℕ,
      MemLp (W1p.value u : ℝ^[N] → ℝ) (ENNReal.ofReal (2 * θ ^ (m + 1))) volume := fun m ↦ by
    induction m with
    | zero => rw [show 2 * θ ^ (0 + 1) = pstar by dsimp only [θ]; ring]; exact (hsob u).1
    | succ k ih =>
      have hnext := memLp_mul_crit_of_memLp_isWeakTwoPowerSol hN hκ hp2 hp_crit hq2 hq_crit
        (one_le_pow₀ hθ_gt1.le) hsol ih
      rwa [show θ ^ (k + 1) * pstar = 2 * θ ^ (k + 1 + 1) by
        rw [show pstar = 2 * θ by dsimp only [θ]; ring, pow_succ]; ring] at hnext
  have hgrow : Tendsto (fun m : ℕ ↦ 2 * θ ^ (m + 1)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hθ_gt1).comp (tendsto_add_atTop_nat 1)).const_mul_atTop
      zero_lt_two
  obtain ⟨m, hm⟩ := (hgrow.eventually_ge_atTop s).exists
  exact memLp_of_le_of_le zero_lt_two hs hm (memLp_value_two u) (hpow m)

private lemma ae_of_forall_ae_restrict_ball {N : ℕ} {P : ℝ^[N] → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ x₀ : ℝ^[N], ∀ᵐ x ∂volume.restrict (ball x₀ r), P x) :
    ∀ᵐ x : ℝ^[N], P x := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense ℝ^[N]
  have hall : ∀ᵐ x : ℝ^[N], ∀ y ∈ s, x ∈ ball y r → P x :=
    (ae_ball_iff hs_count).2 fun y _ ↦ (ae_restrict_iff' isOpen_ball.measurableSet).1 (h y)
  filter_upwards [hall] with x hx
  obtain ⟨y, hy_ball, hy_s⟩ := hs_dense.inter_open_nonempty (ball x r) isOpen_ball
    ⟨x, mem_ball_self hr⟩
  exact hx y hy_s (by simpa only [mem_ball, dist_comm] using hy_ball)

private lemma energyFormH1_eq_setIntegral_twoPowerRhs {N : ℕ} {κ lam c₁ c₂ p q : ℝ}
    (hN : 3 ≤ N) (hκ : κ ≠ 0) (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N)
    (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) {f : ℝ^[N] → ℝ}
    (hf_ae : f =ᵐ[volume] twoPowerRhs (lam / κ) (c₁ / κ) (c₂ / κ) p q (W1p.value u : ℝ^[N] → ℝ)) :
    ∀ v : H₀¹(N),
      PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 u (v : H¹(N)) =
        ∫ x in ⊤Ω[N], f x * W1p.value (v : H¹(N)) x := fun v ↦ by
  rw [PDE.energyFormH1_one_zero_zero_eq_inner, inner_L2_top_eq, setIntegral_top_eq,
    (weak_twoPower_combined hN hκ hp2 hp_crit hq2 hq_crit hsol (v : H¹(N))).2]
  exact integral_congr_ae (hf_ae.symm.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma eLpNorm_abs_rpow_mul_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) {p : ℝ} (hp : 2 < p) {r : ℝ≥0} (hr : 0 < r) :
    eLpNorm (fun x ↦ |u x| ^ (p - 2) * u x) (r : ℝ≥0∞) μ =
      (eLpNorm u (ENNReal.ofReal ((r : ℝ) * (p - 1))) μ) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have hrp : 0 < (r : ℝ) * (p - 1) := mul_pos (by exact_mod_cast hr) hp1
  have hm : AEStronglyMeasurable (fun x ↦ |u x| ^ (p - 2) * u x) μ :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      continuous_id).comp_aestronglyMeasurable hu
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr.ne') ENNReal.coe_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hrp).ne'
      ENNReal.ofReal_ne_top hu,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal hrp.le, ← ENNReal.rpow_mul,
    show 1 / ((r : ℝ) * (p - 1)) * (p - 1) = 1 / (r : ℝ) by field_simp]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs_rpow_sub_two_mul hp.le,
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp1.le, ← ENNReal.rpow_mul,
    mul_comm (p - 1) (r : ℝ)]

/-- **Brezis--Kato global $L^\infty(\mathbb{R}^N)$ boundedness**: every weak solution
$u \in W^{1,2}(\mathbb{R}^N)$ ($N \ge 3$) of
$-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u$ with $\kappa \neq 0$ and
$p, q \in (2, 2^*]$ is globally essentially bounded. -/
theorem exists_ae_abs_le_of_isWeakTwoPowerSol {N : ℕ} (hN : 3 ≤ N)
    {κ lam c₁ c₂ p q : ℝ} (hκ : κ ≠ 0) (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N)
    (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[N], |W1p.value u x| ≤ M := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let r : ℝ≥0 := ((N + 1 : ℕ) : ℝ≥0)
  have hr_gt1 : (1 : ℝ≥0) < r := by dsimp only [r]; exact_mod_cast (by omega : 1 < N + 1)
  have hrn : (Fintype.card (Fin N) : ℝ) < 2 * (r : ℝ) := by
    rw [Fintype.card_fin]; dsimp only [r]; push_cast; linarith
  have hu_meas := (memLp_value_two u).aestronglyMeasurable
  have hpow_mem : ∀ r0 : ℝ, 2 < r0 → r0 ≤ sobolevCritExp N →
      MemLp (fun x ↦ |W1p.value u x| ^ (r0 - 2) * W1p.value u x) (r : ℝ≥0∞) volume :=
    fun r0 hr0 hr0c ↦ by
      have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by dsimp only [r]; push_cast; linarith
      have hu_sr := memLp_of_two_le_of_isWeakTwoPowerSol hN hκ hp2 hp_crit hq2 hq_crit
        (by nlinarith : 2 ≤ (r : ℝ) * (r0 - 1)) hsol
      rw [memLp_iff, eLpNorm_abs_rpow_mul_eq hu_meas hr0 (lt_trans zero_lt_one hr_gt1)]
      exact ENNReal.rpow_lt_top_of_nonneg (by linarith) hu_sr.eLpNorm_lt_top.ne
  have hu_r : MemLp (W1p.value u : ℝ^[N] → ℝ) (r : ℝ≥0∞) volume := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact memLp_of_two_le_of_isWeakTwoPowerSol hN hκ hp2 hp_crit hq2 hq_crit
      (by dsimp only [r]; push_cast; linarith) hsol
  let f : ℝ^[N] → ℝ := twoPowerRhs (lam / κ) (c₁ / κ) (c₂ / κ) p q (W1p.value u : ℝ^[N] → ℝ)
  have hf_mem : MemLp f (r : ℝ≥0∞) volume :=
    ((hu_r.const_mul (lam / κ)).add ((hpow_mem p hp2 hp_crit).const_mul (c₁ / κ))).add
      ((hpow_mem q hq2 hq_crit).const_mul (c₂ / κ))
  obtain ⟨D, hD, hloc⟩ := PDE.exists_ae_abs_value_le_mul_add_of_memLp
    (ι := Fin N) (mu := volume) (lam := 1) (Lam := 1) hr_gt1 hrn
  have hweak := energyFormH1_eq_setIntegral_twoPowerRhs hN hκ hp2 hp_crit hq2 hq_crit hsol
    EventuallyEq.rfl
  refine ⟨D * (‖W1p.value u‖ + (eLpNorm f (r : ℝ≥0∞) volume).toReal), by positivity, ?_⟩
  refine ae_of_forall_ae_restrict_ball (r := (1 : ℝ) / 2) (by positivity) fun x₀ ↦ ?_
  have hball := hloc (Omega := ⊤Ω[N]) (a := fun _ ↦ 1) (f := f) (u := u) (x₀ := x₀) (R := 1)
    (PDE.uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const
    (hf_mem.mono_measure Measure.restrict_le_self) hweak one_pos (subset_univ _)
  have hsq_le : √(∫ x in ball x₀ 1, W1p.value u x ^ 2 ∂volume) ≤ ‖W1p.value u‖ := by
    have hnorm_sq : ∫ x, W1p.value u x ^ 2 ∂volume = ‖W1p.value u‖ ^ 2 := by
      rw [← setIntegral_top_eq]; exact W1p.integral_value_sq_eq_norm_value_sq u
    calc √(∫ x in ball x₀ 1, W1p.value u x ^ 2 ∂volume)
        ≤ √(∫ x, W1p.value u x ^ 2 ∂volume) :=
          Real.sqrt_le_sqrt (setIntegral_le_integral (W1p.memLp_value u).integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _))
      _ = ‖W1p.value u‖ := by rw [hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hf_le : (eLpNorm f (r : ℝ≥0∞) (volume.restrict (ball x₀ 1))).toReal ≤
      (eLpNorm f (r : ℝ≥0∞) volume).toReal :=
    ENNReal.toReal_mono hf_mem.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [hball] with x hx
  simp only [Real.one_rpow, one_mul, div_one] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add hsq_le hf_le) hD.le)

end BrezisKatoBootstrap

/-! ### Classical $C^2(\mathbb{R}^N)$ regularity and strong maximum principle -/

section ClassicalAndPositivity

private lemma hasDerivAt_abs_rpow_mul_self {α : ℝ} (hα : 1 < α) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (α - 1) * t) (α * |x| ^ (α - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hd := ((Real.hasDerivAt_rpow_const (p := α) (x := -x)
      (Or.inl (neg_pos.mpr hx).ne')).comp x (hasDerivAt_id x).neg).neg
    have heq : (fun t : ℝ ↦ |t| ^ (α - 1) * t) =ᶠ[𝓝 x] (fun t : ℝ ↦ -((-t) ^ α)) :=
      (isOpen_Iio.eventually_mem hx).mono fun t ht ↦ by
        dsimp only; rw [abs_of_neg ht]
        have hpow : (-t) ^ (α - 1) * (-t) = (-t) ^ α := by
          conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add (neg_pos.mpr ht),
            Real.rpow_one]
        linarith
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_; rw [abs_of_neg hx]; ring
  · simp only [abs_zero, Real.zero_rpow (by linarith : α - 1 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (α - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const (0 : ℝ) (α - 1) (Or.inr (by linarith))).tendsto.comp
        (by simpa only [abs_zero] using continuous_abs.tendsto (0 : ℝ))
      exact (by simpa only [Function.comp_def, Real.zero_rpow (by linarith : α - 1 ≠ 0)] using hc :
        Tendsto (fun t : ℝ ↦ |t| ^ (α - 1)) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    rw [mul_comm (|t| ^ (α - 1)), ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ht).ne', one_mul]
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x := by
      simpa using Real.hasDerivAt_rpow_const (p := α) (x := x) (Or.inl hx.ne')
    have heq : (fun t : ℝ ↦ |t| ^ (α - 1) * t) =ᶠ[𝓝 x] (fun t : ℝ ↦ t ^ α) :=
      (isOpen_Ioi.eventually_mem hx).mono fun t ht ↦ by
        dsimp only; rw [abs_of_pos ht]
        conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
    exact (hd.congr_of_eventuallyEq heq).congr_deriv (by rw [abs_of_pos hx])

private lemma contDiff_one_twoPowerScalar {lam c₁ c₂ p q : ℝ} (hp : 2 < p) (hq : 2 < q) :
    ContDiff ℝ 1 (fun t : ℝ ↦ lam * t + c₁ * (|t| ^ (p - 2) * t) + c₂ * (|t| ^ (q - 2) * t)) := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ lam * t + c₁ * (|t| ^ (p - 2) * t) + c₂ * (|t| ^ (q - 2) * t))
      (lam + c₁ * ((p - 1) * |x| ^ (p - 2)) + c₂ * ((q - 1) * |x| ^ (q - 2))) x := fun x ↦ by
    have h0 : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    have h1 : HasDerivAt (fun t : ℝ ↦ |t| ^ (p - 2) * t) ((p - 1) * |x| ^ (p - 2)) x := by
      simpa only [show p - 1 - 1 = p - 2 by ring] using
        hasDerivAt_abs_rpow_mul_self (α := p - 1) (by linarith) x
    have h2 : HasDerivAt (fun t : ℝ ↦ |t| ^ (q - 2) * t) ((q - 1) * |x| ^ (q - 2)) x := by
      simpa only [show q - 1 - 1 = q - 2 by ring] using
        hasDerivAt_abs_rpow_mul_self (α := q - 1) (by linarith) x
    exact (h0.add (h1.const_mul c₁)).add (h2.const_mul c₂)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show deriv (fun t : ℝ ↦ lam * t + c₁ * (|t| ^ (p - 2) * t) + c₂ * (|t| ^ (q - 2) * t)) =
      fun x ↦ lam + c₁ * ((p - 1) * |x| ^ (p - 2)) + c₂ * ((q - 1) * |x| ^ (q - 2)) from
    funext fun x ↦ (hd x).deriv]
  exact (continuous_const.add (continuous_const.mul (continuous_const.mul
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))))).add
    (continuous_const.mul (continuous_const.mul
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))))

private lemma abs_le_of_continuous_of_ae_abs_le {N : ℕ} {g : ℝ^[N] → ℝ} {M : ℝ}
    (hg : Continuous g) (hae : ∀ᵐ x : ℝ^[N] ∂volume, |g x| ≤ M) (x : ℝ^[N]) : |g x| ≤ M := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < volume {y : ℝ^[N] | M < |g y|} :=
    (isOpen_lt continuous_const hg.abs).measure_pos volume ⟨x, hlt⟩
  exact hpos.ne' (by rw [ae_iff] at hae; exact measure_mono_null (fun _ hy ↦ not_le.mpr hy) hae)

private lemma abs_twoPowerRhs_le {N : ℕ} {lam c₁ c₂ p q M : ℝ} (hp2 : 2 < p) (hq2 : 2 < q)
    {g : ℝ^[N] → ℝ} {x : ℝ^[N]} (hx : |g x| ≤ M) :
    |twoPowerRhs lam c₁ c₂ p q g x| ≤
      (|lam| + |c₁| * M ^ (p - 2) + |c₂| * M ^ (q - 2)) * |g x| := by
  dsimp only [twoPowerRhs]
  have hp_le := Real.rpow_le_rpow (abs_nonneg (g x)) hx (by linarith : 0 ≤ p - 2)
  have hq_le := Real.rpow_le_rpow (abs_nonneg (g x)) hx (by linarith : 0 ≤ q - 2)
  have h1 := abs_add_le (lam * g x + c₁ * (|g x| ^ (p - 2) * g x)) (c₂ * (|g x| ^ (q - 2) * g x))
  have h2 := abs_add_le (lam * g x) (c₁ * (|g x| ^ (p - 2) * g x))
  have h3 : |lam * g x| + |c₁ * (|g x| ^ (p - 2) * g x)| + |c₂ * (|g x| ^ (q - 2) * g x)| =
      |lam| * |g x| + |c₁| * (|g x| ^ (p - 2) * |g x|) + |c₂| * (|g x| ^ (q - 2) * |g x|) := by
    simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have h4 : |lam| * |g x| + |c₁| * (|g x| ^ (p - 2) * |g x|) + |c₂| * (|g x| ^ (q - 2) * |g x|) ≤
      |lam| * |g x| + |c₁| * (M ^ (p - 2) * |g x|) + |c₂| * (M ^ (q - 2) * |g x|) := by gcongr
  linarith

private lemma twoPowerRhs_memLp_two_and_r {n : ℕ} {lam c₁ c₂ p q M : ℝ}
    (hp2 : 2 < p) (hq2 : 2 < q) (hM_nn : 0 ≤ M) {g : ℝ^[n + 1] → ℝ}
    (hg_mem2 : MemLp g 2 volume) (hg_M_ae : ∀ᵐ x : ℝ^[n + 1] ∂volume, |g x| ≤ M) :
    MemLp (twoPowerRhs lam c₁ c₂ p q g) 2 (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])) ∧
    MemLp (twoPowerRhs lam c₁ c₂ p q g) ((((n + 2 : ℕ) : ℝ≥0)) : ℝ≥0∞)
      (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])) := by
  set C : ℝ := |lam| + |c₁| * M ^ (p - 2) + |c₂| * M ^ (q - 2)
  have hC_nn : 0 ≤ C := by positivity
  have hf_meas : AEStronglyMeasurable (twoPowerRhs lam c₁ c₂ p q g) volume :=
    (contDiff_one_twoPowerScalar (lam := lam) (c₁ := c₁) (c₂ := c₂) hp2 hq2).continuous
      |>.comp_aestronglyMeasurable hg_mem2.aestronglyMeasurable
  have hf_bound_ae : ∀ᵐ x : ℝ^[n + 1] ∂volume, |twoPowerRhs lam c₁ c₂ p q g x| ≤ C * |g x| :=
    hg_M_ae.mono fun _ hx ↦ abs_twoPowerRhs_le hp2 hq2 hx
  have hf_2 : MemLp (twoPowerRhs lam c₁ c₂ p q g) 2 volume :=
    (hg_mem2.const_mul C).mono hf_meas (hf_bound_ae.mono fun _ hx ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC_nn]; exact hx)
  refine ⟨by rwa [Opens.coe_top, Measure.restrict_univ], ?_⟩
  rw [Opens.coe_top, Measure.restrict_univ, ← ENNReal.ofReal_coe_nnreal]
  set r : ℝ := (n : ℝ) + 2
  have hr_eq : ((((n + 2 : ℕ) : ℝ≥0)) : ℝ) = r := by dsimp [r]; push_cast; ring
  rw [hr_eq]
  refine memLp_of_lintegral_enorm_rpow_lt_top (by positivity) hf_meas ?_
  have hf_inf : ∀ᵐ x : ℝ^[n + 1] ∂volume, |twoPowerRhs lam c₁ c₂ p q g x| ≤ C * M := by
    filter_upwards [hf_bound_ae, hg_M_ae] with _ h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_nn)
  have hint2 : Integrable (fun x : ℝ^[n + 1] ↦ |twoPowerRhs lam c₁ c₂ p q g x| ^ (2 : ℝ)) volume :=
    hf_2.integrable_sq.congr (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Real.rpow_two, sq_abs])
  calc (∫⁻ x : ℝ^[n + 1], ‖twoPowerRhs lam c₁ c₂ p q g x‖ₑ ^ r)
      ≤ ∫⁻ x : ℝ^[n + 1],
          ENNReal.ofReal (((C * M) ^ (n : ℝ)) * |twoPowerRhs lam c₁ c₂ p q g x| ^ (2 : ℝ)) := by
        refine lintegral_mono_ae (hf_inf.mono fun x hx ↦ ?_)
        rw [Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_; dsimp only [r]
        by_cases hfx : twoPowerRhs lam c₁ c₂ p q g x = 0
        · simp [hfx, Real.zero_rpow (by positivity : (n : ℝ) + 2 ≠ 0),
            Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
        · rw [Real.rpow_add (abs_pos.mpr hfx)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) hx (Nat.cast_nonneg (α := ℝ) n))
            (Real.rpow_nonneg (abs_nonneg _) _)
    _ < ∞ := by
        have hfin := (hint2.const_mul ((C * M) ^ (n : ℝ))).hasFiniteIntegral
        rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)] at hfin

private lemma holder_of_weak_top {n : ℕ} {u : H¹(n + 1)} {f g : ℝ^[n + 1] → ℝ}
    (hg : TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u : ℝ^[n + 1] → ℝ) = g)
    (hf_memr : MemLp f ((((n + 2 : ℕ) : ℝ≥0)) : ℝ≥0∞)
      (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])))
    (hweak : ∀ v : H₀¹(n + 1),
      PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (v : H¹(n + 1)) =
        ∫ x in (⊤Ω[n + 1] : Set ℝ^[n + 1]), f x * W1p.value (v : H¹(n + 1)) x) :
    ∃ (α Cdg : ℝ≥0), 0 < α ∧ α ≤ 1 ∧ HolderOnWith Cdg α g univ := by
  set r : ℝ≥0 := ((n + 2 : ℕ) : ℝ≥0)
  have hr1 : 1 < r := by rw [← NNReal.coe_lt_coe]; dsimp [r]; push_cast; linarith
  have hrn : (Fintype.card (Fin (n + 1)) : ℝ) < 2 * (r : ℝ) := by
    rw [Fintype.card_fin]; dsimp [r]; push_cast; linarith
  obtain ⟨α, _, hα0, hα1, -, hdg⟩ := PDE.exists_holderOnWith_preciseRepresentative_of_memLp
    (ι := Fin (n + 1)) (mu := (volume : Measure ℝ^[n + 1])) (lam := 1) (Lam := 1) hr1 hrn
  subst g
  exact ⟨α, _, hα0, hα1, hdg (Omega := ⊤Ω[n + 1]) (K := univ) (R := 1)
    (PDE.uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const hf_memr hweak
    one_pos (by simp)⟩

private lemma c2_of_weak_top {n : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {u : H¹(n + 1)} {f g : ℝ^[n + 1] → ℝ}
    (hg : TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u : ℝ^[n + 1] → ℝ) = g)
    (hf_mem2 : MemLp f 2 (volume.restrict (⊤Ω[n + 1] : Set ℝ^[n + 1])))
    (hweak : ∀ v : H₀¹(n + 1),
      PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (v : H¹(n + 1)) =
        ∫ x in (⊤Ω[n + 1] : Set ℝ^[n + 1]), f x * W1p.value (v : H¹(n + 1)) x)
    (hfK : ∀ x ∈ (⊤Ω[n + 1] : Set ℝ^[n + 1]),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T) :
    ContDiff ℝ 2 g ∧ ∀ x : ℝ^[n + 1], -(Δ g x) = f x := by
  obtain ⟨hcd_on, hneg_lap⟩ := PDE.contDiffOn_preciseRepresentative_and_neg_laplacian_eq
    (n := n) (Omega := ⊤Ω[n + 1]) (U := ⊤Ω[n + 1]) hα0 hα1 hf_mem2 hweak le_rfl hfK
  rw [hg] at hcd_on hneg_lap
  exact ⟨contDiffOn_univ.mp (by rwa [Opens.coe_top] at hcd_on), fun x ↦ hneg_lap x (by simp)⟩

/-- **Classical $C^2(\mathbb{R}^N)$ regularity**: every weak solution $u \in W^{1,2}(\mathbb{R}^N)$
($N \ge 3$) of $-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u$ with
$\kappa \neq 0$ and $p, q \in (2, 2^*]$ admits a bounded global $C^2$ representative $g$ agreeing
with $u$ and $\nabla u$ almost everywhere, solving the PDE pointwise on $\mathbb{R}^N$, and
vanishing at infinity. -/
theorem exists_c2_rep_of_isWeakTwoPowerSol {N : ℕ} (hN : 3 ≤ N)
    {κ lam c₁ c₂ p q : ℝ} (hκ : κ ≠ 0) (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N)
    (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    ∃ g : ℝ^[N] → ℝ,
      ContDiff ℝ 2 g ∧
      (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] g ∧
      (W1p.gradient u : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ g ∧
      (∀ x : ℝ^[N], -κ * Δ g x =
        lam * g x + c₁ * |g x| ^ (p - 2) * g x + c₂ * |g x| ^ (q - 2) * g x) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ^[N], |g x| ≤ M) ∧
      Tendsto g (cocompact ℝ^[N]) (𝓝 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨M, hM_nn, hM_ae⟩ := exists_ae_abs_le_of_isWeakTwoPowerSol hN hκ hp2 hp_crit hq2 hq_crit
    hsol
  obtain ⟨g, hg⟩ : ∃ g : ℝ^[n + 1] → ℝ,
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u : ℝ^[n + 1] → ℝ) = g :=
    ⟨_, rfl⟩
  have hgu : (W1p.value u : ℝ^[n + 1] → ℝ) =ᵐ[volume] g := by
    rw [← hg]; exact ae_eq_volume_of_restrict_top (W1p.ae_eq_preciseRepresentative u)
  have hg_M_ae : ∀ᵐ x : ℝ^[n + 1] ∂volume, |g x| ≤ M := by
    filter_upwards [hgu, hM_ae] with x hxg hxM; rwa [← hxg]
  have hg_mem2 : MemLp g 2 volume := (W1p.memLp_value u).ae_eq hgu
  let f : ℝ^[n + 1] → ℝ := twoPowerRhs (lam / κ) (c₁ / κ) (c₂ / κ) p q g
  have hf_ae : f =ᵐ[volume] twoPowerRhs (lam / κ) (c₁ / κ) (c₂ / κ) p q (W1p.value u) :=
    hgu.symm.mono fun x hx ↦ by dsimp only [f, twoPowerRhs]; rw [hx]
  obtain ⟨hf_mem2, hf_memr⟩ := twoPowerRhs_memLp_two_and_r (lam := lam / κ) (c₁ := c₁ / κ)
    (c₂ := c₂ / κ) hp2 hq2 hM_nn hg_mem2 hg_M_ae
  have hweak := energyFormH1_eq_setIntegral_twoPowerRhs hN hκ hp2 hp_crit hq2 hq_crit hsol hf_ae
  obtain ⟨α, _, hα0, hα1, hg_holder_univ⟩ := holder_of_weak_top hg hf_memr hweak
  have hg_cont : Continuous g := continuousOn_univ.mp (hg_holder_univ.continuousOn hα0)
  have hg_M_all : ∀ x : ℝ^[n + 1], |g x| ≤ M := abs_le_of_continuous_of_ae_abs_le hg_cont hg_M_ae
  obtain ⟨Lφ, hLφ⟩ := (contDiff_one_twoPowerScalar (lam := lam / κ) (c₁ := c₁ / κ)
    (c₂ := c₂ / κ) hp2 hq2).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-M) M) isCompact_Icc
  have hfK : ∀ x ∈ (⊤Ω[n + 1] : Set ℝ^[n + 1]),
      ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (α / 2) f T := fun x _ ↦ by
    obtain ⟨Cβ, hHβ⟩ := HolderOnWith.exists_holderOnWith_of_le
      ⟨_, hg_holder_univ.mono (subset_univ (ball x 1))⟩ (half_le_self α.2) isBounded_ball
    have hfH := hLφ.holderOnWith.comp hHβ (fun y _ ↦ abs_le.mp (hg_M_all y))
    rw [one_mul, NNReal.coe_one, NNReal.rpow_one] at hfH
    exact ⟨ball x 1, ball_mem_nhds x one_pos, Lφ * Cβ, hfH⟩
  obtain ⟨hg_c2, hneg_lap⟩ := c2_of_weak_top (half_pos hα0) ((half_lt_self hα0).trans_le hα1) hg
    hf_mem2 hweak hfK
  have hpde : ∀ x : ℝ^[n + 1], -κ * Δ g x =
      lam * g x + c₁ * |g x| ^ (p - 2) * g x + c₂ * |g x| ^ (q - 2) * g x := fun x ↦ by
    have h := hneg_lap x; dsimp only [f, twoPowerRhs] at h
    have hmul := congrArg (κ * ·) h; field_simp [hκ] at hmul; linarith
  have hgrad_ae : (W1p.gradient u : ℝ^[n + 1] → ℝ^[n + 1]) =ᵐ[volume] ∇ g := by
    have hweak_g : HasWeakFDerivOn volume ⊤Ω[n + 1] (W1p.value u : ℝ^[n + 1] → ℝ)
        (fun x ↦ innerSL ℝ (∇ g x)) :=
      (hasWeakFDerivOn_gradient_of_contDiffOn (hg_c2.contDiffOn.of_le (by norm_num))).congr_ae
        (ae_eq_restrict_top_of_volume hgu.symm)
    exact (ae_eq_volume_of_restrict_top ((W1p.hasWeakFDerivOn u).ae_eq hweak_g)).mono fun _ hx ↦
      (InnerProductSpace.toDual ℝ ℝ^[n + 1]).injective hx
  have hdecay : Tendsto g (cocompact ℝ^[n + 1]) (𝓝 0) := by
    set C : ℝ := |lam / κ| + |c₁ / κ| * M ^ (p - 2) + |c₂ / κ| * M ^ (q - 2)
    refine tendsto_cocompact_of_memLp_of_abs_laplacian_le (p := 2) (K := C * M)
      (Eventually.of_forall fun _ ↦ hg_c2.contDiffAt) hg_mem2 (by norm_num) (by norm_num)
      (Eventually.of_forall fun x ↦ ?_)
    have hΔ : Δ g x = -f x := by linarith [hneg_lap x]
    rw [hΔ, abs_neg]
    exact (abs_twoPowerRhs_le hp2 hq2 (hg_M_all x)).trans
      (mul_le_mul_of_nonneg_left (hg_M_all x) (by positivity))
  exact ⟨g, hg_c2, hgu, hgrad_ae, hpde, ⟨M, hM_nn, hg_M_all⟩, hdecay⟩

/-- **Strong maximum principle for nonnegative weak two-power solutions**: if $N \ge 3$,
$\kappa > 0$, $c_1, c_2 \ge 0$, $p, q \in (2, 2^*]$, and $u \in W^{1,2}(\mathbb{R}^N) \setminus
\{0\}$ is an a.e.-nonnegative weak solution of
$-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u$, then its global $C^2$
representative $g$ is strictly positive everywhere on $\mathbb{R}^N$ (and hence $u > 0$ a.e.). -/
theorem pos_c2_rep_of_ae_nonneg_isWeakTwoPowerSol {N : ℕ} (hN : 3 ≤ N)
    {κ lam c₁ c₂ p q : ℝ} (hκ : 0 < κ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N) (hq2 : 2 < q)
    (hq_crit : q ≤ sobolevCritExp N) {u : H¹(N)} (hne : u ≠ 0)
    (hnn : 0 ≤ᵐ[volume] (W1p.value u : ℝ^[N] → ℝ))
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    ∃ g : ℝ^[N] → ℝ,
      ContDiff ℝ 2 g ∧
      (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] g ∧
      (W1p.gradient u : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ g ∧
      (∀ x : ℝ^[N], -κ * Δ g x =
        lam * g x + c₁ * |g x| ^ (p - 2) * g x + c₂ * |g x| ^ (q - 2) * g x) ∧
      (∀ x : ℝ^[N], 0 < g x) ∧
      (∀ᵐ x : ℝ^[N], 0 < W1p.value u x) := by
  obtain ⟨g, hg_c2, hgu, hgrad, hpde, _, _⟩ :=
    exists_c2_rep_of_isWeakTwoPowerSol hN hκ.ne' hp2 hp_crit hq2 hq_crit hsol
  have hg_nn_ae : ∀ᵐ x : ℝ^[N], 0 ≤ g x := by
    filter_upwards [hnn, hgu] with _ h0 hxg; exact hxg ▸ h0
  have hg_nn : ∀ x : ℝ^[N], 0 ≤ g x := fun x ↦ by
    by_contra hneg; push Not at hneg
    have hpos : 0 < volume {y : ℝ^[N] | g y < 0} :=
      (isOpen_lt hg_c2.continuous continuous_const).measure_pos volume ⟨x, hneg⟩
    exact hpos.ne' (by rw [ae_iff] at hg_nn_ae
                       exact measure_mono_null (fun _ hy ↦ not_le.mpr hy) hg_nn_ae)
  have hg_ne : ∃ x₀ : ℝ^[N], g x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] (W1p.value (0 : H¹(N)) : ℝ^[N] → ℝ) := by
      filter_upwards [hgu, value_zero_ae] with x hxg hzx; rw [hxg, hall x, hzx, Pi.zero_apply]
    exact hne (W1p.ext_value (Lp.ext (ae_eq_restrict_top_of_volume h0)))
  set c₀ : ℝ := max 0 (-lam / κ)
  have hg_pos : ∀ x : ℝ^[N], 0 < g x := fun a ↦ by
    by_contra hle
    have ha0 : g a = 0 := le_antisymm (not_lt.mp hle) (hg_nn a)
    have hbbdd : ∀ x ∈ (univ : Set ℝ^[N]),
        (𝓝 x).IsBoundedUnder (· ≤ ·) fun _ ↦ ‖(0 : ℝ^[N])‖ := fun _ _ ↦ by
      simpa using (isBoundedUnder_const : (𝓝 _).IsBoundedUnder (· ≤ ·) fun _ ↦ (0 : ℝ))
    have heq := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
      (U := (univ : Set ℝ^[N])) (a := a) (b := fun _ ↦ (0 : ℝ^[N])) (c := fun _ ↦ c₀)
      isOpen_univ (mem_univ a) isPreconnected_univ (fun _ _ ↦ hg_c2.contDiffAt)
      (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ isBoundedUnder_const) hbbdd
      (fun x _ ↦ by
        simp only [map_zero, add_zero]
        have h1 : 0 ≤ c₁ * |g x| ^ (p - 2) * g x :=
          mul_nonneg (mul_nonneg hc₁ (Real.rpow_nonneg (abs_nonneg _) _)) (hg_nn x)
        have h2 : 0 ≤ c₂ * |g x| ^ (q - 2) * g x :=
          mul_nonneg (mul_nonneg hc₂ (Real.rpow_nonneg (abs_nonneg _) _)) (hg_nn x)
        have hΔle : Δ g x ≤ (-lam / κ) * g x := by
          have : κ * Δ g x ≤ (-lam) * g x := by linarith [hpde x]
          calc Δ g x = (κ * Δ g x) / κ := by field_simp [hκ.ne']
            _ ≤ ((-lam) * g x) / κ := div_le_div_of_nonneg_right this hκ.le
            _ = (-lam / κ) * g x := by ring
        exact hΔle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg_nn x)))
      ha0.le (fun x _ ↦ by simp only [ha0]; exact hg_nn x)
    obtain ⟨x₀, hx₀⟩ := hg_ne
    exact hx₀ (by simpa [ha0] using heq (mem_univ x₀))
  exact ⟨g, hg_c2, hgu, hgrad, hpde, hg_pos, hgu.mono fun x hx ↦ hx ▸ hg_pos x⟩

end ClassicalAndPositivity

/-! ### Non-vacuity witness: positive critical Yamabe bubble in $W^{1,2}(\mathbb{R}^N)$ -/

section NonVacuityWitness

private lemma continuous_critical_pairing {N : ℕ} (hN : 3 ≤ N) (c : ℝ) (u : H¹(N)) :
    Continuous (fun v : H¹(N) ↦ c * ∫ x, |W1p.value u x| ^ (sobolevCritExp N - 2) *
      W1p.value u x * W1p.value v x) := by
  set pstar : ℝ := sobolevCritExp N
  have hpstar_pos : 0 < pstar := sobolevCritExp_pos hN
  have hpstar_gt2 : 2 < pstar := two_lt_sobolevCritExp hN
  have hp1 : 0 < pstar - 1 := by linarith
  set qstar : ℝ := pstar / (pstar - 1)
  have hconj : qstar.HolderConjugate pstar := by
    rw [Real.holderConjugate_iff]
    exact ⟨by dsimp only [qstar]; rw [one_lt_div hp1]; linarith,
      by dsimp only [qstar]; rw [inv_div]; field_simp [hpstar_pos.ne']; ring⟩
  obtain ⟨Csob, hCsob_nn, hsob⟩ := sobolev_top_bound hN
  have hsobo_int := integrable_abs_value_rpow_of_two_le_le_crit hN hpstar_gt2.le le_rfl u
  let g : ℝ^[N] → ℝ := fun x ↦ |W1p.value u x| ^ (pstar - 2) * W1p.value u x
  have hg_mem := memLp_abs_rpow_mul_self_conj hpstar_gt2.le hsobo_int.1
  let L : H¹(N) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ c * ∫ x, g x * W1p.value v x
      map_add' := fun v₁ v₂ ↦ by
        rw [← mul_add, ← integral_add (hsobo_int.2.2 v₁) (hsobo_int.2.2 v₂)]; congr 1
        refine integral_congr_ae ?_
        filter_upwards [ae_eq_volume_of_restrict_top (W1p.value_add_ae v₁ v₂)] with _ hx
        simp only [Pi.add_apply] at hx; rw [hx, mul_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_left_comm r c, ← integral_const_mul r (fun x ↦ g x * W1p.value v x)]; congr 1
        refine integral_congr_ae ?_
        filter_upwards [ae_eq_volume_of_restrict_top (W1p.value_smul_ae r v)] with _ hx
        simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]; ring }
  set C₀ : ℝ := |c| * (∫ x, |g x| ^ qstar) ^ (1 / qstar) * Csob
  refine (L.mkContinuous C₀ fun v ↦ ?_).continuous
  change |c * ∫ x, g x * W1p.value v x| ≤ C₀ * ‖v‖; rw [abs_mul]
  have hv_mem := (hsob v).1
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hg_mem.abs hv_mem.abs
  have habs_int : |∫ x, g x * W1p.value v x| ≤ ∫ x, |g x| * |W1p.value v x| := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm (fun x ↦ g x * W1p.value v x)).trans_eq
      (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, abs_mul]))
  have hv_Lp : (∫ x, |W1p.value v x| ^ pstar) ^ (1 / pstar) ≤ Csob * ‖v‖ := by
    have h1 : (∫ x, |W1p.value v x| ^ pstar) ^ (1 / pstar) =
        (eLpNorm (W1p.value v : ℝ^[N] → ℝ) (ENNReal.ofReal pstar) volume).toReal := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
        ENNReal.ofReal_ne_top hv_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hpstar_pos.le,
        ← ENNReal.toReal_rpow]; congr 1
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hpstar_pos.le).comp_aestronglyMeasurable
          hv_mem.aestronglyMeasurable)]
      congr 1; exact lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpstar_pos.le]
    have h2 : (eLpNorm (W1p.value v : ℝ^[N] → ℝ) (ENNReal.ofReal pstar) volume).toReal ≤
        Csob * ‖W1p.gradient v‖ := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
        (hsob v).2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCsob_nn, toReal_eNorm] at h
    rw [h1]; exact h2.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le v) hCsob_nn)
  calc |c| * |∫ x, g x * W1p.value v x|
      ≤ |c| * ((∫ x, |g x| ^ qstar) ^ (1 / qstar) * (Csob * ‖v‖)) :=
        mul_le_mul_of_nonneg_left ((habs_int.trans hholder).trans (mul_le_mul_of_nonneg_left hv_Lp
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)))
          (abs_nonneg _)
    _ = C₀ * ‖v‖ := by dsimp only [C₀]; ring

/-- **Intended-domain non-vacuity witness**: in every dimension $N \ge 5$, the unit-scale Yamabe
bubble $U(x) = (2 / (1 + \|x\|^2))^{(N - 2)/2}$ defines a strictly positive nontrivial element
$u \in W^{1,2}(\mathbb{R}^N)$ solving the critical two-power equation
$-\Delta u = \frac{N(N - 2)}{4} |u|^{2^* - 2} u$ ($\kappa = 1$, $\lambda = 0$,
$c_1 = \frac{N(N - 2)}{4}$, $c_2 = 0$, $p = q = 2^*$). -/
theorem exists_pos_critical_h1_isWeakTwoPowerSol {N : ℕ} (hN : 5 ≤ N) :
    ∃ u : H¹(N),
      u ≠ 0 ∧
      (∀ᵐ x : ℝ^[N], 0 < W1p.value u x) ∧
      IsWeakTwoPowerSol 1 0 ((N : ℝ) * ((N : ℝ) - 2) / 4) 0
        (sobolevCritExp N) (sobolevCritExp N) u := by
  have hN3 : 3 ≤ N := by omega
  have hN2 : 2 < Module.finrank ℝ ℝ^[N] := by rw [finrank_euclideanSpace_fin]; omega
  have hN4 : (0 : ℝ) < (Module.finrank ℝ ℝ^[N] : ℝ) - 4 := by
    rw [finrank_euclideanSpace_fin]; have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let U : ℝ^[N] → ℝ := Yamabe.bubble 1 (0 : ℝ^[N])
  have hU_c2 : ContDiff ℝ 2 U := Yamabe.contDiff_bubble 1 0
  have hU_pos : ∀ x : ℝ^[N], 0 < U x := fun x ↦ Yamabe.bubble_pos zero_lt_one 0 x
  have hU_mem2 : MemLp U 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
    rw [Opens.coe_top, Measure.restrict_univ,
      memLp_two_iff_integrable_sq hU_c2.continuous.aestronglyMeasurable]
    simpa only [Real.rpow_zero, one_mul] using
      Yamabe.integrable_norm_sub_rpow_mul_bubble_sq (E := ℝ^[N]) volume le_rfl hN4 zero_lt_one 0
  have hU_grad_mem2 : MemLp (∇ U) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
    rw [Opens.coe_top, Measure.restrict_univ, memLp_two_iff_integrable_sq_norm
      ((hU_c2.of_le (by norm_num)).continuous_gradient one_ne_zero).aestronglyMeasurable]
    exact (Yamabe.integrable_norm_fderiv_bubble_sq (E := ℝ^[N]) volume hN2 zero_lt_one 0).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [U]; rw [norm_gradient_eq_norm_fderiv])
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (hU_c2.contDiffOn.of_le (by norm_num)) hU_mem2 hU_grad_mem2
  have hu_val' := ae_eq_volume_of_restrict_top hu_val
  have hu_grad' := ae_eq_volume_of_restrict_top hu_grad
  have hu_pos : ∀ᵐ x : ℝ^[N], 0 < W1p.value u x := hu_val'.mono fun x hx ↦ hx ▸ hU_pos x
  have hu_ne : u ≠ 0 := fun h0 ↦
    lt_irrefl (0 : ℝ) (by
      filter_upwards [hu_pos, value_zero_ae] with _ h1 h2
      rw [h0, h2, Pi.zero_apply] at h1; exact h1 : ∀ᵐ _ : ℝ^[N], (0 : ℝ) < 0).exists.choose_spec
  set c : ℝ := (N : ℝ) * ((N : ℝ) - 2) / 4
  set pstar : ℝ := sobolevCritExp N
  have hpstar_gt2 := two_lt_sobolevCritExp hN3
  have hU_pde : ∀ x : ℝ^[N], -Δ U x = c * (|U x| ^ (pstar - 2) * U x) := fun x ↦ by
    have hlap := Yamabe.laplacian_bubble (E := ℝ^[N]) zero_lt_one 0 x
    rw [finrank_euclideanSpace_fin, Yamabe.criticalExponent_def, ← sobolevCritExp_def] at hlap
    have hpow : |U x| ^ (pstar - 2) * U x = U x ^ (pstar - 1) := by
      rw [abs_of_pos (hU_pos x), show pstar - 1 = (pstar - 2) + 1 by ring,
        Real.rpow_add (hU_pos x), Real.rpow_one]
    rw [hpow, hlap]; dsimp only [c, U]; ring
  have hsobo_int := integrable_abs_value_rpow_of_two_le_le_crit hN3 hpstar_gt2.le le_rfl u
  refine ⟨u, hu_ne, hu_pos, hsobo_int.2.1, hsobo_int.2.1, fun φ ↦ ?_⟩
  simp only [one_mul, zero_mul, zero_add, add_zero]
  have htest : ∀ ψ : 𝓓(⊤Ω[N], ℝ),
      ∫ x, ⟪W1p.gradient u x, W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ) x⟫_ℝ =
        c * ∫ x, |W1p.value u x| ^ (pstar - 2) * W1p.value u x *
          W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ) x := fun ψ ↦ by
    have hL : (∫ x, ⟪W1p.gradient u x,
          W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ) x⟫_ℝ) =
        ∫ x, ⟪∇ (ψ : ℝ^[N] → ℝ) x, ∇ U x⟫_ℝ :=
      integral_congr_ae (by filter_upwards [hu_grad',
                              W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ]
                            with _ h1 h2; rw [h1, h2, real_inner_comm])
    have hR : c * (∫ x, |W1p.value u x| ^ (pstar - 2) * W1p.value u x *
          W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ) x) =
        ∫ x, (ψ : ℝ^[N] → ℝ) x * (-Δ U x) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (by filter_upwards [hu_val',
                                    W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ]
                                  with x h1 h2; rw [h1, h2, hU_pde x]; ring)
    have h1 := (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := ⊤Ω[N])
      (hU_c2.contDiffOn.of_le (by norm_num))).integral_laplacian_smul_eq_neg_integral_inner ψ
    have h2 := hU_c2.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
    simp only [smul_eq_mul] at h1 h2
    have hneg : ∫ x, (ψ : ℝ^[N] → ℝ) x * (-Δ U x) = -∫ x, (ψ : ℝ^[N] → ℝ) x * Δ U x := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hL, hR]; linarith
  have hcontL : Continuous (fun v : H¹(N) ↦ ∫ x, ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) := by
    rw [show (fun v : H¹(N) ↦ ∫ x, ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) =
        fun v : H¹(N) ↦ ⟪W1p.gradientL v, W1p.gradient u⟫_ℝ from funext fun v ↦ by
      rw [W1p.gradientL_apply, inner_L2_top_eq]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)]
    exact W1p.gradientL.continuous.inner continuous_const
  exact congrFun ((W1p.denseRange_ofTestFunctionₗ_top
    (by simp : (2 : ℝ≥0∞) ≠ ∞)).equalizer hcontL
    (continuous_critical_pairing hN3 c u) (funext htest)) φ

end NonVacuityWitness

end EllipticPDE

end
end
