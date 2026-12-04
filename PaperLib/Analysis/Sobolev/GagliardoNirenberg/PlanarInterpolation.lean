module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.FunctionalSpaces.SobolevInequality
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Planar Whole-Space Gagliardo--Nirenberg--Sobolev and $(L^2, W^{1,4}) \to L^\infty$ Interpolation

Establishes two reusable whole-space Sobolev interpolation theorems on the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` equipped with Lebesgue measure `volume`:

1. **All-exponent planar Gagliardo--Nirenberg--Sobolev inequality (`2 ≤ p < ∞`)**: for every
   $u \in C^1(\mathbb{R}^2; \mathbb{R}) \cap L^2(\mathbb{R}^2)$ and every finite exponent
   $p \in [2, \infty)$,
   $$\lVert u \rVert_{L^p(\mathbb{R}^2)} \le C_{\mathrm{GNS}}(p)\,
     \lVert u \rVert_{L^2(\mathbb{R}^2)}^{2/p}\,
     \lVert D u \rVert_{L^2(\mathbb{R}^2)}^{1 - 2/p},$$
   proved by induction over all even integers $2(k+1)$ using the critical planar Sobolev embedding
   $W^{1,1}(\mathbb{R}^2) \hookrightarrow L^2(\mathbb{R}^2)$ applied to $u^{k+1}$ followed by
   logarithmic convexity of $L^p$ norms.
2. **Planar $(L^2, W^{1,4}) \hookrightarrow L^\infty$ Morrey interpolation**: for every complete
   real Banach space $F$ and $u \in C^1(\mathbb{R}^2; F)$ with $u \in L^2(\mathbb{R}^2)$ and
   $D u \in L^4(\mathbb{R}^2)$,
   $$\lVert u \rVert_{L^\infty(\mathbb{R}^2)} \le C_{\mathrm{ML}}\,
     \lVert u \rVert_{L^2(\mathbb{R}^2)}^{1/3}\,
     \lVert D u \rVert_{L^4(\mathbb{R}^2)}^{2/3},$$
   proved by combining the supercritical Morrey ball-average potential estimate at $p = 4 > 2$
   with scale optimization over the ball radius $r > 0$.

## Main declarations

* `MeasureTheory.planarEvenGNSPowConst`, `MeasureTheory.planarGNSConst`,
  `MeasureTheory.planarGNSConst_pos`, `MeasureTheory.eLpNorm_even_le_planar_gns`,
  `MeasureTheory.eLpNorm_le_planar_gns`, `MeasureTheory.memLp_of_memLp_two_fderiv_planar`.
* `MeasureTheory.planarMorreyL2W14Const`, `MeasureTheory.planarMorreyL2W14Const_pos`,
  `MeasureTheory.norm_le_planar_l2_fderiv_four`,
  `MeasureTheory.eLpNorm_top_le_planar_l2_fderiv_four`,
  `MeasureTheory.memLp_top_of_planar_l2_fderiv_four`,
  `MeasureTheory.exists_planar_gns_witness`.
-/

public section

noncomputable section

open Filter Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section PlanarGNS

private lemma holderConjugate_finrank_planar :
    NNReal.HolderConjugate (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) (2 : ℝ≥0) := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ≥0) = 2 := by simp
  rw [hfin]
  exact NNReal.HolderConjugate.two_two

/-- Explicit polynomial constant $(k+1)!\, C_{\mathrm{GNS},1}^k$ governing the $(k+1)$-th power of
the $L^{2(k+1)}(\mathbb{R}^2)$ norm in the inductive planar Gagliardo--Nirenberg--Sobolev bound. -/
@[expose] def planarEvenGNSPowConst (k : ℕ) : ℝ≥0 :=
  (Nat.factorial (k + 1) : ℝ≥0) *
    (eLpNormLESNormFDerivOneConst
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2) ^ k

/-- Definitional equality for `MeasureTheory.planarEvenGNSPowConst`. -/
theorem planarEvenGNSPowConst_def (k : ℕ) :
    planarEvenGNSPowConst k =
      (Nat.factorial (k + 1) : ℝ≥0) *
        (eLpNormLESNormFDerivOneConst
          (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2) ^ k := rfl

@[simp]
theorem planarEvenGNSPowConst_zero : planarEvenGNSPowConst 0 = 1 := by
  simp [planarEvenGNSPowConst_def]

theorem planarEvenGNSPowConst_pos (k : ℕ) : 0 < planarEvenGNSPowConst k := by
  rw [planarEvenGNSPowConst_def]
  have hfac : (0 : ℝ≥0) < (Nat.factorial (k + 1) : ℝ≥0) :=
    mod_cast Nat.factorial_pos (k + 1)
  have hC : 0 < eLpNormLESNormFDerivOneConst
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 :=
    TauCeti.eLpNormLESNormFDerivOneConst_pos _ holderConjugate_finrank_planar
  exact mul_pos hfac (pow_pos hC k)

/-- Explicit positive constant for the planar Gagliardo--Nirenberg--Sobolev inequality at exponent
$p \in [2, \infty)$. -/
@[expose] def planarGNSConst (p : ℝ≥0) : ℝ≥0 :=
  max 1 (planarEvenGNSPowConst (Nat.ceil (p : ℝ)))

/-- Definitional equality for `MeasureTheory.planarGNSConst`. -/
theorem planarGNSConst_def (p : ℝ≥0) :
    planarGNSConst p = max 1 (planarEvenGNSPowConst (Nat.ceil (p : ℝ))) := rfl

theorem one_le_planarGNSConst (p : ℝ≥0) : 1 ≤ planarGNSConst p :=
  le_max_left 1 _

theorem planarGNSConst_pos (p : ℝ≥0) : 0 < planarGNSConst p :=
  zero_lt_one.trans_le (one_le_planarGNSConst p)

private lemma eLpNorm_pow_succ_eq (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu : AEStronglyMeasurable u volume) (k : ℕ) :
    eLpNorm (fun x ↦ u x ^ (k + 1)) 2 volume =
      eLpNorm u ((2 * (k + 1) : ℕ) : ℝ≥0∞) volume ^ ((k + 1 : ℕ) : ℝ) := by
  rw [← eLpNorm_eNorm (fun x ↦ u x ^ (k + 1)) (hu.pow (k + 1))]
  have hfun : (fun x ↦ ‖u x ^ (k + 1)‖ₑ) = fun x ↦ ‖u x‖ₑ ^ ((k + 1 : ℕ) : ℝ) := by
    ext x; rw [eNorm_pow]; norm_cast
  rw [hfun, eLpNorm_eNorm_rpow u hu (by positivity), ENNReal.ofReal_natCast]
  push_cast
  rfl

private lemma eLpNorm_fderiv_pow_succ_le
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u) (k : ℕ) :
    eLpNorm (fderiv ℝ (fun x ↦ u x ^ (k + 1))) 1 volume ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * eLpNorm (fun x ↦ u x ^ k) 2 volume *
        eLpNorm (fderiv ℝ u) 2 volume := by
  have huk_meas : AEStronglyMeasurable (fun x ↦ u x ^ k) volume :=
    hu.continuous.aestronglyMeasurable.pow k
  have hdu_meas : AEStronglyMeasurable (fderiv ℝ u) volume :=
    (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hmono : eLpNorm (fderiv ℝ (fun x ↦ u x ^ (k + 1))) 1 volume ≤
      eLpNorm (fun x ↦ ((k + 1 : ℕ) : ℝ) • (u x ^ k • fderiv ℝ u x)) 1 volume :=
    eLpNorm_mono_eNorm_ae
      ((hu.pow (k + 1)).continuous_fderiv one_ne_zero).aestronglyMeasurable (.of_forall fun x ↦ by
        have hhas : HasFDerivAt (fun y ↦ u y ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) • (u x ^ k • fderiv ℝ u x)) x := by
          simpa [nsmul_eq_mul, smul_smul] using
            (hu.differentiable one_ne_zero x).hasFDerivAt.pow (k + 1)
        rw [hhas.fderiv])
  have htr : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hhold : eLpNorm (fun x ↦ u x ^ k • fderiv ℝ u x) 1 volume ≤
      eLpNorm (fun x ↦ u x ^ k) 2 volume * eLpNorm (fderiv ℝ u) 2 volume := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun c L ↦ c • L) 1 continuous_smul
      huk_meas hdu_meas (.of_forall fun x ↦ by simp [norm_smul])
  have hconst : eLpNorm (fun x ↦ ((k + 1 : ℕ) : ℝ) • (u x ^ k • fderiv ℝ u x)) 1 volume =
      ((k + 1 : ℕ) : ℝ≥0∞) * eLpNorm (fun x ↦ u x ^ k • fderiv ℝ u x) 1 volume := by
    change eLpNorm (((k + 1 : ℕ) : ℝ) • fun x ↦ u x ^ k • fderiv ℝ u x) 1 volume = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (Nat.cast_nonneg (k + 1)), ENNReal.ofReal_natCast]
  exact (hmono.trans_eq hconst).trans (by
    simpa [mul_assoc] using mul_le_mul_right hhold ((k + 1 : ℕ) : ℝ≥0∞))

private lemma eLpNorm_even_pow_le_of_memLp_fderiv
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu2 : MemLp u 2 volume) (hdu2 : MemLp (fderiv ℝ u) 2 volume) (k : ℕ) :
    eLpNorm u ((2 * (k + 1) : ℕ) : ℝ≥0∞) volume ^ ((k + 1 : ℕ) : ℝ) ≤
      (planarEvenGNSPowConst k : ℝ≥0∞) * eLpNorm u 2 volume *
        eLpNorm (fderiv ℝ u) 2 volume ^ (k : ℝ) ∧
    MemLp u ((2 * (k + 1) : ℕ) : ℝ≥0∞) volume := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, mul_one, Nat.cast_one, ENNReal.rpow_one, Nat.cast_zero,
      ENNReal.rpow_zero, mul_one, planarEvenGNSPowConst_def, Nat.factorial_one, pow_zero]
    exact ⟨by simp, hu2⟩
  | succ k ih =>
    rcases ih with ⟨hpow_k, hmem_k⟩
    have hmid : MemLp u ((k + 2 : ℕ) : ℝ≥0∞) volume :=
      hu2.of_le_of_le hmem_k (by norm_num) (by norm_cast; omega) (by norm_cast; omega)
    have hint : Integrable (fun x ↦ u x ^ (k + 2)) volume :=
      (hmid.integrable_norm_pow (by positivity)).mono'
        (hu.continuous.pow (k + 2)).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [norm_pow])
    set C1 : ℝ≥0 :=
      eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2
    have hgns : eLpNorm (fun x ↦ u x ^ (k + 2)) 2 volume ≤
        (C1 : ℝ≥0∞) * eLpNorm (fderiv ℝ (fun x ↦ u x ^ (k + 2))) 1 volume := by
      simpa only [C1, NNReal.coe_ofNat, ENNReal.coe_ofNat] using
        TauCeti.eLpNorm_le_eLpNorm_fderiv_one_of_integrable
          (volume : Measure (EuclideanSpace ℝ (Fin 2))) (hu.pow (k + 2)) hint
          holderConjugate_finrank_planar
    have hfd := eLpNorm_fderiv_pow_succ_le hu (k + 1)
    have hp_prev := eLpNorm_pow_succ_eq u hu.continuous.aestronglyMeasurable k
    have hp_curr := eLpNorm_pow_succ_eq u hu.continuous.aestronglyMeasurable (k + 1)
    have hstep : eLpNorm u ((2 * (k + 2) : ℕ) : ℝ≥0∞) volume ^ ((k + 2 : ℕ) : ℝ) ≤
        (planarEvenGNSPowConst (k + 1) : ℝ≥0∞) * eLpNorm u 2 volume *
          eLpNorm (fderiv ℝ u) 2 volume ^ ((k + 1 : ℕ) : ℝ) := by
      rw [← hp_curr]
      rw [hp_prev] at hfd
      have hconst_eq : (planarEvenGNSPowConst (k + 1) : ℝ≥0∞) =
          (C1 : ℝ≥0∞) * ((k + 2 : ℕ) : ℝ≥0∞) * (planarEvenGNSPowConst k : ℝ≥0∞) := by
        have hnn : planarEvenGNSPowConst (k + 1) =
            C1 * (k + 2 : ℕ) * planarEvenGNSPowConst k := by
          rw [planarEvenGNSPowConst_def, planarEvenGNSPowConst_def,
            Nat.factorial_succ (k + 1), pow_succ]
          push_cast
          ring
        exact_mod_cast hnn
      have hrpow_succ : eLpNorm (fderiv ℝ u) 2 volume ^ ((k + 1 : ℕ) : ℝ) =
          eLpNorm (fderiv ℝ u) 2 volume ^ (k : ℝ) * eLpNorm (fderiv ℝ u) 2 volume := by
        rw [Nat.cast_add, Nat.cast_one,
          ENNReal.rpow_add_of_nonneg _ _ (Nat.cast_nonneg k) zero_le_one, ENNReal.rpow_one]
      calc eLpNorm (fun x ↦ u x ^ (k + 2)) 2 volume
          ≤ (C1 : ℝ≥0∞) * (((k + 2 : ℕ) : ℝ≥0∞) *
              eLpNorm u ((2 * (k + 1) : ℕ) : ℝ≥0∞) volume ^ ((k + 1 : ℕ) : ℝ) *
              eLpNorm (fderiv ℝ u) 2 volume) :=
            hgns.trans (mul_le_mul_right hfd (C1 : ℝ≥0∞))
        _ ≤ (C1 : ℝ≥0∞) * (((k + 2 : ℕ) : ℝ≥0∞) *
              ((planarEvenGNSPowConst k : ℝ≥0∞) * eLpNorm u 2 volume *
                eLpNorm (fderiv ℝ u) 2 volume ^ (k : ℝ)) *
              eLpNorm (fderiv ℝ u) 2 volume) := by gcongr
        _ = (planarEvenGNSPowConst (k + 1) : ℝ≥0∞) * eLpNorm u 2 volume *
              eLpNorm (fderiv ℝ u) 2 volume ^ ((k + 1 : ℕ) : ℝ) := by
            rw [hconst_eq, hrpow_succ]
            ring
    refine ⟨hstep, ?_⟩
    have hrhs_lt : (planarEvenGNSPowConst (k + 1) : ℝ≥0∞) * eLpNorm u 2 volume *
        eLpNorm (fderiv ℝ u) 2 volume ^ ((k + 1 : ℕ) : ℝ) < ⊤ :=
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hu2.eLpNorm_lt_top)
        (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _) hdu2.eLpNorm_ne_top)
    have hlt_pow := hstep.trans_lt hrhs_lt
    have hroot := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k + 2 : ℕ))
      hlt_pow.ne
    have hmul_one : ((k + 2 : ℕ) : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) = 1 :=
      mul_one_div_cancel (by positivity)
    rwa [← ENNReal.rpow_mul, hmul_one, ENNReal.rpow_one] at hroot

/-- **Even-exponent planar Gagliardo--Nirenberg--Sobolev inequality**: for every $k \in \mathbb{N}$
and $u \in C^1(\mathbb{R}^2; \mathbb{R}) \cap L^2(\mathbb{R}^2)$,
$\lVert u \rVert_{L^{2(k+1)}} \le C_k^{1/(k+1)} \lVert u \rVert_{L^2}^{1/(k+1)}
  \lVert D u \rVert_{L^2}^{k/(k+1)}$. -/
theorem eLpNorm_even_le_planar_gns
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu2 : MemLp u 2 volume) (k : ℕ) :
    eLpNorm u ((2 * (k + 1) : ℕ) : ℝ≥0∞) volume ≤
      (planarEvenGNSPowConst k : ℝ≥0∞) ^ (1 / ((k + 1 : ℕ) : ℝ)) *
        eLpNorm u 2 volume ^ (1 / ((k + 1 : ℕ) : ℝ)) *
        eLpNorm (fderiv ℝ u) 2 volume ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [planarEvenGNSPowConst_def]
  rcases eq_or_ne (eLpNorm (fderiv ℝ u) 2 volume) ⊤ with htop | hfin
  · by_cases hu0 : eLpNorm u 2 volume = 0
    · rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hu0),
        eLpNorm_zero]
      exact bot_le
    · have hkpos : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (by positivity)
      rw [htop, ENNReal.top_rpow_of_pos hkpos, ENNReal.mul_top]
      · exact le_top
      · have hC0 : (planarEvenGNSPowConst k : ℝ≥0∞) ≠ 0 :=
          ENNReal.coe_ne_zero.mpr (planarEvenGNSPowConst_pos k).ne'
        exact mul_ne_zero
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hC0) ENNReal.coe_ne_top).ne'
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hu0) hu2.eLpNorm_ne_top).ne'
  · have hdu2 : MemLp (fderiv ℝ u) 2 volume := lt_top_iff_ne_top.mpr hfin
    have hpow := (eLpNorm_even_pow_le_of_memLp_fderiv hu hu2 hdu2 k).1
    have hroot := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ))
    have hmul_one : ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) = 1 :=
      mul_one_div_cancel (by positivity)
    rwa [← ENNReal.rpow_mul, hmul_one, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div] at hroot

private lemma inv_coe_interp_planar {p q s : ℝ≥0} {α : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hrel : (p : ℝ)⁻¹ = (1 - α) * (q : ℝ)⁻¹ + α * (s : ℝ)⁻¹) :
    (p : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - α) * (q : ℝ≥0∞)⁻¹ + ENNReal.ofReal α * (s : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.ofReal_coe_nnreal (p := p), ← ENNReal.ofReal_inv_of_pos (mod_cast hp), hrel,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hα1) (by positivity))
      (mul_nonneg hα0 (by positivity)),
    ENNReal.ofReal_mul (sub_nonneg.mpr hα1), ENNReal.ofReal_mul hα0,
    ENNReal.ofReal_inv_of_pos (mod_cast hq), ENNReal.ofReal_inv_of_pos (mod_cast hs),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **All-exponent planar Gagliardo--Nirenberg--Sobolev inequality (`2 ≤ p < ∞`)**: for every
$p \in [2, \infty)$ and $u \in C^1(\mathbb{R}^2; \mathbb{R}) \cap L^2(\mathbb{R}^2)$,
$\lVert u \rVert_{L^p(\mathbb{R}^2)} \le \mathrm{planarGNSConst}(p)\,
  \lVert u \rVert_{L^2(\mathbb{R}^2)}^{2/p}\,
  \lVert D u \rVert_{L^2(\mathbb{R}^2)}^{1 - 2/p}$. -/
theorem eLpNorm_le_planar_gns
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu2 : MemLp u 2 volume) {p : ℝ≥0} (hp : 2 ≤ p) :
    eLpNorm u (p : ℝ≥0∞) volume ≤
      (planarGNSConst p : ℝ≥0∞) *
        eLpNorm u 2 volume ^ (2 / (p : ℝ)) *
        eLpNorm (fderiv ℝ u) 2 volume ^ (1 - 2 / (p : ℝ)) := by
  set k : ℕ := Nat.ceil (p : ℝ)
  set s : ℝ≥0 := ((2 * (k + 1) : ℕ) : ℝ≥0)
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hk_ge : (p : ℝ) ≤ (k : ℝ) := Nat.le_ceil (p : ℝ)
  have hs_real : (s : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by simp [s]
  have hs_gt_p : (p : ℝ) < (s : ℝ) := by
    rw [hs_real]; push_cast; linarith
  have hs_gt_two : (2 : ℝ) < (s : ℝ) := hp_real.trans_lt hs_gt_p
  have hs_pos : (0 : ℝ) < (s : ℝ) := two_pos.trans hs_gt_two
  have hdenom_pos : 0 < (2 : ℝ)⁻¹ - (s : ℝ)⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ hs_pos two_pos).mpr hs_gt_two)
  let α : ℝ := ((2 : ℝ)⁻¹ - (p : ℝ)⁻¹) / ((2 : ℝ)⁻¹ - (s : ℝ)⁻¹)
  have hα0 : 0 ≤ α := div_nonneg
    (sub_nonneg.mpr ((inv_le_inv₀ hp_pos two_pos).mpr hp_real)) hdenom_pos.le
  have hα1 : α ≤ 1 := (div_le_one hdenom_pos).mpr
    (sub_le_sub_left ((inv_le_inv₀ hs_pos hp_pos).mpr hs_gt_p.le) _)
  have hrel : (p : ℝ)⁻¹ = (1 - α) * (2 : ℝ)⁻¹ + α * (s : ℝ)⁻¹ := by
    dsimp [α]
    have hne := hdenom_pos.ne'
    field_simp [hne]
    ring
  have hexp_enn : (p : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - α) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal α * (s : ℝ≥0∞)⁻¹ :=
    inv_coe_interp_planar (q := 2) (by exact zero_lt_two.trans_le hp) zero_lt_two
      (by exact_mod_cast hs_gt_two.trans_le' zero_le_two) hα0 hα1
      (by simpa using hrel)
  have hinterp : eLpNorm u (p : ℝ≥0∞) volume ≤
      eLpNorm u 2 volume ^ (1 - α) * eLpNorm u (s : ℝ≥0∞) volume ^ α :=
    eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := u) (μ := volume) ⟨hα0, hα1⟩ hexp_enn
  have heven : eLpNorm u (s : ℝ≥0∞) volume ≤
      (planarGNSConst p : ℝ≥0∞) *
        eLpNorm u 2 volume ^ (1 / ((k + 1 : ℕ) : ℝ)) *
        eLpNorm (fderiv ℝ u) 2 volume ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    have hbase := eLpNorm_even_le_planar_gns hu hu2 k
    have hC_le : (planarEvenGNSPowConst k : ℝ≥0∞) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤
        (planarGNSConst p : ℝ≥0∞) := by
      have h1 : (1 : ℝ≥0∞) ≤ (planarGNSConst p : ℝ≥0∞) :=
        mod_cast one_le_planarGNSConst p
      have h2 : (planarEvenGNSPowConst k : ℝ≥0∞) ≤ (planarGNSConst p : ℝ≥0∞) :=
        mod_cast le_max_right 1 (planarEvenGNSPowConst k)
      have h3 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
      calc (planarEvenGNSPowConst k : ℝ≥0∞) ^ (1 / ((k + 1 : ℕ) : ℝ))
          ≤ (planarGNSConst p : ℝ≥0∞) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
            ENNReal.rpow_le_rpow h2 (by positivity)
        _ ≤ (planarGNSConst p : ℝ≥0∞) ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le h1 h3
        _ = (planarGNSConst p : ℝ≥0∞) := ENNReal.rpow_one _
    have hs_coe : (s : ℝ≥0∞) = ((2 * (k + 1) : ℕ) : ℝ≥0∞) := by simp [s]
    rw [hs_coe]
    exact hbase.trans (by gcongr)
  have hexp_u : (1 - α) + α * (1 / ((k + 1 : ℕ) : ℝ)) = 2 / (p : ℝ) := by
    have h2 : 2 * ((1 - α) * (2 : ℝ)⁻¹ + α * (s : ℝ)⁻¹) = 2 * (p : ℝ)⁻¹ := by rw [hrel]
    rw [hs_real] at h2
    have hkp : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hkp, hp_pos.ne'] at h2 ⊢
    linarith
  have hexp_du : α * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 - 2 / (p : ℝ) := by
    have hkp : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hkp]; ring
    rw [hsub]
    linarith [hexp_u]
  have hC_α : (planarGNSConst p : ℝ≥0∞) ^ α ≤ (planarGNSConst p : ℝ≥0∞) := by
    calc (planarGNSConst p : ℝ≥0∞) ^ α
        ≤ (planarGNSConst p : ℝ≥0∞) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (mod_cast one_le_planarGNSConst p) hα1
      _ = (planarGNSConst p : ℝ≥0∞) := ENNReal.rpow_one _
  calc eLpNorm u (p : ℝ≥0∞) volume
      ≤ eLpNorm u 2 volume ^ (1 - α) * eLpNorm u (s : ℝ≥0∞) volume ^ α := hinterp
    _ ≤ eLpNorm u 2 volume ^ (1 - α) *
          (((planarGNSConst p : ℝ≥0∞) *
            eLpNorm u 2 volume ^ (1 / ((k + 1 : ℕ) : ℝ)) *
            eLpNorm (fderiv ℝ u) 2 volume ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ α) := by gcongr
    _ = (planarGNSConst p : ℝ≥0∞) ^ α *
          (eLpNorm u 2 volume ^ (1 - α) *
            eLpNorm u 2 volume ^ (1 / ((k + 1 : ℕ) : ℝ) * α)) *
          eLpNorm (fderiv ℝ u) 2 volume ^ (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * α) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα0, ENNReal.mul_rpow_of_nonneg _ _ hα0,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          ring
    _ = (planarGNSConst p : ℝ≥0∞) ^ α *
          eLpNorm u 2 volume ^ (2 / (p : ℝ)) *
          eLpNorm (fderiv ℝ u) 2 volume ^ (1 - 2 / (p : ℝ)) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hα1) (by positivity),
            mul_comm (1 / ((k + 1 : ℕ) : ℝ)) α, hexp_u,
            mul_comm ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) α, hexp_du]
    _ ≤ (planarGNSConst p : ℝ≥0∞) *
          eLpNorm u 2 volume ^ (2 / (p : ℝ)) *
          eLpNorm (fderiv ℝ u) 2 volume ^ (1 - 2 / (p : ℝ)) := by gcongr

/-- `MemLp` consequence of `eLpNorm_le_planar_gns`: every $u \in C^1(\mathbb{R}^2; \mathbb{R})$
with $u \in L^2$ and $D u \in L^2$ belongs to $L^p(\mathbb{R}^2)$ for all $2 \le p < \infty$. -/
theorem memLp_of_memLp_two_fderiv_planar
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu2 : MemLp u 2 volume) (hdu2 : MemLp (fderiv ℝ u) 2 volume)
    {p : ℝ≥0} (hp : 2 ≤ p) :
    MemLp u (p : ℝ≥0∞) volume := by
  refine (eLpNorm_le_planar_gns hu hu2 hp).trans_lt ?_
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := mod_cast hp
  have hθ0 : 0 ≤ 2 / (p : ℝ) := by positivity
  have h1θ0 : 0 ≤ 1 - 2 / (p : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp_real)
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hθ0 hu2.eLpNorm_ne_top))
    (ENNReal.rpow_lt_top_of_nonneg h1θ0 hdu2.eLpNorm_ne_top)

end PlanarGNS

section PlanarMorreyL2W14

private lemma le_two_mul_rpow_of_forall_pos_r {X A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ r : ℝ, 0 < r → X ≤ A * r⁻¹ + B * r ^ (1 / 2 : ℝ)) :
    X ≤ 2 * A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · have hlim : Tendsto (fun k : ℕ ↦ B * (((k : ℝ) + 1)⁻¹) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hr : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ (1 / 2 : ℝ)) atTop
          (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0 |>.comp h0
      rw [Real.zero_rpow (by norm_num)] at hr
      simpa using tendsto_const_nhds.mul hr
    have hX0 : X ≤ 0 := ge_of_tendsto' hlim fun k ↦ by
      have hk1 : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      simpa using h (((k : ℝ) + 1)⁻¹) hk1
    rw [Real.zero_rpow (by norm_num), mul_zero, zero_mul]
    exact hX0
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hlim : Tendsto (fun k : ℕ ↦ A * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.mul h0
    have hX0 : X ≤ 0 := ge_of_tendsto' hlim fun k ↦ by
      have hk1 : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      simpa using h ((k : ℝ) + 1) hk1
    rw [Real.zero_rpow (by norm_num), mul_zero]
    exact hX0
  · let r : ℝ := (A / B) ^ (2 / 3 : ℝ)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hA_pos hB_pos) _
    have hr_inv : A * r⁻¹ = A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_neg_one, ← Real.rpow_mul (div_nonneg hA_pos.le hB_pos.le),
        show (2 / 3 : ℝ) * (-1 : ℝ) = -(2 / 3 : ℝ) by norm_num,
        Real.div_rpow hA_pos.le hB_pos.le, div_eq_mul_inv, ← Real.rpow_neg hB_pos.le, neg_neg,
        ← mul_assoc]
      congr 1
      have hA_pow : A * A ^ (-(2 / 3 : ℝ)) = A ^ (1 + -(2 / 3 : ℝ)) := by
        have h1 := (Real.rpow_add hA_pos 1 (-(2 / 3 : ℝ))).symm
        rwa [Real.rpow_one] at h1
      rw [hA_pow]
      norm_num
    have hr_half : B * r ^ (1 / 2 : ℝ) = A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_mul (div_nonneg hA_pos.le hB_pos.le),
        show (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 by norm_num,
        Real.div_rpow hA_pos.le hB_pos.le, div_eq_mul_inv, mul_left_comm]
      congr 1
      have hB_pow : B * (B ^ (1 / 3 : ℝ))⁻¹ = B ^ (1 + -(1 / 3 : ℝ)) := by
        rw [← Real.rpow_neg_one (B ^ (1 / 3 : ℝ)), ← Real.rpow_mul hB_pos.le,
          show (1 / 3 : ℝ) * (-1 : ℝ) = -(1 / 3 : ℝ) by norm_num]
        have h1 := (Real.rpow_add hB_pos 1 (-(1 / 3 : ℝ))).symm
        rwa [Real.rpow_one] at h1
      rw [hB_pow]
      norm_num
    calc X ≤ A * r⁻¹ + B * r ^ (1 / 2 : ℝ) := h r hr_pos
      _ = 2 * A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by rw [hr_inv, hr_half]; ring

/-- Explicit geometric constant for the planar $(L^2, W^{1,4}) \hookrightarrow L^\infty$ Morrey
interpolation inequality on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarMorreyL2W14Const : ℝ≥0 :=
  let ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  Real.toNNReal (2 * (ω ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ) *
    ((1 / (2 * ω)) * (3 * ω) ^ (3 / 4 : ℝ)) ^ (2 / 3 : ℝ))

/-- Definitional equality for `MeasureTheory.planarMorreyL2W14Const`. -/
theorem planarMorreyL2W14Const_def :
    planarMorreyL2W14Const =
      let ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Real.toNNReal (2 * (ω ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ) *
        ((1 / (2 * ω)) * (3 * ω) ^ (3 / 4 : ℝ)) ^ (2 / 3 : ℝ)) := rfl

theorem planarMorreyL2W14Const_pos : 0 < planarMorreyL2W14Const := by
  rw [planarMorreyL2W14Const_def]
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  exact Real.toNNReal_pos.mpr (by positivity)

/-- **Pointwise planar $(L^2, W^{1,4}) \to L^\infty$ Morrey bound**: for every complete real
Banach space $F$ and $u \in C^1(\mathbb{R}^2; F)$ with $u \in L^2(\mathbb{R}^2)$ and
$D u \in L^4(\mathbb{R}^2)$,
$\lVert u(x) \rVert \le \mathrm{planarMorreyL2W14Const}\,
  \lVert u \rVert_{L^2}^{1/3}\,\lVert D u \rVert_{L^4}^{2/3}$. -/
theorem norm_le_planar_l2_fderiv_four
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : EuclideanSpace ℝ (Fin 2) → F} (hu : ContDiff ℝ 1 u)
    (hu2 : MemLp u 2 volume) (hdu4 : MemLp (fderiv ℝ u) 4 volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖u x‖ ≤ (planarMorreyL2W14Const : ℝ) *
      (eLpNorm u 2 volume).toReal ^ (1 / 3 : ℝ) *
      (eLpNorm (fderiv ℝ u) 4 volume).toReal ^ (2 / 3 : ℝ) := by
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) with hω_def
  have hω_pos : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
  set C0 : ℝ := ω ^ (-(1 / 2 : ℝ))
  set C1 : ℝ := (1 / (2 * ω)) * (3 * ω) ^ (3 / 4 : ℝ)
  have hC0_pos : 0 < C0 := by positivity
  have hC1_pos : 0 < C1 := by positivity
  set N2 : ℝ := (eLpNorm u 2 volume).toReal
  set N4 : ℝ := (eLpNorm (fderiv ℝ u) 4 volume).toReal
  have hrad (r : ℝ) (hr : 0 < r) :
      ‖u x‖ ≤ (C0 * N2) * r⁻¹ + (C1 * N4) * r ^ (1 / 2 : ℝ) := by
    have hfinrank : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hball₀ : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr).ne'
    have hmeas_ball : volume (ball x r) = ENNReal.ofReal (r ^ 2 * ω) := by
      rw [Measure.addHaar_ball_of_pos volume x hr, hfinrank,
        ← ofReal_measureReal measure_ball_lt_top.ne, ← hω_def,
        ← ENNReal.ofReal_mul (sq_nonneg r)]
    have hmeas_real : volume.real (ball x r) = r ^ 2 * ω := by
      rw [measureReal_def, hmeas_ball, ENNReal.toReal_ofReal (by positivity)]
    have hp4 : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ≥0) < (4 : ℝ≥0) := by
      rw [hfinrank]; norm_num
    have hmorrey := TauCeti.enorm_sub_setAverage_le_of_starConvex_of_finrank_lt
      (μ := volume) (p := (4 : ℝ≥0)) isOpen_ball hu.contDiffOn
      ((convex_ball x r).starConvex (mem_ball_self hr))
      ball_subset_closedBall subset_rfl hball₀ hp4
    have hfactor1 : ENNReal.ofReal (r ^ finrank ℝ (EuclideanSpace ℝ (Fin 2)) /
        (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) / volume (ball x r) =
        ENNReal.ofReal (1 / (2 * ω)) := by
      rw [hfinrank, Nat.cast_ofNat, hmeas_ball,
        ← ENNReal.ofReal_div_of_pos (mul_pos (sq_pos_of_pos hr) hω_pos)]
      congr 1
      field_simp [hr.ne', hω_pos.ne']
    have hfactor2 :
        ((finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) * ω * ((4 : ℝ≥0) - 1) /
          ((4 : ℝ≥0) - finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ^ (1 - 1 / ((4 : ℝ≥0) : ℝ)) *
          r ^ (1 - (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / ((4 : ℝ≥0) : ℝ)) =
        (3 * ω) ^ (3 / 4 : ℝ) * r ^ (1 / 2 : ℝ) := by
      rw [hfinrank, Nat.cast_ofNat, NNReal.coe_ofNat]
      congr 1
      · congr 1 <;> ring
      · congr 1; norm_num
    have hdev_enn : ‖u x - ⨍ y in ball x r, u y‖ₑ ≤
        ENNReal.ofReal (C1 * r ^ (1 / 2 : ℝ)) * eLpNorm (fderiv ℝ u) 4 volume := by
      calc ‖u x - ⨍ y in ball x r, u y‖ₑ
          ≤ ENNReal.ofReal (1 / (2 * ω)) *
              ENNReal.ofReal ((3 * ω) ^ (3 / 4 : ℝ) * r ^ (1 / 2 : ℝ)) *
              eLpNorm (fderiv ℝ u) 4 (volume.restrict (ball x r)) := by
            simpa only [hfactor1, ← hω_def, hfactor2, ENNReal.coe_ofNat] using hmorrey
        _ ≤ ENNReal.ofReal (1 / (2 * ω)) *
              ENNReal.ofReal ((3 * ω) ^ (3 / 4 : ℝ) * r ^ (1 / 2 : ℝ)) *
              eLpNorm (fderiv ℝ u) 4 volume := by
            gcongr; exact Measure.restrict_le_self
        _ = ENNReal.ofReal (C1 * r ^ (1 / 2 : ℝ)) * eLpNorm (fderiv ℝ u) 4 volume := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            dsimp [C1]
            ring_nf
    have hdev : ‖u x - ⨍ y in ball x r, u y‖ ≤ (C1 * N4) * r ^ (1 / 2 : ℝ) := by
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdu4.eLpNorm_ne_top) hdev_enn
      rw [toReal_eNorm, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at htr
      linarith
    have havg : ‖⨍ y in ball x r, u y‖ ≤ (C0 * N2) * r⁻¹ := by
      have hu_ball : AEStronglyMeasurable u (volume.restrict (ball x r)) :=
        hu2.aestronglyMeasurable.restrict
      have hfin2 : eLpNorm u 2 (volume.restrict (ball x r)) ≠ ⊤ :=
        ((eLpNorm_mono_measure u Measure.restrict_le_self).trans_lt hu2.eLpNorm_lt_top).ne
      have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu_ball
      rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, ENNReal.toReal_ofNat,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hhold
      have hint_le : ∫ y in ball x r, ‖u y‖ ≤ N2 * (r ^ 2 * ω) ^ (1 / 2 : ℝ) := by
        calc ∫ y in ball x r, ‖u y‖
            = (eLpNorm u 1 (volume.restrict (ball x r))).toReal := by
              rw [integral_norm_eq_lintegral_eNorm hu_ball, eLpNorm_one_eq_lintegral_eNorm hu_ball]
          _ ≤ (eLpNorm u 2 (volume.restrict (ball x r)) *
                volume (ball x r) ^ (1 / 2 : ℝ)).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top hfin2
                (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)) hhold
          _ = (eLpNorm u 2 (volume.restrict (ball x r))).toReal *
                (r ^ 2 * ω) ^ (1 / 2 : ℝ) := by
              rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def, hmeas_real]
          _ ≤ N2 * (r ^ 2 * ω) ^ (1 / 2 : ℝ) := by
              gcongr
              exact ENNReal.toReal_mono hu2.eLpNorm_ne_top
                (eLpNorm_mono_measure u Measure.restrict_le_self)
      have hpow_simp : (r ^ 2 * ω)⁻¹ * (r ^ 2 * ω) ^ (1 / 2 : ℝ) = C0 * r⁻¹ := by
        rw [Real.mul_rpow (sq_nonneg r) hω_pos.le,
          show (r ^ 2) ^ (1 / 2 : ℝ) = r by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_num,
          mul_inv]
        have hω_half : ω⁻¹ * ω ^ (1 / 2 : ℝ) = C0 := by
          rw [← Real.rpow_neg_one ω, ← Real.rpow_add hω_pos]
          dsimp [C0]
          norm_num
        have hr_sq : (r ^ 2)⁻¹ * r = r⁻¹ := by field_simp [hr.ne']
        calc (r ^ 2)⁻¹ * ω⁻¹ * (r * ω ^ (1 / 2 : ℝ))
            = ((r ^ 2)⁻¹ * r) * (ω⁻¹ * ω ^ (1 / 2 : ℝ)) := by ring
          _ = r⁻¹ * C0 := by rw [hr_sq, hω_half]
          _ = C0 * r⁻¹ := mul_comm _ _
      calc ‖⨍ y in ball x r, u y‖
          = (volume.real (ball x r))⁻¹ * ‖∫ y in ball x r, u y‖ := by
            rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
        _ ≤ (r ^ 2 * ω)⁻¹ * ∫ y in ball x r, ‖u y‖ := by
            rw [hmeas_real]
            exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ ≤ (r ^ 2 * ω)⁻¹ * (N2 * (r ^ 2 * ω) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (C0 * N2) * r⁻¹ := by
            calc (r ^ 2 * ω)⁻¹ * (N2 * (r ^ 2 * ω) ^ (1 / 2 : ℝ))
                = N2 * ((r ^ 2 * ω)⁻¹ * (r ^ 2 * ω) ^ (1 / 2 : ℝ)) := by ring
              _ = N2 * (C0 * r⁻¹) := by rw [hpow_simp]
              _ = (C0 * N2) * r⁻¹ := by ring
    calc ‖u x‖
        = ‖(⨍ y in ball x r, u y) + (u x - ⨍ y in ball x r, u y)‖ := by abel_nf
      _ ≤ ‖⨍ y in ball x r, u y‖ + ‖u x - ⨍ y in ball x r, u y‖ := norm_add_le _ _
      _ ≤ (C0 * N2) * r⁻¹ + (C1 * N4) * r ^ (1 / 2 : ℝ) := add_le_add havg hdev
  have hopt := le_two_mul_rpow_of_forall_pos_r
    (mul_nonneg hC0_pos.le ENNReal.toReal_nonneg)
    (mul_nonneg hC1_pos.le ENNReal.toReal_nonneg) hrad
  have hcoe : (planarMorreyL2W14Const : ℝ) =
      2 * C0 ^ (1 / 3 : ℝ) * C1 ^ (2 / 3 : ℝ) := by
    rw [planarMorreyL2W14Const_def, Real.coe_toNNReal _ (by positivity)]
  calc ‖u x‖
      ≤ 2 * (C0 * N2) ^ (1 / 3 : ℝ) * (C1 * N4) ^ (2 / 3 : ℝ) := hopt
    _ = (2 * C0 ^ (1 / 3 : ℝ) * C1 ^ (2 / 3 : ℝ)) *
          N2 ^ (1 / 3 : ℝ) * N4 ^ (2 / 3 : ℝ) := by
        rw [Real.mul_rpow hC0_pos.le ENNReal.toReal_nonneg,
          Real.mul_rpow hC1_pos.le ENNReal.toReal_nonneg]
        ring
    _ = (planarMorreyL2W14Const : ℝ) * N2 ^ (1 / 3 : ℝ) * N4 ^ (2 / 3 : ℝ) := by
        rw [hcoe]

/-- **`eLpNorm ⊤` form of the planar $(L^2, W^{1,4}) \hookrightarrow L^\infty$ Morrey bound**. -/
theorem eLpNorm_top_le_planar_l2_fderiv_four
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : EuclideanSpace ℝ (Fin 2) → F} (hu : ContDiff ℝ 1 u)
    (hu2 : MemLp u 2 volume) (hdu4 : MemLp (fderiv ℝ u) 4 volume) :
    eLpNorm u ⊤ volume ≤
      (planarMorreyL2W14Const : ℝ≥0∞) *
        eLpNorm u 2 volume ^ (1 / 3 : ℝ) *
        eLpNorm (fderiv ℝ u) 4 volume ^ (2 / 3 : ℝ) := by
  rw [eLpNorm_exponent_top hu.continuous.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
  have hpt := norm_le_planar_l2_fderiv_four hu hu2 hdu4 x
  have h1 : ‖u x‖ₑ ≤ ENNReal.ofReal ((planarMorreyL2W14Const : ℝ) *
      (eLpNorm u 2 volume).toReal ^ (1 / 3 : ℝ) *
      (eLpNorm (fderiv ℝ u) 4 volume).toReal ^ (2 / 3 : ℝ)) := by
    rw [← ofReal_norm (u x)]
    exact ENNReal.ofReal_le_ofReal hpt
  refine h1.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal hu2.eLpNorm_ne_top,
    ENNReal.ofReal_toReal hdu4.eLpNorm_ne_top]

/-- `MemLp ⊤` consequence of `eLpNorm_top_le_planar_l2_fderiv_four`. -/
theorem memLp_top_of_planar_l2_fderiv_four
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : EuclideanSpace ℝ (Fin 2) → F} (hu : ContDiff ℝ 1 u)
    (hu2 : MemLp u 2 volume) (hdu4 : MemLp (fderiv ℝ u) 4 volume) :
    MemLp u ⊤ volume :=
  memLp_top_of_bound hu.continuous.aestronglyMeasurable
    ((planarMorreyL2W14Const : ℝ) * (eLpNorm u 2 volume).toReal ^ (1 / 3 : ℝ) *
      (eLpNorm (fderiv ℝ u) 4 volume).toReal ^ (2 / 3 : ℝ))
    (Eventually.of_forall (norm_le_planar_l2_fderiv_four hu hu2 hdu4))

/-- **Non-vacuity witness on $\mathbb{R}^2$**: a smooth radial bump function satisfies the
hypotheses of both `eLpNorm_le_planar_gns` and `eLpNorm_top_le_planar_l2_fderiv_four` with
strictly positive $L^2$ norm. -/
theorem exists_planar_gns_witness :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 2 u ∧ MemLp u 2 volume ∧ MemLp (fderiv ℝ u) 2 volume ∧
      MemLp (fderiv ℝ u) 4 volume ∧ 0 < eLpNorm u 2 volume := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := b
  have hu : ContDiff ℝ 2 u := b.contDiff
  have hcs : HasCompactSupport u := b.hasCompactSupport
  have hu2 : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport hcs
  have hdu2 : MemLp (fderiv ℝ u) 2 volume :=
    (hu.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hcs.fderiv ℝ)
  have hdu4 : MemLp (fderiv ℝ u) 4 volume :=
    (hu.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hcs.fderiv ℝ)
  have hpos : 0 < eLpNorm u 2 volume := by
    rw [pos_iff_ne_zero]
    intro h0
    have hae := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp h0
    have heq0 : u = 0 := hu.continuous.ae_eq_iff_eq volume continuous_const |>.mp hae
    have h1 : u 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
    have h00 : u 0 = 0 := congrFun heq0 0
    linarith
  exact ⟨u, hu, hu2, hdu2, hdu4, hpos⟩

end PlanarMorreyL2W14

end MeasureTheory

end
