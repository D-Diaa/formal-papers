module

public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundState.Defs
public import PaperLib.Analysis.Sobolev.CoordRegularity

import PaperLib.Analysis.Sobolev.WholeSpaceSobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Esteban--Lions Directional Virial Identity and Local Elliptic Bound

Establishes `exists_c1h2_zeroSet_pos_and_laplacian_bound`: positive zero-set measure and local
Laplacian bound for $C^1 \cap H^2$ whole-space weak NLS solutions under monotone potentials.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric PaperLib.Sobolev Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Potential virial integration by parts and nonlinearity vanishing -/

section VirialTerms

private lemma exists_essBound_of_memLp_top {N : ℕ} {V : ℝ^[N] → ℝ} (hV : MemLp V ⊤ volume) :
    ∃ M_V : ℝ, 0 ≤ M_V ∧ ∀ᵐ x : ℝ^[N], |V x| ≤ M_V := by
  refine ⟨(eLpNorm V ⊤ volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := V) (μ := volume)] with x hx
  rw [← ENNReal.ofReal_le_iff_le_toReal hV.eLpNorm_lt_top.ne,
    eLpNorm_exponent_top hV.aestronglyMeasurable]
  simpa only [Real.eNorm_eq_ofReal_abs] using hx

private lemma integral_mul_le_sqrt_sq {N : ℕ} {f g : ℝ^[N] → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x : ℝ^[N], f x * g x ≤ √(∫ x : ℝ^[N], f x ^ 2) * √(∫ x : ℝ^[N], g x ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (Eventually.of_forall hf0) (Eventually.of_forall hg0) (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

private lemma potential_virial_test {N : ℕ} {ν : ℝ^[N]} {V d_V : ℝ^[N] → ℝ}
    (hwd : HasWeakLineDerivOn volume ⊤Ω[N] V d_V ν) (φ : 𝓓(⊤Ω[N], ℝ)) :
    (∫ x : ℝ^[N], (-V x) * (φ : ℝ^[N] → ℝ) x * ⟪∇ (φ : ℝ^[N] → ℝ) x, ν⟫_ℝ) =
      (1 / 2 : ℝ) * ∫ x : ℝ^[N], d_V x * (φ : ℝ^[N] → ℝ) x ^ 2 := by
  let φsq : 𝓓(⊤Ω[N], ℝ) :=
    ⟨fun x ↦ (φ : ℝ^[N] → ℝ) x ^ 2, φ.contDiff.pow 2,
      φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num), subset_univ _⟩
  have h1 := hwd.integral_lineDeriv_smul_eq_neg_integral_smul φsq
  have hd : ∀ x : ℝ^[N], lineDeriv ℝ (φsq : ℝ^[N] → ℝ) x ν =
      2 * (φ : ℝ^[N] → ℝ) x * ⟪∇ (φ : ℝ^[N] → ℝ) x, ν⟫_ℝ := fun x ↦ by
    have hfd : HasFDerivAt (φ : ℝ^[N] → ℝ) (fderiv ℝ (φ : ℝ^[N] → ℝ) x) x :=
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hsq := hfd.pow 2
    change lineDeriv ℝ (fun y : ℝ^[N] ↦ (φ : ℝ^[N] → ℝ) y ^ 2) x ν = _
    rw [hsq.differentiableAt.lineDeriv_eq_fderiv, hsq.fderiv]
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, inner_gradient_left]
    ring
  have hlhs : (∫ x : ℝ^[N], lineDeriv ℝ (φsq : ℝ^[N] → ℝ) x ν • V x) =
      -2 * ∫ x : ℝ^[N], (-V x) * (φ : ℝ^[N] → ℝ) x * ⟪∇ (φ : ℝ^[N] → ℝ) x, ν⟫_ℝ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [hd x, smul_eq_mul]; ring
  have hrhs : (∫ x : ℝ^[N], (φsq : ℝ^[N] → ℝ) x • d_V x) =
      ∫ x : ℝ^[N], d_V x * (φ : ℝ^[N] → ℝ) x ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [φsq]; simp [mul_comm])
  rw [hlhs, hrhs] at h1
  linarith

private lemma potential_virial_lhs_diff_bound {N : ℕ} (ν : ℝ^[N]) {V : ℝ^[N] → ℝ}
    (hV : MemLp V ⊤ volume) {M_V : ℝ} (hMV_nn : 0 ≤ M_V) (hMV : ∀ᵐ x : ℝ^[N], |V x| ≤ M_V)
    (w u : H¹(⊤Ω[N])) :
    |(∫ x : ℝ^[N], (-V x) * W1p.value w x * ⟪W1p.gradient w x, ν⟫_ℝ) -
        (∫ x : ℝ^[N], (-V x) * W1p.value u x * ⟪W1p.gradient u x, ν⟫_ℝ)| ≤
      M_V * ‖ν‖ * (‖w - u‖ * ‖w‖ + ‖u‖ * ‖w - u‖) := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  have hae_top : ae ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])) = ae volume := by
    rw [htop_eq]
  have hint_f : ∀ z : H¹(⊤Ω[N]), Integrable
      (fun x : ℝ^[N] ↦ (-V x) * W1p.value z x * ⟪W1p.gradient z x, ν⟫_ℝ) volume := fun z ↦ by
    have hz1 : MemLp (W1p.value z : ℝ^[N] → ℝ) 2 volume := by
      simpa only [htop_eq] using Lp.memLp (W1p.value z)
    have hz2 : MemLp (fun x ↦ ⟪W1p.gradient z x, ν⟫_ℝ) 2 volume := by
      simpa only [htop_eq] using (Lp.memLp (W1p.gradient z)).inner_const ν
    refine ((hz1.integrable_mul hz2).norm.const_mul M_V).mono'
      ((hV.aestronglyMeasurable.neg.mul hz1.aestronglyMeasurable).mul hz2.aestronglyMeasurable) ?_
    filter_upwards [hMV] with x hVx
    rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_neg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hVx (abs_nonneg _)
  rw [← integral_sub (hint_f w) (hint_f u)]
  have hv_sub : (W1p.value (w - u) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value w x - W1p.value u x := by
    rw [← hae_top, W1p.value_sub]
    exact Lp.coeFn_sub (W1p.value w) (W1p.value u)
  have hg_sub : (W1p.gradient (w - u) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ W1p.gradient w x - W1p.gradient u x := by
    rw [← hae_top, W1p.gradient_sub]
    exact Lp.coeFn_sub (W1p.gradient w) (W1p.gradient u)
  have hdiff_v : MemLp (fun x ↦ ‖W1p.value (w - u) x‖) 2 volume := by
    simpa only [htop_eq] using (Lp.memLp (W1p.value (w - u))).norm
  have hw_g : MemLp (fun x ↦ ‖W1p.gradient w x‖) 2 volume := by
    simpa only [htop_eq] using (Lp.memLp (W1p.gradient w)).norm
  have hu_v : MemLp (fun x ↦ ‖W1p.value u x‖) 2 volume := by
    simpa only [htop_eq] using (Lp.memLp (W1p.value u)).norm
  have hdiff_g : MemLp (fun x ↦ ‖W1p.gradient (w - u) x‖) 2 volume := by
    simpa only [htop_eq] using (Lp.memLp (W1p.gradient (w - u))).norm
  have hi1 : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value (w - u) x‖ * ‖W1p.gradient w x‖) volume :=
    hdiff_v.integrable_mul hw_g
  have hi2 : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value u x‖ * ‖W1p.gradient (w - u) x‖) volume :=
    hu_v.integrable_mul hdiff_g
  have hmaj : Integrable (fun x : ℝ^[N] ↦ M_V * ‖ν‖ *
      (‖W1p.value (w - u) x‖ * ‖W1p.gradient w x‖ +
        ‖W1p.value u x‖ * ‖W1p.gradient (w - u) x‖)) volume :=
    (hi1.add hi2).const_mul _
  calc |∫ x : ℝ^[N], ((-V x) * W1p.value w x * ⟪W1p.gradient w x, ν⟫_ℝ -
        (-V x) * W1p.value u x * ⟪W1p.gradient u x, ν⟫_ℝ)|
      ≤ ∫ x : ℝ^[N], |(-V x) * W1p.value w x * ⟪W1p.gradient w x, ν⟫_ℝ -
        (-V x) * W1p.value u x * ⟪W1p.gradient u x, ν⟫_ℝ| := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ^[N], M_V * ‖ν‖ * (‖W1p.value (w - u) x‖ * ‖W1p.gradient w x‖ +
          ‖W1p.value u x‖ * ‖W1p.gradient (w - u) x‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hmaj ?_
        filter_upwards [hMV, hv_sub, hg_sub] with x hVx hxv hxg
        have halg : (-V x) * W1p.value w x * ⟪W1p.gradient w x, ν⟫_ℝ -
            (-V x) * W1p.value u x * ⟪W1p.gradient u x, ν⟫_ℝ =
            (-V x) * (W1p.value (w - u) x * ⟪W1p.gradient w x, ν⟫_ℝ +
              W1p.value u x * ⟪W1p.gradient (w - u) x, ν⟫_ℝ) := by
          rw [hxv, hxg, inner_sub_left]; ring
        rw [halg, abs_mul, abs_neg]
        have h1 : |W1p.value (w - u) x * ⟪W1p.gradient w x, ν⟫_ℝ| ≤
            ‖W1p.value (w - u) x‖ * (‖W1p.gradient w x‖ * ‖ν‖) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        have h2 : |W1p.value u x * ⟪W1p.gradient (w - u) x, ν⟫_ℝ| ≤
            ‖W1p.value u x‖ * (‖W1p.gradient (w - u) x‖ * ‖ν‖) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        have h3 : |W1p.value (w - u) x * ⟪W1p.gradient w x, ν⟫_ℝ +
            W1p.value u x * ⟪W1p.gradient (w - u) x, ν⟫_ℝ| ≤
            ‖ν‖ * (‖W1p.value (w - u) x‖ * ‖W1p.gradient w x‖ +
              ‖W1p.value u x‖ * ‖W1p.gradient (w - u) x‖) := by
          calc _ ≤ _ + _ := abs_add_le _ _
            _ ≤ _ + _ := add_le_add h1 h2
            _ = _ := by ring
        calc |V x| * |W1p.value (w - u) x * ⟪W1p.gradient w x, ν⟫_ℝ +
              W1p.value u x * ⟪W1p.gradient (w - u) x, ν⟫_ℝ|
            ≤ M_V * (‖ν‖ * (‖W1p.value (w - u) x‖ * ‖W1p.gradient w x‖ +
                ‖W1p.value u x‖ * ‖W1p.gradient (w - u) x‖)) :=
              mul_le_mul hVx h3 (abs_nonneg _) hMV_nn
          _ = _ := by ring
    _ = M_V * ‖ν‖ * ((∫ x : ℝ^[N], ‖W1p.value (w - u) x‖ * ‖W1p.gradient w x‖) +
          (∫ x : ℝ^[N], ‖W1p.value u x‖ * ‖W1p.gradient (w - u) x‖)) := by
        rw [integral_const_mul, integral_add hi1 hi2]
    _ ≤ M_V * ‖ν‖ * (‖W1p.value (w - u)‖ * ‖W1p.gradient w‖ +
          ‖W1p.value u‖ * ‖W1p.gradient (w - u)‖) := by
        gcongr
        · simpa only [sqrt_integral_value_norm_sq, sqrt_integral_gradient_norm_sq] using
            integral_mul_le_sqrt_sq hdiff_v hw_g (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
        · simpa only [sqrt_integral_value_norm_sq, sqrt_integral_gradient_norm_sq] using
            integral_mul_le_sqrt_sq hu_v hdiff_g (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    _ ≤ M_V * ‖ν‖ * (‖w - u‖ * ‖w‖ + ‖u‖ * ‖w - u‖) := by
        gcongr
        · exact W1p.norm_value_le _
        · exact W1p.norm_gradient_le _
        · exact W1p.norm_value_le _
        · exact W1p.norm_gradient_le _

private lemma holderTriple_two_mul_conj {ℓ : ℝ≥0∞} (hℓ1 : (1 : ℝ≥0∞) ≤ ℓ) :
    ENNReal.HolderTriple ℓ (ENNReal.conjExponent ℓ) 1 ∧
      ENNReal.HolderTriple (2 * ENNReal.conjExponent ℓ) (2 * ENNReal.conjExponent ℓ)
        (ENNReal.conjExponent ℓ) := by
  have hhc : ℓ.HolderConjugate (ENNReal.conjExponent ℓ) :=
    ENNReal.HolderConjugate.conjExponent hℓ1
  refine ⟨⟨by rw [inv_one]; exact hhc.inv_add_inv_eq_one⟩, ⟨?_⟩⟩
  rcases eq_or_ne (ENNReal.conjExponent ℓ) ⊤ with htop | hnt
  · simp [htop]
  · rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]

private lemma eLpNorm_dV_mul_prod_le {N : ℕ} {ℓ : ℝ≥0∞} {d_V : ℝ^[N] → ℝ}
    (hℓ1 : (1 : ℝ≥0∞) ≤ ℓ) (hdV : MemLp d_V ℓ volume)
    {C : ℝ≥0} (hC : ∀ v : H¹(⊤Ω[N]),
      eLpNorm (W1p.value v : ℝ^[N] → ℝ) (2 * ENNReal.conjExponent ℓ) volume ≤ (C : ℝ≥0∞) * ‖v‖ₑ)
    (a b : H¹(⊤Ω[N])) :
    eLpNorm (fun x : ℝ^[N] ↦ d_V x * (W1p.value a x * W1p.value b x)) 1 volume ≤
      eLpNorm d_V ℓ volume * (((C : ℝ≥0∞) * ‖a‖ₑ) * ((C : ℝ≥0∞) * ‖b‖ₑ)) := by
  obtain ⟨ht1, ht2⟩ := holderTriple_two_mul_conj hℓ1
  have ha_mem : MemLp (W1p.value a : ℝ^[N] → ℝ) (2 * ENNReal.conjExponent ℓ) volume :=
    (hC a).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)
  have hb_mem : MemLp (W1p.value b : ℝ^[N] → ℝ) (2 * ENNReal.conjExponent ℓ) volume :=
    (hC b).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)
  have hprod_le : eLpNorm (fun x : ℝ^[N] ↦ W1p.value a x * W1p.value b x)
        (ENNReal.conjExponent ℓ) volume ≤
      eLpNorm (W1p.value a : ℝ^[N] → ℝ) (2 * ENNReal.conjExponent ℓ) volume *
      eLpNorm (W1p.value b : ℝ^[N] → ℝ) (2 * ENNReal.conjExponent ℓ) volume := by
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2 * ENNReal.conjExponent ℓ)
        (q := 2 * ENNReal.conjExponent ℓ) (r := ENNReal.conjExponent ℓ) (· * ·) 1
        continuous_mul ha_mem.aestronglyMeasurable hb_mem.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by simp) (hpqr := ht2)
  have hprod_mem : MemLp (fun x : ℝ^[N] ↦ W1p.value a x * W1p.value b x)
      (ENNReal.conjExponent ℓ) volume :=
    hprod_le.trans_lt (ENNReal.mul_lt_top ha_mem hb_mem)
  have h1 : eLpNorm (fun x : ℝ^[N] ↦ d_V x * (W1p.value a x * W1p.value b x)) 1 volume ≤
      eLpNorm d_V ℓ volume *
      eLpNorm (fun x : ℝ^[N] ↦ W1p.value a x * W1p.value b x) (ENNReal.conjExponent ℓ) volume := by
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm (p := ℓ) (q := ENNReal.conjExponent ℓ) (r := 1) (· * ·) 1
        continuous_mul hdV.aestronglyMeasurable hprod_mem.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by simp) (hpqr := ht1)
  have h2 : eLpNorm (W1p.value a : ℝ^[N] → ℝ) (2 * ENNReal.conjExponent ℓ) volume *
      eLpNorm (W1p.value b : ℝ^[N] → ℝ) (2 * ENNReal.conjExponent ℓ) volume ≤
      ((C : ℝ≥0∞) * ‖a‖ₑ) * ((C : ℝ≥0∞) * ‖b‖ₑ) :=
    mul_le_mul' (hC a) (hC b)
  exact h1.trans (mul_le_mul_right (hprod_le.trans h2) _)

private lemma integrable_dV_mul_sq {N : ℕ} {ℓ : ℝ≥0∞} {d_V : ℝ^[N] → ℝ}
    (hℓ1 : (1 : ℝ≥0∞) ≤ ℓ) (hdV : MemLp d_V ℓ volume)
    {C : ℝ≥0} (hC : ∀ v : H¹(⊤Ω[N]),
      eLpNorm (W1p.value v : ℝ^[N] → ℝ) (2 * ENNReal.conjExponent ℓ) volume ≤ (C : ℝ≥0∞) * ‖v‖ₑ)
    (v : H¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ d_V x * W1p.value v x ^ 2) volume := by
  have he := eLpNorm_dV_mul_prod_le hℓ1 hdV hC v v
  have hfin : eLpNorm d_V ℓ volume * (((C : ℝ≥0∞) * ‖v‖ₑ) * ((C : ℝ≥0∞) * ‖v‖ₑ)) < ⊤ :=
    ENNReal.mul_lt_top hdV
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)
        (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top))
  have hint : Integrable (fun x : ℝ^[N] ↦ d_V x * (W1p.value v x * W1p.value v x)) volume :=
    memLp_one_iff_integrable.mp (he.trans_lt hfin)
  exact hint.congr (Eventually.of_forall fun _ ↦ by simp [sq])

private lemma abs_integral_le_toReal_of_eLpNorm_one_le {N : ℕ} {f : ℝ^[N] → ℝ} {B : ℝ≥0∞}
    (hB : B ≠ ⊤) (hle : eLpNorm f 1 volume ≤ B) :
    |∫ x : ℝ^[N], f x| ≤ B.toReal := by
  have hint : Integrable f volume :=
    memLp_one_iff_integrable.mp (hle.trans_lt (lt_top_iff_ne_top.mpr hB))
  have h2 : ENNReal.ofReal (∫ x : ℝ^[N], |f x|) = eLpNorm f 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hint.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [Real.eNorm_eq_ofReal_abs]
  rw [← h2] at hle
  have h3 := ENNReal.toReal_mono hB hle
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] at h3
  exact abs_integral_le_integral_abs.trans h3

private lemma potential_virial_rhs_diff_bound {N : ℕ} {ℓ : ℝ≥0∞} {d_V : ℝ^[N] → ℝ}
    (hℓ1 : (1 : ℝ≥0∞) ≤ ℓ) (hdV : MemLp d_V ℓ volume)
    {C : ℝ≥0} (hC : ∀ v : H¹(⊤Ω[N]),
      eLpNorm (W1p.value v : ℝ^[N] → ℝ) (2 * ENNReal.conjExponent ℓ) volume ≤ (C : ℝ≥0∞) * ‖v‖ₑ)
    (w u : H¹(⊤Ω[N])) :
    |(∫ x : ℝ^[N], d_V x * W1p.value w x ^ 2) - (∫ x : ℝ^[N], d_V x * W1p.value u x ^ 2)| ≤
      (eLpNorm d_V ℓ volume).toReal * (C : ℝ) ^ 2 * ‖w - u‖ * ‖w + u‖ := by
  have hae_top : ae ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])) = ae volume := by
    simp [Opens.coe_top]
  rw [← integral_sub (integrable_dV_mul_sq hℓ1 hdV hC w) (integrable_dV_mul_sq hℓ1 hdV hC u)]
  have hv_sub : (W1p.value (w - u) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value w x - W1p.value u x := by
    rw [← hae_top, W1p.value_sub]; exact Lp.coeFn_sub (W1p.value w) (W1p.value u)
  have hv_add : (W1p.value (w + u) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value w x + W1p.value u x := by
    rw [← hae_top, W1p.value_add]; exact Lp.coeFn_add (W1p.value w) (W1p.value u)
  have hdiff_ae :
      (fun x : ℝ^[N] ↦ d_V x * W1p.value w x ^ 2 - d_V x * W1p.value u x ^ 2) =ᵐ[volume]
      fun x ↦ d_V x * (W1p.value (w - u) x * W1p.value (w + u) x) := by
    filter_upwards [hv_sub, hv_add] with x hxs hxa
    rw [hxs, hxa, ← mul_sub, sq_sub_sq, mul_comm (W1p.value w x + W1p.value u x)]
  rw [integral_congr_ae hdiff_ae]
  have hfin_rhs : eLpNorm d_V ℓ volume *
      (((C : ℝ≥0∞) * ‖w - u‖ₑ) * ((C : ℝ≥0∞) * ‖w + u‖ₑ)) ≠ ⊤ :=
    ENNReal.mul_ne_top hdV.eLpNorm_lt_top.ne
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top))
  have hbd := abs_integral_le_toReal_of_eLpNorm_one_le hfin_rhs
    (eLpNorm_dV_mul_prod_le hℓ1 hdV hC (w - u) (w + u))
  have htoReal : ∀ (a b c : ℝ≥0∞),
      (a * (((C : ℝ≥0∞) * b) * ((C : ℝ≥0∞) * c))).toReal =
        a.toReal * (C : ℝ) ^ 2 * b.toReal * c.toReal := fun a b c ↦ by
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]; ring
  refine hbd.trans_eq ?_
  rw [htoReal, toReal_eNorm, toReal_eNorm]

private lemma potential_virial_ibp {N : ℕ} (hN : 1 ≤ N) {ν : ℝ^[N]} {ℓ : ℝ≥0∞}
    {V d_V : ℝ^[N] → ℝ}
    (hℓ : max (1 : ℝ≥0∞) (ENNReal.ofReal ((N : ℝ) / 2)) ≤ ℓ) (hℓ2 : N = 2 → ℓ ≠ 1)
    (hV : MemLp V ⊤ volume) (hdV : MemLp d_V ℓ volume)
    (hwd : HasWeakLineDerivOn volume ⊤Ω[N] V d_V ν) (u : H¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ d_V x * W1p.value u x ^ 2) volume ∧
      (∫ x : ℝ^[N], (-V x) * W1p.value u x * ⟪W1p.gradient u x, ν⟫_ℝ) =
        (1 / 2 : ℝ) * ∫ x : ℝ^[N], d_V x * W1p.value u x ^ 2 := by
  have hℓ1 : (1 : ℝ≥0∞) ≤ ℓ := (le_max_left _ _).trans hℓ
  obtain ⟨C, hC⟩ := eLpNorm_value_le_of_dual_exp hN hℓ hℓ2
  refine ⟨integrable_dV_mul_sq hℓ1 hdV hC u, ?_⟩
  obtain ⟨M_V, hMV_nn, hMV⟩ := exists_essBound_of_memLp_top hV
  obtain ⟨useq, huseq_mem, huseq_lim⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (E := ℝ^[N]) (p := 2) ENNReal.ofNat_ne_top u)
  choose φ hφ using huseq_mem
  have hlim : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (φ k)) atTop (𝓝 u) :=
    huseq_lim.congr fun k ↦ (hφ k).symm
  have hdiff_lim : Tendsto (fun k ↦ ‖W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (φ k) - u‖)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hlim.sub_const u).norm
  have hlhs_tendsto : Tendsto (fun k : ℕ ↦
      ∫ x : ℝ^[N], (-V x) * (φ k : ℝ^[N] → ℝ) x * ⟪∇ (φ k : ℝ^[N] → ℝ) x, ν⟫_ℝ)
      atTop (𝓝 (∫ x : ℝ^[N], (-V x) * W1p.value u x * ⟪W1p.gradient u x, ν⟫_ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hbd_lim : Tendsto (fun k : ℕ ↦
        M_V * ‖ν‖ * (‖W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (φ k) - u‖ *
          ‖W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (φ k)‖ +
          ‖u‖ * ‖W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (φ k) - u‖)) atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero, add_zero] using
        tendsto_const_nhds.mul ((hdiff_lim.mul hlim.norm).add (tendsto_const_nhds.mul hdiff_lim))
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hbd_lim) ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨wk, hwk⟩ : ∃ wk : H¹(⊤Ω[N]), wk = W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (φ k) := ⟨_, rfl⟩
    have hrew : (∫ x : ℝ^[N], (-V x) * (φ k : ℝ^[N] → ℝ) x * ⟪∇ (φ k : ℝ^[N] → ℝ) x, ν⟫_ℝ) =
        ∫ x : ℝ^[N], (-V x) * W1p.value wk x * ⟪W1p.gradient wk x, ν⟫_ℝ := by
      rw [hwk]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ k),
        W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ k)] with x hx1 hx2
      rw [hx1, hx2]
    rw [Real.dist_eq, hrew]
    have hle := potential_virial_lhs_diff_bound ν hV hMV_nn hMV wk u
    have hk' := hK k hk
    rw [← hwk, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk'
    exact hle.trans_lt hk'
  have hrhs_tendsto : Tendsto (fun k : ℕ ↦
      (1 / 2 : ℝ) * ∫ x : ℝ^[N], d_V x * (φ k : ℝ^[N] → ℝ) x ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ∫ x : ℝ^[N], d_V x * W1p.value u x ^ 2)) := by
    refine tendsto_const_nhds.mul ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hD0_nn : 0 ≤ (eLpNorm d_V ℓ volume).toReal := ENNReal.toReal_nonneg
    have hbd_lim : Tendsto (fun k : ℕ ↦
        (eLpNorm d_V ℓ volume).toReal * (C : ℝ) ^ 2 *
          ‖W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (φ k) - u‖ *
          ‖W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (φ k) + u‖) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_const_nhds.mul hdiff_lim).mul (hlim.add_const u).norm)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hbd_lim) ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨wk, hwk⟩ : ∃ wk : H¹(⊤Ω[N]), wk = W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (φ k) := ⟨_, rfl⟩
    have hrew : (∫ x : ℝ^[N], d_V x * (φ k : ℝ^[N] → ℝ) x ^ 2) =
        ∫ x : ℝ^[N], d_V x * W1p.value wk x ^ 2 := by
      rw [hwk]
      exact integral_congr_ae ((W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ k)).mono
        fun _ hx ↦ by dsimp only; rw [hx])
    rw [Real.dist_eq, hrew]
    have hle := potential_virial_rhs_diff_bound hℓ1 hdV hC wk u
    have hk' := hK k hk
    rw [← hwk, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk'
    exact hle.trans_lt hk'
  exact tendsto_nhds_unique hlhs_tendsto
    (hrhs_tendsto.congr fun k ↦ (potential_virial_test hwd (φ k)).symm)

private lemma hasDerivAt_abs_rpow_div_p {p : ℝ} (hp : 2 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p / p) (|s| ^ (p - 2) * s) s := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |s| ^ (p - 2) * s) s := by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] fun t ↦ (-t) ^ p :=
        (gt_mem_nhds hs).mono fun t ht ↦ by dsimp only; rw [abs_of_neg ht]
      have hd := (Real.hasDerivAt_rpow_const (p := p) (x := -s) (Or.inl (neg_pos.mpr hs).ne')).comp
        s (hasDerivAt_id s).neg
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg hs]
      have hsplit : (-s) ^ (p - 1) = (-s) ^ (p - 2) * (-s) := by
        rw [← Real.rpow_add_one (neg_pos.mpr hs).ne']; congr 1; ring
      rw [hsplit]; ring
    · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ • (|0 + t| ^ p - |0| ^ p) = |t| ^ (p - 1) * (|t| / t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ht
        rw [zero_add, abs_zero, Real.zero_rpow hp0, sub_zero, smul_eq_mul]
        have hsplit : |t| ^ p = |t| ^ (p - 1) * |t| := by
          rw [← Real.rpow_add_one (abs_ne_zero.mpr ht0)]; congr 1; ring
        rw [hsplit]; ring
      refine Tendsto.congr' (hev.mono fun _ ht ↦ ht.symm) ?_
      refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ (p - 1)) (fun t ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_div,
          abs_abs]
        by_cases ht : t = 0
        · simp [ht, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · rw [div_self (abs_ne_zero.mpr ht), mul_one]
      · have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 (|0| ^ (p - 1))) :=
          (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt.tendsto
        rw [abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)] at h0
        exact h0.mono_left nhdsWithin_le_nhds
    · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 s] fun t ↦ t ^ p :=
        (lt_mem_nhds hs).mono fun t ht ↦ by dsimp only; rw [abs_of_pos ht]
      have hd := Real.hasDerivAt_rpow_const (p := p) (x := s) (Or.inl hs.ne')
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos hs]
      have hsplit : s ^ (p - 1) = s ^ (p - 2) * s := by
        rw [← Real.rpow_add_one hs.ne']; congr 1; ring
      rw [hsplit]; ring
  convert h1.div_const p using 1
  field_simp [hp0]

private lemma nonlinearity_virial_eq_zero {N : ℕ} {p : ℝ} (hp : 2 < p)
    {u_rep : ℝ^[N] → ℝ} (hu_cd : ContDiff ℝ 1 u_rep) (ν : ℝ^[N])
    (hint_p : Integrable (fun x : ℝ^[N] ↦ |u_rep x| ^ p) volume)
    (hint_d : Integrable
      (fun x : ℝ^[N] ↦ |u_rep x| ^ (p - 2) * u_rep x * fderiv ℝ u_rep x ν) volume) :
    ∫ x : ℝ^[N], |u_rep x| ^ (p - 2) * u_rep x * fderiv ℝ u_rep x ν = 0 := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_lineDeriv_smoothRadialCutoff (N := N)
  let F : ℝ^[N] → ℝ := fun x ↦ |u_rep x| ^ p / p
  have hF_fd : ∀ x : ℝ^[N], HasFDerivAt F
      ((|u_rep x| ^ (p - 2) * u_rep x) • fderiv ℝ u_rep x) x := fun x ↦
    (hasDerivAt_abs_rpow_div_p hp (u_rep x)).comp_hasFDerivAt x
      ((hu_cd.differentiable one_ne_zero x).hasFDerivAt)
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hF_fd x).differentiableAt, ?_⟩
    have heq : fderiv ℝ F = fun x ↦ (|u_rep x| ^ (p - 2) * u_rep x) • fderiv ℝ u_rep x :=
      funext fun x ↦ (hF_fd x).fderiv
    rw [heq]
    exact ((hu_cd.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hu_cd.continuous).smul
      (hu_cd.continuous_fderiv one_ne_zero)
  have hF_deriv : ∀ x : ℝ^[N],
      fderiv ℝ F x ν = |u_rep x| ^ (p - 2) * u_rep x * fderiv ℝ u_rep x ν :=
    fun x ↦ by rw [(hF_fd x).fderiv]; simp
  have hid : ∀ k : ℕ,
      (∫ x : ℝ^[N], smoothRadialCutoff ((k : ℝ) + 1) x *
        (|u_rep x| ^ (p - 2) * u_rep x * fderiv ℝ u_rep x ν)) =
      -∫ x : ℝ^[N], lineDeriv ℝ (smoothRadialCutoff ((k : ℝ) + 1)) x ν * F x := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨L, hL⟩ :=
      ((contDiff_smoothRadialCutoff hk).of_le (by simp)).lipschitzWith_of_hasCompactSupport
        (hasCompactSupport_smoothRadialCutoff hk) one_ne_zero
    have hibp := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) isOpen_univ
      hF_cd.contDiffOn hL (hasCompactSupport_smoothRadialCutoff hk) (subset_univ _) ν
    simp_rw [hF_deriv] at hibp
    linarith
  have hlhs_lim : Tendsto (fun k : ℕ ↦
      ∫ x : ℝ^[N], smoothRadialCutoff ((k : ℝ) + 1) x *
        (|u_rep x| ^ (p - 2) * u_rep x * fderiv ℝ u_rep x ν))
      atTop (𝓝 (∫ x : ℝ^[N], |u_rep x| ^ (p - 2) * u_rep x * fderiv ℝ u_rep x ν)) :=
    tendsto_integral_smoothRadialCutoff_mul hint_d
  have hF_int : Integrable F volume := hint_p.div_const p
  have hrhs_lim : Tendsto (fun k : ℕ ↦
      -∫ x : ℝ^[N], lineDeriv ℝ (smoothRadialCutoff ((k : ℝ) + 1)) x ν * F x) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Filter.Tendsto.neg (squeeze_zero_norm (a := fun k : ℕ ↦
        (C * ‖ν‖ * ∫ x : ℝ^[N], F x) / ((k : ℝ) + 1)) ?_ ?_)
    · intro k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs]
      calc |∫ x : ℝ^[N], lineDeriv ℝ (smoothRadialCutoff ((k : ℝ) + 1)) x ν * F x|
          ≤ ∫ x : ℝ^[N], |lineDeriv ℝ (smoothRadialCutoff ((k : ℝ) + 1)) x ν * F x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ^[N], ((C / ((k : ℝ) + 1)) * ‖ν‖) * F x := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (hF_int.const_mul _) (Eventually.of_forall fun x ↦ ?_)
            have hFx_nn : 0 ≤ F x := div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hp0.le
            dsimp only
            rw [abs_mul, abs_of_nonneg hFx_nn]
            exact mul_le_mul_of_nonneg_right (hC hk x ν) hFx_nn
        _ = (C * ‖ν‖ * ∫ x : ℝ^[N], F x) / ((k : ℝ) + 1) := by rw [integral_const_mul]; ring
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun k ↦ (hid k).symm)

end VirialTerms

/-! ### Extraction of $C^1 \cap H^2$ data, zero-set positivity, and local Laplacian bound -/

section MainVirial

private lemma euclidean_eq_sum_single {N : ℕ} (w : ℝ^[N]) :
    w = ∑ j : Fin N, w j • PiLp.single 2 j (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma memLp_finset_sum_single {N : ℕ} {g : Fin N → ℝ^[N] → ℝ}
    (hg : ∀ j : Fin N, MemLp (g j) 2 volume) :
    MemLp (fun x : ℝ^[N] ↦ ∑ j : Fin N, g j x • PiLp.single 2 j (1 : ℝ)) 2 volume := by
  refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
  have hnorm : ∀ x : ℝ^[N], ‖g j x • (PiLp.single 2 j (1 : ℝ) : ℝ^[N])‖ ≤ ‖g j x‖ := fun x ↦ by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  exact (hg j).mono ((hg j).aestronglyMeasurable.smul_const _) (Eventually.of_forall hnorm)

private lemma hasWeakFDerivOn_of_coord_weak_derivs {N : ℕ} {f : ℝ^[N] → ℝ}
    {g : Fin N → ℝ^[N] → ℝ}
    (hwd : ∀ j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N] f (g j) (PiLp.single 2 j (1 : ℝ))) :
    HasWeakFDerivOn volume ⊤Ω[N] f
      (fun x ↦ innerSL ℝ (∑ j : Fin N, g j x • PiLp.single 2 j (1 : ℝ))) := by
  rw [hasWeakFDerivOn_iff]
  intro w
  have hw_eq : w = ∑ j : Fin N, w j • PiLp.single 2 j (1 : ℝ) := euclidean_eq_sum_single w
  have hinner : ∀ x : ℝ^[N],
      innerSL ℝ (∑ j : Fin N, g j x • PiLp.single 2 j (1 : ℝ)) w =
        ∑ j : Fin N, w j * g j x := fun x ↦ by
    simp only [innerSL_apply_apply, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ⟪PiLp.single 2 j (1 : ℝ), w⟫_ℝ = w j := by
      rw [EuclideanSpace.inner_single_left]; simp
    rw [h1, mul_comm]
  have hsum : ∀ (s : Finset (Fin N)),
      HasWeakLineDerivOn volume ⊤Ω[N] f
        (fun x ↦ ∑ j ∈ s, w j * g j x) (∑ j ∈ s, w j • PiLp.single 2 j (1 : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rcases isEmpty_or_nonempty (Fin N) with h0 | hne
      · refine hasWeakLineDerivOn_iff_testFunction.mpr
          ⟨inferInstance, ?_, locallyIntegrableOn_zero, ?_⟩
        · have : Subsingleton ℝ^[N] := ⟨fun a b ↦ by ext i; exact (h0.false i).elim⟩
          have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
          rw [hf_const]; exact locallyIntegrableOn_const (f 0)
        · intro φ; simp [lineDeriv_zero]
      · obtain ⟨i0⟩ := hne
        refine hasWeakLineDerivOn_iff_testFunction.mpr
          ⟨inferInstance, (hwd i0).locallyIntegrableOn, locallyIntegrableOn_zero, ?_⟩
        intro φ; simp [lineDeriv_zero]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha' : HasWeakLineDerivOn volume ⊤Ω[N] f (fun x ↦ w a * g a x)
          (w a • PiLp.single 2 a (1 : ℝ)) :=
        ((hwd a).smul_direction (w a)).congr_ae_deriv (Eventually.of_forall fun _ ↦ rfl)
      exact ha'.add_direction ih
  have hmain := (hsum Finset.univ).congr_ae_deriv
    (Eventually.of_forall fun x ↦ (hinner x).symm)
  rwa [← hw_eq] at hmain

private lemma exists_coord_h01 {N : ℕ} {u : H₀¹(⊤Ω[N])} {u_rep : ℝ^[N] → ℝ}
    {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hgrad_ae : (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ u_rep)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ))) :
    ∃ u_coord : Fin N → H₀¹(⊤Ω[N]),
      (∀ i : Fin N, (W1p.value (u_coord i : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ))) ∧
      (∀ i : Fin N, (W1p.gradient (u_coord i : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        fun x ↦ ∑ j : Fin N, g i j x • PiLp.single 2 j (1 : ℝ)) := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  have hae_top : ae ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])) = ae volume := by
    rw [htop_eq]
  have hdi_mem : ∀ i : Fin N, MemLp (fun x : ℝ^[N] ↦ fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ)))
      2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
    intro i
    have hgi : MemLp (fun x : ℝ^[N] ↦ ⟪W1p.gradient (u : H¹(⊤Ω[N])) x,
        PiLp.single 2 i (1 : ℝ)⟫_ℝ) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
      (Lp.memLp (W1p.gradient (u : H¹(⊤Ω[N])))).inner_const (PiLp.single 2 i (1 : ℝ))
    refine hgi.ae_eq ?_
    rw [hae_top]
    exact hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx, inner_gradient_left]
  have hgi_vec_mem : ∀ i : Fin N,
      MemLp (fun x : ℝ^[N] ↦ ∑ j : Fin N, g i j x • PiLp.single 2 j (1 : ℝ))
        2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
    intro i; rw [htop_eq]; exact memLp_finset_sum_single (hg_mem i)
  refine ⟨fun i ↦
    ⟨W1p.mk ((hdi_mem i).toLp _) ((hgi_vec_mem i).toLp _)
      (((hasWeakFDerivOn_of_coord_weak_derivs (hg_wd i)).congr_ae
        (hdi_mem i).coeFn_toLp.symm).congr_ae_deriv
        ((hgi_vec_mem i).coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])),
     W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top _⟩, ?_, ?_⟩
  · intro i
    rw [← hae_top]
    simpa only [W1p.value_mk] using (hdi_mem i).coeFn_toLp
  · intro i
    rw [← hae_top]
    simpa only [W1p.gradient_mk] using (hgi_vec_mem i).coeFn_toLp

private lemma w1p_value_sum_smul_ae {N : ℕ} (c : Fin N → ℝ) (w : Fin N → H¹(⊤Ω[N]))
    (f : Fin N → ℝ^[N] → ℝ) (hf : ∀ i : Fin N, (W1p.value (w i) : ℝ^[N] → ℝ) =ᵐ[volume] f i)
    (s : Finset (Fin N)) :
    (W1p.value (∑ i ∈ s, c i • w i) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ ∑ i ∈ s, c i * f i x := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  have hae_top : ae ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])) = ae volume := by
    rw [htop_eq]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, W1p.value_zero]
    rw [← hae_top]
    exact (Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))).mono fun _ hx ↦ hx
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hadd : (W1p.value (c a • w a + ∑ i ∈ s, c i • w i) : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ W1p.value (c a • w a) x + W1p.value (∑ i ∈ s, c i • w i) x := by
      rw [← hae_top, W1p.value_add]
      exact Lp.coeFn_add (W1p.value (c a • w a)) (W1p.value (∑ i ∈ s, c i • w i))
    have hsmul : (W1p.value (c a • w a) : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ c a * W1p.value (w a) x := by
      rw [← hae_top, W1p.value_smul]
      exact Lp.coeFn_smul (c a) (W1p.value (w a))
    filter_upwards [hadd, hsmul, hf a, ih] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx3, hx4]

private lemma w1p_gradient_sum_smul_ae {N : ℕ} (c : Fin N → ℝ) (w : Fin N → H¹(⊤Ω[N]))
    (F : Fin N → ℝ^[N] → ℝ^[N])
    (hF : ∀ i : Fin N, (W1p.gradient (w i) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] F i)
    (s : Finset (Fin N)) :
    (W1p.gradient (∑ i ∈ s, c i • w i) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, c i • F i x := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  have hae_top : ae ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])) = ae volume := by
    rw [htop_eq]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, W1p.gradient_zero]
    rw [← hae_top]
    exact (Lp.coeFn_zero ℝ^[N] 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))).mono fun _ hx ↦ hx
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hadd : (W1p.gradient (c a • w a + ∑ i ∈ s, c i • w i) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        fun x ↦ W1p.gradient (c a • w a) x + W1p.gradient (∑ i ∈ s, c i • w i) x := by
      rw [← hae_top, W1p.gradient_add]
      exact Lp.coeFn_add (W1p.gradient (c a • w a)) (W1p.gradient (∑ i ∈ s, c i • w i))
    have hsmul : (W1p.gradient (c a • w a) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        fun x ↦ c a • W1p.gradient (w a) x := by
      rw [← hae_top, W1p.gradient_smul]
      exact Lp.coeFn_smul (c a) (W1p.gradient (w a))
    filter_upwards [hadd, hsmul, hF a, ih] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx3, hx4]

private lemma eq_of_four_terms {a b c d a' b' c' d' : ℝ}
    (h : a + b + c = d) (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    a' + b' + c' = d' := by
  subst ha hb hc hd; exact h

private lemma weak_laplacian_grad_ibp {N : ℕ}
    {u : H₀¹(⊤Ω[N])} {u_rep : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu_cd : ContDiff ℝ 1 u_rep)
    (hgrad_ae : (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ u_rep)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    {wψ : H₀¹(⊤Ω[N])} {ψ : 𝓓(⊤Ω[N], ℝ)}
    (hψ_grad : (W1p.gradient (wψ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ (ψ : ℝ^[N] → ℝ)) :
    ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (wψ : H¹(⊤Ω[N]))⟫_ℝ =
      -∫ x : ℝ^[N], (ψ : ℝ^[N] → ℝ) x * ∑ i : Fin N, g i i x := by
  rw [W1p.inner_gradient_eq_setIntegral]; simp only [Opens.coe_top, setIntegral_univ]
  have hae1 : (fun x : ℝ^[N] ↦ ⟪W1p.gradient (u : H¹(⊤Ω[N])) x,
        W1p.gradient (wψ : H¹(⊤Ω[N])) x⟫_ℝ) =ᵐ[volume]
      fun x ↦ ∑ i : Fin N, lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ)) *
        fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ)) := by
    filter_upwards [hgrad_ae, hψ_grad] with x hxu hxg
    rw [hxu, hxg, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (∇ (ψ : ℝ^[N] → ℝ) x) i =
        lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ)) := by
      have h0 : (∇ (ψ : ℝ^[N] → ℝ) x) i =
          ⟪∇ (ψ : ℝ^[N] → ℝ) x, PiLp.single 2 i (1 : ℝ)⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h0, inner_gradient_left, (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have h2 : (∇ u_rep x) i = fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ)) := by
      have h0 : (∇ u_rep x) i = ⟪∇ u_rep x, PiLp.single 2 i (1 : ℝ)⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h0, inner_gradient_left]
    rw [h1, h2, RCLike.inner_apply]; simp
  have hi_int : ∀ i : Fin N, Integrable (fun x : ℝ^[N] ↦
      lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ)) *
        fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ))) volume := fun i ↦ by
    have hd_cont : Continuous (fun x : ℝ^[N] ↦
        lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ))) := by
      have heq : (fun x : ℝ^[N] ↦ lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ))) =
          fun x ↦ fderiv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ)) := funext fun x ↦
        (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      rw [heq]; exact (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hd_supp : HasCompactSupport (fun x : ℝ^[N] ↦
        lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ))) :=
      ψ.hasCompactSupport.mono' fun x hx ↦
        by_contra fun h ↦ hx (lineDeriv_of_notMem_tsupport h _)
    exact (hd_cont.mul ((hu_cd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hd_supp.mul_right
  have hψ_mem : MemLp (ψ : ℝ^[N] → ℝ) 2 volume :=
    ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hg_int : ∀ i : Fin N, Integrable (fun x : ℝ^[N] ↦ (ψ : ℝ^[N] → ℝ) x * g i i x) volume :=
    fun i ↦ hψ_mem.integrable_mul (hg_mem i i)
  rw [integral_congr_ae hae1, integral_finsetSum _ fun i _ ↦ hi_int i]
  have hstep : ∀ i : Fin N,
      (∫ x : ℝ^[N], lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x (PiLp.single 2 i (1 : ℝ)) *
        fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ))) =
      -∫ x : ℝ^[N], (ψ : ℝ^[N] → ℝ) x * g i i x := fun i ↦
    (hg_wd i i).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  simp_rw [hstep, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hg_int i,
    ← Finset.mul_sum]

private lemma weak_laplacian_test_eq_zero {N : ℕ} {p lam : ℝ} (hp2 : 2 < p)
    {V : ℝ^[N] → ℝ} (hV : MemLp V ⊤ volume)
    {u : H₀¹(⊤Ω[N])} {u_rep : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu_cd : ContDiff ℝ 1 u_rep)
    (hu_ae : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] u_rep)
    (hgrad_ae : (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ u_rep)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hsol : IsWeakSchrodingerSol ⊤Ω[N] p lam (-V) u) (ψ : 𝓓(⊤Ω[N], ℝ)) :
    ∫ x : ℝ^[N], (ψ : ℝ^[N] → ℝ) x • ((∑ i : Fin N, g i i x) -
      (lam - V x - |u_rep x| ^ (p - 2)) * u_rep x) = 0 := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  have hu_mem : MemLp u_rep 2 volume := by
    have h : MemLp (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) 2 volume := by
      simpa only [htop_eq] using Lp.memLp (W1p.value (u : H¹(⊤Ω[N])))
    exact h.ae_eq hu_ae
  obtain ⟨wψ, hwψ⟩ : ∃ wψ : H₀¹(⊤Ω[N]),
      (wψ : H¹(⊤Ω[N])) = W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ :=
    ⟨⟨W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩, rfl⟩
  have hψ_val : (W1p.value (wψ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] (ψ : ℝ^[N] → ℝ) := by
    rw [hwψ]; exact W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ
  have hψ_grad : (W1p.gradient (wψ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ (ψ : ℝ^[N] → ℝ) := by
    rw [hwψ]; exact W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ
  have hgrad_ibp := weak_laplacian_grad_ibp hu_cd hgrad_ae hg_mem hg_wd hψ_grad
  have hlam_eq : lam * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (wψ : H¹(⊤Ω[N]))⟫_ℝ =
      ∫ x : ℝ^[N], (ψ : ℝ^[N] → ℝ) x * (lam * u_rep x) := by
    rw [W1p.inner_value_eq_setIntegral]; simp only [Opens.coe_top, setIntegral_univ]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hψ_val] with x hxu hxψ
    rw [hxu, hxψ]; ring
  have hV_eq : (∫ x in (⊤Ω[N] : Set ℝ^[N]), (-V) x * W1p.value (u : H¹(⊤Ω[N])) x *
        W1p.value (wψ : H¹(⊤Ω[N])) x) = ∫ x : ℝ^[N], (ψ : ℝ^[N] → ℝ) x * (-V x * u_rep x) := by
    simp only [Opens.coe_top, setIntegral_univ, Pi.neg_apply]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hψ_val] with x hxu hxψ
    rw [hxu, hxψ]; ring
  have hp_eq : (∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (wψ : H¹(⊤Ω[N])) x) =
      ∫ x : ℝ^[N], (ψ : ℝ^[N] → ℝ) x * (|u_rep x| ^ (p - 2) * u_rep x) := by
    simp only [Opens.coe_top, setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hψ_val] with x hxu hxψ
    rw [hxu, hxψ]; ring
  have hweq := eq_of_four_terms ((isWeakSchrodingerSol_iff.mp hsol) wψ).2.2
    hgrad_ibp hlam_eq hV_eq hp_eq
  have hψ_mem : MemLp (ψ : ℝ^[N] → ℝ) 2 volume :=
    ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hi_lap : Integrable (fun x : ℝ^[N] ↦ (ψ : ℝ^[N] → ℝ) x * ∑ i : Fin N, g i i x) volume :=
    hψ_mem.integrable_mul (memLp_finsetSum Finset.univ fun i _ ↦ hg_mem i i)
  have hi_lam : Integrable (fun x : ℝ^[N] ↦ (ψ : ℝ^[N] → ℝ) x * (lam * u_rep x)) volume :=
    hψ_mem.integrable_mul (hu_mem.const_mul lam)
  have hi_V : Integrable (fun x : ℝ^[N] ↦ (ψ : ℝ^[N] → ℝ) x * (-V x * u_rep x)) volume :=
    hψ_mem.integrable_mul (hV.neg.mul hu_mem (r := 2))
  have hi_p : Integrable
      (fun x : ℝ^[N] ↦ (ψ : ℝ^[N] → ℝ) x * (|u_rep x| ^ (p - 2) * u_rep x)) volume :=
    (ψ.contDiff.continuous.mul ((hu_cd.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      hu_cd.continuous)).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
  have hi_lamV : Integrable (fun x : ℝ^[N] ↦
      (ψ : ℝ^[N] → ℝ) x * (lam * u_rep x) + (ψ : ℝ^[N] → ℝ) x * (-V x * u_rep x)) volume :=
    hi_lam.add hi_V
  have hi_rhs : Integrable (fun x : ℝ^[N] ↦
      ((ψ : ℝ^[N] → ℝ) x * (lam * u_rep x) + (ψ : ℝ^[N] → ℝ) x * (-V x * u_rep x)) -
        (ψ : ℝ^[N] → ℝ) x * (|u_rep x| ^ (p - 2) * u_rep x)) volume :=
    hi_lamV.sub hi_p
  have hcomb : (fun x : ℝ^[N] ↦ (ψ : ℝ^[N] → ℝ) x • ((∑ i : Fin N, g i i x) -
        (lam - V x - |u_rep x| ^ (p - 2)) * u_rep x)) =
      fun x ↦ ((ψ : ℝ^[N] → ℝ) x * ∑ i : Fin N, g i i x) -
        (((ψ : ℝ^[N] → ℝ) x * (lam * u_rep x) + (ψ : ℝ^[N] → ℝ) x * (-V x * u_rep x)) -
          (ψ : ℝ^[N] → ℝ) x * (|u_rep x| ^ (p - 2) * u_rep x)) := by
    ext x; simp only [smul_eq_mul]; ring
  rw [hcomb, integral_sub hi_lap hi_rhs, integral_sub hi_lamV hi_p, integral_add hi_lam hi_V]
  linear_combination -hweq

private lemma weak_laplacian_ae_eq {N : ℕ} {p lam : ℝ} (hp2 : 2 < p)
    {V : ℝ^[N] → ℝ} (hV : MemLp V ⊤ volume)
    {u : H₀¹(⊤Ω[N])} {u_rep : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu_cd : ContDiff ℝ 1 u_rep)
    (hu_ae : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] u_rep)
    (hgrad_ae : (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ u_rep)
    (hg_mem : ∀ i j : Fin N, MemLp (g i j) 2 volume)
    (hg_wd : ∀ i j : Fin N, HasWeakLineDerivOn volume ⊤Ω[N]
      (fun x ↦ fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ))) (g i j) (PiLp.single 2 j (1 : ℝ)))
    (hsol : IsWeakSchrodingerSol ⊤Ω[N] p lam (-V) u) :
    (fun x : ℝ^[N] ↦ ∑ i : Fin N, g i i x) =ᵐ[volume]
      fun x ↦ (lam - V x - |u_rep x| ^ (p - 2)) * u_rep x := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  have hu_mem : MemLp u_rep 2 volume := by
    have h : MemLp (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) 2 volume := by
      simpa only [htop_eq] using Lp.memLp (W1p.value (u : H¹(⊤Ω[N])))
    exact h.ae_eq hu_ae
  have hloc : LocallyIntegrable (fun x : ℝ^[N] ↦
      (∑ i : Fin N, g i i x) - (lam - V x - |u_rep x| ^ (p - 2)) * u_rep x) volume := by
    have h1 : LocallyIntegrable (fun x : ℝ^[N] ↦ ∑ i : Fin N, g i i x) volume :=
      (memLp_finsetSum Finset.univ fun i _ ↦ hg_mem i i).locallyIntegrable (by norm_num)
    have h2 : LocallyIntegrable (fun x : ℝ^[N] ↦ (lam - V x) * u_rep x) volume :=
      ((memLp_top_const lam).sub hV).mul hu_mem (r := 2) |>.locallyIntegrable (by norm_num)
    have h3 : LocallyIntegrable (fun x : ℝ^[N] ↦ |u_rep x| ^ (p - 2) * u_rep x) volume :=
      ((hu_cd.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        hu_cd.continuous).locallyIntegrable
    have heq : (fun x : ℝ^[N] ↦ (∑ i : Fin N, g i i x) -
          (lam - V x - |u_rep x| ^ (p - 2)) * u_rep x) =
        fun x ↦ (∑ i : Fin N, g i i x) - ((lam - V x) * u_rep x -
          |u_rep x| ^ (p - 2) * u_rep x) := by
      ext x; ring
    rw [heq]; exact h1.sub (h2.sub h3)
  have htest0 : ∀ φ : ℝ^[N] → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x : ℝ^[N], φ x • ((∑ i : Fin N, g i i x) -
        (lam - V x - |u_rep x| ^ (p - 2)) * u_rep x) = 0 := fun φ hφ hφc ↦
    weak_laplacian_test_eq_zero hp2 hV hu_cd hu_ae hgrad_ae hg_mem hg_wd hsol
      ⟨φ, hφ, hφc, subset_univ _⟩
  exact (ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc htest0).mono fun _ hx ↦
    sub_eq_zero.mp hx

private lemma virial_gradient_term_eq_zero {N : ℕ} {ν : ℝ^[N]}
    {u v_dir : H₀¹(⊤Ω[N])} {u_coord : Fin N → H₀¹(⊤Ω[N])}
    {u_rep : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hgrad_ae : (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ u_rep)
    (hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i)
    (huc_val : ∀ k : Fin N, (W1p.value (u_coord k : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ fderiv ℝ u_rep x (PiLp.single 2 k (1 : ℝ)))
    (huc_grad : ∀ k : Fin N, (W1p.gradient (u_coord k : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ ∑ j : Fin N, g k j x • PiLp.single 2 j (1 : ℝ))
    (hv_grad : (W1p.gradient (v_dir : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ ∑ i : Fin N, ν i • (∑ j : Fin N, g i j x • PiLp.single 2 j (1 : ℝ))) :
    ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v_dir : H¹(⊤Ω[N]))⟫_ℝ = 0 := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  rw [W1p.inner_gradient_eq_setIntegral]; simp only [Opens.coe_top, setIntegral_univ]
  have hsymm_all : ∀ᵐ x : ℝ^[N], ∀ i j : Fin N, g i j x = g j i x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact hg_symm i j
  have huc_val_all : ∀ᵐ x : ℝ^[N], ∀ k : Fin N,
      W1p.value (u_coord k : H¹(⊤Ω[N])) x = fderiv ℝ u_rep x (PiLp.single 2 k (1 : ℝ)) := by
    rw [ae_all_iff]; exact huc_val
  have huc_grad_all : ∀ᵐ x : ℝ^[N], ∀ k : Fin N,
      W1p.gradient (u_coord k : H¹(⊤Ω[N])) x =
        ∑ j : Fin N, g k j x • PiLp.single 2 j (1 : ℝ) := by
    rw [ae_all_iff]; exact huc_grad
  have hae : (fun x : ℝ^[N] ↦
        ⟪W1p.gradient (u : H¹(⊤Ω[N])) x, W1p.gradient (v_dir : H¹(⊤Ω[N])) x⟫_ℝ) =ᵐ[volume]
      fun x ↦ ∑ k : Fin N, W1p.value (u_coord k : H¹(⊤Ω[N])) x *
        ⟪W1p.gradient (u_coord k : H¹(⊤Ω[N])) x, ν⟫_ℝ := by
    filter_upwards [hgrad_ae, hv_grad, hsymm_all, huc_val_all, huc_grad_all] with
      x hgx hvg hsym hvall hgall
    rw [hgx, hvg, inner_sum]
    calc ∑ i : Fin N, ⟪∇ u_rep x, ν i • ∑ j : Fin N, g i j x • PiLp.single 2 j (1 : ℝ)⟫_ℝ
        = ∑ i : Fin N, ∑ k : Fin N,
            ν i * g i k x * fderiv ℝ u_rep x (PiLp.single 2 k (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_right, inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_smul_right, inner_gradient_left]; ring
      _ = ∑ k : Fin N, ∑ i : Fin N,
            ν i * g k i x * fderiv ℝ u_rep x (PiLp.single 2 k (1 : ℝ)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hsym i k]
      _ = ∑ k : Fin N, W1p.value (u_coord k : H¹(⊤Ω[N])) x *
            ⟪W1p.gradient (u_coord k : H¹(⊤Ω[N])) x, ν⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hvall k, hgall k, sum_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp; ring
  have hint_k : ∀ k : Fin N, Integrable (fun x : ℝ^[N] ↦
      W1p.value (u_coord k : H¹(⊤Ω[N])) x * ⟪W1p.gradient (u_coord k : H¹(⊤Ω[N])) x, ν⟫_ℝ)
      volume := fun k ↦ by
    have h1 : MemLp (W1p.value (u_coord k : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) 2 volume := by
      simpa only [htop_eq] using Lp.memLp (W1p.value (u_coord k : H¹(⊤Ω[N])))
    have h2 : MemLp (fun x ↦ ⟪W1p.gradient (u_coord k : H¹(⊤Ω[N])) x, ν⟫_ℝ) 2 volume := by
      simpa only [htop_eq] using (Lp.memLp (W1p.gradient (u_coord k : H¹(⊤Ω[N])))).inner_const ν
    exact h1.integrable_mul h2
  rw [integral_congr_ae hae, integral_finsetSum _ fun k _ ↦ hint_k k]
  exact Finset.sum_eq_zero fun k _ ↦ h1_integral_value_mul_inner_gradient_eq_zero _ ν

private lemma virial_nonlinearity_term_eq_zero {N : ℕ} {p : ℝ} (hp2 : 2 < p) {ν : ℝ^[N]}
    {u v_dir : H₀¹(⊤Ω[N])} {u_rep : ℝ^[N] → ℝ}
    (hu_cd : ContDiff ℝ 1 u_rep)
    (hu_ae : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] u_rep)
    (hv_val : (W1p.value (v_dir : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ fderiv ℝ u_rep x ν)
    (hint_u : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (u : H¹(⊤Ω[N])) x)
      (volume.restrict (⊤Ω[N] : Set ℝ^[N])))
    (hint_v : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v_dir : H¹(⊤Ω[N])) x)
      (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) :
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v_dir : H¹(⊤Ω[N])) x) = 0 := by
  simp only [Opens.coe_top, setIntegral_univ]
  have hae_d : (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v_dir : H¹(⊤Ω[N])) x) =ᵐ[volume]
      fun x ↦ |u_rep x| ^ (p - 2) * u_rep x * fderiv ℝ u_rep x ν := by
    filter_upwards [hu_ae, hv_val] with x hxu hxv; rw [hxu, hxv]
  have hae_p : (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (u : H¹(⊤Ω[N])) x) =ᵐ[volume]
      fun x ↦ |u_rep x| ^ p := by
    refine hu_ae.mono fun x hx ↦ ?_
    dsimp only; rw [hx]
    by_cases hu0 : u_rep x = 0
    · simp [hu0, Real.zero_rpow (zero_lt_two.trans hp2).ne']
    · calc |u_rep x| ^ (p - 2) * u_rep x * u_rep x
          = |u_rep x| ^ (p - 2) * |u_rep x| ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq_abs]; ring
        _ = |u_rep x| ^ p := by
              rw [← Real.rpow_add (abs_pos.mpr hu0)]; congr 1; ring
  have hint_u' : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (u : H¹(⊤Ω[N])) x) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hint_u
  have hint_v' : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v_dir : H¹(⊤Ω[N])) x) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hint_v
  rw [integral_congr_ae hae_d]
  exact nonlinearity_virial_eq_zero hp2 hu_cd ν (hint_u'.congr hae_p) (hint_v'.congr hae_d)

private lemma weak_laplacian_local_bound {N : ℕ} {p lam : ℝ} (hp2 : 2 < p)
    {V : ℝ^[N] → ℝ} (hV : MemLp V ⊤ volume)
    {u_rep : ℝ^[N] → ℝ} {g : Fin N → Fin N → ℝ^[N] → ℝ}
    (hu_cd : ContDiff ℝ 1 u_rep)
    (hlap_ae : (fun x : ℝ^[N] ↦ ∑ i : Fin N, g i i x) =ᵐ[volume]
      fun x ↦ (lam - V x - |u_rep x| ^ (p - 2)) * u_rep x)
    (x₀ : ℝ^[N]) {R : ℝ} (_hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ x ∂(volume.restrict (ball x₀ R)), |∑ i : Fin N, g i i x| ≤ M * |u_rep x| := by
  obtain ⟨M_V, hMV_nn, hMV⟩ := exists_essBound_of_memLp_top hV
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    hu_cd.continuous.continuousOn
  set B₀ : ℝ := max B 0
  refine ⟨|lam| + M_V + B₀ ^ (p - 2), by positivity, ?_⟩
  filter_upwards [ae_restrict_of_ae hlap_ae, ae_restrict_of_ae hMV,
    ae_restrict_mem measurableSet_ball] with x hlap hVx hxb
  rw [hlap, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hux : |u_rep x| ≤ B₀ := (hB x (ball_subset_closedBall hxb)).trans (le_max_left _ _)
  have hpow : |u_rep x| ^ (p - 2) ≤ B₀ ^ (p - 2) :=
    Real.rpow_le_rpow (abs_nonneg _) hux (by linarith)
  calc |lam - V x - |u_rep x| ^ (p - 2)|
      ≤ |lam - V x| + |(|u_rep x| ^ (p - 2))| := abs_sub _ _
    _ ≤ |lam| + |V x| + |u_rep x| ^ (p - 2) := by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        linarith [abs_sub lam (V x)]
    _ ≤ |lam| + M_V + B₀ ^ (p - 2) := by linarith

private lemma virial_mass_and_potential_terms {N : ℕ} (hN : 1 ≤ N) {ν : ℝ^[N]} {ℓ : ℝ≥0∞}
    {V d_V : ℝ^[N] → ℝ}
    (hℓ : max (1 : ℝ≥0∞) (ENNReal.ofReal ((N : ℝ) / 2)) ≤ ℓ) (hℓ2 : N = 2 → ℓ ≠ 1)
    (hV : MemLp V ⊤ volume) (hdV : MemLp d_V ℓ volume)
    (hwd : HasWeakLineDerivOn volume ⊤Ω[N] V d_V ν)
    {u v_dir : H₀¹(⊤Ω[N])} {u_rep : ℝ^[N] → ℝ}
    (hu_ae : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] u_rep)
    (hgrad_ae : (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ u_rep)
    (hv_val : (W1p.value (v_dir : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ fderiv ℝ u_rep x ν) :
    Integrable (fun x : ℝ^[N] ↦ d_V x * u_rep x ^ 2) volume ∧
      ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v_dir : H¹(⊤Ω[N]))⟫_ℝ = 0 ∧
      (∫ x in (⊤Ω[N] : Set ℝ^[N]), (-V) x * W1p.value (u : H¹(⊤Ω[N])) x *
        W1p.value (v_dir : H¹(⊤Ω[N])) x) =
        (1 / 2 : ℝ) * ∫ x : ℝ^[N], d_V x * u_rep x ^ 2 := by
  have hv_inner : (W1p.value (v_dir : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient (u : H¹(⊤Ω[N])) x, ν⟫_ℝ := by
    filter_upwards [hv_val, hgrad_ae] with x hxv hxg
    rw [hxv, hxg, inner_gradient_left]
  obtain ⟨hdVu2_int, hpot_ibp⟩ := potential_virial_ibp hN hℓ hℓ2 hV hdV hwd (u : H¹(⊤Ω[N]))
  have hae2 : (fun x : ℝ^[N] ↦ d_V x * W1p.value (u : H¹(⊤Ω[N])) x ^ 2) =ᵐ[volume]
      fun x ↦ d_V x * u_rep x ^ 2 := hu_ae.mono fun _ hx ↦ by dsimp only; rw [hx]
  refine ⟨hdVu2_int.congr hae2, ?_, ?_⟩
  · rw [W1p.inner_value_eq_setIntegral]; simp only [Opens.coe_top, setIntegral_univ]
    have hae :
        (fun x : ℝ^[N] ↦ W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v_dir : H¹(⊤Ω[N])) x) =ᵐ[volume]
        fun x ↦ W1p.value (u : H¹(⊤Ω[N])) x * ⟪W1p.gradient (u : H¹(⊤Ω[N])) x, ν⟫_ℝ :=
      hv_inner.mono fun _ hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hae]
    exact h1_integral_value_mul_inner_gradient_eq_zero (u : H¹(⊤Ω[N])) ν
  · simp only [Opens.coe_top, setIntegral_univ, Pi.neg_apply]
    have hae1 : (fun x : ℝ^[N] ↦ (-V x) * W1p.value (u : H¹(⊤Ω[N])) x *
          W1p.value (v_dir : H¹(⊤Ω[N])) x) =ᵐ[volume]
        fun x ↦ (-V x) * W1p.value (u : H¹(⊤Ω[N])) x * ⟪W1p.gradient (u : H¹(⊤Ω[N])) x, ν⟫_ℝ :=
      hv_inner.mono fun _ hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hae1, hpot_ibp, integral_congr_ae hae2]

/-- Extracts a $C^1$ representative $u_{\mathrm{rep}}$ and symmetric $L^2$ weak Hessian $g_{ij}$
with positive zero-set measure and local bound $|\sum_i g_{ii}| \le M |u_{\mathrm{rep}}|$. -/
theorem exists_c1h2_zeroSet_pos_and_laplacian_bound {N : ℕ} {p lam : ℝ}
    {ν : ℝ^[N]} {ℓ : ℝ≥0∞} {V d_V : ℝ^[N] → ℝ}
    (hp : IsEnergySubcritical N p)
    (hℓ : max (1 : ℝ≥0∞) (ENNReal.ofReal ((N : ℝ) / 2)) ≤ ℓ) (hℓ2 : N = 2 → ℓ ≠ 1)
    (hV : MemLp V ⊤ volume) (hdV : MemLp d_V ℓ volume)
    (hwd : HasWeakLineDerivOn volume ⊤Ω[N] V d_V ν)
    (hnonneg : ∀ᵐ x : ℝ^[N], 0 ≤ d_V x) (hne : ¬(d_V =ᵐ[volume] 0))
    {u : H₀¹(⊤Ω[N])} (hu_reg : PaperLib.Sobolev.HasC1H2CoordRep u)
    (hsol : IsWeakSchrodingerSol ⊤Ω[N] p lam (-V) u) :
    ∃ (u_rep : ℝ^[N] → ℝ) (g : Fin N → Fin N → ℝ^[N] → ℝ),
      ContDiff ℝ 1 u_rep ∧
      ((W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] u_rep) ∧
      (∀ i j : Fin N, MemLp (g i j) 2 volume ∧
        HasWeakLineDerivOn volume ⊤Ω[N]
          (fun x ↦ fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ))) (g i j)
          (PiLp.single 2 j (1 : ℝ))) ∧
      (∀ i j : Fin N, g i j =ᵐ[volume] g j i) ∧
      0 < volume {x : ℝ^[N] | u_rep x = 0} ∧
      (∀ (x₀ : ℝ^[N]) {R : ℝ}, 0 < R → ∃ M : ℝ, 0 ≤ M ∧
        ∀ᵐ x ∂(volume.restrict (ball x₀ R)), |∑ i : Fin N, g i i x| ≤ M * |u_rep x|) := by
  have hae_top : ae ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])) = ae volume := by
    simp [Opens.coe_top]
  obtain ⟨hN, hp2, _⟩ := isEnergySubcritical_iff.mp hp
  obtain ⟨u_rep, hu_cd, hu_ae, hhess⟩ := hu_reg
  choose g hg_mem hg_wd using hhess
  have hgrad_ae : (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ u_rep := by
    have hw1 : HasWeakFDerivOn volume ⊤Ω[N] u_rep
        (fun x ↦ innerSL ℝ (W1p.gradient (u : H¹(⊤Ω[N])) x)) :=
      (W1p.hasWeakFDerivOn (u : H¹(⊤Ω[N]))).congr_ae (by rw [hae_top]; exact hu_ae)
    have h := hw1.ae_eq (hasWeakFDerivOn_gradient_of_contDiffOn hu_cd.contDiffOn)
    rw [← hae_top]
    exact h.mono fun x hx ↦ innerSL_inj.mp hx
  have hgrad_wd : ∀ i : Fin N, HasWeakLineDerivOn volume ⊤Ω[N] u_rep
      (fun x ↦ fderiv ℝ u_rep x (PiLp.single 2 i (1 : ℝ))) (PiLp.single 2 i (1 : ℝ)) := by
    intro i
    have h0 := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := ⊤Ω[N]) hu_cd.contDiffOn
    have h := h0.hasWeakLineDerivOn (PiLp.single 2 i (1 : ℝ))
    exact h.congr_ae_deriv (Eventually.of_forall fun _ ↦ by
      simp only [innerSL_apply_apply, inner_gradient_left])
  have hg_symm : ∀ i j : Fin N, g i j =ᵐ[volume] g j i := fun i j ↦ by
    have hcomm := (hgrad_wd i).comm (hg_wd i j) (hgrad_wd j)
    rw [← hae_top]
    exact hcomm.ae_eq (hg_wd j i)
  obtain ⟨u_coord, huc_val, huc_grad⟩ := exists_coord_h01 hgrad_ae hg_mem hg_wd
  obtain ⟨v_dir, hv_def⟩ : ∃ v_dir : H₀¹(⊤Ω[N]), v_dir = ∑ i : Fin N, ν i • u_coord i := ⟨_, rfl⟩
  have hcoe_v : (v_dir : H¹(⊤Ω[N])) = ∑ i : Fin N, ν i • (u_coord i : H¹(⊤Ω[N])) := by
    rw [hv_def]; simp
  have hv_val : (W1p.value (v_dir : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ fderiv ℝ u_rep x ν := by
    rw [hcoe_v]
    refine (w1p_value_sum_smul_ae (fun i ↦ ν i) (fun i ↦ (u_coord i : H¹(⊤Ω[N]))) _ huc_val
      Finset.univ).mono fun x hx ↦ ?_
    dsimp only; rw [hx]
    have hν_eq : ν = ∑ i : Fin N, ν i • PiLp.single 2 i (1 : ℝ) := euclidean_eq_sum_single ν
    conv_rhs => rw [hν_eq, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hv_grad : (W1p.gradient (v_dir : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ ∑ i : Fin N, ν i • (∑ j : Fin N, g i j x • PiLp.single 2 j (1 : ℝ)) := by
    rw [hcoe_v]
    exact w1p_gradient_sum_smul_ae (fun i ↦ ν i) (fun i ↦ (u_coord i : H¹(⊤Ω[N]))) _ huc_grad
      Finset.univ
  have hterm1 := virial_gradient_term_eq_zero hgrad_ae hg_symm huc_val huc_grad hv_grad
  obtain ⟨hdV_urep_int, hterm2, hterm3⟩ :=
    virial_mass_and_potential_terms hN hℓ hℓ2 hV hdV hwd hu_ae hgrad_ae hv_val
  have hsol_v := (isWeakSchrodingerSol_iff.mp hsol) v_dir
  have hsol_u := (isWeakSchrodingerSol_iff.mp hsol) u
  have hterm4 := virial_nonlinearity_term_eq_zero hp2 hu_cd hu_ae hv_val hsol_u.2.1 hsol_v.2.1
  have hint_dV_zero : ∫ x : ℝ^[N], d_V x * u_rep x ^ 2 = 0 := by
    have hweq := eq_of_four_terms hsol_v.2.2 hterm1 (by rw [hterm2, mul_zero]) hterm3 hterm4
    linarith
  have hdV_urep_ae0 : (fun x : ℝ^[N] ↦ d_V x * u_rep x ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (hnonneg.mono fun _ hx ↦ mul_nonneg hx (sq_nonneg _)) hdV_urep_int).mp hint_dV_zero
  have hzero_pos : 0 < volume {x : ℝ^[N] | u_rep x = 0} := by
    by_contra hle
    have hvol0 : volume {x : ℝ^[N] | u_rep x = 0} = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hae_ne : ∀ᵐ x : ℝ^[N], u_rep x ≠ 0 := by
      rw [ae_iff]; simpa only [not_not] using hvol0
    apply hne
    filter_upwards [hdV_urep_ae0, hae_ne] with x hx0 hxu
    change d_V x * u_rep x ^ 2 = 0 at hx0
    exact (mul_eq_zero.mp hx0).resolve_right (pow_ne_zero 2 hxu)
  have hlap_ae := weak_laplacian_ae_eq hp2 hV hu_cd hu_ae hgrad_ae hg_mem hg_wd hsol
  exact ⟨u_rep, g, hu_cd, hu_ae, fun i j ↦ ⟨hg_mem i j, hg_wd i j⟩, hg_symm, hzero_pos,
    fun x₀ _ hR ↦ weak_laplacian_local_bound hp2 hV hu_cd hlap_ae x₀ hR⟩

end MainVirial

end TauCeti
