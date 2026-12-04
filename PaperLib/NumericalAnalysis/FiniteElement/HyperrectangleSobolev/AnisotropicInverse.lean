module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.FacetGreen
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.PolyProjection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Anisotropic Side Trace and Polynomial Inverse Inequalities on Hyperrectangles

Establishes scale-exact anisotropic `L^2` side trace inequalities on nondegenerate planar open
rectangles `openBox a b` in `EuclideanSpace ℝ (Fin 2)` that depend solely on the transverse side
length `b (finTwoOther dir) - a (finTwoOther dir)` and the transverse weak partial derivative
`wkpPartialDeriv (finTwoOther dir) 0 u`, proves directional chain-rule scaling under
`boxAffineMap a b` together with anisotropic coordinate-polynomial inverse inequalities for weak
partial derivatives and `L^2` side traces without shape-regularity hypotheses, and establishes
exact scaling attainment on the nonzero constant polynomial `1` as well as sharpness theorems
refuting scale-free bounds.

## Main declarations
- `FiniteElement.norm_boxSideTrace_sq_le`, `FiniteElement.norm_boxSideTrace_le`,
  `FiniteElement.norm_boxSideTrace_sq_le_weighted`, `FiniteElement.norm_boxSideTrace_sq_le_scaled`
- `FiniteElement.partialDeriv_comp_boxAffineMap`,
  `FiniteElement.value_one_polyToWkp_eq_coordPolyLpMap`,
  `FiniteElement.norm_coordPolyLpMap_sq`, `FiniteElement.norm_wkpPartialDeriv_polyToWkp_sq`
- `FiniteElement.exists_anisotropicCoordPoly_deriv_le`,
  `FiniteElement.exists_anisotropicPoly_deriv_le`,
  `FiniteElement.exists_anisotropicCoordPoly_trace_le`,
  `FiniteElement.exists_anisotropicPoly_trace_le`
- `FiniteElement.const_one_mem_coordPolySubmodule`, `FiniteElement.constOneCoordPoly`,
  `FiniteElement.norm_coordPolyLpMap_constOneCoordPoly`,
  `FiniteElement.norm_coordPolyLpMap_constOneCoordPoly_pos`,
  `FiniteElement.norm_boxSideTrace_constOneCoordPoly`
- `FiniteElement.wkpPartialDeriv_polyToWkp_eq_zero_of_zero`,
  `FiniteElement.not_exists_scaleFree_anisotropicPoly_trace_le`,
  `FiniteElement.not_exists_scaleFree_anisotropicPoly_deriv_le`
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace FiniteElement

/-! ### Part 1: Scale-Exact 2D Anisotropic Side Trace Inequalities -/

section AnisotropicTrace

private theorem norm_lp_two_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ (2 : ℝ≥0∞) μ) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem integrable_lp_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ (2 : ℝ≥0∞) μ) :
    Integrable (fun x ↦ (f x) ^ 2) μ := by
  refine (MeasureTheory.L2.integrable_inner f f).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem integral_abs_mul_le_norm_mul_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ (2 : ℝ≥0∞) μ) :
    Integrable (fun x ↦ |f x| * |g x|) μ ∧
      ∫ x, |f x| * |g x| ∂μ ≤ ‖f‖ * ‖g‖ := by
  let af : Lp ℝ (2 : ℝ≥0∞) μ := |f|
  let ag : Lp ℝ (2 : ℝ≥0∞) μ := |g|
  have haf_norm : ‖af‖ = ‖f‖ := by
    refine (pow_left_inj₀ (norm_nonneg af) (norm_nonneg f) two_ne_zero).mp ?_
    rw [norm_lp_two_sq_eq_integral af, norm_lp_two_sq_eq_integral f]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs f] with x hx
    dsimp only [af]
    rw [hx, sq_abs]
  have hag_norm : ‖ag‖ = ‖g‖ := by
    refine (pow_left_inj₀ (norm_nonneg ag) (norm_nonneg g) two_ne_zero).mp ?_
    rw [norm_lp_two_sq_eq_integral ag, norm_lp_two_sq_eq_integral g]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs g] with x hx
    dsimp only [ag]
    rw [hx, sq_abs]
  have hae : (fun x ↦ ⟪(af : α → ℝ) x, (ag : α → ℝ) x⟫_ℝ) =ᵐ[μ] fun x ↦ |f x| * |g x| := by
    filter_upwards [Lp.coeFn_abs f, Lp.coeFn_abs g] with x hfx hgx
    dsimp only [af, ag]
    rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]
  have hint : Integrable (fun x ↦ |f x| * |g x|) μ :=
    (MeasureTheory.L2.integrable_inner af ag).congr hae
  refine ⟨hint, ?_⟩
  calc ∫ x, |f x| * |g x| ∂μ
      = ∫ x, ⟪(af : α → ℝ) x, (ag : α → ℝ) x⟫_ℝ ∂μ := integral_congr_ae hae.symm
    _ = ⟪af, ag⟫_ℝ := (MeasureTheory.L2.inner_def af ag).symm
    _ ≤ ‖af‖ * ‖ag‖ := real_inner_le_norm af ag
    _ = ‖f‖ * ‖g‖ := by rw [haf_norm, hag_norm]

private theorem integrableOn_openBox_of_continuous {n : ℕ} (a b : Fin n → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) :
    Integrable g (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin n)))) :=
  (hg.continuousOn.integrableOn_compact (isBounded_openBox a b).isCompact_closure).mono_set
    subset_closure

private theorem ite_bool_cancel_sub (upper : Bool) (A B : ℝ) :
    (if upper then (1 : ℝ) else 0) * A - (if upper then (0 : ℝ) else -1) * B =
      if upper then A else B := by
  cases upper <;> simp

private theorem ite_boxSideTrace_norm_sq {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (d : Fin 2) (u : TauCeti.Wkp volume (openBox a b) 2 1) (upper : Bool) :
    (if upper then ‖boxSideTrace hab d true u‖ ^ 2 else ‖boxSideTrace hab d false u‖ ^ 2) =
      ‖boxSideTrace hab d upper u‖ ^ 2 := by
  cases upper <;> rfl

private theorem norm_boxSideTrace_sq_le_core {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) {dir j : Fin 2} (hj : finTwoOther j = dir) (upper : Bool)
    (c : ℝ)
    (hcoeff_t : (b j - a j)⁻¹ * (b j - c) = if upper then 1 else 0)
    (hcoeff_f : (b j - a j)⁻¹ * (a j - c) = if upper then 0 else -1)
    (hc_bound : ∀ y : ℝ, a j < y → y < b j → |(b j - a j)⁻¹ * (y - c)| ≤ 1)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (u : TauCeti.Wkp volume (openBox a b) 2 1)
    (hv_ae : (TauCeti.Wkp.value 1 u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] (φ : EuclideanSpace ℝ (Fin 2) → ℝ))
    (htr_ae : ∀ side : Bool,
      boxSideTrace hab dir side u =ᵐ[volume.restrict (Ioo (a dir) (b dir))]
        fun t ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (boxSideEmbed a b dir side t)) :
    ‖boxSideTrace hab dir upper u‖ ^ 2 ≤
      (b j - a j)⁻¹ * ‖TauCeti.Wkp.value 1 u‖ ^ 2 +
        2 * ‖TauCeti.Wkp.value 1 u‖ *
          ‖TauCeti.Wkp.value 0 (wkpPartialDeriv j 0 u)‖ := by
  subst hj
  let d := finTwoOther j
  let h : ℝ := b j - a j
  let pj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ h⁻¹ * (pj x - c)
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ θ x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
  have hθ_smooth : ContDiff ℝ ∞ θ := contDiff_const.mul (pj.contDiff.sub contDiff_const)
  have hχ1 : ContDiff ℝ 1 χ := (hθ_smooth.mul φ.contDiff).of_le (by simp)
  have hχ_deriv : ∀ x : EuclideanSpace ℝ (Fin 2),
      PaperLib.Analysis.PDE.partialDeriv j χ x =
        h⁻¹ * (φ : _ → ℝ) x + θ x * PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x :=
    fun x ↦ by
    have hdθ_fun : HasFDerivAt (fun z ↦ h⁻¹ * (pj z - c)) (h⁻¹ • pj) x :=
      ((pj.hasFDerivAt (x := x)).sub_const c).const_smul h⁻¹
    have hdφ : HasFDerivAt (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (fderiv ℝ (φ : _ → ℝ) x) x :=
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hdχ : HasFDerivAt χ (θ x • fderiv ℝ (φ : _ → ℝ) x + (φ : _ → ℝ) x • (h⁻¹ • pj)) x :=
      hdθ_fun.mul hdφ
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, hdχ.fderiv]
    simp only [add_apply, smul_apply, pj, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul]
    rw [← PaperLib.Analysis.PDE.partialDeriv_apply]
    ring
  have hibp := setIntegral_openBox_partialDeriv_mul_add_mul_wkpPartialDeriv_sub hab u hχ1 j
  have hside : ∀ (side : Bool) (sval : ℝ),
      (if side then b j else a j) = sval →
      ∫ t in Ioo (a d) (b d),
          χ (boxSideEmbed a b d side t) * boxSideTrace hab d side u t =
        (h⁻¹ * (sval - c)) * ‖boxSideTrace hab d side u‖ ^ 2 :=
    fun side sval hsval ↦ by
      have hj_coord : ∀ t : ℝ, pj (boxSideEmbed a b d side t) = sval := fun t ↦ by
        rw [← hsval]
        simpa only [pj, PiLp.proj_apply, d, finTwoOther_finTwoOther] using
          boxSideEmbed_apply_finTwoOther a b d side t
      have hae : (fun t ↦ χ (boxSideEmbed a b d side t) * boxSideTrace hab d side u t)
          =ᵐ[volume.restrict (Ioo (a d) (b d))]
          fun t ↦ (h⁻¹ * (sval - c)) * (boxSideTrace hab d side u t) ^ 2 := by
        filter_upwards [htr_ae side] with t ht
        dsimp only [χ, θ]
        rw [hj_coord t, ht]
        ring
      rw [integral_congr_ae hae, integral_const_mul, norm_lp_two_sq_eq_integral]
  have hrhs :
      (∫ t in Ioo (a d) (b d),
          χ (boxSideEmbed a b d true t) * boxSideTrace hab d true u t) -
        (∫ t in Ioo (a d) (b d),
          χ (boxSideEmbed a b d false t) * boxSideTrace hab d false u t) =
        ‖boxSideTrace hab d upper u‖ ^ 2 := by
    have ht := hside true (b j) rfl
    have hf := hside false (a j) rfl
    have hct : h⁻¹ * (b j - c) = if upper then 1 else 0 := hcoeff_t
    have hcf : h⁻¹ * (a j - c) = if upper then 0 else -1 := hcoeff_f
    rw [ht, hf, hct, hcf]
    exact (ite_bool_cancel_sub upper (‖boxSideTrace hab d true u‖ ^ 2)
      (‖boxSideTrace hab d false u‖ ^ 2)).trans (ite_boxSideTrace_norm_sq hab d u upper)
  let v := TauCeti.Wkp.value 1 u
  let dv := TauCeti.Wkp.value 0 (wkpPartialDeriv j 0 u)
  have hdv_ae : (dv : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (openBox a b)]
      PaperLib.Analysis.PDE.partialDeriv j (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    value_wkpPartialDeriv_ae_of_contDiffOn j 0 u ((φ.contDiff.of_le (by simp)).contDiffOn) hv_ae
  have hθ_abs : ∀ x ∈ (openBox a b : Set (EuclideanSpace ℝ (Fin 2))), |θ x| ≤ 1 := fun x hx ↦ by
    have hxj := (mem_openBox_iff.mp hx) j
    exact hc_bound (x j) hxj.1 hxj.2
  let g_smooth : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    h⁻¹ * ((φ : _ → ℝ) x) ^ 2 +
      2 * (θ x * (φ : _ → ℝ) x * PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x)
  have hg_cont : Continuous g_smooth := by
    have hdφ_cont : Continuous (PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ)) :=
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv φ.contDiff (m := (0 : ℕ∞))
        (by simp) j).continuous
    exact (continuous_const.mul (φ.continuous.pow 2)).add
      (continuous_const.mul ((hθ_smooth.continuous.mul φ.continuous).mul hdφ_cont))
  have hlhs_ae : (fun x ↦ PaperLib.Analysis.PDE.partialDeriv j χ x * v x + χ x * dv x)
      =ᵐ[volume.restrict (openBox a b)] g_smooth := by
    filter_upwards [hv_ae, hdv_ae] with x hvx hdvx
    dsimp only [g_smooth, χ]
    rw [hχ_deriv x, hvx, hdvx]
    ring
  have hlhs_int : Integrable (fun x ↦ PaperLib.Analysis.PDE.partialDeriv j χ x * v x + χ x * dv x)
      (volume.restrict (openBox a b)) :=
    (integrableOn_openBox_of_continuous a b hg_cont).congr hlhs_ae.symm
  have hmaj_int : Integrable (fun x ↦ h⁻¹ * (v x) ^ 2 + 2 * (|v x| * |dv x|))
      (volume.restrict (openBox a b)) :=
    ((integrable_lp_two_sq v).const_mul h⁻¹).add
      ((integral_abs_mul_le_norm_mul_norm v dv).1.const_mul 2)
  have hle_ae : (fun x ↦ PaperLib.Analysis.PDE.partialDeriv j χ x * v x + χ x * dv x)
      ≤ᵐ[volume.restrict (openBox a b)]
      fun x ↦ h⁻¹ * (v x) ^ 2 + 2 * (|v x| * |dv x|) := by
    filter_upwards [hv_ae, hdv_ae,
      ae_restrict_mem (openBox a b).isOpen.measurableSet] with x hvx hdvx hxQ
    dsimp only [χ]
    rw [hχ_deriv x, hvx, hdvx]
    have hprod : θ x * (φ : _ → ℝ) x * PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x ≤
        |(φ : _ → ℝ) x| * |PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x| := by
      calc θ x * (φ : _ → ℝ) x * PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x
          ≤ |θ x * (φ : _ → ℝ) x * PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x| :=
            le_abs_self _
        _ = |θ x| * (|(φ : _ → ℝ) x| *
              |PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x|) := by
            rw [abs_mul, abs_mul, mul_assoc]
        _ ≤ 1 * (|(φ : _ → ℝ) x| * |PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x|) :=
            mul_le_mul_of_nonneg_right (hθ_abs x hxQ) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |(φ : _ → ℝ) x| * |PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x| := one_mul _
    have hrew :
        (h⁻¹ * (φ : _ → ℝ) x + θ x * PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x) *
            (φ : _ → ℝ) x +
          θ x * (φ : _ → ℝ) x * PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x =
        h⁻¹ * ((φ : _ → ℝ) x) ^ 2 +
          2 * (θ x * (φ : _ → ℝ) x * PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ) x) := by ring
    rw [hrew]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod zero_le_two)
  calc ‖boxSideTrace hab d upper u‖ ^ 2
      = ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
          (PaperLib.Analysis.PDE.partialDeriv j χ x * v x + χ x * dv x) := by
        rw [← hrhs]; exact hibp.symm
    _ ≤ ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
          (h⁻¹ * (v x) ^ 2 + 2 * (|v x| * |dv x|)) :=
        integral_mono_ae hlhs_int hmaj_int hle_ae
    _ = h⁻¹ * ‖v‖ ^ 2 +
          2 * ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))), |v x| * |dv x| := by
        rw [integral_add ((integrable_lp_two_sq v).const_mul h⁻¹)
            ((integral_abs_mul_le_norm_mul_norm v dv).1.const_mul 2),
          integral_const_mul, integral_const_mul, ← norm_lp_two_sq_eq_integral v]
    _ ≤ h⁻¹ * ‖v‖ ^ 2 + 2 * ‖v‖ * ‖dv‖ := by
        have hcs :=
          mul_le_mul_of_nonneg_left (integral_abs_mul_le_norm_mul_norm v dv).2 zero_le_two
        exact add_le_add le_rfl (hcs.trans_eq (mul_assoc _ _ _).symm)

private theorem norm_boxSideTrace_sq_le_of_contDiff_ae {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) {dir j : Fin 2} (hj : finTwoOther j = dir) (upper : Bool)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (u : TauCeti.Wkp volume (openBox a b) 2 1)
    (hv_ae : (TauCeti.Wkp.value 1 u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] (φ : EuclideanSpace ℝ (Fin 2) → ℝ))
    (htr_ae : ∀ side : Bool,
      boxSideTrace hab dir side u =ᵐ[volume.restrict (Ioo (a dir) (b dir))]
        fun t ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (boxSideEmbed a b dir side t)) :
    ‖boxSideTrace hab dir upper u‖ ^ 2 ≤
      (b j - a j)⁻¹ * ‖TauCeti.Wkp.value 1 u‖ ^ 2 +
        2 * ‖TauCeti.Wkp.value 1 u‖ *
          ‖TauCeti.Wkp.value 0 (wkpPartialDeriv j 0 u)‖ := by
  have hh_pos : 0 < b j - a j := sub_pos.mpr (hab j)
  have hh_ne : b j - a j ≠ 0 := hh_pos.ne'
  cases upper
  · refine norm_boxSideTrace_sq_le_core hab hj false (b j) ?_ ?_ ?_ φ u hv_ae htr_ae
    · simp
    · have hab_eq : a j - b j = -(b j - a j) := by ring
      rw [hab_eq, mul_neg, inv_mul_cancel₀ hh_ne]; rfl
    · intro y hy1 hy2
      rw [abs_mul, abs_of_pos (inv_pos.mpr hh_pos), abs_of_neg (sub_neg.mpr hy2)]
      exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hh_pos.le)).trans_eq
        (inv_mul_cancel₀ hh_ne)
  · refine norm_boxSideTrace_sq_le_core hab hj true (a j) ?_ ?_ ?_ φ u hv_ae htr_ae
    · rw [inv_mul_cancel₀ hh_ne]; rfl
    · simp
    · intro y hy1 hy2
      rw [abs_mul, abs_of_pos (inv_pos.mpr hh_pos), abs_of_pos (sub_pos.mpr hy1)]
      exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hh_pos.le)).trans_eq
        (inv_mul_cancel₀ hh_ne)

/-- Scale-exact multiplicative-additive `L^2` side trace inequality on a 2D open rectangle
  `openBox a b`, depending solely on the transverse side length `b (finTwoOther dir) -
  a (finTwoOther dir)` and transverse weak derivative `wkpPartialDeriv (finTwoOther dir) 0 u`. -/
theorem norm_boxSideTrace_sq_le {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) (upper : Bool) (u : TauCeti.Wkp volume (openBox a b) 2 1) :
    ‖boxSideTrace hab dir upper u‖ ^ 2 ≤
      (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ * ‖TauCeti.Wkp.value 1 u‖ ^ 2 +
        2 * ‖TauCeti.Wkp.value 1 u‖ *
          ‖TauCeti.Wkp.value 0 (wkpPartialDeriv (finTwoOther dir) 0 u)‖ := by
  let j := finTwoOther dir
  let L_tr := boxSideTrace hab dir upper
  let L_val := TauCeti.Wkp.valueL (mu := volume) (Omega := openBox a b) (p := 2) 1
  let L_der := (TauCeti.Wkp.valueL (mu := volume) (Omega := openBox a b) (p := 2) 0).comp
    (wkpPartialDerivL (U := openBox a b) j 0)
  have hcont_lhs : Continuous fun w : TauCeti.Wkp volume (openBox a b) 2 1 ↦
      ‖boxSideTrace hab dir upper w‖ ^ 2 :=
    (continuous_norm.comp L_tr.continuous).pow 2
  have hcont_val : Continuous fun w : TauCeti.Wkp volume (openBox a b) 2 1 ↦
      ‖TauCeti.Wkp.value 1 w‖ := by
    have hEq : (fun w : TauCeti.Wkp volume (openBox a b) 2 1 ↦
        ‖TauCeti.Wkp.value 1 w‖) = fun w ↦ ‖L_val w‖ := by
      ext w
      rw [TauCeti.Wkp.valueL_apply]
    rw [hEq]
    exact continuous_norm.comp L_val.continuous
  have hcont_der : Continuous fun w : TauCeti.Wkp volume (openBox a b) 2 1 ↦
      ‖TauCeti.Wkp.value 0 (wkpPartialDeriv j 0 w)‖ := by
    have hEq : (fun w : TauCeti.Wkp volume (openBox a b) 2 1 ↦
        ‖TauCeti.Wkp.value 0 (wkpPartialDeriv j 0 w)‖) = fun w ↦ ‖L_der w‖ := by
      ext w
      have h0 : L_der w = TauCeti.Wkp.value 0 (wkpPartialDeriv j 0 w) := by
        change (TauCeti.Wkp.valueL (mu := volume) (Omega := openBox a b) (p := 2) 0)
          (wkpPartialDerivL (U := openBox a b) j 0 w) = _
        rw [TauCeti.Wkp.valueL_apply, wkpPartialDerivL_apply]
      rw [h0]
    rw [hEq]
    exact continuous_norm.comp L_der.continuous
  have hcont_rhs : Continuous fun w : TauCeti.Wkp volume (openBox a b) 2 1 ↦
      (b j - a j)⁻¹ * ‖TauCeti.Wkp.value 1 w‖ ^ 2 +
        2 * ‖TauCeti.Wkp.value 1 w‖ *
          ‖TauCeti.Wkp.value 0 (wkpPartialDeriv j 0 w)‖ :=
    (continuous_const.mul (hcont_val.pow 2)).add ((continuous_const.mul hcont_val).mul hcont_der)
  refine DenseRange.induction_on (denseRange_restrictL_ofTestFunctionₗ_openBox a b) u
    (isClosed_le hcont_lhs hcont_rhs) fun φ ↦ ?_
  let uφ := TauCeti.W1p.restrictL (le_top : openBox a b ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hv : (TauCeti.Wkp.value 1 uφ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    rw [TauCeti.Wkp.value_one uφ]
    exact TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top φ
  have htr : ∀ side : Bool,
      boxSideTrace hab dir side uφ =ᵐ[volume.restrict (Ioo (a dir) (b dir))]
        fun t ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (boxSideEmbed a b dir side t) :=
    fun side ↦ boxSideTrace_ae_eq_of_continuousOn hab dir side φ.continuous.continuousOn
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top φ)
  exact norm_boxSideTrace_sq_le_of_contDiff_ae hab (finTwoOther_finTwoOther dir) upper φ uφ hv htr

/-- Scale-exact root-form `L^2` side trace inequality on `openBox a b` in `ℝ²`. -/
theorem norm_boxSideTrace_le {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) (upper : Bool) (u : TauCeti.Wkp volume (openBox a b) 2 1) :
    ‖boxSideTrace hab dir upper u‖ ≤
      (b (finTwoOther dir) - a (finTwoOther dir)) ^ (-(1 / 2 : ℝ)) *
          ‖TauCeti.Wkp.value 1 u‖ +
        (b (finTwoOther dir) - a (finTwoOther dir)) ^ (1 / 2 : ℝ) *
          ‖TauCeti.Wkp.value 0 (wkpPartialDeriv (finTwoOther dir) 0 u)‖ := by
  set h : ℝ := b (finTwoOther dir) - a (finTwoOther dir)
  have hh_pos : 0 < h := sub_pos.mpr (hab (finTwoOther dir))
  set A : ℝ := ‖TauCeti.Wkp.value 1 u‖
  set B : ℝ := ‖TauCeti.Wkp.value 0 (wkpPartialDeriv (finTwoOther dir) 0 u)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have h1 : 0 ≤ h ^ (-(1 / 2 : ℝ)) * A := mul_nonneg (Real.rpow_nonneg hh_pos.le _) hA
  have h2 : 0 ≤ h ^ (1 / 2 : ℝ) * B := mul_nonneg (Real.rpow_nonneg hh_pos.le _) hB
  refine le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg h1 h2) ?_
  have hsq1 : (h ^ (-(1 / 2 : ℝ))) ^ 2 = h⁻¹ := by
    rw [← Real.rpow_natCast (h ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hh_pos.le]
    norm_num
    exact Real.rpow_neg_one h
  have hprod : h ^ (-(1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hh_pos]
    norm_num
  have hexp : (h ^ (-(1 / 2 : ℝ)) * A + h ^ (1 / 2 : ℝ) * B) ^ 2 =
      h⁻¹ * A ^ 2 + 2 * A * B + (h ^ (1 / 2 : ℝ) * B) ^ 2 := by
    calc (h ^ (-(1 / 2 : ℝ)) * A + h ^ (1 / 2 : ℝ) * B) ^ 2
        = (h ^ (-(1 / 2 : ℝ))) ^ 2 * A ^ 2 +
            2 * (h ^ (-(1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ)) * A * B +
            (h ^ (1 / 2 : ℝ) * B) ^ 2 := by ring
      _ = h⁻¹ * A ^ 2 + 2 * A * B + (h ^ (1 / 2 : ℝ) * B) ^ 2 := by rw [hsq1, hprod, mul_one]
  rw [hexp]
  exact (norm_boxSideTrace_sq_le hab dir upper u).trans
    (le_add_of_nonneg_right (sq_nonneg (h ^ (1 / 2 : ℝ) * B)))

/-- Parameterized Young-inequality form of the squared `L^2` side trace bound on `openBox a b`
  for any `0 < ε`. -/
theorem norm_boxSideTrace_sq_le_weighted {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) (upper : Bool) (u : TauCeti.Wkp volume (openBox a b) 2 1)
    {ε : ℝ} (hε : 0 < ε) :
    ‖boxSideTrace hab dir upper u‖ ^ 2 ≤
      ((b (finTwoOther dir) - a (finTwoOther dir))⁻¹ + ε⁻¹) * ‖TauCeti.Wkp.value 1 u‖ ^ 2 +
        ε * ‖TauCeti.Wkp.value 0 (wkpPartialDeriv (finTwoOther dir) 0 u)‖ ^ 2 := by
  set A := ‖TauCeti.Wkp.value 1 u‖
  set B := ‖TauCeti.Wkp.value 0 (wkpPartialDeriv (finTwoOther dir) 0 u)‖
  have hε_ne : ε ≠ 0 := hε.ne'
  have hyoung : 2 * A * B ≤ ε⁻¹ * A ^ 2 + ε * B ^ 2 := by
    have hsq : 0 ≤ ε⁻¹ * (A - ε * B) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _)
    have hexp : ε⁻¹ * A ^ 2 + ε * B ^ 2 - 2 * A * B = ε⁻¹ * (A - ε * B) ^ 2 := by
      field_simp [hε_ne]; ring
    linarith
  linarith [norm_boxSideTrace_sq_le hab dir upper u, hyoung]

/-- Anisotropic `L^2` side trace bound with balanced transverse length weight
  `ε = b (finTwoOther dir) - a (finTwoOther dir)`. -/
theorem norm_boxSideTrace_sq_le_scaled {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) (upper : Bool) (u : TauCeti.Wkp volume (openBox a b) 2 1) :
    ‖boxSideTrace hab dir upper u‖ ^ 2 ≤
      2 * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ * ‖TauCeti.Wkp.value 1 u‖ ^ 2 +
        (b (finTwoOther dir) - a (finTwoOther dir)) *
          ‖TauCeti.Wkp.value 0 (wkpPartialDeriv (finTwoOther dir) 0 u)‖ ^ 2 := by
  have hh_pos : 0 < b (finTwoOther dir) - a (finTwoOther dir) :=
    sub_pos.mpr (hab (finTwoOther dir))
  simpa only [← two_mul, mul_assoc] using
    norm_boxSideTrace_sq_le_weighted hab dir upper u hh_pos

end AnisotropicTrace

/-! ### Part 2: Directional Chain Rule and Anisotropic Polynomial Inverse Inequalities -/

section AnisotropicPolyInverse

/-- Coordinate partial derivative chain rule under precomposition with `boxAffineMap a b`. -/
theorem partialDeriv_comp_boxAffineMap {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    (dir : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    PaperLib.Analysis.PDE.partialDeriv dir (fun z ↦ f (boxAffineMap a b z)) x =
      (b dir - a dir) * PaperLib.Analysis.PDE.partialDeriv dir f (boxAffineMap a b x) := by
  have haff_fd : HasFDerivAt (boxAffineMap a b) (boxAffineMap a b).contLinear x :=
    (boxAffineMap a b).hasFDerivAt
  have hcomp_fd := ((hf (boxAffineMap a b x)).hasFDerivAt).comp x haff_fd
  have hcont_eq : (boxAffineMap a b).contLinear =
      (boxLinearEquiv hab : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    ext z i
    have h1 := ((boxAffineMap a b).map_vadd x z)
    rw [vadd_eq_add, vadd_eq_add] at h1
    have h1' : (boxAffineMap a b).contLinear z =
        boxAffineMap a b (z + x) - boxAffineMap a b x :=
      eq_sub_iff_add_eq.mpr h1.symm
    rw [h1', PiLp.sub_apply, boxAffineMap_apply, boxAffineMap_apply, PiLp.add_apply]
    change (a i + (b i - a i) * (z i + x i)) - (a i + (b i - a i) * x i) =
      boxLinearEquiv hab z i
    rw [boxLinearEquiv_apply]
    ring
  have hsingle : (boxAffineMap a b).contLinear (EuclideanSpace.single dir (1 : ℝ)) =
      (b dir - a dir) • EuclideanSpace.single dir (1 : ℝ) := by
    rw [hcont_eq]
    ext i
    change boxLinearEquiv hab (EuclideanSpace.single dir (1 : ℝ)) i = _
    rw [boxLinearEquiv_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, show (fun z ↦ f (boxAffineMap a b z)) =
      f ∘ fun z ↦ boxAffineMap a b z from rfl, hcomp_fd.fderiv, ContinuousLinearMap.comp_apply,
    hsingle, map_smul, smul_eq_mul, ← PaperLib.Analysis.PDE.partialDeriv_apply]

/-- Equality in `L^2(openBox a b)` between `Wkp.value 1 (polyToWkp ... 1 q)` and
  `coordPolyLpMap a b p q`. -/
theorem value_one_polyToWkp_eq_coordPolyLpMap {n : ℕ} (a b : Fin n → ℝ) (p : Fin n → ℕ)
    (q : coordPolySubmodule p) :
    TauCeti.Wkp.value 1 (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q) =
      coordPolyLpMap a b p q := by
  rw [coordPolyLpMap_apply]
  exact Lp.ext ((value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 1 q).trans
    (value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 0 q).symm)

/-- Integral formula for the squared `L^2(openBox a b)` norm of `coordPolyLpMap a b p q`. -/
theorem norm_coordPolyLpMap_sq {n : ℕ} (a b : Fin n → ℝ) (p : Fin n → ℕ)
    (q : coordPolySubmodule p) :
    ‖coordPolyLpMap a b p q‖ ^ 2 =
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin n))), (q.1 x) ^ 2 := by
  rw [norm_lp_two_sq_eq_integral, coordPolyLpMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 0 q] with x hx
  rw [hx]

/-- Integral formula for the squared `L^2(openBox a b)` norm of a coordinate weak derivative of
  `polyToWkp (openBox a b) _ 1 q`. -/
theorem norm_wkpPartialDeriv_polyToWkp_sq {n : ℕ} (a b : Fin n → ℝ) {p : Fin n → ℕ}
    (dir : Fin n) (q : coordPolySubmodule p) :
    ‖TauCeti.Wkp.value 0
        (wkpPartialDeriv dir 0 (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q))‖ ^ 2 =
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin n))),
        (PaperLib.Analysis.PDE.partialDeriv dir q.1 x) ^ 2 := by
  rw [norm_lp_two_sq_eq_integral]
  have hq_smooth : ContDiffOn ℝ (0 + 1) q.1 (openBox a b) :=
    ((contDiff_of_mem_coordPolySubmodule q.2).of_le (by simp)).contDiffOn
  have hae := value_wkpPartialDeriv_ae_of_contDiffOn dir 0
    (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q) hq_smooth
    (value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 1 q)
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]

/-- General anisotropic coordinate-polynomial derivative inverse inequality on `openBox a b` in
  `ℝ^n` without aspect-ratio assumptions:
  `‖∂_{dir} q‖_{L^2(Q)} ≤ C (b dir - a dir)⁻¹ ‖q‖_{L^2(Q)}`. -/
theorem exists_anisotropicCoordPoly_deriv_le {n : ℕ} (p : Fin n → ℕ) :
    ∃ C > 0, ∀ {a b : Fin n → ℝ} (_hab : ∀ i, a i < b i) (dir : Fin n)
      (q : coordPolySubmodule p),
      ‖TauCeti.Wkp.value 0
          (wkpPartialDeriv dir 0 (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q))‖ ≤
        C * (b dir - a dir)⁻¹ * ‖coordPolyLpMap a b p q‖ := by
  obtain ⟨C₀, hC₀_pos, hinv0⟩ := exists_poly_inverse_ineq_unit_cube p 1
  refine ⟨C₀, hC₀_pos, fun {a b} hab dir q ↦ ?_⟩
  let Q₀ := openBox (0 : Fin n → ℝ) (1 : Fin n → ℝ)
  let qhat : coordPolySubmodule p :=
    ⟨fun x ↦ q.1 (boxAffineMap a b x), comp_boxAffineMap_mem_coordPolySubmodule a b q.2⟩
  let u₀ := polyToWkp Q₀ (isBounded_openBox 0 1) 1 qhat
  have hh_pos : 0 < b dir - a dir := sub_pos.mpr (hab dir)
  have hh_ne : b dir - a dir ≠ 0 := hh_pos.ne'
  have hJ_pos : 0 < ∏ i : Fin n, (b i - a i) := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  have hu₀_deriv :
      ‖TauCeti.Wkp.value 0 (wkpPartialDeriv dir 0 u₀)‖ ≤ C₀ * ‖coordPolyLpMap 0 1 p qhat‖ := by
    calc ‖TauCeti.Wkp.value 0 (wkpPartialDeriv dir 0 u₀)‖
        = sobolevSeminorm Q₀ 0 0 le_rfl (wkpPartialDeriv dir 0 u₀) :=
          (sobolevSeminorm_zero_order Q₀ 0 le_rfl _).symm
      _ ≤ sobolevSeminorm Q₀ 1 1 le_rfl u₀ :=
          sobolevSeminorm_wkpPartialDeriv_le dir le_rfl u₀
      _ ≤ C₀ * sobolevSeminorm Q₀ 0 1 (Nat.zero_le 1) u₀ := hinv0 qhat
      _ = C₀ * ‖coordPolyLpMap 0 1 p qhat‖ := by
          rw [sobolevSeminorm_zero_order, value_one_polyToWkp_eq_coordPolyLpMap]
  have hu₀_sq : ∫ x in (Q₀ : Set (EuclideanSpace ℝ (Fin n))),
        (PaperLib.Analysis.PDE.partialDeriv dir qhat.1 x) ^ 2 ≤
      C₀ ^ 2 * ∫ x in (Q₀ : Set (EuclideanSpace ℝ (Fin n))), (qhat.1 x) ^ 2 := by
    rw [← norm_wkpPartialDeriv_polyToWkp_sq 0 1 dir qhat, ← norm_coordPolyLpMap_sq 0 1 p qhat,
      ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hu₀_deriv 2
  have hq_diff : Differentiable ℝ q.1 :=
    (contDiff_of_mem_coordPolySubmodule q.2).differentiable (by simp)
  have hchain : ∀ x : EuclideanSpace ℝ (Fin n),
      (PaperLib.Analysis.PDE.partialDeriv dir q.1 (boxAffineMap a b x)) ^ 2 =
        ((b dir - a dir)⁻¹) ^ 2 *
          (PaperLib.Analysis.PDE.partialDeriv dir qhat.1 x) ^ 2 := fun x ↦ by
    have hpd := partialDeriv_comp_boxAffineMap hab hq_diff dir x
    change PaperLib.Analysis.PDE.partialDeriv dir qhat.1 x =
      (b dir - a dir) * PaperLib.Analysis.PDE.partialDeriv dir q.1 (boxAffineMap a b x) at hpd
    have hinv_pd : PaperLib.Analysis.PDE.partialDeriv dir q.1 (boxAffineMap a b x) =
        (b dir - a dir)⁻¹ * PaperLib.Analysis.PDE.partialDeriv dir qhat.1 x := by
      rw [hpd, ← mul_assoc, inv_mul_cancel₀ hh_ne, one_mul]
    rw [hinv_pd, mul_pow]
  have hrhs_nonneg : 0 ≤ C₀ * (b dir - a dir)⁻¹ * ‖coordPolyLpMap a b p q‖ :=
    mul_nonneg (mul_nonneg hC₀_pos.le (inv_nonneg.mpr hh_pos.le)) (norm_nonneg _)
  refine le_of_pow_le_pow_left₀ two_ne_zero hrhs_nonneg ?_
  rw [norm_wkpPartialDeriv_polyToWkp_sq a b dir q,
    setIntegral_openBox_eq_mul_zero_one hab
      (fun y ↦ (PaperLib.Analysis.PDE.partialDeriv dir q.1 y) ^ 2),
    mul_pow, mul_pow, norm_coordPolyLpMap_sq a b p q,
    setIntegral_openBox_eq_mul_zero_one hab (fun y ↦ (q.1 y) ^ 2)]
  simp_rw [hchain]
  rw [integral_const_mul]
  calc (∏ i : Fin n, (b i - a i)) *
        (((b dir - a dir)⁻¹) ^ 2 *
          ∫ x in (Q₀ : Set (EuclideanSpace ℝ (Fin n))),
            (PaperLib.Analysis.PDE.partialDeriv dir qhat.1 x) ^ 2)
      ≤ (∏ i : Fin n, (b i - a i)) *
          (((b dir - a dir)⁻¹) ^ 2 *
            (C₀ ^ 2 * ∫ x in (Q₀ : Set (EuclideanSpace ℝ (Fin n))), (qhat.1 x) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu₀_sq (sq_nonneg _)) hJ_pos.le
    _ = C₀ ^ 2 * ((b dir - a dir)⁻¹) ^ 2 *
          ((∏ i : Fin n, (b i - a i)) *
            ∫ x in (Q₀ : Set (EuclideanSpace ℝ (Fin n))), (qhat.1 x) ^ 2) := by ring

/-- Anisotropic polynomial derivative inverse inequality on 2D open rectangles `openBox a b` for
  uniform tensor-product degree `k`. -/
theorem exists_anisotropicPoly_deriv_le (k : ℕ) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (_hab : ∀ i, a i < b i) (dir : Fin 2)
      (q : coordPolySubmodule (fun _ : Fin 2 ↦ k)),
      ‖TauCeti.Wkp.value 0
          (wkpPartialDeriv dir 0 (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q))‖ ≤
        C * (b dir - a dir)⁻¹ * ‖coordPolyLpMap a b (fun _ : Fin 2 ↦ k) q‖ :=
  exists_anisotropicCoordPoly_deriv_le (fun _ : Fin 2 ↦ k)

/-- General anisotropic coordinate-polynomial `L^2` side trace inverse inequality on 2D open
  rectangles `openBox a b` for arbitrary coordinate degree vector `p : Fin 2 → ℕ`. -/
theorem exists_anisotropicCoordPoly_trace_le (p : Fin 2 → ℕ) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (q : coordPolySubmodule p),
      ‖boxSideTrace hab dir upper (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q)‖ ≤
        C * (b (finTwoOther dir) - a (finTwoOther dir)) ^ (-(1 / 2 : ℝ)) *
          ‖coordPolyLpMap a b p q‖ := by
  obtain ⟨C₁, hC₁_pos, hderiv⟩ := exists_anisotropicCoordPoly_deriv_le p
  refine ⟨1 + C₁, by linarith, fun {a b} hab dir upper q ↦ ?_⟩
  let u := polyToWkp (openBox a b) (isBounded_openBox a b) 1 q
  set j := finTwoOther dir
  set h := b j - a j
  have hh_pos : 0 < h := sub_pos.mpr (hab j)
  have htr := norm_boxSideTrace_le hab dir upper u
  have hd := hderiv hab j q
  have hval : ‖TauCeti.Wkp.value 1 u‖ = ‖coordPolyLpMap a b p q‖ := by
    rw [value_one_polyToWkp_eq_coordPolyLpMap]
  have hrpow : h ^ (1 / 2 : ℝ) * h⁻¹ = h ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one h, ← Real.rpow_add hh_pos]
    norm_num
  calc ‖boxSideTrace hab dir upper u‖
      ≤ h ^ (-(1 / 2 : ℝ)) * ‖TauCeti.Wkp.value 1 u‖ +
          h ^ (1 / 2 : ℝ) * ‖TauCeti.Wkp.value 0 (wkpPartialDeriv j 0 u)‖ := htr
    _ ≤ h ^ (-(1 / 2 : ℝ)) * ‖coordPolyLpMap a b p q‖ +
          h ^ (1 / 2 : ℝ) * (C₁ * h⁻¹ * ‖coordPolyLpMap a b p q‖) := by
        rw [hval]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hh_pos.le _))
    _ = h ^ (-(1 / 2 : ℝ)) * ‖coordPolyLpMap a b p q‖ +
          C₁ * (h ^ (1 / 2 : ℝ) * h⁻¹) * ‖coordPolyLpMap a b p q‖ := by ring
    _ = (1 + C₁) * h ^ (-(1 / 2 : ℝ)) * ‖coordPolyLpMap a b p q‖ := by
        rw [hrpow]; ring

/-- Anisotropic polynomial `L^2` side trace inverse inequality on 2D open rectangles `openBox a b`
  for uniform tensor-product degree `k`. -/
theorem exists_anisotropicPoly_trace_le (k : ℕ) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (q : coordPolySubmodule (fun _ : Fin 2 ↦ k)),
      ‖boxSideTrace hab dir upper (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q)‖ ≤
        C * (b (finTwoOther dir) - a (finTwoOther dir)) ^ (-(1 / 2 : ℝ)) *
          ‖coordPolyLpMap a b (fun _ : Fin 2 ↦ k) q‖ :=
  exists_anisotropicCoordPoly_trace_le (fun _ : Fin 2 ↦ k)

end AnisotropicPolyInverse

/-! ### Part 3: Constant-Polynomial Equality and Anisotropic Scaling Sharpness -/

section ScalingSharpness

/-- Constant function `1` belongs to `coordPolySubmodule p` for every degree vector `p`. -/
theorem const_one_mem_coordPolySubmodule {n : ℕ} (p : Fin n → ℕ) :
    (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) ∈ coordPolySubmodule p := by
  have h1 : (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) = monomialFun (0 : Fin n → ℕ) := by
    ext x
    simp [monomialFun_def]
  rw [h1]
  exact monomialFun_mem_coordPolySubmodule fun _ ↦ Nat.zero_le _

/-- Canonical unit constant polynomial `1` packaged as an element of `coordPolySubmodule p`. -/
def constOneCoordPoly {n : ℕ} (p : Fin n → ℕ) : coordPolySubmodule p :=
  ⟨fun _ ↦ 1, const_one_mem_coordPolySubmodule p⟩

/-- Pointwise evaluation of `constOneCoordPoly p` equals `1`. -/
@[simp, grind =]
theorem constOneCoordPoly_apply {n : ℕ} (p : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (constOneCoordPoly p).1 x = 1 := by rfl

/-- Exact `L^2(openBox a b)` norm of `constOneCoordPoly p` on a nondegenerate 2D rectangle. -/
theorem norm_coordPolyLpMap_constOneCoordPoly {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (p : Fin 2 → ℕ) :
    ‖coordPolyLpMap a b p (constOneCoordPoly p)‖ =
      ((b 0 - a 0) * (b 1 - a 1)) ^ (1 / 2 : ℝ) := by
  have h0 : 0 < b 0 - a 0 := sub_pos.mpr (hab 0)
  have h1 : 0 < b 1 - a 1 := sub_pos.mpr (hab 1)
  have harea : 0 ≤ (b 0 - a 0) * (b 1 - a 1) := mul_nonneg h0.le h1.le
  refine (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg harea _) two_ne_zero).mp ?_
  rw [norm_coordPolyLpMap_sq]
  simp only [constOneCoordPoly_apply, one_pow, setIntegral_const, smul_eq_mul, mul_one]
  rw [Measure.real, volume_openBox_of_le (fun i ↦ (hab i).le), Fin.prod_univ_two,
    ENNReal.toReal_ofReal harea, ← Real.rpow_natCast _ 2, ← Real.rpow_mul harea]
  norm_num

/-- Positivity of `‖coordPolyLpMap a b p (constOneCoordPoly p)‖` on any nondegenerate 2D box. -/
theorem norm_coordPolyLpMap_constOneCoordPoly_pos {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (p : Fin 2 → ℕ) :
    0 < ‖coordPolyLpMap a b p (constOneCoordPoly p)‖ := by
  rw [norm_coordPolyLpMap_constOneCoordPoly hab p]
  exact Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr (hab 0)) (sub_pos.mpr (hab 1))) _

/-- Exact anisotropic scaling equality on the nonzero constant polynomial `constOneCoordPoly p`:
  the side trace norm equals `(b (finTwoOther dir) - a (finTwoOther dir)) ^ (-1/2)` times the
  element `L^2` norm, attaining `norm_boxSideTrace_le` with equality. -/
theorem norm_boxSideTrace_constOneCoordPoly {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) (upper : Bool) (p : Fin 2 → ℕ) :
    ‖boxSideTrace hab dir upper
        (polyToWkp (openBox a b) (isBounded_openBox a b) 1 (constOneCoordPoly p))‖ =
      (b (finTwoOther dir) - a (finTwoOther dir)) ^ (-(1 / 2 : ℝ)) *
        ‖coordPolyLpMap a b p (constOneCoordPoly p)‖ := by
  set j := finTwoOther dir
  have hd_pos : 0 < b dir - a dir := sub_pos.mpr (hab dir)
  have hj_pos : 0 < b j - a j := sub_pos.mpr (hab j)
  have hrhs_nonneg : 0 ≤ (b j - a j) ^ (-(1 / 2 : ℝ)) *
      ‖coordPolyLpMap a b p (constOneCoordPoly p)‖ :=
    mul_nonneg (Real.rpow_nonneg hj_pos.le _) (norm_nonneg _)
  refine (pow_left_inj₀ (norm_nonneg _) hrhs_nonneg two_ne_zero).mp ?_
  have hval1 : TauCeti.W1p.value (polyToWkp (openBox a b) (isBounded_openBox a b) 1
      (constOneCoordPoly p)) =ᵐ[volume.restrict (openBox a b)] fun _ ↦ (1 : ℝ) := by
    rw [← TauCeti.Wkp.value_one]
    exact value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 1 (constOneCoordPoly p)
  have htr_ae := boxSideTrace_ae_eq_of_continuousOn hab dir upper
    (f := fun _ ↦ (1 : ℝ)) continuousOn_const hval1
  have hlhs_sq : ‖boxSideTrace hab dir upper
      (polyToWkp (openBox a b) (isBounded_openBox a b) 1 (constOneCoordPoly p))‖ ^ 2 =
      b dir - a dir := by
    rw [norm_lp_two_sq_eq_integral]
    have hae_sq : (fun t ↦ (boxSideTrace hab dir upper
        (polyToWkp (openBox a b) (isBounded_openBox a b) 1 (constOneCoordPoly p)) t) ^ 2)
        =ᵐ[volume.restrict (Ioo (a dir) (b dir))] fun _ ↦ (1 : ℝ) := by
      filter_upwards [htr_ae] with t ht
      rw [ht, one_pow]
    rw [integral_congr_ae hae_sq, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal hd_pos.le]
  have hrpow_sq : ((b j - a j) ^ (-(1 / 2 : ℝ))) ^ 2 = (b j - a j)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hj_pos.le]
    norm_num
    exact Real.rpow_neg_one (b j - a j)
  have hprod_area : (b 0 - a 0) * (b 1 - a 1) = (b dir - a dir) * (b j - a j) := by
    fin_cases dir <;> simp [j, mul_comm]
  rw [hlhs_sq, mul_pow, hrpow_sq, norm_coordPolyLpMap_sq]
  simp only [constOneCoordPoly_apply, one_pow, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, volume_openBox_of_le (fun i ↦ (hab i).le), Fin.prod_univ_two]
  rw [ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr (hab 0)).le (sub_pos.mpr (hab 1)).le),
    hprod_area]
  field_simp [hj_pos.ne']

/-- Sharpness of the transverse `(b (finTwoOther dir) - a (finTwoOther dir)) ^ (-1/2)` factor
  in `exists_anisotropicPoly_trace_le`: no scale-free constant `C` can bound the `L^2` side trace
  norm uniformly across nondegenerate 2D rectangles, even for `k = 0`. -/
theorem not_exists_scaleFree_anisotropicPoly_trace_le (k : ℕ) (dir : Fin 2) (upper : Bool) :
    ¬ ∃ C : ℝ, ∀ (a b : Fin 2 → ℝ) (hab : ∀ i, a i < b i)
      (q : coordPolySubmodule (fun _ : Fin 2 ↦ k)),
      ‖boxSideTrace hab dir upper
          (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q)‖ ≤
        C * ‖coordPolyLpMap a b (fun _ : Fin 2 ↦ k) q‖ := by
  rintro ⟨C, hC⟩
  let M : ℝ := max C 1 + 1
  have hM_pos : 0 < M := by positivity
  have hM_gt : C < M := lt_of_le_of_lt (le_max_left C 1) (lt_add_one _)
  let h : ℝ := M⁻¹ ^ 2
  have hh_pos : 0 < h := by positivity
  let a : Fin 2 → ℝ := 0
  let b : Fin 2 → ℝ := fun i ↦ if i = dir then 1 else h
  have hab : ∀ i : Fin 2, a i < b i := fun i ↦ by
    dsimp only [a, b, Pi.zero_apply]
    split_ifs
    · exact zero_lt_one
    · exact hh_pos
  let p : Fin 2 → ℕ := fun _ ↦ k
  let q := constOneCoordPoly p
  have hle := hC a b hab q
  have heq := norm_boxSideTrace_constOneCoordPoly hab dir upper p
  have hnorm_pos := norm_coordPolyLpMap_constOneCoordPoly_pos hab p
  have hj_len : b (finTwoOther dir) - a (finTwoOther dir) = h := by
    simp [a, b, finTwoOther_ne dir]
  have hrpow : h ^ (-(1 / 2 : ℝ)) = M := by
    dsimp only [h]
    rw [← Real.rpow_natCast M⁻¹ 2, ← Real.rpow_mul (inv_nonneg.mpr hM_pos.le)]
    norm_num
    rw [Real.rpow_neg_one, inv_inv]
  rw [heq, hj_len, hrpow] at hle
  have hMC : M ≤ C := le_of_mul_le_mul_right hle hnorm_pos
  linarith

/-- For constant-degree polynomials `coordPolySubmodule 0`, every coordinate weak partial
  derivative vanishes identically. -/
theorem wkpPartialDeriv_polyToWkp_eq_zero_of_zero {n : ℕ} (a b : Fin n → ℝ) (dir : Fin n)
    (q : coordPolySubmodule (0 : Fin n → ℕ)) :
    wkpPartialDeriv dir 0 (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q) = 0 := by
  have hq_const : ∃ c : ℝ, q.1 = fun _ ↦ c := by
    have hmem := q.2
    have hconst : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        f ∈ coordPolySubmodule (0 : Fin n → ℕ) → ∃ c : ℝ, f = fun _ ↦ c := by
      intro f hf
      rw [coordPolySubmodule_def] at hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro g ⟨α, hα, rfl⟩
        have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hα i)
        subst hα0
        exact ⟨1, funext fun x ↦ by simp [monomialFun_def]⟩
      · exact ⟨0, rfl⟩
      · rintro f₁ f₂ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, rfl⟩
      · rintro r f₁ _ ⟨c, rfl⟩
        exact ⟨r * c, rfl⟩
    exact hconst q.1 hmem
  obtain ⟨c, hc⟩ := hq_const
  apply TauCeti.Wkp.ext 0
  apply Lp.ext
  have hq_smooth : ContDiffOn ℝ (0 + 1) q.1 (openBox a b) :=
    ((contDiff_of_mem_coordPolySubmodule q.2).of_le (by simp)).contDiffOn
  have hae := value_wkpPartialDeriv_ae_of_contDiffOn dir 0
    (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q) hq_smooth
    (value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) 1 q)
  have hzero_ae : (TauCeti.Wkp.value 0 (0 : TauCeti.Wkp volume (openBox a b) 2 0) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (openBox a b)] fun _ ↦ (0 : ℝ) := by
    rw [TauCeti.Wkp.value_zero]
    exact Lp.coeFn_zero ℝ 2 _
  have hpd_zero : PaperLib.Analysis.PDE.partialDeriv dir q.1 = fun _ ↦ (0 : ℝ) := by
    ext x
    rw [hc, PaperLib.Analysis.PDE.partialDeriv_apply, fderiv_const_apply, zero_apply]
  rw [hpd_zero] at hae
  exact hae.trans hzero_ae.symm

/-- Sharpness of the directional `(b dir - a dir)⁻¹` factor in `exists_anisotropicPoly_deriv_le`
  whenever `1 ≤ k`: no scale-free constant `C` can bound the `L^2` weak derivative norm across
  nondegenerate 2D rectangles. -/
theorem not_exists_scaleFree_anisotropicPoly_deriv_le {k : ℕ} (hk : 1 ≤ k) (dir : Fin 2) :
    ¬ ∃ C : ℝ, ∀ (a b : Fin 2 → ℝ) (_hab : ∀ i, a i < b i)
      (q : coordPolySubmodule (fun _ : Fin 2 ↦ k)),
      ‖TauCeti.Wkp.value 0
          (wkpPartialDeriv dir 0 (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q))‖ ≤
        C * ‖coordPolyLpMap a b (fun _ : Fin 2 ↦ k) q‖ := by
  rintro ⟨C, hC⟩
  let p : Fin 2 → ℕ := fun _ ↦ k
  let α : Fin 2 → ℕ := Pi.single dir 1
  have hα_le : ∀ i : Fin 2, α i ≤ p i := fun i ↦ by
    dsimp only [α, p]
    by_cases hi : i = dir
    · subst hi; simpa using hk
    · simp [Pi.single_eq_of_ne hi]
  let q : coordPolySubmodule p := ⟨monomialFun α, monomialFun_mem_coordPolySubmodule hα_le⟩
  have hq_eval : ∀ x : EuclideanSpace ℝ (Fin 2), q.1 x = x dir := fun x ↦ by
    change monomialFun α x = x dir
    rw [monomialFun_def, Fin.prod_univ_two]
    fin_cases dir <;> simp [α]
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 :=
      congrArg (fun r : coordPolySubmodule p ↦ r.1 (EuclideanSpace.single dir (1 : ℝ))) h0
    have h2 := hq_eval (EuclideanSpace.single dir (1 : ℝ))
    simp only [Submodule.coe_zero, Pi.zero_apply, PiLp.single_apply, ↓reduceIte] at h1 h2
    linarith
  have hnorm0_ne : coordPolyLpMap (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) p q ≠ 0 := fun h0 ↦
    hq_ne (coordPolyLpMap_injective (fun _ ↦ zero_lt_one) p (h0.trans (map_zero _).symm))
  let M₀ : ℝ := ‖coordPolyLpMap (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) p q‖
  have hM₀_pos : 0 < M₀ := norm_pos_iff.mpr hnorm0_ne
  let B : ℝ := max C 1 + 1
  have hB_pos : 0 < B := by positivity
  have hB_gt : C < B := lt_of_le_of_lt (le_max_left C 1) (lt_add_one _)
  let h : ℝ := (B * M₀)⁻¹
  have hh_pos : 0 < h := by positivity
  let a : Fin 2 → ℝ := 0
  let b : Fin 2 → ℝ := fun i ↦ if i = dir then h else 1
  have hab : ∀ i : Fin 2, a i < b i := fun i ↦ by
    dsimp only [a, b, Pi.zero_apply]
    split_ifs
    · exact hh_pos
    · exact zero_lt_one
  have hpd : ∀ x : EuclideanSpace ℝ (Fin 2),
      PaperLib.Analysis.PDE.partialDeriv dir q.1 x = 1 := fun x ↦ by
    have hfn : q.1 = (EuclideanSpace.proj dir : EuclideanSpace ℝ (Fin 2) → ℝ) := funext hq_eval
    rw [hfn, PaperLib.Analysis.PDE.partialDeriv_apply, ContinuousLinearMap.fderiv]
    simp
  have harea : ∏ i : Fin 2, (b i - a i) = h := by
    rw [Fin.prod_univ_two]
    fin_cases dir <;> simp [a, b]
  have hderiv_sq :
      ‖TauCeti.Wkp.value 0
          (wkpPartialDeriv dir 0 (polyToWkp (openBox a b) (isBounded_openBox a b) 1 q))‖ ^ 2 =
        h := by
    rw [norm_wkpPartialDeriv_polyToWkp_sq a b dir q]
    simp only [hpd, one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      volume_openBox_of_le (fun i ↦ (hab i).le), harea, ENNReal.toReal_ofReal hh_pos.le]
  have hval_sq : ‖coordPolyLpMap a b p q‖ ^ 2 = h ^ 3 * M₀ ^ 2 := by
    rw [norm_coordPolyLpMap_sq a b p q,
      setIntegral_openBox_eq_mul_zero_one hab (fun y ↦ (q.1 y) ^ 2), harea]
    have hpull : ∀ x : EuclideanSpace ℝ (Fin 2),
        (q.1 (boxAffineMap a b x)) ^ 2 = h ^ 2 * (q.1 x) ^ 2 := fun x ↦ by
      rw [hq_eval, hq_eval, boxAffineMap_apply]
      simp only [a, b, Pi.zero_apply, ↓reduceIte, zero_add]
      ring
    simp_rw [hpull]
    rw [integral_const_mul, ← norm_coordPolyLpMap_sq 0 1 p q]
    ring
  have hle_sq : h ≤ C ^ 2 * (h ^ 3 * M₀ ^ 2) := by
    have hle := hC a b hab q
    have hC_pos : 0 ≤ C := by
      have hpos_val : 0 < ‖coordPolyLpMap a b p q‖ := by
        by_contra hnp
        have h0 : ‖coordPolyLpMap a b p q‖ = 0 := le_antisymm (not_lt.mp hnp) (norm_nonneg _)
        have hsq0 : h ^ 3 * M₀ ^ 2 = 0 := by rw [← hval_sq, h0, sq_eq_zero_iff]
        have : 0 < h ^ 3 * M₀ ^ 2 := by positivity
        linarith
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hle) hpos_val
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [hderiv_sq, mul_pow, hval_sq] at hsq
  have hcancel : 1 ≤ C ^ 2 * (h ^ 2 * M₀ ^ 2) := by
    have hrew : C ^ 2 * (h ^ 3 * M₀ ^ 2) = h * (C ^ 2 * (h ^ 2 * M₀ ^ 2)) := by ring
    rw [hrew] at hle_sq
    exact (le_mul_iff_one_le_right hh_pos).mp hle_sq
  have hhM : h ^ 2 * M₀ ^ 2 = B⁻¹ ^ 2 := by
    dsimp only [h]
    field_simp [hB_pos.ne', hM₀_pos.ne']
  rw [hhM] at hcancel
  have hBC : B ^ 2 ≤ C ^ 2 := by
    have := mul_le_mul_of_nonneg_right hcancel (sq_nonneg B)
    have hrhs_eq : C ^ 2 * B⁻¹ ^ 2 * B ^ 2 = C ^ 2 := by field_simp [hB_pos.ne']
    rwa [one_mul, hrhs_eq] at this
  have hBC1 : B ≤ |C| := by
    have habs : |B| ≤ |C| := (sq_le_sq).mp hBC
    rwa [abs_of_pos hB_pos] at habs
  have hC_lt_abs : |C| < B := by
    rw [abs_lt]
    refine ⟨?_, hB_gt⟩
    have : 1 < B := by dsimp only [B]; linarith [le_max_right C 1]
    have hpos_val : 0 < ‖coordPolyLpMap a b p q‖ := by
      by_contra hnp
      have h0 : ‖coordPolyLpMap a b p q‖ = 0 := le_antisymm (not_lt.mp hnp) (norm_nonneg _)
      have hsq0 : h ^ 3 * M₀ ^ 2 = 0 := by rw [← hval_sq, h0, sq_eq_zero_iff]
      have : 0 < h ^ 3 * M₀ ^ 2 := by positivity
      linarith
    have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC a b hab q)) hpos_val
    linarith
  linarith

end ScalingSharpness

end FiniteElement

end
