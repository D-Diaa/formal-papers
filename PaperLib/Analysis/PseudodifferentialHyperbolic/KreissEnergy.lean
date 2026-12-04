module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.CompanionReduction
public import PaperLib.Analysis.PseudodifferentialHyperbolic.Garding.GramSum
public import PaperLib.Analysis.PseudodifferentialHyperbolic.Garding.UniformCalculus

/-!
# Skew-Adjoint Commutator Bounds and Cutoff Lagrange–Kreiss Quantized Energies

This module establishes order-zero `L²` commutator bounds for pseudodifferential symbols with
skew-adjoint principal part and constructs the cutoff Lagrange–Kreiss operator partition of unity
`Op(B_0) + ∑_{k=1}^m Op(B_k) = I`, proving its two-sided `L²` norm equivalence and order-zero
symmetrized commutator bound for spatially localized strictly hyperbolic classical symbols.

## Main declarations

* `TauCeti.Symbol.exists_isUniform_add_adjoint_of_exists_add_adjoint_eq`,
  `TauCeti.Symbol.exists_abs_two_mul_re_integral_inner_quantize_le`,
  `TauCeti.ClassicalSymbol.exists_abs_two_mul_re_integral_inner_quantize_le_of_isSkewAdjoint`
* `TauCeti.HomogeneousSymbol.kreissProjectorSymbol`,
  `TauCeti.HomogeneousSymbol.kreissResidualSymbol`,
  `TauCeti.HomogeneousSymbol.kreissQuantizedEnergy`,
  `TauCeti.HomogeneousSymbol.quantize_kreissResidualSymbol_add_sum_eq`,
  `TauCeti.HomogeneousSymbol.inv_succ_mul_norm_sq_le_kreissQuantizedEnergy`,
  `TauCeti.HomogeneousSymbol.exists_kreissQuantizedEnergy_le_mul_norm_sq`,
  `TauCeti.HomogeneousSymbol.exists_abs_two_mul_re_kreiss_commutator_le`
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal

namespace TauCeti

/-! ### Skew-adjoint principal-symbol commutator bounds -/

namespace Symbol

section SkewAdjointCommutator

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- If `L ∈ S^1_{1,0}(ℝⁿ; 𝓛(V))` has compact spatial support and `L + L†` agrees pointwise with a
symbol `b ∈ S^0_{1,0}`, then `L + L*` agrees pointwise with a uniform symbol of order `0`. -/
theorem exists_isUniform_add_adjoint_of_exists_add_adjoint_eq {L : Symbol n V V 1}
    (hL : L.HasCompactSpatialSupport) {b : Symbol n V V 0}
    (hb : ∀ p, b.coefficient p = L.coefficient p + (L.coefficient p).adjoint) :
    ∃ s : Symbol n V V 0, s.IsUniform ∧
      ∀ p, s.coefficient p = L.coefficient p + (L.adjoint hL).coefficient p := by
  have hb_supp : b.HasCompactSpatialSupport := by
    obtain ⟨K, hK, hKL⟩ := hasCompactSpatialSupport_iff.1 hL
    exact hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by
      rw [hb (x, ξ), hKL x hx ξ, map_zero, add_zero]⟩
  have h11 : (1 : ℝ) - (1 : ℕ) ≤ 0 := by norm_num
  let r_adj : Symbol n V V 0 := Symbol.inclusion h11 (L.adjointRemainder hL 1)
  have hr_unif : r_adj.IsUniform := (isUniform_adjointRemainder hL 1).inclusion h11
  refine ⟨b + r_adj, hb_supp.isUniform.add hr_unif, fun p ↦ ?_⟩
  have hadj := congrArg (fun X ↦ X.coefficient p) (L.adjoint_eq_map_add_adjointRemainder_one hL)
  simp only [coefficient_add, coefficient_map, ContinuousLinearMap.adjointRealCLM_apply,
    coefficient_inclusion, Pi.add_apply, hb p, r_adj] at hadj ⊢
  rw [hadj, add_assoc]

/-- Quantitative `L²` commutator bound `|2 Re ∫ ⟪Op(L) u, u⟫| ≤ C₀ ‖u‖_{L²}²` for any compactly
supported order-one symbol `L` whose symmetric part `L + L†` has order `0`. -/
theorem exists_abs_two_mul_re_integral_inner_quantize_le {L : Symbol n V V 1}
    (hL : L.HasCompactSpatialSupport) {b : Symbol n V V 0}
    (hb : ∀ p, b.coefficient p = L.coefficient p + (L.coefficient p).adjoint) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      |2 * (∫ x, ⟪quantizeSchwartzValue L.coefficient u x, u x⟫_ℂ).re| ≤
        C₀ * ‖u.toLp 2 volume‖ ^ 2 := by
  obtain ⟨s, hs_unif, hs_eq⟩ := exists_isUniform_add_adjoint_of_exists_add_adjoint_eq hL hb
  obtain ⟨C, hC0, hC⟩ := hs_unif.exists_abs_re_integral_inner_quantize_order_zero_le
  refine ⟨C, hC0, fun u ↦ ?_⟩
  have h2re : 2 * (∫ x, ⟪quantizeSchwartzValue L.coefficient u x, u x⟫_ℂ).re =
      (∫ x, ⟪quantizeSchwartzValue s.coefficient u x, u x⟫_ℂ).re := by
    let I₁ : ℂ := ∫ x, ⟪quantizeSchwartzValue L.coefficient u x, u x⟫_ℂ
    let I₂ : ℂ := ∫ x, ⟪quantizeSchwartzValue (L.adjoint hL).coefficient u x, u x⟫_ℂ
    have hconj : starRingEnd ℂ I₁ = I₂ := by
      dsimp only [I₁, I₂]
      rw [integral_inner_quantizeSchwartzValue_adjoint L hL u u, ← integral_conj]
      exact integral_congr_ae (.of_forall fun _ ↦ inner_conj_symm _ _)
    have hsum_s : s.inclusion (zero_le_one : (0 : ℝ) ≤ 1) = L + L.adjoint hL :=
      Symbol.ext (funext fun p ↦ by simp [hs_eq p])
    have hint_s : ∫ x, ⟪quantizeSchwartzValue s.coefficient u x, u x⟫_ℂ = I₁ + I₂ := by
      have hinc : quantizeSchwartzValue s.coefficient u =
          quantizeSchwartzValue (s.inclusion (zero_le_one : (0 : ℝ) ≤ 1)).coefficient u := by
        funext x; rw [coefficient_inclusion]
      rw [hinc, hsum_s, integral_inner_quantize_add hL.isUniform (isUniform_adjoint L hL) u]
    rw [hint_s, ← hconj, Complex.add_re, Complex.conj_re]; ring
  rw [h2re]; exact hC u

end SkewAdjointCommutator

end Symbol

namespace ClassicalSymbol

/-- Every compactly supported classical symbol `L ∈ S^1_{\mathrm{cl}}(ℝⁿ; 𝓛(V))` with skew-adjoint
principal symbol satisfies the `L²` commutator bound `|2 Re ∫ ⟪Op(L) u, u⟫| ≤ C₀ ‖u‖_{L²}²`. -/
theorem exists_abs_two_mul_re_integral_inner_quantize_le_of_isSkewAdjoint
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (L : ClassicalSymbol n V V 1) (hL : L.toSymbol.HasCompactSpatialSupport)
    (hskew : L.principal.IsSkewAdjoint) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      |2 * (∫ x, ⟪quantizeSchwartzValue L.toSymbol.coefficient u x, u x⟫_ℂ).re| ≤
        C₀ * ‖u.toLp 2 volume‖ ^ 2 := by
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  obtain ⟨r₀, hr₀⟩ := L.exists_sub_cutoffSymbol_principal χ
  have h11 : (1 : ℝ) - 1 ≤ 0 := by norm_num
  let r : Symbol n V V 0 := Symbol.inclusion h11 r₀
  let b : Symbol n V V 0 := r + r.map ContinuousLinearMap.adjointRealCLM
  refine Symbol.exists_abs_two_mul_re_integral_inner_quantize_le hL (b := b) fun p ↦ ?_
  have hrp : r.coefficient p =
      L.toSymbol.coefficient p - χ p.2 • L.principal.coefficient p := by
    have h := congrFun hr₀ p
    simpa only [r, Symbol.coefficient_inclusion, Symbol.coefficient_sub, Pi.sub_apply,
      HomogeneousSymbol.coefficient_cutoffSymbol] using h
  have hL_eq : L.toSymbol.coefficient p =
      χ p.2 • L.principal.coefficient p + r.coefficient p := by
    rw [hrp]; abel
  have hp_skew : (L.principal.coefficient p).adjoint = -L.principal.coefficient p :=
    HomogeneousSymbol.isSkewAdjoint_iff.1 hskew p
  have hadj_cut : (χ p.2 • L.principal.coefficient p).adjoint =
      -(χ p.2 • L.principal.coefficient p) := by
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, hp_skew, smul_neg, Complex.coe_smul]
  dsimp only [b]
  rw [Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_map,
    ContinuousLinearMap.adjointRealCLM_apply, hL_eq, map_add, hadj_cut]
  abel

end ClassicalSymbol

/-! ### Cutoff Lagrange–Kreiss partition of unity, `L²` norm equivalence, and commutator -/

namespace HomogeneousSymbol

section KreissDefs

variable {n m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (V) in
private lemma contDiff_ofSpatial_scalar {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x : CoordinateSpace n ↦ ((φ x : ℂ) • ContinuousLinearMap.id ℂ V)) :=
  (Complex.ofRealCLM.contDiff.comp hφ).smul contDiff_const

private lemma hasCompactSpatialSupport_ofSpatial_scalar {φ : CoordinateSpace n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    (Symbol.ofSpatial (fun x ↦ ((φ x : ℂ) • ContinuousLinearMap.id ℂ V))
      (contDiff_ofSpatial_scalar V hφ)).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKφ⟩ := exists_compact_iff_hasCompactSupport.2 hsupp
  refine Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ ?_⟩
  rw [Symbol.coefficient_ofSpatial _ _ (x, ξ), hKφ x hx, Complex.ofReal_zero, zero_smul]

/-- The *cutoff Lagrange projector symbol* `B_k(x, ξ) = φ(x) χ(ξ) P_k(x, ξ)` of order `0`. -/
def kreissProjectorSymbol (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) (k : Fin m) : Symbol n V V 0 :=
  Symbol.inclusion (zero_add (0 : ℝ)).le
    ((Symbol.ofSpatial (fun x ↦ ((φ x : ℂ) • ContinuousLinearMap.id ℂ V))
      (contDiff_ofSpatial_scalar V hφ)).comp
      (cutoffSymbol χ (lagrangeProjector A₁ lam hA₁ k)))

/-- Definitional unfolding of `kreissProjectorSymbol`. -/
lemma kreissProjectorSymbol_def
    (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) (k : Fin m) :
    kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k =
      Symbol.inclusion (zero_add (0 : ℝ)).le
        ((Symbol.ofSpatial (fun x ↦ ((φ x : ℂ) • ContinuousLinearMap.id ℂ V))
          ((Complex.ofRealCLM.contDiff.comp hφ).smul contDiff_const)).comp
          (cutoffSymbol χ (lagrangeProjector A₁ lam hA₁ k))) := by
  rw [kreissProjectorSymbol]

/-- Pointwise coefficient of `kreissProjectorSymbol`: `φ(x) χ(ξ) P_k(x, ξ)`. -/
@[simp, grind =]
theorem coefficient_kreissProjectorSymbol
    (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) (k : Fin m)
    (x ξ : CoordinateSpace n) :
    (kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).coefficient (x, ξ) =
      (φ x * χ ξ) • (lagrangeProjector A₁ lam hA₁ k).coefficient (x, ξ) := by
  rw [kreissProjectorSymbol, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
    Symbol.coefficient_ofSpatial _ _ (x, ξ), coefficient_cutoffSymbol,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, ← Complex.coe_smul, smul_smul,
    ← Complex.ofReal_mul, Complex.coe_smul]

/-- If `φ` has compact support, each `kreissProjectorSymbol` has compact spatial support. -/
theorem hasCompactSpatialSupport_kreissProjectorSymbol
    (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) (k : Fin m) :
    (kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).HasCompactSpatialSupport := by
  have h1 := (hasCompactSpatialSupport_ofSpatial_scalar (V := V) hφ hφ_supp).comp_right
    (cutoffSymbol χ (lagrangeProjector A₁ lam hA₁ k))
  obtain ⟨K, hK, hKc⟩ := Symbol.hasCompactSpatialSupport_iff.1 h1
  exact Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by
    rw [kreissProjectorSymbol, Symbol.coefficient_inclusion]; exact hKc x hx ξ⟩

variable (V) in
/-- The *complementary cutoff residual symbol* `B_0(x, ξ) = (1 - φ(x) χ(ξ)) id_V` of order `0`. -/
def kreissResidualSymbol (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) : Symbol n V V 0 :=
  Symbol.const (ContinuousLinearMap.id ℂ V) -
    Symbol.inclusion (zero_add (0 : ℝ)).le
      ((Symbol.ofSpatial (fun x ↦ ((φ x : ℂ) • ContinuousLinearMap.id ℂ V))
        (contDiff_ofSpatial_scalar V hφ)).comp
        (cutoffSymbol χ (HomogeneousSymbol.id _ _ V)))

/-- Definitional unfolding of `kreissResidualSymbol`. -/
lemma kreissResidualSymbol_def
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) :
    kreissResidualSymbol V φ hφ χ =
      Symbol.const (ContinuousLinearMap.id ℂ V) -
        Symbol.inclusion (zero_add (0 : ℝ)).le
          ((Symbol.ofSpatial (fun x ↦ ((φ x : ℂ) • ContinuousLinearMap.id ℂ V))
            ((Complex.ofRealCLM.contDiff.comp hφ).smul contDiff_const)).comp
            (cutoffSymbol χ (HomogeneousSymbol.id _ _ V))) := by
  rw [kreissResidualSymbol]

/-- Pointwise coefficient of `kreissResidualSymbol`: `(1 - φ(x) χ(ξ)) • id_V`. -/
@[simp, grind =]
theorem coefficient_kreissResidualSymbol
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) (x ξ : CoordinateSpace n) :
    (kreissResidualSymbol V φ hφ χ).coefficient (x, ξ) =
      (1 - φ x * χ ξ : ℝ) • ContinuousLinearMap.id ℂ V := by
  rw [kreissResidualSymbol, Symbol.coefficient_sub, Pi.sub_apply, Symbol.coefficient_const,
    Symbol.coefficient_inclusion, Symbol.coefficient_comp,
    Symbol.coefficient_ofSpatial _ _ (x, ξ), coefficient_cutoffSymbol]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [χ.apply_zero]
  · rw [coefficient_id hξ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
      ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul]
    nth_rw 1 [← one_smul ℂ (ContinuousLinearMap.id ℂ V)]
    rw [← sub_smul, ← Complex.coe_smul]
    congr 1; push_cast; ring

/-- If `φ` has compact support, `kreissResidualSymbol V φ hφ χ` is a uniform symbol of order `0`. -/
theorem isUniform_kreissResidualSymbol
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) :
    (kreissResidualSymbol V φ hφ χ).IsUniform := by
  have hS := (hasCompactSpatialSupport_ofSpatial_scalar (V := V) hφ hφ_supp).comp_right
    (cutoffSymbol χ (HomogeneousSymbol.id _ _ V))
  rw [kreissResidualSymbol]
  exact (Symbol.isUniform_const _).sub (hS.isUniform.inclusion _)

/-- Pointwise symbol partition of unity: `B_0 + ∑ k, B_k = id_V`. -/
theorem kreissResidualSymbol_add_sum_kreissProjectorSymbol
    (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) :
    kreissResidualSymbol V φ hφ χ +
      ∑ k : Fin m, kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k =
      Symbol.const (ContinuousLinearMap.id ℂ V) := by
  ext1; funext ⟨x, ξ⟩
  simp only [Symbol.coefficient_add, Symbol.coefficient_sum, Symbol.coefficient_const,
    Pi.add_apply, Finset.sum_apply, coefficient_kreissResidualSymbol,
    coefficient_kreissProjectorSymbol]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [χ.apply_zero]
  · rw [← Finset.smul_sum, sum_coefficient_lagrangeProjector A₁ lam hA₁ x hξ, ← add_smul]
    simp

/-- The *quantized Kreiss energy* `ℰ_{φ, χ}(u) = ‖Op(B_0) u‖_{L²}² + ∑ k, ‖Op(B_k) u‖_{L²}²` on
Schwartz space. -/
def kreissQuantizedEnergy
    (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) (u : 𝓢(CoordinateSpace n, V)) : ℝ :=
  ‖((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
      (isUniform_kreissResidualSymbol hφ hφ_supp χ) u).toLp 2 volume‖ ^ 2 +
    ∑ k : Fin m, ‖((kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).quantizeUniformCLM
      (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform u).toLp 2
      volume‖ ^ 2

/-- Definitional unfolding of `kreissQuantizedEnergy`. -/
lemma kreissQuantizedEnergy_def
    (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) (u : 𝓢(CoordinateSpace n, V)) :
    kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ u =
      ‖((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
          (isUniform_kreissResidualSymbol hφ hφ_supp χ) u).toLp 2 volume‖ ^ 2 +
        ∑ k : Fin m, ‖((kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).quantizeUniformCLM
          (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
          u).toLp 2 volume‖ ^ 2 := by rw [kreissQuantizedEnergy]

private lemma quantizeUniformCLM_sum {ι : Type*} (s : Finset ι) {μ : ℝ}
    (a : ι → Symbol n V V μ) (ha : ∀ i, (a i).IsUniform) :
    (∑ i ∈ s, a i).quantizeUniformCLM (Symbol.isUniform_sum s fun i _ ↦ ha i) =
      ∑ i ∈ s, (a i).quantizeUniformCLM (ha i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Symbol.quantizeUniformCLM_zero _
  | insert i s hi ih =>
    ext u x
    have hadd := DFunLike.congr_fun (DFunLike.congr_fun
      (Symbol.quantizeUniformCLM_add (ha i) (Symbol.isUniform_sum s fun j _ ↦ ha j)) u) x
    simp only [Finset.sum_insert hi, add_apply] at hadd ⊢
    rw [← ih]
    exact hadd

/-- Universal lower `L²` coercivity `(1 / (m + 1)) ‖u‖_{L²}² ≤ ℰ_{φ, χ}(u)` follows from the
operator partition of unity `Op(B_0) u + ∑ k, Op(B_k) u = u`. -/
theorem quantize_kreissResidualSymbol_add_sum_eq [CompleteSpace V]
    (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) (u : 𝓢(CoordinateSpace n, V)) :
    (kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
        (isUniform_kreissResidualSymbol hφ hφ_supp χ) u +
      ∑ k : Fin m, (kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).quantizeUniformCLM
        (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform u =
      u := by
  have hB : ∀ k : Fin m, (kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).IsUniform := fun k ↦
    (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
  have hsum_op := DFunLike.congr_fun (quantizeUniformCLM_sum Finset.univ
    (fun k ↦ kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k) hB) u
  rw [sum_apply] at hsum_op
  rw [← hsum_op]
  have hadd := DFunLike.congr_fun (Symbol.quantizeUniformCLM_add
    (isUniform_kreissResidualSymbol (V := V) hφ hφ_supp χ)
    (Symbol.isUniform_sum Finset.univ fun k _ ↦ hB k)) u
  rw [add_apply] at hadd
  rw [← hadd]
  ext x
  have hpart := kreissResidualSymbol_add_sum_kreissProjectorSymbol A₁ lam hA₁ φ hφ χ
  rw [Symbol.quantizeUniformCLM_apply, hpart,
    ← Symbol.quantizeUniformCLM_apply _ (Symbol.isUniform_const _),
    Symbol.quantizeUniformCLM_const, SchwartzMap.postcompCLM_apply, ContinuousLinearMap.id_apply]

/-- Universal lower `L²` coercivity `(1 / (m + 1)) ‖u‖_{L²}² ≤ ℰ_{φ, χ}(u)` of the quantized Kreiss
energy. -/
theorem inv_succ_mul_norm_sq_le_kreissQuantizedEnergy [CompleteSpace V]
    (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) (u : 𝓢(CoordinateSpace n, V)) :
    ((m : ℝ) + 1)⁻¹ * ‖u.toLp 2 volume‖ ^ 2 ≤
      kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ u := by
  let B₀u := ((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
    (isUniform_kreissResidualSymbol hφ hφ_supp χ) u).toLp 2 volume
  let Bku : Fin m → Lp V 2 (volume : Measure (CoordinateSpace n)) := fun k ↦
    (((kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).quantizeUniformCLM
      (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform u).toLp 2
      volume)
  have hu_lp : u.toLp 2 volume = B₀u + ∑ k : Fin m, Bku k := by
    have hpart := congrArg (SchwartzMap.toLpCLM ℂ V 2 (volume : Measure (CoordinateSpace n)))
      (quantize_kreissResidualSymbol_add_sum_eq A₁ lam hA₁ hφ hφ_supp χ u).symm
    simpa only [map_add, map_sum, SchwartzMap.toLpCLM_apply, B₀u, Bku] using hpart
  let fam : Option (Fin m) → ℝ := fun
    | none => ‖B₀u‖
    | some k => ‖Bku k‖
  have hsum_sq : ∑ j : Option (Fin m), fam j ^ 2 =
      kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ u := by
    simp [Fintype.sum_option, fam, kreissQuantizedEnergy_def, B₀u, Bku]
  have hnorm_le : ‖u.toLp 2 volume‖ ≤ ∑ j : Option (Fin m), fam j := by
    rw [hu_lp, Fintype.sum_option]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Option (Fin m) ↦ (1 : ℝ)) fam
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hcs
  rw [inv_mul_le_iff₀ (by positivity), ← hsum_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

end KreissDefs

section KreissCommutator

variable {n m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Upper `L²` boundedness `ℰ_{φ, χ}(u) ≤ M ‖u‖_{L²}²` of the quantized Kreiss energy. -/
theorem exists_kreissQuantizedEnergy_le_mul_norm_sq
    (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (χ : FrequencyCutoff (CoordinateSpace n)) :
    ∃ M : ℝ, ((m : ℝ) + 1)⁻¹ ≤ M ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ u ≤ M * ‖u.toLp 2 volume‖ ^ 2 := by
  obtain ⟨T₀, hT₀⟩ := (kreissResidualSymbol V φ hφ χ).exists_quantizeUniformOrderZeroLp
    (isUniform_kreissResidualSymbol hφ hφ_supp χ)
  choose Tk hTk using fun k : Fin m ↦
    (kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).exists_quantizeUniformOrderZeroLp
      (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
  let S : ℝ := ‖T₀‖ ^ 2 + ∑ k : Fin m, ‖Tk k‖ ^ 2
  refine ⟨max (((m : ℝ) + 1)⁻¹) S, le_max_left _ _, fun u ↦ ?_⟩
  have h0_eq := Symbol.toLp_quantizeUniformCLM_eq_of_ae
    (isUniform_kreissResidualSymbol (V := V) hφ hφ_supp χ) (hT₀ u)
  have hk_eq : ∀ k : Fin m, _ = Tk k (u.toLp 2 volume) := fun k ↦
    Symbol.toLp_quantizeUniformCLM_eq_of_ae
      (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
      (hTk k u)
  have h0_bd : ‖T₀ (u.toLp 2 volume)‖ ^ 2 ≤ ‖T₀‖ ^ 2 * ‖u.toLp 2 volume‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T₀.le_opNorm _) 2
  have hk_bd : ∀ k : Fin m, ‖Tk k (u.toLp 2 volume)‖ ^ 2 ≤ ‖Tk k‖ ^ 2 * ‖u.toLp 2 volume‖ ^ 2 :=
    fun k ↦ by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ((Tk k).le_opNorm _) 2
  calc kreissQuantizedEnergy A₁ lam hA₁ hφ hφ_supp χ u
      = ‖T₀ (u.toLp 2 volume)‖ ^ 2 + ∑ k : Fin m, ‖Tk k (u.toLp 2 volume)‖ ^ 2 := by
        rw [kreissQuantizedEnergy_def, h0_eq]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [hk_eq k])
    _ ≤ ‖T₀‖ ^ 2 * ‖u.toLp 2 volume‖ ^ 2 +
          ∑ k : Fin m, ‖Tk k‖ ^ 2 * ‖u.toLp 2 volume‖ ^ 2 :=
        add_le_add h0_bd (Finset.sum_le_sum fun k _ ↦ hk_bd k)
    _ = S * ‖u.toLp 2 volume‖ ^ 2 := by rw [← Finset.sum_mul, ← add_mul]
    _ ≤ max (((m : ℝ) + 1)⁻¹) S * ‖u.toLp 2 volume‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private lemma exists_uniform_order_zero_kreiss_branch {B : Symbol n V V 0}
    (hB : B.HasCompactSpatialSupport) {L : Symbol n V V 1} (hL : L.HasCompactSpatialSupport) :
    ∃ r : Symbol n V V 0, r.IsUniform ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      ⟪(B.quantizeUniformCLM hB.isUniform (L.quantizeUniformCLM hL.isUniform u)).toLp 2 volume,
        (B.quantizeUniformCLM hB.isUniform u).toLp 2 volume⟫_ℂ =
        (∫ x, ⟪quantizeSchwartzValue
          ((Symbol.inclusion (zero_add (0 : ℝ)).le
            ((B.map ContinuousLinearMap.adjointRealCLM).comp B)).comp L).coefficient u x, u x⟫_ℂ) +
          ∫ x, ⟪quantizeSchwartzValue r.coefficient u x, u x⟫_ℂ := by
  have h01 : (0 : ℝ) + 1 ≤ 1 := by norm_num
  have h001 : (0 : ℝ) + 1 - (1 : ℕ) ≤ 0 := by norm_num
  have hm11 : (-1 : ℝ) + 1 ≤ 0 := by norm_num
  have h0m1 : (0 : ℝ) - (1 : ℕ) ≤ -1 := by norm_num
  have h00 : (0 : ℝ) + 0 ≤ 0 := by norm_num
  let M_sym : Symbol n V V 1 := Symbol.inclusion h01 (B.sharp L hL)
  have hM_supp : M_sym.HasCompactSpatialSupport := by
    obtain ⟨K, hK, hKB⟩ := Symbol.hasCompactSpatialSupport_iff.1 hB
    exact Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by
      simp [M_sym, Symbol.coefficient_sharp, hKB x hx]⟩
  let B_dag : Symbol n V V 0 := B.map ContinuousLinearMap.adjointRealCLM
  have hB_dag_supp : B_dag.HasCompactSpatialSupport := hB.map _
  let d : Symbol n V V (-1) := Symbol.inclusion h0m1 (B.adjointRemainder hB 1)
  have hd_unif : d.IsUniform := (Symbol.isUniform_adjointRemainder hB 1).inclusion h0m1
  let r₁ : Symbol n V V 0 := Symbol.inclusion h001 (B.sharpRemainder L hL 1)
  have hr₁_unif : r₁.IsUniform := hB.isUniform.sharpRemainder hL 1 |>.inclusion h001
  let r₂ : Symbol n V V 0 := Symbol.inclusion h001 (B_dag.sharpRemainder M_sym hM_supp 1)
  have hr₂_unif : r₂.IsUniform := hB_dag_supp.isUniform.sharpRemainder hM_supp 1 |>.inclusion h001
  let r₃ : Symbol n V V 0 := Symbol.inclusion hm11 (d.sharp M_sym hM_supp)
  have hr₃_unif : r₃.IsUniform := (hd_unif.sharp hM_supp).inclusion hm11
  let r : Symbol n V V 0 := Symbol.inclusion h00 (B_dag.comp r₁) + r₂ + r₃
  have hr_unif : r.IsUniform :=
    (((hB_dag_supp.isUniform.comp hr₁_unif).inclusion h00).add hr₂_unif).add hr₃_unif
  refine ⟨r, hr_unif, fun u ↦ ?_⟩
  let lead : Symbol n V V 1 := Symbol.inclusion h01
    ((Symbol.inclusion h00 (B_dag.comp B)).comp L)
  have hlead_unif : lead.IsUniform :=
    (((hB_dag_supp.isUniform.comp hB.isUniform).inclusion h00).comp hL.isUniform).inclusion h01
  have htot_eq : Symbol.inclusion h01 ((B.adjoint hB).sharp M_sym hM_supp) =
      lead + Symbol.inclusion (zero_le_one : (0 : ℝ) ≤ 1) r := by
    ext1; funext p
    have hadj : B.adjoint hB = B_dag + Symbol.inclusion (by norm_num) d :=
      Symbol.ext (funext fun q ↦ by
        simpa only [Symbol.coefficient_add, Symbol.coefficient_inclusion, Pi.add_apply, B_dag, d]
          using congrArg (fun X ↦ X.coefficient q) (B.adjoint_eq_map_add_adjointRemainder_one hB))
    have hsh1 : (B.adjoint hB).sharp M_sym hM_supp =
        B_dag.sharp M_sym hM_supp + Symbol.inclusion (by linarith) (d.sharp M_sym hM_supp) := by
      rw [hadj, Symbol.add_sharp, Symbol.inclusion_sharp]
    have h1 := congrArg (fun X ↦ X.coefficient p) hsh1
    have h2 := congrArg (fun X ↦ X.coefficient p)
      (B_dag.sharp_eq_comp_add_sharpRemainder_one hM_supp)
    have h3 := congrArg (fun X ↦ X.coefficient p) (B.sharp_eq_comp_add_sharpRemainder_one hL)
    simp only [Symbol.coefficient_add, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
      Pi.add_apply] at h1 h2 h3
    dsimp only [lead, r, r₁, r₂, r₃, M_sym] at h1 h2 ⊢
    simp only [Symbol.coefficient_add, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
      Pi.add_apply, h1, h2, h3, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc]
    abel
  have hM_op : B.quantizeUniformCLM hB.isUniform (L.quantizeUniformCLM hL.isUniform u) =
      M_sym.quantizeUniformCLM hM_supp.isUniform u := by
    have h := DFunLike.congr_fun (Symbol.quantizeUniformCLM_sharp hB.isUniform hL) u
    rw [ContinuousLinearMap.comp_apply] at h
    rw [← h]; ext x; simp [M_sym]
  let Mu := M_sym.quantizeUniformCLM hM_supp.isUniform u
  rw [hM_op, ← inner_conj_symm, Symbol.inner_toLp_quantizeUniformCLM_adjoint hB u Mu,
    inner_conj_symm, SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
  have hcomp_adj := DFunLike.congr_fun
    (Symbol.quantizeUniformCLM_sharp (Symbol.isUniform_adjoint B hB) hM_supp) u
  rw [ContinuousLinearMap.comp_apply] at hcomp_adj
  dsimp only [Mu]
  rw [← hcomp_adj]
  have hval : ∫ x, ⟪((B.adjoint hB).sharp M_sym hM_supp).quantizeUniformCLM
        ((Symbol.isUniform_adjoint B hB).sharp hM_supp) u x, u x⟫_ℂ =
      ∫ x, ⟪quantizeSchwartzValue
        (Symbol.inclusion h01 ((B.adjoint hB).sharp M_sym hM_supp)).coefficient u x, u x⟫_ℂ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [Symbol.quantizeUniformCLM_apply, Symbol.coefficient_inclusion]
  rw [hval, htot_eq, Symbol.integral_inner_quantize_add hlead_unif
    (hr_unif.inclusion zero_le_one) u]
  congr 1
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [lead]; rw [Symbol.coefficient_inclusion]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [Symbol.coefficient_inclusion]

/-- **Order-zero symmetrized commutator bound**: for a classical symbol `L ∈ S^1_{\mathrm{cl}}` with
compact spatial support, principal symbol `ψ(x) i A₁` for a smooth spatial profile `ψ`, and
`(1 - φ(x)) L(x, ξ) = 0`, the quantized Kreiss pairing satisfies
`|2 Re ∑_{j=0}^m ⟨Op(B_j)(Op(L) u), Op(B_j) u⟩_{L²}| ≤ C₁ ‖u‖_{L²}²`. -/
theorem exists_abs_two_mul_re_kreiss_commutator_le
    (A₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V V 1)
    (lam : Fin m → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ 1)
    (hA₁ : A₁.IsStrictlyHyperbolicWith lam)
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (χ : FrequencyCutoff (CoordinateSpace n))
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (L : ClassicalSymbol n V V 1) (hL : L.toSymbol.HasCompactSpatialSupport)
    (hprinc : L.principal = realSpatialSmul ψ hψ (Complex.I • A₁))
    (hφL : ∀ x ξ, (1 - φ x) • L.toSymbol.coefficient (x, ξ) = 0) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      |2 * ((⟪((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
            (isUniform_kreissResidualSymbol hφ hφ_supp χ)
            (L.toSymbol.quantizeUniformCLM hL.isUniform u)).toLp 2 volume,
          ((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
            (isUniform_kreissResidualSymbol hφ hφ_supp χ) u).toLp 2 volume⟫_ℂ).re +
        ∑ k : Fin m, (⟪((kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).quantizeUniformCLM
            (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
            (L.toSymbol.quantizeUniformCLM hL.isUniform u)).toLp 2 volume,
          ((kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k).quantizeUniformCLM
            (hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k).isUniform
            u).toLp 2 volume⟫_ℂ).re)| ≤ C₁ * ‖u.toLp 2 volume‖ ^ 2 := by
  have h00 : (0 : ℝ) + 0 ≤ 0 := by norm_num
  have h01 : (0 : ℝ) + 1 ≤ 1 := by norm_num
  have h001 : (0 : ℝ) + 1 - (1 : ℕ) ≤ 0 := by norm_num
  have hm11 : (-1 : ℝ) + 1 ≤ 0 := by norm_num
  have h0m1 : (0 : ℝ) - (1 : ℕ) ≤ -1 := by norm_num
  have h10 : (1 : ℝ) - 1 ≤ 0 := by norm_num
  let S₀ : Symbol n V V 0 := Symbol.inclusion h00
    ((Symbol.ofSpatial (fun x ↦ ((φ x : ℂ) • ContinuousLinearMap.id ℂ V))
      (contDiff_ofSpatial_scalar V hφ)).comp
      (cutoffSymbol χ (HomogeneousSymbol.id _ _ V)))
  have hS₀_coeff (x ξ : CoordinateSpace n) :
      S₀.coefficient (x, ξ) = (φ x * χ ξ : ℝ) • ContinuousLinearMap.id ℂ V := by
    dsimp only [S₀]
    rw [Symbol.coefficient_inclusion, Symbol.coefficient_comp,
      Symbol.coefficient_ofSpatial _ _ (x, ξ), coefficient_cutoffSymbol]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [χ.apply_zero]
    · rw [coefficient_id hξ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
        ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, Complex.coe_smul]
  have hS₀_supp : S₀.HasCompactSpatialSupport := by
    have h1 := (hasCompactSpatialSupport_ofSpatial_scalar (V := V) hφ hφ_supp).comp_right
      (cutoffSymbol χ (HomogeneousSymbol.id _ _ V))
    obtain ⟨K, hK, hKc⟩ := Symbol.hasCompactSpatialSupport_iff.1 h1
    exact Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by
      dsimp only [S₀]; rw [Symbol.coefficient_inclusion]; exact hKc x hx ξ⟩
  have hS₀_sa : S₀.map ContinuousLinearMap.adjointRealCLM = S₀ := by
    ext1; funext ⟨x, ξ⟩
    rw [Symbol.coefficient_map, ContinuousLinearMap.adjointRealCLM_apply, hS₀_coeff,
      ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_id,
      Complex.coe_smul]
  let L_sym : Symbol n V V 1 := L.toSymbol
  obtain ⟨r_S₀, hr_S₀_unif, hr_S₀_eq⟩ := exists_uniform_order_zero_kreiss_branch hS₀_supp hL
  let d₀ : Symbol n V V (-1) := Symbol.inclusion h0m1 (S₀.adjointRemainder hS₀_supp 1)
  have hd₀_unif : d₀.IsUniform := (Symbol.isUniform_adjointRemainder hS₀_supp 1).inclusion h0m1
  let q₀_raw : Symbol n V V 1 := Symbol.inclusion h01
    ((Symbol.inclusion h00 ((kreissResidualSymbol V φ hφ χ).comp
      (kreissResidualSymbol V φ hφ χ))).comp L_sym)
  have hq₀_zero_high : ∀ x ξ, 2 ≤ ‖ξ‖ → q₀_raw.coefficient (x, ξ) = 0 := fun x ξ hξ ↦ by
    have hχ1 : χ ξ = 1 := χ.apply_eq_one_of_two_le_norm hξ
    simp only [q₀_raw, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
      coefficient_kreissResidualSymbol, hχ1, mul_one, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp]
    rw [smul_smul, mul_smul, hφL x ξ, smul_zero]
  let q₀ : Symbol n V V 0 :=
    Symbol.ofBoundedFrequencySupport q₀_raw.coefficient q₀_raw.contDiff_coefficient 2 hq₀_zero_high
  have hq₀_supp : q₀.HasCompactSpatialSupport := by
    obtain ⟨K, hK, hKL⟩ := Symbol.hasCompactSpatialSupport_iff.1 hL
    exact Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by
      simp [q₀, q₀_raw, L_sym, hKL x hx ξ]⟩
  let r₀_rem : Symbol n V V 0 :=
    q₀ - Symbol.inclusion h001 (S₀.sharpRemainder L_sym hL 1) -
      Symbol.inclusion h001 (S₀.sharpRemainder L_sym hL 1) -
      Symbol.inclusion hm11 (d₀.sharp L_sym hL) + r_S₀
  have hpart_unif : (q₀ - Symbol.inclusion h001 (S₀.sharpRemainder L_sym hL 1) -
      Symbol.inclusion h001 (S₀.sharpRemainder L_sym hL 1) -
      Symbol.inclusion hm11 (d₀.sharp L_sym hL)).IsUniform :=
    ((hq₀_supp.isUniform.sub
        (hS₀_supp.isUniform.sharpRemainder hL 1 |>.inclusion h001)).sub
        (hS₀_supp.isUniform.sharpRemainder hL 1 |>.inclusion h001)).sub
      ((hd₀_unif.sharp hL).inclusion hm11)
  have hr₀_rem_unif : r₀_rem.IsUniform := hpart_unif.add hr_S₀_unif
  have hB₀_quad : ∀ u : 𝓢(CoordinateSpace n, V),
      ⟪((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
          (isUniform_kreissResidualSymbol hφ hφ_supp χ)
          (L_sym.quantizeUniformCLM hL.isUniform u)).toLp 2 volume,
        ((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
          (isUniform_kreissResidualSymbol hφ hφ_supp χ) u).toLp 2 volume⟫_ℂ =
        ∫ x, ⟪quantizeSchwartzValue r₀_rem.coefficient u x, u x⟫_ℂ := fun u ↦ by
    have hB₀_apply (w : 𝓢(CoordinateSpace n, V)) :
        (kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
          (isUniform_kreissResidualSymbol hφ hφ_supp χ) w =
          w - S₀.quantizeUniformCLM hS₀_supp.isUniform w := by
      have hsub : kreissResidualSymbol V φ hφ χ + S₀ = Symbol.const (.id ℂ V) :=
        Symbol.ext (funext fun ⟨y, η⟩ ↦ by
          rw [Symbol.coefficient_add, Pi.add_apply, coefficient_kreissResidualSymbol,
            hS₀_coeff, Symbol.coefficient_const, ← add_smul]
          simp)
      have h1 := DFunLike.congr_fun
        (Symbol.quantizeUniformCLM_add (isUniform_kreissResidualSymbol (V := V) hφ hφ_supp χ)
          hS₀_supp.isUniform) w
      rw [add_apply] at h1
      have hconst_w : (kreissResidualSymbol V φ hφ χ + S₀).quantizeUniformCLM
          ((isUniform_kreissResidualSymbol (V := V) hφ hφ_supp χ).add hS₀_supp.isUniform) w =
          w := by
        ext x
        rw [Symbol.quantizeUniformCLM_apply, hsub,
          ← Symbol.quantizeUniformCLM_apply _ (Symbol.isUniform_const _),
          Symbol.quantizeUniformCLM_const, SchwartzMap.postcompCLM_apply,
          ContinuousLinearMap.id_apply]
      rw [hconst_w] at h1
      exact eq_sub_of_add_eq h1.symm
    let Lu := L_sym.quantizeUniformCLM hL.isUniform u
    rw [hB₀_apply Lu, hB₀_apply u]
    have htoLp_sub (a b : 𝓢(CoordinateSpace n, V)) :
        (a - b).toLp 2 (volume : Measure (CoordinateSpace n)) =
          a.toLp 2 volume - b.toLp 2 volume :=
      ContinuousLinearMap.map_sub (SchwartzMap.toLpCLM ℂ V 2 volume) a b
    rw [htoLp_sub, htoLp_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have ht1 : ⟪Lu.toLp 2 volume, u.toLp 2 volume⟫_ℂ =
        ∫ x, ⟪quantizeSchwartzValue L_sym.coefficient u x, u x⟫_ℂ := by
      rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [Lu]; rw [Symbol.quantizeUniformCLM_apply])
    have ht2 : ⟪(S₀.quantizeUniformCLM hS₀_supp.isUniform Lu).toLp 2 volume, u.toLp 2 volume⟫_ℂ =
        ∫ x, ⟪quantizeSchwartzValue (Symbol.inclusion h01 (S₀.sharp L_sym hL)).coefficient u x,
          u x⟫_ℂ := by
      have hcomp := DFunLike.congr_fun (Symbol.quantizeUniformCLM_sharp hS₀_supp.isUniform hL) u
      rw [ContinuousLinearMap.comp_apply] at hcomp
      change ⟪(S₀.quantizeUniformCLM hS₀_supp.isUniform
        (L.toSymbol.quantizeUniformCLM hL.isUniform u)).toLp 2 volume, u.toLp 2 volume⟫_ℂ = _
      rw [← hcomp, SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [L_sym]
        rw [Symbol.quantizeUniformCLM_apply, Symbol.coefficient_inclusion])
    have ht3 : ⟪Lu.toLp 2 volume, (S₀.quantizeUniformCLM hS₀_supp.isUniform u).toLp 2 volume⟫_ℂ =
        ∫ x, ⟪quantizeSchwartzValue
          (Symbol.inclusion h01 ((S₀.adjoint hS₀_supp).sharp L_sym hL)).coefficient u x,
          u x⟫_ℂ := by
      rw [← inner_conj_symm, Symbol.inner_toLp_quantizeUniformCLM_adjoint hS₀_supp u Lu,
        inner_conj_symm]
      have hcomp := DFunLike.congr_fun
        (Symbol.quantizeUniformCLM_sharp (Symbol.isUniform_adjoint S₀ hS₀_supp) hL) u
      rw [ContinuousLinearMap.comp_apply] at hcomp
      change ⟪((S₀.adjoint hS₀_supp).quantizeUniformCLM _
        (L.toSymbol.quantizeUniformCLM hL.isUniform u)).toLp 2 volume, u.toLp 2 volume⟫_ℂ = _
      rw [← hcomp, SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [L_sym]
        rw [Symbol.quantizeUniformCLM_apply, Symbol.coefficient_inclusion])
    have ht4 := hr_S₀_eq u
    rw [ht1, ht2, ht3, ht4]
    have hcomb : L_sym - Symbol.inclusion h01 (S₀.sharp L_sym hL) -
        Symbol.inclusion h01 ((S₀.adjoint hS₀_supp).sharp L_sym hL) +
        Symbol.inclusion h01 ((Symbol.inclusion h00
          ((S₀.map ContinuousLinearMap.adjointRealCLM).comp S₀)).comp L_sym) =
        Symbol.inclusion zero_le_one (q₀ -
          Symbol.inclusion h001 (S₀.sharpRemainder L_sym hL 1) -
          Symbol.inclusion h001 (S₀.sharpRemainder L_sym hL 1) -
          Symbol.inclusion hm11 (d₀.sharp L_sym hL)) := by
      ext1; funext ⟨x, ξ⟩
      have hadj : S₀.adjoint hS₀_supp = S₀ + Symbol.inclusion (by norm_num) d₀ :=
        Symbol.ext (funext fun q ↦ by
          have h := congrArg (fun X ↦ X.coefficient q)
            (S₀.adjoint_eq_map_add_adjointRemainder_one hS₀_supp)
          rw [hS₀_sa] at h
          simpa only [Symbol.coefficient_add, Symbol.coefficient_inclusion, Pi.add_apply, d₀]
            using h)
      have h1 : ((S₀.adjoint hS₀_supp).sharp L_sym hL).coefficient (x, ξ) =
          (S₀.sharp L_sym hL).coefficient (x, ξ) + (d₀.sharp L_sym hL).coefficient (x, ξ) := by
        have hsh_adj : (S₀.adjoint hS₀_supp).sharp L_sym hL =
            S₀.sharp L_sym hL + (Symbol.inclusion (by norm_num) d₀).sharp L_sym hL := by
          rw [hadj, Symbol.add_sharp]
        have hd_inc : (Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0) d₀).sharp L_sym hL =
            Symbol.inclusion (by linarith) (d₀.sharp L_sym hL) := by
          rw [Symbol.inclusion_sharp]
        have hc := congrArg (fun X ↦ X.coefficient (x, ξ)) hsh_adj
        rw [hd_inc] at hc
        simpa only [Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_inclusion] using hc
      have h2 : (S₀.sharp L_sym hL).coefficient (x, ξ) =
          (S₀.coefficient (x, ξ)).comp (L_sym.coefficient (x, ξ)) +
            (S₀.sharpRemainder L_sym hL 1).coefficient (x, ξ) := by
        simpa only [Symbol.coefficient_add, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
          Pi.add_apply] using congrArg (fun X ↦ X.coefficient (x, ξ))
          (S₀.sharp_eq_comp_add_sharpRemainder_one hL)
      have hq0_val : q₀.coefficient (x, ξ) =
          L_sym.coefficient (x, ξ) - (S₀.coefficient (x, ξ)).comp (L_sym.coefficient (x, ξ)) -
            (S₀.coefficient (x, ξ)).comp (L_sym.coefficient (x, ξ)) +
            ((S₀.coefficient (x, ξ)).comp (S₀.coefficient (x, ξ))).comp
              (L_sym.coefficient (x, ξ)) := by
        rw [Symbol.coefficient_ofBoundedFrequencySupport]
        have hB₀_id : (kreissResidualSymbol V φ hφ χ).coefficient (x, ξ) =
            ContinuousLinearMap.id ℂ V - S₀.coefficient (x, ξ) := by
          rw [coefficient_kreissResidualSymbol, hS₀_coeff]
          nth_rw 2 [← one_smul ℝ (ContinuousLinearMap.id ℂ V)]
          rw [← sub_smul]
        simp only [q₀_raw, Symbol.coefficient_inclusion, Symbol.coefficient_comp, hB₀_id,
          ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
        abel
      rw [hS₀_sa]
      simp only [Symbol.coefficient_add, Symbol.coefficient_sub, Symbol.coefficient_inclusion,
        Symbol.coefficient_comp, Pi.add_apply, Pi.sub_apply, h1, h2, hq0_val]
      abel
    have hu1 : L_sym.IsUniform := hL.isUniform
    have hu2 : (Symbol.inclusion h01 (S₀.sharp L_sym hL)).IsUniform :=
      (hS₀_supp.isUniform.sharp hL).inclusion h01
    have hu3 : (Symbol.inclusion h01 ((S₀.adjoint hS₀_supp).sharp L_sym hL)).IsUniform :=
      ((Symbol.isUniform_adjoint S₀ hS₀_supp).sharp hL).inclusion h01
    have hu4 : (Symbol.inclusion h01 ((Symbol.inclusion h00
        ((S₀.map ContinuousLinearMap.adjointRealCLM).comp S₀)).comp L_sym)).IsUniform :=
      ((((hS₀_supp.map _).isUniform.comp hS₀_supp.isUniform).inclusion h00).comp
        hL.isUniform).inclusion h01
    have hs1 := Symbol.integral_inner_quantize_sub hu1 hu2 u
    have hs2 := Symbol.integral_inner_quantize_sub (hu1.sub hu2) hu3 u
    have hs3 := Symbol.integral_inner_quantize_add ((hu1.sub hu2).sub hu3) hu4 u
    have hs4 := Symbol.integral_inner_quantize_add hpart_unif hr_S₀_unif u
    have hlead_coe : ∫ x, ⟪quantizeSchwartzValue
          ((Symbol.inclusion h00 ((S₀.map ContinuousLinearMap.adjointRealCLM).comp S₀)).comp
            L.toSymbol).coefficient u x, u x⟫_ℂ =
        ∫ x, ⟪quantizeSchwartzValue (Symbol.inclusion h01 ((Symbol.inclusion h00
          ((S₀.map ContinuousLinearMap.adjointRealCLM).comp S₀)).comp L_sym)).coefficient u x,
          u x⟫_ℂ :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [L_sym]; rw [Symbol.coefficient_inclusion])
    rw [hlead_coe]
    have hcomb_int : ∫ x, ⟪quantizeSchwartzValue (L_sym - Symbol.inclusion h01 (S₀.sharp L_sym hL) -
        Symbol.inclusion h01 ((S₀.adjoint hS₀_supp).sharp L_sym hL) +
        Symbol.inclusion h01 ((Symbol.inclusion h00
          ((S₀.map ContinuousLinearMap.adjointRealCLM).comp S₀)).comp L_sym)).coefficient u x,
        u x⟫_ℂ =
      ∫ x, ⟪quantizeSchwartzValue (q₀ - Symbol.inclusion h001 (S₀.sharpRemainder L_sym hL 1) -
        Symbol.inclusion h001 (S₀.sharpRemainder L_sym hL 1) -
        Symbol.inclusion hm11 (d₀.sharp L_sym hL)).coefficient u x, u x⟫_ℂ := by
      rw [hcomb]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [Symbol.coefficient_inclusion])
    dsimp only [r₀_rem]
    rw [hs4]
    linear_combination -hs1 - hs2 - hs3 + hcomb_int
  let Bk : Fin m → Symbol n V V 0 := fun k ↦ kreissProjectorSymbol A₁ lam hA₁ φ hφ χ k
  have hBk_supp : ∀ k : Fin m, (Bk k).HasCompactSpatialSupport :=
    fun k ↦ hasCompactSpatialSupport_kreissProjectorSymbol A₁ lam hA₁ hφ hφ_supp χ k
  choose rk hrk_unif hrk_eq using fun k : Fin m ↦
    exists_uniform_order_zero_kreiss_branch (hBk_supp k) hL
  obtain ⟨rL_raw, hrL_raw⟩ := L.exists_sub_cutoffSymbol_principal χ
  let rL : Symbol n V V 0 := Symbol.inclusion h10 rL_raw
  let Gk : Fin m → Symbol n V V 0 := fun k ↦
    Symbol.inclusion h00 (((Bk k).map ContinuousLinearMap.adjointRealCLM).comp (Bk k))
  have hGk_supp : ∀ k : Fin m, (Gk k).HasCompactSpatialSupport := fun k ↦ by
    have h1 := ((hBk_supp k).map ContinuousLinearMap.adjointRealCLM).comp_right (Bk k)
    obtain ⟨K, hK, hKc⟩ := Symbol.hasCompactSpatialSupport_iff.1 h1
    exact Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by
      dsimp only [Gk]; rw [Symbol.coefficient_inclusion]; exact hKc x hx ξ⟩
  let r_low : Symbol n V V 0 := ∑ k : Fin m, Symbol.inclusion h00 ((Gk k).comp rL)
  have hr_low_unif : r_low.IsUniform := Symbol.isUniform_sum Finset.univ fun k _ ↦ by
    have hsupp := (hGk_supp k).comp_right rL
    exact hsupp.isUniform.inclusion h00
  let L_lead : Symbol n V V 1 := cutoffSymbol χ (realSpatialSmul ψ hψ (Complex.I • A₁))
  let Q₁ : Symbol n V V 1 :=
    ∑ k : Fin m, Symbol.inclusion h01 ((Gk k).comp L_lead)
  have hQ₁_supp : Q₁.HasCompactSpatialSupport := by
    obtain ⟨K, hK, hKφ⟩ := exists_compact_iff_hasCompactSupport.2 hφ_supp
    refine Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ ?_⟩
    simp only [Q₁, Symbol.coefficient_sum, Finset.sum_apply, Symbol.coefficient_inclusion,
      Symbol.coefficient_comp, Gk, Bk, coefficient_kreissProjectorSymbol, hKφ x hx, zero_mul,
      zero_smul, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
      Finset.sum_const_zero]
  have hQ₁_skew : ∀ p, (0 : Symbol n V V 0).coefficient p =
      Q₁.coefficient p + (Q₁.coefficient p).adjoint := fun ⟨x, ξ⟩ ↦ by
    have hsym := isHyperbolicSymmetrizer_iff.1
      (isHyperbolicSymmetrizer_gramSymmetrizer A₁ lam hA₁)
    have hR_zero :
        ((gramSymmetrizer A₁ lam hA₁).comp (Complex.I • A₁)).coefficient (x, ξ) +
          (((gramSymmetrizer A₁ lam hA₁).comp (Complex.I • A₁)).coefficient (x, ξ)).adjoint =
          0 := by
      have h := hsym.2.2 x ξ
      rwa [HomogeneousSymbol.coefficient_comp, ContinuousLinearMap.adjoint_comp,
        isSelfAdjoint_iff.1 hsym.1 (x, ξ)]
    have hQ₁_val : Q₁.coefficient (x, ξ) =
        (φ x ^ 2 * ψ x * χ ξ ^ 3 : ℝ) •
          ((gramSymmetrizer A₁ lam hA₁).comp (Complex.I • A₁)).coefficient (x, ξ) := by
      simp only [Q₁, L_lead, Symbol.coefficient_sum, Finset.sum_apply, Symbol.coefficient_inclusion,
        Symbol.coefficient_comp, Gk, Bk, Symbol.coefficient_map,
        ContinuousLinearMap.adjointRealCLM_apply, coefficient_kreissProjectorSymbol,
        coefficient_cutoffSymbol, coefficient_realSpatialSmul, HomogeneousSymbol.coefficient_comp,
        coefficient_gramSymmetrizer]
      have hsum_clm :
          (∑ k : Fin m,
            (((lagrangeProjector A₁ lam hA₁ k).coefficient (x, ξ)).adjoint).comp
              ((lagrangeProjector A₁ lam hA₁ k).coefficient (x, ξ))).comp
            ((Complex.I • A₁).coefficient (x, ξ)) =
          ∑ k : Fin m,
            ((((lagrangeProjector A₁ lam hA₁ k).coefficient (x, ξ)).adjoint).comp
              ((lagrangeProjector A₁ lam hA₁ k).coefficient (x, ξ))).comp
              ((Complex.I • A₁).coefficient (x, ξ)) := by
        ext v; simp [sum_apply, Finset.smul_sum]
      rw [hsum_clm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        ContinuousLinearMap.comp_assoc]
      congr 1; push_cast; ring
    rw [Symbol.coefficient_zero, Pi.zero_apply, hQ₁_val, ← Complex.coe_smul, map_smulₛₗ,
      Complex.conj_ofReal, ← smul_add, hR_zero, smul_zero]
  obtain ⟨CQ₁, hCQ₁_0, hCQ₁⟩ :=
    Symbol.exists_abs_two_mul_re_integral_inner_quantize_le hQ₁_supp hQ₁_skew
  let r_all : Symbol n V V 0 := r₀_rem + r_low + ∑ k : Fin m, rk k
  have hr_all_unif : r_all.IsUniform :=
    (hr₀_rem_unif.add hr_low_unif).add (Symbol.isUniform_sum Finset.univ fun k _ ↦ hrk_unif k)
  obtain ⟨Cr, hCr_0, hCr⟩ := hr_all_unif.exists_abs_re_integral_inner_quantize_order_zero_le
  refine ⟨CQ₁ + 2 * Cr, by positivity, fun u ↦ ?_⟩
  have hsum_eq : (⟪((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
          (isUniform_kreissResidualSymbol hφ hφ_supp χ)
          (L_sym.quantizeUniformCLM hL.isUniform u)).toLp 2 volume,
        ((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
          (isUniform_kreissResidualSymbol hφ hφ_supp χ) u).toLp 2 volume⟫_ℂ) +
      ∑ k : Fin m, (⟪((Bk k).quantizeUniformCLM (hBk_supp k).isUniform
          (L_sym.quantizeUniformCLM hL.isUniform u)).toLp 2 volume,
        ((Bk k).quantizeUniformCLM (hBk_supp k).isUniform u).toLp 2 volume⟫_ℂ) =
      (∫ x, ⟪quantizeSchwartzValue Q₁.coefficient u x, u x⟫_ℂ) +
        ∫ x, ⟪quantizeSchwartzValue r_all.coefficient u x, u x⟫_ℂ := by
    rw [hB₀_quad u, Finset.sum_congr rfl fun k _ ↦ hrk_eq k u, Finset.sum_add_distrib]
    have hlead_k : ∀ k : Fin m,
        Symbol.inclusion h01 ((Gk k).comp L_sym) =
          Symbol.inclusion h01 ((Gk k).comp L_lead) +
            Symbol.inclusion zero_le_one (Symbol.inclusion h00 ((Gk k).comp rL)) := fun k ↦ by
      ext1; funext p
      have hLp : L_sym.coefficient p = L_lead.coefficient p + rL.coefficient p := by
        have h := congrFun hrL_raw p
        rw [hprinc] at h
        have hr : rL.coefficient p = L_sym.coefficient p - L_lead.coefficient p := by
          simpa [rL, L_sym, L_lead] using h
        rw [hr]; abel
      simp only [Symbol.coefficient_add, Symbol.coefficient_inclusion, Symbol.coefficient_comp,
        Pi.add_apply, hLp, ContinuousLinearMap.comp_add]
    have hsum_lead : ∑ k : Fin m,
        (∫ x, ⟪quantizeSchwartzValue ((Gk k).comp L_sym).coefficient u x, u x⟫_ℂ) =
        (∫ x, ⟪quantizeSchwartzValue Q₁.coefficient u x, u x⟫_ℂ) +
          ∫ x, ⟪quantizeSchwartzValue r_low.coefficient u x, u x⟫_ℂ := by
      have hterm : ∀ k : Fin m,
          ∫ x, ⟪quantizeSchwartzValue ((Gk k).comp L_sym).coefficient u x, u x⟫_ℂ =
            (∫ x, ⟪quantizeSchwartzValue
              (Symbol.inclusion h01 ((Gk k).comp L_lead)).coefficient u x, u x⟫_ℂ) +
            ∫ x, ⟪quantizeSchwartzValue
              (Symbol.inclusion h00 ((Gk k).comp rL)).coefficient u x, u x⟫_ℂ := fun k ↦ by
        have hinc : ∫ x, ⟪quantizeSchwartzValue ((Gk k).comp L_sym).coefficient u x, u x⟫_ℂ =
            ∫ x, ⟪quantizeSchwartzValue
              (Symbol.inclusion h01 ((Gk k).comp L_sym)).coefficient u x, u x⟫_ℂ :=
          integral_congr_ae (.of_forall fun x ↦ by
            dsimp only; rw [Symbol.coefficient_inclusion])
        have huA : (Symbol.inclusion h01 ((Gk k).comp L_lead)).IsUniform :=
          (((hGk_supp k).comp_right _).isUniform).inclusion h01
        have hur : (Symbol.inclusion zero_le_one
            (Symbol.inclusion h00 ((Gk k).comp rL))).IsUniform :=
          ((((hGk_supp k).comp_right rL).isUniform).inclusion h00).inclusion zero_le_one
        rw [hinc, hlead_k k, Symbol.integral_inner_quantize_add huA hur u]
        congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [Symbol.coefficient_inclusion])
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib,
        ← Symbol.integral_inner_quantize_sum Finset.univ
          (fun k _ ↦ (((hGk_supp k).comp_right _).isUniform).inclusion h01) u,
        ← Symbol.integral_inner_quantize_sum Finset.univ
          (fun k _ ↦ (((hGk_supp k).comp_right rL).isUniform).inclusion h00) u]
    have hr_all_int : ∫ x, ⟪quantizeSchwartzValue r_all.coefficient u x, u x⟫_ℂ =
        (∫ x, ⟪quantizeSchwartzValue r₀_rem.coefficient u x, u x⟫_ℂ) +
          (∫ x, ⟪quantizeSchwartzValue r_low.coefficient u x, u x⟫_ℂ) +
          ∑ k : Fin m, ∫ x, ⟪quantizeSchwartzValue (rk k).coefficient u x, u x⟫_ℂ := by
      dsimp only [r_all]
      rw [Symbol.integral_inner_quantize_add (hr₀_rem_unif.add hr_low_unif)
          (Symbol.isUniform_sum Finset.univ fun k _ ↦ hrk_unif k) u,
        Symbol.integral_inner_quantize_add hr₀_rem_unif hr_low_unif u,
        Symbol.integral_inner_quantize_sum Finset.univ (fun k _ ↦ hrk_unif k) u]
    have hGk_coe : ∀ k : Fin m,
        (∫ x, ⟪quantizeSchwartzValue
          (((Symbol.inclusion (zero_add (0 : ℝ)).le
            (((Bk k).map ContinuousLinearMap.adjointRealCLM).comp (Bk k)))).comp
              L.toSymbol).coefficient u x, u x⟫_ℂ) =
        ∫ x, ⟪quantizeSchwartzValue ((Gk k).comp L_sym).coefficient u x, u x⟫_ℂ :=
      fun _ ↦ rfl
    simp_rw [hGk_coe]
    rw [hsum_lead, hr_all_int]; ring
  have hre := congrArg Complex.re hsum_eq
  rw [Complex.add_re, Complex.re_sum, Complex.add_re] at hre
  have h2re : 2 * ((⟪((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
          (isUniform_kreissResidualSymbol hφ hφ_supp χ)
          (L_sym.quantizeUniformCLM hL.isUniform u)).toLp 2 volume,
        ((kreissResidualSymbol V φ hφ χ).quantizeUniformCLM
          (isUniform_kreissResidualSymbol hφ hφ_supp χ) u).toLp 2 volume⟫_ℂ).re +
      ∑ k : Fin m, (⟪((Bk k).quantizeUniformCLM (hBk_supp k).isUniform
          (L_sym.quantizeUniformCLM hL.isUniform u)).toLp 2 volume,
        ((Bk k).quantizeUniformCLM (hBk_supp k).isUniform u).toLp 2 volume⟫_ℂ).re) =
      2 * (∫ x, ⟪quantizeSchwartzValue Q₁.coefficient u x, u x⟫_ℂ).re +
        2 * (∫ x, ⟪quantizeSchwartzValue r_all.coefficient u x, u x⟫_ℂ).re := by linarith
  dsimp only [Bk, L_sym] at h2re
  rw [h2re]
  have habs_add : |2 * (∫ x, ⟪quantizeSchwartzValue Q₁.coefficient u x, u x⟫_ℂ).re +
        2 * (∫ x, ⟪quantizeSchwartzValue r_all.coefficient u x, u x⟫_ℂ).re| ≤
      |2 * (∫ x, ⟪quantizeSchwartzValue Q₁.coefficient u x, u x⟫_ℂ).re| +
        2 * |(∫ x, ⟪quantizeSchwartzValue r_all.coefficient u x, u x⟫_ℂ).re| := by
    have hmul2 : |2 * (∫ x, ⟪quantizeSchwartzValue r_all.coefficient u x, u x⟫_ℂ).re| =
        2 * |(∫ x, ⟪quantizeSchwartzValue r_all.coefficient u x, u x⟫_ℂ).re| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (abs_add_le _ _).trans_eq (by rw [hmul2])
  calc |2 * (∫ x, ⟪quantizeSchwartzValue Q₁.coefficient u x, u x⟫_ℂ).re +
          2 * (∫ x, ⟪quantizeSchwartzValue r_all.coefficient u x, u x⟫_ℂ).re|
      ≤ |2 * (∫ x, ⟪quantizeSchwartzValue Q₁.coefficient u x, u x⟫_ℂ).re| +
          2 * |(∫ x, ⟪quantizeSchwartzValue r_all.coefficient u x, u x⟫_ℂ).re| := habs_add
    _ ≤ CQ₁ * ‖u.toLp 2 volume‖ ^ 2 + 2 * (Cr * ‖u.toLp 2 volume‖ ^ 2) :=
        add_le_add (hCQ₁ u) (mul_le_mul_of_nonneg_left (hCr u) zero_le_two)
    _ = (CQ₁ + 2 * Cr) * ‖u.toLp 2 volume‖ ^ 2 := by ring

end KreissCommutator

end HomogeneousSymbol

end TauCeti
