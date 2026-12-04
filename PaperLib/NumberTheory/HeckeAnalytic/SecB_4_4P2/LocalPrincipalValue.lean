module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P2.LocalRegularized

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.Support

/-!
# Local Principal Values and Weil's Principal Values over Nonarchimedean Local Fields

This module develops the shifted half-norm transform, multiplicative-to-additive Haar integral
comparison, local principal values, and Weil's nonarchimedean principal value identity over any
nonarchimedean local field $K$.

Composing `TauCeti.regularizedMulIntegral` with the shifted half-norm transform
$u \mapsto f(1 + u)\lvert 1 + u \rvert_K^{-1/2}$ produces the local principal value
`TauCeti.localPrincipalValue` on $C_c^\infty(K^\times)$. On the indicator of the unit group
$\mathbf{1}_{\mathcal{O}_K^\times}$, an explicit character-twist computation evaluates the local
principal value at conductor $0$ to $0$, yielding Weil's principal value formula
$$\frac{\log q}{\mu_v(\mathcal{O}_K^\times)} \int'_{K^\times, \psi} f\,d\mu_v
  = \mathrm{PF}_0 \int_{K^\times} \frac{f(x)\lvert x \rvert_K^{1/2}}{\lvert 1 - x \rvert_K}\,
      d\mu_{\mathrm{can}}(x) + c(\psi)\,(\log q)\,f(1)$$
for every smooth nontrivial unitary additive character $\psi$ and every
$f \in C_c^\infty(K^\times)$.

## Main declarations

* `TauCeti.shiftedHalfNorm`, `TauCeti.shiftedHalfNorm_mem_localSchwartz`: shifted half-norm
  transform mapping $C_c^\infty(K^\times)$ into $C_c^\infty(K)$.
* `TauCeti.localPrincipalValue`, `TauCeti.localPrincipalValue_twistAddChar`,
  `TauCeti.localPrincipalValue_eq_integral_of_apply_one`: local principal value on
  $C_c^\infty(K^\times)$, its character-twist cocycle, and identification with the Haar integral
  when $f(1) = 0$.
* `TauCeti.integral_units_eq_integral_div_norm`: comparison between multiplicative and additive
  Haar integrals on $C_c^\infty(K^\times)$.
* `TauCeti.localPrincipalValue_indicator_unitFiltration_zero_of_conductor_zero`,
  `TauCeti.localPrincipalValue_indicator_unitFiltration_zero`: exact evaluation of the local
  principal value on $\mathbf{1}_{\mathcal{O}_K^\times}$ for conductor $0$ and arbitrary conductor
  $c(\psi)$.
* `TauCeti.weilPrincipalValue`, `TauCeti.localPrincipalValue_eq_weilPrincipalValue`: Weil's
  nonarchimedean principal value functional and its exact comparison with `localPrincipalValue`.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise WithZero

namespace TauCeti

section LocalPrincipalValueHelpers
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma residueCard_gt_one' : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma residueCard_pos' : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) :=
  zero_lt_one.trans residueCard_gt_one'

private lemma one_sub_inv_residueCard_pos' : 0 < (1 : ℝ) - (Nat.card 𝓀[K] : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ residueCard_gt_one')

private lemma normalizedValuationWithZero_eq_exp'' {x : K} (hx : x ≠ 0) :
    normalizedValuationWithZero K x =
      WithZero.exp (normalizedValuation K (Units.mk0 x hx)).toAdd := by
  have h := normalizedValuationWithZero_coe (Units.mk0 x hx)
  rw [Units.val_mk0] at h; rw [h, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]

private lemma normalizedAbsoluteValue_neg' (w : K) :
    normalizedAbsoluteValue K (-w) = normalizedAbsoluteValue K w := by
  rw [neg_eq_neg_one_mul, map_mul]
  have h := normalizedAbsoluteValue_eq_one_of_isOfFinOrder (x := (-1 : Kˣ))
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩)
  rw [Units.val_neg, Units.val_one] at h; rw [h, one_mul]

private lemma isOpen_valuationBall'' (n : ℤ) : IsOpen (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ n ▸ Valuation.isOpen_integer.smul₀ (ϖ ^ n : Kˣ).ne_zero

private lemma isCompact_valuationBall'' (n : ℤ) : IsCompact (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

private lemma isOpen_valuationSphere'' (n : ℤ) : IsOpen (valuationSphere K n) := by
  rw [valuationSphere_eq_sdiff]
  exact (isOpen_valuationBall'' n).sdiff (isCompact_valuationBall'' (n + 1)).isClosed

private lemma pairwiseDisjoint_valuationSphere'' :
    Pairwise (Function.onFun Disjoint (valuationSphere K)) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦
    hmn (WithZero.exp_injective ((mem_valuationSphere_iff.mp hm).symm.trans
      (mem_valuationSphere_iff.mp hn)))

private lemma haar_units_eq_smul_localMulHaar' [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (μv : Measure Kˣ) [μv.IsHaarMeasure] :
    μv = μv (unitFiltration K 0 : Set Kˣ) • localMulHaar K := by
  have h := isMulLeftInvariant_eq_smul_of_regular μv (localMulHaar K)
  have heval := congrArg (fun m : Measure Kˣ ↦ m (unitFiltration K 0 : Set Kˣ)) h
  simp only [smul_apply, localMulHaar_unitFiltration_zero_raw] at heval
  have hsc : μv (unitFiltration K 0 : Set Kˣ) = (μv.haarScalarFactor (localMulHaar K) : ℝ≥0∞) := by
    simpa [NNReal.smul_def, smul_eq_mul] using heval
  rw [hsc]; exact h

private lemma integral_mul_units_eq' [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [ν.IsAddHaarMeasure] (x : Kˣ) (F : K → ℂ) :
    ∫ z, F z ∂ν = ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) * ∫ y, F ((x : K) * y) ∂ν := by
  let e : K ≃ₜ K := Homeomorph.mulLeft₀ (x : K) x.ne_zero
  have hmeas : Measurable (fun y : K ↦ (x : K) * y) := e.continuous.measurable
  have hmap : ν.map (fun y : K ↦ (x : K) * y) =
      (normalizedAbsoluteValue K (x : K) : ℝ≥0∞)⁻¹ • ν := by
    ext s hs
    have hpre : (fun y : K ↦ (x : K) * y) ⁻¹' s = ((x⁻¹ : Kˣ) : K) • s := by
      ext y; simp only [mem_preimage, mem_smul_set, smul_eq_mul]
      refine ⟨fun hy ↦ ⟨(x : K) * y, hy, ?_⟩, fun ⟨z, hz, hzy⟩ ↦ ?_⟩
      · rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      · rwa [show (x : K) * y = z by
          rw [← hzy, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]]
    rw [Measure.map_apply hmeas hs, hpre, addHaar_smul_units ν x⁻¹ s, smul_apply, smul_eq_mul]
    congr 1; rw [Units.val_inv_eq_inv_val, map_inv₀]
    have hx0 : (normalizedAbsoluteValue K (x : K) : ℝ≥0) ≠ 0 := by
      exact_mod_cast (normalizedAbsoluteValue K).ne_zero_iff.mpr x.ne_zero
    change ((((normalizedAbsoluteValue K (x : K))⁻¹ : ℚ≥0) : ℝ≥0) : ℝ≥0∞) =
      ((((normalizedAbsoluteValue K (x : K) : ℚ≥0) : ℝ≥0) : ℝ≥0∞)⁻¹)
    rw [NNRat.cast_inv, ENNReal.coe_inv hx0]
  have heq := integral_map_equiv e.toMeasurableEquiv (μ := ν) F
  change ∫ z, F z ∂(ν.map (fun y ↦ (x : K) * y)) = ∫ y, F ((x : K) * y) ∂ν at heq
  rw [hmap, integral_smul_measure, Complex.real_smul] at heq
  have hx_pos : (0 : ℝ) < (normalizedAbsoluteValue K (x : K) : ℝ) := by
    exact_mod_cast (normalizedAbsoluteValue K).pos x.ne_zero
  have hcan : ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) *
      (((normalizedAbsoluteValue K (x : K) : ℝ≥0∞)⁻¹).toReal : ℂ) = 1 := by
    rw [ENNReal.toReal_inv]
    have hto : ((normalizedAbsoluteValue K (x : K) : ℝ≥0∞)).toReal =
        (normalizedAbsoluteValue K (x : K) : ℝ) := by
      change ((((normalizedAbsoluteValue K (x : K) : ℚ≥0) : ℝ≥0) : ℝ≥0∞)).toReal = _
      rw [ENNReal.coe_toReal]; rfl
    rw [hto]; exact_mod_cast mul_inv_cancel₀ hx_pos.ne'
  rw [← heq, ← mul_assoc, hcan, one_mul]
end LocalPrincipalValueHelpers

/-! ### Shifted Half-Norm Transform, Haar Comparison, and Local Principal Value -/

section ShiftedHalfNorm
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The shifted half-norm transform $u \mapsto f(1 + u)\,\lvert 1 + u \rvert_K^{-1/2}$ on $K$
(extended by $0$ at $u = -1$), carrying $C_c^\infty(K^\times)$ into $C_c^\infty(K)$. -/
noncomputable def shiftedHalfNorm (f : Kˣ → ℂ) (u : K) : ℂ := by
  classical
  exact if h : 1 + u = 0 then 0 else
    f (Units.mk0 (1 + u) h) *
      (((normalizedAbsoluteValue K (1 + u) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

/-- Definitional formula for `TauCeti.shiftedHalfNorm`. -/
theorem shiftedHalfNorm_def (f : Kˣ → ℂ) (u : K) :
    shiftedHalfNorm f u =
      @dite _ (1 + u = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun h ↦
        f (Units.mk0 (1 + u) h) *
          (((normalizedAbsoluteValue K (1 + u) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := rfl

/-- Evaluating `shiftedHalfNorm f` at $0$ recovers $f(1)$. -/
@[simp, grind =]
theorem shiftedHalfNorm_zero (f : Kˣ → ℂ) : shiftedHalfNorm f 0 = f 1 := by
  classical rw [shiftedHalfNorm_def]; simp [Units.mk0_one]

/-- Additivity of `shiftedHalfNorm`. -/
theorem shiftedHalfNorm_add (f g : Kˣ → ℂ) :
    shiftedHalfNorm (f + g) = shiftedHalfNorm f + shiftedHalfNorm g := by
  classical ext u; simp only [shiftedHalfNorm_def, Pi.add_apply]; split_ifs <;> ring

/-- Complex-scalar homogeneity of `shiftedHalfNorm`. -/
theorem shiftedHalfNorm_smul (c : ℂ) (f : Kˣ → ℂ) :
    shiftedHalfNorm (c • f) = c • shiftedHalfNorm f := by
  classical ext u; simp only [shiftedHalfNorm_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Subtractivity of `shiftedHalfNorm`. -/
theorem shiftedHalfNorm_sub (f g : Kˣ → ℂ) :
    shiftedHalfNorm (f - g) = shiftedHalfNorm f - shiftedHalfNorm g := by
  classical ext u; simp only [shiftedHalfNorm_def, Pi.sub_apply]; split_ifs <;> ring

private lemma isLocallyConstant_normalizedAbsoluteValue_units :
    IsLocallyConstant (fun g : Kˣ ↦ (normalizedAbsoluteValue K (g : K) : ℝ)) := by
  have hfn : (fun g : Kˣ ↦ (normalizedAbsoluteValue K (g : K) : ℝ)) =
      (fun m : Multiplicative ℤ ↦ (Nat.card 𝓀[K] : ℝ) ^ (-m.toAdd : ℤ)) ∘
        normalizedValuation K := by ext g; simp
  rw [hfn]
  exact (IsLocallyConstant.of_discrete _).comp_continuous (continuous_normalizedValuation K)

/-- `shiftedHalfNorm` maps $C_c^\infty(K^\times)$ into $C_c^\infty(K)$. -/
theorem shiftedHalfNorm_mem_localSchwartz {f : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ) :
    shiftedHalfNorm f ∈ localSchwartz K := by
  classical
  rcases mem_localSchwartz_iff.mp hf with ⟨hf_lc, hf_supp⟩
  let φ : Kˣ → K := fun g ↦ (g : K) - 1
  have hφ_open : IsOpenEmbedding φ :=
    (Homeomorph.subRight (1 : K)).isOpenEmbedding.comp
      (IsOpenUnits.isOpenEmbedding_unitsVal (M := K))
  have hsupp_sub : Function.support (shiftedHalfNorm f) ⊆ φ '' tsupport f := by
    intro u hu; rw [Function.mem_support, shiftedHalfNorm_def] at hu
    split_ifs at hu with h1u
    · exact (hu rfl).elim
    · exact ⟨Units.mk0 (1 + u) h1u, subset_tsupport f (left_ne_zero_of_mul hu), by simp [φ]⟩
  have hcomp_img : IsCompact (φ '' tsupport f) := hf_supp.isCompact.image hφ_open.continuous
  refine mem_localSchwartz_iff.mpr ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun u ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hcomp_img hsupp_sub⟩
  by_cases h1u : 1 + u = 0
  · have hu_not : u ∉ φ '' tsupport f := by
      rintro ⟨g, _, rfl⟩; exact g.ne_zero (by linear_combination h1u)
    filter_upwards [hcomp_img.isClosed.isOpen_compl.mem_nhds hu_not] with v hv
    have hv0 : shiftedHalfNorm f v = 0 := by_contra fun hne ↦ hv (hsupp_sub hne)
    rw [hv0, shiftedHalfNorm_def]; simp [h1u]
  · let g : Kˣ := Units.mk0 (1 + u) h1u
    let G : Kˣ → ℂ := fun x ↦ f x *
      (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hG_lc : IsLocallyConstant G :=
      hf_lc.mul ((isLocallyConstant_normalizedAbsoluteValue_units (K := K)).comp
        fun r : ℝ ↦ ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
    obtain ⟨V, hV_sub, hV_open, hgV⟩ := mem_nhds_iff.mp (hG_lc.eventually_eq g)
    filter_upwards [(hφ_open.isOpenMap V hV_open).mem_nhds ⟨g, hgV, by simp [φ, g]⟩] with v hv
    rcases hv with ⟨x, hxV, rfl⟩
    have h1x : 1 + φ x = (x : K) := by simp [φ]
    have h1x_ne : 1 + φ x ≠ 0 := h1x ▸ x.ne_zero
    have hEq : shiftedHalfNorm f (φ x) = G x := by
      rw [shiftedHalfNorm_def, dite_eq_right_of_eq_false (eq_false h1x_ne)]
      have hmk : Units.mk0 (1 + φ x) h1x_ne = x := Units.ext (by simp [h1x])
      rw [hmk, h1x]
    have hEq_u : shiftedHalfNorm f u = G g := by
      rw [shiftedHalfNorm_def, dite_eq_right_of_eq_false (eq_false h1u)]; rfl
    rw [hEq, hEq_u]; exact hV_sub hxV
end ShiftedHalfNorm

section LocalPrincipalValueBasic
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ]

/-- The local principal value on $C_c^\infty(K^\times)$ attached to a smooth nontrivial unitary
additive character $\psi$ and measure $\mu_v$ on $K^\times$:
$$\int'_{K^\times, \psi} f\,d\mu_v = C_\psi(\mu_v, \mathrm{shiftedHalfNorm}(f)).$$ -/
noncomputable def localPrincipalValue (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) (f : Kˣ → ℂ) : ℂ :=
  regularizedMulIntegral ψ hψ μv (shiftedHalfNorm f)

/-- Definitional formula for `TauCeti.localPrincipalValue`. -/
theorem localPrincipalValue_def (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) (f : Kˣ → ℂ) :
    localPrincipalValue ψ hψ μv f = regularizedMulIntegral ψ hψ μv (shiftedHalfNorm f) := rfl

/-- `localPrincipalValue` vanishes on the zero function. -/
@[simp, grind =]
theorem localPrincipalValue_zero (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) : localPrincipalValue ψ hψ μv 0 = 0 := by
  have h0 : shiftedHalfNorm (0 : Kˣ → ℂ) = 0 := by classical ext u; simp [shiftedHalfNorm_def]
  rw [localPrincipalValue_def, h0, regularizedMulIntegral_zero]

/-- Complex-scalar homogeneity of `localPrincipalValue`. -/
theorem localPrincipalValue_smul (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) (c : ℂ) (f : Kˣ → ℂ) :
    localPrincipalValue ψ hψ μv (c • f) = c * localPrincipalValue ψ hψ μv f := by
  rw [localPrincipalValue_def, shiftedHalfNorm_smul, regularizedMulIntegral_smul,
    localPrincipalValue_def]

/-- Additivity of `localPrincipalValue` on $C_c^\infty(K^\times)$. -/
theorem localPrincipalValue_add (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) {f g : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ) (hg : g ∈ localSchwartz Kˣ) :
    localPrincipalValue ψ hψ μv (f + g) =
      localPrincipalValue ψ hψ μv f + localPrincipalValue ψ hψ μv g := by
  rw [localPrincipalValue_def, shiftedHalfNorm_add,
    regularizedMulIntegral_add ψ hψ μv (shiftedHalfNorm_mem_localSchwartz hf)
      (shiftedHalfNorm_mem_localSchwartz hg),
    localPrincipalValue_def, localPrincipalValue_def]

/-- Subtractivity of `localPrincipalValue` on $C_c^\infty(K^\times)$. -/
theorem localPrincipalValue_sub (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) {f g : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ) (hg : g ∈ localSchwartz Kˣ) :
    localPrincipalValue ψ hψ μv (f - g) =
      localPrincipalValue ψ hψ μv f - localPrincipalValue ψ hψ μv g := by
  rw [localPrincipalValue_def, shiftedHalfNorm_sub,
    regularizedMulIntegral_sub ψ hψ μv (shiftedHalfNorm_mem_localSchwartz hf)
      (shiftedHalfNorm_mem_localSchwartz hg),
    localPrincipalValue_def, localPrincipalValue_def]

/-- **Character-twist cocycle for the local principal value:** twisting $\psi$ by $x \in K^\times$
adds $f(1)\,\mu_v(U_K^{(0)})\,\log \lvert x \rvert_K / \log q$. -/
theorem localPrincipalValue_twistAddChar (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (x : Kˣ) (μv : Measure Kˣ) {f : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ) :
    localPrincipalValue (twistAddChar ψ (x : K)) (isSmoothUnitaryAddChar_twistAddChar hψ x)
        μv f =
      localPrincipalValue ψ hψ μv f +
        f 1 * (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) *
          ((Real.log (normalizedAbsoluteValue K (x : K) : ℝ) /
            Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ) := by
  rw [localPrincipalValue_def, localPrincipalValue_def,
    regularizedMulIntegral_twistAddChar ψ hψ x μv (shiftedHalfNorm_mem_localSchwartz hf),
    shiftedHalfNorm_zero]
end LocalPrincipalValueBasic

section MeasureComparisonAndPrincipalValue
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] [BorelSpace Kˣ]

private noncomputable def extendUnitsByZero (G : Kˣ → ℂ) (y : K) : ℂ := by
  classical exact if hy : y = 0 then 0 else G (Units.mk0 y hy)

private lemma setIntegral_valuationSphere_zero_eq_mul_unitFiltration_zero (G : Kˣ → ℂ) :
    ∫ y in valuationSphere K 0, extendUnitsByZero G y ∂(localAddHaar K) =
      ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ u in (unitFiltration K 0 : Set Kˣ), G u ∂(localMulHaar K) := by
  classical
  let U := unitFiltration K 0
  have hU_emb : MeasurableEmbedding (U.subtype : U → Kˣ) :=
    MeasurableEmbedding.subtype_coe (isOpen_unitFiltration 0).measurableSet
  have hj_emb : MeasurableEmbedding (fun u : U ↦ ((u : Kˣ) : K)) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding.comp hU_emb
  have hmeas_eq : (localAddHaar K).comap (fun u : U ↦ ((u : Kˣ) : K)) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) • (localMulHaar K).comap U.subtype := by
    ext S hS
    rw [hj_emb.comap_apply, smul_apply, smul_eq_mul, hU_emb.comap_apply,
      show (fun u : U ↦ ((u : Kˣ) : K)) '' S = Units.val '' (U.subtype '' S) by
        rw [← image_comp]; rfl]
    exact localAddHaar_image_eq_mul_localMulHaar (by rintro _ ⟨u, _, rfl⟩; exact u.2)
  have hrange_j : range (fun u : U ↦ ((u : Kˣ) : K)) = valuationSphere K 0 := by
    rw [← image_unitFiltration_zero_eq_valuationSphere_zero]; ext x; simp [U]
  have hrange_U : range (U.subtype : U → Kˣ) = (U : Set Kˣ) := Subtype.range_coe
  have hlhs :
      ∫ y in valuationSphere K 0, extendUnitsByZero G y ∂(localAddHaar K) =
        ∫ u : U, G (u : Kˣ) ∂((localAddHaar K).comap (fun u : U ↦ ((u : Kˣ) : K))) := by
    rw [← hrange_j, ← hj_emb.map_comap, hj_emb.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp [extendUnitsByZero, (u : Kˣ).ne_zero]
  have hrhs :
      ∫ u in (U : Set Kˣ), G u ∂(localMulHaar K) =
        ∫ u : U, G (u : Kˣ) ∂((localMulHaar K).comap U.subtype) := by
    rw [← hrange_U, ← hU_emb.map_comap, hU_emb.integral_map]; rfl
  have hinv_le : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.card_pos)
  rw [hlhs, hrhs, hmeas_eq, integral_smul_measure, Complex.real_smul,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

private lemma setIntegral_valuationSphere_eq_mul_shell (n : ℤ) (F : Kˣ → ℂ) :
    ∫ x in valuationSphere K n,
        extendUnitsByZero (fun u ↦ F u * ((normalizedAbsoluteValue K (u : K) : ℝ)⁻¹ : ℂ)) x
        ∂(localAddHaar K) =
      ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ g in {g : Kˣ | (normalizedValuation K g).toAdd = n}, F g ∂(localMulHaar K) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  let πn : Kˣ := ϖ ^ n
  have hπn_val : (normalizedValuation K πn).toAdd = n := by
    rw [normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
  have hpos : (0 : ℝ) < (normalizedAbsoluteValue K (πn : K) : ℝ) := by
    exact_mod_cast (normalizedAbsoluteValue K).pos πn.ne_zero
  have hmem_sph (y : K) : (πn : K) * y ∈ valuationSphere K n ↔ y ∈ valuationSphere K 0 := by
    constructor
    · intro h
      have hy0 : y ≠ 0 := right_ne_zero_of_mul fun h0 ↦ zero_notMem_valuationSphere n (h0 ▸ h)
      have hv := mem_valuationSphere_iff.mp h
      rw [map_mul, normalizedValuationWithZero_coe, normalizedValuationWithZero_eq_exp'' hy0,
        normalizedValuation_zpow_of_eq_ofAdd_one hϖ, ← WithZero.exp_eq_coe_ofAdd,
        ← WithZero.exp_add, WithZero.exp_inj] at hv
      rw [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp'' hy0, WithZero.exp_inj]
      omega
    · intro hy
      have hy0 : y ≠ 0 := fun h0 ↦ zero_notMem_valuationSphere 0 (h0 ▸ hy)
      have hv0 := mem_valuationSphere_iff.mp hy
      rw [normalizedValuationWithZero_eq_exp'' hy0, WithZero.exp_inj] at hv0
      rw [mem_valuationSphere_iff, map_mul, normalizedValuationWithZero_coe,
        normalizedValuationWithZero_eq_exp'' hy0, hv0, WithZero.exp_zero, mul_one,
        normalizedValuation_zpow_of_eq_ofAdd_one hϖ, WithZero.exp_eq_coe_ofAdd]
  let gF : K → ℂ :=
    extendUnitsByZero fun u ↦ F u * ((normalizedAbsoluteValue K (u : K) : ℝ)⁻¹ : ℂ)
  change ∫ x in valuationSphere K n, gF x ∂(localAddHaar K) = _
  rw [← integral_indicator (isOpen_valuationSphere'' n).measurableSet,
    integral_mul_units_eq' (localAddHaar K) πn, ← integral_const_mul]
  have hsimp : (fun y : K ↦ ((normalizedAbsoluteValue K (πn : K) : ℝ) : ℂ) *
      (valuationSphere K n).indicator gF ((πn : K) * y)) =
      (valuationSphere K 0).indicator (extendUnitsByZero fun u ↦ F (πn * u)) := by
    ext y
    by_cases hy : y ∈ valuationSphere K 0
    · have hy0 : y ≠ 0 := fun h0 ↦ zero_notMem_valuationSphere 0 (h0 ▸ hy)
      have hey0 : (πn : K) * y ≠ 0 := mul_ne_zero πn.ne_zero hy0
      rw [Set.indicator_of_mem ((hmem_sph y).mpr hy), Set.indicator_of_mem hy]
      simp only [gF, extendUnitsByZero, hey0, hy0, ↓reduceDIte]
      have hmk : Units.mk0 ((πn : K) * y) hey0 = πn * Units.mk0 y hy0 := Units.ext (by simp)
      have hy_abs : (normalizedAbsoluteValue K y : ℝ) = 1 := by
        have h := mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hy; simp [h]
      have hey_abs : (normalizedAbsoluteValue K ((Units.mk0 ((πn : K) * y) hey0 : Kˣ) : K) : ℝ) =
          (normalizedAbsoluteValue K (πn : K) : ℝ) := by
        rw [Units.val_mk0, map_mul, NNRat.cast_mul, hy_abs, mul_one]
      rw [hey_abs, hmk, mul_left_comm,
        show ((normalizedAbsoluteValue K (πn : K) : ℝ) : ℂ) *
          ((normalizedAbsoluteValue K (πn : K) : ℝ)⁻¹ : ℂ) = 1 by
            exact_mod_cast mul_inv_cancel₀ hpos.ne', mul_one]
    · rw [Set.indicator_of_notMem (mt (hmem_sph y).mp hy), Set.indicator_of_notMem hy, mul_zero]
  rw [hsimp, integral_indicator (isOpen_valuationSphere'' 0).measurableSet,
    setIntegral_valuationSphere_zero_eq_mul_unitFiltration_zero (fun u ↦ F (πn * u))]
  congr 1
  have hcoset : {g : Kˣ | (normalizedValuation K g).toAdd = n} =
      πn • (unitFiltration K 0 : Set Kˣ) := by
    ext g; simp only [mem_ofPred_eq, mem_smul_set, SetLike.mem_coe, ← ker_normalizedValuation,
      MonoidHom.mem_ker]
    refine ⟨fun hg ↦ ⟨πn⁻¹ * g, ?_, by simp [smul_eq_mul]⟩, fun ⟨u, hu, hgu⟩ ↦ ?_⟩
    · rw [map_mul, map_inv, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, ← ofAdd_neg,
        ← ofAdd_toAdd (normalizedValuation K g), hg, ← ofAdd_add, neg_add_cancel, ofAdd_zero]
    · rw [← hgu, smul_eq_mul, map_mul, hu, mul_one, hπn_val]
  have hmeasV : MeasurableSet {g : Kˣ | (normalizedValuation K g).toAdd = n} := by
    rw [hcoset]; exact ((isOpen_unitFiltration 0).smul πn).measurableSet
  rw [← integral_indicator (isOpen_unitFiltration 0).measurableSet, ← integral_indicator hmeasV]
  have hindU (u : Kˣ) :
      (unitFiltration K 0 : Set Kˣ).indicator (fun v ↦ F (πn * v)) u =
        ({g : Kˣ | (normalizedValuation K g).toAdd = n}).indicator F (πn * u) := by
    have hiff : u ∈ (unitFiltration K 0 : Set Kˣ) ↔
        πn * u ∈ {g : Kˣ | (normalizedValuation K g).toAdd = n} := by
      rw [hcoset, mem_smul_set]
      exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨v, hv, hvu⟩ ↦ (mul_left_cancel hvu) ▸ hv⟩
    by_cases hu : u ∈ (unitFiltration K 0 : Set Kˣ)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mp hu)]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hiff.mpr hu)]
  simp_rw [hindU]; exact integral_mul_left_eq_self _ πn

/-- **Comparison between multiplicative and additive Haar integrals on $C_c^\infty(K^\times)$:**
$$\int_{K^\times} F(g)\,d\mu_K^\times(g)
  = (1 - q^{-1})^{-1} \int_K \mathbf{1}_{x \ne 0}\,F(x)\,\lvert x \rvert_K^{-1}\,d\mu_K(x).$$ -/
theorem integral_units_eq_integral_div_norm {F : Kˣ → ℂ} (hF : F ∈ localSchwartz Kˣ) :
    ∫ g : Kˣ, F g ∂(localMulHaar K) =
      (((1 - (Nat.card 𝓀[K] : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) *
        ∫ x : K, (@dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hx ↦
            F (Units.mk0 x hx) * ((normalizedAbsoluteValue K x : ℝ)⁻¹ : ℂ))
          ∂(localAddHaar K) := by
  classical
  have hval_fin :
      ((fun g : Kˣ ↦ (normalizedValuation K g).toAdd) '' tsupport F).Finite :=
    ((mem_localSchwartz_iff.mp hF).2.isCompact.image
      (continuous_of_discreteTopology.comp (continuous_normalizedValuation K))).finite_of_discrete
  let I : Finset ℤ := hval_fin.toFinset
  let V : ℤ → Set Kˣ := fun n ↦ {g : Kˣ | (normalizedValuation K g).toAdd = n}
  have hV_open (n : ℤ) : IsOpen (V n) := by
    have hpre : V n = normalizedValuation K ⁻¹' {Multiplicative.ofAdd n} := by
      ext g; simp only [V, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd _).symm),
        fun h ↦ by rw [h, toAdd_ofAdd]⟩
    exact hpre ▸ (isOpen_discrete _).preimage (continuous_normalizedValuation K)
  let gK : K → ℂ :=
    extendUnitsByZero fun u ↦ F u * ((normalizedAbsoluteValue K (u : K) : ℝ)⁻¹ : ℂ)
  have hgK_eq : (fun x : K ↦ @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hx ↦
      F (Units.mk0 x hx) * ((normalizedAbsoluteValue K x : ℝ)⁻¹ : ℂ)) = gK := by
    ext x; dsimp only [gK, extendUnitsByZero]; by_cases hx : x = 0 <;> simp [hx]
  rw [hgK_eq]
  have hgK_int : Integrable gK (localAddHaar K) := by
    have hopen : IsOpenEmbedding (Units.val : Kˣ → K) :=
      IsOpenUnits.isOpenEmbedding_unitsVal (M := K)
    have hsub : Function.support gK ⊆ Units.val '' tsupport F := by
      intro x hx; rw [Function.mem_support] at hx; dsimp only [gK, extendUnitsByZero] at hx
      split_ifs at hx with hx0
      · exact (hx rfl).elim
      · exact ⟨Units.mk0 x hx0, subset_tsupport F (left_ne_zero_of_mul hx), Units.val_mk0 hx0⟩
    have hcomp : IsCompact (Units.val '' tsupport F) :=
      (mem_localSchwartz_iff.mp hF).2.isCompact.image hopen.continuous
    refine localSchwartz_integrable (localAddHaar K) <|
      mem_localSchwartz_iff.mpr ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_,
        HasCompactSupport.of_support_subset_isCompact hcomp hsub⟩
    by_cases hx0 : x = 0
    · have h0not : (0 : K) ∉ Units.val '' tsupport F := by rintro ⟨u, _, hu⟩; exact u.ne_zero hu
      filter_upwards [hcomp.isClosed.isOpen_compl.mem_nhds (hx0 ▸ h0not)] with y hy
      have hy0 : gK y = 0 := by_contra fun hne ↦ hy (hsub hne)
      rw [hy0, hx0]; simp [gK, extendUnitsByZero]
    · let u : Kˣ := Units.mk0 x hx0
      have hH_lc : IsLocallyConstant
          (fun v : Kˣ ↦ F v * ((normalizedAbsoluteValue K (v : K) : ℝ)⁻¹ : ℂ)) :=
        (mem_localSchwartz_iff.mp hF).1.mul
          ((isLocallyConstant_normalizedAbsoluteValue_units (K := K)).comp
            fun r : ℝ ↦ ((r : ℂ)⁻¹))
      obtain ⟨W, hW_sub, hW_open, huW⟩ := mem_nhds_iff.mp (hH_lc.eventually_eq u)
      filter_upwards [(hopen.isOpenMap W hW_open).mem_nhds ⟨u, huW, Units.val_mk0 hx0⟩] with y hy
      rcases hy with ⟨v, hvW, rfl⟩
      simp only [gK, extendUnitsByZero, v.ne_zero, hx0, ↓reduceDIte, Units.mk0_val]
      exact hW_sub hvW
  have hlhs_eq : ∫ g : Kˣ, F g ∂(localMulHaar K) =
      ∑ n ∈ I, ∫ g in V n, F g ∂(localMulHaar K) := by
    have hpt : F = (⋃ n ∈ I, V n).indicator F := by
      ext g; by_cases hg : g ∈ ⋃ n ∈ I, V n
      · rw [Set.indicator_of_mem hg]
      · rw [Set.indicator_of_notMem hg]
        exact by_contra fun hne ↦ hg (mem_iUnion₂.mpr ⟨(normalizedValuation K g).toAdd,
          hval_fin.mem_toFinset.mpr ⟨g, subset_tsupport F hne, rfl⟩, rfl⟩)
    conv_lhs => rw [hpt, integral_indicator (Finset.measurableSet_biUnion I fun n _ ↦
      (hV_open n).measurableSet)]
    exact integral_biUnion_finset I (fun n _ ↦ (hV_open n).measurableSet)
      (fun _ _ _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (hm.symm.trans hn))
      fun n _ ↦ (localSchwartz_integrable (localMulHaar K) hF).integrableOn
  have hrhs_eq : ∫ x : K, gK x ∂(localAddHaar K) =
      ∑ n ∈ I, ∫ x in valuationSphere K n, gK x ∂(localAddHaar K) := by
    have hpt : gK = (⋃ n ∈ I, valuationSphere K n).indicator gK := by
      ext x; by_cases hx : x ∈ ⋃ n ∈ I, valuationSphere K n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        refine by_contra fun hne ↦ hx ?_
        dsimp only [gK, extendUnitsByZero] at hne; split_ifs at hne with hx0
        · exact (hne rfl).elim
        · refine mem_iUnion₂.mpr ⟨(normalizedValuation K (Units.mk0 x hx0)).toAdd,
            hval_fin.mem_toFinset.mpr ⟨Units.mk0 x hx0,
              subset_tsupport F (left_ne_zero_of_mul hne), rfl⟩, ?_⟩
          rw [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp'' hx0]
    conv_lhs => rw [hpt, integral_indicator (Finset.measurableSet_biUnion I fun n _ ↦
      (isOpen_valuationSphere'' n).measurableSet)]
    exact integral_biUnion_finset I (fun n _ ↦ (isOpen_valuationSphere'' n).measurableSet)
      (fun _ _ _ _ hmn ↦ pairwiseDisjoint_valuationSphere'' hmn) fun n _ ↦ hgK_int.integrableOn
  rw [hlhs_eq, hrhs_eq]; simp_rw [gK, setIntegral_valuationSphere_eq_mul_shell]
  rw [← Finset.mul_sum, ← mul_assoc,
    show (((1 - (Nat.card 𝓀[K] : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) * ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹ : ℝ) : ℂ) = 1 by
      exact_mod_cast inv_mul_cancel₀ (one_sub_inv_residueCard_pos' (K := K)).ne', one_mul]

/-- **Evaluation of the local principal value on functions vanishing at $1$:** for any
multiplicative Haar measure $\mu_v$ on $K^\times$, smooth nontrivial unitary additive character
$\psi$, and $f \in C_c^\infty(K^\times)$ with $f(1) = 0$,
$$\int'_{K^\times, \psi} f\,d\mu_v
  = \int_{K^\times} f(g)\,\frac{\lvert g \rvert_K^{1/2}}{\lvert 1 - g \rvert_K}\,d\mu_v(g).$$ -/
theorem localPrincipalValue_eq_integral_of_apply_one (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (μv : Measure Kˣ) [μv.IsHaarMeasure]
    {f : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ) (hf1 : f 1 = 0) :
    localPrincipalValue ψ hψ μv f =
      ∫ g : Kˣ, f g *
        (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
          (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ) ∂μv := by
  classical
  have hsh_mem : shiftedHalfNorm f ∈ localSchwartz K := shiftedHalfNorm_mem_localSchwartz hf
  have hsh0 : shiftedHalfNorm f 0 = 0 := by rw [shiftedHalfNorm_zero, hf1]
  rw [localPrincipalValue_def,
    regularizedMulIntegral_eq_integral_of_apply_zero ψ hψ μv hsh_mem hsh0]
  conv_lhs => rw [haar_units_eq_smul_localMulHaar' μv]
  conv_rhs => rw [haar_units_eq_smul_localMulHaar' μv]
  rw [integral_smul_measure, integral_smul_measure, Complex.real_smul, Complex.real_smul]
  congr 1
  let F : Kˣ → ℂ := fun u ↦ shiftedHalfNorm f (u : K)
  have hF_mem : F ∈ localSchwartz Kˣ := by
    have h0_not : (0 : K) ∉ tsupport (shiftedHalfNorm f) :=
      (notMem_tsupport_zero_iff_apply_zero (mem_localSchwartz_iff.mp hsh_mem).1).mpr hsh0
    have hopen : IsOpenEmbedding (Units.val : Kˣ → K) :=
      IsOpenUnits.isOpenEmbedding_unitsVal (M := K)
    have hcomp : IsCompact (Units.val ⁻¹' tsupport (shiftedHalfNorm f)) :=
      hopen.isInducing.isCompact_preimage' (mem_localSchwartz_iff.mp hsh_mem).2.isCompact
        fun x hx ↦ ⟨Units.mk0 x (fun h0 ↦ h0_not (h0 ▸ hx)), Units.val_mk0 _⟩
    exact mem_localSchwartz_iff.mpr ⟨(mem_localSchwartz_iff.mp hsh_mem).1.comp_continuous
        Units.continuous_val,
      HasCompactSupport.of_support_subset_isCompact hcomp fun u hu ↦ subset_tsupport _ hu⟩
  let G : Kˣ → ℂ := fun g ↦ f g *
    (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
      (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ)
  have hG_mem : G ∈ localSchwartz Kˣ := by
    rcases mem_localSchwartz_iff.mp hf with ⟨hf_lc, hf_supp⟩
    refine mem_localSchwartz_iff.mpr ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_,
      hf_supp.mul_right⟩
    by_cases hg1 : g = 1
    · filter_upwards [hf_lc.eventually_eq g] with x hx
      simp [G, hx.trans (hg1 ▸ hf1), hg1 ▸ hf1]
    · have h1g_ne : (1 : K) - (g : K) ≠ 0 := sub_ne_zero.mpr (fun h ↦ hg1 (Units.ext h.symm))
      set m : ℤ := (normalizedValuation K (Units.mk0 (1 - (g : K)) h1g_ne)).toAdd
      have h1_open : IsOpen {x : Kˣ | (1 : K) - (x : K) ∈ valuationSphere K m} :=
        (isOpen_valuationSphere'' m).preimage (continuous_const.sub Units.continuous_val)
      have hg_sph : (1 : K) - (g : K) ∈ valuationSphere K m := by
        rw [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp'' h1g_ne]
      filter_upwards [hf_lc.eventually_eq g,
        isLocallyConstant_normalizedAbsoluteValue_units.eventually_eq g,
        h1_open.mem_nhds hg_sph] with x hx1 hx2 hx3
      have h1x_eq : (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) =
          (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) := by
        rw [mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hx3,
          mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hg_sph]
      change f x * _ = f g * _; rw [hx1, hx2, h1x_eq]
  rw [integral_units_eq_integral_div_norm hF_mem, integral_units_eq_integral_div_norm hG_mem]
  congr 1
  have hshift := integral_add_left_eq_self (μ := localAddHaar K)
    (fun x : K ↦ @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hx ↦
      G (Units.mk0 x hx) * ((normalizedAbsoluteValue K x : ℝ)⁻¹ : ℂ)) (1 : K)
  rw [← hshift]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu0 : u = 0
  · subst hu0
    have h10 : (1 : K) + 0 ≠ 0 := by simp
    rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_right_of_eq_false (eq_false h10)]
    have hmk : Units.mk0 ((1 : K) + 0) h10 = 1 := Units.ext (by simp)
    rw [hmk]; simp [G, hf1]
  · by_cases h1u : 1 + u = 0
    · rw [dite_eq_right_of_eq_false (eq_false hu0), dite_eq_left_of_eq_true (eq_true h1u)]
      have hsh_neg : shiftedHalfNorm f ((Units.mk0 u hu0 : Kˣ) : K) = 0 := by
        rw [Units.val_mk0, shiftedHalfNorm_def, dite_eq_left_of_eq_true (eq_true h1u)]
      simp [F, hsh_neg]
    · rw [dite_eq_right_of_eq_false (eq_false hu0), dite_eq_right_of_eq_false (eq_false h1u)]
      have hsh_val : F (Units.mk0 u hu0) = f (Units.mk0 (1 + u) h1u) *
          (((normalizedAbsoluteValue K (1 + u) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        dsimp only [F]
        rw [Units.val_mk0, shiftedHalfNorm_def, dite_eq_right_of_eq_false (eq_false h1u)]
      rw [hsh_val]; dsimp only [G]; rw [Units.val_mk0]
      have hpos : (0 : ℝ) < (normalizedAbsoluteValue K (1 + u) : ℝ) := by
        exact_mod_cast (normalizedAbsoluteValue K).pos h1u
      have h1sub : normalizedAbsoluteValue K (1 - (1 + u)) = normalizedAbsoluteValue K u := by
        rw [show (1 : K) - (1 + u) = -u by ring, normalizedAbsoluteValue_neg']
      rw [h1sub, mul_assoc, mul_assoc]; congr 1
      have hreal : ((normalizedAbsoluteValue K (1 + u) : ℝ) ^ (-(1 / 2 : ℝ))) *
            (normalizedAbsoluteValue K u : ℝ)⁻¹ =
          ((normalizedAbsoluteValue K (1 + u) : ℝ) ^ (1 / 2 : ℝ) /
            (normalizedAbsoluteValue K u : ℝ)) *
            (normalizedAbsoluteValue K (1 + u) : ℝ)⁻¹ := by
        have hrpow : (normalizedAbsoluteValue K (1 + u) : ℝ) ^ (-(1 / 2 : ℝ)) =
            (normalizedAbsoluteValue K (1 + u) : ℝ) ^ (1 / 2 : ℝ) *
              (normalizedAbsoluteValue K (1 + u) : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring
        rw [hrpow, div_eq_mul_inv]; ring
      exact_mod_cast hreal
end MeasureComparisonAndPrincipalValue

/-! ### Exact Evaluation on $\mathbf{1}_{\mathcal{O}_K^\times}$ and Weil's Principal Value -/

section WeilPrincipalValueSchwartz
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The indicator of $\mathcal{O}_K^\times$ belongs to $C_c^\infty(K^\times)$. -/
theorem indicator_unitFiltration_zero_mem_localSchwartz :
    ((unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ)) ∈ localSchwartz Kˣ :=
  localSchwartz_indicator_isCompact_isOpen (isCompact_unitFiltration 0) (isOpen_unitFiltration 0)
    (1 : ℂ)

/-- The shifted half-norm of $\mathbf{1}_{\mathcal{O}_K^\times}$ equals
$\mathbf{1}_{\mathcal{O}_K} - \mathbf{1}_{-1 + \mathfrak{m}_K}$. -/
theorem shiftedHalfNorm_indicator_unitFiltration_zero :
    shiftedHalfNorm ((unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ)) =
      (valuationBall K 0).indicator (fun _ ↦ (1 : ℂ)) -
        ((-1 : K) +ᵥ valuationBall K 1).indicator (fun _ ↦ (1 : ℂ)) := by
  classical
  ext u
  rw [shiftedHalfNorm_def, Pi.sub_apply]
  have h1u_mem_ball0 : u ∈ valuationBall K 0 ↔ 1 + u ∈ valuationBall K 0 := by
    constructor
    · intro hu
      have h1 : (1 : K) ∈ valuationBall K 0 := by
        rw [mem_valuationBall_iff_normalizedAbsoluteValue_le]; simp
      exact add_mem_valuationBall h1 hu
    · intro h1u
      have h1 : (-1 : K) ∈ valuationBall K 0 := by
        rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, normalizedAbsoluteValue_neg']; simp
      have h := add_mem_valuationBall h1 h1u
      rwa [show (-1 : K) + (1 + u) = u by ring] at h
  have h1u_mem_ball1 : u ∈ (-1 : K) +ᵥ valuationBall K 1 ↔ 1 + u ∈ valuationBall K 1 := by
    rw [mem_vadd_set]
    constructor
    · rintro ⟨w, hw, hwu⟩
      change -1 + w = u at hwu
      rwa [show (1 : K) + u = w by linear_combination -hwu]
    · intro h
      exact ⟨1 + u, h, by change -1 + (1 + u) = u; ring⟩
  by_cases h1u0 : 1 + u = 0
  · rw [dite_eq_left_of_eq_true (eq_true h1u0)]
    have hu0 : u ∈ valuationBall K 0 := h1u_mem_ball0.mpr (h1u0 ▸ zero_mem_valuationBall 0)
    have hu1 : u ∈ (-1 : K) +ᵥ valuationBall K 1 :=
      h1u_mem_ball1.mpr (h1u0 ▸ zero_mem_valuationBall 1)
    rw [Set.indicator_of_mem hu0, Set.indicator_of_mem hu1, sub_self]
  · rw [dite_eq_right_of_eq_false (eq_false h1u0)]
    have hsph_iff : Units.mk0 (1 + u) h1u0 ∈ (unitFiltration K 0 : Set Kˣ) ↔
        1 + u ∈ valuationSphere K 0 := by
      rw [← image_unitFiltration_zero_eq_valuationSphere_zero]
      constructor
      · intro h; exact ⟨Units.mk0 (1 + u) h1u0, h, Units.val_mk0 h1u0⟩
      · rintro ⟨v, hv, hvu⟩
        have heq : Units.mk0 (1 + u) h1u0 = v := Units.ext (by simp [hvu])
        rwa [heq]
    by_cases hmem : Units.mk0 (1 + u) h1u0 ∈ (unitFiltration K 0 : Set Kˣ)
    · have hsph : 1 + u ∈ valuationSphere K 0 := hsph_iff.mp hmem
      have habs : (normalizedAbsoluteValue K (1 + u) : ℝ) = 1 := by
        have h := mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hsph; simp [h]
      have hdiff : 1 + u ∈ valuationBall K 0 \ valuationBall K 1 := by
        have hvs : valuationSphere K 0 = valuationBall K 0 \ valuationBall K 1 := by
          simpa using valuationSphere_eq_sdiff (K := K) 0
        rwa [← hvs]
      rw [Set.indicator_of_mem hmem, habs, Real.one_rpow, Complex.ofReal_one, mul_one,
        Set.indicator_of_mem (h1u_mem_ball0.mpr hdiff.1),
        Set.indicator_of_notMem (mt h1u_mem_ball1.mp hdiff.2), sub_zero]
    · rw [Set.indicator_of_notMem hmem, zero_mul]
      have hnot_sph : 1 + u ∉ valuationBall K 0 \ valuationBall K 1 := by
        have hvs : valuationSphere K 0 = valuationBall K 0 \ valuationBall K 1 := by
          simpa using valuationSphere_eq_sdiff (K := K) 0
        rw [← hvs]; exact mt hsph_iff.mpr hmem
      by_cases hb0 : 1 + u ∈ valuationBall K 0
      · have hb1 : 1 + u ∈ valuationBall K 1 := by
          by_contra hnb1; exact hnot_sph ⟨hb0, hnb1⟩
        rw [Set.indicator_of_mem (h1u_mem_ball0.mpr hb0),
          Set.indicator_of_mem (h1u_mem_ball1.mpr hb1), sub_self]
      · have hnb1 : 1 + u ∉ valuationBall K 1 := fun hb1 ↦ hb0 (by
          rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hb1 ⊢
          have hq : (1 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := by
            exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
          exact hb1.trans (by simp [inv_le_one_of_one_le₀ hq.le]))
        rw [Set.indicator_of_notMem (mt h1u_mem_ball0.mp hb0),
          Set.indicator_of_notMem (mt h1u_mem_ball1.mp hnb1), sub_self]

end WeilPrincipalValueSchwartz

section WeilPrincipalValueAdd
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- **Character-twist cocycle identity on $C_c^\infty(K^\times)$:** the local principal value of
$\mathbf{1}_{\mathcal{O}_K^\times}$ is governed by the Fourier transform of the shifted half-norm:
for an additive character $\psi$ of conductor $0$, the one-dimensional Fourier transform of the
shifted half-norm of $\mathbf{1}_{\mathcal{O}_K^\times}$ under `localAddHaar K` is
$$\widehat{F}_\psi(y) = \mathbf{1}_{\mathcal{O}_K}(y)
  - q^{-1} \psi(-y)\,\mathbf{1}_{\mathfrak{m}_K^{-1}}(y).$$ -/
theorem localFourier1D_shiftedHalfNorm_indicator_unitFiltration_zero (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor ψ hψ = 0) (y : K) :
    localFourier1D ψ (localAddHaar K)
        (shiftedHalfNorm ((unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ))) y =
      (valuationBall K 0).indicator (fun _ ↦ (1 : ℂ)) y -
        (((Nat.card 𝓀[K] : ℝ)⁻¹ : ℝ) : ℂ) * ψ (-y) *
          (valuationBall K (-1)).indicator (fun _ ↦ (1 : ℂ)) y := by
  have hψ_cont : Continuous ψ := (isSmoothUnitaryAddChar_iff.mp hψ).1
  have h0_mem : ((valuationBall K 0).indicator fun _ ↦ (1 : ℂ)) ∈ localSchwartz K :=
    localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall'' 0)
      (isOpen_valuationBall'' 0) (1 : ℂ)
  have h1_mem : (((-1 : K) +ᵥ valuationBall K 1).indicator fun _ ↦ (1 : ℂ)) ∈ localSchwartz K :=
    localSchwartz_indicator_isCompact_isOpen
      ((isCompact_valuationBall'' 1).vadd (-1 : K))
      ((isOpen_valuationBall'' 1).vadd (-1 : K)) (1 : ℂ)
  rw [shiftedHalfNorm_indicator_unitFiltration_zero,
    localFourier1D_sub hψ_cont (localAddHaar K) h0_mem h1_mem, Pi.sub_apply]
  have hball0 : (valuationBall K 0 : Set K) = (0 : K) +ᵥ valuationBall K 0 := by simp
  have hf0 : localFourier1D ψ (localAddHaar K)
      ((valuationBall K 0).indicator fun _ ↦ (1 : ℂ)) y =
      (valuationBall K 0).indicator (fun _ ↦ (1 : ℂ)) y := by
    conv_lhs => rw [hball0]
    rw [localFourier1D_coset_indicator ψ hψ (localAddHaar K) 0 0 y, hc, sub_zero, zero_mul,
      AddChar.map_zero_eq_one, mul_one, Measure.real, localAddHaar_valuationBall, neg_zero,
      zpow_zero, ENNReal.toReal_one, Complex.ofReal_one, one_mul]
  have hf1 : localFourier1D ψ (localAddHaar K)
      (((-1 : K) +ᵥ valuationBall K 1).indicator fun _ ↦ (1 : ℂ)) y =
      (((Nat.card 𝓀[K] : ℝ)⁻¹ : ℝ) : ℂ) * ψ (-y) *
        (valuationBall K (-1)).indicator (fun _ ↦ (1 : ℂ)) y := by
    rw [localFourier1D_coset_indicator ψ hψ (localAddHaar K) 1 (-1 : K) y, hc, zero_sub,
      neg_one_mul, Measure.real, localAddHaar_valuationBall, zpow_neg_one, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  rw [hf0, hf1]

private lemma setIntegral_logOrderWeight_valuationBall_zero :
    ∫ z in valuationBall K 0, (logOrderWeight K z : ℂ) ∂(localAddHaar K) =
      (((Nat.card 𝓀[K] : ℝ)⁻¹ / (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) : ℝ) : ℂ) := by
  have hqpos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := residueCard_pos'
  have hqgt : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := residueCard_gt_one'
  have hr_norm : ‖((Nat.card 𝓀[K] : ℝ)⁻¹)‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hqpos.le)]
    exact inv_lt_one_of_one_lt₀ hqgt
  have hint_ball0 : Integrable
      ((valuationBall K 0).indicator (fun z : K ↦ (logOrderWeight K z : ℂ))) (localAddHaar K) := by
    have h := integrable_logOrderWeight_mul_of_mem_localSchwartz (localAddHaar K)
      (localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall'' 0)
        (isOpen_valuationBall'' 0) (1 : ℂ))
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ valuationBall K 0
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_one]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
  have hae : (valuationBall K 0 \ {0} : Set K) =ᵐ[localAddHaar K] valuationBall K 0 := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (Set.sdiff_subset_sdiff_left sdiff_subset |>.trans (by simp))
      measure_empty, measure_mono_null (fun x hx ↦ by_contra fun hx0 ↦ hx.2 ⟨hx.1, hx0⟩)
        (addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (localAddHaar K) 0)⟩
  have hiUnion : valuationBall K 0 \ {0} = ⋃ k : ℕ, valuationSphere K (k : ℤ) := by
    ext y; rw [Set.mem_sdiff, mem_singleton_iff, mem_iUnion]; constructor
    · rintro ⟨hy, hy0⟩
      have hv := (mem_valuationBall_iff.mp hy).resolve_left hy0
      rw [normalizedValuationWithZero_eq_exp'' hy0, WithZero.exp_le_exp] at hv
      refine ⟨(normalizedValuation K (Units.mk0 y hy0)).toAdd.toNat, ?_⟩
      rw [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp'' hy0,
        Int.toNat_of_nonneg hv]
    · rintro ⟨k, hk⟩
      have hy0 : y ≠ 0 := fun h0 ↦ zero_notMem_valuationSphere _ (h0 ▸ hk)
      refine ⟨mem_valuationBall_iff.mpr (Or.inr ?_), hy0⟩
      rw [mem_valuationSphere_iff.mp hk, WithZero.exp_le_exp]; omega
  let S : ℕ → Set K := fun k ↦ valuationSphere K (k : ℤ)
  have hint_on : IntegrableOn (fun z : K ↦ (logOrderWeight K z : ℂ))
      (⋃ k : ℕ, S k) (localAddHaar K) := by
    change IntegrableOn (fun z : K ↦ (logOrderWeight K z : ℂ))
      (⋃ k : ℕ, valuationSphere K (k : ℤ)) (localAddHaar K)
    rw [← hiUnion, integrableOn_congr_set_ae hae]
    exact (integrable_indicator_iff (isOpen_valuationBall'' 0).measurableSet).mp hint_ball0
  have hS_iUnion :
      ∫ z in ⋃ k : ℕ, S k, (logOrderWeight K z : ℂ) ∂(localAddHaar K) =
        ∑' k : ℕ, ∫ z in S k, (logOrderWeight K z : ℂ) ∂(localAddHaar K) :=
    integral_iUnion (fun k ↦ (isOpen_valuationSphere'' (k : ℤ)).measurableSet)
      (fun _ _ hij ↦ pairwiseDisjoint_valuationSphere'' (by omega)) hint_on
  rw [← setIntegral_congr_set hae, hiUnion]
  change ∫ z in ⋃ k : ℕ, S k, (logOrderWeight K z : ℂ) ∂(localAddHaar K) = _
  rw [hS_iUnion]
  have hterm (k : ℕ) :
      ∫ z in S k, (logOrderWeight K z : ℂ) ∂(localAddHaar K) =
        ((((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * ((k : ℝ) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k)) : ℝ) : ℂ) := by
    have hcongr :
        ∫ z in S k, (logOrderWeight K z : ℂ) ∂(localAddHaar K) =
          ∫ _ in S k, ((k : ℝ) : ℂ) ∂(localAddHaar K) := by
      refine setIntegral_congr_fun (isOpen_valuationSphere'' (k : ℤ)).measurableSet fun z hz ↦ ?_
      have hz0 : z ≠ 0 := fun h0 ↦ zero_notMem_valuationSphere _ (h0 ▸ hz)
      have hv := mem_valuationSphere_iff.mp hz
      rw [normalizedValuationWithZero_eq_exp'' hz0, WithZero.exp_inj] at hv
      rw [logOrderWeight_apply_ne_zero hz0, hv, Int.cast_natCast]
    rw [hcongr, setIntegral_const, Complex.real_smul, Measure.real]
    have hvol : (localAddHaar K (S k)).toReal =
        ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k * (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) := by
      dsimp only [S]
      rw [valuationSphere_eq_sdiff,
        measure_sdiff (fun z hz ↦ by
          rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hz ⊢
          have hq1 : (1 : ℚ≥0) ≤ (Nat.card 𝓀[K] : ℚ≥0) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
          exact hz.trans (zpow_le_zpow_right₀ hq1 (by omega)))
          (isOpen_valuationBall'' _).measurableSet.nullMeasurableSet
          (isCompact_valuationBall'' _).measure_lt_top.ne,
        localAddHaar_valuationBall, localAddHaar_valuationBall]
      have hle : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-((k : ℤ) + 1)) ≤
          (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(k : ℤ)) := by
        have hq1 : (1 : ℝ≥0∞) ≤ (Nat.card 𝓀[K] : ℝ≥0∞) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
        exact ENNReal.zpow_le_of_le hq1 (by omega)
      have hofReal (m : ℤ) : (Nat.card 𝓀[K] : ℝ≥0∞) ^ m =
          ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ m) := by
        rw [← Real.rpow_intCast, ← ENNReal.ofReal_rpow_of_pos hqpos, ENNReal.ofReal_natCast,
          ENNReal.rpow_intCast]
      have hto (n : ℕ) : ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n : ℤ))).toReal =
          ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ n := by
        rw [hofReal, ENNReal.toReal_ofReal (zpow_nonneg hqpos.le _), zpow_neg, zpow_natCast,
          inv_pow]
      have hne_top : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(k : ℤ)) ≠ ∞ := by
        rw [hofReal]; exact ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_sub_of_le hle hne_top]
      have hto1 : ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-((k : ℤ) + 1))).toReal =
          ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ (k + 1) := by
        have hcast : (-((k : ℤ) + 1)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast, hto (k + 1)]
      rw [hto k, hto1, pow_succ]; ring
    rw [hvol]
    push_cast; ring
  simp_rw [hterm]
  have hsum := Complex.hasSum_ofReal.mpr
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).mul_left (1 - (Nat.card 𝓀[K] : ℝ)⁻¹))
  rw [hsum.tsum_eq]
  have hne : (1 - (Nat.card 𝓀[K] : ℝ)⁻¹ : ℝ) ≠ 0 := one_sub_inv_residueCard_pos'.ne'
  have hreal : (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
      ((Nat.card 𝓀[K] : ℝ)⁻¹ / (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) ^ 2) =
      (Nat.card 𝓀[K] : ℝ)⁻¹ / (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) := by
    field_simp [hne]
  exact_mod_cast hreal

end WeilPrincipalValueAdd

section WeilPrincipalValue
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ]

/-- **Vanishing of the conductor-$0$ local principal value on $\mathbf{1}_{\mathcal{O}_K^\times}$:**
if $c(\psi) = 0$, then $\int'_{K^\times, \psi} \mathbf{1}_{\mathcal{O}_K^\times}\,d\mu_v = 0$. -/
theorem localPrincipalValue_indicator_unitFiltration_zero_of_conductor_zero (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor ψ hψ = 0) (μv : Measure Kˣ) :
    localPrincipalValue ψ hψ μv ((unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ)) = 0 := by
  rw [localPrincipalValue_def, regularizedMulIntegral_def,
    selfDualAddHaar_eq_localAddHaar_of_conductor_zero ψ hψ hc]
  suffices hint0 :
      ∫ y, (logOrderWeight K y : ℂ) *
          localFourier1D ψ (localAddHaar K)
            (shiftedHalfNorm ((unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ))) y
          ∂(localAddHaar K) = 0 by
    rw [hint0, mul_zero]
  simp_rw [localFourier1D_shiftedHalfNorm_indicator_unitFiltration_zero ψ hψ hc]
  have hpt (y : K) :
      (logOrderWeight K y : ℂ) *
          ((valuationBall K 0).indicator (fun _ ↦ (1 : ℂ)) y -
            (((Nat.card 𝓀[K] : ℝ)⁻¹ : ℝ) : ℂ) * ψ (-y) *
              (valuationBall K (-1)).indicator (fun _ ↦ (1 : ℂ)) y) =
        (valuationBall K 0).indicator (fun z ↦ (logOrderWeight K z : ℂ)) y -
          (((Nat.card 𝓀[K] : ℝ)⁻¹ : ℝ) : ℂ) *
            ((valuationBall K (-1)).indicator (fun z ↦ (logOrderWeight K z : ℂ) * ψ (-z)) y) := by
    by_cases h0 : y ∈ valuationBall K 0
    · by_cases hm1 : y ∈ valuationBall K (-1)
      · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h0,
          Set.indicator_of_mem hm1, Set.indicator_of_mem hm1]; ring
      · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h0,
          Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm1]; ring
    · by_cases hm1 : y ∈ valuationBall K (-1)
      · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h0,
          Set.indicator_of_mem hm1, Set.indicator_of_mem hm1]; ring
      · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h0,
          Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm1]; ring
  simp_rw [hpt]
  have hψ_cont : Continuous ψ := (isSmoothUnitaryAddChar_iff.mp hψ).1
  have hint_ball0 : Integrable
      ((valuationBall K 0).indicator (fun z : K ↦ (logOrderWeight K z : ℂ))) (localAddHaar K) := by
    have h := integrable_logOrderWeight_mul_of_mem_localSchwartz (localAddHaar K)
      (localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall'' 0)
        (isOpen_valuationBall'' 0) (1 : ℂ))
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ valuationBall K 0
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_one]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
  have hint_m1_ind : Integrable
      ((valuationBall K (-1)).indicator (fun z : K ↦ (logOrderWeight K z : ℂ) * ψ (-z)))
      (localAddHaar K) := by
    have hbase := integrable_logOrderWeight_mul_of_mem_localSchwartz (localAddHaar K)
      (localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall'' (-1))
        (isOpen_valuationBall'' (-1)) (1 : ℂ))
    refine Integrable.mono hbase ?_ ?_
    · exact ((hbase.aestronglyMeasurable.indicator (isOpen_valuationBall'' (-1)).measurableSet).mul
        (hψ_cont.comp continuous_neg).aestronglyMeasurable).congr
          (Eventually.of_forall fun z ↦ by
            simp only [Pi.mul_apply, Function.comp_apply]
            by_cases hz : z ∈ valuationBall K (-1)
            · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz,
                mul_one]
            · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul])
    · filter_upwards with z
      by_cases hz : z ∈ valuationBall K (-1)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_one, norm_mul,
          (isSmoothUnitaryAddChar_iff.mp hψ).2.1 (-z), mul_one]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
  have hint_ballm1 : Integrable
      (fun y : K ↦ (((Nat.card 𝓀[K] : ℝ)⁻¹ : ℝ) : ℂ) *
        (valuationBall K (-1)).indicator (fun z : K ↦ (logOrderWeight K z : ℂ) * ψ (-z)) y)
      (localAddHaar K) := hint_m1_ind.const_mul _
  rw [integral_sub hint_ball0 hint_ballm1, integral_const_mul,
    integral_indicator (isOpen_valuationBall'' 0).measurableSet,
    integral_indicator (isOpen_valuationBall'' (-1)).measurableSet]
  have hunion : valuationSphere K (-1) ∪ valuationBall K 0 = valuationBall K (-1) := by
    rw [valuationSphere_eq_sdiff]
    have hsub : valuationBall K (0 : ℤ) ⊆ valuationBall K (-1) := fun z hz ↦ by
      rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hz ⊢
      have hq : (1 : ℚ≥0) ≤ (Nat.card 𝓀[K] : ℚ≥0) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
      exact hz.trans (by simp [hq])
    simpa [show (-1 : ℤ) + 1 = 0 by ring] using sdiff_union_of_subset hsub
  have hdisj : Disjoint (valuationSphere K (-1)) (valuationBall K 0) := by
    rw [valuationSphere_eq_sdiff, show (-1 : ℤ) + 1 = 0 by ring]
    exact disjoint_sdiff_left
  have hint_m1_on : IntegrableOn (fun z : K ↦ (logOrderWeight K z : ℂ) * ψ (-z))
      (valuationBall K (-1)) (localAddHaar K) :=
    (integrable_indicator_iff (isOpen_valuationBall'' (-1)).measurableSet).mp hint_m1_ind
  have hsubS : valuationSphere K (-1) ⊆ valuationBall K (-1) := by
    rw [← hunion]; exact subset_union_left
  have hsubB : valuationBall K 0 ⊆ valuationBall K (-1) := by
    rw [← hunion]; exact subset_union_right
  rw [← hunion, setIntegral_union hdisj (isOpen_valuationBall'' 0).measurableSet
    (hint_m1_on.mono_set hsubS) (hint_m1_on.mono_set hsubB)]
  have hball0_psi :
      ∫ z in valuationBall K 0, (logOrderWeight K z : ℂ) * ψ (-z) ∂(localAddHaar K) =
        ∫ z in valuationBall K 0, (logOrderWeight K z : ℂ) ∂(localAddHaar K) := by
    refine setIntegral_congr_fun (isOpen_valuationBall'' 0).measurableSet fun z hz ↦ ?_
    have htriv : ψ (-z) = 1 :=
      addCharConductor_trivial ψ hψ (hc ▸ neg_mem_valuationBall hz)
    rw [htriv, mul_one]
  have hsphere_val :
      ∫ z in valuationSphere K (-1), (logOrderWeight K z : ℂ) * ψ (-z) ∂(localAddHaar K) = 1 := by
    have hconst :
        ∫ z in valuationSphere K (-1), (logOrderWeight K z : ℂ) * ψ (-z) ∂(localAddHaar K) =
          (-1 : ℂ) * ∫ z in valuationSphere K (-1), ψ (-z) ∂(localAddHaar K) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (isOpen_valuationSphere'' (-1)).measurableSet fun z hz ↦ ?_
      have hz0 : z ≠ 0 := fun h0 ↦ zero_notMem_valuationSphere (-1) (h0 ▸ hz)
      have hv := mem_valuationSphere_iff.mp hz
      rw [normalizedValuationWithZero_eq_exp'' hz0, WithZero.exp_inj] at hv
      rw [logOrderWeight_apply_ne_zero hz0, hv]
      norm_num
    rw [hconst]
    have hψ_int_ball (n : ℤ) : IntegrableOn (fun z : K ↦ ψ (-z)) (valuationBall K n)
        (localAddHaar K) :=
      (hψ_cont.comp continuous_neg).continuousOn.integrableOn_compact (isCompact_valuationBall'' n)
    have hsum_psi := setIntegral_union hdisj (isOpen_valuationBall'' 0).measurableSet
      ((hψ_int_ball (-1)).mono_set hsubS) (hψ_int_ball 0)
    rw [hunion] at hsum_psi
    have hint_m1_zero : ∫ z in valuationBall K (-1), ψ (-z) ∂(localAddHaar K) = 0 := by
      have h := setIntegral_valuationBall_addChar ψ hψ (localAddHaar K) (-1) (-1 : K)
      simp only [mul_neg_one] at h
      rw [h, hc, zero_sub, neg_neg]
      have hnot : (-1 : K) ∉ valuationBall K 1 := by
        rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, normalizedAbsoluteValue_neg',
          map_one, not_le]
        have hq : (1 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := by
          exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
        exact zpow_lt_one_of_neg₀ hq (by omega)
      rw [Set.indicator_of_notMem hnot]
    have hint_0_one : ∫ z in valuationBall K 0, ψ (-z) ∂(localAddHaar K) = 1 := by
      have h := setIntegral_congr_fun (μ := localAddHaar K)
        (isOpen_valuationBall'' 0).measurableSet fun z hz ↦
        addCharConductor_trivial ψ hψ (hc ▸ neg_mem_valuationBall hz)
      rw [h, setIntegral_const, Measure.real, localAddHaar_valuationBall, neg_zero, zpow_zero,
        ENNReal.toReal_one, Complex.real_smul, Complex.ofReal_one, mul_one]
    rw [hint_m1_zero, hint_0_one] at hsum_psi
    have hsph_neg1 : ∫ z in valuationSphere K (-1), ψ (-z) ∂(localAddHaar K) = -1 := by
      linear_combination -hsum_psi
    rw [hsph_neg1]; ring
  rw [hball0_psi, hsphere_val, setIntegral_logOrderWeight_valuationBall_zero]
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hreal : q⁻¹ / (1 - q⁻¹) - q⁻¹ * (1 + q⁻¹ / (1 - q⁻¹)) = 0 := by
    have hq_ne : q ≠ 0 := residueCard_pos' (K := K) |>.ne'
    have hq1 : (q - 1 : ℝ) ≠ 0 := sub_ne_zero.mpr (residueCard_gt_one' (K := K) |>.ne')
    have h1q : (1 - q⁻¹ : ℝ) = (q - 1) / q := by field_simp [hq_ne]
    rw [h1q]
    field_simp [hq_ne, hq1]
    ring
  exact_mod_cast hreal

/-- **Exact evaluation of `localPrincipalValue` on $\mathbf{1}_{\mathcal{O}_K^\times}$ for any
additive character $\psi$:**
$$\int'_{K^\times, \psi} \mathbf{1}_{\mathcal{O}_K^\times}\,d\mu_v
  = c(\psi)\,\mu_v(\mathcal{O}_K^\times).$$ -/
theorem localPrincipalValue_indicator_unitFiltration_zero (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (μv : Measure Kˣ) :
    localPrincipalValue ψ hψ μv ((unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ)) =
      (addCharConductor ψ hψ : ℂ) * (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) := by
  obtain ⟨x, hx⟩ := normalizedValuation_surjective (K := K) (.ofAdd (addCharConductor ψ hψ))
  have htwist := localPrincipalValue_twistAddChar ψ hψ x μv
    indicator_unitFiltration_zero_mem_localSchwartz
  have hc0 : addCharConductor (twistAddChar ψ (x : K)) (isSmoothUnitaryAddChar_twistAddChar hψ x) =
      0 := by
    rw [addCharConductor_twistAddChar ψ hψ x, hx, toAdd_ofAdd, sub_self]
  rw [localPrincipalValue_indicator_unitFiltration_zero_of_conductor_zero _ _ hc0 μv] at htwist
  have h1 : ((unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ)) 1 = 1 :=
    Set.indicator_of_mem (one_mem _) _
  have hlog : Real.log (normalizedAbsoluteValue K (x : K) : ℝ) /
      Real.log (Nat.card 𝓀[K] : ℝ) = -(addCharConductor ψ hψ : ℝ) := by
    have hlogq_ne : Real.log (Nat.card 𝓀[K] : ℝ) ≠ 0 := (Real.log_pos residueCard_gt_one').ne'
    rw [normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast, hx, toAdd_ofAdd,
      Real.log_zpow, mul_div_cancel_right₀ _ hlogq_ne, Int.cast_neg]
  rw [h1, one_mul, hlog] at htwist
  push_cast at htwist
  linear_combination -htwist

end WeilPrincipalValue

section WeilPrincipalValueDef
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- **Weil's nonarchimedean principal value functional** $\mathrm{PF}_0$ on $C_c^\infty(K^\times)$
(with respect to the canonical modulated measure $\mu_{\mathrm{can}} = \log q \cdot \mu_K^\times$):
$$\mathrm{PF}_0 \int_{K^\times} \frac{f(x)\lvert x \rvert_K^{1/2}}{\lvert 1 - x \rvert_K}\,
    d\mu_{\mathrm{can}}(x)
  = \log q \int_{K^\times \setminus \mathcal{O}_K^\times}
      \frac{f(g)\lvert g \rvert_K^{1/2}}{\lvert 1 - g \rvert_K}\,d\mu_K^\times(g)
  + \log q \int_{\mathcal{O}_K^\times}
      \frac{(f(g) - f(1))\lvert g \rvert_K^{1/2}}{\lvert 1 - g \rvert_K}\,d\mu_K^\times(g).$$ -/
noncomputable def weilPrincipalValue (f : Kˣ → ℂ) : ℂ :=
  (Real.log (Nat.card 𝓀[K] : ℝ) : ℂ) *
    ∫ g in ((unitFiltration K 0 : Set Kˣ)ᶜ),
      f g * (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
        (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K) +
  (Real.log (Nat.card 𝓀[K] : ℝ) : ℂ) *
    ∫ g in (unitFiltration K 0 : Set Kˣ),
      (f g - f 1) * (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
        (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K)

/-- Definitional formula for `TauCeti.weilPrincipalValue`. -/
theorem weilPrincipalValue_def (f : Kˣ → ℂ) :
    weilPrincipalValue f =
      (Real.log (Nat.card 𝓀[K] : ℝ) : ℂ) *
        ∫ g in ((unitFiltration K 0 : Set Kˣ)ᶜ),
          f g * (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
            (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K) +
      (Real.log (Nat.card 𝓀[K] : ℝ) : ℂ) *
        ∫ g in (unitFiltration K 0 : Set Kˣ),
          (f g - f 1) * (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
            (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K) := rfl

/-- `weilPrincipalValue` vanishes on the zero function. -/
@[simp, grind =]
theorem weilPrincipalValue_zero : weilPrincipalValue (K := K) 0 = 0 := by
  simp [weilPrincipalValue_def]

/-- `weilPrincipalValue` vanishes on $\mathbf{1}_{\mathcal{O}_K^\times}$ (unit-group norm form). -/
@[simp]
theorem weilPrincipalValue_indicator_unitGroup :
    weilPrincipalValue
      (((ValuativeRel.valuation K).valuationSubring.unitGroup : Set Kˣ).indicator
        fun _ ↦ (1 : ℂ)) = 0 := by
  rw [weilPrincipalValue_def]
  have h1 : ∫ g in ((unitFiltration K 0 : Set Kˣ)ᶜ),
      (((ValuativeRel.valuation K).valuationSubring.unitGroup : Set Kˣ).indicator
          fun _ ↦ (1 : ℂ)) g *
        (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
          (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K) = 0 := by
    rw [setIntegral_congr_fun (isOpen_unitFiltration 0).isClosed_compl.measurableSet
      (g := fun _ ↦ (0 : ℂ)) fun g hg ↦ by
        rw [unitFiltration_zero] at hg
        rw [Set.indicator_of_notMem hg, zero_mul],
      integral_zero]
  have h2 : ∫ g in (unitFiltration K 0 : Set Kˣ),
      ((((ValuativeRel.valuation K).valuationSubring.unitGroup : Set Kˣ).indicator
          fun _ ↦ (1 : ℂ)) g -
        (((ValuativeRel.valuation K).valuationSubring.unitGroup : Set Kˣ).indicator
          fun _ ↦ (1 : ℂ)) 1) *
        (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
          (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K) = 0 := by
    rw [setIntegral_congr_fun (isOpen_unitFiltration 0).measurableSet
      (g := fun _ ↦ (0 : ℂ)) fun g hg ↦ by
        rw [unitFiltration_zero] at hg
        rw [Set.indicator_of_mem hg, Set.indicator_of_mem (one_mem _), sub_self, zero_mul],
      integral_zero]
  rw [h1, h2, mul_zero, add_zero]

/-- `weilPrincipalValue` vanishes on $\mathbf{1}_{\mathcal{O}_K^\times}$. -/
theorem weilPrincipalValue_indicator_unitFiltration_zero :
    weilPrincipalValue ((unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ)) = 0 := by
  rw [unitFiltration_zero]
  exact weilPrincipalValue_indicator_unitGroup

omit [MeasurableSpace Kˣ] [BorelSpace Kˣ] in
/-- **Open-neighborhood vanishing near $1$:** for every $f \in C_c^\infty(K^\times)$, there exists
$n \in \mathbb{N}$ such that $f(g) - f(1) = 0$ on the open compact subgroup
$U_K^{(n)} \subseteq \mathcal{O}_K^\times$. -/
theorem exists_unitFiltration_sub_eq_zero_of_mem_localSchwartz {f : Kˣ → ℂ}
    (hf : f ∈ localSchwartz Kˣ) :
    ∃ n : ℕ, ∀ g ∈ unitFiltration K n, f g - f 1 = 0 := by
  obtain ⟨n, -, hn⟩ :=
    hasBasis_nhds_one_unitFiltration.mem_iff.mp ((mem_localSchwartz_iff.mp hf).1.eventually_eq 1)
  exact ⟨n, fun g hg ↦ sub_eq_zero.mpr (hn hg)⟩

omit [MeasurableSpace Kˣ] [BorelSpace Kˣ] in
private lemma weilSubKernel_mem_localSchwartz {f : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ) :
    (fun x : Kˣ ↦ (f x - f 1 * ((unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ)) x) *
      (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
        (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ)) ∈ localSchwartz Kˣ := by
  let indU : Kˣ → ℂ := (unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ)
  let g : Kˣ → ℂ := f - f 1 • indU
  have hg_mem : g ∈ localSchwartz Kˣ :=
    sub_mem hf (Submodule.smul_mem _ (f 1)
      (localSchwartz_indicator_isCompact_isOpen (isCompact_unitFiltration 0)
        (isOpen_unitFiltration 0) (1 : ℂ)))
  have hg1 : g 1 = 0 := by
    change f 1 - f 1 * indU 1 = 0
    rw [show indU 1 = 1 from Set.indicator_of_mem (one_mem _) _, mul_one, sub_self]
  rcases mem_localSchwartz_iff.mp hg_mem with ⟨hg_lc, hg_supp⟩
  refine mem_localSchwartz_iff.mpr ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_,
    hg_supp.mul_right⟩
  by_cases hx1 : x = 1
  · filter_upwards [hg_lc.eventually_eq x] with y hy
    have hgy : g y = 0 := hy.trans (hx1 ▸ hg1)
    have hgx : g x = 0 := hx1 ▸ hg1
    change g y * _ = g x * _
    rw [hgy, hgx, zero_mul, zero_mul]
  · have h1x_ne : (1 : K) - (x : K) ≠ 0 := sub_ne_zero.mpr fun h ↦ hx1 (Units.ext h.symm)
    set m : ℤ := (normalizedValuation K (Units.mk0 (1 - (x : K)) h1x_ne)).toAdd
    have h1_open : IsOpen {y : Kˣ | (1 : K) - (y : K) ∈ valuationSphere K m} :=
      (isOpen_valuationSphere'' m).preimage (continuous_const.sub Units.continuous_val)
    have hx_sph : (1 : K) - (x : K) ∈ valuationSphere K m := by
      rw [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp'' h1x_ne]
    filter_upwards [hg_lc.eventually_eq x,
      isLocallyConstant_normalizedAbsoluteValue_units.eventually_eq x,
      h1_open.mem_nhds hx_sph] with y hy1 hy2 hy3
    have h1y_eq : (normalizedAbsoluteValue K (1 - (y : K)) : ℝ) =
        (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) := by
      rw [mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hy3,
        mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hx_sph]
    change g y * _ = g x * _
    rw [hy1, hy2, h1y_eq]

/-- **Integrability outside $\mathcal{O}_K^\times$:** for $f \in C_c^\infty(K^\times)$ and any
multiplicative Haar measure $\mu_v$ on $K^\times$,
$g \mapsto f(g)\,\lvert g \rvert_K^{1/2} / \lvert 1 - g \rvert_K$ is $\mu_v$-integrable on
$K^\times \setminus \mathcal{O}_K^\times$. -/
theorem integrableOn_weilPrincipalValue_compl (μv : Measure Kˣ) [μv.IsHaarMeasure]
    {f : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ) :
    IntegrableOn (fun g : Kˣ ↦ f g * (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
        (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ))
      ((unitFiltration K 0 : Set Kˣ)ᶜ) μv := by
  have hint := (localSchwartz_integrable μv (weilSubKernel_mem_localSchwartz hf)).integrableOn
    (s := (unitFiltration K 0 : Set Kˣ)ᶜ)
  refine hint.congr_fun (fun g hg ↦ ?_) (isOpen_unitFiltration 0).isClosed_compl.measurableSet
  dsimp only
  rw [Set.indicator_of_notMem hg, mul_zero, sub_zero]

/-- **Integrability on $\mathcal{O}_K^\times$:** for $f \in C_c^\infty(K^\times)$ and any
multiplicative Haar measure $\mu_v$ on $K^\times$,
$g \mapsto (f(g) - f(1))\,\lvert g \rvert_K^{1/2} / \lvert 1 - g \rvert_K$ is $\mu_v$-integrable on
$\mathcal{O}_K^\times$. -/
theorem integrableOn_weilPrincipalValue_unitFiltration (μv : Measure Kˣ) [μv.IsHaarMeasure]
    {f : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ) :
    IntegrableOn (fun g : Kˣ ↦ (f g - f 1) *
        (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
          (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ))
      (unitFiltration K 0 : Set Kˣ) μv := by
  have hint := (localSchwartz_integrable μv (weilSubKernel_mem_localSchwartz hf)).integrableOn
    (s := (unitFiltration K 0 : Set Kˣ))
  refine hint.congr_fun (fun g hg ↦ ?_) (isOpen_unitFiltration 0).measurableSet
  dsimp only
  rw [Set.indicator_of_mem hg, mul_one]

/-- Expression of `weilPrincipalValue f` using an arbitrary multiplicative Haar measure $\mu_v$ on
$K^\times$ normalized by $\log q / \mu_v(\mathcal{O}_K^\times)$. -/
theorem weilPrincipalValue_eq_haar (μv : Measure Kˣ) [μv.IsHaarMeasure] (f : Kˣ → ℂ) :
    weilPrincipalValue f =
      ((Real.log (Nat.card 𝓀[K] : ℝ) / μv.real (unitFiltration K 0 : Set Kˣ) : ℝ) : ℂ) *
        (∫ g in ((unitFiltration K 0 : Set Kˣ)ᶜ),
            f g * (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
              (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ) ∂μv +
          ∫ g in (unitFiltration K 0 : Set Kˣ),
            (f g - f 1) * (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
              (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ) ∂μv) := by
  have hvol_pos : 0 < μv.real (unitFiltration K 0 : Set Kˣ) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos
      ((isOpen_unitFiltration 0).measure_pos μv ⟨1, one_mem _⟩).ne'
      (isCompact_unitFiltration 0).measure_lt_top.ne
  have hvol_ne : (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) ≠ 0 := by exact_mod_cast hvol_pos.ne'
  have hscale (G : Kˣ → ℂ) (s : Set Kˣ) :
      ∫ g in s, G g ∂μv =
        (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) * ∫ g in s, G g ∂(localMulHaar K) := by
    conv_lhs => rw [haar_units_eq_smul_localMulHaar' μv]
    rw [Measure.restrict_smul, integral_smul_measure, Complex.real_smul, Measure.real]
  rw [weilPrincipalValue_def, hscale _ ((unitFiltration K 0 : Set Kˣ)ᶜ),
    hscale _ (unitFiltration K 0 : Set Kˣ), Complex.ofReal_div]
  field_simp [hvol_ne]

/-- Complex-scalar homogeneity of `weilPrincipalValue`. -/
theorem weilPrincipalValue_smul (c : ℂ) (f : Kˣ → ℂ) :
    weilPrincipalValue (c • f) = c * weilPrincipalValue f := by
  rw [weilPrincipalValue_def, weilPrincipalValue_def]
  have h1 : (fun g : Kˣ ↦ (c • f) g * (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
      (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ)) =
      fun g : Kˣ ↦ c * (f g * (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
        (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ)) := by
    ext g; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have h2 : (fun g : Kˣ ↦ ((c • f) g - (c • f) 1) *
      (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
        (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ)) =
      fun g : Kˣ ↦ c * ((f g - f 1) * (((normalizedAbsoluteValue K (g : K) : ℝ) ^ (1 / 2 : ℝ) /
        (normalizedAbsoluteValue K (1 - (g : K)) : ℝ) : ℝ) : ℂ)) := by
    ext g; simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h2, integral_const_mul, integral_const_mul]
  ring

/-- Additivity of `weilPrincipalValue` on $C_c^\infty(K^\times)$. -/
theorem weilPrincipalValue_add {f g : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ)
    (hg : g ∈ localSchwartz Kˣ) :
    weilPrincipalValue (f + g) = weilPrincipalValue f + weilPrincipalValue g := by
  rw [weilPrincipalValue_def, weilPrincipalValue_def, weilPrincipalValue_def]
  have h1 : ∫ x in ((unitFiltration K 0 : Set Kˣ)ᶜ),
      (f + g) x * (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
        (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K) =
      (∫ x in ((unitFiltration K 0 : Set Kˣ)ᶜ),
        f x * (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
          (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K)) +
      (∫ x in ((unitFiltration K 0 : Set Kˣ)ᶜ),
        g x * (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
          (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K)) := by
    simp_rw [Pi.add_apply, add_mul]
    exact integral_add (integrableOn_weilPrincipalValue_compl (localMulHaar K) hf)
      (integrableOn_weilPrincipalValue_compl (localMulHaar K) hg)
  have h2 : ∫ x in (unitFiltration K 0 : Set Kˣ),
      ((f + g) x - (f + g) 1) * (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
        (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K) =
      (∫ x in (unitFiltration K 0 : Set Kˣ),
        (f x - f 1) * (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
          (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K)) +
      (∫ x in (unitFiltration K 0 : Set Kˣ),
        (g x - g 1) * (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
          (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K)) := by
    simp_rw [Pi.add_apply, show ∀ a b c d : ℂ, a + b - (c + d) = (a - c) + (b - d) by intros; ring,
      add_mul]
    exact integral_add (integrableOn_weilPrincipalValue_unitFiltration (localMulHaar K) hf)
      (integrableOn_weilPrincipalValue_unitFiltration (localMulHaar K) hg)
  rw [h1, h2]
  ring

/-- Subtractivity of `weilPrincipalValue` on $C_c^\infty(K^\times)$. -/
theorem weilPrincipalValue_sub {f g : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ)
    (hg : g ∈ localSchwartz Kˣ) :
    weilPrincipalValue (f - g) = weilPrincipalValue f - weilPrincipalValue g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g,
    weilPrincipalValue_add hf (Submodule.smul_mem _ (-1) hg), weilPrincipalValue_smul]
  ring

end WeilPrincipalValueDef

section WeilPrincipalValueComparison
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- **Weil's Principal Value Formula over a nonarchimedean local field:** for every smooth
nontrivial unitary additive character $\psi$ on $K$, every multiplicative Haar measure $\mu_v$ on
$K^\times$, and every $f \in C_c^\infty(K^\times)$,
$$\frac{\log q}{\mu_v(\mathcal{O}_K^\times)} \int'_{K^\times, \psi} f\,d\mu_v
  = \mathrm{PF}_0 \int_{K^\times} \frac{f(x)\lvert x \rvert_K^{1/2}}{\lvert 1 - x \rvert_K}\,
      d\mu_{\mathrm{can}}(x) + c(\psi)\,(\log q)\,f(1).$$ -/
theorem localPrincipalValue_eq_weilPrincipalValue (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (μv : Measure Kˣ) [μv.IsHaarMeasure]
    {f : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ) :
    ((Real.log (Nat.card 𝓀[K] : ℝ) / μv.real (unitFiltration K 0 : Set Kˣ) : ℝ) : ℂ) *
        localPrincipalValue ψ hψ μv f =
      weilPrincipalValue f +
        (addCharConductor ψ hψ : ℂ) * (Real.log (Nat.card 𝓀[K] : ℝ) : ℂ) * f 1 := by
  have hvol_pos : 0 < μv.real (unitFiltration K 0 : Set Kˣ) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos
      ((isOpen_unitFiltration 0).measure_pos μv ⟨1, one_mem _⟩).ne'
      (isCompact_unitFiltration 0).measure_lt_top.ne
  have hvol_ne : (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) ≠ 0 := by exact_mod_cast hvol_pos.ne'
  let indU : Kˣ → ℂ := (unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ)
  let g : Kˣ → ℂ := f - f 1 • indU
  have hindU_mem : indU ∈ localSchwartz Kˣ := indicator_unitFiltration_zero_mem_localSchwartz
  have hsmul_mem : f 1 • indU ∈ localSchwartz Kˣ := Submodule.smul_mem _ (f 1) hindU_mem
  have hg_mem : g ∈ localSchwartz Kˣ := sub_mem hf hsmul_mem
  have hg1 : g 1 = 0 := by
    change f 1 - f 1 * indU 1 = 0
    rw [show indU 1 = 1 from Set.indicator_of_mem (one_mem _) _, mul_one, sub_self]
  have hf_eq : f = g + f 1 • indU := by ext x; simp [g]
  have hlpv_split :
      localPrincipalValue ψ hψ μv f =
        localPrincipalValue ψ hψ μv g +
          f 1 * ((addCharConductor ψ hψ : ℂ) * (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ)) := by
    conv_lhs => rw [hf_eq]
    rw [localPrincipalValue_add ψ hψ μv hg_mem hsmul_mem,
      localPrincipalValue_smul, localPrincipalValue_indicator_unitFiltration_zero ψ hψ μv]
  have hlpv_g :
      ((Real.log (Nat.card 𝓀[K] : ℝ) / μv.real (unitFiltration K 0 : Set Kˣ) : ℝ) : ℂ) *
          localPrincipalValue ψ hψ μv g =
        weilPrincipalValue f := by
    rw [localPrincipalValue_eq_integral_of_apply_one ψ hψ μv hg_mem hg1]
    have hint_scale :
        ∫ x : Kˣ, g x * (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
            (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ) ∂μv =
          (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) *
            ∫ x : Kˣ, g x * (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
              (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ) ∂(localMulHaar K) := by
      conv_lhs => rw [haar_units_eq_smul_localMulHaar' μv]
      rw [integral_smul_measure, Complex.real_smul, Measure.real]
    rw [hint_scale, Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hvol_ne]
    let H : Kˣ → ℂ := fun x ↦
      (f x - f 1 * ((unitFiltration K 0 : Set Kˣ).indicator fun _ ↦ (1 : ℂ)) x) *
        (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
          (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ)
    have hH_eq : (fun x : Kˣ ↦ g x * (((normalizedAbsoluteValue K (x : K) : ℝ) ^ (1 / 2 : ℝ) /
        (normalizedAbsoluteValue K (1 - (x : K)) : ℝ) : ℝ) : ℂ)) = H := rfl
    have hH_int : Integrable H (localMulHaar K) :=
      localSchwartz_integrable (localMulHaar K) (weilSubKernel_mem_localSchwartz hf)
    rw [hH_eq]
    have hsplit := integral_add_compl (isOpen_unitFiltration 0).measurableSet hH_int
    rw [← hsplit, mul_add, add_comm, weilPrincipalValue_def]
    congr 1
    · congr 1
      refine setIntegral_congr_fun (isOpen_unitFiltration 0).isClosed_compl.measurableSet
        fun x hx ↦ ?_
      change g x * _ = f x * _
      rw [show g x = f x by
        change f x - f 1 * indU x = f x
        rw [show indU x = 0 from Set.indicator_of_notMem hx _, mul_zero, sub_zero]]
    · congr 1
      refine setIntegral_congr_fun (isOpen_unitFiltration 0).measurableSet fun x hx ↦ ?_
      change g x * _ = (f x - f 1) * _
      rw [show g x = f x - f 1 by
        change f x - f 1 * indU x = f x - f 1
        rw [show indU x = 1 from Set.indicator_of_mem hx _, mul_one]]
  rw [hlpv_split, mul_add, hlpv_g]
  congr 1
  rw [Complex.ofReal_div]
  field_simp [hvol_ne]

/-- **Weil's principal value equals the conductor-$0$ normalized local principal value** (with
respect to `localMulHaar K`):
$$\mathrm{PF}_0 \int_{K^\times} \frac{f(x)\lvert x \rvert_K^{1/2}}{\lvert 1 - x \rvert_K}\,
    d\mu_{\mathrm{can}}(x)
  = (\log q) \int'_{K^\times, \psi} f\,d\mu_K^\times$$
whenever $c(\psi) = 0$. -/
theorem weilPrincipalValue_eq_log_mul_localPrincipalValue_of_conductor_zero (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor ψ hψ = 0)
    {f : Kˣ → ℂ} (hf : f ∈ localSchwartz Kˣ) :
    weilPrincipalValue f =
      (Real.log (Nat.card 𝓀[K] : ℝ) : ℂ) * localPrincipalValue ψ hψ (localMulHaar K) f := by
  have h := localPrincipalValue_eq_weilPrincipalValue ψ hψ (localMulHaar K) hf
  rw [hc, Int.cast_zero, zero_mul, zero_mul, add_zero, Measure.real,
    localMulHaar_unitFiltration_zero_raw, ENNReal.toReal_one, div_one] at h
  exact h.symm

end WeilPrincipalValueComparison

end TauCeti
