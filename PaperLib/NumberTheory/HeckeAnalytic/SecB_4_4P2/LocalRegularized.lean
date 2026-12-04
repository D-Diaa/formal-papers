module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.NonArchimedeanKernel
public import PaperLib.NumberTheory.LocalField.LocalFourier

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Support

/-!
# Local Regularized Multiplicative Integrals over Nonarchimedean Local Fields

This module develops one-dimensional self-dual Fourier analysis, the logarithmic valuation weight
and distribution, and regularized multiplicative integrals over any nonarchimedean local field $K$.

Given a smooth nontrivial unitary additive character $\psi : K \to \mathbb{C}^\times$, its exact
valuation-ball conductor $c(\psi) \in \mathbb{Z}$ (bridged transparently to
`HeckeAnalytic.addCharConductor` from `NonArchimedeanKernel`) determines the self-dual additive
Haar measure $\mu_\psi = q^{c(\psi)/2}\,\mu_K$ under which the one-dimensional Fourier transform
$\widehat{f}_{\psi}(y) = \int_K f(u)\,\psi(u y)\,d\mu_\psi(u)$ satisfies exact inversion
$\widehat{\widehat{f}}_\psi(z) = f(-z)$ on $C_c^\infty(K)$. Weighting $\widehat{f}_\psi$ by the
logarithmic valuation $y \mapsto -\log \lvert y \rvert_K / \log q = v_K(y)$ yields the regularized
multiplicative integral, whose character-twist cocycle matches the dilation law of the logarithmic
valuation distribution and which coincides with $\int_{K^\times} f(g)\,d\mu_v(g)$ whenever
$f(0) = 0$.

## Main definitions

* `TauCeti.addCharConductor`: transparent compatibility alias for `HeckeAnalytic.addCharConductor`.
* `TauCeti.twistAddChar`, `TauCeti.selfDualAddHaar`: multiplicative character twists and self-dual
  additive Haar measure $\mu_\psi = q^{c(\psi)/2}\,\mu_K$.
* `TauCeti.localFourier1D`: one-dimensional local Fourier transform on $K$.
* `TauCeti.logOrderWeight`, `TauCeti.logOrderDist`: logarithmic valuation weight and distribution.
* `TauCeti.regularizedMulIntegral`: regularized multiplicative integral on $K$.

## Main results

* `TauCeti.addCharConductor_eq_heckeAnalytic`, `TauCeti.addCharConductor_twistAddChar`,
  `TauCeti.selfDualAddHaar_twistAddChar`: conductor bridge, twist shift, and Plancherel scaling.
* `TauCeti.setIntegral_valuationBall_addChar`, `TauCeti.localFourier1D_coset_indicator`,
  `TauCeti.localFourier1D_mem_localSchwartz`, `TauCeti.localFourier1D_inv_selfDual`,
  `TauCeti.integral_localFourier1D_selfDual`: character orthogonality, Schwartz--Bruhat
  preservation, and self-dual Fourier inversion on $C_c^\infty(K)$.
* `TauCeti.integrable_logOrderWeight_mul_of_mem_localSchwartz`, `TauCeti.logOrderDist_dilate`:
  integrability and dilation scaling law for the logarithmic valuation weight.
* `TauCeti.regularizedMulIntegral_twistAddChar`,
  `TauCeti.regularizedMulIntegral_eq_integral_of_apply_zero`: character-twist cocycle and
  identification with the multiplicative Haar integral when $f(0) = 0$.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in Algebraic Number
  Theory (Brighton, 1965), Academic Press, 1967, pp. 305--347.
* A. Weil, *Sur les "formules explicites" de la théorie des nombres premiers*, Comm. Sém. Math.
  Univ. Lund 1952, Tome Supplémentaire, pp. 252--265.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise WithZero

namespace TauCeti

/-! ### Private Local-Field Helpers -/

section PrivateHelpers
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma residueCard_gt_one : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma residueCard_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) :=
  zero_lt_one.trans residueCard_gt_one

private lemma one_sub_inv_residueCard_pos : 0 < (1 : ℝ) - (Nat.card 𝓀[K] : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ residueCard_gt_one)

private lemma ennreal_residueCard_zpow_eq_ofReal (n : ℤ) :
    (Nat.card 𝓀[K] : ℝ≥0∞) ^ n = ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ n) := by
  rw [← Real.rpow_intCast, ← ENNReal.ofReal_rpow_of_pos residueCard_pos, ENNReal.ofReal_natCast,
    ENNReal.rpow_intCast]

private lemma ennreal_residueCard_zpow_toReal (n : ℤ) :
    ((Nat.card 𝓀[K] : ℝ≥0∞) ^ n).toReal = (Nat.card 𝓀[K] : ℝ) ^ n := by
  rw [ennreal_residueCard_zpow_eq_ofReal, ENNReal.toReal_ofReal (zpow_nonneg residueCard_pos.le n)]

private lemma normalizedValuationWithZero_eq_exp' {x : K} (hx : x ≠ 0) :
    normalizedValuationWithZero K x =
      WithZero.exp (normalizedValuation K (Units.mk0 x hx)).toAdd := by
  have h := normalizedValuationWithZero_coe (Units.mk0 x hx)
  rw [Units.val_mk0] at h; rw [h, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]

private lemma normalizedAbsoluteValue_coe_real (x : Kˣ) :
    (normalizedAbsoluteValue K (x : K) : ℝ) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(normalizedValuation K x).toAdd : ℤ) := by
  rw [normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast]

private lemma normalizedAbsoluteValue_neg (w : K) :
    normalizedAbsoluteValue K (-w) = normalizedAbsoluteValue K w := by
  rw [neg_eq_neg_one_mul, map_mul]
  have h := normalizedAbsoluteValue_eq_one_of_isOfFinOrder (x := (-1 : Kˣ))
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩)
  rw [Units.val_neg, Units.val_one] at h; rw [h, one_mul]

private lemma valuationBall_antitone' : Antitone (valuationBall K) :=
  fun _ _ hmn _ hx ↦
    (mem_valuationBall_iff.mp hx).elim (fun h0 ↦ mem_valuationBall_iff.mpr (Or.inl h0))
      (fun h ↦ mem_valuationBall_iff.mpr (Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)))

private lemma isOpen_valuationBall' (n : ℤ) : IsOpen (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ n ▸ Valuation.isOpen_integer.smul₀ (ϖ ^ n : Kˣ).ne_zero

private lemma isCompact_valuationBall' (n : ℤ) : IsCompact (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

private lemma isOpen_valuationSphere' (n : ℤ) : IsOpen (valuationSphere K n) := by
  rw [valuationSphere_eq_sdiff]
  exact (isOpen_valuationBall' n).sdiff (isCompact_valuationBall' (n + 1)).isClosed

private lemma pairwiseDisjoint_valuationSphere' :
    Pairwise (Function.onFun Disjoint (valuationSphere K)) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦
    hmn (WithZero.exp_injective ((mem_valuationSphere_iff.mp hm).symm.trans
      (mem_valuationSphere_iff.mp hn)))

private lemma units_mul_mem_valuationBall {x : Kˣ} {n : ℤ} {z : K}
    (hz : z ∈ valuationBall K n) :
    (x : K) * z ∈ valuationBall K ((normalizedValuation K x).toAdd + n) := by
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hz ⊢
  rw [map_mul, normalizedAbsoluteValue_coe, neg_add, zpow_add₀ hq0]
  exact mul_le_mul_of_nonneg_left hz (zpow_nonneg (Nat.cast_nonneg _) _)

private lemma normalizedAbsoluteValue_one_add_eq_one_of_lt_one {w : K}
    (hw : normalizedAbsoluteValue K w < 1) : normalizedAbsoluteValue K (1 + w) = 1 := by
  refine le_antisymm
    ((isNonarchimedean_normalizedAbsoluteValue 1 w).trans (max_le (by simp) hw.le)) ?_
  by_contra hlt; push Not at hlt
  have hneg : normalizedAbsoluteValue K (-w) < 1 := by rwa [normalizedAbsoluteValue_neg]
  exact lt_irrefl (1 : ℚ≥0) (calc
    (1 : ℚ≥0) = normalizedAbsoluteValue K ((1 + w) + (-w)) := by simp
    _ ≤ max (normalizedAbsoluteValue K (1 + w)) (normalizedAbsoluteValue K (-w)) :=
      isNonarchimedean_normalizedAbsoluteValue _ _
    _ < 1 := max_lt hlt hneg)

private lemma exists_valuationBall_subset_of_mem_nhds_zero' {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ n : ℤ, valuationBall K n ⊆ U := by
  let e : K ≃ₜ (Fin 1 → K) := (ContinuousLinearEquiv.funUnique (Fin 1) K K).symm.toHomeomorph
  obtain ⟨n, hn⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero
    (e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [e] using hU))
  exact ⟨n, fun x hx ↦ by simpa [e] using hn (mem_localLatticeBox_iff.mpr fun _ ↦ hx)⟩

private lemma exists_coset_sum_localSchwartz_ge {f : K → ℂ} (hf : f ∈ localSchwartz K) (n₀ : ℤ) :
    ∃ (n : ℤ) (s : Finset K), n₀ ≤ n ∧
      f = ∑ a ∈ s, f a • ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) := by
  classical
  rcases mem_localSchwartz_iff.mp hf with ⟨hf_lc, hf_supp⟩
  have hloc (x : K) : ∃ m : ℤ, ∀ u ∈ valuationBall K m, f (x + u) = f x := by
    have hev : {y : K | f y = f x} ∈ 𝓝 (x + 0) := by rw [add_zero]; exact hf_lc.eventually_eq x
    obtain ⟨m, hm⟩ := exists_valuationBall_subset_of_mem_nhds_zero'
      ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds hev)
    exact ⟨m, fun u hu ↦ hm hu⟩
  choose m hm using hloc
  obtain ⟨t₀, -, ht₀_cov⟩ := hf_supp.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ valuationBall K (m x)) fun x _ ↦
    ((isOpen_valuationBall' (m x)).vadd x).mem_nhds ⟨0, zero_mem_valuationBall _, add_zero x⟩
  let n : ℤ := max n₀ ((insert (0 : K) t₀).sup' (Finset.insert_nonempty _ t₀) m)
  have hm_le (z : K) (hz : z ∈ t₀) : m z ≤ n :=
    (Finset.le_sup' m (Finset.mem_insert_of_mem hz)).trans (le_max_right _ _)
  have hf_inv (x : K) {u : K} (hu : u ∈ valuationBall K n) : f (x + u) = f x := by
    by_cases hcov : ∃ z ∈ t₀, x ∈ z +ᵥ valuationBall K (m z)
    · rcases hcov with ⟨z, hz, v, hv, rfl⟩
      have hu' := valuationBall_antitone' (hm_le z hz) hu
      change f ((z + v) + u) = f (z + v)
      rw [add_assoc, hm z (v + u) (add_mem_valuationBall hv hu'), hm z v hv]
    · have hx0 : f x = 0 := by_contra fun hfx ↦ by
        rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport f hfx)) with ⟨z, hz, hxz⟩
        exact hcov ⟨z, hz, hxz⟩
      have hxu0 : f (x + u) = 0 := by_contra fun hfxu ↦ by
        rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport f hfxu)) with ⟨z, hz, v, hv, hzv⟩
        have hu' := valuationBall_antitone' (hm_le z hz) hu
        refine hcov ⟨z, hz, v + -u, add_mem_valuationBall hv (neg_mem_valuationBall hu'), ?_⟩
        change z + (v + -u) = x; change z + v = x + u at hzv; linear_combination hzv
      rw [hxu0, hx0]
  let e : K ≃ₜ (Fin 1 → K) := (ContinuousLinearEquiv.funUnique (Fin 1) K K).symm.toHomeomorph
  obtain ⟨t, -, hdisj_t, hcov_t⟩ := exists_coset_representatives_localLatticeBox (F := K) (d := 1)
    (hf_supp.isCompact.image e.continuous) n
  let s : Finset K := t.image fun v ↦ v 0
  have hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      Disjoint (a +ᵥ valuationBall K n) (b +ᵥ valuationBall K n) := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨va, hva, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨vb, hvb, rfl⟩
    refine disjoint_left.mpr fun x ⟨ua, hua, hxa⟩ ⟨ub, hub, hxb⟩ ↦ ?_
    have h1 : e x ∈ va +ᵥ (localLatticeBox K 1 n : Set (Fin 1 → K)) :=
      ⟨e ua, mem_localLatticeBox_iff.mpr fun _ ↦ hua,
        funext fun i ↦ by rw [Fin.eq_zero i]; exact hxa⟩
    have h2 : e x ∈ vb +ᵥ (localLatticeBox K 1 n : Set (Fin 1 → K)) :=
      ⟨e ub, mem_localLatticeBox_iff.mpr fun _ ↦ hub,
        funext fun i ↦ by rw [Fin.eq_zero i]; exact hxb⟩
    exact disjoint_left.mp (hdisj_t va hva vb hvb fun h ↦ hab (congrFun h 0)) h1 h2
  refine ⟨n, s, le_max_left _ _, funext fun x ↦ ?_⟩
  rw [Finset.sum_apply]
  by_cases hxs : ∃ a ∈ s, x ∈ a +ᵥ valuationBall K n
  · rcases hxs with ⟨a, ha, hxa⟩
    rw [Finset.sum_eq_single a]
    · rw [Pi.smul_apply, Set.indicator_of_mem hxa, smul_eq_mul, mul_one]
      rcases hxa with ⟨u, hu, rfl⟩; exact hf_inv a hu
    · intro b hb hba
      rw [Pi.smul_apply, Set.indicator_of_notMem
        (disjoint_left.mp (hdisj a ha b hb hba.symm) hxa), smul_zero]
    · exact fun ha' ↦ (ha' ha).elim
  · push Not at hxs
    rw [Finset.sum_eq_zero fun a ha ↦ by
      rw [Pi.smul_apply, Set.indicator_of_notMem (hxs a ha), smul_zero]]
    exact by_contra fun hfx ↦ by
      obtain ⟨v, hv, u, hu, hvu⟩ := hcov_t (e x) ⟨x, subset_tsupport f hfx, rfl⟩
      exact hxs (v 0) (Finset.mem_image_of_mem _ hv)
        ⟨u 0, mem_localLatticeBox_iff.mp hu 0, congrFun hvu 0⟩

private lemma valuationBall_sdiff_zero_eq_iUnion (m : ℤ) :
    valuationBall K m \ {0} = ⋃ k : ℕ, valuationSphere K (m + (k : ℤ)) := by
  ext y; rw [Set.mem_sdiff, mem_singleton_iff, mem_iUnion]; constructor
  · rintro ⟨hy, hy0⟩
    have hv := (mem_valuationBall_iff.mp hy).resolve_left hy0
    rw [normalizedValuationWithZero_eq_exp' hy0, WithZero.exp_le_exp] at hv
    refine ⟨((normalizedValuation K (Units.mk0 y hy0)).toAdd - m).toNat, ?_⟩
    rw [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp' hy0,
      Int.toNat_of_nonneg (sub_nonneg.mpr hv), add_sub_cancel]
  · rintro ⟨k, hk⟩
    have hy0 : y ≠ 0 := fun h0 ↦ zero_notMem_valuationSphere _ (h0 ▸ hk)
    refine ⟨mem_valuationBall_iff.mpr (Or.inr ?_), hy0⟩
    rw [mem_valuationSphere_iff.mp hk, WithZero.exp_le_exp]; omega

private lemma summable_nat_mul_geometric_inv_residueCard :
    Summable fun k : ℕ ↦ (k : ℝ) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k := by
  have hr : ‖(Nat.card 𝓀[K] : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr residueCard_pos.le)]
    exact inv_lt_one_of_one_lt₀ residueCard_gt_one
  simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr

private lemma valuationBall_sdiff_zero_ae_eq [MeasurableSpace K] [BorelSpace K] (m : ℤ) :
    (valuationBall K m \ {0} : Set K) =ᵐ[localAddHaar K] valuationBall K m := by
  rw [ae_eq_set]
  exact ⟨measure_mono_null (Set.sdiff_subset_sdiff_left sdiff_subset |>.trans (by simp))
    measure_empty, measure_mono_null (fun x hx ↦ by_contra fun hx0 ↦ hx.2 ⟨hx.1, hx0⟩)
      (addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (localAddHaar K) 0)⟩

private lemma integral_mul_units_eq [MeasurableSpace K] [BorelSpace K]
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
end PrivateHelpers

/-! ### Character Conductors, Unit Twists, and Self-Dual Additive Haar Measure -/

section ConductorAndTwist

/-- The multiplicative twist $u \mapsto \psi(x u)$ of an additive character $\psi : K \to
\mathbb{C}^\times$ by $x \in K$. -/
@[expose]
def twistAddChar {K : Type*} [NonUnitalNonAssocSemiring K] (ψ : AddChar K ℂ) (x : K) :
    AddChar K ℂ :=
  ψ.compAddMonoidHom (AddMonoidHom.mulLeft x)

/-- Definitional formula for `TauCeti.twistAddChar`. -/
theorem twistAddChar_def {K : Type*} [NonUnitalNonAssocSemiring K] (ψ : AddChar K ℂ) (x : K) :
    twistAddChar ψ x = ψ.compAddMonoidHom (AddMonoidHom.mulLeft x) := rfl

/-- Evaluation of `TauCeti.twistAddChar` at $u \in K$. -/
@[simp, grind =]
theorem twistAddChar_apply {K : Type*} [NonUnitalNonAssocSemiring K] (ψ : AddChar K ℂ)
    (x u : K) : twistAddChar ψ x u = ψ (x * u) := rfl

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The exact valuation-ball conductor $c(\psi) \in \mathbb{Z}$ of a smooth nontrivial unitary
additive character $\psi : K \to \mathbb{C}^\times$: the unique integer $c$ such that $\psi$ is
trivial on `valuationBall K c` and nontrivial on `valuationBall K (c - 1)`.
Transparent compatibility alias for `HeckeAnalytic.addCharConductor`. -/
noncomputable abbrev addCharConductor (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) : ℤ :=
  HeckeAnalytic.addCharConductor (ψ := ψ) hψ

/-- Definitional formula for `TauCeti.addCharConductor`. -/
theorem addCharConductor_def (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) :
    addCharConductor ψ hψ = Classical.choose hψ.exists_conductor := rfl

/-- Exact equality relating `TauCeti.addCharConductor` to the canonical
`HeckeAnalytic.addCharConductor`. -/
theorem addCharConductor_eq_heckeAnalytic (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) :
    addCharConductor ψ hψ = HeckeAnalytic.addCharConductor (ψ := ψ) hψ := rfl

/-- Defining characterization of `TauCeti.addCharConductor`: triviality on $B_K(c)$ and
nontriviality on $B_K(c - 1)$. -/
theorem addCharConductor_spec (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) :
    (∀ z ∈ valuationBall K (addCharConductor ψ hψ), ψ z = 1) ∧
      ∃ x₀ ∈ valuationBall K (addCharConductor ψ hψ - 1), ψ x₀ ≠ 1 :=
  ⟨fun _ hz ↦ HeckeAnalytic.apply_eq_one_of_mem_valuationBall_conductor hψ hz,
    HeckeAnalytic.exists_mem_valuationBall_conductor_sub_one_ne_one hψ⟩

/-- A smooth unitary additive character is trivial on `valuationBall K (addCharConductor ψ hψ)`. -/
theorem addCharConductor_trivial (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    {z : K} (hz : z ∈ valuationBall K (addCharConductor ψ hψ)) : ψ z = 1 :=
  HeckeAnalytic.apply_eq_one_of_mem_valuationBall_conductor hψ hz

/-- A smooth unitary additive character is nontrivial on
`valuationBall K (addCharConductor ψ hψ - 1)`. -/
theorem addCharConductor_nontrivial (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) :
    ∃ x₀ ∈ valuationBall K (addCharConductor ψ hψ - 1), ψ x₀ ≠ 1 :=
  HeckeAnalytic.exists_mem_valuationBall_conductor_sub_one_ne_one hψ

/-- Uniqueness characterization of `TauCeti.addCharConductor`: $c(\psi) = c$ iff $\psi$ is trivial
on $B_K(c)$ and nontrivial on $B_K(c - 1)$. -/
theorem addCharConductor_eq_iff (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) (c : ℤ) :
    addCharConductor ψ hψ = c ↔
      (∀ z ∈ valuationBall K c, ψ z = 1) ∧ ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1 :=
  ⟨fun h ↦ h ▸ addCharConductor_spec ψ hψ,
    fun ⟨htriv, hnontriv⟩ ↦ HeckeAnalytic.addCharConductor_eq_of_spec hψ htriv hnontriv⟩

/-- Twisting a smooth nontrivial unitary additive character by a unit $x \in K^\times$ preserves
smoothness, unitarity, and nontriviality. -/
theorem isSmoothUnitaryAddChar_twistAddChar {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (x : Kˣ) : IsSmoothUnitaryAddChar (twistAddChar ψ (x : K)) :=
  HeckeAnalytic.isSmoothUnitaryAddChar_addCharMul hψ x

/-- Twisting $\psi$ by $x \in K^\times$ shifts its conductor by $-v_K(x)$. -/
theorem addCharConductor_twistAddChar (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) (x : Kˣ) :
    addCharConductor (twistAddChar ψ (x : K)) (isSmoothUnitaryAddChar_twistAddChar hψ x) =
      addCharConductor ψ hψ - (normalizedValuation K x).toAdd :=
  HeckeAnalytic.addCharConductor_addCharMul hψ x

section SelfDualHaar
variable [MeasurableSpace K] [BorelSpace K]

/-- The self-dual additive Haar measure $\mu_\psi = q^{c(\psi)/2}\,\mu_K$ on $K$ attached to a
smooth nontrivial unitary additive character $\psi$. -/
@[expose]
noncomputable def selfDualAddHaar (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) : Measure K :=
  ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ ((addCharConductor ψ hψ : ℝ) / 2)) • localAddHaar K

/-- Definitional formula for `TauCeti.selfDualAddHaar`. -/
theorem selfDualAddHaar_def (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) :
    selfDualAddHaar ψ hψ =
      ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ ((addCharConductor ψ hψ : ℝ) / 2)) •
        localAddHaar K := rfl

/-- `selfDualAddHaar ψ hψ` is an additive Haar measure on $K$. -/
instance instIsAddHaarMeasureSelfDualAddHaar (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) :
    (selfDualAddHaar ψ hψ).IsAddHaarMeasure := by
  have hpos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) ^ ((addCharConductor ψ hψ : ℝ) / 2) :=
    Real.rpow_pos_of_pos residueCard_pos _
  rw [selfDualAddHaar_def, ENNReal.ofReal_eq_coe_nnreal hpos.le]
  exact IsAddHaarMeasure.nnreal_smul (localAddHaar K) fun h0 ↦
    hpos.ne' (congrArg NNReal.toReal h0)

/-- `selfDualAddHaar ψ hψ` is a regular Borel measure on $K$. -/
instance instRegularSelfDualAddHaar (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) :
    Regular (selfDualAddHaar ψ hψ) := Regular.smul ENNReal.ofReal_ne_top

/-- `selfDualAddHaar ψ hψ` is $\sigma$-finite on $K$. -/
instance instSigmaFiniteSelfDualAddHaar (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) :
    SigmaFinite (selfDualAddHaar ψ hψ) := inferInstance

/-- When $\psi$ has conductor $0$, its self-dual additive Haar measure coincides with
`localAddHaar K`. -/
theorem selfDualAddHaar_eq_localAddHaar_of_conductor_zero (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor ψ hψ = 0) :
    selfDualAddHaar ψ hψ = localAddHaar K := by rw [selfDualAddHaar_def, hc]; simp

/-- Volume of a valuation ball $B_K(n)$ under `selfDualAddHaar ψ hψ`:
$\mu_\psi(B_K(n)) = q^{c(\psi)/2 - n}$. -/
theorem selfDualAddHaar_valuationBall (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) (n : ℤ) :
    selfDualAddHaar ψ hψ (valuationBall K n) =
      ENNReal.ofReal ((Nat.card 𝓀[K] : ℝ) ^ ((addCharConductor ψ hψ : ℝ) / 2 - (n : ℝ))) := by
  have hqpos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := residueCard_pos
  rw [selfDualAddHaar_def, smul_apply, smul_eq_mul, localAddHaar_valuationBall,
    ennreal_residueCard_zpow_eq_ofReal, ← ENNReal.ofReal_mul (Real.rpow_nonneg hqpos.le _),
    ← Real.rpow_intCast, ← Real.rpow_add hqpos]
  congr 2; push_cast; ring

/-- **Plancherel twist rescaling:** twisting $\psi$ by $x \in K^\times$ multiplies the self-dual
additive Haar measure by $\lvert x \rvert_K^{1/2}$. -/
theorem selfDualAddHaar_twistAddChar (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) (x : Kˣ) :
    selfDualAddHaar (twistAddChar ψ (x : K)) (isSmoothUnitaryAddChar_twistAddChar hψ x) =
      ENNReal.ofReal (Real.sqrt (normalizedAbsoluteValue K (x : K) : ℝ)) •
        selfDualAddHaar ψ hψ := by
  have hqpos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := residueCard_pos
  rw [selfDualAddHaar_def, selfDualAddHaar_def, addCharConductor_twistAddChar ψ hψ x, smul_smul,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 2; rw [normalizedAbsoluteValue_coe_real, Real.sqrt_eq_rpow, ← Real.rpow_intCast,
    ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos]
  congr 1; push_cast; ring
end SelfDualHaar
end ConductorAndTwist

/-! ### One-Dimensional Local Fourier Transform and Self-Dual Inversion -/

section LocalFourier1DBasic
variable {K : Type*} [CommRing K] [MeasurableSpace K]

/-- The one-dimensional local Fourier transform on $K$ with respect to an additive character
$\psi : K \to \mathbb{C}^\times$ and measure $\nu$:
$(\mathcal{F}_{\psi,\nu} f)(y) = \int_K f(u)\,\psi(u y)\,d\nu(u)$. -/
@[expose]
noncomputable def localFourier1D (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) (y : K) : ℂ :=
  ∫ u, f u * ψ (u * y) ∂ν

/-- Definitional formula for `TauCeti.localFourier1D`. -/
theorem localFourier1D_def (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) (y : K) :
    localFourier1D ψ ν f y = ∫ u, f u * ψ (u * y) ∂ν := rfl

/-- Evaluating `localFourier1D` at $y = 0$ yields the total integral $\int_K f\,d\nu$. -/
@[simp, grind =]
theorem localFourier1D_zero (ψ : AddChar K ℂ) (ν : Measure K) (f : K → ℂ) :
    localFourier1D ψ ν f 0 = ∫ u, f u ∂ν := by simp [localFourier1D]

/-- `localFourier1D` maps the zero function to zero. -/
theorem localFourier1D_zero_fun (ψ : AddChar K ℂ) (ν : Measure K) :
    localFourier1D ψ ν 0 = 0 := by ext y; simp [localFourier1D]

/-- Complex-scalar homogeneity of `localFourier1D`. -/
theorem localFourier1D_smul (ψ : AddChar K ℂ) (ν : Measure K) (c : ℂ) (f : K → ℂ) :
    localFourier1D ψ ν (c • f) = c • localFourier1D ψ ν f := by
  ext y; simp only [localFourier1D, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Measure-scaling law for `localFourier1D`. -/
theorem localFourier1D_smul_measure (ψ : AddChar K ℂ) (c : ℝ≥0∞) (ν : Measure K) (f : K → ℂ) :
    localFourier1D ψ (c • ν) f = (c.toReal : ℂ) • localFourier1D ψ ν f := by
  ext y; rw [localFourier1D_def, Pi.smul_apply, localFourier1D_def, integral_smul_measure,
    Complex.real_smul, smul_eq_mul]
end LocalFourier1DBasic

section LocalFourier1DAdd
variable {K : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [MeasurableSpace K] [OpensMeasurableSpace K]

private lemma integrable_mul_addChar1D {ψ : AddChar K ℂ} (hψ : Continuous ψ)
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν] {f : K → ℂ} (hf : f ∈ localSchwartz K) (y : K) :
    Integrable (fun u ↦ f u * ψ (u * y)) ν :=
  ((mem_localSchwartz_iff.mp hf).1.continuous.mul
    (hψ.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
    (mem_localSchwartz_iff.mp hf).2.mul_right

/-- Additivity of `localFourier1D` on $C_c^\infty(K)$. -/
theorem localFourier1D_add {ψ : AddChar K ℂ} (hψ : Continuous ψ)
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν]
    {f g : K → ℂ} (hf : f ∈ localSchwartz K) (hg : g ∈ localSchwartz K) :
    localFourier1D ψ ν (f + g) = localFourier1D ψ ν f + localFourier1D ψ ν g := by
  ext y; simp only [localFourier1D, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_addChar1D hψ ν hf y) (integrable_mul_addChar1D hψ ν hg y)

/-- Subtractivity of `localFourier1D` on $C_c^\infty(K)$. -/
theorem localFourier1D_sub {ψ : AddChar K ℂ} (hψ : Continuous ψ)
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν]
    {f g : K → ℂ} (hf : f ∈ localSchwartz K) (hg : g ∈ localSchwartz K) :
    localFourier1D ψ ν (f - g) = localFourier1D ψ ν f - localFourier1D ψ ν g := by
  ext y; simp only [localFourier1D, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_mul_addChar1D hψ ν hf y) (integrable_mul_addChar1D hψ ν hg y)

private lemma localFourier1D_sum {ψ : AddChar K ℂ} (hψ : Continuous ψ)
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν] {ι : Type*} (s : Finset ι)
    {g : ι → K → ℂ} (hg : ∀ i ∈ s, g i ∈ localSchwartz K) :
    localFourier1D ψ ν (∑ i ∈ s, g i) = ∑ i ∈ s, localFourier1D ψ ν (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localFourier1D_zero_fun]
  | @insert a s ha ih =>
    have hgs : ∀ i ∈ s, g i ∈ localSchwartz K := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, localFourier1D_add hψ ν (hg a (Finset.mem_insert_self a s))
      (sum_mem hgs), ih hgs, Finset.sum_insert ha]
end LocalFourier1DAdd

section LocalFourier1DHelpers
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma forall_addChar_mul_eq_one_iff (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (n : ℤ) (y : K) :
    (∀ u ∈ valuationBall K n, ψ (u * y) = 1) ↔
      y ∈ valuationBall K (addCharConductor ψ hψ - n) := by
  refine ⟨fun hy ↦ ?_, fun hy u hu ↦ ?_⟩
  · by_contra hnot
    have hy0 : y ≠ 0 := fun h0 ↦ hnot (h0 ▸ zero_mem_valuationBall _)
    set k : ℤ := (normalizedValuation K (Units.mk0 y hy0)).toAdd
    have hk_lt : k < addCharConductor ψ hψ - n := by
      by_contra hge; push Not at hge
      refine hnot (mem_valuationBall_iff.mpr (Or.inr ?_))
      rw [normalizedValuationWithZero_eq_exp' hy0]; exact WithZero.exp_le_exp.mpr hge
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := addCharConductor_nontrivial ψ hψ
    let u : K := (((Units.mk0 y hy0)⁻¹ : Kˣ) : K) * x₀
    have hu_mem : u ∈ valuationBall K n := by
      have h1 := units_mul_mem_valuationBall (x := (Units.mk0 y hy0)⁻¹) hx₀_mem
      rw [map_inv, toAdd_inv] at h1; exact valuationBall_antitone' (by omega) h1
    have huy : u * y = x₀ := by
      dsimp only [u]; rw [mul_right_comm]
      change (((Units.mk0 y hy0)⁻¹ * Units.mk0 y hy0 : Kˣ) : K) * x₀ = x₀
      rw [inv_mul_cancel, Units.val_one, one_mul]
    exact hx₀_ne (huy ▸ hy u hu_mem)
  · have huy := mul_mem_valuationBall hu hy
    rw [add_sub_cancel] at huy; exact addCharConductor_trivial ψ hψ huy

private lemma mem_localSchwartz_char_mul_indicator_valuationBall (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (m : ℤ) (a : K) :
    (fun y : K ↦ ψ (a * y) * (valuationBall K m).indicator (fun _ ↦ (1 : ℂ)) y) ∈
      localSchwartz K := by
  have ha_ball : ∃ r : ℤ, a ∈ valuationBall K r := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, zero_mem_valuationBall 0⟩
    · refine ⟨(normalizedValuation K (Units.mk0 a ha)).toAdd, mem_valuationBall_iff.mpr (Or.inr ?_)⟩
      rw [normalizedValuationWithZero_eq_exp' ha]
  obtain ⟨r, ha_r⟩ := ha_ball
  have hlc : IsLocallyConstant (fun y : K ↦ ψ (a * y)) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro y₀
    filter_upwards [((isOpen_valuationBall' (addCharConductor ψ hψ - r)).vadd y₀).mem_nhds
      ⟨0, zero_mem_valuationBall _, add_zero y₀⟩] with y hy
    rcases hy with ⟨u, hu, rfl⟩
    change ψ (a * (y₀ + u)) = ψ (a * y₀)
    rw [mul_add, AddChar.map_add_eq_mul,
      (forall_addChar_mul_eq_one_iff ψ hψ r u).mpr hu a ha_r, mul_one]
  rcases mem_localSchwartz_iff.mp (localSchwartz_indicator_isCompact_isOpen
    (isCompact_valuationBall' (K := K) m) (isOpen_valuationBall' (K := K) m) (1 : ℂ)) with
    ⟨hind_lc, hind_supp⟩
  exact mem_localSchwartz_iff.mpr ⟨hlc.mul hind_lc, hind_supp.mul_left⟩

private lemma mem_localSchwartz_smul_coset_indicator1D (c : ℂ) (a : K) (n : ℤ) :
    (c • ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ))) ∈ localSchwartz K :=
  (localSchwartz K).smul_mem c (localSchwartz_indicator_isCompact_isOpen
    ((isCompact_valuationBall' (K := K) n).vadd a) ((isOpen_valuationBall' (K := K) n).vadd a) 1)
end LocalFourier1DHelpers

section LocalFourier1DInversion
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- Effect of twisting $\psi$ by $x \in K^\times$ on the self-dual one-dimensional Fourier
transform: scales by $\lvert x \rvert_K^{1/2}$ and dilates the frequency by $x$. -/
theorem localFourier1D_twistAddChar_selfDual (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (x : Kˣ) (f : K → ℂ) (y : K) :
    localFourier1D (twistAddChar ψ (x : K))
        (selfDualAddHaar (twistAddChar ψ (x : K)) (isSmoothUnitaryAddChar_twistAddChar hψ x))
        f y =
      (Real.sqrt (normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) *
        localFourier1D ψ (selfDualAddHaar ψ hψ) f ((x : K) * y) := by
  rw [selfDualAddHaar_twistAddChar ψ hψ x, localFourier1D_smul_measure, Pi.smul_apply,
    smul_eq_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), localFourier1D_def, localFourier1D_def]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [twistAddChar_apply, mul_left_comm]

/-- **Character orthogonality on valuation balls:** for any additive Haar measure $\nu$ on $K$,
$\int_{B_K(n)} \psi(u y)\,d\nu(u) = \nu(B_K(n))\,\mathbf{1}_{B_K(c(\psi) - n)}(y)$. -/
theorem setIntegral_valuationBall_addChar (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (ν : Measure K) [ν.IsAddHaarMeasure] (n : ℤ) (y : K) :
    ∫ u in valuationBall K n, ψ (u * y) ∂ν =
      (valuationBall K (addCharConductor ψ hψ - n)).indicator
        (fun _ ↦ (ν.real (valuationBall K n) : ℂ)) y := by
  have hmeas : MeasurableSet (valuationBall K n) := (isOpen_valuationBall' n).measurableSet
  by_cases hy : y ∈ valuationBall K (addCharConductor ψ hψ - n)
  · rw [Set.indicator_of_mem hy,
      setIntegral_congr_fun hmeas ((forall_addChar_mul_eq_one_iff ψ hψ n y).mpr hy),
      setIntegral_const, Complex.real_smul, mul_one]
  · rw [Set.indicator_of_notMem hy]
    have hnot := mt (forall_addChar_mul_eq_one_iff ψ hψ n y).mp hy
    push Not at hnot; rcases hnot with ⟨u₀, hu₀, hu₀y_ne⟩
    set I : ℂ := ∫ u in valuationBall K n, ψ (u * y) ∂ν
    have hshift : ψ (u₀ * y) * I = I := by
      dsimp only [I]; rw [← integral_const_mul]
      simp_rw [show ∀ u : K, ψ (u₀ * y) * ψ (u * y) = ψ ((u + u₀) * y) from fun u ↦ by
        rw [add_mul, add_comm (u * y), AddChar.map_add_eq_mul]]
      rw [← integral_indicator hmeas, ← integral_indicator hmeas]
      have hind (u : K) :
          (valuationBall K n).indicator (fun z ↦ ψ ((z + u₀) * y)) u =
            (valuationBall K n).indicator (fun z ↦ ψ (z * y)) (u + u₀) := by
        have hiff : u ∈ valuationBall K n ↔ u + u₀ ∈ valuationBall K n :=
          ⟨fun hu ↦ add_mem_valuationBall hu hu₀, fun hu ↦ by
            simpa using add_mem_valuationBall hu (neg_mem_valuationBall hu₀)⟩
        by_cases hu : u ∈ valuationBall K n <;> simp [hu, hiff.mp, mt hiff.mpr]
      simp_rw [hind]
      exact integral_add_right_eq_self ((valuationBall K n).indicator fun z ↦ ψ (z * y)) u₀
    exact (mul_eq_zero.mp (show (ψ (u₀ * y) - 1) * I = 0 by
      linear_combination hshift)).resolve_left (sub_ne_zero.mpr hu₀y_ne)

/-- Fourier transform of a coset indicator $\mathbf{1}_{a + B_K(n)}$ under any additive Haar
measure $\nu$ on $K$. -/
theorem localFourier1D_coset_indicator (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (ν : Measure K) [ν.IsAddHaarMeasure] (n : ℤ) (a y : K) :
    localFourier1D ψ ν ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) y =
      (ν.real (valuationBall K n) : ℂ) * ψ (a * y) *
        (valuationBall K (addCharConductor ψ hψ - n)).indicator (fun _ ↦ (1 : ℂ)) y := by
  rw [localFourier1D_def]
  have hind (u : K) :
      (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) u * ψ (u * y) =
        (valuationBall K n).indicator (fun v ↦ ψ ((a + v) * y)) (u + -a) := by
    have hiff : u ∈ a +ᵥ valuationBall K n ↔ u + -a ∈ valuationBall K n := by
      simp only [mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ by simpa using hv, fun hv ↦ ⟨u + -a, hv, by abel⟩⟩
    by_cases hu : u ∈ a +ᵥ valuationBall K n
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mp hu), one_mul]; congr 2; ring
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hiff.mpr hu), zero_mul]
  simp_rw [hind]
  rw [integral_add_right_eq_self ((valuationBall K n).indicator fun v ↦ ψ ((a + v) * y)) (-a),
    integral_indicator (isOpen_valuationBall' n).measurableSet]
  simp_rw [show ∀ v : K, ψ ((a + v) * y) = ψ (a * y) * ψ (v * y) from fun v ↦ by
    rw [add_mul, AddChar.map_add_eq_mul]]
  rw [integral_const_mul, setIntegral_valuationBall_addChar ψ hψ ν n y]
  by_cases hy : y ∈ valuationBall K (addCharConductor ψ hψ - n)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]

/-- The one-dimensional local Fourier transform preserves the Schwartz--Bruhat space
$C_c^\infty(K)$. -/
theorem localFourier1D_mem_localSchwartz (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (ν : Measure K) [ν.IsAddHaarMeasure] {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    localFourier1D ψ ν f ∈ localSchwartz K := by
  have hψ_cont : Continuous ψ := (isSmoothUnitaryAddChar_iff.mp hψ).1
  obtain ⟨n, s, _, hf_eq⟩ := exists_coset_sum_localSchwartz_ge hf 0
  rw [hf_eq, localFourier1D_sum hψ_cont ν s fun a _ ↦
    mem_localSchwartz_smul_coset_indicator1D (f a) a n]
  refine sum_mem fun a _ ↦ ?_
  rw [localFourier1D_smul]
  refine (localSchwartz K).smul_mem (f a) ?_
  have hcoset : localFourier1D ψ ν ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) =
      (ν.real (valuationBall K n) : ℂ) • fun y ↦ ψ (a * y) *
        (valuationBall K (addCharConductor ψ hψ - n)).indicator (fun _ ↦ (1 : ℂ)) y := by
    ext y; rw [localFourier1D_coset_indicator ψ hψ ν n a y]
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hcoset]
  exact (localSchwartz K).smul_mem _
    (mem_localSchwartz_char_mul_indicator_valuationBall ψ hψ (addCharConductor ψ hψ - n) a)

private lemma localFourier1D_char_indicator (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (ν : Measure K) [ν.IsAddHaarMeasure] (m : ℤ) (a z : K) :
    localFourier1D ψ ν
        (fun y ↦ ψ (a * y) * (valuationBall K m).indicator (fun _ ↦ (1 : ℂ)) y) z =
      (ν.real (valuationBall K m) : ℂ) *
        (a +ᵥ valuationBall K (addCharConductor ψ hψ - m)).indicator (fun _ ↦ (1 : ℂ)) (-z) := by
  rw [localFourier1D_def]
  have hind (y : K) :
      (ψ (a * y) * (valuationBall K m).indicator (fun _ ↦ (1 : ℂ)) y) * ψ (y * z) =
        (valuationBall K m).indicator (fun u ↦ ψ (u * (a + z))) y := by
    by_cases hy : y ∈ valuationBall K m
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one, ← AddChar.map_add_eq_mul]
      congr 1; ring
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, zero_mul]
  simp_rw [hind]
  rw [integral_indicator (isOpen_valuationBall' m).measurableSet,
    setIntegral_valuationBall_addChar ψ hψ ν m (a + z)]
  have hiff : a + z ∈ valuationBall K (addCharConductor ψ hψ - m) ↔
      -z ∈ a +ᵥ valuationBall K (addCharConductor ψ hψ - m) := by
    simp only [mem_vadd_set, vadd_eq_add]
    exact ⟨fun h ↦ ⟨-(a + z), neg_mem_valuationBall h, by abel⟩,
      fun ⟨u, hu, heq⟩ ↦ (show a + z = -u by linear_combination heq) ▸ neg_mem_valuationBall hu⟩
  by_cases hz : -z ∈ a +ᵥ valuationBall K (addCharConductor ψ hψ - m)
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hiff.mpr hz), mul_one]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hiff.mp hz), mul_zero]

/-- **Self-dual one-dimensional Fourier inversion:** for $f \in C_c^\infty(K)$ and $z \in K$,
applying the self-dual Fourier transform twice evaluates $f(-z)$. -/
theorem localFourier1D_inv_selfDual (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    {f : K → ℂ} (hf : f ∈ localSchwartz K) (z : K) :
    localFourier1D ψ (selfDualAddHaar ψ hψ)
      (localFourier1D ψ (selfDualAddHaar ψ hψ) f) z = f (-z) := by
  have hψ_cont : Continuous ψ := (isSmoothUnitaryAddChar_iff.mp hψ).1
  set μ := selfDualAddHaar ψ hψ
  have hqpos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := residueCard_pos
  have hprod_one (n : ℤ) :
      μ.real (valuationBall K n) * μ.real (valuationBall K (addCharConductor ψ hψ - n)) = 1 := by
    rw [Measure.real, Measure.real, selfDualAddHaar_valuationBall, selfDualAddHaar_valuationBall,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hqpos.le _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hqpos.le _), ← Real.rpow_add hqpos,
      show ((addCharConductor ψ hψ : ℝ) / 2 - (n : ℝ)) +
        ((addCharConductor ψ hψ : ℝ) / 2 - ((addCharConductor ψ hψ - n : ℤ) : ℝ)) = 0 by
          push_cast; ring, Real.rpow_zero]
  obtain ⟨n, s, _, hf_eq⟩ := exists_coset_sum_localSchwartz_ge hf 0
  have hcoset (a : K) :
      localFourier1D ψ μ ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) =
        (μ.real (valuationBall K n) : ℂ) • fun y ↦ ψ (a * y) *
          (valuationBall K (addCharConductor ψ hψ - n)).indicator (fun _ ↦ (1 : ℂ)) y := by
    ext y; rw [localFourier1D_coset_indicator ψ hψ μ n a y]
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hF_sum : localFourier1D ψ μ f =
      ∑ a ∈ s, f a • localFourier1D ψ μ ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) := by
    conv_lhs => rw [hf_eq]
    rw [localFourier1D_sum hψ_cont μ s fun a _ ↦
      mem_localSchwartz_smul_coset_indicator1D (f a) a n]
    exact Finset.sum_congr rfl fun a _ ↦ localFourier1D_smul ψ μ (f a) _
  have hF_mem (a : K) (_ : a ∈ s) :
      (f a • localFourier1D ψ μ ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ))) ∈
        localSchwartz K := by
    rw [hcoset a]
    exact (localSchwartz K).smul_mem _ ((localSchwartz K).smul_mem _
      (mem_localSchwartz_char_mul_indicator_valuationBall ψ hψ (addCharConductor ψ hψ - n) a))
  rw [hF_sum, localFourier1D_sum hψ_cont μ s hF_mem, Finset.sum_apply]
  conv_rhs => rw [hf_eq, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [localFourier1D_smul, hcoset a, localFourier1D_smul, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, localFourier1D_char_indicator ψ hψ μ (addCharConductor ψ hψ - n) a z,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, sub_sub_cancel]
  have hprod_c : (μ.real (valuationBall K n) : ℂ) *
      (μ.real (valuationBall K (addCharConductor ψ hψ - n)) : ℂ) = 1 := by
    exact_mod_cast hprod_one n
  linear_combination (f a * (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) (-z)) * hprod_c

/-- **Self-dual Fourier inversion at the origin:** for $f \in C_c^\infty(K)$,
$\int_K \widehat{f}_\psi(y)\,d\mu_\psi(y) = f(0)$. -/
theorem integral_localFourier1D_selfDual (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    ∫ y, localFourier1D ψ (selfDualAddHaar ψ hψ) f y ∂(selfDualAddHaar ψ hψ) = f 0 := by
  have h := localFourier1D_inv_selfDual ψ hψ hf 0; rwa [localFourier1D_zero, neg_zero] at h
end LocalFourier1DInversion

/-! ### Logarithmic Valuation Weight, Distribution, and Scaling Law -/

section LogOrderWeight
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
/-- The logarithmic valuation weight $y \mapsto -\log \lvert y \rvert_K / \log q$ on $K$
(extended by $0$ at $y = 0$), which equals $v_K(y)$ on $K \setminus \{0\}$. -/
@[expose]
noncomputable def logOrderWeight (y : K) : ℝ := by
  classical
  exact if y = 0 then 0 else
    -Real.log (normalizedAbsoluteValue K y : ℝ) / Real.log (Nat.card 𝓀[K] : ℝ)

/-- Definitional formula for `TauCeti.logOrderWeight`. -/
theorem logOrderWeight_def (y : K) :
    logOrderWeight K y =
      @ite _ (y = 0) (Classical.propDecidable _) 0
        (-Real.log (normalizedAbsoluteValue K y : ℝ) / Real.log (Nat.card 𝓀[K] : ℝ)) := rfl

/-- `logOrderWeight` vanishes at $0$. -/
@[simp, grind =]
theorem logOrderWeight_zero : logOrderWeight K (0 : K) = 0 := by
  classical rw [logOrderWeight_def]; simp

/-- On $y \ne 0$, `logOrderWeight K y` equals the normalized additive valuation $v_K(y)$. -/
theorem logOrderWeight_apply_ne_zero {y : K} (hy : y ≠ 0) :
    logOrderWeight K y = ((normalizedValuation K (Units.mk0 y hy)).toAdd : ℝ) := by
  classical
  have hlog_ne : Real.log (Nat.card 𝓀[K] : ℝ) ≠ 0 := (Real.log_pos residueCard_gt_one).ne'
  rw [logOrderWeight_def, ite_eq_right_iff.mpr (fun h ↦ (hy h).elim),
    normalizedAbsoluteValue_apply_ne_zero y hy, NNRat.cast_zpow, NNRat.cast_natCast, Real.log_zpow,
    Int.cast_neg, neg_mul, neg_neg, mul_div_cancel_right₀ _ hlog_ne]

/-- On units $x \in K^\times$, `logOrderWeight K (x : K)` equals $v_K(x)$. -/
theorem logOrderWeight_coe_units (x : Kˣ) :
    logOrderWeight K (x : K) = ((normalizedValuation K x).toAdd : ℝ) := by
  rw [logOrderWeight_apply_ne_zero x.ne_zero, Units.mk0_val]

/-- Multiplicative additivity of `logOrderWeight` under scaling by units $x \in K^\times$ on
$y \ne 0$. -/
theorem logOrderWeight_mul_units (x : Kˣ) {y : K} (hy : y ≠ 0) :
    logOrderWeight K ((x : K) * y) = logOrderWeight K (x : K) + logOrderWeight K y := by
  have hxy : (x : K) * y ≠ 0 := mul_ne_zero x.ne_zero hy
  rw [logOrderWeight_apply_ne_zero hxy, logOrderWeight_coe_units, logOrderWeight_apply_ne_zero hy,
    show Units.mk0 ((x : K) * y) hxy = x * Units.mk0 y hy from Units.ext (by simp),
    map_mul, toAdd_mul, Int.cast_add]

private lemma logOrderWeight_on_valuationSphere {n : ℤ} {y : K} (hy : y ∈ valuationSphere K n) :
    logOrderWeight K y = (n : ℝ) := by
  have hy0 : y ≠ 0 := fun h0 ↦ zero_notMem_valuationSphere n (h0 ▸ hy)
  rw [logOrderWeight_apply_ne_zero hy0]
  have hv := mem_valuationSphere_iff.mp hy
  rw [normalizedValuationWithZero_eq_exp' hy0, WithZero.exp_inj] at hv
  exact congrArg Int.cast hv

private lemma continuousOn_logOrderWeight : ContinuousOn (logOrderWeight K) ({0}ᶜ) := by
  intro y (hy : y ≠ 0)
  set n : ℤ := (normalizedValuation K (Units.mk0 y hy)).toAdd
  have hy_sph : y ∈ valuationSphere K n := by
    rw [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp' hy]
  refine ContinuousAt.continuousWithinAt <| (continuousAt_const (y := (n : ℝ))).congr ?_
  filter_upwards [(isOpen_valuationSphere' n).mem_nhds hy_sph] with z hz
  exact (logOrderWeight_on_valuationSphere hz).symm

/-- The logarithmic valuation distribution
$J_K(h) = \int_K (-\mathrm{logOrderWeight}_K(y))\,h(y)\,d\nu(y)$ on $K$. -/
@[expose]
noncomputable def logOrderDist [MeasurableSpace K] (ν : Measure K) (h : K → ℂ) : ℂ :=
  ∫ y, (-(logOrderWeight K y) : ℂ) * h y ∂ν

/-- Definitional formula for `TauCeti.logOrderDist`. -/
theorem logOrderDist_def [MeasurableSpace K] (ν : Measure K) (h : K → ℂ) :
    logOrderDist ν h = ∫ y, (-(logOrderWeight K y) : ℂ) * h y ∂ν := rfl

section LogOrderMeasure
variable [MeasurableSpace K] [BorelSpace K]

private lemma localAddHaar_real_valuationSphere_zpow (n : ℤ) :
    (localAddHaar K).real (valuationSphere K n) =
      (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (-n : ℤ) := by
  have hinv_le : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.card_pos)
  rw [Measure.real, localAddHaar_valuationSphere, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ennreal_residueCard_zpow_toReal]

private lemma integrableOn_logOrderWeight_valuationBall (ν : Measure K) [ν.IsAddHaarMeasure]
    (m : ℤ) :
    IntegrableOn (fun y : K ↦ (logOrderWeight K y : ℂ)) (valuationBall K m) ν := by
  rw [isAddLeftInvariant_eq_smul_of_regular ν (localAddHaar K), IntegrableOn, Measure.restrict_smul]
  refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
  change IntegrableOn _ (valuationBall K m) (localAddHaar K)
  rw [← integrableOn_congr_set_ae (valuationBall_sdiff_zero_ae_eq m),
    valuationBall_sdiff_zero_eq_iUnion m]
  have hqpos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := residueCard_pos
  have hr_lt : (Nat.card 𝓀[K] : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ residueCard_gt_one
  refine integrableOn_iUnion_of_summable_integral_norm (fun k ↦ ?_) ?_
  · have hmeas : MeasurableSet (valuationSphere K (m + (k : ℤ))) :=
      (isOpen_valuationSphere' _).measurableSet
    have hsub : valuationSphere K (m + (k : ℤ)) ⊆ ({0}ᶜ : Set K) :=
      fun _ hy h0 ↦ zero_notMem_valuationSphere _ (h0 ▸ hy)
    refine ⟨(Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_logOrderWeight (K := K)).mono hsub)).aestronglyMeasurable hmeas, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun hmeas fun y hy ↦ by
        rw [logOrderWeight_on_valuationSphere hy], setLIntegral_const]
    have hsubB : valuationSphere K (m + (k : ℤ)) ⊆ valuationBall K (m + (k : ℤ)) :=
      (valuationSphere_eq_sdiff (K := K) _) ▸ sdiff_subset
    exact ENNReal.mul_lt_top (by simp) <|
      lt_of_le_of_lt (measure_mono hsubB) (isCompact_valuationBall' (K := K) _).measure_lt_top
  · have hterm (k : ℕ) :
        ∫ y in valuationSphere K (m + (k : ℤ)), ‖(logOrderWeight K y : ℂ)‖ ∂(localAddHaar K) =
          (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (-m : ℤ) *
            (|((m + (k : ℤ) : ℤ) : ℝ)| * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k) := by
      rw [setIntegral_congr_fun (isOpen_valuationSphere' _).measurableSet fun y hy ↦ by
            rw [logOrderWeight_on_valuationSphere hy, Complex.norm_real, Real.norm_eq_abs],
        setIntegral_const, localAddHaar_real_valuationSphere_zpow, smul_eq_mul,
        neg_add, zpow_add₀ hqpos.ne', zpow_neg (Nat.card 𝓀[K] : ℝ) (k : ℤ),
        zpow_natCast (Nat.card 𝓀[K] : ℝ) k, inv_pow]
      ring
    simp_rw [hterm]
    refine Summable.mul_left _ ?_
    have hdom : Summable fun k : ℕ ↦ (|(m : ℝ)| + (k : ℝ)) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k := by
      simp_rw [add_mul]
      exact ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _).add
        (summable_nat_mul_geometric_inv_residueCard (K := K))
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hdom
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Int.cast_add, Int.cast_natCast]
    have hkn : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    linarith [abs_add_le (m : ℝ) (k : ℝ)]

/-- For every Schwartz--Bruhat function $h \in C_c^\infty(K)$ and additive Haar measure $\nu$ on
$K$, $y \mapsto \mathrm{logOrderWeight}_K(y)\,h(y)$ is $\nu$-integrable. -/
theorem integrable_logOrderWeight_mul_of_mem_localSchwartz (ν : Measure K) [ν.IsAddHaarMeasure]
    {h : K → ℂ} (hh : h ∈ localSchwartz K) :
    Integrable (fun y : K ↦ (logOrderWeight K y : ℂ) * h y) ν := by
  obtain ⟨n, s, _, hh_eq⟩ := exists_coset_sum_localSchwartz_ge hh 0
  have hpt : (fun y : K ↦ (logOrderWeight K y : ℂ) * h y) =
      fun y ↦ ∑ a ∈ s, h a * ((a +ᵥ valuationBall K n).indicator
        (fun z ↦ (logOrderWeight K z : ℂ)) y) := by
    ext y; conv_lhs => rw [hh_eq, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hy : y ∈ a +ᵥ valuationBall K n
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp
  rw [hpt]
  refine integrable_finsetSum s fun a _ ↦ Integrable.const_mul ?_ (h a)
  have hsub : ∃ m : ℤ, a +ᵥ valuationBall K n ⊆ valuationBall K m := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨n, by simp⟩
    · refine ⟨min n (normalizedValuation K (Units.mk0 a ha)).toAdd, fun y ⟨u, hu, hy⟩ ↦ ?_⟩
      change a + u = y at hy; rw [← hy]
      refine add_mem_valuationBall ?_ (valuationBall_antitone' (min_le_left _ _) hu)
      refine mem_valuationBall_iff.mpr (Or.inr ?_)
      rw [normalizedValuationWithZero_eq_exp' ha]; exact WithZero.exp_le_exp.mpr (min_le_right _ _)
  obtain ⟨m, hm⟩ := hsub
  exact ((integrableOn_logOrderWeight_valuationBall ν m).mono_set hm).integrable_indicator
    ((isOpen_valuationBall' n).vadd a).measurableSet

/-- **Dilation scaling law for the logarithmic valuation weight:** for $x \in K^\times$, any
additive Haar measure $\nu$ on $K$, and $h \in C_c^\infty(K)$,
$$\int_K v_K(y)\,\lvert x \rvert_K\,h(x y)\,d\nu(y)
  = \int_K v_K(z)\,h(z)\,d\nu(z) + \frac{\log \lvert x \rvert_K}{\log q}\int_K h(z)\,d\nu(z).$$ -/
theorem logOrderDist_dilate (ν : Measure K) [ν.IsAddHaarMeasure] (x : Kˣ)
    {h : K → ℂ} (hh : h ∈ localSchwartz K) :
    ∫ y, (logOrderWeight K y : ℂ) * ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) *
        h ((x : K) * y) ∂ν =
      (∫ z, (logOrderWeight K z : ℂ) * h z ∂ν) +
        ((Real.log (normalizedAbsoluteValue K (x : K) : ℝ) /
          Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ) * ∫ z, h z ∂ν := by
  classical
  have h1 : ∫ y, (logOrderWeight K y : ℂ) * ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) *
        h ((x : K) * y) ∂ν =
      ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) *
        ∫ y, (logOrderWeight K (((x⁻¹ : Kˣ) : K) * ((x : K) * y)) : ℂ) * h ((x : K) * y) ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hxy : ((x⁻¹ : Kˣ) : K) * ((x : K) * y) = y := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    dsimp only; rw [hxy]; ring
  rw [h1, ← integral_mul_units_eq ν x (fun z ↦ (logOrderWeight K (((x⁻¹ : Kˣ) : K) * z) : ℂ) * h z)]
  have hx_inv_log : logOrderWeight K ((x⁻¹ : Kˣ) : K) =
      Real.log (normalizedAbsoluteValue K (x : K) : ℝ) / Real.log (Nat.card 𝓀[K] : ℝ) := by
    rw [logOrderWeight_coe_units, map_inv, toAdd_inv, Int.cast_neg, ← logOrderWeight_coe_units,
      logOrderWeight_def, ite_eq_right_iff.mpr (fun h0 ↦ (x.ne_zero h0).elim), neg_div, neg_neg]
  have hae : (fun z : K ↦ (logOrderWeight K (((x⁻¹ : Kˣ) : K) * z) : ℂ) * h z) =ᵐ[ν]
      fun z : K ↦ (logOrderWeight K z : ℂ) * h z +
        ((Real.log (normalizedAbsoluteValue K (x : K) : ℝ) /
          Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ) * h z := by
    have hne : ∀ᵐ z ∂ν, z ≠ 0 := by
      rw [ae_iff]; simpa using addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField ν 0
    filter_upwards [hne] with z hz
    rw [logOrderWeight_mul_units x⁻¹ hz, hx_inv_log, Complex.ofReal_add, add_mul, add_comm]
  rw [integral_congr_ae hae, integral_add (integrable_logOrderWeight_mul_of_mem_localSchwartz ν hh)
    ((localSchwartz_integrable ν hh).const_mul _), integral_const_mul]
end LogOrderMeasure
end LogOrderWeight

/-! ### Regularized Multiplicative Integral and Character-Twist Cocycle -/

section RegularizedMulIntegralBasic
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ]

/-- The regularized multiplicative integral of $f : K \to \mathbb{C}$ with respect to a smooth
nontrivial unitary additive character $\psi$ and a measure $\mu_v$ on $K^\times$:
$$C_\psi(\mu_v, f) = \mu_v(U_K^{(0)}) \int_K v_K(y)\,\widehat{f}_\psi(y)\,d\mu_\psi(y).$$ -/
@[expose]
noncomputable def regularizedMulIntegral (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) (f : K → ℂ) : ℂ :=
  (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) *
    ∫ y, (logOrderWeight K y : ℂ) * localFourier1D ψ (selfDualAddHaar ψ hψ) f y
      ∂(selfDualAddHaar ψ hψ)

/-- Definitional formula for `TauCeti.regularizedMulIntegral`. -/
theorem regularizedMulIntegral_def (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) (f : K → ℂ) :
    regularizedMulIntegral ψ hψ μv f =
      (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) *
        ∫ y, (logOrderWeight K y : ℂ) * localFourier1D ψ (selfDualAddHaar ψ hψ) f y
          ∂(selfDualAddHaar ψ hψ) := rfl

/-- `regularizedMulIntegral` vanishes on the zero function. -/
@[simp, grind =]
theorem regularizedMulIntegral_zero (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) : regularizedMulIntegral ψ hψ μv 0 = 0 := by
  simp [regularizedMulIntegral, localFourier1D_zero_fun]

/-- Complex-scalar homogeneity of `regularizedMulIntegral`. -/
theorem regularizedMulIntegral_smul (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) (c : ℂ) (f : K → ℂ) :
    regularizedMulIntegral ψ hψ μv (c • f) = c * regularizedMulIntegral ψ hψ μv f := by
  rw [regularizedMulIntegral_def, regularizedMulIntegral_def, localFourier1D_smul]
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (logOrderWeight K _ : ℂ) c]
  rw [integral_const_mul]; ring

/-- Additivity of `regularizedMulIntegral` on $C_c^\infty(K)$. -/
theorem regularizedMulIntegral_add (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) {f g : K → ℂ} (hf : f ∈ localSchwartz K) (hg : g ∈ localSchwartz K) :
    regularizedMulIntegral ψ hψ μv (f + g) =
      regularizedMulIntegral ψ hψ μv f + regularizedMulIntegral ψ hψ μv g := by
  have hψ_cont : Continuous ψ := (isSmoothUnitaryAddChar_iff.mp hψ).1
  rw [regularizedMulIntegral_def, regularizedMulIntegral_def, regularizedMulIntegral_def,
    localFourier1D_add hψ_cont (selfDualAddHaar ψ hψ) hf hg]
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add
    (integrable_logOrderWeight_mul_of_mem_localSchwartz _
      (localFourier1D_mem_localSchwartz ψ hψ _ hf))
    (integrable_logOrderWeight_mul_of_mem_localSchwartz _
      (localFourier1D_mem_localSchwartz ψ hψ _ hg)), mul_add]

/-- Subtractivity of `regularizedMulIntegral` on $C_c^\infty(K)$. -/
theorem regularizedMulIntegral_sub (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) {f g : K → ℂ} (hf : f ∈ localSchwartz K) (hg : g ∈ localSchwartz K) :
    regularizedMulIntegral ψ hψ μv (f - g) =
      regularizedMulIntegral ψ hψ μv f - regularizedMulIntegral ψ hψ μv g := by
  have hψ_cont : Continuous ψ := (isSmoothUnitaryAddChar_iff.mp hψ).1
  rw [regularizedMulIntegral_def, regularizedMulIntegral_def, regularizedMulIntegral_def,
    localFourier1D_sub hψ_cont (selfDualAddHaar ψ hψ) hf hg]
  simp_rw [Pi.sub_apply, mul_sub]
  rw [integral_sub
    (integrable_logOrderWeight_mul_of_mem_localSchwartz _
      (localFourier1D_mem_localSchwartz ψ hψ _ hf))
    (integrable_logOrderWeight_mul_of_mem_localSchwartz _
      (localFourier1D_mem_localSchwartz ψ hψ _ hg)), mul_sub]

private lemma regularizedMulIntegral_sum (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (μv : Measure Kˣ) {ι : Type*} (s : Finset ι) {g : ι → K → ℂ}
    (hg : ∀ i ∈ s, g i ∈ localSchwartz K) :
    regularizedMulIntegral ψ hψ μv (∑ i ∈ s, g i) =
      ∑ i ∈ s, regularizedMulIntegral ψ hψ μv (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hgs : ∀ i ∈ s, g i ∈ localSchwartz K := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, regularizedMulIntegral_add ψ hψ μv
      (hg a (Finset.mem_insert_self a s)) (sum_mem hgs), ih hgs, Finset.sum_insert ha]

/-- **Character-twist cocycle for the regularized multiplicative integral:** twisting $\psi$ by
$x \in K^\times$ adds $f(0)\,\mu_v(U_K^{(0)})\,\log \lvert x \rvert_K / \log q$. -/
theorem regularizedMulIntegral_twistAddChar (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (x : Kˣ) (μv : Measure Kˣ) {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    regularizedMulIntegral (twistAddChar ψ (x : K)) (isSmoothUnitaryAddChar_twistAddChar hψ x)
        μv f =
      regularizedMulIntegral ψ hψ μv f +
        f 0 * (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) *
          ((Real.log (normalizedAbsoluteValue K (x : K) : ℝ) /
            Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ) := by
  set μ := selfDualAddHaar ψ hψ
  set r : ℝ := (normalizedAbsoluteValue K (x : K) : ℝ)
  have hr_nonneg : 0 ≤ r := by positivity
  rw [regularizedMulIntegral_def, regularizedMulIntegral_def, selfDualAddHaar_twistAddChar ψ hψ x,
    integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg r), Complex.real_smul]
  have hpt : (fun y : K ↦ (logOrderWeight K y : ℂ) *
      localFourier1D (twistAddChar ψ (x : K)) (ENNReal.ofReal (Real.sqrt r) • μ) f y) =
      fun y ↦ (Real.sqrt r : ℂ) *
        ((logOrderWeight K y : ℂ) * localFourier1D ψ μ f ((x : K) * y)) := by
    ext y; rw [← selfDualAddHaar_twistAddChar ψ hψ x,
      localFourier1D_twistAddChar_selfDual ψ hψ x f y]; ring
  rw [hpt, integral_const_mul, ← mul_assoc (Real.sqrt r : ℂ),
    show (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) by
      exact_mod_cast Real.mul_self_sqrt hr_nonneg, ← integral_const_mul]
  have hre : (fun y : K ↦ (r : ℂ) *
      ((logOrderWeight K y : ℂ) * localFourier1D ψ μ f ((x : K) * y))) =
      fun y ↦ (logOrderWeight K y : ℂ) * (r : ℂ) * localFourier1D ψ μ f ((x : K) * y) := by
    ext y; ring
  rw [hre, logOrderDist_dilate μ x (localFourier1D_mem_localSchwartz ψ hψ μ hf),
    integral_localFourier1D_selfDual ψ hψ hf]; ring
end RegularizedMulIntegralBasic

section RegularizedMulIntegralEval
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma haar_units_eq_smul_localMulHaar [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (μv : Measure Kˣ) [μv.IsHaarMeasure] :
    μv = μv (unitFiltration K 0 : Set Kˣ) • localMulHaar K := by
  have h := isMulLeftInvariant_eq_smul_of_regular μv (localMulHaar K)
  have heval := congrArg (fun m : Measure Kˣ ↦ m (unitFiltration K 0 : Set Kˣ)) h
  simp only [smul_apply, localMulHaar_unitFiltration_zero_raw] at heval
  have hsc : μv (unitFiltration K 0 : Set Kˣ) = (μv.haarScalarFactor (localMulHaar K) : ℝ≥0∞) := by
    simpa [NNReal.smul_def, smul_eq_mul] using heval
  rw [hsc]; exact h

private lemma shifted_coset_subset_unitFiltration_zero {a : K} (ha : a ≠ 0) {k : ℤ}
    (hk : (normalizedValuation K (Units.mk0 a ha)).toAdd < k) :
    (Units.mk0 a ha)⁻¹ • {g : Kˣ | (g : K) ∈ a +ᵥ valuationBall K k} ⊆
      (unitFiltration K 0 : Set Kˣ) := by
  set u : Kˣ := Units.mk0 a ha
  rintro _ ⟨g, ⟨w, hw, hgw⟩, rfl⟩
  have h1w : ((u⁻¹ : Kˣ) : K) * w ∈ valuationBall K (k - (normalizedValuation K u).toAdd) := by
    have hm := units_mul_mem_valuationBall (x := u⁻¹) hw
    rw [map_inv, toAdd_inv] at hm
    rwa [show -(normalizedValuation K u).toAdd + k = k - (normalizedValuation K u).toAdd by ring]
      at hm
  have hq : (1 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hw_lt : normalizedAbsoluteValue K (((u⁻¹ : Kˣ) : K) * w) < 1 :=
    (mem_valuationBall_iff_normalizedAbsoluteValue_le.mp h1w).trans_lt
      (zpow_lt_one_of_neg₀ hq (by omega))
  have hval : ((u⁻¹ * g : Kˣ) : K) = 1 + ((u⁻¹ : Kˣ) : K) * w := by
    change a + w = (g : K) at hgw; change ((u⁻¹ : Kˣ) : K) * (g : K) = _
    rw [← hgw, mul_add, show ((u⁻¹ : Kˣ) : K) * a = 1 by
      change ((u⁻¹ * u : Kˣ) : K) = 1; rw [inv_mul_cancel, Units.val_one]]
  exact (mem_unitFiltration_zero _).mpr ((normalizedAbsoluteValue_eq_one_iff _).mp
    (hval ▸ normalizedAbsoluteValue_one_add_eq_one_of_lt_one hw_lt))

private lemma hasSum_weighted_ball_diff (m k : ℤ) (hmk : m < k) :
    let q : ℝ := (Nat.card 𝓀[K] : ℝ)
    let b : ℤ → ℂ := fun n ↦ if -m ≤ n then ((q ^ (-n : ℤ) : ℝ) : ℂ) else 0
    HasSum (fun j : ℕ ↦ ((-k + (j : ℤ) : ℤ) : ℂ) * (b (-k + j) - b (-k + j + 1)))
      (((q ^ m / (1 - q⁻¹) : ℝ) : ℂ)) := by
  intro q b
  have hqpos : 0 < q := residueCard_pos
  have hr_nonneg : 0 ≤ q⁻¹ := inv_nonneg.mpr hqpos.le
  have hr_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ residueCard_gt_one
  have hr_norm : ‖(q⁻¹ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg hr_nonneg]
  have h1pos : 0 < 1 - q⁻¹ := one_sub_inv_residueCard_pos (K := K)
  set d : ℕ := (k - m - 1).toNat
  have hd : (d : ℤ) = k - m - 1 := Int.toNat_of_nonneg (by omega)
  let f : ℕ → ℂ := fun j ↦ ((-k + (j : ℤ) : ℤ) : ℂ) * (b (-k + j) - b (-k + j + 1))
  let g : ℕ → ℂ := fun r ↦
    (((q ^ m * (1 - q⁻¹) : ℝ) : ℂ) * ((-m + (r : ℤ) : ℤ) : ℂ) * ((q⁻¹ : ℂ) ^ r))
  have hsum_g : HasSum g (((q ^ m / (1 - q⁻¹) : ℝ) : ℂ) +
      (((-m - 1 : ℤ) : ℂ) * ((q ^ m : ℝ) : ℂ))) := by
    have h1 := (hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left
      ((-m : ℝ) * (q ^ m * (1 - q⁻¹)))
    have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).mul_left (q ^ m * (1 - q⁻¹))
    have hadd := Complex.hasSum_ofReal.mpr (h1.add h2)
    have hval : (-m : ℝ) * (q ^ m * (1 - q⁻¹)) * (1 - q⁻¹)⁻¹ +
        q ^ m * (1 - q⁻¹) * (q⁻¹ / (1 - q⁻¹) ^ 2) =
        q ^ m / (1 - q⁻¹) + ((-m - 1 : ℝ) * q ^ m) := by
      have hne : (1 - q⁻¹ : ℝ) ≠ 0 := h1pos.ne'
      have hq1 : (q - 1 : ℝ) ≠ 0 := sub_ne_zero.mpr residueCard_gt_one.ne'
      have h1q : (1 - q⁻¹ : ℝ) = (q - 1) / q := by field_simp [hqpos.ne']
      rw [h1q]
      field_simp [hqpos.ne', hq1]
      ring
    rw [hval] at hadd
    convert hadd using 1
    · ext r
      dsimp only [g]
      push_cast
      ring
    · push_cast
      ring
  have hshift : ∀ r : ℕ, f (r + (d + 1)) = g r := by
    intro r
    have hidx : -k + ((r + (d + 1) : ℕ) : ℤ) = -m + (r : ℤ) := by push_cast; omega
    have hge1 : -m ≤ -m + (r : ℤ) := by omega
    have hge2 : -m ≤ -m + (r : ℤ) + 1 := by omega
    dsimp only [f, g, b]
    rw [hidx, ite_eq_left_iff.mpr (fun h ↦ (h hge1).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hge2).elim)]
    have hpow1 : q ^ (-(-m + (r : ℤ)) : ℤ) = q ^ m * (q⁻¹) ^ r := by
      rw [show -(-m + (r : ℤ)) = m + -(r : ℤ) by ring, zpow_add₀ hqpos.ne',
        zpow_neg, zpow_natCast, inv_pow]
    have hpow2 : q ^ (-(-m + (r : ℤ) + 1) : ℤ) = q ^ m * (q⁻¹) ^ r * q⁻¹ := by
      rw [show -(-m + (r : ℤ) + 1) = (-(-m + (r : ℤ))) + (-1 : ℤ) by ring,
        zpow_add₀ hqpos.ne', hpow1, zpow_neg_one]
    rw [hpow1, hpow2]
    push_cast
    ring
  have hinit : ∑ j ∈ Finset.range (d + 1), f j = -(((-m - 1 : ℤ) : ℂ) * ((q ^ m : ℝ) : ℂ)) := by
    rw [Finset.sum_range_succ]
    have hpre : ∑ j ∈ Finset.range d, f j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjd : j < d := Finset.mem_range.mp hj
      have hlt1 : ¬ (-m ≤ -k + (j : ℤ)) := by omega
      have hlt2 : ¬ (-m ≤ -k + (j : ℤ) + 1) := by omega
      dsimp only [f, b]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hlt1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hlt2 h).elim), sub_self, mul_zero]
    rw [hpre, zero_add]
    have hd_idx : -k + (d : ℤ) = -m - 1 := by omega
    dsimp only [f, b]
    rw [hd_idx, show -m - 1 + 1 = -m by ring,
      ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ (h (le_refl (-m))).elim),
      zero_sub, neg_neg]
    ring
  change HasSum f (((q ^ m / (1 - q⁻¹) : ℝ) : ℂ))
  rw [← hasSum_nat_add_iff' (d + 1), hinit]
  have hsum_shift : HasSum (fun r : ℕ ↦ f (r + (d + 1)))
      (((q ^ m / (1 - q⁻¹) : ℝ) : ℂ) + (((-m - 1 : ℤ) : ℂ) * ((q ^ m : ℝ) : ℂ))) := by
    simpa only [hshift] using hsum_g
  convert hsum_shift using 1
  ring

variable [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] [BorelSpace Kˣ]

private lemma localMulHaar_real_coset_of_lt_val {a : K} (ha : a ≠ 0) {k : ℤ}
    (hk : (normalizedValuation K (Units.mk0 a ha)).toAdd < k) :
    (localMulHaar K).real {g : Kˣ | (g : K) ∈ a +ᵥ valuationBall K k} =
      (Nat.card 𝓀[K] : ℝ) ^ ((normalizedValuation K (Units.mk0 a ha)).toAdd - k : ℤ) /
        (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) := by
  let u : Kˣ := Units.mk0 a ha
  set m : ℤ := (normalizedValuation K u).toAdd
  let E : Set Kˣ := {g : Kˣ | (g : K) ∈ a +ᵥ valuationBall K k}
  have hE₀_img : Units.val '' (u⁻¹ • E) = (1 : K) +ᵥ valuationBall K (k - m) := by
    ext z; simp only [mem_image, mem_smul_set, E, mem_ofPred_eq, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨g, ⟨w, hw, hgw⟩, rfl⟩, rfl⟩
      have h1 : (((u⁻¹ : Kˣ) : K) * w) ∈ valuationBall K (k - m) := by
        have hm := units_mul_mem_valuationBall (x := u⁻¹) hw
        rw [map_inv, toAdd_inv] at hm; rwa [show -m + k = k - m by ring] at hm
      refine ⟨((u⁻¹ : Kˣ) : K) * w, h1, ?_⟩
      change 1 + ((u⁻¹ : Kˣ) : K) * w = ((u⁻¹ : Kˣ) : K) * (g : K)
      rw [← hgw, mul_add, show ((u⁻¹ : Kˣ) : K) * a = 1 by
        change ((u⁻¹ * u : Kˣ) : K) = 1; rw [inv_mul_cancel, Units.val_one]]
    · rintro ⟨w, hw, rfl⟩
      have hq : (1 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := by
        exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
      have hw_lt : normalizedAbsoluteValue K w < 1 :=
        (mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hw).trans_lt
          (zpow_lt_one_of_neg₀ hq (by omega))
      have h1w_ne : (1 : K) + w ≠ 0 := fun h0 ↦ by
        have h1 := normalizedAbsoluteValue_one_add_eq_one_of_lt_one hw_lt
        rw [h0, map_zero] at h1; exact zero_ne_one h1
      refine ⟨Units.mk0 (1 + w) h1w_ne, ⟨u * Units.mk0 (1 + w) h1w_ne, ⟨a * w, ?_, ?_⟩, by simp⟩,
        by simp⟩
      · have h2 := units_mul_mem_valuationBall (x := u) hw; rwa [add_sub_cancel] at h2
      · change a + a * w = (u : K) * (1 + w); change a + a * w = a * (1 + w); ring
  have hcomp := localAddHaar_image_eq_mul_localMulHaar
    (shifted_coset_subset_unitFiltration_zero ha hk)
  rw [hE₀_img, measure_vadd, localAddHaar_valuationBall, measure_smul] at hcomp
  have hcomp_real := congrArg ENNReal.toReal hcomp
  have hinv_le : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.card_pos)
  rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Measure.real,
    ennreal_residueCard_zpow_toReal, show -(k - m) = m - k by ring] at hcomp_real
  exact eq_div_of_mul_eq (one_sub_inv_residueCard_pos (K := K)).ne'
    (by rw [mul_comm]; exact hcomp_real.symm)

private lemma regularizedMulIntegral_coset_indicator_conductor_zero (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor ψ hψ = 0)
    {a : K} (ha : a ≠ 0) {k : ℤ} (hk : (normalizedValuation K (Units.mk0 a ha)).toAdd < k) :
    regularizedMulIntegral ψ hψ (localMulHaar K)
        ((a +ᵥ valuationBall K k).indicator fun _ ↦ (1 : ℂ)) =
      ∫ g : Kˣ, ((a +ᵥ valuationBall K k).indicator fun _ ↦ (1 : ℂ)) (g : K)
        ∂(localMulHaar K) := by
  set m : ℤ := (normalizedValuation K (Units.mk0 a ha)).toAdd
  have hqpos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := residueCard_pos
  have hrhs : ∫ g : Kˣ, ((a +ᵥ valuationBall K k).indicator fun _ ↦ (1 : ℂ)) (g : K)
      ∂(localMulHaar K) =
      (((Nat.card 𝓀[K] : ℝ) ^ (m - k : ℤ) / (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) : ℝ) : ℂ) := by
    have hopen : IsOpen {g : Kˣ | (g : K) ∈ a +ᵥ valuationBall K k} :=
      ((isOpen_valuationBall' k).vadd a).preimage Units.continuous_val
    have hind : (fun g : Kˣ ↦ ((a +ᵥ valuationBall K k).indicator fun _ ↦ (1 : ℂ)) (g : K)) =
        ({g : Kˣ | (g : K) ∈ a +ᵥ valuationBall K k}).indicator fun _ ↦ (1 : ℂ) := by
      ext g; by_cases hg : (g : K) ∈ a +ᵥ valuationBall K k <;> simp [hg]
    rw [hind, integral_indicator_const _ hopen.measurableSet, Complex.real_smul, mul_one,
      localMulHaar_real_coset_of_lt_val ha hk]
  rw [hrhs, regularizedMulIntegral_def, selfDualAddHaar_eq_localAddHaar_of_conductor_zero ψ hψ hc,
    show (localMulHaar K).real (unitFiltration K 0 : Set Kˣ) = 1 by
      rw [Measure.real, localMulHaar_unitFiltration_zero_raw, ENNReal.toReal_one],
    Complex.ofReal_one, one_mul]
  have hvol_k : (localAddHaar K).real (valuationBall K k) = (Nat.card 𝓀[K] : ℝ) ^ (-k : ℤ) := by
    rw [Measure.real, localAddHaar_valuationBall, ennreal_residueCard_zpow_toReal]
  have hpt (y : K) :
      (logOrderWeight K y : ℂ) *
          localFourier1D ψ (localAddHaar K)
            ((a +ᵥ valuationBall K k).indicator fun _ ↦ (1 : ℂ)) y =
        (((Nat.card 𝓀[K] : ℝ) ^ (-k : ℤ) : ℝ) : ℂ) *
          (valuationBall K (-k)).indicator (fun z ↦ (logOrderWeight K z : ℂ) * ψ (a * z)) y := by
    rw [localFourier1D_coset_indicator ψ hψ (localAddHaar K) k a y, hc, zero_sub, hvol_k]
    by_cases hy : y ∈ valuationBall K (-k)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_indicator (isOpen_valuationBall' (-k)).measurableSet,
    ← setIntegral_congr_set (valuationBall_sdiff_zero_ae_eq (-k)),
    valuationBall_sdiff_zero_eq_iUnion (-k)]
  have hψ_cont : Continuous ψ := (isSmoothUnitaryAddChar_iff.mp hψ).1
  have hint : IntegrableOn (fun z : K ↦ (logOrderWeight K z : ℂ) * ψ (a * z))
      (⋃ j : ℕ, valuationSphere K (-k + (j : ℤ))) (localAddHaar K) := by
    rw [← valuationBall_sdiff_zero_eq_iUnion (-k),
      integrableOn_congr_set_ae (valuationBall_sdiff_zero_ae_eq (-k))]
    have hbase := integrableOn_logOrderWeight_valuationBall (localAddHaar K) (-k)
    refine Integrable.mono hbase (hbase.aestronglyMeasurable.mul
        (hψ_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with z; rw [norm_mul, (isSmoothUnitaryAddChar_iff.mp hψ).2.1 (a * z), mul_one]
  let S : ℕ → Set K := fun j ↦ valuationSphere K (-k + (j : ℤ))
  have hS_iUnion :
      ∫ z in ⋃ j : ℕ, S j, (logOrderWeight K z : ℂ) * ψ (a * z) ∂(localAddHaar K) =
        ∑' j : ℕ, ∫ z in S j, (logOrderWeight K z : ℂ) * ψ (a * z) ∂(localAddHaar K) :=
    integral_iUnion (fun j ↦ (isOpen_valuationSphere' _).measurableSet)
      (fun _ _ hij ↦ pairwiseDisjoint_valuationSphere' (by omega)) hint
  change (((Nat.card 𝓀[K] : ℝ) ^ (-k : ℤ) : ℝ) : ℂ) *
      ∫ z in ⋃ j : ℕ, S j, (logOrderWeight K z : ℂ) * ψ (a * z) ∂(localAddHaar K) = _
  rw [hS_iUnion]
  let b : ℤ → ℂ := fun n ↦
    if -m ≤ n then (((Nat.card 𝓀[K] : ℝ) ^ (-n : ℤ) : ℝ) : ℂ) else 0
  have hball_int (n : ℤ) : ∫ z in valuationBall K n, ψ (a * z) ∂(localAddHaar K) = b n := by
    simp_rw [mul_comm a]
    rw [setIntegral_valuationBall_addChar ψ hψ (localAddHaar K) n a, hc, zero_sub]
    have hiff : a ∈ valuationBall K (-n) ↔ -m ≤ n := by
      rw [mem_valuationBall_iff, or_iff_right ha, normalizedValuationWithZero_eq_exp' ha,
        WithZero.exp_le_exp]; omega
    dsimp only [b]
    by_cases hn : -m ≤ n
    · rw [Set.indicator_of_mem (hiff.mpr hn), ite_eq_left_iff.mpr (fun h ↦ (h hn).elim),
        Measure.real, localAddHaar_valuationBall, ennreal_residueCard_zpow_toReal]
    · rw [Set.indicator_of_notMem (mt hiff.mp hn), ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]
  have hterm (j : ℕ) :
      ∫ z in S j, (logOrderWeight K z : ℂ) * ψ (a * z) ∂(localAddHaar K) =
        ((-k + (j : ℤ) : ℤ) : ℂ) * (b (-k + j) - b (-k + j + 1)) := by
    set n : ℤ := -k + (j : ℤ)
    rw [setIntegral_congr_fun (isOpen_valuationSphere' n).measurableSet
        fun z hz ↦ by rw [logOrderWeight_on_valuationSphere hz],
      integral_const_mul, Complex.ofReal_intCast]
    congr 1
    have hcont : Continuous (fun z : K ↦ ψ (a * z)) :=
      hψ_cont.comp (continuous_const.mul continuous_id)
    have hint_n := hcont.continuousOn.integrableOn_compact
      (isCompact_valuationBall' n) (μ := localAddHaar K)
    have hint_n1 := hcont.continuousOn.integrableOn_compact
      (isCompact_valuationBall' (n + 1)) (μ := localAddHaar K)
    have hunion : valuationSphere K n ∪ valuationBall K (n + 1) = valuationBall K n := by
      rw [valuationSphere_eq_sdiff, sdiff_union_of_subset (valuationBall_antitone' (by omega))]
    have hsubS : valuationSphere K n ⊆ valuationBall K n :=
      (valuationSphere_eq_sdiff (K := K) n) ▸ sdiff_subset
    have hadd := setIntegral_union ((valuationSphere_eq_sdiff (K := K) n) ▸ disjoint_sdiff_left)
      (isOpen_valuationBall' (n + 1)).measurableSet (hint_n.mono_set hsubS) hint_n1
    rw [hunion, hball_int n, hball_int (n + 1)] at hadd
    exact eq_sub_of_add_eq hadd.symm
  simp_rw [hterm]
  rw [(hasSum_weighted_ball_diff (K := K) m k hk).tsum_eq, ← Complex.ofReal_mul,
    ← mul_div_assoc, ← zpow_add₀ hqpos.ne', show -k + m = m - k by ring]

/-- **Identification of the regularized multiplicative integral on functions vanishing at $0$:**
for any multiplicative Haar measure $\mu_v$ on $K^\times$, any smooth nontrivial unitary additive
character $\psi$, and $f \in C_c^\infty(K)$ with $f(0) = 0$,
$$C_\psi(\mu_v, f) = \int_{K^\times} f(g)\,d\mu_v(g).$$ -/
theorem regularizedMulIntegral_eq_integral_of_apply_zero (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (μv : Measure Kˣ) [μv.IsHaarMeasure]
    {f : K → ℂ} (hf : f ∈ localSchwartz K) (hf0 : f 0 = 0) :
    regularizedMulIntegral ψ hψ μv f = ∫ g : Kˣ, f (g : K) ∂μv := by
  have hscale :
      regularizedMulIntegral ψ hψ μv f =
        (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) *
          regularizedMulIntegral ψ hψ (localMulHaar K) f := by
    rw [regularizedMulIntegral_def, regularizedMulIntegral_def,
      show (localMulHaar K).real (unitFiltration K 0 : Set Kˣ) = 1 by
        rw [Measure.real, localMulHaar_unitFiltration_zero_raw, ENNReal.toReal_one],
      Complex.ofReal_one, one_mul]
  have hrhs_scale : ∫ g : Kˣ, f (g : K) ∂μv =
      (μv.real (unitFiltration K 0 : Set Kˣ) : ℂ) * ∫ g : Kˣ, f (g : K) ∂(localMulHaar K) := by
    conv_lhs => rw [haar_units_eq_smul_localMulHaar μv]
    rw [integral_smul_measure, Complex.real_smul, Measure.real]
  rw [hscale, hrhs_scale]; congr 1
  obtain ⟨x, hx⟩ := normalizedValuation_surjective (K := K) (.ofAdd (addCharConductor ψ hψ))
  have htwist := regularizedMulIntegral_twistAddChar ψ hψ x (localMulHaar K) hf
  rw [hf0, zero_mul, zero_mul, add_zero] at htwist; rw [← htwist]
  set ψ' := twistAddChar ψ (x : K)
  have hψ' : IsSmoothUnitaryAddChar ψ' := isSmoothUnitaryAddChar_twistAddChar hψ x
  have hc' : addCharConductor ψ' hψ' = 0 := by
    rw [addCharConductor_twistAddChar ψ hψ x, hx, toAdd_ofAdd, sub_self]
  have hev0 : {y : K | f y = 0} ∈ 𝓝 (0 : K) := by
    filter_upwards [(mem_localSchwartz_iff.mp hf).1.eventually_eq 0] with y hy
    exact hy.trans hf0
  obtain ⟨m₀, hm₀⟩ := exists_valuationBall_subset_of_mem_nhds_zero' hev0
  obtain ⟨k, s, hk_ge, hf_eq⟩ := exists_coset_sum_localSchwartz_ge hf m₀
  have hlt_of_ne {a : K} (hfa : f a ≠ 0) :
      ∃ ha : a ≠ 0, (normalizedValuation K (Units.mk0 a ha)).toAdd < k := by
    have ha_not : a ∉ valuationBall K m₀ := fun hm ↦ hfa (hm₀ hm)
    have ha : a ≠ 0 := fun h0 ↦ ha_not (h0 ▸ zero_mem_valuationBall m₀)
    refine ⟨ha, by_contra fun hge ↦ ?_⟩
    push Not at hge
    exact ha_not (mem_valuationBall_iff.mpr (Or.inr (by
      rw [normalizedValuationWithZero_eq_exp' ha, WithZero.exp_le_exp]; omega)))
  rw [hf_eq, regularizedMulIntegral_sum ψ' hψ' (localMulHaar K) s
    fun a _ ↦ mem_localSchwartz_smul_coset_indicator1D (f a) a k]
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum s]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [regularizedMulIntegral_smul, integral_const_mul]
    by_cases hfa : f a = 0
    · simp [hfa]
    · obtain ⟨ha, hlt⟩ := hlt_of_ne hfa
      rw [regularizedMulIntegral_coset_indicator_conductor_zero ψ' hψ' hc' ha hlt]
  · intro a _
    by_cases hfa : f a = 0
    · simp [hfa]
    · obtain ⟨ha, hlt⟩ := hlt_of_ne hfa
      have hopen : IsOpen {g : Kˣ | (g : K) ∈ a +ᵥ valuationBall K k} :=
        ((isOpen_valuationBall' k).vadd a).preimage Units.continuous_val
      have hind : (fun g : Kˣ ↦ ((a +ᵥ valuationBall K k).indicator fun _ ↦ (1 : ℂ)) (g : K)) =
          ({g : Kˣ | (g : K) ∈ a +ᵥ valuationBall K k}).indicator fun _ ↦ (1 : ℂ) := by
        ext g; by_cases hg : (g : K) ∈ a +ᵥ valuationBall K k <;> simp [hg]
      have hfin : localMulHaar K {g : Kˣ | (g : K) ∈ a +ᵥ valuationBall K k} ≠ ∞ := by
        have hle := (measure_smul (localMulHaar K) (Units.mk0 a ha)⁻¹ _).symm.trans_le
          ((measure_mono (shifted_coset_subset_unitFiltration_zero ha hlt)).trans_eq
            (localMulHaar_unitFiltration_zero_raw K))
        exact (hle.trans_lt ENNReal.one_lt_top).ne
      exact Integrable.const_mul
        (hind ▸ (integrableOn_const hfin).integrable_indicator hopen.measurableSet) (f a)
end RegularizedMulIntegralEval

end TauCeti
