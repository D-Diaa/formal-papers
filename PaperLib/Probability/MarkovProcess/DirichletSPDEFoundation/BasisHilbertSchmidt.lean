module

public import PaperLib.Probability.VariationalSPDE.CylindricalIntegral
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert–Schmidt Operators from Basis Columns and Progressive $L^p$-Continuous Limits

Provides two general infinite-dimensional stochastic analysis building blocks under standard Lean
axioms:

1. **Hilbert–Schmidt operator synthesis from square-summable basis images**
   (`PaperLib.ProbabilityTheory.hsOpOfBasisVecs`): given an orthonormal Hilbert basis `e` of `U`
   indexed by `ℕ` and a vector sequence `v : ℕ → H`, constructs the continuous linear operator
   sending `e k` to `v k` whenever `∑ k, ‖v k‖ ^ 2 < ∞` (and `0` otherwise), establishes its
   Hilbert–Schmidt norm formula, finite-rank operator-norm tail estimate, and strong progressivity
   from columnwise strong progressivity.
2. **Jointly progressive modification of $L^p$-continuous adapted processes**
   (`PaperLib.ProbabilityTheory.exists_isStronglyProgressiveOn_ae_eq_of_continuous_Lp`): given a
   family `X : ℝ → Ω → H` adapted to `ℱ`, vanishing at `0`, and continuous from `[0, T]` into
   `L^p(P; H)` (`1 ≤ p`), constructs via left-endpoint dyadic approximations a strongly progressive
   process `Z` on `[0, T]` with `Z 0 = 0`, `Z t =ᵐ[P] X t` for every `t ∈ [0, T]`, pathwise
   measurability on `(0, T)` for every `ω`, and joint `(dt ⊗ P)`-$L^p$ integrability.

## Main definitions

- `PaperLib.ProbabilityTheory.hsOpOfBasisVecs`: Hilbert–Schmidt operator synthesized from a
  square-summable sequence of basis column vectors.

## Main results

- `PaperLib.ProbabilityTheory.hsOpOfBasisVecs_apply`, `hsOpOfBasisVecs_apply_basis`,
  `norm_hsOpOfBasisVecs_le`, `isHilbertSchmidt_hsOpOfBasisVecs`,
  `hilbertSchmidtNorm_sq_hsOpOfBasisVecs`, `isStronglyProgressiveOn_hsOpOfBasisVecs`: norm,
  action, Hilbert–Schmidt norm identity, and strong progressivity for `hsOpOfBasisVecs`.
- `PaperLib.ProbabilityTheory.exists_isStronglyProgressiveOn_ae_eq_of_continuous_Lp`: existence
  of a jointly progressive modification of an $L^p$-continuous adapted process.

## References

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapters 4 and 7, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Hilbert–Schmidt Operator Synthesis from Orthonormal Basis Columns -/

section BasisOp

variable {U H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace U] in
private lemma summable_sq_repr (e : HilbertBasis ℕ ℝ U) (x : U) :
    Summable (fun j : ℕ ↦ (e.repr x j) ^ 2) ∧ (∑' j : ℕ, (e.repr x j) ^ 2) = ‖x‖ ^ 2 := by
  have hmem : Memℓp (e.repr x : ℕ → ℝ) 2 := (e.repr x).2
  have hsum : Summable (fun j : ℕ ↦ (e.repr x j) ^ 2) := by
    have hs := hmem.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine hs.congr fun j ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_sq : ‖e.repr x‖ ^ 2 = ∑' j : ℕ, (e.repr x j) ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (e.repr x)
    simp only [ENNReal.toReal_ofNat] at h
    rw [← Real.rpow_two ‖e.repr x‖, h]
    refine tsum_congr fun j ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← hnorm_sq, e.repr.norm_map x]
  exact ⟨hsum, rfl⟩

omit [CompleteSpace U] in
private lemma summable_repr_smul (e : HilbertBasis ℕ ℝ U) {v : ℕ → H}
    (hv : Summable (fun j : ℕ ↦ ‖v j‖ ^ 2)) (x : U) :
    Summable (fun j : ℕ ↦ ‖e.repr x j • v j‖) ∧ Summable (fun j : ℕ ↦ e.repr x j • v j) := by
  have hsum_norm : Summable (fun j : ℕ ↦ ‖e.repr x j • v j‖) := by
    have hx := (summable_sq_repr e x).1
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((hx.add hv).div_const 2)
    rw [norm_smul, Real.norm_eq_abs]
    have h2 := two_mul_le_add_sq |e.repr x j| ‖v j‖
    rw [sq_abs] at h2
    linarith
  exact ⟨hsum_norm, hsum_norm.of_norm⟩

omit [CompleteSpace U] in
private lemma norm_tsum_repr_smul_le (e : HilbertBasis ℕ ℝ U) {v : ℕ → H}
    (hv : Summable (fun j : ℕ ↦ ‖v j‖ ^ 2)) (x : U) :
    ‖∑' j : ℕ, e.repr x j • v j‖ ≤ Real.sqrt (∑' j : ℕ, ‖v j‖ ^ 2) * ‖x‖ := by
  obtain ⟨hsum_n, _⟩ := summable_repr_smul e hv x
  obtain ⟨hx_sum, hx_eq⟩ := summable_sq_repr e x
  have hfin : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, ‖e.repr x j • v j‖ ≤ Real.sqrt (∑' j : ℕ, ‖v j‖ ^ 2) * ‖x‖ := by
    intro N
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun j ↦ |e.repr x j|) (fun j ↦ ‖v j‖)
    have hle1 : ∑ j ∈ Finset.range N, |e.repr x j| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← hx_eq]
      simp_rw [sq_abs]
      exact hx_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
    have hle2 : ∑ j ∈ Finset.range N, ‖v j‖ ^ 2 ≤ ∑' j : ℕ, ‖v j‖ ^ 2 :=
      hv.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
    have hsq : (∑ j ∈ Finset.range N, ‖e.repr x j • v j‖) ^ 2 ≤
        (Real.sqrt (∑' j : ℕ, ‖v j‖ ^ 2) * ‖x‖) ^ 2 := by
      have hrew : (∑ j ∈ Finset.range N, ‖e.repr x j • v j‖) =
          ∑ j ∈ Finset.range N, |e.repr x j| * ‖v j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
      rw [hrew, mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
      calc (∑ j ∈ Finset.range N, |e.repr x j| * ‖v j‖) ^ 2
          ≤ (∑ j ∈ Finset.range N, |e.repr x j| ^ 2) * (∑ j ∈ Finset.range N, ‖v j‖ ^ 2) := hcs
        _ ≤ ‖x‖ ^ 2 * (∑' j : ℕ, ‖v j‖ ^ 2) :=
            mul_le_mul hle1 hle2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (∑' j : ℕ, ‖v j‖ ^ 2) * ‖x‖ ^ 2 := mul_comm _ _
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hsqrt
  exact (norm_tsum_le_tsum_norm hsum_n).trans (le_of_tendsto hsum_n.hasSum.tendsto_sum_nat
    (Eventually.of_forall hfin))

/-- Continuous linear operator sending each orthonormal basis vector `e j` to `v j` whenever
`∑' j, ‖v j‖ ^ 2 < ∞`, and `0` otherwise. -/
def hsOpOfBasisVecs (e : HilbertBasis ℕ ℝ U) (v : ℕ → H) : U →L[ℝ] H :=
  let _ := Classical.propDecidable
  if hv : Summable (fun j : ℕ ↦ ‖v j‖ ^ 2) then
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∑' j : ℕ, e.repr x j • v j
        map_add' := fun x y ↦ by
          simp only [map_add, lp.coeFn_add, Pi.add_apply, add_smul]
          exact (summable_repr_smul e hv x).2.tsum_add (summable_repr_smul e hv y).2
        map_smul' := fun c x ↦ by
          simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          simp_rw [mul_smul]
          exact (summable_repr_smul e hv x).2.tsum_const_smul c }
      (Real.sqrt (∑' j : ℕ, ‖v j‖ ^ 2))
      (norm_tsum_repr_smul_le e hv)
  else 0

omit [CompleteSpace U] in
/-- Pointwise characterization of `PaperLib.ProbabilityTheory.hsOpOfBasisVecs`. -/
theorem hsOpOfBasisVecs_def (e : HilbertBasis ℕ ℝ U) (v : ℕ → H) (x : U) :
    hsOpOfBasisVecs e v x =
      have _ := Classical.propDecidable
      if Summable (fun j : ℕ ↦ ‖v j‖ ^ 2) then ∑' j : ℕ, e.repr x j • v j else 0 := by
  classical
  by_cases hv : Summable (fun j : ℕ ↦ ‖v j‖ ^ 2)
  · simp [hsOpOfBasisVecs, hv]
  · simp [hsOpOfBasisVecs, hv]

omit [CompleteSpace U] in
/-- Evaluation of `hsOpOfBasisVecs e v` when `∑ j, ‖v j‖ ^ 2 < ∞`. -/
@[simp]
theorem hsOpOfBasisVecs_apply (e : HilbertBasis ℕ ℝ U) {v : ℕ → H}
    (hv : Summable (fun j : ℕ ↦ ‖v j‖ ^ 2)) (x : U) :
    hsOpOfBasisVecs e v x = ∑' j : ℕ, e.repr x j • v j := by
  rw [hsOpOfBasisVecs_def]; simp [hv]

omit [CompleteSpace U] in
/-- `hsOpOfBasisVecs e v` maps each basis vector `e k` to `v k` when `∑ j, ‖v j‖ ^ 2 < ∞`. -/
theorem hsOpOfBasisVecs_apply_basis (e : HilbertBasis ℕ ℝ U) {v : ℕ → H}
    (hv : Summable (fun j : ℕ ↦ ‖v j‖ ^ 2)) (k : ℕ) :
    hsOpOfBasisVecs e v (e k) = v k := by
  rw [hsOpOfBasisVecs_apply e hv, tsum_eq_single k]
  · simp [e.repr_self]
  · intro j hj
    simp only [e.repr_self, lp.coeFn_single, Pi.single_apply, hj, ↓reduceIte, zero_smul]

omit [CompleteSpace U] in
/-- Operator-norm upper bound for `hsOpOfBasisVecs e v`. -/
theorem norm_hsOpOfBasisVecs_le (e : HilbertBasis ℕ ℝ U) (v : ℕ → H) :
    ‖hsOpOfBasisVecs e v‖ ≤ Real.sqrt (∑' j : ℕ, ‖v j‖ ^ 2) := by
  classical
  by_cases hv : Summable (fun j : ℕ ↦ ‖v j‖ ^ 2)
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [hsOpOfBasisVecs_apply e hv]
    exact norm_tsum_repr_smul_le e hv x
  · have hz : hsOpOfBasisVecs e v = 0 := by
      ext x; rw [hsOpOfBasisVecs_def]; simp [hv]
    rw [hz, norm_zero]
    exact Real.sqrt_nonneg _

/-- `hsOpOfBasisVecs e v` is always Hilbert–Schmidt. -/
theorem isHilbertSchmidt_hsOpOfBasisVecs (e : HilbertBasis ℕ ℝ U) (v : ℕ → H) :
    (hsOpOfBasisVecs e v).IsHilbertSchmidt := by
  classical
  by_cases hv : Summable (fun j : ℕ ↦ ‖v j‖ ^ 2)
  · rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
    simpa [hsOpOfBasisVecs_apply_basis e hv] using hv
  · have hz : hsOpOfBasisVecs e v = 0 := by
      ext x; rw [hsOpOfBasisVecs_def]; simp [hv]
    rw [hz]
    exact ContinuousLinearMap.isHilbertSchmidt_zero

/-- Squared Hilbert–Schmidt norm of `hsOpOfBasisVecs e v` equals `∑' j, ‖v j‖ ^ 2`. -/
theorem hilbertSchmidtNorm_sq_hsOpOfBasisVecs (e : HilbertBasis ℕ ℝ U) {v : ℕ → H}
    (hv : Summable (fun j : ℕ ↦ ‖v j‖ ^ 2)) :
    (hsOpOfBasisVecs e v).hilbertSchmidtNorm ^ 2 = ∑' j : ℕ, ‖v j‖ ^ 2 := by
  rw [← (isHilbertSchmidt_hsOpOfBasisVecs e v).tsum_norm_sq_apply e]
  refine tsum_congr fun j ↦ ?_
  rw [hsOpOfBasisVecs_apply_basis e hv]

omit [CompleteSpace U] in
/-- Operator-norm error bound between `hsOpOfBasisVecs e v` and its `N`-term rank-one Galerkin
truncation. -/
private lemma norm_hsOpOfBasisVecs_sub_range_le (e : HilbertBasis ℕ ℝ U) {v : ℕ → H}
    (hv : Summable (fun j : ℕ ↦ ‖v j‖ ^ 2)) (N : ℕ) :
    ‖hsOpOfBasisVecs e v - ∑ j ∈ Finset.range N, (innerSL ℝ (e j)).smulRight (v j)‖ ≤
      Real.sqrt (∑' m : ℕ, ‖v (m + N)‖ ^ 2) := by
  let tail : ℕ → H := fun j ↦ if j < N then 0 else v j
  have htail_sum : Summable (fun j : ℕ ↦ ‖tail j‖ ^ 2) := by
    refine hv.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
    by_cases hj : j < N <;> simp [tail, hj]
  have heq : hsOpOfBasisVecs e v - ∑ j ∈ Finset.range N, (innerSL ℝ (e j)).smulRight (v j) =
      hsOpOfBasisVecs e tail := by
    ext x
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hsOpOfBasisVecs_apply e hv,
      hsOpOfBasisVecs_apply e htail_sum]
    have hsplit := ((summable_repr_smul e hv x).2).sum_add_tsum_nat_add N
    have hsum_eq : ∑ j ∈ Finset.range N, e.repr x j • v j =
        ∑ j ∈ Finset.range N, ⟪e j, x⟫_ℝ • v j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [e.repr_apply_apply]
    have htsum_eq : ∑' j : ℕ, e.repr x (j + N) • v (j + N) = ∑' j : ℕ, e.repr x j • tail j := by
      have ht_sum := ((summable_repr_smul e htail_sum x).2).sum_add_tsum_nat_add N
      have hz : ∑ j ∈ Finset.range N, e.repr x j • tail j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp [tail, Finset.mem_range.mp hj]
      rw [hz, zero_add] at ht_sum
      rw [← ht_sum]
      refine tsum_congr fun m ↦ ?_
      have hge : ¬ m + N < N := by omega
      simp [tail, hge]
    rw [← hsplit, hsum_eq, htsum_eq]
    abel
  have htsum_tail : ∑' j : ℕ, ‖tail j‖ ^ 2 = ∑' m : ℕ, ‖v (m + N)‖ ^ 2 := by
    have h := htail_sum.sum_add_tsum_nat_add N
    have hz : ∑ j ∈ Finset.range N, ‖tail j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [tail, Finset.mem_range.mp hj]
    rw [hz, zero_add] at h
    rw [← h]
    refine tsum_congr fun m ↦ ?_
    have hge : ¬ m + N < N := by omega
    simp [tail, hge]
  rw [heq, ← htsum_tail]
  exact norm_hsOpOfBasisVecs_le e tail

omit [CompleteSpace U] in
/-- Strong progressivity of `hsOpOfBasisVecs` into `U →L[ℝ] H` (in the operator-norm topology)
when every column `v j` is strongly progressive on `[0, T]` and square-summable at every `(s, ω)`
on `[0, T]`. -/
theorem isStronglyProgressiveOn_hsOpOfBasisVecs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (e : HilbertBasis ℕ ℝ U) (v : ℕ → ℝ≥0 → Ω → H)
    (hv_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T (v j))
    (hv_sum : ∀ s ≤ T, ∀ ω, Summable (fun j : ℕ ↦ ‖v j s ω‖ ^ 2)) :
    IsStronglyProgressiveOn ℱ T (fun s ω ↦ hsOpOfBasisVecs e (fun j ↦ v j s ω)) := by
  intro t ht
  let G : ℕ → (Iic t × Ω) → (U →L[ℝ] H) := fun N q ↦
    ∑ j ∈ Finset.range N, (innerSL ℝ (e j)).smulRight (v j q.1.1 q.2)
  let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  refine stronglyMeasurable_of_tendsto (m := mP) (f := G) atTop (fun N ↦ ?_)
    (tendsto_pi_nhds.mpr fun q ↦ ?_)
  · rw [show G N = ∑ j ∈ Finset.range N,
        fun q : Iic t × Ω ↦ (innerSL ℝ (e j)).smulRight (v j q.1.1 q.2) by
      ext q x; simp [G]]
    refine Finset.stronglyMeasurable_sum (Finset.range N) fun j _ ↦ ?_
    have hcont : Continuous
        (fun x : H ↦ (ContinuousLinearMap.smulRightL ℝ U H (innerSL ℝ (e j))) x) :=
      (ContinuousLinearMap.smulRightL ℝ U H (innerSL ℝ (e j))).continuous
    exact hcont.comp_stronglyMeasurable (hv_prog j t ht)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum := hv_sum q.1.1 (q.1.2.trans ht) q.2
    have h0 : Tendsto (fun N : ℕ ↦ Real.sqrt (∑' m : ℕ, ‖v (m + N) q.1.1 q.2‖ ^ 2))
        atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_sum_nat_add fun j ↦ ‖v j q.1.1 q.2‖ ^ 2)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp h0) ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hlt
    rw [dist_eq_norm, norm_sub_rev]
    exact (norm_hsOpOfBasisVecs_sub_range_le e hsum N).trans_lt hlt

end BasisOp

/-! ### 2. Strongly Progressive Modification of $L^p$-Continuous Adapted Processes -/

section ProgressiveLpLimit

private lemma exists_uniform_eLpNorm_continuity {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    {X : ℝ → Ω → H} (hX_sm : ∀ t ∈ Icc (0 : ℝ) T, StronglyMeasurable (X t))
    (hX_lp : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ ‖X t ω‖ ^ p) P)
    (hX_cont : ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun u : ℝ ↦ ∫ ω, ‖X u ω - X t ω‖ ^ p ∂P) (𝓝[Icc 0 T] t) (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ Icc (0 : ℝ) T, ∀ v ∈ Icc (0 : ℝ) T, |u - v| < δ →
        eLpNorm (fun ω ↦ X u ω - X v ω) (ENNReal.ofReal p) P < ε := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have heLp_cont : ∀ t ∈ Icc (0 : ℝ) T, ∀ η : ℝ≥0∞, 0 < η →
      ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) T, |u - t| < δ →
        eLpNorm (fun ω ↦ X u ω - X t ω) (ENNReal.ofReal p) P < η := by
    intro t ht η hη
    have hlim : Tendsto (fun u : ℝ ↦
        ENNReal.ofReal (∫ ω, ‖X u ω - X t ω‖ ^ p ∂P) ^ (1 / p)) (𝓝[Icc 0 T] t) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ ENNReal.ofReal (∫ ω, ‖X u ω - X t ω‖ ^ p ∂P))
          (𝓝[Icc 0 T] t) (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp (hX_cont t ht)
      have hpow0 : Tendsto (fun a : ℝ≥0∞ ↦ a ^ (1 / p)) (𝓝 0) (𝓝 0) := by
        have ht0 := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0
        rwa [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] at ht0
      exact hpow0.comp h0
    have hev : ∀ᶠ u in 𝓝[Icc 0 T] t,
        ENNReal.ofReal (∫ ω, ‖X u ω - X t ω‖ ^ p ∂P) ^ (1 / p) < η :=
      hlim.eventually (gt_mem_nhds hη)
    have hev' : ∀ᶠ u in 𝓝 t, u ∈ Icc (0 : ℝ) T →
        ENNReal.ofReal (∫ ω, ‖X u ω - X t ω‖ ^ p ∂P) ^ (1 / p) < η :=
      eventually_nhdsWithin_iff.mp hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev'
    refine ⟨δ, hδ, fun u hu hut ↦ ?_⟩
    have hut' : dist u t < δ := by simpa [Real.dist_eq] using hut
    have hpow := hball hut' hu
    have heLp_eq : eLpNorm (fun ω ↦ X u ω - X t ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (∫ ω, ‖X u ω - X t ω‖ ^ p ∂P) ^ (1 / p) := by
      have hne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
      have hneT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
      change eLpNorm (X u - X t) (ENNReal.ofReal p) P ≤ _
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 hneT
        ((hX_sm u hu).sub (hX_sm t ht)).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp0.le)
      have hint : Integrable (fun ω ↦ ‖X u ω - X t ω‖ ^ p) P := by
        have ha : AEStronglyMeasurable (fun ω ↦ ‖X u ω - X t ω‖ ^ p) P :=
          (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
            ((hX_sm u hu).sub (hX_sm t ht)).norm.aestronglyMeasurable
        refine (((hX_lp u hu).add (hX_lp t ht)).const_mul ((2 : ℝ) ^ p)).mono' ha
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have htri : ‖X u ω - X t ω‖ ≤ 2 * max ‖X u ω‖ ‖X t ω‖ := by
          calc ‖X u ω - X t ω‖ ≤ ‖X u ω‖ + ‖X t ω‖ := norm_sub_le _ _
            _ ≤ max ‖X u ω‖ ‖X t ω‖ + max ‖X u ω‖ ‖X t ω‖ :=
                add_le_add (le_max_left _ _) (le_max_right _ _)
            _ = 2 * max ‖X u ω‖ ‖X t ω‖ := (two_mul _).symm
        calc ‖X u ω - X t ω‖ ^ p
            ≤ (2 * max ‖X u ω‖ ‖X t ω‖) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
          _ = (2 : ℝ) ^ p * (max ‖X u ω‖ ‖X t ω‖) ^ p :=
                Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (2 : ℝ) ^ p * (‖X u ω‖ ^ p + ‖X t ω‖ ^ p) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total ‖X u ω‖ ‖X t ω‖ with hle | hle
                · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (norm_nonneg (X u ω)) p]
                · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (norm_nonneg (X t ω)) p]
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_mono fun ω ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      simp [Pi.sub_apply]
    exact heLp_eq.trans_lt hpow
  intro ε hε
  obtain ⟨η, hη0, hη_lt⟩ : ∃ η : ℝ≥0∞, 0 < η ∧ η + η < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, zero_lt_one, by simp⟩
    · refine ⟨ε / 3, ENNReal.div_pos hε.ne' (by norm_num), ?_⟩
      have hdiv_top : ε / 3 ≠ ⊤ := ENNReal.div_ne_top hε_top (by norm_num)
      have hsum_top : ε / 3 + ε / 3 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hdiv_top, hdiv_top⟩
      rw [← ENNReal.toReal_lt_toReal hsum_top hε_top, ENNReal.toReal_add hdiv_top hdiv_top,
        ENNReal.toReal_div, ENNReal.toReal_ofNat]
      linarith [ENNReal.toReal_pos hε.ne' hε_top]
  have hcov : ∀ t ∈ Icc (0 : ℝ) T, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) T, |u - t| < δ →
      eLpNorm (fun ω ↦ X u ω - X t ω) (ENNReal.ofReal p) P < η :=
    fun t ht ↦ heLp_cont t ht η hη0
  choose! δ₀ hδ₀_pos hδ₀_bd using hcov
  have hcover : Icc (0 : ℝ) T ⊆ ⋃ t ∈ Icc (0 : ℝ) T, Metric.ball t (δ₀ t / 2) := fun t ht ↦
    Set.mem_iUnion₂.mpr ⟨t, ht, Metric.mem_ball_self (half_pos (hδ₀_pos t ht))⟩
  obtain ⟨Sset, hS_sub, hS_fin, hS_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun t _ ↦ Metric.isOpen_ball) hcover
  let S : Finset ℝ := hS_fin.toFinset
  have hS_sub' : ∀ t ∈ S, t ∈ Icc (0 : ℝ) T := fun t ht ↦ hS_sub (hS_fin.mem_toFinset.mp ht)
  have hS_cov' : Icc (0 : ℝ) T ⊆ ⋃ t ∈ S, Metric.ball t (δ₀ t / 2) := by
    intro u hu
    obtain ⟨t, htS, hball⟩ := Set.mem_iUnion₂.mp (hS_cov hu)
    exact Set.mem_iUnion₂.mpr ⟨t, hS_fin.mem_toFinset.mpr htS, hball⟩
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmp] at hS_cov'
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.mp (hS_cov' h0)
    exact Finset.notMem_empty t ht
  let δ := S.inf' hS_ne fun t ↦ δ₀ t / 2
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro t ht
    exact half_pos (hδ₀_pos t (hS_sub' t ht))
  refine ⟨δ, hδ_pos, fun u hu v hv huv ↦ ?_⟩
  obtain ⟨t, htS, hut_ball⟩ := Set.mem_iUnion₂.mp (hS_cov' hu)
  have ht_mem : t ∈ Icc (0 : ℝ) T := hS_sub' t htS
  have hδ_le : δ ≤ δ₀ t / 2 := Finset.inf'_le _ htS
  have hut : |u - t| < δ₀ t := by
    have h1 : |u - t| < δ₀ t / 2 := by simpa [Real.dist_eq] using hut_ball
    linarith [hδ₀_pos t ht_mem]
  have hvt : |v - t| < δ₀ t := by
    have h1 : |u - t| < δ₀ t / 2 := by simpa [Real.dist_eq] using hut_ball
    have h2 : |v - u| < δ := by rwa [abs_sub_comm]
    calc |v - t| ≤ |v - u| + |u - t| := by
            simpa [sub_add_sub_cancel] using abs_add_le (v - u) (u - t)
      _ < δ + δ₀ t / 2 := add_lt_add h2 h1
      _ ≤ δ₀ t := by linarith
  have htri : eLpNorm (fun ω ↦ X u ω - X v ω) (ENNReal.ofReal p) P ≤
      eLpNorm (fun ω ↦ X u ω - X t ω) (ENNReal.ofReal p) P +
        eLpNorm (fun ω ↦ X t ω - X v ω) (ENNReal.ofReal p) P := by
    have hrew : (fun ω ↦ X u ω - X v ω) =
        fun ω ↦ (X u ω - X t ω) + (X t ω - X v ω) := by
      funext ω; abel
    rw [hrew]
    exact eLpNorm_add_le hp_ge1
  have hsymm : eLpNorm (fun ω ↦ X t ω - X v ω) (ENNReal.ofReal p) P =
      eLpNorm (fun ω ↦ X v ω - X t ω) (ENNReal.ofReal p) P := by
    have hneg : (fun ω ↦ X t ω - X v ω) = -(fun ω ↦ X v ω - X t ω) := by
      funext ω; simp [neg_sub]
    rw [hneg, eLpNorm_neg]
  rw [hsymm] at htri
  exact htri.trans_lt ((ENNReal.add_lt_add (hδ₀_bd t ht_mem u hu hut)
    (hδ₀_bd t ht_mem v hv hvt)).trans hη_lt)

/-- **Jointly progressive modification of an $L^p$-continuous adapted process**:
given `X : ℝ → Ω → H` adapted (`X t` `ℱ t.toNNReal`-strongly measurable), vanishing at `0`, and
continuous from `[0, T]` into `L^p(P; H)` (`1 ≤ p`, `P` a probability measure), there exists a
strongly progressive process `Z : ℝ≥0 → Ω → H` on `[0, T.toNNReal]` with `Z 0 = 0`,
`Z t.toNNReal =ᵐ[P] X t` for every `t ∈ [0, T]`, pathwise measurability on `(0, T)` for every `ω`,
almost-sure `L^p((0, T))` integrability, and joint `L^p((0, T) × Ω)` integrability. -/
theorem exists_isStronglyProgressiveOn_ae_eq_of_continuous_Lp
    {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p) {X : ℝ → Ω → H}
    (hX_adapt : ∀ t ∈ Icc (0 : ℝ) T, StronglyMeasurable[ℱ t.toNNReal] (X t))
    (hX_zero : ∀ ω, X 0 ω = 0)
    (hX_lp : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ ‖X t ω‖ ^ p) P)
    (hX_cont : ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun u : ℝ ↦ ∫ ω, ‖X u ω - X t ω‖ ^ p ∂P) (𝓝[Icc 0 T] t) (𝓝 0)) :
    ∃ Z : ℝ≥0 → Ω → H,
      IsStronglyProgressiveOn ℱ T.toNNReal Z ∧ (∀ ω, Z 0 ω = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, Z t.toNNReal =ᵐ[P] X t) ∧
      (∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω) (volume.restrict (Ioo 0 T))) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume) ∧
      Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p) ((volume.restrict (Ioo 0 T)).prod P)
        := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hX_sm : ∀ t ∈ Icc (0 : ℝ) T, StronglyMeasurable (X t) := fun t ht ↦
    (hX_adapt t ht).mono (ℱ.le t.toNNReal)
  have hunif := exists_uniform_eLpNorm_continuity hT hp hX_sm hX_lp hX_cont
  have hseq_step : ∀ k : ℕ, ∃ n : ℕ,
      ∀ s ∈ Icc (0 : ℝ) T,
        eLpNorm (fun ω ↦ X (((Nat.floor ((s / T) * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ)) * T) ω -
          X s ω) (ENNReal.ofReal p) P < ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    have hε : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨δ, hδ, hbd⟩ := hunif _ hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hT) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := hs.1
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    let d : ℝ := ((Nat.floor ((s / T) * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ)) * T
    have hd_lo : 0 ≤ d := by positivity
    have hd_le_s : d ≤ s := by
      dsimp [d]
      rw [div_mul_eq_mul_div, div_le_iff₀ h2pos]
      have hfl := Nat.floor_le (by positivity : 0 ≤ (s / T) * (2 ^ n : ℝ))
      calc (Nat.floor ((s / T) * (2 ^ n : ℝ)) : ℝ) * T
          ≤ ((s / T) * (2 ^ n : ℝ)) * T := mul_le_mul_of_nonneg_right hfl hT.le
        _ = s * (2 ^ n : ℝ) := by field_simp [hT.ne']
    have hd_mem : d ∈ Icc (0 : ℝ) T := ⟨hd_lo, hd_le_s.trans hs.2⟩
    have hs_sub_lt : s - d < T / (2 ^ n : ℝ) := by
      dsimp [d]
      have hfl := Nat.lt_floor_add_one ((s / T) * (2 ^ n : ℝ))
      have hm : s * (2 ^ n : ℝ) < ((Nat.floor ((s / T) * (2 ^ n : ℝ)) : ℝ) + 1) * T := by
        have hm0 := mul_lt_mul_of_pos_right hfl hT
        calc s * (2 ^ n : ℝ) = ((s / T) * (2 ^ n : ℝ)) * T := by field_simp [hT.ne']
          _ < _ := hm0
      have hdiv := (div_lt_div_iff_of_pos_right h2pos).mpr hm
      rw [mul_div_cancel_right₀ _ h2pos.ne', add_mul, one_mul, add_div] at hdiv
      have heq_d : (Nat.floor ((s / T) * (2 ^ n : ℝ)) : ℝ) * T / (2 ^ n : ℝ) =
          (Nat.floor ((s / T) * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ) * T := by ring
      linarith
    have hT2_lt : T / (2 ^ n : ℝ) < δ := by
      have hlt : (2 ^ n : ℝ)⁻¹ < δ / T := by simpa [one_div] using hn
      rw [div_eq_mul_inv]; linarith [(lt_div_iff₀ hT).mp hlt]
    have hdist : |d - s| < δ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hd_le_s)]
      exact hs_sub_lt.trans hT2_lt
    exact hbd d hd_mem s hs hdist
  choose nSeq hnSeq using hseq_step
  let gridVal : ℕ → ℝ → ℝ := fun k s ↦
    ((Nat.floor ((s / T) * (2 ^ (nSeq k) : ℝ)) : ℝ) / (2 ^ (nSeq k) : ℝ)) * T
  let Zk : ℕ → ℝ≥0 → Ω → H := fun k s ω ↦
    if (s : ℝ) ≤ T then X (gridVal k s) ω else 0
  have hgridVal_mem (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : gridVal k s ∈ Icc (0 : ℝ) T := by
    have hs0 : 0 ≤ s := hs.1
    have h2pos : (0 : ℝ) < (2 ^ (nSeq k) : ℝ) := by positivity
    refine ⟨by positivity, ?_⟩
    dsimp [gridVal]
    rw [div_mul_eq_mul_div, div_le_iff₀ h2pos]
    have hfl := Nat.floor_le (by positivity : 0 ≤ (s / T) * (2 ^ (nSeq k) : ℝ))
    calc (Nat.floor ((s / T) * (2 ^ (nSeq k) : ℝ)) : ℝ) * T
        ≤ ((s / T) * (2 ^ (nSeq k) : ℝ)) * T := mul_le_mul_of_nonneg_right hfl hT.le
      _ = s * (2 ^ (nSeq k) : ℝ) := by field_simp [hT.ne']
      _ ≤ T * (2 ^ (nSeq k) : ℝ) := mul_le_mul_of_nonneg_right hs.2 h2pos.le
  have hgridVal_le (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : gridVal k s ≤ s := by
    have h2pos : (0 : ℝ) < (2 ^ (nSeq k) : ℝ) := by positivity
    dsimp [gridVal]
    rw [div_mul_eq_mul_div, div_le_iff₀ h2pos]
    have hfl := Nat.floor_le (by positivity : 0 ≤ (s / T) * (2 ^ (nSeq k) : ℝ))
    calc (Nat.floor ((s / T) * (2 ^ (nSeq k) : ℝ)) : ℝ) * T
        ≤ ((s / T) * (2 ^ (nSeq k) : ℝ)) * T := mul_le_mul_of_nonneg_right hfl hT.le
      _ = s * (2 ^ (nSeq k) : ℝ) := by field_simp [hT.ne']
  have hZk_prog (k : ℕ) : IsStronglyProgressiveOn ℱ T.toNNReal (Zk k) := fun u hu ↦ by
    have hu_coe : (u : ℝ) ≤ T := by
      have := NNReal.coe_le_coe.mpr hu
      rwa [Real.coe_toNNReal T hT.le] at this
    let N : ℕ := 2 ^ (nSeq k)
    let pts : ℕ → ℝ := fun j ↦ ((j : ℝ) / (N : ℝ)) * T
    let Fk : Finset ℕ := Finset.Iic N
    have hZk_eq : (fun q : Iic u × Ω ↦ Zk k q.1.1 q.2) =
        fun q : Iic u × Ω ↦ ∑ j ∈ Fk,
          if (q.1.1 : ℝ) ≤ T ∧ Nat.floor (((q.1.1 : ℝ) / T) * (N : ℝ)) = j then
            X (min (pts j) u) q.2 else 0 := by
      funext ⟨s, ω⟩
      have hsT : (s.1 : ℝ) ≤ T := (NNReal.coe_le_coe.mpr s.2).trans hu_coe
      have hfl_le : Nat.floor (((s.1 : ℝ) / T) * (N : ℝ)) ≤ N :=
        Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) ((div_le_one hT).mpr hsT))
      rw [Finset.sum_eq_single (Nat.floor (((s.1 : ℝ) / T) * (N : ℝ)))]
      · simp only [Zk, hsT, ↓reduceIte, gridVal]
        have hmin : min (pts (Nat.floor (((s.1 : ℝ) / T) * (N : ℝ)))) (u : ℝ) =
            gridVal k (s.1 : ℝ) := by
          dsimp [pts, N, gridVal]
          push_cast
          exact min_eq_left
            ((hgridVal_le k s.1.coe_nonneg).trans (NNReal.coe_le_coe.mpr s.2))
        dsimp [pts, N] at hmin
        rw [hmin]
        simp [gridVal]
      · intro j _ hj
        simp [hsT, hj.symm]
      · intro hnot
        exact absurd (Finset.mem_Iic.mpr hfl_le) hnot
    rw [hZk_eq]
    rw [show (fun q : Iic u × Ω ↦ ∑ j ∈ Fk,
          if (q.1.1 : ℝ) ≤ T ∧ Nat.floor (((q.1.1 : ℝ) / T) * (N : ℝ)) = j then
            X (min (pts j) u) q.2 else 0) =
        ∑ j ∈ Fk, fun q : Iic u × Ω ↦
          if (q.1.1 : ℝ) ≤ T ∧ Nat.floor (((q.1.1 : ℝ) / T) * (N : ℝ)) = j then
            X (min (pts j) u) q.2 else 0 by ext q; simp]
    refine Finset.stronglyMeasurable_sum Fk fun j _ ↦ ?_
    let S : Set (Iic u × Ω) :=
      {q : Iic u × Ω | (q.1.1 : ℝ) ≤ T ∧ Nat.floor (((q.1.1 : ℝ) / T) * (N : ℝ)) = j}
    have hS_meas : @MeasurableSet (Iic u × Ω) (Subtype.instMeasurableSpace.prod (ℱ u)) S := by
      have hT_meas : @MeasurableSet (Iic u) inferInstance {s : Iic u | (s.1 : ℝ) ≤ T} :=
        (measurableSet_Iic.preimage (NNReal.continuous_coe.comp continuous_subtype_val).measurable)
      have hfl_meas : @Measurable (Iic u) ℕ inferInstance _
          (fun s : Iic u ↦ Nat.floor (((s.1 : ℝ) / T) * (N : ℝ))) :=
        Nat.measurable_floor.comp
          (((NNReal.continuous_coe.comp continuous_subtype_val).measurable.div_const T).mul_const _)
      have heq_S : S = ({s : Iic u | (s.1 : ℝ) ≤ T} ∩
          {s : Iic u | Nat.floor (((s.1 : ℝ) / T) * (N : ℝ)) = j}) ×ˢ Set.univ := by
        ext ⟨s, ω⟩; simp [S]
      rw [heq_S]
      exact (hT_meas.inter (hfl_meas (measurableSet_singleton j))).prod MeasurableSet.univ
    have hX_min_sm : StronglyMeasurable[ℱ u] (X (min (pts j) u)) := by
      have hmem : min (pts j) (u : ℝ) ∈ Icc (0 : ℝ) T :=
        ⟨le_min (by positivity) u.coe_nonneg, (min_le_right _ _).trans hu_coe⟩
      have hle_u : (min (pts j) (u : ℝ)).toNNReal ≤ u :=
        Real.toNNReal_le_iff_le_coe.mpr (min_le_right _ _)
      exact (hX_adapt _ hmem).mono (ℱ.mono hle_u)
    have hrew_ind : (fun q : Iic u × Ω ↦
          if (q.1.1 : ℝ) ≤ T ∧ Nat.floor (((q.1.1 : ℝ) / T) * (N : ℝ)) = j then
            X (min (pts j) u) q.2 else 0) =
        S.indicator (fun q : Iic u × Ω ↦ X (min (pts j) u) q.2) := by
      funext q
      by_cases hq : (q.1.1 : ℝ) ≤ T ∧ Nat.floor (((q.1.1 : ℝ) / T) * (N : ℝ)) = j
      · have hqS : q ∈ S := hq
        simp [hq, hqS]
      · have hqS : q ∉ S := hq
        simp [hq, hqS]
    rw [hrew_ind]
    exact (hX_min_sm.comp_measurable (@measurable_snd (Iic u) Ω _ (ℱ u))).indicator hS_meas
  let Z : ℝ≥0 → Ω → H := fun s ω ↦
    if CauchySeq (fun k ↦ Zk k s ω) then limUnder atTop (fun k ↦ Zk k s ω) else 0
  have hZ_prog : IsStronglyProgressiveOn ℱ T.toNNReal Z := by
    intro u hu
    let mP : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
    let C : Set (Iic u × Ω) := {q : Iic u × Ω | CauchySeq (fun k ↦ Zk k q.1.1 q.2)}
    have hC_meas : @MeasurableSet (Iic u × Ω) mP C := by
      have heq : C = ⋂ m : ℕ, ⋃ K : ℕ, ⋂ (j ≥ K) (l ≥ K),
          {q : Iic u × Ω | ‖Zk j q.1.1 q.2 - Zk l q.1.1 q.2‖ < 1 / ((m : ℝ) + 1)} := by
        ext q
        simp only [C, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.cauchySeq_iff]
        constructor
        · intro hc m
          obtain ⟨K, hK⟩ := hc (1 / ((m : ℝ) + 1)) (by positivity)
          exact ⟨K, fun j hj l hl ↦ by simpa [dist_eq_norm] using hK j hj l hl⟩
        · intro h ε hε
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
          obtain ⟨K, hK⟩ := h m
          exact ⟨K, fun j hj l hl ↦ by
            simpa [dist_eq_norm] using (hK j hj l hl).trans hm⟩
      rw [heq]
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun K ↦
        MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦ ?_
      have hdiff_sm := (hZk_prog j u hu).sub (hZk_prog l u hu)
      exact hdiff_sm.norm.measurable measurableSet_Iio
    refine stronglyMeasurable_of_tendsto (m := mP) atTop
      (f := fun k q ↦ C.indicator (fun q' ↦ Zk k q'.1.1 q'.2) q)
      (fun k ↦ (hZk_prog k u hu).indicator hC_meas) (tendsto_pi_nhds.mpr fun q ↦ ?_)
    by_cases hq : CauchySeq (fun k ↦ Zk k q.1.1 q.2)
    · have hqC : q ∈ C := hq
      simp only [C, Set.indicator_of_mem hqC, Z, hq, ↓reduceIte]
      exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hq)
    · have hqC : q ∉ C := hq
      simp only [C, Set.indicator_of_notMem hqC, Z, hq, ↓reduceIte]
      exact tendsto_const_nhds
  have hZ_zero : ∀ ω, Z 0 ω = 0 := fun ω ↦ by
    have h0 : ∀ k, Zk k 0 ω = 0 := fun k ↦ by
      simp [Zk, hT.le, gridVal, hX_zero]
    have hc : CauchySeq (fun k ↦ Zk k 0 ω) := by
      simp_rw [h0]; exact cauchySeq_const 0
    have hlim : Tendsto (fun k ↦ Zk k 0 ω) atTop (𝓝 (0 : H)) := by
      simp_rw [h0]; exact tendsto_const_nhds
    simp only [Z, hc, ↓reduceIte]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)) hlim
  have hZ_ae : ∀ t ∈ Icc (0 : ℝ) T, Z t.toNNReal =ᵐ[P] X t := fun t ht ↦ by
    have hT_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hZk_eq (k : ℕ) (ω : Ω) : Zk k t.toNNReal ω = X (gridVal k t) ω := by
      simp [Zk, hT_coe, ht.2]
    have hbd_k (k : ℕ) : eLpNorm (fun ω ↦ Zk k t.toNNReal ω - X t ω) (ENNReal.ofReal p) P <
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
      simpa only [hZk_eq k] using hnSeq k t ht
    have hmeas_diff (k : ℕ) :
        AEStronglyMeasurable (fun ω ↦ Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω) P :=
      ((hX_sm _ (hgridVal_mem (k + 1) ht)).sub
        (hX_sm _ (hgridVal_mem k ht))).aestronglyMeasurable.congr
          (Eventually.of_forall fun ω ↦ by simp [hZk_eq])
    have hdiff_k (k : ℕ) : eLpNorm (fun ω ↦ Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω) 1 P ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      have hmono := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_ge1 (hmeas_diff k)
      simp only [measure_univ, ENNReal.one_rpow, mul_one] at hmono
      have h1 : eLpNorm (fun ω ↦ Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω)
          (ENNReal.ofReal p) P ≤
          eLpNorm (fun ω ↦ Zk (k + 1) t.toNNReal ω - X t ω) (ENNReal.ofReal p) P +
            eLpNorm (fun ω ↦ X t ω - Zk k t.toNNReal ω) (ENNReal.ofReal p) P := by
        have hrew : (fun ω ↦ Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω) =
            fun ω ↦ (Zk (k + 1) t.toNNReal ω - X t ω) + (X t ω - Zk k t.toNNReal ω) := by
          funext ω; abel
        rw [hrew]
        exact eLpNorm_add_le hp_ge1
      have hsymm : eLpNorm (fun ω ↦ X t ω - Zk k t.toNNReal ω) (ENNReal.ofReal p) P =
          eLpNorm (fun ω ↦ Zk k t.toNNReal ω - X t ω) (ENNReal.ofReal p) P := by
        have hneg : (fun ω ↦ X t ω - Zk k t.toNNReal ω) =
            -(fun ω ↦ Zk k t.toNNReal ω - X t ω) := by
          funext ω; simp [neg_sub]
        rw [hneg, eLpNorm_neg]
      rw [hsymm] at h1
      have hsum_le : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1 + 1)) +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow1 : (1 / 2 : ℝ) ^ (k + 1 + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [show (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k by
          rw [pow_succ]; ring]
      exact hmono.trans (h1.trans ((add_le_add (hbd_k (k + 1)).le (hbd_k k).le).trans hsum_le))
    have hmeas_step (k : ℕ) :
        AEMeasurable (fun ω ↦ ‖Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω‖ₑ) P :=
      (hmeas_diff k).eNorm
    have hsum_lint :
        (∫⁻ ω, ∑' k : ℕ, ‖Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω‖ₑ ∂P) < ⊤ := by
      rw [lintegral_tsum hmeas_step]
      have hle_sum : (∑' k : ℕ, ∫⁻ ω, ‖Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω‖ₑ ∂P) ≤
          ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
        refine tsum_le_tsum fun k ↦ ?_
        have h := hdiff_k k
        rwa [eLpNorm_one_eq_lintegral_eNorm (hmeas_diff k)] at h
      refine hle_sum.trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by positivity) (by norm_num))]
      exact ENNReal.ofReal_lt_top
    have hae_cau : ∀ᵐ ω ∂P, CauchySeq (fun k ↦ Zk k t.toNNReal ω) := by
      have htsum_ae :
          AEMeasurable (fun ω ↦ ∑' k : ℕ, ‖Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω‖ₑ) P := by
        have heq : (fun ω ↦ ∑' k : ℕ, ‖Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω‖ₑ) =
            fun ω ↦ ⨆ s : Finset ℕ, ∑ k ∈ s, ‖Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω‖ₑ := by
          funext ω; exact tsum_eq_iSup_sum
        rw [heq]
        exact AEMeasurable.iSup fun s ↦ Finset.aemeasurable_fun_sum s fun k _ ↦ hmeas_step k
      filter_upwards [ae_lt_top' htsum_ae hsum_lint.ne] with ω hω
      have hsumm : Summable fun k : ℕ ↦ ‖Zk (k + 1) t.toNNReal ω - Zk k t.toNNReal ω‖ := by
        have h := ENNReal.summable_toReal hω.ne
        refine h.congr fun k ↦ ?_
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
      refine cauchySeq_of_summable_dist (hsumm.congr fun k ↦ ?_)
      rw [dist_eq_norm, norm_sub_rev]
    have hL1_lim : Tendsto (fun k ↦ ∫⁻ ω, ‖Zk k t.toNNReal ω - X t ω‖ₑ ∂P) atTop (𝓝 0) := by
      have hlim0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (by norm_num : (1 / 2 : ℝ) < 1)).comp
            (tendsto_add_atTop_nat 1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
        (fun _ ↦ bot_le) (fun k ↦ ?_)
      have hmeas_k : AEStronglyMeasurable (fun ω ↦ Zk k t.toNNReal ω - X t ω) P :=
        ((hX_sm _ (hgridVal_mem k ht)).sub (hX_sm t ht)).aestronglyMeasurable.congr
          (Eventually.of_forall fun ω ↦ by simp [hZk_eq])
      have h1 := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_ge1 hmeas_k
      simp only [measure_univ, ENNReal.one_rpow, mul_one] at h1
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas_k] at h1
      exact h1.trans (hbd_k k).le
    have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Zk k t.toNNReal ω) atTop (𝓝 (Z t.toNNReal ω)) :=
      hae_cau.mono fun ω hω ↦ by
        simp only [Z, hω, ↓reduceIte]
        exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hω)
    have hfat : ∫⁻ ω, ‖Z t.toNNReal ω - X t ω‖ₑ ∂P = 0 := by
      have hmeas_n (k : ℕ) : AEStronglyMeasurable (fun ω ↦ Zk k t.toNNReal ω - X t ω) P :=
        ((hX_sm _ (hgridVal_mem k ht)).sub (hX_sm t ht)).aestronglyMeasurable.congr
          (Eventually.of_forall fun ω ↦ by simp [hZk_eq])
      have hlim_norm : ∀ᵐ ω ∂P,
          Tendsto (fun k ↦ ‖Zk k t.toNNReal ω - X t ω‖ₑ) atTop (𝓝 ‖Z t.toNNReal ω - X t ω‖ₑ) :=
        hae_lim.mono fun ω hω ↦
          (ENNReal.continuous_coe.tendsto _).comp ((hω.sub_const _).nnNorm)
      have hle_liminf : ∫⁻ ω, ‖Z t.toNNReal ω - X t ω‖ₑ ∂P ≤
          liminf (fun k ↦ ∫⁻ ω, ‖Zk k t.toNNReal ω - X t ω‖ₑ ∂P) atTop := by
        have heq_li : (fun ω ↦ ‖Z t.toNNReal ω - X t ω‖ₑ) =ᵐ[P]
            fun ω ↦ liminf (fun k ↦ ‖Zk k t.toNNReal ω - X t ω‖ₑ) atTop :=
          hlim_norm.mono fun ω hω ↦ hω.liminf_eq.symm
        rw [lintegral_congr_ae heq_li]
        exact lintegral_liminf_le' fun k ↦ (hmeas_n k).eNorm
      rw [hL1_lim.liminf_eq] at hle_liminf
      exact le_antisymm hle_liminf bot_le
    have htT : t.toNNReal ≤ T.toNNReal :=
      Real.toNNReal_le_iff_le_coe.mpr (by rw [Real.coe_toNNReal T hT.le]; exact ht.2)
    have hZ_sm : AEStronglyMeasurable (fun ω ↦ Z t.toNNReal ω - X t ω) P :=
      ((hZ_prog.stronglyAdapted htT).mono (ℱ.le _)).sub (hX_sm t ht) |>.aestronglyMeasurable
    have h0 := (lintegral_eq_zero_iff' hZ_sm.eNorm).mp hfat
    exact h0.mono fun ω hω ↦ sub_eq_zero.mp (eNorm_eq_zero.mp hω)
  have hZ_s_meas (ω : Ω) :
      AEStronglyMeasurable (fun s : ℝ ↦ Z s.toNNReal ω) (volume.restrict (Ioo 0 T)) := by
    let φ : ℝ → Iic T.toNNReal × Ω := fun s ↦ (⟨min s.toNNReal T.toNNReal, min_le_right _ _⟩, ω)
    have hφ : @Measurable ℝ (Iic T.toNNReal × Ω) inferInstance
        (Subtype.instMeasurableSpace.prod (ℱ T.toNNReal)) φ :=
      ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
        measurable_const
    have hsm : StronglyMeasurable (fun s : ℝ ↦ Z (min s.toNNReal T.toNNReal) ω) :=
      (hZ_prog T.toNNReal le_rfl).comp_measurable hφ
    refine hsm.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    dsimp only
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr
      (by rw [Real.coe_toNNReal T hT.le]; exact hs.2.le))]
  have hZ_prod_sm :
      AEStronglyMeasurable (fun q : ℝ × Ω ↦ Z q.1.toNNReal q.2)
        ((volume.restrict (Ioo 0 T)).prod P) := by
    have hsm := hZ_prog.stronglyMeasurable_indicator_Icc
    refine hsm.aestronglyMeasurable.congr ?_
    have hae_q : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 T)).prod P), q.1 ∈ Ioo 0 T :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)
    refine hae_q.mono fun q hq ↦ ?_
    dsimp only
    rw [Real.coe_toNNReal T hT.le]
    exact Set.indicator_of_mem (Ioo_subset_Icc_self hq) (fun s ↦ Z s.toNNReal q.2)
  have hZ_prod_pow_sm :
      AEStronglyMeasurable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) :=
    (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hZ_prod_sm.norm
  have hB : ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ s ∈ Icc (0 : ℝ) T,
      ∫⁻ ω, ‖X s ω‖ₑ ^ p ∂P ≤ B := by
    obtain ⟨δ, hδ, hbd⟩ := hunif 1 zero_lt_one
    let K : ℕ := Nat.floor (T / δ) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hT_lt : T < δ * (K : ℝ) := by
      have hfl : T / δ < (K : ℝ) := by
        dsimp [K]; push_cast; exact Nat.lt_floor_add_one (T / δ)
      linarith [(div_lt_iff₀ hδ).mp hfl]
    have hstep_bd : ∀ s ∈ Icc (0 : ℝ) T,
        eLpNorm (X s) (ENNReal.ofReal p) P ≤ (K : ℝ≥0∞) := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      let pts : ℕ → ℝ := fun j ↦ ((j : ℝ) / (K : ℝ)) * s
      have hpts_mem (j : ℕ) (hj : j ≤ K) : pts j ∈ Icc (0 : ℝ) T := by
        refine ⟨by positivity, ?_⟩
        have h1 : (j : ℝ) / (K : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast hK_pos)).mpr (by exact_mod_cast hj)
        exact (mul_le_of_le_one_left hs0 h1).trans hs.2
      have hpts_step (j : ℕ) (hj : j < K) : |pts (j + 1) - pts j| < δ := by
        have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
        have hrew : pts (j + 1) - pts j = s / (K : ℝ) := by
          dsimp [pts]; push_cast; field_simp [hK0]; ring
        rw [hrew, abs_of_nonneg (div_nonneg hs0 (by positivity))]
        exact (div_lt_iff₀ (by exact_mod_cast hK_pos)).mpr (hs.2.trans_lt hT_lt)
      have hind (j : ℕ) (hj : j ≤ K) :
          eLpNorm (X (pts j)) (ENNReal.ofReal p) P ≤ (j : ℝ≥0∞) := by
        induction j with
        | zero =>
          have hz : X (pts 0) = 0 := funext fun ω ↦ by simp [pts, hX_zero ω]
          rw [hz, eLpNorm_zero]; exact bot_le
        | succ m ih =>
          have hmK : m < K := hj
          have htri : eLpNorm (X (pts (m + 1))) (ENNReal.ofReal p) P ≤
              eLpNorm (fun ω ↦ X (pts (m + 1)) ω - X (pts m) ω) (ENNReal.ofReal p) P +
                eLpNorm (X (pts m)) (ENNReal.ofReal p) P := by
            have hrew : X (pts (m + 1)) =
                fun ω ↦ (X (pts (m + 1)) ω - X (pts m) ω) + X (pts m) ω := by
              funext ω; abel
            conv_lhs => rw [hrew]
            exact eLpNorm_add_le hp_ge1
          have hstep := hbd (pts (m + 1)) (hpts_mem (m + 1) hj)
            (pts m) (hpts_mem m hmK.le) (hpts_step m hmK)
          exact (htri.trans (add_le_add hstep.le (ih hmK.le))).trans_eq (by push_cast; ring)
      have hs_eq : pts K = s := by
        have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
        dsimp [pts]; field_simp [hK0]
      simpa only [hs_eq] using hind K le_rfl
    refine ⟨(K : ℝ≥0∞) ^ p, ENNReal.rpow_lt_top_of_nonneg hp0.le (by simp), fun s hs ↦ ?_⟩
    have h1 := ENNReal.rpow_le_rpow (hstep_bd s hs) hp0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (hX_sm s hs).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one] at h1
    exact h1
  obtain ⟨B, hB_top, hB_le⟩ := hB
  have hZ_prod_int :
      Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) := by
    refine ⟨hZ_prod_pow_sm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun q : ℝ × Ω ↦ ‖‖Z q.1.toNNReal q.2‖ ^ p‖ₑ) =
        fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ₑ ^ p := by
      funext q
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [heq, lintegral_prod _ (hZ_prod_sm.eNorm.pow_const p)]
    have hinner : ∀ s ∈ Ioo (0 : ℝ) T,
        (∫⁻ ω, ‖Z s.toNNReal ω‖ₑ ^ p ∂P) ≤ B := fun s hs ↦ by
      have hae_s : (fun ω ↦ ‖Z s.toNNReal ω‖ₑ ^ p) =ᵐ[P] fun ω ↦ ‖X s ω‖ₑ ^ p :=
        (hZ_ae s (Ioo_subset_Icc_self hs)).mono fun ω hω ↦ by simp [hω]
      rw [lintegral_congr_ae hae_s]
      exact hB_le s (Ioo_subset_Icc_self hs)
    calc ∫⁻ s in Ioo 0 T, ∫⁻ ω, ‖Z s.toNNReal ω‖ₑ ^ p ∂P
        ≤ ∫⁻ _ in Ioo 0 T, B := setLIntegral_mono' measurableSet_Ioo fun s hs ↦ hinner s hs
      _ = B * volume (Ioo (0 : ℝ) T) := by simp
      _ < ⊤ := ENNReal.mul_lt_top hB_top measure_Ioo_lt_top
  have hZ_ae_int :
      ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖Z s.toNNReal ω‖ ^ p) (Ioo 0 T) volume := by
    have hswap : Integrable (fun q : Ω × ℝ ↦ ‖Z q.2.toNNReal q.1‖ ^ p)
        (P.prod (volume.restrict (Ioo 0 T))) := by
      have heq_f : (fun q : Ω × ℝ ↦ ‖Z q.2.toNNReal q.1‖ ^ p) =
          (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p) ∘ Prod.swap := rfl
      rw [heq_f]
      rw [← Measure.prod_swap (μ := P) (ν := volume.restrict (Ioo 0 T))] at hZ_prod_int
      exact hZ_prod_int.comp_measurable measurable_swap
    exact (integrable_prod_iff hswap.aestronglyMeasurable).mp hswap |>.1
  exact ⟨Z, hZ_prog, hZ_zero, hZ_ae, hZ_s_meas, hZ_ae_int, hZ_prod_int⟩

/-- Non-degenerate `ℓ²(ℕ, ℝ)` witness for `hsOpOfBasisVecs`: the Hilbert–Schmidt diagonal
multiplier `e k ↦ (1 / (k + 1)) • e k` has `T (e 0) = e 0 ≠ 0` and strictly positive squared
Hilbert–Schmidt norm `∑' k, ((1 : ℝ) / (k + 1)) ^ 2`. -/
private theorem witness_hsOpOfBasisVecs :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let e : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
    let v : ℕ → H := fun k ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • e k
    Summable (fun k : ℕ ↦ ‖v k‖ ^ 2) ∧
      (hsOpOfBasisVecs e v).IsHilbertSchmidt ∧
      hsOpOfBasisVecs e v (e 0) = e 0 ∧
      0 < (hsOpOfBasisVecs e v).hilbertSchmidtNorm ^ 2 := by
  intro H e v
  have hv_norm (k : ℕ) : ‖v k‖ ^ 2 = ((k : ℝ) + 1) ^ (-2 : ℝ) := by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), e.orthonormal.1 k, mul_one,
      Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div, inv_pow]
  have hv_sum : Summable (fun k : ℕ ↦ ‖v k‖ ^ 2) := by
    simp_rw [hv_norm]
    have hp : Summable fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
      (summable_nat_add_iff 1).mpr hp
    refine hshift.congr fun k ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
  have hpos : 0 < ∑' k : ℕ, ‖v k‖ ^ 2 :=
    hv_sum.tsum_pos (fun k ↦ sq_nonneg _) 0 (by simp [hv_norm])
  refine ⟨hv_sum, isHilbertSchmidt_hsOpOfBasisVecs e v, ?_, ?_⟩
  · simpa [v] using hsOpOfBasisVecs_apply_basis e hv_sum 0
  · rwa [hilbertSchmidtNorm_sq_hsOpOfBasisVecs e hv_sum]

end ProgressiveLpLimit

end PaperLib.ProbabilityTheory
