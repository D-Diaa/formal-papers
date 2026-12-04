module

public import PaperLib.Analysis.BanachLocalTheory.MaureyPisier
public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence

import Mathlib.Analysis.PSeries

/-!
# Unconditional Basis Summability Index and Cotype Domination

This module develops the summability index `μ_b ∈ [0, ∞]` of an unconditional Schauder basis `b`,
proves that the Rademacher cotype index dominates `μ_b` whenever the basis vectors are uniformly
bounded away from zero in norm (in particular for every semi-normalized unconditional basis),
evaluates `μ` on the canonical unit coordinate basis of `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`), and constructs
a dyadically rescaled unconditional basis of `ℓ^2(ℕ, 𝕜)` refuting the bound without a positive
lower norm bound.

## Main declarations

- `UnconditionalSchauderBasis.summabilityIndex`, `UnconditionalSchauderBasis.summabilityIndex_def`,
  `UnconditionalSchauderBasis.hasSum_smul_basis_iff_coord`,
  `UnconditionalSchauderBasis.summabilityIndex_eq_sInf_hasSum`,
  `UnconditionalSchauderBasis.summabilityIndex_le_of_forall_summable`,
  `UnconditionalSchauderBasis.summable_norm_coord_rpow_of_summabilityIndex_lt`,
  `UnconditionalSchauderBasis.summable_norm_coord_rpow_iff_memℓp`,
  `UnconditionalSchauderBasis.summabilityIndex_reindex`,
  `UnconditionalSchauderBasis.summabilityIndex_eq_of_isEquivalent`: the basis summability index,
  its core characterization and order API, and invariance under reindexing and equivalence.
- `UnconditionalSchauderBasis.tsum_norm_coord_rpow_le_of_hasCotype`,
  `UnconditionalSchauderBasis.summable_norm_coord_rpow_of_hasCotype`,
  `UnconditionalSchauderBasis.summabilityIndex_le_cotypeIndex_of_forall_le_norm`,
  `UnconditionalSchauderBasis.summabilityIndex_le_cotypeIndex`: cotype domination of basis
  coordinate summability under a uniform positive lower bound on `‖b i‖`.
- `UnconditionalSchauderBasis.summabilityIndex_lp`: exact evaluation `μ = p` on the canonical
  unconditional basis of `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`).
- `lp.dyadicScaledUnconditionalBasis`, `lp.dyadicScaledUnconditionalBasis_apply`,
  `lp.dyadicScaledUnconditionalBasis_coord_apply`, `lp.norm_dyadicScaledUnconditionalBasis`,
  `lp.not_isSeminormalized_dyadicScaledUnconditionalBasis`,
  `lp.summabilityIndex_dyadicScaledUnconditionalBasis_eq_top`,
  `lp.cotypeIndex_lt_summabilityIndex_dyadicScaledUnconditionalBasis`: sharpness counterexample on
  `ℓ^2(ℕ, 𝕜)` showing that removing the uniform positive lower bound on `‖b i‖` breaks
  `b.summabilityIndex ≤ TauCeti.cotypeIndex X`.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped BigOperators ENNReal NNReal lp

/-! ### Part 1: Summability index of an unconditional Schauder basis -/

namespace UnconditionalSchauderBasis

section SummabilityIndex

variable {ι 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The **summability index** of an unconditional Schauder basis `b`: the infimum of all finite
positive exponents `t ∈ (0, ∞)` for which every vector `x : X` has `t`-power summable coordinate
norms `∑' i, ‖b.coord i x‖ ^ t.toReal`. -/
def summabilityIndex (b : UnconditionalSchauderBasis ι 𝕜 X) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | 0 < t ∧ t ≠ ∞ ∧ ∀ x : X, Summable (fun i : ι ↦ ‖b.coord i x‖ ^ t.toReal)}

/-- Defining infimum formula for `UnconditionalSchauderBasis.summabilityIndex`. -/
theorem summabilityIndex_def (b : UnconditionalSchauderBasis ι 𝕜 X) :
    b.summabilityIndex =
      sInf {t : ℝ≥0∞ | 0 < t ∧ t ≠ ∞ ∧
        ∀ x : X, Summable (fun i : ι ↦ ‖b.coord i x‖ ^ t.toReal)} := (rfl)

/-- An unconditional series `∑' i, a i • b i` converges to `x` if and only if each scalar
coefficient `a i` equals `b.coord i x`. -/
theorem hasSum_smul_basis_iff_coord (b : UnconditionalSchauderBasis ι 𝕜 X) {a : ι → 𝕜} {x : X} :
    HasSum (fun i ↦ a i • b i) x ↔ ∀ i, a i = b.coord i x :=
  ⟨fun h i ↦ (b.coord_eq_of_hasSum h i).symm, fun h ↦ by simpa only [h] using b.expansion x⟩

/-- Equivalent formulation of `summabilityIndex` in terms of unconditionally convergent basis
expansions `∑' i, a i • b i`. -/
theorem summabilityIndex_eq_sInf_hasSum (b : UnconditionalSchauderBasis ι 𝕜 X) :
    b.summabilityIndex =
      sInf {t : ℝ≥0∞ | 0 < t ∧ t ≠ ∞ ∧
        ∀ (a : ι → 𝕜), (∃ x : X, HasSum (fun i ↦ a i • b i) x) →
          Summable (fun i ↦ ‖a i‖ ^ t.toReal)} := by
  refine congrArg sInf (Set.ext fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · rintro h a ⟨x, hx⟩
    have ha : a = fun i ↦ b.coord i x := funext (b.hasSum_smul_basis_iff_coord.1 hx)
    rw [ha]
    exact h x
  · intro h x
    exact h (fun i ↦ b.coord i x) ⟨x, b.expansion x⟩

/-- Any finite positive exponent `t` for which all coordinate sequences are `t`-power summable
bounds `b.summabilityIndex` from above. -/
theorem summabilityIndex_le_of_forall_summable (b : UnconditionalSchauderBasis ι 𝕜 X)
    {t : ℝ≥0∞} (ht0 : 0 < t) (ht_top : t ≠ ∞)
    (hsum : ∀ x : X, Summable (fun i : ι ↦ ‖b.coord i x‖ ^ t.toReal)) :
    b.summabilityIndex ≤ t :=
  sInf_le ⟨ht0, ht_top, hsum⟩

private lemma summable_rpow_of_le {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {s t : ℝ}
    (hs0 : 0 < s) (hst : s ≤ t) (hsum : Summable fun i ↦ f i ^ s) :
    Summable fun i ↦ f i ^ t := by
  have hlt1 : ∀ᶠ i in cofinite, f i ^ s < 1 :=
    hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  refine hsum.of_norm_bounded_eventually (hlt1.mono fun i hi ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf i) _)]
  have hfi1 : f i ≤ 1 := by
    by_contra! hgt
    exact not_lt_of_ge (Real.one_le_rpow hgt.le hs0.le) hi
  rcases eq_or_lt_of_le (hf i) with h0 | hpos
  · rw [← h0, Real.zero_rpow (hs0.trans_le hst).ne', Real.zero_rpow hs0.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos hfi1 hst

/-- For every finite exponent `t` strictly above `b.summabilityIndex`, every vector `x : X` has
`t`-power summable coordinate norms. -/
theorem summable_norm_coord_rpow_of_summabilityIndex_lt (b : UnconditionalSchauderBasis ι 𝕜 X)
    {t : ℝ≥0∞} (ht : b.summabilityIndex < t) (ht_top : t ≠ ∞) (x : X) :
    Summable (fun i : ι ↦ ‖b.coord i x‖ ^ t.toReal) := by
  obtain ⟨s, ⟨hs0, hs_top, hsum⟩, hst⟩ := sInf_lt_iff.1 ht
  exact summable_rpow_of_le (fun _ ↦ norm_nonneg _) (ENNReal.toReal_pos hs0.ne' hs_top)
    (ENNReal.toReal_mono ht_top hst.le) (hsum x)

/-- For any exponent `t` with `0 < t.toReal`, `t`-power summability of `‖b.coord i x‖` is
equivalent to membership of `fun i ↦ b.coord i x` in `ℓ^t`. -/
theorem summable_norm_coord_rpow_iff_memℓp (b : UnconditionalSchauderBasis ι 𝕜 X)
    {t : ℝ≥0∞} (ht : 0 < t.toReal) (x : X) :
    Summable (fun i : ι ↦ ‖b.coord i x‖ ^ t.toReal) ↔ Memℓp (fun i : ι ↦ b.coord i x) t :=
  (memℓp_gen_iff ht).symm

/-- Reindexing an unconditional Schauder basis preserves its summability index. -/
@[simp]
theorem summabilityIndex_reindex {κ : Type*} (b : UnconditionalSchauderBasis ι 𝕜 X) (e : ι ≃ κ) :
    (b.reindex e).summabilityIndex = b.summabilityIndex := by
  refine congrArg sInf (Set.ext fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  exact forall_congr' fun x ↦ by
    simpa only [coord_reindex, Function.comp_def] using
      e.symm.summable_iff (f := fun i : ι ↦ ‖b.coord i x‖ ^ t.toReal)

/-- Equivalent unconditional Schauder bases have the same summability index. -/
theorem summabilityIndex_eq_of_isEquivalent {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {b₁ : UnconditionalSchauderBasis ι 𝕜 X} {b₂ : UnconditionalSchauderBasis ι 𝕜 Y}
    (h : b₁.IsEquivalent b₂) : b₁.summabilityIndex = b₂.summabilityIndex := by
  refine congrArg sInf (Set.ext fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · intro hsum y
    have hcoord (i : ι) : b₂.coord i y = b₁.coord i (h.equiv.symm y) := by
      have := h.coord_equiv i (h.equiv.symm y)
      rwa [h.equiv.apply_symm_apply] at this
    simpa only [hcoord] using hsum (h.equiv.symm y)
  · intro hsum x
    simpa only [← h.coord_equiv] using hsum (h.equiv x)

end SummabilityIndex

/-! ### Part 2: Cotype domination theorem and evaluation on `ℓ^p` -/

section CotypeDomination

variable {ι 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Quantitative coordinate summability from Rademacher cotype.** Let `b` be an unconditional
Schauder basis of a Banach space `X` over `ℝ` or `ℂ` whose basis vectors satisfy `δ ≤ ‖b i‖` for a
constant `0 < δ`. If `X` has Rademacher cotype `q` (`0 < q < ∞`) with constant `C`, then for every
`x : X`, the `q`-th powers of the coordinate norms are summable with
`∑' i, ‖b.coord i x‖ ^ q.toReal ≤ (2 * C * b.nnNormProjBound * ‖x‖ / δ) ^ q.toReal`. -/
theorem tsum_norm_coord_rpow_le_of_hasCotype [CompleteSpace X]
    (b : UnconditionalSchauderBasis ι 𝕜 X) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : ∀ i, δ ≤ ‖b i‖)
    {q : ℝ≥0∞} {C : ℝ≥0} (hc : TauCeti.HasCotype X q C) (hq0 : 0 < q) (hq_top : q ≠ ∞) (x : X) :
    Summable (fun i : ι ↦ ‖b.coord i x‖ ^ q.toReal) ∧
      ∑' i : ι, ‖b.coord i x‖ ^ q.toReal ≤
        (2 * (C : ℝ) * (b.nnNormProjBound : ℝ) * ‖x‖ / δ) ^ q.toReal := by
  classical
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq_top
  have hfin (A : Finset ι) :
      ∑ i ∈ A, ‖b.coord i x‖ ^ q.toReal ≤
        (2 * (C : ℝ) * (b.nnNormProjBound : ℝ) * ‖x‖ / δ) ^ q.toReal := by
    let y : A → X := fun i ↦ b.coord i x • b i
    have hrad : TauCeti.rademacherSecondMoment y ≤ 2 * (b.nnNormProjBound : ℝ) * ‖x‖ := by
      refine TauCeti.rademacherSecondMoment_le_of_sq_le (by positivity) ?_
      refine Finset.expect_le Finset.univ_nonempty fun ε _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      let a : ι → ℝ := fun i ↦ if hi : i ∈ A then ((ε ⟨i, hi⟩ : ℤ) : ℝ) else 0
      have hsum_eq : ∑ i : A, ε i • y i = ∑ i ∈ A, (a i : 𝕜) • b.coord i x • b i := by
        rw [← Finset.sum_attach A (fun i ↦ (a i : 𝕜) • b.coord i x • b i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hai : (a i.1 : 𝕜) = ((ε i : ℤ) : 𝕜) := by
          simp [a, i.2]
        rw [hai, Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜]
      rw [hsum_eq]
      have hle := b.norm_sum_ofReal_smul_coord_smul_le b.norm_proj_le_nnNormProjBound A
        (a := a) zero_le_one (fun i hi ↦ ?_) x
      · simpa only [mul_one] using hle
      · simp only [a, hi, ↓reduceDIte]
        rcases Int.units_eq_one_or (ε ⟨i, hi⟩) with h | h <;> simp [h]
    have hlp_le : ‖WithLp.toLp q y‖ ≤ 2 * (C : ℝ) * (b.nnNormProjBound : ℝ) * ‖x‖ :=
      ((hc.norm_toLp_le y).trans (mul_le_mul_of_nonneg_left hrad C.coe_nonneg)).trans_eq (by ring)
    have hlp_rpow : ‖WithLp.toLp q y‖ ^ q.toReal = ∑ i ∈ A, ‖b.coord i x • b i‖ ^ q.toReal := by
      rw [PiLp.norm_eq_sum hq_pos,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      exact Finset.sum_attach A (fun i ↦ ‖b.coord i x • b i‖ ^ q.toReal)
    have hδ_sum :
        δ ^ q.toReal * ∑ i ∈ A, ‖b.coord i x‖ ^ q.toReal ≤ ‖WithLp.toLp q y‖ ^ q.toReal := by
      rw [hlp_rpow, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, ← Real.mul_rpow hδ_pos.le (norm_nonneg _), mul_comm δ]
      exact Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) hδ_pos.le)
        (mul_le_mul_of_nonneg_left (hδ_le i) (norm_nonneg _)) hq_pos.le
    have hbound : δ ^ q.toReal * ∑ i ∈ A, ‖b.coord i x‖ ^ q.toReal ≤
        (2 * (C : ℝ) * (b.nnNormProjBound : ℝ) * ‖x‖) ^ q.toReal :=
      hδ_sum.trans (Real.rpow_le_rpow (PiLp.norm_nonneg' _) hlp_le hq_pos.le)
    rw [Real.div_rpow (by positivity) hδ_pos.le,
      le_div_iff₀ (Real.rpow_pos_of_pos hδ_pos _), mul_comm]
    exact hbound
  have hsum : Summable (fun i : ι ↦ ‖b.coord i x‖ ^ q.toReal) :=
    summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- **Coordinate summability from Rademacher cotype.** Let `b` be an unconditional Schauder basis
of a Banach space `X` over `ℝ` or `ℂ` whose basis vectors are uniformly bounded away from zero in
norm (`∃ δ > 0, ∀ i, δ ≤ ‖b i‖`). If `X` has Rademacher cotype `q` (`0 < q < ∞`) with constant `C`,
then `fun i ↦ ‖b.coord i x‖ ^ q.toReal` is summable for every `x : X`. -/
theorem summable_norm_coord_rpow_of_hasCotype [CompleteSpace X]
    (b : UnconditionalSchauderBasis ι 𝕜 X) (hδ : ∃ δ > 0, ∀ i, δ ≤ ‖b i‖)
    {q : ℝ≥0∞} {C : ℝ≥0} (hc : TauCeti.HasCotype X q C) (hq0 : 0 < q) (hq_top : q ≠ ∞) (x : X) :
    Summable (fun i : ι ↦ ‖b.coord i x‖ ^ q.toReal) :=
  let ⟨_, hδ_pos, hδ_le⟩ := hδ
  (b.tsum_norm_coord_rpow_le_of_hasCotype hδ_pos hδ_le hc hq0 hq_top x).1

/-- **Cotype domination of the basis summability index under a uniform positive lower bound.**
If `b` is an unconditional Schauder basis of a Banach space `X` over `ℝ` or `ℂ` with
`∃ δ > 0, ∀ i, δ ≤ ‖b i‖`, then `b.summabilityIndex ≤ TauCeti.cotypeIndex X`. -/
theorem summabilityIndex_le_cotypeIndex_of_forall_le_norm [CompleteSpace X]
    (b : UnconditionalSchauderBasis ι 𝕜 X) (hδ : ∃ δ > 0, ∀ i, δ ≤ ‖b i‖) :
    b.summabilityIndex ≤ TauCeti.cotypeIndex X := by
  rw [TauCeti.cotypeIndex_def]
  refine le_sInf fun q ⟨hq₂, _, hC⟩ ↦ ?_
  rcases eq_or_ne q ∞ with rfl | hq_top
  · exact le_top
  · have hq0 : 0 < q := zero_lt_one.trans_le (one_le_two.trans hq₂)
    exact b.summabilityIndex_le_of_forall_summable hq0 hq_top
      (b.summable_norm_coord_rpow_of_hasCotype hδ hC hq0 hq_top)

/-- **Cotype domination for semi-normalized unconditional bases.** Every semi-normalized
unconditional Schauder basis `b` of a Banach space `X` over `ℝ` or `ℂ` satisfies
`b.summabilityIndex ≤ TauCeti.cotypeIndex X`. -/
theorem summabilityIndex_le_cotypeIndex [CompleteSpace X]
    (b : UnconditionalSchauderBasis ι 𝕜 X) (hb : b.IsSeminormalized) :
    b.summabilityIndex ≤ TauCeti.cotypeIndex X :=
  b.summabilityIndex_le_cotypeIndex_of_forall_le_norm
    (GeneralSchauderBasis.isSeminormalized_iff.1 hb).1

/-- **Evaluation on `ℓ^p(ℕ, 𝕜)`.** For `1 ≤ p < ∞` over `ℝ` or `ℂ`, the canonical unit coordinate
basis of `ℓ^p(ℕ, 𝕜)` has summability index equal to `p`. -/
theorem summabilityIndex_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top).summabilityIndex = p := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  refine le_antisymm ?_ ?_
  · refine summabilityIndex_le_of_forall_summable _ hp0 hp_top fun x ↦ ?_
    simpa using (lp.memℓp x).summable hp_pos
  · rw [summabilityIndex_def]
    refine le_sInf fun t ⟨ht0, ht_top, hsum⟩ ↦ ?_
    by_contra! hlt
    have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht0.ne' ht_top
    have htp : t.toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hlt
    let a : ℕ → 𝕜 := fun n ↦ ((((n : ℝ) + 1) ^ (-(1 / t.toReal)) : ℝ) : 𝕜)
    have ha_norm (n : ℕ) : ‖a n‖ = ((n : ℝ) + 1) ^ (-(1 / t.toReal)) := by
      dsimp only [a]
      rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have ha_mem : Memℓp a p := by
      rw [memℓp_gen_iff hp_pos]
      have hdiv : 1 < p.toReal / t.toReal := (one_lt_div ht_pos).2 htp
      have hnat : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (p.toReal / t.toReal) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hdiv)
      refine hnat.congr fun n ↦ ?_
      rw [ha_norm n, ← Real.rpow_mul (by positivity), one_div, ← Real.rpow_neg (by positivity)]
      congr 1; field_simp [ht_pos.ne']
    have htsum := hsum ⟨a, ha_mem⟩
    have hharm : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
      refine htsum.congr fun n ↦ ?_
      simp only [lp.unconditionalBasis_coord, lp.evalCLM_apply]
      change ‖a n‖ ^ t.toReal = _
      rw [ha_norm n, ← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel ht_pos.ne',
        Real.rpow_neg_one]
    have hnot : ¬Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).not.2 Real.not_summable_natCast_inv
    exact hnot hharm

end CotypeDomination

end UnconditionalSchauderBasis

/-! ### Part 3: Sharpness counterexample without a positive lower norm bound -/

namespace lp

section DyadicCounterexample

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The **dyadically scaled unconditional basis** of `ℓ^2(ℕ, 𝕜)`, obtained from the canonical unit
coordinate basis by scaling the `n`-th basis vector by `2⁻ⁿ`. Its basis norms decay to `0`,
violating semi-normalization while preserving unconditionality. -/
def dyadicScaledUnconditionalBasis :
    UnconditionalSchauderBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 2) ENNReal.ofNat_ne_top).scale
    (c := fun n : ℕ ↦ ((((2 : ℝ) ^ n)⁻¹ : ℝ) : 𝕜))
    fun n ↦ RCLike.ofReal_ne_zero.mpr (by positivity)

/-- Evaluating `lp.dyadicScaledUnconditionalBasis 𝕜` at `n` gives `2⁻ⁿ • lp.single 2 n 1`. -/
@[simp, grind =]
theorem dyadicScaledUnconditionalBasis_apply (n : ℕ) :
    dyadicScaledUnconditionalBasis 𝕜 n =
      ((((2 : ℝ) ^ n)⁻¹ : ℝ) : 𝕜) • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n 1 := by
  rw [dyadicScaledUnconditionalBasis, GeneralSchauderBasis.scale_apply, unconditionalBasis_apply]

/-- Evaluating the `n`-th coordinate functional of `lp.dyadicScaledUnconditionalBasis 𝕜` at `x`
gives `2ⁿ * x n`. -/
@[simp, grind =]
theorem dyadicScaledUnconditionalBasis_coord_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    (dyadicScaledUnconditionalBasis 𝕜).coord n x = (((2 : ℝ) ^ n : ℝ) : 𝕜) * x n := by
  simp only [dyadicScaledUnconditionalBasis, GeneralSchauderBasis.scale_coord_apply,
    unconditionalBasis_coord, evalCLM_apply, ← RCLike.ofReal_inv, inv_inv]

/-- The `n`-th basis vector of `lp.dyadicScaledUnconditionalBasis 𝕜` has norm `2⁻ⁿ`. -/
theorem norm_dyadicScaledUnconditionalBasis (n : ℕ) :
    ‖dyadicScaledUnconditionalBasis 𝕜 n‖ = ((2 : ℝ) ^ n)⁻¹ := by
  rw [dyadicScaledUnconditionalBasis_apply, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (by positivity),
    lp.norm_single (show (0 : ℝ≥0∞) < 2 by norm_num), norm_one, mul_one]

/-- `lp.dyadicScaledUnconditionalBasis 𝕜` is not semi-normalized because its basis norms decay to
`0`. -/
theorem not_isSeminormalized_dyadicScaledUnconditionalBasis :
    ¬(dyadicScaledUnconditionalBasis 𝕜).IsSeminormalized := by
  rw [GeneralSchauderBasis.isSeminormalized_iff]
  rintro ⟨⟨δ, hδ, hlow⟩, _⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  have hle := hlow n
  rw [norm_dyadicScaledUnconditionalBasis] at hle
  rw [one_div, inv_pow] at hn
  linarith

/-- **Sharpness of the lower norm bound.** The dyadically scaled unconditional basis of
`ℓ^2(ℕ, 𝕜)` has infinite summability index `∞`, witnessed by `y_n = (√2)⁻ⁿ ∈ ℓ^2(ℕ, 𝕜)` whose
basis coordinates `(√2)ⁿ ≥ 1` fail `t`-power summability for every `0 < t < ∞`. -/
theorem summabilityIndex_dyadicScaledUnconditionalBasis_eq_top :
    (dyadicScaledUnconditionalBasis 𝕜).summabilityIndex = ∞ := by
  refine eq_top_iff.2 (le_sInf fun t ⟨ht0, ht_top, hsum⟩ ↦ ?_)
  have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht0.ne' ht_top
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  let yfun : ℕ → 𝕜 := fun n ↦ ((((√2)⁻¹) ^ n : ℝ) : 𝕜)
  have hyfun_norm (n : ℕ) : ‖yfun n‖ = ((√2)⁻¹) ^ n := by
    dsimp only [yfun]
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have hy_mem : Memℓp yfun 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hgeom.congr fun n ↦ ?_
    rw [hyfun_norm n, ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul, mul_comm n 2, pow_mul,
      inv_pow, Real.sq_sqrt two_pos.le, one_div]
  let y : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨yfun, hy_mem⟩
  have hcoord_ge (n : ℕ) : (1 : ℝ) ≤ ‖(dyadicScaledUnconditionalBasis 𝕜).coord n y‖ ^ t.toReal := by
    have hnorm : ‖(dyadicScaledUnconditionalBasis 𝕜).coord n y‖ = (√2) ^ n := by
      rw [dyadicScaledUnconditionalBasis_coord_apply, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (by positivity)]
      change (2 : ℝ) ^ n * ‖yfun n‖ = (√2) ^ n
      rw [hyfun_norm n, ← mul_pow]
      congr 1
      rw [mul_inv_eq_iff_eq_mul₀ hsqrt2_pos.ne', Real.mul_self_sqrt two_pos.le]
    rw [hnorm]
    have h1le : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    exact Real.one_le_rpow (one_le_pow₀ h1le) ht_pos.le
  obtain ⟨n, hn⟩ := ((hsum y).tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).exists
  exact (not_lt_of_ge (hcoord_ge n) hn).elim

/-- **Sharpness separation on `ℓ^2(ℕ, 𝕜)`.** For `lp.dyadicScaledUnconditionalBasis 𝕜`, the
Rademacher cotype index is `2`, strictly less than its summability index `∞`, showing that the
bound `b.summabilityIndex ≤ TauCeti.cotypeIndex X` fails without a uniform positive lower bound
on basis vector norms. -/
theorem cotypeIndex_lt_summabilityIndex_dyadicScaledUnconditionalBasis :
    TauCeti.cotypeIndex (lp (fun _ : ℕ ↦ 𝕜) 2) <
      (dyadicScaledUnconditionalBasis 𝕜).summabilityIndex := by
  rw [TauCeti.cotypeIndex_lp 𝕜 le_rfl ENNReal.ofNat_ne_top,
    summabilityIndex_dyadicScaledUnconditionalBasis_eq_top]
  exact ENNReal.ofNat_lt_top

end DyadicCounterexample

end lp

end
