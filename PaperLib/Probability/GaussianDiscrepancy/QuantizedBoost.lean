module

public import PaperLib.Probability.GaussianDiscrepancy.OracleTranslated

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.Floor

/-!
# Quantized and Block-Boosted Single-Round Translated Oracle Step

Building on `PaperLib.Probability.GaussianDiscrepancy.OracleTranslated`, this module constructs
a Borel-measurable quantized and dimension-boosted single-round translated projection step with
uniform success probability $\ge 3 / 4$ for every dimension $m \ge 1$:

1. **Grid quantization (`ProbabilityTheory.quantizeVec`, `ProbabilityTheory.dequantizeVec`,
   `ProbabilityTheory.stdGaussian_quantized_oracleCubePoint_ge`)**: quantizing $x \in \mathbb{R}^M$
   ($M \ge 24000$) to $\frac{1}{100}\mathbb{Z}^M$ perturbs Euclidean distances by at most
   $\frac{1}{100}\sqrt{M}$, preserving the $\ge \frac{3}{100}\sqrt{M}$ slab-thickening gap and
   factoring through a countable discrete space.
2. **Cartesian block boosting (`ProbabilityTheory.boostFactor`, `ProbabilityTheory.boostDim`,
   `ProbabilityTheory.boostedTranslatedStep`, `ProbabilityTheory.boostedTranslatedStep_spec`)**:
   replicates $K \subseteq \mathbb{R}^m$ across $B_m$ blocks ($B_m m \ge 24000$) so single-draw
   failure probability is at most $1 / 2$ uniformly for all $m \ge 1$ and arbitrary separation
   oracles.

## Main declarations

- `ProbabilityTheory.quantizeVec`, `ProbabilityTheory.dequantizeVec`,
  `ProbabilityTheory.dequantizePrefix`,
  `ProbabilityTheory.stdGaussian_quantized_oracleCubePoint_ge`: $\frac{1}{100}$-grid quantization
  and high-dimension success probability $\ge 3 / 4$.
- `ProbabilityTheory.foldlMaxBy`, `ProbabilityTheory.boostFactor`, `ProbabilityTheory.boostDim`,
  `ProbabilityTheory.blockSlice`, `ProbabilityTheory.blockEmbed`,
  `ProbabilityTheory.blockBoostQuery`, `ProbabilityTheory.bestBlockPoint`: Cartesian block
  boosting and deterministic argmax block extraction.
- `ProbabilityTheory.boostedTranslatedStep`, `ProbabilityTheory.boostedTranslatedQueryBound`,
  `ProbabilityTheory.boostedTranslatedStep_spec`: uniform all-$m \ge 1$ single-draw step.
-/

public section

open Discrepancy MeasureTheory Metric Real Set Pointwise
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### Section 2: Quantized & Block-Boosted Single-Round Translated Step ($m \ge 1$) -/

section QuantizedBoostedStep

/-- Coordinatewise $1 / 100$-grid integer quantization `i ↦ ⌊100 * g_i⌋`. -/
noncomputable def quantizeVec {D : ℕ} (g : EuclideanSpace ℝ (Fin D)) : Fin D → ℤ :=
  fun i ↦ ⌊100 * g.ofLp i⌋

/-- Definitional formula for `quantizeVec`. -/
theorem quantizeVec_def {D : ℕ} (g : EuclideanSpace ℝ (Fin D)) :
    quantizeVec g = fun i ↦ ⌊100 * g.ofLp i⌋ := by rfl

/-- Borel measurability of `quantizeVec`. -/
theorem measurable_quantizeVec (D : ℕ) : Measurable (quantizeVec (D := D)) :=
  measurable_pi_iff.mpr fun i ↦
    Int.measurable_floor.comp
      (measurable_const.mul ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable)

/-- Reconstruction of a point in $\frac{1}{100}\mathbb{Z}^M \subseteq \mathbb{R}^M$ from an integer
grid vector. -/
noncomputable def dequantizeVec {M : ℕ} (q : Fin M → ℤ) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun i ↦ (q i : ℝ) / 100)

/-- Definitional formula for `dequantizeVec`. -/
theorem dequantizeVec_def {M : ℕ} (q : Fin M → ℤ) :
    dequantizeVec q = WithLp.toLp 2 (fun i ↦ (q i : ℝ) / 100) := by rfl

/-- Prefix dequantization from $\mathbb{Z}^D$ ($M \le D$) to $\mathbb{R}^M$. -/
noncomputable def dequantizePrefix {M D : ℕ} (hMD : M ≤ D) (q : Fin D → ℤ) :
    EuclideanSpace ℝ (Fin M) :=
  dequantizeVec (fun i : Fin M ↦ q ⟨i.1, i.2.trans_le hMD⟩)

/-- Definitional formula for `dequantizePrefix`. -/
theorem dequantizePrefix_def {M D : ℕ} (hMD : M ≤ D) (q : Fin D → ℤ) :
    dequantizePrefix hMD q = dequantizeVec (fun i : Fin M ↦ q ⟨i.1, i.2.trans_le hMD⟩) := by rfl

private lemma norm_dequantizeVec_sub_le {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    ‖dequantizeVec (quantizeVec x) - x‖ ≤ (1 / 100 : ℝ) * √(M : ℝ) := by
  have hsq : ‖dequantizeVec (quantizeVec x) - x‖ ^ 2 ≤ ((1 / 100 : ℝ) * √(M : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    calc ∑ i : Fin M, ‖(dequantizeVec (quantizeVec x) - x).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin M, (1 / 100 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, dequantizeVec_def, quantizeVec_def, Real.norm_eq_abs]
          have h1 := Int.floor_le (100 * x.ofLp i)
          have h2 := Int.lt_floor_add_one (100 * x.ofLp i)
          have habs : |(⌊100 * x.ofLp i⌋ : ℝ) / 100 - x.ofLp i| ≤ 1 / 100 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (1 / 100 : ℝ) ^ 2 * (M : ℝ) := by simp [mul_comm]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))

private lemma norm_single_one_qb {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun h ↦ False.elim (h (Finset.mem_univ i)))]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))]

private lemma stdGaussian_cubeFaceSlab_ge_exp_qb {n : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin n))} (hK'_closed : IsClosed K')
    (hK'_conv : Convex ℝ K') (hK'_sym : ∀ x ∈ K', -x ∈ K') (I : Finset (Fin n)) :
    MeasurableSet (cubeFaceSlab K' I) ∧
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' * Real.exp (-(I.card : ℝ) / 2) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cubeFaceSlab K' I) := by
  have hslab_eq : cubeFaceSlab K' I =
      K' ∩ ⋂ i ∈ I, gaussianStrip (EuclideanSpace.single i 1) 1 := by
    ext z; simp [cubeFaceSlab_def, mem_gaussianStrip_iff, EuclideanSpace.inner_single_left]
  refine ⟨hslab_eq ▸ hK'_closed.measurableSet.inter
    (MeasurableSet.biInter I.countable_toSet fun _ _ ↦ measurableSet_gaussianStrip _ _), ?_⟩
  rw [hslab_eq]
  clear hslab_eq
  induction I using Finset.cons_induction with
  | empty => simp
  | cons i J hiJ ih =>
      have hconvJ : Convex ℝ (K' ∩ ⋂ j ∈ J, gaussianStrip (EuclideanSpace.single j 1) 1) :=
        hK'_conv.inter (convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_gaussianStrip _ _)
      have hsymJ : ∀ z ∈ K' ∩ ⋂ j ∈ J, gaussianStrip (EuclideanSpace.single j 1) 1,
          -z ∈ K' ∩ ⋂ j ∈ J, gaussianStrip (EuclideanSpace.single j 1) 1 := fun z hz ↦
        ⟨hK'_sym z hz.1, Set.mem_iInter₂.mpr fun j hj ↦
          neg_mem_gaussianStrip (Set.mem_iInter₂.mp hz.2 j hj)⟩
      have hinter_eq : (K' ∩ ⋂ j ∈ Finset.cons i J hiJ,
          gaussianStrip (EuclideanSpace.single j 1) 1) =
          (K' ∩ ⋂ j ∈ J, gaussianStrip (EuclideanSpace.single j 1) 1) ∩
            gaussianStrip (EuclideanSpace.single i 1) 1 := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_cons, forall_eq_or_imp]
        tauto
      rw [hinter_eq, Finset.card_cons]; push_cast
      have hstep := stdGaussian_real_inter_gaussianStrip_ge hconvJ hsymJ (norm_single_one_qb i) 1
      calc (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' * Real.exp (-((J.card : ℝ) + 1) / 2)
          = ((stdGaussian (EuclideanSpace ℝ (Fin n))).real K' * Real.exp (-(J.card : ℝ) / 2)) *
              Real.exp (-1 / 2 : ℝ) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real
              (K' ∩ ⋂ j ∈ J, gaussianStrip (EuclideanSpace.single j 1) 1) *
              gaussianSymStripMass 1 :=
            mul_le_mul ih gaussianSymStripMass_one_ge_exp_neg_half
              (Real.exp_pos _).le measureReal_nonneg
        _ ≤ _ := hstep

private lemma stdGaussian_quantized_badSlab_le {M : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin M))} (hK'_closed : IsClosed K')
    (hK'_conv : Convex ℝ K') (hK'_sym : ∀ x ∈ K', -x ∈ K')
    (hK'_gauss : Real.exp (-(21 / 10000 : ℝ) * (M : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin M))).real K') :
    let smallSets := Finset.univ.filter fun I : Finset (Fin M) ↦
      (I.card : ℝ) ≤ (1 / 9000 : ℝ) * (M : ℝ)
    let r_slab : ℝ := 3 * √((1 / 400 : ℝ) * (M : ℝ))
    (stdGaussian (EuclideanSpace ℝ (Fin M))).real
      (⋃ I ∈ smallSets, (cthickening r_slab (cubeFaceSlab K' I))ᶜ) ≤
        Real.exp (-(M : ℝ) / 6000) := by
  intro smallSets r_slab
  let μ := stdGaussian (EuclideanSpace ℝ (Fin M))
  have hδ_le : rothvossDelta (1 / 9000) ≤ 7 / 3000 := by
    have hlog14 : Real.logb 2 9000 ≤ 14 := by
      have hp : (9000 : ℝ) ≤ (2 : ℝ) ^ (14 : ℝ) := by norm_num
      calc Real.logb 2 9000 ≤ Real.logb 2 ((2 : ℝ) ^ (14 : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hp
        _ = 14 := Real.logb_rpow (by norm_num) (by norm_num)
    rw [rothvossDelta_def]
    have hd : (1 : ℝ) / (1 / 9000 : ℝ) = 9000 := by norm_num
    rw [hd]; linarith
  have hterm : ∀ I ∈ smallSets,
      μ.real (cthickening r_slab (cubeFaceSlab K' I))ᶜ ≤ Real.exp (-(1 / 400 : ℝ) * (M : ℝ)) :=
    fun I hI ↦ by
      have hI_card : (I.card : ℝ) ≤ (1 / 9000 : ℝ) * (M : ℝ) := (Finset.mem_filter.mp hI).2
      obtain ⟨hslab_meas, hslab_ge⟩ :=
        stdGaussian_cubeFaceSlab_ge_exp_qb hK'_closed hK'_conv hK'_sym I
      have hKI_ge : Real.exp (-((1 / 400 : ℝ) * (M : ℝ))) ≤ μ.real (cubeFaceSlab K' I) := by
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        calc Real.exp (-((1 / 400 : ℝ) * (M : ℝ)))
            ≤ Real.exp (-(21 / 10000 : ℝ) * (M : ℝ) + -(I.card : ℝ) / 2) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (-(21 / 10000 : ℝ) * (M : ℝ)) * Real.exp (-(I.card : ℝ) / 2) :=
              Real.exp_add _ _
          _ ≤ μ.real K' * Real.exp (-(I.card : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hK'_gauss (Real.exp_pos _).le
          _ ≤ μ.real (cubeFaceSlab K' I) := hslab_ge
      have h3 : 1 - Real.exp (-((1 / 400 : ℝ) * (M : ℝ))) ≤
          μ.real (cthickening r_slab (cubeFaceSlab K' I)) :=
        stdGaussian_cthickening_three_sqrt_ge hslab_meas
          (by positivity : (0 : ℝ) ≤ 1 / 400) (Nat.cast_nonneg M) hKI_ge
      have hprob : μ.real (cthickening r_slab (cubeFaceSlab K' I))ᶜ =
          1 - μ.real (cthickening r_slab (cubeFaceSlab K' I)) := by
        rw [measureReal_def, prob_compl_eq_one_sub isClosed_cthickening.measurableSet,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
          measureReal_def]
      rw [hprob, show -(1 / 400 : ℝ) * (M : ℝ) = -((1 / 400 : ℝ) * (M : ℝ)) by ring]
      linarith
  have hcard_le : (smallSets.card : ℝ) ≤ Real.exp ((7 / 3000 : ℝ) * (M : ℝ)) := by
    refine (card_filter_card_le_le_exp_rothvossDelta (by norm_num) (by norm_num)).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδ_le (Nat.cast_nonneg M))
  calc μ.real (⋃ I ∈ smallSets, (cthickening r_slab (cubeFaceSlab K' I))ᶜ)
      ≤ ∑ I ∈ smallSets, μ.real (cthickening r_slab (cubeFaceSlab K' I))ᶜ :=
        measureReal_biUnion_finset_le smallSets _
    _ ≤ ∑ _I ∈ smallSets, Real.exp (-(1 / 400 : ℝ) * (M : ℝ)) := Finset.sum_le_sum hterm
    _ = (smallSets.card : ℝ) * Real.exp (-(1 / 400 : ℝ) * (M : ℝ)) := by simp
    _ ≤ Real.exp ((7 / 3000 : ℝ) * (M : ℝ)) * Real.exp (-(1 / 400 : ℝ) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = Real.exp (-(M : ℝ) / 6000) := by rw [← Real.exp_add]; congr 1; ring

/-- Quantized high-dimension success guarantee: for $M \ge 24000$ and $\gamma_M(K) \ge
e^{-M / 500}$, running `oracleCubePoint orc.query` on the quantized vector
`dequantizeVec (quantizeVec x)` fixes $\ge M / 9000$ coordinates with probability $\ge 3 / 4$. -/
theorem stdGaussian_quantized_oracleCubePoint_ge {M : ℕ} (hM : 24000 ≤ M)
    {K : Set (EuclideanSpace ℝ (Fin M))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-(M : ℝ) / 500) ≤ (stdGaussian (EuclideanSpace ℝ (Fin M))).real K)
    (orc : SeparationOracle K) :
    (3 / 4 : ℝ) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin M))).real
        {x | (M : ℝ) / 9000 ≤
          ((tightCubeCoords
            (oracleCubePoint orc.query (dequantizeVec (quantizeVec x)))).card : ℝ)} := by
  have hM_pos : 0 < M := by omega
  have hMR_ge : (24000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hsqrt_pos : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (by positivity)
  let θ : ℝ := 10000 / 10001
  have hθ_pos : 0 < θ := by norm_num
  let K' : Set (EuclideanSpace ℝ (Fin M)) := θ • K
  have hK'_pre_diag : diagScale (fun _ : Fin M ↦ θ⁻¹) ⁻¹' K = K' := by
    ext x
    have hx_smul : diagScale (fun _ : Fin M ↦ θ⁻¹) x = θ⁻¹ • x := by ext i; simp [diagScale_apply]
    refine ⟨fun hx ↦ ⟨θ⁻¹ • x, by change diagScale _ x ∈ K at hx; rwa [hx_smul] at hx,
      smul_inv_smul₀ hθ_pos.ne' x⟩, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
    change diagScale (fun _ : Fin M ↦ θ⁻¹) x ∈ K
    rw [hx_smul, ← hzx, inv_smul_smul₀ hθ_pos.ne']; exact hz
  have hK'_closed : IsClosed K' := hK'_pre_diag ▸ hK_closed.preimage (diagScale _).continuous
  have hK'_conv : Convex ℝ K' := hK_conv.smul θ
  have hK'_sym : ∀ y ∈ K', -y ∈ K' := fun y ⟨z, hz, hzy⟩ ↦
    ⟨-z, hK_sym z hz, by rw [← hzy]; exact smul_neg θ z⟩
  have hK'_gauss : Real.exp (-(21 / 10000 : ℝ) * (M : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin M))).real K' := by
    have hscale := stdGaussian_diagScale_preimage_ge hK_closed.measurableSet hK_conv hK_sym
      (fun _ : Fin M ↦ θ⁻¹)
    rw [hK'_pre_diag] at hscale
    have hprod_le : (∏ _ : Fin M, max 1 |θ⁻¹|) ≤ Real.exp ((M : ℝ) / 10000) := by
      have hmax : max 1 |θ⁻¹| = (1 : ℝ) + 1 / 10000 := by dsimp [θ]; norm_num
      calc (∏ _ : Fin M, max 1 |θ⁻¹|)
          = (1 + 1 / 10000 : ℝ) ^ M := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hmax]
        _ ≤ Real.exp (1 / 10000) ^ M :=
            pow_le_pow_left₀ (by positivity)
              (by simpa [add_comm] using Real.add_one_le_exp (1 / 10000 : ℝ)) M
        _ = Real.exp ((M : ℝ) / 10000) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hinv_ge : Real.exp (-(M : ℝ) / 10000) ≤ (∏ _ : Fin M, max 1 |θ⁻¹|)⁻¹ := by
      rw [neg_div, Real.exp_neg]; exact inv_anti₀ (by positivity) hprod_le
    calc Real.exp (-(21 / 10000 : ℝ) * (M : ℝ))
        = Real.exp (-(M : ℝ) / 10000) * Real.exp (-(M : ℝ) / 500) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (∏ _ : Fin M, max 1 |θ⁻¹|)⁻¹ * (stdGaussian (EuclideanSpace ℝ (Fin M))).real K :=
          mul_le_mul hinv_ge hK_gauss (Real.exp_pos _).le (by positivity)
      _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin M))).real K' := hscale
  have h0K' : (0 : EuclideanSpace ℝ (Fin M)) ∈ K' := by
    have h0K := closedBall_subset_of_stdGaussian_real_ge hK_closed hK_conv hK_sym
      (Real.exp_pos _) hK_gauss (mem_closedBall_self (Real.exp_pos _).le)
    exact ⟨0, h0K, smul_zero θ⟩
  let μ := stdGaussian (EuclideanSpace ℝ (Fin M))
  let smallSets := Finset.univ.filter fun I : Finset (Fin M) ↦
    (I.card : ℝ) ≤ (1 / 9000 : ℝ) * (M : ℝ)
  let r_slab : ℝ := 3 * √((1 / 400 : ℝ) * (M : ℝ))
  let BadCube : Set (EuclideanSpace ℝ (Fin M)) :=
    {x | infDist x (stdCube M) < (1 / 5 : ℝ) * √(M : ℝ)}
  let BadSlab : Set (EuclideanSpace ℝ (Fin M)) :=
    ⋃ I ∈ smallSets, (cthickening r_slab (cubeFaceSlab K' I))ᶜ
  let BadNorm : Set (EuclideanSpace ℝ (Fin M)) := {x | (16 / 5 : ℝ) * √(M : ℝ) < ‖x‖}
  have hBad_meas : MeasurableSet (BadCube ∪ BadSlab ∪ BadNorm) :=
    ((isOpen_lt (continuous_infDist_pt (stdCube M)) continuous_const).measurableSet.union
      (MeasurableSet.biUnion smallSets.countable_toSet fun _ _ ↦
        isClosed_cthickening.measurableSet.compl)).union
      (isOpen_lt continuous_const continuous_norm).measurableSet
  have hBC_num : μ.real BadCube ≤ 1 / 31 := by
    refine (stdGaussian_infDist_stdCube_lt_le M).trans ?_
    calc Real.exp (-(M : ℝ) / 800) ≤ Real.exp (-30 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 31 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (30 : ℝ)])
  have hBS_num : μ.real BadSlab ≤ 1 / 5 := by
    refine (stdGaussian_quantized_badSlab_le hK'_closed hK'_conv hK'_sym hK'_gauss).trans ?_
    calc Real.exp (-(M : ℝ) / 6000) ≤ Real.exp (-4 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 5 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (4 : ℝ)])
  have hBN_num : μ.real BadNorm ≤ 1 / 12001 := by
    refine (stdGaussian_norm_gt_sixteen_fifths_sqrt_le M).trans ?_
    calc Real.exp (-(M : ℝ) / 2) ≤ Real.exp (-12000 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 12001 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (12000 : ℝ)])
  have hr_eq : r_slab = (15 / 100 : ℝ) * √(M : ℝ) := by
    dsimp [r_slab]
    rw [Real.sqrt_mul (by positivity),
      show √(1 / 400 : ℝ) = 1 / 20 by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 20)]; norm_num]
    ring
  have hgood_sub : (BadCube ∪ BadSlab ∪ BadNorm)ᶜ ⊆
      {x | (M : ℝ) / 9000 ≤
        ((tightCubeCoords
          (oracleCubePoint orc.query (dequantizeVec (quantizeVec x)))).card : ℝ)} := by
    intro x hx
    simp only [mem_compl_iff, mem_union, not_or] at hx
    obtain ⟨⟨hnc, hns⟩, hnn⟩ := hx
    let xh := dequantizeVec (quantizeVec x)
    have hq_err : ‖xh - x‖ ≤ (1 / 100 : ℝ) * √(M : ℝ) := norm_dequantizeVec_sub_le x
    have hxh_norm : ‖xh‖ ≤ 4 * √(M : ℝ) := by
      have hx_norm : ‖x‖ ≤ (16 / 5 : ℝ) * √(M : ℝ) := le_of_not_gt hnn
      have htri : ‖xh‖ ≤ ‖x‖ + ‖xh - x‖ := by
        simpa [sub_add_cancel] using norm_add_le x (xh - x)
      linarith
    have hdet := oracleCubePoint_det_and_tight hK_closed hK_conv hK_sym hK_gauss orc xh
    have hsub_t := hdet.2.2 hxh_norm
    have hcard_le : ((tightCubeCoords (nearestCubePoint K' xh)).card : ℝ) ≤
        ((tightCubeCoords (oracleCubePoint orc.query xh)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_t
    suffices hge : (1 / 9000 : ℝ) * (M : ℝ) ≤
        ((tightCubeCoords (nearestCubePoint K' xh)).card : ℝ) by
      change (M : ℝ) / 9000 ≤ _; linarith
    by_contra hlt
    let I := tightCubeCoords (nearestCubePoint K' xh)
    have hI_mem : I ∈ smallSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ I, (not_le.mp hlt).le⟩
    have hx_cth : x ∈ cthickening r_slab (cubeFaceSlab K' I) := by
      by_contra hnot; exact hns (Set.mem_iUnion₂.mpr ⟨I, hI_mem, hnot⟩)
    have hinf_x_slab : infDist x (cubeFaceSlab K' I) ≤ (15 / 100 : ℝ) * √(M : ℝ) := by
      rw [← hr_eq]
      exact ENNReal.toReal_le_of_le_ofReal (by dsimp [r_slab]; positivity)
        (mem_cthickening_iff.mp hx_cth)
    have hinf_xh_slab : infDist xh (cubeFaceSlab K' I) ≤ (16 / 100 : ℝ) * √(M : ℝ) := by
      have h1 := infDist_le_infDist_add_dist (x := xh) (y := x) (s := cubeFaceSlab K' I)
      rw [dist_eq_norm] at h1; linarith
    have hinf_xh_cube : (19 / 100 : ℝ) * √(M : ℝ) ≤ infDist xh (stdCube M) := by
      have h0 : (1 / 5 : ℝ) * √(M : ℝ) ≤ infDist x (stdCube M) := le_of_not_gt hnc
      have h1 := infDist_le_infDist_add_dist (x := x) (y := xh) (s := stdCube M)
      rw [dist_comm, dist_eq_norm] at h1; linarith
    have hproj := infDist_stdCube_le_infDist_cubeFaceSlab ⟨0, h0K', zero_mem_stdCube M⟩
      hK'_closed hK'_conv xh
    linarith [hproj.1, hproj.2]
  have hcompl_eq : μ.real (BadCube ∪ BadSlab ∪ BadNorm)ᶜ =
      1 - μ.real (BadCube ∪ BadSlab ∪ BadNorm) := by
    rw [measureReal_def, prob_compl_eq_one_sub hBad_meas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      measureReal_def]
  have hunion3 : μ.real (BadCube ∪ BadSlab ∪ BadNorm) ≤
      μ.real BadCube + μ.real BadSlab + μ.real BadNorm := by
    linarith [measureReal_union_le (BadCube ∪ BadSlab) BadNorm (μ := μ),
      measureReal_union_le BadCube BadSlab (μ := μ)]
  linarith [hBC_num, hBS_num, hBN_num, hunion3, hcompl_eq, measureReal_mono (μ := μ) hgood_sub]

/-- Deterministic list fold selecting the element maximizing a natural-valued score `f`. -/
def foldlMaxBy {α : Type*} (f : α → ℕ) (init : α) (l : List α) : α :=
  l.foldl (fun acc x ↦ if f acc < f x then x else acc) init

/-- Definitional formula for `foldlMaxBy`. -/
theorem foldlMaxBy_def {α : Type*} (f : α → ℕ) (init : α) (l : List α) :
    foldlMaxBy f init l = l.foldl (fun acc x ↦ if f acc < f x then x else acc) init := by rfl

/-- Membership and maximality specification of `foldlMaxBy`. -/
theorem foldlMaxBy_spec {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : α),
      foldlMaxBy f init l ∈ init :: l ∧
        f init ≤ f (foldlMaxBy f init l) ∧
        ∀ x ∈ l, f x ≤ f (foldlMaxBy f init l)
  | [], init => ⟨List.mem_cons_self, le_rfl, fun _ hx ↦ False.elim (List.not_mem_nil hx)⟩
  | a :: l, init => by
      rw [foldlMaxBy_def, List.foldl_cons, ← foldlMaxBy_def]
      let next := if f init < f a then a else init
      obtain ⟨hmem, hle_next, hall⟩ := foldlMaxBy_spec f l next
      have hnext_mem : next ∈ init :: a :: l := by
        dsimp [next]; split_ifs
        · exact List.mem_cons_of_mem init List.mem_cons_self
        · exact List.mem_cons_self
      have hinit_le : f init ≤ f next := by dsimp [next]; split_ifs <;> omega
      have ha_le : f a ≤ f next := by dsimp [next]; split_ifs <;> omega
      refine ⟨?_, hinit_le.trans hle_next, fun x hx ↦ ?_⟩
      · rcases List.mem_cons.mp hmem with heq | htl
        · rw [heq]; exact hnext_mem
        · exact List.mem_cons_of_mem init (List.mem_cons_of_mem a htl)
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact ha_le.trans hle_next
        · exact hall x htl

/-- Cartesian block-replication factor boosting small dimensions $1 \le m < 24000$ above $24000$. -/
def boostFactor (m : ℕ) : ℕ :=
  if m = 0 then 1 else if m < 24000 then 24000 / m + 1 else 1

/-- Definitional formula for `boostFactor`. -/
theorem boostFactor_def (m : ℕ) :
    boostFactor m = if m = 0 then 1 else if m < 24000 then 24000 / m + 1 else 1 := by rfl

/-- Boosted dimension $B_m \cdot m$. -/
def boostDim (m : ℕ) : ℕ :=
  boostFactor m * m

/-- Definitional formula for `boostDim`. -/
theorem boostDim_def (m : ℕ) : boostDim m = boostFactor m * m := by rfl

/-- Strict positivity of `boostFactor m`. -/
theorem boostFactor_pos (m : ℕ) : 0 < boostFactor m := by
  rw [boostFactor_def]
  split_ifs
  · exact Nat.one_pos
  · exact Nat.succ_pos _
  · exact Nat.one_pos

/-- Bounds $24000 \le \mathrm{boostDim}\,m \le n + 48000$ whenever $1 \le m \le n$. -/
theorem boostDim_bounds {m n : ℕ} (hm0 : 0 < m) (hmn : m ≤ n) :
    24000 ≤ boostDim m ∧ boostDim m ≤ n + 48000 := by
  rw [boostDim_def, boostFactor_def, ite_eq_right_iff.mpr fun h ↦ (hm0.ne' h).elim]
  split_ifs with hlt
  · have hdiv := Nat.div_add_mod 24000 m
    have hmod := Nat.mod_lt 24000 hm0
    have hle := Nat.div_mul_le_self 24000 m
    refine ⟨?_, ?_⟩
    · nlinarith
    · calc (24000 / m + 1) * m = 24000 / m * m + m := by ring
        _ ≤ 24000 + m := Nat.add_le_add_right hle m
        _ ≤ n + 48000 := by omega
  · simp; omega

/-- Coordinate block extraction $\mathbb{R}^{B m} \to \mathbb{R}^m$ for block
$b \in \mathrm{Fin}\,B$. -/
noncomputable def blockSlice {B m : ℕ} (b : Fin B) :
    EuclideanSpace ℝ (Fin (B * m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i ↦ z.ofLp (finProdFinEquiv (b, i)))
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }

/-- Coordinatewise evaluation of `blockSlice b z`. -/
@[simp]
theorem blockSlice_apply {B m : ℕ} (b : Fin B) (z : EuclideanSpace ℝ (Fin (B * m))) (i : Fin m) :
    (blockSlice b z).ofLp i = z.ofLp (finProdFinEquiv (b, i)) := by rfl

/-- Isometric block embedding $\mathbb{R}^m \to \mathbb{R}^{B m}$ into block
$b \in \mathrm{Fin}\,B$. -/
noncomputable def blockEmbed {B m : ℕ} (b : Fin B) (a : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (B * m)) :=
  WithLp.toLp 2 (fun j ↦
    if (finProdFinEquiv.symm j).1 = b then a.ofLp (finProdFinEquiv.symm j).2 else 0)

/-- Coordinatewise evaluation of `blockEmbed b a`. -/
@[simp]
theorem blockEmbed_apply {B m : ℕ} (b : Fin B) (a : EuclideanSpace ℝ (Fin m)) (j : Fin (B * m)) :
    (blockEmbed b a).ofLp j =
      if (finProdFinEquiv.symm j).1 = b then a.ofLp (finProdFinEquiv.symm j).2 else 0 := by rfl

private lemma inner_blockEmbed_eq {B m : ℕ} (b : Fin B) (a : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin (B * m))) :
    ⟪blockEmbed b a, z⟫ = ⟪a, blockSlice b z⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [blockEmbed_apply]
  · intro b' _ hb'; simp [blockEmbed_apply, hb']
  · intro hb; exact (hb (Finset.mem_univ b)).elim

private lemma norm_blockEmbed_sq {B m : ℕ} (b : Fin B) (a : EuclideanSpace ℝ (Fin m)) :
    ‖blockEmbed b a‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [blockEmbed_apply]
  · intro b' _ hb'; simp [blockEmbed_apply, hb']
  · intro hb; exact (hb (Finset.mem_univ b)).elim

private lemma map_blockSlice_stdGaussian {B m : ℕ} (b : Fin B) :
    (stdGaussian (EuclideanSpace ℝ (Fin (B * m)))).map (blockSlice b) =
      stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (blockSlice b).continuous.aemeasurable (by fun_prop)]
  have hinner : ∀ z : EuclideanSpace ℝ (Fin (B * m)),
      ⟪blockSlice b z, t⟫ = ⟪z, blockEmbed b t⟫ := fun z ↦ by
    rw [real_inner_comm, ← inner_blockEmbed_eq, real_inner_comm]
  have heq : (∫ z, Complex.exp (↑⟪blockSlice b z, t⟫ * Complex.I)
      ∂stdGaussian (EuclideanSpace ℝ (Fin (B * m)))) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin (B * m)))) (blockEmbed b t) := by
    rw [charFun_apply]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [hinner z])
  rw [heq, charFun_stdGaussian, charFun_stdGaussian]
  have hC : (‖blockEmbed b t‖ : ℂ) ^ 2 = (‖t‖ : ℂ) ^ 2 := by
    exact_mod_cast norm_blockEmbed_sq b t
  rw [hC]

/-- Oracle-only block-scanning separation query on $\mathbb{R}^{B m}$ for $K^{\times B}$. -/
noncomputable def blockBoostQuery {B m : ℕ}
    (qfn : EuclideanSpace ℝ (Fin m) → Option (EuclideanSpace ℝ (Fin m)))
    (q : EuclideanSpace ℝ (Fin (B * m))) : Option (EuclideanSpace ℝ (Fin (B * m))) :=
  (List.finRange B).findSome? fun b ↦ (qfn (blockSlice b q)).map (blockEmbed b)

/-- Definitional formula for `blockBoostQuery`. -/
theorem blockBoostQuery_def {B m : ℕ}
    (qfn : EuclideanSpace ℝ (Fin m) → Option (EuclideanSpace ℝ (Fin m)))
    (q : EuclideanSpace ℝ (Fin (B * m))) :
    blockBoostQuery qfn q =
      (List.finRange B).findSome? fun b ↦ (qfn (blockSlice b q)).map (blockEmbed b) := by rfl

private noncomputable def blockBoostOracle {B m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    (orc : SeparationOracle K) :
    SeparationOracle (⋂ b ∈ (Finset.univ : Finset (Fin B)), blockSlice b ⁻¹' K) where
  query := blockBoostQuery orc.query
  mem_of_none {q} hq := by
    rw [blockBoostQuery_def, List.findSome?_eq_none_iff] at hq
    refine Set.mem_iInter₂.mpr fun b _ ↦ orc.mem_of_none ?_
    exact Option.map_eq_none_iff.mp (hq b (List.mem_finRange b))
  sep_of_some {q g} hq := by
    rw [blockBoostQuery_def] at hq
    have hex : ∃ b ∈ List.finRange B, (orc.query (blockSlice b q)).map (blockEmbed b) = some g := by
      revert hq
      generalize List.finRange B = l
      induction l with
      | nil => simp
      | cons b bs ih =>
          simp only [List.findSome?_cons]
          cases hb : (orc.query (blockSlice b q)).map (blockEmbed b) with
          | none =>
              intro h; obtain ⟨b', hb', hq'⟩ := ih h
              exact ⟨b', List.mem_cons_of_mem b hb', hq'⟩
          | some val =>
              intro h; injection h with hval
              exact ⟨b, List.mem_cons_self, hb ▸ hval ▸ rfl⟩
    obtain ⟨b, _, hb_eq⟩ := hex
    obtain ⟨a, ha_eq, rfl⟩ := Option.map_eq_some_iff.mp hb_eq
    obtain ⟨ha_ne, hsep⟩ := orc.sep_of_some ha_eq
    refine ⟨fun hg0 ↦ ha_ne ?_, fun z hz ↦ ?_⟩
    · have h0 : ‖a‖ ^ 2 = 0 := by
        rw [← norm_blockEmbed_sq b a, hg0, norm_zero, zero_pow two_ne_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · rw [inner_blockEmbed_eq, inner_blockEmbed_eq]
      exact hsep _ (Set.mem_iInter₂.mp hz b (Finset.mem_univ b))

/-- Deterministic extraction of the block $b \in \mathrm{Fin}\,B$ maximizing tight $\pm 1$
coordinates. -/
noncomputable def bestBlockPoint {B m : ℕ} (hB : 0 < B)
    (z : EuclideanSpace ℝ (Fin (B * m))) : EuclideanSpace ℝ (Fin m) :=
  blockSlice (foldlMaxBy (fun b : Fin B ↦ (tightCubeCoords (blockSlice b z)).card)
    ⟨0, hB⟩ (List.finRange B)) z

/-- Definitional formula for `bestBlockPoint`. -/
theorem bestBlockPoint_def {B m : ℕ} (hB : 0 < B)
    (z : EuclideanSpace ℝ (Fin (B * m))) :
    bestBlockPoint hB z =
      blockSlice (foldlMaxBy (fun b : Fin B ↦ (tightCubeCoords (blockSlice b z)).card)
        ⟨0, hB⟩ (List.finRange B)) z := by rfl

private lemma bestBlockPoint_spec {B m : ℕ} (hB : 0 < B)
    {K' : Set (EuclideanSpace ℝ (Fin m))}
    {z : EuclideanSpace ℝ (Fin (B * m))}
    (hz : z ∈ (⋂ b ∈ (Finset.univ : Finset (Fin B)), blockSlice b ⁻¹' K') ∩ stdCube (B * m)) :
    bestBlockPoint hB z ∈ K' ∩ stdCube m ∧
      ((tightCubeCoords z).card : ℝ) ≤
        (B : ℝ) * ((tightCubeCoords (bestBlockPoint hB z)).card : ℝ) := by
  let bStar := foldlMaxBy (fun b : Fin B ↦ (tightCubeCoords (blockSlice b z)).card)
    ⟨0, hB⟩ (List.finRange B)
  have hb_max : ∀ b : Fin B,
      (tightCubeCoords (blockSlice b z)).card ≤ (tightCubeCoords (blockSlice bStar z)).card :=
    fun b ↦ (foldlMaxBy_spec (fun b' : Fin B ↦ (tightCubeCoords (blockSlice b' z)).card)
      (List.finRange B) ⟨0, hB⟩).2.2 b (List.mem_finRange b)
  have hmemK : blockSlice bStar z ∈ K' :=
    Set.mem_iInter₂.mp hz.1 bStar (Finset.mem_univ bStar)
  have hmemC : blockSlice bStar z ∈ stdCube m :=
    mem_stdCube_iff.mpr fun i ↦ mem_stdCube_iff.mp hz.2 (finProdFinEquiv (bStar, i))
  have hsum_card : (tightCubeCoords z).card =
      ∑ b : Fin B, (tightCubeCoords (blockSlice b z)).card := by
    have h1 : (tightCubeCoords z).card =
        ∑ j : Fin (B * m), if |z.ofLp j| = 1 then 1 else 0 := by
      rw [Finset.sum_boole]
      congr 1; ext j; simp [abs_eq_one_iff_mem_tightCubeCoords]
    have h2 : ∀ b : Fin B, (tightCubeCoords (blockSlice b z)).card =
        ∑ i : Fin m, if |z.ofLp (finProdFinEquiv (b, i))| = 1 then 1 else 0 := fun b ↦ by
      rw [Finset.sum_boole]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← abs_eq_one_iff_mem_tightCubeCoords, blockSlice_apply]
    rw [h1, ← Equiv.sum_comp finProdFinEquiv (fun j ↦ if |z.ofLp j| = 1 then 1 else 0),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ ↦ (h2 b).symm
  have hnat_le : (tightCubeCoords z).card ≤ B * (tightCubeCoords (blockSlice bStar z)).card := by
    rw [hsum_card]
    calc ∑ b : Fin B, (tightCubeCoords (blockSlice b z)).card
        ≤ ∑ _b : Fin B, (tightCubeCoords (blockSlice bStar z)).card :=
          Finset.sum_le_sum fun b _ ↦ hb_max b
      _ = B * (tightCubeCoords (blockSlice bStar z)).card := by simp
  rw [bestBlockPoint_def]
  exact ⟨⟨hmemK, hmemC⟩, by exact_mod_cast hnat_le⟩

/-- Quantized, block-boosted single-round translated step on $\mathbb{R}^m$ using integer seed
`qSeed : Fin D → ℤ`. -/
noncomputable def boostedTranslatedStep {m D : ℕ} (hMD : boostDim m ≤ D)
    (c : EuclideanSpace ℝ (Fin m))
    (qfn : EuclideanSpace ℝ (Fin m) → Option (EuclideanSpace ℝ (Fin m)))
    (qSeed : Fin D → ℤ) : EuclideanSpace ℝ (Fin m) :=
  translatedCubeLift c
    (bestBlockPoint (boostFactor_pos m)
      (oracleCubePoint
        (blockBoostQuery (B := boostFactor m) (diagScaleQuery (translatedShrinkVec c) qfn))
        (dequantizePrefix (boostDim_def m ▸ hMD) qSeed)))

/-- Definitional formula for `boostedTranslatedStep`. -/
theorem boostedTranslatedStep_def {m D : ℕ} (hMD : boostDim m ≤ D)
    (c : EuclideanSpace ℝ (Fin m))
    (qfn : EuclideanSpace ℝ (Fin m) → Option (EuclideanSpace ℝ (Fin m)))
    (qSeed : Fin D → ℤ) :
    boostedTranslatedStep hMD c qfn qSeed =
      translatedCubeLift c
        (bestBlockPoint (boostFactor_pos m)
          (oracleCubePoint
            (blockBoostQuery (B := boostFactor m) (diagScaleQuery (translatedShrinkVec c) qfn))
            (dequantizePrefix (boostDim_def m ▸ hMD) qSeed))) := by rfl

/-- Elementary separation-oracle evaluation bound for `boostedTranslatedStep`. -/
noncomputable def boostedTranslatedQueryBound {m D : ℕ} (hMD : boostDim m ≤ D)
    (c : EuclideanSpace ℝ (Fin m))
    (qfn : EuclideanSpace ℝ (Fin m) → Option (EuclideanSpace ℝ (Fin m)))
    (qSeed : Fin D → ℤ) : ℕ :=
  boostFactor m *
    oracleCubeQueryCount
      (blockBoostQuery (B := boostFactor m) (diagScaleQuery (translatedShrinkVec c) qfn))
      (dequantizePrefix (boostDim_def m ▸ hMD) qSeed)

/-- Definitional formula for `boostedTranslatedQueryBound`. -/
theorem boostedTranslatedQueryBound_def {m D : ℕ} (hMD : boostDim m ≤ D)
    (c : EuclideanSpace ℝ (Fin m))
    (qfn : EuclideanSpace ℝ (Fin m) → Option (EuclideanSpace ℝ (Fin m)))
    (qSeed : Fin D → ℤ) :
    boostedTranslatedQueryBound hMD c qfn qSeed =
      boostFactor m *
        oracleCubeQueryCount
          (blockBoostQuery (B := boostFactor m) (diagScaleQuery (translatedShrinkVec c) qfn))
          (dequantizePrefix (boostDim_def m ▸ hMD) qSeed) := by rfl

private lemma map_prefixProj_stdGaussian {M D : ℕ} (hMD : M ≤ D) :
    let πM : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun g ↦ WithLp.toLp 2 (fun i : Fin M ↦ g.ofLp ⟨i.1, i.2.trans_le hMD⟩)
          map_add' := fun _ _ ↦ by ext i; simp
          map_smul' := fun _ _ ↦ by ext i; simp }
    (stdGaussian (EuclideanSpace ℝ (Fin D))).map πM =
      stdGaussian (EuclideanSpace ℝ (Fin M)) := by
  intro πM
  apply Measure.ext_of_charFun
  funext t
  let ιM : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin D) := fun a ↦
    WithLp.toLp 2 (fun j : Fin D ↦ if hj : j.1 < M then a.ofLp ⟨j.1, hj⟩ else 0)
  let emb : Fin M ↪ Fin D :=
    ⟨fun i ↦ ⟨i.1, i.2.trans_le hMD⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hinner : ∀ g : EuclideanSpace ℝ (Fin D), ⟪πM g, t⟫ = ⟪g, ιM t⟫ := fun g ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have h1 : (∑ j ∈ Finset.univ.map emb, (ιM t).ofLp j * g.ofLp j) =
        ∑ j : Fin D, (ιM t).ofLp j * g.ofLp j := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      have hnot_lt : ¬ j.1 < M := fun hlt ↦
        hj_not (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [ιM, hnot_lt]
    rw [← h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (ιM t).ofLp (emb i) = t.ofLp i := by
      change (if hj : i.1 < M then t.ofLp ⟨i.1, hj⟩ else 0) = t.ofLp i
      simp only [i.2, ↓reduceDIte]
    rw [hi]; rfl
  have hnorm_sq : ‖ιM t‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : (∑ j ∈ Finset.univ.map emb, ‖(ιM t).ofLp j‖ ^ 2) =
        ∑ j : Fin D, ‖(ιM t).ofLp j‖ ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      have hnot_lt : ¬ j.1 < M := fun hlt ↦
        hj_not (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [ιM, hnot_lt]
    rw [← h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (ιM t).ofLp (emb i) = t.ofLp i := by
      change (if hj : i.1 < M then t.ofLp ⟨i.1, hj⟩ else 0) = t.ofLp i
      simp only [i.2, ↓reduceDIte]
    rw [hi]
  rw [charFun_apply, integral_map πM.continuous.aemeasurable (by fun_prop)]
  have heq : (∫ g, Complex.exp (↑⟪πM g, t⟫ * Complex.I)
      ∂stdGaussian (EuclideanSpace ℝ (Fin D))) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin D))) (ιM t) := by
    rw [charFun_apply]
    exact integral_congr_ae (.of_forall fun g ↦ by dsimp only; rw [hinner g])
  rw [heq, charFun_stdGaussian, charFun_stdGaussian]
  have hC : (‖ιM t‖ : ℂ) ^ 2 = (‖t‖ : ℂ) ^ 2 := by exact_mod_cast hnorm_sq
  rw [hC]

private lemma blockProduct_closed_conv_sym_gauss (B : ℕ) {m : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin m))} (hK'_closed : IsClosed K')
    (hK'_conv : Convex ℝ K') (hK'_sym : ∀ x ∈ K', -x ∈ K')
    (hK'_gauss : Real.exp (-(m : ℝ) / 500) ≤ (stdGaussian (EuclideanSpace ℝ (Fin m))).real K') :
    let KB : Set (EuclideanSpace ℝ (Fin (B * m))) :=
      ⋂ b ∈ (Finset.univ : Finset (Fin B)), blockSlice b ⁻¹' K'
    IsClosed KB ∧ Convex ℝ KB ∧ (∀ z ∈ KB, -z ∈ KB) ∧
      Real.exp (-(((B * m : ℕ) : ℝ)) / 500) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin (B * m)))).real KB := by
  intro KB
  refine ⟨isClosed_biInter fun b _ ↦ hK'_closed.preimage (blockSlice b).continuous,
    convex_iInter fun b ↦ convex_iInter fun _ ↦ hK'_conv.linear_preimage (blockSlice b).toLinearMap,
    fun z hz ↦ Set.mem_iInter₂.mpr fun b hb ↦ by
      change blockSlice b (-z) ∈ K'; rw [map_neg]
      exact hK'_sym _ (Set.mem_iInter₂.mp hz b hb), ?_⟩
  have hprod := stdGaussian_finset_prod_le_iInter_of_convex_symmetric
    (Finset.univ : Finset (Fin B)) (K := fun b ↦ blockSlice b ⁻¹' K')
    (fun b _ ↦ hK'_conv.linear_preimage (blockSlice b).toLinearMap)
    (fun b _ z hz ↦ by change blockSlice b (-z) ∈ K'; rw [map_neg]; exact hK'_sym _ hz)
  let μB := stdGaussian (EuclideanSpace ℝ (Fin (B * m)))
  have hreal := ENNReal.toReal_mono (measure_ne_top μB _) hprod
  rw [ENNReal.toReal_prod, ← measureReal_def] at hreal
  have hslice_eq : ∀ b : Fin B,
      μB.real (blockSlice b ⁻¹' K') =
        (stdGaussian (EuclideanSpace ℝ (Fin m))).real K' := fun b ↦ by
    dsimp [μB]
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (blockSlice b).continuous.measurable hK'_closed.measurableSet,
      map_blockSlice_stdGaussian b]
  calc Real.exp (-(((B * m : ℕ) : ℝ)) / 500)
      = (Real.exp (-(m : ℝ) / 500)) ^ B := by
          push_cast; rw [← Real.exp_nat_mul]; congr 1; ring
    _ = ∏ _b ∈ (Finset.univ : Finset (Fin B)), Real.exp (-(m : ℝ) / 500) := by simp
    _ ≤ ∏ b ∈ (Finset.univ : Finset (Fin B)), μB.real (blockSlice b ⁻¹' K') := by
        gcongr with b _; rw [hslice_eq b]; exact hK'_gauss
    _ = ∏ b ∈ (Finset.univ : Finset (Fin B)), (μB (blockSlice b ⁻¹' K')).toReal := rfl
    _ ≤ μB.real KB := hreal

/-- **Single-Draw Quantized Block-Boosted Translated Oracle Step Guarantee**:
for every $m \ge 1$ with $\mathrm{boostDim}\,m \le D$, closed convex origin-symmetric
$K \subseteq \mathbb{R}^m$ with $\gamma_m(K) \ge e^{-m / 500}$, center $c \in (-1, 1)^m$, and
arbitrary separation oracle `orc`, `boostedTranslatedStep` deterministically outputs a point in
$(c + K) \cap [-1, 1]^m$ for every integer seed `qSeed`, and its failure probability under
`quantizeVec` of $\gamma_D$ is at most $1 / 2$. -/
theorem boostedTranslatedStep_spec {m D : ℕ} (hm0 : 0 < m) (hMD : boostDim m ≤ D)
    {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-(m : ℝ) / 500) ≤ (stdGaussian (EuclideanSpace ℝ (Fin m))).real K)
    {c : EuclideanSpace ℝ (Fin m)} (hc : ∀ i : Fin m, |c.ofLp i| < 1)
    (orc : SeparationOracle K) :
    (∀ qSeed : Fin D → ℤ,
      boostedTranslatedStep hMD c orc.query qSeed ∈ (c +ᵥ K) ∩ stdCube m ∧
        boostedTranslatedStep hMD c orc.query qSeed - c ∈ K ∧
        boostedTranslatedQueryBound hMD c orc.query qSeed ≤
          boostFactor m * oracleCubeQueryBudget (boostDim m)) ∧
      ((stdGaussian (EuclideanSpace ℝ (Fin D))).map quantizeVec)
        {qSeed : Fin D → ℤ |
          ¬ ((m : ℝ) / 18000 ≤
            ((tightCubeCoords (boostedTranslatedStep hMD c orc.query qSeed)).card : ℝ))} ≤
        ENNReal.ofReal (1 / 2) := by
  let B := boostFactor m
  have hB : 0 < B := boostFactor_pos m
  have hMD' : B * m ≤ D := boostDim_def m ▸ hMD
  have hM_24000 : 24000 ≤ B * m := boostDim_def m ▸ (boostDim_bounds hm0 le_rfl).1
  let winv := translatedShrinkVec c
  have hwinv_ne : ∀ i : Fin m, winv i ≠ 0 := fun i ↦ by
    dsimp [winv]; rw [translatedShrinkVec_def]
    exact mul_ne_zero (by split_ifs <;> norm_num) (sub_pos.mpr (hc i)).ne'
  let K' := diagScale winv ⁻¹' K
  have hK'_closed : IsClosed K' := hK_closed.preimage (diagScale winv).continuous
  have hK'_conv : Convex ℝ K' := hK_conv.linear_preimage (diagScale winv).toLinearMap
  have hK'_sym : ∀ x ∈ K', -x ∈ K' := fun x hx ↦ by
    change diagScale winv (-x) ∈ K; rw [map_neg]; exact hK_sym _ hx
  have hK'_gauss : Real.exp (-(m : ℝ) / 500) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real K' := by
    have hdiag := stdGaussian_diagScale_preimage_ge hK_closed.measurableSet hK_conv hK_sym winv
    have hmax1 : ∀ i : Fin m, max 1 |winv i| = 1 := fun i ↦ by
      dsimp [winv]; rw [translatedShrinkVec_def, abs_mul]
      have hs1 : |if 0 ≤ c.ofLp i then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [hs1, one_mul, abs_of_pos (sub_pos.mpr (hc i))]
      exact max_eq_left (by linarith [abs_nonneg (c.ofLp i)])
    simp only [hmax1, Finset.prod_const_one, inv_one, one_mul] at hdiag
    exact hK_gauss.trans hdiag
  let KB : Set (EuclideanSpace ℝ (Fin (B * m))) :=
    ⋂ b ∈ (Finset.univ : Finset (Fin B)), blockSlice b ⁻¹' K'
  obtain ⟨hKB_closed, hKB_conv, hKB_sym, hKB_gauss⟩ :=
    blockProduct_closed_conv_sym_gauss B hK'_closed hK'_conv hK'_sym hK'_gauss
  let orc' : SeparationOracle K' := orc.diagScale hwinv_ne
  let orcB : SeparationOracle KB := blockBoostOracle (B := B) orc'
  have hqB_eq : orcB.query = blockBoostQuery (B := B) (diagScaleQuery winv orc.query) := by
    have h1 : orc'.query = diagScaleQuery winv orc.query :=
      funext fun q ↦ by rw [diagScaleQuery_def]; exact orc.diagScale_query hwinv_ne q
    change blockBoostQuery orc'.query = _; rw [h1]
  obtain ⟨hallB, _⟩ := oracleCubePoint_spec hKB_closed hKB_conv hKB_sym hKB_gauss orcB
  refine ⟨fun qSeed ↦ ?_, ?_⟩
  · have hz := hallB (dequantizePrefix hMD' qSeed)
    rw [hqB_eq] at hz
    obtain ⟨hw_mem, _⟩ := bestBlockPoint_spec hB hz.1
    obtain ⟨hlift_mem, hlift_diff, _⟩ := translatedCubeLift_spec hK_sym hc hw_mem
    rw [boostedTranslatedStep_def, boostedTranslatedQueryBound_def]
    refine ⟨hlift_mem, hlift_diff, ?_⟩
    have hbud : oracleCubeQueryBudget (B * m) = oracleCubeQueryBudget (boostDim m) :=
      congrArg oracleCubeQueryBudget (boostDim_def m).symm
    exact hbud ▸ Nat.mul_le_mul_left B hz.2
  · let BadQ : Set (Fin D → ℤ) :=
      {qSeed | ¬ ((m : ℝ) / 18000 ≤
        ((tightCubeCoords (boostedTranslatedStep hMD c orc.query qSeed)).card : ℝ))}
    have hBadQ_meas : MeasurableSet BadQ := (Set.to_countable BadQ).measurableSet
    rw [Measure.map_apply (measurable_quantizeVec D) hBadQ_meas]
    let πM : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin (B * m)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun g ↦ WithLp.toLp 2 (fun i : Fin (B * m) ↦ g.ofLp ⟨i.1, i.2.trans_le hMD'⟩)
          map_add' := fun _ _ ↦ by ext i; simp
          map_smul' := fun _ _ ↦ by ext i; simp }
    have hquant := stdGaussian_quantized_oracleCubePoint_ge hM_24000 hKB_closed hKB_conv
      hKB_sym hKB_gauss orcB
    rw [hqB_eq] at hquant
    let GoodM : Set (EuclideanSpace ℝ (Fin (B * m))) :=
      {x | ((B * m : ℕ) : ℝ) / 9000 ≤
        ((tightCubeCoords
          (oracleCubePoint (blockBoostQuery (B := B) (diagScaleQuery winv orc.query))
            (dequantizeVec (quantizeVec x)))).card : ℝ)}
    have hdeq_comp : ∀ g : EuclideanSpace ℝ (Fin D),
        dequantizePrefix hMD' (quantizeVec g) = dequantizeVec (quantizeVec (πM g)) := fun g ↦ by
      ext i; simp [dequantizePrefix_def, dequantizeVec_def, quantizeVec_def, πM]
    have hdisj : πM ⁻¹' GoodM ⊆ (quantizeVec ⁻¹' BadQ)ᶜ := fun g hg hbad ↦ by
      change ¬ ((m : ℝ) / 18000 ≤ _) at hbad
      apply hbad
      rw [boostedTranslatedStep_def, hdeq_comp g]
      let z := oracleCubePoint (blockBoostQuery (B := B) (diagScaleQuery winv orc.query))
        (dequantizeVec (quantizeVec (πM g)))
      have hz := hallB (dequantizeVec (quantizeVec (πM g)))
      rw [hqB_eq] at hz
      obtain ⟨hw_mem, hw_card⟩ := bestBlockPoint_spec hB hz.1
      obtain ⟨_, _, hlift_card⟩ := translatedCubeLift_spec hK_sym hc hw_mem
      have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
      have hg_card : (B : ℝ) * ((m : ℝ) / 9000) ≤ ((tightCubeCoords z).card : ℝ) := by
        have h1 : ((B * m : ℕ) : ℝ) / 9000 = (B : ℝ) * ((m : ℝ) / 9000) := by push_cast; ring
        rw [← h1]; exact hg
      have hbest_ge : (m : ℝ) / 9000 ≤ ((tightCubeCoords (bestBlockPoint hB z)).card : ℝ) :=
        le_of_mul_le_mul_left (hg_card.trans hw_card) hBR
      linarith
    have hGoodD_ge : (3 / 4 : ℝ) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin D))).real (quantizeVec ⁻¹' BadQ)ᶜ := by
      have hGoodM_meas : MeasurableSet GoodM := by
        let GoodZ : Set (Fin (B * m) → ℤ) :=
          {q | ((B * m : ℕ) : ℝ) / 9000 ≤
            ((tightCubeCoords
              (oracleCubePoint (blockBoostQuery (B := B) (diagScaleQuery winv orc.query))
                (dequantizeVec q))).card : ℝ)}
        exact (Set.to_countable GoodZ).measurableSet.preimage (measurable_quantizeVec _)
      have hmap_eq : (stdGaussian (EuclideanSpace ℝ (Fin D))).real (πM ⁻¹' GoodM) =
          (stdGaussian (EuclideanSpace ℝ (Fin (B * m)))).real GoodM := by
        have hm := map_prefixProj_stdGaussian (M := B * m) (D := D) hMD
        dsimp only at hm
        rw [← hm, measureReal_def, measureReal_def,
          Measure.map_apply πM.continuous.measurable hGoodM_meas]
      exact hquant.trans (hmap_eq.symm.trans_le (measureReal_mono hdisj))
    have hBad_measD : MeasurableSet (quantizeVec ⁻¹' BadQ) :=
      hBadQ_meas.preimage (measurable_quantizeVec D)
    have hBad_real : (stdGaussian (EuclideanSpace ℝ (Fin D))).real (quantizeVec ⁻¹' BadQ) ≤
        1 / 2 := by
      have hprob : (stdGaussian (EuclideanSpace ℝ (Fin D))).real (quantizeVec ⁻¹' BadQ)ᶜ =
          1 - (stdGaussian (EuclideanSpace ℝ (Fin D))).real (quantizeVec ⁻¹' BadQ) := by
        rw [measureReal_def, prob_compl_eq_one_sub hBad_measD,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
          measureReal_def]
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hBad_real

end QuantizedBoostedStep

end ProbabilityTheory

end
