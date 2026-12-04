module

public import PaperLib.Probability.RandomMatrix.GaussianBounds

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein

/-!
# Leave-One-Out Efron–Stein Inequality and Directional Fourth-Moment Parameters

This module establishes the leave-one-out Efron–Stein variance inequality, Lipschitz variance
contraction on `ℝ`, and structural API for the directional fourth-moment functional
`ProbabilityTheory.dirFourthMoment` and normalized quadratic-form variance functional
`ProbabilityTheory.quadFormVarParam` of finite-dimensional random vectors:

1. **Leave-one-out Efron–Stein & Lipschitz contraction**: `variance_le_sum_sub_leaveOneOut`,
   `memLp_comp_of_lipschitzWith`, `variance_comp_le_of_lipschitzWith_one`.
2. **Directional fourth-moment and quadratic-form variance parameters**: `dirFourthMoment`,
   `quadFormVarParam`, sphere-vs-ball supremum characterizations (`dirFourthMoment_eq_iSup_sphere`,
   `quadFormVarParam_eq_iSup_sphere`), homogeneous scaling inequalities
   (`integral_inner_pow_four_le_norm_pow_mul_dirFourthMoment`,
   `variance_dotProduct_mulVec_div_card_le_norm_sq_mul_quadFormVarParam`,
   `variance_dotProduct_mulVec_le_card_sq_mul_norm_sq_mul_quadFormVarParam`), and second-moment
   operator-norm bounds (`posSemidef_integral_vecMulVec`,
   `l2_opNorm_sq_integral_vecMulVec_le_dirFourthMoment`,
   `integral_norm_pow_four_le_card_sq_mul_dirFourthMoment`, `quadFormVarParam_le_dirFourthMoment`).
3. **Concrete `Fin 2` Rademacher witness**: `directionalMoments_finTwo_witness`.

## Main declarations

* `ProbabilityTheory.variance_le_sum_sub_leaveOneOut`,
  `ProbabilityTheory.memLp_comp_of_lipschitzWith`,
  `ProbabilityTheory.variance_comp_le_of_lipschitzWith_one`.
* `ProbabilityTheory.dirFourthMoment`, `ProbabilityTheory.dirFourthMoment_def`,
  `ProbabilityTheory.dirFourthMoment_zero`, `ProbabilityTheory.dirFourthMoment_nonneg`,
  `ProbabilityTheory.integral_inner_pow_four_le_dirFourthMoment`,
  `ProbabilityTheory.integral_inner_pow_four_le_norm_pow_mul_dirFourthMoment`,
  `ProbabilityTheory.dirFourthMoment_le_iff`, `ProbabilityTheory.dirFourthMoment_eq_iSup_sphere`.
* `ProbabilityTheory.quadFormVarParam`, `ProbabilityTheory.quadFormVarParam_def`,
  `ProbabilityTheory.quadFormVarParam_zero`, `ProbabilityTheory.quadFormVarParam_nonneg`,
  `ProbabilityTheory.variance_dotProduct_mulVec_div_card_le_quadFormVarParam`,
  `ProbabilityTheory.variance_dotProduct_mulVec_div_card_le_norm_sq_mul_quadFormVarParam`,
  `ProbabilityTheory.variance_dotProduct_mulVec_le_card_sq_mul_norm_sq_mul_quadFormVarParam`,
  `ProbabilityTheory.quadFormVarParam_le_iff`, `ProbabilityTheory.quadFormVarParam_eq_iSup_sphere`.
* `ProbabilityTheory.posSemidef_integral_vecMulVec`,
  `ProbabilityTheory.l2_opNorm_sq_integral_vecMulVec_le_dirFourthMoment`,
  `ProbabilityTheory.integral_norm_pow_four_le_card_sq_mul_dirFourthMoment`,
  `ProbabilityTheory.quadFormVarParam_le_dirFourthMoment`,
  `ProbabilityTheory.directionalMoments_finTwo_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Leave-one-out Efron–Stein inequality and Lipschitz variance contraction -/

section EfronSteinAndLipschitz
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_sq_of_memLp_two {f : Ω → ℝ} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ f ω ^ 2) P :=
  ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).congr
    (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs])

private lemma ofReal_integral_sq_eq_lintegral {u : Ω → ℝ} (hu : MemLp u 2 P) :
    ENNReal.ofReal (∫ y, u y ^ 2 ∂P) = ∫⁻ y, ‖u y‖ₑ ^ 2 ∂P := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_sq_of_memLp_two hu)
    (.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun _ ↦ by rw [← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow]

private lemma variance_le_integral_sub_sq [IsProbabilityMeasure P] {u : Ω → ℝ} (hu : MemLp u 2 P)
    (c : ℝ) : Var[u; P] ≤ ∫ y, (u y - c) ^ 2 ∂P := by
  set m := ∫ y, u y ∂P; have hu1 := hu.integrable one_le_two
  have hsq1 := integrable_sq_of_memLp_two (hu.sub (memLp_const m))
  have hcross := (hu1.sub (integrable_const m)).const_mul (2 * (m - c))
  have hint : ∫ y, (u y - c) ^ 2 ∂P = Var[u; P] + (m - c) ^ 2 := by
    simp_rw [show ∀ y, (u y - c) ^ 2 = ((u y - m) ^ 2 + 2 * (m - c) * (u y - m)) + (m - c) ^ 2
      from fun _ ↦ by ring]
    rw [integral_add (f := fun y ↦ (u y - m) ^ 2 + 2 * (m - c) * (u y - m))
        (g := fun _ ↦ (m - c) ^ 2) (hsq1.add hcross) (integrable_const _),
      integral_add (f := fun y ↦ (u y - m) ^ 2) (g := fun y ↦ 2 * (m - c) * (u y - m)) hsq1 hcross,
      integral_const_mul, integral_sub hu1 (integrable_const m), integral_const, probReal_univ,
      one_smul, sub_self, mul_zero, add_zero, integral_const, probReal_univ, one_smul,
      variance_eq_integral hu.aemeasurable]
  linarith [sq_nonneg (m - c)]

/-- **Leave-one-out Efron–Stein variance inequality** for mutually independent random elements. -/
theorem variance_le_sum_sub_leaveOneOut {κ : Type*} [Fintype κ] {β : κ → Type*}
    [∀ k, MeasurableSpace (β k)] [IsProbabilityMeasure P] {X : ∀ k : κ, Ω → β k}
    (hX_meas : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P) {g : (∀ k, β k) → ℝ}
    (hg_meas : Measurable g) (hg_mem : MemLp (fun ω ↦ g (fun k ↦ X k ω)) 2 P)
    {h : ∀ k : κ, (∀ j : {j : κ // j ≠ k}, β j) → ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_mem : ∀ k, MemLp (fun ω ↦ h k (fun j ↦ X j.1 ω)) 2 P) :
    Var[fun ω ↦ g (fun k ↦ X k ω); P] ≤
      ∑ k : κ, ∫ ω, (g (fun j ↦ X j ω) - h k (fun j ↦ X j.1 ω)) ^ 2 ∂P := by
  classical
  let μ : ∀ k : κ, Measure (β k) := fun k ↦ P.map (X k)
  have (k : κ) : IsProbabilityMeasure (μ k) :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas k)).mpr inferInstance
  let Φ : Ω → ∀ k, β k := fun ω k ↦ X k ω
  have hΦ : AEMeasurable Φ P := aemeasurable_pi_iff.2 hX_meas
  have hmap : P.map Φ = Measure.pi μ := hindep.map_fun_eq_pi_map hX_meas
  have hg_pi : MemLp g 2 (Measure.pi μ) :=
    hmap ▸ (memLp_map_measure_iff hg_meas.aestronglyMeasurable hΦ).mpr hg_mem
  let hk : ∀ k : κ, (∀ j, β j) → ℝ := fun k x ↦ h k (fun j ↦ x j.1)
  have hhk_meas (k : κ) : Measurable (hk k) :=
    (hh_meas k).comp (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
  have hhk_pi (k : κ) : MemLp (hk k) 2 (Measure.pi μ) :=
    hmap ▸ (memLp_map_measure_iff (hhk_meas k).aestronglyMeasurable hΦ).mpr (hh_mem k)
  rw [show Var[fun ω ↦ g (fun k ↦ X k ω); P] = Var[g; Measure.pi μ] by
    rw [show (fun ω ↦ g (fun k ↦ X k ω)) = g ∘ Φ from rfl,
      ← variance_map hg_meas.aemeasurable hΦ, hmap]]
  simp_rw [show ∀ k : κ, ∫ ω, (g (fun j ↦ X j ω) - h k (fun j ↦ X j.1 ω)) ^ 2 ∂P =
      ∫ x, (g x - hk k x) ^ 2 ∂Measure.pi μ from fun k ↦ by
    rw [← hmap]; exact (integral_map (f := fun x ↦ (g x - hk k x) ^ 2) hΦ
      (((hg_meas.sub (hhk_meas k)).pow_const 2).aestronglyMeasurable)).symm]
  have hev_le (k : κ) :
      (∫⁻ x, evariance (fun y ↦ g (Function.update x k y)) (μ k) ∂Measure.pi μ) ≤
        ENNReal.ofReal (∫ x, (g x - hk k x) ^ 2 ∂Measure.pi μ) := by
    calc (∫⁻ x, evariance (fun y ↦ g (Function.update x k y)) (μ k) ∂Measure.pi μ)
        ≤ ∫⁻ x, ∫⁻ y, ‖g (Function.update x k y) - hk k (Function.update x k y)‖ₑ ^ 2
            ∂μ k ∂Measure.pi μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [TauCeti.ae_memLp_pi_update μ k hg_pi] with x hx
          have hupd (y : β k) : hk k (Function.update x k y) = hk k x := by
            dsimp only [hk]; congr 1; ext j; exact Function.update_of_ne j.2 y x
          simp_rw [hupd]; rw [← ofReal_variance hx]
          exact (ENNReal.ofReal_le_ofReal (variance_le_integral_sub_sq hx (hk k x))).trans_eq
            (ofReal_integral_sq_eq_lintegral (hx.sub (memLp_const (hk k x))))
      _ = ∫⁻ x, ‖g x - hk k x‖ₑ ^ 2 ∂Measure.pi μ :=
          TauCeti.lintegral_pi_update μ (((hg_meas.sub (hhk_meas k)).eNorm).pow_const 2) k
      _ = ENNReal.ofReal (∫ x, (g x - hk k x) ^ 2 ∂Measure.pi μ) :=
          (ofReal_integral_sq_eq_lintegral (u := fun x ↦ g x - hk k x) (hg_pi.sub (hhk_pi k))).symm
  have hef := (TauCeti.Probability.efronStein μ hg_meas hg_pi).trans
    (Finset.sum_le_sum fun k _ ↦ hev_le k)
  rw [← ofReal_variance hg_pi, ← ENNReal.ofReal_sum_of_nonneg
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)] at hef
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).mp hef

/-- Composing a `K`-Lipschitz map on `ℝ` with an `Lᵖ` random variable preserves `MemLp`. -/
theorem memLp_comp_of_lipschitzWith [IsFiniteMeasure P] {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) {p : ℝ≥0∞} {Y : Ω → ℝ} (hY : MemLp Y p P) : MemLp (f ∘ Y) p P :=
  ((hY.norm.const_mul (K : ℝ)).add (memLp_const ‖f 0‖)).mono'
    (hf.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable) (.of_forall fun ω ↦
      (norm_le_norm_sub_add (f (Y ω)) (f 0)).trans <|
        (add_le_add (hf.norm_sub_le (Y ω) 0) le_rfl).trans_eq (by dsimp; rw [sub_zero]))

/-- **Lipschitz variance contraction**: `Var[f ∘ Y; P] ≤ Var[Y; P]` for `1`-Lipschitz `f`. -/
theorem variance_comp_le_of_lipschitzWith_one [IsProbabilityMeasure P] {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) {Y : Ω → ℝ} (hY : MemLp Y 2 P) : Var[f ∘ Y; P] ≤ Var[Y; P] := by
  have hfY := memLp_comp_of_lipschitzWith hf hY
  have hprod_eq {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
      ∫ z, ‖Z z.1 - Z z.2‖ ^ 2 ∂(P.prod P) = 2 * Var[Z; P] := by
    rw [TauCeti.integral_norm_sub_sq_prod hZ, probReal_univ, one_mul, variance_eq_sub hZ]; congr 2
    · exact integral_congr_ae (.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    · simp [Real.norm_eq_abs, sq_abs]
  have hle := integral_mono hfY.integrable_norm_sub_sq_prod hY.integrable_norm_sub_sq_prod fun z ↦
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using hf.norm_sub_le (Y z.1) (Y z.2)) 2
  rw [hprod_eq hfY, hprod_eq hY] at hle; linarith

end EfronSteinAndLipschitz

/-! ### Directional fourth-moment and quadratic-form variance parameters -/

section FourthMomentParameters
variable {Ω ι : Type*}

private abbrev sampleMat (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ := Matrix.vecMulVec v.ofLp v.ofLp

private lemma le_biSup_of_bound {α : Type*} {p : α → Prop} {f : α → ℝ} {C : ℝ} (hnn : 0 ≤ C)
    (hbd : ∀ a, p a → f a ≤ C) {a : α} (ha : p a) : f a ≤ ⨆ x, ⨆ (_ : p x), f x :=
  (le_ciSup (f := fun _ : p a ↦ f a) ⟨_, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ ha).trans
    (le_ciSup ⟨C, by rintro _ ⟨x, rfl⟩; exact Real.iSup_le (hbd x) hnn⟩ a)

private lemma real_ciSup_pos {p : Prop} (hp : p) (c : ℝ) : (⨆ (_ : p), c) = c := by
  have : Unique p := ⟨⟨hp⟩, fun _ ↦ rfl⟩; exact ciSup_unique

private lemma real_ciSup_neg {p : Prop} (hp : ¬ p) (c : ℝ) : (⨆ (_ : p), c) = 0 := by
  have : IsEmpty p := ⟨hp⟩; rw [iSup, Set.range_eq_empty, Real.sSup_empty]

private lemma iSup_ball_eq_iSup_sphere {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf_nonneg : ∀ v, 0 ≤ f v)
    (hf_scale : ∀ (c : ℝ) (u : E), 0 ≤ c → c ≤ 1 → f (c • u) ≤ f u)
    (hu₀ : ∃ u₀ : E, ‖u₀‖ = 1) (hzero_of_norm : ∀ v : E, ‖v‖ = 0 → f v = 0) :
    (⨆ (v : E) (_ : ‖v‖ ≤ 1), f v) = ⨆ (v : E) (_ : ‖v‖ = 1), f v := by
  obtain ⟨u₀, hu₀⟩ := hu₀
  let g₁ : E → ℝ := fun v ↦ ⨆ (_ : ‖v‖ = 1), f v
  let g₂ : E → ℝ := fun v ↦ ⨆ (_ : ‖v‖ ≤ 1), f v
  have hg₁_le_g₂ (v : E) : g₁ v ≤ g₂ v := by
    by_cases hv : ‖v‖ = 1
    · rw [show g₁ v = f v from real_ciSup_pos hv _, show g₂ v = f v from real_ciSup_pos hv.le _]
    · rw [show g₁ v = 0 from real_ciSup_neg hv _]; exact Real.iSup_nonneg fun _ ↦ hf_nonneg v
  have hpoint (v : E) : ∃ u : E, g₂ v ≤ g₁ u := by
    by_cases hv1 : ‖v‖ ≤ 1
    · by_cases hv0 : ‖v‖ = 0
      · refine ⟨u₀, ?_⟩; rw [show g₂ v = f v from real_ciSup_pos hv1 _, hzero_of_norm v hv0,
          show g₁ u₀ = f u₀ from real_ciSup_pos hu₀ _]; exact hf_nonneg u₀
      · let u : E := ‖v‖⁻¹ • v
        have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv0]
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv0]
        refine ⟨u, ?_⟩
        rw [show g₂ v = f v from real_ciSup_pos hv1 _,
          show g₁ u = f u from real_ciSup_pos hu _, hv_eq]
        exact hf_scale ‖v‖ u (norm_nonneg v) hv1
    · exact ⟨u₀, by rw [show g₂ v = 0 from real_ciSup_neg hv1 _]; exact
        Real.iSup_nonneg fun _ ↦ hf_nonneg u₀⟩
  have hbdd_iff : BddAbove (Set.range g₁) ↔ BddAbove (Set.range g₂) := by
    refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩⟩
    · rintro _ ⟨v, rfl⟩; obtain ⟨u, hu⟩ := hpoint v; exact hu.trans (hC ⟨u, rfl⟩)
    · rintro _ ⟨v, rfl⟩; exact (hg₁_le_g₂ v).trans (hC ⟨v, rfl⟩)
  change (⨆ v, g₂ v) = ⨆ v, g₁ v
  by_cases hbdd : BddAbove (Set.range g₁)
  · refine le_antisymm ?_ (ciSup_le fun v ↦ (hg₁_le_g₂ v).trans (le_ciSup (hbdd_iff.mp hbdd) v))
    refine ciSup_le fun v ↦ ?_; obtain ⟨u, hu⟩ := hpoint v; exact hu.trans (le_ciSup hbdd u)
  · have hbdd₂ : ¬ BddAbove (Set.range g₂) := fun h ↦ hbdd (hbdd_iff.mpr h)
    rw [iSup, iSup, Real.sSup_of_not_bddAbove hbdd₂, Real.sSup_of_not_bddAbove hbdd]

private def evalMatCLM [Fintype ι] [DecidableEq ι] (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun M ↦ by
    rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j

private def bilinMatCLM [Fintype ι] [DecidableEq ι] (u v : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.mkContinuous ⟨⟨fun A ↦ ⟪u, A.toEuclideanLin v⟫_ℝ,
    fun _ _ ↦ by simp [map_add, inner_add_right]⟩,
    fun _ _ ↦ by simp [map_smul, real_inner_smul_right]⟩ (‖u‖ * ‖v‖) fun A ↦
      (norm_inner_le_norm u _).trans <|
        (mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec v) (norm_nonneg u)).trans_eq (by ring)

private lemma integrable_matrix_of_entries [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {A : Ω → Matrix ι ι ℝ} (h : ∀ i j, Integrable (fun ω ↦ A ω i j) P) :
    Integrable A P := by
  rw [show A = fun ω ↦ ∑ i : ι, ∑ j : ι,
      A ω i j • Matrix.of fun r c ↦ if r = i then if c = j then (1 : ℝ) else 0 else 0 by
    ext ω r c; simp [Matrix.sum_apply, mul_ite]]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (h i j).smul_const _

private lemma integral_matrix_apply [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {A : Ω → Matrix ι ι ℝ} (hA : Integrable A P) (i j : ι) :
    (∫ ω, A ω ∂P) i j = ∫ ω, A ω i j ∂P := ((evalMatCLM i j).integral_comp_comm hA).symm

private lemma vecMulVec_toEuclideanLin [Fintype ι] [DecidableEq ι] (w v : EuclideanSpace ℝ ι) :
    (sampleMat w).toEuclideanLin v = ⟪w, v⟫_ℝ • w := by
  apply WithLp.ofLp_injective 2; ext i; simp only [sampleMat, Matrix.toLpLin_apply, mulVec,
    dotProduct, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply', conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_inner_le_of_norm_le_one [Fintype ι] {a x : EuclideanSpace ℝ ι} (ha : ‖a‖ ≤ 1) :
    |⟪a, x⟫_ℝ| ≤ ‖x‖ := ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm a x)).trans
  ((mul_le_mul_of_nonneg_right ha (norm_nonneg x)).trans_eq (one_mul _))

variable [MeasurableSpace Ω] [Fintype ι]

/-- **Directional fourth-moment parameter** `⨆ (e) (_ : ‖e‖ ≤ 1), ∫ ω, ⟪e, x ω⟫_ℝ ^ 4 ∂P`. -/
def dirFourthMoment (P : Measure Ω) (x : Ω → EuclideanSpace ℝ ι) : ℝ :=
  ⨆ (e : EuclideanSpace ℝ ι) (_ : ‖e‖ ≤ 1), ∫ ω, ⟪e, x ω⟫_ℝ ^ 4 ∂P

/-- Definitional unfolding of `dirFourthMoment`. -/
theorem dirFourthMoment_def (P : Measure Ω) (x : Ω → EuclideanSpace ℝ ι) :
    dirFourthMoment P x = ⨆ (e : EuclideanSpace ℝ ι) (_ : ‖e‖ ≤ 1), ∫ ω, ⟪e, x ω⟫_ℝ ^ 4 ∂P := by rfl

/-- The directional fourth moment of the zero random vector is zero. -/
@[simp] theorem dirFourthMoment_zero (P : Measure Ω) :
    dirFourthMoment P (0 : Ω → EuclideanSpace ℝ ι) = 0 := by simp [dirFourthMoment]

/-- `dirFourthMoment P x` is always nonnegative. -/
theorem dirFourthMoment_nonneg (P : Measure Ω) (x : Ω → EuclideanSpace ℝ ι) :
    0 ≤ dirFourthMoment P x :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity

/-- On a nonempty index type, `dirFourthMoment` equals the supremum over unit vectors `‖e‖ = 1`. -/
theorem dirFourthMoment_eq_iSup_sphere [Nonempty ι] (P : Measure Ω)
    (x : Ω → EuclideanSpace ℝ ι) :
    dirFourthMoment P x =
      ⨆ (e : EuclideanSpace ℝ ι) (_ : ‖e‖ = 1), ∫ ω, ⟪e, x ω⟫_ℝ ^ 4 ∂P := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rw [dirFourthMoment_def]
  refine iSup_ball_eq_iSup_sphere (fun e ↦ ∫ ω, ⟪e, x ω⟫_ℝ ^ 4 ∂P)
    (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun c u hc0 hc1 ↦ ?_)
    ⟨EuclideanSpace.single i₀ 1, by simp⟩ (fun v hv ↦ by simp [norm_eq_zero.mp hv])
  have hrew : (∫ ω, ⟪c • u, x ω⟫_ℝ ^ 4 ∂P) = c ^ 4 * ∫ ω, ⟪u, x ω⟫_ℝ ^ 4 ∂P := by
    conv_lhs => arg 2; ext ω; rw [real_inner_smul_left, mul_pow]
    exact integral_const_mul _ _
  rw [hrew]; exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ by positivity)
    (by simpa using pow_le_pow_left₀ hc0 hc1 4)

private lemma integrable_norm_pow_four {P : Measure Ω} {x : Ω → EuclideanSpace ℝ ι}
    (hx : MemLp x 4 P) : Integrable (fun ω ↦ ‖x ω‖ ^ 4) P := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    hx.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma memLp_two_norm_sq {P : Measure Ω} {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) :
    MemLp (fun ω ↦ ‖x ω‖ ^ 2) 2 P := (memLp_two_iff_integrable_sq
  ((continuous_norm.pow 2).comp_aestronglyMeasurable hx.aestronglyMeasurable)).mpr
  ((integrable_norm_pow_four hx).congr (.of_forall fun _ ↦ by simp only [Pi.pow_apply]; ring))

private lemma integrable_inner_pow_four {P : Measure Ω} {x : Ω → EuclideanSpace ℝ ι}
    (hx : MemLp x 4 P) (e : EuclideanSpace ℝ ι) : Integrable (fun ω ↦ ⟪e, x ω⟫_ℝ ^ 4) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪e, x ω⟫_ℝ ^ 4) P :=
    ((continuous_const.inner continuous_id).pow 4).comp_aestronglyMeasurable hx.aestronglyMeasurable
  refine ((integrable_norm_pow_four hx).const_mul (‖e‖ ^ 4)).mono' hm (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
  have h2 : ⟪e, x ω⟫_ℝ ^ 2 ≤ (‖e‖ * ‖x ω‖) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm e (x ω))) 2
  nlinarith [sq_nonneg (⟪e, x ω⟫_ℝ ^ 2), sq_nonneg ((‖e‖ * ‖x ω‖) ^ 2)]

/-- Under `MemLp x 4 P`, `∫ ω, ⟪e, x ω⟫_ℝ ^ 4 ∂P ≤ dirFourthMoment P x` for `‖e‖ ≤ 1`. -/
theorem integral_inner_pow_four_le_dirFourthMoment {P : Measure Ω} {x : Ω → EuclideanSpace ℝ ι}
    (hx : MemLp x 4 P) {e : EuclideanSpace ℝ ι} (he : ‖e‖ ≤ 1) :
    ∫ ω, ⟪e, x ω⟫_ℝ ^ 4 ∂P ≤ dirFourthMoment P x :=
  le_biSup_of_bound (integral_nonneg fun _ ↦ by positivity) (fun u hu ↦
    integral_mono (integrable_inner_pow_four hx u) (integrable_norm_pow_four hx) fun ω ↦ by
      have h2 : ⟪u, x ω⟫_ℝ ^ 2 ≤ ‖x ω‖ ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le_of_norm_le_one hu) 2
      nlinarith [sq_nonneg (⟪u, x ω⟫_ℝ ^ 2), sq_nonneg (‖x ω‖ ^ 2)]) he

/-- Homogeneous fourth-moment bound: under `MemLp x 4 P`,
`∫ ω, ⟪v, x ω⟫_ℝ ^ 4 ∂P ≤ ‖v‖ ^ 4 * dirFourthMoment P x`. -/
theorem integral_inner_pow_four_le_norm_pow_mul_dirFourthMoment {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) (v : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪v, x ω⟫_ℝ ^ 4 ∂P ≤ ‖v‖ ^ 4 * dirFourthMoment P x := by
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnv]
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv]
    have hscale : ∫ ω, ⟪v, x ω⟫_ℝ ^ 4 ∂P = ‖v‖ ^ 4 * ∫ ω, ⟪u, x ω⟫_ℝ ^ 4 ∂P := by
      conv_lhs => arg 2; ext ω; rw [hv_eq, real_inner_smul_left, mul_pow]
      exact integral_const_mul _ _
    rw [hscale]
    exact mul_le_mul_of_nonneg_left (integral_inner_pow_four_le_dirFourthMoment hx hu.le)
      (pow_nonneg (norm_nonneg v) 4)

/-- Under `MemLp x 4 P` and `0 ≤ C`, `dirFourthMoment P x ≤ C` iff all `‖e‖ ≤ 1` satisfy it. -/
theorem dirFourthMoment_le_iff {P : Measure Ω} {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P)
    {C : ℝ} (hC : 0 ≤ C) :
    dirFourthMoment P x ≤ C ↔ ∀ e : EuclideanSpace ℝ ι, ‖e‖ ≤ 1 → ∫ ω, ⟪e, x ω⟫_ℝ ^ 4 ∂P ≤ C :=
  ⟨fun h _ he ↦ (integral_inner_pow_four_le_dirFourthMoment hx he).trans h,
   fun h ↦ Real.iSup_le (fun e ↦ Real.iSup_le (h e) hC) hC⟩

/-- **Normalized quadratic-form variance parameter** `⨆ (B) (_ : ‖B‖ ≤ 1), Var[xᵀ B x / d; P]`. -/
def quadFormVarParam [DecidableEq ι] (P : Measure Ω) (x : Ω → EuclideanSpace ℝ ι) : ℝ :=
  ⨆ (B : Matrix ι ι ℝ) (_ : ‖B‖ ≤ 1),
    Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ); P]

/-- Definitional unfolding of `quadFormVarParam`. -/
theorem quadFormVarParam_def [DecidableEq ι] (P : Measure Ω) (x : Ω → EuclideanSpace ℝ ι) :
    quadFormVarParam P x = ⨆ (B : Matrix ι ι ℝ) (_ : ‖B‖ ≤ 1),
      Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ); P] := by rfl

/-- The normalized quadratic-form variance parameter of the zero random vector is zero. -/
@[simp] theorem quadFormVarParam_zero [DecidableEq ι] (P : Measure Ω) :
    quadFormVarParam P (0 : Ω → EuclideanSpace ℝ ι) = 0 := by
  simp [quadFormVarParam, show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl]

/-- `quadFormVarParam P x` is always nonnegative. -/
theorem quadFormVarParam_nonneg [DecidableEq ι] (P : Measure Ω) (x : Ω → EuclideanSpace ℝ ι) :
    0 ≤ quadFormVarParam P x :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ variance_nonneg _ P

/-- On a nonempty index type, `quadFormVarParam` equals the supremum over `‖B‖ = 1`. -/
theorem quadFormVarParam_eq_iSup_sphere [DecidableEq ι] [Nonempty ι] (P : Measure Ω)
    (x : Ω → EuclideanSpace ℝ ι) :
    quadFormVarParam P x = ⨆ (B : Matrix ι ι ℝ) (_ : ‖B‖ = 1),
      Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ); P] := by
  rw [quadFormVarParam_def]
  have hzero_q (B : Matrix ι ι ℝ) (hB : B = 0) :
      Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ); P] = 0 := by
    have hz : (fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ)) = 0 := by
      ext ω; simp [hB]
    rw [hz, variance_zero]
  refine iSup_ball_eq_iSup_sphere
    (fun B ↦ Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ); P])
    (fun _ ↦ variance_nonneg _ P) (fun c U hc0 hc1 ↦ ?_)
    ⟨1, norm_one⟩ (fun B hB ↦ hzero_q B (norm_eq_zero.mp hB))
  have hfun : (fun ω ↦ (x ω).ofLp ⬝ᵥ ((c • U) *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ)) =
      fun ω ↦ c * ((x ω).ofLp ⬝ᵥ (U *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ)) := by
    ext ω; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
  rw [hfun, variance_const_mul]
  exact mul_le_of_le_one_left (variance_nonneg _ P) (by simpa using pow_le_pow_left₀ hc0 hc1 2)

private lemma abs_dotProduct_mulVec_le [DecidableEq ι] (B : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : |v.ofLp ⬝ᵥ (B *ᵥ v.ofLp)| ≤ ‖B‖ * ‖v‖ ^ 2 := by
  rw [show v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) = ⟪v, B.toEuclideanLin v⟫_ℝ by
      rw [PiLp.inner_apply]; simp [Matrix.toLpLin_apply, dotProduct, mulVec, mul_comm],
    ← Real.norm_eq_abs]
  exact ((norm_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left (B.l2_opNorm_mulVec v)
    (norm_nonneg v))).trans_eq (by ring)

private lemma memLp_two_dotProduct_mulVec {P : Measure Ω} {x : Ω → EuclideanSpace ℝ ι}
    (hx : MemLp x 4 P) (B : Matrix ι ι ℝ) :
    MemLp (fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp)) 2 P := by
  classical
  have hm := (show Continuous fun v : EuclideanSpace ℝ ι ↦ v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) by
    simp only [dotProduct, mulVec]; fun_prop).comp_aestronglyMeasurable hx.aestronglyMeasurable
  exact ((memLp_two_norm_sq hx).const_mul ‖B‖).mono' hm (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact abs_dotProduct_mulVec_le B (x ω))

private lemma variance_dotProduct_mulVec_div_card_le_norm_pow_four [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) {B : Matrix ι ι ℝ}
    (hB : ‖B‖ ≤ 1) :
    Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ); P] ≤
      (∫ ω, ‖x ω‖ ^ 4 ∂P) / (Fintype.card ι : ℝ) ^ 2 := by
  have hq : MemLp (fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ)) 2 P :=
    ((memLp_two_dotProduct_mulVec hx B).const_mul (Fintype.card ι : ℝ)⁻¹).ae_eq
      (.of_forall fun ω ↦ by dsimp only; rw [div_eq_mul_inv, mul_comm])
  have hvar := variance_le_integral_sub_sq hq 0; simp only [sub_zero] at hvar
  exact hvar.trans <| (integral_mono (integrable_sq_of_memLp_two hq)
      ((integrable_norm_pow_four hx).div_const _) fun ω ↦ by
        rw [div_pow]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have habs := (abs_dotProduct_mulVec_le B (x ω)).trans
          ((mul_le_mul_of_nonneg_right hB (sq_nonneg _)).trans_eq (one_mul _))
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)).trans_eq
      (integral_div _ _)

/-- For `MemLp x 4 P` and `‖B‖ ≤ 1`, `Var[xᵀ B x / card ι; P] ≤ quadFormVarParam P x`. -/
theorem variance_dotProduct_mulVec_div_card_le_quadFormVarParam [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) {B : Matrix ι ι ℝ}
    (hB : ‖B‖ ≤ 1) :
    Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ); P] ≤
      quadFormVarParam P x := le_biSup_of_bound (p := fun A : Matrix ι ι ℝ ↦ ‖A‖ ≤ 1)
  (f := fun A ↦ Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (A *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ); P])
  (div_nonneg (integral_nonneg fun _ ↦ by positivity) (sq_nonneg _))
  (fun _ ↦ variance_dotProduct_mulVec_div_card_le_norm_pow_four hx) hB

/-- Homogeneous normalized quadratic-form variance bound: under `MemLp x 4 P`,
`Var[xᵀ B x / card ι; P] ≤ ‖B‖ ^ 2 * quadFormVarParam P x`. -/
theorem variance_dotProduct_mulVec_div_card_le_norm_sq_mul_quadFormVarParam [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P)
    (B : Matrix ι ι ℝ) :
    Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ); P] ≤
      ‖B‖ ^ 2 * quadFormVarParam P x := by
  by_cases hB0 : ‖B‖ = 0
  · have hz : (fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ)) = 0 := by
      ext ω; simp [norm_eq_zero.mp hB0]
    rw [hz, variance_zero, hB0, zero_pow two_ne_zero, zero_mul]
  · let U : Matrix ι ι ℝ := ‖B‖⁻¹ • B
    have hU : ‖U‖ = 1 := by simp [U, norm_smul, inv_mul_cancel₀ hB0]
    have hB_eq : B = ‖B‖ • U := by simp [U, smul_smul, mul_inv_cancel₀ hB0]
    have hfun : (fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ)) =
        fun ω ↦ ‖B‖ * ((x ω).ofLp ⬝ᵥ (U *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ)) := by
      ext ω; conv_lhs => rw [hB_eq]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
    rw [hfun, variance_const_mul]
    exact mul_le_mul_of_nonneg_left
      (variance_dotProduct_mulVec_div_card_le_quadFormVarParam hx hU.le) (sq_nonneg ‖B‖)

/-- Unnormalized quadratic-form variance bound: under `MemLp x 4 P` on a probability space,
`Var[xᵀ B x; P] ≤ (card ι) ^ 2 * ‖B‖ ^ 2 * quadFormVarParam P x`. -/
theorem variance_dotProduct_mulVec_le_card_sq_mul_norm_sq_mul_quadFormVarParam [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P)
    (B : Matrix ι ι ℝ) :
    Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp); P] ≤
      (Fintype.card ι : ℝ) ^ 2 * ‖B‖ ^ 2 * quadFormVarParam P x := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have hz : (fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp)) = 0 := by ext ω; simp [dotProduct]
    rw [hz, variance_zero, h0]; simp
  · have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hrew : (fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp)) =
        fun ω ↦ (Fintype.card ι : ℝ) *
          ((x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ)) := by
      ext ω; exact (mul_div_cancel₀ _ hd).symm
    rw [hrew, variance_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (variance_dotProduct_mulVec_div_card_le_norm_sq_mul_quadFormVarParam hx B) (sq_nonneg _)

/-- Under `MemLp x 4 P` and `0 ≤ C`, `quadFormVarParam P x ≤ C` iff all `‖B‖ ≤ 1` satisfy it. -/
theorem quadFormVarParam_le_iff [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) {C : ℝ} (hC : 0 ≤ C) :
    quadFormVarParam P x ≤ C ↔
      ∀ B : Matrix ι ι ℝ, ‖B‖ ≤ 1 →
        Var[fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp) / (Fintype.card ι : ℝ); P] ≤ C :=
  ⟨fun h _ hB ↦ (variance_dotProduct_mulVec_div_card_le_quadFormVarParam hx hB).trans h,
   fun h ↦ Real.iSup_le (fun B ↦ Real.iSup_le (h B) hC) hC⟩

private lemma memLp_coord {P : Measure Ω} {p : ℝ≥0∞} {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x p P)
    (i : ι) : MemLp (fun ω ↦ (x ω).ofLp i) p P :=
  hx.norm.mono' ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hx.aestronglyMeasurable)
    (.of_forall fun ω ↦ PiLp.norm_apply_le (x ω) i)

private lemma integrable_vecMulVec_of_memLp_two [DecidableEq ι] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 2 P) : Integrable (fun ω ↦ sampleMat (x ω)) P :=
  integrable_matrix_of_entries fun i j ↦ (memLp_coord hx i).integrable_mul (memLp_coord hx j)

private lemma inner_integral_vecMulVec_eq [DecidableEq ι] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 2 P) (e : EuclideanSpace ℝ ι) :
    ⟪e, (∫ ω, sampleMat (x ω) ∂P).toEuclideanLin e⟫_ℝ = ∫ ω, ⟪e, x ω⟫_ℝ ^ 2 ∂P := by
  rw [show ⟪e, (∫ ω, sampleMat (x ω) ∂P).toEuclideanLin e⟫_ℝ =
      ∫ ω, bilinMatCLM e e (sampleMat (x ω)) ∂P from
    ((bilinMatCLM e e).integral_comp_comm (integrable_vecMulVec_of_memLp_two hx)).symm]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change ⟪e, (sampleMat (x ω)).toEuclideanLin e⟫_ℝ = ⟪e, x ω⟫_ℝ ^ 2
  rw [vecMulVec_toEuclideanLin, real_inner_smul_right, real_inner_comm (x ω) e, sq]

/-- The second-moment matrix `∫ ω, vecMulVec (x ω) (x ω) ∂P` of `x ∈ L²(P)` is PSD. -/
theorem posSemidef_integral_vecMulVec [DecidableEq ι] {P : Measure Ω} {x : Ω → EuclideanSpace ℝ ι}
    (hx : MemLp x 2 P) : (∫ ω, Matrix.vecMulVec (x ω).ofLp (x ω).ofLp ∂P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial,
      integral_matrix_apply (integrable_vecMulVec_of_memLp_two hx), sampleMat,
      Matrix.vecMulVec_apply, mul_comm]) fun v ↦ ?_
  rw [show star v ⬝ᵥ ((∫ ω, sampleMat (x ω) ∂P) *ᵥ v) =
      ⟪WithLp.toLp 2 v, (∫ ω, sampleMat (x ω) ∂P).toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ by
      rw [PiLp.inner_apply]; simp [Matrix.toLpLin_apply, dotProduct, mulVec, mul_comm],
    inner_integral_vecMulVec_eq hx _]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For `x ∈ L⁴(P)` on a probability space, `‖E[x xᵀ]‖ ^ 2 ≤ dirFourthMoment P x`. -/
theorem l2_opNorm_sq_integral_vecMulVec_le_dirFourthMoment [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) :
    ‖∫ ω, Matrix.vecMulVec (x ω).ofLp (x ω).ofLp ∂P‖ ^ 2 ≤ dirFourthMoment P x := by
  have hx2 : MemLp x 2 P := hx.mono_exponent (by norm_num)
  set S := ∫ ω, sampleMat (x ω) ∂P; have hS : S.PosSemidef := posSemidef_integral_vecMulVec hx2
  have hnorm_le : ‖S‖ ≤ Real.sqrt (dirFourthMoment P x) := by
    conv_lhs => rw [hS.isHermitian.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ ?_
    let e := hS.isHermitian.eigenvectorBasis j
    have he_norm : ‖e‖ = 1 := hS.isHermitian.eigenvectorBasis.norm_eq_one j
    have hSe : S.toEuclideanLin e = (hS.isHermitian.eigenvalues j) • e :=
      WithLp.ofLp_injective 2 <| by
        simpa only [toLpLin_apply, WithLp.ofLp_smul, e] using
          hS.isHermitian.mulVec_eigenvectorBasis j
    have heig_eq : hS.isHermitian.eigenvalues j = ∫ ω, ⟪e, x ω⟫_ℝ ^ 2 ∂P := by
      have h := inner_integral_vecMulVec_eq hx2 e
      rwa [hSe, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one] at h
    have hsq_mem : MemLp (fun ω ↦ ⟪e, x ω⟫_ℝ ^ 2) 2 P :=
      (memLp_two_iff_integrable_sq (((continuous_const.inner continuous_id).pow 2)
        |>.comp_aestronglyMeasurable hx.aestronglyMeasurable)).mpr
        ((integrable_inner_pow_four hx e).congr (.of_forall fun _ ↦ by simp [Pi.pow_apply]; ring))
    have hle : hS.isHermitian.eigenvalues j ≤ Real.sqrt (dirFourthMoment P x) :=
      heig_eq ▸ (MeasureTheory.integral_le_sqrt_integral_sq hsq_mem).trans <|
        (Real.sqrt_le_sqrt <| le_of_eq <| integral_congr_ae (.of_forall fun _ ↦ by ring)).trans <|
          Real.sqrt_le_sqrt (integral_inner_pow_four_le_dirFourthMoment hx he_norm.le)
    simpa [Real.norm_of_nonneg (hS.eigenvalues_nonneg j)] using hle
  exact (pow_le_pow_left₀ (norm_nonneg S) hnorm_le 2).trans_eq
    (Real.sq_sqrt (dirFourthMoment_nonneg P x))

/-- For `x ∈ L⁴(P)`, `∫ ω, ‖x ω‖ ^ 4 ∂P ≤ (card ι) ^ 2 * dirFourthMoment P x`. -/
theorem integral_norm_pow_four_le_card_sq_mul_dirFourthMoment {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) :
    ∫ ω, ‖x ω‖ ^ 4 ∂P ≤ (Fintype.card ι : ℝ) ^ 2 * dirFourthMoment P x := by
  classical
  let e : ι → EuclideanSpace ℝ ι := fun i ↦ EuclideanSpace.single i 1
  have hpt (ω : Ω) : ‖x ω‖ ^ 4 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ⟪e i, x ω⟫_ℝ ^ 4 := by
    have hnorm_sq : ‖x ω‖ ^ 2 = ∑ i : ι, ⟪e i, x ω⟫_ℝ ^ 2 := (EuclideanSpace.norm_sq_eq _).trans <|
      Finset.sum_congr rfl fun i _ ↦ by
        simp [e, EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ⟪e i, x ω⟫_ℝ ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    exact (show ‖x ω‖ ^ 4 = (∑ i : ι, ⟪e i, x ω⟫_ℝ ^ 2) ^ 2 by rw [← hnorm_sq]; ring) ▸
      hcs.trans_eq (by congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  refine (integral_mono (integrable_norm_pow_four hx)
    ((integrable_finsetSum _ fun i _ ↦
      integrable_inner_pow_four hx (e i)).const_mul _) hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum (f := fun i ω ↦ ⟪e i, x ω⟫_ℝ ^ 4) _
    fun i _ ↦ integrable_inner_pow_four hx (e i)]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    integral_inner_pow_four_le_dirFourthMoment hx (by simp [e, PiLp.norm_single]))
    (Nat.cast_nonneg _)).trans_eq (by simp [Finset.sum_const]; ring)

/-- On a probability space, for `x ∈ L⁴(P)`, `quadFormVarParam P x ≤ dirFourthMoment P x`. -/
theorem quadFormVarParam_le_dirFourthMoment [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) :
    quadFormVarParam P x ≤ dirFourthMoment P x := by
  rw [quadFormVarParam_le_iff hx (dirFourthMoment_nonneg P x)]; intro B hB
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp only [h0, Nat.cast_zero, div_zero]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, variance_zero]; exact dirFourthMoment_nonneg P x
  · exact (variance_dotProduct_mulVec_div_card_le_norm_pow_four hx hB).trans <|
      (div_le_div_of_nonneg_right (integral_norm_pow_four_le_card_sq_mul_dirFourthMoment hx)
        (sq_nonneg _)).trans_eq (mul_div_cancel_left₀ _ (pow_ne_zero 2 (Nat.cast_pos.mpr hpos).ne'))

end FourthMomentParameters

/-! ### Concrete `Fin 2` Rademacher witness -/

/-- **Concrete `Fin 2` Rademacher witness** realizing `dirFourthMoment = 2` and
`quadFormVarParam = 1` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem directionalMoments_finTwo_witness :
    ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ)
      (Y : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      MemLp Y 4 μ ∧ dirFourthMoment μ Y = 2 ∧ quadFormVarParam μ Y = 1 := by
  obtain ⟨_, ⟨μ, _, Y, B', hY_indep, hY_mem, hY_mean, hY_4, hB'_norm, hvar_eq, _⟩⟩ :=
    gaussianBounds_finTwo_witness
  have hY_mem4 : MemLp Y 4 μ := MemLp.of_discrete
  have hM_le : dirFourthMoment μ Y ≤ 2 :=
    (dirFourthMoment_le_iff hY_mem4 (by norm_num)).mpr fun e he ↦ by
      by_cases he0 : e = 0; · simp [he0]
      have hpos := norm_pos_iff.mpr he0; let u : EuclideanSpace ℝ (Fin 2) := ‖e‖⁻¹ • e
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      simp_rw [show ∀ y, ⟪e, Y y⟫_ℝ ^ 4 = ‖e‖ ^ 4 * ⟪u, Y y⟫_ℝ ^ 4 from fun y ↦ by
        conv_lhs => rw [show e = ‖e‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']]
        rw [real_inner_smul_left, mul_pow], integral_const_mul]
      exact (mul_le_mul (by simpa only [one_pow] using pow_le_pow_left₀ hpos.le he 4)
        (hY_4 u hu) (integral_nonneg fun _ ↦ by positivity) zero_le_one).trans_eq (one_mul 2)
  have hν_eq : quadFormVarParam μ Y = 1 := le_antisymm
    ((quadFormVarParam_le_iff hY_mem4 zero_le_one).mpr fun B hB ↦ by
      have hbd := variance_dotProduct_mulVec_div_card_le_of_indepFun
        (by decide : 2 ≤ Fintype.card (Fin 2)) hY_indep hY_mem hY_mean (by norm_num : (0 : ℝ) ≤ 2)
        hY_4 hB
      simpa only [Fintype.card_fin, Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0)] using hbd)
    (by simpa only [Fintype.card_fin, Nat.cast_ofNat, hvar_eq] using
      variance_dotProduct_mulVec_div_card_le_quadFormVarParam hY_mem4 hB'_norm)
  have hM_eq : dirFourthMoment μ Y = 2 := le_antisymm hM_le <| by
    have hB_ge := variance_dotProduct_mulVec_div_card_le_of_indepFun (by decide) hY_indep hY_mem
      hY_mean (dirFourthMoment_nonneg μ Y)
      (fun e he ↦ integral_inner_pow_four_le_dirFourthMoment hY_mem4 he.le) hB'_norm
    simp only [Fintype.card_fin, Nat.cast_ofNat, hvar_eq] at hB_ge; linarith
  exact ⟨μ, inferInstance, Y, hY_mem4, hM_eq, hν_eq⟩

end ProbabilityTheory
