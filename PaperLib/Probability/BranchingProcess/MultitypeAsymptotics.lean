module

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.Probability.BranchingProcess.MultitypeLimit

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Full-Vector Kesten–Stigum Asymptotics and Exponential Maximal Tail Bounds

Builds on `PaperLib.Probability.BranchingProcess.MultitypeLimit` and
`PaperLib.LinearAlgebra.Matrix.PerronPrimitive` to establish the full-vector asymptotic and
exponential tail theory of bounded-offspring multitype stochastic substitution processes:

1. **Full-vector Kesten–Stigum asymptotics**: `ae_tendsto_div_pow`, `ae_tendsto_sum_div_pow`, and
   `ae_exists_sum_between` for primitive supercritical offspring mean matrices.
2. **Uniform exponential maximal tail**:
   `exists_exp_maximal_tail_of_isStochasticSubstitutionProcess`
   bounds `μ.real {ω | ∃ t, lam < substMartingale α r ρ t ω} ≤ C * exp (-θ * lam)`.
3. **Concrete `Fin 2` witness**: `witness_fin2_kesten_stigum`.

## Main declarations

- `ProbabilityTheory.ae_tendsto_div_pow`, `ProbabilityTheory.ae_tendsto_sum_div_pow`,
  `ProbabilityTheory.ae_exists_sum_between`
- `ProbabilityTheory.exists_exp_maximal_tail_of_isStochasticSubstitutionProcess`
- `ProbabilityTheory.witness_fin2_kesten_stigum`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Full-vector Kesten–Stigum asymptotics -/

section FullVectorKestenStigum

private noncomputable def stepMaxVar {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (w : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    ∑ m, (p i m).toReal * ((∑ l, (offspring i m l : ℝ) * w l) -
      ∑ m', (p i m').toReal * ∑ l, (offspring i m' l : ℝ) * w l) ^ 2

private lemma stepMaxVar_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (w : ι → ℝ) :
    0 ≤ stepMaxVar p offspring w := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_trans (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    (Finset.le_sup' (fun i ↦ ∑ m, (p i m).toReal * ((∑ l, (offspring i m l : ℝ) * w l) -
      ∑ m', (p i m').toReal * ∑ l, (offspring i m' l : ℝ) * w l) ^ 2) (Finset.mem_univ i₀))

private lemma tendsto_zero_of_lintegral_tsum_sq_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (d : ℕ → Ω → ℝ) (hdm : ∀ t, Measurable (d t))
    (hd_int : ∀ t, Integrable (fun ω ↦ (d t ω) ^ 2) μ)
    {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hint : ∀ t, ∫ ω, (d t ω) ^ 2 ∂μ ≤ C * q ^ t) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ d t ω) atTop (𝓝 0) := by
  have htsum_ne_top : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal ((d t ω) ^ 2) ∂μ) ≠ ⊤ := by
    have hmeas (t : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal ((d t ω) ^ 2)) μ :=
      (ENNReal.measurable_ofReal.comp ((hdm t).pow_const 2)).aemeasurable
    rw [lintegral_tsum hmeas]
    have hle_t (t : ℕ) : ∫⁻ ω, ENNReal.ofReal ((d t ω) ^ 2) ∂μ ≤ ENNReal.ofReal (C * q ^ t) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hd_int t) (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hint t)
    have hsum : Summable fun t : ℕ ↦ C * q ^ t := (summable_geometric_of_lt_one hq0 hq1).mul_left C
    have hlt : ∑' t : ℕ, ∫⁻ ω, ENNReal.ofReal ((d t ω) ^ 2) ∂μ ≤
        ENNReal.ofReal (∑' t : ℕ, C * q ^ t) :=
      (tsum_le_tsum hle_t).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg hC (pow_nonneg hq0 t)) hsum).symm
    exact (lt_of_le_of_lt hlt ENNReal.ofReal_lt_top).ne
  have hm_tsum : Measurable fun ω ↦ ∑' t : ℕ, ENNReal.ofReal ((d t ω) ^ 2) :=
    Measurable.tsum fun t ↦ ENNReal.measurable_ofReal.comp ((hdm t).pow_const 2)
  filter_upwards [ae_lt_top hm_tsum htsum_ne_top] with ω hω
  have hsumm : Summable fun t : ℕ ↦ (d t ω) ^ 2 := by
    have h1 := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)
    rwa [show (fun t : ℕ ↦ (Real.toNNReal ((d t ω) ^ 2) : ℝ)) = fun t ↦ (d t ω) ^ 2 from
      funext fun t ↦ Real.coe_toNNReal _ (sq_nonneg _)] at h1
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      hsumm.tendsto_atTop_zero.sqrt)

private lemma tendsto_inv_pow_smul_pow_eq_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPrimitive) {r l : ι → ℝ} (hr : ∀ i, 0 < r i)
    {ρ : ℝ} (hρ : 0 < ρ) (hAr : A *ᵥ r = ρ • r) (hlA : l ᵥ* A = ρ • l) (hlr : l ⬝ᵥ r = 1) :
    (∀ i, 0 < l i) ∧
      Tendsto (fun k : ℕ ↦ (ρ⁻¹ ^ k) • A ^ k) atTop (𝓝 (Matrix.vecMulVec r l)) := by
  obtain ⟨r', l', _, hr', hl', _, hAr', hl'A, hlim⟩ :=
    Matrix.exists_perronProjection_of_isPrimitive hA
  have hroot : Matrix.perronRoot A = ρ :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hA.isIrreducible hρ.le hr hAr
  rw [hroot] at hlim
  have hpow_r (k : ℕ) : (ρ⁻¹ ^ k • A ^ k) *ᵥ r = r := by
    have hmul : A ^ k *ᵥ r = ρ ^ k • r := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hAr, Matrix.mulVec_smul, ih, smul_smul, mul_comm,
          pow_succ]
    rw [Matrix.smul_mulVec, hmul, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hρ.ne'),
      one_smul]
  have hpow_l (k : ℕ) : l ᵥ* (ρ⁻¹ ^ k • A ^ k) = l := by
    have hmul : l ᵥ* A ^ k = ρ ^ k • l := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.vecMul_vecMul, hlA, Matrix.smul_vecMul, ih, smul_smul, mul_comm,
          pow_succ]
    rw [Matrix.vecMul_smul, hmul, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hρ.ne'),
      one_smul]
  have hcont_r : Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ r := by fun_prop
  have hcont_l : Continuous fun M : Matrix ι ι ℝ ↦ l ᵥ* M := by fun_prop
  have hlim_r : Tendsto (fun k : ℕ ↦ (ρ⁻¹ ^ k • A ^ k) *ᵥ r) atTop (𝓝 r) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ r) atTop (𝓝 r)).congr fun k ↦ (hpow_r k).symm
  have hlim_l : Tendsto (fun k : ℕ ↦ l ᵥ* (ρ⁻¹ ^ k • A ^ k)) atTop (𝓝 l) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ l) atTop (𝓝 l)).congr fun k ↦ (hpow_l k).symm
  have hvr : Matrix.vecMulVec r' l' *ᵥ r = r :=
    tendsto_nhds_unique ((hcont_r.tendsto _).comp hlim) hlim_r
  have hvl : l ᵥ* Matrix.vecMulVec r' l' = l :=
    tendsto_nhds_unique ((hcont_l.tendsto _).comp hlim) hlim_l
  have hr_eq : (l' ⬝ᵥ r) • r' = r := by
    ext i
    calc ((l' ⬝ᵥ r) • r') i = ∑ j, (r' i * l' j) * r j := by
          simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = r i := congrFun hvr i
  have hl_eq : (l ⬝ᵥ r') • l' = l := by
    ext j
    calc ((l ⬝ᵥ r') • l') j = ∑ i, l i * (r' i * l' j) := by
          simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = l j := congrFun hvl j
  have hdot1 : (l' ⬝ᵥ r) * (l ⬝ᵥ r') = 1 := by
    calc (l' ⬝ᵥ r) * (l ⬝ᵥ r') = l ⬝ᵥ ((l' ⬝ᵥ r) • r') := by rw [dotProduct_smul, smul_eq_mul]
      _ = l ⬝ᵥ r := by rw [hr_eq]
      _ = 1 := hlr
  have hpos1 : 0 < l' ⬝ᵥ r :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hl' i) (hr i)) Finset.univ_nonempty
  have hpos2 : 0 < l ⬝ᵥ r' := pos_of_mul_pos_right (hdot1.symm ▸ zero_lt_one) hpos1.le
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [← hl_eq]; exact mul_pos hpos2 (hl' j)
  · have hmat_eq : Matrix.vecMulVec r l = Matrix.vecMulVec r' l' := by
      ext i j
      calc r i * l j = ((l' ⬝ᵥ r) * r' i) * ((l ⬝ᵥ r') * l' j) := by
            conv_lhs => rw [← hr_eq, ← hl_eq]
            rfl
        _ = ((l' ⬝ᵥ r) * (l ⬝ᵥ r')) * (r' i * l' j) := by ring
        _ = r' i * l' j := by rw [hdot1, one_mul]
    rwa [hmat_eq]

private lemma ae_tendsto_sub_mulVec_div_pow_zero {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : offspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) (j : ι) (k : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦
      ((∑ i, (α (t + k) ω i : ℝ) * (Pi.single j (1 : ℝ) : ι → ℝ) i) -
        ∑ i, (α t ω i : ℝ) *
          ((offspringMeanMatrix p offspring ^ k) *ᵥ (Pi.single j (1 : ℝ))) i) /
        ρ ^ (t + k)) atTop (𝓝 0) := by
  set M := offspringMeanMatrix p offspring
  set e : ι → ℝ := Pi.single j (1 : ℝ)
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ := hL2.integrable one_le_two
  set rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
  set W0 : ℝ := ∫ ω, substMartingale α r ρ 0 ω ∂μ
  have hW0_nn : 0 ≤ W0 :=
    integral_nonneg fun ω ↦ substMartingale_nonneg α (fun i ↦ (hr i).le) hρ0.le 0 ω
  set Ck : ℝ := (k : ℝ) * ∑ s ∈ Finset.range k,
    stepMaxVar p offspring (M ^ (k - (s + 1)) *ᵥ e) * (rmin⁻¹ * ρ ^ s * W0) / (ρ ^ (2 * k))
  have hCk_nn : 0 ≤ Ck := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun s _ ↦ div_nonneg (mul_nonneg (stepMaxVar_nonneg _ _ _)
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr hrmin_pos.le) (pow_nonneg hρ0.le _)) hW0_nn))
      (pow_nonneg hρ0.le _))
  let d (t : ℕ) (ω : Ω) : ℝ :=
    ((∑ i, (α (t + k) ω i : ℝ) * e i) - ∑ i, (α t ω i : ℝ) * (M ^ k *ᵥ e) i) / ρ ^ (t + k)
  have hdm (t : ℕ) : Measurable (d t) := by
    have hm1 : Measurable (α (t + k)) := (hproc.adapted (t + k)).mono (ℱ.le (t + k)) le_rfl
    have hm2 : Measurable (α t) := (hproc.adapted t).mono (ℱ.le t) le_rfl
    exact ((Finset.measurable_sum _ fun i _ ↦
      (measurable_from_top.comp ((measurable_pi_apply i).comp hm1)).mul_const (e i)).sub
      (Finset.measurable_sum _ fun i _ ↦
        (measurable_from_top.comp ((measurable_pi_apply i).comp hm2)).mul_const
          ((M ^ k *ᵥ e) i))).div_const _
  have hd_Lp (t : ℕ) : MemLp (d t) 2 μ := by
    have h1 :=
      memLp_dotProduct_of_memLp_sum hproc.adapted (memLp_sum_of_memLp_zero hproc hL2 (t + k)) e
    have h2 := memLp_dotProduct_of_memLp_sum hproc.adapted (memLp_sum_of_memLp_zero hproc hL2 t)
      (M ^ k *ᵥ e)
    rw [show d t = fun ω ↦ (ρ ^ (t + k))⁻¹ *
        ((∑ i, (α (t + k) ω i : ℝ) * e i) - ∑ i, (α t ω i : ℝ) * (M ^ k *ᵥ e) i) by
      ext ω; simp [d, div_eq_inv_mul]]
    exact (h1.sub h2).const_mul (ρ ^ (t + k))⁻¹
  refine tendsto_zero_of_lintegral_tsum_sq_le d hdm (fun t ↦ (hd_Lp t).integrable_sq) hCk_nn
    (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ) fun t ↦ ?_
  let G (s : ℕ) (ω : Ω) : ℝ := ∑ i, (α (t + s) ω i : ℝ) * (M ^ (k - s) *ᵥ e) i
  have htele (ω : Ω) : (∑ i, (α (t + k) ω i : ℝ) * e i) -
      ∑ i, (α t ω i : ℝ) * (M ^ k *ᵥ e) i =
      ∑ s ∈ Finset.range k, (G (s + 1) ω - G s ω) := by
    rw [Finset.sum_range_sub (fun s ↦ G s ω) k]; simp [G]
  have hsq_pt (ω : Ω) : (d t ω) ^ 2 ≤ (k : ℝ) / (ρ ^ (t + k)) ^ 2 *
      ∑ s ∈ Finset.range k, (G (s + 1) ω - G s ω) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun s ↦ G (s + 1) ω - G s ω)
    rw [Finset.card_range] at hcs
    simp only [d, htele, div_pow]
    rw [div_le_iff₀ (sq_pos_of_pos (pow_pos hρ0 _))]
    calc (∑ s ∈ Finset.range k, (G (s + 1) ω - G s ω)) ^ 2
        ≤ (k : ℝ) * ∑ s ∈ Finset.range k, (G (s + 1) ω - G s ω) ^ 2 := hcs
      _ = (k : ℝ) / (ρ ^ (t + k)) ^ 2 *
          (∑ s ∈ Finset.range k, (G (s + 1) ω - G s ω) ^ 2) * (ρ ^ (t + k)) ^ 2 := by
            field_simp [pow_ne_zero (t + k) hρ0.ne']
  have hG_int (s : ℕ) : Integrable (fun ω ↦ (G (s + 1) ω - G s ω) ^ 2) μ := by
    have h1 := memLp_dotProduct_of_memLp_sum hproc.adapted
      (memLp_sum_of_memLp_zero hproc hL2 (t + (s + 1))) (M ^ (k - (s + 1)) *ᵥ e)
    have h2 := memLp_dotProduct_of_memLp_sum hproc.adapted
      (memLp_sum_of_memLp_zero hproc hL2 (t + s)) (M ^ (k - s) *ᵥ e)
    exact (h1.sub h2).integrable_sq
  have hterm_int {s : ℕ} (hs : s < k) :
      ∫ ω, (G (s + 1) ω - G s ω) ^ 2 ∂μ ≤
        stepMaxVar p offspring (M ^ (k - (s + 1)) *ᵥ e) * (rmin⁻¹ * ρ ^ (t + s) * W0) := by
    have hk_eq : M ^ (k - s) *ᵥ e = M *ᵥ (M ^ (k - (s + 1)) *ᵥ e) := by
      rw [show k - s = (k - (s + 1)) + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec]
    have hG_eq (ω : Ω) : (G (s + 1) ω - G s ω) ^ 2 =
        ((∑ l, (α (t + s + 1) ω l : ℝ) * (M ^ (k - (s + 1)) *ᵥ e) l) -
          ∑ i, (α (t + s) ω i : ℝ) * (M *ᵥ (M ^ (k - (s + 1)) *ᵥ e)) i) ^ 2 := by
      simp only [G, hk_eq, add_assoc]
    simp_rw [hG_eq]
    calc ∫ ω, ((∑ l, (α (t + s + 1) ω l : ℝ) * (M ^ (k - (s + 1)) *ᵥ e) l) -
          ∑ i, (α (t + s) ω i : ℝ) * (M *ᵥ (M ^ (k - (s + 1)) *ᵥ e)) i) ^ 2 ∂μ
        ≤ stepMaxVar p offspring (M ^ (k - (s + 1)) *ᵥ e) *
            ∫ ω, ∑ i, (α (t + s) ω i : ℝ) ∂μ :=
          integral_sq_dotProduct_succ_sub_mulVec_le hproc hL2 (t + s) (M ^ (k - (s + 1)) *ᵥ e)
      _ ≤ stepMaxVar p offspring (M ^ (k - (s + 1)) *ᵥ e) * (rmin⁻¹ * ρ ^ (t + s) * W0) :=
          mul_le_mul_of_nonneg_left (integral_sum_le_pow hproc hr hρ0 hM h0 (t + s))
            (stepMaxVar_nonneg _ _ _)
  have hint_le := integral_mono (hd_Lp t).integrable_sq
    ((integrable_finsetSum _ fun s _ ↦ hG_int s).const_mul ((k : ℝ) / (ρ ^ (t + k)) ^ 2)) hsq_pt
  rw [integral_const_mul, integral_finsetSum _ fun s _ ↦ hG_int s] at hint_le
  refine hint_le.trans ?_
  calc (k : ℝ) / (ρ ^ (t + k)) ^ 2 * ∑ s ∈ Finset.range k, ∫ ω, (G (s + 1) ω - G s ω) ^ 2 ∂μ
      ≤ (k : ℝ) / (ρ ^ (t + k)) ^ 2 * ∑ s ∈ Finset.range k,
          stepMaxVar p offspring (M ^ (k - (s + 1)) *ᵥ e) * (rmin⁻¹ * ρ ^ (t + s) * W0) := by
        gcongr with s hs
        exact hterm_int (Finset.mem_range.mp hs)
    _ = Ck * ρ⁻¹ ^ t := by
        simp only [Ck, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [pow_add, pow_add, inv_pow, show ρ ^ (2 * k) = (ρ ^ k) ^ 2 by ring]
        field_simp [hρ0.ne']

/-- **Full-vector Kesten–Stigum convergence**: for a primitive supercritical stochastic
substitution process with normalized positive right and left Perron eigenvectors `r, l`
(`l ⬝ᵥ r = 1`, `M *ᵥ r = ρ • r`, `l ᵥ* M = ρ • l`, `1 < ρ`), every coordinate
`(α t ω j : ℝ) / ρ ^ t` converges almost surely to `l j * substLimit α r ρ ω`. -/
theorem ae_tendsto_div_pow {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r l : ι → ℝ} (hr : ∀ i, 0 < r i) (hlr : l ⬝ᵥ r = 1) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : offspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hlM : l ᵥ* offspringMeanMatrix p offspring = ρ • l)
    (hprim : (offspringMeanMatrix p offspring).IsPrimitive) :
    ∀ᵐ ω ∂μ, ∀ j : ι,
      Tendsto (fun t ↦ (α t ω j : ℝ) / ρ ^ t) atTop (𝓝 (l j * substLimit α r ρ ω)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  set M := offspringMeanMatrix p offspring
  have hmat := (tendsto_inv_pow_smul_pow_eq_vecMulVec hprim hr hρ0 hMr hlM hlr).2
  set rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
  refine ae_of_forall_init_eq (hproc.adapted 0) fun n hn ↦ ?_
  let A : Set Ω := {ω | α 0 ω = n}
  let μn : Measure Ω := (μ A)⁻¹ • μ.restrict A
  have hAm0 : MeasurableSet[ℱ 0] A := measurableSet_eq_const_of_measurable (hproc.adapted 0) n
  have hAm : MeasurableSet A := ℱ.le 0 A hAm0
  have : IsProbabilityMeasure μn := ⟨by
    simp only [μn, smul_apply, smul_eq_mul, Measure.restrict_apply .univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hn (measure_ne_top μ A)⟩
  have hL2_n : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μn := by
    refine (memLp_const (∑ i, (n i : ℝ))).ae_eq ?_
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (t := Aᶜ)
      (fun ω hω hA ↦ hω (by simp only [A, Set.mem_ofPred_eq] at hA; rw [hA]))
      (by simp [μn, Measure.restrict_apply' hAm])
  have hproc_n := isStochasticSubstitutionProcess_cond hproc hAm0
  have hconv_W := ae_tendsto_substLimit hproc_n hr hρ hMr
  refine ae_all_iff.mpr fun j ↦ ?_
  set e : ι → ℝ := Pi.single j (1 : ℝ)
  have hconv_sub := ae_all_iff.mpr fun k ↦
    ae_tendsto_sub_mulVec_div_pow_zero hproc_n hr hρ hMr hL2_n j k
  filter_upwards [hconv_W, hconv_sub] with ω hW hsub
  have hW_bdd : ∃ M₀ > 0, ∀ t : ℕ, ∑ i, (α t ω i : ℝ) / ρ ^ t ≤ M₀ := by
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hW 1 one_pos
    let B₀ : ℝ := max (rmin⁻¹ * (substLimit α r ρ ω + 1))
      ((Finset.range (T₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T₀)⟩
        (fun t ↦ ∑ i, (α t ω i : ℝ) / ρ ^ t) + 1)
    have hB0_pos : 0 < B₀ := by
      have hnn : 0 ≤ substLimit α r ρ ω := substLimit_nonneg α (fun i ↦ (hr i).le) hρ0.le ω
      exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨B₀, hB0_pos, fun t ↦ ?_⟩
    by_cases ht : t < T₀ + 1
    · exact ((Finset.le_sup' (fun s ↦ ∑ i, (α s ω i : ℝ) / ρ ^ s)
        (Finset.mem_range.mpr ht)).trans (lt_add_one _).le).trans (le_max_right _ _)
    · have hWt : substMartingale α r ρ t ω ≤ substLimit α r ρ ω + 1 := by
        have := (Real.dist_eq _ _).symm ▸ hT₀ t (by omega)
        linarith [(abs_lt.mp this).2]
      have hsum_le : ∑ i, (α t ω i : ℝ) / ρ ^ t ≤ rmin⁻¹ * substMartingale α r ρ t ω := by
        simp only [substMartingale_def, div_eq_inv_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hri : 1 ≤ rmin⁻¹ * r i := by
          rw [← div_eq_inv_mul, one_le_div hrmin_pos]; exact Finset.inf'_le _ (Finset.mem_univ i)
        calc (ρ ^ t)⁻¹ * (α t ω i : ℝ) = (ρ ^ t)⁻¹ * ((α t ω i : ℝ) * 1) := by ring
          _ ≤ (ρ ^ t)⁻¹ * ((α t ω i : ℝ) * (rmin⁻¹ * r i)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hri (Nat.cast_nonneg _))
                (inv_nonneg.mpr (pow_nonneg hρ0.le _))
          _ = rmin⁻¹ * ((ρ ^ t)⁻¹ * ((α t ω i : ℝ) * r i)) := by ring
      exact hsum_le.trans ((mul_le_mul_of_nonneg_left hWt (inv_nonneg.mpr hrmin_pos.le)).trans
        (le_max_left _ _))
  rcases hW_bdd with ⟨M₀, hM₀_pos, hM₀⟩
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hε_mat : 0 < ε / (3 * (M₀ + 1)) := by positivity
  have hmat_ij (i : ι) : Tendsto (fun k ↦ (ρ⁻¹ ^ k • M ^ k) i j) atTop (𝓝 (r i * l j)) := by
    have hcont : Continuous (fun A : Matrix ι ι ℝ ↦ A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact ((hcont.tendsto _).comp hmat).congr (fun k ↦ rfl)
  have hmat_all : ∀ᶠ k in atTop, ∀ i : ι, dist ((ρ⁻¹ ^ k • M ^ k) i j) (r i * l j) <
      ε / (3 * (M₀ + 1)) :=
    Filter.eventually_all.mpr fun i ↦ (hmat_ij i).eventually (Metric.ball_mem_nhds _ hε_mat)
  obtain ⟨k, hk⟩ := hmat_all.exists
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (hsub k) (ε / 3) (by positivity)
  have hε_l : 0 < ε / (3 * (|l j| + 1)) := by positivity
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hW _ hε_l
  refine ⟨max T₁ T₂ + k, fun m hm ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left k _) hm)
  have ht1 : T₁ ≤ t := by omega
  have ht2 : T₂ ≤ t := by omega
  have hsplit : (α (t + k) ω j : ℝ) / ρ ^ (t + k) - l j * substLimit α r ρ ω =
      (((∑ i, (α (t + k) ω i : ℝ) * e i) - ∑ i, (α t ω i : ℝ) * (M ^ k *ᵥ e) i) / ρ ^ (t + k)) +
        (∑ i, ((α t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j - r i * l j)) +
        l j * (substMartingale α r ρ t ω - substLimit α r ρ ω) := by
    have h1 : ∑ i, (α (t + k) ω i : ℝ) * e i = (α (t + k) ω j : ℝ) := by
      simp [e, Pi.single_apply]
    have h2 : (∑ i, (α t ω i : ℝ) * (M ^ k *ᵥ e) i) / ρ ^ (t + k) =
        ∑ i, ((α t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j) := by
      simp only [Matrix.mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, inv_pow,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add]; field_simp [hρ0.ne']
    have h3 : ∑ i, ((α t ω i : ℝ) / ρ ^ t) * (r i * l j) = l j * substMartingale α r ρ t ω := by
      simp only [substMartingale_def, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [h1, sub_div, h2, mul_sub, Finset.sum_sub_distrib, h3]
    ring
  rw [Real.dist_eq, hsplit]
  have hb1 : |((∑ i, (α (t + k) ω i : ℝ) * e i) - ∑ i, (α t ω i : ℝ) * (M ^ k *ᵥ e) i) /
      ρ ^ (t + k)| < ε / 3 := by
    have hlt := hT₁ t ht1
    rwa [Real.dist_eq, sub_zero] at hlt
  have hb2 : |∑ i, ((α t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j - r i * l j)| < ε / 3 := by
    calc |∑ i, ((α t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j - r i * l j)|
        ≤ ∑ i, |((α t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j - r i * l j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ((α t ω i : ℝ) / ρ ^ t) * |(ρ⁻¹ ^ k • M ^ k) i j - r i * l j| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le _))]
      _ ≤ ∑ i, ((α t ω i : ℝ) / ρ ^ t) * (ε / (3 * (M₀ + 1))) := by
          gcongr with i _
          exact (Real.dist_eq _ _ ▸ hk i).le
      _ = (∑ i, (α t ω i : ℝ) / ρ ^ t) * (ε / (3 * (M₀ + 1))) := (Finset.sum_mul _ _ _).symm
      _ ≤ M₀ * (ε / (3 * (M₀ + 1))) := mul_le_mul_of_nonneg_right (hM₀ t) (by positivity)
      _ < (M₀ + 1) * (ε / (3 * (M₀ + 1))) := by gcongr; linarith
      _ = ε / 3 := by field_simp [(show M₀ + 1 ≠ 0 by linarith)]
  have hb3 : |l j * (substMartingale α r ρ t ω - substLimit α r ρ ω)| < ε / 3 := by
    rw [abs_mul]
    have hlt := (Real.dist_eq _ _).symm ▸ hT₂ t ht2
    calc |l j| * |substMartingale α r ρ t ω - substLimit α r ρ ω|
        ≤ |l j| * (ε / (3 * (|l j| + 1))) := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
      _ < (|l j| + 1) * (ε / (3 * (|l j| + 1))) := by gcongr; linarith
      _ = ε / 3 := by field_simp [(show |l j| + 1 ≠ 0 by positivity)]
  have htri1 := abs_add_le
    (((∑ i, (α (t + k) ω i : ℝ) * e i) - ∑ i, (α t ω i : ℝ) * (M ^ k *ᵥ e) i) / ρ ^ (t + k) +
      ∑ i, ((α t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j - r i * l j))
    (l j * (substMartingale α r ρ t ω - substLimit α r ρ ω))
  have htri2 := abs_add_le
    (((∑ i, (α (t + k) ω i : ℝ) * e i) - ∑ i, (α t ω i : ℝ) * (M ^ k *ᵥ e) i) / ρ ^ (t + k))
    (∑ i, ((α t ω i : ℝ) / ρ ^ t) * ((ρ⁻¹ ^ k • M ^ k) i j - r i * l j))
  linarith

/-- Total normalized population `(∑ j, (α t ω j : ℝ)) / ρ ^ t` converges almost surely to
`(∑ j, l j) * substLimit α r ρ ω`. -/
theorem ae_tendsto_sum_div_pow {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r l : ι → ℝ} (hr : ∀ i, 0 < r i) (hlr : l ⬝ᵥ r = 1) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : offspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hlM : l ᵥ* offspringMeanMatrix p offspring = ρ • l)
    (hprim : (offspringMeanMatrix p offspring).IsPrimitive) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ (∑ j, (α t ω j : ℝ)) / ρ ^ t) atTop
      (𝓝 ((∑ j, l j) * substLimit α r ρ ω)) := by
  filter_upwards [ae_tendsto_div_pow hproc hr hlr hρ hMr hlM hprim] with ω hω
  exact (((continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j).tendsto _).comp
    (tendsto_pi_nhds.mpr hω)).congr (fun t ↦ by simp [Finset.sum_div]) |>.trans
    (by simp [Finset.sum_mul])

/-- **Pathwise geometric growth sandwich**: on the non-extinction / positive-start event
`{∃ i, 0 < α 0 ω i}`, the total population size `∑ j, (α t ω j : ℝ)` is almost surely bounded
both above and below by positive constant multiples of `perronRoot M ^ t` uniformly in `t`. -/
theorem ae_exists_sum_between {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (hprim : (offspringMeanMatrix p offspring).IsPrimitive)
    (hρ : 1 < Matrix.perronRoot (offspringMeanMatrix p offspring))
    (hnoext : ∀ i (k : κ i), p i k ≠ 0 → ∃ j, 0 < offspring i k j) :
    ∀ᵐ ω ∂μ, (∃ i, 0 < α 0 ω i) → ∃ c > 1, ∀ t : ℕ,
      c⁻¹ * Matrix.perronRoot (offspringMeanMatrix p offspring) ^ t ≤ ∑ j, (α t ω j : ℝ) ∧
        ∑ j, (α t ω j : ℝ) ≤ c * Matrix.perronRoot (offspringMeanMatrix p offspring) ^ t := by
  obtain ⟨r, l, _, hr, hl, hlr, hMr, hlM, _⟩ := Matrix.exists_perronProjection_of_isPrimitive hprim
  set ρ := Matrix.perronRoot (offspringMeanMatrix p offspring)
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hae_pos_step : ∀ t, ∀ᵐ ω ∂μ, (∃ i, 0 < α 0 ω i) → ∃ j, 0 < α t ω j := by
    intro t; induction t with
    | zero => exact Filter.Eventually.of_forall fun _ h ↦ h
    | succ t ih =>
      filter_upwards [ih, ae_mem_support_branchStepPMF hproc t] with ω hω hsupp h0
      rcases hω h0 with ⟨i₀, hi₀⟩
      by_contra hnone; push Not at hnone
      have hy0 : α (t + 1) ω = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (hnone j)
      have hprob := tsum_branchStepPMF_prod_pow p offspring (α t ω) (fun _ ↦ (0 : ℝ))
      have hLHS_pos : 0 < (branchStepPMF p offspring (α t ω) 0).toReal :=
        ENNReal.toReal_pos ((branchStepPMF p offspring (α t ω)).mem_support_iff 0 |>.mp
          (hy0 ▸ hsupp)) (PMF.apply_ne_top _ 0)
      have htsum_eq : ∑' z : ι → ℕ, (branchStepPMF p offspring (α t ω) z).toReal *
          ∏ j, (0 : ℝ) ^ (z j) = (branchStepPMF p offspring (α t ω) 0).toReal := by
        rw [tsum_eq_single 0]
        · simp
        · intro z hz
          obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
            by_contra hall; push Not at hall; exact hz (funext hall)
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj (M₀ := ℝ)), mul_zero]
      have hsum_i₀ : ∑ k : κ i₀, (p i₀ k).toReal * ∏ j, (0 : ℝ) ^ (offspring i₀ k j) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hpk : p i₀ k = 0
          · simp [hpk]
          · obtain ⟨j, hj⟩ := hnoext i₀ k hpk
            rw [Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj.ne' (M₀ := ℝ)), mul_zero]
      rw [htsum_eq, Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [hsum_i₀, zero_pow hi₀.ne'])] at hprob
      linarith
  filter_upwards [ae_tendsto_sum_div_pow hproc hr hlr hρ hMr hlM hprim,
    ae_substLimit_pos hproc hr hρ hMr hnoext, ae_all_iff.mpr hae_pos_step] with ω hlim hWpos hpos h0
  have hL_pos : 0 < (∑ j, l j) * substLimit α r ρ ω :=
    mul_pos (Finset.sum_pos (fun j _ ↦ hl j) Finset.univ_nonempty) (hWpos h0)
  have hxt_pos (t : ℕ) : 0 < (∑ j, (α t ω j : ℝ)) / ρ ^ t := by
    obtain ⟨j, hj⟩ := hpos t h0
    have hsum : 0 < ∑ i, (α t ω i : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast hj)
        (Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j))
    exact div_pos hsum (pow_pos hρ0 t)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (((∑ j, l j) * substLimit α r ρ ω) / 2)
    (half_pos hL_pos)
  let x (t : ℕ) : ℝ := (∑ j, (α t ω j : ℝ)) / ρ ^ t
  let S := Finset.range (N + 1)
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let a : ℝ := min (((∑ j, l j) * substLimit α r ρ ω) / 2) (S.inf' hSne x)
  let b : ℝ := max (2 * ((∑ j, l j) * substLimit α r ρ ω)) (S.sup' hSne x)
  have ha_pos : 0 < a :=
    lt_min (half_pos hL_pos) ((Finset.lt_inf'_iff hSne).mpr fun t _ ↦ hxt_pos t)
  have hb_pos : 0 < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let c : ℝ := max b a⁻¹ + 1
  have hc_gt1 : 1 < c := lt_add_of_pos_left 1 (lt_of_lt_of_le hb_pos (le_max_left b a⁻¹))
  refine ⟨c, hc_gt1, fun t ↦ ?_⟩
  have hxt_lo : c⁻¹ ≤ x t := by
    have ha_inv : a⁻¹ < c := (le_max_right b a⁻¹).trans_lt (lt_add_one _)
    have hc_le_a : c⁻¹ ≤ a := ((inv_lt_comm₀ ha_pos (zero_lt_one.trans hc_gt1)).mp ha_inv).le
    refine hc_le_a.trans ?_
    by_cases ht : t ≤ N
    · exact (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
    · have hdist := (Real.dist_eq _ _).symm ▸ hN t (by omega)
      exact (min_le_left _ _).trans (by linarith [(abs_lt.mp hdist).1])
  have hxt_hi : x t ≤ c := by
    refine le_trans ?_ ((le_max_left b a⁻¹).trans (lt_add_one _).le)
    by_cases ht : t ≤ N
    · exact (Finset.le_sup' _ (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))).trans
        (le_max_right _ _)
    · have hdist := (Real.dist_eq _ _).symm ▸ hN t (by omega)
      exact (by linarith [(abs_lt.mp hdist).2] : x t ≤ 2 * ((∑ j, l j) * substLimit α r ρ ω)).trans
        (le_max_left _ _)
  have hρt_pos : 0 < ρ ^ t := pow_pos hρ0 t
  exact ⟨(le_div_iff₀ hρt_pos).mp hxt_lo, (div_le_iff₀ hρt_pos).mp hxt_hi⟩

end FullVectorKestenStigum

/-! ### 2. Uniform exponential maximal tail bound -/

section ExponentialMaximalTail

private lemma branchStepPMF_support_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (n y : ι → ℕ)
    (hy : y ∈ (branchStepPMF p offspring n).support) :
    ∑ j, y j ≤ (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.sup fun k : κ i ↦ ∑ j, offspring i k j) * ∑ i, n i := by
  classical
  set Kmax : ℕ := Finset.univ.sup' Finset.univ_nonempty fun i ↦
    Finset.univ.sup fun k : κ i ↦ ∑ j, offspring i k j
  have hsingle (i : ι) (z : ι → ℕ)
      (hz : z ∈ (branchStepPMF p offspring (Pi.single i 1)).support) :
      ∑ j, z j ≤ Kmax := by
    rw [branchStepPMF_single_one, PMF.mem_support_map_iff] at hz
    rcases hz with ⟨k, _, rfl⟩
    exact (Finset.le_sup (f := fun k : κ i ↦ ∑ j, offspring i k j) (Finset.mem_univ k)).trans
      (Finset.le_sup' (fun i ↦ Finset.univ.sup fun k : κ i ↦ ∑ j, offspring i k j)
        (Finset.mem_univ i))
  suffices h : ∀ m : ℕ, ∀ n y : ι → ℕ, ∑ i, n i = m →
      y ∈ (branchStepPMF p offspring n).support → ∑ j, y j ≤ Kmax * ∑ i, n i from
    h (∑ i, n i) n y rfl hy
  intro m; induction m with
  | zero =>
    intro n y hsum hy
    have hn0 : n = 0 := funext fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq hsum)
    subst hn0; rw [branchStepPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; simp
  | succ m ih =>
    intro n y hsum hy
    have hpos : ∃ i, 0 < n i := by
      by_contra h0; push Not at h0
      have : ∑ i, n i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h0 i)
      omega
    rcases hpos with ⟨i₀, hi₀⟩
    let n' : ι → ℕ := n - Pi.single i₀ 1
    have hn_eq : n = n' + Pi.single i₀ 1 := by
      ext i; by_cases hi : i = i₀
      · subst hi; simp only [n', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [n', Pi.single_eq_of_ne hi]
    have hsum' : ∑ i, n' i = m := by
      have h1 : ∑ i, n i = ∑ i, n' i + ∑ i, (Pi.single i₀ 1 : ι → ℕ) i := by
        conv_lhs => rw [hn_eq]
        simp only [Pi.add_apply, Finset.sum_add_distrib]
      have h2 : ∑ i, (Pi.single i₀ 1 : ι → ℕ) i = 1 := by simp [Pi.single_apply]
      omega
    rw [hn_eq, branchStepPMF_add, addConvPMF_def, PMF.mem_support_bind_iff] at hy
    rcases hy with ⟨y₁, hy₁, hy₂⟩
    rw [PMF.mem_support_map_iff] at hy₂
    rcases hy₂ with ⟨y₂, hy₂, rfl⟩
    have h1 := ih n' y₁ hsum' hy₁
    have h2 := hsingle i₀ y₂ hy₂
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hsum_add : ∑ i, n i = ∑ i, n' i + 1 := by omega
    rw [hsum_add, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add h1 h2

/-- **Uniform exponential maximal tail bound**: for a bounded-offspring stochastic substitution
process whose initial total population `∑ i, α 0 ω i` is almost surely bounded by `B`, the
all-time supremum of `substMartingale α r ρ t` has an exponential tail. -/
theorem exists_exp_maximal_tail_of_isStochasticSubstitutionProcess
    {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m0 : MeasurableSpace Ω}
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)}
    {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : offspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (B : ℕ) (hB : ∀ᵐ ω ∂μ, ∑ i, α 0 ω i ≤ B) :
    ∃ θ > 0, ∃ C > 0, ∀ lam : ℝ,
      μ.real {ω | ∃ t : ℕ, lam < substMartingale α r ρ t ω} ≤ C * Real.exp (-θ * lam) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  set rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
  set rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  set u : ∀ i : ι, κ i → ℝ := fun i k ↦ (∑ j, (offspring i k j : ℝ) * r j) - ρ * r i
  have hp1 (i : ι) : ∑ k, (p i k).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun _ _ ↦ (p i).apply_ne_top _]
    have hts : ∑ k, p i k = 1 :=
      (tsum_eq_sum fun k hk ↦ False.elim (hk (Finset.mem_univ k))).symm.trans (p i).tsum_coe
    rw [hts, ENNReal.toReal_one]
  have hu_mean (i : ι) : ∑ k, (p i k).toReal * u i k = 0 := by
    have hmean_i : ∑ k, (p i k).toReal * ∑ j, (offspring i k j : ℝ) * r j = ρ * r i := by
      calc ∑ k, (p i k).toReal * ∑ j, (offspring i k j : ℝ) * r j
          = ∑ j, (∑ k, (p i k).toReal * (offspring i k j : ℝ)) * r j := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (offspringMeanMatrix p offspring *ᵥ r) i := by
              simp [Matrix.mulVec, dotProduct, offspringMeanMatrix_apply]
        _ = ρ * r i := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hM i
    simp only [u, mul_sub, Finset.sum_sub_distrib, hmean_i, ← Finset.sum_mul, hp1 i, one_mul,
      sub_self]
  have hu_var (i : ι) : ∑ k, (p i k).toReal * (u i k) ^ 2 ≤ stepMaxVar p offspring r := by
    have hmean_i : ∑ k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * r j = ρ * r i := by
      have h0 := hu_mean i
      simp only [u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1 i, one_mul] at h0
      linarith
    have hle := Finset.le_sup' (fun i' ↦
        ∑ m, (p i' m).toReal * ((∑ l, (offspring i' m l : ℝ) * r l) -
          ∑ m', (p i' m').toReal * ∑ l, (offspring i' m' l : ℝ) * r l) ^ 2)
      (Finset.mem_univ i)
    simpa only [stepMaxVar, hmean_i] using hle
  set dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ k : κ i, |u i k|
  have hdmax_nn : 0 ≤ dmax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.le_sup' (fun i ↦ ∑ k : κ i, |u i k|) (Finset.mem_univ i₀))
  set θ₀ : ℝ := (dmax + 1)⁻¹
  have hθ₀_pos : 0 < θ₀ := inv_pos.mpr (by linarith)
  set A : ℝ := stepMaxVar p offspring r * rmin⁻¹
  have hA_nn : 0 ≤ A := mul_nonneg (stepMaxVar_nonneg _ _ _) (inv_nonneg.mpr hrmin_pos.le)
  have hexp_step {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ θ₀) (n : ι → ℕ) :
      ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal *
          Real.exp (η * ∑ j, (y j : ℝ) * r j) ≤
        Real.exp (η * (ρ + η * A) * ∑ i, (n i : ℝ) * r i) := by
    rw [tsum_branchStepPMF_exp_mul]
    have hfac (i : ι) : ∑ k, (p i k).toReal * Real.exp (η * ∑ j, (offspring i k j : ℝ) * r j) ≤
        Real.exp (η * (ρ + η * A) * r i) := by
      have h_bern (k : κ i) : Real.exp (η * u i k) ≤ 1 + η * u i k + η ^ 2 * (u i k) ^ 2 := by
        have hle1 : η * u i k ≤ 1 := by
          have hk_le : |u i k| ≤ dmax :=
            (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans
              (Finset.le_sup' (fun i' ↦ ∑ k' : κ i', |u i' k'|) (Finset.mem_univ i))
          calc η * u i k ≤ η * |u i k| := mul_le_mul_of_nonneg_left (le_abs_self _) hη0
            _ ≤ θ₀ * dmax := mul_le_mul hη1 hk_le (abs_nonneg _) hθ₀_pos.le
            _ ≤ (dmax + 1)⁻¹ * (dmax + 1) := mul_le_mul_of_nonneg_left (by linarith) hθ₀_pos.le
            _ = 1 := inv_mul_cancel₀ (by linarith)
        have hq := Real.exp_le_one_add_add_sq_div_of_le hle1 zero_le_one (by norm_num)
        have hsq : (η * u i k) ^ 2 / (2 * (1 - (1 : ℝ) / 3)) ≤ η ^ 2 * (u i k) ^ 2 := by
          rw [show (η * u i k) ^ 2 / (2 * (1 - (1 : ℝ) / 3)) = (3 / 4) * (η ^ 2 * (u i k) ^ 2) by
            ring]
          nlinarith [sq_nonneg (η * u i k), show η ^ 2 * (u i k) ^ 2 = (η * u i k) ^ 2 by ring]
        linarith
      have hsum_u : ∑ k, (p i k).toReal * Real.exp (η * u i k) ≤
          Real.exp (η ^ 2 * stepMaxVar p offspring r) := by
        calc ∑ k, (p i k).toReal * Real.exp (η * u i k)
            ≤ ∑ k, (p i k).toReal * (1 + η * u i k + η ^ 2 * (u i k) ^ 2) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h_bern k) ENNReal.toReal_nonneg
          _ = (∑ k, (p i k).toReal) + η * (∑ k, (p i k).toReal * u i k) +
              η ^ 2 * (∑ k, (p i k).toReal * (u i k) ^ 2) := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              · congr 1
                · simp
                · exact Finset.sum_congr rfl fun k _ ↦ by ring
              · exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ 1 + η ^ 2 * stepMaxVar p offspring r := by
              rw [hp1 i, hu_mean i, mul_zero, add_zero]
              gcongr
              exact hu_var i
          _ ≤ Real.exp (η ^ 2 * stepMaxVar p offspring r) := by
              linarith [Real.add_one_le_exp (η ^ 2 * stepMaxVar p offspring r)]
      have hmul_exp : ∑ k, (p i k).toReal * Real.exp (η * ∑ j, (offspring i k j : ℝ) * r j) =
          Real.exp (η * ρ * r i) * ∑ k, (p i k).toReal * Real.exp (η * u i k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_left_comm, ← Real.exp_add]; congr 2; simp [u]; ring
      rw [hmul_exp]
      refine (mul_le_mul_of_nonneg_left hsum_u (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have hri : 1 ≤ rmin⁻¹ * r i := by
        rw [← div_eq_inv_mul, one_le_div hrmin_pos]; exact Finset.inf'_le _ (Finset.mem_univ i)
      calc η * ρ * r i + η ^ 2 * stepMaxVar p offspring r
          ≤ η * ρ * r i + (η ^ 2 * stepMaxVar p offspring r) * (rmin⁻¹ * r i) := by
            have hle := le_mul_of_one_le_right
              (mul_nonneg (sq_nonneg η) (stepMaxVar_nonneg p offspring r)) hri
            linarith
        _ = η * (ρ + η * A) * r i := by simp [A]; ring
    have hprod : ∏ i : ι, (∑ k : κ i, (p i k).toReal *
          Real.exp (η * ∑ j, (offspring i k j : ℝ) * r j)) ^ n i ≤
        ∏ i : ι, (Real.exp (η * (ρ + η * A) * r i)) ^ n i := by
      classical
      suffices h : ∀ s : Finset ι,
          ∏ i ∈ s, (∑ k : κ i, (p i k).toReal *
            Real.exp (η * ∑ j, (offspring i k j : ℝ) * r j)) ^ n i ≤
          ∏ i ∈ s, (Real.exp (η * (ρ + η * A) * r i)) ^ n i from h Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (hfac a) _) ih
          (Finset.prod_nonneg fun i _ ↦ pow_nonneg (Finset.sum_nonneg fun k _ ↦
            mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) _)
          (pow_nonneg (Real.exp_pos _).le _)
    refine hprod.trans_eq ?_
    simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  let θ : ℕ → ℝ := Nat.rec θ₀ (fun t acc ↦ acc / (1 + θ₀ * A / ρ ^ (t + 2)))
  have hden_gt1 (t : ℕ) : 1 ≤ 1 + θ₀ * A / ρ ^ (t + 2) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg hθ₀_pos.le hA_nn) (pow_nonneg hρ0.le _))
  have hθ_pos (t : ℕ) : 0 < θ t := by
    induction t with
    | zero => exact hθ₀_pos
    | succ t ih => exact div_pos ih (lt_of_lt_of_le zero_lt_one (hden_gt1 t))
  have hθ_le (t : ℕ) : θ t ≤ θ₀ := by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (div_le_self (hθ_pos t).le (hden_gt1 t)).trans ih
  set θinf : ℝ := θ₀ * Real.exp (-(θ₀ * A / (ρ * (ρ - 1))))
  have hθinf_pos : 0 < θinf := mul_pos hθ₀_pos (Real.exp_pos _)
  have hθinf_le (t : ℕ) : θinf ≤ θ t := by
    have hsum_bd : θ₀ * Real.exp (-∑ s ∈ Finset.range t, θ₀ * A / ρ ^ (s + 2)) ≤ θ t := by
      induction t with
      | zero => simp [θ]
      | succ t ih =>
        have hstep : Real.exp (-(θ₀ * A / ρ ^ (t + 2))) ≤ (1 + θ₀ * A / ρ ^ (t + 2))⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (hden_gt1 t))
            (by linarith [Real.add_one_le_exp (θ₀ * A / ρ ^ (t + 2))])
        calc θ₀ * Real.exp (-∑ s ∈ Finset.range (t + 1), θ₀ * A / ρ ^ (s + 2))
            = (θ₀ * Real.exp (-∑ s ∈ Finset.range t, θ₀ * A / ρ ^ (s + 2))) *
                Real.exp (-(θ₀ * A / ρ ^ (t + 2))) := by
                rw [Finset.sum_range_succ, neg_add, Real.exp_add]; ring
          _ ≤ θ t * (1 + θ₀ * A / ρ ^ (t + 2))⁻¹ :=
                mul_le_mul ih hstep (Real.exp_pos _).le (hθ_pos t).le
          _ = θ (t + 1) := by simp [θ, div_eq_mul_inv]
    refine le_trans ?_ hsum_bd
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hθ₀_pos.le
    calc ∑ s ∈ Finset.range t, θ₀ * A / ρ ^ (s + 2)
        = (θ₀ * A / ρ ^ 2) * ∑ s ∈ Finset.range t, ρ⁻¹ ^ s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [pow_add, inv_pow]; ring
      _ ≤ (θ₀ * A / ρ ^ 2) * (1 - ρ⁻¹)⁻¹ :=
          mul_le_mul_of_nonneg_left
            ((summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le)
              (inv_lt_one_of_one_lt₀ hρ)).sum_le_tsum (Finset.range t)
                (fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hρ0.le) _) |>.trans_eq
                  (tsum_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ)))
            (div_nonneg (mul_nonneg hθ₀_pos.le hA_nn) (pow_nonneg hρ0.le 2))
      _ = θ₀ * A / (ρ * (ρ - 1)) := by field_simp [hρ0.ne', (sub_pos.mpr hρ).ne']
  set Kmax : ℕ := Finset.univ.sup' Finset.univ_nonempty fun i ↦
    Finset.univ.sup fun k : κ i ↦ ∑ j, offspring i k j
  have hae_bdd (t : ℕ) : ∃ Mt : ℕ, ∀ᵐ ω ∂μ, ∑ i, α t ω i ≤ Mt := by
    induction t with
    | zero => exact ⟨B, hB⟩
    | succ t ih =>
      rcases ih with ⟨Mt, hMt⟩
      refine ⟨Kmax * Mt, ?_⟩
      filter_upwards [hMt, ae_mem_support_branchStepPMF hproc t] with ω hω hsupp
      exact (branchStepPMF_support_sum_le p offspring (α t ω) (α (t + 1) ω) hsupp).trans
        (Nat.mul_le_mul_left Kmax hω)
  let Y (t : ℕ) (ω : Ω) : ℝ := Real.exp (θ t * substMartingale α r ρ t ω)
  have hYm (t : ℕ) : Measurable[ℱ t] (Y t) :=
    Real.continuous_exp.measurable.comp (((Finset.measurable_sum _ fun i _ ↦
      (measurable_from_top.comp ((measurable_pi_apply i).comp (hproc.adapted t))).mul_const (r i)
        ).div_const _).const_mul (θ t))
  have hY_int (t : ℕ) : Integrable (Y t) μ := by
    obtain ⟨Mt, hMt⟩ := hae_bdd t
    have hae_bd : ∀ᵐ ω ∂μ, ‖Y t ω‖ ≤ Real.exp (θ t * ((Mt : ℝ) * rmax / ρ ^ t)) := by
      filter_upwards [hMt] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (pow_nonneg hρ0.le t))
        (hθ_pos t).le
      calc ∑ i, (α t ω i : ℝ) * r i
          ≤ ∑ i, (α t ω i : ℝ) * rmax :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' r (Finset.mem_univ i)) (Nat.cast_nonneg _)
        _ = (∑ i, (α t ω i : ℝ)) * rmax := (Finset.sum_mul _ _ _).symm
        _ ≤ (Mt : ℝ) * rmax := by
            gcongr
            · obtain ⟨i₀⟩ := ‹Nonempty ι›
              exact (hr i₀).le.trans (Finset.le_sup' r (Finset.mem_univ i₀))
            · exact_mod_cast hω
    exact Integrable.of_bound ((hYm t).mono (ℱ.le t) le_rfl).aestronglyMeasurable _ hae_bd
  have hsuper (t : ℕ) {E : Set Ω} (hE : MeasurableSet[ℱ t] E) :
      ∫ ω in E, Y (t + 1) ω ∂μ ≤ ∫ ω in E, Y t ω ∂μ := by
    let g : (ι → ℕ) → ℝ := fun y ↦ Real.exp ((θ (t + 1) / ρ ^ (t + 1)) * ∑ j, (y j : ℝ) * r j)
    have hg_eq (ω : Ω) : Y (t + 1) ω = g (α (t + 1) ω) := by
      simp [Y, g, substMartingale_def, div_eq_inv_mul]; ring_nf
    have hexp_n (n : ι → ℕ) :
        ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * g y ≤
          Real.exp (θ t * ((∑ i, (n i : ℝ) * r i) / ρ ^ t)) := by
      have hη0 : 0 ≤ θ (t + 1) / ρ ^ (t + 1) :=
        div_nonneg (hθ_pos (t + 1)).le (pow_nonneg hρ0.le _)
      have hη1 : θ (t + 1) / ρ ^ (t + 1) ≤ θ₀ :=
        div_le_of_le_mul₀ (pow_nonneg hρ0.le _) hθ₀_pos.le
          ((hθ_le (t + 1)).trans (le_mul_of_one_le_right hθ₀_pos.le (one_le_pow₀ hρ.le)))
      refine (hexp_step hη0 hη1 n).trans (Real.exp_le_exp.mpr ?_)
      have hfac_le : (θ (t + 1) / ρ ^ (t + 1)) * (ρ + (θ (t + 1) / ρ ^ (t + 1)) * A) *
          ∑ i, (n i : ℝ) * r i ≤ θ t * ((∑ i, (n i : ℝ) * r i) / ρ ^ t) := by
        have hident : (θ (t + 1) / ρ ^ (t + 1)) * (ρ + (θ (t + 1) / ρ ^ (t + 1)) * A) *
            ∑ i, (n i : ℝ) * r i =
            (θ (t + 1) * (1 + θ (t + 1) * A / ρ ^ (t + 2))) * ((∑ i, (n i : ℝ) * r i) / ρ ^ t) := by
          rw [show ρ ^ (t + 1) = ρ ^ t * ρ by rw [pow_succ],
            show ρ ^ (t + 2) = ρ ^ t * ρ ^ 2 by rw [pow_add]]
          field_simp [hρ0.ne']
        rw [hident]
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hr i).le) (pow_nonneg hρ0.le _))
        calc θ (t + 1) * (1 + θ (t + 1) * A / ρ ^ (t + 2))
            ≤ θ (t + 1) * (1 + θ₀ * A / ρ ^ (t + 2)) :=
              mul_le_mul_of_nonneg_left (by gcongr; exact hθ_le (t + 1)) (hθ_pos (t + 1)).le
          _ = θ t := by
              dsimp only [θ]; exact div_mul_cancel₀ _ (by positivity)
      exact hfac_le
    have hY_n_int : Integrable (fun ω ↦ Y t ω) μ := hY_int t
    have hg_sum_int : Integrable (fun ω ↦
        ∑' y : ι → ℕ, (branchStepPMF p offspring (α t ω) y).toReal * g y) μ := by
      refine Integrable.mono' hY_n_int ((measurable_of_countable fun n : ι → ℕ ↦
        ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * g y).comp
        ((hproc.adapted t).mono (ℱ.le t) le_rfl)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg
        (tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)]
      exact hexp_n (α t ω)
    have hcomp := setIntegral_comp_succ_eq hproc hE g
      (by simpa only [← hg_eq] using hY_int (t + 1)) hg_sum_int
    simp_rw [← hg_eq] at hcomp
    rw [hcomp]
    exact setIntegral_mono_on hg_sum_int.integrableOn (hY_int t).integrableOn (ℱ.le t E hE)
      fun ω _ ↦ hexp_n (α t ω)
  have hville (N : ℕ) {L : ℝ} (hL : 0 < L) :
      L * μ.real (⋃ t ∈ Finset.range (N + 1), {ω | L < Y t ω}) ≤ ∫ ω, Y 0 ω ∂μ := by
    let C : ℕ → Set Ω := fun k ↦ ⋂ s ∈ Finset.range k, {ω | Y s ω ≤ L}
    let Aset : ℕ → Set Ω := fun k ↦ C k ∩ {ω | L < Y k ω}
    have hCm (k : ℕ) : MeasurableSet[ℱ k] (C k) :=
      MeasurableSet.biInter (Set.to_countable _) fun s hs ↦
        ℱ.mono (Finset.mem_range.mp hs).le _ (hYm s measurableSet_Iic)
    have hAm (k : ℕ) : MeasurableSet[ℱ k] (Aset k) :=
      (hCm k).inter (hYm k measurableSet_Ioi)
    have htele (k : ℕ) :
        (∑ s ∈ Finset.range k, ∫ ω in Aset s, Y s ω ∂μ) + ∫ ω in C k, Y k ω ∂μ ≤
          ∫ ω, Y 0 ω ∂μ := by
      induction k with
      | zero => simp [C]
      | succ k ih =>
        have hCsplit : C k = Aset k ∪ C (k + 1) := by
          ext ω; simp only [C, Aset, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
            Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
          constructor
          · intro h; by_cases hk : L < Y k ω
            · exact Or.inl ⟨h, hk⟩
            · exact Or.inr fun s hs ↦
                (Nat.lt_or_eq_of_le hs).elim (h s) (fun hsk ↦ hsk ▸ not_lt.mp hk)
          · rintro (⟨h, _⟩ | h) s hs <;> [exact h s hs; exact h s hs.le]
        have hdisj : Disjoint (Aset k) (C (k + 1)) := by
          rw [Set.disjoint_left]; intro ω h1 h2
          simp only [Aset, C, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
            Set.mem_ofPred_eq] at h1 h2
          exact (not_lt.mpr (h2 k (Nat.lt_succ_self k))) h1.2
        have hCk1_m0 : MeasurableSet[ℱ k] (C (k + 1)) :=
          MeasurableSet.biInter (Set.to_countable _) fun s hs ↦
            ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) _ (hYm s measurableSet_Iic)
        have hsplit_int : ∫ ω in C k, Y k ω ∂μ =
            ∫ ω in Aset k, Y k ω ∂μ + ∫ ω in C (k + 1), Y k ω ∂μ := by
          rw [hCsplit]
          exact setIntegral_union hdisj (ℱ.le _ _ hCk1_m0)
            (hY_int k).integrableOn (hY_int k).integrableOn
        have hsup := hsuper k hCk1_m0
        rw [Finset.sum_range_succ]
        linarith
    have hU_eq : (⋃ t ∈ Finset.range (N + 1), {ω | L < Y t ω}) =
        ⋃ k ∈ Finset.range (N + 1), Aset k := by
      ext ω
      simp only [Aset, C, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
        Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨t, ht, hLt⟩
        classical
        have hex : ∃ t, L < Y t ω := ⟨t, hLt⟩
        refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hLt) ht, fun s hs ↦ ?_,
          Nat.find_spec hex⟩
        exact not_lt.mp (Nat.find_min hex hs)
      · rintro ⟨k, hk, _, hLk⟩; exact ⟨k, hk, hLk⟩
    have hdisj_A : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint Aset := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]; intro ω ha hb
      simp only [Aset, C, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
        Set.mem_ofPred_eq] at ha hb
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact (not_lt.mpr (hb.1 a hlt)) ha.2
      · exact (not_lt.mpr (ha.1 b hlt)) hb.2
    have hL_sum : L * μ.real (⋃ k ∈ Finset.range (N + 1), Aset k) ≤
        ∑ k ∈ Finset.range (N + 1), ∫ ω in Aset k, Y k ω ∂μ := by
      rw [measureReal_def, measure_biUnion_finset hdisj_A fun k _ ↦ ℱ.le k _ (hAm k),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hconst : L * μ.real (Aset k) = ∫ _ in Aset k, L ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      rw [← measureReal_def, hconst]
      refine setIntegral_mono_on (integrable_const L).integrableOn (hY_int k).integrableOn
        (ℱ.le k _ (hAm k)) fun ω hω ↦ hω.2.le
    have hC_nn : 0 ≤ ∫ ω in C (N + 1), Y (N + 1) ω ∂μ :=
      setIntegral_nonneg (ℱ.le _ _ (hCm _)) fun ω _ ↦ (Real.exp_pos _).le
    rw [hU_eq]
    linarith [htele (N + 1)]
  refine ⟨θinf, hθinf_pos, (∫ ω, Y 0 ω ∂μ) + 1,
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ (Real.exp_pos _).le) one_pos,
    fun lam ↦ ?_⟩
  let L : ℝ := Real.exp (θinf * lam)
  have hL_pos : 0 < L := Real.exp_pos _
  have hsub : {ω | ∃ t : ℕ, lam < substMartingale α r ρ t ω} ⊆ {ω | ∃ t : ℕ, L < Y t ω} := by
    rintro ω ⟨t, ht⟩
    refine ⟨t, Real.exp_lt_exp.mpr ?_⟩
    by_cases hlam : 0 ≤ lam
    · calc θinf * lam ≤ θ t * lam := mul_le_mul_of_nonneg_right (hθinf_le t) hlam
        _ < θ t * substMartingale α r ρ t ω := mul_lt_mul_of_pos_left ht (hθ_pos t)
    · have hlt0 : θinf * lam < 0 := mul_neg_of_pos_of_neg hθinf_pos (not_le.mp hlam)
      exact hlt0.trans_le (mul_nonneg (hθ_pos t).le
        (substMartingale_nonneg α (fun i ↦ (hr i).le) hρ0.le t ω))
  have hU_eq : {ω | ∃ t : ℕ, L < Y t ω} =
      ⋃ N : ℕ, ⋃ t ∈ Finset.range (N + 1), {ω | L < Y t ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, t, Nat.lt_succ_self t, ht⟩, fun ⟨_, t, _, ht⟩ ↦ ⟨t, ht⟩⟩
  have hmono : Monotone fun N : ℕ ↦ ⋃ t ∈ Finset.range (N + 1), {ω | L < Y t ω} :=
    fun a b hab ↦ Set.biUnion_mono (Finset.range_mono (Nat.add_le_add_right hab 1)) fun _ _ ↦ le_rfl
  have hlim_U : Tendsto (fun N : ℕ ↦ μ.real (⋃ t ∈ Finset.range (N + 1), {ω | L < Y t ω}))
      atTop (𝓝 (μ.real {ω | ∃ t : ℕ, L < Y t ω})) := by
    rw [hU_eq]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hmono)
  have hle_exp : μ.real {ω | ∃ t : ℕ, L < Y t ω} ≤ (∫ ω, Y 0 ω ∂μ) * Real.exp (-θinf * lam) := by
    have hbd : ∀ N : ℕ, μ.real (⋃ t ∈ Finset.range (N + 1), {ω | L < Y t ω}) ≤
        (∫ ω, Y 0 ω ∂μ) * Real.exp (-θinf * lam) := fun N ↦ by
      rw [show -θinf * lam = -(θinf * lam) by ring, Real.exp_neg, ← div_eq_mul_inv,
        le_div_iff₀ hL_pos, mul_comm]
      exact hville N hL_pos
    exact le_of_tendsto hlim_U (.of_forall hbd)
  calc μ.real {ω | ∃ t : ℕ, lam < substMartingale α r ρ t ω}
      ≤ μ.real {ω | ∃ t : ℕ, L < Y t ω} := measureReal_mono hsub
    _ ≤ (∫ ω, Y 0 ω ∂μ) * Real.exp (-θinf * lam) := hle_exp
    _ ≤ ((∫ ω, Y 0 ω ∂μ) + 1) * Real.exp (-θinf * lam) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end ExponentialMaximalTail

/-! ### 3. Concrete `Fin 2` witness -/

section Witness

private def fin2LimitProbs : ∀ _ : Fin 2, PMF (Fin 2) := fun _ ↦
  PMF.ofFintype ![((1 / 2 : NNReal) : ℝ≥0∞), ((1 / 2 : NNReal) : ℝ≥0∞)] (by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast; norm_num)

private def fin2LimitOffspring : ∀ _ : Fin 2, Fin 2 → (Fin 2 → ℕ)
  | _, 0 => ![2, 0]
  | _, 1 => ![2, 2]

private lemma fin2Limit_props :
    let M := offspringMeanMatrix fin2LimitProbs fin2LimitOffspring
    let r : Fin 2 → ℝ := ![1, 1]
    let l : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    M.IsPrimitive ∧ Matrix.perronRoot M = 3 ∧
      (∀ i, 0 < r i) ∧ (∀ i, 0 < l i) ∧ l ⬝ᵥ r = 1 ∧
      M *ᵥ r = (3 : ℝ) • r ∧ l ᵥ* M = (3 : ℝ) • l ∧
      (∀ i k, fin2LimitProbs i k ≠ 0 → ∃ j, 0 < fin2LimitOffspring i k j) := by
  intro M r l
  have hM_entry (i j : Fin 2) : M i j = if j = 0 then 2 else 1 := by
    fin_cases j
    · simp [M, offspringMeanMatrix_apply, fin2LimitProbs, fin2LimitOffspring, Fin.sum_univ_two]
      norm_num
    · simp [M, offspringMeanMatrix_apply, fin2LimitProbs, fin2LimitOffspring, Fin.sum_univ_two]
  have hprim : M.IsPrimitive := by
    refine ⟨fun i j ↦ ?_, ⟨1, one_pos, fun i j ↦ ?_⟩⟩
    · rw [hM_entry]; split_ifs <;> positivity
    · rw [pow_one, hM_entry]; split_ifs <;> positivity
  have hMr : M *ᵥ r = (3 : ℝ) • r := by
    ext i; fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM_entry, r]; norm_num
  have hlM : l ᵥ* M = (3 : ℝ) • l := by
    ext j; fin_cases j <;>
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hM_entry, l]; norm_num
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hl_pos : ∀ i, 0 < l i := fun i ↦ by fin_cases i <;> norm_num [l]
  have hlr : l ⬝ᵥ r = 1 := by simp [dotProduct, Fin.sum_univ_two, l, r]; norm_num
  have hroot : Matrix.perronRoot M = 3 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hprim.isIrreducible (by norm_num) hr_pos hMr
  have hnoext : ∀ i k, fin2LimitProbs i k ≠ 0 → ∃ j, 0 < fin2LimitOffspring i k j := by
    intro i k _; fin_cases k <;> exact ⟨0, by simp [fin2LimitOffspring]⟩
  exact ⟨hprim, hroot, hr_pos, hl_pos, hlr, hMr, hlM, hnoext⟩

private lemma nontrivial_canonicalSubstSample_fin2Limit :
    Nontrivial (CanonicalSubstSample (Fin 2) (fun _ ↦ Fin 2)) :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ zero_ne_one (congrFun (congrFun h (0, 0, 0)) 0)⟩

/-- Positive non-vacuity witness on `Fin 2` for Kesten–Stigum convergence, positivity,
full-vector asymptotics, pathwise sandwich, and exponential maximal tails. -/
theorem witness_fin2_kesten_stigum :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (p : ∀ _ : Fin 2, PMF (Fin 2))
      (offspring : ∀ _ : Fin 2, Fin 2 → (Fin 2 → ℕ)) (α : ℕ → Ω → (Fin 2 → ℕ))
      (r l : Fin 2 → ℝ) (ρ : ℝ),
      IsStochasticSubstitutionProcess ℱ μ p offspring α ∧
      (offspringMeanMatrix p offspring).IsPrimitive ∧
      1 < ρ ∧ Matrix.perronRoot (offspringMeanMatrix p offspring) = ρ ∧
      (∀ i, 0 < r i) ∧ (∀ i, 0 < l i) ∧ l ⬝ᵥ r = 1 ∧
      offspringMeanMatrix p offspring *ᵥ r = ρ • r ∧
      l ᵥ* offspringMeanMatrix p offspring = ρ • l ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ substMartingale α r ρ t ω) atTop
        (𝓝 (substLimit α r ρ ω))) ∧
      (∀ᵐ ω ∂μ, 0 < substLimit α r ρ ω) ∧
      (∀ᵐ ω ∂μ, ∀ j, Tendsto (fun t ↦ (α t ω j : ℝ) / ρ ^ t) atTop
        (𝓝 (l j * substLimit α r ρ ω))) ∧
      (∀ᵐ ω ∂μ, ∃ c > 1, ∀ t : ℕ, c⁻¹ * ρ ^ t ≤ ∑ j, (α t ω j : ℝ) ∧
        ∑ j, (α t ω j : ℝ) ≤ c * ρ ^ t) ∧
      (∃ θ > 0, ∃ C > 0, ∀ lam : ℝ,
        μ.real {ω | ∃ t : ℕ, lam < substMartingale α r ρ t ω} ≤ C * Real.exp (-θ * lam)) := by
  let r : Fin 2 → ℝ := ![1, 1]
  let l : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  let α := canonicalSubstProcess fin2LimitOffspring ![1, 0]
  have hproc := isStochasticSubstitutionProcess_canonicalSubstProcess
    fin2LimitProbs fin2LimitOffspring ![1, 0]
  obtain ⟨hprim, hroot, hr, hl, hlr, hMr, hlM, hnoext⟩ := fin2Limit_props
  have hρ : (1 : ℝ) < 3 := by norm_num
  have hpos0 : ∀ᵐ ω ∂(canonicalSubstMeasure fin2LimitProbs), ∃ i, 0 < α 0 ω i :=
    .of_forall fun _ ↦ ⟨0, by dsimp [α]; simp⟩
  have hpos := (ae_substLimit_pos hproc hr hρ hMr hnoext).and hpos0 |>.mono fun ω ⟨h1, h2⟩ ↦ h1 h2
  have hbetween : ∀ᵐ ω ∂(canonicalSubstMeasure fin2LimitProbs),
      ∃ c > 1, ∀ t : ℕ, c⁻¹ * (3 : ℝ) ^ t ≤ ∑ j, (α t ω j : ℝ) ∧
        ∑ j, (α t ω j : ℝ) ≤ c * (3 : ℝ) ^ t := by
    have hbt := ae_exists_sum_between hproc hprim (hroot ▸ hρ) hnoext
    filter_upwards [hbt, hpos0] with ω h1 h2
    simpa [hroot] using h1 h2
  have hvec := ae_tendsto_div_pow hproc hr hlr hρ hMr hlM hprim
  exact ⟨CanonicalSubstSample (Fin 2) (fun _ ↦ Fin 2), nontrivial_canonicalSubstSample_fin2Limit,
    inferInstance, canonicalSubstFiltration _, canonicalSubstMeasure fin2LimitProbs,
    inferInstance, fin2LimitProbs, fin2LimitOffspring, α, r, l, 3,
    hproc, hprim, hρ, hroot, hr, hl, hlr, hMr, hlM,
    ae_tendsto_substLimit hproc hr hρ hMr, hpos, hvec, hbetween,
    exists_exp_maximal_tail_of_isStochasticSubstitutionProcess hproc hr hρ hMr 1
      (.of_forall fun _ ↦ by simp [canonicalSubstProcess_zero])⟩

end Witness

end ProbabilityTheory
