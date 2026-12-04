module

public import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerResolvent
public import PaperLib.InformationTheory.MimoCapacity.CdsFixedPoint

import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerConcentration
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerDualDeriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Exact Complex Gaussian Dual-Resolvent Stein Identity for Weichselberger MIMO Channels

This module proves the exact complex Gaussian integration-by-parts (Stein) identity for the
transmit-side dual resolvent `1 - weichselbergerDualRes` under `weichselbergerMeasure`. All results
are proved under standard Lean axioms.

## Main results

* `PaperLib.InformationTheory.integral_one_sub_weichselbergerDualRes_apply`
  (`\label{thm:mimo-weichselberger-dual-stein}`).

## References

* R. Couillet, M. Debbah, and J. W. Silverstein, *A deterministic equivalent for the analysis of
  correlated MIMO multiple access channels*, IEEE Trans. Inf. Theory 57(6) (2011), 3493–3514.
* A.-A. Lu, X. Gao, and C. Xiao, *Free deterministic equivalents for the analysis of MIMO multiple
  access channel for arbitrary antenna configurations*, IEEE Trans. Inf. Theory 62(8) (2016),
  4604–4629.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace PaperLib.InformationTheory

/-! ### 1. Private integration and bound helpers -/

private lemma continuous_finset_sum_h {X ι M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_h {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_h {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_h s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_sum2_congr {X α β : Type*} [MeasurableSpace X] {μ : Measure X}
    [Fintype α] [Fintype β] {f g : α → β → X → ℂ} {c : α → β → ℂ}
    (hf : ∀ a b, Integrable (fun x ↦ c a b * f a b x) μ)
    (hg : ∀ a b, Integrable (fun x ↦ c a b * g a b x) μ)
    (heq : ∀ a b, ∫ x, f a b x ∂μ = ∫ x, g a b x ∂μ) :
    ∫ x, ∑ a, ∑ b, c a b * f a b x ∂μ = ∫ x, ∑ a, ∑ b, c a b * g a b x ∂μ := by
  rw [integral_finset_sum_h Finset.univ fun a _ ↦
      integrable_finset_sum_h Finset.univ fun b _ ↦ hf a b,
    integral_finset_sum_h Finset.univ fun a _ ↦
      integrable_finset_sum_h Finset.univ fun b _ ↦ hg a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finset_sum_h Finset.univ fun b _ ↦ hf a b,
    integral_finset_sum_h Finset.univ fun b _ ↦ hg a b]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_const_mul, integral_const_mul, heq a b]

private lemma sum3_rotate {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]


private lemma one_sub_one_add_inv_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hu : IsUnit (1 + A)) :
    (1 : Matrix m m ℂ) - (1 + A)⁻¹ = A * (1 + A)⁻¹ := by
  have hmul : (1 + A) * (1 + A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [Matrix.add_mul, Matrix.one_mul] at hmul; exact (eq_sub_of_add_eq' hmul).symm

private lemma norm_mat_mul_le_of_entry_le_one {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (i : m) (j : p) (hB : ∀ l, ‖B l j‖ ≤ 1) :
    ‖(A * B) i j‖ ≤ ∑ l : n, ‖A i l‖ := by
  rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hB l) (norm_nonneg _)).trans_eq (mul_one _)

private lemma star_dotProduct_self_re_eq_sum_norm_sq {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma star_dotProduct_self_re_nonneg {n : Type*} [Fintype n] (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_re_eq_sum_norm_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _


private lemma star_mulVec_dotProduct_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private lemma col_eq_mulVec_single {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (j : n) : A.col j = A *ᵥ Pi.single j (1 : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma conjTranspose_mul_mul_apply {m n : Type*} [Fintype m]
    (A : Matrix m n ℂ) (M : Matrix m m ℂ) (i j : n) :
    (Aᴴ * M * A) i j = star (A.col i) ⬝ᵥ (M *ᵥ A.col j) := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Matrix.col_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private lemma posSemidef_cauchy_schwarz {m : Type*} [Fintype m]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (x y : m → ℂ) :
    ‖star x ⬝ᵥ (R *ᵥ y)‖ ^ 2 ≤ (star x ⬝ᵥ (R *ᵥ x)).re * (star y ⬝ᵥ (R *ᵥ y)).re := by
  classical
  set S : Matrix m m ℂ := CFC.sqrt R
  have hsq : S * S = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  have hdot : ∀ u v : m → ℂ, star u ⬝ᵥ (R *ᵥ v) = star (S *ᵥ u) ⬝ᵥ (S *ᵥ v) := fun u v ↦ by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hS, hsq]
  rw [hdot x y, hdot x x, hdot y y, star_dotProduct_self_re_eq_sum_norm_sq,
    star_dotProduct_self_re_eq_sum_norm_sq]
  have h1 : ‖star (S *ᵥ x) ⬝ᵥ (S *ᵥ y)‖ ≤ ∑ i, ‖(S *ᵥ x) i‖ * ‖(S *ᵥ y) i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, norm_mul, norm_star])
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖(S *ᵥ x) i‖) (fun i ↦ ‖(S *ᵥ y) i‖))

private lemma norm_quad_res_le_sqrt_prod {m : Type*} [Fintype m] {R : Matrix m m ℂ}
    (hR : R.PosSemidef) {u v : m → ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hu : (star u ⬝ᵥ (R *ᵥ u)).re ≤ a) (hv : (star v ⬝ᵥ (R *ᵥ v)).re ≤ b) :
    ‖star u ⬝ᵥ (R *ᵥ v)‖ ≤ Real.sqrt a * Real.sqrt b := by
  rw [← Real.sqrt_mul ha, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt ((posSemidef_cauchy_schwarz hR u v).trans
    (mul_le_mul hu hv (hR.re_dotProduct_nonneg v) ha))


private lemma re_dotProduct_le_of_posSemidef_sub {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hAB : (B - A).PosSemidef) (v : m → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have hq : 0 ≤ (star v ⬝ᵥ ((B - A) *ᵥ v)).re := hAB.re_dotProduct_nonneg v
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hq; linarith

private lemma re_dotProduct_res_le_self {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℂ} (hR1 : (1 - R).PosSemidef) (u : m → ℂ) :
    (star u ⬝ᵥ (R *ᵥ u)).re ≤ (star u ⬝ᵥ u).re := by
  simpa only [Matrix.one_mulVec] using re_dotProduct_le_of_posSemidef_sub hR1 u

private lemma re_dotProduct_res_single_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℂ} (hR1 : (1 - R).PosSemidef) (b : m) :
    (star (Pi.single b (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ))).re ≤ 1 := by
  simpa [dotProduct, Pi.single_apply] using re_dotProduct_res_le_self hR1 (Pi.single b (1 : ℂ))

private lemma norm_star_dot_res_le {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (hR1 : (1 - R).PosSemidef) (u v : m → ℂ) :
    ‖star u ⬝ᵥ (R *ᵥ v)‖ ≤ Real.sqrt ((star u ⬝ᵥ u).re) * Real.sqrt ((star v ⬝ᵥ v).re) :=
  norm_quad_res_le_sqrt_prod hR (star_dotProduct_self_re_nonneg u)
    (re_dotProduct_res_le_self hR1 u) (re_dotProduct_res_le_self hR1 v)

private lemma norm_entry_le_one_of_posSemidef {m : Type*} [Finite m] [DecidableEq m]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (hR1 : (1 - R).PosSemidef) (a b : m) :
    ‖R a b‖ ≤ 1 := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [show R a b = star (Pi.single a (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ)) by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]]
  simpa [dotProduct, Pi.single_apply] using
    norm_star_dot_res_le hR hR1 (Pi.single a 1) (Pi.single b 1)

private lemma isUnit_one_add_dualGram {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hσ : 0 ≤ σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    IsUnit ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) +
      ((σsq⁻¹ : ℝ) : ℂ) • (CFC.sqrt (Q k) * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ *
        (FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ * FR k *
        weichselbergerHadamard (Ωtilde k) (H k) * CFC.sqrt (Q k))) := by
  have hD := weichselbergerDualRes_posDef FR Ωtilde hσ hQ H k; rw [weichselbergerDualRes_def] at hD
  have hdet := hD.det_pos.ne'; rw [Matrix.det_nonsing_inv] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h0 ↦ by
    rw [h0, Ring.inverse_zero] at hdet; exact hdet rfl)


private lemma integrable_norm_realPairToComplex {ι : Type*} [Fintype ι] (idx : ι) :
    Integrable (fun x : ι × Bool → ℝ ↦ ‖realPairToComplex x idx‖) (complexGaussianRealPi ι) := by
  rw [complexGaussianRealPi_def]
  have ha : ∀ c : Bool, Integrable (fun x : ι × Bool → ℝ ↦ |x (idx, c)|)
      (Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1) := fun c ↦
    (measurePreserving_eval (fun _ : ι × Bool ↦ ProbabilityTheory.gaussianReal 0 1)
      (idx, c)).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  refine ((ha false).add (ha true)).mono'
    (((continuous_apply idx).comp continuous_realPairToComplex).norm.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), realPairToComplex_apply, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact (div_le_self (norm_nonneg _)
    (by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num)).trans
    ((norm_add_le _ _).trans (by simp [Complex.norm_I]))


/-- **Exact complex Gaussian Stein identity for the transmit-side dual resolvent `1 - D_k(H)`**
(entrywise form). Under `weichselbergerMeasure K N n`, for every `p, q : Fin (n k)`,
`𝔼[(1 - D_k(H)) p q] = 𝔼[(S_k * cdsXiGeneral (fun _ ↦ 1) Ω (γ(H)) k * S_k * D_k(H)) p q]`,
where `S_k = CFC.sqrt (Q k)` and `Ω k' i m = (Ωtilde k' i m)^2`. -/
theorem integral_one_sub_weichselbergerDualRes_apply
    {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hQ_psd : ∀ k, (Q k).PosSemidef) (k : Fin K) (p q : Fin (n k)) :
    let Ω : ∀ k', Matrix (Fin N) (Fin (n k')) ℝ :=
      fun k' ↦ Matrix.of fun i m ↦ (Ωtilde k' i m) ^ 2
    let S := CFC.sqrt (Q k)
    ∫ H, ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
        weichselbergerDualRes FR Ωtilde σsq Q H k) p q
        ∂weichselbergerMeasure K N n =
      ∫ H, (S * cdsXiGeneral (fun _ ↦ 1) Ω (weichselbergerGamma FR Ωtilde σsq Q H) k * S *
        weichselbergerDualRes FR Ωtilde σsq Q H k) p q
        ∂weichselbergerMeasure K N n := by
  intro Ω S; let ι := (k' : Fin K) × Fin N × Fin (n k'); let Φ := realToWeichselberger K N n
  have hD_bd : ∀ H r s, ‖weichselbergerDualRes FR Ωtilde σsq Q H k r s‖ ≤ 1 := fun H r s ↦
    norm_entry_le_one_of_posSemidef
      (weichselbergerDualRes_posDef FR Ωtilde hσ.le hQ_psd H k).posSemidef
      (weichselbergerDualRes_le_one FR Ωtilde hσ.le hQ_psd H k) r s
  have hS_xi : ∀ (γ : Fin K → Fin N → ℝ) (a r : Fin (n k)),
      (S * cdsXiGeneral (fun _ ↦ 1) Ω γ k * S) a r =
        ∑ m : Fin (n k), S a m * ((∑ i : Fin N, Ω k i m * γ k i : ℝ) : ℂ) * S m r :=
      fun γ a r ↦ by
    rw [cdsXiGeneral_def, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, cdsGain_apply]
  have hcont_rhs : Continuous (fun H ↦
      S * cdsXiGeneral (fun _ ↦ 1) Ω (weichselbergerGamma FR Ωtilde σsq Q H) k * S *
        weichselbergerDualRes FR Ωtilde σsq Q H k) := by
    refine Continuous.matrix_mul (continuous_matrix fun a r ↦ ?_)
      (continuous_weichselbergerDualRes FR Ωtilde hσ.le hQ_psd k)
    simp only [hS_xi]
    exact continuous_finset_sum_h Finset.univ fun m _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finset_sum_h Finset.univ fun i _ ↦
          continuous_const.mul (continuous_weichselbergerGamma FR Ωtilde hσ.le hQ_psd k i)))).mul
        continuous_const
  have hcont_lhs_pq : Continuous (fun H : WeichselbergerSample K N n ↦
      ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
        weichselbergerDualRes FR Ωtilde σsq Q H k) p q) :=
    (continuous_apply q).comp ((continuous_apply p).comp
      (continuous_const.sub (continuous_weichselbergerDualRes FR Ωtilde hσ.le hQ_psd k)))
  have hcont_rhs_pq : Continuous (fun H : WeichselbergerSample K N n ↦
      (S * cdsXiGeneral (fun _ ↦ 1) Ω (weichselbergerGamma FR Ωtilde σsq Q H) k * S *
        weichselbergerDualRes FR Ωtilde σsq Q H k) p q) :=
    (continuous_apply q).comp ((continuous_apply p).comp hcont_rhs)
  have : ∀ k', SecondCountableTopology (Matrix (Fin N) (Fin (n k')) ℂ) := fun k' ↦
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
      (X := fun _ : Fin N ↦ Fin (n k') → ℂ)
  have : ∀ k', OpensMeasurableSpace (Matrix (Fin N) (Fin (n k')) ℂ) := fun k' ↦
    Pi.opensMeasurableSpace (X := fun _ : Fin N ↦ Fin (n k') → ℂ)
  have : OpensMeasurableSpace (WeichselbergerSample K N n) := Pi.opensMeasurableSpace
  rw [show weichselbergerMeasure K N n = (complexGaussianRealPi ι).map Φ by
      rw [weichselbergerMeasure_def, map_realToWeichselberger_eq],
    integral_map (measurable_realToWeichselberger K N n).aemeasurable
      hcont_lhs_pq.aestronglyMeasurable,
    integral_map (measurable_realToWeichselberger K N n).aemeasurable
      hcont_rhs_pq.aestronglyMeasurable]
  have hlhs_exp : ∀ x, ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
      weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) p q =
      ((σsq⁻¹ : ℝ) : ℂ) * ∑ m : Fin (n k), ∑ i : Fin N,
        (S p m * (Ωtilde k i m : ℂ)) * (star (realPairToComplex x ⟨k, i, m⟩) *
          (((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹ *
            (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * S) *
            weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) i q)) := fun x ↦ by
    set H := Φ x; set D := weichselbergerDualRes FR Ωtilde σsq Q H k
    set Winv := (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹
    set G := weichselbergerHadamard (Ωtilde k) (H k)
    set X := ((σsq⁻¹ : ℝ) : ℂ) • (S * Gᴴ * (FR k)ᴴ * Winv * FR k * G * S)
    have h1D : (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - D = X * D := by
      rw [show D = (1 + X)⁻¹ from weichselbergerDualRes_def FR Ωtilde σsq Q H k]
      exact one_sub_one_add_inv_eq (isUnit_one_add_dualGram FR Ωtilde hσ.le hQ_psd H k)
    set Y := (FR k)ᴴ * Winv * (FR k * G * S) * D
    rw [h1D, show X * D = ((σsq⁻¹ : ℝ) : ℂ) • (S * (Gᴴ * Y)) by
        simp only [X, Y, Matrix.smul_mul, Matrix.mul_assoc], Matrix.smul_apply, smul_eq_mul]
    congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [show G i m = (Ωtilde k i m : ℂ) * realPairToComplex x ⟨k, i, m⟩ from by
        simp [G, H, Φ, weichselbergerHadamard_apply, realToWeichselberger_apply]]
      simp only [map_mul, Complex.star_def, Complex.conj_ofReal]; ring
  rw [integral_congr_ae (ae_of_all _ hlhs_exp), integral_const_mul]
  have hW_c : Continuous (fun x ↦
      (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹) := by
    have hWg_c : Continuous (fun x ↦ weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k) := by
      simp_rw [weichselbergerLeaveOneGram_def]
      refine continuous_const.add
        ((continuous_finset_sum_h _ fun j _ ↦ ?_).const_smul ((σsq⁻¹ : ℝ) : ℂ))
      have hGj : Continuous (fun x ↦ weichselbergerHadamard (Ωtilde j) (Φ x j)) :=
        continuous_matrix fun a b ↦ (contDiff_weichselbergerHadamard_entry Ωtilde j a b).continuous
      have hGjH : Continuous (fun x ↦ (weichselbergerHadamard (Ωtilde j) (Φ x j))ᴴ) :=
        continuous_matrix fun a b ↦ continuous_star.comp
          ((continuous_apply a).comp ((continuous_apply b).comp hGj))
      exact (((continuous_const.matrix_mul hGj).matrix_mul continuous_const).matrix_mul
        hGjH).matrix_mul continuous_const
    have hdet_ne : ∀ x, (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k).det ≠ 0 := fun x ↦
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (weichselbergerLeaveOneGram_posDef FR Ωtilde hσ.le hQ_psd (Φ x) k).isUnit).ne_zero
    have hinv_eq : (fun x ↦ (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹) =
        fun x ↦ ((weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k).det)⁻¹ •
          (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k).adjugate := by
      funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (hWg_c.matrix_det.inv₀ hdet_ne).smul hWg_c.matrix_adjugate
  have hD_c := (continuous_weichselbergerDualRes FR Ωtilde hσ.le hQ_psd k).comp
    (continuous_realToWeichselberger K N n)
  have hR_c := (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd).comp
    (continuous_realToWeichselberger K N n)
  have hG_c : Continuous (fun x ↦ weichselbergerHadamard (Ωtilde k) (Φ x k)) :=
    continuous_matrix fun j m' ↦ (contDiff_weichselbergerHadamard_entry Ωtilde k j m').continuous
  have hint_term : ∀ (m : Fin (n k)) (i : Fin N),
      Integrable (fun x ↦ (S p m * (Ωtilde k i m : ℂ)) * (star (realPairToComplex x ⟨k, i, m⟩) *
        (((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹ *
          (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * S) *
          weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) i q)))
        (complexGaussianRealPi ι) := fun m i ↦ by
    refine Integrable.const_mul ?_ _
    have hcont : Continuous (fun x ↦ star (realPairToComplex x ⟨k, i, m⟩) *
        (((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹ *
          (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * S) *
          weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) i q)) :=
      (continuous_star.comp ((continuous_apply (⟨k, i, m⟩ : ι)).comp
        continuous_realPairToComplex)).mul
        ((continuous_apply q).comp ((continuous_apply i).comp
          (((continuous_const.matrix_mul hW_c).matrix_mul
            ((continuous_const.matrix_mul hG_c).matrix_mul continuous_const)).matrix_mul hD_c)))
    refine ((integrable_norm_realPairToComplex (⟨k, i, m⟩ : ι)).mul_const
      (Real.sqrt ((star ((FR k).col i) ⬝ᵥ (FR k).col i).re) * Real.sqrt σsq)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, norm_star]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hmv : (((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹ *
        (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * S) *
        weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) i q) =
        ((((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹ *
          (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * S) *
          weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) *ᵥ Pi.single q (1 : ℂ)) i) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hq1 : (star (Pi.single q (1 : ℂ) : Fin (n k) → ℂ) ⬝ᵥ Pi.single q (1 : ℂ)).re = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [hmv]
    simpa only [hq1, mul_one] using
      norm_FRH_Winv_BD_mulVec_le FR Ωtilde hσ hQ_psd (Φ x) k i (Pi.single q (1 : ℂ))
  have hrhs_term : ∀ (m : Fin (n k)) (i : Fin N),
      Integrable (fun x ↦ (S p m * (Ωtilde k i m : ℂ)) * ((Ωtilde k i m : ℂ) *
        (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x) * FR k) i i) *
        ((S * weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) m q)))
        (complexGaussianRealPi ι) := fun m i ↦ by
    have hcont : Continuous (fun x ↦ (S p m * (Ωtilde k i m : ℂ)) * ((Ωtilde k i m : ℂ) *
        (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x) * FR k) i i) *
        ((S * weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) m q))) :=
      continuous_const.mul ((continuous_const.mul
        ((continuous_apply i).comp ((continuous_apply i).comp
          ((continuous_const.matrix_mul hR_c).matrix_mul continuous_const)))).mul
        ((continuous_apply q).comp ((continuous_apply m).comp (continuous_const.matrix_mul hD_c))))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (‖S p m * (Ωtilde k i m : ℂ)‖ * (‖(Ωtilde k i m : ℂ)‖ *
        (star ((FR k).col i) ⬝ᵥ (FR k).col i).re * (∑ r : Fin (n k), ‖S m r‖)))
      (ae_of_all _ fun x ↦ ?_)
    have h1 : ‖((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x) * FR k) i i‖ ≤
        (star ((FR k).col i) ⬝ᵥ (FR k).col i).re := by
      rw [conjTranspose_mul_mul_apply, ← Real.mul_self_sqrt (star_dotProduct_self_re_nonneg _)]
      exact norm_star_dot_res_le
        (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd (Φ x)).posSemidef
        (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd (Φ x)) _ _
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      (norm_mat_mul_le_of_entry_le_one _ _ m q fun r ↦ hD_bd (Φ x) r q)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (star_dotProduct_self_re_nonneg _)))
      (by positivity)
  rw [integral_sum2_congr hint_term hrhs_term
      fun m i ↦ weichselbergerDualRes_stein_entry FR Ωtilde hσ hQ_psd k i m q,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hγ_c : ∀ i : Fin N, ((σsq⁻¹ : ℝ) : ℂ) *
      (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x) * FR k) i i) =
      (weichselbergerGamma FR Ωtilde σsq Q (Φ x) k i : ℂ) := fun i ↦ by
    have hpsd := (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd
      (Φ x)).posSemidef.conjTranspose_mul_mul_same (FR k)
    apply Complex.ext
    · rw [weichselbergerGamma_def, ← conjTranspose_mul_mul_apply]; simp
    · simp [(Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).2.symm]
  have hlhs_g : ((σsq⁻¹ : ℝ) : ℂ) * ∑ m : Fin (n k), ∑ i : Fin N,
      (S p m * (Ωtilde k i m : ℂ)) * ((Ωtilde k i m : ℂ) *
        (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x) * FR k) i i) *
        ((S * weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) m q)) =
      ∑ m : Fin (n k), ∑ i : Fin N,
        S p m * ((Ωtilde k i m : ℂ) ^ 2 * (weichselbergerGamma FR Ωtilde σsq Q (Φ x) k i : ℂ)) *
          ((S * weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) m q) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← hγ_c i]; ring
  dsimp only; rw [hlhs_g]
  simp only [Matrix.mul_apply, hS_xi, Ω, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Finset.mul_sum, Finset.sum_mul]
  rw [sum3_rotate (f := fun m i r ↦ S p m * ((Ωtilde k i m : ℂ) ^ 2 *
    (weichselbergerGamma FR Ωtilde σsq Q (Φ x) k i : ℂ)) *
      (S m r * weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k r q))]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### 3. Concrete `Fin 2` non-vacuity witness -/

/-- **Concrete `Fin 2` witness** for the transmit-side dual complex Gaussian Stein identity on a
nontrivial $2 \times 2$ Weichselberger channel with non-diagonal Hermitian PSD transmit covariance
`Q` and non-uniform variance profile `Ωtilde`. -/
private theorem exists_weichselbergerDualStein_witness :
    Nontrivial (Fin 2) ∧
      let FR : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
      let Ωtilde : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 2], ![2, 1]]
      let Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ :=
        fun _ ↦ Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
      (∀ (k : Fin 1) (p q : Fin 2),
        ∫ H, ((1 : Matrix (Fin 2) (Fin 2) ℂ) - weichselbergerDualRes FR Ωtilde 1 Q H k) p q
            ∂weichselbergerMeasure 1 2 (fun _ ↦ 2) =
          ∫ H, (CFC.sqrt (Q k) * cdsXiGeneral (fun _ ↦ 1)
            (fun k' ↦ Matrix.of fun i m ↦ (Ωtilde k' i m) ^ 2)
            (weichselbergerGamma FR Ωtilde 1 Q H) k * CFC.sqrt (Q k) *
            weichselbergerDualRes FR Ωtilde 1 Q H k) p q
            ∂weichselbergerMeasure 1 2 (fun _ ↦ 2)) := by
  refine ⟨inferInstance, ?_⟩
  let FR : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let Ωtilde : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 2], ![2, 1]]
  let Q0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
  let Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Q0
  have hQ_psd : ∀ k : Fin 1, (Q k).PosSemidef := fun k ↦ by
    have hfac : Q0 = (Matrix.of ![![1, 0], ![1, -Complex.I]])ᴴ *
        Matrix.of ![![1, 0], ![1, -Complex.I]] := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Q0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; norm_num
    rw [show Q k = Q0 from rfl, hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  exact fun k p q ↦
    integral_one_sub_weichselbergerDualRes_apply FR Ωtilde Q zero_lt_one hQ_psd k p q

end PaperLib.InformationTheory
