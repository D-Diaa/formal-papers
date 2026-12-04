module

public import PaperLib.Analysis.Spectral.HilbertScale
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Resolvent Drift, Scale-Relative Perturbations, and Spectral Flow Counting on Hilbert Scales

Diagonal resolvents on `H` and `HilbertScale b w hw 1`, Neumann-series stability, Parseval
eigenvalue distance bounds, affine drift recurrences, Kato–Rellich relative-bound Gronwall
crossing estimates, spectral flow counting bounds, and sharpness counterexamples.

## Main declarations

* `HilbertBasis.diagResolvent`, `HilbertBasis.scaleResolvent`: bounded diagonal resolvents.
* `HilbertBasis.isUnit_one_add_comp_diagResolvent`,
  `HilbertBasis.norm_diagResolvent_comp_one_add_inv_le`,
  `HilbertBasis.isUnit_one_add_comp_scaleResolvent`,
  `HilbertBasis.norm_scaleResolvent_comp_one_add_inv_le`: Neumann-series resolvent stability.
* `HilbertBasis.perturbation_dist_le_opNorm`, `HilbertBasis.scale_perturbation_dist_le_opNorm`,
  `HilbertBasis.scale_perturbation_interval_of_nonneg`: Parseval eigenvalue distance bounds.
* `Real.affineDriftSeq`, `Real.affineDriftSeq_eq`, `Real.inv_one_sub_div_pow_le_exp`,
  `Real.tendsto_affineDriftSeq_div_atTop`, `HilbertBasis.scale_zero_crossing_bound_of_norm_lt_one`:
  affine drift sequence and `‖A‖ < 1` zero-crossing bound.
* `HilbertBasis.hilbertScaleNorm_one_le_of_le_add_abs`,
  `HilbertBasis.hilbertScaleNorm_one_le_of_sq_le`,
  `ContinuousLinearMap.abs_inner_le_of_katoRellich`,
  `HilbertBasis.abs_inner_scale_le_of_katoRellich`: scale-to-graph and Rayleigh-drift bounds.
* `Real.abs_eval_zero_le_of_hasDerivAt_bound`, `Real.abs_eval_zero_le_of_hasDerivAt_half`,
  `Real.spectralFlowOfTracks`, `Real.abs_spectralFlowOfTracks_le_ncard_crossing`,
  `Real.abs_spectralFlowOfTracks_le_ncard_of_lipschitz`,
  `Real.abs_spectralFlowOfTracks_le_ncard_of_hasDerivAt_bound`: Gronwall and spectral flow bounds.
* `HilbertBasis.exists_scale_large_norm_counterexample`, `Real.spectralFlowOfTracks_pos_witness`,
  `Real.spectralFlowOfTracks_zero_witness`: `‖A‖ ≥ 1` counterexample and spectral-flow witnesses.
-/

@[expose] public section

open scoped RealInnerProductSpace

private lemma lp_summable_sq {ι : Type*} (y : lp (fun _ : ι ↦ ℝ) 2) :
    Summable fun i ↦ (y i) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)

private lemma lp_norm_sq_eq_tsum {ι : Type*} (y : lp (fun _ : ι ↦ ℝ) 2) :
    ‖y‖ ^ 2 = ∑' i, (y i) ^ 2 := by
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) y
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hlp

private lemma rayleigh_drift_vec_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u Tu Au : E} {s μ θ B : ℝ} (hu : ‖u‖ = 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (heig : Tu + s • Au = μ • u)
    (hKR : ‖Au‖ ≤ θ * ‖Tu‖ + B * ‖u‖) :
    (1 - θ) * ‖Tu‖ ≤ |μ| + B ∧
      |⟪u, Au⟫| ≤ ‖Au‖ ∧ ‖Au‖ ≤ (θ / (1 - θ)) * |μ| + B / (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hnorm_Tu : ‖Tu‖ ≤ |μ| + ‖Au‖ := by
    rw [eq_sub_of_add_eq heig]; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1]
    nlinarith [norm_nonneg Au, hs.2]
  rw [hu, mul_one] at hKR
  have hmain : (1 - θ) * ‖Tu‖ ≤ |μ| + B := by linarith
  have hmul : θ * ‖Tu‖ ≤ (θ / (1 - θ)) * (|μ| + B) := by
    rw [show θ * ‖Tu‖ = (θ / (1 - θ)) * ((1 - θ) * ‖Tu‖) by field_simp [h1θ.ne']]
    exact mul_le_mul_of_nonneg_left hmain (div_nonneg hθ0 h1θ.le)
  refine ⟨hmain, (abs_real_inner_le_norm u Au).trans_eq (by rw [hu, one_mul]), ?_⟩
  calc ‖Au‖ ≤ θ * ‖Tu‖ + B := hKR
    _ ≤ (θ / (1 - θ)) * (|μ| + B) + B := add_le_add hmul le_rfl
    _ = (θ / (1 - θ)) * |μ| + B / (1 - θ) := by field_simp [h1θ.ne']; ring

namespace HilbertBasis

section DiagonalAndScaleResolvents

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma summable_repr_sq (b : HilbertBasis ι ℝ H) (v : H) :
    Summable fun i ↦ (b.repr v i) ^ 2 := by
  simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.summable_norm_sq_inner v

private lemma tsum_repr_sq (b : HilbertBasis ι ℝ H) (v : H) :
    ∑' i, (b.repr v i) ^ 2 = ‖v‖ ^ 2 := by
  simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.tsum_norm_sq_inner v

/-- Bounded diagonal multiplier `i ↦ d i * b.repr v i` preserves `ℓ²` membership when
`|d i| ≤ C` uniformly. -/
theorem memℓp_diagMul (b : HilbertBasis ι ℝ H) (d : ι → ℝ) {C : ℝ}
    (hd : ∀ i, |d i| ≤ C) (v : H) : Memℓp (fun i ↦ d i * b.repr v i) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    ((summable_repr_sq b v).mul_left (C ^ 2))
  have hsq : (d i) ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Norm bound `‖b.repr.symm ⟨fun i ↦ d i * b.repr v i, ...⟩‖ ≤ C * ‖v‖` when `|d i| ≤ C`. -/
theorem norm_diagMul_le (b : HilbertBasis ι ℝ H) (d : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, |d i| ≤ C) (v : H) :
    ‖b.repr.symm ⟨fun i ↦ d i * b.repr v i, b.memℓp_diagMul d hd v⟩‖ ≤ C * ‖v‖ := by
  let y : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun i ↦ d i * b.repr v i, b.memℓp_diagMul d hd v⟩
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hC (norm_nonneg v))).2
  rw [b.repr.symm.norm_map, lp_norm_sq_eq_tsum y]
  have hle : ∑' i, (d i * b.repr v i) ^ 2 ≤ ∑' i, C ^ 2 * (b.repr v i) ^ 2 :=
    (lp_summable_sq y).tsum_le_tsum (fun i ↦ by
      have hd_sq : (d i) ^ 2 ≤ C ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hd_sq (sq_nonneg _))
      ((summable_repr_sq b v).mul_left (C ^ 2))
  rw [tsum_mul_left, tsum_repr_sq b v, ← mul_pow] at hle; exact hle

private lemma basis_smul_eq_of_repr (b : HilbertBasis ι ℝ H) {v : H} {i : ι} {r : ℝ}
    (hv : ∀ j, b.repr v j = r * b.repr (b i) j) : v = r • b i := by
  apply b.repr.injective; ext j
  simp only [hv j, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

section DiagResolvent

variable (b : HilbertBasis ι ℝ H) (t : ι → ℝ) (z : ℝ) {δ : ℝ}
  (hδ : 0 < δ) (hgap : ∀ i, δ ≤ |t i - z|)

/-- Bounded diagonal resolvent `(T - z I)⁻¹ : H →L[ℝ] H` sending `b i ↦ (t i - z)⁻¹ • b i`
under the uniform spectral gap `δ ≤ |t i - z|`. -/
noncomputable def diagResolvent : H →L[ℝ] H :=
  have hinv : ∀ i, |(t i - z)⁻¹| ≤ δ⁻¹ := fun i ↦ by rw [abs_inv]; exact inv_anti₀ hδ (hgap i)
  LinearMap.mkContinuous
    { toFun := fun v ↦ b.repr.symm ⟨fun i ↦ (t i - z)⁻¹ * b.repr v i, b.memℓp_diagMul _ hinv v⟩
      map_add' := fun u v ↦ by
        apply b.repr.injective; ext i
        simp only [map_add, lp.coeFn_add, Pi.add_apply, LinearIsometryEquiv.apply_symm_apply,
          mul_add]
      map_smul' := fun r v ↦ by
        apply b.repr.injective; ext i; simp [mul_left_comm] }
    δ⁻¹ (b.norm_diagMul_le _ (inv_nonneg.mpr hδ.le) hinv)

@[simp, grind =]
theorem repr_diagResolvent_apply (v : H) (i : ι) :
    b.repr (b.diagResolvent t z hδ hgap v) i = (t i - z)⁻¹ * b.repr v i := by
  simp [diagResolvent]

@[simp]
theorem diagResolvent_basis (i : ι) :
    b.diagResolvent t z hδ hgap (b i) = (t i - z)⁻¹ • b i :=
  basis_smul_eq_of_repr b fun j ↦ by
    classical
    rw [b.repr_diagResolvent_apply]
    by_cases hji : j = i <;> simp [hji, b.repr_self, lp.single_apply]

/-- Operator norm bound `‖b.diagResolvent t z hδ hgap‖ ≤ δ⁻¹`. -/
theorem norm_diagResolvent_le : ‖b.diagResolvent t z hδ hgap‖ ≤ δ⁻¹ := by
  dsimp only [diagResolvent]; exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hδ.le) _

/-- Symmetry of the diagonal resolvent in the ambient real inner product. -/
theorem inner_diagResolvent (u v : H) :
    ⟪u, b.diagResolvent t z hδ hgap v⟫ = ⟪b.diagResolvent t z hδ hgap u, v⟫ := by
  have hu := b.hasSum_inner_mul_inner u (b.diagResolvent t z hδ hgap v)
  have hv := b.hasSum_inner_mul_inner (b.diagResolvent t z hδ hgap u) v
  have h1 : ∀ i, ⟪u, b i⟫ = b.repr u i := fun i ↦ by rw [real_inner_comm, b.repr_apply_apply]
  have h2 : ∀ i, ⟪b.diagResolvent t z hδ hgap u, b i⟫ =
      b.repr (b.diagResolvent t z hδ hgap u) i := fun i ↦ by
    rw [real_inner_comm, b.repr_apply_apply]
  simp_rw [h1, h2, ← b.repr_apply_apply, b.repr_diagResolvent_apply] at hu hv
  have hterm : (fun i ↦ b.repr u i * ((t i - z)⁻¹ * b.repr v i)) =
      fun i ↦ (t i - z)⁻¹ * b.repr u i * b.repr v i := by ext i; ring
  exact (hterm ▸ hu).unique hv

end DiagResolvent

/-- Weighted-scale bounded multiplier membership and norm bound for `d i * w i` bounded by `M`. -/
theorem mem_and_norm_scaleMul_le (b : HilbertBasis ι ℝ H) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (d : ι → ℝ) {C M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ C)
    (hwd : ∀ i, (w i * d i) ^ 2 ≤ M ^ 2) (v : H) :
    ∃ hmem : b.MemHilbertScale w 1 (b.repr.symm ⟨fun i ↦ d i * b.repr v i, b.memℓp_diagMul d hd v⟩),
      ‖(⟨b.repr.symm ⟨fun i ↦ d i * b.repr v i, b.memℓp_diagMul d hd v⟩,
        hmem⟩ : HilbertScale b w hw 1)‖ ≤ M * ‖v‖ := by
  have hpt : ∀ i, (w i) ^ (2 * (1 : ℝ)) *
      (b.repr (b.repr.symm ⟨fun i ↦ d i * b.repr v i, b.memℓp_diagMul d hd v⟩) i) ^ 2 ≤
      M ^ 2 * (b.repr v i) ^ 2 := fun i ↦ by
    simp only [LinearIsometryEquiv.apply_symm_apply, mul_one, Real.rpow_two]
    rw [show (w i) ^ 2 * (d i * b.repr v i) ^ 2 = (w i * d i) ^ 2 * (b.repr v i) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hwd i) (sq_nonneg _)
  have hmem : b.MemHilbertScale w 1
      (b.repr.symm ⟨fun i ↦ d i * b.repr v i, b.memℓp_diagMul d hd v⟩) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (hw i).le _) (sq_nonneg _))
      hpt ((summable_repr_sq b v).mul_left (M ^ 2))
  refine ⟨hmem, (abs_le_of_sq_le_sq' ?_ (mul_nonneg hM (norm_nonneg v))).2⟩
  set res : HilbertScale b w hw 1 :=
    ⟨b.repr.symm ⟨fun i ↦ d i * b.repr v i, b.memℓp_diagMul d hd v⟩, hmem⟩
  rw [HilbertScale.norm_eq_hilbertScaleNorm, b.hilbertScaleNorm_sq (fun i ↦ (hw i).le) 1 res.val]
  have hle := Summable.tsum_le_tsum hpt res.mem ((summable_repr_sq b v).mul_left (M ^ 2))
  rw [tsum_mul_left, tsum_repr_sq b v, ← mul_pow] at hle; exact hle

section ScaleResolvent

variable (b : HilbertBasis ι ℝ H) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
  {c_low : ℝ} (hc : 0 < c_low) (hlow : ∀ i, c_low ≤ w i) (t : ι → ℝ) (z : ℝ)
  {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i, w i ≤ M * |t i - z|)

/-- Bounded lifted resolvent `H →L[ℝ] HilbertScale b w hw 1` sending `b i ↦ (t i - z)⁻¹ • b i`
under `w i ≤ M * |t i - z|` and `c_low ≤ w i`. -/
noncomputable def scaleResolvent : H →L[ℝ] HilbertScale b w hw 1 :=
  have hinv : ∀ i, |(t i - z)⁻¹| ≤ (c_low / (M + 1))⁻¹ := fun i ↦ by
    rw [abs_inv]
    refine inv_anti₀ (by positivity) ((div_le_iff₀ (by positivity : 0 < M + 1)).mpr ?_)
    have := (hlow i).trans (hbound i); nlinarith [abs_nonneg (t i - z)]
  have hr2 : ∀ i, (w i * (t i - z)⁻¹) ^ 2 ≤ M ^ 2 := fun i ↦ by
    have hne : t i - z ≠ 0 := fun hz ↦ by have := (hw i).trans_le (hbound i); simp [hz] at this
    have hr : |w i * (t i - z)⁻¹| ≤ M := by
      rw [abs_mul, abs_inv, abs_of_pos (hw i)]
      exact (mul_inv_le_iff₀ (abs_pos.mpr hne)).mpr (hbound i)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr 2
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨b.repr.symm ⟨fun i ↦ (t i - z)⁻¹ * b.repr v i, b.memℓp_diagMul _ hinv v⟩,
          (b.mem_and_norm_scaleMul_le w hw _ hM hinv hr2 v).1⟩
      map_add' := fun u v ↦ by
        ext1; apply b.repr.injective; ext i
        simp only [HilbertScale.val_add, map_add, lp.coeFn_add, Pi.add_apply,
          LinearIsometryEquiv.apply_symm_apply, mul_add]
      map_smul' := fun r v ↦ by ext1; apply b.repr.injective; ext i; simp [mul_left_comm] }
    M (fun v ↦ (b.mem_and_norm_scaleMul_le w hw _ hM hinv hr2 v).2)

@[simp, grind =]
theorem repr_scaleResolvent_apply (v : H) (i : ι) :
    b.repr (b.scaleResolvent w hw hc hlow t z hM hbound v).val i = (t i - z)⁻¹ * b.repr v i := by
  simp [scaleResolvent]

@[simp]
theorem scaleResolvent_basis_val (i : ι) :
    (b.scaleResolvent w hw hc hlow t z hM hbound (b i)).val = (t i - z)⁻¹ • b i :=
  basis_smul_eq_of_repr b fun j ↦ by
    classical
    rw [b.repr_scaleResolvent_apply]
    by_cases hji : j = i <;> simp [hji, b.repr_self, lp.single_apply]

/-- Operator norm bound `‖b.scaleResolvent w hw hc hlow t z hM hbound‖ ≤ M`. -/
theorem norm_scaleResolvent_le : ‖b.scaleResolvent w hw hc hlow t z hM hbound‖ ≤ M := by
  dsimp only [scaleResolvent]; exact LinearMap.mkContinuous_norm_le _ hM _

end ScaleResolvent

end DiagonalAndScaleResolvents

section NeumannAndPerturbation

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_one_add_inv_le_of_norm_le {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    (h1 : ‖(1 : R)‖ ≤ 1) {x : R} {r : ℝ} (hr1 : r < 1) (hx : ‖x‖ ≤ r) :
    ‖Ring.inverse (1 + x)‖ ≤ (1 - r)⁻¹ := by
  have hx1 : ‖-x‖ < 1 := by rw [norm_neg]; exact hx.trans_lt hr1
  rw [show 1 + x = (Units.oneSub (-x) hx1 : R) by simp [Units.oneSub], Ring.inverse_unit]
  change ‖∑' n : ℕ, (-x) ^ n‖ ≤ (1 - r)⁻¹
  have hr0 : 0 ≤ r := (norm_nonneg x).trans hx
  have hpow : ∀ n : ℕ, ‖(-x) ^ n‖ ≤ r ^ n := fun n ↦ by
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul ih (by rwa [norm_neg]) (norm_nonneg _) (pow_nonneg hr0 n))
  have hsum_r : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hsum_n : Summable fun n : ℕ ↦ ‖(-x) ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow hsum_r
  exact (norm_tsum_le_tsum_norm hsum_n).trans
    ((hsum_n.tsum_le_tsum hpow hsum_r).trans_eq (tsum_geometric_of_lt_one hr0 hr1))

section DiagNeumann

variable [CompleteSpace H] (b : HilbertBasis ι ℝ H) (t : ι → ℝ) (z : ℝ)
  {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ i, δ ≤ |t i - z|) {B : H →L[ℝ] H}

/-- Neumann-series invertibility of `1 + B ∘ diagResolvent` when `‖B‖ < δ`. -/
theorem isUnit_one_add_comp_diagResolvent (hB : ‖B‖ < δ) :
    IsUnit (1 + B.comp (b.diagResolvent t z hδ hgap)) := by
  have hnorm : ‖-(B.comp (b.diagResolvent t z hδ hgap))‖ < 1 := by
    rw [norm_neg]
    calc ‖B.comp (b.diagResolvent t z hδ hgap)‖
        ≤ ‖B‖ * ‖b.diagResolvent t z hδ hgap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖B‖ * δ⁻¹ := mul_le_mul_of_nonneg_left (b.norm_diagResolvent_le ..) (norm_nonneg B)
      _ < δ * δ⁻¹ := mul_lt_mul_of_pos_right hB (inv_pos.mpr hδ)
      _ = 1 := mul_inv_cancel₀ hδ.ne'
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hnorm

/-- Perturbed resolvent norm bound `‖R ∘ (1 + B ∘ R)⁻¹‖ ≤ (δ - ‖B‖)⁻¹` for `‖B‖ < δ`. -/
theorem norm_diagResolvent_comp_one_add_inv_le (hB : ‖B‖ < δ) :
    ‖(b.diagResolvent t z hδ hgap).comp
      (Ring.inverse (1 + B.comp (b.diagResolvent t z hδ hgap)))‖ ≤ (δ - ‖B‖)⁻¹ := by
  have hcomp : ‖B.comp (b.diagResolvent t z hδ hgap)‖ ≤ ‖B‖ * δ⁻¹ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (b.norm_diagResolvent_le ..) (norm_nonneg B))
  have hr1 : ‖B‖ * δ⁻¹ < 1 :=
    (mul_lt_mul_of_pos_right hB (inv_pos.mpr hδ)).trans_eq (mul_inv_cancel₀ hδ.ne')
  have hinv := norm_one_add_inv_le_of_norm_le ContinuousLinearMap.norm_id_le hr1 hcomp
  calc ‖(b.diagResolvent t z hδ hgap).comp
        (Ring.inverse (1 + B.comp (b.diagResolvent t z hδ hgap)))‖
      ≤ ‖b.diagResolvent t z hδ hgap‖ *
        ‖Ring.inverse (1 + B.comp (b.diagResolvent t z hδ hgap))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ δ⁻¹ * (1 - ‖B‖ * δ⁻¹)⁻¹ :=
      mul_le_mul (b.norm_diagResolvent_le ..) hinv (norm_nonneg _) (inv_nonneg.mpr hδ.le)
    _ = (δ - ‖B‖)⁻¹ := by field_simp [hδ.ne']

end DiagNeumann

section ScaleNeumann

variable [CompleteSpace H] (b : HilbertBasis ι ℝ H) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
  {c_low : ℝ} (hc : 0 < c_low) (hlow : ∀ i, c_low ≤ w i) (t : ι → ℝ) (z : ℝ)
  {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i, w i ≤ M * |t i - z|)
  {B : HilbertScale b w hw 1 →L[ℝ] H}

/-- Neumann-series invertibility of `1 + B ∘ scaleResolvent` when `‖B‖ * M < 1`. -/
theorem isUnit_one_add_comp_scaleResolvent (hBM : ‖B‖ * M < 1) :
    IsUnit (1 + B.comp (b.scaleResolvent w hw hc hlow t z hM hbound)) := by
  have hnorm : ‖-(B.comp (b.scaleResolvent w hw hc hlow t z hM hbound))‖ < 1 := by
    rw [norm_neg]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (b.norm_scaleResolvent_le ..) (norm_nonneg B))).trans_lt hBM
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hnorm

/-- Perturbed scale resolvent norm bound `‖R₁ ∘ (1 + B ∘ R₁)⁻¹‖ ≤ M * (1 - ‖B‖ * M)⁻¹`
for `‖B‖ * M < 1`. -/
theorem norm_scaleResolvent_comp_one_add_inv_le (hBM : ‖B‖ * M < 1) :
    ‖(b.scaleResolvent w hw hc hlow t z hM hbound).comp
      (Ring.inverse (1 + B.comp (b.scaleResolvent w hw hc hlow t z hM hbound)))‖ ≤
      M * (1 - ‖B‖ * M)⁻¹ := by
  have hcomp : ‖B.comp (b.scaleResolvent w hw hc hlow t z hM hbound)‖ ≤ ‖B‖ * M :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (b.norm_scaleResolvent_le ..) (norm_nonneg B))
  have hinv := norm_one_add_inv_le_of_norm_le ContinuousLinearMap.norm_id_le hBM hcomp
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (b.norm_scaleResolvent_le ..) hinv (norm_nonneg _) hM)

end ScaleNeumann

private lemma parseval_dist_le_aux (b : HilbertBasis ι ℝ H) {t w : ι → ℝ} {z C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hC : 0 ≤ C) {v Bv : H} (hv : v ≠ 0)
    (hsum_w : Summable fun i ↦ (w i) ^ 2 * (b.repr v i) ^ 2)
    (hBv_le : ‖Bv‖ ^ 2 ≤ C ^ 2 * ∑' i, (w i) ^ 2 * (b.repr v i) ^ 2)
    (heig : ∀ i, (t i - z) * b.repr v i + b.repr Bv i = 0) :
    ∃ i : ι, |t i - z| ≤ C * w i := by
  by_contra hnot; push Not at hnot
  have hne : b.repr v ≠ 0 := fun h ↦ hv (b.repr.injective (by simpa using h))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, b.repr v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by ext i; exact hall i)
  have hsum_lhs : Summable fun i ↦ (C * w i) ^ 2 * (b.repr v i) ^ 2 :=
    (hsum_w.mul_left (C ^ 2)).congr fun i ↦ by ring
  have hsum_rhs : Summable fun i ↦ (t i - z) ^ 2 * (b.repr v i) ^ 2 :=
    (summable_repr_sq b Bv).congr fun i ↦ by
      rw [← mul_pow, eq_neg_of_add_eq_zero_left (heig i), neg_sq]
  have hlt := hsum_lhs.tsum_lt_tsum
    (fun i ↦ mul_le_mul_of_nonneg_right (by
      simpa only [sq_abs] using pow_le_pow_left₀ (mul_nonneg hC (hw i)) (hnot i).le 2)
      (sq_nonneg _))
    (i := i₀) (mul_lt_mul_of_pos_right (by
      simpa only [sq_abs] using pow_lt_pow_left₀ (hnot i₀) (mul_nonneg hC (hw i₀)) two_ne_zero)
      (sq_pos_of_ne_zero hi₀)) hsum_rhs
  have htsum_eq : ∑' i, (t i - z) ^ 2 * (b.repr v i) ^ 2 = ‖Bv‖ ^ 2 :=
    (tsum_congr fun i ↦ by rw [← mul_pow, eq_neg_of_add_eq_zero_left (heig i), neg_sq]).trans
      (tsum_repr_sq b Bv)
  have htsum_lhs : ∑' i, (C * w i) ^ 2 * (b.repr v i) ^ 2 =
      C ^ 2 * ∑' i, (w i) ^ 2 * (b.repr v i) ^ 2 := by
    rw [← tsum_mul_left]; exact tsum_congr fun i ↦ by ring
  linarith

/-- Parseval perturbation bound on `H`: if `v ≠ 0` solves `(T + B) v = z • v` coordinatewise with
`T` diagonal in `b` with eigenvalues `t`, then some `i` satisfies `|t i - z| ≤ ‖B‖`. -/
theorem perturbation_dist_le_opNorm (b : HilbertBasis ι ℝ H) {B : H →L[ℝ] H}
    {t : ι → ℝ} {z : ℝ} {v : H} (hv : v ≠ 0)
    (heig : ∀ i, (t i - z) * b.repr v i + b.repr (B v) i = 0) :
    ∃ i : ι, |t i - z| ≤ ‖B‖ := by
  have hBv : ‖B v‖ ^ 2 ≤ ‖B‖ ^ 2 * ∑' i, (1 : ℝ) ^ 2 * (b.repr v i) ^ 2 := by
    simp only [one_pow, one_mul, tsum_repr_sq b v, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm v) 2
  simpa only [mul_one] using parseval_dist_le_aux b (w := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (norm_nonneg B) hv (by simpa using summable_repr_sq b v) hBv heig

/-- Parseval perturbation bound on `HilbertScale b w hw 1`: if `v ≠ 0` solves `(T + B) v = z • v`
coordinatewise with `B : HilbertScale b w hw 1 →L[ℝ] H`, then some `i` has
`|t i - z| ≤ ‖B‖ * w i`. -/
theorem scale_perturbation_dist_le_opNorm (b : HilbertBasis ι ℝ H) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {B : HilbertScale b w hw 1 →L[ℝ] H} {t : ι → ℝ} {z : ℝ}
    {v : HilbertScale b w hw 1} (hv : v ≠ 0)
    (heig : ∀ i, (t i - z) * b.repr v.val i + b.repr (B v) i = 0) :
    ∃ i : ι, |t i - z| ≤ ‖B‖ * w i := by
  have hsum : Summable fun i ↦ (w i) ^ 2 * (b.repr v.val i) ^ 2 := by
    simpa only [memHilbertScale_def, mul_one, Real.rpow_two] using v.mem
  have hBv : ‖B v‖ ^ 2 ≤ ‖B‖ ^ 2 * ∑' i, (w i) ^ 2 * (b.repr v.val i) ^ 2 := by
    have hnorm : ∑' i, (w i) ^ 2 * (b.repr v.val i) ^ 2 = ‖v‖ ^ 2 := by
      rw [HilbertScale.norm_eq_hilbertScaleNorm, b.hilbertScaleNorm_sq (fun i ↦ (hw i).le) 1 v.val]
      exact tsum_congr fun i ↦ by simp only [mul_one, Real.rpow_two]
    rw [hnorm, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm v) 2
  exact parseval_dist_le_aux b (fun i ↦ (hw i).le) (norm_nonneg B)
    (fun h ↦ hv (by ext1; exact h)) hsum hBv heig

/-- Nonnegative-spectrum scale perturbation interval: under `0 ≤ t i` and `w i ≤ c₀ + |t i|`,
any perturbed eigenvalue `z` lies in `[-c₀ * ‖B‖ + (1 - ‖B‖) * t i, c₀ * ‖B‖ + (1 + ‖B‖) * t i]`. -/
theorem scale_perturbation_interval_of_nonneg (b : HilbertBasis ι ℝ H) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {B : HilbertScale b w hw 1 →L[ℝ] H} {t : ι → ℝ}
    {c₀ : ℝ} (hw_le : ∀ i, w i ≤ c₀ + |t i|) (ht : ∀ i, 0 ≤ t i)
    {z : ℝ} {v : HilbertScale b w hw 1} (hv : v ≠ 0)
    (heig : ∀ i, (t i - z) * b.repr v.val i + b.repr (B v) i = 0) :
    ∃ i : ι, -c₀ * ‖B‖ + (1 - ‖B‖) * t i ≤ z ∧ z ≤ c₀ * ‖B‖ + (1 + ‖B‖) * t i := by
  obtain ⟨i, hi⟩ := b.scale_perturbation_dist_le_opNorm hw hv heig
  have hwi : w i ≤ c₀ + t i := by simpa [abs_of_nonneg (ht i)] using hw_le i
  have hB : |t i - z| ≤ ‖B‖ * (c₀ + t i) := hi.trans (mul_le_mul_of_nonneg_left hwi (norm_nonneg B))
  refine ⟨i, ?_, ?_⟩
  · have := (le_abs_self (t i - z)).trans hB; linarith
  · rw [abs_sub_comm] at hB; have := (le_abs_self (z - t i)).trans hB; linarith

/-- Small-norm (`‖A‖ < 1`) zero-crossing bound: if `(T + s • A) v = 0` for `v ≠ 0` and
`s ∈ Set.Icc 0 1` with `w i ≤ c₀ + |t i|`, then some `i` has `|t i| ≤ c₀ * ‖A‖ / (1 - ‖A‖)`. -/
theorem scale_zero_crossing_bound_of_norm_lt_one (b : HilbertBasis ι ℝ H) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {A : HilbertScale b w hw 1 →L[ℝ] H} (hA : ‖A‖ < 1)
    {t : ι → ℝ} {c₀ : ℝ} (hw_le : ∀ i, w i ≤ c₀ + |t i|)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {v : HilbertScale b w hw 1} (hv : v ≠ 0)
    (heig : ∀ i, t i * b.repr v.val i + s * b.repr (A v) i = 0) :
    ∃ i : ι, |t i| ≤ c₀ * ‖A‖ / (1 - ‖A‖) := by
  have heig' : ∀ i, (t i - 0) * b.repr v.val i + b.repr ((s • A) v) i = 0 := fun i ↦ by
    simpa only [sub_zero, FunLike.coe_smul, Pi.smul_apply, map_smul, lp.coeFn_smul, smul_eq_mul]
      using heig i
  obtain ⟨i, hi⟩ := b.scale_perturbation_dist_le_opNorm hw hv heig'
  have hnorm_sA : ‖s • A‖ ≤ ‖A‖ :=
    (norm_smul_le s A).trans (by
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg A) hs.2)
  have h1 : |t i| ≤ ‖A‖ * (c₀ + |t i|) := calc
    |t i| = |t i - 0| := by simp
    _ ≤ ‖s • A‖ * w i := hi
    _ ≤ ‖A‖ * w i := mul_le_mul_of_nonneg_right hnorm_sA (hw i).le
    _ ≤ ‖A‖ * (c₀ + |t i|) := mul_le_mul_of_nonneg_left (hw_le i) (norm_nonneg A)
  exact ⟨i, (le_div_iff₀ (sub_pos.mpr hA)).mpr (by linarith)⟩

end NeumannAndPerturbation

section ScaleToGraphAndKatoRellich

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sharp scale-to-graph norm inequality via `ℓ²` triangle inequality under `w i ≤ c₀ + |t i|`. -/
theorem hilbertScaleNorm_one_le_of_le_add_abs (b : HilbertBasis ι ℝ H) {w t : ι → ℝ} {c₀ : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hc₀ : 0 ≤ c₀) (hw_le : ∀ i, w i ≤ c₀ + |t i|)
    {v : H} (hsum : Summable fun i ↦ (t i) ^ 2 * (b.repr v i) ^ 2) :
    b.MemHilbertScale w 1 v ∧
      b.hilbertScaleNorm w 1 v ≤ Real.sqrt (∑' i, (t i) ^ 2 * (b.repr v i) ^ 2) + c₀ * ‖v‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  let f : lp (fun _ : ι ↦ ℝ) 2 :=
    ⟨fun i ↦ |t i * b.repr v i|, (memℓp_gen_iff h2).mpr (hsum.congr fun i ↦ by simp [mul_pow])⟩
  let g : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun i ↦ c₀ * |b.repr v i|, (memℓp_gen_iff h2).mpr
    (((summable_repr_sq b v).mul_left (c₀ ^ 2)).congr fun i ↦ by simp [abs_of_nonneg hc₀, mul_pow])⟩
  have hpt : ∀ i, (w i) ^ (2 * (1 : ℝ)) * (b.repr v i) ^ 2 ≤ ((f + g) i) ^ 2 := fun i ↦ by
    simp only [mul_one, Real.rpow_two, lp.coeFn_add, Pi.add_apply, f, g]
    have hcoord : w i * |b.repr v i| ≤ |t i * b.repr v i| + c₀ * |b.repr v i| :=
      (mul_le_mul_of_nonneg_right (hw_le i) (abs_nonneg _)).trans_eq (by rw [abs_mul]; ring)
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg (hw0 i) (abs_nonneg _)) hcoord 2
  have hmem : b.MemHilbertScale w 1 v :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (hw0 i) _) (sq_nonneg _))
      hpt (lp_summable_sq (f + g))
  have hle_fg : b.hilbertScaleNorm w 1 v ≤ ‖f + g‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [b.hilbertScaleNorm_sq hw0 1 v, lp_norm_sq_eq_tsum (f + g)]
    exact Summable.tsum_le_tsum hpt hmem (lp_summable_sq (f + g))
  have hf_norm : ‖f‖ = Real.sqrt (∑' i, (t i) ^ 2 * (b.repr v i) ^ 2) := by
    have hlp := lp_norm_sq_eq_tsum f
    simp only [f, mul_pow, sq_abs] at hlp
    rw [← hlp, Real.sqrt_sq (norm_nonneg f)]
  have hg_norm : ‖g‖ = c₀ * ‖v‖ := by
    have hlp : ‖g‖ ^ 2 = (c₀ * ‖v‖) ^ 2 := by
      have hts : ∑' i, (g i) ^ 2 = ∑' i, c₀ ^ 2 * (b.repr v i) ^ 2 :=
        tsum_congr fun i ↦ by simp [g, mul_pow, sq_abs]
      rw [lp_norm_sq_eq_tsum g, hts, tsum_mul_left, tsum_repr_sq b v, mul_pow]
    nlinarith [norm_nonneg g, mul_nonneg hc₀ (norm_nonneg v)]
  exact ⟨hmem, hle_fg.trans ((norm_add_le f g).trans_eq (by rw [hf_norm, hg_norm]))⟩

/-- Scale-to-graph norm inequality when `(w i) ^ 2 ≤ c₀ ^ 2 + (t i) ^ 2` (`0 ≤ w i`, `0 ≤ c₀`). -/
theorem hilbertScaleNorm_one_le_of_sq_le (b : HilbertBasis ι ℝ H) {w t : ι → ℝ} {c₀ : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hc₀ : 0 ≤ c₀) (hw_sq : ∀ i, (w i) ^ 2 ≤ c₀ ^ 2 + (t i) ^ 2)
    {v : H} (hsum : Summable fun i ↦ (t i) ^ 2 * (b.repr v i) ^ 2) :
    b.MemHilbertScale w 1 v ∧
      b.hilbertScaleNorm w 1 v ≤ Real.sqrt (∑' i, (t i) ^ 2 * (b.repr v i) ^ 2) + c₀ * ‖v‖ :=
  b.hilbertScaleNorm_one_le_of_le_add_abs hw0 hc₀ (fun i ↦ (abs_le_of_sq_le_sq' (by
    have := hw_sq i; rw [add_sq, sq_abs]; nlinarith [mul_nonneg hc₀ (abs_nonneg (t i))])
    (add_nonneg hc₀ (abs_nonneg _))).2) hsum

/-- Scale-norm Kato–Rellich bridge for `A : HilbertScale b w hw 1 →L[ℝ] H` under
`w i ≤ c₀ + |t i|` (`0 ≤ c₀`). -/
theorem norm_apply_le_katoRellich_of_scale (b : HilbertBasis ι ℝ H) {w t : ι → ℝ}
    (hw : ∀ i, 0 < w i) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hw_le : ∀ i, w i ≤ c₀ + |t i|)
    (A : HilbertScale b w hw 1 →L[ℝ] H) {u : HilbertScale b w hw 1}
    (hsum : Summable fun i ↦ (t i) ^ 2 * (b.repr u.val i) ^ 2) :
    ‖A u‖ ≤
      ‖A‖ * Real.sqrt (∑' i, (t i) ^ 2 * (b.repr u.val i) ^ 2) + (‖A‖ * c₀) * ‖u.val‖ := by
  have h1 := (b.hilbertScaleNorm_one_le_of_le_add_abs (fun i ↦ (hw i).le) hc₀ hw_le hsum).2
  calc ‖A u‖ ≤ ‖A‖ * ‖u‖ := A.le_opNorm u
    _ = ‖A‖ * b.hilbertScaleNorm w 1 u.val := by rw [HilbertScale.norm_eq_hilbertScaleNorm]
    _ ≤ ‖A‖ * (Real.sqrt (∑' i, (t i) ^ 2 * (b.repr u.val i) ^ 2) + c₀ * ‖u.val‖) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg A)
    _ = _ := by ring

/-- Pointwise Rayleigh-drift inequality on a Hilbert scale: if `(T + s • A) u = μ • u` with
`‖u.val‖ = 1`, `s ∈ Set.Icc 0 1`, `w i ≤ c₀ + |t i|`, and `‖A‖ < 1`, then
`|⟪u.val, A u⟫| ≤ (‖A‖ / (1 - ‖A‖)) * |μ| + (‖A‖ * c₀) / (1 - ‖A‖)`. -/
theorem abs_inner_scale_le_of_katoRellich (b : HilbertBasis ι ℝ H) {w t : ι → ℝ}
    (hw : ∀ i, 0 < w i) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hw_le : ∀ i, w i ≤ c₀ + |t i|)
    {A : HilbertScale b w hw 1 →L[ℝ] H} (hA : ‖A‖ < 1)
    {u : HilbertScale b w hw 1} (hu : ‖u.val‖ = 1) {s μ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (heig : ∀ i, t i * b.repr u.val i + s * b.repr (A u) i = μ * b.repr u.val i) :
    |⟪u.val, A u⟫| ≤ (‖A‖ / (1 - ‖A‖)) * |μ| + (‖A‖ * c₀) / (1 - ‖A‖) := by
  have hsum_tu : Summable fun i ↦ (t i * b.repr u.val i) ^ 2 := by
    refine (((summable_repr_sq b u.val).mul_left (2 * μ ^ 2)).add
      ((summable_repr_sq b (A u)).mul_left (2 * s ^ 2))).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    rw [eq_sub_of_add_eq (heig i)]; nlinarith [sq_nonneg (μ * b.repr u.val i + s * b.repr (A u) i)]
  have hmem_tu : Memℓp (fun i ↦ t i * b.repr u.val i) 2 :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr
      (hsum_tu.congr fun i ↦ by simp [sq_abs, mul_pow])
  let Tu : H := b.repr.symm ⟨fun i ↦ t i * b.repr u.val i, hmem_tu⟩
  have hTu_eq : Tu + s • A u = μ • u.val := by
    apply b.repr.injective; ext i
    simp only [Tu, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, LinearIsometryEquiv.apply_symm_apply, heig i]
  have hTu_norm : ‖Tu‖ = Real.sqrt (∑' i, (t i) ^ 2 * (b.repr u.val i) ^ 2) := by
    have hlp := lp_norm_sq_eq_tsum ⟨fun i ↦ t i * b.repr u.val i, hmem_tu⟩
    simp only [Tu, b.repr.symm.norm_map, mul_pow] at hlp ⊢
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hlp)
  have hKR : ‖A u‖ ≤ ‖A‖ * ‖Tu‖ + (‖A‖ * c₀) * ‖u.val‖ :=
    hTu_norm ▸ b.norm_apply_le_katoRellich_of_scale hw hc₀ hw_le A
      (hsum_tu.congr fun i ↦ mul_pow (t i) (b.repr u.val i) 2)
  exact (rayleigh_drift_vec_aux hu hs (norm_nonneg A) hA hTu_eq hKR).2.1.trans
    (rayleigh_drift_vec_aux hu hs (norm_nonneg A) hA hTu_eq hKR).2.2

end ScaleToGraphAndKatoRellich

end HilbertBasis

namespace ContinuousLinearMap

/-- Pointwise Rayleigh-drift inequality for continuous linear operators satisfying a Kato–Rellich
relative bound: if `(T + s • A) u = μ • u` with `‖u‖ = 1`, `s ∈ Set.Icc 0 1`, and
`‖A u‖ ≤ θ * ‖T u‖ + B * ‖u‖` (`0 ≤ θ < 1`), then `(1 - θ) * ‖T u‖ ≤ |μ| + B` and
`|⟪u, A u⟫| ≤ ‖A u‖ ≤ (θ / (1 - θ)) * |μ| + B / (1 - θ)`. -/
theorem abs_inner_le_of_katoRellich {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T A : E →L[ℝ] E} {u : E} {s μ θ B : ℝ} (hu : ‖u‖ = 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (heig : (T + s • A) u = μ • u)
    (hKR : ‖A u‖ ≤ θ * ‖T u‖ + B * ‖u‖) :
    (1 - θ) * ‖T u‖ ≤ |μ| + B ∧
      |⟪u, A u⟫| ≤ ‖A u‖ ∧ ‖A u‖ ≤ (θ / (1 - θ)) * |μ| + B / (1 - θ) :=
  rayleigh_drift_vec_aux hu hs hθ0 hθ1 (by simpa using heig) hKR

end ContinuousLinearMap

namespace Real

section AffineDrift

/-- Affine eigenvalue drift recurrence `x 0 = 0`, `x (k + 1) = (x k + c * ε) / (1 - ε)`. -/
noncomputable def affineDriftSeq (c ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (affineDriftSeq c ε k + c * ε) / (1 - ε)

@[simp] theorem affineDriftSeq_zero (c ε : ℝ) : affineDriftSeq c ε 0 = 0 := rfl

@[simp] theorem affineDriftSeq_succ (c ε : ℝ) (k : ℕ) :
    affineDriftSeq c ε (k + 1) = (affineDriftSeq c ε k + c * ε) / (1 - ε) := rfl

/-- Closed-form formula `affineDriftSeq c ε k = c * (1 / (1 - ε) ^ k - 1)` for `ε ≠ 1`. -/
theorem affineDriftSeq_eq (c : ℝ) {ε : ℝ} (hε : ε ≠ 1) (k : ℕ) :
    affineDriftSeq c ε k = c * (1 / (1 - ε) ^ k - 1) := by
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  induction k with
  | zero => simp
  | succ k ih => rw [affineDriftSeq_succ, ih, pow_succ']; field_simp [h1]; ring

/-- Nonnegativity of `affineDriftSeq` for `0 ≤ c`, `0 ≤ ε`, and `ε < 1`. -/
theorem affineDriftSeq_nonneg {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (k : ℕ) :
    0 ≤ affineDriftSeq c ε k := by
  induction k with
  | zero => simp
  | succ k ih => exact div_nonneg (add_nonneg ih (mul_nonneg hc hε0)) (sub_pos.mpr hε1).le

/-- Exponential upper bound `((1 - α / N) ^ N)⁻¹ ≤ Real.exp (α / (1 - α / N))` for `0 ≤ α < N`. -/
theorem inv_one_sub_div_pow_le_exp {α : ℝ} {N : ℕ} (hα : 0 ≤ α) (hN : α < (N : ℝ)) :
    ((1 - α / (N : ℝ)) ^ N)⁻¹ ≤ Real.exp (α / (1 - α / (N : ℝ))) := by
  have hNpos : 0 < (N : ℝ) := lt_of_le_of_lt hα hN
  have h1 : 0 < 1 - α / (N : ℝ) := sub_pos.mpr ((div_lt_one hNpos).mpr hN)
  have hid : (1 - α / (N : ℝ))⁻¹ = 1 + (α / (1 - α / (N : ℝ))) / (N : ℝ) := by
    field_simp [hNpos.ne', h1.ne']; ring
  calc ((1 - α / (N : ℝ)) ^ N)⁻¹ = ((1 - α / (N : ℝ))⁻¹) ^ N := by rw [inv_pow]
    _ ≤ (Real.exp ((α / (1 - α / (N : ℝ))) / (N : ℝ))) ^ N :=
      pow_le_pow_left₀ (inv_nonneg.mpr h1.le) (by rw [hid, add_comm]; exact Real.add_one_le_exp _) N
    _ = Real.exp (α / (1 - α / (N : ℝ))) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hNpos.ne']

/-- Asymptotic convergence `affineDriftSeq c (α / N) N → c * (Real.exp α - 1)` as `N → ∞`. -/
theorem tendsto_affineDriftSeq_div_atTop (c α : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ affineDriftSeq c (α / (N : ℝ)) N)
      Filter.atTop (nhds (c * (Real.exp α - 1))) := by
  have hbase : Filter.Tendsto (fun N : ℕ ↦ (1 - α / (N : ℝ)) ^ N)
      Filter.atTop (nhds (Real.exp (-α))) := by
    simpa only [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-α)
  have hinv : Filter.Tendsto (fun N : ℕ ↦ 1 / (1 - α / (N : ℝ)) ^ N)
      Filter.atTop (nhds (Real.exp α)) := by
    simpa only [one_div, Real.exp_neg, inv_inv] using hbase.inv₀ (Real.exp_ne_zero _)
  refine (tendsto_const_nhds.mul (hinv.sub tendsto_const_nhds)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (Nat.ceil |α| + 1)] with N hN
  have hNreal : |α| + 1 < (N : ℝ) := by
    have hlt : ((Nat.ceil |α| + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hN
    push_cast at hlt; linarith [Nat.le_ceil |α|]
  have hne : α / (N : ℝ) ≠ 1 := fun h ↦ by
    have hN0 : (N : ℝ) ≠ 0 := by linarith [abs_nonneg α]
    linarith [le_abs_self α, (div_eq_one_iff_eq hN0).mp h]
  exact (affineDriftSeq_eq c hne N).symm

end AffineDrift

section GronwallAndSpectralFlow

private lemma eval_zero_le_of_hasDerivAt_bound_pos {μ μ' : ℝ → ℝ} {K₁ K₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (hcont : ContinuousOn μ (Set.Icc 0 1))
    (hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt μ (μ' s) s)
    (hbound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |μ' s| ≤ K₁ * |μ s| + K₂)
    (hzero : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, μ s₀ = 0) (hμ0 : 0 < μ 0) :
    μ 0 ≤ (K₂ / K₁) * (Real.exp K₁ - 1) := by
  let Z : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ μ ⁻¹' {(0 : ℝ)}
  have hZ_bdd : BddBelow Z := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hs1_mem : sInf Z ∈ Z :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
      (let ⟨s₀, hs₀, hμs₀⟩ := hzero; ⟨s₀, hs₀, hμs₀⟩) hZ_bdd
  set s₁ : ℝ := sInf Z
  have hs1_zero : μ s₁ = 0 := hs1_mem.2
  have hs1_pos : 0 < s₁ :=
    lt_of_le_of_ne hs1_mem.1.1 fun h0 ↦ by have : μ 0 = 0 := h0 ▸ hs1_zero; linarith
  have hpos_ico : ∀ s ∈ Set.Ico 0 s₁, 0 < μ s := fun s hs ↦ by
    by_contra hle; push Not at hle
    have hs_icc : Set.Icc 0 s ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc le_rfl (hs.2.le.trans hs1_mem.1.2)
    obtain ⟨s', hs'_icc, hs'_zero⟩ :=
      intermediate_value_Icc' hs.1 (hcont.mono hs_icc) ⟨hle, hμ0.le⟩
    linarith [csInf_le hZ_bdd ⟨hs_icc hs'_icc, hs'_zero⟩, hs'_icc.2, hs.2]
  let g : ℝ → ℝ := fun s ↦ Real.exp (K₁ * s) * (μ s + K₂ / K₁)
  have hg_mono : MonotoneOn g (Set.Icc 0 s₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s₁)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hcont.mono (Set.Icc_subset_Icc le_rfl hs1_mem.1.2)).add continuousOn_const))
      (f' := fun s ↦ Real.exp (K₁ * s) * (K₁ * μ s + K₂ + μ' s)) ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun t ↦ Real.exp (K₁ * t)) (K₁ * Real.exp (K₁ * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul K₁).exp
      have hprod := hexp.mul ((hderiv s ⟨hs.1, hs.2.trans_le hs1_mem.1.2⟩).add_const (K₂ / K₁))
      have hdeq : K₁ * Real.exp (K₁ * s) * (μ s + K₂ / K₁) + Real.exp (K₁ * s) * μ' s =
          Real.exp (K₁ * s) * (K₁ * μ s + K₂ + μ' s) := by field_simp [hK₁.ne']
      exact hdeq ▸ hprod.hasDerivWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have hb := hbound s ⟨hs.1, hs.2.trans_le hs1_mem.1.2⟩
      rw [abs_of_pos (hpos_ico s ⟨hs.1.le, hs.2⟩)] at hb
      exact mul_nonneg (Real.exp_pos _).le (by linarith [neg_le_of_abs_le hb])
  have hgs1 : g s₁ ≤ Real.exp K₁ * (K₂ / K₁) := by
    simp only [g, hs1_zero, zero_add]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hK₁.le hs1_mem.1.2)) (div_nonneg hK₂ hK₁.le)
  have hg0 : g 0 = μ 0 + K₂ / K₁ := by simp [g]
  linarith [hg_mono ⟨le_rfl, hs1_pos.le⟩ ⟨hs1_pos.le, le_rfl⟩ hs1_pos.le]

/-- Gronwall crossing bound: if `μ` is continuous on `[0, 1]`, differentiable on `(0, 1)` with
`|μ' s| ≤ K₁ * |μ s| + K₂` (`0 < K₁`, `0 ≤ K₂`), and vanishes at some `s₀ ∈ [0, 1]`, then
`|μ 0| ≤ (K₂ / K₁) * (Real.exp K₁ - 1)`. -/
theorem abs_eval_zero_le_of_hasDerivAt_bound {μ μ' : ℝ → ℝ} {K₁ K₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (hcont : ContinuousOn μ (Set.Icc 0 1))
    (hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt μ (μ' s) s)
    (hbound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |μ' s| ≤ K₁ * |μ s| + K₂)
    (hzero : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, μ s₀ = 0) :
    |μ 0| ≤ (K₂ / K₁) * (Real.exp K₁ - 1) := by
  rcases lt_trichotomy (μ 0) 0 with hneg | h0 | hpos
  · rw [abs_of_neg hneg]; obtain ⟨s₀, hs₀, hμs₀⟩ := hzero
    simpa using eval_zero_le_of_hasDerivAt_bound_pos hK₁ hK₂ hcont.neg
      (fun s hs ↦ (hderiv s hs).neg) (fun s hs ↦ by simpa [abs_neg] using hbound s hs)
      ⟨s₀, hs₀, by simp [hμs₀]⟩ (by simpa using neg_pos.mpr hneg)
  · rw [h0, abs_zero]
    exact mul_nonneg (div_nonneg hK₂ hK₁.le) (sub_nonneg.mpr (Real.one_le_exp hK₁.le))
  · rw [abs_of_pos hpos]
    exact eval_zero_le_of_hasDerivAt_bound_pos hK₁ hK₂ hcont hderiv hbound hzero hpos

/-- Half-relative-bound (`θ = 1 / 2`) Gronwall crossing specialization: if
`|μ' s| ≤ |μ s| + 2 * B` on `(0, 1)` (`0 ≤ B`) and `μ` vanishes on `[0, 1]`, then
`|μ 0| ≤ 2 * (Real.exp 1 - 1) * B` and `|μ 0| ≤ 4 * B`. -/
theorem abs_eval_zero_le_of_hasDerivAt_half {μ μ' : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hcont : ContinuousOn μ (Set.Icc 0 1))
    (hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt μ (μ' s) s)
    (hbound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |μ' s| ≤ |μ s| + 2 * B)
    (hzero : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, μ s₀ = 0) :
    |μ 0| ≤ 2 * (Real.exp 1 - 1) * B ∧ |μ 0| ≤ 4 * B := by
  have h1 : |μ 0| ≤ 2 * (Real.exp 1 - 1) * B :=
    (abs_eval_zero_le_of_hasDerivAt_bound (K₁ := 1) (K₂ := 2 * B) one_pos (by linarith) hcont
      hderiv (fun s hs ↦ by simpa only [one_mul] using hbound s hs) hzero).trans_eq (by ring)
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) hB)⟩

/-- Net spectral flow across `[0, 1]` for a finite family of eigenvalue tracks `μ : κ → ℝ → ℝ`,
defined as upward zero crossings minus downward zero crossings. -/
noncomputable def spectralFlowOfTracks {κ : Type*} [Fintype κ] (μ : κ → ℝ → ℝ) : ℤ := by
  classical
  exact ((Finset.univ.filter fun j ↦ μ j 0 < 0 ∧ 0 < μ j 1).card : ℤ) -
    ((Finset.univ.filter fun j ↦ 0 < μ j 0 ∧ μ j 1 < 0).card : ℤ)

theorem spectralFlowOfTracks_eq_ncard {κ : Type*} [Fintype κ] (μ : κ → ℝ → ℝ) :
    spectralFlowOfTracks μ =
      ({j : κ | μ j 0 < 0 ∧ 0 < μ j 1}.ncard : ℤ) -
        ({j : κ | 0 < μ j 0 ∧ μ j 1 < 0}.ncard : ℤ) := by
  classical
  change ((Finset.univ.filter fun j ↦ μ j 0 < 0 ∧ 0 < μ j 1).card : ℤ) -
      ((Finset.univ.filter fun j ↦ 0 < μ j 0 ∧ μ j 1 < 0).card : ℤ) = _
  congr 2 <;> · rw [← Set.ncard_coe_finset]; congr 1; ext j; simp

/-- Sign-reversal symmetry of `spectralFlowOfTracks`. -/
@[simp]
theorem spectralFlowOfTracks_neg {κ : Type*} [Fintype κ] (μ : κ → ℝ → ℝ) :
    spectralFlowOfTracks (-μ) = -spectralFlowOfTracks μ := by
  rw [spectralFlowOfTracks_eq_ncard, spectralFlowOfTracks_eq_ncard]
  have h1 : {j : κ | (-μ) j 0 < 0 ∧ 0 < (-μ) j 1} = {j : κ | 0 < μ j 0 ∧ μ j 1 < 0} := by
    ext j; simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_lt_zero, neg_pos]
  have h2 : {j : κ | 0 < (-μ) j 0 ∧ (-μ) j 1 < 0} = {j : κ | μ j 0 < 0 ∧ 0 < μ j 1} := by
    ext j; simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_pos, neg_lt_zero]
  rw [h1, h2]; ring

/-- Intermediate-value spectral flow counting bound: for continuous tracks on `[0, 1]`,
`|spectralFlowOfTracks μ|` is bounded by the number of tracks vanishing somewhere on `[0, 1]`. -/
theorem abs_spectralFlowOfTracks_le_ncard_crossing {κ : Type*} [Fintype κ] (μ : κ → ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (μ j) (Set.Icc 0 1)) :
    |(spectralFlowOfTracks μ : ℝ)| ≤
      ({j : κ | ∃ s ∈ Set.Icc (0 : ℝ) 1, μ j s = 0}.ncard : ℝ) := by
  rw [spectralFlowOfTracks_eq_ncard]
  let Z : Set κ := {j : κ | ∃ s ∈ Set.Icc (0 : ℝ) 1, μ j s = 0}
  have hup_le : ({j : κ | μ j 0 < 0 ∧ 0 < μ j 1}.ncard : ℝ) ≤ (Z.ncard : ℝ) := Nat.cast_le.mpr
    (Set.ncard_le_ncard
      (fun j hj ↦ intermediate_value_Icc zero_le_one (hcont j) ⟨hj.1.le, hj.2.le⟩)
      (Set.toFinite Z))
  have hdown_le : ({j : κ | 0 < μ j 0 ∧ μ j 1 < 0}.ncard : ℝ) ≤ (Z.ncard : ℝ) := Nat.cast_le.mpr
    (Set.ncard_le_ncard
      (fun j hj ↦ intermediate_value_Icc' zero_le_one (hcont j) ⟨hj.2.le, hj.1.le⟩)
      (Set.toFinite Z))
  push_cast; rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ({j : κ | μ j 0 < 0 ∧ 0 < μ j 1}.ncard),
    Nat.cast_nonneg (α := ℝ) ({j : κ | 0 < μ j 0 ∧ μ j 1 < 0}.ncard)]

/-- Spectral flow counting bound when every track vanishing on `[0, 1]` starts within `[-R, R]`. -/
theorem abs_spectralFlowOfTracks_le_ncard_of_crossing_bound {κ : Type*} [Fintype κ]
    (μ : κ → ℝ → ℝ) (R : ℝ) (hcont : ∀ j, ContinuousOn (μ j) (Set.Icc 0 1))
    (hcross : ∀ j, (∃ s ∈ Set.Icc (0 : ℝ) 1, μ j s = 0) → |μ j 0| ≤ R) :
    |(spectralFlowOfTracks μ : ℝ)| ≤ ({j : κ | |μ j 0| ≤ R}.ncard : ℝ) :=
  (abs_spectralFlowOfTracks_le_ncard_crossing μ hcont).trans
    (Nat.cast_le.mpr (Set.ncard_le_ncard (fun j hj ↦ hcross j hj) (Set.toFinite _)))

/-- Spectral flow counting bound for uniformly `M`-Lipschitz tracks on `[0, 1]`. -/
theorem abs_spectralFlowOfTracks_le_ncard_of_lipschitz {κ : Type*} [Fintype κ]
    (μ : κ → ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ j s₁ s₂, s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 →
      |μ j s₂ - μ j s₁| ≤ M * |s₂ - s₁|) :
    |(spectralFlowOfTracks μ : ℝ)| ≤ ({j : κ | |μ j 0| ≤ M}.ncard : ℝ) ∧
      |(spectralFlowOfTracks μ : ℝ)| ≤ ({j : κ | |μ j 0| ≤ M + 1}.ncard : ℝ) := by
  have hcont : ∀ j, ContinuousOn (μ j) (Set.Icc 0 1) := fun j ↦ by
    rw [Metric.continuousOn_iff]; intro s hs ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |μ j t - μ j s| ≤ M * |t - s| := hlip j s t hs ht
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hdist.le hM
      _ < (M + 1) * (ε / (M + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have h1 : |(spectralFlowOfTracks μ : ℝ)| ≤ ({j : κ | |μ j 0| ≤ M}.ncard : ℝ) :=
    abs_spectralFlowOfTracks_le_ncard_of_crossing_bound μ M hcont fun j ⟨s, hs, hjs⟩ ↦ by
      calc |μ j 0| = |μ j s - μ j 0| := by simp [hjs]
        _ ≤ M * |s - 0| := hlip j 0 s ⟨le_rfl, zero_le_one⟩ hs
        _ ≤ M * 1 := by rw [sub_zero, abs_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_left hs.2 hM
        _ = M := mul_one M
  exact ⟨h1, h1.trans (Nat.cast_le.mpr (Set.ncard_le_ncard
    (fun j (hj : |μ j 0| ≤ M) ↦ (by linarith : |μ j 0| ≤ M + 1)) (Set.toFinite _)))⟩

/-- Spectral flow counting bound for Kato–Rellich relative differentiable tracks satisfying
`|μ' j s| ≤ K₁ * |μ j s| + K₂` on `(0, 1)` (`0 < K₁`, `0 ≤ K₂`). -/
theorem abs_spectralFlowOfTracks_le_ncard_of_hasDerivAt_bound {κ : Type*} [Fintype κ]
    (μ μ' : κ → ℝ → ℝ) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂)
    (hcont : ∀ j, ContinuousOn (μ j) (Set.Icc 0 1))
    (hderiv : ∀ j, ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (μ j) (μ' j s) s)
    (hbound : ∀ j, ∀ s ∈ Set.Ioo (0 : ℝ) 1, |μ' j s| ≤ K₁ * |μ j s| + K₂) :
    |(spectralFlowOfTracks μ : ℝ)| ≤
      ({j : κ | |μ j 0| ≤ (K₂ / K₁) * (Real.exp K₁ - 1)}.ncard : ℝ) :=
  abs_spectralFlowOfTracks_le_ncard_of_crossing_bound μ ((K₂ / K₁) * (Real.exp K₁ - 1)) hcont
    fun j hj ↦ abs_eval_zero_le_of_hasDerivAt_bound hK₁ hK₂ (hcont j) (hderiv j) (hbound j) hj

/-- Half-relative-bound (`θ = 1 / 2`) spectral flow counting bound under
`|μ' j s| ≤ |μ j s| + 2 * B` on `(0, 1)` (`0 ≤ B`). -/
theorem abs_spectralFlowOfTracks_le_ncard_of_hasDerivAt_half {κ : Type*} [Fintype κ]
    (μ μ' : κ → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hcont : ∀ j, ContinuousOn (μ j) (Set.Icc 0 1))
    (hderiv : ∀ j, ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (μ j) (μ' j s) s)
    (hbound : ∀ j, ∀ s ∈ Set.Ioo (0 : ℝ) 1, |μ' j s| ≤ |μ j s| + 2 * B) :
    |(spectralFlowOfTracks μ : ℝ)| ≤
        ({j : κ | |μ j 0| ≤ 2 * (Real.exp 1 - 1) * B}.ncard : ℝ) ∧
      |(spectralFlowOfTracks μ : ℝ)| ≤ ({j : κ | |μ j 0| ≤ 4 * B}.ncard : ℝ) :=
  ⟨abs_spectralFlowOfTracks_le_ncard_of_crossing_bound μ (2 * (Real.exp 1 - 1) * B) hcont
    fun j hj ↦ (abs_eval_zero_le_of_hasDerivAt_half hB (hcont j) (hderiv j) (hbound j) hj).1,
   abs_spectralFlowOfTracks_le_ncard_of_crossing_bound μ (4 * B) hcont
    fun j hj ↦ (abs_eval_zero_le_of_hasDerivAt_half hB (hcont j) (hderiv j) (hbound j) hj).2⟩

end GronwallAndSpectralFlow

section Witnesses

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `diag(-1 + 2 * s, 2)` realizes an
upward zero crossing on coordinate `0` and has `spectralFlowOfTracks = 1`. -/
theorem spectralFlowOfTracks_pos_witness :
    ∃ (T₀ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (μ : Fin 2 → ℝ → ℝ),
      (∀ j s, ((T₀ + s • A) (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
        μ j s • EuclideanSpace.basisFun (Fin 2) ℝ j) ∧
      spectralFlowOfTracks μ = 1 ∧
      |(spectralFlowOfTracks μ : ℝ)| ≤ ({j : Fin 2 | |μ j 0| ≤ 2}.ncard : ℝ) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let T₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.mkContinuous
    { toFun := fun x ↦ (-x 0) • e 0 + (2 * x 1) • e 1
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; module
      map_smul' := fun r x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
    2 fun x ↦ (abs_le_of_sq_le_sq' (by
      change ‖(-x 0) • e 0 + (2 * x 1) • e 1‖ ^ 2 ≤ (2 * ‖x‖) ^ 2
      have hnx : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
      rw [@norm_add_sq ℝ, inner_smul_left, inner_smul_right, e.orthonormal.2 (by decide)]
      simp only [mul_zero, RCLike.re_to_real, add_zero, norm_smul, e.orthonormal.1 0,
        e.orthonormal.1 1, mul_one, Real.norm_eq_abs, sq_abs]
      rw [mul_pow (2 : ℝ) ‖x‖ 2, hnx]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      (by positivity)).2
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.mkContinuous
    { toFun := fun x ↦ (2 * x 0) • e 0
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; module
      map_smul' := fun r x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
    2 fun x ↦ by
      change ‖(2 * x 0) • e 0‖ ≤ 2 * ‖x‖
      rw [norm_smul, e.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num)]
      linarith [show |x 0| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0]
  let μ : Fin 2 → ℝ → ℝ := fun j s ↦ if j = 0 then -1 + 2 * s else 2
  have he : ∀ i j : Fin 2, e i j = if j = i then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [e, EuclideanSpace.basisFun_apply]
  refine ⟨T₀, A, μ, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]; refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · change ((-e 0 0) • e 0 + (2 * e 0 1) • e 1) + s • ((2 * e 0 0) • e 0) = μ 0 s • e 0
      simp [he, μ]; module
    · change ((-e 1 0) • e 0 + (2 * e 1 1) • e 1) + s • ((2 * e 1 0) • e 0) = μ 1 s • e 1
      simp [he, μ]
  · rw [spectralFlowOfTracks_eq_ncard]
    have hup : {j : Fin 2 | μ j 0 < 0 ∧ 0 < μ j 1} = {0} := by ext j; fin_cases j <;> simp [μ]
    have hdown : {j : Fin 2 | 0 < μ j 0 ∧ μ j 1 < 0} = ∅ := by ext j; fin_cases j <;> simp [μ]
    rw [hup, hdown, Set.ncard_singleton, Set.ncard_empty]; norm_num
  · refine (abs_spectralFlowOfTracks_le_ncard_of_lipschitz μ (by norm_num) ?_).1
    rw [Fin.forall_fin_two]; refine ⟨fun s₁ s₂ _ _ ↦ ?_, fun s₁ s₂ _ _ ↦ by simp [μ]⟩
    simp only [↓reduceIte, μ]
    rw [show -1 + 2 * s₂ - (-1 + 2 * s₁) = 2 * (s₂ - s₁) by ring, abs_mul,
      abs_of_nonneg (by norm_num)]

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `diag(1 + s, 2 + s)` has no zero crossings on
`[0, 1]` and satisfies `spectralFlowOfTracks = 0`. -/
theorem spectralFlowOfTracks_zero_witness :
    ∃ (μ : Fin 2 → ℝ → ℝ),
      (∀ j s, s ∈ Set.Icc (0 : ℝ) 1 → 0 < μ j s) ∧ spectralFlowOfTracks μ = 0 := by
  let μ : Fin 2 → ℝ → ℝ := fun j s ↦ (j : ℝ) + 1 + s
  refine ⟨μ, fun j s hs ↦ by linarith [Nat.cast_nonneg (α := ℝ) j, hs.1], ?_⟩
  rw [spectralFlowOfTracks_eq_ncard]
  have hup : {j : Fin 2 | μ j 0 < 0 ∧ 0 < μ j 1} = ∅ := by ext j; fin_cases j <;> simp [μ]
  have hdown : {j : Fin 2 | 0 < μ j 0 ∧ μ j 1 < 0} = ∅ := by
    ext j; fin_cases j <;> simp [μ]; norm_num
  rw [hup, hdown, Set.ncard_empty]; norm_num

end Witnesses

end Real

namespace HilbertBasis

section LargeNormCounterexample

/-- Sharpness counterexample for `‖A‖ ≥ 1`: on `EuclideanSpace ℝ (Fin 2)` with standard basis `b`,
for every `α ≥ 1` and `t₀ > 0`, there exist `t ≡ t₀`, `w ≡ √(3 + t₀ ^ 2)` obeying `1 ≤ w i` and
`w i ≤ 2 + |t i|`, a symmetric `A : HilbertScale b w hw 1 →L[ℝ] EuclideanSpace ℝ (Fin 2)` with
`‖A‖ ≤ α`, continuous tracks `μ` for `T + s • A` (`s ∈ [0, 1]`), and `s₀ ∈ (0, 1)` where
`(T + s₀ • A) (b 0) = 0`, such that `Real.spectralFlowOfTracks μ = -1`. -/
theorem exists_scale_large_norm_counterexample {α t₀ : ℝ} (hα : 1 ≤ α) (ht₀ : 0 < t₀) :
    ∃ (b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (t w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i)
      (A : HilbertScale b w hw 1 →L[ℝ] EuclideanSpace ℝ (Fin 2)) (μ : Fin 2 → ℝ → ℝ) (s₀ : ℝ),
      (∀ i, t i = t₀) ∧ (∀ i, 1 ≤ w i) ∧ (∀ i, w i ≤ 2 + |t i|) ∧ ‖A‖ ≤ α ∧
      (∀ u v : HilbertScale b w hw 1, ⟪u.val, A v⟫ = ⟪A u, v.val⟫) ∧ s₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ i, t i * b.repr (b 0) i + s₀ * b.repr (A ⟨b 0, b.memHilbertScale_basis w 1 0⟩) i = 0) ∧
      (∀ j s, ∀ i, (t i - μ j s) * b.repr (b j) i +
        s * b.repr (A ⟨b j, b.memHilbertScale_basis w 1 j⟩) i = 0) ∧
      (∀ j, ContinuousOn (μ j) (Set.Icc 0 1)) ∧ Real.spectralFlowOfTracks μ = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  let t : Fin 2 → ℝ := fun _ ↦ t₀
  let w : Fin 2 → ℝ := fun _ ↦ Real.sqrt (3 + t₀ ^ 2)
  have hw : ∀ i, 0 < w i := fun _ ↦ Real.sqrt_pos.mpr (by positivity)
  have hw1 : ∀ i, 1 ≤ w i := fun _ ↦
    (show (1 : ℝ) = Real.sqrt 1 by simp) ▸ Real.sqrt_le_sqrt (by nlinarith)
  have hw_le : ∀ i, w i ≤ 2 + |t i| := fun i ↦
    (Real.sqrt_le_sqrt (by rw [add_sq, sq_abs]; nlinarith [abs_nonneg t₀])).trans_eq
      (Real.sqrt_sq (by positivity))
  let A : HilbertScale b w hw 1 →L[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.mkContinuous
    { toFun := fun v ↦ (-(α * w 0) * b.repr v.val 0) • b 0
      map_add' := fun u v ↦ by
        simp only [HilbertScale.val_add, map_add, lp.coeFn_add, Pi.add_apply]; module
      map_smul' := fun r v ↦ by
        simp only [HilbertScale.val_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; module }
    α fun v ↦ by
      change ‖(-(α * w 0) * b.repr v.val 0) • b 0‖ ≤ α * ‖v‖
      rw [norm_smul, b.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (mul_nonneg (by linarith) (hw 0).le), mul_assoc]
      refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (norm_nonneg v)).2 (by linarith)
      rw [HilbertScale.norm_eq_hilbertScaleNorm, b.hilbertScaleNorm_sq (fun i ↦ (hw i).le) 1 v.val]
      simpa only [mul_one, Real.rpow_two, mul_pow, sq_abs] using
        v.mem.le_tsum 0 fun j _ ↦ by positivity
  have hAsym : ∀ u v : HilbertScale b w hw 1, ⟪u.val, A v⟫ = ⟪A u, v.val⟫ := fun u v ↦ by
    change ⟪u.val, (-(α * w 0) * b.repr v.val 0) • b 0⟫ =
      ⟪(-(α * w 0) * b.repr u.val 0) • b 0, v.val⟫
    rw [inner_smul_right, inner_smul_left, real_inner_comm (b 0), ← b.repr_apply_apply,
      ← b.repr_apply_apply]
    simp only [starRingEnd_apply, star_trivial]; ring
  let μ : Fin 2 → ℝ → ℝ := fun j s ↦ if j = 0 then t₀ - s * α * w 0 else t₀
  let s₀ : ℝ := t₀ / (α * w 0)
  have hdenom : t₀ < α * w 0 := by
    have hw_gt : t₀ < w 0 :=
      (Real.sqrt_sq ht₀.le).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg t₀) (by linarith)
    exact hw_gt.trans_le (by simpa using mul_le_mul_of_nonneg_right hα (hw 0).le)
  have hb_coord : ∀ j i : Fin 2, b.repr (b j) i = if i = j then 1 else 0 := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> simp [b.repr_self, lp.single_apply]
  have hA_repr : ∀ j i : Fin 2, b.repr (A ⟨b j, b.memHilbertScale_basis w 1 j⟩) i =
      if j = 0 ∧ i = 0 then -(α * w 0) else 0 := fun j i ↦ by
    change b.repr ((-(α * w 0) * b.repr (b j) 0) • b 0) i = _
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases j <;> fin_cases i <;> simp [hb_coord]
  refine ⟨b, t, w, hw, A, μ, s₀, fun _ ↦ rfl, hw1, hw_le,
    LinearMap.mkContinuous_norm_le _ (by linarith) _, hAsym,
    ⟨div_pos ht₀ (ht₀.trans hdenom), (div_lt_one (ht₀.trans hdenom)).mpr hdenom⟩, ?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]; refine ⟨?_, by simp [hA_repr, hb_coord]⟩
    simp only [hA_repr, hb_coord, t, s₀]; norm_num
    field_simp [(hw 0).ne', (ht₀.trans hdenom).ne']; ring
  · intro j s; fin_cases j <;> rw [Fin.forall_fin_two]
    · refine ⟨?_, ?_⟩ <;> simp [hA_repr, hb_coord, t, μ]; ring
    · refine ⟨?_, ?_⟩ <;> simp [hA_repr, hb_coord, t, μ]
  · intro j; fin_cases j
    · exact (continuous_const.sub
        ((continuous_id.mul continuous_const).mul continuous_const)).continuousOn
    · exact continuousOn_const
  · rw [Real.spectralFlowOfTracks_eq_ncard]
    have hup : {j : Fin 2 | μ j 0 < 0 ∧ 0 < μ j 1} = ∅ := by
      ext j; fin_cases j <;> simp [μ, not_lt.mpr ht₀.le]
    have hdown : {j : Fin 2 | 0 < μ j 0 ∧ μ j 1 < 0} = {0} := by
      ext j; fin_cases j <;> simp [μ, ht₀, sub_neg.mpr hdenom, not_lt.mpr ht₀.le]
    rw [hup, hdown, Set.ncard_empty, Set.ncard_singleton]; norm_num

end LargeNormCounterexample

end HilbertBasis
