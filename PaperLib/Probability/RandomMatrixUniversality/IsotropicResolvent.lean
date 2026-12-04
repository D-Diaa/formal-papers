module

public import PaperLib.Probability.RandomMatrixUniversality.IsotropicBootstrap
public import PaperLib.Probability.RandomMatrixUniversality.SpectralEdgeBound

/-!
# Isotropic Local Semicircle Law and Complete Eigenvector Delocalization

Bootstraps the single-step high-probability isotropic bound `exists_N0_isotropic_single_step` into:
1. Phase 1 (`exists_N0_isotropic_order_one_prior`): order-one imaginary-part prior across the
   entire spectral domain `localLawDomain N τ τ⁻¹ τ⁻¹` via `Im z` decimation;
2. Phase 2 (`exists_N0_isotropic_diag_quad_bound`): geometric iteration to the optimal isotropic
   quadratic-form bound `‖⟪v, ((H_N - zI)⁻¹ - m_sc(z)I) v⟫‖ ≺ localLawControl N z`;
3. Clause 1 (`isAsymptoticallyDominated_isotropic_local_law`): off-diagonal isotropic local law
   `⟪v, ((H_N - zI)⁻¹ - m_sc(z)I) w⟫ ≺ localLawControl N z` by polarization;
4. Clause 4 (`isAsymptoticallyDominated_isotropic_delocalization`): optimal isotropic complete
   eigenvector delocalization `‖⟪v, u_{N,k}⟫‖² ≺ N⁻¹` for every a.s. orthonormal eigenbasis `u`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Deterministic linear-algebra and spectral helpers -/

section DeterministicHelpers

private lemma toEuclideanLin_one_apply {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℂ) v = v := by
  ext i
  simp

private lemma toEuclideanLin_mul_apply {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_sub_smul_one_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ)
    (v : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (A - c • (1 : Matrix (Fin N) (Fin N) ℂ)) v =
      Matrix.toEuclideanLin A v - c • v := by
  ext i
  simp [Matrix.toLpLin_apply]

/-- Quadratic form of `(A - zI)⁻¹ - mI` in terms of `isoQuadMinor`. -/
theorem inner_toEuclideanLin_sub_smul_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (m : ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    ⟪v, Matrix.toEuclideanLin ((A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ -
        m • (1 : Matrix (Fin N) (Fin N) ℂ)) v⟫_ℂ =
      isoQuadMinor A ∅ z (fun i ↦ v i) - m * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [toEuclideanLin_sub_smul_one_apply, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, isoQuadMinor_empty_eq_inner hA hz v, Complex.ofReal_pow]
  rfl

/-- Polarization identity for a sesquilinear form `⟪u, T w⟫_ℂ` (conjugate-linear in `u`). -/
theorem polarization_inner {N : ℕ}
    (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N))
    (u w : EuclideanSpace ℂ (Fin N)) :
    4 * ⟪u, T w⟫_ℂ =
      ⟪u + w, T (u + w)⟫_ℂ - ⟪u - w, T (u - w)⟫_ℂ -
        Complex.I * ⟪u + Complex.I • w, T (u + Complex.I • w)⟫_ℂ +
        Complex.I * ⟪u - Complex.I • w, T (u - Complex.I • w)⟫_ℂ := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Unit-normalized vector for polarization (returns `e_0` when `x = 0`). -/
private def unitOf {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  if ‖x‖ = 0 then EuclideanSpace.single ⟨0, hN⟩ (1 : ℂ) else ((‖x‖⁻¹ : ℝ) : ℂ) • x

private lemma norm_unitOf {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℂ (Fin N)) :
    ‖unitOf hN x‖ = 1 := by
  unfold unitOf
  split_ifs with hx
  · simp [PiLp.norm_single]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ hx]

private lemma inner_eq_norm_sq_mul_unitOf {N : ℕ} (hN : 1 ≤ N)
    (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℂ (Fin N)) :
    ⟪x, T x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪unitOf hN x, T (unitOf hN x)⟫_ℂ := by
  by_cases hx : ‖x‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp hx
    simp [hx0]
  · have hscale : x = ((‖x‖ : ℝ) : ℂ) • unitOf hN x := by
      unfold unitOf
      rw [ite_eq_right hx, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hx, Complex.ofReal_one,
        one_smul]
    conv_lhs => rw [hscale]
    rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, Complex.ofReal_pow]
    ring

/-- Resolvent eigenvector identity for an arbitrary real eigenpair of a Hermitian matrix. -/
private lemma toEuclideanLin_inv_eigenvec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {u : EuclideanSpace ℂ (Fin N)} {lam : ℝ}
    (heig : Matrix.toEuclideanLin A u = (lam : ℂ) • u) :
    Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ u =
      ((lam : ℂ) - z)⁻¹ • u := by
  have hsub : Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ)) u =
      ((lam : ℂ) - z) • u := by
    rw [toEuclideanLin_sub_smul_one_apply, heig, sub_smul]
  have hunit : IsUnit (A - z • (1 : Matrix (Fin N) (Fin N) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_sub_smul_one_of_im_ne_zero hz)
  have hmul : (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *
      (A - z • (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  have hne : (lam : ℂ) - z ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at him
    exact hz him
  have hid : u = ((lam : ℂ) - z) •
      Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ u := by
    calc u = Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℂ) u :=
          (toEuclideanLin_one_apply u).symm
      _ = Matrix.toEuclideanLin ((A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *
            (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))) u := by rw [hmul]
      _ = Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹
            (Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ)) u) :=
          toEuclideanLin_mul_apply _ _ _
      _ = Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹
            (((lam : ℂ) - z) • u) := by rw [hsub]
      _ = ((lam : ℂ) - z) •
            Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ u := map_smul _ _ _
  calc Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ u
      = ((lam : ℂ) - z)⁻¹ • (((lam : ℂ) - z) •
          Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ u) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = ((lam : ℂ) - z)⁻¹ • u := by rw [← hid]

/-- Spectral representation of `Im ⟪v, (A - zI)⁻¹ v⟫` in any orthonormal eigenbasis of `A`,
giving the delocalization upper bound `‖⟪v, u k⟫‖² ≤ 2 Im z · Im ⟪v, (A - zI)⁻¹ v⟫` whenever
`|lam k - Re z| ≤ Im z`. -/
theorem norm_inner_sq_le_two_mul_im_quad {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {u : Fin N → EuclideanSpace ℂ (Fin N)} (hon : Orthonormal ℂ u)
    {lam : Fin N → ℝ} (heig : ∀ k : Fin N, Matrix.toEuclideanLin A (u k) = (lam k : ℂ) • u k)
    {z : ℂ} (hz : 0 < z.im) (v : EuclideanSpace ℂ (Fin N)) (k : Fin N)
    (hnear : |lam k - z.re| ≤ z.im) :
    ‖⟪v, u k⟫_ℂ‖ ^ 2 ≤ 2 * z.im * (isoQuadMinor A ∅ z (fun i ↦ v i)).im := by
  have : Nonempty (Fin N) := ⟨k⟩
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range u) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).symm.le
  let b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) := OrthonormalBasis.mk hon hsp
  have hb (j : Fin N) : b j = u j := congr_fun (OrthonormalBasis.coe_mk hon hsp) j
  have hv_repr : v = ∑ j : Fin N, ⟪u j, v⟫_ℂ • u j := by
    have h1 := (b.sum_repr' v).symm
    simpa only [hb] using h1
  have hinner_eq : isoQuadMinor A ∅ z (fun i ↦ v i) =
      ∑ j : Fin N, ((‖⟪v, u j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ((lam j : ℂ) - z)⁻¹ := by
    rw [← isoQuadMinor_empty_eq_inner hA hz.ne' v]
    have hstep : ⟪v, Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ v⟫_ℂ =
        ⟪v, Matrix.toEuclideanLin (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹
          (∑ j : Fin N, ⟪u j, v⟫_ℂ • u j)⟫_ℂ := by rw [← hv_repr]
    rw [hstep, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, toEuclideanLin_inv_eigenvec hA hz.ne' (heig j), inner_smul_right,
      inner_smul_right]
    have hconj : ⟪u j, v⟫_ℂ = star ⟪v, u j⟫_ℂ := (inner_conj_symm (u j) v).symm
    rw [hconj]
    have hsq : star ⟪v, u j⟫_ℂ * ⟪v, u j⟫_ℂ = ((‖⟪v, u j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc star ⟪v, u j⟫_ℂ * (((lam j : ℂ) - z)⁻¹ * ⟪v, u j⟫_ℂ)
        = (star ⟪v, u j⟫_ℂ * ⟪v, u j⟫_ℂ) * ((lam j : ℂ) - z)⁻¹ := by ring
      _ = ((‖⟪v, u j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ((lam j : ℂ) - z)⁻¹ := by rw [hsq]
  have him_eq : (isoQuadMinor A ∅ z (fun i ↦ v i)).im =
      ∑ j : Fin N, ‖⟪v, u j⟫_ℂ‖ ^ 2 * (z.im / ((lam j - z.re) ^ 2 + z.im ^ 2)) := by
    rw [hinner_eq, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg, Complex.normSq_apply,
      Complex.sub_re, Complex.ofReal_re]
    congr 2; ring
  have hterm_le : ‖⟪v, u k⟫_ℂ‖ ^ 2 * (z.im / ((lam k - z.re) ^ 2 + z.im ^ 2)) ≤
      (isoQuadMinor A ∅ z (fun i ↦ v i)).im := by
    rw [him_eq]
    exact Finset.single_le_sum (f := fun j ↦
      ‖⟪v, u j⟫_ℂ‖ ^ 2 * (z.im / ((lam j - z.re) ^ 2 + z.im ^ 2)))
      (fun j _ ↦ mul_nonneg (sq_nonneg _) (div_nonneg hz.le (by positivity)))
      (Finset.mem_univ k)
  have hden_le : (lam k - z.re) ^ 2 + z.im ^ 2 ≤ 2 * z.im ^ 2 := by
    have hsq : (lam k - z.re) ^ 2 ≤ z.im ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hnear 2
    linarith
  have hden_pos : 0 < (lam k - z.re) ^ 2 + z.im ^ 2 := by positivity
  have hfrac_ge : (2 * z.im)⁻¹ ≤ z.im / ((lam k - z.re) ^ 2 + z.im ^ 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  have h1 : ‖⟪v, u k⟫_ℂ‖ ^ 2 * (2 * z.im)⁻¹ ≤ (isoQuadMinor A ∅ z (fun i ↦ v i)).im :=
    (mul_le_mul_of_nonneg_left hfrac_ge (sq_nonneg _)).trans hterm_le
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * z.im)
  have hcancel : 2 * z.im * (‖⟪v, u k⟫_ℂ‖ ^ 2 * (2 * z.im)⁻¹) = ‖⟪v, u k⟫_ℂ‖ ^ 2 := by
    field_simp [hz.ne']
  linarith

/-- Any real eigenvalue of a Hermitian matrix `A` is bounded by `max |hA.eigenvalues₀ r|`. -/
theorem abs_eigenvalue_le_of_eigenvalues₀_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1) {lam R : ℝ}
    (heig : Matrix.toEuclideanLin A w = (lam : ℂ) • w)
    (hbd : ∀ r : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ r| ≤ R) :
    |lam| ≤ R := by
  have heig_b (i : Fin N) :
      Matrix.toEuclideanLin A (hA.eigenvectorBasis i) =
        (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
    ext j
    have hmv := congr_fun (hA.mulVec_eigenvectorBasis i) j
    simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul] using hmv
  have hinner_lhs : ⟪w, Matrix.toEuclideanLin A w⟫_ℂ = (lam : ℂ) := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hw]
    simp
  have hinner_rhs : ⟪w, Matrix.toEuclideanLin A w⟫_ℂ =
      ∑ i : Fin N, ((‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * (hA.eigenvalues i : ℂ) := by
    have hstep : ⟪w, Matrix.toEuclideanLin A w⟫_ℂ =
        ⟪w, Matrix.toEuclideanLin A
          (∑ i : Fin N, ⟪hA.eigenvectorBasis i, w⟫_ℂ • hA.eigenvectorBasis i)⟫_ℂ := by
      rw [hA.eigenvectorBasis.sum_repr' w]
    rw [hstep, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, heig_b i, inner_smul_right, inner_smul_right]
    have hconj : ⟪w, hA.eigenvectorBasis i⟫_ℂ = star ⟪hA.eigenvectorBasis i, w⟫_ℂ :=
      (inner_conj_symm w (hA.eigenvectorBasis i)).symm
    rw [hconj]
    have hsq : ⟪hA.eigenvectorBasis i, w⟫_ℂ * star ⟪hA.eigenvectorBasis i, w⟫_ℂ =
        ((‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ⟪hA.eigenvectorBasis i, w⟫_ℂ *
          ((hA.eigenvalues i : ℂ) * star ⟪hA.eigenvectorBasis i, w⟫_ℂ)
        = (⟪hA.eigenvectorBasis i, w⟫_ℂ * star ⟪hA.eigenvectorBasis i, w⟫_ℂ) *
            (hA.eigenvalues i : ℂ) := by ring
      _ = ((‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * (hA.eigenvalues i : ℂ) := by rw [hsq]
  have hlam_eq : lam =
      ∑ i : Fin N, ‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2 * hA.eigenvalues i := by
    have hre := congr_arg Complex.re (hinner_lhs.symm.trans hinner_rhs)
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero] using hre
  have hsum_w : ∑ i : Fin N, ‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.sum_sq_norm_inner_right w, hw, one_pow]
  rw [hlam_eq]
  calc |∑ i : Fin N, ‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2 * hA.eigenvalues i|
      ≤ ∑ i : Fin N, |‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2 * hA.eigenvalues i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, ‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2 * |hA.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ i : Fin N, ‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2 * R :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hbd _) (sq_nonneg _)
    _ = (∑ i : Fin N, ‖⟪hA.eigenvectorBasis i, w⟫_ℂ‖ ^ 2) * R := (Finset.sum_mul _ _ _).symm
    _ = R := by rw [hsum_w, one_mul]

end DeterministicHelpers

/-! ### Section 2: Full quadratic-form single-step improvement -/

section QuadStep

/-- Combined diagonal + off-diagonal single-step isotropic bound: from a high-probability prior
`Im ⟪v, G(z) v⟫ ≤ Im m_sc(z) + B`, deduces
`‖⟪v, G(z) v⟫ - m_sc(z)‖ ≤ 2 N^(4δ) isoControl N z B` with probability `≥ 1 - N^(-D_out)`. -/
theorem exists_N0_isotropic_quad_step
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ δ D_out : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hδ0 : 0 < δ) (hδ_le : δ ≤ τ / 64)
    (hD_out : 0 < D_out) :
    ∃ D_in : ℝ, 0 < D_in ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      ∀ v : Fin N → ℂ, ∑ c : Fin N, ‖v c‖ ^ 2 = 1 →
      ∀ B : ℝ, 0 ≤ B → B ≤ 2 * (N : ℝ) ^ (τ / 8) →
        (P N).real {ω | (resolventTransform (semicircleReal 0 1) z).im + B <
          (isoQuadMinor (H N ω) ∅ z v).im} ≤ (N : ℝ) ^ (-D_in) →
        (P N).real {ω | 2 * (N : ℝ) ^ (4 * δ) * isoControl N z B <
          ‖isoQuadMinor (H N ω) ∅ z v - resolventTransform (semicircleReal 0 1) z‖} ≤
            (N : ℝ) ^ (-D_out) := by
  obtain ⟨D_in, hDin_pos, N₁, hN₁⟩ :=
    exists_N0_isotropic_single_step hW hmom hτ hδ0 hδ_le (D_out := D_out + 1) (by positivity)
  obtain ⟨N₂, hN₂⟩ :=
    exists_N0_strong_local_law_event hW hmom hτ hδ0 (D := D_out + 1) (by positivity)
  refine ⟨D_in, hDin_pos, max 2 (max N₁ N₂), fun N hN hN1 z hz v hv B hB0 hB_hi hprior ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂_le : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN1 hz
  let E_off : Set (Ω N) :=
    {ω | (N : ℝ) ^ (4 * δ) * isoControl N z B < ‖isoOffDiag (H N ω) ∅ z v‖}
  let E_sll : Set (Ω N) :=
    {ω | (∃ i : Fin N, (N : ℝ) ^ δ * localLawControl N z <
            ‖minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖) ∨
          (∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ δ * localLawControl N z <
            ‖minorResolvent (H N ω) ∅ z i j‖) ∨
          (5 * (N : ℝ) ^ (δ / 2) * localLawControl N z <
            ‖(N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
              resolventTransform (semicircleReal 0 1) z‖) ∨
          (4 * (N : ℝ) ^ (δ / 2) * localLawControl N z ≤ ‖semicircleStabilityDenom 0 1 z‖ ∧
            2 * ((N : ℝ) ^ (δ / 2) * localLawControl N z) ^ 2 /
                ‖semicircleStabilityDenom 0 1 z‖ <
              ‖(N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
                resolventTransform (semicircleReal 0 1) z‖)}
  have hsub : {ω | 2 * (N : ℝ) ^ (4 * δ) * isoControl N z B <
      ‖isoQuadMinor (H N ω) ∅ z v - resolventTransform (semicircleReal 0 1) z‖} ⊆
      E_off ∪ E_sll := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hoff : ‖isoOffDiag (H N ω) ∅ z v‖ ≤ (N : ℝ) ^ (4 * δ) * isoControl N z B := by
      by_contra hlt; push Not at hlt; exact hnot.1 hlt
    have hdiag : ∀ i : Fin N,
        ‖minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
          (N : ℝ) ^ δ * localLawControl N z := by
      intro i; by_contra hlt; push Not at hlt; exact hnot.2 (Or.inl ⟨i, hlt⟩)
    have hvC : (∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]
    have hsplit := isoQuadMinor_sub_smul_eq (H N ω) z (resolventTransform (semicircleReal 0 1) z) v
    rw [hvC, mul_one] at hsplit
    have hdiag_sum : ‖∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ) *
        (minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)‖ ≤
        (N : ℝ) ^ (4 * δ) * isoControl N z B := by
      calc ‖∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ) *
              (minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)‖
          ≤ ∑ i : Fin N, ‖((‖v i‖ ^ 2 : ℝ) : ℂ) *
              (minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)‖ :=
            norm_sum_le _ _
        _ = ∑ i : Fin N, ‖v i‖ ^ 2 *
              ‖minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ ∑ i : Fin N, ‖v i‖ ^ 2 * ((N : ℝ) ^ δ * localLawControl N z) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _)
        _ = (∑ i : Fin N, ‖v i‖ ^ 2) * ((N : ℝ) ^ δ * localLawControl N z) :=
            (Finset.sum_mul _ _ _).symm
        _ = (N : ℝ) ^ δ * localLawControl N z := by rw [hv, one_mul]
        _ ≤ (N : ℝ) ^ (4 * δ) * isoControl N z B :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith))
              (localLawControl_le_isoControl hzim hB0)
              (localLawControl_nonneg hzim.le) (by positivity)
    have htot : ‖isoQuadMinor (H N ω) ∅ z v - resolventTransform (semicircleReal 0 1) z‖ ≤
        2 * (N : ℝ) ^ (4 * δ) * isoControl N z B := by
      rw [hsplit]
      calc ‖(∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ) *
              (minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)) +
              isoOffDiag (H N ω) ∅ z v‖
          ≤ ‖∑ i : Fin N, ((‖v i‖ ^ 2 : ℝ) : ℂ) *
              (minorResolvent (H N ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z)‖ +
            ‖isoOffDiag (H N ω) ∅ z v‖ := norm_add_le _ _
        _ ≤ (N : ℝ) ^ (4 * δ) * isoControl N z B + (N : ℝ) ^ (4 * δ) * isoControl N z B :=
            add_le_add hdiag_sum hoff
        _ = 2 * (N : ℝ) ^ (4 * δ) * isoControl N z B := by ring
    exact not_lt_of_ge htot hω
  have h1 : (P N).real E_off ≤ (N : ℝ) ^ (-(D_out + 1)) :=
    hN₁ N hN₁_le hN1 z hz v hv B hB0 hB_hi hprior
  have h2 : (P N).real E_sll ≤ (N : ℝ) ^ (-(D_out + 1)) := hN₂ N hN₂_le z hz
  have hcomb : (N : ℝ) ^ (-(D_out + 1)) + (N : ℝ) ^ (-(D_out + 1)) ≤ (N : ℝ) ^ (-D_out) := by
    rw [show (N : ℝ) ^ (-(D_out + 1)) + (N : ℝ) ^ (-(D_out + 1)) =
        2 * (N : ℝ) ^ (-(D_out + 1)) by ring,
      show -(D_out + 1) = -1 + -D_out by ring, Real.rpow_add hN_pos, ← mul_assoc]
    have h2N : 2 * (N : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg_one, mul_inv_le_iff₀ hN_pos, one_mul]
      exact_mod_cast hN2
    exact (mul_le_mul_of_nonneg_right h2N (by positivity)).trans (by rw [one_mul])
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add h1 h2).trans hcomb)

end QuadStep

/-! ### Section 3: Phase 1 — Order-one prior across `localLawDomain` via `Im z` decimation -/

section PhaseOne

private theorem exists_N0_isotropic_order_one_step
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ m : ℕ, ∀ D : ℝ, 0 < D →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
        ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
        τ⁻¹ * (N : ℝ) ^ (-(m : ℝ) * (τ / 8)) ≤ z.im →
        ∀ v : Fin N → ℂ, ∑ c : Fin N, ‖v c‖ ^ 2 = 1 →
          (P N).real {ω | (resolventTransform (semicircleReal 0 1) z).im + 1 <
            (isoQuadMinor (H N ω) ∅ z v).im} ≤ (N : ℝ) ^ (-D) := by
  intro m
  induction m with
  | zero =>
    intro D _hD
    refine ⟨1, fun N _hN hN1 z hz hη v hv ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN1 hz
    have hη_ge : τ⁻¹ ≤ z.im := by
      simpa only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] using hη
    have hempty : {ω | (resolventTransform (semicircleReal 0 1) z).im + 1 <
        (isoQuadMinor (H N ω) ∅ z v).im} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hnorm := norm_isoQuadMinor_le ((hW N hN1).isHermitian ω) ∅ hzim.ne' v
      rw [hv, abs_of_pos hzim] at hnorm
      have him_le_norm : (isoQuadMinor (H N ω) ∅ z v).im ≤ ‖isoQuadMinor (H N ω) ∅ z v‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have hinv : 1 / z.im ≤ τ := by
        rw [one_div]
        have h1 := inv_anti₀ (inv_pos.mpr hτ.1) hη_ge
        rwa [inv_inv] at h1
      have hm_pos : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
        im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hzim
      linarith [hτ.2]
    rw [hempty, measureReal_empty]
    exact Real.rpow_nonneg hN_pos.le _
  | succ m ih =>
    intro D hD
    set δ : ℝ := τ / 64
    have hδ0 : 0 < δ := by dsimp only [δ]; linarith [hτ.1]
    obtain ⟨D_in, hDin_pos, N₁, hN₁⟩ :=
      exists_N0_isotropic_quad_step hW hmom hτ hδ0 le_rfl hD
    obtain ⟨N₂, hN₂⟩ := ih D_in hDin_pos
    obtain ⟨N₃, hN₃⟩ := exists_nat_rpow_neg_bound (C := 6) (α := 3 * τ / 8) (r := 1)
      (by linarith [hτ.1]) one_pos
    refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN hN1 z hz hη v hv ↦ ?_⟩
    have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN₂_le : N₂ ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hN₃_le : N₃ ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
    have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN1 hz
    have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (τ / 8) := Real.one_le_rpow hN1r (by linarith [hτ.1])
    set η' : ℝ := min τ⁻¹ (z.im * (N : ℝ) ^ (τ / 8))
    let z' : ℂ := (z.re : ℂ) + (η' : ℂ) * Complex.I
    have hz'_re : z'.re = z.re := by simp [z']
    have hz'_im : z'.im = η' := by simp [z']
    have hz_le_η' : z.im ≤ η' :=
      le_min (mem_localLawDomain_iff.mp hz).2.2 (le_mul_of_one_le_right hzim.le hpow_ge1)
    have hη'_pos : 0 < η' := hzim.trans_le hz_le_η'
    have hz'_dom : z' ∈ localLawDomain N τ τ⁻¹ τ⁻¹ := by
      rw [mem_localLawDomain_iff, hz'_re, hz'_im]
      exact ⟨(mem_localLawDomain_iff.mp hz).1,
        (mem_localLawDomain_iff.mp hz).2.1.trans hz_le_η', min_le_left _ _⟩
    have hz'_step : τ⁻¹ * (N : ℝ) ^ (-(m : ℝ) * (τ / 8)) ≤ z'.im := by
      rw [hz'_im]
      refine le_min ?_ ?_
      · have hle1 : (N : ℝ) ^ (-(m : ℝ) * (τ / 8)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hN1r (by nlinarith [hτ.1])
        exact (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hτ.1.le)).trans (by rw [mul_one])
      · calc τ⁻¹ * (N : ℝ) ^ (-(m : ℝ) * (τ / 8))
            = (τ⁻¹ * (N : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * (τ / 8))) * (N : ℝ) ^ (τ / 8) := by
              rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; push_cast; ring
          _ ≤ z.im * (N : ℝ) ^ (τ / 8) :=
              mul_le_mul_of_nonneg_right hη (Real.rpow_nonneg hN_pos.le _)
    set B : ℝ := 2 * (N : ℝ) ^ (τ / 8)
    have hprior : (P N).real {ω | (resolventTransform (semicircleReal 0 1) z).im + B <
        (isoQuadMinor (H N ω) ∅ z v).im} ≤ (N : ℝ) ^ (-D_in) := by
      refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₂ N hN₂_le hN1 z' hz'_dom hz'_step v hv)
      by_contra hle
      rw [Set.mem_ofPred_eq, not_lt] at hle
      have him_m' : (resolventTransform (semicircleReal 0 1) z').im ≤ 1 :=
        im_resolventTransform_semicircleReal_zero_one_le_one (by rw [hz'_im]; exact hη'_pos)
      have hQ' : (isoQuadMinor (H N ω) ∅ z' v).im ≤ 2 := by linarith
      have hmono := im_isoQuadMinor_le_of_im_le ((hW N hN1).isHermitian ω) ∅ z.re hzim hz_le_η' v
      have hz_eq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
      rw [hz_eq] at hmono
      have hratio : η' / z.im ≤ (N : ℝ) ^ (τ / 8) :=
        (div_le_iff₀ hzim).mpr (by rw [mul_comm]; exact min_le_right _ _)
      have hQ_le : (isoQuadMinor (H N ω) ∅ z v).im ≤ B := by
        calc (isoQuadMinor (H N ω) ∅ z v).im
            ≤ (η' / z.im) * (isoQuadMinor (H N ω) ∅ z' v).im := hmono
          _ ≤ (N : ℝ) ^ (τ / 8) * 2 :=
              mul_le_mul hratio hQ'
                (im_isoQuadMinor_nonneg ((hW N hN1).isHermitian ω) ∅
                  (by rw [hz'_im]; exact hη'_pos) v)
                (Real.rpow_nonneg hN_pos.le _)
          _ = B := by dsimp only [B]; ring
      have hm_pos : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
        im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hzim
      rw [Set.mem_ofPred_eq] at hω
      linarith
    have hstep := hN₁ N hN₁_le hN1 z hz v hv B (by dsimp only [B]; positivity) le_rfl hprior
    have hctrl_le : 2 * (N : ℝ) ^ (4 * δ) * isoControl N z B ≤ 1 := by
      have h3 := isoControl_le_three_rpow hN1 hτ.1 hz (B := B) le_rfl
      calc 2 * (N : ℝ) ^ (4 * δ) * isoControl N z B
          ≤ 2 * (N : ℝ) ^ (4 * δ) * (3 * (N : ℝ) ^ (-(7 * τ / 16))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 6 * (N : ℝ) ^ (-(3 * τ / 8)) := by
            have hpow : (N : ℝ) ^ (4 * δ) * (N : ℝ) ^ (-(7 * τ / 16)) =
                (N : ℝ) ^ (-(3 * τ / 8)) := by
              rw [← Real.rpow_add hN_pos]; congr 1; dsimp only [δ]; ring
            calc 2 * (N : ℝ) ^ (4 * δ) * (3 * (N : ℝ) ^ (-(7 * τ / 16)))
                = 6 * ((N : ℝ) ^ (4 * δ) * (N : ℝ) ^ (-(7 * τ / 16))) := by ring
              _ = 6 * (N : ℝ) ^ (-(3 * τ / 8)) := by rw [hpow]
        _ ≤ 1 := hN₃ N hN₃_le hN1
    refine (measureReal_mono fun ω hω ↦ ?_).trans hstep
    rw [Set.mem_ofPred_eq] at hω ⊢
    have him_le : (isoQuadMinor (H N ω) ∅ z v).im -
        (resolventTransform (semicircleReal 0 1) z).im ≤
        ‖isoQuadMinor (H N ω) ∅ z v - resolventTransform (semicircleReal 0 1) z‖ := by
      rw [← Complex.sub_im]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    linarith

/-- **Phase 1**: Order-one isotropic imaginary-part prior across the entire spectral domain
`localLawDomain N τ τ⁻¹ τ⁻¹`. -/
theorem exists_N0_isotropic_order_one_prior
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ D : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      ∀ v : Fin N → ℂ, ∑ c : Fin N, ‖v c‖ ^ 2 = 1 →
        (P N).real {ω | (resolventTransform (semicircleReal 0 1) z).im + 1 <
          (isoQuadMinor (H N ω) ∅ z v).im} ≤ (N : ℝ) ^ (-D) := by
  let m : ℕ := Nat.ceil (16 / τ) + 1
  have hm_bd : (2 : ℝ) ≤ (m : ℝ) * (τ / 8) := by
    have h1 : 16 / τ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : 16 ≤ (m : ℝ) * τ := (div_le_iff₀ hτ.1).mp h1
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_N0_isotropic_order_one_step hW hmom hτ m D hD
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_neg_bound (C := τ⁻¹) (α := 1) (r := 1) one_pos one_pos
  refine ⟨max 1 (max N₁ N₂), fun N hN hN1 z hz v hv ↦ ?_⟩
  have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂_le : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hη : τ⁻¹ * (N : ℝ) ^ (-(m : ℝ) * (τ / 8)) ≤ z.im := by
    have h1 : (N : ℝ) ^ (-(m : ℝ) * (τ / 8)) ≤ (N : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have h2 : τ⁻¹ * (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ (-(1 : ℝ)) := by
      have hsplit : (N : ℝ) ^ (-(2 : ℝ)) = (N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hN₂ N hN₂_le hN1) (by positivity)).trans (by rw [one_mul])
    have h3 : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(1 : ℝ) + τ) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith [hτ.1])
    exact ((mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hτ.1.le)).trans h2).trans
      (h3.trans (mem_localLawDomain_iff.mp hz).2.1)
  exact hN₁ N hN₁_le hN1 z hz hη v hv

end PhaseOne

/-! ### Section 4: Phase 2 — Geometric iteration to the optimal isotropic quadratic-form law -/

section PhaseTwo

private lemma isoControl_geom_step {N : ℕ} (hN1 : 1 ≤ N) {z : ℂ} (hzim : 0 < z.im)
    {δ : ℝ} (hδ0 : 0 < δ) (r : ℕ)
    (hM_le1 : 16 * (N : ℝ) ^ (8 * δ) * localLawControl N z ≤ 1) :
    let M := 16 * (N : ℝ) ^ (8 * δ) * localLawControl N z
    2 * (N : ℝ) ^ (4 * δ) * isoControl N z (M ^ (1 - (1 / 2 : ℝ) ^ r)) ≤
      M ^ (1 - (1 / 2 : ℝ) ^ (r + 1)) := by
  intro M
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hΨ_pos : 0 < localLawControl N z := by
    rw [localLawControl_def]
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ((N : ℝ) * z.im)⁻¹)
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  set B_r : ℝ := M ^ (1 - (1 / 2 : ℝ) ^ r)
  set B_next : ℝ := M ^ (1 - (1 / 2 : ℝ) ^ (r + 1))
  have hBr_pos : 0 < B_r := Real.rpow_pos_of_pos hM_pos _
  have hBnext_pos : 0 < B_next := Real.rpow_pos_of_pos hM_pos _
  have hhalf_le1 : (1 / 2 : ℝ) ^ (r + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hM_le_Bnext : M ≤ B_next := by
    dsimp only [B_next]
    conv_lhs => rw [← Real.rpow_one M]
    exact Real.rpow_le_rpow_of_exponent_ge hM_pos hM_le1
      (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (r + 1)])
  have h1 : isoControl N z B_r ≤ localLawControl N z + Real.sqrt (B_r * localLawControl N z) := by
    refine (isoControl_le_add_sqrt hzim hBr_pos.le).trans (add_le_add le_rfl ?_)
    refine Real.sqrt_le_sqrt ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (by rw [localLawControl_def]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)) hBr_pos.le
  have hterm1 : 2 * (N : ℝ) ^ (4 * δ) * localLawControl N z ≤ (1 / 2) * B_next := by
    have hpow : (N : ℝ) ^ (4 * δ) ≤ (N : ℝ) ^ (8 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have hM8 : 2 * (N : ℝ) ^ (4 * δ) * localLawControl N z ≤ (1 / 8) * M := by
      dsimp only [M]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow zero_le_two) hΨ_pos.le
      linarith
    linarith
  have hterm2 : 2 * (N : ℝ) ^ (4 * δ) * Real.sqrt (B_r * localLawControl N z) =
      (1 / 2) * B_next := by
    have hsq : (2 * (N : ℝ) ^ (4 * δ)) ^ 2 * (B_r * localLawControl N z) =
        (1 / 4) * (M * B_r) := by
      have h8 : ((N : ℝ) ^ (4 * δ)) ^ 2 = (N : ℝ) ^ (8 * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
      rw [mul_pow, h8]; dsimp only [M]; ring
    have hsqrt_MB : Real.sqrt (M * B_r) = B_next := by
      dsimp only [B_r, B_next]
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one M]
      rw [← Real.rpow_add hM_pos, ← Real.rpow_mul hM_pos.le]
      congr 1; rw [pow_succ]; ring
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ (4 * δ)),
      ← Real.sqrt_mul (by positivity), hsq, Real.sqrt_mul (by norm_num), hsqrt_MB,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc 2 * (N : ℝ) ^ (4 * δ) * isoControl N z B_r
      ≤ 2 * (N : ℝ) ^ (4 * δ) * (localLawControl N z + Real.sqrt (B_r * localLawControl N z)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * (N : ℝ) ^ (4 * δ) * localLawControl N z +
          2 * (N : ℝ) ^ (4 * δ) * Real.sqrt (B_r * localLawControl N z) := by ring
    _ ≤ (1 / 2) * B_next + (1 / 2) * B_next := add_le_add hterm1 hterm2.le
    _ = B_next := by ring

private theorem exists_N0_isotropic_iter_prior
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ δ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hδ0 : 0 < δ) (hδ_le : δ ≤ τ / 64) :
    ∀ r : ℕ, ∀ D : ℝ, 0 < D →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
        ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
        ∀ v : Fin N → ℂ, ∑ c : Fin N, ‖v c‖ ^ 2 = 1 →
          (P N).real {ω | (resolventTransform (semicircleReal 0 1) z).im +
            (16 * (N : ℝ) ^ (8 * δ) * localLawControl N z) ^ (1 - (1 / 2 : ℝ) ^ r) <
              (isoQuadMinor (H N ω) ∅ z v).im} ≤ (N : ℝ) ^ (-D) := by
  intro r
  induction r with
  | zero =>
    intro D hD
    obtain ⟨N₀, hN₀⟩ := exists_N0_isotropic_order_one_prior hW hmom hτ hD
    refine ⟨N₀, fun N hN hN1 z hz v hv ↦ ?_⟩
    simpa only [pow_zero, sub_self, Real.rpow_zero] using hN₀ N hN hN1 z hz v hv
  | succ r ih =>
    intro D hD
    obtain ⟨D_in, hDin_pos, N₁, hN₁⟩ :=
      exists_N0_isotropic_quad_step hW hmom hτ hδ0 hδ_le hD
    obtain ⟨N₂, hN₂⟩ := ih D_in hDin_pos
    obtain ⟨N₃, hN₃⟩ := exists_nat_rpow_neg_bound (C := 32) (α := 3 * τ / 8) (r := 1)
      (by linarith [hτ.1]) one_pos
    refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN hN1 z hz v hv ↦ ?_⟩
    have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN₂_le : N₂ ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hN₃_le : N₃ ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
    have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN1 hz
    set M : ℝ := 16 * (N : ℝ) ^ (8 * δ) * localLawControl N z
    have hM_le1 : M ≤ 1 := by
      have hΨ := localLawControl_le_two_rpow hN1 hτ.1 hz
      have h8δ : 8 * δ ≤ τ / 8 := by linarith
      calc M ≤ 16 * (N : ℝ) ^ (8 * δ) * (2 * (N : ℝ) ^ (-(τ / 2))) :=
            mul_le_mul_of_nonneg_left hΨ (by positivity)
        _ = 32 * ((N : ℝ) ^ (8 * δ) * (N : ℝ) ^ (-(τ / 2))) := by ring
        _ = 32 * (N : ℝ) ^ (8 * δ + -(τ / 2)) := by rw [← Real.rpow_add hN_pos]
        _ ≤ 32 * (N : ℝ) ^ (-(3 * τ / 8)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) (by norm_num)
        _ ≤ 1 := hN₃ N hN₃_le hN1
    have hM_nn : 0 ≤ M := by
      dsimp only [M]; exact mul_nonneg (by positivity) (localLawControl_nonneg hzim.le)
    set B_r : ℝ := M ^ (1 - (1 / 2 : ℝ) ^ r)
    have hBr_nn : 0 ≤ B_r := Real.rpow_nonneg hM_nn _
    have hBr_le1 : B_r ≤ 1 := by
      have hpow : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact Real.rpow_le_one hM_nn hM_le1 (by linarith)
    have hBr_hi : B_r ≤ 2 * (N : ℝ) ^ (τ / 8) :=
      hBr_le1.trans (by linarith [Real.one_le_rpow hN1r (by linarith [hτ.1] : (0 : ℝ) ≤ τ / 8)])
    have hstep := hN₁ N hN₁_le hN1 z hz v hv B_r hBr_nn hBr_hi (hN₂ N hN₂_le hN1 z hz v hv)
    have hgeom := isoControl_geom_step hN1 hzim hδ0 r hM_le1
    refine (measureReal_mono fun ω hω ↦ ?_).trans hstep
    rw [Set.mem_ofPred_eq] at hω ⊢
    have him_le : (isoQuadMinor (H N ω) ∅ z v).im -
        (resolventTransform (semicircleReal 0 1) z).im ≤
        ‖isoQuadMinor (H N ω) ∅ z v - resolventTransform (semicircleReal 0 1) z‖ := by
      rw [← Complex.sub_im]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    linarith

/-- **Phase 2**: Optimal diagonal isotropic quadratic-form local law
`‖isoQuadMinor (H N ω) ∅ z v - m_sc(z)‖ ≤ N^ε * localLawControl N z` with probability
`≥ 1 - N^(-D)`, uniformly in `z ∈ localLawDomain N τ τ⁻¹ τ⁻¹` and unit vectors `v`. -/
theorem exists_N0_isotropic_diag_quad_bound
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ ε D : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      ∀ z ∈ localLawDomain N τ τ⁻¹ τ⁻¹,
      ∀ v : Fin N → ℂ, ∑ c : Fin N, ‖v c‖ ^ 2 = 1 →
        (P N).real {ω | (N : ℝ) ^ ε * localLawControl N z <
          ‖isoQuadMinor (H N ω) ∅ z v - resolventTransform (semicircleReal 0 1) z‖} ≤
            (N : ℝ) ^ (-D) := by
  have hτ0 : 0 < τ := hτ.1
  let δ : ℝ := min (τ / 64) (ε / 16)
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_τ : δ ≤ τ / 64 := min_le_left _ _
  have hδ_ε : δ ≤ ε / 16 := min_le_right _ _
  let r_fin : ℕ := Nat.ceil (4 / ε) + 1
  have hr_half : (1 / 2 : ℝ) ^ r_fin ≤ ε / 4 := by
    have h1 : 4 / ε ≤ (r_fin : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : (r_fin : ℝ) ≤ (2 : ℝ) ^ r_fin := by
      exact_mod_cast (Nat.lt_two_pow_self (n := r_fin)).le
    have h3 : 4 / ε ≤ (2 : ℝ) ^ r_fin := h1.trans h2
    have h4 := inv_anti₀ (by positivity : (0 : ℝ) < 4 / ε) h3
    rw [inv_div, ← inv_pow, ← one_div] at h4
    exact h4
  obtain ⟨D_in, hDin_pos, N₁, hN₁⟩ :=
    exists_N0_isotropic_quad_step hW hmom hτ hδ0 hδ_τ hD
  obtain ⟨N₂, hN₂⟩ := exists_N0_isotropic_iter_prior hW hmom hτ hδ0 hδ_τ r_fin D_in hDin_pos
  obtain ⟨N₃, hN₃⟩ := exists_nat_rpow_neg_bound (C := 32) (α := 3 * τ / 8) (r := 1)
    (by linarith) one_pos
  obtain ⟨N₄, hN₄⟩ := exists_nat_rpow_neg_bound
    (C := 16 * (1 + 2 * τ⁻¹)) (α := ε / 4) (r := 1) (by linarith) one_pos
  refine ⟨max 1 (max N₁ (max N₂ (max N₃ N₄))), fun N hN hN1 z hz v hv ↦ ?_⟩
  have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂_le : N₂ ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN₃_le : N₃ ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hN₄_le : N₄ ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN1 hz
  set M : ℝ := 16 * (N : ℝ) ^ (8 * δ) * localLawControl N z
  have hM_le1 : M ≤ 1 := by
    have hΨ := localLawControl_le_two_rpow hN1 hτ0 hz
    calc M ≤ 16 * (N : ℝ) ^ (8 * δ) * (2 * (N : ℝ) ^ (-(τ / 2))) :=
          mul_le_mul_of_nonneg_left hΨ (by positivity)
      _ = 32 * ((N : ℝ) ^ (8 * δ) * (N : ℝ) ^ (-(τ / 2))) := by ring
      _ = 32 * (N : ℝ) ^ (8 * δ + -(τ / 2)) := by rw [← Real.rpow_add hN_pos]
      _ ≤ 32 * (N : ℝ) ^ (-(3 * τ / 8)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) (by norm_num)
      _ ≤ 1 := hN₃ N hN₃_le hN1
  have hM_ge : (1 + 2 * τ⁻¹)⁻¹ * (N : ℝ)⁻¹ ≤ M := by
    have h1 := localLawControl_ge_inv_sqrt hN1 hτ0 hz
    have hinv : (N : ℝ)⁻¹ ≤ (Real.sqrt N)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hN_pos) (by
        conv_rhs => rw [← Real.sqrt_sq hN_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith))
    have h2 : (1 + 2 * τ⁻¹)⁻¹ * (N : ℝ)⁻¹ ≤ localLawControl N z :=
      (mul_le_mul_of_nonneg_left hinv (by positivity)).trans h1
    have h16 : (1 : ℝ) ≤ 16 * (N : ℝ) ^ (8 * δ) := by
      have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (8 * δ) := Real.one_le_rpow hN1r (by positivity)
      linarith
    exact h2.trans (le_mul_of_one_le_left (localLawControl_nonneg hzim.le) h16)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge
  set B_fin : ℝ := M ^ (1 - (1 / 2 : ℝ) ^ r_fin)
  have hBfin_nn : 0 ≤ B_fin := Real.rpow_nonneg hM_pos.le _
  have hBfin_le1 : B_fin ≤ 1 := by
    have hpow : (1 / 2 : ℝ) ^ r_fin ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact Real.rpow_le_one hM_pos.le hM_le1 (by linarith)
  have hBfin_hi : B_fin ≤ 2 * (N : ℝ) ^ (τ / 8) :=
    hBfin_le1.trans (by linarith [Real.one_le_rpow hN1r (by linarith [hτ.1] : (0 : ℝ) ≤ τ / 8)])
  have hstep := hN₁ N hN₁_le hN1 z hz v hv B_fin hBfin_nn hBfin_hi (hN₂ N hN₂_le hN1 z hz v hv)
  have hgeom := isoControl_geom_step hN1 hzim hδ0 r_fin hM_le1
  have hBnext_le : M ^ (1 - (1 / 2 : ℝ) ^ (r_fin + 1)) ≤ B_fin := by
    refine Real.rpow_le_rpow_of_exponent_ge hM_pos hM_le1 ?_
    have hpow : (1 / 2 : ℝ) ^ (r_fin + 1) ≤ (1 / 2 : ℝ) ^ r_fin :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
    linarith
  have hBfin_le_target : B_fin ≤ (N : ℝ) ^ ε * localLawControl N z := by
    have hM_neg : M ^ (-((1 / 2 : ℝ) ^ r_fin)) ≤ (1 + 2 * τ⁻¹) * (N : ℝ) ^ (ε / 4) := by
      have h1 : M ^ (-((1 / 2 : ℝ) ^ r_fin)) ≤
          ((1 + 2 * τ⁻¹)⁻¹ * (N : ℝ)⁻¹) ^ (-((1 / 2 : ℝ) ^ r_fin)) := by
        rw [Real.rpow_neg hM_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hM_ge (by positivity))
      have h2 : ((1 + 2 * τ⁻¹)⁻¹ * (N : ℝ)⁻¹) ^ (-((1 / 2 : ℝ) ^ r_fin)) =
          (1 + 2 * τ⁻¹) ^ ((1 / 2 : ℝ) ^ r_fin) * (N : ℝ) ^ ((1 / 2 : ℝ) ^ r_fin) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity), Real.inv_rpow hN_pos.le,
          Real.rpow_neg (by positivity), Real.rpow_neg hN_pos.le, inv_inv, inv_inv]
      have h3 : (1 + 2 * τ⁻¹) ^ ((1 / 2 : ℝ) ^ r_fin) ≤ 1 + 2 * τ⁻¹ := by
        conv_rhs => rw [← Real.rpow_one (1 + 2 * τ⁻¹)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [inv_pos.mpr hτ.1])
          (pow_le_one₀ (by norm_num) (by norm_num))
      have h4 : (N : ℝ) ^ ((1 / 2 : ℝ) ^ r_fin) ≤ (N : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le hN1r hr_half
      exact h1.trans (h2.le.trans (mul_le_mul h3 h4 (by positivity) (by positivity)))
    have hsplit : B_fin = M * M ^ (-((1 / 2 : ℝ) ^ r_fin)) := by
      dsimp only [B_fin]
      conv_rhs => arg 1; rw [← Real.rpow_one M]
      rw [← Real.rpow_add hM_pos, sub_eq_add_neg]
    calc B_fin = M * M ^ (-((1 / 2 : ℝ) ^ r_fin)) := hsplit
      _ ≤ M * ((1 + 2 * τ⁻¹) * (N : ℝ) ^ (ε / 4)) :=
          mul_le_mul_of_nonneg_left hM_neg hM_pos.le
      _ = (16 * (1 + 2 * τ⁻¹) * (N : ℝ) ^ (-(ε / 4))) *
            ((N : ℝ) ^ (8 * δ + ε / 4 + ε / 4) * localLawControl N z) := by
          dsimp only [M]
          have hpow : (N : ℝ) ^ (8 * δ) * (N : ℝ) ^ (ε / 4) =
              (N : ℝ) ^ (-(ε / 4)) * (N : ℝ) ^ (8 * δ + ε / 4 + ε / 4) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
          calc 16 * (N : ℝ) ^ (8 * δ) * localLawControl N z *
                ((1 + 2 * τ⁻¹) * (N : ℝ) ^ (ε / 4))
              = 16 * (1 + 2 * τ⁻¹) * ((N : ℝ) ^ (8 * δ) * (N : ℝ) ^ (ε / 4)) *
                  localLawControl N z := by ring
            _ = 16 * (1 + 2 * τ⁻¹) *
                  ((N : ℝ) ^ (-(ε / 4)) * (N : ℝ) ^ (8 * δ + ε / 4 + ε / 4)) *
                  localLawControl N z := by rw [hpow]
            _ = (16 * (1 + 2 * τ⁻¹) * (N : ℝ) ^ (-(ε / 4))) *
                  ((N : ℝ) ^ (8 * δ + ε / 4 + ε / 4) * localLawControl N z) := by ring
      _ ≤ 1 * ((N : ℝ) ^ ε * localLawControl N z) :=
          mul_le_mul (hN₄ N hN₄_le hN1)
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith))
              (localLawControl_nonneg hzim.le))
            (mul_nonneg (by positivity) (localLawControl_nonneg hzim.le)) zero_le_one
      _ = (N : ℝ) ^ ε * localLawControl N z := one_mul _
  refine (measureReal_mono fun ω hω ↦ ?_).trans hstep
  rw [Set.mem_ofPred_eq] at hω ⊢
  linarith

end PhaseTwo

/-! ### Section 5: Clause 1 — Isotropic local semicircle law via polarization -/

section IsotropicClauseOne

/-- **Clause 1 (Isotropic local semicircle law)**:
`⟪v, ((H_N - zI)⁻¹ - m_sc(z)I) w⟫ ≺ localLawControl N z` uniformly over
`z ∈ localLawDomain N τ τ⁻¹ τ⁻¹` and unit vectors `v, w`. -/
theorem isAsymptoticallyDominated_isotropic_local_law
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsAsymptoticallyDominated P
      (fun N ↦ {p : ℂ × EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) |
        p.1 ∈ localLawDomain N τ τ⁻¹ τ⁻¹ ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1})
      (fun N p ω ↦ ⟪p.2.1, Matrix.toEuclideanLin
        ((H N ω - p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ -
          resolventTransform (semicircleReal 0 1) p.1 • (1 : Matrix (Fin N) (Fin N) ℂ))
        p.2.2⟫_ℂ)
      (fun N p _ ↦ localLawControl N p.1) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  obtain ⟨N₁, hN₁⟩ :=
    exists_N0_isotropic_diag_quad_bound hW hmom hτ (ε := ε / 2) (D := D + 1)
      (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_neg_bound (C := 4) (α := ε / 2) (r := 1)
    (by positivity) one_pos
  refine ⟨max 4 (max N₁ N₂), fun N hN p hp ↦ ?_⟩
  rcases p with ⟨z, u, w⟩
  rcases hp with ⟨hz, hu, hw⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂_le : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN1 hz
  let x₁ : EuclideanSpace ℂ (Fin N) := u + w
  let x₂ : EuclideanSpace ℂ (Fin N) := u - w
  let x₃ : EuclideanSpace ℂ (Fin N) := u + Complex.I • w
  let x₄ : EuclideanSpace ℂ (Fin N) := u - Complex.I • w
  have hx_le (x : EuclideanSpace ℂ (Fin N)) (h : ‖x‖ ≤ 2) : ‖x‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg x]
  have hx₁ : ‖x₁‖ ^ 2 ≤ 4 := hx_le x₁ ((norm_add_le u w).trans (by rw [hu, hw]; norm_num))
  have hx₂ : ‖x₂‖ ^ 2 ≤ 4 := hx_le x₂ ((norm_sub_le u w).trans (by rw [hu, hw]; norm_num))
  have hx₃ : ‖x₃‖ ^ 2 ≤ 4 := hx_le x₃ ((norm_add_le u _).trans
    (by rw [norm_smul, Complex.norm_I, one_mul, hu, hw]; norm_num))
  have hx₄ : ‖x₄‖ ^ 2 ≤ 4 := hx_le x₄ ((norm_sub_le u _).trans
    (by rw [norm_smul, Complex.norm_I, one_mul, hu, hw]; norm_num))
  let v₁ := unitOf hN1 x₁
  let v₂ := unitOf hN1 x₂
  let v₃ := unitOf hN1 x₃
  let v₄ := unitOf hN1 x₄
  have hv_sum (x : EuclideanSpace ℂ (Fin N)) : ∑ c : Fin N, ‖unitOf hN1 x c‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, norm_unitOf, one_pow]
  let E (v : EuclideanSpace ℂ (Fin N)) : Set (Ω N) :=
    {ω | (N : ℝ) ^ (ε / 2) * localLawControl N z <
      ‖isoQuadMinor (H N ω) ∅ z (fun i ↦ v i) - resolventTransform (semicircleReal 0 1) z‖}
  have h4le : (4 : ℝ) * (N : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ ε := by
    have h1 := hN₂ N hN₂_le hN1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le ε)
    rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos] at h2
    have hexp : -(ε / 2) + ε = ε / 2 := by ring
    rwa [hexp] at h2
  have hsub : {ω | (N : ℝ) ^ ε * localLawControl N z <
      ‖⟪u, Matrix.toEuclideanLin
          ((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ -
            resolventTransform (semicircleReal 0 1) z • (1 : Matrix (Fin N) (Fin N) ℂ)) w⟫_ℂ‖} ⊆
      E v₁ ∪ (E v₂ ∪ (E v₃ ∪ E v₄)) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    have hle_of (v : EuclideanSpace ℂ (Fin N)) (hv : ω ∉ E v) :
        ‖isoQuadMinor (H N ω) ∅ z (fun i ↦ v i) - resolventTransform (semicircleReal 0 1) z‖ ≤
          (N : ℝ) ^ (ε / 2) * localLawControl N z := by
      by_contra hgt; push Not at hgt; exact hv hgt
    let T := Matrix.toEuclideanLin
      ((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ -
        resolventTransform (semicircleReal 0 1) z • (1 : Matrix (Fin N) (Fin N) ℂ))
    have hquad_le (x : EuclideanSpace ℂ (Fin N)) (hx : ‖x‖ ^ 2 ≤ 4)
        (hnotE : ω ∉ E (unitOf hN1 x)) :
        ‖⟪x, T x⟫_ℂ‖ ≤ 4 * ((N : ℝ) ^ (ε / 2) * localLawControl N z) := by
      rw [inner_eq_norm_sq_mul_unitOf hN1 T x, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
      have hTunit : ⟪unitOf hN1 x, T (unitOf hN1 x)⟫_ℂ =
          isoQuadMinor (H N ω) ∅ z (fun i ↦ unitOf hN1 x i) -
            resolventTransform (semicircleReal 0 1) z := by
        have heq := inner_toEuclideanLin_sub_smul_eq ((hW N hN1).isHermitian ω) hzim.ne'
          (resolventTransform (semicircleReal 0 1) z) (unitOf hN1 x)
        rw [norm_unitOf, one_pow, Complex.ofReal_one, mul_one] at heq
        exact heq
      rw [hTunit]
      exact mul_le_mul hx (hle_of _ hnotE) (norm_nonneg _) (by norm_num)
    have hpol := polarization_inner T u w
    have h4norm : 4 * ‖⟪u, T w⟫_ℂ‖ ≤ 16 * ((N : ℝ) ^ (ε / 2) * localLawControl N z) := by
      have hlhs : 4 * ‖⟪u, T w⟫_ℂ‖ = ‖4 * ⟪u, T w⟫_ℂ‖ := by
        rw [norm_mul, Complex.norm_ofNat]
      rw [hlhs, hpol]
      have hq1 := hquad_le x₁ hx₁ h1
      have hq2 := hquad_le x₂ hx₂ h2
      have hq3 := hquad_le x₃ hx₃ h3
      have hq4 := hquad_le x₄ hx₄ h4
      have htri1 : ‖⟪x₁, T x₁⟫_ℂ - ⟪x₂, T x₂⟫_ℂ - Complex.I * ⟪x₃, T x₃⟫_ℂ +
          Complex.I * ⟪x₄, T x₄⟫_ℂ‖ ≤
          ‖⟪x₁, T x₁⟫_ℂ‖ + ‖⟪x₂, T x₂⟫_ℂ‖ + ‖⟪x₃, T x₃⟫_ℂ‖ + ‖⟪x₄, T x₄⟫_ℂ‖ := by
        calc _ ≤ ‖⟪x₁, T x₁⟫_ℂ - ⟪x₂, T x₂⟫_ℂ - Complex.I * ⟪x₃, T x₃⟫_ℂ‖ +
              ‖Complex.I * ⟪x₄, T x₄⟫_ℂ‖ := norm_add_le _ _
          _ ≤ (‖⟪x₁, T x₁⟫_ℂ - ⟪x₂, T x₂⟫_ℂ‖ + ‖Complex.I * ⟪x₃, T x₃⟫_ℂ‖) +
              ‖Complex.I * ⟪x₄, T x₄⟫_ℂ‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ((‖⟪x₁, T x₁⟫_ℂ‖ + ‖⟪x₂, T x₂⟫_ℂ‖) + ‖Complex.I * ⟪x₃, T x₃⟫_ℂ‖) +
              ‖Complex.I * ⟪x₄, T x₄⟫_ℂ‖ :=
              add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
          _ = ‖⟪x₁, T x₁⟫_ℂ‖ + ‖⟪x₂, T x₂⟫_ℂ‖ + ‖⟪x₃, T x₃⟫_ℂ‖ + ‖⟪x₄, T x₄⟫_ℂ‖ := by
              rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]
      linarith
    have hfinal : ‖⟪u, T w⟫_ℂ‖ ≤ (N : ℝ) ^ ε * localLawControl N z := by
      have h1' : ‖⟪u, T w⟫_ℂ‖ ≤ 4 * (N : ℝ) ^ (ε / 2) * localLawControl N z := by linarith
      exact h1'.trans (mul_le_mul_of_nonneg_right h4le (localLawControl_nonneg hzim.le))
    exact not_lt_of_ge hfinal hω
  have hEv (x : EuclideanSpace ℂ (Fin N)) : (P N).real (E (unitOf hN1 x)) ≤ (N : ℝ) ^ (-(D + 1)) :=
    hN₁ N hN₁_le hN1 z hz (fun i ↦ unitOf hN1 x i) (hv_sum x)
  have h4inv : 4 * (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
    rw [show -(D + 1) = -1 + -D by ring, Real.rpow_add hN_pos, ← mul_assoc]
    have h4N : 4 * (N : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg_one, mul_inv_le_iff₀ hN_pos, one_mul]
      exact_mod_cast hN4
    exact (mul_le_mul_of_nonneg_right h4N (by positivity)).trans (by rw [one_mul])
  calc (P N).real _ ≤ (P N).real (E v₁ ∪ (E v₂ ∪ (E v₃ ∪ E v₄))) := measureReal_mono hsub
    _ ≤ (P N).real (E v₁) + (P N).real (E v₂ ∪ (E v₃ ∪ E v₄)) := measureReal_union_le _ _
    _ ≤ (P N).real (E v₁) + ((P N).real (E v₂) + (P N).real (E v₃ ∪ E v₄)) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ (P N).real (E v₁) + ((P N).real (E v₂) + ((P N).real (E v₃) + (P N).real (E v₄))) :=
        add_le_add le_rfl (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ 4 * (N : ℝ) ^ (-(D + 1)) := by linarith [hEv x₁, hEv x₂, hEv x₃, hEv x₄]
    _ ≤ (N : ℝ) ^ (-D) := h4inv

end IsotropicClauseOne

/-! ### Section 6: Clause 4 — Isotropic complete eigenvector delocalization -/

section IsotropicClauseFour

/-- **Clause 4 (Isotropic complete eigenvector delocalization)**:
`‖⟪v, u_{N,k}⟫‖² ≺ N⁻¹` uniformly over ranks `k : Fin N` and unit vectors `v`, for every a.s.
orthonormal eigenbasis `u` of `H_N`. -/
theorem isAsymptoticallyDominated_isotropic_delocalization
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    (u : ∀ N, Ω N → Fin N → EuclideanSpace ℂ (Fin N))
    (hu : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂(P N),
      Orthonormal ℂ (u N ω) ∧
        ∀ k : Fin N, ∃ lam : ℝ, Matrix.toEuclideanLin (H N ω) (u N ω k) = (lam : ℂ) • u N ω k) :
    IsAsymptoticallyDominated P
      (fun N ↦ {kv : Fin N × EuclideanSpace ℂ (Fin N) | ‖kv.2‖ = 1})
      (fun N kv ω ↦ ‖⟪kv.2, u N ω kv.1⟫_ℂ‖ ^ 2)
      (fun N _ _ ↦ (N : ℝ)⁻¹) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  let τ : ℝ := min (ε / 2) (1 / 4)
  have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ_le_ε : τ ≤ ε / 2 := min_le_left _ _
  have hτ_le_4 : τ ≤ 1 / 4 := min_le_right _ _
  have hτ_mem : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ0, by linarith⟩
  have hτinv_ge4 : (4 : ℝ) ≤ τ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hτ0]; norm_num; exact hτ_le_4
  obtain ⟨N₁, hN₁⟩ :=
    exists_N0_spectral_edge_bound hW hmom (ε := 1 / 4) (D := D + 1) (by norm_num) (by positivity)
  obtain ⟨N₂, hN₂⟩ :=
    exists_N0_isotropic_diag_quad_bound hW hmom hτ_mem (ε := τ / 4) (D := D + 2)
      (by positivity) (by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_nat_rpow_neg_bound (C := 4) (α := ε / 2) (r := 1)
    (by positivity) one_pos
  obtain ⟨N₄, hN₄⟩ := exists_nat_rpow_neg_bound (C := 2) (α := τ / 4) (r := 1)
    (by positivity) one_pos
  refine ⟨max 16 (max N₁ (max N₂ (max N₃ N₄))), fun N hN kv hkv ↦ ?_⟩
  rcases kv with ⟨k, v⟩
  have hv : ‖v‖ = 1 := hkv
  have hv_sum : ∑ c : Fin N, ‖v c‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂_le : N₂ ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN₃_le : N₃ ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hN₄_le : N₄ ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  let η : ℝ := (N : ℝ) ^ (-(1 : ℝ) + τ)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  have hη_le1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith)
  have hinv_le_η : (N : ℝ)⁻¹ ≤ η := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  let E_g (m : Fin (6 * N + 1)) : ℝ := -3 + (m : ℝ) / (N : ℝ)
  let z_g (m : Fin (6 * N + 1)) : ℂ := (E_g m : ℂ) + (η : ℂ) * Complex.I
  have hzg_dom (m : Fin (6 * N + 1)) : z_g m ∈ localLawDomain N τ τ⁻¹ τ⁻¹ := by
    rw [mem_localLawDomain_iff]
    have hm_le : (m : ℝ) ≤ 6 * (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    have hdiv_le : (m : ℝ) / (N : ℝ) ≤ 6 := (div_le_iff₀ hN_pos).mpr (by linarith)
    have hdiv_nn : 0 ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hre : |(z_g m).re| ≤ τ⁻¹ := by
      simp only [z_g, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rw [abs_le]
      dsimp only [E_g]
      constructor <;> linarith
    have him : (z_g m).im = η := by simp [z_g]
    rw [him]
    exact ⟨hre, le_rfl, hη_le1.trans (by linarith)⟩
  let S_eig : Set (Ω N) := {ω | ¬ (Orthonormal ℂ (u N ω) ∧
    ∀ j : Fin N, ∃ lam : ℝ, Matrix.toEuclideanLin (H N ω) (u N ω j) = (lam : ℂ) • u N ω j)}
  let S_edge : Set (Ω N) := {ω | ∃ r : Fin (Fintype.card (Fin N)),
    2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 4) < |((hW N hN1).isHermitian ω).eigenvalues₀ r|}
  let S_iso (m : Fin (6 * N + 1)) : Set (Ω N) :=
    {ω | (N : ℝ) ^ (τ / 4) * localLawControl N (z_g m) <
      ‖isoQuadMinor (H N ω) ∅ (z_g m) (fun i ↦ v i) -
        resolventTransform (semicircleReal 0 1) (z_g m)‖}
  have hsub : {ω | (N : ℝ) ^ ε * (N : ℝ)⁻¹ < ‖‖⟪v, u N ω k⟫_ℂ‖ ^ 2‖} ⊆
      S_eig ∪ (S_edge ∪ ⋃ m ∈ (Finset.univ : Finset (Fin (6 * N + 1))), S_iso m) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists] at hnot
    rcases hnot with ⟨heig_good, hedge_good, hiso_good⟩
    have heig_mem : Orthonormal ℂ (u N ω) ∧
        ∀ j : Fin N, ∃ lam : ℝ, Matrix.toEuclideanLin (H N ω) (u N ω j) = (lam : ℂ) • u N ω j :=
      by_contra fun h ↦ heig_good h
    let lam : Fin N → ℝ := fun j ↦ (heig_mem.2 j).choose
    have hlam_eig (j : Fin N) :
        Matrix.toEuclideanLin (H N ω) (u N ω j) = (lam j : ℂ) • u N ω j :=
      (heig_mem.2 j).choose_spec
    have hedge_le (r : Fin (Fintype.card (Fin N))) :
        |((hW N hN1).isHermitian ω).eigenvalues₀ r| ≤ 3 := by
      have h1 : |((hW N hN1).isHermitian ω).eigenvalues₀ r| ≤
          2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 4) := by
        by_contra hgt; push Not at hgt; exact hedge_good ⟨r, hgt⟩
      have h2 : (N : ℝ) ^ (-(2 : ℝ) / 3 + (1 : ℝ) / 4) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1r (by norm_num)
      linarith
    have hlamk_le3 : |lam k| ≤ 3 :=
      abs_eigenvalue_le_of_eigenvalues₀_le ((hW N hN1).isHermitian ω)
        (heig_mem.1.1 k) (hlam_eig k) hedge_le
    have hlamk_lo : -3 ≤ lam k := (abs_le.mp hlamk_le3).1
    have hlamk_hi : lam k ≤ 3 := (abs_le.mp hlamk_le3).2
    let m_nat : ℕ := min (6 * N) (Nat.floor ((lam k + 3) * (N : ℝ)))
    let m : Fin (6 * N + 1) := ⟨m_nat, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    have hnear : |lam k - (z_g m).re| ≤ (z_g m).im := by
      have hre_m : (z_g m).re = E_g m := by simp [z_g]
      have him_m : (z_g m).im = η := by simp [z_g]
      rw [hre_m, him_m]
      have hdist : |lam k - E_g m| ≤ (N : ℝ)⁻¹ := by
        have hscaled_nn : 0 ≤ (lam k + 3) * (N : ℝ) := mul_nonneg (by linarith) hN_pos.le
        have hscaled_le : (lam k + 3) * (N : ℝ) ≤ ((6 * N : ℕ) : ℝ) := by
          push_cast; nlinarith
        by_cases hfl : Nat.floor ((lam k + 3) * (N : ℝ)) ≤ 6 * N
        · have hm_eq : (m : ℝ) = (Nat.floor ((lam k + 3) * (N : ℝ)) : ℝ) := by
            rw [show (m : ℕ) = m_nat from rfl]
            dsimp only [m_nat]
            rw [Nat.min_eq_right hfl]
          have hlo := Nat.floor_le hscaled_nn
          have hhi := Nat.lt_floor_add_one ((lam k + 3) * (N : ℝ))
          have hdiff_nn : 0 ≤ lam k - E_g m := by
            dsimp only [E_g]; rw [hm_eq]; rw [sub_nonneg]
            have h1 : (Nat.floor ((lam k + 3) * (N : ℝ)) : ℝ) / (N : ℝ) ≤ lam k + 3 :=
              (div_le_iff₀ hN_pos).mpr hlo
            linarith
          have hdiff_le : lam k - E_g m ≤ (N : ℝ)⁻¹ := by
            dsimp only [E_g]; rw [hm_eq]
            have h1 : lam k + 3 ≤ ((Nat.floor ((lam k + 3) * (N : ℝ)) : ℝ) + 1) / (N : ℝ) :=
              (le_div_iff₀ hN_pos).mpr hhi.le
            rw [add_div, one_div] at h1
            linarith
          rw [abs_of_nonneg hdiff_nn]; exact hdiff_le
        · have h6le : 6 * N ≤ Nat.floor ((lam k + 3) * (N : ℝ)) := by omega
          have h6eq : ((6 * N : ℕ) : ℝ) ≤ (lam k + 3) * (N : ℝ) :=
            (Nat.le_floor_iff hscaled_nn).mp h6le
          have hlam3 : lam k = 3 := by
            have : (lam k + 3) * (N : ℝ) = 6 * (N : ℝ) := by push_cast at h6eq hscaled_le; linarith
            nlinarith
          have hm_eq : (m : ℝ) = 6 * (N : ℝ) := by
            rw [show (m : ℕ) = m_nat from rfl]
            dsimp only [m_nat]
            rw [Nat.min_eq_left h6le]; push_cast; ring
          have hEg : E_g m = 3 := by
            dsimp only [E_g]; rw [hm_eq, mul_div_cancel_right₀ _ hN_pos.ne']; ring
          rw [hlam3, hEg, sub_self, abs_zero]
          exact inv_nonneg.mpr hN_pos.le
      exact hdist.trans hinv_le_η
    have hdeloc := norm_inner_sq_le_two_mul_im_quad ((hW N hN1).isHermitian ω) heig_mem.1
      hlam_eig (by simp [z_g, hη_pos]) v k hnear
    have hiso_le : ‖isoQuadMinor (H N ω) ∅ (z_g m) (fun i ↦ v i) -
        resolventTransform (semicircleReal 0 1) (z_g m)‖ ≤
        (N : ℝ) ^ (τ / 4) * localLawControl N (z_g m) := by
      by_contra hgt; push Not at hgt; exact hiso_good m trivial hgt
    have hctrl_le1 : (N : ℝ) ^ (τ / 4) * localLawControl N (z_g m) ≤ 1 := by
      have hΨ := localLawControl_le_two_rpow hN1 hτ0 (hzg_dom m)
      calc (N : ℝ) ^ (τ / 4) * localLawControl N (z_g m)
          ≤ (N : ℝ) ^ (τ / 4) * (2 * (N : ℝ) ^ (-(τ / 2))) :=
            mul_le_mul_of_nonneg_left hΨ (by positivity)
        _ = 2 * ((N : ℝ) ^ (τ / 4) * (N : ℝ) ^ (-(τ / 2))) := by ring
        _ = 2 * (N : ℝ) ^ (-(τ / 4)) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
        _ ≤ 1 := hN₄ N hN₄_le hN1
    have hQ_im_le2 : (isoQuadMinor (H N ω) ∅ (z_g m) (fun i ↦ v i)).im ≤ 2 := by
      have hm_im : (resolventTransform (semicircleReal 0 1) (z_g m)).im ≤ 1 :=
        im_resolventTransform_semicircleReal_zero_one_le_one (by simp [z_g, hη_pos])
      have hdiff_im : (isoQuadMinor (H N ω) ∅ (z_g m) (fun i ↦ v i)).im -
          (resolventTransform (semicircleReal 0 1) (z_g m)).im ≤ 1 := by
        rw [← Complex.sub_im]
        exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hiso_le.trans hctrl_le1)
      linarith
    have hbound : ‖⟪v, u N ω k⟫_ℂ‖ ^ 2 ≤ (N : ℝ) ^ ε * (N : ℝ)⁻¹ := by
      have hzm_im : (z_g m).im = η := by simp [z_g]
      rw [hzm_im] at hdeloc
      have h4η : 4 * η ≤ (N : ℝ) ^ ε * (N : ℝ)⁻¹ := by
        have h1 : 4 * (N : ℝ) ^ (-(ε / 2)) ≤ 1 := hN₃ N hN₃_le hN1
        have h2 : (N : ℝ) ^ τ ≤ (N : ℝ) ^ (ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le hN1r hτ_le_ε
        calc 4 * η = 4 * ((N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ τ) := by
              dsimp only [η]; rw [← Real.rpow_add hN_pos]
          _ ≤ 4 * ((N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ (ε / 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
          _ = (4 * (N : ℝ) ^ (-(ε / 2))) * ((N : ℝ) ^ ε * (N : ℝ)⁻¹) := by
              rw [Real.rpow_neg_one]
              have hpow : (N : ℝ) ^ (-(ε / 2)) * (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) := by
                rw [← Real.rpow_add hN_pos]; congr 1; ring
              calc 4 * ((N : ℝ)⁻¹ * (N : ℝ) ^ (ε / 2))
                  = 4 * ((N : ℝ)⁻¹ * ((N : ℝ) ^ (-(ε / 2)) * (N : ℝ) ^ ε)) := by rw [hpow]
                _ = (4 * (N : ℝ) ^ (-(ε / 2))) * ((N : ℝ) ^ ε * (N : ℝ)⁻¹) := by ring
          _ ≤ 1 * ((N : ℝ) ^ ε * (N : ℝ)⁻¹) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (N : ℝ) ^ ε * (N : ℝ)⁻¹ := one_mul _
      calc ‖⟪v, u N ω k⟫_ℂ‖ ^ 2
          ≤ 2 * η * (isoQuadMinor (H N ω) ∅ (z_g m) (fun i ↦ v i)).im := hdeloc
        _ ≤ 2 * η * 2 := mul_le_mul_of_nonneg_left hQ_im_le2 (by positivity)
        _ = 4 * η := by ring
        _ ≤ (N : ℝ) ^ ε * (N : ℝ)⁻¹ := h4η
    rw [Set.mem_ofPred_eq, Real.norm_of_nonneg (sq_nonneg _)] at hω
    linarith
  have hSeig_zero : (P N).real S_eig = 0 := by
    have h0 : P N S_eig = 0 := (ae_iff).mp (hu N hN1)
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hSedge_le : (P N).real S_edge ≤ (N : ℝ) ^ (-(D + 1)) := hN₁ N hN₁_le hN1
  have hSiso_le : (P N).real (⋃ m ∈ (Finset.univ : Finset (Fin (6 * N + 1))), S_iso m) ≤
      (6 * (N : ℝ) + 1) * (N : ℝ) ^ (-(D + 2)) := by
    refine (iso_measureReal_biUnion_le _ _).trans ?_
    calc ∑ m ∈ (Finset.univ : Finset (Fin (6 * N + 1))), (P N).real (S_iso m)
        ≤ ∑ _m ∈ (Finset.univ : Finset (Fin (6 * N + 1))), (N : ℝ) ^ (-(D + 2)) :=
          Finset.sum_le_sum fun m _ ↦ hN₂ N hN₂_le hN1 (z_g m) (hzg_dom m) (fun i ↦ v i) hv_sum
      _ = (6 * (N : ℝ) + 1) * (N : ℝ) ^ (-(D + 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hcomb : (N : ℝ) ^ (-(D + 1)) + (6 * (N : ℝ) + 1) * (N : ℝ) ^ (-(D + 2)) ≤
      (N : ℝ) ^ (-D) := by
    have h1 : (N : ℝ) ^ (-(D + 1)) = (N : ℝ)⁻¹ * (N : ℝ) ^ (-D) := by
      rw [show -(D + 1) = -1 + -D by ring, Real.rpow_add hN_pos, Real.rpow_neg_one]
    have h2 : (N : ℝ) ^ (-(D + 2)) = ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (-D) := by
      rw [show -(D + 2) = -(2 : ℝ) + -D by ring, Real.rpow_add hN_pos,
        Real.rpow_neg hN_pos.le, Real.rpow_two]
    rw [h1, h2, ← mul_assoc, ← add_mul]
    have hcoef : (N : ℝ)⁻¹ + (6 * (N : ℝ) + 1) * ((N : ℝ) ^ 2)⁻¹ ≤ 1 := by
      have hN16r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      have hsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      have heq : (N : ℝ)⁻¹ + (6 * (N : ℝ) + 1) * ((N : ℝ) ^ 2)⁻¹ =
          (7 * (N : ℝ) + 1) / (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']; ring
      rw [heq, div_le_one hsq_pos]
      nlinarith
    exact (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans (by rw [one_mul])
  calc (P N).real _
      ≤ (P N).real (S_eig ∪ (S_edge ∪ ⋃ m ∈ (Finset.univ : Finset (Fin (6 * N + 1))), S_iso m)) :=
        measureReal_mono hsub
    _ ≤ (P N).real S_eig +
          (P N).real (S_edge ∪ ⋃ m ∈ (Finset.univ : Finset (Fin (6 * N + 1))), S_iso m) :=
        measureReal_union_le _ _
    _ ≤ (P N).real S_eig + ((P N).real S_edge +
          (P N).real (⋃ m ∈ (Finset.univ : Finset (Fin (6 * N + 1))), S_iso m)) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ 0 + ((N : ℝ) ^ (-(D + 1)) + (6 * (N : ℝ) + 1) * (N : ℝ) ^ (-(D + 2))) := by
        rw [hSeig_zero]; exact add_le_add le_rfl (add_le_add hSedge_le hSiso_le)
    _ ≤ (N : ℝ) ^ (-D) := by linarith

end IsotropicClauseFour

end ProbabilityTheory
