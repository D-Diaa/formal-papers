module

public import PaperLib.Optimization.FirstOrder.PhaseSynchronization

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral Perturbation and Canonical Principal Eigenvector Selector for Phase Synchronization

Deterministic spectral perturbation theory and measurable canonical principal eigenvector selection
for rank-one spiked Hermitian matrices $C = z_s z_s^* + W$, where $z_s$ lies on the complex unit
torus `Optimization.complexUnitTorus n` and $W$ is Hermitian noise:

1. **Rayleigh-quotient characterization and spiked spectral gap**:
   Every unit maximizer of $w \mapsto \mathrm{Re}(w^* C w)$ is an eigenvector of $C$ with eigenvalue
   $\lambda_1 = \mathrm{Re}(z^* C z)$
   (`PaperLib.Optimization.mulVec_eq_rayleigh_smul_of_isMax_rayleigh`).
   When $\|W\|_{\mathrm{op}} < n / 4$, the top eigenvalue satisfies $\lambda_1 \ge n - \|W\|$, the
   orthogonal complement has Rayleigh quotient $\le \|W\|$, the principal unit eigenvector is unique
   up to a global unit phase, and $|\langle z_s, z \rangle|^2 \ge n / 2$
   (`PaperLib.Optimization.spiked_principalEigenvector_properties`).
2. **Measurable canonical principal eigenvector selector**:
   `PaperLib.Optimization.canonicalPrincipalEigenvector` selects the unique unit principal
   eigenvector aligned positively with $z_s$ on the good noise set
   $\{W \mid W^* = W \wedge \|W\| < n / 4\}$ and falls back to $n^{-1/2} z_s$ outside; continuity on
   the good set via compactness of the unit sphere yields Borel measurability
   (`PaperLib.Optimization.measurable_canonicalPrincipalEigenvector`).
3. **Davis–Kahan $\ell_2$, entrywise, and leave-one-out perturbation bounds**:
   $\ell_2$ alignment bound $\|u - n^{-1/2} z_s\| \le 2\sqrt{2}\,\|W\| / n$
   (`PaperLib.Optimization.norm_canonicalPrincipalEigenvector_sub_unit_le`) and combined entrywise
   modulus, torus-projected $\ell_2$, and leave-one-out proximity bounds
   (`PaperLib.Optimization.principalEigenvector_entrywise_and_loo_bounds`).

## Main definitions

- `PaperLib.Optimization.canonicalPrincipalEigenvector`

## Main results

- `PaperLib.Optimization.mulVec_eq_rayleigh_smul_of_isMax_rayleigh`
- `PaperLib.Optimization.spiked_principalEigenvector_properties`
- `PaperLib.Optimization.canonicalPrincipalEigenvector_spec`
- `PaperLib.Optimization.norm_canonicalPrincipalEigenvector_le_one`
- `PaperLib.Optimization.canonicalPrincipalEigenvector_phase_eq`
- `PaperLib.Optimization.measurable_canonicalPrincipalEigenvector`
- `PaperLib.Optimization.norm_canonicalPrincipalEigenvector_sub_unit_le`
- `PaperLib.Optimization.principalEigenvector_entrywise_and_loo_bounds`

## References

- Yiqiao Zhong and Nicolas Boumal, *Near-optimal bounds for phase synchronization*, SIAM Journal on
  Optimization, 28(2):989–1016, 2018.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Metric Optimization Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace PaperLib.Optimization

/-! ### 1. Private linear-algebra and Rayleigh-quotient helpers -/

private lemma inner_eq_star_dotProduct {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪x, y⟫_ℂ = star x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, Complex.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma isHermitian_vecMulVec_self {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    (Matrix.vecMulVec z.ofLp (star z.ofLp)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_self_mulVec {n : ℕ} (z_s y : EuclideanSpace ℂ (Fin n)) :
    Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ y.ofLp = ⟪z_s, y⟫_ℂ • z_s.ofLp := by
  ext k
  simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma real_smul_eq_complex_smul {n : ℕ} (r : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    r • x = (r : ℂ) • x := by
  ext i; simp [Complex.real_smul]

private lemma quadForm_spiked_re {n : ℕ} (z_s : EuclideanSpace ℂ (Fin n))
    (W : Matrix (Fin n) (Fin n) ℂ) (y : EuclideanSpace ℂ (Fin n)) :
    (star y.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ y.ofLp)).re =
      ‖⟪z_s, y⟫_ℂ‖ ^ 2 + (star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re := by
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, vecMulVec_self_mulVec]
  congr 1
  have h1 : star y.ofLp ⬝ᵥ (⟪z_s, y⟫_ℂ • z_s.ofLp) = ⟪z_s, y⟫_ℂ * ⟪y, z_s⟫_ℂ := by
    rw [dotProduct_smul, smul_eq_mul, ← inner_eq_star_dotProduct]
  rw [h1, ← inner_conj_symm y z_s, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma abs_re_quadForm_le_opNorm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (y : EuclideanSpace ℂ (Fin n)) :
    |(star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)).re| ≤ ‖W‖ * ‖y‖ ^ 2 := by
  have hinner : star y.ofLp ⬝ᵥ (W *ᵥ y.ofLp) = ⟪y, WithLp.toLp 2 (W *ᵥ y.ofLp)⟫_ℂ :=
    (inner_eq_star_dotProduct y (WithLp.toLp 2 (W *ᵥ y.ofLp))).symm
  rw [hinner]
  calc |(⟪y, WithLp.toLp 2 (W *ᵥ y.ofLp)⟫_ℂ).re|
        ≤ ‖⟪y, WithLp.toLp 2 (W *ᵥ y.ofLp)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖y‖ * ‖WithLp.toLp 2 (W *ᵥ y.ofLp)‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖W‖ * ‖y‖) := mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec y) (norm_nonneg y)
    _ = ‖W‖ * ‖y‖ ^ 2 := by ring

private lemma norm_unitScaled_torus {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n) :
    ‖((Real.sqrt n)⁻¹ : ℝ) • z_s‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsqrt_pos.le),
    norm_eq_sqrt_of_mem_unitTorus hz_s, inv_mul_cancel₀ hsqrt_pos.ne']

private lemma hermitian_inner_mulVec {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.IsHermitian)
    (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪WithLp.toLp 2 (C *ᵥ x.ofLp), y⟫_ℂ = ⟪x, WithLp.toLp 2 (C *ᵥ y.ofLp)⟫_ℂ := by
  rw [inner_eq_star_dotProduct, inner_eq_star_dotProduct]
  change star (C *ᵥ x.ofLp) ⬝ᵥ y.ofLp = star x.ofLp ⬝ᵥ (C *ᵥ y.ofLp)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hC.eq]

private lemma quadForm_add_of_eigenvector_orth {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.IsHermitian) {z y : EuclideanSpace ℂ (Fin n)} {lam : ℝ}
    (heig : C *ᵥ z.ofLp = (lam : ℂ) • z.ofLp) (hz_norm : ‖z‖ = 1) (horth : ⟪z, y⟫_ℂ = 0)
    (a b : ℂ) :
    (star (a • z + b • y).ofLp ⬝ᵥ (C *ᵥ (a • z + b • y).ofLp)).re =
      ‖a‖ ^ 2 * lam + ‖b‖ ^ 2 * (star y.ofLp ⬝ᵥ (C *ᵥ y.ofLp)).re := by
  have hCz_y : ⟪z, WithLp.toLp 2 (C *ᵥ y.ofLp)⟫_ℂ = 0 := by
    rw [← hermitian_inner_mulVec hC z y]
    have hto : WithLp.toLp 2 (C *ᵥ z.ofLp) = (lam : ℂ) • z := by
      ext i; simp [heig]
    rw [hto, inner_smul_left, horth, mul_zero]
  have hCy_z : ⟪y, WithLp.toLp 2 (C *ᵥ z.ofLp)⟫_ℂ = 0 := by
    have hto : WithLp.toLp 2 (C *ᵥ z.ofLp) = (lam : ℂ) • z := by
      ext i; simp [heig]
    have hyz : ⟪y, z⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    rw [hto, inner_smul_right, hyz, mul_zero]
  have hCz_z : ⟪z, WithLp.toLp 2 (C *ᵥ z.ofLp)⟫_ℂ = (lam : ℂ) := by
    have hto : WithLp.toLp 2 (C *ᵥ z.ofLp) = (lam : ℂ) • z := by
      ext i; simp [heig]
    rw [hto, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [hz_norm]
  have hlin : WithLp.toLp 2 (C *ᵥ (a • z + b • y).ofLp) =
      a • WithLp.toLp 2 (C *ᵥ z.ofLp) + b • WithLp.toLp 2 (C *ᵥ y.ofLp) := by
    ext i; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [← inner_eq_star_dotProduct (a • z + b • y) (WithLp.toLp 2 (C *ᵥ (a • z + b • y).ofLp)),
    hlin, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, hCz_z, hCz_y, hCy_z]
  simp only [mul_zero, zero_add, add_zero, Complex.add_re]
  have ha : ((starRingEnd ℂ) a * (a * (lam : ℂ))).re = ‖a‖ ^ 2 * lam := by
    rw [show (starRingEnd ℂ) a * (a * (lam : ℂ)) = ((starRingEnd ℂ) a * a) * (lam : ℂ) by ring,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hb : ((starRingEnd ℂ) b * (b * ⟪y, WithLp.toLp 2 (C *ᵥ y.ofLp)⟫_ℂ)).re =
      ‖b‖ ^ 2 * (star y.ofLp ⬝ᵥ (C *ᵥ y.ofLp)).re := by
    rw [show (starRingEnd ℂ) b * (b * ⟪y, WithLp.toLp 2 (C *ᵥ y.ofLp)⟫_ℂ) =
        ((starRingEnd ℂ) b * b) * ⟪y, WithLp.toLp 2 (C *ᵥ y.ofLp)⟫_ℂ by ring,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul, inner_eq_star_dotProduct]
  rw [ha, hb]

private lemma exists_unit_phase_align {n : ℕ} (v u : EuclideanSpace ℂ (Fin n)) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ ⟪v, α • u⟫_ℂ = (‖⟪v, u⟫_ℂ‖ : ℂ) := by
  set c : ℂ := ⟪v, u⟫_ℂ
  let α : ℂ := if c = 0 then 1 else ((‖c‖⁻¹ : ℝ) : ℂ) * star c
  refine ⟨α, ?_, ?_⟩
  · dsimp only [α]; split_ifs with hc0
    · exact norm_one
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), norm_star,
        inv_mul_cancel₀ hc_pos.ne']
  · rw [inner_smul_right]; change α * c = (‖c‖ : ℂ); dsimp only [α]; split_ifs with hc0
    · simp [hc0]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      simp only [Complex.star_def]
      calc ((‖c‖⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) c * c
            = ((‖c‖⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) c * c) := by ring
        _ = ((‖c‖⁻¹ : ℝ) : ℂ) * ((‖c‖ : ℂ) ^ 2) := by rw [Complex.conj_mul']
        _ = (‖c‖ : ℂ) := by
            rw [← Complex.ofReal_pow, sq, ← Complex.ofReal_mul, inv_mul_cancel_left₀ hc_pos.ne']

private lemma norm_sub_le_sqrt_two_mul_orth {n : ℕ} {u e : EuclideanSpace ℂ (Fin n)} {α : ℝ}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hα0 : 0 ≤ α) (hinner : ⟪e, u⟫_ℂ = (α : ℂ)) :
    ‖u - e‖ ^ 2 = 2 * (1 - α) ∧ ‖u - e‖ ≤ Real.sqrt 2 * ‖u - (α : ℂ) • e‖ := by
  let r : EuclideanSpace ℂ (Fin n) := u - (α : ℂ) • e
  have horth : ⟪(α : ℂ) • e, r⟫_ℂ = 0 := by
    have h0 : ⟪e, r⟫_ℂ = 0 := by
      simp only [r, inner_sub_right, inner_smul_right, hinner, inner_self_eq_norm_sq_to_K, he]; simp
    rw [inner_smul_left, h0, mul_zero]
  have hpyth : α ^ 2 + ‖r‖ ^ 2 = 1 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((α : ℂ) • e) r horth
    rw [show (α : ℂ) • e + r = u by simp [r]] at h
    simp only [← sq, hu, one_pow, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα0,
      he, mul_one] at h
    exact h.symm
  have hsq : ‖u - e‖ ^ 2 = 2 * (1 - α) := by
    rw [norm_sub_sq (𝕜 := ℂ) u e, hu, he]
    have hre : (⟪u, e⟫_ℂ).re = α := by
      rw [← inner_conj_symm, hinner, Complex.conj_ofReal, Complex.ofReal_re]
    rw [RCLike.re_to_complex, hre]; ring
  refine ⟨hsq, ?_⟩
  have hle_sq : ‖u - e‖ ^ 2 ≤ (Real.sqrt 2 * ‖r‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖r‖]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * ‖r‖)]
  exact Real.sqrt_le_sqrt hle_sq

/-! ### 2. Rayleigh-quotient maximizer eigenvector theorem and spiked spectral gap -/

/-- Any unit maximizer of the Rayleigh quotient $w \mapsto \mathrm{Re}(w^* C w)$ of a Hermitian
matrix $C$ is an eigenvector of $C$ with eigenvalue $\mathrm{Re}(z^* C z)$. -/
theorem mulVec_eq_rayleigh_smul_of_isMax_rayleigh {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.IsHermitian)
    {z : EuclideanSpace ℂ (Fin n)} (hz_norm : ‖z‖ = 1)
    (hz_max : ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
      (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re ≤ (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) :
    C *ᵥ z.ofLp = ((star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re : ℂ) • z.ofLp := by
  let b := hC.eigenvectorBasis
  let μ := hC.eigenvalues
  let c : Fin n → ℂ := fun i ↦ b.repr z i
  let lam : ℝ := (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re
  have hz_exp : z = ∑ i : Fin n, c i • b i := (b.sum_repr z).symm
  have hsum_c : ∑ i : Fin n, ‖c i‖ ^ 2 = 1 := by
    have hnorm : ‖b.repr z‖ = 1 := by rw [b.repr.norm_map, hz_norm]
    have hsq := EuclideanSpace.norm_sq_eq (b.repr z)
    rw [hnorm, one_pow] at hsq
    exact hsq.symm
  have hμ_le (i : Fin n) : μ i ≤ lam := by
    have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hle := hz_max (b i) hbi_norm
    have heq := hC.eigenvalues_eq i
    simpa only [μ, b, lam, RCLike.re_to_complex] using heq.symm ▸ hle
  have hCz_exp : WithLp.toLp 2 (C *ᵥ z.ofLp) = ∑ i : Fin n, (c i * (μ i : ℂ)) • b i := by
    have hz_ofLp : z.ofLp = ∑ i : Fin n, c i • (b i).ofLp := by
      ext k; conv_lhs => rw [hz_exp]
      simp
    ext k
    rw [hz_ofLp, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply,
      smul_eq_mul, Matrix.mulVec_smul, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi := congrFun (hC.mulVec_eigenvectorBasis i) k
    change c i * (C *ᵥ (b i).ofLp) k = c i * (μ i : ℂ) * (b i) k
    rw [hbi]
    simp only [Pi.smul_apply, Complex.real_smul, μ, b]
    ring
  have hlam_eq : lam = ∑ i : Fin n, ‖c i‖ ^ 2 * μ i := by
    have hinner : star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp) = ∑ i : Fin n, ((‖c i‖ ^ 2 * μ i : ℝ) : ℂ) := by
      rw [← inner_eq_star_dotProduct z (WithLp.toLp 2 (C *ᵥ z.ofLp)), hCz_exp]
      conv_lhs => rw [hz_exp]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
        norm_num
        rw [show (starRingEnd ℂ) (c i) * (c i * (μ i : ℂ)) =
            ((starRingEnd ℂ) (c i) * c i) * (μ i : ℂ) by ring,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hji.symm, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    change (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re = _
    rw [hinner, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hsum_zero : ∑ i : Fin n, ‖c i‖ ^ 2 * (lam - μ i) = 0 := by
    have hdist : ∑ i : Fin n, ‖c i‖ ^ 2 * (lam - μ i) =
        (∑ i : Fin n, ‖c i‖ ^ 2) * lam - ∑ i : Fin n, ‖c i‖ ^ 2 * μ i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hdist, hsum_c, one_mul, ← hlam_eq, sub_self]
  have hterm_zero : ∀ i : Fin n, ‖c i‖ ^ 2 * (lam - μ i) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hμ_le j))).1 hsum_zero i (Finset.mem_univ i)
  have hcoeff_eq (i : Fin n) : c i * (μ i : ℂ) = c i * (lam : ℂ) := by
    rcases mul_eq_zero.1 (hterm_zero i) with hc0 | hμ0
    · have hci : c i = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hc0)
      simp [hci]
    · have hμlam : μ i = lam := by linarith
      rw [hμlam]
  have hto_eq : WithLp.toLp 2 (C *ᵥ z.ofLp) = (lam : ℂ) • z := by
    rw [hCz_exp]
    simp_rw [hcoeff_eq]
    rw [hz_exp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_comm]
  ext k
  simpa [lam] using congrFun (congrArg WithLp.ofLp hto_eq) k

/-- Spiked spectral gap, orthogonal-complement bound, uniqueness up to global phase, and signal
alignment for any unit Rayleigh-quotient maximizer of $C = z_s z_s^* + W$ when $\|W\| < n / 4$. -/
theorem spiked_principalEigenvector_properties {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_lt : ‖W‖ < (n : ℝ) / 4)
    {z : EuclideanSpace ℂ (Fin n)} (hz_norm : ‖z‖ = 1)
    (hz_max : ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
      (star w.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ w.ofLp)).re ≤
        (star z.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z.ofLp)).re) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    ((n : ℝ) - ‖W‖ ≤ (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re) ∧
      (∀ y : EuclideanSpace ℂ (Fin n), ⟪z, y⟫_ℂ = 0 →
        (star y.ofLp ⬝ᵥ (C *ᵥ y.ofLp)).re ≤ ‖W‖ * ‖y‖ ^ 2) ∧
      (∀ z' : EuclideanSpace ℂ (Fin n), ‖z'‖ = 1 →
        (∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
          (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re ≤ (star z'.ofLp ⬝ᵥ (C *ᵥ z'.ofLp)).re) →
        ∃ u : ℂ, ‖u‖ = 1 ∧ z' = u • z) ∧
      ((n : ℝ) / 2 ≤ ‖⟪z_s, z⟫_ℂ‖ ^ 2) ∧
      0 < ‖⟪z_s, z⟫_ℂ‖ := by
  intro C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hC : C.IsHermitian := (isHermitian_vecMulVec_self z_s).add hW
  set lam : ℝ := (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re
  have hCz : C *ᵥ z.ofLp = (lam : ℂ) • z.ofLp :=
    mulVec_eq_rayleigh_smul_of_isMax_rayleigh hC hz_norm hz_max
  have hlam_ge : (n : ℝ) - ‖W‖ ≤ lam := by
    let e : EuclideanSpace ℂ (Fin n) := ((Real.sqrt n)⁻¹ : ℝ) • z_s
    have he_norm : ‖e‖ = 1 := norm_unitScaled_torus hn hz_s
    have hle := hz_max e he_norm
    rw [quadForm_spiked_re] at hle
    have hze : ‖⟪z_s, e⟫_ℂ‖ ^ 2 = (n : ℝ) := by
      have hinner : ⟪z_s, e⟫_ℂ = (Real.sqrt n : ℂ) := by
        change ⟪z_s, ((Real.sqrt n)⁻¹ : ℝ) • z_s⟫_ℂ = _
        rw [real_smul_eq_complex_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
        change ((Real.sqrt n)⁻¹ : ℝ) * ((‖z_s‖ : ℂ) ^ 2) = (Real.sqrt n : ℂ)
        rw [← Complex.ofReal_pow, norm_sq_eq_of_mem_unitTorus hz_s, ← Complex.ofReal_mul]
        congr 1
        field_simp [hsqrt_pos.ne']
        exact (Real.sq_sqrt hn_pos.le).symm
      rw [hinner, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, Real.sq_sqrt hn_pos.le]
    have hWe := abs_re_quadForm_le_opNorm W e
    rw [he_norm, one_pow, mul_one] at hWe
    have hWe_low : -‖W‖ ≤ (star e.ofLp ⬝ᵥ (W *ᵥ e.ofLp)).re := (abs_le.1 hWe).1
    linarith
  have horth_le : ∀ y : EuclideanSpace ℂ (Fin n), ⟪z, y⟫_ℂ = 0 →
      (star y.ofLp ⬝ᵥ (C *ᵥ y.ofLp)).re ≤ ‖W‖ * ‖y‖ ^ 2 := by
    intro y hy_orth
    by_cases hy0 : y = 0
    · simp [hy0]
    · by_contra hgt
      push Not at hgt
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      let y₀ : EuclideanSpace ℂ (Fin n) := (‖y‖⁻¹ : ℝ) • y
      have hy₀_norm : ‖y₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hy₀_orth : ⟪z, y₀⟫_ℂ = 0 := by
        change ⟪z, (‖y‖⁻¹ : ℝ) • y⟫_ℂ = 0
        rw [real_smul_eq_complex_smul, inner_smul_right, hy_orth, mul_zero]
      have hy₀_gt : ‖W‖ < (star y₀.ofLp ⬝ᵥ (C *ᵥ y₀.ofLp)).re := by
        have hscale : (star y₀.ofLp ⬝ᵥ (C *ᵥ y₀.ofLp)).re =
            (‖y‖⁻¹) ^ 2 * (star y.ofLp ⬝ᵥ (C *ᵥ y.ofLp)).re := by
          have hveq : (star y₀.ofLp ⬝ᵥ (C *ᵥ y₀.ofLp)) =
              (((‖y‖⁻¹) ^ 2 : ℝ) : ℂ) * (star y.ofLp ⬝ᵥ (C *ᵥ y.ofLp)) := by
            rw [← inner_eq_star_dotProduct y₀ (WithLp.toLp 2 (C *ᵥ y₀.ofLp)),
              ← inner_eq_star_dotProduct y (WithLp.toLp 2 (C *ᵥ y.ofLp))]
            have hCy₀ : WithLp.toLp 2 (C *ᵥ y₀.ofLp) =
                ((‖y‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (C *ᵥ y.ofLp) := by
              ext i; simp [y₀, Matrix.mulVec_smul, Complex.real_smul]
            have hy₀c : y₀ = ((‖y‖⁻¹ : ℝ) : ℂ) • y := real_smul_eq_complex_smul _ y
            rw [hCy₀, hy₀c, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            push_cast; ring
          rw [hveq, Complex.re_ofReal_mul]
        rw [hscale]
        have hinv_sq : 0 < (‖y‖⁻¹) ^ 2 := by positivity
        have hmul := mul_lt_mul_of_pos_left hgt hinv_sq
        have hcancel : (‖y‖⁻¹) ^ 2 * (‖W‖ * ‖y‖ ^ 2) = ‖W‖ := by
          field_simp [hy_pos.ne']
        linarith
      let a : ℂ := if ⟪z_s, z⟫_ℂ = 0 then 1 else ⟪z_s, y₀⟫_ℂ
      let b : ℂ := if ⟪z_s, z⟫_ℂ = 0 then 0 else -⟪z_s, z⟫_ℂ
      let v : EuclideanSpace ℂ (Fin n) := a • z + b • y₀
      have hv_orth_zs : ⟪z_s, v⟫_ℂ = 0 := by
        simp only [v, inner_add_right, inner_smul_right, a, b]
        split_ifs with h0
        · simp [h0]
        · ring
      have hv_norm_sq : ‖v‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        have horth_ab : ⟪a • z, b • y₀⟫_ℂ = 0 := by
          rw [inner_smul_left, inner_smul_right, hy₀_orth, mul_zero, mul_zero]
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • z) (b • y₀) horth_ab
        simp only [← sq, norm_smul, hz_norm, hy₀_norm, mul_one] at hpyth
        exact hpyth
      have hab_pos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        by_cases h0 : ⟪z_s, z⟫_ℂ = 0
        · simp [a, b, h0]
        · have hb_pos : 0 < ‖b‖ ^ 2 := by
            simp only [b, h0, ↓reduceIte, norm_neg]
            exact sq_pos_of_pos (norm_pos_iff.2 h0)
          linarith [sq_nonneg ‖a‖]
      have hv_quad_eq : (star v.ofLp ⬝ᵥ (C *ᵥ v.ofLp)).re =
          ‖a‖ ^ 2 * lam + ‖b‖ ^ 2 * (star y₀.ofLp ⬝ᵥ (C *ᵥ y₀.ofLp)).re :=
        quadForm_add_of_eigenvector_orth hC hCz hz_norm hy₀_orth a b
      have hv_quad_le : (star v.ofLp ⬝ᵥ (C *ᵥ v.ofLp)).re ≤ ‖W‖ * ‖v‖ ^ 2 := by
        rw [quadForm_spiked_re, hv_orth_zs, norm_zero, zero_pow two_ne_zero, zero_add]
        exact (abs_le.1 (abs_re_quadForm_le_opNorm W v)).2
      have hlam_gt_W : ‖W‖ < lam := by linarith
      have hv_quad_gt : ‖W‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2) <
          ‖a‖ ^ 2 * lam + ‖b‖ ^ 2 * (star y₀.ofLp ⬝ᵥ (C *ᵥ y₀.ofLp)).re := by
        have h1 : ‖W‖ * ‖a‖ ^ 2 ≤ ‖a‖ ^ 2 * lam := by nlinarith [sq_nonneg ‖a‖]
        have h2 : ‖W‖ * ‖b‖ ^ 2 ≤ ‖b‖ ^ 2 * (star y₀.ofLp ⬝ᵥ (C *ᵥ y₀.ofLp)).re := by
          nlinarith [sq_nonneg ‖b‖]
        by_cases ha0 : ‖a‖ = 0
        · have hb_pos : 0 < ‖b‖ ^ 2 := by linarith [show ‖a‖ ^ 2 = 0 by simp [ha0]]
          nlinarith
        · have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0))
          nlinarith
      rw [hv_norm_sq] at hv_quad_le
      linarith
  have huniq : ∀ z' : EuclideanSpace ℂ (Fin n), ‖z'‖ = 1 →
      (∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
        (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re ≤ (star z'.ofLp ⬝ᵥ (C *ᵥ z'.ofLp)).re) →
      ∃ u : ℂ, ‖u‖ = 1 ∧ z' = u • z := by
    intro z' hz'_norm hz'_max
    let u : ℂ := ⟪z, z'⟫_ℂ
    let y : EuclideanSpace ℂ (Fin n) := z' - u • z
    have hy_orth : ⟪z, y⟫_ℂ = 0 := by
      simp only [y, u, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz_norm]
      simp
    have hz'_eq : z' = u • z + (1 : ℂ) • y := by simp [y]
    have hpyth : ‖u‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
      have horth_uy : ⟪u • z, y⟫_ℂ = 0 := by
        rw [inner_smul_left, hy_orth, mul_zero]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u • z) y horth_uy
      have hsum : u • z + y = z' := by simp [y]
      rw [hsum] at h
      simp only [← sq, hz'_norm, one_pow, norm_smul, hz_norm, mul_one] at h
      exact h.symm
    have hquad_z' : (star z'.ofLp ⬝ᵥ (C *ᵥ z'.ofLp)).re = lam :=
      le_antisymm (hz_max z' hz'_norm) (hz'_max z hz_norm)
    have hquad_exp := quadForm_add_of_eigenvector_orth hC hCz hz_norm hy_orth u 1
    rw [← hz'_eq, hquad_z', norm_one, one_pow, one_mul] at hquad_exp
    have hy_le := horth_le y hy_orth
    have hgap : 0 < lam - ‖W‖ := by linarith
    have hy_sq_le : (lam - ‖W‖) * ‖y‖ ^ 2 ≤ 0 := by nlinarith
    have hy_sq_zero : ‖y‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hy_sq_le hgap) (sq_nonneg _)
    have hy0 : y = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hy_sq_zero)
    have hz'_uz : z' = u • z := sub_eq_zero.1 hy0
    have hu_norm : ‖u‖ = 1 := by
      have h1 : ‖u • z‖ = 1 := hz'_uz ▸ hz'_norm
      rwa [norm_smul, hz_norm, mul_one] at h1
    exact ⟨u, hu_norm, hz'_uz⟩
  have halign_sq : (n : ℝ) / 2 ≤ ‖⟪z_s, z⟫_ℂ‖ ^ 2 := by
    have hquad : lam = ‖⟪z_s, z⟫_ℂ‖ ^ 2 + (star z.ofLp ⬝ᵥ (W *ᵥ z.ofLp)).re :=
      quadForm_spiked_re z_s W z
    have hWz := abs_re_quadForm_le_opNorm W z
    rw [hz_norm, one_pow, mul_one] at hWz
    have hWz_hi : (star z.ofLp ⬝ᵥ (W *ᵥ z.ofLp)).re ≤ ‖W‖ := (abs_le.1 hWz).2
    linarith
  have halign_pos : 0 < ‖⟪z_s, z⟫_ℂ‖ := by
    have hsq_pos : 0 < ‖⟪z_s, z⟫_ℂ‖ ^ 2 := by linarith
    by_contra hle
    push Not at hle
    have h0 : ‖⟪z_s, z⟫_ℂ‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hsq_pos
    exact lt_irrefl 0 hsq_pos
  exact ⟨hlam_ge, horth_le, huniq, halign_sq, halign_pos⟩

/-! ### 3. Canonical principal eigenvector selector and Borel measurability -/

private lemma exists_canonicalPrincipalEigenvector {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_lt : ‖W‖ < (n : ℝ) / 4) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    ∃ v : EuclideanSpace ℂ (Fin n),
      ‖v‖ = 1 ∧
      (∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
        (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re ≤ (star v.ofLp ⬝ᵥ (C *ᵥ v.ofLp)).re) ∧
      0 < (star z_s.ofLp ⬝ᵥ v.ofLp).re ∧
      (star z_s.ofLp ⬝ᵥ v.ofLp).im = 0 := by
  intro C
  have hcont : Continuous fun w : EuclideanSpace ℂ (Fin n) ↦
      (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re := by
    simp only [dotProduct, mulVec]; fun_prop
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty :=
    ⟨((Real.sqrt n)⁻¹ : ℝ) • z_s, mem_sphere_zero_iff_norm.2 (norm_unitScaled_torus hn hz_s)⟩
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMaxOn hne hcont.continuousOn
  have hz₀_norm : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.1 hz₀_mem
  have hz₀_max' : ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
      (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re ≤ (star z₀.ofLp ⬝ᵥ (C *ᵥ z₀.ofLp)).re :=
    fun w hw ↦ hz₀_max (mem_sphere_zero_iff_norm.2 hw)
  have hprops := spiked_principalEigenvector_properties hn hz_s hW hW_lt hz₀_norm hz₀_max'
  obtain ⟨u, hu_norm, hu_align⟩ := exists_unit_phase_align z_s z₀
  let v : EuclideanSpace ℂ (Fin n) := u • z₀
  have hv_norm : ‖v‖ = 1 := by rw [norm_smul, hu_norm, hz₀_norm, mul_one]
  have hv_quad : star v.ofLp ⬝ᵥ (C *ᵥ v.ofLp) = star z₀.ofLp ⬝ᵥ (C *ᵥ z₀.ofLp) := by
    rw [← inner_eq_star_dotProduct v (WithLp.toLp 2 (C *ᵥ v.ofLp)),
      ← inner_eq_star_dotProduct z₀ (WithLp.toLp 2 (C *ᵥ z₀.ofLp))]
    have hCv : WithLp.toLp 2 (C *ᵥ v.ofLp) = u • WithLp.toLp 2 (C *ᵥ z₀.ofLp) := by
      ext i; simp [v, Matrix.mulVec_smul]
    rw [hCv, inner_smul_left, inner_smul_right]
    have huu : (starRingEnd ℂ) u * u = 1 := by rw [Complex.conj_mul', hu_norm]; norm_num
    calc (starRingEnd ℂ) u * (u * ⟪z₀, WithLp.toLp 2 (C *ᵥ z₀.ofLp)⟫_ℂ)
          = ((starRingEnd ℂ) u * u) * ⟪z₀, WithLp.toLp 2 (C *ᵥ z₀.ofLp)⟫_ℂ := by ring
      _ = ⟪z₀, WithLp.toLp 2 (C *ᵥ z₀.ofLp)⟫_ℂ := by rw [huu, one_mul]
  have hv_inner : star z_s.ofLp ⬝ᵥ v.ofLp = (‖⟪z_s, z₀⟫_ℂ‖ : ℂ) := by
    rw [← inner_eq_star_dotProduct z_s v]; exact hu_align
  refine ⟨v, hv_norm, fun w hw ↦ ?_, ?_, ?_⟩
  · rw [hv_quad]; exact hz₀_max' w hw
  · rw [hv_inner, Complex.ofReal_re]; exact hprops.2.2.2.2
  · rw [hv_inner, Complex.ofReal_im]

private lemma eq_of_canonicalPrincipalEigenvector_spec {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_lt : ‖W‖ < (n : ℝ) / 4)
    {v₁ v₂ : EuclideanSpace ℂ (Fin n)}
    (hv₁_norm : ‖v₁‖ = 1)
    (hv₁_max : ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
      (star w.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ w.ofLp)).re ≤
        (star v₁.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ v₁.ofLp)).re)
    (hv₁_re : 0 < (star z_s.ofLp ⬝ᵥ v₁.ofLp).re)
    (hv₁_im : (star z_s.ofLp ⬝ᵥ v₁.ofLp).im = 0)
    (hv₂_norm : ‖v₂‖ = 1)
    (hv₂_max : ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
      (star w.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ w.ofLp)).re ≤
        (star v₂.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ v₂.ofLp)).re)
    (hv₂_re : 0 < (star z_s.ofLp ⬝ᵥ v₂.ofLp).re)
    (hv₂_im : (star z_s.ofLp ⬝ᵥ v₂.ofLp).im = 0) :
    v₂ = v₁ := by
  have hprops := spiked_principalEigenvector_properties hn hz_s hW hW_lt hv₁_norm hv₁_max
  obtain ⟨u, hu_norm, rfl⟩ := hprops.2.2.1 v₂ hv₂_norm hv₂_max
  have hc₁ : star z_s.ofLp ⬝ᵥ v₁.ofLp = ((star z_s.ofLp ⬝ᵥ v₁.ofLp).re : ℂ) :=
    Complex.ext rfl (by simpa using hv₁_im)
  have hc₂ : star z_s.ofLp ⬝ᵥ (u • v₁).ofLp = ((star z_s.ofLp ⬝ᵥ (u • v₁).ofLp).re : ℂ) :=
    Complex.ext rfl (by simpa using hv₂_im)
  have hmul : star z_s.ofLp ⬝ᵥ (u • v₁).ofLp = u * (star z_s.ofLp ⬝ᵥ v₁.ofLp) := by
    rw [← inner_eq_star_dotProduct, ← inner_eq_star_dotProduct, inner_smul_right]
  rw [hc₁, hc₂] at hmul
  set r₁ : ℝ := (star z_s.ofLp ⬝ᵥ v₁.ofLp).re
  set r₂ : ℝ := (star z_s.ofLp ⬝ᵥ (u • v₁).ofLp).re
  have hu_eq : u = ((r₂ / r₁ : ℝ) : ℂ) := by
    have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv₁_re.ne'
    calc u = (u * (r₁ : ℂ)) / (r₁ : ℂ) := (mul_div_cancel_right₀ u hr₁_ne).symm
      _ = (r₂ : ℂ) / (r₁ : ℂ) := by rw [← hmul]
      _ = ((r₂ / r₁ : ℝ) : ℂ) := by rw [Complex.ofReal_div]
  have hpos : 0 < r₂ / r₁ := div_pos hv₂_re hv₁_re
  have hdiv_one : r₂ / r₁ = 1 := by
    have hnorm := hu_norm
    rw [hu_eq, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hnorm
    exact hnorm
  have hu_one : u = 1 := by rw [hu_eq, hdiv_one, Complex.ofReal_one]
  rw [hu_one, one_smul]

/-- Canonical principal unit eigenvector selector for the rank-one spiked Hermitian matrix
$C = z_s z_s^* + W$. On the good noise set $\{W \mid W^* = W \wedge \|W\| < n / 4\}$ (when
$n \ge 1$ and $z_s \in \mathrm{complexUnitTorus}\,n$), returns the unique unit maximizer $v$ of
$w \mapsto \mathrm{Re}(w^* C w)$ with positive real inner product $\langle z_s, v \rangle > 0$;
outside this region, returns $n^{-1/2} z_s$. -/
def canonicalPrincipalEigenvector {n : ℕ} (z_s : EuclideanSpace ℂ (Fin n))
    (W : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℂ (Fin n) :=
  @dite _ (1 ≤ n ∧ z_s ∈ complexUnitTorus n ∧ W.IsHermitian ∧ ‖W‖ < (n : ℝ) / 4)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_canonicalPrincipalEigenvector h.1 h.2.1 h.2.2.1 h.2.2.2))
    (fun _ ↦ ((Real.sqrt n)⁻¹ : ℝ) • z_s)

/-- Characterization of `canonicalPrincipalEigenvector z_s W` on the good noise set
$\{W \mid W^* = W \wedge \|W\| < n / 4\}$. -/
theorem canonicalPrincipalEigenvector_spec {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_lt : ‖W‖ < (n : ℝ) / 4) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    let v := canonicalPrincipalEigenvector z_s W
    ‖v‖ = 1 ∧
      (∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
        (star w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)).re ≤ (star v.ofLp ⬝ᵥ (C *ᵥ v.ofLp)).re) ∧
      0 < (star z_s.ofLp ⬝ᵥ v.ofLp).re ∧
      (star z_s.ofLp ⬝ᵥ v.ofLp).im = 0 := by
  have hcond : 1 ≤ n ∧ z_s ∈ complexUnitTorus n ∧ W.IsHermitian ∧ ‖W‖ < (n : ℝ) / 4 :=
    ⟨hn, hz_s, hW, hW_lt⟩
  dsimp only
  have hv : canonicalPrincipalEigenvector z_s W =
      Classical.choose (exists_canonicalPrincipalEigenvector hn hz_s hW hW_lt) := by
    rw [canonicalPrincipalEigenvector, dite_eq_left_of_eq_true (eq_true hcond)]
  rw [hv]
  exact Classical.choose_spec (exists_canonicalPrincipalEigenvector hn hz_s hW hW_lt)

/-- `canonicalPrincipalEigenvector z_s W` has Euclidean norm at most $1$ for every matrix $W$
whenever $z_s \in \mathrm{complexUnitTorus}\,n$. -/
theorem norm_canonicalPrincipalEigenvector_le_one {n : ℕ}
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    (W : Matrix (Fin n) (Fin n) ℂ) :
    ‖canonicalPrincipalEigenvector z_s W‖ ≤ 1 := by
  by_cases hcond : 1 ≤ n ∧ z_s ∈ complexUnitTorus n ∧ W.IsHermitian ∧ ‖W‖ < (n : ℝ) / 4
  · exact (canonicalPrincipalEigenvector_spec hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).1.le
  · rw [canonicalPrincipalEigenvector, dite_eq_right_of_eq_false (eq_false hcond)]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · exact (norm_unitScaled_torus hn_pos hz_s).le

/-- Every unit maximizer of the Rayleigh quotient of $z_s z_s^* + W$ agrees with
`canonicalPrincipalEigenvector z_s W` up to a unit complex phase factor. -/
theorem canonicalPrincipalEigenvector_phase_eq {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_lt : ‖W‖ < (n : ℝ) / 4)
    {z : EuclideanSpace ℂ (Fin n)} (hz_norm : ‖z‖ = 1)
    (hz_max : ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
      (star w.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ w.ofLp)).re ≤
        (star z.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z.ofLp)).re) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ z = u • canonicalPrincipalEigenvector z_s W := by
  have hspec := canonicalPrincipalEigenvector_spec hn hz_s hW hW_lt
  have hprops := spiked_principalEigenvector_properties hn hz_s hW hW_lt hspec.1 hspec.2.1
  exact hprops.2.2.1 z hz_norm hz_max

private lemma abs_sub_quadForm_le {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℂ)
    (x v : EuclideanSpace ℂ (Fin n)) :
    |(star x.ofLp ⬝ᵥ (W *ᵥ x.ofLp)).re - (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re| ≤
      ‖x - v‖ * (‖W‖ * ‖x‖) + ‖v‖ * (‖W - M‖ * ‖x‖) + ‖v‖ * (‖M‖ * ‖x - v‖) := by
  have h1 : star x.ofLp ⬝ᵥ (W *ᵥ x.ofLp) - star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) =
      ⟪x - v, WithLp.toLp 2 (W *ᵥ x.ofLp)⟫_ℂ +
        ⟪v, WithLp.toLp 2 ((W - M) *ᵥ x.ofLp)⟫_ℂ +
        ⟪v, WithLp.toLp 2 (M *ᵥ (x - v).ofLp)⟫_ℂ := by
    rw [← inner_eq_star_dotProduct x (WithLp.toLp 2 (W *ᵥ x.ofLp)),
      ← inner_eq_star_dotProduct v (WithLp.toLp 2 (M *ᵥ v.ofLp))]
    have hWM : WithLp.toLp 2 ((W - M) *ᵥ x.ofLp) =
        WithLp.toLp 2 (W *ᵥ x.ofLp) - WithLp.toLp 2 (M *ᵥ x.ofLp) := by
      ext i; simp [Matrix.sub_mulVec]
    have hMx : WithLp.toLp 2 (M *ᵥ (x - v).ofLp) =
        WithLp.toLp 2 (M *ᵥ x.ofLp) - WithLp.toLp 2 (M *ᵥ v.ofLp) := by
      ext i; simp [Matrix.mulVec_sub]
    rw [hWM, hMx, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hre : |(star x.ofLp ⬝ᵥ (W *ᵥ x.ofLp)).re - (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re| ≤
      ‖star x.ofLp ⬝ᵥ (W *ᵥ x.ofLp) - star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have ht1 : ‖⟪x - v, WithLp.toLp 2 (W *ᵥ x.ofLp)⟫_ℂ‖ ≤ ‖x - v‖ * (‖W‖ * ‖x‖) :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec x) (norm_nonneg _))
  have ht2 : ‖⟪v, WithLp.toLp 2 ((W - M) *ᵥ x.ofLp)⟫_ℂ‖ ≤ ‖v‖ * (‖W - M‖ * ‖x‖) :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((W - M).l2_opNorm_mulVec x) (norm_nonneg _))
  have ht3 : ‖⟪v, WithLp.toLp 2 (M *ᵥ (x - v).ofLp)⟫_ℂ‖ ≤ ‖v‖ * (‖M‖ * ‖x - v‖) :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec (x - v)) (norm_nonneg _))
  rw [h1] at hre
  exact hre.trans ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3))

private lemma tendsto_spiked_quadForm {n : ℕ} {α : Type*} {L : Filter α}
    (z_s : EuclideanSpace ℂ (Fin n)) {A : α → Matrix (Fin n) (Fin n) ℂ}
    {M : Matrix (Fin n) (Fin n) ℂ} {g : α → EuclideanSpace ℂ (Fin n)}
    {v : EuclideanSpace ℂ (Fin n)} (hA : Tendsto A L (𝓝 M)) (hg : Tendsto g L (𝓝 v)) :
    Tendsto (fun a ↦ (star (g a).ofLp ⬝ᵥ
        ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + A a) *ᵥ (g a).ofLp)).re) L
      (𝓝 (star v.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + M) *ᵥ v.ofLp)).re) := by
  simp_rw [quadForm_spiked_re]
  refine Tendsto.add (((tendsto_const_nhds.inner hg).norm).pow 2) ?_
  rw [tendsto_iff_dist_tendsto_zero]; simp_rw [Real.dist_eq]
  have hA0 : Tendsto (fun a ↦ ‖A a - M‖) L (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hA
  have hg0 : Tendsto (fun a ↦ ‖g a - v‖) L (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hg
  have h1 := ((hg0.mul (hA.norm.mul hg.norm)).add
    ((tendsto_const_nhds (x := ‖v‖)).mul (hA0.mul hg.norm))).add
    ((tendsto_const_nhds (x := ‖v‖)).mul ((tendsto_const_nhds (x := ‖M‖)).mul hg0))
  exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun a ↦ abs_sub_quadForm_le (A a) M (g a) v)
    (by simpa using h1)

private lemma continuous_star_dotProduct {n : ℕ} (z_s : EuclideanSpace ℂ (Fin n)) :
    Continuous fun x : EuclideanSpace ℂ (Fin n) ↦ star z_s.ofLp ⬝ᵥ x.ofLp := by
  have heq : (fun x : EuclideanSpace ℂ (Fin n) ↦ star z_s.ofLp ⬝ᵥ x.ofLp) =
      fun x ↦ ⟪z_s, x⟫_ℂ := funext fun x ↦ (inner_eq_star_dotProduct z_s x).symm
  rw [heq]
  exact continuous_const.inner continuous_id

private lemma continuousOn_canonicalPrincipalEigenvector {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n) :
    ContinuousOn (canonicalPrincipalEigenvector z_s)
      {W : Matrix (Fin n) (Fin n) ℂ | W.IsHermitian ∧ ‖W‖ < (n : ℝ) / 4} := by
  let U : Set (Matrix (Fin n) (Fin n) ℂ) := {W | W.IsHermitian ∧ ‖W‖ < (n : ℝ) / 4}
  let f := canonicalPrincipalEigenvector z_s
  intro M hM
  have hmem : ∀ᶠ W in 𝓝[U] M, f W ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    filter_upwards [self_mem_nhdsWithin] with W hW
    exact mem_sphere_zero_iff_norm.2
      (canonicalPrincipalEigenvector_spec hn hz_s hW.1 hW.2).1
  refine (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).tendsto_nhds_of_unique_mapClusterPt
    hmem fun v hv_sphere hcp ↦ ?_
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv_sphere
  let L : Filter (Matrix (Fin n) (Fin n) ℂ) := Filter.comap f (𝓝 v) ⊓ 𝓝[U] M
  have hL_neBot : L.NeBot := by
    have hmap : Filter.map f L = 𝓝 v ⊓ Filter.map f (𝓝[U] M) := Filter.push_pull' _ _ _
    have hne : (𝓝 v ⊓ Filter.map f (𝓝[U] M)).NeBot := hcp
    exact (Filter.map_neBot_iff f).1 (hmap ▸ hne)
  have hL_M : Tendsto id L (𝓝 M) :=
    tendsto_id.mono_left (inf_le_right.trans nhdsWithin_le_nhds)
  have hL_v : Tendsto f L (𝓝 v) := tendsto_comap.mono_left inf_le_left
  have hL_U : ∀ᶠ W in L, W ∈ U :=
    Filter.Eventually.filter_mono inf_le_right self_mem_nhdsWithin
  have hv_max : ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 →
      (star w.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + M) *ᵥ w.ofLp)).re ≤
        (star v.ofLp ⬝ᵥ ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + M) *ᵥ v.ofLp)).re := by
    intro w hw
    have htl := tendsto_spiked_quadForm z_s hL_M (tendsto_const_nhds (x := w))
    have htr := tendsto_spiked_quadForm z_s hL_M hL_v
    refine le_of_tendsto_of_tendsto htl htr ?_
    filter_upwards [hL_U] with W hW
    exact (canonicalPrincipalEigenvector_spec hn hz_s hW.1 hW.2).2.1 w hw
  have hcont_dot := continuous_star_dotProduct z_s
  have ht_im : Tendsto (fun W ↦ (star z_s.ofLp ⬝ᵥ (f W).ofLp).im) L
      (𝓝 (star z_s.ofLp ⬝ᵥ v.ofLp).im) :=
    ((Complex.continuous_im.comp hcont_dot).tendsto v).comp hL_v
  have ht_im0 : Tendsto (fun W ↦ (star z_s.ofLp ⬝ᵥ (f W).ofLp).im) L (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hL_U] with W hW
      exact (canonicalPrincipalEigenvector_spec hn hz_s hW.1 hW.2).2.2.2.symm)
  have hv_im : (star z_s.ofLp ⬝ᵥ v.ofLp).im = 0 := tendsto_nhds_unique ht_im ht_im0
  have ht_re : Tendsto (fun W ↦ (star z_s.ofLp ⬝ᵥ (f W).ofLp).re) L
      (𝓝 (star z_s.ofLp ⬝ᵥ v.ofLp).re) :=
    ((Complex.continuous_re.comp hcont_dot).tendsto v).comp hL_v
  have hge_sqrt : Real.sqrt ((n : ℝ) / 2) ≤ (star z_s.ofLp ⬝ᵥ v.ofLp).re := by
    refine ge_of_tendsto ht_re ?_
    filter_upwards [hL_U] with W hW
    have hsp := canonicalPrincipalEigenvector_spec hn hz_s hW.1 hW.2
    have hpr := spiked_principalEigenvector_properties hn hz_s hW.1 hW.2 hsp.1 hsp.2.1
    have hnorm_eq : ‖⟪z_s, f W⟫_ℂ‖ = (star z_s.ofLp ⬝ᵥ (f W).ofLp).re := by
      have hc : ⟪z_s, f W⟫_ℂ = ((star z_s.ofLp ⬝ᵥ (f W).ofLp).re : ℂ) := by
        rw [inner_eq_star_dotProduct]
        exact Complex.ext rfl (by simpa using hsp.2.2.2)
      rw [hc, Complex.norm_real, Real.norm_of_nonneg hsp.2.2.1.le]
    have hsq := hpr.2.2.2.1
    rw [hnorm_eq] at hsq
    rw [← Real.sqrt_sq hsp.2.2.1.le]
    exact Real.sqrt_le_sqrt hsq
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hv_re : 0 < (star z_s.ofLp ⬝ᵥ v.ofLp).re :=
    lt_of_lt_of_le (Real.sqrt_pos.2 (by linarith)) hge_sqrt
  have hM_spec := canonicalPrincipalEigenvector_spec hn hz_s hM.1 hM.2
  exact eq_of_canonicalPrincipalEigenvector_spec hn hz_s hM.1 hM.2
    hM_spec.1 hM_spec.2.1 hM_spec.2.2.1 hM_spec.2.2.2
    hv_norm hv_max hv_re hv_im

/-- `canonicalPrincipalEigenvector z_s` is Borel measurable whenever
$z_s \in \mathrm{complexUnitTorus}\,n$. -/
theorem measurable_canonicalPrincipalEigenvector {n : ℕ}
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n) :
    Measurable (canonicalPrincipalEigenvector z_s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hconst : canonicalPrincipalEigenvector z_s = fun _ ↦ ((Real.sqrt 0)⁻¹ : ℝ) • z_s := by
      ext W; simp [canonicalPrincipalEigenvector]
    rw [hconst]; exact measurable_const
  · let U : Set (Matrix (Fin n) (Fin n) ℂ) := {W | W.IsHermitian ∧ ‖W‖ < (n : ℝ) / 4}
    have hU_meas : MeasurableSet U := by
      have h1 : MeasurableSet {W : Matrix (Fin n) (Fin n) ℂ | W.IsHermitian} := by
        have heq : {W : Matrix (Fin n) (Fin n) ℂ | W.IsHermitian} =
            ⋂ i : Fin n, ⋂ j : Fin n, {W : Matrix (Fin n) (Fin n) ℂ | star (W j i) = W i j} := by
          ext W; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun h i j ↦ h.apply i j, fun h ↦ Matrix.IsHermitian.ext h⟩
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          measurableSet_eq_fun (continuous_star.measurable.comp Matrix.measurable_apply)
            Matrix.measurable_apply
      have h2 : MeasurableSet {W : Matrix (Fin n) (Fin n) ℂ | ‖W‖ < (n : ℝ) / 4} :=
        (isOpen_lt continuous_norm continuous_const).measurableSet
      exact h1.inter h2
    have hcont := continuousOn_canonicalPrincipalEigenvector hn_pos hz_s
    refine measurable_of_isOpen fun s hs ↦ ?_
    have hdecomp : canonicalPrincipalEigenvector z_s ⁻¹' s =
        (canonicalPrincipalEigenvector z_s ⁻¹' s ∩ U) ∪
          (canonicalPrincipalEigenvector z_s ⁻¹' s ∩ Uᶜ) := (Set.inter_union_compl _ U).symm
    rw [hdecomp]
    refine MeasurableSet.union ?_ ?_
    · obtain ⟨t, ht_open, ht_eq⟩ := continuousOn_iff'.1 hcont s hs
      rw [ht_eq]
      exact ht_open.measurableSet.inter hU_meas
    · by_cases hc : ((Real.sqrt n)⁻¹ : ℝ) • z_s ∈ s
      · have heq : canonicalPrincipalEigenvector z_s ⁻¹' s ∩ Uᶜ = Uᶜ := by
          ext W
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
            and_iff_right_iff_imp]
          intro hW
          have hnot : ¬(1 ≤ n ∧ z_s ∈ complexUnitTorus n ∧ W.IsHermitian ∧ ‖W‖ < (n : ℝ) / 4) :=
            fun h ↦ hW ⟨h.2.2.1, h.2.2.2⟩
          rw [canonicalPrincipalEigenvector, dite_eq_right_of_eq_false (eq_false hnot)]
          exact hc
        rw [heq]; exact hU_meas.compl
      · have heq : canonicalPrincipalEigenvector z_s ⁻¹' s ∩ Uᶜ = ∅ := by
          ext W; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hmem hW
          have hnot : ¬(1 ≤ n ∧ z_s ∈ complexUnitTorus n ∧ W.IsHermitian ∧ ‖W‖ < (n : ℝ) / 4) :=
            fun h ↦ hW ⟨h.2.2.1, h.2.2.2⟩
          rw [canonicalPrincipalEigenvector, dite_eq_right_of_eq_false (eq_false hnot)] at hmem
          exact hc hmem
        rw [heq]; exact MeasurableSet.empty

/-! ### 4. Davis–Kahan $\ell_2$ perturbation bound -/

/-- Davis–Kahan $\ell_2$ alignment bound for `canonicalPrincipalEigenvector z_s W`:
$\|u - n^{-1/2} z_s\| \le 2 \sqrt{2}\,\|W\| / n$ whenever $W$ is Hermitian and $\|W\| < n / 4$. -/
theorem norm_canonicalPrincipalEigenvector_sub_unit_le {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_lt : ‖W‖ < (n : ℝ) / 4) :
    ‖canonicalPrincipalEigenvector z_s W - ((Real.sqrt n)⁻¹ : ℝ) • z_s‖ ≤
      2 * Real.sqrt 2 * ‖W‖ / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  set u := canonicalPrincipalEigenvector z_s W
  let e : EuclideanSpace ℂ (Fin n) := ((Real.sqrt n)⁻¹ : ℝ) • z_s
  let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
  have hC : C.IsHermitian := (isHermitian_vecMulVec_self z_s).add hW
  have hspec := canonicalPrincipalEigenvector_spec hn hz_s hW hW_lt
  have hprops := spiked_principalEigenvector_properties hn hz_s hW hW_lt hspec.1 hspec.2.1
  have he_norm : ‖e‖ = 1 := norm_unitScaled_torus hn hz_s
  have hu_norm : ‖u‖ = 1 := hspec.1
  set lam : ℝ := (star u.ofLp ⬝ᵥ (C *ᵥ u.ofLp)).re
  have hCu : C *ᵥ u.ofLp = (lam : ℂ) • u.ofLp :=
    mulVec_eq_rayleigh_smul_of_isMax_rayleigh hC hu_norm hspec.2.1
  have hinner_zsu : ⟪z_s, u⟫_ℂ = ((star z_s.ofLp ⬝ᵥ u.ofLp).re : ℂ) := by
    rw [inner_eq_star_dotProduct]
    exact Complex.ext rfl (by simpa using hspec.2.2.2)
  set α : ℝ := (Real.sqrt n)⁻¹ * (star z_s.ofLp ⬝ᵥ u.ofLp).re
  have hα_pos : 0 < α := mul_pos (inv_pos.2 hsqrt_pos) hspec.2.2.1
  have hinner_eu : ⟪e, u⟫_ℂ = (α : ℂ) := by
    change ⟪((Real.sqrt n)⁻¹ : ℝ) • z_s, u⟫_ℂ = (α : ℂ)
    rw [real_smul_eq_complex_smul, inner_smul_left, hinner_zsu, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
  let u_perp : EuclideanSpace ℂ (Fin n) := u - (α : ℂ) • e
  have horth_e : ⟪e, u_perp⟫_ℂ = 0 := by
    simp only [u_perp, inner_sub_right, inner_smul_right, hinner_eu, inner_self_eq_norm_sq_to_K,
      he_norm]
    simp
  have horth_zs : ⟪u_perp, z_s⟫_ℂ = 0 := by
    have hz_eq : z_s = (Real.sqrt n : ℝ) • e := by
      simp [e, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne']
    have h0 : ⟪u_perp, e⟫_ℂ = 0 := by rw [← inner_conj_symm, horth_e, map_zero]
    rw [hz_eq, real_smul_eq_complex_smul, inner_smul_right, h0, mul_zero]
  have hu_perp_eq : (lam : ℂ) * ((‖u_perp‖ ^ 2 : ℝ) : ℂ) =
      ⟪u_perp, WithLp.toLp 2 (W *ᵥ u.ofLp)⟫_ℂ := by
    have h1 : ⟪u_perp, WithLp.toLp 2 (C *ᵥ u.ofLp)⟫_ℂ =
        (lam : ℂ) * ((‖u_perp‖ ^ 2 : ℝ) : ℂ) := by
      have hCu_lp : WithLp.toLp 2 (C *ᵥ u.ofLp) = (lam : ℂ) • u := by ext i; simp [hCu]
      have h0 : ⟪u_perp, e⟫_ℂ = 0 := by rw [← inner_conj_symm, horth_e, map_zero]
      have hu_decomp : u = (α : ℂ) • e + u_perp := by simp [u_perp]
      rw [hCu_lp, inner_smul_right, hu_decomp, inner_add_right, inner_smul_right, h0, mul_zero,
        zero_add, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have h2 : ⟪u_perp, WithLp.toLp 2 (C *ᵥ u.ofLp)⟫_ℂ =
        ⟪u_perp, WithLp.toLp 2 (W *ᵥ u.ofLp)⟫_ℂ := by
      have hsplit : WithLp.toLp 2 (C *ᵥ u.ofLp) =
          ⟪z_s, u⟫_ℂ • z_s + WithLp.toLp 2 (W *ᵥ u.ofLp) := by
        ext i; simp [C, Matrix.add_mulVec, vecMulVec_self_mulVec]
      rw [hsplit, inner_add_right, inner_smul_right, horth_zs, mul_zero, zero_add]
    exact h1.symm.trans h2
  have hlam_ge : (n : ℝ) / 2 ≤ lam := by linarith [hprops.1]
  have hlam_pos : 0 < lam := by linarith
  have hu_perp_le : ‖u_perp‖ ≤ 2 * ‖W‖ / (n : ℝ) := by
    by_cases h0 : ‖u_perp‖ = 0
    · rw [h0]; positivity
    · have hp : 0 < ‖u_perp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hnorm_eq : lam * ‖u_perp‖ ^ 2 = ‖⟪u_perp, WithLp.toLp 2 (W *ᵥ u.ofLp)⟫_ℂ‖ := by
        simpa [norm_mul, Real.norm_of_nonneg hlam_pos.le, Real.norm_of_nonneg (sq_nonneg _)] using
          congrArg norm hu_perp_eq
      have hcs : ‖⟪u_perp, WithLp.toLp 2 (W *ᵥ u.ofLp)⟫_ℂ‖ ≤ ‖u_perp‖ * ‖W‖ := by
        calc ‖⟪u_perp, WithLp.toLp 2 (W *ᵥ u.ofLp)⟫_ℂ‖
              ≤ ‖u_perp‖ * ‖WithLp.toLp 2 (W *ᵥ u.ofLp)‖ := norm_inner_le_norm _ _
          _ ≤ ‖u_perp‖ * (‖W‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec u) (norm_nonneg _)
          _ = ‖u_perp‖ * ‖W‖ := by rw [hu_norm, mul_one]
      have hdiv : lam * ‖u_perp‖ ≤ ‖W‖ := by nlinarith
      rw [le_div_iff₀ hn_pos]; nlinarith
  have hdk_le := (norm_sub_le_sqrt_two_mul_orth hu_norm he_norm hα_pos.le hinner_eu).2
  exact hdk_le.trans ((mul_le_mul_of_nonneg_left hu_perp_le (Real.sqrt_nonneg 2)).trans_eq
    (by ring))

/-! ### 5. Entrywise, torus-projection, and leave-one-out eigenvector bounds -/

private lemma opNorm_zeroRowCol_le {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    ‖zeroRowCol W k‖ ≤ ‖W‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W) fun x ↦ ?_
  let Px : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i ↦ if i = k then 0 else x i
  have hPx_le : ‖Px‖ ≤ ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    change ‖if i = k then (0 : ℂ) else x i‖ ^ 2 ≤ ‖x i‖ ^ 2
    split_ifs
    · simp
    · exact le_rfl
  have hmul_le : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (zeroRowCol W k))
      x‖ ≤ ‖WithLp.toLp 2 (W *ᵥ Px.ofLp)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have happly : (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        (zeroRowCol W k)) x) i = if i = k then 0 else (W *ᵥ Px.ofLp) i := by
      change (zeroRowCol W k *ᵥ x.ofLp) i = _
      simp only [mulVec, dotProduct, zeroRowCol_apply]
      by_cases hi : i = k
      · simp [hi]
      · simp only [hi, false_or, ↓reduceIte]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (if j = k then 0 else W i j) * x j = W i j * (if j = k then 0 else x j)
        split_ifs <;> simp
    rw [happly]
    split_ifs
    · simp
    · exact le_rfl
  exact hmul_le.trans ((W.l2_opNorm_mulVec Px).trans
    (mul_le_mul_of_nonneg_left hPx_le (norm_nonneg W)))

private lemma norm_col_le_opNorm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    ‖(WithLp.toLp 2 fun l : Fin n ↦ W l k : EuclideanSpace ℂ (Fin n))‖ ≤ ‖W‖ := by
  let ek : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single k (1 : ℂ)
  have hek_norm : ‖ek‖ = 1 := by simp [ek, PiLp.norm_single]
  have hcol : (WithLp.toLp 2 fun l : Fin n ↦ W l k : EuclideanSpace ℂ (Fin n)) =
      WithLp.toLp 2 (W *ᵥ ek.ofLp) := by
    ext l
    simp only [mulVec, dotProduct, ek]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hcol]
  simpa [hek_norm] using W.l2_opNorm_mulVec ek

private lemma norm_sub_zeroRowCol_mulVec_le_aux {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsHermitian) {k : Fin n} (hW_diag : W k k = 0) (z : EuclideanSpace ℂ (Fin n)) :
    let wk : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l ↦ W l k
    ‖WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ z.ofLp)‖ ≤ ‖⟪wk, z⟫_ℂ‖ + ‖wk‖ * ‖z k‖ := by
  intro wk
  have hsplit : WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ z.ofLp) =
      EuclideanSpace.single k ⟪wk, z⟫_ℂ + z k • wk := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mulVec, dotProduct,
      Matrix.sub_apply, zeroRowCol_apply, wk]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, true_or, sub_zero, hW_diag,
        mul_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← hW.apply i j, Complex.star_def, mul_comm]
    · simp only [hik, ↓reduceIte, zero_add, false_or]
      have hsum : (∑ j : Fin n, (W i j - if j = k then 0 else W i j) * z j) = W i k * z k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hsum, mul_comm]
  rw [hsplit]
  refine (norm_add_le _ _).trans_eq ?_
  rw [PiLp.norm_single, norm_smul, mul_comm]

private lemma norm_torusProj_sub_le_four {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ∀ k : Fin n, (1 / 2 : ℝ) ≤ ‖x k‖) (hy : ∀ k : Fin n, (1 / 2 : ℝ) ≤ ‖y k‖) :
    ‖torusProj x - torusProj y‖ ≤ 4 * ‖x - y‖ := by
  have hcoord (k : Fin n) : ‖(torusProj x - torusProj y) k‖ ≤ 4 * ‖(x - y) k‖ := by
    have hxk_pos : 0 < ‖x k‖ := lt_of_lt_of_le (by norm_num) (hx k)
    have hyk_pos : 0 < ‖y k‖ := lt_of_lt_of_le (by norm_num) (hy k)
    have hxk_ne : x k ≠ 0 := norm_pos_iff.1 hxk_pos
    have hyk_ne : y k ≠ 0 := norm_pos_iff.1 hyk_pos
    change ‖torusProj x k - torusProj y k‖ ≤ 4 * ‖x k - y k‖
    rw [torusProj_apply, torusProj_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hxk_ne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hyk_ne)]
    let ux : ℂ := ((‖x k‖⁻¹ : ℝ) : ℂ) * x k
    let uy : ℂ := ((‖y k‖⁻¹ : ℝ) : ℂ) * y k
    have huy : ‖uy‖ = 1 := by simp [uy, inv_mul_cancel₀ hyk_pos.ne']
    have hx_eq : (‖x k‖ : ℂ) * ux = x k := by
      simp only [ux, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hxk_pos.ne',
        Complex.ofReal_one, one_mul]
    have hy_eq : (‖y k‖ : ℂ) * uy = y k := by
      simp only [uy, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hyk_pos.ne',
        Complex.ofReal_one, one_mul]
    have hsub : (‖x k‖ : ℂ) * (ux - uy) = (x k - y k) - (((‖x k‖ - ‖y k‖ : ℝ) : ℂ) * uy) := by
      calc (‖x k‖ : ℂ) * (ux - uy) = (‖x k‖ : ℂ) * ux - (‖x k‖ : ℂ) * uy := by ring
        _ = x k - (‖x k‖ : ℂ) * uy := by rw [hx_eq]
        _ = (x k - (‖y k‖ : ℂ) * uy) - (((‖x k‖ - ‖y k‖ : ℝ) : ℂ) * uy) := by push_cast; ring
        _ = (x k - y k) - (((‖x k‖ - ‖y k‖ : ℝ) : ℂ) * uy) := by rw [hy_eq]
    have h1 : ‖x k‖ * ‖ux - uy‖ = ‖(‖x k‖ : ℂ) * (ux - uy)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hxk_pos.le]
    have h2 : ‖(((‖x k‖ - ‖y k‖ : ℝ) : ℂ) * uy)‖ ≤ ‖x k - y k‖ := by
      rw [norm_mul, huy, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_norm_sub_norm_le (x k) (y k)
    have h3 : ‖x k‖ * ‖ux - uy‖ ≤ 2 * ‖x k - y k‖ := by
      rw [h1, hsub]
      calc ‖(x k - y k) - (((‖x k‖ - ‖y k‖ : ℝ) : ℂ) * uy)‖
            ≤ ‖x k - y k‖ + ‖(((‖x k‖ - ‖y k‖ : ℝ) : ℂ) * uy)‖ := norm_sub_le _ _
        _ ≤ ‖x k - y k‖ + ‖x k - y k‖ := add_le_add le_rfl h2
        _ = 2 * ‖x k - y k‖ := by ring
    have h4 : (1 / 2 : ℝ) * ‖ux - uy‖ ≤ 2 * ‖x k - y k‖ :=
      (mul_le_mul_of_nonneg_right (hx k) (norm_nonneg _)).trans h3
    linarith
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hsum : ∑ k : Fin n, ‖(torusProj x - torusProj y) k‖ ^ 2 ≤ (4 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hcoord k) 2
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

private lemma loo_orth_residual_le {n : ℕ} (hn : 16 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    (hW_op : ‖W‖ ≤ (n : ℝ) / 100) (k : Fin n) (hW_diag_k : W k k = 0) :
    let u := canonicalPrincipalEigenvector z_s W
    let v := canonicalPrincipalEigenvector z_s (zeroRowCol W k)
    let wk : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l ↦ W l k
    ∃ α : ℂ, ‖α‖ = 1 ∧ ∃ r_norm : ℝ, 0 ≤ r_norm ∧
      ‖α • u - v‖ ≤ Real.sqrt 2 * r_norm ∧
      r_norm ≤ (2 / (n : ℝ)) * (‖⟪wk, u⟫_ℂ‖ + ‖W‖ * ‖u k‖) := by
  intro u v wk
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hW_lt : ‖W‖ < (n : ℝ) / 4 := by linarith
  have hWk : (zeroRowCol W k).IsHermitian := IsHermitian.zeroRowCol hW k
  have hWk_le : ‖zeroRowCol W k‖ ≤ ‖W‖ := opNorm_zeroRowCol_le W k
  have hWk_lt : ‖zeroRowCol W k‖ < (n : ℝ) / 4 := lt_of_le_of_lt hWk_le hW_lt
  let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
  let Ck := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + zeroRowCol W k
  have hC : C.IsHermitian := (isHermitian_vecMulVec_self z_s).add hW
  have hCk : Ck.IsHermitian := (isHermitian_vecMulVec_self z_s).add hWk
  have hu_spec := canonicalPrincipalEigenvector_spec hn1 hz_s hW hW_lt
  have hv_spec := canonicalPrincipalEigenvector_spec hn1 hz_s hWk hWk_lt
  have hu_norm : ‖u‖ = 1 := hu_spec.1; have hv_norm : ‖v‖ = 1 := hv_spec.1
  have hu_props := spiked_principalEigenvector_properties hn1 hz_s hW hW_lt hu_norm hu_spec.2.1
  have hv_props := spiked_principalEigenvector_properties hn1 hz_s hWk hWk_lt hv_norm hv_spec.2.1
  set lam : ℝ := (star u.ofLp ⬝ᵥ (C *ᵥ u.ofLp)).re
  set μk : ℝ := (star v.ofLp ⬝ᵥ (Ck *ᵥ v.ofLp)).re
  have hCu : C *ᵥ u.ofLp = (lam : ℂ) • u.ofLp :=
    mulVec_eq_rayleigh_smul_of_isMax_rayleigh hC hu_norm hu_spec.2.1
  have hCkv : Ck *ᵥ v.ofLp = (μk : ℂ) • v.ofLp :=
    mulVec_eq_rayleigh_smul_of_isMax_rayleigh hCk hv_norm hv_spec.2.1
  obtain ⟨α, hα_norm, hinner_vu'⟩ := exists_unit_phase_align v u
  let u' : EuclideanSpace ℂ (Fin n) := α • u
  have hu'_norm : ‖u'‖ = 1 := by rw [norm_smul, hα_norm, hu_norm, mul_one]
  set γ : ℝ := ‖⟪v, u⟫_ℂ‖
  let r : EuclideanSpace ℂ (Fin n) := u' - (γ : ℂ) • v
  have horth_vr : ⟪v, r⟫_ℂ = 0 := by
    simp only [r, u', inner_sub_right, inner_smul_right, hinner_vu',
      inner_self_eq_norm_sq_to_K, hv_norm]; simp
  have horth_rv : ⟪r, v⟫_ℂ = 0 := by rw [← inner_conj_symm, horth_vr, map_zero]
  have hdiff_le : ‖u' - v‖ ≤ Real.sqrt 2 * ‖r‖ :=
    (norm_sub_le_sqrt_two_mul_orth hu'_norm hv_norm (norm_nonneg _) hinner_vu').2
  have hCkr_eq : star r.ofLp ⬝ᵥ (Ck *ᵥ r.ofLp) = (lam : ℂ) * ((‖r‖ ^ 2 : ℝ) : ℂ) -
      ⟪r, WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ u'.ofLp)⟫_ℂ := by
    rw [← inner_eq_star_dotProduct r (WithLp.toLp 2 (Ck *ᵥ r.ofLp))]
    have hsplit : WithLp.toLp 2 (Ck *ᵥ r.ofLp) =
        WithLp.toLp 2 (Ck *ᵥ u'.ofLp) - (γ : ℂ) • WithLp.toLp 2 (Ck *ᵥ v.ofLp) := by
      ext i; simp [r, Matrix.mulVec_sub, Matrix.mulVec_smul]
    have hCkv_orth : ⟪r, WithLp.toLp 2 (Ck *ᵥ v.ofLp)⟫_ℂ = 0 := by
      have hto : WithLp.toLp 2 (Ck *ᵥ v.ofLp) = (μk : ℂ) • v := by ext i; simp [hCkv]
      rw [hto, inner_smul_right, horth_rv, mul_zero]
    have hCku' : WithLp.toLp 2 (Ck *ᵥ u'.ofLp) =
        (lam : ℂ) • u' - WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ u'.ofLp) := by
      have hCu' : C *ᵥ u'.ofLp = (lam : ℂ) • u'.ofLp := by
        change C *ᵥ (α • u.ofLp) = (lam : ℂ) • (α • u.ofLp); rw [Matrix.mulVec_smul, hCu, smul_comm]
      have hCk_eq : Ck = C - (W - zeroRowCol W k) := by dsimp only [C, Ck]; abel
      ext i; rw [hCk_eq, Matrix.sub_mulVec, hCu']; simp
    rw [hsplit, inner_sub_right, inner_smul_right, hCkv_orth, mul_zero, sub_zero, hCku',
      inner_sub_right, inner_smul_right]
    congr 1
    rw [show u' = (γ : ℂ) • v + r by simp [r], inner_add_right, inner_smul_right, horth_rv,
      mul_zero, zero_add, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have hCkr_re_le : (star r.ofLp ⬝ᵥ (Ck *ᵥ r.ofLp)).re ≤ ‖W‖ * ‖r‖ ^ 2 :=
    (hv_props.2.1 r horth_vr).trans (mul_le_mul_of_nonneg_right hWk_le (sq_nonneg _))
  have hCkr_re_eq : (star r.ofLp ⬝ᵥ (Ck *ᵥ r.ofLp)).re =
      lam * ‖r‖ ^ 2 - (⟪r, WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ u'.ofLp)⟫_ℂ).re := by
    rw [hCkr_eq, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hdiff_mul_le : ‖WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ u'.ofLp)‖ ≤
      ‖⟪wk, u⟫_ℂ‖ + ‖W‖ * ‖u k‖ := by
    have h1 := norm_sub_zeroRowCol_mulVec_le_aux hW hW_diag_k u'; dsimp only at h1
    have h2 : ‖⟪wk, u'⟫_ℂ‖ = ‖⟪wk, u⟫_ℂ‖ := by
      change ‖⟪wk, α • u⟫_ℂ‖ = _; rw [inner_smul_right, norm_mul, hα_norm, one_mul]
    have h3 : ‖u' k‖ = ‖u k‖ := by change ‖α * u k‖ = ‖u k‖; rw [norm_mul, hα_norm, one_mul]
    rw [h2, h3] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (norm_col_le_opNorm W k)
      (norm_nonneg _)))
  have hr_le_1 : ‖r‖ ≤ (2 / (n : ℝ)) * (‖⟪wk, u⟫_ℂ‖ + ‖W‖ * ‖u k‖) := by
    have hgap : (n : ℝ) / 2 ≤ lam - ‖W‖ := by linarith [hu_props.1]
    by_cases hr0 : ‖r‖ = 0
    · rw [hr0]; positivity
    · have hr_pos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      have hre_le : (⟪r, WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ u'.ofLp)⟫_ℂ).re ≤
          ‖r‖ * (‖⟪wk, u⟫_ℂ‖ + ‖W‖ * ‖u k‖) :=
        (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hdiff_mul_le (norm_nonneg _)))
      have hmul : (n : ℝ) / 2 * ‖r‖ ^ 2 ≤ ‖r‖ * (‖⟪wk, u⟫_ℂ‖ + ‖W‖ * ‖u k‖) := by
        nlinarith [sq_nonneg ‖r‖]
      have hcancel : (n : ℝ) / 2 * ‖r‖ ≤ ‖⟪wk, u⟫_ℂ‖ + ‖W‖ * ‖u k‖ := by nlinarith
      rw [show (2 / (n : ℝ)) * (‖⟪wk, u⟫_ℂ‖ + ‖W‖ * ‖u k‖) =
          (2 * (‖⟪wk, u⟫_ℂ‖ + ‖W‖ * ‖u k‖)) / (n : ℝ) by ring, le_div_iff₀ hn_pos]; linarith
  exact ⟨α, hα_norm, ‖r‖, norm_nonneg r, hdiff_le, hr_le_1⟩

private lemma loo_eigenvector_residual_bound {n : ℕ} (hn : 16 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    (hW_op : ‖W‖ ≤ (n : ℝ) / 100) {b_eig : ℝ} (hb0 : 0 ≤ b_eig) (k : Fin n)
    (hW_diag_k : W k k = 0)
    (hloo_k : ‖∑ l : Fin n, star (W l k) *
      canonicalPrincipalEigenvector z_s (zeroRowCol W k) l‖ ≤ b_eig) :
    let u := canonicalPrincipalEigenvector z_s W
    let v := canonicalPrincipalEigenvector z_s (zeroRowCol W k)
    let wk : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l ↦ W l k
    ∃ α : ℂ, ‖α‖ = 1 ∧
      ‖α • u - v‖ ≤ Real.sqrt 2 * ((4 / (n : ℝ)) * b_eig + (4 * ‖W‖ / (n : ℝ)) * ‖u k‖) ∧
      ‖⟪wk, u⟫_ℂ‖ ≤ 2 * b_eig + (4 * Real.sqrt 2 * ‖W‖ ^ 2 / (n : ℝ)) * ‖u k‖ := by
  intro u v wk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨α, hα_norm, r, hr0, hdiff_le, hr_le_1⟩ :=
    loo_orth_residual_le hn hz_s hW hW_op k hW_diag_k
  have hwk_le : ‖wk‖ ≤ ‖W‖ := norm_col_le_opNorm W k
  have hwku_le_1 : ‖⟪wk, u⟫_ℂ‖ ≤ b_eig + Real.sqrt 2 * ‖W‖ * r := by
    have hinner_v : ⟪wk, v⟫_ℂ = ∑ l : Fin n, star (W l k) * v l := by
      rw [inner_eq_star_dotProduct]; rfl
    have h1 : ‖⟪wk, u⟫_ℂ‖ = ‖⟪wk, α • u⟫_ℂ‖ := by
      rw [inner_smul_right, norm_mul, hα_norm, one_mul]
    rw [h1, show ⟪wk, α • u⟫_ℂ = ⟪wk, v⟫_ℂ + ⟪wk, α • u - v⟫_ℂ by
      rw [← inner_add_right, add_sub_cancel]]
    calc ‖⟪wk, v⟫_ℂ + ⟪wk, α • u - v⟫_ℂ‖
          ≤ ‖⟪wk, v⟫_ℂ‖ + ‖⟪wk, α • u - v⟫_ℂ‖ := norm_add_le _ _
      _ ≤ b_eig + ‖wk‖ * ‖α • u - v‖ := add_le_add (hinner_v ▸ hloo_k) (norm_inner_le_norm _ _)
      _ ≤ b_eig + ‖W‖ * (Real.sqrt 2 * r) :=
          add_le_add le_rfl (mul_le_mul hwk_le hdiff_le (norm_nonneg _) (norm_nonneg W))
      _ = b_eig + Real.sqrt 2 * ‖W‖ * r := by ring
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcoef_le : 2 * Real.sqrt 2 * ‖W‖ / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]; nlinarith [norm_nonneg W]
  have hr_le : r ≤ (4 / (n : ℝ)) * b_eig + (4 * ‖W‖ / (n : ℝ)) * ‖u k‖ := by
    have hsub : r ≤ (2 / (n : ℝ)) * (b_eig + Real.sqrt 2 * ‖W‖ * r + ‖W‖ * ‖u k‖) :=
      hr_le_1.trans (mul_le_mul_of_nonneg_left (add_le_add hwku_le_1 le_rfl) (by positivity))
    have heq : (2 / (n : ℝ)) * (b_eig + Real.sqrt 2 * ‖W‖ * r + ‖W‖ * ‖u k‖) =
        (2 / (n : ℝ)) * b_eig + (2 * Real.sqrt 2 * ‖W‖ / (n : ℝ)) * r +
          (2 * ‖W‖ / (n : ℝ)) * ‖u k‖ := by ring
    have hhalf : (1 / 2 : ℝ) * r ≤ (1 - 2 * Real.sqrt 2 * ‖W‖ / (n : ℝ)) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr0
    have hmul2 : 2 * ((2 / (n : ℝ)) * b_eig + (2 * ‖W‖ / (n : ℝ)) * ‖u k‖) =
        (4 / (n : ℝ)) * b_eig + (4 * ‖W‖ / (n : ℝ)) * ‖u k‖ := by ring
    linarith
  have hwku_le : ‖⟪wk, u⟫_ℂ‖ ≤ 2 * b_eig + (4 * Real.sqrt 2 * ‖W‖ ^ 2 / (n : ℝ)) * ‖u k‖ := by
    have h1 := hwku_le_1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr_le (by positivity)))
    have h2 : Real.sqrt 2 * ‖W‖ * (4 / (n : ℝ)) ≤ 1 := by
      rw [show Real.sqrt 2 * ‖W‖ * (4 / (n : ℝ)) = 4 * Real.sqrt 2 * ‖W‖ / (n : ℝ) by ring,
        div_le_iff₀ hn_pos]; nlinarith [norm_nonneg W]
    have h3 : Real.sqrt 2 * ‖W‖ * ((4 / (n : ℝ)) * b_eig + (4 * ‖W‖ / (n : ℝ)) * ‖u k‖) =
        (Real.sqrt 2 * ‖W‖ * (4 / (n : ℝ))) * b_eig +
          (4 * Real.sqrt 2 * ‖W‖ ^ 2 / (n : ℝ)) * ‖u k‖ := by ring
    have h4 : (Real.sqrt 2 * ‖W‖ * (4 / (n : ℝ))) * b_eig ≤ 1 * b_eig :=
      mul_le_mul_of_nonneg_right h2 hb0
    linarith
  exact ⟨α, hα_norm, hdiff_le.trans (mul_le_mul_of_nonneg_left hr_le (Real.sqrt_nonneg 2)), hwku_le⟩

private lemma principalEigenvector_inner_diff_le {n : ℕ} (hn : 16 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_op : ‖W‖ ≤ (n : ℝ) / 100) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    let u := canonicalPrincipalEigenvector z_s W
    let lam : ℝ := (star u.ofLp ⬝ᵥ (C *ᵥ u.ofLp)).re
    (99 / 100 : ℝ) * (n : ℝ) ≤ lam ∧
      ‖(Real.sqrt n : ℂ) * ⟪z_s, u⟫_ℂ - (lam : ℂ)‖ ≤ (2 / 100 : ℝ) * (n : ℝ) := by
  intro C u lam
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hW_lt : ‖W‖ < (n : ℝ) / 4 := by linarith
  have hu_spec := canonicalPrincipalEigenvector_spec hn1 hz_s hW hW_lt
  have hu_props := spiked_principalEigenvector_properties hn1 hz_s hW hW_lt hu_spec.1 hu_spec.2.1
  have hlam_low : (99 / 100 : ℝ) * (n : ℝ) ≤ lam := by linarith [hu_props.1]
  have hlam_hi : lam ≤ (101 / 100 : ℝ) * (n : ℝ) := by
    have hq : lam = ‖⟪z_s, u⟫_ℂ‖ ^ 2 + (star u.ofLp ⬝ᵥ (W *ᵥ u.ofLp)).re :=
      quadForm_spiked_re z_s W u
    have h1 : ‖⟪z_s, u⟫_ℂ‖ ≤ Real.sqrt n :=
      (norm_inner_le_norm z_s u).trans_eq (by rw [norm_eq_sqrt_of_mem_unitTorus hz_s, hu_spec.1,
        mul_one])
    have hzs_u : ‖⟪z_s, u⟫_ℂ‖ ^ 2 ≤ (n : ℝ) := by
      simpa [Real.sq_sqrt hn_pos.le] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hWu := abs_re_quadForm_le_opNorm W u; rw [hu_spec.1, one_pow, mul_one] at hWu
    linarith [(abs_le.1 hWu).2]
  let e : EuclideanSpace ℂ (Fin n) := ((Real.sqrt n)⁻¹ : ℝ) • z_s
  have hinner_zsu : ⟪z_s, u⟫_ℂ = ((star z_s.ofLp ⬝ᵥ u.ofLp).re : ℂ) := by
    rw [inner_eq_star_dotProduct]; exact Complex.ext rfl (by simpa using hu_spec.2.2.2)
  set α : ℝ := (Real.sqrt n)⁻¹ * (star z_s.ofLp ⬝ᵥ u.ofLp).re
  have hinner_eu : ⟪e, u⟫_ℂ = (α : ℂ) := by
    change ⟪((Real.sqrt n)⁻¹ : ℝ) • z_s, u⟫_ℂ = (α : ℂ)
    rw [real_smul_eq_complex_smul, inner_smul_left, hinner_zsu, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
  have hdiff_sq := (norm_sub_le_sqrt_two_mul_orth hu_spec.1 (norm_unitScaled_torus hn1 hz_s)
    (mul_nonneg (inv_nonneg.2 hsqrt_pos.le) hu_spec.2.2.1.le) hinner_eu).1
  have hdk_sq : ‖u - e‖ ^ 2 ≤ (2 * Real.sqrt 2 * ‖W‖ / (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_canonicalPrincipalEigenvector_sub_unit_le hn1 hz_s hW hW_lt) 2
  have h1_sub_α : 1 - α ≤ 4 * (‖W‖ / (n : ℝ)) ^ 2 := by
    have heq : (2 * Real.sqrt 2 * ‖W‖ / (n : ℝ)) ^ 2 = 8 * (‖W‖ / (n : ℝ)) ^ 2 := by
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    linarith
  have hα_ge : (99 / 100 : ℝ) ≤ α := by
    have hsq_le : (‖W‖ / (n : ℝ)) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hn_pos).2 (by linarith)) 2
    linarith
  have hα_le : α ≤ 1 := by linarith [sq_nonneg ‖u - e‖]
  have hreal_eq : (Real.sqrt n : ℂ) * ⟪z_s, u⟫_ℂ - (lam : ℂ) = (((n : ℝ) * α - lam : ℝ) : ℂ) := by
    rw [hinner_zsu, ← Complex.ofReal_mul, ← Complex.ofReal_sub]; congr 1
    dsimp only [α]; field_simp [hsqrt_pos.ne']
    calc Real.sqrt n * (Real.sqrt n * (star z_s.ofLp ⬝ᵥ u.ofLp).re - lam)
          = (Real.sqrt n * Real.sqrt n) * (star z_s.ofLp ⬝ᵥ u.ofLp).re - Real.sqrt n * lam := by
            ring
      _ = (star z_s.ofLp ⬝ᵥ u.ofLp).re * (n : ℝ) - Real.sqrt n * lam := by
          rw [Real.mul_self_sqrt hn_pos.le]; ring
  refine ⟨hlam_low, ?_⟩
  rw [hreal_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> nlinarith

private lemma principalEigenvector_entrywise_bounds {n : ℕ} (hn : 16 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    (hW_op : ‖W‖ ≤ (n : ℝ) / 100) {b_eig : ℝ} (hb0 : 0 ≤ b_eig)
    (hb_eig : b_eig ≤ Real.sqrt n / 100)
    (hloo_eig : ∀ k : Fin n,
      ‖∑ l : Fin n, star (W l k) * canonicalPrincipalEigenvector z_s (zeroRowCol W k) l‖ ≤ b_eig)
    (k : Fin n) (hW_diag_k : W k k = 0) :
    let u := canonicalPrincipalEigenvector z_s W
    (3 / 4 : ℝ) ≤ ‖(Real.sqrt n : ℂ) * u k‖ ∧ ‖u k‖ ≤ 2 / Real.sqrt n := by
  intro u
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hsqrt_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hW_lt : ‖W‖ < (n : ℝ) / 4 := by linarith
  let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
  have hC : C.IsHermitian := (isHermitian_vecMulVec_self z_s).add hW
  have hu_spec := canonicalPrincipalEigenvector_spec hn1 hz_s hW hW_lt
  set lam : ℝ := (star u.ofLp ⬝ᵥ (C *ᵥ u.ofLp)).re
  have hCu : C *ᵥ u.ofLp = (lam : ℂ) • u.ofLp :=
    mulVec_eq_rayleigh_smul_of_isMax_rayleigh hC hu_spec.1 hu_spec.2.1
  obtain ⟨hlam_low, hinner_diff⟩ := principalEigenvector_inner_diff_le hn hz_s hW hW_op
  have hlam_pos : 0 < lam := by linarith
  let wk : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l : Fin n ↦ W l k
  have hcoord_eq : (lam : ℂ) * u k = z_s k * ⟪z_s, u⟫_ℂ + ⟪wk, u⟫_ℂ := by
    have hk := congrFun hCu k
    simp only [C, Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecMulVec_self_mulVec] at hk
    have hWu_k : (W *ᵥ u.ofLp) k = ⟪wk, u⟫_ℂ := by
      rw [inner_eq_star_dotProduct]; simp only [mulVec, dotProduct, Pi.star_apply, wk]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← hW.apply k l]
    rw [hWu_k] at hk; linear_combination -hk
  obtain ⟨_, _, _, hwku_le⟩ :=
    loo_eigenvector_residual_bound hn hz_s hW hW_op hb0 k hW_diag_k (hloo_eig k)
  have hW2_le : 4 * Real.sqrt 2 * ‖W‖ ^ 2 / (n : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have h1 : ‖W‖ ^ 2 ≤ ((n : ℝ) / 100) ^ 2 := pow_le_pow_left₀ (norm_nonneg W) hW_op 2
    nlinarith [sq_nonneg (n : ℝ)]
  have huk_le : ‖u k‖ ≤ 2 / Real.sqrt n := by
    have hnorm := congrArg norm hcoord_eq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le] at hnorm
    have hzs_u : ‖⟪z_s, u⟫_ℂ‖ ≤ Real.sqrt n :=
      (norm_inner_le_norm z_s u).trans_eq (by rw [norm_eq_sqrt_of_mem_unitTorus hz_s, hu_spec.1,
        mul_one])
    have htri : lam * ‖u k‖ ≤ Real.sqrt n + 2 * b_eig +
        (4 * Real.sqrt 2 * ‖W‖ ^ 2 / (n : ℝ)) * ‖u k‖ := by
      rw [hnorm]
      calc ‖z_s k * ⟪z_s, u⟫_ℂ + ⟪wk, u⟫_ℂ‖
            ≤ ‖z_s k * ⟪z_s, u⟫_ℂ‖ + ‖⟪wk, u⟫_ℂ‖ := norm_add_le _ _
        _ ≤ Real.sqrt n + (2 * b_eig + (4 * Real.sqrt 2 * ‖W‖ ^ 2 / (n : ℝ)) * ‖u k‖) := by
            rw [norm_mul, hz_s k, one_mul]; exact add_le_add hzs_u hwku_le
        _ = Real.sqrt n + 2 * b_eig + (4 * Real.sqrt 2 * ‖W‖ ^ 2 / (n : ℝ)) * ‖u k‖ := by ring
    have hcoeff : (98 / 100 : ℝ) * (n : ℝ) * ‖u k‖ ≤ (102 / 100 : ℝ) * Real.sqrt n := by
      nlinarith [norm_nonneg (u k)]
    rw [le_div_iff₀ hsqrt_pos]
    have hmul : (98 / 100 : ℝ) * (n : ℝ) * (‖u k‖ * Real.sqrt n) ≤ (102 / 100 : ℝ) * (n : ℝ) := by
      calc (98 / 100 : ℝ) * (n : ℝ) * (‖u k‖ * Real.sqrt n)
            = ((98 / 100 : ℝ) * (n : ℝ) * ‖u k‖) * Real.sqrt n := by ring
        _ ≤ ((102 / 100 : ℝ) * Real.sqrt n) * Real.sqrt n :=
            mul_le_mul_of_nonneg_right hcoeff hsqrt_pos.le
        _ = (102 / 100 : ℝ) * (n : ℝ) := by rw [mul_assoc, hsqrt_sq]
    nlinarith
  have huk_lower : (3 / 4 : ℝ) ≤ ‖(Real.sqrt n : ℂ) * u k‖ := by
    have hscaled : (lam : ℂ) * ((Real.sqrt n : ℂ) * u k - z_s k) =
        z_s k * ((Real.sqrt n : ℂ) * ⟪z_s, u⟫_ℂ - (lam : ℂ)) + (Real.sqrt n : ℂ) * ⟪wk, u⟫_ℂ := by
      linear_combination (Real.sqrt n : ℂ) * hcoord_eq
    have hsqrt_wku : Real.sqrt n * ‖⟪wk, u⟫_ℂ‖ ≤ (4 / 100 : ℝ) * (n : ℝ) := by
      have h1 : ‖⟪wk, u⟫_ℂ‖ ≤ 2 * b_eig + (1 / 100 : ℝ) * (n : ℝ) * (2 / Real.sqrt n) :=
        hwku_le.trans (add_le_add le_rfl (mul_le_mul hW2_le huk_le (norm_nonneg _) (by positivity)))
      have h2 : Real.sqrt n * (2 * b_eig + (1 / 100 : ℝ) * (n : ℝ) * (2 / Real.sqrt n)) =
          2 * Real.sqrt n * b_eig + (2 / 100 : ℝ) * (n : ℝ) := by field_simp [hsqrt_pos.ne']
      have h3 : 2 * Real.sqrt n * b_eig ≤ (2 / 100 : ℝ) * (n : ℝ) := by
        calc 2 * Real.sqrt n * b_eig ≤ 2 * Real.sqrt n * (Real.sqrt n / 100) :=
              mul_le_mul_of_nonneg_left hb_eig (by positivity)
          _ = (2 / 100 : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
          _ = (2 / 100 : ℝ) * (n : ℝ) := by rw [hsqrt_sq]
      calc Real.sqrt n * ‖⟪wk, u⟫_ℂ‖
            ≤ Real.sqrt n * (2 * b_eig + (1 / 100 : ℝ) * (n : ℝ) * (2 / Real.sqrt n)) :=
              mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
        _ = 2 * Real.sqrt n * b_eig + (2 / 100 : ℝ) * (n : ℝ) := h2
        _ ≤ (4 / 100 : ℝ) * (n : ℝ) := by linarith
    have hdiff_le : ‖(Real.sqrt n : ℂ) * u k - z_s k‖ ≤ 1 / 4 := by
      have hnorm := congrArg norm hscaled
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le] at hnorm
      have htri : lam * ‖(Real.sqrt n : ℂ) * u k - z_s k‖ ≤ (6 / 100 : ℝ) * (n : ℝ) := by
        rw [hnorm]
        calc ‖z_s k * ((Real.sqrt n : ℂ) * ⟪z_s, u⟫_ℂ - (lam : ℂ)) + (Real.sqrt n : ℂ) * ⟪wk, u⟫_ℂ‖
              ≤ ‖z_s k * ((Real.sqrt n : ℂ) * ⟪z_s, u⟫_ℂ - (lam : ℂ))‖ +
                  ‖(Real.sqrt n : ℂ) * ⟪wk, u⟫_ℂ‖ := norm_add_le _ _
          _ = ‖(Real.sqrt n : ℂ) * ⟪z_s, u⟫_ℂ - (lam : ℂ)‖ + Real.sqrt n * ‖⟪wk, u⟫_ℂ‖ := by
              rw [norm_mul, hz_s k, one_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hsqrt_pos.le]
          _ ≤ (2 / 100 : ℝ) * (n : ℝ) + (4 / 100 : ℝ) * (n : ℝ) := add_le_add hinner_diff hsqrt_wku
          _ = (6 / 100 : ℝ) * (n : ℝ) := by ring
      nlinarith [norm_nonneg ((Real.sqrt n : ℂ) * u k - z_s k)]
    have htri := norm_sub_le ((Real.sqrt n : ℂ) * u k) ((Real.sqrt n : ℂ) * u k - z_s k)
    rw [show (Real.sqrt n : ℂ) * u k - ((Real.sqrt n : ℂ) * u k - z_s k) = z_s k by ring,
      hz_s k] at htri
    linarith
  exact ⟨huk_lower, huk_le⟩

private lemma principalEigenvector_torusProj_dist_le {n : ℕ} (hn : 16 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_op : ‖W‖ ≤ (n : ℝ) / 100)
    (hentry_low : ∀ k : Fin n,
      (3 / 4 : ℝ) ≤ ‖(Real.sqrt n : ℂ) * canonicalPrincipalEigenvector z_s W k‖) :
    phaseSyncDist (torusProj (canonicalPrincipalEigenvector z_s W)) z_s ≤
      12 * ‖W‖ / Real.sqrt n := by
  let u := canonicalPrincipalEigenvector z_s W
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hdk := norm_canonicalPrincipalEigenvector_sub_unit_le hn1 hz_s hW (by linarith)
  have hscale_u : ∀ k : Fin n, (1 / 2 : ℝ) ≤ ‖((Real.sqrt n : ℝ) • u) k‖ := fun k ↦ by
    have h1 := hentry_low k
    rw [show ((Real.sqrt n : ℝ) • u) k = (Real.sqrt n : ℂ) * u k by simp [Complex.real_smul]]
    linarith
  have hlip := norm_torusProj_sub_le_four hscale_u (fun k ↦ by rw [hz_s k]; norm_num)
  rw [torusProj_smul_pos hsqrt_pos u, torusProj_eq_self_of_mem_unitTorus hz_s,
    show (Real.sqrt n : ℝ) • u - z_s = (Real.sqrt n : ℝ) • (u - ((Real.sqrt n)⁻¹ : ℝ) • z_s) by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul],
    norm_smul, Real.norm_of_nonneg hsqrt_pos.le] at hlip
  have hsqrt2_lt : 8 * Real.sqrt 2 ≤ 12 := by
    have h1 : (8 * Real.sqrt 2) ^ 2 ≤ (12 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * Real.sqrt 2),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]; exact Real.sqrt_le_sqrt h1
  calc phaseSyncDist (torusProj u) z_s
        ≤ ‖torusProj u - z_s‖ := phaseSyncDist_le_norm_sub _ _
    _ ≤ 4 * (Real.sqrt n * ‖u - ((Real.sqrt n)⁻¹ : ℝ) • z_s‖) := hlip
    _ ≤ 4 * (Real.sqrt n * (2 * Real.sqrt 2 * ‖W‖ / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdk hsqrt_pos.le) (by norm_num)
    _ = (8 * Real.sqrt 2) * (‖W‖ / Real.sqrt n) := by
        field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    _ ≤ 12 * (‖W‖ / Real.sqrt n) := mul_le_mul_of_nonneg_right hsqrt2_lt (by positivity)
    _ = 12 * ‖W‖ / Real.sqrt n := by ring

private lemma principalEigenvector_loo_torusProj_dist_le {n : ℕ} (hn : 16 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_op : ‖W‖ ≤ (n : ℝ) / 100)
    {b_eig : ℝ} (hb0 : 0 ≤ b_eig) (hb_eig : b_eig ≤ Real.sqrt n / 100) (k : Fin n)
    (hW_diag_k : W k k = 0)
    (hloo_k : ‖∑ l : Fin n, star (W l k) *
      canonicalPrincipalEigenvector z_s (zeroRowCol W k) l‖ ≤ b_eig)
    (hentry : ∀ j : Fin n,
      (3 / 4 : ℝ) ≤ ‖(Real.sqrt n : ℂ) * canonicalPrincipalEigenvector z_s W j‖ ∧
        ‖canonicalPrincipalEigenvector z_s W j‖ ≤ 2 / Real.sqrt n) :
    phaseSyncDist (torusProj (canonicalPrincipalEigenvector z_s W))
      (torusProj (canonicalPrincipalEigenvector z_s (zeroRowCol W k))) ≤
        24 * (b_eig / Real.sqrt n) + 48 * (‖W‖ / (n : ℝ)) := by
  let u := canonicalPrincipalEigenvector z_s W
  let v := canonicalPrincipalEigenvector z_s (zeroRowCol W k)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hsqrt_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨α, hα_norm, hα_diff, _⟩ :=
    loo_eigenvector_residual_bound hn hz_s hW hW_op hb0 k hW_diag_k hloo_k
  have hscaled_diff : ‖(Real.sqrt n : ℝ) • (α • u) - (Real.sqrt n : ℝ) • v‖ ≤
      4 * Real.sqrt 2 * (b_eig / Real.sqrt n) + 8 * Real.sqrt 2 * (‖W‖ / (n : ℝ)) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
    have h1 : (4 / (n : ℝ)) * b_eig + (4 * ‖W‖ / (n : ℝ)) * ‖u k‖ ≤
        (4 / (n : ℝ)) * b_eig + (4 * ‖W‖ / (n : ℝ)) * (2 / Real.sqrt n) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hentry k).2 (by positivity))
    have h3 := mul_le_mul_of_nonneg_left
      (hα_diff.trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2))) hsqrt_pos.le
    refine h3.trans_eq ?_
    field_simp [hsqrt_pos.ne']
    calc Real.sqrt n * 4 * (Real.sqrt n * b_eig + ‖W‖ * 2)
          = 4 * (Real.sqrt n * Real.sqrt n) * b_eig + Real.sqrt n * ‖W‖ * 8 := by ring
      _ = 4 * (n : ℝ) * b_eig + Real.sqrt n * ‖W‖ * 8 := by rw [hsqrt_sq]
  have hsmall : ‖(Real.sqrt n : ℝ) • (α • u) - (Real.sqrt n : ℝ) • v‖ ≤ 1 / 4 := by
    have hb_div : b_eig / Real.sqrt n ≤ 1 / 100 := (div_le_iff₀ hsqrt_pos).2 (by linarith)
    have hW_div : ‖W‖ / (n : ℝ) ≤ 1 / 100 := (div_le_iff₀ hn_pos).2 (by linarith)
    nlinarith [div_nonneg hb0 hsqrt_pos.le, div_nonneg (norm_nonneg W) hn_pos.le]
  have hscale_u' : ∀ j : Fin n, (3 / 4 : ℝ) ≤ ‖((Real.sqrt n : ℝ) • (α • u)) j‖ := fun j ↦ by
    rw [show ((Real.sqrt n : ℝ) • (α • u)) j = α * ((Real.sqrt n : ℂ) * u j) by
      simp [Complex.real_smul]; ring, norm_mul, hα_norm, one_mul]
    exact (hentry j).1
  have hscale_v : ∀ j : Fin n, (1 / 2 : ℝ) ≤ ‖((Real.sqrt n : ℝ) • v) j‖ := fun j ↦ by
    have hj_le : ‖((Real.sqrt n : ℝ) • (α • u) - (Real.sqrt n : ℝ) • v) j‖ ≤ 1 / 4 :=
      (PiLp.norm_apply_le _ j).trans hsmall
    have htri := norm_add_le (((Real.sqrt n : ℝ) • v) j)
      (((Real.sqrt n : ℝ) • (α • u)) j - ((Real.sqrt n : ℝ) • v) j)
    rw [add_sub_cancel] at htri
    have hj_diff : ‖((Real.sqrt n : ℝ) • (α • u)) j - ((Real.sqrt n : ℝ) • v) j‖ ≤ 1 / 4 := hj_le
    linarith [hscale_u' j]
  have hlip := norm_torusProj_sub_le_four (x := (Real.sqrt n : ℝ) • (α • u))
    (fun j ↦ by linarith [hscale_u' j]) hscale_v
  have hu_ne : ∀ j : Fin n, u j ≠ 0 := fun j hj0 ↦ by
    have h1 := (hentry j).1; rw [hj0, mul_zero, norm_zero] at h1; norm_num at h1
  rw [torusProj_smul_pos hsqrt_pos, torusProj_phase_equiv hα_norm hu_ne,
    torusProj_smul_pos hsqrt_pos v] at hlip
  have h16 : 16 * Real.sqrt 2 ≤ 24 := by
    have hsq : (16 * Real.sqrt 2) ^ 2 ≤ (24 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * Real.sqrt 2),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24)]; exact Real.sqrt_le_sqrt hsq
  calc phaseSyncDist (torusProj u) (torusProj v)
        = phaseSyncDist (torusProj v) (torusProj u) := phaseSyncDist_symm _ _
    _ ≤ ‖torusProj v - α • torusProj u‖ := phaseSyncDist_le_norm_sub_smul _ _ hα_norm
    _ = ‖α • torusProj u - torusProj v‖ := norm_sub_rev _ _
    _ ≤ 4 * ‖(Real.sqrt n : ℝ) • (α • u) - (Real.sqrt n : ℝ) • v‖ := hlip
    _ ≤ 4 * (4 * Real.sqrt 2 * (b_eig / Real.sqrt n) + 8 * Real.sqrt 2 * (‖W‖ / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hscaled_diff (by norm_num)
    _ = (16 * Real.sqrt 2) * (b_eig / Real.sqrt n) + (32 * Real.sqrt 2) * (‖W‖ / (n : ℝ)) := by ring
    _ ≤ 24 * (b_eig / Real.sqrt n) + 48 * (‖W‖ / (n : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right h16 (div_nonneg hb0 hsqrt_pos.le))
          (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (norm_nonneg W) hn_pos.le))

/-- Combined entrywise modulus bounds, torus-projected $\ell_2$ error bound, and leave-one-out
torus-projected proximity bound for `canonicalPrincipalEigenvector z_s W`. -/
theorem principalEigenvector_entrywise_and_loo_bounds {n : ℕ} (hn : 16 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_diag : ∀ k : Fin n, W k k = 0)
    (hW_op : ‖W‖ ≤ (n : ℝ) / 100) {b_eig : ℝ} (hb0 : 0 ≤ b_eig)
    (hb_eig : b_eig ≤ Real.sqrt n / 100)
    (hloo_eig : ∀ k : Fin n,
      ‖∑ l : Fin n, star (W l k) * canonicalPrincipalEigenvector z_s (zeroRowCol W k) l‖ ≤ b_eig) :
    let u := canonicalPrincipalEigenvector z_s W
    (∀ k : Fin n, (3 / 4 : ℝ) ≤ ‖(Real.sqrt n : ℂ) * u k‖ ∧ ‖u k‖ ≤ 2 / Real.sqrt n) ∧
      phaseSyncDist (torusProj u) z_s ≤ 12 * ‖W‖ / Real.sqrt n ∧
      ∀ k : Fin n,
        phaseSyncDist (torusProj u)
          (torusProj (canonicalPrincipalEigenvector z_s (zeroRowCol W k))) ≤
            24 * (b_eig / Real.sqrt n) + 48 * (‖W‖ / (n : ℝ)) := by
  have hentry := fun k ↦ principalEigenvector_entrywise_bounds hn hz_s hW hW_op hb0 hb_eig
    hloo_eig k (hW_diag k)
  exact ⟨hentry,
    principalEigenvector_torusProj_dist_le hn hz_s hW hW_op fun k ↦ (hentry k).1,
    fun k ↦ principalEigenvector_loo_torusProj_dist_le hn hz_s hW hW_op hb0 hb_eig k
      (hW_diag k) (hloo_eig k) hentry⟩

end PaperLib.Optimization
