module

public import PaperLib.Analysis.InnerProductSpace.QuantumAngle
public import PaperLib.Analysis.InnerProductSpace.Wigner
public import PaperLib.Geometry.Sphere.FixedAngle
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Topology.Algebra.Projectivization

/-!
# The Bloch Sphere and Two-Dimensional Quantum Fixed-Angle Rigidity

For a two-dimensional complex inner product space `H`, the projective line `ℙ ℂ H` is
homeomorphic to the Euclidean two-sphere `S² = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` via
the Bloch vector map `Projectivization.blochVector`, which satisfies the double-angle inner-product
identity `⟪β(p), β(q)⟫_ℝ = 2 * overlap p q ^ 2 - 1 = Real.cos (2 * quantumAngle p q)`.
Combining the Bloch homeomorphism with spherical fixed-angle rigidity
(`Metric.preservesInnerOnSphere_iff_of_ne_zero`, `Metric.preservesInnerOnSphere_zero_iff`) and
Wigner's theorem (`Projectivization.isWignerSymmetry_tfae`) yields the complete classification of
fixed-angle-preserving bijections on two-dimensional complex projective space without assuming
metric completeness of `H`.

## Main declarations

* `Projectivization.blochVector`, `Projectivization.blochVector_def`,
  `Projectivization.blochVector_mk_of_norm_eq_one`
* `Projectivization.inner_blochVector`,
  `Projectivization.inner_blochVector_eq_cos_two_mul_quantumAngle`,
  `Projectivization.blochHomeomorph`, `Projectivization.blochHomeomorph_def`,
  `Projectivization.blochHomeomorph_apply`, `Projectivization.blochVector_eq_neg_iff_isOrthogonal`,
  `Projectivization.inner_blochVector_eq_zero_iff_quantumAngle`
* `Projectivization.existsUnique_isOrthogonal_of_rank_two`, `Projectivization.orthRay`,
  `Projectivization.isOrthogonal_orthRay`, `Projectivization.orthRay_eq_iff`,
  `Projectivization.orthRay_orthRay`
* `Projectivization.isWignerSymmetry_of_preserves_quantumAngle_of_rank_two`,
  `Projectivization.isWignerSymmetry_of_preserves_quantumAngle_of_rank_two_map`,
  `Projectivization.quantumAngle_eq_of_preserves_quantumAngle_of_rank_two_map`,
  `Projectivization.exists_wignerSymmetry_of_preserves_pi_div_four_of_rank_two`,
  `Projectivization.preserves_quantumAngle_of_rank_two`,
  `Projectivization.preserves_pi_div_four_of_eq_or_orthRay`,
  `Projectivization.exists_bij_preserves_pi_div_four_not_isWignerSymmetry_euclidean_two`
-/

public section

open scoped LinearAlgebra.Projectivization InnerProductSpace RealInnerProductSpace

namespace Projectivization

/-! ### Bloch Vector Map and Homeomorphism -/

section BlochSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev S2 := Metric.sphere (0 : E3) 1

private noncomputable def blochCoords (u₁ u₂ : ℂ) : E3 :=
  WithLp.toLp 2 ![2 * (u₁ * star u₂).re, 2 * (u₁ * star u₂).im, ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2]

private lemma inner_blochCoords (u₁ u₂ v₁ v₂ : ℂ) :
    ⟪blochCoords u₁ u₂, blochCoords v₁ v₂⟫_ℝ =
      2 * ‖star u₁ * v₁ + star u₂ * v₂‖ ^ 2 -
        (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [blochCoords, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma blochCoords_smul_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) (u₁ u₂ : ℂ) :
    blochCoords (ζ * u₁) (ζ * u₂) = blochCoords u₁ u₂ := by
  have hunit : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow,
      Complex.ofReal_one]
  have hmul : (ζ * u₁) * star (ζ * u₂) = u₁ * star u₂ := by
    calc (ζ * u₁) * star (ζ * u₂)
        = (ζ * star ζ) * (u₁ * star u₂) := by rw [star_mul]; ring
      _ = u₁ * star u₂ := by rw [hunit, one_mul]
  simp only [blochCoords, hmul, norm_mul, hζ, one_mul]

private lemma sum_sq_norm_inner_finTwo {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis (Fin 2) ℂ H) (u : H) :
    ‖⟪b 0, u⟫_ℂ‖ ^ 2 + ‖⟪b 1, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 := by
  simpa [Fin.sum_univ_two] using b.sum_sq_norm_inner_right u

private lemma blochCoords_mem_sphere {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis (Fin 2) ℂ H) {u : H} (hu : ‖u‖ = 1) :
    blochCoords ⟪b 0, u⟫_ℂ ⟪b 1, u⟫_ℂ ∈ S2 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq_sum : ‖⟪b 0, u⟫_ℂ‖ ^ 2 + ‖⟪b 1, u⟫_ℂ‖ ^ 2 = 1 := by
    rw [sum_sq_norm_inner_finTwo b u, hu, one_pow]
  have hself :
      star ⟪b 0, u⟫_ℂ * ⟪b 0, u⟫_ℂ + star ⟪b 1, u⟫_ℂ * ⟪b 1, u⟫_ℂ = (1 : ℂ) := by
    have hc : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hc, hc, ← Complex.ofReal_add, hsq_sum, Complex.ofReal_one]
  have hnorm_sq : ‖blochCoords ⟪b 0, u⟫_ℂ ⟪b 1, u⟫_ℂ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_blochCoords, hself, hsq_sum, norm_one]
    norm_num
  nlinarith [norm_nonneg (blochCoords ⟪b 0, u⟫_ℂ ⟪b 1, u⟫_ℂ)]

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The Bloch vector `β_{b₀, b₁}(p) ∈ S² ⊆ ℝ³` associated to an orthonormal two-frame
`b : OrthonormalBasis (Fin 2) ℂ H` and a projective ray `p : ℙ ℂ H`. -/
noncomputable def blochVector (b : OrthonormalBasis (Fin 2) ℂ H) (p : ℙ ℂ H) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨blochCoords ⟪b 0, p.unitRep⟫_ℂ ⟪b 1, p.unitRep⟫_ℂ,
    blochCoords_mem_sphere b (norm_unitRep p)⟩

/-- Unfolding formula for the Euclidean coordinates of `Projectivization.blochVector`. -/
theorem blochVector_def (b : OrthonormalBasis (Fin 2) ℂ H) (p : ℙ ℂ H) :
    (blochVector b p : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2
        ![2 * (⟪b 0, p.unitRep⟫_ℂ * star ⟪b 1, p.unitRep⟫_ℂ).re,
          2 * (⟪b 0, p.unitRep⟫_ℂ * star ⟪b 1, p.unitRep⟫_ℂ).im,
          ‖⟪b 0, p.unitRep⟫_ℂ‖ ^ 2 - ‖⟪b 1, p.unitRep⟫_ℂ‖ ^ 2] := by
  rfl

/-- Coordinate formula for `Projectivization.blochVector` on any unit-norm representative. -/
@[simp, grind =]
theorem blochVector_mk_of_norm_eq_one (b : OrthonormalBasis (Fin 2) ℂ H)
    {u : H} (hu : u ≠ 0) (hu1 : ‖u‖ = 1) :
    (blochVector b (mk ℂ u hu) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2
        ![2 * (⟪b 0, u⟫_ℂ * star ⟪b 1, u⟫_ℂ).re,
          2 * (⟪b 0, u⟫_ℂ * star ⟪b 1, u⟫_ℂ).im,
          ‖⟪b 0, u⟫_ℂ‖ ^ 2 - ‖⟪b 1, u⟫_ℂ‖ ^ 2] := by
  obtain ⟨ζ, hζ, hrepr⟩ := exists_unit_norm_smul_eq_unitRep (K := ℂ) hu hu1 rfl
  change blochCoords ⟪b 0, (mk ℂ u hu).unitRep⟫_ℂ ⟪b 1, (mk ℂ u hu).unitRep⟫_ℂ =
    blochCoords ⟪b 0, u⟫_ℂ ⟪b 1, u⟫_ℂ
  rw [← hrepr, inner_smul_right, inner_smul_right, blochCoords_smul_of_norm_eq_one hζ]

/-- Double-overlap inner-product identity on the Bloch sphere:
`⟪β(p), β(q)⟫_ℝ = 2 * overlap p q ^ 2 - 1`. -/
theorem inner_blochVector (b : OrthonormalBasis (Fin 2) ℂ H) (p q : ℙ ℂ H) :
    ⟪(blochVector b p : EuclideanSpace ℝ (Fin 3)),
      (blochVector b q : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      2 * overlap p q ^ 2 - 1 := by
  change ⟪blochCoords ⟪b 0, p.unitRep⟫_ℂ ⟪b 1, p.unitRep⟫_ℂ,
      blochCoords ⟪b 0, q.unitRep⟫_ℂ ⟪b 1, q.unitRep⟫_ℂ⟫_ℝ = 2 * overlap p q ^ 2 - 1
  rw [inner_blochCoords]
  have hsum :
      star ⟪b 0, p.unitRep⟫_ℂ * ⟪b 0, q.unitRep⟫_ℂ +
        star ⟪b 1, p.unitRep⟫_ℂ * ⟪b 1, q.unitRep⟫_ℂ = ⟪p.unitRep, q.unitRep⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm, inner_conj_symm]
    simpa only [Fin.sum_univ_two] using b.sum_inner_mul_inner p.unitRep q.unitRep
  have hp1 : ‖⟪b 0, p.unitRep⟫_ℂ‖ ^ 2 + ‖⟪b 1, p.unitRep⟫_ℂ‖ ^ 2 = 1 := by
    rw [sum_sq_norm_inner_finTwo b p.unitRep, norm_unitRep, one_pow]
  have hq1 : ‖⟪b 0, q.unitRep⟫_ℂ‖ ^ 2 + ‖⟪b 1, q.unitRep⟫_ℂ‖ ^ 2 = 1 := by
    rw [sum_sq_norm_inner_finTwo b q.unitRep, norm_unitRep, one_pow]
  rw [hsum, hp1, hq1, mul_one, ← overlap_def]

/-- Double-angle inner-product identity on the Bloch sphere:
`⟪β(p), β(q)⟫_ℝ = Real.cos (2 * quantumAngle p q)`. -/
theorem inner_blochVector_eq_cos_two_mul_quantumAngle (b : OrthonormalBasis (Fin 2) ℂ H)
    (p q : ℙ ℂ H) :
    ⟪(blochVector b p : EuclideanSpace ℝ (Fin 3)),
      (blochVector b q : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      Real.cos (2 * quantumAngle p q) := by
  rw [inner_blochVector, Real.cos_two_mul, cos_quantumAngle]

private lemma continuous_blochVector (b : OrthonormalBasis (Fin 2) ℂ H) :
    Continuous (blochVector b) := by
  rw [← isOpenQuotientMap_mk'.continuous_comp_iff]
  refine continuous_induced_rng.mpr ?_
  have heq : (Subtype.val ∘ blochVector b ∘ mk' ℂ : {v : H // v ≠ 0} → E3) =
      fun u ↦ WithLp.toLp 2
        ![2 * (⟪b 0, u.1⟫_ℂ * star ⟪b 1, u.1⟫_ℂ).re / ‖u.1‖ ^ 2,
          2 * (⟪b 0, u.1⟫_ℂ * star ⟪b 1, u.1⟫_ℂ).im / ‖u.1‖ ^ 2,
          (‖⟪b 0, u.1⟫_ℂ‖ ^ 2 - ‖⟪b 1, u.1⟫_ℂ‖ ^ 2) / ‖u.1‖ ^ 2] := by
    ext u i
    let u₀ : H := ((‖u.1‖ : ℝ) : ℂ)⁻¹ • u.1
    have hu₀_norm : ‖u₀‖ = 1 := norm_smul_inv_norm u.2
    have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (hu₀_norm ▸ one_ne_zero)
    have hmk : mk' ℂ u = mk ℂ u₀ hu₀_ne := by
      rw [mk'_eq_mk]
      exact ((mk_eq_mk_iff' ℂ u₀ u.1 hu₀_ne u.2).mpr ⟨((‖u.1‖ : ℝ) : ℂ)⁻¹, rfl⟩).symm
    have hcoe : (blochVector b (mk' ℂ u) : E3) = blochCoords ⟪b 0, u₀⟫_ℂ ⟪b 1, u₀⟫_ℂ := by
      rw [hmk, blochVector_mk_of_norm_eq_one b hu₀_ne hu₀_norm]; rfl
    change ((blochVector b (mk' ℂ u) : E3) i) = _
    rw [hcoe]
    have hmul : ⟪b 0, u₀⟫_ℂ * star ⟪b 1, u₀⟫_ℂ =
        (((‖u.1‖ ^ 2)⁻¹ : ℝ) : ℂ) * (⟪b 0, u.1⟫_ℂ * star ⟪b 1, u.1⟫_ℂ) := by
      simp only [u₀, inner_smul_right, star_mul, Complex.star_def, map_inv₀,
        Complex.conj_ofReal]
      push_cast; ring
    have hn0 : ‖⟪b 0, u₀⟫_ℂ‖ ^ 2 = ‖⟪b 0, u.1⟫_ℂ‖ ^ 2 / ‖u.1‖ ^ 2 := by
      rw [show u₀ = ((‖u.1‖ : ℝ) : ℂ)⁻¹ • u.1 from rfl, inner_smul_right, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u.1)]
      ring
    have hn1 : ‖⟪b 1, u₀⟫_ℂ‖ ^ 2 = ‖⟪b 1, u.1⟫_ℂ‖ ^ 2 / ‖u.1‖ ^ 2 := by
      rw [show u₀ = ((‖u.1‖ : ℝ) : ℂ)⁻¹ • u.1 from rfl, inner_smul_right, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u.1)]
      ring
    fin_cases i
    · change 2 * (⟪b 0, u₀⟫_ℂ * star ⟪b 1, u₀⟫_ℂ).re =
        2 * (⟪b 0, u.1⟫_ℂ * star ⟪b 1, u.1⟫_ℂ).re / ‖u.1‖ ^ 2
      rw [hmul, Complex.re_ofReal_mul]; ring
    · change 2 * (⟪b 0, u₀⟫_ℂ * star ⟪b 1, u₀⟫_ℂ).im =
        2 * (⟪b 0, u.1⟫_ℂ * star ⟪b 1, u.1⟫_ℂ).im / ‖u.1‖ ^ 2
      rw [hmul, Complex.im_ofReal_mul]; ring
    · change ‖⟪b 0, u₀⟫_ℂ‖ ^ 2 - ‖⟪b 1, u₀⟫_ℂ‖ ^ 2 =
        (‖⟪b 0, u.1⟫_ℂ‖ ^ 2 - ‖⟪b 1, u.1⟫_ℂ‖ ^ 2) / ‖u.1‖ ^ 2
      rw [hn0, hn1]; ring
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hval : Continuous (fun u : {v : H // v ≠ 0} ↦ u.1) := continuous_subtype_val
  have h0 : Continuous (fun u : {v : H // v ≠ 0} ↦ ⟪b 0, u.1⟫_ℂ) := continuous_const.inner hval
  have h1 : Continuous (fun u : {v : H // v ≠ 0} ↦ ⟪b 1, u.1⟫_ℂ) := continuous_const.inner hval
  have hden : Continuous (fun u : {v : H // v ≠ 0} ↦ ‖u.1‖ ^ 2) := hval.norm.pow 2
  have hden_ne : ∀ u : {v : H // v ≠ 0}, ‖u.1‖ ^ 2 ≠ 0 :=
    fun u ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr u.2)
  fin_cases i
  · exact (continuous_const.mul (Complex.continuous_re.comp (h0.mul h1.star))).div hden hden_ne
  · exact (continuous_const.mul (Complex.continuous_im.comp (h0.mul h1.star))).div hden hden_ne
  · exact ((h0.norm.pow 2).sub (h1.norm.pow 2)).div hden hden_ne

private lemma bijective_blochVector (b : OrthonormalBasis (Fin 2) ℂ H) :
    Function.Bijective (blochVector b) := by
  refine ⟨fun p q h ↦ ?_, fun y ↦ ?_⟩
  · have hin :
        ⟪(blochVector b p : E3), (blochVector b q : E3)⟫_ℝ = 1 := by
      rw [← h, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    rw [inner_blochVector] at hin
    have hov_sq : overlap p q ^ 2 = 1 := by linarith
    have hov : overlap p q = 1 := by nlinarith [overlap_nonneg p q]
    exact overlap_eq_one_iff.mp hov
  · have hy_sq : (y.1 0) ^ 2 + (y.1 1) ^ 2 + (y.1 2) ^ 2 = 1 := by
      have hn : ‖y.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, sq_abs] at hn
    by_cases hy₂ : y.1 2 = -1
    · have hy01 : (y.1 0) ^ 2 + (y.1 1) ^ 2 = 0 := by rw [hy₂] at hy_sq; linarith
      have hy₀ : y.1 0 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
      have hy₁ : y.1 1 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
      have hb1_ne : b 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [b.norm_eq_one]; exact one_ne_zero)
      refine ⟨mk ℂ (b 1) hb1_ne, Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
      change (blochVector b (mk ℂ (b 1) hb1_ne) : E3).ofLp = y.1.ofLp
      rw [blochVector_mk_of_norm_eq_one b hb1_ne (b.norm_eq_one 1)]
      ext i
      fin_cases i
      · simp [b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), hy₀]
      · simp [b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), hy₁]
      · simp [b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), hy₂]
    · have h1y2_pos : 0 < 1 + y.1 2 := by
        have hy2_ge : -1 ≤ y.1 2 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
        linarith [lt_of_le_of_ne hy2_ge (Ne.symm hy₂)]
      let r : ℝ := Real.sqrt ((1 + y.1 2) / 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = (1 + y.1 2) / 2 := Real.sq_sqrt (by positivity)
      let u₁ : ℂ := (r : ℂ)
      let u₂ : ℂ := ⟨y.1 0 / (2 * r), -y.1 1 / (2 * r)⟩
      let u : H := u₁ • b 0 + u₂ • b 1
      have hu_b0 : ⟪b 0, u⟫_ℂ = u₁ := by
        simp [u, inner_add_right, inner_smul_right, b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
      have hu_b1 : ⟪b 1, u⟫_ℂ = u₂ := by
        simp [u, inner_add_right, inner_smul_right, b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
      have hu1_sq : ‖u₁‖ ^ 2 = (1 + y.1 2) / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, hr_sq]
      have hu2_sq : ‖u₂‖ ^ 2 = (1 - y.1 2) / 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hsum01 : (y.1 0) ^ 2 + (y.1 1) ^ 2 = (1 - y.1 2) * (1 + y.1 2) := by linarith
        calc (y.1 0 / (2 * r)) * (y.1 0 / (2 * r)) + (-y.1 1 / (2 * r)) * (-y.1 1 / (2 * r))
            = ((y.1 0) ^ 2 + (y.1 1) ^ 2) / (4 * r ^ 2) := by ring
          _ = ((1 - y.1 2) * (1 + y.1 2)) / (2 * (1 + y.1 2)) := by rw [hsum01, hr_sq]; ring
          _ = (1 - y.1 2) / 2 := by
              have hne : 1 + y.1 2 ≠ 0 := h1y2_pos.ne'
              field_simp [hne]
      have hu_norm : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [← sum_sq_norm_inner_finTwo b u, hu_b0, hu_b1, hu1_sq, hu2_sq]
          ring
        nlinarith [norm_nonneg u]
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
      refine ⟨mk ℂ u hu_ne, Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
      change (blochVector b (mk ℂ u hu_ne) : E3).ofLp = y.1.ofLp
      rw [blochVector_mk_of_norm_eq_one b hu_ne hu_norm, hu_b0, hu_b1]
      have hprod : u₁ * star u₂ = ⟨y.1 0 / 2, y.1 1 / 2⟩ := by
        apply Complex.ext
        · simp only [u₁, u₂, Complex.star_def, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
          field_simp [hr_pos.ne']
        · simp only [u₁, u₂, Complex.star_def, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, add_zero]
          field_simp [hr_pos.ne']
      ext i
      fin_cases i
      · change 2 * (u₁ * star u₂).re = y.1 0
        rw [hprod]; ring
      · change 2 * (u₁ * star u₂).im = y.1 1
        rw [hprod]; ring
      · change ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2 = y.1 2
        rw [hu1_sq, hu2_sq]; ring

/-- The Bloch sphere homeomorphism `ℙ ℂ H ≃ₜ S²` induced by an orthonormal two-frame
`b : OrthonormalBasis (Fin 2) ℂ H` (without assuming completeness of `H`). -/
noncomputable def blochHomeomorph (b : OrthonormalBasis (Fin 2) ℂ H) :
    ℙ ℂ H ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let _ : FiniteDimensional ℂ H := Module.Finite.of_basis b.toBasis
  (continuous_blochVector b).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_blochVector b))

/-- Unfolding formula for `Projectivization.blochHomeomorph`. -/
theorem blochHomeomorph_def (b : OrthonormalBasis (Fin 2) ℂ H) :
    ⇑(blochHomeomorph b) = blochVector b := by
  rfl

/-- Evaluation of `Projectivization.blochHomeomorph`. -/
@[simp, grind =]
theorem blochHomeomorph_apply (b : OrthonormalBasis (Fin 2) ℂ H) (p : ℙ ℂ H) :
    blochHomeomorph b p = blochVector b p := by
  rfl

/-- On the Bloch sphere, two rays are orthogonal iff their Bloch vectors are antipodal. -/
theorem blochVector_eq_neg_iff_isOrthogonal (b : OrthonormalBasis (Fin 2) ℂ H)
    {p q : ℙ ℂ H} :
    blochVector b q = -blochVector b p ↔ IsOrthogonal p q := by
  have hneg : blochVector b q = -blochVector b p ↔
      ⟪(blochVector b p : E3), (blochVector b q : E3)⟫_ℝ = -1 := by
    rw [Subtype.ext_iff, coe_neg_sphere,
      ← inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere (blochVector b q))
        (norm_eq_of_mem_sphere (blochVector b p)),
      real_inner_comm]
  rw [hneg, inner_blochVector, ← overlap_eq_zero_iff]
  constructor
  · intro h
    have hsq : overlap p q ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro h
    rw [h]
    norm_num

/-- Two rays have quantum angle `π / 4` iff their Bloch vectors are orthogonal in `ℝ³`. -/
theorem inner_blochVector_eq_zero_iff_quantumAngle (b : OrthonormalBasis (Fin 2) ℂ H)
    {p q : ℙ ℂ H} :
    ⟪(blochVector b p : EuclideanSpace ℝ (Fin 3)),
      (blochVector b q : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 ↔
      quantumAngle p q = Real.pi / 4 := by
  rw [inner_blochVector,
    quantumAngle_eq_iff_overlap_eq (by positivity) (by linarith [Real.pi_pos]),
    Real.cos_pi_div_four]
  have hnonneg := overlap_nonneg p q
  constructor
  · intro h
    have hsq : overlap p q ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    nlinarith [show 0 ≤ Real.sqrt 2 / 2 by positivity]
  · intro h
    rw [h, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

end BlochSphere

/-! ### Unique Orthogonal Ray in Dimension Two -/

section OrthRay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def orthonormalBasisOfRankTwo (hrank : Module.rank ℂ H = 2) :
    OrthonormalBasis (Fin 2) ℂ H :=
  have _ : FiniteDimensional ℂ H :=
    Module.finite_of_rank_eq_nat (n := 2) (by simpa using hrank)
  have hfin : Module.finrank ℂ H = 2 :=
    Module.finrank_eq_of_rank_eq (n := 2) (by simpa using hrank)
  (stdOrthonormalBasis ℂ H).reindex (finCongr hfin)

/-- On a complex inner product space of rank `2`, every projective ray `p` admits a unique
orthogonal ray `q`. -/
theorem existsUnique_isOrthogonal_of_rank_two (hrank : Module.rank ℂ H = 2) (p : ℙ ℂ H) :
    ∃! q : ℙ ℂ H, IsOrthogonal p q := by
  let b := orthonormalBasisOfRankTwo hrank
  obtain ⟨q, hq⟩ := (bijective_blochVector b).surjective (-blochVector b p)
  refine ⟨q, (blochVector_eq_neg_iff_isOrthogonal b).mp hq, fun q' hq' ↦ ?_⟩
  exact (bijective_blochVector b).injective
    (((blochVector_eq_neg_iff_isOrthogonal b).mpr hq').trans hq.symm)

/-- The unique projective ray orthogonal to `p : ℙ ℂ H` when `Module.rank ℂ H = 2`. -/
noncomputable def orthRay (hrank : Module.rank ℂ H = 2) (p : ℙ ℂ H) : ℙ ℂ H :=
  (existsUnique_isOrthogonal_of_rank_two hrank p).choose

/-- `Projectivization.orthRay hrank p` is orthogonal to `p`. -/
theorem isOrthogonal_orthRay (hrank : Module.rank ℂ H = 2) (p : ℙ ℂ H) :
    IsOrthogonal p (orthRay hrank p) :=
  (existsUnique_isOrthogonal_of_rank_two hrank p).choose_spec.1

/-- On a rank-`2` space, `orthRay hrank p = q` if and only if `IsOrthogonal p q`. -/
theorem orthRay_eq_iff (hrank : Module.rank ℂ H = 2) {p q : ℙ ℂ H} :
    orthRay hrank p = q ↔ IsOrthogonal p q := by
  refine ⟨fun h ↦ h ▸ isOrthogonal_orthRay hrank p, fun h ↦ ?_⟩
  exact ((existsUnique_isOrthogonal_of_rank_two hrank p).choose_spec.2 q h).symm

/-- Applying `Projectivization.orthRay` twice returns the original ray. -/
@[simp, grind =]
theorem orthRay_orthRay (hrank : Module.rank ℂ H = 2) (p : ℙ ℂ H) :
    orthRay hrank (orthRay hrank p) = p :=
  (orthRay_eq_iff hrank).mpr (isOrthogonal_orthRay hrank p).symm

end OrthRay

/-! ### Two-Dimensional Quantum Fixed-Angle Rigidity -/

section FixedAngleRigidityTwoDim

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private lemma cos_two_mul_quantumAngle_eq_iff {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ Real.pi / 2)
    (p q : ℙ ℂ H) :
    Real.cos (2 * quantumAngle p q) = Real.cos (2 * α) ↔ quantumAngle p q = α := by
  have h1 : 2 * quantumAngle p q ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [quantumAngle_nonneg p q], by linarith [quantumAngle_le_pi_div_two p q]⟩
  have h2 : 2 * α ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  rw [Real.strictAntiOn_cos.injOn.eq_iff h1 h2]
  constructor <;> intro h <;> linarith

private lemma preservesInnerOnSphere_of_preserves_quantumAngle
    (bH : OrthonormalBasis (Fin 2) ℂ H) (bK : OrthonormalBasis (Fin 2) ℂ K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    {φ : ℙ ℂ H → ℙ ℂ K} (hpres : ∀ p q, quantumAngle (φ p) (φ q) = α ↔ quantumAngle p q = α) :
    Metric.PreservesInnerOnSphere (Real.cos (2 * α))
      (blochHomeomorph bK ∘ φ ∘ (blochHomeomorph bH).symm) := by
  rw [Metric.preservesInnerOnSphere_iff]
  intro x y
  set p := (blochHomeomorph bH).symm x
  set q := (blochHomeomorph bH).symm y
  have hx : blochVector bH p = x := by
    rw [← blochHomeomorph_apply, Homeomorph.apply_symm_apply]
  have hy : blochVector bH q = y := by
    rw [← blochHomeomorph_apply, Homeomorph.apply_symm_apply]
  simp only [Function.comp_apply, blochHomeomorph_apply]
  conv_lhs =>
    rw [inner_blochVector_eq_cos_two_mul_quantumAngle,
      cos_two_mul_quantumAngle_eq_iff hα₀.le hα₁.le]
  conv_rhs =>
    rw [← hx, ← hy, inner_blochVector_eq_cos_two_mul_quantumAngle,
      cos_two_mul_quantumAngle_eq_iff hα₀.le hα₁.le]
  exact hpres p q

/-- **Cross-space 2D fixed-angle rigidity**: any bijection `φ : ℙ ℂ H → ℙ ℂ K` between projective
lines of rank-`2` complex inner product spaces (not assumed complete) preserving a quantum angle
`α ∈ (0, π / 2) \ {π / 4}` in both directions is a Wigner symmetry. -/
theorem isWignerSymmetry_of_preserves_quantumAngle_of_rank_two_map
    (hrankH : Module.rank ℂ H = 2) (hrankK : Module.rank ℂ K = 2)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hα_ne : α ≠ Real.pi / 4)
    {φ : ℙ ℂ H → ℙ ℂ K} (hbij : Function.Bijective φ)
    (hpres : ∀ p q, quantumAngle (φ p) (φ q) = α ↔ quantumAngle p q = α) :
    IsWignerSymmetry φ := by
  let bH := orthonormalBasisOfRankTwo hrankH
  let bK := orthonormalBasisOfRankTwo hrankK
  let βH := blochHomeomorph bH
  let βK := blochHomeomorph bK
  let f : S2 → S2 := βK ∘ φ ∘ βH.symm
  have hf_bij : Function.Bijective f := βK.bijective.comp (hbij.comp βH.symm.bijective)
  have hf_pres : Metric.PreservesInnerOnSphere (Real.cos (2 * α)) f :=
    preservesInnerOnSphere_of_preserves_quantumAngle bH bK hα₀ hα₁ hpres
  have hc_lo : -1 < Real.cos (2 * α) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨le_of_lt Real.pi_pos, le_refl _⟩
      (by linarith)
  have hc_hi : Real.cos (2 * α) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl _, le_of_lt Real.pi_pos⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hc_ne : Real.cos (2 * α) ≠ 0 := by
    intro h0
    rw [← Real.cos_pi_div_two,
      Real.strictAntiOn_cos.injOn.eq_iff ⟨by linarith, by linarith⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩] at h0
    exact hα_ne (by linarith)
  obtain ⟨T, hT, -⟩ :=
    (Metric.preservesInnerOnSphere_iff_of_ne_zero hc_lo hc_hi hc_ne f).mp ⟨hf_bij, hf_pres⟩
  have hcos_eq : ∀ p q : ℙ ℂ H,
      Real.cos (2 * quantumAngle (φ p) (φ q)) = Real.cos (2 * quantumAngle p q) := by
    intro p q
    rw [← inner_blochVector_eq_cos_two_mul_quantumAngle bK,
      ← inner_blochVector_eq_cos_two_mul_quantumAngle bH]
    have hfp : blochVector bK (φ p) = T.sphereEquiv 1 (blochVector bH p) := by
      have hp' := hT (βH p)
      change βK (φ (βH.symm (βH p))) = T.sphereEquiv 1 (βH p) at hp'
      rwa [βH.symm_apply_apply, blochHomeomorph_apply, blochHomeomorph_apply] at hp'
    have hfq : blochVector bK (φ q) = T.sphereEquiv 1 (blochVector bH q) := by
      have hq' := hT (βH q)
      change βK (φ (βH.symm (βH q))) = T.sphereEquiv 1 (βH q) at hq'
      rwa [βH.symm_apply_apply, blochHomeomorph_apply, blochHomeomorph_apply] at hq'
    rw [hfp, hfq, LinearIsometryEquiv.coe_sphereEquiv_apply,
      LinearIsometryEquiv.coe_sphereEquiv_apply, T.inner_map_map]
  have hang : ∀ p q : ℙ ℂ H, quantumAngle (φ p) (φ q) = quantumAngle p q := fun p q ↦
    (cos_two_mul_quantumAngle_eq_iff (quantumAngle_nonneg p q)
      (quantumAngle_le_pi_div_two p q) (φ p) (φ q)).mp (hcos_eq p q)
  have : Nontrivial H := rank_pos_iff_nontrivial.mp (by rw [hrankH]; norm_num)
  have hiff := (isWignerSymmetry_tfae φ).out 1 3
  exact isWignerSymmetry_iff.mpr (hiff.mp ⟨hbij, hang⟩)

/-- **Cross-space 2D fixed-angle rigidity (angle preservation)**: any bijection
`φ : ℙ ℂ H → ℙ ℂ K` between rank-`2` complex inner product spaces preserving a quantum angle
`α ∈ (0, π / 2) \ {π / 4}` in both directions preserves all quantum angles. -/
theorem quantumAngle_eq_of_preserves_quantumAngle_of_rank_two_map
    (hrankH : Module.rank ℂ H = 2) (hrankK : Module.rank ℂ K = 2)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hα_ne : α ≠ Real.pi / 4)
    {φ : ℙ ℂ H → ℙ ℂ K} (hbij : Function.Bijective φ)
    (hpres : ∀ p q, quantumAngle (φ p) (φ q) = α ↔ quantumAngle p q = α)
    (p q : ℙ ℂ H) :
    quantumAngle (φ p) (φ q) = quantumAngle p q :=
  (isWignerSymmetry_of_preserves_quantumAngle_of_rank_two_map
    hrankH hrankK hα₀ hα₁ hα_ne hbij hpres).quantumAngle_eq p q

/-- **2D fixed-angle rigidity (non-orthogonal case)**: on a rank-`2` complex inner product space
`H` (not assumed complete), any bijection `φ : ℙ ℂ H → ℙ ℂ H` preserving a quantum angle
`α ∈ (0, π / 2) \ {π / 4}` in both directions is a Wigner symmetry. -/
theorem isWignerSymmetry_of_preserves_quantumAngle_of_rank_two
    (hrank : Module.rank ℂ H = 2) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hα_ne : α ≠ Real.pi / 4) {φ : ℙ ℂ H → ℙ ℂ H} (hbij : Function.Bijective φ)
    (hpres : ∀ p q, quantumAngle (φ p) (φ q) = α ↔ quantumAngle p q = α) :
    IsWignerSymmetry φ :=
  isWignerSymmetry_of_preserves_quantumAngle_of_rank_two_map
    hrank hrank hα₀ hα₁ hα_ne hbij hpres

/-- **2D fixed-angle rigidity (`α = π / 4` case)**: on a rank-`2` complex inner product space `H`,
for any bijection `φ : ℙ ℂ H → ℙ ℂ H` preserving quantum angle `π / 4` in both directions, there
exists a Wigner symmetry `ψ : ℙ ℂ H → ℙ ℂ H` such that `φ p ∈ {ψ p, orthRay hrank (ψ p)}` for
all `p : ℙ ℂ H`. -/
theorem exists_wignerSymmetry_of_preserves_pi_div_four_of_rank_two
    (hrank : Module.rank ℂ H = 2) {φ : ℙ ℂ H → ℙ ℂ H} (hbij : Function.Bijective φ)
    (hpres : ∀ p q, quantumAngle (φ p) (φ q) = Real.pi / 4 ↔ quantumAngle p q = Real.pi / 4) :
    ∃ ψ : ℙ ℂ H → ℙ ℂ H, IsWignerSymmetry ψ ∧
      ∀ p, φ p = ψ p ∨ φ p = orthRay hrank (ψ p) := by
  let b := orthonormalBasisOfRankTwo hrank
  let β := blochHomeomorph b
  let f : S2 → S2 := β ∘ φ ∘ β.symm
  have hf_bij : Function.Bijective f := β.bijective.comp (hbij.comp β.symm.bijective)
  have hf_pres : Metric.PreservesInnerOnSphere 0 f := by
    have hcos : Real.cos (2 * (Real.pi / 4)) = 0 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    rw [← hcos]
    exact preservesInnerOnSphere_of_preserves_quantumAngle b b (by positivity)
      (by linarith [Real.pi_pos]) hpres
  obtain ⟨T, hT⟩ := (Metric.preservesInnerOnSphere_zero_iff hf_bij).mp hf_pres
  let ψ : ℙ ℂ H → ℙ ℂ H := fun p ↦ β.symm (T.sphereEquiv 1 (β p))
  have hψ_bij : Function.Bijective ψ :=
    β.symm.bijective.comp ((T.sphereEquiv 1).bijective.comp β.bijective)
  have hψ_val : ∀ p : ℙ ℂ H, blochVector b (ψ p) = T.sphereEquiv 1 (blochVector b p) := fun p ↦ by
    rw [← blochHomeomorph_apply b (ψ p), show ψ p = β.symm (T.sphereEquiv 1 (β p)) from rfl,
      β.apply_symm_apply, blochHomeomorph_apply]
  have hψ_ang : ∀ p q : ℙ ℂ H, quantumAngle (ψ p) (ψ q) = quantumAngle p q := fun p q ↦ by
    refine (cos_two_mul_quantumAngle_eq_iff (quantumAngle_nonneg p q)
      (quantumAngle_le_pi_div_two p q) (ψ p) (ψ q)).mp ?_
    rw [← inner_blochVector_eq_cos_two_mul_quantumAngle b,
      ← inner_blochVector_eq_cos_two_mul_quantumAngle b, hψ_val p, hψ_val q,
      LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply,
      T.inner_map_map]
  refine ⟨ψ, (isWignerSymmetry_iff_bijective_quantumAngle ψ).mpr ⟨hψ_bij, hψ_ang⟩, fun p ↦ ?_⟩
  have hf_p : f (β p) = T.sphereEquiv 1 (β p) ∨ f (β p) = -(T.sphereEquiv 1 (β p)) := hT (β p)
  have hf_val : f (β p) = blochVector b (φ p) := by
    change β (φ (β.symm (β p))) = blochVector b (φ p)
    rw [β.symm_apply_apply, blochHomeomorph_apply]
  rw [hf_val, blochHomeomorph_apply, ← hψ_val p] at hf_p
  rcases hf_p with hpos | hneg
  · exact Or.inl ((bijective_blochVector b).injective hpos)
  · exact Or.inr (((orthRay_eq_iff hrank).mpr
      ((blochVector_eq_neg_iff_isOrthogonal b).mp hneg)).symm)

/-- **Two-dimensional quantum fixed-angle rigidity**: on a complex inner product space `H` of
rank `2` (not assumed complete), for any `α ∈ (0, π / 2)` and any bijection `φ : ℙ ℂ H → ℙ ℂ H`
preserving quantum angle `α` in both directions, either `φ` is a Wigner symmetry or `α = π / 4`
and `φ` differs from a Wigner symmetry pointwise by at most `Projectivization.orthRay hrank`. -/
theorem preserves_quantumAngle_of_rank_two
    (hrank : Module.rank ℂ H = 2) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    {φ : ℙ ℂ H → ℙ ℂ H} (hbij : Function.Bijective φ)
    (hpres : ∀ p q, quantumAngle (φ p) (φ q) = α ↔ quantumAngle p q = α) :
    IsWignerSymmetry φ ∨
      (α = Real.pi / 4 ∧ ∃ ψ : ℙ ℂ H → ℙ ℂ H, IsWignerSymmetry ψ ∧
        ∀ p, φ p = ψ p ∨ φ p = orthRay hrank (ψ p)) := by
  by_cases hα_ne : α = Real.pi / 4
  · subst hα_ne
    exact Or.inr ⟨rfl, exists_wignerSymmetry_of_preserves_pi_div_four_of_rank_two hrank hbij hpres⟩
  · exact Or.inl (isWignerSymmetry_of_preserves_quantumAngle_of_rank_two
      hrank hα₀ hα₁ hα_ne hbij hpres)

/-- Converse to the `π / 4` branch of two-dimensional fixed-angle rigidity: every map
`φ : ℙ ℂ H → ℙ ℂ H` pointwise equal to `ψ p` or `orthRay hrank (ψ p)` for a Wigner symmetry `ψ`
preserves the quantum angle `π / 4` in both directions. -/
theorem preserves_pi_div_four_of_eq_or_orthRay
    (hrank : Module.rank ℂ H = 2) {ψ φ : ℙ ℂ H → ℙ ℂ H} (hψ : IsWignerSymmetry ψ)
    (hφ : ∀ p, φ p = ψ p ∨ φ p = orthRay hrank (ψ p)) :
    ∀ p q, quantumAngle (φ p) (φ q) = Real.pi / 4 ↔ quantumAngle p q = Real.pi / 4 := by
  intro p q
  let b := orthonormalBasisOfRankTwo hrank
  have hneg : ∀ r : ℙ ℂ H,
      blochVector b (φ r) = blochVector b (ψ r) ∨
        blochVector b (φ r) = -blochVector b (ψ r) := fun r ↦ by
    rcases hφ r with hr | hr
    · exact Or.inl (by rw [hr])
    · exact Or.inr (by rw [hr, blochVector_eq_neg_iff_isOrthogonal]; exact isOrthogonal_orthRay _ _)
  have hinner :
      ⟪(blochVector b (φ p) : E3), (blochVector b (φ q) : E3)⟫_ℝ = 0 ↔
        ⟪(blochVector b (ψ p) : E3), (blochVector b (ψ q) : E3)⟫_ℝ = 0 := by
    rcases hneg p with hp | hp <;> rcases hneg q with hq | hq <;>
      simp [hp, hq, coe_neg_sphere, inner_neg_left, inner_neg_right]
  rw [← inner_blochVector_eq_zero_iff_quantumAngle b, hinner,
    inner_blochVector_eq_zero_iff_quantumAngle b, hψ.quantumAngle_eq p q]

/-- Explicit non-Wigner `π / 4`-preserver on `EuclideanSpace ℂ (Fin 2)`: swapping `[e₀] ↔ [e₁]`
while fixing all remaining projective rays yields a bijection preserving quantum angle `π / 4` in
both directions that is not a Wigner symmetry. -/
theorem exists_bij_preserves_pi_div_four_not_isWignerSymmetry_euclidean_two :
    ∃ φ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) → ℙ ℂ (EuclideanSpace ℂ (Fin 2)),
      Function.Bijective φ ∧
      (∀ p q, quantumAngle (φ p) (φ q) = Real.pi / 4 ↔ quantumAngle p q = Real.pi / 4) ∧
      ¬ IsWignerSymmetry φ := by
  classical
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have he₀ : e₀ ≠ 0 := by simp [e₀]
  have he₁ : e₁ ≠ 0 := by simp [e₁]
  let p₀ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) := mk ℂ e₀ he₀
  let p₁ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) := mk ℂ e₁ he₁
  have hrank : Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have horth : IsOrthogonal p₀ p₁ :=
    quantumAngle_eq_pi_div_two_iff.mp quantumAngle_euclidean_basis_zero_one
  have hp₀_orth : orthRay hrank p₀ = p₁ := (orthRay_eq_iff hrank).mpr horth
  have hp₁_orth : orthRay hrank p₁ = p₀ := (orthRay_eq_iff hrank).mpr horth.symm
  let φ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) → ℙ ℂ (EuclideanSpace ℂ (Fin 2)) := Equiv.swap p₀ p₁
  have hφ_cases : ∀ p, φ p = id p ∨ φ p = orthRay hrank (id p) := fun p ↦ by
    dsimp [φ, id]
    by_cases hp0 : p = p₀
    · subst hp0; exact Or.inr (by simp [hp₀_orth])
    · by_cases hp1 : p = p₁
      · subst hp1; exact Or.inr (by simp [hp₁_orth])
      · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hp0 hp1)
  have hpres : ∀ p q, quantumAngle (φ p) (φ q) = Real.pi / 4 ↔ quantumAngle p q = Real.pi / 4 :=
    preserves_pi_div_four_of_eq_or_orthRay hrank IsWignerSymmetry.id hφ_cases
  refine ⟨φ, (Equiv.swap p₀ p₁).bijective, hpres, fun hwig ↦ ?_⟩
  let w : EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • e₀ + e₁
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) h0
    simp [w, e₀, e₁] at h1
  let pw : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) := mk ℂ w hw_ne
  have hpw_ne0 : pw ≠ p₀ := fun h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ w e₀ hw_ne he₀).mp h
    have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hc
    simp [w, e₀, e₁] at h1
  have hpw_ne1 : pw ≠ p₁ := fun h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ w e₁ hw_ne he₁).mp h
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hc
    simp [w, e₀, e₁] at h0
  have hφ_p₀ : φ p₀ = p₁ := Equiv.swap_apply_left p₀ p₁
  have hφ_pw : φ pw = pw := Equiv.swap_apply_of_ne_of_ne hpw_ne0 hpw_ne1
  have hov := hwig.overlap_eq p₀ pw
  rw [hφ_p₀, hφ_pw] at hov
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hin0 : ⟪e₀, w⟫_ℂ = 2 := by
    simp [w, e₀, e₁, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]
  have hin1 : ⟪e₁, w⟫_ℂ = 1 := by
    simp [w, e₀, e₁, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]
  rw [show p₁ = mk ℂ e₁ he₁ from rfl, show p₀ = mk ℂ e₀ he₀ from rfl,
    show pw = mk ℂ w hw_ne from rfl, overlap_mk, overlap_mk, he₀_norm, he₁_norm,
    one_mul, hin0, hin1] at hov
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have h12 : (1 : ℝ) = 2 := by
    have hmul := congrArg (· * ‖w‖) hov
    simp only [norm_one, Complex.norm_ofNat] at hmul
    field_simp [hwnorm_pos.ne'] at hmul
    exact hmul
  norm_num at h12

end FixedAngleRigidityTwoDim

end Projectivization
