module

public import PaperLib.MeasureTheory.Function.SobolevConjugate
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Critical Ball Sobolev--Poincaré Inequalities on Real Inner Product Spaces

On any finite-dimensional real inner product space `E` of dimension `n = finrank ℝ E`, open balls
`B(x₀, r)` admit global continuous linear Sobolev extension operators `W^{1,p}(B(x₀, r)) →L[ℝ]
W^{1,p}(E)` for `1 ≤ p ≤ ∞` (`Nontrivial E`), critical Sobolev embeddings `W^{1,p}(B(x₀, r)) →L[ℝ]
L^{p⋆}(B(x₀, r))` up to the boundary when `p⋆⁻¹ + n⁻¹ = p⁻¹` and `p⋆ ≠ ∞`, and scale-invariant
critical Sobolev--Poincaré oscillation inequalities

`‖u - ⨍_{B(x₀, r)} u‖_{L^{p⋆}(B(x₀, r))} ≤ C ‖∇u‖_{L^p(B(x₀, r))}`

with positive constant `C` independent of `x₀` and `r > 0`.

## Main declarations

* `Sobolev.exists_extensionL_ball`: global continuous linear extension
  `W^{1,p}(B(x₀, r)) →L[ℝ] W^{1,p}(E)` on any nontrivial finite-dimensional real inner product
  space `E` (`1 ≤ p ≤ ∞`, `0 < r`), left-inverted by restriction.
* `Sobolev.exists_sobolevEmbeddingL_ball`,
  `Sobolev.exists_eLpNorm_value_le_unitBall`,
  `Sobolev.memLp_value_ball`: critical ball Sobolev embedding `W^{1,p}(B(x₀, r)) →L[ℝ]
  L^{p⋆}(B(x₀, r))`, unit-ball `eLpNorm` bound, and `MemLp` integrability at `p⋆` for all `r : ℝ`.
* `Sobolev.exists_ball_eLpNorm_sub_setAverage_le_gradient`,
  `Sobolev.exists_ball_setIntegral_sub_setAverage_rpow_le_gradient`: scale-invariant critical
  ball Sobolev--Poincaré inequality in `eLpNorm` and Bochner integral power forms.
* `MeasureTheory.inv_ofReal_sobolevConjugateExp_add_inv_natCast`,
  `Sobolev.exists_ball_poincare_sobolev_of_lt_finrank`: specialization to
  `PaperLib.MeasureTheory.sobolevConjugateExp n p = n * p / (n - p)` for `1 ≤ p < n`.
* `Sobolev.exists_ball_dim2_w11_pos_oscillation_and_gradient`,
  `Sobolev.not_exists_ball_dim2_w11_l2_without_mean`,
  `Sobolev.not_exists_scaleInvariant_ball_dim2_w11_of_ne`: two-dimensional non-vacuity at
  `p = 1, p⋆ = 2`, necessity of mean subtraction, and necessity of the critical exponent `q = 2` for
  radius-independent scale invariance.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module PaperLib.MeasureTheory Set TauCeti
  TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace Sobolev

/-! ### Section 1: Orthonormal Splitting, Global Ball Extension, and Critical Embedding -/

section BallExtensionAndEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev SplitModel (n : ℕ) :=
  WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))

private lemma finrank_splitModel [Nontrivial E] :
    finrank ℝ (SplitModel (finrank ℝ E)) = finrank ℝ E := by
  have hpos : 0 < finrank ℝ E := Module.finrank_pos
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1)))).finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  omega

private def splitLinearIsometryEquiv [Nontrivial E] : SplitModel (finrank ℝ E) ≃ₗᵢ[ℝ] E :=
  (stdOrthonormalBasis ℝ (SplitModel (finrank ℝ E))).repr.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr finrank_splitModel)).trans
      (stdOrthonormalBasis ℝ E).repr.symm)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Global Sobolev extension from open balls on finite-dimensional real inner product spaces.**
If `E` is nontrivial and finite-dimensional, `1 ≤ p ≤ ∞`, and `r > 0`, there exists a continuous
linear extension operator `T : W^{1,p}(B(x₀, r)) →L[ℝ] W^{1,p}(E)` whose composition with
restriction to `B(x₀, r)` is the identity. -/
theorem exists_extensionL_ball [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (x₀ : E) {r : ℝ}
    (hr : 0 < r) :
    ∃ T : W1p volume ⟨ball x₀ r, isOpen_ball⟩ p →L[ℝ] W1p volume (⊤ : Opens E) p,
      (W1p.restrictL (le_top : (⟨ball x₀ r, isOpen_ball⟩ : Opens E) ≤ ⊤)).comp T =
        ContinuousLinearMap.id ℝ (W1p volume ⟨ball x₀ r, isOpen_ball⟩ p) := by
  let e : SplitModel (finrank ℝ E) ≃ₗᵢ[ℝ] E := splitLinearIsometryEquiv
  let g : SplitModel (finrank ℝ E) ≃ᵃⁱ[ℝ] E :=
    e.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ x₀)
  have hg0 : g 0 = x₀ := by simp [g]
  let B₀ : Opens (SplitModel (finrank ℝ E)) := ⟨ball 0 r, isOpen_ball⟩
  let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  have hB₀ : (B₀ : Set (SplitModel (finrank ℝ E))) = g ⁻¹' (B : Set E) := by
    change ball (0 : SplitModel (finrank ℝ E)) r = g ⁻¹' ball x₀ r
    rw [← hg0]
    exact (g.isometry.preimage_ball 0 r).symm
  have htop :
      ((⊤ : Opens E) : Set E) = g.symm ⁻¹' ((⊤ : Opens (SplitModel (finrank ℝ E))) : Set _) := by
    simp
  obtain ⟨T₀, hT₀⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := B₀) (L := 1) (p := p)
    (isLipschitzDomainWith_ball (0 : SplitModel (finrank ℝ E)) hr zero_lt_one) isBounded_ball
  let T : W1p volume B p →L[ℝ] W1p volume (⊤ : Opens E) p :=
    (W1p.compAffineIsometryEquivL g.symm htop).comp
      (T₀.comp (W1p.compAffineIsometryEquivL g hB₀))
  refine ⟨T, ContinuousLinearMap.ext fun u ↦ W1p.ext_value (Lp.ext ?_)⟩
  have hBsymm : (B : Set E) = g.symm ⁻¹' (B₀ : Set (SplitModel (finrank ℝ E))) := by
    rw [hB₀, ← Set.preimage_comp]
    ext x
    simp
  have hmp_restrict : MeasurePreserving g.symm (volume.restrict (B : Set E))
      (volume.restrict (B₀ : Set (SplitModel (finrank ℝ E)))) := by
    have h1 := g.symm.measurePreserving.restrict_preimage
      (s := (B₀ : Set (SplitModel (finrank ℝ E)))) isOpen_ball.measurableSet
    rwa [← hBsymm] at h1
  have hT₀_eq : W1p.restrictL le_top (T₀ (W1p.compAffineIsometryEquivL g hB₀ u)) =
      W1p.compAffineIsometryEquivL g hB₀ u := by
    simpa using congrArg (· (W1p.compAffineIsometryEquivL g hB₀ u)) hT₀.1
  have h_ae_B₀ : ∀ᵐ z ∂volume.restrict (B₀ : Set (SplitModel (finrank ℝ E))),
      W1p.value (T₀ (W1p.compAffineIsometryEquivL g hB₀ u)) z = W1p.value u (g z) := by
    filter_upwards [(W1p.value_restrictL_ae (Omega := (⊤ : Opens (SplitModel (finrank ℝ E))))
        (U := B₀) le_top (T₀ (W1p.compAffineIsometryEquivL g hB₀ u))).symm,
      W1p.value_compAffineIsometryEquivL_ae g hB₀ u] with z hz1 hz2
    rw [hz1, hT₀_eq, hz2]
  filter_upwards [W1p.value_restrictL_ae (Omega := (⊤ : Opens E)) (U := B) le_top (T u),
    ae_restrict_of_ae_restrict_of_subset (Set.subset_univ (B : Set E))
      (W1p.value_compAffineIsometryEquivL_ae g.symm htop
        (T₀ (W1p.compAffineIsometryEquivL g hB₀ u))),
    hmp_restrict.quasiMeasurePreserving.ae h_ae_B₀] with x hx1 hx2 hx3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, T] at hx1 ⊢
  rw [hx1, hx2, hx3, g.apply_symm_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nontrivial_of_inv_add_inv_finrank_eq_inv {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) : Nontrivial E := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hn0 : finrank ℝ E ≠ 0 := ne_zero_of_inv_add_inv_eq_inv hp0 hexp
  exact Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn0)

/-- **Critical Sobolev embedding on open balls.** Let `E` be a finite-dimensional real inner product
space of dimension `n = finrank ℝ E`, and let `1 ≤ p` and `p⋆ ≠ ∞` satisfy `p⋆⁻¹ + n⁻¹ = p⁻¹`.
For every `x₀ : E` and `r > 0`, inclusion induces a continuous linear operator
`W^{1,p}(B(x₀, r)) →L[ℝ] L^{p⋆}(B(x₀, r))` agreeing almost everywhere with `W1p.value`. -/
theorem exists_sobolevEmbeddingL_ball {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ S : W1p volume ⟨ball x₀ r, isOpen_ball⟩ p →L[ℝ]
        Lp ℝ pstar (volume.restrict (ball x₀ r)),
      ∀ u, S u =ᵐ[volume.restrict (ball x₀ r)] W1p.value u := by
  have : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  have : Nontrivial E := nontrivial_of_inv_add_inv_finrank_eq_inv hexp
  let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  obtain ⟨T, hT⟩ := exists_extensionL_ball (p := p) x₀ hr
  have hle : volume.restrict (B : Set E) ≤
      (1 : ℝ≥0∞) • volume.restrict ((⊤ : Opens E) : Set E) := by
    rw [one_smul]
    exact Measure.restrict_mono_set volume (Set.subset_univ _)
  refine ⟨(Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle).comp
      ((W1p.sobolevEmbeddingTopL hpstar hexp).comp T), fun u ↦ ?_⟩
  have hu : W1p.restrictL le_top (T u) = u := by
    simpa using congrArg (· u) hT
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
      (W1p.sobolevEmbeddingTopL hpstar hexp (T u)),
    ae_restrict_of_ae_restrict_of_subset (Set.subset_univ (B : Set E))
      (W1p.coeFn_sobolevEmbeddingTopL hpstar hexp (T u)),
    W1p.value_restrictL_ae (Omega := (⊤ : Opens E)) (U := B) le_top (T u)] with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, ← h3, hu]

/-- **Unit-ball critical Sobolev norm inequality.** Under `p⋆⁻¹ + n⁻¹ = p⁻¹` and `p⋆ ≠ ∞`, there
exists `C₀ : ℝ≥0` such that `‖u‖_{L^{p⋆}(B(0, 1))} ≤ C₀ ‖u‖_{W^{1,p}(B(0, 1))}` for all
`u ∈ W^{1,p}(B(0, 1))`. -/
theorem exists_eLpNorm_value_le_unitBall {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    ∃ C₀ : ℝ≥0, ∀ u : W1p volume ⟨ball (0 : E) 1, isOpen_ball⟩ p,
      eLpNorm (W1p.value u) pstar (volume.restrict (ball (0 : E) 1)) ≤ C₀ * ‖u‖ₑ := by
  have : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  obtain ⟨S, hS⟩ := exists_sobolevEmbeddingL_ball (p := p) hpstar hexp (0 : E) zero_lt_one
  exact W1p.exists_eLpNorm_value_le_of_ae_eq measure_ball_lt_top.ne le_rfl S hS

/-- **Critical Sobolev `MemLp` integrability on open balls of arbitrary radius.** Under
`p⋆⁻¹ + n⁻¹ = p⁻¹` and `p⋆ ≠ ∞`, every `u ∈ W^{1,p}(B(x₀, r))` satisfies
`MemLp (W1p.value u) p⋆ (volume.restrict (ball x₀ r))` for every `r : ℝ` (including `r ≤ 0`, where
the ball is empty). -/
theorem memLp_value_ball {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {x₀ : E} {r : ℝ}
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ p) :
    MemLp (W1p.value u) pstar (volume.restrict (ball x₀ r)) := by
  have : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  rcases le_or_gt r 0 with hr | hr
  · have hres0 : volume.restrict (ball x₀ r) = (0 : Measure E) := by
      rw [Metric.ball_eq_empty.2 hr, Measure.restrict_empty]
    rw [hres0]
    simp [MemLp]
  · obtain ⟨S, hS⟩ := exists_sobolevEmbeddingL_ball (p := p) hpstar hexp x₀ hr
    exact (Lp.memLp (S u)).ae_eq (hS u)

end BallExtensionAndEmbedding

/-! ### Section 2: Affine Homothety Scaling and Critical Ball Sobolev--Poincaré Inequality -/

section BallCriticalPoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma image_homothety_unitBall {r : ℝ} (hr : 0 < r) (x₀ : E) :
    (fun z : E ↦ x₀ + r • z) '' ball (0 : E) 1 = ball x₀ r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  · intro hy
    refine ⟨r⁻¹ • (y - x₀), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      rw [mem_ball, dist_eq_norm] at hy
      exact (inv_mul_lt_iff₀ hr).2 (by linarith)
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma det_smulLeft {r : ℝ} (hr : r ≠ 0) :
    LinearMap.det ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) : E ≃L[ℝ] E) : E →ₗ[ℝ] E) =
      r ^ finrank ℝ E := by
  have hlin : ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) : E ≃L[ℝ] E) : E →ₗ[ℝ] E) =
      r • LinearMap.id := by
    ext z
    simp [Units.smul_def]
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]

private lemma map_restrict_homothety_unitBall {r : ℝ} (hr : 0 < r) (x₀ : E) :
    (volume.restrict (ball (0 : E) 1)).map (fun z : E ↦ x₀ + r • z) =
      ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) • volume.restrict (ball x₀ r) := by
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  let e : E ≃ᵐ E := A.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft x₀)
  have he : (e : E → E) = fun z ↦ x₀ + r • z := by
    ext z
    simp [e, A, Units.smul_def]
  have hA_det : LinearMap.det (A : E →ₗ[ℝ] E) = r ^ finrank ℝ E := det_smulLeft hr.ne'
  have hmap_glob : (volume : Measure E).map e = ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) • volume := by
    rw [he, show (fun z : E ↦ x₀ + r • z) = fun z ↦ x₀ + A z by ext z; simp [A, Units.smul_def],
      Measure.map_affine_addHaar_eq_smul volume A x₀, hA_det,
      abs_of_pos (inv_pos.2 (pow_pos hr _))]
  ext s hs
  rw [← he, Measure.map_apply e.measurable hs, Measure.restrict_apply (e.measurable hs),
    smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  have hpre_inter : e ⁻¹' (s ∩ ball x₀ r) = e ⁻¹' s ∩ ball (0 : E) 1 := by
    rw [Set.preimage_inter, he]
    congr 1
    rw [← image_homothety_unitBall hr x₀, Set.preimage_image_eq _ (fun a b hab ↦ by
      have := congrArg (fun x ↦ r⁻¹ • (x - x₀)) hab
      simpa [hr.ne', smul_smul] using this)]
  have hmeas_inter : MeasurableSet (s ∩ ball x₀ r) := hs.inter isOpen_ball.measurableSet
  have hkey := congrArg (fun ν : Measure E ↦ ν (s ∩ ball x₀ r)) hmap_glob
  rw [Measure.map_apply e.measurable hmeas_inter, smul_apply, smul_eq_mul, hpre_inter] at hkey
  exact hkey

private lemma eLpNorm_ball_homothety {F : Type*} [NormedAddCommGroup F] {q : ℝ≥0∞}
    {r : ℝ} (hr : 0 < r) (x₀ : E) {f : E → F}
    (hf : AEStronglyMeasurable f (volume.restrict (ball x₀ r))) :
    eLpNorm f q (volume.restrict (ball x₀ r)) =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / q.toReal)) *
        eLpNorm (fun z ↦ f (x₀ + r • z)) q (volume.restrict (ball (0 : E) 1)) := by
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  let e : E ≃ᵐ E := A.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft x₀)
  have he : (e : E → E) = fun z ↦ x₀ + r • z := by
    ext z
    simp [e, A, Units.smul_def]
  have hmap := map_restrict_homothety_unitBall hr x₀
  have hpos_pow : 0 < r ^ finrank ℝ E := pow_pos hr _
  have hres_eq : volume.restrict (ball x₀ r) =
      ENNReal.ofReal (r ^ finrank ℝ E) •
        (volume.restrict (ball (0 : E) 1)).map e := by
    rw [he, hmap, smul_smul, ← ENNReal.ofReal_mul hpos_pow.le, mul_inv_cancel₀ hpos_pow.ne',
      ENNReal.ofReal_one, one_smul]
  have hf_map : AEStronglyMeasurable f ((volume.restrict (ball (0 : E) 1)).map e) := by
    rw [he, hmap]
    exact hf.smul_measure _
  rw [hres_eq, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.2 hpos_pow),
    eLpNorm_map_measure hf_map e.measurable.aemeasurable,
    smul_eq_mul, one_div, ENNReal.toReal_inv,
    ENNReal.ofReal_rpow_of_pos hpos_pow, ← Real.rpow_natCast r (finrank ℝ E),
    ← Real.rpow_mul hr.le, ← div_eq_mul_inv]
  congr 2

private lemma setAverage_ball_homothety {r : ℝ} (hr : 0 < r) (x₀ : E) (f : E → ℝ) :
    (⨍ x in ball x₀ r, f x) = ⨍ z in ball (0 : E) 1, f (x₀ + r • z) := by
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  have hA_det : LinearMap.det (A : E →ₗ[ℝ] E) = r ^ finrank ℝ E := det_smulLeft hr.ne'
  have himg : (fun z ↦ x₀ + A z) '' ball (0 : E) 1 = ball x₀ r := by
    simpa [A, Units.smul_def] using image_homothety_unitBall hr x₀
  have hint : ∫ x in ball x₀ r, f x =
      r ^ finrank ℝ E * ∫ z in ball (0 : E) 1, f (x₀ + r • z) := by
    rw [← himg, A.integral_image_affine x₀ f (ball 0 1) volume, hA_det,
      abs_of_pos (pow_pos hr _)]
    simp [A, Units.smul_def, integral_const_mul]
  have hvol1_pos : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hpow_ne : r ^ finrank ℝ E ≠ 0 := (pow_pos hr _).ne'
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    Measure.addHaar_real_ball_of_pos volume x₀ hr, hint]
  field_simp [hpow_ne, hvol1_pos.ne']

/-- **Unit-ball critical Sobolev--Poincaré bound.** Combining `exists_eLpNorm_value_le_unitBall`
with `W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball` controls the `L^{p⋆}` mean oscillation on
`B(0, 1)` by `‖∇v‖_{L^p(B(0, 1))}` alone. -/
private lemma unitBall_eLpNorm_sub_setAverage_le_gradient {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    ∃ C > (0 : ℝ), ∀ v : W1p volume ⟨ball (0 : E) 1, isOpen_ball⟩ p,
      eLpNorm (fun z ↦ W1p.value v z - ⨍ y in ball (0 : E) 1, W1p.value v y) pstar
          (volume.restrict (ball (0 : E) 1)) ≤
        ENNReal.ofReal C * ‖W1p.gradient v‖ₑ := by
  have hp_top : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_value_le_unitBall (E := E) (p := p) hpstar hexp
  let B₁ : Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (B₁ : Set E)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine ⟨(C₀ : ℝ) * (2 ^ (finrank ℝ E + 1) + 1) + 1, by positivity, fun v ↦ ?_⟩
  set m : ℝ := ⨍ y in ball (0 : E) 1, W1p.value v y
  set v₀ : W1p volume B₁ p := v - W1p.const m
  have hv₀_val : (W1p.value v₀ : E → ℝ) =ᵐ[volume.restrict (ball (0 : E) 1)]
      fun z ↦ W1p.value v z - m := by
    filter_upwards [W1p.value_sub_ae v (W1p.const m : W1p volume B₁ p),
      W1p.value_const (mu := volume) (Omega := B₁) (p := p) m ▸
        Lp.coeFn_const p (volume.restrict (B₁ : Set E)) m] with z hz1 hz2
    dsimp only [v₀]
    rw [hz1, Pi.sub_apply, hz2, Function.const_apply]
  have hv₀_grad : W1p.gradient v₀ = W1p.gradient v := by
    dsimp only [v₀]
    rw [W1p.gradient_sub, W1p.gradient_const, sub_zero]
  have hpoin := W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball (mu := volume) (Omega := B₁)
    (p := p) hp_top rfl v
  rw [mul_one] at hpoin
  have hval_norm : ‖W1p.value v₀‖ ≤ 2 ^ (finrank ℝ E + 1) * ‖W1p.gradient v‖ := by
    have henorm : ‖W1p.value v₀‖ₑ ≤ ENNReal.ofReal (2 ^ (finrank ℝ E + 1)) * ‖W1p.gradient v‖ₑ := by
      rw [MeasureTheory.Lp.eNorm_def]
      change eLpNorm (W1p.value v₀) p (volume.restrict (ball (0 : E) 1)) ≤ _
      rw [eLpNorm_congr_ae hv₀_val]
      exact hpoin
    rw [← toReal_eNorm (W1p.value v₀), ← toReal_eNorm (W1p.gradient v),
      ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 ^ (finrank ℝ E + 1)),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) henorm
  have hv₀_norm : ‖v₀‖ ≤ (2 ^ (finrank ℝ E + 1) + 1) * ‖W1p.gradient v‖ := by
    calc ‖v₀‖ ≤ ‖W1p.value v₀‖ + ‖W1p.gradient v₀‖ := W1p.norm_le_norm_value_add_norm_gradient v₀
      _ ≤ 2 ^ (finrank ℝ E + 1) * ‖W1p.gradient v‖ + ‖W1p.gradient v‖ := by
          rw [hv₀_grad]
          linarith
      _ = (2 ^ (finrank ℝ E + 1) + 1) * ‖W1p.gradient v‖ := by ring
  have hv₀_enorm : ‖v₀‖ₑ ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 1) + 1) * ‖W1p.gradient v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hv₀_norm
  have hC_le : (C₀ : ℝ≥0∞) * ENNReal.ofReal (2 ^ (finrank ℝ E + 1) + 1) ≤
      ENNReal.ofReal ((C₀ : ℝ) * (2 ^ (finrank ℝ E + 1) + 1) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc eLpNorm (fun z ↦ W1p.value v z - m) pstar (volume.restrict (ball (0 : E) 1))
      = eLpNorm (W1p.value v₀) pstar (volume.restrict (ball (0 : E) 1)) :=
        eLpNorm_congr_ae hv₀_val.symm
    _ ≤ (C₀ : ℝ≥0∞) * ‖v₀‖ₑ := hC₀ v₀
    _ ≤ (C₀ : ℝ≥0∞) * (ENNReal.ofReal (2 ^ (finrank ℝ E + 1) + 1) * ‖W1p.gradient v‖ₑ) := by
        gcongr
    _ = ((C₀ : ℝ≥0∞) * ENNReal.ofReal (2 ^ (finrank ℝ E + 1) + 1)) * ‖W1p.gradient v‖ₑ :=
        (mul_assoc _ _ _).symm
    _ ≤ ENNReal.ofReal ((C₀ : ℝ) * (2 ^ (finrank ℝ E + 1) + 1) + 1) * ‖W1p.gradient v‖ₑ := by
        gcongr

/-- **Scale-invariant critical ball Sobolev--Poincaré inequality (`eLpNorm` form).** Let `E` be a
finite-dimensional real inner product space of dimension `n = finrank ℝ E`, and let `1 ≤ p` and
`p⋆ ≠ ∞` satisfy `p⋆⁻¹ + n⁻¹ = p⁻¹`. There exists `C > 0` depending only on `E`, `p`, and `p⋆`
such that for every `x₀ : E`, every `r > 0`, and every `u ∈ W^{1,p}(B(x₀, r))`, `u` belongs to
`L^{p⋆}(B(x₀, r))` and
`‖u - ⨍_{B(x₀, r)} u‖_{L^{p⋆}(B(x₀, r))} ≤ ENNReal.ofReal C * ‖∇u‖_{L^p(B(x₀, r))}`. -/
theorem exists_ball_eLpNorm_sub_setAverage_le_gradient {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    ∃ C > (0 : ℝ), ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∀ u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ p,
        MemLp (W1p.value u) pstar (volume.restrict (ball x₀ r)) ∧
          eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y) pstar
              (volume.restrict (ball x₀ r)) ≤
            ENNReal.ofReal C * eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ r)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_top : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hpstar1 : 1 ≤ pstar := one_le_of_inv_add_eq_inv hexp
  have hpstar0 : pstar ≠ 0 := (zero_lt_one.trans_le hpstar1).ne'
  have hscale_exp : (finrank ℝ E : ℝ) / pstar.toReal + 1 = (finrank ℝ E : ℝ) / p.toReal :=
    natCast_div_toReal_add_one_of_inv_add_inv_eq_inv hp0 hexp
  obtain ⟨C, hC_pos, hunit⟩ := unitBall_eLpNorm_sub_setAverage_le_gradient (E := E) (p := p)
    hpstar hexp
  refine ⟨C, hC_pos, fun x₀ {r} hr u ↦ ⟨memLp_value_ball hpstar hexp u, ?_⟩⟩
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  let Φ : E → E := fun z ↦ x₀ + r • z
  have hΦ_eq : Φ = fun z ↦ x₀ + A z := by
    ext z
    simp [Φ, A, Units.smul_def]
  have hA_clm : (A : E →L[ℝ] E) = r • ContinuousLinearMap.id ℝ E := by
    ext z
    simp [A, Units.smul_def]
  have hA_det : LinearMap.det (A : E →ₗ[ℝ] E) = r ^ finrank ℝ E := det_smulLeft hr.ne'
  have hfderiv : ∀ z, fderiv ℝ Φ z = r • ContinuousLinearMap.id ℝ E := fun z ↦ by
    rw [hΦ_eq, ← hA_clm]
    exact (A.hasFDerivAt.const_add x₀).fderiv
  let B₁ : Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  have hdiff : DifferentiableOn ℝ Φ (B₁ : Set E) := by
    rw [hΦ_eq]
    exact (A.differentiable.const_add x₀).differentiableOn
  have hinj : InjOn Φ (B₁ : Set E) := by
    rw [hΦ_eq]
    exact ((add_right_injective x₀).comp A.injective).injOn
  have hmaps : MapsTo Φ (B₁ : Set E) (B : Set E) := fun z hz ↦ by
    change Φ z ∈ ball x₀ r
    rw [← image_homothety_unitBall hr x₀]
    exact mem_image_of_mem Φ hz
  have hL : ∀ z ∈ (B₁ : Set E), ‖fderiv ℝ Φ z‖ ≤ r := fun z _ ↦ by
    rw [hfderiv z, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  have hdet : ∀ z ∈ (B₁ : Set E), r ^ finrank ℝ E ≤ |(fderiv ℝ Φ z).det| := fun z _ ↦ by
    rw [hfderiv z, ← hA_clm]
    change r ^ finrank ℝ E ≤ |LinearMap.det (A : E →ₗ[ℝ] E)|
    rw [hA_det, abs_of_pos (pow_pos hr _)]
  set v : W1p volume B₁ p := W1p.compL Φ hp_top hdiff hinj hmaps hL (pow_pos hr _) hdet u
  have hv_val : W1p.value v =ᵐ[volume.restrict (ball (0 : E) 1)] fun z ↦ W1p.value u (Φ z) :=
    W1p.value_compL_ae Φ hp_top hdiff hinj hmaps hL (pow_pos hr _) hdet u
  have hv_grad : W1p.gradient v =ᵐ[volume.restrict (ball (0 : E) 1)]
      fun z ↦ r • W1p.gradient u (Φ z) := by
    filter_upwards [W1p.gradient_compL_ae Φ hp_top hdiff hinj hmaps hL (pow_pos hr _) hdet u]
      with z hz
    rw [hz, hfderiv z, map_smul, ContinuousLinearMap.adjoint_id, smul_apply,
      ContinuousLinearMap.id_apply]
  set m : ℝ := ⨍ y in ball x₀ r, W1p.value u y
  have hm_eq : m = ⨍ z in ball (0 : E) 1, W1p.value v z := by
    rw [show m = ⨍ z in ball (0 : E) 1, W1p.value u (Φ z) from
      setAverage_ball_homothety hr x₀ (W1p.value u)]
    exact (average_congr hv_val).symm
  have hlhs : eLpNorm (fun x ↦ W1p.value u x - m) pstar (volume.restrict (ball x₀ r)) =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / pstar.toReal)) *
        eLpNorm (fun z ↦ W1p.value v z - ⨍ y in ball (0 : E) 1, W1p.value v y) pstar
          (volume.restrict (ball (0 : E) 1)) := by
    rw [eLpNorm_ball_homothety hr x₀ (f := fun x ↦ W1p.value u x - m)
      ((Lp.aestronglyMeasurable (W1p.value u)).sub aestronglyMeasurable_const)]
    congr 1
    rw [← hm_eq]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hv_val] with z hz
    simp only [hz, Φ]
  have hgrad_scale : ‖W1p.gradient v‖ₑ =
      ENNReal.ofReal r *
        eLpNorm (fun z ↦ W1p.gradient u (Φ z)) p (volume.restrict (ball (0 : E) 1)) := by
    rw [MeasureTheory.Lp.eNorm_def]
    change eLpNorm (W1p.gradient v) p (volume.restrict (ball (0 : E) 1)) = _
    rw [eLpNorm_congr_ae hv_grad]
    change eLpNorm (r • fun z ↦ W1p.gradient u (Φ z)) p (volume.restrict (ball (0 : E) 1)) = _
    rw [eLpNorm_const_smul]
    congr 1
    rw [Real.eNorm_eq_ofReal hr.le]
  have hrhs_grad : eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ r)) =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / pstar.toReal)) * ‖W1p.gradient v‖ₑ := by
    rw [eLpNorm_ball_homothety hr x₀ (Lp.aestronglyMeasurable (W1p.gradient u)),
      hgrad_scale, ← mul_assoc]
    congr 1
    rw [← hscale_exp, Real.rpow_add hr, Real.rpow_one,
      ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  rw [hlhs, hrhs_grad]
  calc ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / pstar.toReal)) *
        eLpNorm (fun z ↦ W1p.value v z - ⨍ y in ball (0 : E) 1, W1p.value v y) pstar
          (volume.restrict (ball (0 : E) 1))
      ≤ ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / pstar.toReal)) *
          (ENNReal.ofReal C * ‖W1p.gradient v‖ₑ) := by
        gcongr
        exact hunit v
    _ = ENNReal.ofReal C *
          (ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / pstar.toReal)) * ‖W1p.gradient v‖ₑ) := by
        ring

private lemma ball_setIntegral_sub_setAverage_rpow_le_of_eLpNorm {p pstar : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hpstar0 : pstar ≠ 0) (hpstar : pstar ≠ ∞)
    (hpstar1 : 1 ≤ pstar) {x₀ : E} {r C : ℝ} (hC_nn : 0 ≤ C)
    {u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ p}
    (hmem : MemLp (W1p.value u) pstar (volume.restrict (ball x₀ r)))
    (hest : eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y) pstar
        (volume.restrict (ball x₀ r)) ≤
      ENNReal.ofReal C * eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ r))) :
    (∫ x in ball x₀ r,
        |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y| ^ pstar.toReal) ^
        (1 / pstar.toReal) ≤
      C * (∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have : Fact (1 ≤ pstar) := ⟨hpstar1⟩
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set m : ℝ := ⨍ y in ball x₀ r, W1p.value u y
  have hmem_osc : MemLp (fun x ↦ W1p.value u x - m) pstar (volume.restrict (ball x₀ r)) :=
    hmem.sub (memLp_const m)
  have hreal_le : (eLpNorm (fun x ↦ W1p.value u x - m) pstar (volume.restrict (ball x₀ r))).toReal ≤
      C * (eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ r))).toReal := by
    rw [← ENNReal.toReal_ofReal hC_nn, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top (W1p.gradient u))) hest
  have hlhs_eq : (eLpNorm (fun x ↦ W1p.value u x - m) pstar (volume.restrict (ball x₀ r))).toReal =
      (∫ x in ball x₀ r, |W1p.value u x - m| ^ pstar.toReal) ^ (1 / pstar.toReal) := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hpstar0 hpstar
      hmem_osc.aestronglyMeasurable, one_div]
    simp_rw [Real.norm_eq_abs]
  have hrhs_eq : (eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ r))).toReal =
      (∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ p.toReal) ^ (1 / p.toReal) := by
    have hgrad_meas : AEStronglyMeasurable (W1p.gradient u : E → E)
        (volume.restrict (ball x₀ r)) := Lp.aestronglyMeasurable (W1p.gradient u)
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp0 hp_top hgrad_meas, one_div]
  rwa [hlhs_eq, hrhs_eq] at hreal_le

/-- **Scale-invariant critical ball Sobolev--Poincaré inequality (integral power form).** Under
`p⋆⁻¹ + n⁻¹ = p⁻¹` and `p⋆ ≠ ∞`, there exists `C > 0` depending only on `E`, `p`, and `p⋆` such
that for every `x₀ : E`, `r > 0`, and `u ∈ W^{1,p}(B(x₀, r))`,
`(∫_{B(x₀, r)} |u(x) - ⨍_{B(x₀, r)} u| ^ p⋆) ^ (1 / p⋆) ≤ C * (∫_{B(x₀, r)} ‖∇u(x)‖ ^ p) ^ (1 / p)`.
-/
theorem exists_ball_setIntegral_sub_setAverage_rpow_le_gradient {p pstar : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    ∃ C > (0 : ℝ), ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∀ u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ p,
        MemLp (W1p.value u) pstar (volume.restrict (ball x₀ r)) ∧
          (∫ x in ball x₀ r,
              |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y| ^ pstar.toReal) ^
              (1 / pstar.toReal) ≤
            C * (∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_top : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have hpstar1 : 1 ≤ pstar := one_le_of_inv_add_eq_inv hexp
  have hpstar0 : pstar ≠ 0 := (zero_lt_one.trans_le hpstar1).ne'
  obtain ⟨C, hC_pos, hmain⟩ := exists_ball_eLpNorm_sub_setAverage_le_gradient (E := E)
    (p := p) hpstar hexp
  refine ⟨C, hC_pos, fun x₀ {r} _ u ↦ ?_⟩
  obtain ⟨hmem, hest⟩ := hmain x₀ ‹0 < r› u
  exact ⟨hmem, ball_setIntegral_sub_setAverage_rpow_le_of_eLpNorm hp0 hp_top hpstar0 hpstar hpstar1
    hC_pos.le hmem hest⟩

end BallCriticalPoincare

end Sobolev

/-! ### Section 3: Real Sobolev Conjugate Exponent Specialization (`1 ≤ p < n`) -/

namespace MeasureTheory

/-- For `0 < p < n`, the Sobolev conjugate exponent `p⋆ = sobolevConjugateExp n p` satisfies
`(ENNReal.ofReal p⋆)⁻¹ + (n : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹`. -/
theorem inv_ofReal_sobolevConjugateExp_add_inv_natCast {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hpn : p < (n : ℝ)) :
    (ENNReal.ofReal (sobolevConjugateExp n p))⁻¹ + (n : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ := by
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hpstar_pos : 0 < sobolevConjugateExp n p := sobolevConjugateExp_pos hp0 hpn
  have hreal : (sobolevConjugateExp n p)⁻¹ + (n : ℝ)⁻¹ = p⁻¹ := by
    rw [inv_sobolevConjugateExp_eq hp0 hpn, sub_add_cancel]
  rw [← ENNReal.ofReal_inv_of_pos hpstar_pos, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_inv_of_pos hn0, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (inv_nonneg.2 hpstar_pos.le) (inv_nonneg.2 hn0.le), hreal]

end MeasureTheory

namespace Sobolev

/-- **Scale-invariant critical ball Sobolev--Poincaré inequality for real exponents `1 ≤ p < n`.**
In any finite-dimensional real inner product space `E` of dimension `n = finrank ℝ E`, for every
real `p` with `1 ≤ p < n` and `p⋆ = sobolevConjugateExp n p = n * p / (n - p)`, there exists
`C > 0` depending only on `E` and `p` such that for every `x₀ : E`, `r > 0`, and
`u ∈ W^{1,p}(B(x₀, r))`, `u ∈ L^{p⋆}(B(x₀, r))` and both the `eLpNorm` and integral power
critical Sobolev--Poincaré inequalities hold. -/
theorem exists_ball_poincare_sobolev_of_lt_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < (finrank ℝ E : ℝ)) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
    ∃ C > (0 : ℝ), ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∀ u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p),
        MemLp (W1p.value u) (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p))
            (volume.restrict (ball x₀ r)) ∧
          eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y)
              (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p))
              (volume.restrict (ball x₀ r)) ≤
            ENNReal.ofReal C *
              eLpNorm (W1p.gradient u) (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) ∧
          (∫ x in ball x₀ r,
              |W1p.value u x - ⨍ y in ball x₀ r, W1p.value u y| ^
                sobolevConjugateExp (finrank ℝ E) p) ^
              (1 / sobolevConjugateExp (finrank ℝ E) p) ≤
            C * (∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ p) ^ (1 / p) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hpstar_pos : 0 < sobolevConjugateExp (finrank ℝ E) p := sobolevConjugateExp_pos hp0 hpn
  have hexp := inv_ofReal_sobolevConjugateExp_add_inv_natCast hp0 hpn
  have hpstar_ne_top : ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have hpstar_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p) :=
    one_le_of_inv_add_eq_inv hexp
  have hpstar_ne0 : ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.2 hpstar_pos
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hp0
  obtain ⟨C, hC_pos, hmain⟩ := exists_ball_eLpNorm_sub_setAverage_le_gradient (E := E)
    (p := ENNReal.ofReal p) (pstar := ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p))
    hpstar_ne_top hexp
  refine ⟨C, hC_pos, fun x₀ {r} hr u ↦ ?_⟩
  obtain ⟨hmem, hest⟩ := hmain x₀ hr u
  refine ⟨hmem, hest, ?_⟩
  have hreal := ball_setIntegral_sub_setAverage_rpow_le_of_eLpNorm hp_ne0 ENNReal.ofReal_ne_top
    hpstar_ne0 hpstar_ne_top hpstar_one hC_pos.le hmem hest
  rwa [ENNReal.toReal_ofReal hpstar_pos.le, ENNReal.toReal_ofReal hp0.le] at hreal

/-! ### Section 4: Two-Dimensional Non-Vacuity and Sharpness Witnesses -/

section Dim2Sharpness

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

private abbrev Ball2 (x₀ : Plane2) (r : ℝ) : Opens Plane2 := ⟨ball x₀ r, isOpen_ball⟩

private lemma setAverage_proj0_ball_zero {r : ℝ} :
    (⨍ y in ball (0 : Plane2) r, (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ Plane2) y) =
      0 := by
  let ℓ : StrongDual ℝ Plane2 := EuclideanSpace.proj 0
  rw [setAverage_eq]
  have hinv := integral_neg_eq_self ((ball (0 : Plane2) r).indicator ℓ) volume
  rw [show (fun y ↦ (ball (0 : Plane2) r).indicator ℓ (-y)) =
      fun y ↦ -((ball (0 : Plane2) r).indicator ℓ y) by
    ext y
    by_cases hy : y ∈ ball (0 : Plane2) r
    · simp [hy, show -y ∈ ball (0 : Plane2) r by simpa [mem_ball, dist_zero_right] using hy]
    · simp [hy, show -y ∉ ball (0 : Plane2) r by simpa [mem_ball, dist_zero_right] using hy],
    integral_neg, integral_indicator measurableSet_ball] at hinv
  rw [show ∫ y in ball (0 : Plane2) r, ℓ y = 0 by linarith, smul_zero]

private lemma norm_dual_proj0_plane2 :
    ‖(InnerProductSpace.toDual ℝ Plane2).symm (EuclideanSpace.proj (0 : Fin 2))‖ = 1 := by
  let ℓ : StrongDual ℝ Plane2 := EuclideanSpace.proj 0
  rw [LinearIsometryEquiv.norm_map]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound ℓ zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact PiLp.norm_apply_le x 0
  · let e₀ : Plane2 := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by
      simp [e₀]
    have happ : ‖ℓ e₀‖ = 1 := by
      simp [ℓ, e₀]
    have hle := ℓ.le_opNorm e₀
    rw [he₀, mul_one, happ] at hle
    exact hle

/-- **Positive non-vacuity witness in dimension `2` (`p = 1`, `p⋆ = 2`).** On the planar unit disc
`B(0, 1) ⊂ ℝ²`, the coordinate function `x ↦ x₀` lies in `W^{1,1}(B(0, 1))` with strictly positive
`L²` oscillation and strictly positive `L¹` gradient norm. -/
theorem exists_ball_dim2_w11_pos_oscillation_and_gradient :
    ∃ u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ 1,
      0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          |W1p.value u x - ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, W1p.value u y| ^ 2 ∧
        0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖W1p.gradient u x‖ := by
  let ℓ : StrongDual ℝ Plane2 := EuclideanSpace.proj 0
  obtain ⟨u, hu_val', hu_grad'⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Ball2 0 1) (p := 1) isBounded_ball ℓ
  have hu_val : (W1p.value u : Plane2 → ℝ) =ᵐ[volume.restrict (ball 0 1)] ℓ := hu_val'
  have hu_grad : (W1p.gradient u : Plane2 → Plane2) =ᵐ[volume.restrict (ball 0 1)]
      fun _ ↦ (InnerProductSpace.toDual ℝ Plane2).symm ℓ := hu_grad'
  refine ⟨u, ?_, ?_⟩
  · have havg0 : (⨍ y in ball (0 : Plane2) 1, W1p.value u y) = 0 :=
      (average_congr hu_val).trans setAverage_proj0_ball_zero
    rw [havg0, show ∫ x in ball (0 : Plane2) 1, |W1p.value u x - 0| ^ 2 =
        ∫ x in ball (0 : Plane2) 1, |x 0| ^ 2 from
      integral_congr_ae (hu_val.mono fun x hx ↦ by
        change |W1p.value u x - 0| ^ 2 = |x 0| ^ 2
        rw [sub_zero, hx]
        rfl)]
    have hcont : Continuous (fun x : Plane2 ↦ |x 0| ^ 2) :=
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.abs).pow 2
    have hint : IntegrableOn (fun x : Plane2 ↦ |x 0| ^ 2) (ball 0 1) volume :=
      (hcont.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Plane2) 1)).mono_set ball_subset_closedBall
    let x₁ : Plane2 := PiLp.single 2 (0 : Fin 2) (1 / 2 : ℝ)
    have hx₁ : x₁ ∈ ball (0 : Plane2) 1 := by
      rw [mem_ball, dist_zero_right, PiLp.norm_single]
      norm_num
    have hx₁_pos : 0 < |x₁ 0| ^ 2 := by
      rw [show x₁ 0 = (1 / 2 : ℝ) by simp [x₁]]
      positivity
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 2) hint).2 <|
      (IsOpen.measure_pos volume (isOpen_ball.inter (isOpen_lt continuous_const hcont))
        ⟨x₁, hx₁, hx₁_pos⟩).trans_le (measure_mono fun _ hx ↦
          ⟨Function.mem_support.2 hx.2.ne', hx.1⟩)
  · rw [integral_congr_ae (hu_grad.mono fun _ hx ↦ (congrArg norm hx).trans norm_dual_proj0_plane2),
      setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

/-- **Negative sharpness witness: mean subtraction is necessary (`n = 2`, `p = 1`, `p⋆ = 2`).** On
`B(0, 1) ⊂ ℝ²`, the constant function `u ≡ 1` has zero weak gradient and positive `L²` norm. -/
theorem not_exists_ball_dim2_w11_l2_without_mean :
    ¬ ∃ C : ℝ, ∀ u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ 1,
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |W1p.value u x| ^ 2) ^ (1 / 2 : ℝ) ≤
        C * ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖W1p.gradient u x‖ := by
  have : IsFiniteMeasure (volume.restrict (Ball2 0 1 : Set Plane2)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  rintro ⟨C, hC⟩
  set u : W1p volume (Ball2 0 1) 1 := W1p.const 1
  have hu := hC u
  have hgrad : ∫ x in ball (0 : Plane2) 1, ‖W1p.gradient u x‖ = 0 := by
    rw [W1p.gradient_const]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero Plane2 1 (volume.restrict (Ball2 0 1 : Set Plane2))] with x hx
    change ‖(0 : Lp _ 1 _) x‖ = 0
    rw [hx, Pi.zero_apply, norm_zero]
  have hval : ∫ x in ball (0 : Plane2) 1, |W1p.value u x| ^ 2 =
      volume.real (ball (0 : Plane2) 1) := by
    have hae : ∀ᵐ x ∂volume.restrict (ball (0 : Plane2) 1), W1p.value u x = 1 := by
      rw [W1p.value_const]
      exact Lp.coeFn_const 1 (volume.restrict (Ball2 0 1 : Set Plane2)) 1
    rw [show ∫ x in ball (0 : Plane2) 1, |W1p.value u x| ^ 2 =
        ∫ _ in ball (0 : Plane2) 1, (1 : ℝ) from
      integral_congr_ae (hae.mono fun x hx ↦ by
        change |W1p.value u x| ^ 2 = 1
        rw [hx, abs_one, one_pow]),
      setIntegral_const, smul_eq_mul, mul_one]
  rw [hgrad, mul_zero, hval] at hu
  have hvol : 0 < volume.real (ball (0 : Plane2) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  linarith [Real.rpow_pos_of_pos hvol (1 / 2 : ℝ)]

/-- **Negative sharpness witness: critical exponent `q = 2` is necessary for scale invariance in
`W^{1,1}` on `ℝ²`.** For every finite exponent `1 ≤ q < ∞` with `q ≠ 2`, no radius-independent
constant `C ≥ 0` can bound `‖u - ⨍_{B(0, r)} u‖_{L^q(B(0, r))}` by `‖∇u‖_{L^1(B(0, r))}` across
all `r > 0` and `u ∈ W^{1,1}(B(0, r))`. -/
theorem not_exists_scaleInvariant_ball_dim2_w11_of_ne {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hq_top : q ≠ ∞) (hq_ne : q ≠ 2) :
    ¬ ∃ C : ℝ≥0, ∀ {r : ℝ}, 0 < r →
      ∀ u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) r, isOpen_ball⟩ 1,
        eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball (0 : EuclideanSpace ℝ (Fin 2)) r,
            W1p.value u y) q (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r)) ≤
          C * eLpNorm (W1p.gradient u) 1
            (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_real_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hq_real_ne : q.toReal ≠ 2 := fun h ↦ hq_ne <| by
    rw [← ENNReal.ofReal_toReal hq_top, h, ENNReal.ofReal_ofNat]
  let ℓ : StrongDual ℝ Plane2 := EuclideanSpace.proj 0
  have hℓ_mem : MemLp (ℓ : Plane2 → ℝ) q (volume.restrict (ball (0 : Plane2) 1)) :=
    ℓ.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      (isCompact_closedBall (0 : Plane2) 1) measurableSet_ball ball_subset_closedBall q
  set I₀ : ℝ := (eLpNorm (ℓ : Plane2 → ℝ) q (volume.restrict (ball (0 : Plane2) 1))).toReal
  have hI₀_pos : 0 < I₀ := by
    have hnot_ae0 : ¬ ((ℓ : Plane2 → ℝ) =ᵐ[volume.restrict (ball (0 : Plane2) 1)] 0) := by
      intro hae0
      let U : Set Plane2 := ball (0 : Plane2) 1 ∩ {x : Plane2 | 0 < |ℓ x|}
      have hU_open : IsOpen U :=
        isOpen_ball.inter (isOpen_lt continuous_const ℓ.continuous.abs)
      let x₁ : Plane2 := PiLp.single 2 (0 : Fin 2) (1 / 2 : ℝ)
      have hx₁ : x₁ ∈ U := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_zero_right, PiLp.norm_single]
          norm_num
        · change 0 < |x₁ 0|
          rw [show x₁ 0 = (1 / 2 : ℝ) by simp [x₁]]
          positivity
      have hU_pos : 0 < volume U := IsOpen.measure_pos volume hU_open ⟨x₁, hx₁⟩
      have hU_zero : volume U = 0 := by
        have hsub : U ⊆ {x : Plane2 | x ∈ ball (0 : Plane2) 1 ∧ (ℓ : Plane2 → ℝ) x ≠ 0} :=
          fun x hx ↦ ⟨hx.1, abs_pos.1 hx.2⟩
        refine measure_mono_null hsub ?_
        have hae0' : ∀ᵐ x ∂volume.restrict (ball (0 : Plane2) 1), ℓ x = 0 := hae0
        rw [ae_iff, Measure.restrict_apply' measurableSet_ball, Set.inter_comm] at hae0'
        exact hae0'
      exact hU_pos.ne' hU_zero
    have he0 : eLpNorm (ℓ : Plane2 → ℝ) q (volume.restrict (ball (0 : Plane2) 1)) ≠ 0 := by
      rwa [Ne, eLpNorm_eq_zero_iff hq0]
    exact ENNReal.toReal_pos he0 hℓ_mem.eLpNorm_ne_top
  set ω₂ : ℝ := volume.real (ball (0 : Plane2) 1)
  have hω₂_pos : 0 < ω₂ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Plane2) one_pos).ne' measure_ball_lt_top.ne
  rintro ⟨C, hC⟩
  have hr_bound : ∀ {r : ℝ}, 0 < r → r ^ (2 / q.toReal - 1) ≤ (C : ℝ) * ω₂ / I₀ := by
    intro r hr
    obtain ⟨u, hu_val', hu_grad'⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
      (mu := volume) (Omega := Ball2 0 r) (p := 1) isBounded_ball ℓ
    have hu_val : (W1p.value u : Plane2 → ℝ) =ᵐ[volume.restrict (ball 0 r)] ℓ := hu_val'
    have hu_grad : (W1p.gradient u : Plane2 → Plane2) =ᵐ[volume.restrict (ball 0 r)]
        fun _ ↦ (InnerProductSpace.toDual ℝ Plane2).symm ℓ := hu_grad'
    have havg0 : (⨍ y in ball (0 : Plane2) r, W1p.value u y) = 0 :=
      (average_congr hu_val).trans setAverage_proj0_ball_zero
    have hlhs : eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball (0 : Plane2) r, W1p.value u y) q
          (volume.restrict (ball (0 : Plane2) r)) =
        ENNReal.ofReal (r ^ (1 + 2 / q.toReal) * I₀) := by
      rw [havg0, show eLpNorm (fun x ↦ W1p.value u x - 0) q
            (volume.restrict (ball (0 : Plane2) r)) =
          eLpNorm (ℓ : Plane2 → ℝ) q (volume.restrict (ball (0 : Plane2) r)) from
        eLpNorm_congr_ae (hu_val.mono fun x hx ↦ by simp [hx]),
        eLpNorm_ball_homothety hr (0 : Plane2) ℓ.continuous.aestronglyMeasurable,
        finrank_euclideanSpace_fin]
      have hlin : (fun z : Plane2 ↦ (ℓ : Plane2 → ℝ) ((0 : Plane2) + r • z)) =
          r • (ℓ : Plane2 → ℝ) := by
        ext z
        simp [map_smul]
      rw [hlin, eLpNorm_const_smul, Real.eNorm_eq_ofReal hr.le,
        ← ENNReal.ofReal_toReal hℓ_mem.eLpNorm_ne_top]
      change ENNReal.ofReal (r ^ ((2 : ℕ) / q.toReal)) * (ENNReal.ofReal r * ENNReal.ofReal I₀) = _
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _) hr.le)]
      congr 2
      push_cast
      rw [Real.rpow_add hr, Real.rpow_one, mul_comm (r : ℝ)]
    have hrhs : eLpNorm (W1p.gradient u) 1 (volume.restrict (ball (0 : Plane2) r)) =
        ENNReal.ofReal (r ^ 2 * ω₂) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (μ := volume.restrict (ball (0 : Plane2) r))
          (Lp.aestronglyMeasurable (W1p.gradient u)),
        show ∫⁻ x in ball (0 : Plane2) r, ‖W1p.gradient u x‖ₑ =
            ∫⁻ _ in ball (0 : Plane2) r, (1 : ℝ≥0∞) from
          lintegral_congr_ae (hu_grad.mono fun x hx ↦ by
            dsimp only
            rw [hx, ← ofReal_norm, norm_dual_proj0_plane2, ENNReal.ofReal_one]),
        setLIntegral_const, one_mul, Measure.addHaar_ball_of_pos volume (0 : Plane2) hr,
        finrank_euclideanSpace_fin,
        ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Plane2)) (r := 1)).ne,
        ← measureReal_def, ← ENNReal.ofReal_mul (by positivity)]
    have hineq := hC hr u
    rw [hlhs, hrhs, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at hineq
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hineq
    have hexp_eq : r ^ (1 + 2 / q.toReal) = r ^ 2 * r ^ (2 / q.toReal - 1) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    rw [hexp_eq, mul_assoc] at hreal
    have hcancel : r ^ (2 / q.toReal - 1) * I₀ ≤ (C : ℝ) * ω₂ := by
      have hr2_pos : 0 < r ^ 2 := pow_pos hr 2
      nlinarith
    exact (le_div_iff₀ hI₀_pos).2 hcancel
  set δ : ℝ := 2 / q.toReal - 1
  set M : ℝ := (C : ℝ) * ω₂ / I₀
  have hM_nn : 0 ≤ M := by positivity
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have h2 : 2 / q.toReal = 1 := sub_eq_zero.1 h0
    exact hq_real_ne ((div_eq_one_iff_eq hq_real_pos.ne').1 h2).symm
  rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
  · have hneg_pos : 0 < -δ := neg_pos.2 hδ_neg
    let R : ℝ := (M + 1) ^ ((-δ)⁻¹)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (by linarith) _
    have hr_pos : 0 < R⁻¹ := inv_pos.2 hR_pos
    have hval : (R⁻¹) ^ δ = M + 1 := by
      rw [Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le]
      dsimp only [R]
      rw [← Real.rpow_mul (by linarith : 0 ≤ M + 1), inv_mul_cancel₀ hneg_pos.ne', Real.rpow_one]
    linarith [hr_bound hr_pos, hval]
  · let r : ℝ := (M + 1) ^ (δ⁻¹)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by linarith) _
    have hval : r ^ δ = M + 1 := by
      dsimp only [r]
      rw [← Real.rpow_mul (by linarith : 0 ≤ M + 1), inv_mul_cancel₀ hδ_pos.ne', Real.rpow_one]
    linarith [hr_bound hr_pos, hval]

end Dim2Sharpness

end Sobolev

end
