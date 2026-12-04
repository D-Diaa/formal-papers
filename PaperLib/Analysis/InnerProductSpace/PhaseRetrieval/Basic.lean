module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Basic Phase Retrieval Infrastructure in Hilbert Spaces

Reusable foundations for phase retrieval and stable phase retrieval in real or complex inner
product spaces (`[RCLike 𝕜]`).

## Main declarations

- **Phase quotient distance (`PaperLib.InnerProductSpace`)**: `phaseDist`, `phaseDist_def`,
  `phaseDist_nonneg`, `exists_phaseDist_eq`, `phaseDist_le_norm_sub`,
  `phaseDist_le_norm_sub_self`, `phaseDist_sq_eq`, `phaseDist_comm`, `phaseDist_self`,
  `phaseDist_zero_left`, `phaseDist_zero_right`, `phaseDist_eq_zero_iff`,
  `phaseDist_smul_left`, `phaseDist_smul_right`, `phaseDist_nonneg_ofReal_smul`,
  `phaseDist_nonneg_smul`, `phaseDist_triangle`, `phaseDist_orthogonal`, `phaseDist_le_add_norm`,
  `abs_norm_sub_norm_le_phaseDist`, `phaseDist_linearIsometry`.
- **Frame measurement map (`PaperLib.InnerProductSpace`)**: `IsBesselFamily.phaseMeasurement`,
  `IsBesselFamily.phaseMeasurement_apply`, `IsBesselFamily.phaseMeasurement_eq_of_isBesselFamily`,
  `IsBesselFamily.norm_phaseMeasurement_sq`, `IsBesselFamily.summable_sq_sub_norm_inner`,
  `IsBesselFamily.norm_sub_phaseMeasurement_sq`, `IsBesselFamily.norm_sub_phaseMeasurement_le`,
  `IsBesselFamily.norm_sub_phaseMeasurement_le_phaseDist`,
  `IsBesselFamily.phaseMeasurement_smul_unit`, `IsBesselFamily.phaseMeasurement_nonneg_ofReal_smul`,
  `IsBesselFamily.phaseMeasurement_nonneg_smul`, `IsBesselFamily.phaseMeasurement_zero`.
- **Phase retrieval predicates (`PaperLib.InnerProductSpace`)**: `DoesPhaseRetrieval`,
  `doesPhaseRetrieval_def`, `doesPhaseRetrieval_iff`,
  `IsBesselFamily.doesPhaseRetrieval_iff_phaseMeasurement`, `DoesStablePhaseRetrievalOn`,
  `doesStablePhaseRetrievalOn_def`, `doesStablePhaseRetrievalOn_iff`,
  `IsBesselFamily.doesStablePhaseRetrievalOn_iff`, `DoesStablePhaseRetrievalOn.doesPhaseRetrieval`.
- **Separable Hilbert bases (`PaperLib.InnerProductSpace`)**: `exists_hilbertBasis_nat`.
- **Finite-dimensional witnesses (`PaperLib.InnerProductSpace`)**: `fourVectorParsevalFrame`,
  `isParsevalFrame_fourVectorParsevalFrame`, `doesStablePhaseRetrievalOn_fourVectorParsevalFrame`,
  `doesPhaseRetrieval_fourVectorParsevalFrame`, `Orthonormal.not_doesPhaseRetrieval`,
  `not_doesPhaseRetrieval_basisFun_finTwo`.

## References

* R. Balan, P. Casazza, and D. Edidin, *On signal reconstruction without phase*, Appl. Comput.
  Harmon. Anal. 20 (2006), 345–356, `doi:10.1016/j.acha.2005.07.001`.
* A. S. Bandeira, J. Cahill, D. G. Mixon, and A. A. Nelson, *Saving phase: Injectivity and
  stability for phase retrieval*, Appl. Comput. Harmon. Anal. 37 (2014), 106–125,
  `doi:10.1016/j.acha.2013.10.002`.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003,
  `doi:10.1007/978-0-8176-8224-8`.
-/

open Filter Set Topology TopologicalSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

public noncomputable section

/-! ### Phase quotient distance -/

section PhaseDist

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Phase quotient distance `⨅ ‖α‖ = 1, ‖f - α • g‖` between two vectors `f, g : H` modulo
unit-modulus scalars in `𝕜`. -/
def phaseDist (f g : H) : ℝ :=
  ⨅ α : Metric.sphere (0 : 𝕜) 1, ‖f - (α : 𝕜) • g‖

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.phaseDist`. -/
theorem phaseDist_def (f g : H) :
    phaseDist 𝕜 f g = ⨅ α : Metric.sphere (0 : 𝕜) 1, ‖f - (α : 𝕜) • g‖ := by rfl

private lemma bddBelow_range_phaseDist (f g : H) :
    BddBelow (Set.range fun α : Metric.sphere (0 : 𝕜) 1 ↦ ‖f - (α : 𝕜) • g‖) :=
  ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩

/-- Nonnegativity of the phase quotient distance `phaseDist 𝕜 f g`. -/
theorem phaseDist_nonneg {f g : H} : 0 ≤ phaseDist 𝕜 f g :=
  Real.iInf_nonneg fun _ ↦ norm_nonneg _

variable (𝕜) in
/-- Compactness of the unit sphere in `𝕜` guarantees attainment of `phaseDist 𝕜 f g`. -/
theorem exists_phaseDist_eq (f g : H) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ phaseDist 𝕜 f g = ‖f - α • g‖ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hcomp : IsCompact (Metric.sphere (0 : 𝕜) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : 𝕜) 1).Nonempty := ⟨1, by simp⟩
  have hcont : ContinuousOn (fun α : 𝕜 ↦ ‖f - α • g‖) (Metric.sphere (0 : 𝕜) 1) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).norm.continuousOn
  obtain ⟨α, hαmem, hαmin⟩ := hcomp.exists_isMinOn hne hcont
  have : Nonempty (Metric.sphere (0 : 𝕜) 1) := ⟨⟨1, by simp⟩⟩
  refine ⟨α, by simpa using hαmem, le_antisymm ?_ ?_⟩
  · exact ciInf_le (bddBelow_range_phaseDist f g) ⟨α, hαmem⟩
  · exact le_ciInf fun β ↦ hαmin β.2

/-- Upper bound `phaseDist 𝕜 f g ≤ ‖f - α • g‖` for every unit scalar `α : 𝕜`. -/
theorem phaseDist_le_norm_sub {f g : H} {α : 𝕜} (hα : ‖α‖ = 1) :
    phaseDist 𝕜 f g ≤ ‖f - α • g‖ :=
  ciInf_le (bddBelow_range_phaseDist f g) ⟨α, by simpa using hα⟩

/-- Upper bound `phaseDist 𝕜 f g ≤ ‖f - g‖`. -/
theorem phaseDist_le_norm_sub_self (f g : H) : phaseDist 𝕜 f g ≤ ‖f - g‖ := by
  simpa using phaseDist_le_norm_sub (𝕜 := 𝕜) (f := f) (g := g) norm_one

/-- Exact squared phase distance formula `phaseDist 𝕜 f g ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 - 2 * ‖⟪f, g⟫_𝕜‖`
valid uniformly for `[RCLike 𝕜]`. -/
theorem phaseDist_sq_eq (f g : H) :
    phaseDist 𝕜 f g ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 - 2 * ‖⟪f, g⟫_𝕜‖ := by
  have hsq_eq : ∀ α : 𝕜, ‖α‖ = 1 →
      ‖f - α • g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 - 2 * RCLike.re (α * ⟪f, g⟫_𝕜) := fun α hα ↦ by
    rw [norm_sub_sq (𝕜 := 𝕜), norm_smul, hα, one_mul, inner_smul_right]
    ring
  refine le_antisymm ?_ ?_
  · obtain ⟨α, hα, hre⟩ : ∃ α : 𝕜, ‖α‖ = 1 ∧ RCLike.re (α * ⟪f, g⟫_𝕜) = ‖⟪f, g⟫_𝕜‖ := by
      by_cases hfg : ⟪f, g⟫_𝕜 = 0
      · exact ⟨1, norm_one, by simp [hfg]⟩
      · set z := ⟪f, g⟫_𝕜
        have hz : 0 < ‖z‖ := norm_pos_iff.mpr hfg
        refine ⟨conj z / (‖z‖ : 𝕜), ?_, ?_⟩
        · rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hz, div_self hz.ne']
        · rw [div_mul_eq_mul_div, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_div,
            RCLike.ofReal_re, sq, mul_div_cancel_right₀ _ hz.ne']
    have hle : phaseDist 𝕜 f g ≤ ‖f - α • g‖ := phaseDist_le_norm_sub hα
    calc phaseDist 𝕜 f g ^ 2 ≤ ‖f - α • g‖ ^ 2 :=
          pow_le_pow_left₀ phaseDist_nonneg hle 2
      _ = ‖f‖ ^ 2 + ‖g‖ ^ 2 - 2 * ‖⟪f, g⟫_𝕜‖ := by rw [hsq_eq α hα, hre]
  · obtain ⟨α, hα, hdist⟩ := exists_phaseDist_eq 𝕜 f g
    have hre : RCLike.re (α * ⟪f, g⟫_𝕜) ≤ ‖⟪f, g⟫_𝕜‖ := by
      calc RCLike.re (α * ⟪f, g⟫_𝕜) ≤ ‖α * ⟪f, g⟫_𝕜‖ := RCLike.re_le_norm _
        _ = ‖⟪f, g⟫_𝕜‖ := by rw [norm_mul, hα, one_mul]
    rw [hdist, hsq_eq α hα]
    linarith

/-- Symmetry of the phase quotient distance. -/
theorem phaseDist_comm (f g : H) : phaseDist 𝕜 f g = phaseDist 𝕜 g f := by
  refine (sq_eq_sq₀ phaseDist_nonneg phaseDist_nonneg).mp ?_
  rw [phaseDist_sq_eq, phaseDist_sq_eq, norm_inner_symm]
  ring

@[simp] theorem phaseDist_self (f : H) : phaseDist 𝕜 f f = 0 :=
  le_antisymm (by simpa using phaseDist_le_norm_sub_self (𝕜 := 𝕜) f f) phaseDist_nonneg

@[simp] theorem phaseDist_zero_left (g : H) : phaseDist 𝕜 0 g = ‖g‖ := by
  refine (sq_eq_sq₀ phaseDist_nonneg (norm_nonneg g)).mp ?_
  simp [phaseDist_sq_eq]

@[simp] theorem phaseDist_zero_right (f : H) : phaseDist 𝕜 f 0 = ‖f‖ := by
  rw [phaseDist_comm, phaseDist_zero_left]

/-- `phaseDist 𝕜 f g = 0` iff `f` and `g` differ by a unit-modulus scalar in `𝕜`. -/
theorem phaseDist_eq_zero_iff {f g : H} :
    phaseDist 𝕜 f g = 0 ↔ ∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g := by
  refine ⟨fun h ↦ ?_, fun ⟨α, hα, hfg⟩ ↦ ?_⟩
  · obtain ⟨α, hα, hdist⟩ := exists_phaseDist_eq 𝕜 f g
    exact ⟨α, hα, sub_eq_zero.mp (norm_eq_zero.mp (hdist.symm.trans h))⟩
  · exact le_antisymm (by simpa [hfg] using phaseDist_le_norm_sub (f := f) (g := g) hα)
      phaseDist_nonneg

@[simp] theorem phaseDist_smul_left {α : 𝕜} (hα : ‖α‖ = 1) (f g : H) :
    phaseDist 𝕜 (α • f) g = phaseDist 𝕜 f g := by
  refine (sq_eq_sq₀ phaseDist_nonneg phaseDist_nonneg).mp ?_
  simp [phaseDist_sq_eq, norm_smul, inner_smul_left, hα]

@[simp] theorem phaseDist_smul_right {α : 𝕜} (hα : ‖α‖ = 1) (f g : H) :
    phaseDist 𝕜 f (α • g) = phaseDist 𝕜 f g := by
  rw [phaseDist_comm, phaseDist_smul_left hα, phaseDist_comm]

/-- Positive homogeneity of `phaseDist` under `((t : 𝕜) • ·)` for `0 ≤ t`. -/
theorem phaseDist_nonneg_ofReal_smul {t : ℝ} (ht : 0 ≤ t) (f g : H) :
    phaseDist 𝕜 ((t : 𝕜) • f) ((t : 𝕜) • g) = t * phaseDist 𝕜 f g := by
  refine (sq_eq_sq₀ phaseDist_nonneg (mul_nonneg ht phaseDist_nonneg)).mp ?_
  rw [phaseDist_sq_eq, mul_pow, phaseDist_sq_eq, norm_smul, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg ht, inner_smul_real_left, inner_smul_real_right, norm_smul, norm_smul,
    Real.norm_of_nonneg ht]
  ring

/-- Positive homogeneity of `phaseDist` under nonnegative real scalar multiplication. -/
theorem phaseDist_nonneg_smul [Module ℝ H] [IsScalarTower ℝ 𝕜 H] {t : ℝ} (ht : 0 ≤ t)
    (f g : H) : phaseDist 𝕜 (t • f) (t • g) = t * phaseDist 𝕜 f g := by
  rw [← algebraMap_smul 𝕜 t f, ← algebraMap_smul 𝕜 t g, RCLike.algebraMap_eq_ofReal]
  exact phaseDist_nonneg_ofReal_smul (𝕜 := 𝕜) ht f g

/-- Triangle inequality for the phase quotient distance. -/
theorem phaseDist_triangle (f g h : H) :
    phaseDist 𝕜 f h ≤ phaseDist 𝕜 f g + phaseDist 𝕜 g h := by
  obtain ⟨α, hα, hfg⟩ := exists_phaseDist_eq 𝕜 f g
  obtain ⟨β, hβ, hgh⟩ := exists_phaseDist_eq 𝕜 g h
  have hαβ : ‖α * β‖ = 1 := by rw [norm_mul, hα, hβ, mul_one]
  calc phaseDist 𝕜 f h ≤ ‖f - (α * β) • h‖ := phaseDist_le_norm_sub hαβ
    _ = ‖(f - α • g) + α • (g - β • h)‖ := by rw [smul_sub, mul_smul]; abel_nf
    _ ≤ ‖f - α • g‖ + ‖α • (g - β • h)‖ := norm_add_le _ _
    _ = phaseDist 𝕜 f g + phaseDist 𝕜 g h := by rw [norm_smul, hα, one_mul, hfg, hgh]

/-- Pythagorean formula for the phase distance between orthogonal vectors. -/
theorem phaseDist_orthogonal {f g : H} (hfg : ⟪f, g⟫_𝕜 = 0) :
    phaseDist 𝕜 f g ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  rw [phaseDist_sq_eq, hfg, norm_zero, mul_zero, sub_zero]

/-- Norm-sum upper bound `phaseDist 𝕜 f g ≤ ‖f‖ + ‖g‖`. -/
theorem phaseDist_le_add_norm (f g : H) : phaseDist 𝕜 f g ≤ ‖f‖ + ‖g‖ :=
  (phaseDist_le_norm_sub_self (𝕜 := 𝕜) f g).trans (norm_sub_le f g)

/-- Reverse triangle inequality `|‖f‖ - ‖g‖| ≤ phaseDist 𝕜 f g`. -/
theorem abs_norm_sub_norm_le_phaseDist (f g : H) : |‖f‖ - ‖g‖| ≤ phaseDist 𝕜 f g := by
  obtain ⟨α, hα, hdist⟩ := exists_phaseDist_eq 𝕜 f g
  rw [hdist]
  simpa [norm_smul, hα] using abs_norm_sub_norm_le f (α • g)

/-- Invariance of `phaseDist` under any `𝕜`-linear isometry `L : H →ₗᵢ[𝕜] H'`. -/
theorem phaseDist_linearIsometry {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    (L : H →ₗᵢ[𝕜] H') (f g : H) : phaseDist 𝕜 (L f) (L g) = phaseDist 𝕜 f g := by
  simp only [phaseDist_def, ← map_smul, ← map_sub, L.norm_map]

/-- Invariance of `phaseDist` under any `𝕜`-linear isometric equivalence `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem phaseDist_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (e : H ≃ₗᵢ[𝕜] H') (f g : H) :
    phaseDist 𝕜 (e f) (e g) = phaseDist 𝕜 f g :=
  phaseDist_linearIsometry e.toLinearIsometry f g

end PhaseDist

/-! ### Frame intensity / phase measurement operator -/

section PhaseMeasurement

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Nonlinear frame intensity operator `f ↦ (‖⟪v i, f⟫_𝕜‖)_i` mapping `H` into `ℓ²(ι, ℝ)` for a
`B`-Bessel family `v`. -/
def IsBesselFamily.phaseMeasurement {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (f : H) :
    lp (fun _ : ι ↦ ℝ) 2 :=
  ⟨fun i ↦ ‖⟪v i, f⟫_𝕜‖, (hv.memℓp f).norm⟩

@[simp] theorem IsBesselFamily.phaseMeasurement_apply {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (f : H) (i : ι) : IsBesselFamily.phaseMeasurement hv f i =
      ‖⟪v i, f⟫_𝕜‖ := by
  rfl

/-- Independence of `IsBesselFamily.phaseMeasurement hv` from the choice of Bessel bound `B`. -/
theorem IsBesselFamily.phaseMeasurement_eq_of_isBesselFamily {v : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v B₁) (hv₂ : IsBesselFamily 𝕜 v B₂) (f : H) :
    IsBesselFamily.phaseMeasurement hv₁ f = IsBesselFamily.phaseMeasurement hv₂ f := by
  ext i; simp

/-- Squared `ℓ²` norm of `IsBesselFamily.phaseMeasurement hv f`. -/
theorem IsBesselFamily.norm_phaseMeasurement_sq {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    (f : H) : ‖IsBesselFamily.phaseMeasurement hv f‖ ^ 2 = ∑' i, ‖⟪v i, f⟫_𝕜‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p :=
    2) (by rw [h2]; positivity) (IsBesselFamily.phaseMeasurement hv f)
  rw [h2] at h
  simpa [Real.rpow_two, abs_of_nonneg (norm_nonneg _)] using h

/-- Summability of squared intensity differences `(‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2`. -/
theorem IsBesselFamily.summable_sq_sub_norm_inner {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (f g : H) :
    Summable fun i ↦ (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2 := by
  have hle : ∀ i : ι, (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2 ≤ ‖⟪v i, f - g⟫_𝕜‖ ^ 2 := fun i ↦ by
    have htri : |‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖| ≤ ‖⟪v i, f - g⟫_𝕜‖ := by
      rw [inner_sub_right]
      exact abs_norm_sub_norm_le _ _
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htri 2
  exact (hv.summable (f - g)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle

/-- Squared `ℓ²` distance between intensity measurements equals the series of squared
differences. -/
theorem IsBesselFamily.norm_sub_phaseMeasurement_sq {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (f g : H) :
    ‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ ^ 2 =
      ∑' i, (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
    (IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g)
  rw [h2] at h
  simpa [Real.rpow_two] using h

/-- Lipschitz bound
`‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ ≤ √B * ‖f - g‖`. -/
theorem IsBesselFamily.norm_sub_phaseMeasurement_le {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (f g : H) :
    ‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ ≤
      √B * ‖f - g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg _))).mp ?_
  rw [IsBesselFamily.norm_sub_phaseMeasurement_sq hv, mul_pow, Real.sq_sqrt hv.nonneg]
  have htsum : (∑' i, (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2) ≤ ∑' i, ‖⟪v i, f - g⟫_𝕜‖ ^ 2 :=
    (IsBesselFamily.summable_sq_sub_norm_inner hv f g).tsum_le_tsum (fun i ↦ by
      have htri : |‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖| ≤ ‖⟪v i, f - g⟫_𝕜‖ := by
        rw [inner_sub_right]
        exact abs_norm_sub_norm_le _ _
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htri 2) (hv.summable (f - g))
  exact htsum.trans (hv.tsum_le (f - g))

@[simp] theorem IsBesselFamily.phaseMeasurement_smul_unit {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {α : 𝕜} (hα : ‖α‖ = 1) (f : H) :
    IsBesselFamily.phaseMeasurement hv (α • f) = IsBesselFamily.phaseMeasurement hv f := by
  ext i
  simp [inner_smul_right, norm_mul, hα]

/-- Phase-quotient Lipschitz bound
`‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ ≤
  √B * phaseDist 𝕜 f g`. -/
theorem IsBesselFamily.norm_sub_phaseMeasurement_le_phaseDist {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (f g : H) :
    ‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ ≤
      √B * phaseDist 𝕜 f g := by
  obtain ⟨α, hα, hdist⟩ := exists_phaseDist_eq 𝕜 f g
  rw [hdist, ← IsBesselFamily.phaseMeasurement_smul_unit hv hα g]
  exact IsBesselFamily.norm_sub_phaseMeasurement_le hv f (α • g)

/-- Positive homogeneity of `IsBesselFamily.phaseMeasurement hv` under `((t : 𝕜) • ·)` for
`0 ≤ t`. -/
theorem IsBesselFamily.phaseMeasurement_nonneg_ofReal_smul {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    IsBesselFamily.phaseMeasurement hv ((t : 𝕜) • f) =
      t • IsBesselFamily.phaseMeasurement hv f := by
  ext i
  simp [inner_smul_real_right, RCLike.real_smul_eq_coe_mul, abs_of_nonneg ht]

/-- Positive homogeneity of `IsBesselFamily.phaseMeasurement hv` under nonnegative real scalar
multiplication. -/
theorem IsBesselFamily.phaseMeasurement_nonneg_smul [Module ℝ H] [IsScalarTower ℝ 𝕜 H]
    {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    IsBesselFamily.phaseMeasurement hv (t • f) = t • IsBesselFamily.phaseMeasurement hv f := by
  rw [← algebraMap_smul 𝕜 t f, RCLike.algebraMap_eq_ofReal]
  exact IsBesselFamily.phaseMeasurement_nonneg_ofReal_smul hv ht f

@[simp] theorem IsBesselFamily.phaseMeasurement_zero {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) : IsBesselFamily.phaseMeasurement hv 0 = 0 := by
  ext i
  simp

end PhaseMeasurement

/-! ### Phase retrieval and stable phase retrieval predicates -/

section PhaseRetrievalPredicates

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A family `v : ι → H` does **phase retrieval** over `𝕜` if equality of measurement magnitudes
`‖⟪v i, f⟫_𝕜‖ = ‖⟪v i, g⟫_𝕜‖` for all `i` implies `f = α • g` for some unit-modulus scalar
`α : 𝕜`. -/
def DoesPhaseRetrieval (v : ι → H) : Prop :=
  ∀ f g : H, (∀ i, ‖⟪v i, f⟫_𝕜‖ = ‖⟪v i, g⟫_𝕜‖) → ∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.DoesPhaseRetrieval`. -/
theorem doesPhaseRetrieval_def (v : ι → H) :
    DoesPhaseRetrieval 𝕜 v =
      (∀ f g : H, (∀ i, ‖⟪v i, f⟫_𝕜‖ = ‖⟪v i, g⟫_𝕜‖) → ∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g) := by
  rfl

/-- Characterization of `PaperLib.InnerProductSpace.DoesPhaseRetrieval`. -/
@[grind =] theorem doesPhaseRetrieval_iff {v : ι → H} :
    DoesPhaseRetrieval 𝕜 v ↔
      ∀ f g : H, (∀ i, ‖⟪v i, f⟫_𝕜‖ = ‖⟪v i, g⟫_𝕜‖) → ∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g := by
  rfl

/-- Equivalent formulation of `DoesPhaseRetrieval` using `phaseDist 𝕜 f g = 0`. -/
theorem doesPhaseRetrieval_iff_phaseDist {v : ι → H} :
    DoesPhaseRetrieval 𝕜 v ↔
      ∀ f g : H, (∀ i, ‖⟪v i, f⟫_𝕜‖ = ‖⟪v i, g⟫_𝕜‖) → phaseDist 𝕜 f g = 0 := by
  simp only [doesPhaseRetrieval_iff, phaseDist_eq_zero_iff]

/-- For a Bessel family, `DoesPhaseRetrieval` is equivalent to injectivity of
`IsBesselFamily.phaseMeasurement hv` modulo unit-modulus scalars. -/
theorem IsBesselFamily.doesPhaseRetrieval_iff_phaseMeasurement {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    DoesPhaseRetrieval 𝕜 v ↔
      ∀ f g : H, IsBesselFamily.phaseMeasurement hv f = IsBesselFamily.phaseMeasurement hv g →
        ∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g := by
  simp only [doesPhaseRetrieval_iff, lp.ext_iff, funext_iff,
    IsBesselFamily.phaseMeasurement_apply hv]

/-- A vector orthogonal to every vector of a phase-retrieving family is zero. -/
theorem DoesPhaseRetrieval.eq_zero_of_forall_inner_eq_zero {v : ι → H}
    (hpr : DoesPhaseRetrieval 𝕜 v) {f : H} (hf : ∀ i, ⟪v i, f⟫_𝕜 = 0) : f = 0 := by
  obtain ⟨α, _, hα⟩ := hpr f 0 (fun i ↦ by simp [hf i])
  simpa using hα

/-- Equivalence of `DoesPhaseRetrieval` under index reparametrization `σ : ι' ≃ ι`. -/
theorem doesPhaseRetrieval_comp_equiv_iff {ι' : Type*} {v : ι → H} (σ : ι' ≃ ι) :
    DoesPhaseRetrieval 𝕜 (v ∘ σ) ↔ DoesPhaseRetrieval 𝕜 v := by
  simp only [doesPhaseRetrieval_iff, Function.comp_apply]
  exact forall₂_congr fun f g ↦ ⟨fun h hi ↦ h fun i' ↦ hi (σ i'),
    fun h hi ↦ h fun i ↦ by simpa using hi (σ.symm i)⟩

/-- Invariance of `DoesPhaseRetrieval` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem doesPhaseRetrieval_map_linearIsometryEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} (e : H ≃ₗᵢ[𝕜] H') :
    DoesPhaseRetrieval 𝕜 (fun i ↦ e (v i)) ↔ DoesPhaseRetrieval 𝕜 v := by
  simp only [doesPhaseRetrieval_iff]
  refine ⟨fun h f g hfg ↦ ?_, fun h f' g' hfg ↦ ?_⟩
  · obtain ⟨α, hα, heq⟩ := h (e f) (e g) fun i ↦ by simpa [e.inner_map_map] using hfg i
    exact ⟨α, hα, e.injective (by simpa [map_smul] using heq)⟩
  · obtain ⟨α, hα, heq⟩ := h (e.symm f') (e.symm g') fun i ↦ by
      have h1 : ⟪e (v i), f'⟫_𝕜 = ⟪v i, e.symm f'⟫_𝕜 := by
        simpa using e.inner_map_map (v i) (e.symm f')
      have h2 : ⟪e (v i), g'⟫_𝕜 = ⟪v i, e.symm g'⟫_𝕜 := by
        simpa using e.inner_map_map (v i) (e.symm g')
      simpa [h1, h2] using hfg i
    exact ⟨α, hα, e.symm.injective (by simpa [map_smul] using heq)⟩

variable (𝕜) in
/-- A family `v : ι → H` does **`C`-stable phase retrieval on `S : Set H`** if `0 < C` and for
all `f, g ∈ S`, `(‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2` is summable and
`phaseDist 𝕜 f g ^ 2 ≤ C ^ 2 * ∑' i, (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2`. -/
def DoesStablePhaseRetrievalOn (v : ι → H) (S : Set H) (C : ℝ) : Prop :=
  0 < C ∧ ∀ f ∈ S, ∀ g ∈ S,
    Summable (fun i ↦ (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2) ∧
      phaseDist 𝕜 f g ^ 2 ≤ C ^ 2 * ∑' i, (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.DoesStablePhaseRetrievalOn`. -/
theorem doesStablePhaseRetrievalOn_def (v : ι → H) (S : Set H) (C : ℝ) :
    DoesStablePhaseRetrievalOn 𝕜 v S C =
      (0 < C ∧ ∀ f ∈ S, ∀ g ∈ S,
        Summable (fun i ↦ (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2) ∧
          phaseDist 𝕜 f g ^ 2 ≤ C ^ 2 * ∑' i, (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2) := by
  rfl

/-- Characterization of `PaperLib.InnerProductSpace.DoesStablePhaseRetrievalOn`. -/
@[grind =] theorem doesStablePhaseRetrievalOn_iff {v : ι → H} {S : Set H} {C : ℝ} :
    DoesStablePhaseRetrievalOn 𝕜 v S C ↔
      0 < C ∧ ∀ f ∈ S, ∀ g ∈ S,
        Summable (fun i ↦ (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2) ∧
          phaseDist 𝕜 f g ^ 2 ≤ C ^ 2 * ∑' i, (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2 := by
  rfl

/-- Positivity of the stability constant `C` in `DoesStablePhaseRetrievalOn`. -/
theorem DoesStablePhaseRetrievalOn.pos {v : ι → H} {S : Set H} {C : ℝ}
    (h : DoesStablePhaseRetrievalOn 𝕜 v S C) : 0 < C := h.1

/-- Summability of squared intensity differences for vectors in `S`. -/
theorem DoesStablePhaseRetrievalOn.summable {v : ι → H} {S : Set H} {C : ℝ}
    (h : DoesStablePhaseRetrievalOn 𝕜 v S C) {f g : H} (hf : f ∈ S) (hg : g ∈ S) :
    Summable fun i ↦ (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2 := (h.2 f hf g hg).1

/-- Squared lower stability bound from `DoesStablePhaseRetrievalOn`. -/
theorem DoesStablePhaseRetrievalOn.phaseDist_sq_le {v : ι → H} {S : Set H} {C : ℝ}
    (h : DoesStablePhaseRetrievalOn 𝕜 v S C) {f g : H} (hf : f ∈ S) (hg : g ∈ S) :
    phaseDist 𝕜 f g ^ 2 ≤ C ^ 2 * ∑' i, (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2 := (h.2 f hf g hg).2

/-- Monotonicity of `DoesStablePhaseRetrievalOn` under shrinking the set `S` and increasing `C`. -/
theorem DoesStablePhaseRetrievalOn.mono {v : ι → H} {S S' : Set H} {C C' : ℝ}
    (h : DoesStablePhaseRetrievalOn 𝕜 v S C) (hS : S' ⊆ S) (hC : C ≤ C') :
    DoesStablePhaseRetrievalOn 𝕜 v S' C' := by
  refine ⟨h.1.trans_le hC, fun f hf g hg ↦ ⟨h.summable (hS hf) (hS hg), ?_⟩⟩
  refine (h.phaseDist_sq_le (hS hf) (hS hg)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun _ ↦ sq_nonneg _)
  exact pow_le_pow_left₀ h.1.le hC 2

/-- For a Bessel family, `DoesStablePhaseRetrievalOn 𝕜 v S C` is equivalent to the `ℓ²` bi-Lipschitz
lower bound `phaseDist 𝕜 f g ≤
  C * ‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖` on `S`. -/
theorem IsBesselFamily.doesStablePhaseRetrievalOn_iff {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {S : Set H} {C : ℝ} :
    DoesStablePhaseRetrievalOn 𝕜 v S C ↔
      0 < C ∧ ∀ f ∈ S, ∀ g ∈ S,
        phaseDist 𝕜 f g ≤
          C * ‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ := by
  rw [PaperLib.InnerProductSpace.doesStablePhaseRetrievalOn_iff]
  refine and_congr_right fun hC ↦ ?_
  refine forall₂_congr fun f _ ↦ forall₂_congr fun g _ ↦ ?_
  rw [← IsBesselFamily.norm_sub_phaseMeasurement_sq hv f g]
  constructor
  · intro ⟨_, hle⟩
    exact (sq_le_sq₀ phaseDist_nonneg (mul_nonneg hC.le (norm_nonneg _))).mp
      (by simpa [mul_pow] using hle)
  · intro hle
    exact ⟨IsBesselFamily.summable_sq_sub_norm_inner hv f g,
      by simpa [mul_pow] using pow_le_pow_left₀ phaseDist_nonneg hle 2⟩

/-- Global stable phase retrieval on `Set.univ` implies phase retrieval. -/
theorem DoesStablePhaseRetrievalOn.doesPhaseRetrieval {v : ι → H} {C : ℝ}
    (h : DoesStablePhaseRetrievalOn 𝕜 v Set.univ C) : DoesPhaseRetrieval 𝕜 v := by
  intro f g hfg
  have hle := h.phaseDist_sq_le (Set.mem_univ f) (Set.mem_univ g)
  have hzero : (∑' i, (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2) = 0 := by
    simp [hfg]
  rw [hzero, mul_zero] at hle
  exact phaseDist_eq_zero_iff.mp
    (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- Equivalence of `DoesStablePhaseRetrievalOn` under index reparametrization `σ : ι' ≃ ι`. -/
theorem doesStablePhaseRetrievalOn_comp_equiv_iff {ι' : Type*} {v : ι → H} {S : Set H} {C : ℝ}
    (σ : ι' ≃ ι) :
    DoesStablePhaseRetrievalOn 𝕜 (v ∘ σ) S C ↔ DoesStablePhaseRetrievalOn 𝕜 v S C := by
  simp only [doesStablePhaseRetrievalOn_iff, Function.comp_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun f _ ↦ forall₂_congr fun g _ ↦ ?_
  have hs := σ.summable_iff (f := fun i ↦ (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2)
  dsimp only [Function.comp_def] at hs ⊢
  rw [hs, σ.tsum_eq (fun i ↦ (‖⟪v i, f⟫_𝕜‖ - ‖⟪v i, g⟫_𝕜‖) ^ 2)]

/-- Invariance of `DoesStablePhaseRetrievalOn` under a surjective linear isometry
`e : H ≃ₗᵢ[𝕜] H'`. -/
theorem doesStablePhaseRetrievalOn_map_linearIsometryEquiv_iff {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] {v : ι → H} {S : Set H} {C : ℝ}
    (e : H ≃ₗᵢ[𝕜] H') :
    DoesStablePhaseRetrievalOn 𝕜 (fun i ↦ e (v i)) (e '' S) C ↔
      DoesStablePhaseRetrievalOn 𝕜 v S C := by
  simp only [doesStablePhaseRetrievalOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h f hf g hg ↦ ?_, fun h f' hf' g' hg' ↦ ?_⟩
  · simpa [e.inner_map_map, phaseDist_linearIsometryEquiv] using
      h (e f) (Set.mem_image_of_mem e hf) (e g) (Set.mem_image_of_mem e hg)
  · obtain ⟨f, hf, rfl⟩ := hf'
    obtain ⟨g, hg, rfl⟩ := hg'
    simpa [e.inner_map_map, phaseDist_linearIsometryEquiv] using h f hf g hg

end PhaseRetrievalPredicates

/-! ### Separable infinite-dimensional Hilbert basis over `[RCLike 𝕜]` -/

section SeparableHilbertBasis

private lemma countable_of_orthonormal {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [SeparableSpace H] {v : ι → H} (hv : Orthonormal 𝕜 v) :
    Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hpick (i : ι) : ∃ d : D, dist (v i) (d : H) < 1 / 2 := by
    obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty (Metric.ball (v i) (1 / 2))
      Metric.isOpen_ball ⟨v i, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨d, hdD⟩, by simpa [Metric.mem_ball, dist_comm] using hdB⟩
  choose f hf using hpick
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hdist : dist (v i) (v j) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := 𝕜),
        hv.1 i, hv.1 j, hv.2 hne, map_zero]
      norm_num
    have hlt : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j) ≤ dist (v i) (f i : H) + dist (f i : H) (v j) := dist_triangle _ _ _
        _ = dist (v i) (f i : H) + dist (v j) (f j : H) := by rw [hij, dist_comm (f j : H)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
        _ = 1 := by norm_num
    have hgt : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have : Countable D := hD_count.to_subtype
  exact hinj.countable

private lemma infinite_of_hilbertBasis {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (hinf : ¬ FiniteDimensional 𝕜 H) (b : HilbertBasis ι 𝕜 H) :
    Infinite ι := by
  by_contra hnotinf
  have : Finite ι := not_infinite_iff_finite.mp hnotinf
  let φ : H →ₗ[𝕜] (ι → 𝕜) :=
    (lpSubmodule 𝕜 (fun _ : ι ↦ 𝕜) 2).subtype.comp b.repr.toLinearEquiv.toLinearMap
  exact hinf (Module.Finite.of_injective φ fun _ _ hxy ↦ b.repr.injective (lp.ext hxy))

/-- Every separable infinite-dimensional Hilbert space over `𝕜` (`[RCLike 𝕜]`) admits an
`ℕ`-indexed orthonormal basis (`HilbertBasis ℕ 𝕜 H`). -/
theorem exists_hilbertBasis_nat (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) : Nonempty (HilbertBasis ℕ 𝕜 H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
  have : Countable w := countable_of_orthonormal b.orthonormal
  have : Infinite w := infinite_of_hilbertBasis hinf b
  let : Encodable w := Encodable.ofCountable w
  let : Denumerable w := Denumerable.ofEncodableOfInfinite w
  let e : w ≃ ℕ := Denumerable.eqv w
  refine ⟨HilbertBasis.mk (b.orthonormal.comp _ e.symm.injective) ?_⟩
  rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  exact b.dense_span.ge

end SeparableHilbertBasis

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Four-vector redundant Parseval frame
`{e₀ / √2, e₁ / √2, (e₀ + e₁) / 2, (e₀ - e₁) / 2}` in `EuclideanSpace ℝ (Fin 2)`. -/
def fourVectorParsevalFrame : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / √2, 0]
  | 1 => WithLp.toLp 2 ![0, 1 / √2]
  | 2 => WithLp.toLp 2 ![1 / 2, 1 / 2]
  | 3 => WithLp.toLp 2 ![1 / 2, -1 / 2]

private lemma inner_fourVectorParsevalFrame_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪fourVectorParsevalFrame 0, x⟫_ℝ = x 0 / √2 := by
  simp [fourVectorParsevalFrame, PiLp.inner_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

private lemma inner_fourVectorParsevalFrame_one (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪fourVectorParsevalFrame 1, x⟫_ℝ = x 1 / √2 := by
  simp [fourVectorParsevalFrame, PiLp.inner_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

private lemma inner_fourVectorParsevalFrame_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪fourVectorParsevalFrame 2, x⟫_ℝ = (x 0 + x 1) / 2 := by
  simp [fourVectorParsevalFrame, PiLp.inner_apply, Fin.sum_univ_two]; ring

private lemma inner_fourVectorParsevalFrame_three (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪fourVectorParsevalFrame 3, x⟫_ℝ = (x 0 - x 1) / 2 := by
  simp [fourVectorParsevalFrame, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- `fourVectorParsevalFrame` is a Parseval frame (`(1, 1)`-Hilbert frame) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isParsevalFrame_fourVectorParsevalFrame : IsParsevalFrame ℝ fourVectorParsevalFrame := by
  refine isParsevalFrame_iff.mpr
    (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩)
  have hsum : (∑' i : Fin 4, ‖⟪fourVectorParsevalFrame i, x⟫_ℝ‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_four, inner_fourVectorParsevalFrame_zero,
      inner_fourVectorParsevalFrame_one, inner_fourVectorParsevalFrame_two,
      inner_fourVectorParsevalFrame_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    ring
  exact ⟨by simpa using hsum.ge, by simpa using hsum.le⟩

private lemma sq_sub_sq_sq_le (x y : ℝ) :
    (x ^ 2 - y ^ 2) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) * (|x| - |y|) ^ 2 := by
  have hfac : (x ^ 2 - y ^ 2) ^ 2 = (|x| - |y|) ^ 2 * (|x| + |y|) ^ 2 := by
    calc (x ^ 2 - y ^ 2) ^ 2 = (|x| ^ 2 - |y| ^ 2) ^ 2 := by simp [sq_abs]
      _ = ((|x| - |y|) * (|x| + |y|)) ^ 2 := by ring
      _ = (|x| - |y|) ^ 2 * (|x| + |y|) ^ 2 := mul_pow _ _ 2
  have hsum_sq : (|x| + |y|) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  rw [hfac]
  exact (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)).trans_eq (by ring)

private lemma fourVector_frobenius_bound (a b c d : ℝ) :
    (a ^ 2 - c ^ 2) ^ 2 + (b ^ 2 - d ^ 2) ^ 2 + 2 * (a * b - c * d) ^ 2 ≤
      4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) *
        (((|a| - |c|) ^ 2 + (|b| - |d|) ^ 2) / 2 +
          ((|a + b| - |c + d|) ^ 2 + (|a - b| - |c - d|) ^ 2) / 4) := by
  set R := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  have h1 : (a ^ 2 - c ^ 2) ^ 2 ≤ 2 * R * (|a| - |c|) ^ 2 := by
    refine (sq_sub_sq_sq_le a c).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [sq_nonneg b, sq_nonneg d]
  have h2 : (b ^ 2 - d ^ 2) ^ 2 ≤ 2 * R * (|b| - |d|) ^ 2 := by
    refine (sq_sub_sq_sq_le b d).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [sq_nonneg a, sq_nonneg c]
  have hid : 2 * (a * b - c * d) ^ 2 ≤
      (((a + b) ^ 2 - (c + d) ^ 2) ^ 2 + ((a - b) ^ 2 - (c - d) ^ 2) ^ 2) / 4 := by
    have hdiff : 4 * (a * b - c * d) =
        ((a + b) ^ 2 - (c + d) ^ 2) - ((a - b) ^ 2 - (c - d) ^ 2) := by ring
    have hsq2 : (4 * (a * b - c * d)) ^ 2 ≤
        2 * (((a + b) ^ 2 - (c + d) ^ 2) ^ 2 + ((a - b) ^ 2 - (c - d) ^ 2) ^ 2) := by
      rw [hdiff]
      nlinarith [sq_nonneg (((a + b) ^ 2 - (c + d) ^ 2) + ((a - b) ^ 2 - (c - d) ^ 2))]
    linarith
  have hsum_ab : (a + b) ^ 2 + (c + d) ^ 2 ≤ 2 * R := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (c - d)]
  have hsum_ab' : (a - b) ^ 2 + (c - d) ^ 2 ≤ 2 * R := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (c + d)]
  have h2ab : 2 * ((a + b) ^ 2 + (c + d) ^ 2) ≤ 4 * R := by linarith
  have h2ab' : 2 * ((a - b) ^ 2 + (c - d) ^ 2) ≤ 4 * R := by linarith
  have hplus : ((a + b) ^ 2 - (c + d) ^ 2) ^ 2 ≤ 4 * R * (|a + b| - |c + d|) ^ 2 :=
    (sq_sub_sq_sq_le (a + b) (c + d)).trans
      ((mul_le_mul_of_nonneg_right h2ab (sq_nonneg _)).trans_eq (by ring))
  have hminus : ((a - b) ^ 2 - (c - d) ^ 2) ^ 2 ≤ 4 * R * (|a - b| - |c - d|) ^ 2 :=
    (sq_sub_sq_sq_le (a - b) (c - d)).trans
      ((mul_le_mul_of_nonneg_right h2ab' (sq_nonneg _)).trans_eq (by ring))
  linarith

/-- Global stable phase retrieval for `fourVectorParsevalFrame` on `EuclideanSpace ℝ (Fin 2)` with
stability constant `3`. -/
theorem doesStablePhaseRetrievalOn_fourVectorParsevalFrame :
    DoesStablePhaseRetrievalOn ℝ fourVectorParsevalFrame Set.univ 3 := by
  refine doesStablePhaseRetrievalOn_iff.mpr ⟨by norm_num, fun f _ g _ ↦ ⟨Summable.of_finite, ?_⟩⟩
  by_cases hnorm : ‖f‖ ^ 2 + ‖g‖ ^ 2 = 0
  · have hf0 : f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖g‖]) (sq_nonneg _)))
    have hg0 : g = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖f‖]) (sq_nonneg _)))
    subst hf0 hg0
    simp
  have hpos : 0 < ‖f‖ ^ 2 + ‖g‖ ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hnorm)
  have hpd : phaseDist ℝ f g ^ 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤
      2 * (‖f‖ ^ 4 + ‖g‖ ^ 4 - 2 * ⟪f, g⟫_ℝ ^ 2) := by
    rw [phaseDist_sq_eq, Real.norm_eq_abs]
    have hcs : |⟪f, g⟫_ℝ| ≤ (‖f‖ ^ 2 + ‖g‖ ^ 2) / 2 := by
      have h1 : |⟪f, g⟫_ℝ| ≤ ‖f‖ * ‖g‖ := abs_real_inner_le_norm f g
      have h2 : 2 * ‖f‖ * ‖g‖ ≤ ‖f‖ ^ 2 + ‖g‖ ^ 2 := two_mul_le_add_sq ‖f‖ ‖g‖
      linarith
    have hp : 0 ≤ |⟪f, g⟫_ℝ| := abs_nonneg _
    have hsq : ⟪f, g⟫_ℝ ^ 2 = |⟪f, g⟫_ℝ| ^ 2 := (sq_abs _).symm
    have hrem : 0 ≤ ‖f‖ ^ 2 + ‖g‖ ^ 2 - 2 * |⟪f, g⟫_ℝ| := by linarith
    rw [hsq]
    nlinarith [sq_nonneg (‖f‖ ^ 2 - ‖g‖ ^ 2), mul_nonneg hp hrem]
  set a := f 0
  set b := f 1
  set c := g 0
  set d := g 1
  have hnf : ‖f‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [a, b]
  have hng : ‖g‖ ^ 2 = c ^ 2 + d ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c, d]
  have hin : ⟪f, g⟫_ℝ = a * c + b * d := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, a, b, c, d, mul_comm]
  have hfro : ‖f‖ ^ 4 + ‖g‖ ^ 4 - 2 * ⟪f, g⟫_ℝ ^ 2 =
      (a ^ 2 - c ^ 2) ^ 2 + (b ^ 2 - d ^ 2) ^ 2 + 2 * (a * b - c * d) ^ 2 := by
    rw [show ‖f‖ ^ 4 = (‖f‖ ^ 2) ^ 2 by ring, show ‖g‖ ^ 4 = (‖g‖ ^ 2) ^ 2 by ring,
      hnf, hng, hin]
    ring
  have htsum : (∑' i : Fin 4, (‖⟪fourVectorParsevalFrame i, f⟫_ℝ‖ -
      ‖⟪fourVectorParsevalFrame i, g⟫_ℝ‖) ^ 2) =
      ((|a| - |c|) ^ 2 + (|b| - |d|) ^ 2) / 2 +
        ((|a + b| - |c + d|) ^ 2 + (|a - b| - |c - d|) ^ 2) / 4 := by
    rw [tsum_fintype, Fin.sum_univ_four]
    simp_rw [inner_fourVectorParsevalFrame_zero, inner_fourVectorParsevalFrame_one,
      inner_fourVectorParsevalFrame_two, inner_fourVectorParsevalFrame_three]
    simp only [Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    calc (|a| / √2 - |c| / √2) ^ 2 + (|b| / √2 - |d| / √2) ^ 2 +
          (|a + b| / 2 - |c + d| / 2) ^ 2 + (|a - b| / 2 - |c - d| / 2) ^ 2
        = ((|a| - |c|) ^ 2 + (|b| - |d|) ^ 2) / (√2) ^ 2 +
            ((|a + b| - |c + d|) ^ 2 + (|a - b| - |c - d|) ^ 2) / 4 := by ring
      _ = ((|a| - |c|) ^ 2 + (|b| - |d|) ^ 2) / 2 +
            ((|a + b| - |c + d|) ^ 2 + (|a - b| - |c - d|) ^ 2) / 4 := by rw [hsq2]
  have hbound : ‖f‖ ^ 4 + ‖g‖ ^ 4 - 2 * ⟪f, g⟫_ℝ ^ 2 ≤
      4 * (‖f‖ ^ 2 + ‖g‖ ^ 2) *
        (∑' i : Fin 4, (‖⟪fourVectorParsevalFrame i, f⟫_ℝ‖ -
          ‖⟪fourVectorParsevalFrame i, g⟫_ℝ‖) ^ 2) := by
    rw [hfro, htsum, hnf, hng]
    simpa [add_assoc] using fourVector_frobenius_bound a b c d
  have hcombined : phaseDist ℝ f g ^ 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤
      8 * (∑' i : Fin 4, (‖⟪fourVectorParsevalFrame i, f⟫_ℝ‖ -
        ‖⟪fourVectorParsevalFrame i, g⟫_ℝ‖) ^ 2) * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
    linarith
  have h8 : phaseDist ℝ f g ^ 2 ≤ 8 * (∑' i : Fin 4, (‖⟪fourVectorParsevalFrame i, f⟫_ℝ‖ -
      ‖⟪fourVectorParsevalFrame i, g⟫_ℝ‖) ^ 2) :=
    le_of_mul_le_mul_right hcombined hpos
  have htsum_nonneg : 0 ≤ ∑' i : Fin 4, (‖⟪fourVectorParsevalFrame i, f⟫_ℝ‖ -
      ‖⟪fourVectorParsevalFrame i, g⟫_ℝ‖) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- `fourVectorParsevalFrame` does phase retrieval on `EuclideanSpace ℝ (Fin 2)`. -/
theorem doesPhaseRetrieval_fourVectorParsevalFrame :
    DoesPhaseRetrieval ℝ fourVectorParsevalFrame :=
  doesStablePhaseRetrievalOn_fourVectorParsevalFrame.doesPhaseRetrieval

/-- Any orthonormal family with at least two distinct indices fails phase retrieval over `𝕜`. -/
theorem Orthonormal.not_doesPhaseRetrieval {𝕜 ι H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {v : ι → H} (hv : Orthonormal 𝕜 v)
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) : ¬ DoesPhaseRetrieval 𝕜 v := by
  intro hpr
  obtain ⟨α, _, hα⟩ := hpr (v i₀ + v i₁) (v i₀ - v i₁) fun i ↦ by
    by_cases hi0 : i = i₀
    · subst hi0
      simp [inner_add_right, inner_sub_right, hv.1, hv.2 hne]
    · by_cases hi1 : i = i₁
      · subst hi1
        simp [inner_add_right, inner_sub_right, hv.1, hv.2 (Ne.symm hne)]
      · simp [inner_add_right, inner_sub_right, hv.2 hi0, hv.2 hi1]
  have h0 : (1 : 𝕜) = α := by
    have hinner := congrArg (fun x ↦ ⟪v i₀, x⟫_𝕜) hα
    simpa [inner_add_right, inner_sub_right, inner_smul_right, hv.1, hv.2 hne] using hinner
  have h1 : (1 : 𝕜) = -α := by
    have hinner := congrArg (fun x ↦ ⟪v i₁, x⟫_𝕜) hα
    simpa [inner_add_right, inner_sub_right, inner_smul_right, hv.1, hv.2 (Ne.symm hne)]
      using hinner
  have h2 : (2 : 𝕜) = 0 := by
    calc (2 : 𝕜) = 1 + 1 := one_add_one_eq_two.symm
      _ = α + (-α) := congrArg₂ (· + ·) h0 h1
      _ = 0 := add_neg_cancel α
  exact two_ne_zero h2

/-- The standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)` fails phase retrieval. -/
theorem not_doesPhaseRetrieval_basisFun_finTwo :
    ¬ DoesPhaseRetrieval ℝ (EuclideanSpace.basisFun (Fin 2) ℝ) :=
  Orthonormal.not_doesPhaseRetrieval (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal 0 1 (by decide)

end Witnesses

end

end PaperLib.InnerProductSpace
