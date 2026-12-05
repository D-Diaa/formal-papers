module

public import PaperLib.Analysis.InnerProductSpace.PhaseRetrieval.Basic

/-!
# Infinite-Dimensional Phase Retrieval on Approximation Subsets

Cahill–Casazza–Daubechies approximation cones, quantitative Hölder stability of
infinite-dimensional phase retrieval, and explicit deterministic Parseval phase-retrieval frames
over `𝕜` (`[RCLike 𝕜]`).

## Main declarations

- **Approximation cones (`PaperLib.InnerProductSpace`)**: `ccdApproxSet`, `mem_ccdApproxSet_iff`,
  `zero_mem_ccdApproxSet`, `smul_mem_ccdApproxSet`, `ccdApproxSet_mono_radius`,
  `coe_zero_subset_ccdApproxSet`, `ccdConstant`, `one_le_ccdConstant`, `ccdConstant_pos`,
  `IsBesselFamily.ccd_holder_stability`, `ccd_holder_stability`, `ccd_holder_stability_ball`,
  `exists_ccd_holder_stability`.
- **Deterministic Parseval phase-retrieval frames (`PaperLib.InnerProductSpace`)**: `DetFrameIdx`,
  `detFrameNormFactor`, `detPhaseRetrievalFrame`, `isParsevalFrame_detPhaseRetrievalFrame`,
  `quarter_norm_sq_mul_phaseDist_sq_le_rankOneSub`, `detPhaseRetrievalConst`,
  `doesStablePhaseRetrievalOn_detPhaseRetrievalFrame`, `doesPhaseRetrieval_detPhaseRetrievalFrame`,
  `exists_parsevalFrame_stablePhaseRetrieval_of_finiteDimensional`.
- **Benchmark witnesses (`PaperLib.InnerProductSpace`)**:
  `isParsevalFrame_detPhaseRetrievalFrame_complexFinTwo`,
  `doesStablePhaseRetrievalOn_detPhaseRetrievalFrame_complexFinTwo`, `realPairParsevalFrame`,
  `isParsevalFrame_realPairParsevalFrame`, `not_doesPhaseRetrieval_realPairParsevalFrame`,
  `lpPrefixSubspace`, `lpBenchmarkFrame`, `lpBenchmarkStabilitySeq`,
  `isHilbertFrame_lpBenchmarkFrame`, `doesStablePhaseRetrievalOn_lpBenchmarkFrame`,
  `ccd_holder_stability_lpBenchmarkFrame`, `exists_infinite_support_mem_ccdApproxSet_lpBenchmark`,
  `not_doesStablePhaseRetrievalOn_univ_lpBenchmarkFrame`.

## References

* R. Alaifari and P. Grohs, *Phase retrieval in the general setting of continuous frames for
  Banach spaces*, SIAM J. Math. Anal. 49 (2017), no. 3, 1895–1911, `doi:10.1137/16m1071481`.
* J. Cahill, P. G. Casazza, and I. Daubechies, *Phase retrieval in infinite-dimensional Hilbert
  spaces*, Trans. Amer. Math. Soc. Ser. B (2016), `doi:10.1090/btran/12`.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003,
  `doi:10.1007/978-0-8176-8224-8`.
* P. Grohs, S. Koppensteiner, and M. Rathmair, *Phase retrieval: Uniqueness and stability*,
  SIAM Rev. 62 (2020), no. 2, 301–350, `doi:10.1137/19m1256865`.
-/

open Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

public noncomputable section

/-! ### Cahill–Casazza–Daubechies approximation cones and Hölder stability -/

section CCDApproximation

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every finite-dimensional `𝕜`-submodule of an inner product space admits an orthogonal
projection. -/
scoped instance instHasOrthogonalProjectionOfFiniteDimensional (K : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 K] : K.HasOrthogonalProjection := by
  have : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K; infer_instance

variable (𝕜) in
/-- Cahill–Casazza–Daubechies scaling-invariant approximation cone
`{ f : H | ∀ m : ℕ, ‖f - (V m).starProjection f‖ ≤ G (m + 1) ^ (-γ) * R * ‖f‖ }`. -/
def ccdApproxSet (V : ℕ → Submodule 𝕜 H) [∀ m, (V m).HasOrthogonalProjection] (G : ℕ → ℝ)
    (γ R : ℝ) : Set H :=
  { f : H | ∀ m : ℕ, ‖f - (V m).starProjection f‖ ≤ G (m + 1) ^ (-γ) * R * ‖f‖ }

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.ccdApproxSet`. -/
theorem ccdApproxSet_def (V : ℕ → Submodule 𝕜 H) [∀ m, (V m).HasOrthogonalProjection] (G : ℕ → ℝ)
    (γ R : ℝ) : ccdApproxSet 𝕜 V G γ R =
      { f : H | ∀ m : ℕ, ‖f - (V m).starProjection f‖ ≤ G (m + 1) ^ (-γ) * R * ‖f‖ } := by rfl

@[grind =] theorem mem_ccdApproxSet_iff {V : ℕ → Submodule 𝕜 H}
    [∀ m, (V m).HasOrthogonalProjection] {G : ℕ → ℝ} {γ R : ℝ} {f : H} :
    f ∈ ccdApproxSet 𝕜 V G γ R ↔
      ∀ m : ℕ, ‖f - (V m).starProjection f‖ ≤ G (m + 1) ^ (-γ) * R * ‖f‖ := by rfl

/-- The zero vector belongs to every `ccdApproxSet`. -/
theorem zero_mem_ccdApproxSet (V : ℕ → Submodule 𝕜 H)
    [∀ m, (V m).HasOrthogonalProjection] (G : ℕ → ℝ) (γ R : ℝ) :
    (0 : H) ∈ ccdApproxSet 𝕜 V G γ R := by simp [mem_ccdApproxSet_iff]

/-- Scaling invariance of `ccdApproxSet`: `c • f ∈ ccdApproxSet 𝕜 V G γ R` for all `c : 𝕜`. -/
theorem smul_mem_ccdApproxSet {V : ℕ → Submodule 𝕜 H} [∀ m, (V m).HasOrthogonalProjection]
    {G : ℕ → ℝ} {γ R : ℝ} {f : H} (hf : f ∈ ccdApproxSet 𝕜 V G γ R) (c : 𝕜) :
    c • f ∈ ccdApproxSet 𝕜 V G γ R := mem_ccdApproxSet_iff.mpr fun m ↦ by
  rw [map_smul, ← smul_sub, norm_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left (mem_ccdApproxSet_iff.mp hf m)
    (norm_nonneg c)).trans_eq (by ring)

/-- Monotonicity of `ccdApproxSet` in the approximation radius `R` when `G (m + 1) ≥ 0`. -/
theorem ccdApproxSet_mono_radius {V : ℕ → Submodule 𝕜 H} [∀ m, (V m).HasOrthogonalProjection]
    {G : ℕ → ℝ} (hG : ∀ m : ℕ, 0 ≤ G (m + 1)) {γ R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    ccdApproxSet 𝕜 V G γ R₁ ⊆ ccdApproxSet 𝕜 V G γ R₂ :=
  fun f hf ↦ mem_ccdApproxSet_iff.mpr fun m ↦ (mem_ccdApproxSet_iff.mp hf m).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg (hG m) (-γ)))
      (norm_nonneg f)

/-- For nested subspaces `V`, `V 0 ⊆ ccdApproxSet 𝕜 V G γ R` whenever `0 ≤ R` and
`∀ m, 0 ≤ G (m + 1)`. -/
theorem coe_zero_subset_ccdApproxSet {V : ℕ → Submodule 𝕜 H}
    [∀ m, (V m).HasOrthogonalProjection] (hV : Monotone V) {G : ℕ → ℝ}
    (hG : ∀ m : ℕ, 0 ≤ G (m + 1)) (γ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (V 0 : Set H) ⊆ ccdApproxSet 𝕜 V G γ R := fun f hf ↦ mem_ccdApproxSet_iff.mpr fun m ↦ by
  rw [Submodule.starProjection_eq_self_iff.mpr (hV (Nat.zero_le m) hf), sub_self, norm_zero]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hG m) (-γ)) hR) (norm_nonneg f)

/-- Explicit prefactor `max (g₀ ^ (γ - 1)) (1 + R * B ^ (1 / (2 * γ)) + √B * R)` in the
Cahill–Casazza–Daubechies Hölder stability theorem, depending only on `B, R, γ, g₀`. -/
def ccdConstant (B R γ g₀ : ℝ) : ℝ := max (g₀ ^ (γ - 1)) (1 + R * B ^ (1 / (2 * γ)) + √B * R)

/-- Definitional equation for `PaperLib.InnerProductSpace.ccdConstant`. -/
theorem ccdConstant_def (B R γ g₀ : ℝ) :
    ccdConstant B R γ g₀ = max (g₀ ^ (γ - 1)) (1 + R * B ^ (1 / (2 * γ)) + √B * R) := by rfl

/-- `1 ≤ ccdConstant B R γ g₀` whenever `0 ≤ B` and `0 ≤ R`. -/
theorem one_le_ccdConstant {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (γ g₀ : ℝ) :
    1 ≤ ccdConstant B R γ g₀ := by
  have h1 : 0 ≤ R * B ^ (1 / (2 * γ)) := mul_nonneg hR (Real.rpow_nonneg hB _)
  exact (by linarith [mul_nonneg (Real.sqrt_nonneg B) hR] :
    1 ≤ 1 + R * B ^ (1 / (2 * γ)) + √B * R).trans (le_max_right _ _)

/-- Strict positivity `0 < ccdConstant B R γ g₀` whenever `0 ≤ B` and `0 ≤ R`. -/
theorem ccdConstant_pos {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (γ g₀ : ℝ) :
    0 < ccdConstant B R γ g₀ := zero_lt_one.trans_le (one_le_ccdConstant hB hR γ g₀)

private lemma ccd_step_bound {ι : Type*} {V : ℕ → Submodule 𝕜 H}
    [∀ m, (V m).HasOrthogonalProjection] {Φ : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 Φ B)
    {G : ℕ → ℝ} (hCCD : ∀ m : ℕ, DoesStablePhaseRetrievalOn 𝕜 Φ (V m : Set H) (G m))
    {γ R : ℝ} {f g : H} (hf : f ∈ ccdApproxSet 𝕜 V G γ R) (hg : g ∈ ccdApproxSet 𝕜 V G γ R)
    (m : ℕ) : phaseDist 𝕜 f g ≤ (1 + √B * G m) * R * (‖f‖ + ‖g‖) * G (m + 1) ^ (-γ) +
      G m * ‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ := by
  set fm := (V m).starProjection f; set gm := (V m).starProjection g
  have hGm_pos : 0 < G m := (hCCD m).pos
  have hstab := ((IsBesselFamily.doesStablePhaseRetrievalOn_iff hv).mp (hCCD m)).2
    fm (Submodule.starProjection_apply_mem (V m) f) gm (Submodule.starProjection_apply_mem (V m) g)
  have hsum_err : ‖f - fm‖ + ‖g - gm‖ ≤ R * (‖f‖ + ‖g‖) * G (m + 1) ^ (-γ) := by
    linarith [mem_ccdApproxSet_iff.mp hf m, mem_ccdApproxSet_iff.mp hg m]
  have heq : IsBesselFamily.phaseMeasurement hv fm - IsBesselFamily.phaseMeasurement hv gm =
      (IsBesselFamily.phaseMeasurement hv fm - IsBesselFamily.phaseMeasurement hv f) +
        ((IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g) +
          (IsBesselFamily.phaseMeasurement hv g - IsBesselFamily.phaseMeasurement hv gm)) := by abel
  have ht1 : ‖IsBesselFamily.phaseMeasurement hv fm - IsBesselFamily.phaseMeasurement hv gm‖ ≤
      ‖IsBesselFamily.phaseMeasurement hv fm - IsBesselFamily.phaseMeasurement hv f‖ +
        (‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ +
          ‖IsBesselFamily.phaseMeasurement hv g - IsBesselFamily.phaseMeasurement hv gm‖) := by
    rw [heq]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have hl1 : ‖IsBesselFamily.phaseMeasurement hv fm - IsBesselFamily.phaseMeasurement hv f‖ ≤
    √B * ‖f - fm‖ := by
    rw [norm_sub_rev (IsBesselFamily.phaseMeasurement hv fm)]
    exact IsBesselFamily.norm_sub_phaseMeasurement_le hv f fm
  have hmeas_tri : ‖IsBesselFamily.phaseMeasurement hv fm - IsBesselFamily.phaseMeasurement hv gm‖ ≤
      √B * (‖f - fm‖ + ‖g - gm‖) +
        ‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ := by
    linarith [IsBesselFamily.norm_sub_phaseMeasurement_le hv g gm]
  have hd2 : phaseDist 𝕜 gm g ≤ ‖g - gm‖ :=
    (phaseDist_comm gm g).trans_le (phaseDist_le_norm_sub_self g gm)
  have hstab' := hstab.trans (mul_le_mul_of_nonneg_left hmeas_tri hGm_pos.le)
  have hmul_err := mul_le_mul_of_nonneg_left hsum_err (by positivity : 0 ≤ 1 + √B * G m)
  linarith [phaseDist_triangle (𝕜 := 𝕜) f fm g, phaseDist_triangle (𝕜 := 𝕜) fm gm g,
    phaseDist_le_norm_sub_self (𝕜 := 𝕜) f fm]

private lemma ccd_rpow_identities {M δ B γ : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hB : 0 < B)
    (hγ : 1 < γ) (hδM : δ ≤ √B * M) :
    let T := (M / δ) ^ (1 / γ); let E := M ^ (1 / γ) * δ ^ ((γ - 1) / γ)
    0 < T ∧ T * δ = E ∧ M * T ^ (-γ) = δ ∧ T ^ (γ - 1) * E = M ∧ δ ≤ B ^ (1 / (2 * γ)) * E := by
  have hγ_ne : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
  set T := (M / δ) ^ (1 / γ); set E := M ^ (1 / γ) * δ ^ ((γ - 1) / γ)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (div_pos hM hδ) _
  have hTδ : T * δ = E := by
    dsimp only [T]; rw [Real.div_rpow hM.le hδ.le (1 / γ), div_mul_eq_mul_div,
      div_eq_iff (Real.rpow_pos_of_pos hδ _).ne']
    rw [show M ^ (1 / γ) * δ = M ^ (1 / γ) * (δ ^ ((γ - 1) / γ) * δ ^ (1 / γ)) by
      rw [← Real.rpow_add hδ, show (γ - 1) / γ + 1 / γ = 1 by field_simp; ring, Real.rpow_one]]
    ring
  have hMT : M * T ^ (-γ) = δ := by
    dsimp only [T]
    rw [← Real.rpow_mul (div_nonneg hM.le hδ.le), show (1 / γ) * (-γ) = -1 by field_simp,
      Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hM.ne']
  have hTE : T ^ (γ - 1) * E = M := by
    have hδ_ne := (Real.rpow_pos_of_pos hδ ((γ - 1) / γ)).ne'
    dsimp only [T]; rw [← Real.rpow_mul (div_nonneg hM.le hδ.le), one_div_mul_eq_div,
      Real.div_rpow hM.le hδ.le, show M ^ ((γ - 1) / γ) / δ ^ ((γ - 1) / γ) * E =
        M ^ ((γ - 1) / γ) * M ^ (1 / γ) by dsimp only [E]; field_simp [hδ_ne],
      ← Real.rpow_add hM, show (γ - 1) / γ + 1 / γ = 1 by field_simp; ring, Real.rpow_one]
  have hM_ne := (Real.rpow_pos_of_pos hM (1 / γ)).ne'
  have hδ_eq : δ = (δ / M) ^ (1 / γ) * E := by
    rw [Real.div_rpow hδ.le hM.le (1 / γ)]
    calc δ = δ ^ (1 / γ) * δ ^ ((γ - 1) / γ) := by
          rw [← Real.rpow_add hδ, show 1 / γ + (γ - 1) / γ = 1 by field_simp; ring, Real.rpow_one]
      _ = (δ ^ (1 / γ) / M ^ (1 / γ)) * E := by dsimp only [E]; field_simp [hM_ne]
  have hdiv_le : δ / M ≤ B ^ (1 / 2 : ℝ) := by rw [div_le_iff₀ hM, ← Real.sqrt_eq_rpow]; exact hδM
  have hrpow_le : (δ / M) ^ (1 / γ) ≤ B ^ (1 / (2 * γ)) :=
    (Real.rpow_le_rpow (div_nonneg hδ.le hM.le) hdiv_le (by positivity)).trans_eq <| by
      rw [← Real.rpow_mul hB.le, show (1 / 2 : ℝ) * (1 / γ) = 1 / (2 * γ) by ring]
  exact ⟨hT_pos, hTδ, hMT, hTE, hδ_eq ▸ mul_le_mul_of_nonneg_right hrpow_le (by positivity)⟩

/-- **Cahill–Casazza–Daubechies Hölder stability** for a `B`-Bessel family `Φ`: if `G : ℕ → ℝ` is
monotone with `G m → ∞` and `Φ` does `G m`-stable phase retrieval on `V m` for every `m`, then for
every `γ > 1` and `R > 0`, `Φ` satisfies `(γ - 1) / γ`-Hölder phase stability on
`ccdApproxSet 𝕜 V G γ R` with explicit prefactor `ccdConstant B R γ (G 0)`. -/
theorem IsBesselFamily.ccd_holder_stability {ι : Type*} {V : ℕ → Submodule 𝕜 H}
    [∀ m, (V m).HasOrthogonalProjection] {Φ : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 Φ B)
    {G : ℕ → ℝ} (hG_mono : Monotone G) (hG_tend : Tendsto G atTop atTop)
    (hCCD : ∀ m : ℕ, DoesStablePhaseRetrievalOn 𝕜 Φ (V m : Set H) (G m)) {γ R : ℝ}
    (hγ : 1 < γ) (hR : 0 < R) :
    ∀ f ∈ ccdApproxSet 𝕜 V G γ R, ∀ g ∈ ccdApproxSet 𝕜 V G γ R,
      phaseDist 𝕜 f g ≤ ccdConstant B R γ (G 0) * (‖f‖ + ‖g‖) ^ (1 / γ) *
        ‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ ^ ((γ -
          1) / γ) := by
  intro f hf g hg
  set M := ‖f‖ + ‖g‖; set δ :=
    ‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖
  have hC_pos : 0 < ccdConstant B R γ (G 0) := ccdConstant_pos hv.nonneg hR.le γ (G 0)
  by_cases hM0 : M = 0
  · have hf0 : f = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg g]) (norm_nonneg f))
    have hg0 : g = 0 := norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg f]) (norm_nonneg g))
    subst hf0 hg0; rw [phaseDist_self]
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hM_pos : 0 < M := lt_of_le_of_ne (by positivity) (Ne.symm hM0)
  by_cases hδ0 : δ = 0
  · have hpd_le : ∀ m : ℕ,
        phaseDist 𝕜 f g ≤ R * M * (G m ^ γ)⁻¹ + √B * R * M * (G m ^ (γ - 1))⁻¹ := fun m ↦ by
      have hstep := ccd_step_bound hv hCCD hf hg m
      rw [show ‖IsBesselFamily.phaseMeasurement hv f - IsBesselFamily.phaseMeasurement hv g‖ =
        0 from hδ0, mul_zero,
        add_zero] at hstep
      have hGm_pos : 0 < G m := (hCCD m).pos
      have hmono : G (m + 1) ^ (-γ) ≤ G m ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hGm_pos (hG_mono (Nat.le_succ m)) (by linarith)
      have h2 : G m * G m ^ (-γ) = (G m ^ (γ - 1))⁻¹ := by
        calc G m * G m ^ (-γ) = G m ^ (1 : ℝ) * G m ^ (-γ) := by rw [Real.rpow_one]
          _ = (G m ^ (γ - 1))⁻¹ := by
              rw [← Real.rpow_add hGm_pos 1 (-γ), show (1 : ℝ) + -γ = -(γ - 1) by ring,
                Real.rpow_neg hGm_pos.le (γ - 1)]
      calc phaseDist 𝕜 f g ≤ (1 + √B * G m) * R * M * G m ^ (-γ) :=
            hstep.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
        _ = R * M * G m ^ (-γ) + √B * R * M * (G m * G m ^ (-γ)) := by ring
        _ = R * M * (G m ^ γ)⁻¹ + √B * R * M * (G m ^ (γ - 1))⁻¹ := by
            rw [h2, Real.rpow_neg hGm_pos.le γ]
    have ht1 := tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (zero_lt_one.trans hγ)).comp hG_tend)
    have ht2 := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (sub_pos.mpr hγ)).comp hG_tend)
    have ht : Tendsto (fun m ↦ R * M * (G m ^ γ)⁻¹ + √B * R * M * (G m ^ (γ - 1))⁻¹)
        atTop (𝓝 0) := by simpa using (ht1.const_mul (R * M)).add (ht2.const_mul (√B * R * M))
    rw [le_antisymm (ge_of_tendsto' ht hpd_le) phaseDist_nonneg]
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hM_pos.le _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hδ_pos : 0 < δ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hδ0)
  have hδM : δ ≤ √B * M := (IsBesselFamily.norm_sub_phaseMeasurement_le_phaseDist hv f g).trans
    (mul_le_mul_of_nonneg_left (phaseDist_le_add_norm f g) (Real.sqrt_nonneg B))
  have hB_pos : 0 < B := by
    by_contra hB_le; rw [le_antisymm (not_lt.mp hB_le) hv.nonneg, Real.sqrt_zero, zero_mul] at hδM
    linarith
  obtain ⟨hT_pos, hTδ, hMT, hTE, hδ_bound⟩ := ccd_rpow_identities hM_pos hδ_pos hB_pos hγ hδM
  set T := (M / δ) ^ (1 / γ); set E := M ^ (1 / γ) * δ ^ ((γ - 1) / γ)
  have hE_pos : 0 < E := by positivity
  suffices phaseDist 𝕜 f g ≤ ccdConstant B R γ (G 0) * E by simpa only [mul_assoc] using this
  by_cases hreg : T < G 0
  · exact (phaseDist_le_add_norm f g).trans <| hTE.symm.le.trans <|
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT_pos.le hreg.le (sub_pos.mpr hγ).le)
        hE_pos.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE_pos.le)
  · classical
    have hex : ∃ n : ℕ, T < G n := (hG_tend.eventually_gt_atTop T).exists
    have hk_spec : T < G (Nat.find hex) := Nat.find_spec hex
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_one.mpr
      (Nat.pos_of_ne_zero fun hk0 ↦ hreg (hk0 ▸ hk_spec))
    have hm_le : G m ≤ T := not_lt.mp (Nat.find_min hex (by omega))
    have hG_inv : G (m + 1) ^ (-γ) ≤ T ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hT_pos (hm_eq ▸ hk_spec).le (by linarith)
    have h1 : G m * δ ≤ E := (mul_le_mul_of_nonneg_right hm_le hδ_pos.le).trans_eq hTδ
    have h2 : R * M * G (m + 1) ^ (-γ) ≤ R * B ^ (1 / (2 * γ)) * E :=
      (mul_le_mul_of_nonneg_left hG_inv (mul_nonneg hR.le hM_pos.le)).trans <| by
        rw [mul_assoc, hMT]; exact (mul_le_mul_of_nonneg_left hδ_bound hR.le).trans_eq (by ring)
    have ha := mul_le_mul hm_le hG_inv (Real.rpow_nonneg (hCCD (m + 1)).pos.le _) hT_pos.le
    have h3 : √B * G m * R * M * G (m + 1) ^ (-γ) ≤ √B * R * E := by
      calc √B * G m * R * M * G (m + 1) ^ (-γ)
          = √B * R * M * (G m * G (m + 1) ^ (-γ)) := by ring
        _ ≤ √B * R * M * (T * T ^ (-γ)) := mul_le_mul_of_nonneg_left ha (by positivity)
        _ = √B * R * E := by rw [show √B * R * M * (T * T ^ (-γ)) =
            √B * R * (T * (M * T ^ (-γ))) by ring, hMT, hTδ]
    exact (by linarith [ccd_step_bound hv hCCD hf hg m] :
      phaseDist 𝕜 f g ≤ (1 + R * B ^ (1 / (2 * γ)) + √B * R) * E).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hE_pos.le)

/-- **Cahill–Casazza–Daubechies Hölder stability** for an `(A, B)`-Hilbert frame `Φ`. -/
theorem ccd_holder_stability {ι : Type*} {V : ℕ → Submodule 𝕜 H}
    [∀ m, (V m).HasOrthogonalProjection] {Φ : ι → H} {A B : ℝ} (hΦ : IsHilbertFrame 𝕜 Φ A B)
    {G : ℕ → ℝ} (hG_mono : Monotone G) (hG_tend : Tendsto G atTop atTop)
    (hCCD : ∀ m : ℕ, DoesStablePhaseRetrievalOn 𝕜 Φ (V m : Set H) (G m)) {γ R : ℝ}
    (hγ : 1 < γ) (hR : 0 < R) :
    ∀ f ∈ ccdApproxSet 𝕜 V G γ R, ∀ g ∈ ccdApproxSet 𝕜 V G γ R,
      phaseDist 𝕜 f g ≤ ccdConstant B R γ (G 0) * (‖f‖ + ‖g‖) ^ (1 / γ) *
        ‖IsBesselFamily.phaseMeasurement hΦ.isBesselFamily f -
          IsBesselFamily.phaseMeasurement hΦ.isBesselFamily g‖ ^ ((γ - 1) / γ) :=
  IsBesselFamily.ccd_holder_stability hΦ.isBesselFamily hG_mono hG_tend hCCD hγ hR

/-- Unscaled `(γ - 1) / γ`-Hölder stability on bounded slices `‖f‖ ≤ M₀, ‖g‖ ≤ M₀`. -/
theorem ccd_holder_stability_ball {ι : Type*} {V : ℕ → Submodule 𝕜 H}
    [∀ m, (V m).HasOrthogonalProjection] {Φ : ι → H} {A B : ℝ} (hΦ : IsHilbertFrame 𝕜 Φ A B)
    {G : ℕ → ℝ} (hG_mono : Monotone G) (hG_tend : Tendsto G atTop atTop)
    (hCCD : ∀ m : ℕ, DoesStablePhaseRetrievalOn 𝕜 Φ (V m : Set H) (G m)) {γ R M₀ : ℝ}
    (hγ : 1 < γ) (hR : 0 < R) {f g : H} (hf : f ∈ ccdApproxSet 𝕜 V G γ R) (hfM : ‖f‖ ≤ M₀)
    (hg : g ∈ ccdApproxSet 𝕜 V G γ R) (hgM : ‖g‖ ≤ M₀) :
    phaseDist 𝕜 f g ≤ ccdConstant B R γ (G 0) * (2 * M₀) ^ (1 / γ) *
      ‖IsBesselFamily.phaseMeasurement hΦ.isBesselFamily f -
        IsBesselFamily.phaseMeasurement hΦ.isBesselFamily g‖ ^ ((γ - 1) / γ) :=
  (ccd_holder_stability hΦ hG_mono hG_tend hCCD hγ hR f hf g hg).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity [zero_lt_one.trans hγ]))
      (ccdConstant_pos hΦ.isBesselFamily.nonneg hR.le γ (G 0)).le)
      (Real.rpow_nonneg (norm_nonneg _) _)

end CCDApproximation

/-- Existential form of the Cahill–Casazza–Daubechies Hölder stability theorem: for fixed `B > 0`,
`R > 0`, `γ > 1`, and `g₀ : ℝ`, there exists `C > 0` depending only on `B, R, γ, g₀` uniform
across all Hilbert spaces, frames with upper bound `B`, and subspace towers with `G 0 = g₀`. -/
theorem exists_ccd_holder_stability (B R γ g₀ : ℝ) (hB : 0 < B) (hR : 0 < R) (hγ : 1 < γ) :
    ∃ C > 0, ∀ {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      {V : ℕ → Submodule 𝕜 H} [∀ m, (V m).HasOrthogonalProjection] {Φ : ι → H} {A : ℝ}
      (hΦ : IsHilbertFrame 𝕜 Φ A B) {G : ℕ → ℝ}, Monotone G → Tendsto G atTop atTop →
      G 0 = g₀ → (∀ m : ℕ, DoesStablePhaseRetrievalOn 𝕜 Φ (V m : Set H) (G m)) →
      ∀ f ∈ ccdApproxSet 𝕜 V G γ R, ∀ g ∈ ccdApproxSet 𝕜 V G γ R,
        phaseDist 𝕜 f g ≤ C * (‖f‖ + ‖g‖) ^ (1 / γ) *
          ‖IsBesselFamily.phaseMeasurement hΦ.isBesselFamily f -
            IsBesselFamily.phaseMeasurement hΦ.isBesselFamily g‖ ^ ((γ - 1) / γ) := by
  refine ⟨ccdConstant B R γ g₀, ccdConstant_pos hB.le hR.le γ g₀, ?_⟩
  intro 𝕜 H ι instK instN instIP V instP Φ A hΦ G hG_mono hG_tend hg₀ hCCD f hf g hg
  rw [← hg₀]; exact ccd_holder_stability hΦ hG_mono hG_tend hCCD hγ hR f hf g hg

/-! ### Deterministic finite-dimensional Parseval phase-retrieval frames -/

section DeterministicParsevalFrame

/-- Finite index type `Fin n ⊕ ({p : Fin n × Fin n // p.1 < p.2} × Fin 4)` parametrizing basis
singletons and pairwise interferometric combinations. -/
abbrev DetFrameIdx (n : ℕ) : Type := Fin n ⊕ ({p : Fin n × Fin n // p.1 < p.2} × Fin 4)

/-- Normalization factor `(√(1 + 4 * (n - 1)))⁻¹` making `detPhaseRetrievalFrame` Parseval. -/
def detFrameNormFactor (n : ℕ) : ℝ := (√((1 : ℝ) + 4 * ((n : ℝ) - 1)))⁻¹

/-- Definitional equation for `PaperLib.InnerProductSpace.detFrameNormFactor`. -/
theorem detFrameNormFactor_def (n : ℕ) :
    detFrameNormFactor n = (√((1 : ℝ) + 4 * ((n : ℝ) - 1)))⁻¹ := by rfl

/-- Strict positivity `0 < detFrameNormFactor n` for `1 ≤ n`. -/
theorem detFrameNormFactor_pos {n : ℕ} (hn : 1 ≤ n) : 0 < detFrameNormFactor n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

/-- Squared normalization identity `detFrameNormFactor n ^ 2 = (1 + 4 * (n - 1))⁻¹` for `1 ≤ n`. -/
theorem detFrameNormFactor_sq {n : ℕ} (hn : 1 ≤ n) :
    detFrameNormFactor n ^ 2 = ((1 : ℝ) + 4 * ((n : ℝ) - 1))⁻¹ := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [detFrameNormFactor_def, inv_pow, Real.sq_sqrt (by linarith)]

private lemma norm_detFrameNormFactor_ofReal {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    ‖(detFrameNormFactor n : 𝕜)‖ = detFrameNormFactor n := by
  rw [RCLike.norm_ofReal, abs_of_pos (detFrameNormFactor_pos hn)]

/-- Canonical unit-modulus phase shift `((1 - ‖RCLike.I‖ : ℝ) : 𝕜) + RCLike.I` in `𝕜`, equal to `1`
over `ℝ` and `Complex.I` over `ℂ`. -/
def rclikePhaseUnit (𝕜 : Type*) [RCLike 𝕜] : 𝕜 := ((1 - ‖(RCLike.I : 𝕜)‖ : ℝ) : 𝕜) + RCLike.I

@[simp] theorem rclikePhaseUnit_real : rclikePhaseUnit ℝ = 1 := by simp [rclikePhaseUnit]

@[simp] theorem rclikePhaseUnit_complex : rclikePhaseUnit ℂ = Complex.I := by simp [rclikePhaseUnit]

private lemma rclikePhaseUnit_cases (𝕜 : Type*) [RCLike 𝕜] :
    ((RCLike.I : 𝕜) = 0 ∧ rclikePhaseUnit 𝕜 = 1) ∨
      ((RCLike.I : 𝕜) * RCLike.I = -1 ∧ rclikePhaseUnit 𝕜 = RCLike.I) := by
  rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
  · exact Or.inl ⟨hI, by simp [rclikePhaseUnit, hI]⟩
  · have hnorm_sq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by rw [sq, ← norm_mul, hI, norm_neg, norm_one]
    have hnorm : ‖(RCLike.I : 𝕜)‖ = 1 := by nlinarith [norm_nonneg (RCLike.I : 𝕜)]
    exact Or.inr ⟨hI, by simp [rclikePhaseUnit, hnorm]⟩

@[simp] theorem norm_rclikePhaseUnit (𝕜 : Type*) [RCLike 𝕜] : ‖rclikePhaseUnit 𝕜‖ = 1 := by
  rcases rclikePhaseUnit_cases 𝕜 with ⟨_, h1⟩ | ⟨hI, h2⟩
  · simp [h1]
  · rw [h2]
    have hnorm_sq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by rw [sq, ← norm_mul, hI, norm_neg, norm_one]
    nlinarith [norm_nonneg (RCLike.I : 𝕜)]

/-- Deterministic finite-dimensional Parseval phase-retrieval frame built from an orthonormal basis
`b : OrthonormalBasis (Fin n) 𝕜 E`, consisting of normalized singletons and pairwise combinations
`b k ± b l` and `b k ± rclikePhaseUnit 𝕜 • b l` for `k < l`. -/
def detPhaseRetrievalFrame (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E) : DetFrameIdx n → E
  | Sum.inl k => (detFrameNormFactor n : 𝕜) • b k
  | Sum.inr (p, 0) => (detFrameNormFactor n : 𝕜) • (b p.1.1 + b p.1.2)
  | Sum.inr (p, 1) => (detFrameNormFactor n : 𝕜) • (b p.1.1 - b p.1.2)
  | Sum.inr (p, 2) => (detFrameNormFactor n : 𝕜) • (b p.1.1 + rclikePhaseUnit 𝕜 • b p.1.2)
  | Sum.inr (p, 3) => (detFrameNormFactor n : 𝕜) • (b p.1.1 - rclikePhaseUnit 𝕜 • b p.1.2)

@[simp, grind =] theorem detPhaseRetrievalFrame_inl {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (k : Fin n) : detPhaseRetrievalFrame 𝕜 b (Sum.inl k) = (detFrameNormFactor n : 𝕜) • b k := by
  rfl

@[simp, grind =] theorem detPhaseRetrievalFrame_inr_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (p : {p : Fin n × Fin n // p.1 < p.2}) : detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, 0)) =
      (detFrameNormFactor n : 𝕜) • (b p.1.1 + b p.1.2) := by rfl

@[simp, grind =] theorem detPhaseRetrievalFrame_inr_one {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (p : {p : Fin n × Fin n // p.1 < p.2}) : detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, 1)) =
      (detFrameNormFactor n : 𝕜) • (b p.1.1 - b p.1.2) := by rfl

@[simp, grind =] theorem detPhaseRetrievalFrame_inr_two {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (p : {p : Fin n × Fin n // p.1 < p.2}) : detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, 2)) =
      (detFrameNormFactor n : 𝕜) • (b p.1.1 + rclikePhaseUnit 𝕜 • b p.1.2) := by rfl

@[simp, grind =] theorem detPhaseRetrievalFrame_inr_three {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (p : {p : Fin n × Fin n // p.1 < p.2}) : detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, 3)) =
      (detFrameNormFactor n : 𝕜) • (b p.1.1 - rclikePhaseUnit 𝕜 • b p.1.2) := by rfl

private lemma sum_prod_eq_sum_diag_add_two_sum_lt {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hsym : ∀ k l, g k l = g l k) : (∑ p : Fin n × Fin n, g p.1 p.2) =
      (∑ k : Fin n, g k k) + 2 * ∑ p : {p : Fin n × Fin n // p.1 < p.2}, g p.1.1 p.1.2 := by
  have htrich : ∀ p : Fin n × Fin n, g p.1 p.2 =
      (if p.1 = p.2 then g p.1 p.2 else 0) + (if p.1 < p.2 then g p.1 p.2 else 0) +
        (if p.2 < p.1 then g p.1 p.2 else 0) := fun p ↦ by
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · simp [hlt, hlt.ne, asymm hlt]
    · simp [heq]
    · simp [hgt, hgt.ne', asymm hgt]
  have hdiag : (∑ p : Fin n × Fin n, if p.1 = p.2 then g p.1 p.2 else 0) = ∑ k : Fin n, g k k := by
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hlt_sum : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, g p.1.1 p.1.2) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 0 := by
    simpa [Finset.sum_filter] using
      (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
        (fun _ ↦ by simp) (fun p ↦ g p.1 p.2)).symm
  have hgt_sum : (∑ p : Fin n × Fin n, if p.2 < p.1 then g p.1 p.2 else 0) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then g p.1 p.2 else 0 :=
    (Finset.sum_congr rfl fun p _ ↦ by rw [hsym p.1 p.2]; rfl).trans
      (Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) fun p ↦ if p.1 < p.2 then g p.1 p.2 else 0)
  rw [Finset.sum_congr rfl fun p _ ↦ htrich p]
  simp only [Finset.sum_add_distrib, hdiag, hgt_sum, ← hlt_sum]; ring

private lemma sum_lt_add_eq {n : ℕ} (f : Fin n → ℝ) :
    (∑ p : {p : Fin n × Fin n // p.1 < p.2}, (f p.1.1 + f p.1.2)) =
      ((n : ℝ) - 1) * ∑ k : Fin n, f k := by
  have hprod : (∑ p : Fin n × Fin n, (f p.1 + f p.2)) = 2 * (n : ℝ) * ∑ k : Fin n, f k := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hsym := sum_prod_eq_sum_diag_add_two_sum_lt (fun k l ↦ f k + f l) (fun _ _ ↦ add_comm _ _)
  have hdiag : (∑ k : Fin n, (f k + f k)) = 2 * ∑ k : Fin n, f k := by
    simp only [Finset.sum_add_distrib]; ring
  linarith

private lemma orthonormalBasis_sum_norm_inner_sq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E) (x : E) :
    (∑ k : Fin n, ‖⟪b k, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq (b.repr x)
  rw [b.repr.norm_map] at h; simpa [b.repr_apply_apply] using h.symm

/-- `detPhaseRetrievalFrame 𝕜 b` is a Parseval frame (`(1, 1)`-Hilbert frame) for `1 ≤ n`. -/
theorem isParsevalFrame_detPhaseRetrievalFrame {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E) (hn : 1 ≤ n) :
    IsParsevalFrame 𝕜 (detPhaseRetrievalFrame 𝕜 b) := by
  refine isParsevalFrame_iff.mpr
    (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩)
  have hnc := norm_detFrameNormFactor_ofReal (𝕜 := 𝕜) hn
  have hpair : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
      (∑ j : Fin 4, ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), x⟫_𝕜‖ ^ 2) =
        4 * detFrameNormFactor n ^ 2 * (‖⟪b p.1.1, x⟫_𝕜‖ ^ 2 + ‖⟪b p.1.2, x⟫_𝕜‖ ^ 2) := fun p ↦ by
    rw [Fin.sum_univ_four]
    simp only [detPhaseRetrievalFrame_inr_zero, detPhaseRetrievalFrame_inr_one,
      detPhaseRetrievalFrame_inr_two, detPhaseRetrievalFrame_inr_three, inner_smul_left,
      inner_add_left, inner_sub_left, RCLike.conj_ofReal, norm_mul, hnc, mul_pow]
    set u := ⟪b p.1.1, x⟫_𝕜; set v := ⟪b p.1.2, x⟫_𝕜; set w := conj (rclikePhaseUnit 𝕜) * v
    have hw : ‖w‖ = ‖v‖ := by simp [w]
    have hp1 : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      simpa [sq] using parallelogram_law_with_norm 𝕜 u v
    have hp2 : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      rw [← hw]; simpa [sq] using parallelogram_law_with_norm 𝕜 u w
    linear_combination detFrameNormFactor n ^ 2 * hp1 + detFrameNormFactor n ^ 2 * hp2
  have htsum : (∑' idx : DetFrameIdx n, ‖⟪detPhaseRetrievalFrame 𝕜 b idx, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [tsum_fintype, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hinl : (∑ k : Fin n, ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inl k), x⟫_𝕜‖ ^ 2) =
        detFrameNormFactor n ^ 2 * ‖x‖ ^ 2 := by
      simp only [detPhaseRetrievalFrame_inl, inner_smul_left, RCLike.conj_ofReal, norm_mul, hnc,
        mul_pow, ← Finset.mul_sum, orthonormalBasis_sum_norm_inner_sq]
    have hinr : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
          ∑ j : Fin 4, ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), x⟫_𝕜‖ ^ 2) =
        4 * detFrameNormFactor n ^ 2 * (((n : ℝ) - 1) * ‖x‖ ^ 2) := by
      simp_rw [hpair]; rw [← Finset.mul_sum, sum_lt_add_eq (fun k ↦ ‖⟪b k, x⟫_𝕜‖ ^ 2),
        orthonormalBasis_sum_norm_inner_sq]
    rw [hinl, hinr]
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hc_sq : detFrameNormFactor n ^ 2 * (1 + 4 * ((n : ℝ) - 1)) = 1 := by
      rw [detFrameNormFactor_sq hn, inv_mul_cancel₀ (by linarith)]
    linear_combination ‖x‖ ^ 2 * hc_sq
  exact ⟨by simpa using htsum.ge, by simpa using htsum.le⟩

/-- Frobenius norm identity for the rank-one coordinate difference `a a^* - b b^*` relative to an
orthonormal basis `e : OrthonormalBasis (Fin n) 𝕜 E`. -/
theorem sum_rankOneSub_norm_sq_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 E) (a b : E) :
    (∑ p : Fin n × Fin n,
        ‖⟪e p.1, a⟫_𝕜 * conj ⟪e p.2, a⟫_𝕜 - ⟪e p.1, b⟫_𝕜 * conj ⟪e p.2, b⟫_𝕜‖ ^ 2) =
      ‖a‖ ^ 4 + ‖b‖ ^ 4 - 2 * ‖⟪a, b⟫_𝕜‖ ^ 2 := by
  have hinner_eq : ⟪a, b⟫_𝕜 = ∑ k : Fin n, conj ⟪e k, a⟫_𝕜 * ⟪e k, b⟫_𝕜 := by
    rw [← e.repr.inner_map_map a b, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [e.repr_apply_apply, RCLike.inner_apply, mul_comm]
  have hterm : ∀ k l : Fin n,
      ‖⟪e k, a⟫_𝕜 * conj ⟪e l, a⟫_𝕜 - ⟪e k, b⟫_𝕜 * conj ⟪e l, b⟫_𝕜‖ ^ 2 =
        ‖⟪e k, a⟫_𝕜‖ ^ 2 * ‖⟪e l, a⟫_𝕜‖ ^ 2 + ‖⟪e k, b⟫_𝕜‖ ^ 2 * ‖⟪e l, b⟫_𝕜‖ ^ 2 -
          2 * RCLike.re ((conj ⟪e k, a⟫_𝕜 * ⟪e k, b⟫_𝕜) *
            conj (conj ⟪e l, a⟫_𝕜 * ⟪e l, b⟫_𝕜)) := fun k l ↦ by
    set z := ⟪e k, a⟫_𝕜 * conj ⟪e l, a⟫_𝕜; set w := ⟪e k, b⟫_𝕜 * conj ⟪e l, b⟫_𝕜
    have hsub := norm_sub_sq (𝕜 := 𝕜) z w
    have hre : RCLike.re ⟪z, w⟫_𝕜 =
        RCLike.re ((conj ⟪e k, a⟫_𝕜 * ⟪e k, b⟫_𝕜) * conj (conj ⟪e l, a⟫_𝕜 * ⟪e l, b⟫_𝕜)) := by
      simp only [z, w, RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring_nf
    have hz : ‖z‖ ^ 2 = ‖⟪e k, a⟫_𝕜‖ ^ 2 * ‖⟪e l, a⟫_𝕜‖ ^ 2 := by
      rw [norm_mul, RCLike.norm_conj, mul_pow]
    have hw : ‖w‖ ^ 2 = ‖⟪e k, b⟫_𝕜‖ ^ 2 * ‖⟪e l, b⟫_𝕜‖ ^ 2 := by
      rw [norm_mul, RCLike.norm_conj, mul_pow]
    linarith
  rw [Fintype.sum_prod_type]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, orthonormalBasis_sum_norm_inner_sq]
  have hcross : (∑ k : Fin n, ∑ l : Fin n,
        RCLike.re ((conj ⟪e k, a⟫_𝕜 * ⟪e k, b⟫_𝕜) *
          conj (conj ⟪e l, a⟫_𝕜 * ⟪e l, b⟫_𝕜))) = ‖⟪a, b⟫_𝕜‖ ^ 2 := by
    calc _ = RCLike.re (∑ k : Fin n, ∑ l : Fin n,
              (conj ⟪e k, a⟫_𝕜 * ⟪e k, b⟫_𝕜) * conj (conj ⟪e l, a⟫_𝕜 * ⟪e l, b⟫_𝕜)) := by
            simp only [map_sum]
      _ = RCLike.re (⟪a, b⟫_𝕜 * conj ⟪a, b⟫_𝕜) := by
            congr 1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, hinner_eq]
      _ = ‖⟪a, b⟫_𝕜‖ ^ 2 := by rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hcross]; ring

private lemma phaseDist_sq_mul_norm_sq_add_le (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (a b : E) :
    phaseDist 𝕜 a b ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ 2 * (‖a‖ ^ 4 + ‖b‖ ^ 4 - 2 * ‖⟪a, b⟫_𝕜‖ ^ 2) := by
  have hpd_nonneg : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ‖⟪a, b⟫_𝕜‖ := by
    rw [← phaseDist_sq_eq]; exact sq_nonneg _
  rw [phaseDist_sq_eq]
  nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2), mul_nonneg (norm_nonneg ⟪a, b⟫_𝕜) hpd_nonneg]

/-- Quantitative rank-one Frobenius lower bound
`(1 / 4) * ‖a‖ ^ 2 * phaseDist 𝕜 a b ^ 2 ≤ ‖a a^* - b b^*‖_F ^ 2`. -/
theorem quarter_norm_sq_mul_phaseDist_sq_le_rankOneSub {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 E)
    (a b : E) : (1 / 4 : ℝ) * ‖a‖ ^ 2 * phaseDist 𝕜 a b ^ 2 ≤
      ∑ p : Fin n × Fin n,
        ‖⟪e p.1, a⟫_𝕜 * conj ⟪e p.2, a⟫_𝕜 - ⟪e p.1, b⟫_𝕜 * conj ⟪e p.2, b⟫_𝕜‖ ^ 2 := by
  rw [sum_rankOneSub_norm_sq_eq]
  nlinarith [phaseDist_sq_mul_norm_sq_add_le 𝕜 a b,
    mul_nonneg (sq_nonneg (phaseDist 𝕜 a b)) (sq_nonneg ‖b‖),
    mul_nonneg (sq_nonneg (phaseDist 𝕜 a b)) (sq_nonneg ‖a‖)]

/-- Explicit polynomial stability constant `√(32 * (1 + 4 * (n - 1)))` for `detPhaseRetrievalFrame`
in dimension `n`. -/
def detPhaseRetrievalConst (n : ℕ) : ℝ := √(32 * (1 + 4 * ((n : ℝ) - 1)))

/-- Definitional equation for `PaperLib.InnerProductSpace.detPhaseRetrievalConst`. -/
theorem detPhaseRetrievalConst_def (n : ℕ) :
    detPhaseRetrievalConst n = √(32 * (1 + 4 * ((n : ℝ) - 1))) := by rfl

/-- Strict positivity `0 < detPhaseRetrievalConst n` for `1 ≤ n`. -/
theorem detPhaseRetrievalConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < detPhaseRetrievalConst n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact Real.sqrt_pos.mpr (by linarith)

/-- Square-root dimension bound `detPhaseRetrievalConst n ≤ 8 * √(2 * n)` for `1 ≤ n`. -/
theorem detPhaseRetrievalConst_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    detPhaseRetrievalConst n ≤ 8 * √(2 * (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [detPhaseRetrievalConst_def, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by linarith [hn'])

/-- Linear dimension bound `detPhaseRetrievalConst n ≤ 12 * n` for `1 ≤ n`. -/
theorem detPhaseRetrievalConst_le_linear {n : ℕ} (hn : 1 ≤ n) :
    detPhaseRetrievalConst n ≤ 12 * (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [detPhaseRetrievalConst_def, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 12 * (n : ℝ))]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Quadratic dimension bound `detPhaseRetrievalConst n ≤ 12 * n ^ 2` for `1 ≤ n`. -/
theorem detPhaseRetrievalConst_le_sq {n : ℕ} (hn : 1 ≤ n) :
    detPhaseRetrievalConst n ≤ 12 * (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact (detPhaseRetrievalConst_le_linear hn).trans (by nlinarith [hn'])

private lemma norm_sub_sq_norm_sq_le (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (v a b : E) :
    (‖⟪v, a⟫_𝕜‖ ^ 2 - ‖⟪v, b⟫_𝕜‖ ^ 2) ^ 2 ≤
      2 * ‖v‖ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖⟪v, a⟫_𝕜‖ - ‖⟪v, b⟫_𝕜‖) ^ 2 := by
  set x := ‖⟪v, a⟫_𝕜‖; set y := ‖⟪v, b⟫_𝕜‖
  have hx : x ^ 2 ≤ ‖v‖ ^ 2 * ‖a‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := 𝕜) v a) 2
  have hy : y ^ 2 ≤ ‖v‖ ^ 2 * ‖b‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := 𝕜) v b) 2
  rw [show (x ^ 2 - y ^ 2) ^ 2 = (x + y) ^ 2 * (x - y) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (x - y)]) (sq_nonneg _)

private lemma polarization_re_diff {𝕜 : Type*} [RCLike 𝕜] (u v : 𝕜) :
    ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * RCLike.re (conj u * v) := by
  have h1 := norm_add_sq (𝕜 := 𝕜) u v; have h2 := norm_sub_sq (𝕜 := 𝕜) u v
  simp only [RCLike.inner_apply, mul_comm v (conj u)] at h1 h2; linarith

private lemma polarization_im_diff {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) * RCLike.I = -1) (u v : 𝕜) :
    ‖u - RCLike.I * v‖ ^ 2 - ‖u + RCLike.I * v‖ ^ 2 = 4 * RCLike.im (conj u * v) := by
  have hpol := polarization_re_diff u (-RCLike.I * v)
  rw [show u + -RCLike.I * v = u - RCLike.I * v by ring,
    show u - -RCLike.I * v = u + RCLike.I * v by ring] at hpol
  set z := conj u * v
  have hmul : conj u * (-RCLike.I * v) = (RCLike.im z : 𝕜) - (RCLike.re z : 𝕜) * RCLike.I := by
    calc conj u * (-RCLike.I * v)
        = -RCLike.I * ((RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I) := by
          rw [show conj u * (-RCLike.I * v) = -RCLike.I * z by ring, RCLike.re_add_im z]
      _ = -(RCLike.re z : 𝕜) * RCLike.I - (RCLike.im z : 𝕜) * ((RCLike.I : 𝕜) * RCLike.I) := by ring
      _ = (RCLike.im z : 𝕜) - (RCLike.re z : 𝕜) * RCLike.I := by rw [hI]; ring
  have hre_negI : RCLike.re (conj u * (-RCLike.I * v)) = RCLike.im z := by
    rw [hmul, map_sub, RCLike.ofReal_re, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
      RCLike.I_re]; ring
  linarith

private lemma pair_offDiag_bound {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E) (hn : 1 ≤ n) (a a' : E)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    2 * ‖⟪b p.1.1, a⟫_𝕜 * conj ⟪b p.1.2, a⟫_𝕜 - ⟪b p.1.1, a'⟫_𝕜 * conj ⟪b p.1.2, a'⟫_𝕜‖ ^ 2 ≤
      (1 + 4 * ((n : ℝ) - 1)) * (‖a‖ ^ 2 + ‖a'‖ ^ 2) *
        ∑ j : Fin 4, (‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), a⟫_𝕜‖ -
          ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), a'⟫_𝕜‖) ^ 2 := by
  set C := (1 : ℝ) + 4 * ((n : ℝ) - 1)
  have hnc := norm_detFrameNormFactor_ofReal (𝕜 := 𝕜) hn
  have hcC : detFrameNormFactor n ^ 2 * C = 1 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [detFrameNormFactor_sq hn, inv_mul_cancel₀ (by linarith)]
  set z := conj ⟪b p.1.1, a⟫_𝕜 * ⟪b p.1.2, a⟫_𝕜 - conj ⟪b p.1.1, a'⟫_𝕜 * ⟪b p.1.2, a'⟫_𝕜
  have hz_norm : ‖⟪b p.1.1, a⟫_𝕜 * conj ⟪b p.1.2, a⟫_𝕜 -
      ⟪b p.1.1, a'⟫_𝕜 * conj ⟪b p.1.2, a'⟫_𝕜‖ = ‖z‖ := by
    rw [← RCLike.norm_conj z]; congr 1; simp [z, mul_comm]
  set Rf : Fin 4 → ℝ := fun j ↦ ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), a⟫_𝕜‖ ^ 2 -
    ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), a'⟫_𝕜‖ ^ 2
  have hre : 4 * detFrameNormFactor n ^ 2 * RCLike.re z = Rf 0 - Rf 1 := by
    simp only [Rf, detPhaseRetrievalFrame_inr_zero, detPhaseRetrievalFrame_inr_one,
      inner_smul_left, inner_add_left, inner_sub_left, RCLike.conj_ofReal, norm_mul, hnc, mul_pow]
    rw [show RCLike.re z = RCLike.re (conj ⟪b p.1.1, a⟫_𝕜 * ⟪b p.1.2, a⟫_𝕜) -
      RCLike.re (conj ⟪b p.1.1, a'⟫_𝕜 * ⟪b p.1.2, a'⟫_𝕜) from map_sub _ _ _]
    linear_combination -detFrameNormFactor n ^ 2 * polarization_re_diff ⟪b p.1.1, a⟫_𝕜
      ⟪b p.1.2, a⟫_𝕜 + detFrameNormFactor n ^ 2 * polarization_re_diff ⟪b p.1.1, a'⟫_𝕜
      ⟪b p.1.2, a'⟫_𝕜
  have hre_sq : RCLike.re z ^ 2 ≤ C ^ 2 / 8 * (Rf 0 ^ 2 + Rf 1 ^ 2) := by
    have hmul : 4 * RCLike.re z = C * (Rf 0 - Rf 1) := by
      linear_combination -4 * RCLike.re z * hcC + C * hre
    have hsq : (4 * RCLike.re z) ^ 2 ≤ 2 * C ^ 2 * (Rf 0 ^ 2 + Rf 1 ^ 2) := by
      rw [hmul]; nlinarith [sq_nonneg (C * (Rf 0 + Rf 1))]
    linarith
  have hz_sq_bound : 2 * ‖z‖ ^ 2 ≤ C ^ 2 / 4 * (Rf 0 ^ 2 + Rf 1 ^ 2 + Rf 2 ^ 2 + Rf 3 ^ 2) := by
    rcases rclikePhaseUnit_cases 𝕜 with ⟨hI0, _⟩ | ⟨hI_sq, hunit⟩
    · have hz_eq : (RCLike.re z : 𝕜) = z := by simpa [hI0] using RCLike.re_add_im z
      have hz2 : ‖z‖ ^ 2 = RCLike.re z ^ 2 := by
        rw [(congrArg norm hz_eq.symm).trans (RCLike.norm_ofReal _), sq_abs]
      rw [hz2]; nlinarith [sq_nonneg (C * Rf 2), sq_nonneg (C * Rf 3)]
    · have him : 4 * detFrameNormFactor n ^ 2 * RCLike.im z = Rf 2 - Rf 3 := by
        simp only [Rf, detPhaseRetrievalFrame_inr_two, detPhaseRetrievalFrame_inr_three, hunit,
          inner_smul_left, inner_add_left, inner_sub_left, RCLike.conj_ofReal, RCLike.conj_I,
          neg_mul, ← sub_eq_add_neg, sub_neg_eq_add, norm_mul, hnc, mul_pow]
        rw [show RCLike.im z = RCLike.im (conj ⟪b p.1.1, a⟫_𝕜 * ⟪b p.1.2, a⟫_𝕜) -
          RCLike.im (conj ⟪b p.1.1, a'⟫_𝕜 * ⟪b p.1.2, a'⟫_𝕜) from map_sub _ _ _]
        linear_combination -detFrameNormFactor n ^ 2 * polarization_im_diff hI_sq
          ⟪b p.1.1, a⟫_𝕜 ⟪b p.1.2, a⟫_𝕜 + detFrameNormFactor n ^ 2 * polarization_im_diff hI_sq
          ⟪b p.1.1, a'⟫_𝕜 ⟪b p.1.2, a'⟫_𝕜
      have hmul : 4 * RCLike.im z = C * (Rf 2 - Rf 3) := by
        linear_combination -4 * RCLike.im z * hcC + C * him
      have hsq : (4 * RCLike.im z) ^ 2 ≤ 2 * C ^ 2 * (Rf 2 ^ 2 + Rf 3 ^ 2) := by
        rw [hmul]; nlinarith [sq_nonneg (C * (Rf 2 + Rf 3))]
      have hnorm_sq : ‖z‖ ^ 2 = RCLike.re z ^ 2 + RCLike.im z ^ 2 := by
        simpa [sq] using RCLike.norm_sq_eq_def (z := z)
      linarith
  have horth : ⟪b p.1.1, b p.1.2⟫_𝕜 = 0 := b.orthonormal.2 p.2.ne
  have hunit_orth : ∀ u : 𝕜, ‖u‖ = 1 →
      ‖(detFrameNormFactor n : 𝕜) • (b p.1.1 + u • b p.1.2)‖ ^ 2 = 2 * detFrameNormFactor n ^ 2 :=
    fun u hu ↦ by
      rw [norm_smul, hnc, mul_pow, norm_add_sq (𝕜 := 𝕜), inner_smul_right, norm_smul, hu,
        b.orthonormal.1, b.orthonormal.1, horth, mul_zero, map_zero]; ring
  have hpsi_norm : ∀ j : Fin 4,
      ‖detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j))‖ ^ 2 = 2 * detFrameNormFactor n ^ 2 := fun j ↦ by
    fin_cases j <;> dsimp only [detPhaseRetrievalFrame]
    · simpa using hunit_orth 1 norm_one
    · simpa [sub_eq_add_neg] using hunit_orth (-1) (by simp)
    · exact hunit_orth (rclikePhaseUnit 𝕜) (norm_rclikePhaseUnit 𝕜)
    · simpa [sub_eq_add_neg, neg_smul] using hunit_orth (-rclikePhaseUnit 𝕜) (by simp)
  have hRf_bound : ∀ j : Fin 4, C ^ 2 / 4 * Rf j ^ 2 ≤ C * (‖a‖ ^ 2 + ‖a'‖ ^ 2) *
      (‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), a⟫_𝕜‖ -
        ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), a'⟫_𝕜‖) ^ 2 := fun j ↦ by
    have hns := norm_sub_sq_norm_sq_le 𝕜 (detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j))) a a'
    rw [hpsi_norm j] at hns
    refine (mul_le_mul_of_nonneg_left hns (by positivity : (0 : ℝ) ≤ C ^ 2 / 4)).trans_eq ?_
    linear_combination C * (‖a‖ ^ 2 + ‖a'‖ ^ 2) *
      (‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), a⟫_𝕜‖ -
        ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), a'⟫_𝕜‖) ^ 2 * hcC
  rw [hz_norm, Fin.sum_univ_four]
  linarith [hRf_bound 0, hRf_bound 1, hRf_bound 2, hRf_bound 3]

/-- Global stable phase retrieval for `detPhaseRetrievalFrame 𝕜 b` on `Set.univ` with explicit
stability constant `detPhaseRetrievalConst n = √(32 * (1 + 4 * (n - 1)))` (`1 ≤ n`). -/
theorem doesStablePhaseRetrievalOn_detPhaseRetrievalFrame {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (hn : 1 ≤ n) : DoesStablePhaseRetrievalOn 𝕜 (detPhaseRetrievalFrame 𝕜 b) Set.univ
      (detPhaseRetrievalConst n) := by
  refine doesStablePhaseRetrievalOn_iff.mpr
    ⟨detPhaseRetrievalConst_pos hn, fun a _ a' _ ↦ ⟨Summable.of_finite, ?_⟩⟩
  by_cases hnorm : ‖a‖ ^ 2 + ‖a'‖ ^ 2 = 0
  · have ha0 : a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖a'‖]) (sq_nonneg _)))
    have ha'0 : a' = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖a‖]) (sq_nonneg _)))
    subst ha0 ha'0; simp
  have hpos : 0 < ‖a‖ ^ 2 + ‖a'‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnorm)
  set C := (1 : ℝ) + 4 * ((n : ℝ) - 1)
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hC_pos : 0 < C := by linarith
  have hnc := norm_detFrameNormFactor_ofReal (𝕜 := 𝕜) hn
  have hcC : detFrameNormFactor n ^ 2 * C = 1 := by
    rw [detFrameNormFactor_sq hn, inv_mul_cancel₀ hC_pos.ne']
  have hsym_M : ∀ k l : Fin n,
      ‖⟪b k, a⟫_𝕜 * conj ⟪b l, a⟫_𝕜 - ⟪b k, a'⟫_𝕜 * conj ⟪b l, a'⟫_𝕜‖ ^ 2 =
        ‖⟪b l, a⟫_𝕜 * conj ⟪b k, a⟫_𝕜 - ⟪b l, a'⟫_𝕜 * conj ⟪b k, a'⟫_𝕜‖ ^ 2 := fun k l ↦ by
    rw [← RCLike.norm_conj (⟪b k, a⟫_𝕜 * conj ⟪b l, a⟫_𝕜 - ⟪b k, a'⟫_𝕜 * conj ⟪b l, a'⟫_𝕜)]
    congr 2; simp [mul_comm]
  have hfro_split : ‖a‖ ^ 4 + ‖a'‖ ^ 4 - 2 * ‖⟪a, a'⟫_𝕜‖ ^ 2 =
      (∑ k : Fin n, (‖⟪b k, a⟫_𝕜‖ ^ 2 - ‖⟪b k, a'⟫_𝕜‖ ^ 2) ^ 2) +
        2 * ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          ‖⟪b p.1.1, a⟫_𝕜 * conj ⟪b p.1.2, a⟫_𝕜 - ⟪b p.1.1, a'⟫_𝕜 * conj ⟪b p.1.2, a'⟫_𝕜‖ ^ 2 := by
    rw [← sum_rankOneSub_norm_sq_eq b a a', sum_prod_eq_sum_diag_add_two_sum_lt _ hsym_M]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub, RCLike.norm_ofReal,
      sq_abs]
  have hdiag_bound : ∀ k : Fin n, (‖⟪b k, a⟫_𝕜‖ ^ 2 - ‖⟪b k, a'⟫_𝕜‖ ^ 2) ^ 2 ≤
      2 * C * (‖a‖ ^ 2 + ‖a'‖ ^ 2) * (‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inl k), a⟫_𝕜‖ -
        ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inl k), a'⟫_𝕜‖) ^ 2 := fun k ↦ by
    have hns := norm_sub_sq_norm_sq_le 𝕜 (detPhaseRetrievalFrame 𝕜 b (Sum.inl k)) a a'
    rw [show ‖detPhaseRetrievalFrame 𝕜 b (Sum.inl k)‖ ^ 2 = detFrameNormFactor n ^ 2 by
      rw [detPhaseRetrievalFrame_inl, norm_smul, hnc, b.orthonormal.1, mul_one],
      show (‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inl k), a⟫_𝕜‖ ^ 2 -
        ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inl k), a'⟫_𝕜‖ ^ 2) ^ 2 =
        detFrameNormFactor n ^ 4 * (‖⟪b k, a⟫_𝕜‖ ^ 2 - ‖⟪b k, a'⟫_𝕜‖ ^ 2) ^ 2 by
        simp only [detPhaseRetrievalFrame_inl, inner_smul_left, RCLike.conj_ofReal, norm_mul, hnc,
          mul_pow]; ring] at hns
    have hc4 : C ^ 2 * detFrameNormFactor n ^ 4 = 1 := by
      linear_combination (detFrameNormFactor n ^ 2 * C + 1) * hcC
    have hc2 : C ^ 2 * detFrameNormFactor n ^ 2 = C := by linear_combination C * hcC
    refine (by rw [← mul_assoc, hc4, one_mul] : _ = C ^ 2 * _).le.trans <|
      (mul_le_mul_of_nonneg_left hns (sq_nonneg C)).trans_eq ?_
    linear_combination (2 * (‖a‖ ^ 2 + ‖a'‖ ^ 2) *
      (‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inl k), a⟫_𝕜‖ -
        ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inl k), a'⟫_𝕜‖) ^ 2) * hc2
  have hfrob_le : ‖a‖ ^ 4 + ‖a'‖ ^ 4 - 2 * ‖⟪a, a'⟫_𝕜‖ ^ 2 ≤
      2 * C * (‖a‖ ^ 2 + ‖a'‖ ^ 2) * ∑' idx : DetFrameIdx n,
        (‖⟪detPhaseRetrievalFrame 𝕜 b idx, a⟫_𝕜‖ -
          ‖⟪detPhaseRetrievalFrame 𝕜 b idx, a'⟫_𝕜‖) ^ 2 := by
    rw [hfro_split, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hd : (∑ k : Fin n, (‖⟪b k, a⟫_𝕜‖ ^ 2 - ‖⟪b k, a'⟫_𝕜‖ ^ 2) ^ 2) ≤
        2 * C * (‖a‖ ^ 2 + ‖a'‖ ^ 2) * ∑ k : Fin n,
          (‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inl k), a⟫_𝕜‖ -
            ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inl k), a'⟫_𝕜‖) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hdiag_bound k
    have ho : 2 * (∑ p : {p : Fin n × Fin n // p.1 < p.2},
          ‖⟪b p.1.1, a⟫_𝕜 * conj ⟪b p.1.2, a⟫_𝕜 - ⟪b p.1.1, a'⟫_𝕜 * conj ⟪b p.1.2, a'⟫_𝕜‖ ^ 2) ≤
        2 * C * (‖a‖ ^ 2 + ‖a'‖ ^ 2) * ∑ p : {p : Fin n × Fin n // p.1 < p.2}, ∑ j : Fin 4,
          (‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), a⟫_𝕜‖ -
            ‖⟪detPhaseRetrievalFrame 𝕜 b (Sum.inr (p, j)), a'⟫_𝕜‖) ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun p _ ↦ pair_offDiag_bound b hn a a' p).trans ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_right (by nlinarith)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hpd := phaseDist_sq_mul_norm_sq_add_le 𝕜 a a'
  set S := ∑' idx : DetFrameIdx n,
    (‖⟪detPhaseRetrievalFrame 𝕜 b idx, a⟫_𝕜‖ - ‖⟪detPhaseRetrievalFrame 𝕜 b idx, a'⟫_𝕜‖) ^ 2
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  have h4C : phaseDist 𝕜 a a' ^ 2 ≤ 4 * C * S := le_of_mul_le_mul_right (by linarith) hpos
  have hconst_sq : detPhaseRetrievalConst n ^ 2 = 32 * C := by
    rw [detPhaseRetrievalConst_def, Real.sq_sqrt (by positivity)]
  rw [hconst_sq]; nlinarith [mul_nonneg hC_pos.le hS_nonneg]

/-- `detPhaseRetrievalFrame 𝕜 b` does phase retrieval on `E` for `1 ≤ n`. -/
theorem doesPhaseRetrieval_detPhaseRetrievalFrame {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E) (hn : 1 ≤ n) :
    DoesPhaseRetrieval 𝕜 (detPhaseRetrievalFrame 𝕜 b) :=
  (doesStablePhaseRetrievalOn_detPhaseRetrievalFrame b hn).doesPhaseRetrieval

/-- Sharp `Θ(√n)` lower bound on the stability constant of `detPhaseRetrievalFrame ℂ b` (`2 ≤ n`):
any stability constant `C` on `Set.univ` satisfies `√((1 + 4 * (n - 1)) / 2) ≤ C`. -/
theorem le_of_doesStablePhaseRetrievalOn_detPhaseRetrievalFrame {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (hn : 2 ≤ n) {C : ℝ}
    (hC : DoesStablePhaseRetrievalOn ℂ (detPhaseRetrievalFrame ℂ b) Set.univ C) :
    √(((1 : ℝ) + 4 * ((n : ℝ) - 1)) / 2) ≤ C := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hlt01 : i₀ < i₁ := by simp [i₀, i₁]
  have hb := orthonormal_iff_ite.mp b.orthonormal
  let a : E := b i₀ + b i₁; let a' : E := b i₀ - b i₁
  have hpd_sq : phaseDist ℂ a a' ^ 2 = 4 := by
    have horth_aa' : ⟪a, a'⟫_ℂ = 0 := by
      simp [a, a', inner_add_left, inner_sub_right, hb, hlt01.ne, hlt01.ne']
    rw [phaseDist_orthogonal horth_aa', norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
      b.orthonormal.1, b.orthonormal.1, b.orthonormal.2 hlt01.ne, map_zero]; ring
  have hnc := norm_detFrameNormFactor_ofReal (𝕜 := ℂ) (n := n) (by omega)
  have hbk_eq : ∀ k : Fin n, ‖⟪b k, a⟫_ℂ‖ = ‖⟪b k, a'⟫_ℂ‖ := fun k ↦ by
    by_cases hk0 : k = i₀
    · subst hk0; simp [a, a', inner_add_right, inner_sub_right, hb, hlt01.ne]
    · by_cases hk1 : k = i₁
      · subst hk1; simp [a, a', inner_add_right, inner_sub_right, hb, hlt01.ne']
      · simp [a, a', inner_add_right, inner_sub_right, hb, hk0, hk1]
  let p₀ : {p : Fin n × Fin n // p.1 < p.2} := ⟨(i₀, i₁), hlt01⟩
  have hp_other : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, p ≠ p₀ → ∀ j : Fin 4,
      ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p, j)), a⟫_ℂ‖ =
        ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p, j)), a'⟫_ℂ‖ := fun p hp j ↦ by
    have hnot_both : ¬ (p.1.1.1 = 0 ∧ p.1.2.1 = 1) := fun ⟨h1, h2⟩ ↦
      hp (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
    have hp2_ne0 : p.1.2 ≠ i₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀] at hv; omega
    have hp2_ne1 : p.1.2 ≠ i₁ := fun h ↦ by
      have hv := congrArg Fin.val h; have := p.2; dsimp [i₁] at hv; omega
    have h2a : ⟪b p.1.2, a⟫_ℂ = 0 := by simp [a, inner_add_right, hb, hp2_ne0, hp2_ne1]
    have h2a' : ⟪b p.1.2, a'⟫_ℂ = 0 := by simp [a', inner_sub_right, hb, hp2_ne0, hp2_ne1]
    have hunit : ∀ u : ℂ,
        ‖⟪(detFrameNormFactor n : ℂ) • (b p.1.1 + u • b p.1.2), a⟫_ℂ‖ =
          ‖⟪(detFrameNormFactor n : ℂ) • (b p.1.1 + u • b p.1.2), a'⟫_ℂ‖ := fun u ↦ by
      rw [inner_smul_left, inner_smul_left, inner_add_left, inner_add_left, inner_smul_left,
        inner_smul_left, h2a, h2a', mul_zero, add_zero, add_zero, norm_mul, norm_mul, hbk_eq p.1.1]
    fin_cases j <;> dsimp only [detPhaseRetrievalFrame]
    · simpa using hunit 1
    · simpa [sub_eq_add_neg] using hunit (-1)
    · exact hunit (rclikePhaseUnit ℂ)
    · simpa [sub_eq_add_neg, neg_smul] using hunit (-rclikePhaseUnit ℂ)
  have hp₀_sum : (∑ j : Fin 4, (‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p₀, j)), a⟫_ℂ‖ -
        ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p₀, j)), a'⟫_ℂ‖) ^ 2) =
      8 * detFrameNormFactor n ^ 2 := by
    rw [Fin.sum_univ_four]
    have hconj1 : ‖(1 : ℂ) - Complex.I‖ = ‖(1 : ℂ) + Complex.I‖ := by
      rw [← RCLike.norm_conj ((1 : ℂ) + Complex.I)]; congr 1; rw [map_add, map_one, Complex.conj_I]
      ring
    have hin_u : ∀ u : ℂ, ⟪b i₀ + u • b i₁, a⟫_ℂ = 1 + conj u ∧
        ⟪b i₀ + u • b i₁, a'⟫_ℂ = 1 - conj u := fun u ↦ by
      dsimp only [a, a']; constructor
      · rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
          hb, hb, hb, hb]; simp [hlt01.ne, hlt01.ne']
      · rw [inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
          hb, hb, hb, hb]; simp [hlt01.ne, hlt01.ne']; ring
    have h0a : ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p₀, 0)), a⟫_ℂ‖ =
        2 * detFrameNormFactor n := by
      rw [detPhaseRetrievalFrame_inr_zero, inner_smul_left, norm_mul, RCLike.norm_conj, hnc]
      change detFrameNormFactor n * ‖⟪b i₀ + b i₁, a⟫_ℂ‖ = _
      have h := (hin_u 1).1; simp only [one_smul, map_one] at h; rw [h]; norm_num; ring
    have h0a' : ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p₀, 0)), a'⟫_ℂ‖ = 0 := by
      rw [detPhaseRetrievalFrame_inr_zero, inner_smul_left, norm_mul]
      change _ * ‖⟪b i₀ + b i₁, a'⟫_ℂ‖ = 0
      have h := (hin_u 1).2; simp only [one_smul, map_one, sub_self] at h
      rw [h, norm_zero, mul_zero]
    have h1a : ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p₀, 1)), a⟫_ℂ‖ = 0 := by
      rw [detPhaseRetrievalFrame_inr_one, inner_smul_left, norm_mul]
      change _ * ‖⟪b i₀ - b i₁, a⟫_ℂ‖ = 0
      have h := (hin_u (-1)).1; simp only [neg_one_smul, ← sub_eq_add_neg, map_neg, map_one,
        sub_self] at h; rw [h, norm_zero, mul_zero]
    have h1a' : ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p₀, 1)), a'⟫_ℂ‖ =
        2 * detFrameNormFactor n := by
      rw [detPhaseRetrievalFrame_inr_one, inner_smul_left, norm_mul, RCLike.norm_conj, hnc]
      change detFrameNormFactor n * ‖⟪b i₀ - b i₁, a'⟫_ℂ‖ = _
      have h := (hin_u (-1)).2; simp only [neg_one_smul, ← sub_eq_add_neg, map_neg, map_one,
        sub_neg_eq_add] at h; rw [h]; norm_num; ring
    have h2_eq : ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p₀, 2)), a⟫_ℂ‖ =
        ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p₀, 2)), a'⟫_ℂ‖ := by
      rw [detPhaseRetrievalFrame_inr_two, rclikePhaseUnit_complex, inner_smul_left,
        inner_smul_left, norm_mul, norm_mul]
      change _ * ‖⟪b i₀ + Complex.I • b i₁, a⟫_ℂ‖ = _ * ‖⟪b i₀ + Complex.I • b i₁, a'⟫_ℂ‖
      rw [(hin_u Complex.I).1, (hin_u Complex.I).2, Complex.conj_I, ← sub_eq_add_neg,
        sub_neg_eq_add, hconj1]
    have h3_eq : ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p₀, 3)), a⟫_ℂ‖ =
        ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inr (p₀, 3)), a'⟫_ℂ‖ := by
      rw [detPhaseRetrievalFrame_inr_three, rclikePhaseUnit_complex, inner_smul_left,
        inner_smul_left, norm_mul, norm_mul]
      change _ * ‖⟪b i₀ - Complex.I • b i₁, a⟫_ℂ‖ = _ * ‖⟪b i₀ - Complex.I • b i₁, a'⟫_ℂ‖
      have h31 := (hin_u (-Complex.I)).1; have h32 := (hin_u (-Complex.I)).2
      simp only [neg_smul, ← sub_eq_add_neg, map_neg, Complex.conj_I, neg_neg] at h31 h32
      rw [h31, h32, hconj1]
    rw [h0a, h0a', h1a, h1a', h2_eq, h3_eq]; ring
  have htsum : (∑' idx : DetFrameIdx n, (‖⟪detPhaseRetrievalFrame ℂ b idx, a⟫_ℂ‖ -
        ‖⟪detPhaseRetrievalFrame ℂ b idx, a'⟫_ℂ‖) ^ 2) = 8 * detFrameNormFactor n ^ 2 := by
    rw [tsum_fintype, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hinl : (∑ k : Fin n, (‖⟪detPhaseRetrievalFrame ℂ b (Sum.inl k), a⟫_ℂ‖ -
        ‖⟪detPhaseRetrievalFrame ℂ b (Sum.inl k), a'⟫_ℂ‖) ^ 2) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [detPhaseRetrievalFrame_inl, inner_smul_left, inner_smul_left, norm_mul, norm_mul,
          hbk_eq k, sub_self, sq, mul_zero]
    rw [hinl, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀), hp₀_sum,
      Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hp_other p (Finset.ne_of_mem_erase hp) j, sub_self, sq, mul_zero], add_zero]
  have hle := hC.phaseDist_sq_le (Set.mem_univ a) (Set.mem_univ a')
  rw [hpd_sq, htsum, detFrameNormFactor_sq (by omega)] at hle
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hden_pos : 0 < (1 : ℝ) + 4 * ((n : ℝ) - 1) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hle hden_pos.le
  rw [show C ^ 2 * (8 * ((1 : ℝ) + 4 * ((n : ℝ) - 1))⁻¹) * ((1 : ℝ) + 4 * ((n : ℝ) - 1)) =
    8 * C ^ 2 * (((1 : ℝ) + 4 * ((n : ℝ) - 1))⁻¹ * ((1 : ℝ) + 4 * ((n : ℝ) - 1))) by ring,
    inv_mul_cancel₀ hden_pos.ne', mul_one] at hmul
  rw [← Real.sqrt_sq hC.pos.le]; exact Real.sqrt_le_sqrt (by linarith)

/-- Every finite-dimensional nontrivial inner product space `E` over `𝕜` admits a finite Parseval
frame doing global stable phase retrieval with constant `detPhaseRetrievalConst (finrank 𝕜 E)`. -/
theorem exists_parsevalFrame_stablePhaseRetrieval_of_finiteDimensional
    {𝕜 : Type*} [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [Nontrivial E] :
    ∃ (N : ℕ) (x : Fin N → E), IsParsevalFrame 𝕜 x ∧
      DoesStablePhaseRetrievalOn 𝕜 x Set.univ (detPhaseRetrievalConst (Module.finrank 𝕜 E)) := by
  have hn : 1 ≤ Module.finrank 𝕜 E := Module.finrank_pos
  let b := stdOrthonormalBasis 𝕜 E
  let σ := (Fintype.equivFin (DetFrameIdx (Module.finrank 𝕜 E))).symm
  refine ⟨Fintype.card (DetFrameIdx (Module.finrank 𝕜 E)), detPhaseRetrievalFrame 𝕜 b ∘ σ, ?_, ?_⟩
  · rw [isParsevalFrame_iff, isHilbertFrame_comp_equiv_iff, ← isParsevalFrame_iff]
    exact isParsevalFrame_detPhaseRetrievalFrame b hn
  · rw [doesStablePhaseRetrievalOn_comp_equiv_iff]
    exact doesStablePhaseRetrievalOn_detPhaseRetrievalFrame b hn

end DeterministicParsevalFrame

/-! ### Finite-dimensional `ℂ²` and infinite-dimensional `ℓ²(ℕ, 𝕜)` benchmark witnesses -/

section Witnesses

/-- `detPhaseRetrievalFrame ℂ (EuclideanSpace.basisFun (Fin 2) ℂ)` is Parseval on `ℂ²`. -/
theorem isParsevalFrame_detPhaseRetrievalFrame_complexFinTwo :
    IsParsevalFrame ℂ (detPhaseRetrievalFrame ℂ (EuclideanSpace.basisFun (Fin 2) ℂ)) :=
  isParsevalFrame_detPhaseRetrievalFrame (EuclideanSpace.basisFun (Fin 2) ℂ) (by decide)

/-- `detPhaseRetrievalFrame ℂ (EuclideanSpace.basisFun (Fin 2) ℂ)` does global `4 * √10`-stable
phase retrieval on `EuclideanSpace ℂ (Fin 2)`. -/
theorem doesStablePhaseRetrievalOn_detPhaseRetrievalFrame_complexFinTwo :
    DoesStablePhaseRetrievalOn ℂ
      (detPhaseRetrievalFrame ℂ (EuclideanSpace.basisFun (Fin 2) ℂ)) Set.univ (4 * √10) := by
  have h := doesStablePhaseRetrievalOn_detPhaseRetrievalFrame
    (EuclideanSpace.basisFun (Fin 2) ℂ) (by decide)
  rwa [detPhaseRetrievalConst_def,
    show (32 : ℝ) * (1 + 4 * (((2 : ℕ) : ℝ) - 1)) = 4 ^ 2 * 10 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h

/-- Four-vector Parseval frame `{e₀, e₁, e₀ + e₁, e₀ - e₁} / √3` on `EuclideanSpace ℂ (Fin 2)`
omitting the imaginary interferometric pairs `e₀ ± i e₁`. -/
def realPairParsevalFrame : Fin 4 → EuclideanSpace ℂ (Fin 2)
  | 0 => ((√3)⁻¹ : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ 0
  | 1 => ((√3)⁻¹ : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ 1
  | 2 => ((√3)⁻¹ : ℂ) • (EuclideanSpace.basisFun (Fin 2) ℂ 0 + EuclideanSpace.basisFun (Fin 2) ℂ 1)
  | 3 => ((√3)⁻¹ : ℂ) • (EuclideanSpace.basisFun (Fin 2) ℂ 0 - EuclideanSpace.basisFun (Fin 2) ℂ 1)

/-- `realPairParsevalFrame` is a Parseval frame on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isParsevalFrame_realPairParsevalFrame : IsParsevalFrame ℂ realPairParsevalFrame := by
  refine isParsevalFrame_iff.mpr
    (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩)
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hs3 : ‖((√3)⁻¹ : ℂ)‖ ^ 2 = (1 / 3 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), inv_pow,
      Real.sq_sqrt (by positivity), one_div]
  have hsum : (∑' i : Fin 4, ‖⟪realPairParsevalFrame i, x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_four]
    simp only [realPairParsevalFrame, inner_smul_left, inner_add_left, inner_sub_left, norm_mul,
      RCLike.norm_conj, mul_pow, hs3]
    have hp : ‖⟪b 0, x⟫_ℂ + ⟪b 1, x⟫_ℂ‖ ^ 2 + ‖⟪b 0, x⟫_ℂ - ⟪b 1, x⟫_ℂ‖ ^ 2 =
        2 * (‖⟪b 0, x⟫_ℂ‖ ^ 2 + ‖⟪b 1, x⟫_ℂ‖ ^ 2) := by
      simpa [sq] using parallelogram_law_with_norm ℂ ⟪b 0, x⟫_ℂ ⟪b 1, x⟫_ℂ
    have hnorm := orthonormalBasis_sum_norm_inner_sq b x
    rw [Fin.sum_univ_two] at hnorm
    change 1 / 3 * ‖⟪b 0, x⟫_ℂ‖ ^ 2 + 1 / 3 * ‖⟪b 1, x⟫_ℂ‖ ^ 2 +
        1 / 3 * ‖⟪b 0, x⟫_ℂ + ⟪b 1, x⟫_ℂ‖ ^ 2 + 1 / 3 * ‖⟪b 0, x⟫_ℂ - ⟪b 1, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2
    linarith
  exact ⟨by simpa using hsum.ge, by simpa using hsum.le⟩

/-- Omitting the imaginary pairs `e₀ ± i e₁` destroys phase retrieval over `ℂ`:
`realPairParsevalFrame` fails `DoesPhaseRetrieval ℂ`, witnessed on `e₀ + i e₁` and `e₀ - i e₁`. -/
theorem not_doesPhaseRetrieval_realPairParsevalFrame :
    ¬ DoesPhaseRetrieval ℂ realPairParsevalFrame := by
  intro hpr
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have h00 : ⟪b 0, b 0⟫_ℂ = 1 := by simp [b]
  have h11 : ⟪b 1, b 1⟫_ℂ = 1 := by simp [b]
  have h01 : ⟪b 0, b 1⟫_ℂ = 0 := b.orthonormal.2 (by decide)
  have h10 : ⟪b 1, b 0⟫_ℂ = 0 := b.orthonormal.2 (by decide)
  let u := b 0 + Complex.I • b 1; let v := b 0 - Complex.I • b 1
  have hconj1 : ‖(1 : ℂ) + Complex.I‖ = ‖(1 : ℂ) - Complex.I‖ := by
    rw [← RCLike.norm_conj ((1 : ℂ) + Complex.I)]; congr 1; rw [map_add, map_one, Complex.conj_I]
    ring
  obtain ⟨α, _, hα⟩ := doesPhaseRetrieval_iff.mp hpr u v fun i ↦ by
    fin_cases i <;> dsimp only [realPairParsevalFrame] <;>
      rw [inner_smul_left, inner_smul_left, norm_mul, norm_mul] <;>
      change _ * ‖⟪_, u⟫_ℂ‖ = _ * ‖⟪_, v⟫_ℂ‖
    · rw [show ⟪b 0, u⟫_ℂ = 1 by dsimp [u]; rw [inner_add_right, inner_smul_right, h00, h01]; ring,
        show ⟪b 0, v⟫_ℂ = 1 by dsimp [v]; rw [inner_sub_right, inner_smul_right, h00, h01]; ring]
    · rw [show ⟪b 1, u⟫_ℂ = Complex.I by
          dsimp [u]; rw [inner_add_right, inner_smul_right, h10, h11]; ring,
        show ⟪b 1, v⟫_ℂ = -Complex.I by
          dsimp [v]; rw [inner_sub_right, inner_smul_right, h10, h11]; ring, norm_neg]
    · rw [show ⟪b 0 + b 1, u⟫_ℂ = 1 + Complex.I by
          dsimp [u]; rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right,
            inner_smul_right, h00, h01, h10, h11]; ring,
        show ⟪b 0 + b 1, v⟫_ℂ = 1 - Complex.I by
          dsimp [v]; rw [inner_add_left, inner_sub_right, inner_sub_right, inner_smul_right,
            inner_smul_right, h00, h01, h10, h11]; ring, hconj1]
    · rw [show ⟪b 0 - b 1, u⟫_ℂ = 1 - Complex.I by
          dsimp [u]; rw [inner_sub_left, inner_add_right, inner_add_right, inner_smul_right,
            inner_smul_right, h00, h01, h10, h11]; ring,
        show ⟪b 0 - b 1, v⟫_ℂ = 1 + Complex.I by
          dsimp [v]; rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right,
            inner_smul_right, h00, h01, h10, h11]; ring, hconj1]
  have h0 : (1 : ℂ) = α := by
    have hin := congrArg (fun x ↦ ⟪b 0, x⟫_ℂ) hα; dsimp only [u, v] at hin
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right,
      h00, h01] at hin; linear_combination hin
  have h1 : Complex.I = -(α * Complex.I) := by
    have hin := congrArg (fun x ↦ ⟪b 1, x⟫_ℂ) hα; dsimp only [u, v] at hin
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right,
      h10, h11] at hin; linear_combination hin
  rw [← h0, one_mul] at h1
  exact Complex.I_ne_zero ((mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * Complex.I = 0))
    |>.resolve_left two_ne_zero)

/-! #### Infinite-dimensional `ℓ²(ℕ, 𝕜)` benchmark -/

section LpBenchmark

variable (𝕜 : Type*) [RCLike 𝕜]

private abbrev lpStdVec (k : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 k 1

private lemma inner_lpStdVec (k : ℕ) (f : lp (fun _ : ℕ ↦ 𝕜) 2) : ⟪lpStdVec 𝕜 k, f⟫_𝕜 = f k := by
  simp [lpStdVec, lp.inner_single_left]

/-- Nested `(m + 1)`-dimensional coordinate prefix subspaces `span 𝕜 {e₀, …, e_m}` in `ℓ²(ℕ, 𝕜)`. -/
def lpPrefixSubspace (m : ℕ) : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  Submodule.span 𝕜 (lpStdVec 𝕜 '' ↑(Finset.range (m + 1)))

instance instFiniteDimensionalLpPrefixSubspace (m : ℕ) :
    FiniteDimensional 𝕜 ↥(lpPrefixSubspace 𝕜 m) :=
  FiniteDimensional.span_of_finite 𝕜 ((Finset.range (m + 1)).finite_toSet.image _)

private lemma orthonormal_lpStdVec : Orthonormal 𝕜 (lpStdVec 𝕜) :=
  ⟨fun k ↦ by simp [lpStdVec], fun i j hij ↦ by
    simp [lpStdVec, lp.inner_single_left, lp.single_apply, hij.symm]⟩

private lemma finrank_lpPrefixSubspace (m : ℕ) :
    Module.finrank 𝕜 ↥(lpPrefixSubspace 𝕜 m) = m + 1 := by
  rw [lpPrefixSubspace,
    (orthonormal_lpStdVec 𝕜).isRieszSequence.finrank_span_image_eq_card (Finset.range (m + 1)),
    Finset.card_range]

private def lpPrefixBasis (m : ℕ) : OrthonormalBasis (Fin (m + 1)) 𝕜 ↥(lpPrefixSubspace 𝕜 m) :=
  (stdOrthonormalBasis 𝕜 ↥(lpPrefixSubspace 𝕜 m)).reindex (finCongr (finrank_lpPrefixSubspace 𝕜 m))

/-- Explicit dyadically weighted `(1 / 2, 1)`-Hilbert frame on `ℓ²(ℕ, 𝕜)` combining `2^{-1/2} e_k`
with dyadically damped copies `2^{-(m+2)/2} Ψ_{m+1}` of `detPhaseRetrievalFrame` on
`lpPrefixSubspace 𝕜 m`. -/
def lpBenchmarkFrame : (ℕ ⊕ Σ m : ℕ, DetFrameIdx (m + 1)) → lp (fun _ : ℕ ↦ 𝕜) 2
  | Sum.inl k => ((√2)⁻¹ : 𝕜) • lpStdVec 𝕜 k
  | Sum.inr ⟨m, idx⟩ => ((((√2) ^ (m + 2))⁻¹ : ℝ) : 𝕜) •
      (lpPrefixSubspace 𝕜 m).subtype (detPhaseRetrievalFrame 𝕜 (lpPrefixBasis 𝕜 m) idx)

/-- Subspace stability sequence `G m := (√2) ^ (m + 2) * detPhaseRetrievalConst (m + 1)`. -/
def lpBenchmarkStabilitySeq (m : ℕ) : ℝ := (√2) ^ (m + 2) * detPhaseRetrievalConst (m + 1)

private lemma dyadicWeight_sq (r : ℕ) : (((√2) ^ r)⁻¹) ^ 2 = (1 / 2 : ℝ) ^ r := by
  rw [inv_pow, ← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by positivity), ← inv_pow, one_div]

private lemma starProjection_lpPrefixSubspace_eq (m : ℕ) (f : lp (fun _ : ℕ ↦ 𝕜) 2) :
    (lpPrefixSubspace 𝕜 m).starProjection f =
      ∑ k ∈ Finset.range (m + 1), (f k) • lpStdVec 𝕜 k := by
  set p := ∑ k ∈ Finset.range (m + 1), (f k) • lpStdVec 𝕜 k
  have hp_mem : p ∈ lpPrefixSubspace 𝕜 m :=
    Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have he := orthonormal_iff_ite.mp (orthonormal_lpStdVec 𝕜)
  have horth_gen : ∀ u ∈ lpPrefixSubspace 𝕜 m, ⟪u, f - p⟫_𝕜 = 0 := by
    refine fun u hu ↦ Submodule.span_induction (fun v hv ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    obtain ⟨k, hk, rfl⟩ := hv; rw [inner_sub_right, inner_lpStdVec]
    have hpk : ⟪lpStdVec 𝕜 k, p⟫_𝕜 = f k := by
      simp only [p, inner_sum, inner_smul_right, he]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun hnk ↦ (hnk hk).elim)]
      simp
    rw [hpk, sub_self]
  set q := (lpPrefixSubspace 𝕜 m).starProjection f
  have hdiff_mem : q - p ∈ lpPrefixSubspace 𝕜 m :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem (lpPrefixSubspace 𝕜 m) f) hp_mem
  have hq_orth := inner_eq_zero_symm.mp
    (Submodule.starProjection_inner_eq_zero f (q - p) hdiff_mem)
  have heq : q - p = (f - p) - (f - q) := by abel
  have hself : ⟪q - p, q - p⟫_𝕜 = 0 := by
    calc ⟪q - p, q - p⟫_𝕜 = ⟪q - p, (f - p) - (f - q)⟫_𝕜 := by rw [← heq]
      _ = 0 := by rw [inner_sub_right, horth_gen (q - p) hdiff_mem, hq_orth, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private lemma coord_starProjection_lpPrefixSubspace (m k : ℕ) (f : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ((lpPrefixSubspace 𝕜 m).starProjection f : ℕ → 𝕜) k = if k < m + 1 then f k else 0 := by
  have he := orthonormal_iff_ite.mp (orthonormal_lpStdVec 𝕜)
  rw [← inner_lpStdVec 𝕜 k, starProjection_lpPrefixSubspace_eq]
  simp only [inner_sum, inner_smul_right, he]
  by_cases hk : k < m + 1
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
      (fun hnk ↦ (hnk (Finset.mem_range.mpr hk)).elim)]; simp
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hne : k ≠ j := by have := Finset.mem_range.mp hj; omega
      simp [hne]

private lemma norm_inner_lpBenchmarkFrame_inr (m : ℕ) (idx : DetFrameIdx (m + 1))
    (f : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖⟪lpBenchmarkFrame 𝕜 (Sum.inr ⟨m, idx⟩), f⟫_𝕜‖ = ((√2) ^ (m + 2))⁻¹ *
      ‖⟪detPhaseRetrievalFrame 𝕜 (lpPrefixBasis 𝕜 m) idx,
        ⟨(lpPrefixSubspace 𝕜 m).starProjection f,
          Submodule.starProjection_apply_mem (lpPrefixSubspace 𝕜 m) f⟩⟫_𝕜‖ := by
  set v := detPhaseRetrievalFrame 𝕜 (lpPrefixBasis 𝕜 m) idx
  have horth := inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero f v.1 v.2)
  rw [inner_sub_right, sub_eq_zero] at horth
  rw [lpBenchmarkFrame, Submodule.subtype_apply, inner_smul_left, norm_mul, RCLike.norm_conj,
    RCLike.norm_ofReal, abs_of_pos (by positivity), horth]; rfl

/-- `lpBenchmarkFrame 𝕜` is a `(1 / 2, 1)`-Hilbert frame on `ℓ²(ℕ, 𝕜)`. -/
theorem isHilbertFrame_lpBenchmarkFrame : IsHilbertFrame 𝕜 (lpBenchmarkFrame 𝕜) (1 / 2) 1 := by
  refine isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun f ↦ ?_⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  let g : (ℕ ⊕ Σ m : ℕ, DetFrameIdx (m + 1)) → ℝ := fun i ↦ ‖⟪lpBenchmarkFrame 𝕜 i, f⟫_𝕜‖ ^ 2
  have hsing_sum : Summable (g ∘ Sum.inl) ∧ (∑' k : ℕ, g (Sum.inl k)) = (1 / 2) * ‖f‖ ^ 2 := by
    have hterm : ∀ k : ℕ, g (Sum.inl k) = (1 / 2) * ‖f k‖ ^ 2 := fun k ↦ by
      dsimp only [g]
      rw [lpBenchmarkFrame, inner_smul_left, inner_lpStdVec, norm_mul, RCLike.norm_conj, norm_inv,
        RCLike.norm_ofReal, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), mul_pow, inv_pow,
        Real.sq_sqrt (by positivity), one_div]
    have hlp_hs : HasSum (fun k : ℕ ↦ ‖f k‖ ^ 2) (‖f‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) f
    exact ⟨by change Summable fun k ↦ g (Sum.inl k); simp_rw [hterm]
              exact hlp_hs.summable.mul_left _,
      by simp_rw [hterm]; rw [tsum_mul_left, hlp_hs.tsum_eq]⟩
  have hblock_eq : ∀ m : ℕ, (∑ idx : DetFrameIdx (m + 1), g (Sum.inr ⟨m, idx⟩)) =
      (1 / 2 : ℝ) ^ (m + 2) * ‖(lpPrefixSubspace 𝕜 m).starProjection f‖ ^ 2 := fun m ↦ by
    have hpf := (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp
      (isParsevalFrame_detPhaseRetrievalFrame (lpPrefixBasis 𝕜 m) (Nat.succ_pos m)))).2.2
      ⟨(lpPrefixSubspace 𝕜 m).starProjection f,
        Submodule.starProjection_apply_mem (lpPrefixSubspace 𝕜 m) f⟩
    rw [tsum_fintype, one_mul] at hpf; dsimp only [g]
    simp_rw [norm_inner_lpBenchmarkFrame_inr, mul_pow, dyadicWeight_sq, ← Finset.mul_sum,
      le_antisymm hpf.2.2 hpf.2.1]; rfl
  have hproj_le : ∀ m : ℕ, ‖(lpPrefixSubspace 𝕜 m).starProjection f‖ ^ 2 ≤ ‖f‖ ^ 2 := fun m ↦
    pow_le_pow_left₀ (norm_nonneg _) ((lpPrefixSubspace 𝕜 m).norm_starProjection_apply_le f) 2
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2) * ‖f‖ ^ 2) ∧
      (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2) * ‖f‖ ^ 2) = (1 / 2) * ‖f‖ ^ 2 := by
    rw [show (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2) * ‖f‖ ^ 2) =
      fun m : ℕ ↦ ((1 / 4 : ℝ) * ‖f‖ ^ 2) * (1 / 2 : ℝ) ^ m by ext m; ring]
    exact ⟨summable_geometric_two.mul_left _, by rw [tsum_mul_left, tsum_geometric_two]; ring⟩
  have hblock_sum : Summable (fun m : ℕ ↦ ∑ idx : DetFrameIdx (m + 1), g (Sum.inr ⟨m, idx⟩)) :=
    hgeom.1.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun m ↦ by
      rw [hblock_eq m]; exact mul_le_mul_of_nonneg_left (hproj_le m) (by positivity)
  have hsigma_sum : Summable (fun p : Σ m : ℕ, DetFrameIdx (m + 1) ↦ g (Sum.inr p)) :=
    (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
      ⟨fun _ ↦ Summable.of_finite, by simpa [tsum_fintype] using hblock_sum⟩
  refine ⟨Summable.sum g hsing_sum.1 hsigma_sum, ?_, ?_⟩
  · rw [Summable.tsum_sum (f := g) hsing_sum.1 hsigma_sum, hsing_sum.2]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ sq_nonneg _)
  · rw [Summable.tsum_sum (f := g) hsing_sum.1 hsigma_sum, hsing_sum.2,
      hsigma_sum.tsum_sigma' fun _ ↦ Summable.of_finite]
    simp_rw [tsum_fintype]
    linarith [hgeom.2, hblock_sum.tsum_le_tsum (fun m ↦ by
      rw [hblock_eq m]; exact mul_le_mul_of_nonneg_left (hproj_le m) (by positivity)) hgeom.1]

/-- On each prefix subspace `lpPrefixSubspace 𝕜 m`, `lpBenchmarkFrame 𝕜` does stable phase
retrieval with stability constant `lpBenchmarkStabilitySeq m`. -/
theorem doesStablePhaseRetrievalOn_lpBenchmarkFrame (m : ℕ) :
    DoesStablePhaseRetrievalOn 𝕜 (lpBenchmarkFrame 𝕜) (lpPrefixSubspace 𝕜 m : Set _)
      (lpBenchmarkStabilitySeq m) := by
  have hB := (isHilbertFrame_lpBenchmarkFrame 𝕜).isBesselFamily
  refine doesStablePhaseRetrievalOn_iff.mpr
    ⟨mul_pos (by positivity) (detPhaseRetrievalConst_pos (Nat.succ_pos m)), fun f hf g hg ↦
      ⟨IsBesselFamily.summable_sq_sub_norm_inner hB f g, ?_⟩⟩
  have hdet_le := (doesStablePhaseRetrievalOn_detPhaseRetrievalFrame (lpPrefixBasis 𝕜 m)
    (Nat.succ_pos m)).phaseDist_sq_le (Set.mem_univ (⟨f, hf⟩ : ↥(lpPrefixSubspace 𝕜 m)))
    (Set.mem_univ ⟨g, hg⟩)
  rw [(phaseDist_linearIsometry (lpPrefixSubspace 𝕜 m).subtypeₗᵢ ⟨f, hf⟩ ⟨g, hg⟩).symm,
    tsum_fintype] at hdet_le
  let emb : DetFrameIdx (m + 1) ↪ (ℕ ⊕ Σ k : ℕ, DetFrameIdx (k + 1)) :=
    ⟨fun idx ↦ Sum.inr ⟨m, idx⟩, fun _ _ h ↦ by
      injection h with h'; exact eq_of_heq (Sigma.mk.inj h').2⟩
  have hterm : ∀ idx : DetFrameIdx (m + 1),
      (‖⟪lpBenchmarkFrame 𝕜 (emb idx), f⟫_𝕜‖ - ‖⟪lpBenchmarkFrame 𝕜 (emb idx), g⟫_𝕜‖) ^ 2 =
        (1 / 2 : ℝ) ^ (m + 2) *
          (‖⟪detPhaseRetrievalFrame 𝕜 (lpPrefixBasis 𝕜 m) idx, ⟨f, hf⟩⟫_𝕜‖ -
            ‖⟪detPhaseRetrievalFrame 𝕜 (lpPrefixBasis 𝕜 m) idx, ⟨g, hg⟩⟫_𝕜‖) ^ 2 := fun idx ↦ by
    change (‖⟪lpBenchmarkFrame 𝕜 (Sum.inr ⟨m, idx⟩), f⟫_𝕜‖ -
      ‖⟪lpBenchmarkFrame 𝕜 (Sum.inr ⟨m, idx⟩), g⟫_𝕜‖) ^ 2 = _
    rw [norm_inner_lpBenchmarkFrame_inr, norm_inner_lpBenchmarkFrame_inr,
      show (⟨(lpPrefixSubspace 𝕜 m).starProjection f, _⟩ : ↥(lpPrefixSubspace 𝕜 m)) = ⟨f, hf⟩ from
        Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hf),
      show (⟨(lpPrefixSubspace 𝕜 m).starProjection g, _⟩ : ↥(lpPrefixSubspace 𝕜 m)) = ⟨g, hg⟩ from
        Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hg),
      ← mul_sub, mul_pow, dyadicWeight_sq]
  have hsub_sum : ((1 / 2 : ℝ) ^ (m + 2)) * (∑ idx : DetFrameIdx (m + 1),
        (‖⟪detPhaseRetrievalFrame 𝕜 (lpPrefixBasis 𝕜 m) idx, ⟨f, hf⟩⟫_𝕜‖ -
          ‖⟪detPhaseRetrievalFrame 𝕜 (lpPrefixBasis 𝕜 m) idx, ⟨g, hg⟩⟫_𝕜‖) ^ 2) ≤
      ∑' i, (‖⟪lpBenchmarkFrame 𝕜 i, f⟫_𝕜‖ - ‖⟪lpBenchmarkFrame 𝕜 i, g⟫_𝕜‖) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun idx _ ↦ hterm idx,
      ← Finset.sum_map Finset.univ emb (fun i ↦
        (‖⟪lpBenchmarkFrame 𝕜 i, f⟫_𝕜‖ - ‖⟪lpBenchmarkFrame 𝕜 i, g⟫_𝕜‖) ^ 2)]
    exact (IsBesselFamily.summable_sq_sub_norm_inner hB f g).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hcancel : lpBenchmarkStabilitySeq m ^ 2 * (1 / 2 : ℝ) ^ (m + 2) =
      detPhaseRetrievalConst (m + 1) ^ 2 := by
    rw [lpBenchmarkStabilitySeq, mul_pow, ← dyadicWeight_sq]; field_simp
  exact (by rwa [← mul_assoc, hcancel] : phaseDist 𝕜 f g ^ 2 ≤ _).trans
    (mul_le_mul_of_nonneg_left hsub_sum (sq_nonneg _))

/-- Monotonicity of `lpBenchmarkStabilitySeq`. -/
theorem monotone_lpBenchmarkStabilitySeq : Monotone lpBenchmarkStabilitySeq := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  have hs2 : (1 : ℝ) ≤ √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact mul_le_mul (pow_le_pow_right₀ hs2 (by omega))
    (by rw [detPhaseRetrievalConst_def, detPhaseRetrievalConst_def]
        exact Real.sqrt_le_sqrt (by push_cast; linarith))
    (detPhaseRetrievalConst_pos (Nat.succ_pos m)).le (by positivity)

/-- Divergence `lpBenchmarkStabilitySeq m → ∞` as `m → ∞`. -/
theorem tendsto_lpBenchmarkStabilitySeq : Tendsto lpBenchmarkStabilitySeq atTop atTop := by
  have hs2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine tendsto_atTop_mono (fun m ↦ ?_) (tendsto_pow_atTop_atTop_of_one_lt hs2)
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hc_ge : (1 : ℝ) ≤ detPhaseRetrievalConst (m + 1) := by
    rw [← Real.sqrt_one, detPhaseRetrievalConst_def]
    exact Real.sqrt_le_sqrt (by push_cast; linarith [hm])
  exact (pow_le_pow_right₀ hs2.le (by omega)).trans
    ((mul_one ((√2) ^ (m + 2))).symm.le.trans (mul_le_mul_of_nonneg_left hc_ge (by positivity)))

/-- Concrete specialization of `ccd_holder_stability` to `lpBenchmarkFrame 𝕜` on `ℓ²(ℕ, 𝕜)`. -/
theorem ccd_holder_stability_lpBenchmarkFrame {γ R : ℝ} (hγ : 1 < γ) (hR : 0 < R) :
    ∀ f ∈ ccdApproxSet 𝕜 (lpPrefixSubspace 𝕜) lpBenchmarkStabilitySeq γ R,
    ∀ g ∈ ccdApproxSet 𝕜 (lpPrefixSubspace 𝕜) lpBenchmarkStabilitySeq γ R,
      phaseDist 𝕜 f g ≤ ccdConstant 1 R γ (lpBenchmarkStabilitySeq 0) * (‖f‖ + ‖g‖) ^ (1 / γ) *
        ‖IsBesselFamily.phaseMeasurement (isHilbertFrame_lpBenchmarkFrame 𝕜).isBesselFamily f -
          IsBesselFamily.phaseMeasurement (isHilbertFrame_lpBenchmarkFrame 𝕜).isBesselFamily g‖ ^
          ((γ - 1) / γ) :=
  ccd_holder_stability (isHilbertFrame_lpBenchmarkFrame 𝕜) monotone_lpBenchmarkStabilitySeq
    tendsto_lpBenchmarkStabilitySeq (doesStablePhaseRetrievalOn_lpBenchmarkFrame 𝕜) hγ hR

/-- Non-vacuity of `ccdApproxSet` on `ℓ²(ℕ, 𝕜)`: for every `γ > 1` and `R > 0`, there exists
`f ∈ ccdApproxSet 𝕜 (lpPrefixSubspace 𝕜) lpBenchmarkStabilitySeq γ R` outside every finite prefix
subspace (`∀ m, f ∉ lpPrefixSubspace 𝕜 m`). -/
theorem exists_infinite_support_mem_ccdApproxSet_lpBenchmark {γ R : ℝ} (hγ : 1 < γ) (hR : 0 < R) :
    ∃ f ∈ ccdApproxSet 𝕜 (lpPrefixSubspace 𝕜) lpBenchmarkStabilitySeq γ R,
      ∀ m : ℕ, f ∉ lpPrefixSubspace 𝕜 m := by
  have hG_pos : ∀ k : ℕ, 0 < lpBenchmarkStabilitySeq k := fun k ↦
    mul_pos (by positivity) (detPhaseRetrievalConst_pos (Nat.succ_pos k))
  have hG_step : ∀ m n : ℕ,
      (√2) ^ n * lpBenchmarkStabilitySeq m ≤ lpBenchmarkStabilitySeq (m + n) := fun m n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        have hc : detPhaseRetrievalConst (m + n + 1) ≤ detPhaseRetrievalConst (m + n + 2) := by
          rw [detPhaseRetrievalConst_def, detPhaseRetrievalConst_def]
          exact Real.sqrt_le_sqrt (by push_cast; linarith)
        have hstep1 : √2 * lpBenchmarkStabilitySeq (m + n) ≤
            lpBenchmarkStabilitySeq (m + n + 1) := by
          dsimp only [lpBenchmarkStabilitySeq]; rw [show √2 * ((√2) ^ (m + n + 2) *
            detPhaseRetrievalConst (m + n + 1)) = (√2) ^ (m + n + 3) *
            detPhaseRetrievalConst (m + n + 1) by rw [pow_succ']; ring]
          exact mul_le_mul_of_nonneg_left hc (by positivity)
        exact (by rw [pow_succ', mul_assoc] : (√2) ^ (n + 1) * _ = _).le.trans <|
          (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg 2)).trans
            (by simpa [add_assoc] using hstep1)
  have hrpow_decay : ∀ m n : ℕ, (lpBenchmarkStabilitySeq (m + n) ^ (-γ)) ^ 2 ≤
      (1 / 2 : ℝ) ^ n * (lpBenchmarkStabilitySeq m ^ (-γ)) ^ 2 := fun m n ↦ by
    have hs2_ge : (1 : ℝ) ≤ (√2) ^ n := one_le_pow₀ (by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (hG_pos m))
      (hG_step m n) (by linarith : -γ ≤ 0)
    have h2 : ((√2) ^ n * lpBenchmarkStabilitySeq m) ^ (-γ) ≤
        ((√2) ^ n) ^ (-1 : ℝ) * lpBenchmarkStabilitySeq m ^ (-γ) := by
      rw [Real.mul_rpow (by positivity) (hG_pos m).le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs2_ge (by linarith))
        (Real.rpow_nonneg (hG_pos m).le _)
    refine (pow_le_pow_left₀ (Real.rpow_nonneg (hG_pos (m + n)).le _) (h1.trans h2) 2).trans_eq ?_
    rw [mul_pow, Real.rpow_neg_one, dyadicWeight_sq]
  let c : ℕ → 𝕜 := fun k ↦ match k with
    | 0 => 1
    | j + 1 => ((R / √2 * lpBenchmarkStabilitySeq (j + 1) ^ (-γ) : ℝ) : 𝕜)
  have hc_norm_sq : ∀ j : ℕ,
      ‖c (j + 1)‖ ^ 2 = R ^ 2 / 2 * (lpBenchmarkStabilitySeq (j + 1) ^ (-γ)) ^ 2 := fun j ↦ by
    have hpos_val : 0 ≤ R / √2 * lpBenchmarkStabilitySeq (j + 1) ^ (-γ) := by
      positivity [(hG_pos (j + 1)).le]
    simp only [c, RCLike.norm_ofReal, abs_of_nonneg hpos_val, mul_pow, div_pow]
    rw [Real.sq_sqrt (by positivity)]
  have hsum_tail : ∀ m : ℕ, Summable (fun n : ℕ ↦ ‖c (m + 1 + n)‖ ^ 2) ∧
      (∑' n : ℕ, ‖c (m + 1 + n)‖ ^ 2) ≤
        (lpBenchmarkStabilitySeq (m + 1) ^ (-γ) * R) ^ 2 := fun m ↦ by
    have hmaj : Summable (fun n : ℕ ↦
        (R ^ 2 / 2 * (lpBenchmarkStabilitySeq (m + 1) ^ (-γ)) ^ 2) * (1 / 2 : ℝ) ^ n) :=
      summable_geometric_two.mul_left _
    have hterm_le : ∀ n : ℕ, ‖c (m + 1 + n)‖ ^ 2 ≤
        (R ^ 2 / 2 * (lpBenchmarkStabilitySeq (m + 1) ^ (-γ)) ^ 2) * (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [show m + 1 + n = (m + n) + 1 by omega, hc_norm_sq (m + n),
        show m + n + 1 = (m + 1) + n by omega]
      exact (mul_le_mul_of_nonneg_left (hrpow_decay (m + 1) n) (by positivity)).trans_eq (by ring)
    have hs := hmaj.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le
    exact ⟨hs, (hs.tsum_le_tsum hterm_le hmaj).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_two]; ring)⟩
  have hsum_c : Summable (fun k : ℕ ↦ ‖c k‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]; simpa [Nat.add_comm] using (hsum_tail 0).1
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  let f : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨c, memℓp_gen (by simpa [h2, Real.rpow_two] using hsum_c)⟩
  have hf_norm_ge : 1 ≤ ‖f‖ := by
    simpa [f, c] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) f 0
  refine ⟨f, mem_ccdApproxSet_iff.mpr fun m ↦ ?_, fun m hmem ↦ ?_⟩
  · have hrem_coord : ∀ k : ℕ,
        ((f - (lpPrefixSubspace 𝕜 m).starProjection f : lp (fun _ : ℕ ↦ 𝕜) 2) : ℕ → 𝕜) k =
          if k < m + 1 then 0 else c k := fun k ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, coord_starProjection_lpPrefixSubspace]
      by_cases hk : k < m + 1 <;> simp [hk, f]
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
      (f - (lpPrefixSubspace 𝕜 m).starProjection f)
    rw [h2] at hn
    have hsq : ‖f - (lpPrefixSubspace 𝕜 m).starProjection f‖ ^ 2 =
        ∑' k : ℕ, ‖((f - (lpPrefixSubspace 𝕜 m).starProjection f : lp _ 2) : ℕ → 𝕜) k‖ ^ 2 := by
      simpa [Real.rpow_two] using hn
    have hsum_rem : Summable (fun k : ℕ ↦
        ‖((f - (lpPrefixSubspace 𝕜 m).starProjection f : lp _ 2) : ℕ → 𝕜) k‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using
        (lp.memℓp (f - (lpPrefixSubspace 𝕜 m).starProjection f)).summable (by rw [h2]; positivity)
    have hinit : (∑ k ∈ Finset.range (m + 1),
        ‖((f - (lpPrefixSubspace 𝕜 m).starProjection f : lp _ 2) : ℕ → 𝕜) k‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hlt := Finset.mem_range.mp hk; simp [hrem_coord k, hlt]
    have htail_eq : (∑' n : ℕ, ‖((f - (lpPrefixSubspace 𝕜 m).starProjection f : lp _ 2) : ℕ → 𝕜)
        (n + (m + 1))‖ ^ 2) = ∑' n : ℕ, ‖c (m + 1 + n)‖ ^ 2 :=
      tsum_congr fun n ↦ by
        have hge : ¬ (m + 1 + n < m + 1) := by omega
        rw [Nat.add_comm n (m + 1), hrem_coord (m + 1 + n)]; simp [hge]
    rw [← hsum_rem.sum_add_tsum_nat_add (m + 1), hinit, zero_add, htail_eq] at hsq
    have hle1 : lpBenchmarkStabilitySeq (m + 1) ^ (-γ) * R ≤
        lpBenchmarkStabilitySeq (m + 1) ^ (-γ) * R * ‖f‖ :=
      le_mul_of_one_le_right
        (mul_nonneg (Real.rpow_nonneg (hG_pos (m + 1)).le (-γ)) hR.le) hf_norm_ge
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hG_pos (m + 1)).le _) hR.le) (norm_nonneg f))).mp
      (hsq ▸ (hsum_tail m).2.trans
        (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (hG_pos (m + 1)).le _) hR.le) hle1 2))
  · have hcoord := coord_starProjection_lpPrefixSubspace 𝕜 m (m + 1) f
    have hge : ¬ (m + 1 < m + 1) := by omega
    rw [Submodule.starProjection_eq_self_iff.mpr hmem] at hcoord
    simp only [hge, ↓reduceIte] at hcoord
    have hpos_c : 0 < R / √2 * lpBenchmarkStabilitySeq (m + 1) ^ (-γ) :=
      mul_pos (div_pos hR (Real.sqrt_pos.mpr (by positivity)))
        (Real.rpow_pos_of_pos (hG_pos (m + 1)) _)
    have hnorm0 : ‖(f : ℕ → 𝕜) (m + 1)‖ = 0 := by rw [hcoord, norm_zero]
    simp only [f, c, RCLike.norm_ofReal, abs_of_pos hpos_c] at hnorm0; linarith

/-- Despite satisfying Cahill–Casazza–Daubechies Hölder stability on every approximation cone
`ccdApproxSet`, `lpBenchmarkFrame 𝕜` fails global Lipschitz stable phase retrieval on `Set.univ`. -/
theorem not_doesStablePhaseRetrievalOn_univ_lpBenchmarkFrame (C : ℝ) :
    ¬ DoesStablePhaseRetrievalOn 𝕜 (lpBenchmarkFrame 𝕜) Set.univ C := by
  intro hstab
  obtain ⟨m, hm⟩ := exists_nat_gt (C ^ 2)
  let fm := lpStdVec 𝕜 (m + 1) + lpStdVec 𝕜 (m + 2)
  let gm := lpStdVec 𝕜 (m + 1) - lpStdVec 𝕜 (m + 2)
  have he := orthonormal_iff_ite.mp (orthonormal_lpStdVec 𝕜)
  have hne12 : m + 1 ≠ m + 2 := by omega
  have hpd_sq : phaseDist 𝕜 fm gm ^ 2 = 4 := by
    have horth_fg : ⟪fm, gm⟫_𝕜 = 0 := by simp [fm, gm, inner_add_left, inner_sub_right, he]
    rw [phaseDist_orthogonal horth_fg, norm_add_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜),
      (orthonormal_lpStdVec 𝕜).1, (orthonormal_lpStdVec 𝕜).1,
      (orthonormal_lpStdVec 𝕜).2 hne12, map_zero]; ring
  have hB := (isHilbertFrame_lpBenchmarkFrame 𝕜).isBesselFamily
  let d : (ℕ ⊕ Σ j : ℕ, DetFrameIdx (j + 1)) → ℝ :=
    fun i ↦ (‖⟪lpBenchmarkFrame 𝕜 i, fm⟫_𝕜‖ - ‖⟪lpBenchmarkFrame 𝕜 i, gm⟫_𝕜‖) ^ 2
  have hsing_zero : ∀ k : ℕ, d (Sum.inl k) = 0 := fun k ↦ by
    have hnorm_eq : ‖⟪lpStdVec 𝕜 k, fm⟫_𝕜‖ = ‖⟪lpStdVec 𝕜 k, gm⟫_𝕜‖ := by
      by_cases hk1 : k = m + 1
      · subst hk1; simp [fm, gm, inner_add_right, inner_sub_right, he]
      · by_cases hk2 : k = m + 2
        · subst hk2; simp [fm, gm, inner_add_right, inner_sub_right, he]
        · simp [fm, gm, inner_add_right, inner_sub_right, he, hk1, hk2]
    dsimp only [d]; rw [lpBenchmarkFrame, inner_smul_left, inner_smul_left, norm_mul, norm_mul,
      hnorm_eq, sub_self, sq, mul_zero]
  have hblock_bound : ∀ j : ℕ, (∑ idx : DetFrameIdx (j + 1), d (Sum.inr ⟨j, idx⟩)) ≤
      if j < m + 1 then 0 else (1 / 2 : ℝ) ^ j := fun j ↦ by
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceIte]
      have hzero : ∀ v : lp (fun _ : ℕ ↦ 𝕜) 2, (∀ k < j + 1, v k = 0) →
          (lpPrefixSubspace 𝕜 j).starProjection v = 0 := fun v hv ↦ by
        ext k; rw [coord_starProjection_lpPrefixSubspace]
        by_cases hk : k < j + 1 <;> simp [hk, hv]
      have hpf0 := hzero fm fun k hk ↦ by
        simp [fm, lpStdVec, lp.single_apply, show k ≠ m + 1 by omega, show k ≠ m + 2 by omega]
      have hpg0 := hzero gm fun k hk ↦ by
        simp [gm, lpStdVec, lp.single_apply, show k ≠ m + 1 by omega, show k ≠ m + 2 by omega]
      refine le_of_eq (Finset.sum_eq_zero fun idx _ ↦ ?_); dsimp only [d]
      rw [norm_inner_lpBenchmarkFrame_inr, norm_inner_lpBenchmarkFrame_inr,
        show (⟨(lpPrefixSubspace 𝕜 j).starProjection fm, _⟩ : ↥(lpPrefixSubspace 𝕜 j)) = 0 from
          Subtype.ext hpf0,
        show (⟨(lpPrefixSubspace 𝕜 j).starProjection gm, _⟩ : ↥(lpPrefixSubspace 𝕜 j)) = 0 from
          Subtype.ext hpg0, inner_zero_right, norm_zero, mul_zero, sub_self, sq, mul_zero]
    · simp only [hj, ↓reduceIte]
      have hpB := (isParsevalFrame_iff.mp (isParsevalFrame_detPhaseRetrievalFrame
        (lpPrefixBasis 𝕜 j) (Nat.succ_pos j))).isBesselFamily
      let pf : ↥(lpPrefixSubspace 𝕜 j) := ⟨(lpPrefixSubspace 𝕜 j).starProjection fm,
        Submodule.starProjection_apply_mem (lpPrefixSubspace 𝕜 j) fm⟩
      let pg : ↥(lpPrefixSubspace 𝕜 j) := ⟨(lpPrefixSubspace 𝕜 j).starProjection gm,
        Submodule.starProjection_apply_mem (lpPrefixSubspace 𝕜 j) gm⟩
      dsimp only [d]; simp_rw [norm_inner_lpBenchmarkFrame_inr, ← mul_sub, mul_pow, dyadicWeight_sq,
        ← Finset.mul_sum]
      have hmeas_le : (∑ idx : DetFrameIdx (j + 1),
          (‖⟪detPhaseRetrievalFrame 𝕜 (lpPrefixBasis 𝕜 j) idx, pf⟫_𝕜‖ -
            ‖⟪detPhaseRetrievalFrame 𝕜 (lpPrefixBasis 𝕜 j) idx, pg⟫_𝕜‖) ^ 2) ≤ 4 := by
        rw [← tsum_fintype (L :=
          .unconditional _), ← IsBesselFamily.norm_sub_phaseMeasurement_sq hpB]
        have h1 := IsBesselFamily.norm_sub_phaseMeasurement_le hpB pf pg; rw [Real.sqrt_one,
          one_mul] at h1
        have h2 : ‖pf - pg‖ ≤ ‖fm - gm‖ := by
          change ‖(lpPrefixSubspace 𝕜 j).starProjection fm -
            (lpPrefixSubspace 𝕜 j).starProjection gm‖ ≤ _
          rw [← map_sub]; exact (lpPrefixSubspace 𝕜 j).norm_starProjection_apply_le (fm - gm)
        have hdiff_sq : ‖fm - gm‖ ^ 2 = 4 := by
          rw [show fm - gm = (2 : 𝕜) • lpStdVec 𝕜 (m + 2) by
            dsimp only [fm, gm]; rw [add_sub_sub_cancel, ← two_smul 𝕜 (lpStdVec 𝕜 (m + 2))],
            norm_smul, RCLike.norm_ofNat, (orthonormal_lpStdVec 𝕜).1]; norm_num
        exact (pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2).trans_eq hdiff_sq
      exact (mul_le_mul_of_nonneg_left hmeas_le (by positivity)).trans_eq (by ring)
  have hsum_all : Summable d := IsBesselFamily.summable_sq_sub_norm_inner hB fm gm
  have hsing_s : Summable (fun k : ℕ ↦ d (Sum.inl k)) := hsum_all.comp_injective Sum.inl_injective
  have hsigma_s : Summable (fun p : Σ j : ℕ, DetFrameIdx (j + 1) ↦ d (Sum.inr p)) :=
    hsum_all.comp_injective Sum.inr_injective
  have hblock_s : Summable (fun j : ℕ ↦ ∑ idx : DetFrameIdx (j + 1), d (Sum.inr ⟨j, idx⟩)) := by
    simpa [tsum_fintype] using ((summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mp hsigma_s).2
  have hmaj_s : Summable (fun j : ℕ ↦ if j < m + 1 then (0 : ℝ) else (1 / 2 : ℝ) ^ j) :=
    summable_geometric_two.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by by_cases hj : j < m + 1 <;> simp [hj])
  have htsum_le : (∑' i, d i) ≤ (1 / 2 : ℝ) ^ m := by
    rw [Summable.tsum_sum (f := d) hsing_s hsigma_s, show (∑' k : ℕ, d (Sum.inl k)) = 0 by
      simp [hsing_zero], zero_add, hsigma_s.tsum_sigma' fun _ ↦ Summable.of_finite]
    simp_rw [tsum_fintype]; refine (hblock_s.tsum_le_tsum hblock_bound hmaj_s).trans_eq ?_
    rw [← hmaj_s.sum_add_tsum_nat_add (m + 1), Finset.sum_eq_zero fun j hj ↦ by
      have hlt := Finset.mem_range.mp hj; simp [hlt], zero_add,
      show (fun n : ℕ ↦ if n + (m + 1) < m + 1 then (0 : ℝ) else (1 / 2 : ℝ) ^ (n + (m + 1))) =
        fun n : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n by
        ext n; have hge : ¬ (n + (m + 1) < m + 1) := by omega
        simp only [hge, ↓reduceIte]; ring,
      tsum_mul_left, tsum_geometric_two]; ring
  have hle := hstab.phaseDist_sq_le (Set.mem_univ fm) (Set.mem_univ gm)
  rw [hpd_sq] at hle
  have hmul_pow := mul_le_mul_of_nonneg_right
    (hle.trans (mul_le_mul_of_nonneg_left htsum_le (sq_nonneg C)))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
  rw [mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one] at hmul_pow
  have hpow_ge : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  nlinarith [h1]

end LpBenchmark

end Witnesses

end

end PaperLib.InnerProductSpace
