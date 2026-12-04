module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedEnsemble
import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedEdgeProof

/-!
# Johnstone--BBP Spiked Sample Covariance Edge Universality and Optimal Rank-One Shrinkage

This module formalizes the Johnstone--Baik--Ben Arous--Péché (BBP) soft-edge universality and
spiked phase-transition theory for high-dimensional sample covariance matrices on top of the
canonical `SpikedSampleCovariance` and `RandomMatrixUniversality` infrastructure:

1. Under standard Lean axioms, spiked sample covariance matrices (`spikedSampleCov`), sorted top
   eigenvalues and
   canonical eigenvectors (`spikedTopEigenvalue`, `spikedTopEigenvector`), soft-edge Airy-scale
   rescaling (`bbpRescaledTopEigenvalue`), asymptotic unit eigenvector sequences
   (`IsAsymptoticUnitEigenvectorSeq`), and exact finite-sample Frobenius excess-loss identities
   (`gavishDonoho_excessLoss_eq_sq`, `sInf_frobenius_norm_sq_spikedCovariance_sub_Ici`),
   re-exported via `SpikedEnsemble`.
2. The canonical unified theorem `johnstone_bbp_spiked_edge_universality` covering
   Johnstone (2001), Baik--Ben Arous--Péché (2005), Baik--Silverstein (2006), Paul (2007),
   Bao--Pan--Zhou (2015), and Bloemendal--Knowles--Yau--Yin (2016) for real (`β = 1`, `TW₁`) and
   complex (`β = 2`, `TW₂`) spiked sample covariance ensembles.
3. Proved consequences: unspiked and subcritical Tracy--Widom edge limits, the unified rank-one
   BBP limit, and the flagship Gavish--Donoho--Nadakuditi optimal rank-one Frobenius shrinkage
   theorems across all positive spike regimes (including at the critical threshold `θ = √γ`).
4. Base-case (under standard Lean axioms) witnesses (`spikedSampleCov_one_by_one_base_case`,
   `gavishDonoho_excessLoss_eq_sq`, `isAsymptoticUnitEigenvectorSeq_eigenvectorBasis`) and
   sharpness counterexamples (`not_isAsymptoticUnitEigenvectorSeq_zero`,
   `subcritical_vs_supercritical_bbp_separation`).

## Main declarations

* Under standard Lean axioms, spiked sample covariance and eigenvector API (re-exported from
  `SpikedEnsemble`):
  `spikedSampleCov`, `spikedSampleCov_def`, `posSemidef_spikedSampleCov`,
  `isHermitian_spikedSampleCov`, `spikedSampleCov_zero_rank`,
  `spikedSampleCov_rank_one_anisotropic`, `spikedSampleCov_rank_one_eq`, `spikedTopEigenvalue`,
  `spikedTopEigenvalue_def`, `spikedTopEigenvalue_of_lt`, `spikedTopEigenvalue_of_ge`,
  `spikedTopEigenvector`, `spikedTopEigenvector_def`, `norm_spikedTopEigenvector`,
  `toEuclideanLin_spikedTopEigenvector`, `bbpRescaledTopEigenvalue`,
  `bbpRescaledTopEigenvalue_def`, `bbpRescaledTopEigenvalue_of_pos`,
  `IsAsymptoticUnitEigenvectorSeq`, `isAsymptoticUnitEigenvectorSeq_iff`,
  `eventually_lt_pDim_of_tendsto_ratio`, `isAsymptoticUnitEigenvectorSeq_eigenvectorBasis`,
  `not_isAsymptoticUnitEigenvectorSeq_zero`, `norm_star_dotProduct_eq_norm_inner`,
  `gavishDonoho_excessLoss_eq_sq`, `sInf_frobenius_norm_sq_spikedCovariance_sub_Ici`.
* Main theorem: `johnstone_bbp_spiked_edge_universality`.
* Proved consequences: `johnstone_unspiked_tracy_widom_real`,
  `johnstone_unspiked_tracy_widom_complex`, `bbp_subcritical_tracy_widom_real`,
  `bbp_subcritical_tracy_widom_complex`, `bbp_rank_one_top_eigenvalue_and_alignment`,
  `ae_tendsto_gavishDonohoOracleShrinker`, `ae_tendsto_gavishDonohoDataShrinker`,
  `ae_tendsto_gavishDonohoShrinker_diff`, `ae_tendsto_gavishDonohoExcessLoss`,
  `ae_tendsto_gavishDonohoExcessLoss_sInf`.
* Base-case (under standard Lean axioms) witnesses & sharpness counterexamples:
  `spikedSampleCov_one_by_one_base_case`,
  `subcritical_vs_supercritical_bbp_separation`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius NNReal

namespace ProbabilityTheory

/-! ### Main theorem: Johnstone--BBP spiked sample covariance edge universality -/

/-- **Johnstone--Baik--Ben Arous--Péché spiked sample covariance edge universality and phase
transition** (Johnstone 2001; Baik--Ben Arous--Péché 2005; Baik--Silverstein 2006; Paul 2007;
Bao--Pan--Zhou 2015; Bloemendal--Knowles--Yau--Yin 2016): for a real (`β = 1`) or complex
(`β = 2`) sample covariance data ensemble `X_n` with `p_n / n → γ > 0`, eventually orthonormal
deterministic spike directions `V_n : Matrix (Fin (pDim n)) (Fin r) ℂ`, and strictly decreasing
nonzero spike strengths `θ : Fin r → ℝ` (`-1 < θ j`), the spiked sample covariance
`Q_n = (I + V_n diag(θ) V_nᴴ)^{1/2} X_n X_nᴴ (I + V_n diag(θ) V_nᴴ)^{1/2}` satisfies:
1. *(Unspiked and subcritical Tracy--Widom soft-edge limit)*: when `r = 0` or `θ 0 < √γ`, the
   Airy-rescaled top eigenvalue converges in distribution to `F₁` (`tracyWidomGOECdf`) for real
   data ensembles and to `F₂` (`tracyWidomGUECdf`) for complex data ensembles.
2. *(Subcritical and critical bulk sticking and eigenvector delocalization)*: for every `j` with
   `θ j ≤ √γ`, the `(j + 1)`-th largest eigenvalue converges almost surely to
   `marchenkoPasturUpperEdge γ` and any asymptotic unit `(j + 1)`-th eigenvector has vanishing
   squared overlap with column `j` of `V_n`.
3. *(Supercritical BBP outlier and Benaych-Georges--Nadakuditi alignment)*: for every `j` with
   `√γ < θ j`, the `(j + 1)`-th largest eigenvalue converges almost surely to
   `bbpOutlier γ (θ j)`, and any asymptotic unit `(j + 1)`-th eigenvector has squared overlap
   converging almost surely to `bbpAlignmentSq γ (θ j)` with column `j` of `V_n` and to `0` with
   every column `k ≠ j`. -/
theorem johnstone_bbp_spiked_edge_universality
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
    {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))
    {r : ℕ} (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
    (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1)
    (θ : Fin r → ℝ) (hanti : StrictAnti θ)
    (hθ_gt : ∀ j : Fin r, -1 < θ j) (hθ_ne : ∀ j : Fin r, θ j ≠ 0) :
    ((r = 0 ∨ ∃ hr : 0 < r, θ ⟨0, hr⟩ < bbpThreshold γ) → ∀ s : ℝ,
      (IsRealDataEnsemble pDim X →
        Tendsto (fun n : ℕ ↦ P.real {ω |
          bbpRescaledTopEigenvalue n (spikedSampleCov θ (V n) (X n ω))
            (isHermitian_spikedSampleCov θ (V n) (X n ω)) ≤ s})
          atTop (nhds (tracyWidomGOECdf s))) ∧
      (IsComplexDataEnsemble (fun _ ↦ P) pDim X →
        Tendsto (fun n : ℕ ↦ P.real {ω |
          bbpRescaledTopEigenvalue n (spikedSampleCov θ (V n) (X n ω))
            (isHermitian_spikedSampleCov θ (V n) (X n ω)) ≤ s})
          atTop (nhds (tracyWidomGUECdf s)))) ∧
    ((IsRealDataEnsemble pDim X ∨ IsComplexDataEnsemble (fun _ ↦ P) pDim X) →
      (∀ j : Fin r, θ j ≤ bbpThreshold γ →
        (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
          spikedTopEigenvalue (spikedSampleCov θ (V n) (X n ω))
            (isHermitian_spikedSampleCov θ (V n) (X n ω)) j.val)
          atTop (nhds (marchenkoPasturUpperEdge γ))) ∧
        (∀ uHat : ∀ n, Ω → EuclideanSpace ℂ (Fin (pDim n)),
          IsAsymptoticUnitEigenvectorSeq P (fun n ω ↦ spikedSampleCov θ (V n) (X n ω))
            (fun n ω ↦ isHermitian_spikedSampleCov θ (V n) (X n ω)) j.val uHat →
          ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
            ‖⟪uHat n ω, WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2) atTop (nhds 0))) ∧
      (∀ j : Fin r, bbpThreshold γ < θ j →
        (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
          spikedTopEigenvalue (spikedSampleCov θ (V n) (X n ω))
            (isHermitian_spikedSampleCov θ (V n) (X n ω)) j.val)
          atTop (nhds (bbpOutlier γ (θ j)))) ∧
        (∀ uHat : ∀ n, Ω → EuclideanSpace ℂ (Fin (pDim n)),
          IsAsymptoticUnitEigenvectorSeq P (fun n ω ↦ spikedSampleCov θ (V n) (X n ω))
            (fun n ω ↦ isHermitian_spikedSampleCov θ (V n) (X n ω)) j.val uHat →
          (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
            ‖⟪uHat n ω, WithLp.toLp 2 (fun i ↦ V n i j)⟫_ℂ‖ ^ 2)
            atTop (nhds (bbpAlignmentSq γ (θ j)))) ∧
          ∀ k : Fin r, k ≠ j →
            ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
              ‖⟪uHat n ω, WithLp.toLp 2 (fun i ↦ V n i k)⟫_ℂ‖ ^ 2) atTop (nhds 0)))) :=
  johnstone_bbp_spiked_edge_universality_proof hX hγ hratio V hV θ hanti hθ_gt hθ_ne

/-! ### Proved corollary consequences -/

private lemma sum_norm_sq_eq_one_of_norm_eq_one {p : ℕ} {u : EuclideanSpace ℂ (Fin p)}
    (hu : ‖u‖ = 1) : ∑ i, ‖u.ofLp i‖ ^ 2 = 1 := by
  simpa [hu] using (EuclideanSpace.norm_sq_eq u).symm

private lemma unspiked_congr_set {Ω : Type*} {pDim : ℕ → ℕ}
    {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} (n : ℕ) (s : ℝ) :
    {ω | bbpRescaledTopEigenvalue n
        (spikedSampleCov Fin.elim0 (0 : Matrix (Fin (pDim n)) (Fin 0) ℂ) (X n ω))
        (isHermitian_spikedSampleCov Fin.elim0 0 (X n ω)) ≤ s} =
      {ω | bbpRescaledTopEigenvalue n (X n ω * (X n ω)ᴴ)
        (Matrix.posSemidef_self_mul_conjTranspose (X n ω)).isHermitian ≤ s} := by
  ext ω
  simp only [Set.mem_ofPred_eq, bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_def]
  by_cases hp : 0 < pDim n <;> simp [hp]

private lemma conjTranspose_mul_self_of_unit_col {p : ℕ} {v : EuclideanSpace ℂ (Fin p)}
    (hv : ‖v‖ = 1) :
    (Matrix.of fun i (_ : Fin 1) ↦ v.ofLp i)ᴴ *
      (Matrix.of fun i (_ : Fin 1) ↦ v.ofLp i) = 1 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi; subst hj
  have hsum := sum_norm_sq_eq_one_of_norm_eq_one hv
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq]
  have hst : (∑ x : Fin p, star (v.ofLp x) * v.ofLp x) =
      ((∑ x : Fin p, ‖v.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
    simpa [dotProduct] using Matrix.star_dotProduct_self_eq_sum_norm_sq v.ofLp
  rw [hst, hsum, Complex.ofReal_one]

section Corollaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {pDim : ℕ → ℕ} {X : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin n) ℂ} {μ : ℕ → ℝ}
  (hX : IsSampleCovarianceDataEnsemble (fun _ ↦ P) pDim X μ)
  {γ : ℝ} (hγ : 0 < γ)
  (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ))

include hX hγ hratio

/-- **Johnstone--Bao--Pan--Zhou unspiked real (`β = 1`) Tracy--Widom edge law**: for an unspiked
real sample covariance ensemble `X_n X_nᴴ` with `p_n / n → γ > 0`, the Airy-rescaled top
eigenvalue converges in distribution to `tracyWidomGOECdf`. -/
theorem johnstone_unspiked_tracy_widom_real (hreal : IsRealDataEnsemble pDim X) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      bbpRescaledTopEigenvalue n (X n ω * (X n ω)ᴴ)
        (Matrix.posSemidef_self_mul_conjTranspose (X n ω)).isHermitian ≤ s})
      atTop (nhds (tracyWidomGOECdf s)) := by
  have hmain := (johnstone_bbp_spiked_edge_universality hX hγ hratio
    (fun _ ↦ (0 : Matrix (Fin (pDim _)) (Fin 0) ℂ))
    (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _) Fin.elim0
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)).1 (Or.inl rfl) s
  exact (hmain.1 hreal).congr fun n ↦ congrArg P.real (unspiked_congr_set n s)

/-- **Johnstone--Bao--Pan--Zhou unspiked complex (`β = 2`) Tracy--Widom edge law**: for an unspiked
complex sample covariance ensemble `X_n X_nᴴ` with `p_n / n → γ > 0`, the Airy-rescaled top
eigenvalue converges in distribution to `tracyWidomGUECdf`. -/
theorem johnstone_unspiked_tracy_widom_complex
    (hcplx : IsComplexDataEnsemble (fun _ ↦ P) pDim X) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      bbpRescaledTopEigenvalue n (X n ω * (X n ω)ᴴ)
        (Matrix.posSemidef_self_mul_conjTranspose (X n ω)).isHermitian ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) := by
  have hmain := (johnstone_bbp_spiked_edge_universality hX hγ hratio
    (fun _ ↦ (0 : Matrix (Fin (pDim _)) (Fin 0) ℂ))
    (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _) Fin.elim0
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)).1 (Or.inl rfl) s
  exact (hmain.2 hcplx).congr fun n ↦ congrArg P.real (unspiked_congr_set n s)

section Subcritical

variable {r : ℕ} (hr : 0 < r) (V : ∀ n, Matrix (Fin (pDim n)) (Fin r) ℂ)
  (hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1) (θ : Fin r → ℝ) (hanti : StrictAnti θ)
  (hθ_gt : ∀ j : Fin r, -1 < θ j) (hθ_ne : ∀ j : Fin r, θ j ≠ 0)
  (hsub : θ ⟨0, hr⟩ < bbpThreshold γ)

include hr hV hanti hθ_gt hθ_ne hsub

/-- **Subcritical real (`β = 1`) Tracy--Widom edge universality**: finite-rank subcritical spikes
(`θ 0 < √γ`) preserve the `tracyWidomGOECdf` soft-edge limit. -/
theorem bbp_subcritical_tracy_widom_real (hreal : IsRealDataEnsemble pDim X) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      bbpRescaledTopEigenvalue n (spikedSampleCov θ (V n) (X n ω))
        (isHermitian_spikedSampleCov θ (V n) (X n ω)) ≤ s})
      atTop (nhds (tracyWidomGOECdf s)) :=
  ((johnstone_bbp_spiked_edge_universality hX hγ hratio V hV θ hanti hθ_gt hθ_ne).1
    (Or.inr ⟨hr, hsub⟩) s).1 hreal

/-- **Subcritical complex (`β = 2`) Tracy--Widom edge universality**: finite-rank subcritical
spikes (`θ 0 < √γ`) preserve the `tracyWidomGUECdf` soft-edge limit. -/
theorem bbp_subcritical_tracy_widom_complex
    (hcplx : IsComplexDataEnsemble (fun _ ↦ P) pDim X) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      bbpRescaledTopEigenvalue n (spikedSampleCov θ (V n) (X n ω))
        (isHermitian_spikedSampleCov θ (V n) (X n ω)) ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) :=
  ((johnstone_bbp_spiked_edge_universality hX hγ hratio V hV θ hanti hθ_gt hθ_ne).1
    (Or.inr ⟨hr, hsub⟩) s).2 hcplx

end Subcritical

section RankOne

variable (hsym : IsRealDataEnsemble pDim X ∨ IsComplexDataEnsemble (fun _ ↦ P) pDim X)
  {v : ∀ n, EuclideanSpace ℂ (Fin (pDim n))} (hv : ∀ᶠ n in atTop, ‖v n‖ = 1)
  {θ : ℝ} (hθ : 0 < θ)

include hsym hv hθ

/-- **Unified rank-one BBP top eigenvalue and eigenvector alignment limit**: for every `θ > 0`
(subcritical, critical `θ = √γ`, and supercritical uniformly), the top eigenvalue of
`(Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω)` converges almost surely
to `bbpTopEigenvalue γ θ`, and any asymptotic unit top eigenvector sequence has squared overlap
with `v n` converging almost surely to `bbpAlignmentSq γ θ`. -/
theorem bbp_rank_one_top_eigenvalue_and_alignment :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      spikedTopEigenvalue
        ((Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω))
        (Matrix.isHermitian_anisotropicSampleCov _ _) 0)
      atTop (nhds (bbpTopEigenvalue γ θ))) ∧
    (∀ uHat : ∀ n, Ω → EuclideanSpace ℂ (Fin (pDim n)),
      IsAsymptoticUnitEigenvectorSeq P
        (fun n ω ↦ (Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω))
        (fun _ _ ↦ Matrix.isHermitian_anisotropicSampleCov _ _) 0 uHat →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ‖⟪uHat n ω, v n⟫_ℂ‖ ^ 2)
        atTop (nhds (bbpAlignmentSq γ θ))) := by
  let V : ∀ n, Matrix (Fin (pDim n)) (Fin 1) ℂ := fun n ↦ Matrix.of fun i _ ↦ (v n).ofLp i
  have hV : ∀ᶠ n in atTop, (V n)ᴴ * V n = 1 :=
    hv.mono fun _ hn ↦ conjTranspose_mul_self_of_unit_col hn
  have hanti : StrictAnti (fun _ : Fin 1 ↦ θ) :=
    fun i j hij ↦ absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl i)
  have hmain := (johnstone_bbp_spiked_edge_universality hX hγ hratio V hV (fun _ ↦ θ) hanti
    (fun _ ↦ by linarith) (fun _ ↦ hθ.ne')).2 hsym
  have hQeq : (fun n ω ↦ spikedSampleCov (fun _ : Fin 1 ↦ θ) (V n) (X n ω)) =
      (fun n ω ↦ (Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω)) :=
    funext fun n ↦ funext fun ω ↦ spikedSampleCov_rank_one_anisotropic θ (v n).ofLp (X n ω)
  have hveq : ∀ n, WithLp.toLp 2 (fun i ↦ V n i 0) = v n := fun n ↦ by ext i; rfl
  have heig_eq (n : ℕ) (ω : Ω) :
      spikedTopEigenvalue (spikedSampleCov (fun _ : Fin 1 ↦ θ) (V n) (X n ω))
        (isHermitian_spikedSampleCov _ _ _) (0 : Fin 1).val =
      spikedTopEigenvalue
        ((Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω))
        (Matrix.isHermitian_anisotropicSampleCov _ _) 0 := by
    have heq := spikedSampleCov_rank_one_anisotropic θ (v n).ofLp (X n ω)
    simp only [spikedTopEigenvalue_def, Fin.val_zero]
    split_ifs with hp
    · congr 1
    · rfl
  rcases le_or_gt θ (bbpThreshold γ) with hle | hgt
  · have hsub := hmain.1 (0 : Fin 1) hle
    have hle' : θ ≤ Real.sqrt γ := by simpa [bbpThreshold_def] using hle
    rw [bbpTopEigenvalue_of_le hle', bbpAlignmentSq_of_le hle']
    refine ⟨hsub.1.mono fun ω hω ↦ hω.congr fun n ↦ heig_eq n ω, fun uHat hu ↦ ?_⟩
    simpa only [hveq] using hsub.2 uHat (by simpa only [hQeq, Fin.val_zero] using hu)
  · have hsup := hmain.2 (0 : Fin 1) hgt
    have hgt' : Real.sqrt γ < θ := by simpa [bbpThreshold_def] using hgt
    rw [bbpTopEigenvalue_of_gt hgt', bbpAlignmentSq_of_gt hgt']
    refine ⟨hsup.1.mono fun ω hω ↦ hω.congr fun n ↦ heig_eq n ω, fun uHat hu ↦ ?_⟩
    simpa only [hveq, bbpAlignmentSq_of_gt hgt'] using
      (hsup.2 uHat (by simpa only [hQeq, Fin.val_zero] using hu)).1

/-- **Gavish--Donoho--Nadakuditi data-driven shrinker consistency**: for every `θ > 0` (including
at the critical BBP threshold `θ = √γ`), the purely data-driven top-eigenvalue shrinker
`bbpFrobeniusShrinker (p_n / n) (λ₁(Q_n))` converges almost surely to
`gavishDonohoAsymptoticShrinker γ θ`. -/
theorem ae_tendsto_gavishDonohoDataShrinker :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      bbpFrobeniusShrinker ((pDim n : ℝ) / n)
        (spikedTopEigenvalue
          ((Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω))
          (Matrix.isHermitian_anisotropicSampleCov _ _) 0))
      atTop (nhds (gavishDonohoAsymptoticShrinker γ θ)) := by
  have htop := (bbp_rank_one_top_eigenvalue_and_alignment hX hγ hratio hsym hv hθ).1
  filter_upwards [htop] with ω hω
  have hcont :=
    (continuousAt_bbpFrobeniusShrinker_uncurry hγ (bbpTopEigenvalue γ θ)).tendsto.comp
      (hratio.prodMk_nhds hω)
  have hval : Function.uncurry bbpFrobeniusShrinker (γ, bbpTopEigenvalue γ θ) =
      gavishDonohoAsymptoticShrinker γ θ := by
    simp only [Function.uncurry_apply_pair]
    rcases le_or_gt θ (Real.sqrt γ) with hle | hgt
    · rw [bbpTopEigenvalue_of_le hle, bbpFrobeniusShrinker_upperEdge,
        gavishDonohoAsymptoticShrinker_of_le hle]
    · rw [bbpTopEigenvalue_of_gt hgt,
        bbpFrobeniusShrinker_bbpOutlier_eq_gavishDonohoAsymptoticShrinker hγ.le hgt]
  exact hval ▸ hcont

section Shrinker

variable {uHat : ∀ n, Ω → EuclideanSpace ℂ (Fin (pDim n))}
  (hu : IsAsymptoticUnitEigenvectorSeq P
    (fun n ω ↦ (Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω))
    (fun _ _ ↦ Matrix.isHermitian_anisotropicSampleCov _ _) 0 uHat)

include hu

/-- **Gavish--Donoho--Nadakuditi oracle shrinker limit**: for every `θ > 0` (subcritical,
critical, or supercritical), the finite-sample Frobenius-optimal oracle shrinker
`η_{n,*} = 1 + θ * ‖⟪uHat n, v n⟫‖²` converges almost surely to
`gavishDonohoAsymptoticShrinker γ θ`. -/
theorem ae_tendsto_gavishDonohoOracleShrinker :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ gavishDonohoOracleShrinker θ (‖⟪uHat n ω, v n⟫_ℂ‖ ^ 2))
      atTop (nhds (gavishDonohoAsymptoticShrinker γ θ)) := by
  filter_upwards [(bbp_rank_one_top_eigenvalue_and_alignment hX hγ hratio hsym hv hθ).2 uHat hu]
    with ω hω
  simp_rw [gavishDonohoOracleShrinker_def, gavishDonohoAsymptoticShrinker_def]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul hω)

/-- **Asymptotic equivalence of data-driven and oracle Gavish--Donoho shrinkers**:
`η̂_n - η_{n,*} → 0` almost surely for every `θ > 0`. -/
theorem ae_tendsto_gavishDonohoShrinker_diff :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      bbpFrobeniusShrinker ((pDim n : ℝ) / n)
        (spikedTopEigenvalue
          ((Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω))
          (Matrix.isHermitian_anisotropicSampleCov _ _) 0) -
      gavishDonohoOracleShrinker θ (‖⟪uHat n ω, v n⟫_ℂ‖ ^ 2)) atTop (nhds 0) := by
  filter_upwards [ae_tendsto_gavishDonohoDataShrinker hX hγ hratio hsym hv hθ,
    ae_tendsto_gavishDonohoOracleShrinker hX hγ hratio hsym hv hθ hu] with ω hdata horacle
  simpa only [sub_self] using hdata.sub horacle

/-- **Asymptotic Frobenius optimality of the Gavish--Donoho--Nadakuditi data-driven shrinker**:
for every `θ > 0`, the excess squared Frobenius loss of the data-driven estimator over the
finite-sample oracle minimizer `η_{n,*}` converges almost surely to `0`. -/
theorem ae_tendsto_gavishDonohoExcessLoss :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ‖Matrix.spikedCovariance 1
          (bbpFrobeniusShrinker ((pDim n : ℝ) / n)
            (spikedTopEigenvalue
              ((Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω))
              (Matrix.isHermitian_anisotropicSampleCov _ _) 0) - 1)
          (uHat n ω).ofLp -
        Matrix.spikedCovariance 1 θ (v n).ofLp‖ ^ 2 -
      ‖Matrix.spikedCovariance 1
          (gavishDonohoOracleShrinker θ (‖⟪uHat n ω, v n⟫_ℂ‖ ^ 2) - 1)
          (uHat n ω).ofLp -
        Matrix.spikedCovariance 1 θ (v n).ofLp‖ ^ 2) atTop (nhds 0) := by
  filter_upwards [ae_tendsto_gavishDonohoShrinker_diff hX hγ hratio hsym hv hθ hu,
    (isAsymptoticUnitEigenvectorSeq_iff _ _ _ _ _).mp hu] with ω hdiff huω
  have hsq : Tendsto (fun n : ℕ ↦
      (bbpFrobeniusShrinker ((pDim n : ℝ) / n)
        (spikedTopEigenvalue
          ((Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω))
          (Matrix.isHermitian_anisotropicSampleCov _ _) 0) -
        gavishDonohoOracleShrinker θ (‖⟪uHat n ω, v n⟫_ℂ‖ ^ 2)) ^ 2)
      atTop (nhds 0) := by simpa using hdiff.pow 2
  refine hsq.congr' ?_
  filter_upwards [huω, hv] with n ⟨_, hun, _⟩ hvn
  exact (gavishDonoho_excessLoss_eq_sq hun hvn θ _).symm

/-- **Infimum-benchmark excess Frobenius loss**: the squared Frobenius loss of the data-driven
Gavish--Donoho shrinker minus the infimum over all rank-one equivariant shrinkers `η ≥ 1`
converges almost surely to `0` for every `θ > 0`. -/
theorem ae_tendsto_gavishDonohoExcessLoss_sInf :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ‖Matrix.spikedCovariance 1
          (bbpFrobeniusShrinker ((pDim n : ℝ) / n)
            (spikedTopEigenvalue
              ((Matrix.spikedCovariance 1 θ (v n).ofLp).anisotropicSampleCov (X n ω))
              (Matrix.isHermitian_anisotropicSampleCov _ _) 0) - 1)
          (uHat n ω).ofLp -
        Matrix.spikedCovariance 1 θ (v n).ofLp‖ ^ 2 -
      sInf ((fun η : ℝ ↦
        ‖Matrix.spikedCovariance 1 (η - 1) (uHat n ω).ofLp -
          Matrix.spikedCovariance 1 θ (v n).ofLp‖ ^ 2) '' Set.Ici 1)) atTop (nhds 0) := by
  filter_upwards [ae_tendsto_gavishDonohoExcessLoss hX hγ hratio hsym hv hθ hu,
    (isAsymptoticUnitEigenvectorSeq_iff _ _ _ _ _).mp hu] with ω hexcess huω
  refine hexcess.congr' ?_
  filter_upwards [huω, hv] with n ⟨_, hun, _⟩ hvn
  rw [sInf_frobenius_norm_sq_spikedCovariance_sub_Ici hun hvn hθ.le]

end Shrinker
end RankOne
end Corollaries

/-! ### Base-case (under standard Lean axioms) witness and BBP phase-transition sharpness
counterexample -/

/-- **Base case 1 (`1 × 1` exact spiked sample covariance)**: for `p = n = r = 1`, `X = 1`,
`V = 1`, and any `-1 ≤ θ`, `spikedSampleCov` equals `((1 + θ : ℝ) : ℂ) • 1`, its top
eigenvalue equals `1 + θ`, and its canonical top eigenvector has unit squared alignment `1`. -/
theorem spikedSampleCov_one_by_one_base_case {θ : ℝ} (hθ : -1 ≤ θ) :
    let Q : Matrix (Fin 1) (Fin 1) ℂ :=
      spikedSampleCov (fun _ : Fin 1 ↦ θ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let hQ : Q.IsHermitian := isHermitian_spikedSampleCov _ _ _
    Q = ((1 + θ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      spikedTopEigenvalue Q hQ 0 = 1 + θ ∧
      ‖⟪spikedTopEigenvector Q hQ 0,
        WithLp.toLp 2 (fun i : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) i 0)⟫_ℂ‖ ^ 2 = 1 := by
  intro Q hQ
  have hv : ∑ i : Fin 1, ‖(fun _ : Fin 1 ↦ (1 : ℂ)) i‖ ^ 2 = 1 := by simp
  have hV_eq : (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.of fun _ (_ : Fin 1) ↦ (1 : ℂ) := by
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.one_apply]
  have hQ_eq : Q = ((1 + θ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    change spikedSampleCov (fun _ : Fin 1 ↦ θ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) = _
    nth_rw 1 [hV_eq]
    rw [spikedSampleCov_rank_one_eq hθ hv, Matrix.mul_one, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.spikedColoring_mul_self zero_le_one (by linarith) hv]
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.spikedCovariance_apply]
  set u : EuclideanSpace ℂ (Fin 1) := spikedTopEigenvector Q hQ 0
  have hu_norm : ‖u‖ = 1 := norm_spikedTopEigenvector hQ zero_lt_one
  have heig : spikedTopEigenvalue Q hQ 0 = 1 + θ := by
    have hact : Matrix.toEuclideanLin Q u = ((hQ.eigenvalues₀ ⟨0, by simp⟩ : ℝ) : ℂ) • u :=
      toEuclideanLin_spikedTopEigenvector hQ zero_lt_one
    have hscalar : Matrix.toEuclideanLin Q u = ((1 + θ : ℝ) : ℂ) • u := by
      rw [hQ_eq]; ext i; simp
    have hne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
    rw [spikedTopEigenvalue_of_lt hQ zero_lt_one]
    exact Complex.ofReal_injective (smul_left_injective ℂ hne (hact.symm.trans hscalar))
  have halign : ‖⟪u,
      WithLp.toLp 2 (fun i : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) i 0)⟫_ℂ‖ ^ 2 = 1 := by
    have hnorm0 : ‖u.ofLp 0‖ ^ 2 = 1 := by
      simpa using sum_norm_sq_eq_one_of_norm_eq_one hu_norm
    have hip : ⟪u, WithLp.toLp 2 (fun i : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) i 0)⟫_ℂ =
        star (u.ofLp 0) := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
    rw [hip, norm_star, hnorm0]
  exact ⟨hQ_eq, heig, halign⟩

/-- **Sharpness counterexample 2 (critical vs. supercritical BBP separation at `γ = 1`)**:
at `γ = 1`, the critical spike `θ = 1 = √γ` sticks to `marchenkoPasturUpperEdge 1 = 4` with
zero asymptotic alignment and trivial shrinkage (`gavishDonohoAsymptoticShrinker 1 1 = 1`),
whereas the supercritical spike `θ = 2 > √γ` strictly separates to `bbpOutlier 1 2 = 9 / 2 > 4`
with positive alignment `bbpAlignmentSq 1 2 = 1 / 2` and nontrivial shrinkage `2`. -/
theorem subcritical_vs_supercritical_bbp_separation :
    bbpThreshold 1 = 1 ∧ marchenkoPasturUpperEdge 1 = 4 ∧ bbpTopEigenvalue 1 1 = 4 ∧
      bbpAlignmentSq 1 1 = 0 ∧ gavishDonohoAsymptoticShrinker 1 1 = 1 ∧
      bbpOutlier 1 2 = 9 / 2 ∧ marchenkoPasturUpperEdge 1 < bbpOutlier 1 2 ∧
      bbpAlignmentSq 1 2 = 1 / 2 ∧ gavishDonohoAsymptoticShrinker 1 2 = 2 := by
  have hmp : marchenkoPasturUpperEdge 1 = 4 := by
    rw [marchenkoPasturUpperEdge_def, Real.sqrt_one]; norm_num
  have hgt : Real.sqrt 1 < (2 : ℝ) := by rw [Real.sqrt_one]; norm_num
  refine ⟨by rw [bbpThreshold_def, Real.sqrt_one], hmp,
    by rw [bbpTopEigenvalue_of_le (by rw [Real.sqrt_one]), hmp],
    bbpAlignmentSq_of_le (by rw [Real.sqrt_one]),
    gavishDonohoAsymptoticShrinker_of_le (by rw [Real.sqrt_one]),
    by rw [bbpOutlier_def]; norm_num, ?_,
    by rw [bbpAlignmentSq_of_gt hgt]; norm_num,
    by rw [gavishDonohoAsymptoticShrinker_of_gt hgt]; norm_num⟩
  rw [hmp, bbpOutlier_def]; norm_num

end ProbabilityTheory
