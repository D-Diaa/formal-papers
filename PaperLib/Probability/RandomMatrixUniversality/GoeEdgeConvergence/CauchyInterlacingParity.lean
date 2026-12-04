module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeIndicatorBridge
public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.TridiagonalLaw

import PaperLib.Probability.RandomMatrixUniversality.GueEdgeConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Cauchy Interlacing and Parity Transfer for GOE Soft-Edge Gap Probabilities

Defines the joint `k`-point upper-edge gap probability `goeEdgeGapProb s n` for the real symmetric
Gaussian Orthogonal Ensemble `gaussianEnsemble 1 (n + 1)` under `gaussianMatrixMeasure (n + 1)`
and proves an abstract even-to-all-`N` parity-transfer theorem using principal-submatrix coupling
and Cauchy eigenvalue interlacing.

## Main declarations

* `ProbabilityTheory.goeEdgeGapProb`, `ProbabilityTheory.goeEdgeGapProb_def`,
  `ProbabilityTheory.goeEdgeGapProb_zero_dim`, `ProbabilityTheory.goeEdgeGapProb_mono`,
  `ProbabilityTheory.goeEdgeGapProb_eq_edgeEigGapProb`: `k`-point edge gap probability for GOE and
  its basic monotonicity and `edgeEigGapProb` identification.
* `ProbabilityTheory.restrictGaussian`, `ProbabilityTheory.measurePreserving_restrictGaussian`,
  `ProbabilityTheory.unscaledGoeMatrix_submatrix`,
  `ProbabilityTheory.eigenvalues₀_gaussianEnsemble_one_eq_smul`,
  `ProbabilityTheory.eigenvalues₀_unscaledGoeMatrix_restrict_le`: measure-preserving principal-block
  coupling and Cauchy interlacing for ordered unscaled GOE eigenvalues.
* `ProbabilityTheory.goeEdgeGapProb_interlacing_le`,
  `ProbabilityTheory.goeEdgeGapProb_even_squeeze`: asymptotic one-step interlacing bound and
  even-to-odd squeeze for `goeEdgeGapProb`.
* `ProbabilityTheory.exists_tendsto_goe_edgeGapProb_of_even`,
  `ProbabilityTheory.goe_edgeGapProb_anticonc_of_even`: parity transfer of edge gap convergence and
  uniform boundary anti-concentration from even matrix sizes (`2 m + 2`, index `2 m + 1`) to
  all `N`.

## Source correspondence

standard Lean axioms Cauchy interlacing parity-transfer layer for the `β = 1` GOE soft-edge
universality proof.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: GOE edge gap probability -/

/-- Joint `k`-point upper-edge gap probability of the `(n + 1) × (n + 1)` real GOE
`gaussianEnsemble 1 (n + 1)` under `gaussianMatrixMeasure (n + 1)`. -/
def goeEdgeGapProb {k : ℕ} (s : Fin k → ℝ) (n : ℕ) : ℝ :=
  (gaussianMatrixMeasure (n + 1)).real {g | ∀ r : Fin k,
    ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
      ((if hr : r.val < n + 1 then
          (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀
            ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
        else 0) - 2) ≤ s r}

/-- Definitional expansion of `ProbabilityTheory.goeEdgeGapProb`. -/
theorem goeEdgeGapProb_def {k : ℕ} (s : Fin k → ℝ) (n : ℕ) :
    goeEdgeGapProb s n =
      (gaussianMatrixMeasure (n + 1)).real {g | ∀ r : Fin k,
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((if hr : r.val < n + 1 then
              (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀
                ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
            else 0) - 2) ≤ s r} := by
  rfl

/-- For `k = 0`, `goeEdgeGapProb` is identically `1`. -/
@[simp]
theorem goeEdgeGapProb_zero_dim (s : Fin 0 → ℝ) (n : ℕ) :
    goeEdgeGapProb s n = 1 := by
  rw [goeEdgeGapProb_def]
  have huniv :
      {g : Fin (n + 1) × Fin (n + 1) → ℝ | ∀ r : Fin 0,
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((if hr : r.val < n + 1 then
              (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀
                ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
            else 0) - 2) ≤ s r} = Set.univ := by
    ext g; simp
  rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]

/-- Monotonicity of `goeEdgeGapProb` in the threshold vector `s`. -/
theorem goeEdgeGapProb_mono {k : ℕ} {s₁ s₂ : Fin k → ℝ} (hs : ∀ r, s₁ r ≤ s₂ r) (n : ℕ) :
    goeEdgeGapProb s₁ n ≤ goeEdgeGapProb s₂ n := by
  rw [goeEdgeGapProb_def, goeEdgeGapProb_def]
  exact measureReal_mono fun _ hg r ↦ (hg r).trans (hs r)

/-- For `k ≤ n + 1`, `goeEdgeGapProb s n` agrees identically with `edgeEigGapProb`. -/
theorem goeEdgeGapProb_eq_edgeEigGapProb {k n : ℕ} (hkn : k ≤ n + 1) (s : Fin k → ℝ) :
    goeEdgeGapProb s n =
      edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) s n := by
  rw [goeEdgeGapProb_def, edgeEigGapProb_def]
  refine congrArg (gaussianMatrixMeasure (n + 1)).real (Set.ext fun g ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun r ↦ ?_
  have hr : r.val < n + 1 := lt_of_lt_of_le r.isLt hkn
  have hr' : r.val < Fintype.card (Fin (n + 1)) := by simpa [Fintype.card_fin] using hr
  simp only [hr, ↓reduceDIte]
  exact ⟨fun h _ ↦ h, fun h ↦ h hr'⟩

/-! ### Part 2: Principal-submatrix coupling and Cauchy interlacing for GOE -/

/-- Restriction of an `N × N` Gaussian entry array to its top-left `M × M` principal block. -/
def restrictGaussian (M N : ℕ) (hMN : M ≤ N) (g : Fin N × Fin N → ℝ) :
    Fin M × Fin M → ℝ :=
  fun p ↦ g (Fin.castLE hMN p.1, Fin.castLE hMN p.2)

/-- Definitional expansion of `ProbabilityTheory.restrictGaussian`. -/
theorem restrictGaussian_def (M N : ℕ) (hMN : M ≤ N) (g : Fin N × Fin N → ℝ) :
    restrictGaussian M N hMN g = fun p ↦ g (Fin.castLE hMN p.1, Fin.castLE hMN p.2) := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.restrictGaussian`. -/
@[simp, grind =]
theorem restrictGaussian_apply (M N : ℕ) (hMN : M ≤ N) (g : Fin N × Fin N → ℝ)
    (p : Fin M × Fin M) :
    restrictGaussian M N hMN g p = g (Fin.castLE hMN p.1, Fin.castLE hMN p.2) := by
  rfl

/-- Restricting an `N × N` standard Gaussian entry array to its `M × M` top-left principal block
preserves `gaussianMatrixMeasure`. -/
theorem measurePreserving_restrictGaussian (M N : ℕ) (hMN : M ≤ N) :
    MeasurePreserving (restrictGaussian M N hMN)
      (gaussianMatrixMeasure N) (gaussianMatrixMeasure M) := by
  have hmeas : Measurable (restrictGaussian M N hMN) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (Fin.castLE hMN p.1, Fin.castLE hMN p.2)
  refine ⟨hmeas, ?_⟩
  rw [gaussianMatrixMeasure_def M]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let S : Fin N × Fin N → Set ℝ := fun q ↦
    if h : q.1.val < M ∧ q.2.val < M then s (⟨q.1.val, h.1⟩, ⟨q.2.val, h.2⟩) else Set.univ
  have hpre : restrictGaussian M N hMN ⁻¹' Set.univ.pi s = Set.univ.pi S := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi, restrictGaussian_apply]
    constructor
    · intro hg ⟨a, b⟩
      dsimp only [S]
      split_ifs with hab
      · have ha : Fin.castLE hMN ⟨a.val, hab.1⟩ = a := Fin.ext rfl
        have hb : Fin.castLE hMN ⟨b.val, hab.2⟩ = b := Fin.ext rfl
        simpa only [ha, hb] using hg (⟨a.val, hab.1⟩, ⟨b.val, hab.2⟩)
      · trivial
    · intro hg ⟨i, j⟩
      have hmem := hg (Fin.castLE hMN i, Fin.castLE hMN j)
      dsimp only [S] at hmem
      rw [dite_eq_left ⟨i.isLt, j.isLt⟩] at hmem
      exact hmem
  rw [hpre, gaussianMatrixMeasure_def N, Measure.pi_pi]
  let emb : Fin M × Fin M ↪ Fin N × Fin N :=
    ⟨fun p ↦ (Fin.castLE hMN p.1, Fin.castLE hMN p.2), fun p q hpq ↦ by
      rcases Prod.mk.inj hpq with ⟨h1, h2⟩
      exact Prod.ext (Fin.castLE_injective hMN h1) (Fin.castLE_injective hMN h2)⟩
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    dsimp only [emb, Function.Embedding.coeFn_mk, S]
    rw [dite_eq_left ⟨i.isLt, j.isLt⟩]
    rfl
  · intro ⟨a, b⟩ _ hnot
    have hab : ¬ (a.val < M ∧ b.val < M) := by
      intro h
      apply hnot
      rw [Finset.mem_map]
      exact ⟨(⟨a.val, h.1⟩, ⟨b.val, h.2⟩), Finset.mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
    dsimp only [S]
    rw [dite_eq_right hab, measure_univ]

/-- The top-left `M × M` principal submatrix of `unscaledGoeMatrix N g` equals
`unscaledGoeMatrix M (restrictGaussian M N hMN g)`. -/
theorem unscaledGoeMatrix_submatrix (M N : ℕ) (hMN : M ≤ N) (g : Fin N × Fin N → ℝ) :
    (unscaledGoeMatrix N g).submatrix (Fin.castLE hMN) (Fin.castLE hMN) =
      unscaledGoeMatrix M (restrictGaussian M N hMN g) := by
  ext i j
  simp only [Matrix.submatrix_apply, unscaledGoeMatrix_apply, restrictGaussian_apply]
  have heq : (Fin.castLE hMN i = Fin.castLE hMN j) ↔ i = j :=
    (Fin.castLE_injective hMN).eq_iff
  have hlt : (Fin.castLE hMN i < Fin.castLE hMN j) ↔ i < j := by
    rw [Fin.lt_def, Fin.lt_def]
    rfl
  simp only [heq, hlt]

/-- Ordered eigenvalues of `gaussianEnsemble 1 N g` are `(√N)⁻¹` times those of
`unscaledGoeMatrix N g`. -/
theorem eigenvalues₀_gaussianEnsemble_one_eq_smul (N : ℕ) (g : Fin N × Fin N → ℝ)
    (i : Fin (Fintype.card (Fin N))) :
    (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ i =
      (Real.sqrt N)⁻¹ * (isHermitian_unscaledGoeMatrix N g).eigenvalues₀ i := by
  have hN : 0 < N := by simpa [Fintype.card_fin] using Fin.pos i
  have hpos : 0 < (Real.sqrt N)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  have hsmul : gaussianEnsemble 1 N g =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • unscaledGoeMatrix N g := by
    rw [gaussianEnsemble_one_eq_smul_unscaled N g]
    ext a b
    simp [Complex.real_smul]
  have hcongr :
      (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ =
        ((isHermitian_unscaledGoeMatrix N g).smul (Complex.conj_ofReal _)).eigenvalues₀ :=
    eigenvalues₀_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hsmul)
  rw [hcongr]
  exact (isHermitian_unscaledGoeMatrix N g).eigenvalues₀_smul_of_pos hpos i

/-- **Cauchy interlacing for unscaled GOE**: for `M ≤ N`, the `r`-th ordered eigenvalue of the
`M × M` principal block `unscaledGoeMatrix M (restrictGaussian M N hMN g)` is at most the `r`-th
ordered eigenvalue of `unscaledGoeMatrix N g`. -/
theorem eigenvalues₀_unscaledGoeMatrix_restrict_le {M N : ℕ} (hMN : M ≤ N)
    (g : Fin N × Fin N → ℝ) (r : Fin M) :
    (isHermitian_unscaledGoeMatrix M (restrictGaussian M N hMN g)).eigenvalues₀
        ⟨r.val, by simp [Fintype.card_fin]⟩ ≤
      (isHermitian_unscaledGoeMatrix N g).eigenvalues₀
        ⟨r.val, by rw [Fintype.card_fin]; exact lt_of_lt_of_le r.isLt hMN⟩ := by
  let emb : Fin M ↪ Fin N := ⟨Fin.castLE hMN, Fin.castLE_injective hMN⟩
  have hinter := (isHermitian_unscaledGoeMatrix N g).eigenvalues₀_submatrix_le emb
    ⟨r.val, by simp [Fintype.card_fin]⟩
  have hsub :
      ((isHermitian_unscaledGoeMatrix N g).submatrix emb).eigenvalues₀ =
        (isHermitian_unscaledGoeMatrix M (restrictGaussian M N hMN g)).eigenvalues₀ :=
    eigenvalues₀_eq_of_charpoly_eq _ _
      (congrArg Matrix.charpoly (unscaledGoeMatrix_submatrix M N hMN g))
  have hidx :
      Fin.castLE (Fintype.card_le_of_embedding emb)
          (⟨r.val, by simp [Fintype.card_fin]⟩ : Fin (Fintype.card (Fin M))) =
        ⟨r.val, by rw [Fintype.card_fin]; exact lt_of_lt_of_le r.isLt hMN⟩ :=
    Fin.ext rfl
  rw [hsub, hidx] at hinter
  exact hinter

/-! ### Part 3: Even-to-odd rescaled eigenvalue squeeze -/

private lemma rescaled_eigenvalue_interlacing_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {lamM lamN : ℝ} (hlam : lamM ≤ lamN) :
    (M : ℝ) ^ ((2 : ℝ) / 3) * ((Real.sqrt M)⁻¹ * lamM - 2) ≤
      max (-2 * (M : ℝ) ^ ((2 : ℝ) / 3))
        ((N : ℝ) ^ ((2 : ℝ) / 3) * ((Real.sqrt N)⁻¹ * lamN - 2) +
          2 * ((N : ℝ) ^ ((2 : ℝ) / 3) - (M : ℝ) ^ ((2 : ℝ) / 3))) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hM hMN)
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
  rcases le_or_gt lamM 0 with hnonpos | hpos
  · refine le_max_of_le_left ?_
    have hmul : (Real.sqrt M)⁻¹ * lamM ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _)) hnonpos
    have h1 : (Real.sqrt M)⁻¹ * lamM - 2 ≤ -2 := by linarith
    calc (M : ℝ) ^ ((2 : ℝ) / 3) * ((Real.sqrt M)⁻¹ * lamM - 2)
        ≤ (M : ℝ) ^ ((2 : ℝ) / 3) * (-2) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM_pos.le _)
      _ = -2 * (M : ℝ) ^ ((2 : ℝ) / 3) := by ring
  · refine le_max_of_le_right ?_
    have hrpowM : (M : ℝ) ^ ((2 : ℝ) / 3) * (Real.sqrt M)⁻¹ = (M : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hM_pos.le, ← Real.rpow_add hM_pos]
      norm_num
    have hrpowN : (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.sqrt N)⁻¹ = (N : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
      norm_num
    have hpow_le : (M : ℝ) ^ ((1 : ℝ) / 6) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow hM_pos.le hM_le_N (by norm_num)
    have hterm_le : (M : ℝ) ^ ((1 : ℝ) / 6) * lamM ≤ (N : ℝ) ^ ((1 : ℝ) / 6) * lamN :=
      mul_le_mul hpow_le hlam hpos.le (Real.rpow_nonneg hN_pos.le _)
    calc (M : ℝ) ^ ((2 : ℝ) / 3) * ((Real.sqrt M)⁻¹ * lamM - 2)
        = (M : ℝ) ^ ((2 : ℝ) / 3) * (Real.sqrt M)⁻¹ * lamM - 2 * (M : ℝ) ^ ((2 : ℝ) / 3) := by
          ring
      _ = (M : ℝ) ^ ((1 : ℝ) / 6) * lamM - 2 * (M : ℝ) ^ ((2 : ℝ) / 3) := by rw [hrpowM]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) * lamN - 2 * (M : ℝ) ^ ((2 : ℝ) / 3) := by linarith
      _ = (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.sqrt N)⁻¹ * lamN - 2 * (M : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [hrpowN]
      _ = (N : ℝ) ^ ((2 : ℝ) / 3) * ((Real.sqrt N)⁻¹ * lamN - 2) +
            2 * ((N : ℝ) ^ ((2 : ℝ) / 3) - (M : ℝ) ^ ((2 : ℝ) / 3)) := by ring

private lemma rpow_two_thirds_succ_sub_le {M : ℕ} (hM : 1 ≤ M) :
    ((M + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (M : ℝ) ^ ((2 : ℝ) / 3) ≤ (M : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hdiv : ((M + 1 : ℕ) : ℝ) = (M : ℝ) * (1 + (M : ℝ)⁻¹) := by
    push_cast
    field_simp [hM_pos.ne']
  have h1le : 1 ≤ 1 + (M : ℝ)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hM_pos.le)
  have hrpow_le : (1 + (M : ℝ)⁻¹) ^ ((2 : ℝ) / 3) ≤ 1 + (M : ℝ)⁻¹ := by
    calc (1 + (M : ℝ)⁻¹) ^ ((2 : ℝ) / 3)
        ≤ (1 + (M : ℝ)⁻¹) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1le (by norm_num)
      _ = 1 + (M : ℝ)⁻¹ := Real.rpow_one _
  have hM_pow : (M : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ)⁻¹ = (M : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hM_pos]
    norm_num
  calc ((M + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (M : ℝ) ^ ((2 : ℝ) / 3)
      = (M : ℝ) ^ ((2 : ℝ) / 3) * (1 + (M : ℝ)⁻¹) ^ ((2 : ℝ) / 3) -
          (M : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [hdiv, Real.mul_rpow hM_pos.le (by linarith)]
    _ ≤ (M : ℝ) ^ ((2 : ℝ) / 3) * (1 + (M : ℝ)⁻¹) - (M : ℝ) ^ ((2 : ℝ) / 3) := by
        gcongr
    _ = (M : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ)⁻¹ := by ring
    _ = (M : ℝ) ^ (-(1 : ℝ) / 3) := hM_pow

private lemma measurableSet_goeEdgeGapEvent {k : ℕ} (s : Fin k → ℝ) (n : ℕ) :
    MeasurableSet {g : Fin (n + 1) × Fin (n + 1) → ℝ | ∀ r : Fin k,
      ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        ((if hr : r.val < n + 1 then
            (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀
              ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
          else 0) - 2) ≤ s r} := by
  have heq :
      {g : Fin (n + 1) × Fin (n + 1) → ℝ | ∀ r : Fin k,
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((if hr : r.val < n + 1 then
              (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀
                ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
            else 0) - 2) ≤ s r} =
      ⋂ r : Fin k, {g : Fin (n + 1) × Fin (n + 1) → ℝ |
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((if hr : r.val < n + 1 then
              (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀
                ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
            else 0) - 2) ≤ s r} := by
    ext g; simp
  rw [heq]
  refine MeasurableSet.iInter fun r ↦ ?_
  by_cases hr : r.val < n + 1
  · simp only [hr, ↓reduceDIte]
    let idx : Fin (Fintype.card (Fin (n + 1))) :=
      ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
    have hlam : Measurable fun g : Fin (n + 1) × Fin (n + 1) → ℝ ↦
        (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀ idx := by
      have hsub : (fun g : Fin (n + 1) × Fin (n + 1) → ℝ ↦
          (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀ idx) =
          fun g ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ *
            (isHermitian_unscaledGoeMatrix (n + 1) g).eigenvalues₀ idx :=
        funext fun g ↦ eigenvalues₀_gaussianEnsemble_one_eq_smul (n + 1) g idx
      rw [hsub]
      have hcont_un : Continuous (fun g : Fin (n + 1) × Fin (n + 1) → ℝ ↦
          (⟨unscaledGoeMatrix (n + 1) g, isHermitian_unscaledGoeMatrix (n + 1) g⟩ :
            {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ // M.IsHermitian})) :=
        (continuous_unscaledGoeMatrix (n + 1)).subtype_mk _
      have hmeas_un : Measurable (fun g ↦
          (isHermitian_unscaledGoeMatrix (n + 1) g).eigenvalues₀ idx) :=
        ((continuous_apply idx).comp (Matrix.continuous_eigenvalues₀.comp hcont_un)).measurable
      exact measurable_const.mul hmeas_un
    exact measurableSet_le (measurable_const.mul (hlam.sub measurable_const)) measurable_const
  · simp only [hr, ↓reduceDIte]
    exact measurableSet_le measurable_const measurable_const

private lemma goeEdgeGapProb_interlacing_step {k m n : ℕ} (hk : k ≤ m + 1)
    (hm : m ≤ n) (hn : n ≤ m + 1) {s : Fin k → ℝ} {δ : ℝ}
    (h1 : 2 * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) ≤ δ)
    (h2 : ∀ r : Fin k, -2 * ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ s r + δ) :
    goeEdgeGapProb s n ≤ goeEdgeGapProb (fun r ↦ s r + δ) m := by
  have hMN : m + 1 ≤ n + 1 := Nat.succ_le_succ hm
  let E_N : Set (Fin (n + 1) × Fin (n + 1) → ℝ) := {g | ∀ r : Fin k,
    ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
      ((if hr : r.val < n + 1 then
          (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀
            ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
        else 0) - 2) ≤ s r}
  let E_M : Set (Fin (m + 1) × Fin (m + 1) → ℝ) := {g | ∀ r : Fin k,
    ((m + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
      ((if hr : r.val < m + 1 then
          (isHermitian_gaussianEnsemble 1 (m + 1) g).eigenvalues₀
            ⟨r.val, by simpa [Fintype.card_fin] using hr⟩
        else 0) - 2) ≤ s r + δ}
  have hsub : E_N ⊆ restrictGaussian (m + 1) (n + 1) hMN ⁻¹' E_M := by
    intro g hg r
    have hrM : r.val < m + 1 := lt_of_lt_of_le r.isLt hk
    have hrN : r.val < n + 1 := lt_of_lt_of_le hrM hMN
    have hg_r := hg r
    simp only [hrN, ↓reduceDIte] at hg_r
    change _ ≤ s r + δ
    rw [dite_eq_left hrM]
    have hlam_M :
        (isHermitian_gaussianEnsemble 1 (m + 1)
            (restrictGaussian (m + 1) (n + 1) hMN g)).eigenvalues₀
          ⟨r.val, by simpa [Fintype.card_fin] using hrM⟩ =
        (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ *
          (isHermitian_unscaledGoeMatrix (m + 1)
            (restrictGaussian (m + 1) (n + 1) hMN g)).eigenvalues₀
            ⟨r.val, by simpa [Fintype.card_fin] using hrM⟩ :=
      eigenvalues₀_gaussianEnsemble_one_eq_smul (m + 1) _ _
    have hlam_N :
        (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀
          ⟨r.val, by simpa [Fintype.card_fin] using hrN⟩ =
        (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
          (isHermitian_unscaledGoeMatrix (n + 1) g).eigenvalues₀
            ⟨r.val, by simpa [Fintype.card_fin] using hrN⟩ :=
      eigenvalues₀_gaussianEnsemble_one_eq_smul (n + 1) g _
    have hinter := eigenvalues₀_unscaledGoeMatrix_restrict_le hMN g ⟨r.val, hrM⟩
    have hkey := rescaled_eigenvalue_interlacing_le (Nat.succ_pos m) hMN hinter
    rw [← hlam_M, ← hlam_N] at hkey
    have hdiff : ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
        ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) := by
      have hle : ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ ((m + 1 + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by norm_num)
      exact (sub_le_sub_right hle _).trans (rpow_two_thirds_succ_sub_le (Nat.succ_pos m))
    push_cast at hkey hdiff ⊢
    refine hkey.trans (max_le (by push_cast at h2; exact h2 r) ?_)
    push_cast at h1
    linarith
  have hmp := measurePreserving_restrictGaussian (m + 1) (n + 1) hMN
  have hmeas_E_M : MeasurableSet E_M := measurableSet_goeEdgeGapEvent (fun r ↦ s r + δ) m
  have hpre_eq :
      (gaussianMatrixMeasure (n + 1)).real (restrictGaussian (m + 1) (n + 1) hMN ⁻¹' E_M) =
        (gaussianMatrixMeasure (m + 1)).real E_M := by
    rw [Measure.real_def, Measure.real_def, hmp.measure_preimage hmeas_E_M.nullMeasurableSet]
  rw [goeEdgeGapProb_def, goeEdgeGapProb_def]
  exact (measureReal_mono hsub).trans_eq hpre_eq

/-- **Asymptotic one-step Cauchy interlacing inequality for GOE edge gap probabilities**:
for any threshold vector `s : Fin k → ℝ` and `δ > 0`, eventually in `M`, every `N ∈ [M, M + 1]`
satisfies `goeEdgeGapProb s (N - 1) ≤ goeEdgeGapProb (fun r ↦ s r + δ) (M - 1)`. -/
theorem goeEdgeGapProb_interlacing_le {k : ℕ} (s : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, ∀ {N : ℕ}, M ≤ N → N ≤ M + 1 →
      goeEdgeGapProb s (N - 1) ≤ goeEdgeGapProb (fun r ↦ s r + δ) (M - 1) := by
  by_cases hk : k = 0
  · subst hk
    refine Filter.Eventually.of_forall fun M N _ _ ↦ ?_
    simp [goeEdgeGapProb_zero_dim]
  · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
    let smin : ℝ := Finset.univ.inf' hne s
    have hsmin : ∀ r : Fin k, smin ≤ s r := fun r ↦ Finset.inf'_le s (Finset.mem_univ r)
    have htend1 : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_div] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul 2
    have hev1 : ∀ᶠ M : ℕ in atTop, 2 * (M : ℝ) ^ (-(1 : ℝ) / 3) ≤ δ :=
      htend1.eventually (Iic_mem_nhds hδ)
    have htend2 : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
    have hev2 : ∀ᶠ M : ℕ in atTop, -2 * (M : ℝ) ^ ((2 : ℝ) / 3) ≤ smin + δ := by
      filter_upwards [htend2.eventually_ge_atTop ((-(smin + δ)) / 2)] with M hM
      linarith
    filter_upwards [hev1, hev2, Filter.eventually_ge_atTop (max 1 k)] with M h1 h2 hMk N hMN hNM
    have hM1 : 1 ≤ M := (le_max_left 1 k).trans hMk
    have hkM : k ≤ M := (le_max_right 1 k).trans hMk
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, (Nat.sub_add_cancel hM1).symm⟩
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel (hM1.trans hMN)).symm⟩
    simp only [Nat.add_sub_cancel]
    exact goeEdgeGapProb_interlacing_step hkM (by omega) (by omega) h1 fun r ↦ by
      linarith [h2, hsmin r]

/-- **Even-to-odd Cauchy interlacing squeeze**: for any `s : Fin k → ℝ` and `δ > 0`, eventually as
`m → ∞`, the odd-size GOE edge gap probability `goeEdgeGapProb s (2 * m)` is sandwiched between
even-size gap probabilities at `s - δ` and `s + δ`. -/
theorem goeEdgeGapProb_even_squeeze {k : ℕ} (s : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      goeEdgeGapProb (fun r ↦ s r - δ) (2 * m + 1) ≤ goeEdgeGapProb s (2 * m) ∧
      goeEdgeGapProb s (2 * m) ≤ goeEdgeGapProb (fun r ↦ s r + δ) (2 * m - 1) := by
  have hev_lo := goeEdgeGapProb_interlacing_le (fun r ↦ s r - δ) hδ
  have hev_hi := goeEdgeGapProb_interlacing_le s hδ
  have h2m1 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  filter_upwards [h2m1.eventually hev_lo, h2m.eventually hev_hi,
    Filter.eventually_ge_atTop 1] with m hlo hhi hm1
  refine ⟨?_, ?_⟩
  · have hstep := hlo (N := 2 * m + 2) (by omega) (by omega)
    simpa [sub_add_cancel] using hstep
  · have hstep := hhi (N := 2 * m + 1) (by omega) (by omega)
    simpa using hstep

/-! ### Part 4: Abstract parity-transfer theorems -/

/-- **Parity transfer of convergence**: if `goeEdgeGapProb t (2 * m + 1)` converges for all `k ≥ 1`
and `t : Fin k → ℝ`, and satisfies uniform boundary anti-concentration along `2 * m + 1`, then
`goeEdgeGapProb s n` converges along all `n : ℕ`. -/
theorem exists_tendsto_goe_edgeGapProb_of_even
    (h_even : ∀ {k : ℕ}, 1 ≤ k → ∀ t : Fin k → ℝ,
      ∃ L : ℝ, Tendsto (fun m ↦ goeEdgeGapProb t (2 * m + 1)) atTop (𝓝 L))
    (h_anti_even : ∀ {k : ℕ}, 1 ≤ k → ∀ (t : Fin k → ℝ) {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∀ᶠ m in atTop,
        goeEdgeGapProb (fun r ↦ t r + 2 * δ) (2 * m + 1) -
          goeEdgeGapProb (fun r ↦ t r - 2 * δ) (2 * m + 1) ≤ ε)
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    ∃ L : ℝ, Tendsto (goeEdgeGapProb s) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := h_even hk s
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hanti⟩ := h_anti_even hk s (by linarith : 0 < ε / 3)
  have hsq := goeEdgeGapProb_even_squeeze s (by linarith : 0 < 2 * δ)
  have hpred : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun m hm ↦ by omega⟩
  have hL_ball : ∀ᶠ m in atTop, |goeEdgeGapProb s (2 * m + 1) - L| < ε / 3 := by
    have h := hL.eventually (Metric.ball_mem_nhds L (by linarith : 0 < ε / 3))
    filter_upwards [h] with m hm
    simpa [Real.dist_eq] using hm
  have hev_even : ∀ᶠ m in atTop, |goeEdgeGapProb s (2 * m) - L| < ε := by
    filter_upwards [hL_ball, hpred.eventually hL_ball, hanti, hpred.eventually hanti, hsq,
      Filter.eventually_ge_atTop 1] with m hmL hmL_p hm_anti hm_anti_p hmsq hm1
    have h2m1_eq : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    have hm_mono_lo :
        goeEdgeGapProb s (2 * m + 1) ≤ goeEdgeGapProb (fun r ↦ s r + 2 * δ) (2 * m + 1) :=
      goeEdgeGapProb_mono (fun _ ↦ by linarith) _
    have hm_mono_hi :
        goeEdgeGapProb (fun r ↦ s r - 2 * δ) (2 * (m - 1) + 1) ≤
          goeEdgeGapProb s (2 * (m - 1) + 1) :=
      goeEdgeGapProb_mono (fun _ ↦ by linarith) _
    have hlo_bound : L - 2 * (ε / 3) < goeEdgeGapProb s (2 * m) := by
      have h1 := (abs_lt.mp hmL).1
      linarith [hmsq.1]
    have hhi_bound : goeEdgeGapProb s (2 * m) < L + 2 * (ε / 3) := by
      have h1 := (abs_lt.mp hmL_p).2
      have h2 := hmsq.2
      rw [h2m1_eq] at h2
      linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hL_ball.and hev_even)
  refine ⟨2 * M₀ + 2, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : M₀ ≤ m := by omega
    exact (hM₀ m hm).2
  · have hm : M₀ ≤ m := by omega
    exact (hM₀ m hm).1.trans (by linarith)

/-- **Parity transfer of uniform boundary anti-concentration**: under the even-size convergence
and even-size anti-concentration hypotheses, `goeEdgeGapProb` satisfies uniform boundary
anti-concentration along all `n : ℕ`. -/
theorem goe_edgeGapProb_anticonc_of_even
    (h_even : ∀ {k : ℕ}, 1 ≤ k → ∀ t : Fin k → ℝ,
      ∃ L : ℝ, Tendsto (fun m ↦ goeEdgeGapProb t (2 * m + 1)) atTop (𝓝 L))
    (h_anti_even : ∀ {k : ℕ}, 1 ≤ k → ∀ (t : Fin k → ℝ) {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∀ᶠ m in atTop,
        goeEdgeGapProb (fun r ↦ t r + 2 * δ) (2 * m + 1) -
          goeEdgeGapProb (fun r ↦ t r - 2 * δ) (2 * m + 1) ≤ ε)
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      goeEdgeGapProb (fun r ↦ s r + 2 * δ) n - goeEdgeGapProb (fun r ↦ s r - 2 * δ) n ≤ ε := by
  obtain ⟨δ, hδ, hanti⟩ := h_anti_even hk s (by linarith : 0 < ε / 2)
  obtain ⟨L_p, hL_p⟩ := exists_tendsto_goe_edgeGapProb_of_even h_even h_anti_even hk
    (fun r ↦ s r + 2 * δ)
  obtain ⟨L_m, hL_m⟩ := exists_tendsto_goe_edgeGapProb_of_even h_even h_anti_even hk
    (fun r ↦ s r - 2 * δ)
  have hdiff : Tendsto (fun n ↦
      goeEdgeGapProb (fun r ↦ s r + 2 * δ) n - goeEdgeGapProb (fun r ↦ s r - 2 * δ) n)
      atTop (𝓝 (L_p - L_m)) := hL_p.sub hL_m
  have hdiff_even : Tendsto (fun m ↦
      goeEdgeGapProb (fun r ↦ s r + 2 * δ) (2 * m + 1) -
        goeEdgeGapProb (fun r ↦ s r - 2 * δ) (2 * m + 1))
      atTop (𝓝 (L_p - L_m)) :=
    hdiff.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have hlim_le : L_p - L_m ≤ ε / 2 := le_of_tendsto hdiff_even hanti
  refine ⟨δ, hδ, ?_⟩
  have hclose := hdiff.eventually (Metric.ball_mem_nhds (L_p - L_m) (by linarith : 0 < ε / 2))
  filter_upwards [hclose] with n hn
  rw [Real.dist_eq] at hn
  linarith [(abs_lt.mp hn).2]

end ProbabilityTheory
