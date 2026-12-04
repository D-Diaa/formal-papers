module

public import PaperLib.Probability.RandomMatrix.MetricTriple.SpectralMeasure

import PaperLib.Probability.RandomMatrix.MetricTriple.KernelApprox
import PaperLib.Probability.RandomMeasure.VagueConvergence
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Square-Integrable Spectral Limit Theorem for Metric Triples

When a metric triple `τ = (X, μ, ρ)` satisfies `dist ∈ L^2(μ ⊗ μ)` — in particular whenever
`(X, dist)` has bounded diameter or is compact — the `n × n` upper-left distance minors
`M_n(ω) = (dist (ω i) (ω j))_{i, j : Fin n}` satisfy almost-sure vague convergence away from `0`
of their linearly rescaled empirical spectral measures `ν_{M_n(ω)}^{(n)}` to the canonical point
spectral measure `τ.pointSpectralMeasure hL2` of the integral operator `I_τ`.

The proof approximates `dist` in `L^2(μ ⊗ μ)` by bounded finite-rank clipped eigenfunction
expansions, bounds the Frobenius and Euclidean operator norms of the empirical approximation errors
via one- and two-dimensional strong laws of large numbers, and passes to eigenvalues using Weyl's
perturbation inequality, Sylvester compression to the finite-dimensional Gram-weighted matrix, and
continuity of finite-dimensional eigenvalue sums.

## Main declarations

* `PaperLib.MeasureTheory.MetricTriple.ae_tendsto_integral_rescaledSpectralMeasure_nat`: for each
  fixed `f : C_c(ℝ, ℝ)` with `0 ∉ tsupport f`, `∫ f dν_{M_n(ω)}^{(n)} → ∫ f dν_τ` almost surely.
* `PaperLib.MeasureTheory.MetricTriple.ae_tendstoVagueAwayFromZero_rescaledSpectralMeasure`: for
  `dist ∈ L^2(μ ⊗ μ)`, `μ^ℕ`-almost surely `ν_{M_n(ω)}^{(n)}` converges vaguely away from `0` to
  `τ.pointSpectralMeasure hL2`.
* `PaperLib.MeasureTheory.MetricTriple.isLimitSpectralMeasure_pointSpectralMeasure`:
  `τ.pointSpectralMeasure` is a limit spectral measure of `τ` at scale `a_n = n`.
* `PaperLib.MeasureTheory.MetricTriple.memLp_two_dist_of_bounded` and
  `PaperLib.MeasureTheory.MetricTriple.isLimitSpectralMeasure_of_bounded`: square-integrability and
  spectral limit theorem for bounded-diameter metric triples.
* `PaperLib.MeasureTheory.MetricTriple.memLp_two_dist_of_compact` and
  `PaperLib.MeasureTheory.MetricTriple.isLimitSpectralMeasure_of_compact`: square-integrability and
  spectral limit theorem for compact metric triples.

## References

* V. Koltchinskii and E. Giné, *Random Matrix Approximation of Spectra of Integral Operators*,
  Bernoulli **6** (2000), no. 1, 113–167, doi:10.2307/3318636.
* A. M. Vershik, *Random metric spaces and universality*, Russian Math. Surveys **59** (2004),
  no. 2, 259–295, doi:10.1070/rm2004v059n02abeh000718.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal

namespace PaperLib.MeasureTheory.MetricTriple

universe u

/-! ### Deterministic matrix perturbation and Frobenius approximation bounds -/

private lemma l2_opNorm_le_sqrt_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) :
    ‖B‖ ≤ √(∑ i : ι, ∑ j : κ, B i j ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
    ← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (B i j))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ i : ι,
      (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans
        LinearMap.toContinuousLinearMap) B x) i = ∑ j : κ, B i j * x j := fun _ ↦ rfl
  simp_rw [hcoord, Real.norm_eq_abs, sq_abs]
  calc ∑ i : ι, (∑ j : κ, B i j * x j) ^ 2
      ≤ ∑ i : ι, (∑ j : κ, B i j ^ 2) * (∑ j : κ, x j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) x
    _ = (∑ i : ι, ∑ j : κ, B i j ^ 2) * ∑ j : κ, x j ^ 2 :=
        (Finset.sum_mul _ _ _).symm

private lemma l2_opNorm_mul_diagonal_transpose_le {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix (Fin n) κ ℝ) (d : κ → ℝ) {η : ℝ} (hη : 0 ≤ η) (hd : ∀ m, |d m| ≤ η) :
    ‖V * Matrix.diagonal d * Vᵀ‖ ≤ ‖Vᵀ * V‖ * η := by
  have hdiag : ‖Matrix.diagonal d‖ ≤ η := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hη).mpr fun m ↦ by simpa [Real.norm_eq_abs] using hd m
  have hVt : Vᵀ = Vᴴ := rfl
  calc ‖V * Matrix.diagonal d * Vᵀ‖
      ≤ ‖V * Matrix.diagonal d‖ * ‖Vᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖V‖ * ‖Matrix.diagonal d‖) * ‖Vᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (‖V‖ * η) * ‖Vᵀ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiag (norm_nonneg _))
          (norm_nonneg _)
    _ = (‖V‖ * ‖V‖) * η := by rw [hVt, Matrix.l2_opNorm_conjTranspose]; ring
    _ = ‖Vᵀ * V‖ * η := by rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hVt]

private lemma isHermitian_rankFactor {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix (Fin n) κ ℝ) (d : κ → ℝ) :
    (U * Matrix.diagonal d * Uᵀ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma sum_comp_eigenvalues_rankFactor {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hle : Fintype.card κ ≤ n) (U : Matrix (Fin n) κ ℝ) (d : κ → ℝ)
    (hB : (U * Matrix.diagonal d * Uᵀ).IsHermitian)
    (hH : (CFC.sqrt (Uᵀ * U) * Matrix.diagonal d * CFC.sqrt (Uᵀ * U)).IsHermitian)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    ∑ k : Fin n, f (hB.eigenvalues k) = ∑ m : κ, f (hH.eigenvalues m) := by
  let G : Matrix κ κ ℝ := Uᵀ * U
  have hG_psd : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self U
  let S : Matrix κ κ ℝ := CFC.sqrt G
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G hG_psd.nonneg
  let D : Matrix κ κ ℝ := Matrix.diagonal d
  have hB_char : (U * D * Uᵀ).charpoly =
      Polynomial.X ^ (n - Fintype.card κ) * (S * D * S).charpoly := by
    have h1 : (U * D * Uᵀ).charpoly = (U * (D * Uᵀ)).charpoly := by
      simp only [Matrix.mul_assoc]
    have h2 : (U * (D * Uᵀ)).charpoly =
        Polynomial.X ^ (n - Fintype.card κ) * ((D * Uᵀ) * U).charpoly := by
      have hcard : Fintype.card κ ≤ Fintype.card (Fin n) := by simpa using hle
      simpa only [Fintype.card_fin] using Matrix.charpoly_mul_comm_of_le U (D * Uᵀ) hcard
    have h3 : ((D * Uᵀ) * U).charpoly = (D * G).charpoly := by
      simp only [G, Matrix.mul_assoc]
    have h4 : (S * D * S).charpoly = (D * G).charpoly := by
      have ha : (S * D * S).charpoly = ((S * D) * S).charpoly := rfl
      rw [ha, Matrix.charpoly_mul_comm (S * D) S, ← Matrix.mul_assoc, hSS]
      exact Matrix.charpoly_mul_comm G D
    exact h1.trans (h2.trans (congrArg (Polynomial.X ^ (n - Fintype.card κ) * ·)
      (h3.trans h4.symm)))
  have hsum := hB.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hH hB_char f
  simpa [hf0] using hsum

private lemma sum_comp_eigenvalues_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d : κ → ℝ) (hD : (Matrix.diagonal d).IsHermitian) (f : ℝ → ℝ) :
    ∑ m : κ, f (hD.eigenvalues m) = ∑ m : κ, f (d m) := by
  have hroots : Finset.univ.val.map hD.eigenvalues = Finset.univ.val.map d := by
    have h1 := hD.roots_charpoly_eq_eigenvalues
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)] at h1
    simpa [Polynomial.roots_X_sub_C] using h1.symm
  have hsum := congrArg (fun s : Multiset ℝ ↦ (s.map f).sum) hroots
  simp only [Multiset.map_map, Function.comp] at hsum
  exact hsum

private lemma sum_comp_eigenvalues_smul_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (a : ℝ) (hMa : (a⁻¹ • M).IsHermitian) (f : ℝ → ℝ) :
    ∑ k : Fin n, f (hMa.eigenvalues k) = ∑ k : Fin n, f (hM.eigenvalues k / a) := by
  have hspec : a⁻¹ • M = Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
      (Matrix.diagonal (fun k ↦ a⁻¹ * hM.eigenvalues k)) := by
    conv_lhs => rw [hM.spectral_theorem, ← map_smul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hchar : (a⁻¹ • M).charpoly =
      (Matrix.diagonal (fun k : Fin n ↦ hM.eigenvalues k / a)).charpoly := by
    conv_lhs =>
      rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [div_eq_mul_inv, mul_comm]
  have hD : (Matrix.diagonal (fun k : Fin n ↦ hM.eigenvalues k / a)).IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have h1 := hMa.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hD
    (by rw [pow_zero, one_mul, hchar]) f
  rw [zero_smul, zero_add] at h1
  exact h1.trans (sum_comp_eigenvalues_diagonal _ hD f)

private lemma sum_comp_eigenvalues_eq_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ k : ι, f (hA.eigenvalues k) = ∑ i : Fin (Fintype.card ι), f (hA.eigenvalues₀ i) := by
  refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))
    (fun i ↦ f (hA.eigenvalues₀ i)) (fun k ↦ f (hA.eigenvalues k)) fun i ↦ ?_).symm
  rw [hA.eigenvalues_apply_equivOfCardEq]

private lemma tendsto_sum_comp_eigenvalues_of_tendsto {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H : ℕ → Matrix κ κ ℝ} {H₀ : Matrix κ κ ℝ}
    (hH : ∀ n, (H n).IsHermitian) (hH₀ : H₀.IsHermitian)
    (hlim : Tendsto H atTop (𝓝 H₀)) (f : C(ℝ, ℝ)) :
    Tendsto (fun n : ℕ ↦ ∑ m : κ, f ((hH n).eigenvalues m))
      atTop (𝓝 (∑ m : κ, f (hH₀.eigenvalues m))) := by
  have hsqrt_lim :
      Tendsto (fun n : ℕ ↦ √(∑ i : κ, ∑ j : κ, (H n i j - H₀ i j) ^ 2)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = √(∑ _ : κ, ∑ _ : κ, (0 : ℝ) ^ 2) := by simp
    rw [h0]
    refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hij := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) i)) j
    have hsub : Tendsto (fun n : ℕ ↦ H n i j - H₀ i j) atTop (𝓝 0) := by
      simpa using hij.sub_const (H₀ i j)
    exact hsub.pow 2
  have heig : ∀ k : Fin (Fintype.card κ),
      Tendsto (fun n : ℕ ↦ (hH n).eigenvalues₀ k) atTop (𝓝 (hH₀.eigenvalues₀ k)) := by
    intro k
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_lim
      (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    calc dist ((hH n).eigenvalues₀ k) (hH₀.eigenvalues₀ k)
        = |(hH n).eigenvalues₀ k - hH₀.eigenvalues₀ k| := Real.dist_eq _ _
      _ ≤ ‖H n - H₀‖ := (hH n).abs_eigenvalues₀_sub_le_norm hH₀ k
      _ ≤ √(∑ i : κ, ∑ j : κ, (H n i j - H₀ i j) ^ 2) :=
          l2_opNorm_le_sqrt_sum_sq (H n - H₀)
  simp_rw [sum_comp_eigenvalues_eq_eigenvalues₀ _ f]
  exact tendsto_finsetSum Finset.univ fun k _ ↦ (f.continuous.continuousAt.tendsto.comp (heig k))

private lemma tendsto_cfc_sqrt_of_tendsto {A : Type*} [NonUnitalNormedRing A] [StarRing A]
    [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [PartialOrder A]
    [StarOrderedRing A] [NonnegSpectrumClass ℝ A]
    [NonUnitalIsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    [ContinuousStar A] [CompleteSpace A]
    {g : ℕ → A} {g₀ : A} (hg : ∀ n, 0 ≤ g n) (hg₀ : 0 ≤ g₀)
    (hlim : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n : ℕ ↦ CFC.sqrt (g n)) atTop (𝓝 (CFC.sqrt g₀)) := by
  have hwithin : Tendsto g atTop (𝓝[{a : A | 0 ≤ a}] g₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hg⟩
  exact (CFC.continuousOn_sqrt.continuousWithinAt hg₀).tendsto.comp hwithin

private lemma posSemidef_gramIntegral (τ : MetricTriple.{u}) {κ : Type*} [Finite κ]
    (g : κ → τ → ℝ) (hg_meas : ∀ m, Measurable (g m)) {B : ℝ}
    (hg_bound : ∀ m x, |g m x| ≤ B) :
    (Matrix.of fun m₁ m₂ : κ ↦ ∫ x : τ, g m₁ x * g m₂ x ∂τ.measure).PosSemidef := by
  have := Fintype.ofFinite κ
  let G : Matrix κ κ ℝ := Matrix.of fun m₁ m₂ : κ ↦ ∫ x : τ, g m₁ x * g m₂ x ∂τ.measure
  have hG_herm : G.IsHermitian := by
    ext m₁ m₂
    simp [G, mul_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hG_herm, fun v ↦ ?_⟩
  have hint : ∀ m₁ m₂ : κ, Integrable (fun x : τ ↦ (v m₁ * g m₁ x) * (v m₂ * g m₂ x))
      τ.measure := fun m₁ m₂ ↦ by
    refine Integrable.of_bound
      (((measurable_const.mul (hg_meas m₁)).mul (measurable_const.mul (hg_meas m₂)))
        |>.aestronglyMeasurable)
      ((|v m₁| * B) * (|v m₂| * B)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hB0 : 0 ≤ B := (abs_nonneg (g m₁ x)).trans (hg_bound m₁ x)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hg_bound m₁ x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hg_bound m₂ x) (abs_nonneg _))
      (by positivity) (by positivity)
  have hquad : star v ⬝ᵥ G.mulVec v = ∫ x : τ, (∑ m : κ, v m * g m x) ^ 2 ∂τ.measure := by
    simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, star_trivial]
    have h1 : (∑ m₁ : κ, v m₁ * ∑ m₂ : κ, (∫ x : τ, g m₁ x * g m₂ x ∂τ.measure) * v m₂) =
        ∑ m₁ : κ, ∑ m₂ : κ, ∫ x : τ, (v m₁ * g m₁ x) * (v m₂ * g m₂ x) ∂τ.measure := by
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have h2 : (∑ m₁ : κ, ∑ m₂ : κ, ∫ x : τ, (v m₁ * g m₁ x) * (v m₂ * g m₂ x) ∂τ.measure) =
        ∫ x : τ, ∑ m₁ : κ, ∑ m₂ : κ, (v m₁ * g m₁ x) * (v m₂ * g m₂ x) ∂τ.measure := by
      simp_rw [← integral_finsetSum Finset.univ fun m₂ _ ↦ hint _ m₂]
      exact (integral_finsetSum Finset.univ fun m₁ _ ↦
        integrable_finsetSum Finset.univ fun m₂ _ ↦ hint m₁ m₂).symm
    rw [h1, h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m₁ _ ↦ (Finset.mul_sum _ _ _).symm
  change 0 ≤ star v ⬝ᵥ G.mulVec v
  rw [hquad]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma sq_sub_le_two_mul_sq_add_two_mul_sq (a b c : ℝ) :
    (a - c) ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * (b - c) ^ 2 := by
  nlinarith [sq_nonneg ((a - b) - (b - c))]

private lemma sum_range_sq_decomp (g : ℕ → ℝ) (H : ℕ → ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (4 * g i + 4 * g j + 2 * H i j) =
    8 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g i) +
    2 * ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, H i j) / (n : ℝ) ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]
  field_simp
  ring

private def sampleFeatureMat {τ : Type*} (n : ℕ) {s : Type*} (ψ : s → τ → ℝ) (ω : ℕ → τ)
    (S : Finset s) : Matrix (Fin n) S ℝ :=
  Matrix.of fun i m ↦ (1 / √(n : ℝ)) * ψ m.1 (ω i.1)

private def sampleRankMat {τ : Type*} (n : ℕ) {s : Type*} [DecidableEq s]
    (ν : s → ℝ) (ψ : s → τ → ℝ) (ω : ℕ → τ) (S : Finset s) : Matrix (Fin n) (Fin n) ℝ :=
  sampleFeatureMat n ψ ω S * Matrix.diagonal (fun m : S ↦ ν m.1) * (sampleFeatureMat n ψ ω S)ᵀ

private lemma entrywise_rankFactor {τ : Type*} {n : ℕ} {s : Type*} [DecidableEq s]
    (ν : s → ℝ) (ψ : s → τ → ℝ) (ω : ℕ → τ) (S : Finset s) (hn_pos : (0 : ℝ) < (n : ℝ))
    (i j : Fin n) :
    sampleRankMat n ν ψ ω S i j =
      (n : ℝ)⁻¹ * ∑ m ∈ S, ν m * (ψ m (ω i.1) * ψ m (ω j.1)) := by
  have hsq_rt : (1 / √(n : ℝ)) * (1 / √(n : ℝ)) = (n : ℝ)⁻¹ := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hn_pos.le, one_div]
  simp only [sampleRankMat, sampleFeatureMat, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  calc ∑ m : S, ((1 / √(n : ℝ)) * ψ m.1 (ω i.1)) * ν m.1 * ((1 / √(n : ℝ)) * ψ m.1 (ω j.1))
      = ∑ m : S, (n : ℝ)⁻¹ * (ν m.1 * (ψ m.1 (ω i.1) * ψ m.1 (ω j.1))) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [← hsq_rt]; ring
    _ = (n : ℝ)⁻¹ * ∑ m : S, ν m.1 * (ψ m.1 (ω i.1) * ψ m.1 (ω j.1)) :=
        (Finset.mul_sum _ _ _).symm
    _ = (n : ℝ)⁻¹ * ∑ m ∈ S, ν m * (ψ m (ω i.1) * ψ m (ω j.1)) := by
        rw [Finset.sum_coe_sort S fun m ↦ ν m * (ψ m (ω i.1) * ψ m (ω j.1))]

private lemma eventually_l2_opNorm_sub_lt {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : ℕ → Matrix κ κ ℝ} {M₀ : Matrix κ κ ℝ} (hlim : Tendsto M atTop (𝓝 M₀))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ‖M n - M₀‖ < r := by
  have hsqrt : Tendsto (fun n : ℕ ↦ √(∑ i : κ, ∑ j : κ, (M n i j - M₀ i j) ^ 2))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = √(∑ _ : κ, ∑ _ : κ, (0 : ℝ) ^ 2) := by simp
    rw [h0]
    refine Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
    simpa using (((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) i)) j).sub_const (M₀ i j)).pow 2
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
    (fun _ ↦ norm_nonneg _) (fun n ↦ l2_opNorm_le_sqrt_sum_sq (M n - M₀))).eventually
    (gt_mem_nhds hr)

private lemma opNorm_sampleDistanceMatrix_sub_rankKernel_le (τ : MetricTriple.{u}) (ω : ℕ → τ)
    {s : Type*} [DecidableEq s] (ν : s → ℝ) (ψ : s → τ → ℝ) (F : Finset s)
    (g : τ → ℝ) (H : τ × τ → ℝ) {M η : ℝ} (hη : 0 ≤ η)
    (hH_def : ∀ x y : τ, H (x, y) = min (dist x y) M - ∑ m ∈ F, ν m * (ψ m x * ψ m y))
    (htrunc : ∀ x y : τ, (dist x y - min (dist x y) M) ^ 2 ≤ 2 * g x ^ 2 + 2 * g y ^ 2)
    {n : ℕ} (hn1 : 1 ≤ n)
    (htrunc_n : 8 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i) ^ 2) +
      2 * ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, H (ω i, ω j) ^ 2) / (n : ℝ) ^ 2) ≤
      (η / 2) ^ 2) :
    ‖(n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - sampleRankMat n ν ψ ω F‖ ≤ η / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let B_F : Matrix (Fin n) (Fin n) ℝ := sampleRankMat n ν ψ ω F
  let K : τ × τ → ℝ := fun p ↦ ∑ m ∈ F, ν m * (ψ m p.1 * ψ m p.2)
  have h1 := l2_opNorm_le_sqrt_sum_sq ((n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - B_F)
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n,
      (((n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - B_F) i j) ^ 2) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (dist (ω i) (ω j) - K (ω i, ω j)) ^ 2 := by
    have hterm : ∀ i j : Fin n,
        (((n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - B_F) i j) ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * (dist (ω i.1) (ω j.1) - K (ω i.1, ω j.1)) ^ 2 := by
      intro i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, sampleDistanceMatrix_apply, smul_eq_mul,
        B_F, K]
      rw [entrywise_rankFactor ν ψ ω F hn_pos i j]
      ring
    have hinner : ∀ i : ℕ,
        (∑ j : Fin n, (dist (ω i) (ω j.1) - K (ω i, ω j.1)) ^ 2) =
        ∑ j ∈ Finset.range n, (dist (ω i) (ω j) - K (ω i, ω j)) ^ 2 := fun i ↦
      Fin.sum_univ_eq_sum_range (fun j ↦ (dist (ω i) (ω j) - K (ω i, ω j)) ^ 2) n
    simp_rw [hterm, ← Finset.mul_sum, hinner]
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ ∑ j ∈ Finset.range n, (dist (ω i) (ω j) - K (ω i, ω j)) ^ 2) n]
  have hsum_le : (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (dist (ω i) (ω j) - K (ω i, ω j)) ^ 2 ≤ (η / 2) ^ 2 := by
    have hpt : ∀ i j : ℕ, (dist (ω i) (ω j) - K (ω i, ω j)) ^ 2 ≤
        4 * g (ω i) ^ 2 + 4 * g (ω j) ^ 2 + 2 * H (ω i, ω j) ^ 2 := fun i j ↦ by
      have h2 := sq_sub_le_two_mul_sq_add_two_mul_sq
        (dist (ω i) (ω j)) (min (dist (ω i) (ω j)) M) (K (ω i, ω j))
      rw [← hH_def (ω i) (ω j)] at h2
      linarith [htrunc (ω i) (ω j)]
    calc (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (dist (ω i) (ω j) - K (ω i, ω j)) ^ 2
        ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (4 * g (ω i) ^ 2 + 4 * g (ω j) ^ 2 + 2 * H (ω i, ω j) ^ 2) := by
          gcongr with i _ j _
          exact hpt i j
      _ = 8 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i) ^ 2) +
          2 * ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, H (ω i, ω j) ^ 2) / (n : ℝ) ^ 2) :=
          sum_range_sq_decomp (fun i ↦ g (ω i) ^ 2) (fun i j ↦ H (ω i, ω j) ^ 2) hn1
      _ ≤ (η / 2) ^ 2 := htrunc_n
  calc ‖(n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - B_F‖
      ≤ √(∑ i : Fin n, ∑ j : Fin n,
          (((n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - B_F) i j) ^ 2) := h1
    _ = √((n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (dist (ω i) (ω j) - K (ω i, ω j)) ^ 2) := by rw [hsum_eq]
    _ ≤ √((η / 2) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = η / 2 := Real.sqrt_sq (by positivity)

private lemma sampleRankMat_sub_eq_sdiff {τ : Type*} {n : ℕ} {s : Type*} [DecidableEq s]
    (ν : s → ℝ) (ψ : s → τ → ℝ) (ω : ℕ → τ) (hn_pos : (0 : ℝ) < (n : ℝ))
    {S₁ S₂ : Finset s} (hS₁₂ : S₁ ⊆ S₂) :
    sampleRankMat n ν ψ ω S₂ - sampleRankMat n ν ψ ω S₁ =
      sampleRankMat n ν ψ ω (S₂ \ S₁) := by
  ext i j
  simp only [Matrix.sub_apply]
  rw [entrywise_rankFactor ν ψ ω S₂ hn_pos i j, entrywise_rankFactor ν ψ ω S₁ hn_pos i j,
    entrywise_rankFactor ν ψ ω (S₂ \ S₁) hn_pos i j]
  have hsum_eq : ∑ x ∈ S₂, ν x * (ψ x (ω i.1) * ψ x (ω j.1)) =
      ∑ x ∈ S₁, ν x * (ψ x (ω i.1) * ψ x (ω j.1)) +
      ∑ x ∈ S₂ \ S₁, ν x * (ψ x (ω i.1) * ψ x (ω j.1)) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hS₁₂]
  rw [hsum_eq, mul_add]
  ring

private lemma opNorm_sampleDistanceMatrix_sub_sampleRankMat_lt {τ : MetricTriple.{u}} (ω : ℕ → τ)
    {s : Type*} [DecidableEq s] (ν : s → ℝ) (ψ : s → τ → ℝ) {S F : Finset s} (hSF : S ⊆ F)
    {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) {η r : ℝ} (hr : 0 < r)
    (hFrob : ‖(n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - sampleRankMat n ν ψ ω F‖ ≤ η / 2)
    (hS_out : ∀ m : s, m ∉ S → |ν m| ≤ r)
    (hG_rem : ‖(sampleFeatureMat n ψ ω (F \ S))ᵀ * sampleFeatureMat n ψ ω (F \ S)‖ < 2) :
    ‖(n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - sampleRankMat n ν ψ ω S‖ < η / 2 + 2 * r := by
  have hRem_err : ‖sampleRankMat n ν ψ ω (F \ S)‖ < 2 * r := by
    have hd_rem : ∀ m : ↥(F \ S), |ν m.1| ≤ r := fun m ↦
      hS_out m.1 (Finset.mem_sdiff.mp m.2).2
    exact (l2_opNorm_mul_diagonal_transpose_le (sampleFeatureMat n ψ ω (F \ S))
      (fun m : ↥(F \ S) ↦ ν m.1) hr.le hd_rem).trans_lt (mul_lt_mul_of_pos_right hG_rem hr)
  have htri : ‖(n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - sampleRankMat n ν ψ ω S‖ ≤
      ‖(n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - sampleRankMat n ν ψ ω F‖ +
        ‖sampleRankMat n ν ψ ω (F \ S)‖ := by
    calc ‖(n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - sampleRankMat n ν ψ ω S‖
        = ‖((n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - sampleRankMat n ν ψ ω F) +
            sampleRankMat n ν ψ ω (F \ S)‖ := by
          rw [← sampleRankMat_sub_eq_sdiff ν ψ ω hn_pos hSF]
          congr 1; abel
      _ ≤ ‖(n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - sampleRankMat n ν ψ ω F‖ +
            ‖sampleRankMat n ν ψ ω (F \ S)‖ := norm_add_le _ _
  linarith

private lemma spectral_diff_lt_of_perturbation (τ : MetricTriple.{u}) (ω : ℕ → τ)
    {s : Type*} [DecidableEq s] (ν : s → ℝ) (ψ : s → τ → ℝ) (F₀ F₂ F : Finset s)
    (hF₀_F₂ : F₀ ⊆ F₂) (hF₂_F : F₂ ⊆ F)
    {f : C_c(ℝ, ℝ)} {δ δ₀ η₁ η ε : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δ / 8) (hη_pos : 0 < η)
    (hη_le_δ : η ≤ δ / 8) (hη_lt_η₁ : 3 * η < η₁)
    (hf_vanish : ∀ x : ℝ, |x| ≤ δ → f x = 0) (hf_zero : f 0 = 0)
    (huc_small : ∀ x y : ℝ, |x - y| < η₁ → |f x - f y| < ε / (3 * ((F₀.card : ℝ) + 1)))
    (hF₀_out : ∀ m : s, m ∉ F₀ → |ν m| ≤ δ₀) (hF₂_out : ∀ m : s, m ∉ F₂ → |ν m| ≤ η)
    {n : ℕ} (hn1 : 1 ≤ n) (hnF₂ : F₂.card ≤ n)
    (hFrob_err : ‖(n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω - sampleRankMat n ν ψ ω F‖ ≤ η / 2)
    (hG_rem : ‖(sampleFeatureMat n ψ ω (F \ F₂))ᵀ * sampleFeatureMat n ψ ω (F \ F₂)‖ < 2)
    (hG_rem₀ : ‖(sampleFeatureMat n ψ ω (F \ F₀))ᵀ * sampleFeatureMat n ψ ω (F \ F₀)‖ < 2)
    {H_n H_inf : Matrix F₂ F₂ ℝ} (hH_n : H_n.IsHermitian) (hH_inf : H_inf.IsHermitian)
    (hH_eq : H_n = CFC.sqrt ((sampleFeatureMat n ψ ω F₂)ᵀ * sampleFeatureMat n ψ ω F₂) *
      Matrix.diagonal (fun m : F₂ ↦ ν m.1) *
      CFC.sqrt ((sampleFeatureMat n ψ ω F₂)ᵀ * sampleFeatureMat n ψ ω F₂))
    (hH_n_close : |∑ m : F₂, f (hH_n.eigenvalues m) - ∑ m : F₂, f (hH_inf.eigenvalues m)| < ε / 3)
    {I_lim : ℝ} (hH_inf_close : |∑ m : F₂, f (hH_inf.eigenvalues m) - I_lim| < ε / 3) :
    |∫ x, f x ∂(rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ)) -
      I_lim| < ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let A_n : Matrix (Fin n) (Fin n) ℝ := (n : ℝ)⁻¹ • τ.sampleDistanceMatrix n ω
  let B₂ : Matrix (Fin n) (Fin n) ℝ := sampleRankMat n ν ψ ω F₂
  let B₀ : Matrix (Fin n) (Fin n) ℝ := sampleRankMat n ν ψ ω F₀
  have hA_n_herm : A_n.IsHermitian :=
    (τ.isHermitian_sampleDistanceMatrix n ω).smul (IsSelfAdjoint.all _)
  have hB₂_herm : B₂.IsHermitian :=
    isHermitian_rankFactor (sampleFeatureMat n ψ ω F₂) (fun m : F₂ ↦ ν m.1)
  have hB₀_herm : B₀.IsHermitian :=
    isHermitian_rankFactor (sampleFeatureMat n ψ ω F₀) (fun m : F₀ ↦ ν m.1)
  have hOp_err₂ : ‖A_n - B₂‖ < 3 * η := by
    have hlt := opNorm_sampleDistanceMatrix_sub_sampleRankMat_lt ω ν ψ hF₂_F hn_pos hη_pos
      hFrob_err hF₂_out hG_rem
    linarith
  have hOp_err₀ : ‖A_n - B₀‖ ≤ 5 * (δ / 8) := by
    have hlt := opNorm_sampleDistanceMatrix_sub_sampleRankMat_lt ω ν ψ (hF₀_F₂.trans hF₂_F)
      hn_pos hδ₀_pos hFrob_err hF₀_out hG_rem₀
    linarith
  have hB₀_B₂_err : ‖B₂ - B₀‖ ≤ δ := by
    have htri : ‖B₂ - B₀‖ ≤ ‖A_n - B₀‖ + ‖A_n - B₂‖ := by
      calc ‖B₂ - B₀‖ = ‖(A_n - B₀) - (A_n - B₂)‖ := by congr 1; abel
        _ ≤ ‖A_n - B₀‖ + ‖A_n - B₂‖ := norm_sub_le _ _
    linarith
  have hRank_le : B₀.rank ≤ F₀.card := by
    let V₀ : Matrix (Fin n) F₀ ℝ := sampleFeatureMat n ψ ω F₀
    let D₀ : Matrix F₀ F₀ ℝ := Matrix.diagonal (fun m : F₀ ↦ ν m.1)
    change (V₀ * D₀ * V₀ᵀ).rank ≤ F₀.card
    have h1 : (V₀ * D₀ * V₀ᵀ).rank ≤ (V₀ * D₀).rank := Matrix.rank_mul_le_left _ _
    have h2 : (V₀ * D₀).rank ≤ D₀.rank := Matrix.rank_mul_le_right _ _
    have h3 : D₀.rank ≤ Fintype.card F₀ := Matrix.rank_le_card_width _
    simpa [Fintype.card_coe] using (h1.trans h2).trans h3
  have hWeyl_sum :
      |∑ k : Fin n, f (hA_n_herm.eigenvalues k) - ∑ k : Fin n, f (hB₂_herm.eigenvalues k)| <
        ε / 3 := by
    rw [sum_comp_eigenvalues_eq_eigenvalues₀ hA_n_herm f,
      sum_comp_eigenvalues_eq_eigenvalues₀ hB₂_herm f, ← Finset.sum_sub_distrib]
    let S_nz : Finset (Fin (Fintype.card (Fin n))) :=
      Finset.univ.filter (fun i ↦ hB₀_herm.eigenvalues₀ i ≠ 0)
    have hS_nz_card : S_nz.card ≤ F₀.card := by
      have hcard_eq : S_nz.card =
          Fintype.card {i : Fin (Fintype.card (Fin n)) // hB₀_herm.eigenvalues₀ i ≠ 0} :=
        (Fintype.card_subtype _).symm
      rw [hcard_eq, ← hB₀_herm.rank_eq_card_non_zero_eigenvalues₀]
      exact hRank_le
    have hterm_zero : ∀ i : Fin (Fintype.card (Fin n)), i ∉ S_nz →
        |f (hA_n_herm.eigenvalues₀ i) - f (hB₂_herm.eigenvalues₀ i)| = 0 := by
      intro i hi
      simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      have hweylA := hA_n_herm.abs_eigenvalues₀_sub_le_norm hB₀_herm i
      have hweylB := hB₂_herm.abs_eigenvalues₀_sub_le_norm hB₀_herm i
      rw [hi, sub_zero] at hweylA hweylB
      rw [hf_vanish _ (by linarith), hf_vanish _ (by linarith), sub_zero, abs_zero]
    have hterm_small : ∀ i : Fin (Fintype.card (Fin n)),
        |f (hA_n_herm.eigenvalues₀ i) - f (hB₂_herm.eigenvalues₀ i)| ≤
          ε / (3 * ((F₀.card : ℝ) + 1)) := fun i ↦
      (huc_small _ _ ((hA_n_herm.abs_eigenvalues₀_sub_le_norm hB₂_herm i).trans_lt
        (hOp_err₂.trans hη_lt_η₁))).le
    have hε_pos : 0 < ε := by
      let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
      have hlt := huc_small _ _ ((hA_n_herm.abs_eigenvalues₀_sub_le_norm hB₂_herm i₀).trans_lt
        (hOp_err₂.trans hη_lt_η₁))
      by_contra hle
      push Not at hle
      have hnonpos : ε / (3 * ((F₀.card : ℝ) + 1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (by positivity)
      linarith [abs_nonneg (f (hA_n_herm.eigenvalues₀ i₀) - f (hB₂_herm.eigenvalues₀ i₀))]
    calc |∑ i : Fin (Fintype.card (Fin n)),
            (f (hA_n_herm.eigenvalues₀ i) - f (hB₂_herm.eigenvalues₀ i))|
        ≤ ∑ i : Fin (Fintype.card (Fin n)),
            |f (hA_n_herm.eigenvalues₀ i) - f (hB₂_herm.eigenvalues₀ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S_nz, |f (hA_n_herm.eigenvalues₀ i) - f (hB₂_herm.eigenvalues₀ i)| :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hterm_zero i hi).symm
      _ ≤ ∑ _ ∈ S_nz, ε / (3 * ((F₀.card : ℝ) + 1)) :=
          Finset.sum_le_sum fun i _ ↦ hterm_small i
      _ = (S_nz.card : ℝ) * (ε / (3 * ((F₀.card : ℝ) + 1))) := by simp
      _ ≤ (F₀.card : ℝ) * (ε / (3 * ((F₀.card : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_nz_card) (by positivity)
      _ < ε / 3 := by
          have hpos : 0 < ε / (3 * ((F₀.card : ℝ) + 1)) := by positivity
          calc (F₀.card : ℝ) * (ε / (3 * ((F₀.card : ℝ) + 1)))
              < ((F₀.card : ℝ) + 1) * (ε / (3 * ((F₀.card : ℝ) + 1))) :=
                mul_lt_mul_of_pos_right (lt_add_one _) hpos
            _ = ε / 3 := by
                have hne : (F₀.card : ℝ) + 1 ≠ 0 := by positivity
                field_simp
  have hH_herm' : (CFC.sqrt ((sampleFeatureMat n ψ ω F₂)ᵀ * sampleFeatureMat n ψ ω F₂) *
      Matrix.diagonal (fun m : F₂ ↦ ν m.1) *
      CFC.sqrt ((sampleFeatureMat n ψ ω F₂)ᵀ * sampleFeatureMat n ψ ω F₂)).IsHermitian :=
    hH_eq ▸ hH_n
  have hRank_sum :
      ∑ k : Fin n, f (hB₂_herm.eigenvalues k) = ∑ m : F₂, f (hH_n.eigenvalues m) := by
    have h1 := sum_comp_eigenvalues_rankFactor (by simpa [Fintype.card_coe] using hnF₂)
      (sampleFeatureMat n ψ ω F₂) (fun m : F₂ ↦ ν m.1) hB₂_herm hH_herm' hf_zero
    subst hH_eq
    exact h1
  have hInt_eq :
      ∫ x, f x ∂(rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ)) =
      ∑ k : Fin n, f (hA_n_herm.eigenvalues k) := by
    rw [integral_rescaledSpectralMeasure]
    exact (sum_comp_eigenvalues_smul_inv (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ)
      hA_n_herm f).symm
  rw [hInt_eq]
  calc |∑ k : Fin n, f (hA_n_herm.eigenvalues k) - I_lim|
      ≤ |∑ k : Fin n, f (hA_n_herm.eigenvalues k) - ∑ k : Fin n, f (hB₂_herm.eigenvalues k)| +
        |∑ m : F₂, f (hH_n.eigenvalues m) - I_lim| := by
          rw [← hRank_sum]
          exact abs_sub_le _ _ _
    _ ≤ |∑ k : Fin n, f (hA_n_herm.eigenvalues k) - ∑ k : Fin n, f (hB₂_herm.eigenvalues k)| +
        (|∑ m : F₂, f (hH_n.eigenvalues m) - ∑ m : F₂, f (hH_inf.eigenvalues m)| +
         |∑ m : F₂, f (hH_inf.eigenvalues m) - I_lim|) := by
          gcongr
          exact abs_sub_le _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by gcongr
    _ = ε := by ring

/-! ### Main spectral limit theorems -/

/-- For a fixed test function `f : C_c(ℝ, ℝ)` with `0 ∉ tsupport f` and a metric triple `τ` with
`dist ∈ L^2(μ ⊗ μ)`, `μ^ℕ`-almost surely `∫ f dν_{M_n(ω)}^{(n)} → ∫ f dν_τ`. -/
theorem ae_tendsto_integral_rescaledSpectralMeasure_nat (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure))
    (f : C_c(ℝ, ℝ)) (hf0 : (0 : ℝ) ∉ tsupport f) :
    ∀ᵐ ω ∂τ.sampleMeasure,
      Tendsto (fun n : ℕ ↦
        ∫ x, f x ∂(rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ)))
        atTop (𝓝 (∫ x, f x ∂(τ.pointSpectralMeasure hL2))) := by
  classical
  obtain ⟨s, b, ν, hb, hev, hsum⟩ := τ.exists_hilbertBasis_integralOperator hL2
  obtain ⟨δ₁, hδ₁_pos, hball⟩ :=
    Metric.isOpen_iff.mp isClosed_closure.isOpen_compl (0 : ℝ) hf0
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  have hf_vanish : ∀ x : ℝ, |x| ≤ δ → f x = 0 := fun x hx ↦ by
    refine image_eq_zero_of_notMem_tsupport (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    dsimp only [δ] at hx
    linarith
  have hf_zero : f 0 = 0 := hf_vanish 0 (by simp [hδ_pos.le])
  suffices hrat : ∀ q : ℕ, ∀ᵐ ω ∂τ.sampleMeasure,
      ∀ᶠ n : ℕ in atTop,
        |∫ x, f x ∂(rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ)) -
          ∫ x, f x ∂(τ.pointSpectralMeasure hL2)| < 1 / ((q : ℝ) + 1) by
    rw [← ae_all_iff] at hrat
    filter_upwards [hrat] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω q)
    exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).trans hq⟩
  intro q
  let ε : ℝ := 1 / ((q : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  let δ₀ : ℝ := min (δ / 8) 1
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) one_pos
  let F₀ : Finset s := (finite_setOf_le_abs_eigenvalues ν hsum hδ₀_pos).toFinset
  let R₀ : ℕ := F₀.card
  have huc_eps : ∃ η₁ > 0, ∀ x y : ℝ, |x - y| < η₁ →
      |f x - f y| < ε / (3 * ((R₀ : ℝ) + 1)) := by
    have hpos : 0 < ε / (3 * ((R₀ : ℝ) + 1)) := by positivity
    obtain ⟨η₁, hη₁, huc⟩ := Metric.uniformContinuous_iff.mp
      (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous) _ hpos
    exact ⟨η₁, hη₁, fun x y hxy ↦ huc (by simpa [Real.dist_eq] using hxy)⟩
  obtain ⟨η₁, hη₁_pos, huc_small⟩ := huc_eps
  let η : ℝ := min (η₁ / 4) δ₀
  have hη_pos : 0 < η := lt_min (by positivity) hδ₀_pos
  have hη_le_δ₀ : η ≤ δ₀ := min_le_right _ _
  have hη_lt_η₁ : 3 * η < η₁ := by
    have : η ≤ η₁ / 4 := min_le_left _ _
    linarith
  have hη_le_δ : η ≤ δ / 8 := hη_le_δ₀.trans (min_le_left _ _)
  let F₂ : Finset s := (finite_setOf_le_abs_eigenvalues ν hsum hη_pos).toFinset
  have hF₀_sub_F₂ : F₀ ⊆ F₂ := by
    intro m hm
    simp only [F₀, F₂, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm ⊢
    exact le_trans hη_le_δ₀ hm
  have hδ_sub_F₂ : (finite_setOf_le_abs_eigenvalues ν hsum hδ_pos).toFinset ⊆ F₂ := by
    intro m hm
    simp only [F₂, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm ⊢
    exact le_trans (by linarith) hm
  have hint_f_F₂ : ∫ x, f x ∂(τ.pointSpectralMeasure hL2) = ∑ m ∈ F₂, f (ν m) := by
    rw [integral_pointSpectralMeasure_of_zero_notMem_tsupport
      τ hL2 b ν hb hev hsum hδ_pos hf_vanish]
    refine Finset.sum_subset hδ_sub_F₂ fun m _ hm0 ↦ ?_
    rw [Set.Finite.mem_toFinset] at hm0
    exact hf_vanish (ν m) (not_le.mp hm0).le
  let θ : ℝ := η / 4
  have hθ_pos : 0 < θ := by positivity
  have hsq : Integrable (fun p : τ × τ ↦ dist p.1 p.2 ^ 2) (τ.measure.prod τ.measure) :=
    (memLp_two_iff_integrable_sq (continuous_dist (α := τ)).measurable.aestronglyMeasurable).mp hL2
  obtain ⟨z₀, hz₀⟩ := hsq.prod_left_ae.exists
  let g_trunc : ℕ → τ → ℝ := fun M x ↦
    if (M : ℝ) / 2 < dist x z₀ then 2 * dist x z₀ else 0
  have hg_trunc_meas : ∀ M, Measurable (g_trunc M) := fun M ↦
    Measurable.ite (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
      (continuous_const.mul (continuous_id.dist continuous_const)).measurable measurable_const
  have hg_trunc_int : ∀ M, Integrable (fun x ↦ g_trunc M x ^ 2) τ.measure := fun M ↦ by
    refine (hz₀.const_mul 4).mono' ((hg_trunc_meas M).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [g_trunc]
    split_ifs
    · nlinarith [sq_nonneg (dist x z₀)]
    · rw [zero_pow (by norm_num)]
      positivity
  have hM_lim := tendsto_integral_trunc_excess_sq τ z₀ hz₀
  obtain ⟨M, hM⟩ :=
    (hM_lim.eventually (gt_mem_nhds (show (0 : ℝ) < θ ^ 2 / 16 by positivity))).exists
  have hM_bound : 4 * ∫ x, g_trunc M x ^ 2 ∂τ.measure < θ ^ 2 / 4 := by
    dsimp only [g_trunc] at hM ⊢
    linarith
  obtain ⟨F, hF₂_F, hF_L2⟩ := exists_finset_norm_sq_kernelLp_sub_sum_lt τ hL2 b ν hb hev F₂
    (show (0 : ℝ) < θ ^ 2 / 4 by positivity)
  have hF₀_F : F₀ ⊆ F := hF₀_sub_F₂.trans hF₂_F
  have hφ_ex : ∀ m : s, ∃ φ : τ → ℝ, Measurable φ ∧ (φ =ᵐ[τ.measure] b m) := fun m ↦
    ⟨(Lp.memLp (b m)).aestronglyMeasurable.mk (b m),
      (Lp.memLp (b m)).aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      (Lp.memLp (b m)).aestronglyMeasurable.ae_eq_mk.symm⟩
  choose φ hφ_meas hφ_ae using hφ_ex
  have hφ_mem : ∀ m : s, MemLp (φ m) 2 τ.measure := fun m ↦
    (Lp.memLp (b m)).ae_eq (hφ_ae m).symm
  let clip : ℕ → ℝ → ℝ := fun L t ↦ max (-(L : ℝ)) (min (L : ℝ) t)
  have hclip_meas : ∀ L : ℕ, Measurable (clip L) := fun L ↦
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hclip_bound : ∀ (L : ℕ) (t : ℝ), |clip L t| ≤ (L : ℝ) := fun L t ↦ by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let K_FL : ℕ → τ × τ → ℝ := fun L p ↦
    ∑ m ∈ F, ν m * (clip L (φ m p.1) * clip L (φ m p.2))
  have hK_ev : ∀ᶠ L : ℕ in atTop,
      ∫ p : τ × τ, (dist p.1 p.2 - K_FL L p) ^ 2 ∂(τ.measure.prod τ.measure) < θ ^ 2 / 4 :=
    eventually_integral_dist_sub_clipRankKernel_sq_lt τ hL2 b ν F φ hφ_meas hφ_ae hφ_mem hF_L2
  let G_inf : ∀ (S : Finset s) (L : ℕ), Matrix S S ℝ := fun S L ↦
    Matrix.of fun m₁ m₂ ↦ ∫ x : τ, clip L (φ m₁.1 x) * clip L (φ m₂.1 x) ∂τ.measure
  have hG_inf_psd : ∀ (S : Finset s) (L : ℕ), (G_inf S L).PosSemidef := fun S L ↦
    posSemidef_gramIntegral τ (fun m : S ↦ fun x ↦ clip L (φ m.1 x))
      (fun m ↦ (hclip_meas L).comp (hφ_meas m.1)) (fun m x ↦ hclip_bound L (φ m.1 x))
  have hG_inf_lim : ∀ S : Finset s, Tendsto (G_inf S) atTop (𝓝 (1 : Matrix S S ℝ)) := by
    intro S
    refine tendsto_pi_nhds.mpr fun m₁ ↦ tendsto_pi_nhds.mpr fun m₂ ↦ ?_
    have hlim_m := tendsto_integral_clip_mul τ (φ m₁.1) (φ m₂.1) (hφ_mem m₁.1) (hφ_mem m₂.1)
    have hint_eq : (∫ x : τ, φ m₁.1 x * φ m₂.1 x ∂τ.measure) = (1 : Matrix S S ℝ) m₁ m₂ := by
      have hL2_in : ∫ x : τ, φ m₁.1 x * φ m₂.1 x ∂τ.measure = ⟪b m₁.1, b m₂.1⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hφ_ae m₁.1, hφ_ae m₂.1] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hL2_in, orthonormal_iff_ite.mp b.orthonormal m₁.1 m₂.1]
      by_cases hm : m₁ = m₂
      · subst hm
        simp
      · have hne : m₁.1 ≠ m₂.1 := fun h ↦ hm (Subtype.ext h)
        simp [Matrix.one_apply_ne hm, hne]
    exact hint_eq ▸ hlim_m
  have hG_inf_lt : ∀ S : Finset s, ∀ᶠ L : ℕ in atTop, ‖G_inf S L‖ < 3 / 2 := by
    intro S
    filter_upwards [eventually_l2_opNorm_sub_lt (hG_inf_lim S)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with L hL
    have htri : ‖G_inf S L‖ ≤ ‖(1 : Matrix S S ℝ)‖ + ‖G_inf S L - 1‖ := by
      calc ‖G_inf S L‖ = ‖(1 : Matrix S S ℝ) + (G_inf S L - 1)‖ := by congr 1; abel
        _ ≤ ‖(1 : Matrix S S ℝ)‖ + ‖G_inf S L - 1‖ := norm_add_le _ _
    have hone : ‖(1 : Matrix S S ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    linarith
  let D₂ : Matrix F₂ F₂ ℝ := Matrix.diagonal (fun m : F₂ ↦ ν m.1)
  have hD₂_herm : D₂.IsHermitian := by
    ext m₁ m₂
    simp only [D₂, Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    split_ifs <;> simp_all
  let H_inf : ℕ → Matrix F₂ F₂ ℝ := fun L ↦
    CFC.sqrt (G_inf F₂ L) * D₂ * CFC.sqrt (G_inf F₂ L)
  have hH_inf_herm : ∀ L : ℕ, (H_inf L).IsHermitian := fun L ↦
    Matrix.isHermitian_sqrt_mul_mul_sqrt (G_inf F₂ L) hD₂_herm
  have hH_inf_lim : Tendsto H_inf atTop (𝓝 D₂) := by
    have hsqrt_lim := tendsto_cfc_sqrt_of_tendsto (fun L ↦ (hG_inf_psd F₂ L).nonneg)
      Matrix.PosSemidef.one.nonneg (hG_inf_lim F₂)
    rw [CFC.sqrt_one] at hsqrt_lim
    simpa [H_inf] using (hsqrt_lim.mul tendsto_const_nhds).mul hsqrt_lim
  have hH_inf_sum_lim :
      Tendsto (fun L : ℕ ↦ ∑ m : F₂, f ((hH_inf_herm L).eigenvalues m))
        atTop (𝓝 (∫ x, f x ∂(τ.pointSpectralMeasure hL2))) := by
    have hlim := tendsto_sum_comp_eigenvalues_of_tendsto hH_inf_herm hD₂_herm hH_inf_lim
      f.toContinuousMap
    change Tendsto (fun L : ℕ ↦ ∑ m : F₂, f ((hH_inf_herm L).eigenvalues m))
      atTop (𝓝 (∑ m : F₂, f (hD₂_herm.eigenvalues m))) at hlim
    have hD₂_eq : ∑ m : F₂, f (hD₂_herm.eigenvalues m) =
        ∫ x, f x ∂(τ.pointSpectralMeasure hL2) := by
      rw [sum_comp_eigenvalues_diagonal (fun m : F₂ ↦ ν m.1) hD₂_herm f, hint_f_F₂,
        Finset.sum_coe_sort F₂ (fun m ↦ f (ν m))]
    rw [hD₂_eq] at hlim
    exact hlim
  have hH_inf_ev : ∀ᶠ L : ℕ in atTop,
      |∑ m : F₂, f ((hH_inf_herm L).eigenvalues m) - ∫ x, f x ∂(τ.pointSpectralMeasure hL2)| <
        ε / 3 :=
    Metric.tendsto_nhds.mp hH_inf_sum_lim (ε / 3) (by positivity)
  obtain ⟨L, ⟨⟨hK_L, hG_rem_L⟩, hG_rem₀_L⟩, hH_inf_L⟩ :=
    (((hK_ev.and (hG_inf_lt (F \ F₂))).and (hG_inf_lt (F \ F₀))).and hH_inf_ev).exists
  have h_trunc_ae : ∀ᵐ ω ∂τ.sampleMeasure,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_trunc M (ω i) ^ 2)
        atTop (𝓝 (∫ x : τ, g_trunc M x ^ 2 ∂τ.measure)) :=
    ae_tendsto_average_sampleMeasure τ (fun x ↦ g_trunc M x ^ 2)
      ((hg_trunc_meas M).pow_const 2) (hg_trunc_int M)
  let H_kern : τ × τ → ℝ := fun p ↦ min (dist p.1 p.2) (M : ℝ) - K_FL L p
  have hH_kern_meas : Measurable H_kern := by
    refine (continuous_dist.min continuous_const).measurable.sub ?_
    refine Finset.measurable_sum F fun m _ ↦ ?_
    have hm : Measurable (fun x : τ ↦ clip L (φ m x)) := (hclip_meas L).comp (hφ_meas m)
    exact measurable_const.mul ((hm.comp measurable_fst).mul (hm.comp measurable_snd))
  let B_kern : ℝ := (M : ℝ) + ∑ m ∈ F, |ν m| * (L : ℝ) ^ 2
  have hB_kern_nn : 0 ≤ B_kern := by positivity
  have hK_FL_bound : ∀ p : τ × τ, |K_FL L p| ≤ ∑ m ∈ F, |ν m| * (L : ℝ) ^ 2 := fun p ↦ by
    calc |K_FL L p|
        ≤ ∑ m ∈ F, |ν m * (clip L (φ m p.1) * clip L (φ m p.2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F, |ν m| * (L : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [abs_mul, abs_mul, sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hclip_bound L _) (hclip_bound L _) (abs_nonneg _) (Nat.cast_nonneg L))
            (abs_nonneg _)
  have hH_kern_bound : ∀ p : τ × τ, |H_kern p| ≤ B_kern := fun p ↦ by
    have h1 : |min (dist p.1 p.2) (M : ℝ)| ≤ (M : ℝ) := by
      rw [abs_of_nonneg (le_min dist_nonneg (Nat.cast_nonneg M))]
      exact min_le_right _ _
    exact (abs_sub _ _).trans (add_le_add h1 (hK_FL_bound p))
  have h_kern_ae : ∀ᵐ ω ∂τ.sampleMeasure,
      Tendsto (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, H_kern (ω i, ω j) ^ 2) / (n : ℝ) ^ 2)
        atTop (𝓝 (∫ p : τ × τ, H_kern p ^ 2 ∂(τ.measure.prod τ.measure))) :=
    ae_tendsto_average_sq_bounded_kernel τ H_kern hH_kern_meas B_kern hB_kern_nn hH_kern_bound
  have h_gram_ae : ∀ r : F × F, ∀ᵐ ω ∂τ.sampleMeasure,
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, clip L (φ r.1.1 (ω i)) * clip L (φ r.2.1 (ω i)))
        atTop (𝓝 (∫ x : τ, clip L (φ r.1.1 x) * clip L (φ r.2.1 x) ∂τ.measure)) := by
    intro r
    have hmeas : Measurable (fun x : τ ↦ clip L (φ r.1.1 x) * clip L (φ r.2.1 x)) :=
      ((hclip_meas L).comp (hφ_meas r.1.1)).mul ((hclip_meas L).comp (hφ_meas r.2.1))
    have hint : Integrable (fun x : τ ↦ clip L (φ r.1.1 x) * clip L (φ r.2.1 x)) τ.measure := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable ((L : ℝ) ^ 2)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hclip_bound L _) (hclip_bound L _) (abs_nonneg _) (Nat.cast_nonneg L)
    exact ae_tendsto_average_sampleMeasure τ
      (fun x : τ ↦ clip L (φ r.1.1 x) * clip L (φ r.2.1 x)) hmeas hint
  rw [← ae_all_iff] at h_gram_ae
  filter_upwards [h_trunc_ae, h_kern_ae, h_gram_ae] with ω hω_trunc hω_kern hω_gram
  have htrunc_pt : ∀ x y : τ,
      (dist x y - min (dist x y) (M : ℝ)) ^ 2 ≤
        2 * g_trunc M x ^ 2 + 2 * g_trunc M y ^ 2 := by
    intro x y
    have hle : dist x y - min (dist x y) (M : ℝ) ≤ g_trunc M x + g_trunc M y := by
      by_cases hxy : dist x y ≤ (M : ℝ)
      · rw [min_eq_left hxy, sub_self]
        refine add_nonneg ?_ ?_ <;> (dsimp only [g_trunc]; split_ifs <;> positivity)
      · have htri : dist x y ≤ dist x z₀ + dist y z₀ := dist_triangle_right x y z₀
        have hM_lt : (M : ℝ) < dist x y := not_le.mp hxy
        have hmin_nn : 0 ≤ min (dist x y) (M : ℝ) := le_min dist_nonneg (Nat.cast_nonneg M)
        dsimp only [g_trunc]
        by_cases hx : (M : ℝ) / 2 < dist x z₀ <;> by_cases hy : (M : ℝ) / 2 < dist y z₀ <;>
          simp only [hx, hy, ↓reduceIte]
        · linarith [dist_nonneg (x := x) (y := z₀), dist_nonneg (x := y) (y := z₀)]
        · linarith
        · linarith
        · linarith
    have hsq1 : (dist x y - min (dist x y) (M : ℝ)) ^ 2 ≤ (g_trunc M x + g_trunc M y) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (min_le_left _ _)) hle 2
    nlinarith [sq_nonneg (g_trunc M x - g_trunc M y)]
  have hH_kern_int_lt : ∫ p : τ × τ, H_kern p ^ 2 ∂(τ.measure.prod τ.measure) < θ ^ 2 := by
    have h1_int : Integrable (fun p : τ × τ ↦ 4 * g_trunc M p.1 ^ 2) (τ.measure.prod τ.measure) :=
      ((hg_trunc_int M).comp_fst τ.measure).const_mul 4
    have h2_int : Integrable (fun p : τ × τ ↦ 4 * g_trunc M p.2 ^ 2) (τ.measure.prod τ.measure) :=
      ((hg_trunc_int M).comp_snd τ.measure).const_mul 4
    have h3_int : Integrable (fun p : τ × τ ↦ 2 * (dist p.1 p.2 - K_FL L p) ^ 2)
        (τ.measure.prod τ.measure) := by
      have hK_mem : MemLp (K_FL L) 2 (τ.measure.prod τ.measure) := by
        have hmeas : AEStronglyMeasurable (K_FL L) (τ.measure.prod τ.measure) := by
          refine (Finset.measurable_sum F fun m _ ↦ ?_).aestronglyMeasurable
          have hm : Measurable (fun x : τ ↦ clip L (φ m x)) := (hclip_meas L).comp (hφ_meas m)
          exact measurable_const.mul ((hm.comp measurable_fst).mul (hm.comp measurable_snd))
        exact MemLp.of_bound hmeas (∑ m ∈ F, |ν m| * (L : ℝ) ^ 2)
          (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).symm ▸ hK_FL_bound p)
      exact ((memLp_two_iff_integrable_sq (hL2.sub hK_mem).aestronglyMeasurable).mp
        (hL2.sub hK_mem)).const_mul 2
    have hH_int : Integrable (fun p : τ × τ ↦ H_kern p ^ 2) (τ.measure.prod τ.measure) :=
      Integrable.of_bound (hH_kern_meas.pow_const 2).aestronglyMeasurable (B_kern ^ 2)
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (H_kern p)]
          exact sq_le_sq' (by linarith [abs_nonneg (H_kern p)]) (hH_kern_bound p))
    have h12_int : Integrable (fun p : τ × τ ↦ 4 * g_trunc M p.1 ^ 2 + 4 * g_trunc M p.2 ^ 2)
        (τ.measure.prod τ.measure) := h1_int.add h2_int
    have h123_int : Integrable (fun p : τ × τ ↦
        (4 * g_trunc M p.1 ^ 2 + 4 * g_trunc M p.2 ^ 2) + 2 * (dist p.1 p.2 - K_FL L p) ^ 2)
        (τ.measure.prod τ.measure) := h12_int.add h3_int
    have hle_int : ∫ p : τ × τ, H_kern p ^ 2 ∂(τ.measure.prod τ.measure) ≤
        8 * (∫ x : τ, g_trunc M x ^ 2 ∂τ.measure) +
        2 * ∫ p : τ × τ, (dist p.1 p.2 - K_FL L p) ^ 2 ∂(τ.measure.prod τ.measure) := by
      have hmono := integral_mono hH_int h123_int fun p ↦ by
        have hsq_2 := sq_sub_le_two_mul_sq_add_two_mul_sq
          (min (dist p.1 p.2) (M : ℝ)) (dist p.1 p.2) (K_FL L p)
        have hsq_2' : H_kern p ^ 2 ≤
            2 * (dist p.1 p.2 - min (dist p.1 p.2) (M : ℝ)) ^ 2 +
            2 * (dist p.1 p.2 - K_FL L p) ^ 2 := by
          dsimp only [H_kern]; linarith
        have ht := htrunc_pt p.1 p.2
        dsimp only; linarith
      rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      have hf1 : ∫ p : τ × τ, g_trunc M p.1 ^ 2 ∂(τ.measure.prod τ.measure) =
          ∫ x : τ, g_trunc M x ^ 2 ∂τ.measure := by
        simpa [integral_prod_mul] using
          integral_prod_mul (μ := τ.measure) (ν := τ.measure)
            (f := fun x : τ ↦ g_trunc M x ^ 2) (g := fun _ : τ ↦ (1 : ℝ))
      have hf2 : ∫ p : τ × τ, g_trunc M p.2 ^ 2 ∂(τ.measure.prod τ.measure) =
          ∫ x : τ, g_trunc M x ^ 2 ∂τ.measure := by
        simpa [integral_prod_mul] using
          integral_prod_mul (μ := τ.measure) (ν := τ.measure)
            (f := fun _ : τ ↦ (1 : ℝ)) (g := fun y : τ ↦ g_trunc M y ^ 2)
      rw [hf1, hf2] at hmono; linarith
    linarith
  let ψ : s → τ → ℝ := fun m x ↦ clip L (φ m x)
  let G : ∀ (S : Finset s) (n : ℕ), Matrix S S ℝ := fun S n ↦
    (sampleFeatureMat n ψ ω S)ᵀ * sampleFeatureMat n ψ ω S
  let D : ∀ (S : Finset s), Matrix S S ℝ := fun S ↦ Matrix.diagonal (fun m : S ↦ ν m.1)
  have hG_lim : ∀ (S : Finset s) (hSF : S ⊆ F),
      Tendsto (G S) atTop (𝓝 (G_inf S L)) := by
    intro S hSF
    refine tendsto_pi_nhds.mpr fun m₁ ↦ tendsto_pi_nhds.mpr fun m₂ ↦ ?_
    have heq_ev : (fun n : ℕ ↦ G S n m₁ m₂) =ᶠ[atTop]
        fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          clip L (φ m₁.1 (ω i)) * clip L (φ m₂.1 (ω i)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsq_rt : (1 / √(n : ℝ)) * (1 / √(n : ℝ)) = (n : ℝ)⁻¹ := by
        rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hn_pos.le, one_div]
      simp only [G, sampleFeatureMat, ψ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      calc ∑ i : Fin n, ((1 / √(n : ℝ)) * clip L (φ m₁.1 (ω i.1))) *
              ((1 / √(n : ℝ)) * clip L (φ m₂.1 (ω i.1)))
          = ∑ i : Fin n, (n : ℝ)⁻¹ * (clip L (φ m₁.1 (ω i.1)) * clip L (φ m₂.1 (ω i.1))) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [← hsq_rt]; ring
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, clip L (φ m₁.1 (ω i.1)) * clip L (φ m₂.1 (ω i.1)) :=
            (Finset.mul_sum _ _ _).symm
        _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              clip L (φ m₁.1 (ω i)) * clip L (φ m₂.1 (ω i)) := by
            rw [Fin.sum_univ_eq_sum_range
              (fun k ↦ clip L (φ m₁.1 (ω k)) * clip L (φ m₂.1 (ω k))) n]
    exact (hω_gram (⟨m₁.1, hSF m₁.2⟩, ⟨m₂.1, hSF m₂.2⟩)).congr' heq_ev.symm
  have hG_n_lt : ∀ (S : Finset s), S ⊆ F → ‖G_inf S L‖ < 3 / 2 →
      ∀ᶠ n : ℕ in atTop, ‖G S n‖ < 2 := by
    intro S hSF hinf_lt
    filter_upwards [eventually_l2_opNorm_sub_lt (hG_lim S hSF)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
    have htri : ‖G S n‖ ≤ ‖G_inf S L‖ + ‖G S n - G_inf S L‖ := by
      calc ‖G S n‖ = ‖G_inf S L + (G S n - G_inf S L)‖ := by congr 1; abel
        _ ≤ ‖G_inf S L‖ + ‖G S n - G_inf S L‖ := norm_add_le _ _
    linarith
  let H_n : ℕ → Matrix F₂ F₂ ℝ := fun n ↦ CFC.sqrt (G F₂ n) * D F₂ * CFC.sqrt (G F₂ n)
  have hH_n_herm : ∀ n : ℕ, (H_n n).IsHermitian := fun n ↦
    Matrix.isHermitian_sqrt_mul_mul_sqrt (G F₂ n) hD₂_herm
  have hH_n_lim : Tendsto H_n atTop (𝓝 (H_inf L)) := by
    have hsqrt_lim := tendsto_cfc_sqrt_of_tendsto
      (fun n ↦ (Matrix.posSemidef_conjTranspose_mul_self (sampleFeatureMat n ψ ω F₂)).nonneg)
      (hG_inf_psd F₂ L).nonneg (hG_lim F₂ hF₂_F)
    simpa [H_n, H_inf] using (hsqrt_lim.mul tendsto_const_nhds).mul hsqrt_lim
  have hH_n_sum_lim :
      Tendsto (fun n : ℕ ↦ ∑ m : F₂, f ((hH_n_herm n).eigenvalues m))
        atTop (𝓝 (∑ m : F₂, f ((hH_inf_herm L).eigenvalues m))) :=
    tendsto_sum_comp_eigenvalues_of_tendsto hH_n_herm (hH_inf_herm L) hH_n_lim f.toContinuousMap
  have hH_n_ev : ∀ᶠ n : ℕ in atTop,
      |∑ m : F₂, f ((hH_n_herm n).eigenvalues m) -
        ∑ m : F₂, f ((hH_inf_herm L).eigenvalues m)| < ε / 3 :=
    Metric.tendsto_nhds.mp hH_n_sum_lim (ε / 3) (by positivity)
  have htrunc_n_ev : ∀ᶠ n : ℕ in atTop,
      8 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g_trunc M (ω i) ^ 2) < 2 * θ ^ 2 := by
    have hlim8 := hω_trunc.const_mul 8
    exact hlim8.eventually (gt_mem_nhds (by nlinarith [hθ_pos, hM_bound]))
  have hkern_n_ev : ∀ᶠ n : ℕ in atTop,
      2 * ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, H_kern (ω i, ω j) ^ 2) / (n : ℝ) ^ 2) <
        2 * θ ^ 2 := by
    have hlim2 := hω_kern.const_mul 2
    exact hlim2.eventually (gt_mem_nhds (by linarith))
  filter_upwards [Filter.eventually_ge_atTop (max 1 F₂.card),
    hG_n_lt (F \ F₂) Finset.sdiff_subset hG_rem_L,
    hG_n_lt (F \ F₀) Finset.sdiff_subset hG_rem₀_L,
    hH_n_ev, htrunc_n_ev, hkern_n_ev]
    with n hn hG_rem_n hG_rem₀_n hH_n_close htrunc_n hkern_n
  have hn1 : 1 ≤ n := (le_max_left 1 F₂.card).trans hn
  have hnF₂ : F₂.card ≤ n := (le_max_right 1 F₂.card).trans hn
  have hFrob_err := opNorm_sampleDistanceMatrix_sub_rankKernel_le τ ω ν ψ F (g_trunc M) H_kern
    (M := M) hη_pos.le (fun _ _ ↦ rfl) htrunc_pt hn1
    (by have hsq_eq : 4 * θ ^ 2 = (η / 2) ^ 2 := by dsimp only [θ]; ring
        linarith)
  exact spectral_diff_lt_of_perturbation τ ω ν ψ F₀ F₂ F
    hF₀_sub_F₂ hF₂_F hδ₀_pos (min_le_left _ _) hη_pos hη_le_δ hη_lt_η₁ hf_vanish hf_zero
    huc_small
    (fun m hm ↦ (not_le.mp fun h ↦
      hm ((finite_setOf_le_abs_eigenvalues ν hsum hδ₀_pos).mem_toFinset.mpr h)).le)
    (fun m hm ↦ (not_le.mp fun h ↦
      hm ((finite_setOf_le_abs_eigenvalues ν hsum hη_pos).mem_toFinset.mpr h)).le)
    hn1 hnF₂ hFrob_err hG_rem_n hG_rem₀_n (hH_n_herm n) (hH_inf_herm L) rfl
    hH_n_close hH_inf_L

/-- For any metric triple `τ = (X, μ, ρ)` whose distance `dist` is square-integrable with respect
to `μ ⊗ μ`, `μ^ℕ`-almost every infinite sample sequence `ω : ℕ → X` satisfies vague convergence
away from `0` of `rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ)` to
`τ.pointSpectralMeasure hL2`. -/
theorem ae_tendstoVagueAwayFromZero_rescaledSpectralMeasure (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    ∀ᵐ ω ∂τ.sampleMeasure,
      TendstoVagueAwayFromZero
        (fun n ↦ rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ))
        atTop (τ.pointSpectralMeasure hL2) := by
  let _ : LocallyCompactSpace {x : ℝ // x ≠ 0} := isOpen_ne.locallyCompactSpace
  obtain ⟨G, hG_emb⟩ :=
    LocallyFiniteMeasure.exists_isEmbedding_pi_nat_prod (X := {x : ℝ // x ≠ 0})
  have hcount : ∀ p : ℕ × ℕ, ∀ᵐ ω ∂τ.sampleMeasure,
      Tendsto (fun n : ℕ ↦
        ∫ x, zeroExtendCompact (G p.1 p.2) x
          ∂(rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ)))
        atTop (𝓝 (∫ x, zeroExtendCompact (G p.1 p.2) x ∂(τ.pointSpectralMeasure hL2))) :=
    fun p ↦ ae_tendsto_integral_rescaledSpectralMeasure_nat τ hL2
      (zeroExtendCompact (G p.1 p.2)) (zero_notMem_tsupport_zeroExtendCompact (G p.1 p.2))
  rw [← ae_all_iff] at hcount
  filter_upwards [hcount] with ω hω
  let ν_n : ℕ → LocallyFiniteMeasure {x : ℝ // x ≠ 0} := fun n ↦
    ⟨(rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ)).comap
      Subtype.val, isLocallyFiniteMeasure_comap_of_isFiniteMeasure _⟩
  let ν_lim : LocallyFiniteMeasure {x : ℝ // x ≠ 0} :=
    ⟨(τ.pointSpectralMeasure hL2).comap Subtype.val, inferInstance⟩
  have hlim_Y : Tendsto ν_n atTop (𝓝 ν_lim) := by
    rw [hG_emb.tendsto_nhds_iff, tendsto_pi_nhds]
    intro p
    change Tendsto (fun n : ℕ ↦
      ∫ y : {x : ℝ // x ≠ 0}, G p.1 p.2 y
        ∂((rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ)).comap
          Subtype.val))
      atTop (𝓝 (∫ y : {x : ℝ // x ≠ 0}, G p.1 p.2 y
        ∂((τ.pointSpectralMeasure hL2).comap Subtype.val)))
    simp_rw [integral_comap_subtype_ne_zero]
    exact hω p
  refine ⟨inferInstance,
    Eventually.of_forall fun _ ↦ isLocallyFiniteMeasure_comap_of_isFiniteMeasure _,
    fun f hf0 ↦ ?_⟩
  have hf_Y := (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim_Y)
    (restrictCompact f hf0)
  change Tendsto (fun n : ℕ ↦
    ∫ y : {x : ℝ // x ≠ 0}, restrictCompact f hf0 y
      ∂((rescaledSpectralMeasure (τ.isHermitian_sampleDistanceMatrix n ω) (n : ℝ)).comap
        Subtype.val))
    atTop (𝓝 (∫ y : {x : ℝ // x ≠ 0}, restrictCompact f hf0 y
      ∂((τ.pointSpectralMeasure hL2).comap Subtype.val))) at hf_Y
  simp_rw [integral_comap_subtype_ne_zero, zeroExtendCompact_restrictCompact] at hf_Y
  exact hf_Y

/-- For any metric triple `τ` with `dist ∈ L^2(μ ⊗ μ)`, `τ.pointSpectralMeasure hL2` is a limit
spectral measure of `τ` at the linear normalizing sequence `a_n = n`. -/
theorem isLimitSpectralMeasure_pointSpectralMeasure (τ : MetricTriple.{u})
    (hL2 : MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure)) :
    τ.IsLimitSpectralMeasure (fun n : ℕ ↦ (n : ℝ)) (τ.pointSpectralMeasure hL2) := by
  rw [isLimitSpectralMeasure_def]
  exact ⟨fun _ hn ↦ Nat.cast_pos.mpr hn,
    τ.ae_tendstoVagueAwayFromZero_rescaledSpectralMeasure hL2⟩

/-! ### Bounded and compact corollaries -/

/-- On any metric triple of bounded diameter, the distance kernel belongs to `L^2(μ ⊗ μ)`. -/
theorem memLp_two_dist_of_bounded (τ : MetricTriple.{u}) {D : ℝ}
    (hD : ∀ x y : τ, dist x y ≤ D) :
    MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure) := by
  refine MemLp.of_bound (continuous_dist (α := τ)).measurable.aestronglyMeasurable D
    (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hD p.1 p.2

/-- On any metric triple of bounded diameter, `τ.pointSpectralMeasure` is a limit spectral
measure of `τ` at the linear normalizing sequence `a_n = n`. -/
theorem isLimitSpectralMeasure_of_bounded (τ : MetricTriple.{u}) {D : ℝ}
    (hD : ∀ x y : τ, dist x y ≤ D) :
    τ.IsLimitSpectralMeasure (fun n : ℕ ↦ (n : ℝ))
      (τ.pointSpectralMeasure (τ.memLp_two_dist_of_bounded hD)) :=
  τ.isLimitSpectralMeasure_pointSpectralMeasure (τ.memLp_two_dist_of_bounded hD)

/-- On any compact metric triple, the distance kernel belongs to `L^2(μ ⊗ μ)`. -/
theorem memLp_two_dist_of_compact (τ : MetricTriple.{u}) [CompactSpace τ] :
    MemLp (Function.uncurry (dist : τ → τ → ℝ)) 2 (τ.measure.prod τ.measure) := by
  obtain ⟨p, _, hp⟩ := (isCompact_univ (X := τ × τ)).exists_isMaxOn
    (⟨(τ.nonempty.some, τ.nonempty.some), trivial⟩) continuous_dist.continuousOn
  exact τ.memLp_two_dist_of_bounded fun x y ↦ hp (Set.mem_univ (x, y))

/-- On any compact metric triple, `τ.pointSpectralMeasure` is a limit spectral measure of `τ`
at the linear normalizing sequence `a_n = n`. -/
theorem isLimitSpectralMeasure_of_compact (τ : MetricTriple.{u}) [CompactSpace τ] :
    τ.IsLimitSpectralMeasure (fun n : ℕ ↦ (n : ℝ))
      (τ.pointSpectralMeasure τ.memLp_two_dist_of_compact) :=
  τ.isLimitSpectralMeasure_pointSpectralMeasure τ.memLp_two_dist_of_compact

end PaperLib.MeasureTheory.MetricTriple
