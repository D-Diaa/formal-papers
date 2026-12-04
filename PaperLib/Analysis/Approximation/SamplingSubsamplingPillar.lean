module

public import PaperLib.Analysis.InnerProductSpace.MercerKernel

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.Order
import PaperLib.Analysis.Approximation.MercerDiscretization
import PaperLib.Analysis.Approximation.SpectralSubsampling

/-!
# Optimal $L_2(\mu)$ Subsampling for Mercer Reproducing Kernel Hilbert Spaces

This module proves the Dolbeault–Krieg–Ullrich $L_2(\mu)$ subsampling theorem for Mercer
reproducing kernel Hilbert spaces, derives its dyadic tail corollary, proves exact $m$-point
interpolation for rank-$\le m$ Mercer kernels, and establishes the information-theoretic lower
bound $\sigma_n \le g_n^{\mathrm{lin}}(H, L_2(\mu))$.

## Main results

* `PaperLib.Approximation.max_singularVal_tail_le_two_div_mul_tsum`: algebraic tail inequality
  $\max\{\sigma_m^2, \frac{1}{m}\sum_{k \ge m} \sigma_k^2\} \le \frac{2}{m}
  \sum_{k \ge \lfloor m/2 \rfloor} \sigma_k^2$.
* `PaperLib.Approximation.singularVal_le_normedELinearSamplingNumber_l2`: sharpness lower bound
  $\sigma_n \le g_n^{\mathrm{lin}}(H, L_2(\mu))$.
* `PaperLib.Approximation.exists_exact_sampling_of_singularVal_zero_above`: exact $m$-point
  recovery when $\sigma_k = 0$ for all $k \ge m$.
* `PaperLib.Approximation.dolbeault_krieg_ullrich_rkhs_l2_sampling`: $L_2(\mu)$ weighted
  least-squares subsampling bound for general Mercer RKHSs with $10 m$ points (Dolbeault, Krieg,
  and Ullrich 2023, Theorem 23), proved via importance-weighted discretization and dimension-free
  two-matrix spectral subsampling.
* `PaperLib.Approximation.exists_rkhs_l2_sampling_tail_bound`: dyadic tail corollary with constant
  $866 / m$ over $k \ge \lfloor m / 2 \rfloor$.

## References

* M. Dolbeault, D. Krieg, and M. Ullrich, *A sharp upper bound for sampling numbers in $L_2$*,
  Appl. Comput. Harmon. Anal. **63** (2023), 113–134, `doi:10.1016/j.acha.2022.12.001`.
-/

public section

noncomputable section

open MeasureTheory Filter Set PaperLib.InnerProductSpace
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace ComplexOrder Matrix

namespace PaperLib.Approximation

private lemma ofReal_norm_sq_sp (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
  rw [Complex.ofReal_pow, RCLike.conj_mul]; rfl

private lemma isHermitian_re_dotProduct_sp {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (x : n → ℂ) :
    star x ⬝ᵥ (A *ᵥ x) = (((star x ⬝ᵥ (A *ᵥ x)).re : ℝ) : ℂ) := by
  have hconj : conj (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
      starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congrFun (congrFun hA i) j
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hij
    rw [hij]; ring
  exact (Complex.conj_eq_iff_re.mp hconj).symm

private lemma star_dotProduct_rankOneMat_mulVec_sp {n : Type*} [Fintype n] (u x : n → ℂ) :
    star x ⬝ᵥ (rankOneMat u *ᵥ x) = ((‖star u ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [ofReal_norm_sq_sp]
  simp only [dotProduct, Matrix.mulVec, rankOneMat_apply, Pi.star_apply,
    RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_sum_smul_sq_of_orthonormal {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}
    (hv : Orthonormal ℂ v) (c : ι → ℂ) :
    ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  have h := congrArg RCLike.re (hv.inner_sum c c Finset.univ)
  rw [inner_self_eq_norm_sq, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [RCLike.conj_mul, ← Complex.ofReal_pow]

/-! ### 1. Algebraic tail bounds, sharpness lower bound, and finite-rank exact recovery -/

/-- For any non-negative, non-increasing, square-summable sequence `σ : ℕ → ℝ` and every `m ≥ 1`,
`max (σ m ^ 2) ((∑' k, σ (m + k) ^ 2) / m) ≤ (2 / m) * ∑' k, σ (m / 2 + k) ^ 2`. -/
theorem max_singularVal_tail_le_two_div_mul_tsum {σ : ℕ → ℝ} (hσ_nn : ∀ k, 0 ≤ σ k)
    (hσ_anti : Antitone σ) (hσ_sum : Summable fun k : ℕ ↦ σ k ^ 2) {m : ℕ} (hm : 0 < m) :
    max (σ m ^ 2) ((∑' k : ℕ, σ (m + k) ^ 2) / (m : ℝ)) ≤
      (2 / (m : ℝ)) * ∑' k : ℕ, σ (m / 2 + k) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_half : Summable fun k : ℕ ↦ σ (m / 2 + k) ^ 2 :=
    hσ_sum.comp_injective (add_right_injective (m / 2))
  have hsum_m : Summable fun k : ℕ ↦ σ (m + k) ^ 2 :=
    hσ_sum.comp_injective (add_right_injective m)
  refine max_le ?_ ?_
  · -- First branch: `σ_m^2 ≤ (2 / m) * ∑_{k = 0}^{m - m/2} σ_{m/2 + k}^2`
    let cnt := m - m / 2 + 1
    have hcnt_ge : (m : ℝ) / 2 ≤ (cnt : ℝ) := by
      have hdiv : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have h1 : m ≤ 2 * cnt := by omega
      have hcast : (m : ℝ) ≤ 2 * (cnt : ℝ) := by exact_mod_cast h1
      linarith
    have hfin_le : (cnt : ℝ) * σ m ^ 2 ≤ ∑ j ∈ Finset.range cnt, σ (m / 2 + j) ^ 2 := by
      calc
        (cnt : ℝ) * σ m ^ 2 = ∑ _ ∈ Finset.range cnt, σ m ^ 2 := by simp
        _ ≤ ∑ j ∈ Finset.range cnt, σ (m / 2 + j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact pow_le_pow_left₀ (hσ_nn m) (hσ_anti (by omega : m / 2 + j ≤ m)) 2
    have htsum_ge : ∑ j ∈ Finset.range cnt, σ (m / 2 + j) ^ 2 ≤
        ∑' k : ℕ, σ (m / 2 + k) ^ 2 :=
      hsum_half.sum_le_tsum (Finset.range cnt) (fun _ _ ↦ sq_nonneg _)
    have hchain : ((m : ℝ) / 2) * σ m ^ 2 ≤ ∑' k : ℕ, σ (m / 2 + k) ^ 2 :=
      (mul_le_mul_of_nonneg_right hcnt_ge (sq_nonneg _)).trans (hfin_le.trans htsum_ge)
    calc
      σ m ^ 2 = (2 / (m : ℝ)) * (((m : ℝ) / 2) * σ m ^ 2) := by field_simp
      _ ≤ (2 / (m : ℝ)) * ∑' k : ℕ, σ (m / 2 + k) ^ 2 :=
        mul_le_mul_of_nonneg_left hchain (by positivity)
  · -- Second branch: `(∑_{k ≥ m} σ_k^2) / m ≤ (2 / m) * ∑_{k ≥ m/2} σ_k^2`
    have htail_le : (∑' k : ℕ, σ (m + k) ^ 2) ≤ ∑' k : ℕ, σ (m / 2 + k) ^ 2 := by
      let d := m - m / 2
      have hshift : ∀ k : ℕ, m + k = m / 2 + (d + k) := fun k ↦ by omega
      simp_rw [hshift]
      have hinj : Function.Injective (fun k : ℕ ↦ d + k) := add_right_injective d
      exact Summable.tsum_le_tsum_of_inj (fun k ↦ d + k) hinj
        (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) (hsum_half.comp_injective hinj) hsum_half
    have hnn_half : 0 ≤ ∑' k : ℕ, σ (m / 2 + k) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    calc
      (∑' k : ℕ, σ (m + k) ^ 2) / (m : ℝ)
          ≤ (∑' k : ℕ, σ (m / 2 + k) ^ 2) / (m : ℝ) :=
        div_le_div_of_nonneg_right htail_le hm_pos.le
      _ = (1 / (m : ℝ)) * ∑' k : ℕ, σ (m / 2 + k) ^ 2 := by ring
      _ ≤ (2 / (m : ℝ)) * ∑' k : ℕ, σ (m / 2 + k) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hnn_half
        exact div_le_div_of_nonneg_right (by norm_num) hm_pos.le

/-- **Information-theoretic $L_2(\mu)$ sampling lower bound**: for every Mercer expansion `M`
of `H` and every sampling budget `n : ℕ`,
`ENNReal.ofReal (M.singularVal n) ≤ normedELinearSamplingNumber n (fun f t ↦ f t) 2 μ`. -/
theorem singularVal_le_normedELinearSamplingNumber_l2 {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H D ℂ] (M : MercerExpansion μ H) (n : ℕ) :
    ENNReal.ofReal (M.singularVal n) ≤
      normedELinearSamplingNumber n (fun (f : H) (t : D) ↦ f t) 2 μ := by
  classical
  rcases eq_or_lt_of_le (M.singularVal_nonneg n) with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero]
    positivity
  refine le_iInf₂ fun x φ ↦ ?_
  have hall_pos : ∀ i : Fin (n + 1), 0 < M.singularVal i.1 :=
    fun i ↦ lt_of_lt_of_le hpos (M.singularVal_antitone (Nat.le_of_lt_succ i.2))
  let e_vec : Fin (n + 1) → H := fun i ↦ M.hilbertBasis ⟨i.1, hall_pos i⟩
  have he_orth : Orthonormal ℂ e_vec :=
    M.hilbertBasis.orthonormal.comp (fun i : Fin (n + 1) ↦ ⟨i.1, hall_pos i⟩)
      (fun _ _ h ↦ Fin.ext (Subtype.mk.inj h))
  let E_sub : Submodule ℂ H := Submodule.span ℂ (Set.range e_vec)
  have hfinrank_E : Module.finrank ℂ E_sub = n + 1 := by
    rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin]
  let _instFD_E : FiniteDimensional ℂ E_sub :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range e_vec)
  let evalMap : E_sub →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun g i ↦ (g.1 : D → ℂ) (x i)
      map_add' := fun g₁ g₂ ↦ by ext i; simp
      map_smul' := fun c g ↦ by ext i; simp }
  have hker_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker evalMap) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalMap
    have hrng : Module.finrank ℂ (LinearMap.range evalMap) ≤ n :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)
    omega
  let b_ker := stdOrthonormalBasis ℂ (LinearMap.ker evalMap)
  let idx₀ : Fin (Module.finrank ℂ (LinearMap.ker evalMap)) := ⟨0, hker_pos⟩
  let u : H := ((b_ker idx₀ : LinearMap.ker evalMap) : E_sub)
  have hu_norm : ‖u‖ = 1 := b_ker.orthonormal.1 idx₀
  have hu_eval : ∀ i : Fin n, u (x i) = 0 := by
    intro i
    exact congrFun (b_ker idx₀).2 i
  have hu_memE : u ∈ E_sub := ((b_ker idx₀ : LinearMap.ker evalMap) : E_sub).2
  -- Expand `u` in `e_vec` to bound `‖M.toL2CLM u‖ ≥ M.singularVal n`
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu_memE
  obtain ⟨c, hc⟩ := hu_memE
  have hc_sum : u = ∑ i : Fin (n + 1), c i • e_vec i :=
    hc.symm.trans (Finsupp.sum_fintype c (fun i a ↦ a • e_vec i) (fun _ ↦ zero_smul _ _))
  have hc_norm_sq : ∑ i : Fin (n + 1), ‖c i‖ ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rwa [hc_sum, norm_sum_smul_sq_of_orthonormal he_orth] at h1
  have hL2_sq : M.singularVal n ^ 2 ≤ ‖M.toL2CLM u‖ ^ 2 := by
    have hmap : M.toL2CLM u =
        ∑ i : Fin (n + 1),
          (c i * (M.singularVal i.1 : ℂ)) •
            (M.memLp_basisFun i.1).toLp (M.basisFun i.1) := by
      conv_lhs => rw [hc_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, show e_vec i = M.hilbertBasis ⟨i.1, hall_pos i⟩ from rfl,
        M.toL2CLM_hilbertBasis, smul_smul]
    have horth_b : Orthonormal ℂ fun i : Fin (n + 1) ↦
        (M.memLp_basisFun i.1).toLp (M.basisFun i.1) :=
      M.orthonormal_basisFun.comp (fun i : Fin (n + 1) ↦ i.1) (fun _ _ h ↦ Fin.ext h)
    rw [hmap, norm_sum_smul_sq_of_orthonormal horth_b]
    calc
      M.singularVal n ^ 2 = M.singularVal n ^ 2 * ∑ i : Fin (n + 1), ‖c i‖ ^ 2 := by
        rw [hc_norm_sq, mul_one]
      _ = ∑ i : Fin (n + 1), M.singularVal n ^ 2 * ‖c i‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin (n + 1), ‖c i * (M.singularVal i.1 : ℂ)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (M.singularVal_nonneg i.1), mul_pow, mul_comm (‖c i‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (M.singularVal_nonneg n)
            (M.singularVal_antitone (Nat.le_of_lt_succ i.2)) 2) (sq_nonneg _)
  have hL2_ge : M.singularVal n ≤ ‖M.toL2CLM u‖ := by
    nlinarith [M.singularVal_nonneg n, norm_nonneg (M.toL2CLM u)]
  have hu_ball : (u : D → ℂ) ∈
      (fun (f : H) (t : D) ↦ f t) '' Metric.closedBall (0 : H) 1 := by
    refine ⟨u, ?_, rfl⟩
    simp [hu_norm]
  have hae_err : (fun t ↦ u t - ∑ i : Fin n, u (x i) * (φ i : D → ℂ) t) =ᵐ[μ]
      (M.toL2CLM u : D → ℂ) := by
    filter_upwards [M.coeFn_toL2CLM u] with t ht
    simp [hu_eval, ht]
  calc
    ENNReal.ofReal (M.singularVal n)
        ≤ ENNReal.ofReal ‖M.toL2CLM u‖ := ENNReal.ofReal_le_ofReal hL2_ge
    _ = ‖M.toL2CLM u‖ₑ := ofReal_norm _
    _ = eLpNorm (fun t ↦ u t - ∑ i : Fin n, u (x i) * (φ i : D → ℂ) t) 2 μ := by
      rw [eLpNorm_congr_ae hae_err, ← Lp.eNorm_def]
    _ ≤ samplingOperatorError ((fun (f : H) (t : D) ↦ f t) '' Metric.closedBall (0 : H) 1)
          2 μ x φ :=
      le_biSup (fun g : D → ℂ ↦
        eLpNorm (fun t ↦ g t - ∑ i : Fin n, g (x i) * (φ i : D → ℂ) t) 2 μ) hu_ball

private lemma exists_unisolvent_points {D : Type*}
    (W : Submodule ℂ (D → ℂ)) [FiniteDimensional ℂ W] :
    ∃ (x : Fin (Module.finrank ℂ W) → D) (φ : Fin (Module.finrank ℂ W) → D → ℂ),
      (∀ i, φ i ∈ W) ∧ ∀ f ∈ W, ∀ t : D, f t = ∑ i, f (x i) * φ i t := by
  classical
  -- Induction on `r = finrank ℂ W`: pick a nonzero `w ∈ W`, find `x₀` with `w x₀ ≠ 0`, split `ker`
  suffices hind : ∀ (r : ℕ) (V : Submodule ℂ (D → ℂ)) [FiniteDimensional ℂ V],
      Module.finrank ℂ V = r →
      ∃ (x : Fin r → D) (φ : Fin r → D → ℂ),
        (∀ i, φ i ∈ V) ∧ ∀ f ∈ V, ∀ t : D, f t = ∑ i : Fin r, f (x i) * φ i t from
    hind (Module.finrank ℂ W) W rfl
  intro r
  induction r with
  | zero =>
    intro V _ hr
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hr
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun f hf t ↦ ?_⟩
    rw [hbot] at hf
    rw [(Submodule.mem_bot ℂ).mp hf]
    simp
  | succ r ih =>
    intro V _ hr
    have hne_bot : V ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hr
      omega
    obtain ⟨w, hwV, hwnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hex_x₀ : ∃ x₀ : D, w x₀ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      exact hwnz (funext hall0)
    obtain ⟨x₀, hx₀⟩ := hex_x₀
    let w₀ : D → ℂ := (w x₀)⁻¹ • w
    have hw₀V : w₀ ∈ V := Submodule.smul_mem V _ hwV
    have hw₀_one : w₀ x₀ = 1 := by simp [w₀, inv_mul_cancel₀ hx₀]
    let ev₀ : V →ₗ[ℂ] ℂ :=
      { toFun := fun g ↦ g.1 x₀
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hev₀_surj : Function.Surjective ev₀ := fun c ↦
      ⟨⟨c • w₀, Submodule.smul_mem V c hw₀V⟩, by simp [ev₀, hw₀_one]⟩
    let K_sub : Submodule ℂ (D → ℂ) := (LinearMap.ker ev₀).map V.subtype
    have hK_le : K_sub ≤ V := Submodule.map_subtype_le V _
    let _instFD_K : FiniteDimensional ℂ K_sub :=
      FiniteDimensional.of_injective (Submodule.inclusion hK_le)
        (Submodule.inclusion_injective hK_le)
    have hr_K : Module.finrank ℂ K_sub = r := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ev₀
      have hrng : Module.finrank ℂ (LinearMap.range ev₀) = 1 := by
        rw [LinearMap.range_eq_top.mpr hev₀_surj, finrank_top, Module.finrank_self]
      let eqvK : LinearMap.ker ev₀ ≃ₗ[ℂ] K_sub :=
        { toFun := fun u ↦ ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, hK_le y.2⟩, by
            obtain ⟨z, hz, heq⟩ := y.2
            have hz_eq : (⟨y.1, hK_le y.2⟩ : V) = z := Subtype.ext heq.symm
            rwa [hz_eq]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hmap_fr : Module.finrank ℂ K_sub = Module.finrank ℂ (LinearMap.ker ev₀) :=
        eqvK.finrank_eq.symm
      omega
    obtain ⟨x_K, φ_K, hφ_K_mem, hinterp_K⟩ := ih K_sub hr_K
    let x_all : Fin (r + 1) → D := Fin.cons x₀ x_K
    let φ_head : D → ℂ := fun t ↦ w₀ t - ∑ j : Fin r, w₀ (x_K j) * φ_K j t
    have hφ_head_V : φ_head ∈ V := by
      have heq_head : φ_head = w₀ - ∑ j : Fin r, w₀ (x_K j) • φ_K j := by
        ext t; simp [φ_head, Finset.sum_apply]
      rw [heq_head]
      refine Submodule.sub_mem V hw₀V (Submodule.sum_mem V fun j _ ↦ ?_)
      exact Submodule.smul_mem V _ (hK_le (hφ_K_mem j))
    let φ_all : Fin (r + 1) → D → ℂ := Fin.cons φ_head φ_K
    refine ⟨x_all, φ_all, ?_, ?_⟩
    · intro i
      refine Fin.cases hφ_head_V (fun j ↦ hK_le (hφ_K_mem j)) i
    · intro f hfV t
      let g : D → ℂ := f - f x₀ • w₀
      have hgV : g ∈ V := Submodule.sub_mem V hfV (Submodule.smul_mem V _ hw₀V)
      have hg_x₀ : g x₀ = 0 := by simp [g, hw₀_one]
      have hgK : g ∈ K_sub := ⟨⟨g, hgV⟩, hg_x₀, rfl⟩
      have hg_rec := hinterp_K g hgK t
      rw [Fin.sum_univ_succ]
      simp only [x_all, φ_all, Fin.cons_zero, Fin.cons_succ, φ_head]
      have hg_eval : ∀ j : Fin r, g (x_K j) = f (x_K j) - f x₀ * w₀ (x_K j) :=
        fun j ↦ rfl
      simp_rw [hg_eval] at hg_rec
      have hgt : g t = f t - f x₀ * w₀ t := rfl
      rw [hgt] at hg_rec
      have hlin : f t - f x₀ * w₀ t =
          (∑ j : Fin r, f (x_K j) * φ_K j t) - f x₀ * ∑ j : Fin r, w₀ (x_K j) * φ_K j t := by
        rw [hg_rec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linear_combination hlin

/-- **Exact finite-rank recovery**: when `M.singularVal (m + k) = 0` for all `k : ℕ` (`m ≥ 1`),
there exist `m` sampling points `x : Fin m → D` and functions `φ : Fin m → D → ℂ` in
`M.basisSubspace m` reconstructing every `f ∈ H` identically on `D`. -/
theorem exists_exact_sampling_of_singularVal_zero_above {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H D ℂ] (M : MercerExpansion μ H) {m : ℕ} (_hm : 0 < m)
    (hzero : ∀ k : ℕ, M.singularVal (m + k) = 0) :
    ∃ (x : Fin m → D) (φ : Fin m → D → ℂ),
      (∀ i : Fin m, φ i ∈ M.basisSubspace m) ∧
      ∀ f : H, ∀ t : D, f t = ∑ i : Fin m, f (x i) * φ i t := by
  classical
  have hnonempty : Nonempty D := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hμ0 : μ = 0 := Subsingleton.elim _ _
    have hn1 : ‖(M.memLp_basisFun 0).toLp (M.basisFun 0)‖ = 1 := M.orthonormal_basisFun.1 0
    have he0 : eLpNorm (M.basisFun 0) 2 μ = 0 := by simp [hμ0]
    rw [← Lp.eNorm_toLp (M.memLp_basisFun 0), eNorm_eq_zero] at he0
    rw [he0, norm_zero] at hn1
    norm_num at hn1
  -- Every active index `k` satisfies `k.1 < m`, so `f = M.truncProj m f` for all `f : H`
  have hall_act : ∀ k : {k : ℕ // 0 < M.singularVal k}, k ∈ M.activeFinset m := by
    intro k
    rw [M.mem_activeFinset_iff]
    by_contra hge
    have hk_eq : k.1 = m + (k.1 - m) := by omega
    have hz := hzero (k.1 - m)
    rw [← hk_eq] at hz
    exact k.2.ne' hz
  have hf_eq_proj : ∀ f : H, f = M.truncProj m f := by
    intro f
    have hhas := M.hilbertBasis.hasSum_repr f
    have hfin : HasSum (fun k : {k : ℕ // 0 < M.singularVal k} ↦
        M.hilbertBasis.repr f k • M.hilbertBasis k)
        (∑ k ∈ M.activeFinset m, M.hilbertBasis.repr f k • M.hilbertBasis k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ absurd (hall_act k) hk
    have heq := hhas.unique hfin
    rw [M.truncProj_eq_sum]
    simpa [HilbertBasis.repr_apply_apply] using heq
  let W : Submodule ℂ (D → ℂ) := LinearMap.range (RKHS.coeCLM ℂ : H →L[ℂ] (D → ℂ)).toLinearMap
  have hW_sub : W ≤ M.basisSubspace m := by
    rintro _ ⟨f, rfl⟩
    rw [hf_eq_proj f]
    exact M.coe_truncProj_mem_basisSubspace m f
  let _instFD_V : FiniteDimensional ℂ (M.basisSubspace m) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let _instFD_W : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective (Submodule.inclusion hW_sub)
      (Submodule.inclusion_injective hW_sub)
  have hfr_le : Module.finrank ℂ W ≤ m :=
    (Submodule.finrank_mono hW_sub).trans (M.finrank_basisSubspace_le m)
  obtain ⟨x_W, φ_W, hφ_W_mem, hinterp_W⟩ := exists_unisolvent_points W
  let r := Module.finrank ℂ W
  let d₀ : D := Classical.arbitrary D
  let x : Fin m → D := fun i ↦ if h : i.1 < r then x_W ⟨i.1, h⟩ else d₀
  let φ : Fin m → D → ℂ := fun i ↦ if h : i.1 < r then φ_W ⟨i.1, h⟩ else 0
  refine ⟨x, φ, ?_, ?_⟩
  · intro i
    by_cases h : i.1 < r
    · simp only [φ, h, ↓reduceDIte]
      exact hW_sub (hφ_W_mem ⟨i.1, h⟩)
    · simp [φ, h]
  · intro f t
    have hfW : (f : D → ℂ) ∈ W := ⟨f, rfl⟩
    rw [hinterp_W (f : D → ℂ) hfW t]
    let emb : Fin r ↪ Fin m := Fin.castLEEmb hfr_le
    have hsplit : ∑ i : Fin m, f (x i) * φ i t =
        ∑ i : Fin m, if h : i.1 < r then f (x_W ⟨i.1, h⟩) * φ_W ⟨i.1, h⟩ t else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : i.1 < r <;> simp [x, φ, h]
    rw [hsplit]
    have hmap : (∑ j : Fin r, f (x_W j) * φ_W j t) =
        ∑ i ∈ Finset.univ.map emb,
          (if h : i.1 < r then f (x_W ⟨i.1, h⟩) * φ_W ⟨i.1, h⟩ t else 0) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [emb]
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnot : ¬ i.1 < r := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hnot]

/-! ### 2. Weighted least-squares recovery from subsampled Gram and tail bounds -/

private lemma weighted_l2_subsampling_recovery.{u, v} {D : Type u} [MeasurableSpace D]
    {μ : Measure D} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H D ℂ] (M : MercerExpansion μ H) {m : ℕ} (hm : 0 < m)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_ge : M.singularVal m ^ 2 ≤ τ)
    (x : Fin (10 * m) → D) (sw : Fin (10 * m) → ℝ) (hsw_pos : ∀ j, 0 < sw j)
    (hG_sub_lower : ∀ c : Fin m → ℂ,
      4 * (m : ℝ) * (∑ r : Fin m, ‖c r‖ ^ 2) ≤
        (star c ⬝ᵥ
          ((∑ j : Fin (10 * m), (sw j : ℂ) •
            rankOneMat (fun r : Fin m ↦ conj (M.basisFun r.1 (x j)))) *ᵥ c)).re)
    (hW_tail : ∀ a : Fin (10 * m) → ℂ,
      ∑' r : ℕ, ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
        ((M.singularVal (m + r) : ℂ) * M.basisFun (m + r) (x j))‖ ^ 2 ≤
        2 * τ * (120 * (m : ℝ) * ∑ j : Fin (10 * m), ‖a j‖ ^ 2)) :
    ∃ φ : Fin (10 * m) → D → ℂ,
      (∀ j : Fin (10 * m), φ j ∈ M.basisSubspace m) ∧
      ∀ f : H,
        eLpNorm (fun t ↦ f t - ∑ j : Fin (10 * m), f (x j) * φ j t) 2 μ ≤
          ENNReal.ofReal (Real.sqrt (433 * τ) * ‖f - M.truncProj m f‖) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let vx : Fin (10 * m) → (Fin m → ℂ) := fun j r ↦ conj (M.basisFun r.1 (x j))
  let G_sub : Matrix (Fin m) (Fin m) ℂ := ∑ j : Fin (10 * m), (sw j : ℂ) • rankOneMat (vx j)
  have hG_sub_pd : G_sub.PosDef := by
    have hG_sub_herm : G_sub.IsHermitian := by
      have hsum : ∀ s : Finset (Fin (10 * m)),
          (∑ j ∈ s, (sw j : ℂ) • rankOneMat (vx j)).PosSemidef := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using Matrix.PosSemidef.zero
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact ((posSemidef_rankOneMat (vx a)).smul
            (Complex.zero_le_real.mpr (hsw_pos a).le)).add ih
      exact (hsum Finset.univ).1
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hG_sub_herm, fun c hc ↦ ?_⟩
    have hc_pos : 0 < ∑ r : Fin m, ‖c r‖ ^ 2 := by
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hc
      exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr₀))
        (Finset.single_le_sum (f := fun r : Fin m ↦ ‖c r‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀))
    rw [isHermitian_re_dotProduct_sp hG_sub_herm c]
    exact Complex.zero_lt_real.mpr (lt_of_lt_of_le (by positivity) (hG_sub_lower c))
  let φ : Fin (10 * m) → D → ℂ := fun j t ↦
    ∑ r : Fin m, ((sw j : ℂ) * (G_sub⁻¹ *ᵥ (vx j)) r) * M.basisFun r.1 t
  refine ⟨φ, fun j ↦ ?_, fun f ↦ ?_⟩
  · have hcomb : φ j =
        ∑ r : Fin m, ((sw j : ℂ) * (G_sub⁻¹ *ᵥ (vx j)) r) • M.basisFun r.1 := by
      ext t; simp [φ, Finset.sum_apply]
    rw [hcomb]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · set p := M.truncProj m f
    set g := f - p
    have hp_repro : ∀ t : D, ∑ j : Fin (10 * m), p (x j) * φ j t = p t := by
      obtain ⟨α, hα⟩ :=
        M.exists_eq_sum_of_mem_basisSubspace (M.coe_truncProj_mem_basisSubspace m f)
      intro t
      have hp_eval : ∀ z : D, p z = ∑ s : Fin m, α s * M.basisFun s.1 z := fun z ↦ congrFun hα z
      rw [hp_eval t]
      have hLHS : ∑ j : Fin (10 * m), p (x j) * φ j t =
          ∑ r : Fin m, ((G_sub⁻¹ *ᵥ (G_sub *ᵥ α)) r) * M.basisFun r.1 t := by
        simp only [φ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        have hvec : G_sub *ᵥ α =
            ∑ j : Fin (10 * m), ((sw j : ℂ) * p (x j)) • (vx j) := by
          ext s
          simp only [G_sub, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hp_eval (x j)]
          simp only [Matrix.mulVec, dotProduct, rankOneMat_apply, vx, starRingEnd_self_apply,
            Finset.mul_sum]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hvec, Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [hLHS, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hG_sub_pd.isUnit),
        Matrix.one_mulVec]
    let d_g : Fin m → ℂ := fun r ↦ ∑ j : Fin (10 * m), (sw j : ℂ) * g (x j) * vx j r
    let c_g : Fin m → ℂ := G_sub⁻¹ *ᵥ d_g
    have hAg_eq : ∀ t : D, ∑ j : Fin (10 * m), g (x j) * φ j t =
        ∑ r : Fin m, c_g r * M.basisFun r.1 t := fun t ↦ by
      simp only [φ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      dsimp only [c_g]
      have hd_eq : d_g = ∑ j : Fin (10 * m), ((sw j : ℂ) * g (x j)) • vx j := by
        ext s; simp [d_g, Finset.sum_apply, mul_assoc]
      rw [hd_eq, Matrix.mulVec_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hcg_norm_sq : ∑ r : Fin m, ‖c_g r‖ ^ 2 ≤
        (4 * (m : ℝ))⁻¹ * ∑ j : Fin (10 * m), sw j * ‖g (x j)‖ ^ 2 := by
      have hlow := hG_sub_lower c_g
      have hGc : G_sub *ᵥ c_g = d_g := by
        dsimp only [c_g]
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hG_sub_pd.isUnit),
          Matrix.one_mulVec]
      set Q : ℝ := (star c_g ⬝ᵥ (G_sub *ᵥ c_g)).re
      have hQ_nn : 0 ≤ Q := hG_sub_pd.posSemidef.re_dotProduct_nonneg c_g
      have hQ_le : Q ≤ ∑ j : Fin (10 * m), sw j * ‖g (x j)‖ ^ 2 := by
        by_cases hQ0 : Q = 0
        · rw [hQ0]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hsw_pos j).le (sq_nonneg _)
        · have hQ_pos : 0 < Q := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
          have hinner_eq : star c_g ⬝ᵥ (G_sub *ᵥ c_g) =
              ∑ j : Fin (10 * m), ((Real.sqrt (sw j) : ℂ) * g (x j)) *
                ((Real.sqrt (sw j) : ℂ) * (star c_g ⬝ᵥ vx j)) := by
            rw [hGc]
            simp only [d_g, dotProduct, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hsq : (Real.sqrt (sw j) : ℂ) * (Real.sqrt (sw j) : ℂ) = (sw j : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hsw_pos j).le]
            calc
              conj (c_g r) * ((sw j : ℂ) * g (x j) * vx j r)
                  = ((sw j : ℂ) * g (x j)) * (conj (c_g r) * vx j r) := by ring
              _ = ((Real.sqrt (sw j) : ℂ) * g (x j)) *
                    ((Real.sqrt (sw j) : ℂ) * (conj (c_g r) * vx j r)) := by
                  rw [← hsq]; ring
          have hQ_sum : ∑ j : Fin (10 * m), sw j * ‖star c_g ⬝ᵥ vx j‖ ^ 2 = Q := by
            dsimp only [Q, G_sub]
            rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
              star_dotProduct_rankOneMat_mulVec_sp, Complex.ofReal_re]
            congr 1
            have hsym : ‖star (vx j) ⬝ᵥ c_g‖ = ‖star c_g ⬝ᵥ vx j‖ := by
              have hc : conj (star (vx j) ⬝ᵥ c_g) = star c_g ⬝ᵥ vx j := by
                simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
                  starRingEnd_self_apply]
                exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
              rw [← hc, RCLike.norm_conj]
            rw [hsym]
          have hcs_Q : Q ^ 2 ≤ (∑ j : Fin (10 * m), sw j * ‖g (x j)‖ ^ 2) * Q := by
            have hle : Q ≤ ∑ j : Fin (10 * m),
                (Real.sqrt (sw j) * ‖g (x j)‖) *
                  (Real.sqrt (sw j) * ‖star c_g ⬝ᵥ vx j‖) := by
              calc
                Q ≤ ‖star c_g ⬝ᵥ (G_sub *ᵥ c_g)‖ := Complex.re_le_norm _
                _ ≤ ∑ j : Fin (10 * m), ‖((Real.sqrt (sw j) : ℂ) * g (x j)) *
                      ((Real.sqrt (sw j) : ℂ) * (star c_g ⬝ᵥ vx j))‖ := by
                    rw [hinner_eq]; exact norm_sum_le _ _
                _ = ∑ j : Fin (10 * m), (Real.sqrt (sw j) * ‖g (x j)‖) *
                      (Real.sqrt (sw j) * ‖star c_g ⬝ᵥ vx j‖) := by
                    refine Finset.sum_congr rfl fun j _ ↦ by
                      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
                        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            conv_rhs => rw [← hQ_sum]
            calc
              Q ^ 2 ≤ (∑ j : Fin (10 * m), (Real.sqrt (sw j) * ‖g (x j)‖) *
                  (Real.sqrt (sw j) * ‖star c_g ⬝ᵥ vx j‖)) ^ 2 :=
                pow_le_pow_left₀ hQ_pos.le hle 2
              _ ≤ (∑ j : Fin (10 * m), (Real.sqrt (sw j) * ‖g (x j)‖) ^ 2) *
                    (∑ j : Fin (10 * m), (Real.sqrt (sw j) * ‖star c_g ⬝ᵥ vx j‖) ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq _ _ _
              _ = (∑ j : Fin (10 * m), sw j * ‖g (x j)‖ ^ 2) *
                    (∑ j : Fin (10 * m), sw j * ‖star c_g ⬝ᵥ vx j‖ ^ 2) := by
                congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by
                  rw [mul_pow, Real.sq_sqrt (hsw_pos j).le]
          exact le_of_mul_le_mul_right (by linarith [show Q ^ 2 = Q * Q by ring]) hQ_pos
      calc
        ∑ r : Fin m, ‖c_g r‖ ^ 2
            = (4 * (m : ℝ))⁻¹ * (4 * (m : ℝ) * ∑ r : Fin m, ‖c_g r‖ ^ 2) := by
              field_simp [hm_pos.ne']
        _ ≤ (4 * (m : ℝ))⁻¹ * Q := mul_le_mul_of_nonneg_left hlow (by positivity)
        _ ≤ (4 * (m : ℝ))⁻¹ * ∑ j : Fin (10 * m), sw j * ‖g (x j)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hQ_le (by positivity)
    have hg_repr : ∀ k : {k : ℕ // 0 < M.singularVal k},
        M.hilbertBasis.repr g k = if k.1 < m then 0 else M.hilbertBasis.repr f k := by
      intro k
      dsimp only [g, p]
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, HilbertBasis.repr_apply_apply,
        HilbertBasis.repr_apply_apply, M.truncProj_eq_sum, inner_sum]
      have hterm : ∀ j ∈ M.activeFinset m,
          ⟪M.hilbertBasis k, ⟪M.hilbertBasis j, f⟫_ℂ • M.hilbertBasis j⟫_ℂ =
            if j = k then ⟪M.hilbertBasis k, f⟫_ℂ else 0 := fun j _ ↦ by
        rw [inner_smul_right, orthonormal_iff_ite.mp M.hilbertBasis.orthonormal k j]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, Ne.symm hjk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hkm : k.1 < m
      · have hk_mem : k ∈ M.activeFinset m := (M.mem_activeFinset_iff m k).mpr hkm
        simp [hkm, hk_mem]
      · have hk_nmem : k ∉ M.activeFinset m := fun hmem ↦
          hkm ((M.mem_activeFinset_iff m k).mp hmem)
        simp [hkm, hk_nmem]
    have hg_samp_bound : ∑ j : Fin (10 * m), sw j * ‖g (x j)‖ ^ 2 ≤
        240 * (m : ℝ) * τ * ‖g‖ ^ 2 := by
      set Eg : ℝ := ∑ j : Fin (10 * m), sw j * ‖g (x j)‖ ^ 2
      by_cases hEg0 : Eg = 0
      · rw [hEg0]; positivity
      · have hEg_pos : 0 < Eg := lt_of_le_of_ne
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hsw_pos j).le (sq_nonneg _)) (Ne.symm hEg0)
        let a : Fin (10 * m) → ℂ := fun j ↦ (Real.sqrt (sw j) : ℂ) * g (x j)
        have ha_norm_sq : ∑ j : Fin (10 * m), ‖a j‖ ^ 2 = Eg := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [a]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (hsw_pos j).le]
        have hhas_g : ∀ j : Fin (10 * m),
            HasSum (fun k : {k : ℕ // 0 < M.singularVal k} ↦
              M.hilbertBasis.repr g k * (M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j)) (g (x j)) :=
          fun j ↦ by
            have h := (RKHS.eval H (x j)).hasSum (M.hilbertBasis.hasSum_repr g)
            simpa [RKHS.eval_apply, M.coe_hilbertBasis, mul_assoc] using h
        have hhas_Eg : HasSum (fun k : {k : ℕ // 0 < M.singularVal k} ↦
            M.hilbertBasis.repr g k *
              ∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j))) (Eg : ℂ) := by
          have hsum_j : HasSum (fun k : {k : ℕ // 0 < M.singularVal k} ↦
              ∑ j : Fin (10 * m), (conj (a j) * (Real.sqrt (sw j) : ℂ)) *
                (M.hilbertBasis.repr g k * (M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j)))
              (∑ j : Fin (10 * m), (conj (a j) * (Real.sqrt (sw j) : ℂ)) * g (x j)) :=
            hasSum_sum fun j _ ↦ (hhas_g j).mul_left _
          have hEg_val : ∑ j : Fin (10 * m), (conj (a j) * (Real.sqrt (sw j) : ℂ)) * g (x j) =
              (Eg : ℂ) := by
            dsimp only [Eg, a]
            simp only [Complex.ofReal_sum, Complex.ofReal_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, Complex.conj_ofReal, ofReal_norm_sq_sp]
            have hsq : (Real.sqrt (sw j) : ℂ) * (Real.sqrt (sw j) : ℂ) = (sw j : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hsw_pos j).le]
            calc
              (Real.sqrt (sw j) : ℂ) * conj (g (x j)) * (Real.sqrt (sw j) : ℂ) * g (x j)
                  = ((Real.sqrt (sw j) : ℂ) * (Real.sqrt (sw j) : ℂ)) * (conj (g (x j)) * g (x j))
                    := by ring
              _ = (sw j : ℂ) * (conj (g (x j)) * g (x j)) := by rw [hsq]
          rw [hEg_val] at hsum_j
          exact hsum_j.congr_fun fun k ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hnorm_g_sq := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          (M.hilbertBasis.repr g)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two,
          M.hilbertBasis.repr.norm_map g] at hnorm_g_sq
        have hsum_tail_x : ∀ j : Fin (10 * m),
            Summable fun r : ℕ ↦ (M.singularVal (m + r) * ‖M.basisFun (m + r) (x j)‖) ^ 2 :=
          fun j ↦ (M.summable_pointwise_mul_sq (x j)).comp_injective (add_right_injective m)
        have hW_sum_a : ∑' r : ℕ, ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
            ((M.singularVal (m + r) : ℂ) * M.basisFun (m + r) (x j))‖ ^ 2 ≤
            2 * τ * (120 * (m : ℝ) * Eg) := by
          simpa only [ha_norm_sq] using hW_tail a
        have hW_summable : Summable fun r : ℕ ↦ ‖∑ j : Fin (10 * m),
            conj (a j) * (Real.sqrt (sw j) : ℂ) *
              ((M.singularVal (m + r) : ℂ) * M.basisFun (m + r) (x j))‖ ^ 2 := by
          refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun r ↦ ?_)
            (summable_sum (s := Finset.univ) fun j _ ↦ ((hsum_tail_x j).mul_left
              ((10 * m : ℝ) * (‖a j‖ ^ 2 * sw j))))
          have hcs : ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
              ((M.singularVal (m + r) : ℂ) * M.basisFun (m + r) (x j))‖ ^ 2 ≤
              (10 * m : ℝ) * ∑ j : Fin (10 * m), (‖a j‖ ^ 2 * sw j) *
                (M.singularVal (m + r) * ‖M.basisFun (m + r) (x j)‖) ^ 2 := by
            calc
              ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                  ((M.singularVal (m + r) : ℂ) * M.basisFun (m + r) (x j))‖ ^ 2
                  ≤ (∑ j : Fin (10 * m), (1 : ℝ) * ((‖a j‖ * Real.sqrt (sw j)) *
                      (M.singularVal (m + r) * ‖M.basisFun (m + r) (x j)‖))) ^ 2 := by
                    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [one_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
                      Complex.norm_real, Complex.norm_real,
                      Real.norm_of_nonneg (Real.sqrt_nonneg _),
                      Real.norm_of_nonneg (M.singularVal_nonneg _)]
              _ ≤ (∑ _ : Fin (10 * m), (1 : ℝ) ^ 2) * ∑ j : Fin (10 * m),
                    ((‖a j‖ * Real.sqrt (sw j)) *
                      (M.singularVal (m + r) * ‖M.basisFun (m + r) (x j)‖)) ^ 2 :=
                Finset.sum_mul_sq_le_sq_mul_sq _ _ _
              _ = (10 * m : ℝ) * ∑ j : Fin (10 * m), (‖a j‖ ^ 2 * sw j) *
                    (M.singularVal (m + r) * ‖M.basisFun (m + r) (x j)‖) ^ 2 := by
                simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
                congr 1; refine Finset.sum_congr rfl fun j _ ↦ by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (hsw_pos j).le]
          simpa only [Finset.mul_sum, mul_assoc] using hcs
        have hfin_Eg : ∀ s : Finset {k : ℕ // 0 < M.singularVal k},
            ‖∑ k ∈ s, M.hilbertBasis.repr g k *
              ∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j))‖ ^ 2 ≤
              ‖g‖ ^ 2 * (2 * τ * (120 * (m : ℝ) * Eg)) := by
          intro s
          let s' := s.filter fun k ↦ m ≤ k.1
          have hsum_s' : ∑ k ∈ s, M.hilbertBasis.repr g k *
              ∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j)) =
              ∑ k ∈ s', M.hilbertBasis.repr g k *
                ∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                  ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hkm : m ≤ k.1
            · simp [hkm]
            · have hlt : k.1 < m := by omega
              simp [hg_repr k, hlt, hkm]
          rw [hsum_s']
          have hcs : ‖∑ k ∈ s', M.hilbertBasis.repr g k *
                ∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                  ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j))‖ ^ 2 ≤
              (∑ k ∈ s', ‖M.hilbertBasis.repr g k‖ ^ 2) *
                (∑ k ∈ s', ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                  ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j))‖ ^ 2) := by
            calc
              ‖∑ k ∈ s', M.hilbertBasis.repr g k *
                    ∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                      ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j))‖ ^ 2
                  ≤ (∑ k ∈ s', ‖M.hilbertBasis.repr g k‖ *
                      ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                        ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j))‖) ^ 2 := by
                    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
                    exact Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
              _ ≤ (∑ k ∈ s', ‖M.hilbertBasis.repr g k‖ ^ 2) *
                    (∑ k ∈ s', ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                      ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j))‖ ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq s' _ _
          have h1 : ∑ k ∈ s', ‖M.hilbertBasis.repr g k‖ ^ 2 ≤ ‖g‖ ^ 2 := by
            rw [← hnorm_g_sq.tsum_eq]
            exact hnorm_g_sq.summable.sum_le_tsum s' (fun _ _ ↦ sq_nonneg _)
          have h2 : ∑ k ∈ s', ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
              ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j))‖ ^ 2 ≤
              2 * τ * (120 * (m : ℝ) * Eg) := by
            let T := s'.image fun k ↦ k.1 - m
            have hbij : ∑ k ∈ s', ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j))‖ ^ 2 =
                ∑ r ∈ T, ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                  ((M.singularVal (m + r) : ℂ) * M.basisFun (m + r) (x j))‖ ^ 2 := by
              refine Finset.sum_bij (fun k _ ↦ k.1 - m)
                (fun k hk ↦ Finset.mem_image_of_mem _ hk)
                (fun k₁ hk₁ k₂ hk₂ heq ↦ by
                  have h₁ := (Finset.mem_filter.mp hk₁).2
                  have h₂ := (Finset.mem_filter.mp hk₂).2
                  exact Subtype.ext (by omega))
                (fun r hr ↦ by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr; exact ⟨k, hk, rfl⟩)
                (fun k hk ↦ by rw [Nat.add_sub_of_le (Finset.mem_filter.mp hk).2])
            rw [hbij]
            exact (hW_summable.sum_le_tsum T (fun _ _ ↦ sq_nonneg _)).trans hW_sum_a
          exact hcs.trans
            (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
        have hEg_sq : Eg ^ 2 ≤ ‖g‖ ^ 2 * (2 * τ * (120 * (m : ℝ) * Eg)) := by
          have htend : Tendsto (fun s : Finset {k : ℕ // 0 < M.singularVal k} ↦
              ‖∑ k ∈ s, M.hilbertBasis.repr g k *
                ∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
                  ((M.singularVal k.1 : ℂ) * M.basisFun k.1 (x j))‖ ^ 2)
              atTop (𝓝 (‖(Eg : ℂ)‖ ^ 2)) := hhas_Eg.norm.pow 2
          rw [Complex.norm_real, Real.norm_of_nonneg hEg_pos.le] at htend
          exact le_of_tendsto htend (Eventually.of_forall hfin_Eg)
        exact le_of_mul_le_mul_right (by linarith [show Eg ^ 2 = Eg * Eg by ring]) hEg_pos
    let Ag_L2 : Lp ℂ 2 μ := ∑ r : Fin m, c_g r • (M.memLp_basisFun r.1).toLp (M.basisFun r.1)
    have hae_Ag : (Ag_L2 : D → ℂ) =ᵐ[μ] fun t ↦ ∑ j : Fin (10 * m), g (x j) * φ j t := by
      have hsum_lp : ∀ s : Finset (Fin m),
          ((∑ r ∈ s, c_g r • (M.memLp_basisFun r.1).toLp (M.basisFun r.1) : Lp ℂ 2 μ) : D → ℂ) =ᵐ[μ]
            fun t ↦ ∑ r ∈ s, c_g r * M.basisFun r.1 t := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => filter_upwards [Lp.coeFn_zero ℂ 2 μ] with t ht; simpa using ht
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (c_g a • (M.memLp_basisFun a.1).toLp (M.basisFun a.1))
            (∑ r ∈ s, c_g r • (M.memLp_basisFun r.1).toLp (M.basisFun r.1)),
            Lp.coeFn_smul (c_g a) ((M.memLp_basisFun a.1).toLp (M.basisFun a.1)),
            (M.memLp_basisFun a.1).coeFn_toLp, ih] with t h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul, h4, Finset.sum_insert ha]
      filter_upwards [hsum_lp Finset.univ] with t ht
      rw [ht, ← hAg_eq t]
    have hae_err : (fun t ↦ f t - ∑ j : Fin (10 * m), f (x j) * φ j t) =ᵐ[μ]
        ((M.toL2CLM g - Ag_L2 : Lp ℂ 2 μ) : D → ℂ) := by
      filter_upwards [Lp.coeFn_sub (M.toL2CLM g) Ag_L2, M.coeFn_toL2CLM g, hae_Ag] with t h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      have hf_split : ∀ z : D, f z = p z + g z := fun z ↦ by dsimp only [g]; simp
      rw [hf_split t]
      have hsum_split : ∑ j : Fin (10 * m), f (x j) * φ j t =
          (∑ j : Fin (10 * m), p (x j) * φ j t) + ∑ j : Fin (10 * m), g (x j) * φ j t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hf_split (x j), add_mul]
      rw [hsum_split, hp_repro t]; ring
    have horth_g_b : ∀ r : Fin m, ⟪M.toL2CLM g, (M.memLp_basisFun r.1).toLp (M.basisFun r.1)⟫_ℂ =
        0 := by
      intro r
      have hhas_L2 : HasSum (fun k : {k : ℕ // 0 < M.singularVal k} ↦
          M.hilbertBasis.repr g k • M.toL2CLM (M.hilbertBasis k)) (M.toL2CLM g) :=
        (M.toL2CLM.hasSum (M.hilbertBasis.hasSum_repr g)).congr_fun fun k ↦
          (map_smul M.toL2CLM _ _).symm
      have hinner := (innerSL ℂ ((M.memLp_basisFun r.1).toLp (M.basisFun r.1))).hasSum hhas_L2
      have hzero_term : ∀ k : {k : ℕ // 0 < M.singularVal k},
          ⟪(M.memLp_basisFun r.1).toLp (M.basisFun r.1),
            M.hilbertBasis.repr g k • M.toL2CLM (M.hilbertBasis k)⟫_ℂ = 0 := fun k ↦ by
        by_cases hkm : k.1 < m
        · simp [hg_repr k, hkm]
        · rw [M.toL2CLM_hilbertBasis, inner_smul_right, inner_smul_right,
            M.orthonormal_basisFun.2 (by omega : r.1 ≠ k.1), mul_zero, mul_zero]
      have h0 : ⟪(M.memLp_basisFun r.1).toLp (M.basisFun r.1), M.toL2CLM g⟫_ℂ = 0 :=
        (hinner.congr_fun fun k ↦ (hzero_term k).symm).unique hasSum_zero
      rw [← inner_conj_symm, h0, map_zero]
    have horth_g_Ag : ⟪M.toL2CLM g, Ag_L2⟫_ℂ = 0 := by
      dsimp only [Ag_L2]; rw [inner_sum]
      refine Finset.sum_eq_zero fun r _ ↦ by rw [inner_smul_right, horth_g_b r, mul_zero]
    have hAg_norm_sq : ‖Ag_L2‖ ^ 2 = ∑ r : Fin m, ‖c_g r‖ ^ 2 :=
      norm_sum_smul_sq_of_orthonormal
        (M.orthonormal_basisFun.comp (fun r : Fin m ↦ r.1) (fun _ _ h ↦ Fin.ext h)) c_g
    have hg_L2_sq : ‖M.toL2CLM g‖ ^ 2 ≤ τ * ‖g‖ ^ 2 := by
      have hhas_L2 : HasSum (fun k : {k : ℕ // 0 < M.singularVal k} ↦
          M.hilbertBasis.repr g k • M.toL2CLM (M.hilbertBasis k)) (M.toL2CLM g) :=
        (M.toL2CLM.hasSum (M.hilbertBasis.hasSum_repr g)).congr_fun fun k ↦
          (map_smul M.toL2CLM _ _).symm
      have hnorm_g_sq :=
        lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (M.hilbertBasis.repr g)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two,
        M.hilbertBasis.repr.norm_map g] at hnorm_g_sq
      have hfin_le : ∀ s : Finset {k : ℕ // 0 < M.singularVal k},
          ‖∑ k ∈ s, M.hilbertBasis.repr g k • M.toL2CLM (M.hilbertBasis k)‖ ^ 2 ≤
            τ * ‖g‖ ^ 2 := by
        intro s
        have hrew : ∑ k ∈ s, M.hilbertBasis.repr g k • M.toL2CLM (M.hilbertBasis k) =
            ∑ k ∈ s, (M.hilbertBasis.repr g k * (M.singularVal k.1 : ℂ)) •
              (M.memLp_basisFun k.1).toLp (M.basisFun k.1) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [M.toL2CLM_hilbertBasis, smul_smul]
        rw [hrew]
        have horth_sub : Orthonormal ℂ fun k : {k : ℕ // 0 < M.singularVal k} ↦
            (M.memLp_basisFun k.1).toLp (M.basisFun k.1) :=
          M.orthonormal_basisFun.comp Subtype.val Subtype.val_injective
        have hsq : ‖∑ k ∈ s, (M.hilbertBasis.repr g k * (M.singularVal k.1 : ℂ)) •
            (M.memLp_basisFun k.1).toLp (M.basisFun k.1)‖ ^ 2 =
            ∑ k ∈ s, ‖M.hilbertBasis.repr g k * (M.singularVal k.1 : ℂ)‖ ^ 2 := by
          have h := congrArg RCLike.re (horth_sub.inner_sum
            (fun k ↦ M.hilbertBasis.repr g k * (M.singularVal k.1 : ℂ))
            (fun k ↦ M.hilbertBasis.repr g k * (M.singularVal k.1 : ℂ)) s)
          rw [inner_self_eq_norm_sq, map_sum] at h
          exact h.trans (Finset.sum_congr rfl fun k _ ↦ by
            let z : ℂ := M.hilbertBasis.repr g k * (M.singularVal k.1 : ℂ)
            change (conj z * z).re = ‖z‖ ^ 2
            rw [← ofReal_norm_sq_sp, Complex.ofReal_re])
        rw [hsq]
        calc
          ∑ k ∈ s, ‖M.hilbertBasis.repr g k * (M.singularVal k.1 : ℂ)‖ ^ 2
              ≤ ∑ k ∈ s, τ * ‖M.hilbertBasis.repr g k‖ ^ 2 := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                by_cases hkm : k.1 < m
                · simp [hg_repr k, hkm]
                · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (M.singularVal_nonneg k.1),
                    mul_pow, mul_comm]
                  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                  exact (pow_le_pow_left₀ (M.singularVal_nonneg k.1)
                    (M.singularVal_antitone (by omega)) 2).trans hτ_ge
          _ = τ * ∑ k ∈ s, ‖M.hilbertBasis.repr g k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ τ * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_left
              (by
                rw [← hnorm_g_sq.tsum_eq]
                exact hnorm_g_sq.summable.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
              hτ_pos.le
      exact le_of_tendsto (hhas_L2.norm.pow 2) (Eventually.of_forall hfin_le)
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (M.toL2CLM g) (-Ag_L2) (by rw [inner_neg_right, horth_g_Ag, neg_zero])
    simp_rw [← sq] at hpyth
    rw [← sub_eq_add_neg, norm_neg, hAg_norm_sq] at hpyth
    have htot_sq : ‖M.toL2CLM g - Ag_L2‖ ^ 2 ≤ (Real.sqrt (433 * τ) * ‖g‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hpyth]
      have hAg_le : ∑ r : Fin m, ‖c_g r‖ ^ 2 ≤ 60 * τ * ‖g‖ ^ 2 := by
        calc
          ∑ r : Fin m, ‖c_g r‖ ^ 2
              ≤ (4 * (m : ℝ))⁻¹ * ∑ j : Fin (10 * m), sw j * ‖g (x j)‖ ^ 2 := hcg_norm_sq
          _ ≤ (4 * (m : ℝ))⁻¹ * (240 * (m : ℝ) * τ * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hg_samp_bound (by positivity)
          _ = 60 * τ * ‖g‖ ^ 2 := by field_simp [hm_pos.ne']; ring
      nlinarith [sq_nonneg ‖g‖]
    have htot : ‖M.toL2CLM g - Ag_L2‖ ≤ Real.sqrt (433 * τ) * ‖g‖ := by
      nlinarith [norm_nonneg (M.toL2CLM g - Ag_L2),
        mul_nonneg (Real.sqrt_nonneg (433 * τ)) (norm_nonneg g)]
    rw [eLpNorm_congr_ae hae_err, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal htot

private lemma subsampled_tail_bound_of_W_sub.{u, v} {D : Type u} [MeasurableSpace D]
    {μ : Measure D} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H D ℂ] (M : MercerExpansion μ H) {m N : ℕ} (hN_pos : (0 : ℝ) < N)
    {τ : ℝ} (hτ_pos : 0 < τ) (X : Fin N → D) (ρR : Fin N → ℝ) (hρR_pos : ∀ i, 0 < ρR i)
    (idx : Fin (10 * m) → Fin N) (w : Fin (10 * m) → ℝ) (hw_pos : ∀ j, 0 < w j)
    (hW_sub : ∀ a : Fin (10 * m) → ℂ,
      (∑ j : Fin (10 * m), ∑ k : Fin (10 * m),
        conj (a j) * a k * ((Real.sqrt (w j) * Real.sqrt (w k) : ℝ) : ℂ) *
          ((((2 * τ * (N : ℝ) * Real.sqrt (ρR (idx j)) * Real.sqrt (ρR (idx k)))⁻¹ : ℝ) : ℂ) *
            ∑' r : ℕ, ((M.singularVal (m + r) ^ 2 : ℝ) : ℂ) *
              M.basisFun (m + r) (X (idx j)) * conj (M.basisFun (m + r) (X (idx k))))).re ≤
        120 * (m : ℝ) * ∑ j : Fin (10 * m), ‖a j‖ ^ 2)
    (a : Fin (10 * m) → ℂ) :
    ∑' r : ℕ, ‖∑ j : Fin (10 * m), conj (a j) *
        (Real.sqrt (w j / ((N : ℝ) * ρR (idx j))) : ℂ) *
        ((M.singularVal (m + r) : ℂ) * M.basisFun (m + r) (X (idx j)))‖ ^ 2 ≤
      2 * τ * (120 * (m : ℝ) * ∑ j : Fin (10 * m), ‖a j‖ ^ 2) := by
  have hW_sub_a := hW_sub a
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hsum_tail_x : ∀ j : Fin (10 * m),
      Summable fun r : ℕ ↦ (M.singularVal (m + r) * ‖M.basisFun (m + r) (X (idx j))‖) ^ 2 :=
    fun j ↦ (M.summable_pointwise_mul_sq (X (idx j))).comp_injective (add_right_injective m)
  have hinner_sum : ∀ j k : Fin (10 * m), Summable fun r : ℕ ↦
      ((M.singularVal (m + r) ^ 2 : ℝ) : ℂ) * M.basisFun (m + r) (X (idx j)) *
        conj (M.basisFun (m + r) (X (idx k))) := fun j k ↦ by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (((hsum_tail_x j).add (hsum_tail_x k)).mul_left (1 / 2 : ℝ)))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), RCLike.norm_conj]
    nlinarith [sq_nonneg (M.singularVal (m + r) * ‖M.basisFun (m + r) (X (idx j))‖ -
      M.singularVal (m + r) * ‖M.basisFun (m + r) (X (idx k))‖)]
  have hW_sum_ij : ∀ j k : Fin (10 * m), Summable fun r : ℕ ↦
      conj (a j) * a k * ((Real.sqrt (w j) * Real.sqrt (w k) : ℝ) : ℂ) *
        ((((2 * τ * (N : ℝ) * Real.sqrt (ρR (idx j)) * Real.sqrt (ρR (idx k)))⁻¹ : ℝ) : ℂ) *
          (((M.singularVal (m + r) ^ 2 : ℝ) : ℂ) * M.basisFun (m + r) (X (idx j)) *
            conj (M.basisFun (m + r) (X (idx k))))) :=
    fun j k ↦ ((hinner_sum j k).mul_left _).mul_left _
  have htsum_W : (∑ j : Fin (10 * m), ∑ k : Fin (10 * m),
      conj (a j) * a k * ((Real.sqrt (w j) * Real.sqrt (w k) : ℝ) : ℂ) *
        ((((2 * τ * (N : ℝ) * Real.sqrt (ρR (idx j)) * Real.sqrt (ρR (idx k)))⁻¹ : ℝ) : ℂ) *
          ∑' r : ℕ, ((M.singularVal (m + r) ^ 2 : ℝ) : ℂ) *
            M.basisFun (m + r) (X (idx j)) * conj (M.basisFun (m + r) (X (idx k))))) =
      (((2 * τ)⁻¹ * ∑' r : ℕ, ‖∑ j : Fin (10 * m), conj (a j) *
        (Real.sqrt (w j / ((N : ℝ) * ρR (idx j))) : ℂ) *
        ((M.singularVal (m + r) : ℂ) * M.basisFun (m + r) (X (idx j)))‖ ^ 2 : ℝ) : ℂ) := by
    have hrew : (∑ j : Fin (10 * m), ∑ k : Fin (10 * m),
        conj (a j) * a k * ((Real.sqrt (w j) * Real.sqrt (w k) : ℝ) : ℂ) *
          ((((2 * τ * (N : ℝ) * Real.sqrt (ρR (idx j)) * Real.sqrt (ρR (idx k)))⁻¹ : ℝ) : ℂ) *
            ∑' r : ℕ, ((M.singularVal (m + r) ^ 2 : ℝ) : ℂ) *
              M.basisFun (m + r) (X (idx j)) * conj (M.basisFun (m + r) (X (idx k))))) =
        ∑' r : ℕ, ∑ j : Fin (10 * m), ∑ k : Fin (10 * m),
          conj (a j) * a k * ((Real.sqrt (w j) * Real.sqrt (w k) : ℝ) : ℂ) *
            ((((2 * τ * (N : ℝ) * Real.sqrt (ρR (idx j)) * Real.sqrt (ρR (idx k)))⁻¹ : ℝ) : ℂ) *
              (((M.singularVal (m + r) ^ 2 : ℝ) : ℂ) * M.basisFun (m + r) (X (idx j)) *
                conj (M.basisFun (m + r) (X (idx k))))) := by
      rw [Summable.tsum_finsetSum fun j _ ↦ summable_sum fun k _ ↦ hW_sum_ij j k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Summable.tsum_finsetSum fun k _ ↦ hW_sum_ij j k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tsum_mul_left, tsum_mul_left]
    rw [hrew, Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rw [ofReal_norm_sq_sp, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    have hsw_sqrt : ∀ l : Fin (10 * m),
        (Real.sqrt (w l / ((N : ℝ) * ρR (idx l))) : ℂ) =
          (Real.sqrt (w l) : ℂ) * ((Real.sqrt (N : ℝ))⁻¹ : ℂ) *
            ((Real.sqrt (ρR (idx l)))⁻¹ : ℂ) := fun l ↦ by
      rw [Real.sqrt_div (hw_pos l).le, Real.sqrt_mul hN_pos.le]
      push_cast
      have h1 : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN_pos).ne'
      have h2 : (Real.sqrt (ρR (idx l)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hρR_pos (idx l))).ne'
      field_simp [h1, h2]
    have hN_sq : ((Real.sqrt (N : ℝ))⁻¹ : ℂ) * ((Real.sqrt (N : ℝ))⁻¹ : ℂ) = (N : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt hN_pos.le, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hinv : (((2 * τ * (N : ℝ) * Real.sqrt (ρR (idx k)) *
        Real.sqrt (ρR (idx j)))⁻¹ : ℝ) : ℂ) =
        ((2 * τ)⁻¹ : ℂ) * (N : ℂ)⁻¹ * ((Real.sqrt (ρR (idx k)))⁻¹ : ℂ) *
          ((Real.sqrt (ρR (idx j)))⁻¹ : ℂ) := by
      push_cast
      have h1 : (2 * (τ : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hτ_pos.ne')
      have h3 : (Real.sqrt (ρR (idx k)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hρR_pos (idx k))).ne'
      have h4 : (Real.sqrt (ρR (idx j)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hρR_pos (idx j))).ne'
      field_simp [h1, hN_ne, h3, h4]
    rw [hsw_sqrt j, hsw_sqrt k, hinv, ← hN_sq]; push_cast; ring
  rw [htsum_W, Complex.ofReal_re] at hW_sub_a
  have hmul := mul_le_mul_of_nonneg_left hW_sub_a (by positivity : 0 ≤ 2 * τ)
  rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul

/-! ### 3. Dolbeault–Krieg–Ullrich $L_2(\mu)$ subsampling theorem under standard Lean axioms -/

/-- **Dolbeault–Krieg–Ullrich $L_2(\mu)$ Subsampling Theorem** (proved unconditionally under
standard Lean axioms; M. Dolbeault, D. Krieg, and M. Ullrich,
*"A sharp upper bound for sampling numbers in $L_2$"*, Applied and Computational Harmonic Analysis
**63** (2023), 113–134, Theorem 23, `doi:10.1016/j.acha.2022.12.001`): there exists a universal
integer constant $c \ge 1$ ($c = 10$) such that for every measure space $(D, \Sigma, \mu)$, every
complex reproducing kernel Hilbert space $H$ on $D$ with Mercer expansion `M : MercerExpansion μ H`,
and every integer $m \ge 1$, there exist $c m$ sampling nodes `x : Fin (c * m) → D` and
reconstruction functions `φ : Fin (c * m) → D → ℂ` in $V_m = \mathrm{span}\{b_0, \dots, b_{m-1}\}$
satisfying
$$\|f - \sum_{i=1}^{cm} f(x_i)\varphi_i\|_{L_2(\mu)}^2 \le
  433 \max\Big\{\sigma_m^2, \frac{1}{m}\sum_{k \ge m} \sigma_k^2\Big\} \|f - P_m f\|_H^2$$
for all $f \in H$. -/
theorem dolbeault_krieg_ullrich_rkhs_l2_sampling.{u, v} :
    ∃ c : ℕ, 0 < c ∧
      ∀ {D : Type u} [MeasurableSpace D] (μ : Measure D)
        {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [RKHS ℂ H D ℂ]
        (M : MercerExpansion μ H) {m : ℕ}, 0 < m →
        ∃ (x : Fin (c * m) → D) (φ : Fin (c * m) → D → ℂ),
          (∀ i : Fin (c * m), φ i ∈ M.basisSubspace m) ∧
          ∀ f : H,
            eLpNorm (fun t ↦ f t - ∑ i : Fin (c * m), f (x i) * φ i t) 2 μ ≤
              ENNReal.ofReal
                (Real.sqrt
                  (433 * max (M.singularVal m ^ 2)
                    ((∑' k : ℕ, M.singularVal (m + k) ^ 2) / (m : ℝ))) *
                  ‖f - M.truncProj m f‖) := by
  classical
  refine ⟨10, by decide, ?_⟩
  intro D _ μ H _ _ _ _ M m hm
  by_cases hzero : ∀ k : ℕ, M.singularVal (m + k) = 0
  · -- Zero-tail branch: exact recovery using `exists_exact_sampling_of_singularVal_zero_above`
    obtain ⟨x₀, φ₀, hφ₀_mem, hexact⟩ := exists_exact_sampling_of_singularVal_zero_above M hm hzero
    let d₀ : D := x₀ ⟨0, hm⟩
    let x : Fin (10 * m) → D := fun i ↦ if h : i.1 < m then x₀ ⟨i.1, h⟩ else d₀
    let φ : Fin (10 * m) → D → ℂ := fun i ↦ if h : i.1 < m then φ₀ ⟨i.1, h⟩ else 0
    refine ⟨x, φ, fun i ↦ ?_, fun f ↦ ?_⟩
    · by_cases h : i.1 < m
      · simp only [φ, h, ↓reduceDIte]; exact hφ₀_mem ⟨i.1, h⟩
      · simp [φ, h]
    · have hfn0 : (fun t ↦ f t - ∑ i : Fin (10 * m), f (x i) * φ i t) = 0 := by
        ext t
        have hsum : ∑ i : Fin (10 * m), f (x i) * φ i t = ∑ j : Fin m, f (x₀ j) * φ₀ j t := by
          let emb : Fin m ↪ Fin (10 * m) := Fin.castLEEmb (by omega)
          have h1 : ∑ j : Fin m, f (x₀ j) * φ₀ j t =
              ∑ i ∈ Finset.univ.map emb, f (x i) * φ i t := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun j _ ↦ by simp [emb, x, φ, j.2]
          rw [h1]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have hnot : ¬ i.1 < m := fun hlt ↦
            hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
          simp [φ, hnot]
        rw [hsum, ← hexact f t, sub_self]; rfl
      rw [hfn0, eLpNorm_zero]; exact zero_le
  · -- Positive-tail branch: discretization + two-matrix weighted BSS + weighted least squares
    push Not at hzero
    obtain ⟨k₀, hk₀⟩ := hzero
    have hsum_tail : Summable fun k : ℕ ↦ M.singularVal (m + k) ^ 2 :=
      M.summable_singularVal_sq.comp_injective (add_right_injective m)
    have hS_pos : 0 < ∑' k : ℕ, M.singularVal (m + k) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hk₀) (hsum_tail.le_tsum k₀ fun _ _ ↦ sq_nonneg _)
    set N := 1000 * m ^ 2
    set S := ∑' k : ℕ, M.singularVal (m + k) ^ 2
    set τ := max (M.singularVal m ^ 2) (S / (m : ℝ))
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
    have hτ_pos : 0 < τ := lt_of_lt_of_le (div_pos hS_pos hm_pos) (le_max_right _ _)
    have hN_pos_nat : 0 < N := by dsimp only [N]; positivity
    have hcond :
        4 * (m : ℝ) ^ 2 / ((1 / 2 : ℝ) ^ 2 * (N : ℝ)) +
          4 * (m : ℝ) ^ 2 / ((1 : ℝ) ^ 2 * (N : ℝ)) < 1 := by
      have hN_val : (N : ℝ) = 1000 * (m : ℝ) ^ 2 := by dsimp only [N]; push_cast; ring
      rw [hN_val]
      field_simp [hm_pos.ne']
      norm_num
    obtain ⟨X, ρR, hρR_pos, _htail_X, _htail_hs, hGN_pd_half, hW_psd, hW_le, hW_tr⟩ :=
      exists_mercer_discretization M hN_pos_nat hm (by norm_num) (by norm_num) (by norm_num)
        hS_pos hcond
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hGN_pd_half
    rw [show (1 + (1 : ℝ)) = 2 by norm_num] at hW_psd hW_le hW_tr
    rw [show (2 : ℝ) / 2 * (m : ℝ) = (m : ℝ) by norm_num] at hW_tr
    set v : Fin N → (Fin m → ℂ) := fun i r ↦ conj (M.basisFun r.1 (X i))
    set G_N : Matrix (Fin m) (Fin m) ℂ :=
      ∑ i : Fin N, ((((N : ℝ) * ρR i)⁻¹ : ℝ) : ℂ) • rankOneMat (v i)
    set W : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i₁ i₂ ↦
      (((2 * τ * (N : ℝ) * Real.sqrt (ρR i₁) * Real.sqrt (ρR i₂))⁻¹ : ℝ) : ℂ) *
        ∑' k : ℕ, ((M.singularVal (m + k) ^ 2 : ℝ) : ℂ) *
          M.basisFun (m + k) (X i₁) * conj (M.basisFun (m + k) (X i₂))
    have hGN_pd : G_N.PosDef := by
      have h1 : G_N = (G_N - ((1 / 2 : ℝ) : ℂ) • 1) + ((1 / 2 : ℝ) : ℂ) • 1 := by abel
      rw [h1]
      exact hGN_pd_half.add_posSemidef
        (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by norm_num)))
    -- Whiten `v i` via `G_N^{-1/2}` to obtain a Parseval frame `u : Fin N → (Fin m → ℂ)`
    let U := hGN_pd.1.eigenvectorUnitary
    let d := hGN_pd.1.eigenvalues
    have hd_pos : ∀ r : Fin m, 0 < d r := hGN_pd.eigenvalues_pos
    let R : Matrix (Fin m) (Fin m) ℂ :=
      (U : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal (fun r ↦ (Real.sqrt (d r) : ℂ)) *
        star (U : Matrix (Fin m) (Fin m) ℂ)
    let Rinv : Matrix (Fin m) (Fin m) ℂ :=
      (U : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal (fun r ↦ ((Real.sqrt (d r))⁻¹ : ℂ)) *
        star (U : Matrix (Fin m) (Fin m) ℂ)
    have hU_mul : (U : Matrix (Fin m) (Fin m) ℂ) * star (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    have hstar_U : star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    have hRinv_herm : Rinv.IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
      dsimp only [Rinv]
      simp only [star_mul, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      congr 2; apply congrArg Matrix.diagonal; funext r; simp
    have hR_herm : R.IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
      dsimp only [R]
      simp only [star_mul, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      congr 2; apply congrArg Matrix.diagonal; funext r; simp
    have hRinv_GN_Rinv : Rinv * G_N * Rinv = 1 := by
      have hspec : G_N = (U : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.diagonal (fun r ↦ (d r : ℂ)) * star (U : Matrix (Fin m) (Fin m) ℂ) := by
        simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hGN_pd.1.spectral_theorem
      rw [hspec]
      dsimp only [Rinv]
      calc
        ((U : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal (fun r ↦ ((Real.sqrt (d r))⁻¹ : ℂ)) *
            star (U : Matrix (Fin m) (Fin m) ℂ)) *
          ((U : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal (fun r ↦ (d r : ℂ)) *
            star (U : Matrix (Fin m) (Fin m) ℂ)) *
          ((U : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal (fun r ↦ ((Real.sqrt (d r))⁻¹ : ℂ)) *
            star (U : Matrix (Fin m) (Fin m) ℂ))
            = (U : Matrix (Fin m) (Fin m) ℂ) *
                (Matrix.diagonal (fun r ↦ ((Real.sqrt (d r))⁻¹ : ℂ)) *
                  Matrix.diagonal (fun r ↦ (d r : ℂ)) *
                  Matrix.diagonal (fun r ↦ ((Real.sqrt (d r))⁻¹ : ℂ))) *
                star (U : Matrix (Fin m) (Fin m) ℂ) := by
              simp only [Matrix.mul_assoc]
              have h1 : ∀ A : Matrix (Fin m) (Fin m) ℂ,
                  star (U : Matrix (Fin m) (Fin m) ℂ) * ((U : Matrix (Fin m) (Fin m) ℂ) * A) = A :=
                fun A ↦ by rw [← Matrix.mul_assoc, hstar_U, Matrix.one_mul]
              rw [h1, h1]
        _ = (U : Matrix (Fin m) (Fin m) ℂ) * 1 * star (U : Matrix (Fin m) (Fin m) ℂ) := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              congr 2
              rw [← Matrix.diagonal_one]
              congr 1; ext r
              rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
                mul_comm _ (d r), mul_assoc, ← mul_inv, Real.mul_self_sqrt (hd_pos r).le,
                mul_inv_cancel₀ (hd_pos r).ne', Complex.ofReal_one]
        _ = 1 := by rw [Matrix.mul_one, hU_mul]
    have hR_Rinv : R * Rinv = 1 := by
      dsimp only [R, Rinv]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (U : Matrix (Fin m) (Fin m) ℂ)), hstar_U, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have h1 : (fun r ↦ (Real.sqrt (d r) : ℂ) * ((Real.sqrt (d r))⁻¹ : ℂ)) = fun _ ↦ (1 : ℂ) := by
        ext r; rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos r)).ne', Complex.ofReal_one]
      rw [h1, Matrix.diagonal_one, Matrix.one_mul, hU_mul]
    have hRR : R * R = G_N := by
      have hspec : G_N = (U : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.diagonal (fun r ↦ (d r : ℂ)) * star (U : Matrix (Fin m) (Fin m) ℂ) := by
        simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hGN_pd.1.spectral_theorem
      rw [hspec]; dsimp only [R]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (U : Matrix (Fin m) (Fin m) ℂ)), hstar_U, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; apply congrArg Matrix.diagonal; funext r
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_pos r).le]
    let u : Fin N → (Fin m → ℂ) := fun i ↦
      ((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ) • (Rinv *ᵥ (v i))
    have hu_frame : ∑ i : Fin N, rankOneMat (u i) = 1 := by
      have hterm : ∀ i : Fin N, rankOneMat (u i) =
          ((((N : ℝ) * ρR i)⁻¹ : ℝ) : ℂ) • (Rinv * rankOneMat (v i) * Rinv) := fun i ↦ by
        ext r s
        simp only [u, rankOneMat_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        have hsq : ((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ) * ((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ) =
            ((((N : ℝ) * ρR i)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt (mul_pos hN_pos (hρR_pos i)).le]
        rw [map_sum]
        calc
          ∑ k : Fin m, ((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ) * (Rinv r k * v i k) *
              ∑ l : Fin m, conj (((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ) * (Rinv s l * v i l))
              = ∑ l : Fin m, ∑ k : Fin m,
                  (((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ) * ((Real.sqrt ((N : ℝ) * ρR i))⁻¹ : ℂ)) *
                    (Rinv r k * (v i k * conj (v i l)) * conj (Rinv s l)) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
                simp only [map_mul, map_inv₀, Complex.conj_ofReal]; ring
          _ = ∑ l : Fin m, ∑ k : Fin m,
                ((((N : ℝ) * ρR i)⁻¹ : ℝ) : ℂ) *
                  (Rinv r k * (v i k * conj (v i l)) * Rinv l s) := by
                refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
                have hsl : conj (Rinv s l) = Rinv l s := by
                  have := congrFun (congrFun hRinv_herm l) s
                  simpa [Matrix.conjTranspose_apply] using this
                rw [hsq, hsl]
      have hsum_eq :
          (∑ i : Fin N, ((((N : ℝ) * ρR i)⁻¹ : ℝ) : ℂ) • (Rinv * rankOneMat (v i) * Rinv)) =
            Rinv * G_N * Rinv := by
        simp only [G_N, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp_rw [hterm]
      rw [hsum_eq, hRinv_GN_Rinv]
    -- Apply dimension-free two-matrix weighted BSS subsampling (`10 * m` points!)
    obtain ⟨idx, w, hw_pos, hB_pd, hW_sub⟩ :=
      exists_weighted_subsampling_of_gram_le hm u hu_frame hW_psd hW_le hW_tr
    let x : Fin (10 * m) → D := fun j ↦ X (idx j)
    let sw : Fin (10 * m) → ℝ := fun j ↦ w j / ((N : ℝ) * ρR (idx j))
    have hsw_pos : ∀ j : Fin (10 * m), 0 < sw j :=
      fun j ↦ div_pos (hw_pos j) (mul_pos hN_pos (hρR_pos (idx j)))
    let G_sub : Matrix (Fin m) (Fin m) ℂ :=
      ∑ j : Fin (10 * m), (sw j : ℂ) • rankOneMat (v (idx j))
    have hG_sub_eq : G_sub =
        R * (∑ j : Fin (10 * m), (w j : ℂ) • rankOneMat (u (idx j))) * R := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      ext r s
      simp only [u, sw, rankOneMat_apply, Matrix.smul_apply, Matrix.mul_apply,
        Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal]
      have hRu : ∀ r : Fin m, ∑ k : Fin m, R r k * (Rinv *ᵥ v (idx j)) k = v (idx j) r := fun r ↦ by
        change (R *ᵥ (Rinv *ᵥ v (idx j))) r = v (idx j) r
        rw [Matrix.mulVec_mulVec, hR_Rinv, Matrix.one_mulVec]
      have hRu_conj : ∀ s : Fin m,
          ∑ l : Fin m, conj ((Rinv *ᵥ v (idx j)) l) * R l s = conj (v (idx j) s) := fun s ↦ by
        have h := congrArg conj (hRu s)
        rw [map_sum] at h
        rw [← h]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul]
        have hsl : conj (R s l) = R l s := by
          have := congrFun (congrFun hR_herm l) s
          simpa [Matrix.conjTranspose_apply] using this
        rw [hsl, mul_comm]
      have hsq : ((Real.sqrt ((N : ℝ) * ρR (idx j)))⁻¹ : ℂ) *
          ((Real.sqrt ((N : ℝ) * ρR (idx j)))⁻¹ : ℂ) = (((N : ℝ) * ρR (idx j))⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (mul_pos hN_pos (hρR_pos (idx j))).le, Complex.ofReal_inv]
        push_cast; rfl
      calc
        ((w j / ((N : ℝ) * ρR (idx j)) : ℝ) : ℂ) * (v (idx j) r * conj (v (idx j) s))
            = (w j : ℂ) * ((((N : ℝ) * ρR (idx j))⁻¹ : ℂ) *
                ((∑ k : Fin m, R r k * (Rinv *ᵥ v (idx j)) k) *
                  (∑ l : Fin m, conj ((Rinv *ᵥ v (idx j)) l) * R l s))) := by
              rw [hRu r, hRu_conj s]; push_cast; ring
        _ = (w j : ℂ) * ∑ l : Fin m,
              (∑ k : Fin m, R r k *
                (((Real.sqrt ((N : ℝ) * ρR (idx j)))⁻¹ : ℂ) * (Rinv *ᵥ v (idx j)) k *
                  (((Real.sqrt ((N : ℝ) * ρR (idx j)))⁻¹ : ℂ) *
                    conj ((Rinv *ᵥ v (idx j)) l)))) * R l s := by
              congr 1
              rw [Finset.sum_mul, Finset.mul_sum]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← hsq]; ring
    have hG_sub_lower : ∀ c : Fin m → ℂ,
        4 * (m : ℝ) * (∑ r : Fin m, ‖c r‖ ^ 2) ≤ (star c ⬝ᵥ (G_sub *ᵥ c)).re := by
      intro c
      let y : Fin m → ℂ := R *ᵥ c
      set B_sub : Matrix (Fin m) (Fin m) ℂ :=
        ∑ j : Fin (10 * m), (w j : ℂ) • rankOneMat (u (idx j))
      have hquad : star c ⬝ᵥ (G_sub *ᵥ c) = star y ⬝ᵥ (B_sub *ᵥ y) := by
        calc
          star c ⬝ᵥ (G_sub *ᵥ c) = star c ⬝ᵥ ((R * B_sub * R) *ᵥ c) := by rw [hG_sub_eq]
          _ = star c ⬝ᵥ (R *ᵥ (B_sub *ᵥ (R *ᵥ c))) := by
            rw [← Matrix.mulVec_mulVec c (R * B_sub) R, ← Matrix.mulVec_mulVec (R *ᵥ c) R B_sub]
          _ = star y ⬝ᵥ (B_sub *ᵥ y) := by
            dsimp only [y]
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hR_herm.eq]
      have hBy : 8 * (m : ℝ) * (∑ r : Fin m, ‖y r‖ ^ 2) ≤ (star c ⬝ᵥ (G_sub *ᵥ c)).re := by
        rw [hquad]
        have h : 0 ≤ (star y ⬝ᵥ
            ((∑ j : Fin (10 * m), (w j : ℂ) • rankOneMat (u (idx j)) -
              ((8 * (m : ℝ) : ℝ) : ℂ) • 1) *ᵥ y)).re :=
          hB_pd.posSemidef.re_dotProduct_nonneg y
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h
        have hyy : (star y ⬝ᵥ y).re = ∑ r : Fin m, ‖y r‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [← ofReal_norm_sq_sp, Complex.ofReal_re]
        rw [hyy] at h; linarith
      have hy_ge : (1 / 2) * (∑ r : Fin m, ‖c r‖ ^ 2) ≤ ∑ r : Fin m, ‖y r‖ ^ 2 := by
        have hy_eq : ∑ r : Fin m, ‖y r‖ ^ 2 = (star c ⬝ᵥ (G_N *ᵥ c)).re := by
          have h1 : ((∑ r : Fin m, ‖y r‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
            simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun r _ ↦ ofReal_norm_sq_sp (y r)
          have h2 : star y ⬝ᵥ y = star c ⬝ᵥ (G_N *ᵥ c) := by
            dsimp only [y]
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hR_herm.eq,
              Matrix.mulVec_mulVec, hRR]
          rw [← h2, ← h1, Complex.ofReal_re]
        rw [hy_eq]
        have h : 0 ≤ (star c ⬝ᵥ ((G_N - ((1 / 2 : ℝ) : ℂ) • 1) *ᵥ c)).re :=
          hGN_pd_half.posSemidef.re_dotProduct_nonneg c
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h
        have hcc : (star c ⬝ᵥ c).re = ∑ r : Fin m, ‖c r‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [← ofReal_norm_sq_sp, Complex.ofReal_re]
        rw [hcc] at h; linarith
      nlinarith
    have hW_tail : ∀ a : Fin (10 * m) → ℂ,
        ∑' r : ℕ, ‖∑ j : Fin (10 * m), conj (a j) * (Real.sqrt (sw j) : ℂ) *
          ((M.singularVal (m + r) : ℂ) * M.basisFun (m + r) (x j))‖ ^ 2 ≤
          2 * τ * (120 * (m : ℝ) * ∑ j : Fin (10 * m), ‖a j‖ ^ 2) :=
      subsampled_tail_bound_of_W_sub M hN_pos hτ_pos X ρR hρR_pos idx w hw_pos hW_sub
    obtain ⟨φ, hφ_mem, hφ_err⟩ :=
      weighted_l2_subsampling_recovery M hm hτ_pos (le_max_left _ _) x sw hsw_pos
        hG_sub_lower hW_tail
    exact ⟨x, φ, hφ_mem, hφ_err⟩

/-- **$L_2(\mu)$ subsampling tail bound**: there exists a universal integer constant $c \ge 1$
such that for every Mercer expansion `M : MercerExpansion μ H` and every $m \ge 1$, there exist
`x : Fin (c * m) → D` and `φ : Fin (c * m) → D → ℂ` in `M.basisSubspace m` satisfying
`‖f - ∑ i, f (x i) φ_i‖_{L_2(μ)} ≤ √((866 / m) ∑_{k ≥ ⌊m/2⌋} σ_k^2) ‖f - P_m f‖_H` for all
$f \in H$. -/
theorem exists_rkhs_l2_sampling_tail_bound.{u, v} :
    ∃ c : ℕ, 0 < c ∧
      ∀ {D : Type u} [MeasurableSpace D] (μ : Measure D)
        {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [RKHS ℂ H D ℂ]
        (M : MercerExpansion μ H) {m : ℕ}, 0 < m →
        ∃ (x : Fin (c * m) → D) (φ : Fin (c * m) → D → ℂ),
          (∀ i : Fin (c * m), φ i ∈ M.basisSubspace m) ∧
          ∀ f : H,
            eLpNorm (fun t ↦ f t - ∑ i : Fin (c * m), f (x i) * φ i t) 2 μ ≤
              ENNReal.ofReal
                (Real.sqrt
                  ((866 / (m : ℝ)) * ∑' k : ℕ, M.singularVal (m / 2 + k) ^ 2) *
                  ‖f - M.truncProj m f‖) := by
  obtain ⟨c, hc_pos, hc_bound⟩ := dolbeault_krieg_ullrich_rkhs_l2_sampling.{u, v}
  refine ⟨c, hc_pos, ?_⟩
  intro D _ μ H _ _ _ _ M m hm
  obtain ⟨x, φ, hφ_mem, h_err⟩ := hc_bound μ M hm
  refine ⟨x, φ, hφ_mem, fun f ↦ (h_err f).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine Real.sqrt_le_sqrt ?_
  have hmax := max_singularVal_tail_le_two_div_mul_tsum
    M.singularVal_nonneg M.singularVal_antitone M.summable_singularVal_sq hm
  calc
    433 * max (M.singularVal m ^ 2) ((∑' k : ℕ, M.singularVal (m + k) ^ 2) / (m : ℝ))
        ≤ 433 * ((2 / (m : ℝ)) * ∑' k : ℕ, M.singularVal (m / 2 + k) ^ 2) :=
      mul_le_mul_of_nonneg_left hmax (by norm_num)
    _ = (866 / (m : ℝ)) * ∑' k : ℕ, M.singularVal (m / 2 + k) ^ 2 := by ring

end PaperLib.Approximation
