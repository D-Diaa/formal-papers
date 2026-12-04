module

public import PaperLib.Analysis.InnerProductSpace.MercerKernel

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Gelfand-Width Lower Bounds for Mercer Reproducing Kernel Hilbert Spaces

This module proves the Osipenko–Parfenov / Cobos–Kühn–Sickel lower bound relating the tail of
squared singular values $\sum_{k > m} \sigma_k^2$ of a Mercer reproducing kernel Hilbert space to
its $m$-th Gelfand width in $L_\infty(\mu)$ on finite measure spaces under standard Lean axioms.

## Main results

* `PaperLib.InnerProductSpace.MercerExpansion.tsum_singularVal_sq_le_meas_mul_gelfandWidth_sq`:
  for a finite measure $\mu$ and a Mercer expansion `M` of `H` with bounded diagonal norm
  `M.eResidualDiagNorm 0 ≠ ⊤`,
  `∑' k, M.singularVal (m + k) ^ 2 ≤ μ.real Set.univ * normedGelfandWidth m (M.toLpTopCLM hK0) ^ 2`.

## References

* K. Yu. Osipenko and O. G. Parfenov, *Ismagilov type theorems for linear, Gel'fand and Bernstein
  $n$-widths*, J. Complexity **11** (1995), 474–492, `doi:10.1006/jcom.1995.1025`.
* F. Cobos, T. Kühn, and W. Sickel, *Optimal approximation of multivariate periodic Sobolev
  functions in the sup-norm*, J. Funct. Anal. **270** (2016), 4196–4212,
  `doi:10.1016/j.jfa.2016.03.014`.
-/

public section

noncomputable section

open MeasureTheory Filter Set PaperLib.Approximation
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace PaperLib.InnerProductSpace.MercerExpansion

private lemma orthonormal_norm_sum_smul_sq {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}
    (hv : Orthonormal ℂ v) (c : ι → ℂ) :
    ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  have h := congrArg RCLike.re (hv.inner_sum c c Finset.univ)
  rw [inner_self_eq_norm_sq, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [RCLike.conj_mul, ← Complex.ofReal_pow]

variable {D : Type*} [MeasurableSpace D] {μ : Measure D} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
  (M : MercerExpansion μ H)

/-- Uniform-basis diagonal bound: if `‖basisFun k x‖ ≤ B` everywhere on `D`, then
`eSupResidualDiagNorm M m ≤ ENNReal.ofReal (B ^ 2 * ∑' k, σ_{m + k}^2)`. -/
theorem eSupResidualDiagNorm_le_of_basis_bound {B : ℝ}
    (hb : ∀ (k : ℕ) (x : D), ‖M.basisFun k x‖ ≤ B) (m : ℕ) :
    M.eSupResidualDiagNorm m ≤
      ENNReal.ofReal (B ^ 2 * ∑' k : ℕ, M.singularVal (m + k) ^ 2) := by
  have htail_sum : Summable fun k : ℕ ↦ M.singularVal (m + k) ^ 2 :=
    M.summable_singularVal_sq.comp_injective (add_right_injective m)
  refine iSup_le fun x ↦ ?_
  rw [M.eResidualDiag_eq_ofReal_tsum]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    ((M.summable_pointwise_mul_sq x).comp_injective (add_right_injective m))
    (htail_sum.mul_left (B ^ 2))
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb (m + k) x) 2)
    (sq_nonneg _)

/-- Boundedness of the residual diagonal at `m = 0` (`eResidualDiagNorm M 0 ≠ ⊤`) implies that
every $f \in H$ belongs to $L_\infty(\mu)$, inducing a continuous linear embedding
`M.toLpTopCLM : H →L[ℂ] Lp ℂ ⊤ μ`. -/
theorem memLp_top_of_eResidualDiagNorm_zero_ne_top (hK0 : M.eResidualDiagNorm 0 ≠ ⊤) (f : H) :
    MemLp (f : D → ℂ) ⊤ μ := by
  rw [MemLp]
  have hle := M.eLpNorm_sub_le_residual_add_christoffel 0 (fun _ ↦ 0)
    (fun _ ↦ Submodule.zero_mem _) f
  simp only [Pi.zero_apply, sub_zero, M.truncProj_zero, zero_apply,
    M.basisSubspace_zero, eChristoffel_bot, zero_mul, add_zero] at hle
  refine lt_of_le_of_lt hle ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK0) eNorm_lt_top

/-- Continuous linear embedding `H →L[ℂ] Lp ℂ ⊤ μ` when `M.eResidualDiagNorm 0 ≠ ⊤`. -/
@[expose]
def toLpTopCLM (hK0 : M.eResidualDiagNorm 0 ≠ ⊤) : H →L[ℂ] Lp ℂ ⊤ μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 f).toLp (f : D → ℂ)
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        filter_upwards [(M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 f₁).toLp _)
            ((M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 f₂).toLp _),
          (M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 f₁).coeFn_toLp,
          (M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 f₂).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, RKHS.coe_add, Pi.add_apply]
      map_smul' := fun c f ↦ by
        dsimp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 f).toLp _),
          (M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 f).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, RKHS.coe_smul, Pi.smul_apply] }
    ((M.eResidualDiagNorm 0 ^ (1 / 2 : ℝ)).toReal)
    (fun f ↦ by
      have hle := M.eLpNorm_sub_le_residual_add_christoffel 0 (fun _ ↦ 0)
        (fun _ ↦ Submodule.zero_mem _) f
      simp only [Pi.zero_apply, sub_zero, M.truncProj_zero, zero_apply,
        M.basisSubspace_zero, eChristoffel_bot, zero_mul, add_zero] at hle
      have hfin : M.eResidualDiagNorm 0 ^ (1 / 2 : ℝ) * ‖f‖ₑ ≠ ⊤ :=
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK0) eNorm_lt_top).ne
      change ‖(M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 f).toLp (f : D → ℂ)‖ ≤ _
      rw [← toReal_eNorm, Lp.eNorm_toLp]
      calc
        (eLpNorm (f : D → ℂ) ⊤ μ).toReal
            ≤ (M.eResidualDiagNorm 0 ^ (1 / 2 : ℝ) * ‖f‖ₑ).toReal :=
          ENNReal.toReal_mono hfin hle
        _ = (M.eResidualDiagNorm 0 ^ (1 / 2 : ℝ)).toReal * ‖f‖ := by
          rw [ENNReal.toReal_mul, toReal_eNorm])

private lemma tail_sum_le_weighted_sum {m d : ℕ} {s : ℕ → ℝ} (hs_anti : Antitone s)
    {p : Fin (m + d) → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hpsum : ∑ i : Fin (m + d), p i = d) :
    ∑ k ∈ Finset.range d, s (m + k) ≤ ∑ i : Fin (m + d), s i.1 * p i := by
  have hsplit_all : ∑ i : Fin (m + d), s i.1 * p i =
      (∑ j : Fin m, s j.1 * p (Fin.castAdd d j)) +
        ∑ k : Fin d, s (m + k.1) * p (Fin.natAdd m k) :=
    Fin.sum_univ_add _
  have hsplit_p : (∑ j : Fin m, p (Fin.castAdd d j)) +
      ∑ k : Fin d, p (Fin.natAdd m k) = (d : ℝ) := by
    rw [← Fin.sum_univ_add, hpsum]
  have hrange_eq : ∑ k ∈ Finset.range d, s (m + k) = ∑ k : Fin d, s (m + k.1) :=
    (Fin.sum_univ_eq_sum_range (fun k ↦ s (m + k)) d).symm
  have hleft : s m * ∑ j : Fin m, p (Fin.castAdd d j) ≤
      ∑ j : Fin m, s j.1 * p (Fin.castAdd d j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hs_anti (Nat.le_of_lt j.2)) (hp0 _)
  have hright : ∑ k : Fin d, s (m + k.1) * (1 - p (Fin.natAdd m k)) ≤
      s m * ∑ k : Fin d, (1 - p (Fin.natAdd m k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_right (hs_anti (Nat.le_add_right m k.1)) ?_
    linarith [hp1 (Fin.natAdd m k)]
  have hones : ∑ k : Fin d, (1 - p (Fin.natAdd m k)) =
      (d : ℝ) - ∑ k : Fin d, p (Fin.natAdd m k) := by
    simp [Finset.sum_sub_distrib]
  have hmul_p : s m * ((d : ℝ) - ∑ k : Fin d, p (Fin.natAdd m k)) =
      s m * ∑ j : Fin m, p (Fin.castAdd d j) := by
    congr 1; linarith [hsplit_p]
  have hsub_eq : ∑ k : Fin d, s (m + k.1) * (1 - p (Fin.natAdd m k)) =
      (∑ k : Fin d, s (m + k.1)) - ∑ k : Fin d, s (m + k.1) * p (Fin.natAdd m k) := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hones, hmul_p, hsub_eq] at hright
  rw [hrange_eq, hsplit_all]
  linarith [hleft, hright]

/-- **Osipenko–Parfenov / Cobos–Kühn–Sickel Gelfand-width lower bound**: on a finite measure space
`(D, μ)`, whenever `M.eResidualDiagNorm 0 ≠ ⊤`,
`∑' k, σ_{m + k}^2 ≤ μ.real Set.univ * c_m(H, L_∞(μ))^2`. -/
theorem tsum_singularVal_sq_le_meas_mul_gelfandWidth_sq [IsFiniteMeasure μ]
    (hK0 : M.eResidualDiagNorm 0 ≠ ⊤) (m : ℕ) :
    (∑' k : ℕ, M.singularVal (m + k) ^ 2) ≤
      μ.real Set.univ * normedGelfandWidth m (M.toLpTopCLM hK0) ^ 2 := by
  classical
  set J := M.toLpTopCLM hK0
  have hfin_G : normedEGelfandWidth m J ≠ ⊤ :=
    (lt_of_le_of_lt (normedEGelfandWidth_le_eNorm m J) eNorm_lt_top).ne
  suffices hforall : ∀ (N : H →ₗ[ℂ] (Fin m → ℂ)) (ψ : (Fin m → ℂ) → Lp ℂ ⊤ μ) (S : ℝ≥0∞),
      S = (⨆ g ∈ Metric.closedBall (0 : H) 1, ‖J g - ψ (N g)‖ₑ) → S ≠ ⊤ →
      ∀ r : ℕ, ∑ k ∈ Finset.range r, M.singularVal (m + k) ^ 2 ≤ μ.real Set.univ * S.toReal ^ 2 by
    have htail_sum : Summable fun k : ℕ ↦ M.singularVal (m + k) ^ 2 :=
      M.summable_singularVal_sq.comp_injective (add_right_injective m)
    refine htail_sum.tsum_le_of_sum_range_le fun r ↦ ?_
    have hnn_sum : 0 ≤ ∑ k ∈ Finset.range r, M.singularVal (m + k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hμ_nn : 0 ≤ μ.real Set.univ := measureReal_nonneg
    rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
    · exfalso
      have hμ_en0 : μ Set.univ = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def, ← hμ0,
          ENNReal.ofReal_zero]
      have hzero_μ : μ = 0 := Measure.measure_univ_eq_zero.mp hμ_en0
      have hn1 : ‖(M.memLp_basisFun 0).toLp (M.basisFun 0)‖ = 1 := M.orthonormal_basisFun.1 0
      have he0 : eLpNorm (M.basisFun 0) 2 μ = 0 := by simp [hzero_μ]
      rw [← Lp.eNorm_toLp (M.memLp_basisFun 0), eNorm_eq_zero] at he0
      rw [he0, norm_zero] at hn1
      norm_num at hn1
    let c_rt := Real.sqrt ((∑ k ∈ Finset.range r, M.singularVal (m + k) ^ 2) / μ.real Set.univ)
    have hen_rt : ENNReal.ofReal c_rt ≤ normedEGelfandWidth m J := by
      refine le_iInf₂ fun N ψ ↦ ?_
      set S := ⨆ g ∈ Metric.closedBall (0 : H) 1, ‖J g - ψ (N g)‖ₑ
      by_cases hStop : S = ⊤
      · simp [hStop]
      have hreal := hforall N ψ S rfl hStop r
      have hdiv : (∑ k ∈ Finset.range r, M.singularVal (m + k) ^ 2) / μ.real Set.univ ≤
          S.toReal ^ 2 :=
        (div_le_iff₀ hμ_pos).mpr (by linarith)
      have hsqrt : c_rt ≤ S.toReal := Real.sqrt_le_iff.mpr ⟨ENNReal.toReal_nonneg, hdiv⟩
      simpa [ENNReal.ofReal_toReal hStop] using ENNReal.ofReal_le_ofReal hsqrt
    have htr_rt := le_normedGelfandWidth_of_ofReal_le (Real.sqrt_nonneg _) hfin_G hen_rt
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htr_rt 2
    rw [Real.sq_sqrt (div_nonneg hnn_sum hμ_pos.le), div_le_iff₀ hμ_pos] at hsq
    linarith
  -- Finite-dimensional kernel + Bessel + countable-sphere duality
  intro N ψ S hS_def hStop r
  by_cases hnone : ∀ k ∈ Finset.range r, M.singularVal (m + k) = 0
  · have h0 : ∑ k ∈ Finset.range r, M.singularVal (m + k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [hnone k hk]
    rw [h0]
    positivity
  push Not at hnone
  obtain ⟨k_pos, hk_pos_mem, hk_pos_ne⟩ := hnone
  have hk_pos : 0 < M.singularVal (m + k_pos) :=
    lt_of_le_of_ne (M.singularVal_nonneg _) hk_pos_ne.symm
  let validD := (Finset.Icc 1 r).filter (fun d ↦ 0 < M.singularVal (m + d - 1))
  have hvalid_ne : validD.Nonempty := by
    refine ⟨k_pos + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩⟩
    · have := Finset.mem_range.mp hk_pos_mem; omega
    · simpa using hk_pos
  let d := validD.max' hvalid_ne
  have hd_mem := Finset.mem_filter.mp (Finset.max'_mem validD hvalid_ne)
  have hd_range : 1 ≤ d ∧ d ≤ r := Finset.mem_Icc.mp hd_mem.1
  have hd_pos_σ : 0 < M.singularVal (m + d - 1) := hd_mem.2
  have hzero_above : ∀ k ∈ Finset.Ico d r, M.singularVal (m + k) = 0 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    by_contra hknz
    have hk_gt : 0 < M.singularVal (m + k) :=
      lt_of_le_of_ne (M.singularVal_nonneg _) (Ne.symm hknz)
    have hmem_k : k + 1 ∈ validD :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa using hk_gt⟩
    have hle_d : k + 1 ≤ d := Finset.le_max' validD (k + 1) hmem_k
    omega
  have hsum_eq_d : ∑ k ∈ Finset.range r, M.singularVal (m + k) ^ 2 =
      ∑ k ∈ Finset.range d, M.singularVal (m + k) ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ hd_range.2]
    have hz : ∑ k ∈ Finset.Ico d r, M.singularVal (m + k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [hzero_above k hk]
    linarith
  rw [hsum_eq_d]
  have hall_pos : ∀ i : Fin (m + d), 0 < M.singularVal i.1 :=
    fun i ↦ lt_of_lt_of_le hd_pos_σ (M.singularVal_antitone (by omega))
  let e_vec : Fin (m + d) → H := fun i ↦ M.hilbertBasis ⟨i.1, hall_pos i⟩
  have he_orth : Orthonormal ℂ e_vec :=
    M.hilbertBasis.orthonormal.comp (fun i : Fin (m + d) ↦ ⟨i.1, hall_pos i⟩)
      (fun _ _ h ↦ Fin.ext (Subtype.mk.inj h))
  let E_sub : Submodule ℂ H := Submodule.span ℂ (Set.range e_vec)
  have hfinrank_E : Module.finrank ℂ E_sub = m + d := by
    rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin]
  let _instFD_E : FiniteDimensional ℂ E_sub :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range e_vec)
  let N_res : E_sub →ₗ[ℂ] (Fin m → ℂ) := N.comp E_sub.subtype
  have hker_dim : d ≤ Module.finrank ℂ (LinearMap.ker N_res) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker N_res
    have hrng : Module.finrank ℂ (LinearMap.range N_res) ≤ m :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)
    omega
  let b_ker := stdOrthonormalBasis ℂ (LinearMap.ker N_res)
  let emb_d : Fin d ↪ Fin (Module.finrank ℂ (LinearMap.ker N_res)) := Fin.castLEEmb hker_dim
  let u : Fin d → H := fun j ↦ (((b_ker (emb_d j) : LinearMap.ker N_res) : E_sub) : H)
  have hu_orth : Orthonormal ℂ u := by
    refine ⟨fun j ↦ ?_, fun {j₁ j₂} hj ↦ ?_⟩
    · exact b_ker.orthonormal.1 (emb_d j)
    · simpa [u] using b_ker.orthonormal.2 (emb_d.injective.ne hj)
  have hu_ker : ∀ j : Fin d, N (u j) = 0 := fun j ↦ (b_ker (emb_d j)).2
  have hu_memE : ∀ j : Fin d, u j ∈ E_sub :=
    fun j ↦ ((b_ker (emb_d j) : LinearMap.ker N_res) : E_sub).2
  -- Apply countable-sphere duality to `(u j : D → ℂ)`
  have hub : ∀ c : EuclideanSpace ℂ (Fin d), ‖c‖ ≤ 1 →
      eLpNorm (fun x ↦ ∑ j : Fin d, c.ofLp j * (u j : D → ℂ) x) ⊤ μ ≤ S := by
    intro c hc
    let w : H := ∑ j : Fin d, c.ofLp j • u j
    have hw_norm : ‖w‖ ≤ 1 := by
      have hsq : ‖w‖ ^ 2 ≤ 1 := by
        rw [orthonormal_norm_sum_smul_sq hu_orth]
        have hc_sq : ∑ j : Fin d, ‖c.ofLp j‖ ^ 2 = ‖c‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        rw [hc_sq]
        nlinarith [norm_nonneg c]
      nlinarith [norm_nonneg w]
    have hw_ker : N w = 0 := by
      simp [w, map_sum, map_smul, hu_ker]
    have hJw_le : ‖J w‖ₑ ≤ S := by
      rw [hS_def]
      exact eNorm_le_gelfand_sup_of_mem_ker J.toLinearMap N ψ hw_norm hw_ker
    have hae_Jw : (J w : D → ℂ) =ᵐ[μ] fun x ↦ ∑ j : Fin d, c.ofLp j * (u j : D → ℂ) x := by
      filter_upwards [(M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 w).coeFn_toLp] with x hx
      change ((M.memLp_top_of_eResidualDiagNorm_zero_ne_top hK0 w).toLp (w : D → ℂ) : D → ℂ) x = _
      rw [hx]
      have hsum_rkhs : ∀ (s : Finset (Fin d)),
          ((∑ j ∈ s, c.ofLp j • u j : H) : D → ℂ) x = ∑ j ∈ s, c.ofLp j * (u j : D → ℂ) x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      exact hsum_rkhs Finset.univ
    rwa [← eLpNorm_congr_ae hae_Jw, ← Lp.eNorm_def]
  have hae_sq := ae_sum_norm_sq_le_of_linear_eLpNorm_top_le hStop hub
  -- Integrate `∑ j, ‖u j x‖^2 ≤ S.toReal^2` over `D`
  have hint_u : ∀ j : Fin d, Integrable (fun x ↦ ‖(u j : D → ℂ) x‖ ^ 2) μ ∧
      ∫ x, ‖(u j : D → ℂ) x‖ ^ 2 ∂μ = ‖M.toL2CLM (u j)‖ ^ 2 := by
    intro j
    have hmem := M.memLp_two (u j)
    have hint : Integrable (fun x ↦ ‖(u j : D → ℂ) x‖ ^ 2) μ := hmem.integrable_norm_rpow
      (by norm_num) (by norm_num) |>.congr (Eventually.of_forall fun x ↦ by simp)
    refine ⟨hint, ?_⟩
    have hae_eq : (fun x ↦ ‖(u j : D → ℂ) x‖ ^ 2) =ᵐ[μ]
        fun x ↦ ‖(M.toL2CLM (u j) : D → ℂ) x‖ ^ 2 := by
      filter_upwards [M.coeFn_toL2CLM (u j)] with x hx
      rw [hx]
    rw [integral_congr_ae hae_eq]
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := μ) (M.toL2CLM (u j)) (M.toL2CLM (u j))
    have hre := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at hre
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).symm.trans hre.symm
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hsum_L2_le : ∑ j : Fin d, ‖M.toL2CLM (u j)‖ ^ 2 ≤ μ.real Set.univ * S.toReal ^ 2 := by
    simp_rw [← (hint_u _).2]
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ (hint_u j).1)]
    calc
      ∫ x, (∑ j : Fin d, ‖(u j : D → ℂ) x‖ ^ 2) ∂μ
          ≤ ∫ _ : D, S.toReal ^ 2 ∂μ :=
        integral_mono_ae (integrable_finsetSum _ fun j _ ↦ (hint_u j).1)
          (integrable_const _) hae_sq
      _ = μ.real Set.univ * S.toReal ^ 2 := by simp [mul_comm]
  -- Expand each `u j ∈ E_sub` in the orthonormal family `e_vec`
  have hu_expand : ∀ j : Fin d, u j = ∑ i : Fin (m + d), ⟪e_vec i, u j⟫_ℂ • e_vec i := by
    intro j
    have hm_span := hu_memE j
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm_span
    obtain ⟨c, hc⟩ := hm_span
    have hc_sum : u j = ∑ i : Fin (m + d), c i • e_vec i :=
      hc.symm.trans (Finsupp.sum_fintype c (fun i a ↦ a • e_vec i) (fun _ ↦ zero_smul _ _))
    have hc_eq : ∀ i : Fin (m + d), c i = ⟪e_vec i, u j⟫_ℂ := by
      intro i
      rw [hc_sum, inner_sum]
      have hterm : ∀ i' : Fin (m + d), ⟪e_vec i, c i' • e_vec i'⟫_ℂ = if i =
        i' then c i' else 0 := by
        intro i'
        rw [inner_smul_right, orthonormal_iff_ite.mp he_orth i i']
        split_ifs <;> simp
      simp_rw [hterm]
      simp
    simpa [hc_eq] using hc_sum
  let p : Fin (m + d) → ℝ := fun i ↦ ∑ j : Fin d, ‖⟪e_vec i, u j⟫_ℂ‖ ^ 2
  have hp0 : ∀ i, 0 ≤ p i := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp1 : ∀ i, p i ≤ 1 := by
    intro i
    have hsymm : p i = ∑ j : Fin d, ‖⟪u j, e_vec i⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_inner_symm]
    rw [hsymm]
    have hbessel := hu_orth.sum_inner_products_le (s := Finset.univ) (e_vec i)
    have he1 : ‖e_vec i‖ = 1 := he_orth.1 i
    rwa [he1, one_pow] at hbessel
  have hpsum : ∑ i : Fin (m + d), p i = d := by
    dsimp only [p]
    rw [Finset.sum_comm]
    have hunit : ∀ j : Fin d, ∑ i : Fin (m + d), ‖⟪e_vec i, u j⟫_ℂ‖ ^ 2 = 1 := by
      intro j
      have hnorm1 : ‖u j‖ ^ 2 = 1 := by rw [hu_orth.1 j, one_pow]
      conv_lhs => rw [← orthonormal_norm_sum_smul_sq he_orth (fun i ↦ ⟪e_vec i, u j⟫_ℂ),
        ← hu_expand j]
      exact hnorm1
    simp [hunit]
  have hL2_u : ∀ j : Fin d,
      ‖M.toL2CLM (u j)‖ ^ 2 =
        ∑ i : Fin (m + d), M.singularVal i.1 ^ 2 * ‖⟪e_vec i, u j⟫_ℂ‖ ^ 2 := by
    intro j
    have hmap : M.toL2CLM (u j) =
        ∑ i : Fin (m + d),
          (⟪e_vec i, u j⟫_ℂ * (M.singularVal i.1 : ℂ)) •
            (M.memLp_basisFun i.1).toLp (M.basisFun i.1) := by
      conv_lhs => rw [hu_expand j, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, show e_vec i = M.hilbertBasis ⟨i.1, hall_pos i⟩ from rfl,
        M.toL2CLM_hilbertBasis, smul_smul]
    have horth_b : Orthonormal ℂ fun i : Fin (m + d) ↦
        (M.memLp_basisFun i.1).toLp (M.basisFun i.1) :=
      M.orthonormal_basisFun.comp (fun i : Fin (m + d) ↦ i.1) (fun _ _ h ↦ Fin.ext h)
    rw [hmap, orthonormal_norm_sum_smul_sq horth_b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.norm_real, Real.norm_of_nonneg (M.singularVal_nonneg i.1), mul_pow, mul_comm]
  have hweighted_eq : ∑ i : Fin (m + d), M.singularVal i.1 ^ 2 * p i =
      ∑ j : Fin d, ‖M.toL2CLM (u j)‖ ^ 2 := by
    simp_rw [p, Finset.mul_sum, hL2_u]
    exact Finset.sum_comm
  have hs_anti : Antitone (fun k : ℕ ↦ M.singularVal k ^ 2) := fun i j hij ↦
    pow_le_pow_left₀ (M.singularVal_nonneg j) (M.singularVal_antitone hij) 2
  exact (tail_sum_le_weighted_sum hs_anti hp0 hp1 hpsum).trans
    (hweighted_eq.trans_le hsum_L2_le)

end PaperLib.InnerProductSpace.MercerExpansion
