module

public import PaperLib.Analysis.Fourier.Ingham.EuclideanOdd
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.Analysis.Fourier.PaleyWienerConvex
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.Periodization
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Arbitrary-Dimensional Euclidean, Torus, and Circle Ingham--Levinson Uniqueness

This module extends the Ingham--Levinson quasi-analytic uniqueness theorem from one and odd
Euclidean dimensions (`PaperLib.Analysis.Fourier.Ingham.OneDim`,
`PaperLib.Analysis.Fourier.Ingham.EuclideanOdd`) to:

1. **All Euclidean spaces** `EuclideanSpace ℝ (Fin n)` (`n : ℕ`), handling `n = 0` by
   subsingletonity, `n = 1` by isometric identification with `ℝ`, odd `n = 2k + 1` (`k ≥ 1`) via
   `MeasureTheory.ingham_levinson_euclidean_odd`, and even `n = 2k` (`k ≥ 1`) by tensoring with the
   self-dual Gaussian `t ↦ exp (-π t²)` on `ℝ`.
2. **All unit tori** `UnitAddTorus (Fin n)` (`n : ℕ`), by translating the open vanishing locus to
   the origin, multiplying the `ℤⁿ`-periodic pullback on `EuclideanSpace ℝ (Fin n)` by the Gaussian
   `x ↦ exp (-π ‖x‖²)`, expanding its Euclidean Fourier transform via Jacobi's theta transformation
   (`Complex.tsum_exp_neg_quadratic`), and invoking `MeasureTheory.ingham_levinson_euclidean` with
   the scaled profile `t ↦ (1 / 2) * θ ((3 / 2) * t)`.
3. **Circles of arbitrary positive period** `AddCircle T` (`[Fact (0 < T)]`) and **radial torus
   profiles**, together with the sharp logarithmic profile `t ↦ 1 / log (e + |t|)` and smooth
   inverse-square Fourier-decay counterexample witnesses on `UnitAddTorus (Fin n)` (`n ≥ 1`) and
   `UnitAddCircle`.

## Main declarations

* `MeasureTheory.ingham_levinson_euclidean`,
  `MeasureTheory.ingham_levinson_euclidean_continuous`: `L¹` and continuous Ingham--Levinson
  uniqueness on `EuclideanSpace ℝ (Fin n)` for all `n : ℕ`.
* `MeasureTheory.ingham_levinson_unitAddTorus`,
  `MeasureTheory.ingham_levinson_unitAddTorus_continuous`: `L¹` and continuous Ingham--Levinson
  uniqueness on `UnitAddTorus (Fin n)` for all `n : ℕ`.
* `MeasureTheory.ingham_levinson_unitAddTorus_radial`,
  `MeasureTheory.ingham_levinson_unitAddTorus_radial_continuous`: radial profile bridge on
  `UnitAddTorus (Fin n)` for `Θ y = θ ‖y‖`.
* `MeasureTheory.ingham_levinson_unitAddTorus_inv_log`: specialization to the critical profile
  `t ↦ 1 / log (exp 1 + |t|)`.
* `MeasureTheory.ingham_levinson_addCircle`,
  `MeasureTheory.ingham_levinson_addCircle_continuous`: `L¹` and continuous Ingham--Levinson
  uniqueness on `AddCircle T` (`[Fact (0 < T)]`).
* `MeasureTheory.exists_ne_zero_unitAddTorus_vanishing_open_inv_sq_decay`,
  `MeasureTheory.exists_ne_zero_unitAddCircle_vanishing_open_inv_sq_decay`: smooth nonzero functions
  vanishing on nonempty open sets with `O((1 + ‖m‖)⁻²)` Fourier decay.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate ENNReal FourierTransform InnerProductSpace Real

namespace MeasureTheory

/-! ### Section 1: Arbitrary-Dimensional Euclidean Ingham--Levinson Uniqueness -/

section EuclideanAll

private lemma fourier_comp_lie {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (S : E ≃ₗᵢ[ℝ] F) (H : F → ℂ) (q : E) :
    𝓕 (H ∘ S) q = 𝓕 H (S q) := by
  rw [Real.fourier_eq, Real.fourier_eq,
    ← S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding
      (fun x : F ↦ 𝐞 (-inner ℝ x (S q)) • H x)]
  exact integral_congr_ae (.of_forall fun p ↦ by
    dsimp only [Function.comp_apply]; rw [S.inner_map_map])

private def euclideanFinOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun x := x.ofLp 0
  map_add' _ _ := WithLp.ofLp_injective 2 (funext fun _ ↦ rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 (funext fun _ ↦ rfl)
  left_inv _ := rfl
  right_inv x :=
    WithLp.ofLp_injective 2 (funext fun i ↦ congrArg x.ofLp (Subsingleton.elim 0 i))
  norm_map' t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]

private def euclideanSnocEquiv (m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc p.ofLp.1.ofLp p.ofLp.2)
  invFun y := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init y.ofLp), y.ofLp (Fin.last m))
  map_add' p q := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  map_smul' c p := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  left_inv p := by
    refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 ?_) ?_)
    · ext j; simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv y := WithLp.ofLp_injective 2 (Fin.snoc_init_self y.ofLp)
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_castSucc,
      ← real_inner_self_eq_norm_sq p, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hlast : (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) p.ofLp.1.ofLp p.ofLp.2) :
        EuclideanSpace ℝ (Fin (m + 1))).ofLp (Fin.last m) = p.ofLp.2 := by
      simp [Fin.snoc_last]
    have hcast : ∀ i : Fin m, (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) p.ofLp.1.ofLp p.ofLp.2) :
        EuclideanSpace ℝ (Fin (m + 1))).ofLp i.castSucc = p.ofLp.1.ofLp i := fun i ↦ by
      simp [Fin.snoc_castSucc]
    change (∑ i : Fin m, ‖(WithLp.toLp 2 (Fin.snoc p.ofLp.1.ofLp p.ofLp.2) :
        EuclideanSpace ℝ (Fin (m + 1))).ofLp i.castSucc‖ ^ 2) +
        ‖(WithLp.toLp 2 (Fin.snoc p.ofLp.1.ofLp p.ofLp.2) :
          EuclideanSpace ℝ (Fin (m + 1))).ofLp (Fin.last m)‖ ^ 2 =
      (∑ i : Fin m, ‖p.ofLp.1.ofLp i‖ ^ 2) + ‖p.ofLp.2‖ ^ 2
    rw [hlast]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcast i]

private lemma ingham_levinson_euclidean_one {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {R : ℝ} (hR : 0 < R) {H : EuclideanSpace ℝ (Fin 1) → ℂ} (hH : Integrable H volume)
    (hvan : ∀ᵐ x : EuclideanSpace ℝ (Fin 1) ∂volume, x ∈ Metric.ball 0 R → H x = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin 1),
      ‖𝓕 H ξ‖ ≤ C * Real.exp (-θ ‖ξ‖ * ‖ξ‖)) :
    H =ᵐ[volume] 0 := by
  let S := euclideanFinOneEquiv
  obtain ⟨C, hC⟩ := hdec
  have hh : Integrable (H ∘ S) volume :=
    (S.measurePreserving.integrable_comp_emb S.toHomeomorph.measurableEmbedding).mpr hH
  have hh_van : ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ioo (-R) R → (H ∘ S) s = 0 := by
    filter_upwards [S.measurePreserving.quasiMeasurePreserving.ae hvan] with s hs hmem
    refine hs ?_
    rw [Metric.mem_ball, dist_zero_right, S.norm_map, Real.norm_eq_abs, abs_lt]
    exact hmem
  have hh_dec : ∃ C' : ℝ, ∀ t : ℝ, ‖𝓕 (H ∘ S) t‖ ≤ C' * Real.exp (-θ |t| * |t|) :=
    ⟨C, fun t ↦ by
      rw [fourier_comp_lie S H t]
      simpa [S.norm_map, Real.norm_eq_abs] using hC (S t)⟩
  have hae := ingham_levinson_oneDim hθ hR hh hh_van hh_dec
  filter_upwards [S.symm.measurePreserving.quasiMeasurePreserving.ae hae] with x hx
  simpa [Function.comp_apply] using hx

private lemma ingham_levinson_euclidean_even {k : ℕ} (hk : 1 ≤ k) {θ : ℝ → ℝ}
    (hθ : IsInghamDecayProfile θ) {R : ℝ} (hR : 0 < R)
    {H : EuclideanSpace ℝ (Fin (2 * k)) → ℂ} (hH : Integrable H volume)
    (hvan : ∀ᵐ x : EuclideanSpace ℝ (Fin (2 * k)) ∂volume, x ∈ Metric.ball 0 R → H x = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin (2 * k)),
      ‖𝓕 H ξ‖ ≤ C * Real.exp (-θ ‖ξ‖ * ‖ξ‖)) :
    H =ᵐ[volume] 0 := by
  let E₀ := EuclideanSpace ℝ (Fin (2 * k))
  let E₁ := EuclideanSpace ℝ (Fin (2 * k + 1))
  let S := euclideanSnocEquiv (2 * k)
  let g₁ : ℝ → ℂ := fun t ↦ Complex.exp (-π * (t : ℂ) ^ 2)
  have hg₁_eq : ∀ t : ℝ, g₁ t = (Real.exp (-π * t ^ 2) : ℂ) := fun t ↦ by
    dsimp only [g₁]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hg₁_int : Integrable g₁ volume := by
    have heq : g₁ = fun t : ℝ ↦ (Real.exp (-π * t ^ 2) : ℂ) := funext hg₁_eq
    rw [heq]
    exact Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_sq Real.pi_pos)
  have hg₁_fourier : 𝓕 g₁ = g₁ := by
    simpa [g₁] using fourier_gaussian_pi (b := 1) (by simp)
  let F₀ : WithLp 2 (E₀ × ℝ) → ℂ := fourierTensorProd H g₁
  have hF₀_int : Integrable F₀ volume := by
    have hprod : Integrable (fun p : E₀ × ℝ ↦ H p.1 * g₁ p.2) (volume.prod volume) :=
      hH.mul_prod hg₁_int
    exact ((WithLp.volume_preserving_toLp E₀ ℝ).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (E₀ × ℝ)).measurableEmbedding).mp
      (hprod.congr (.of_forall fun p ↦ (fourierTensorProd_toLp H g₁ p.1 p.2).symm))
  let F : E₁ → ℂ := F₀ ∘ S.symm
  have hF_int : Integrable F volume :=
    (S.symm.measurePreserving.integrable_comp_emb S.symm.toHomeomorph.measurableEmbedding).mpr
      hF₀_int
  have hF₀_van : ∀ᵐ p : WithLp 2 (E₀ × ℝ) ∂volume, p ∈ Metric.ball 0 R → F₀ p = 0 := by
    have hae_prod : ∀ᵐ q : E₀ × ℝ ∂volume.prod volume, q.1 ∈ Metric.ball 0 R → H q.1 = 0 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hvan
    filter_upwards [(WithLp.volume_preserving_ofLp E₀ ℝ).quasiMeasurePreserving.ae hae_prod]
      with p hp hmem
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hp1 : p.ofLp.1 ∈ Metric.ball (0 : E₀) R := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖p.ofLp.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq p.ofLp.1, ← real_inner_self_eq_norm_sq p,
          WithLp.prod_inner_apply, real_inner_self_eq_norm_sq p.ofLp.2]
        linarith [sq_nonneg ‖p.ofLp.2‖]
      exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt hmem
    change fourierTensorProd H g₁ p = 0
    rw [fourierTensorProd_apply, hp hp1, zero_mul]
  have hF_van : ∀ᵐ y : E₁ ∂volume, y ∈ Metric.ball 0 R → F y = 0 := by
    filter_upwards [S.symm.measurePreserving.quasiMeasurePreserving.ae hF₀_van] with y hy hmem
    refine hy ?_
    rwa [Metric.mem_ball, dist_zero_right, S.symm.norm_map, ← dist_zero_right, ← Metric.mem_ball]
  have hF₀_fourier : ∀ ξ₁ : E₀, ∀ τ : ℝ,
      𝓕 F₀ (WithLp.toLp 2 (ξ₁, τ)) = 𝓕 H ξ₁ * g₁ τ := fun ξ₁ τ ↦ by
    rw [fourier_eq_fourier_partialFourierLeft hF₀_int ξ₁ τ]
    have hpart : partialFourierLeft F₀ ξ₁ = fun t : ℝ ↦ 𝓕 H ξ₁ * g₁ t := by
      ext t
      rw [partialFourierLeft_def]
      dsimp only [F₀]
      rw [Real.fourier_eq, Real.fourier_eq]
      have hsub : (fun v : E₀ ↦ 𝐞 (-inner ℝ v ξ₁) • (H v * g₁ t)) =
          fun v : E₀ ↦ (𝐞 (-inner ℝ v ξ₁) • H v) * g₁ t := by
        ext v; simp [Circle.smul_def, mul_assoc]
      simp_rw [fourierTensorProd_toLp, hsub, integral_mul_const]
      rfl
    rw [hpart, Real.fourier_eq]
    have hpull : (fun t : ℝ ↦ 𝐞 (-inner ℝ t τ) • (𝓕 H ξ₁ * g₁ t)) =
        fun t : ℝ ↦ 𝓕 H ξ₁ * (𝐞 (-inner ℝ t τ) • g₁ t) := by
      ext t; simp [Circle.smul_def, mul_left_comm]
    rw [hpull, integral_const_mul, ← Real.fourier_eq, hg₁_fourier]
  obtain ⟨C, hC⟩ := hdec
  let C₀ : ℝ := max C 0
  let C₁ : ℝ := C₀ * Real.exp (θ 0)
  let C₂ : ℝ := Real.exp (θ 0 ^ 2 / (4 * π))
  have hθ0_nn : 0 ≤ θ 0 := hθ.nonneg 0 le_rfl
  have hF_dec : ∃ C' : ℝ, ∀ ξ : E₁, ‖𝓕 F ξ‖ ≤ C' * Real.exp (-θ ‖ξ‖ * ‖ξ‖) := by
    refine ⟨C₁ * C₂, fun ξ ↦ ?_⟩
    let q := S.symm ξ
    let ξ₁ : E₀ := q.ofLp.1
    let τ : ℝ := q.ofLp.2
    have hq_eq : q = WithLp.toLp 2 (ξ₁, τ) := rfl
    have hnorm_q : ‖q‖ = ‖ξ‖ := S.symm.norm_map ξ
    have hnorm_sq : ‖ξ‖ ^ 2 = ‖ξ₁‖ ^ 2 + |τ| ^ 2 := by
      rw [← hnorm_q, ← real_inner_self_eq_norm_sq q, WithLp.prod_inner_apply,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sq_abs]
      simp [ξ₁, τ]
    have hξ₁_le : ‖ξ₁‖ ≤ ‖ξ‖ :=
      le_of_sq_le_sq (by linarith [sq_nonneg |τ|]) (norm_nonneg _)
    have hξ_le_sum : ‖ξ‖ ≤ ‖ξ₁‖ + |τ| :=
      le_of_sq_le_sq (by nlinarith [norm_nonneg ξ₁, abs_nonneg τ]) (by positivity)
    have hθξ_nn : 0 ≤ θ ‖ξ‖ := hθ.nonneg ‖ξ‖ (norm_nonneg _)
    have hθξ_le : θ ‖ξ‖ ≤ θ 0 :=
      hθ.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _)
    have hFH_bd : ‖𝓕 H ξ₁‖ ≤ C₁ * Real.exp (-θ ‖ξ‖ * ‖ξ₁‖) := by
      have hbase : ‖𝓕 H ξ₁‖ ≤ C₀ * Real.exp (-θ ‖ξ₁‖ * ‖ξ₁‖) :=
        (hC ξ₁).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
      by_cases h1 : ‖ξ₁‖ ≤ 1
      · have hexp_le1 : Real.exp (-θ ‖ξ₁‖ * ‖ξ₁‖) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            nlinarith [hθ.nonneg ‖ξ₁‖ (norm_nonneg _), norm_nonneg ξ₁])
        have hexp_ge : 1 ≤ Real.exp (θ 0) * Real.exp (-θ ‖ξ‖ * ‖ξ₁‖) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [norm_nonneg ξ₁])
        calc ‖𝓕 H ξ₁‖ ≤ C₀ * 1 :=
              hbase.trans (mul_le_mul_of_nonneg_left hexp_le1 (le_max_right C 0))
          _ ≤ C₀ * (Real.exp (θ 0) * Real.exp (-θ ‖ξ‖ * ‖ξ₁‖)) :=
              mul_le_mul_of_nonneg_left hexp_ge (le_max_right C 0)
          _ = C₁ * Real.exp (-θ ‖ξ‖ * ‖ξ₁‖) := (mul_assoc _ _ _).symm
      · push Not at h1
        have hanti : θ ‖ξ‖ ≤ θ ‖ξ₁‖ :=
          hθ.antitoneOn (Set.mem_Ici.mpr (norm_nonneg _)) (Set.mem_Ici.mpr (norm_nonneg _)) hξ₁_le
        have hexp_mono : Real.exp (-θ ‖ξ₁‖ * ‖ξ₁‖) ≤ Real.exp (-θ ‖ξ‖ * ‖ξ₁‖) :=
          Real.exp_le_exp.mpr (by nlinarith [norm_nonneg ξ₁])
        have h1_le_exp : 1 ≤ Real.exp (θ 0) := Real.one_le_exp hθ0_nn
        calc ‖𝓕 H ξ₁‖ ≤ C₀ * Real.exp (-θ ‖ξ‖ * ‖ξ₁‖) :=
              hbase.trans (mul_le_mul_of_nonneg_left hexp_mono (le_max_right C 0))
          _ ≤ C₁ * Real.exp (-θ ‖ξ‖ * ‖ξ₁‖) := by
              dsimp only [C₁]
              exact mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (le_max_right C 0) h1_le_exp) (Real.exp_pos _).le
    have hg₁_bd : ‖g₁ τ‖ ≤ C₂ * Real.exp (-θ ‖ξ‖ * |τ|) := by
      rw [hg₁_eq τ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [C₂]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hpi_pos : 0 < 4 * π := by positivity
      have hquad : -π * τ ^ 2 ≤ θ 0 ^ 2 / (4 * π) - θ 0 * |τ| := by
        rw [le_sub_iff_add_le, le_div_iff₀ hpi_pos]
        have hsq_tau : τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
        rw [hsq_tau]
        nlinarith [sq_nonneg (2 * π * |τ| - θ 0)]
      nlinarith [abs_nonneg τ]
    have hFF : 𝓕 F ξ = 𝓕 H ξ₁ * g₁ τ := by
      have hFF0 : 𝓕 F ξ = 𝓕 F₀ q := by
        simpa [F, q] using fourier_comp_lie S.symm F₀ ξ
      rw [hFF0, hq_eq, hF₀_fourier]
    rw [hFF, norm_mul]
    calc ‖𝓕 H ξ₁‖ * ‖g₁ τ‖
        ≤ (C₁ * Real.exp (-θ ‖ξ‖ * ‖ξ₁‖)) * (C₂ * Real.exp (-θ ‖ξ‖ * |τ|)) :=
          mul_le_mul hFH_bd hg₁_bd (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * Real.exp (-θ ‖ξ‖ * (‖ξ₁‖ + |τ|)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
      _ ≤ (C₁ * C₂) * Real.exp (-θ ‖ξ‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith))
            (mul_nonneg (mul_nonneg (le_max_right C 0) (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hF_ae := ingham_levinson_euclidean_odd hk hθ hR hF_int hF_van hF_dec
  have hF₀_ae : F₀ =ᵐ[volume] 0 := by
    filter_upwards [S.measurePreserving.quasiMeasurePreserving.ae hF_ae] with p hp
    change F (S p) = 0 at hp
    simpa [F] using hp
  have hprod_ae' : ∀ᵐ q : E₀ × ℝ ∂volume.prod volume, H q.1 * g₁ q.2 = 0 := by
    filter_upwards [(WithLp.volume_preserving_toLp E₀ ℝ).quasiMeasurePreserving.ae hF₀_ae]
      with q hq
    change F₀ (WithLp.toLp 2 q) = 0 at hq
    change fourierTensorProd H g₁ (WithLp.toLp 2 (q.1, q.2)) = 0 at hq
    rwa [fourierTensorProd_toLp] at hq
  have hprod_ae : ∀ᵐ x : E₀ ∂volume, ∀ᵐ t : ℝ ∂volume, H x * g₁ t = 0 :=
    Measure.ae_ae_of_ae_prod hprod_ae'
  filter_upwards [hprod_ae] with x hx
  have h_ex : ∃ t : ℝ, H x * g₁ t = 0 := by
    by_contra hne
    push Not at hne
    have h0 : ∀ᵐ t : ℝ ∂volume, H x * g₁ t ≠ 0 := .of_forall hne
    have hfalse : ∀ᵐ t : ℝ ∂volume, False := (hx.and h0).mono fun t ⟨h1, h2⟩ ↦ h2 h1
    have hvol : (volume : Measure ℝ) Set.univ = 0 := by
      simpa using ae_iff.mp hfalse
    have htop : (volume : Measure ℝ) Set.univ = ⊤ := Real.volume_univ
    rw [htop] at hvol
    exact ENNReal.top_ne_zero hvol
  rcases h_ex with ⟨t, ht⟩
  exact (mul_eq_zero.mp ht).resolve_right (Complex.exp_ne_zero _)

/-- **Arbitrary-dimensional Euclidean Ingham--Levinson uniqueness theorem (`L¹` version).**
For any dimension `n : ℕ`, if `H ∈ L¹(ℝⁿ; ℂ)` vanishes almost everywhere on a nonempty open ball
`Metric.ball 0 R` (`R > 0`) and its Fourier transform satisfies
`‖𝓕 H ξ‖ ≤ C * Real.exp (-θ ‖ξ‖ * ‖ξ‖)` for an Ingham decay profile `θ`, then `H = 0` almost
everywhere on `ℝⁿ`. -/
theorem ingham_levinson_euclidean {n : ℕ} {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {R : ℝ} (hR : 0 < R) {H : EuclideanSpace ℝ (Fin n) → ℂ} (hH : Integrable H volume)
    (hvan : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ∈ Metric.ball 0 R → H x = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖𝓕 H ξ‖ ≤ C * Real.exp (-θ ‖ξ‖ * ‖ξ‖)) :
    H =ᵐ[volume] 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · filter_upwards [hvan] with x hx
    exact hx (by rw [Subsingleton.elim x 0]; exact Metric.mem_ball_self hR)
  · rcases eq_or_ne n 1 with rfl | hn1
    · exact ingham_levinson_euclidean_one hθ hR hH hvan hdec
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 1 ≤ m := by omega
        exact ingham_levinson_euclidean_even hm hθ hR hH hvan hdec
      · have hm : 1 ≤ m := by omega
        exact ingham_levinson_euclidean_odd hm hθ hR hH hvan hdec

/-- **Arbitrary-dimensional Euclidean Ingham--Levinson uniqueness theorem (continuous version).** -/
theorem ingham_levinson_euclidean_continuous {n : ℕ} {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {R : ℝ} (hR : 0 < R) {H : EuclideanSpace ℝ (Fin n) → ℂ}
    (hH : Integrable H volume) (hc : Continuous H)
    (hvan : ∀ x ∈ Metric.ball 0 R, H x = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖𝓕 H ξ‖ ≤ C * Real.exp (-θ ‖ξ‖ * ‖ξ‖)) :
    ∀ x : EuclideanSpace ℝ (Fin n), H x = 0 :=
  congrFun ((Continuous.ae_eq_iff_eq volume hc continuous_zero).mp
    (ingham_levinson_euclidean hθ hR hH (.of_forall hvan) hdec))

end EuclideanAll

/-! ### Section 2: Multivariate Unit Torus Ingham--Levinson Uniqueness -/

section UnitTorus

private abbrev torusQuot (n : ℕ) (y : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i ↦ (y i : UnitAddCircle)

private lemma continuous_torusQuot (n : ℕ) : Continuous (torusQuot n) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i)

private def unitCube (n : ℕ) (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {y | ∀ i : Fin n, y i ∈ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1)}

private lemma measurableSet_unitCube (n : ℕ) (k : Fin n → ℤ) :
    MeasurableSet (unitCube n k) := by
  have heq : unitCube n k = Set.pi Set.univ fun i : Fin n ↦ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1) := by
    ext y; simp [unitCube]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

private lemma pairwise_disjoint_unitCube (n : ℕ) :
    Pairwise (fun k₁ k₂ ↦ Disjoint (unitCube n k₁) (unitCube n k₂)) := fun k₁ k₂ hne ↦ by
  dsimp only
  rw [Set.disjoint_left]
  intro y hy1 hy2
  apply hne
  ext i
  have h1 := hy1 i
  have h2 := hy2 i
  rw [Set.mem_Ioc] at h1 h2
  have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := h1.1.trans_le h2.2
  have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := h2.1.trans_le h1.2
  have hz1 : k₁ i < k₂ i + 1 := by exact_mod_cast hlt1
  have hz2 : k₂ i < k₁ i + 1 := by exact_mod_cast hlt2
  omega

private lemma iUnion_unitCube (n : ℕ) :
    (⋃ k : Fin n → ℤ, unitCube n k) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨fun i ↦ Int.ceil (y i) - 1, fun i ↦ ?_⟩
  rw [Set.mem_Ioc, Int.cast_sub, Int.cast_one, sub_add_cancel]
  exact ⟨sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (y i)), Int.le_ceil (y i)⟩

private lemma lintegral_unitCube_torusQuot {n : ℕ} (φ : UnitAddTorus (Fin n) → ℝ≥0∞)
    (k : Fin n → ℤ) :
    ∫⁻ y in unitCube n k, φ (torusQuot n y) ∂volume =
      ∫⁻ z : UnitAddTorus (Fin n), φ z ∂volume := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (UnitAddTorus.lintegral_preimage φ (fun i ↦ (k i : ℝ))).symm

private lemma integral_unitCube_zero_torusQuot {n : ℕ} (φ : UnitAddTorus (Fin n) → ℂ) :
    ∫ y in unitCube n 0, φ (torusQuot n y) ∂volume =
      ∫ z : UnitAddTorus (Fin n), φ z ∂volume := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have h := (UnitAddTorus.integral_preimage φ (fun _ : Fin n ↦ (0 : ℝ))).symm
  have hset : {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)} = unitCube n 0 := by
    ext x; simp [unitCube]
  rwa [hset] at h

private lemma ae_torusQuot_of_ae {n : ℕ} {P : UnitAddTorus (Fin n) → Prop}
    (hP : ∀ᵐ z : UnitAddTorus (Fin n) ∂volume, P z) :
    ∀ᵐ y : Fin n → ℝ ∂volume, P (torusQuot n y) := by
  rw [ae_iff] at hP ⊢
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hP
  have hpre_sub : {y : Fin n → ℝ | ¬ P (torusQuot n y)} ⊆ torusQuot n ⁻¹' N := fun y hy ↦ hN_sub hy
  refine measure_mono_null hpre_sub ?_
  have hcov : torusQuot n ⁻¹' N = ⋃ k : Fin n → ℤ, unitCube n k ∩ torusQuot n ⁻¹' N := by
    rw [← Set.iUnion_inter, iUnion_unitCube, Set.univ_inter]
  rw [hcov]
  refine measure_iUnion_null fun k ↦ ?_
  have hpre_meas : MeasurableSet (torusQuot n ⁻¹' N) :=
    hN_meas.preimage (continuous_torusQuot n).measurable
  have hlin := lintegral_unitCube_torusQuot (N.indicator 1) k
  have h1 : ∫⁻ z : UnitAddTorus (Fin n), N.indicator 1 z ∂volume = volume N :=
    lintegral_indicator_one hN_meas
  rw [h1, hN_zero] at hlin
  have hind :
      (fun y : Fin n → ℝ ↦ N.indicator (1 : UnitAddTorus (Fin n) → ℝ≥0∞) (torusQuot n y)) =
        (torusQuot n ⁻¹' N).indicator 1 := rfl
  rw [hind, lintegral_indicator_one hpre_meas, Measure.restrict_apply hpre_meas,
    Set.inter_comm] at hlin
  exact hlin

private lemma summable_exp_quad_majorant {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun m : ℤ ↦ Real.exp (c - a * (m : ℝ) ^ 2)) := by
  have heq : (fun m : ℤ ↦ Real.exp (c - a * (m : ℝ) ^ 2)) =
      fun m : ℤ ↦ Real.exp c * Real.exp (-a * (m : ℝ) ^ 2) := by
    ext m; rw [← Real.exp_add]; ring_nf
  rw [heq]
  refine Summable.mul_left (Real.exp c) ?_
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun k : ℕ ↦ Real.exp (-a * (k : ℝ) ^ 2)) := by
    have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-a)) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
      nlinarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hk1 two_ne_zero) ha.le]
  refine ⟨by simpa using hnat, ?_⟩
  simpa using hnat

private lemma tsum_cexp_shifted_gaussian_1d (u τ : ℝ) :
    (∑' k : ℤ, Complex.exp (-π * ((u : ℂ) + k) ^ 2 - 2 * π * I * ((u : ℂ) + k) * τ)) =
      ∑' m : ℤ, Complex.exp (-π * ((τ : ℂ) - m) ^ 2 - 2 * π * I * m * u) := by
  let b : ℂ := -((u : ℂ) + I * τ)
  let pref : ℂ := Complex.exp (-π * (u : ℂ) ^ 2 - 2 * π * I * u * τ)
  have hlhs : (fun k : ℤ ↦
      Complex.exp (-π * ((u : ℂ) + k) ^ 2 - 2 * π * I * ((u : ℂ) + k) * τ)) =
      fun k : ℤ ↦ pref * Complex.exp (-π * (1 : ℂ) * (k : ℂ) ^ 2 + 2 * π * b * k) := by
    ext k
    dsimp only [pref, b]
    rw [← Complex.exp_add]
    congr 1; ring
  rw [hlhs, tsum_mul_left, Complex.tsum_exp_neg_quadratic (a := 1) (by simp) b]
  have h1 : (1 : ℂ) / (1 : ℂ) ^ (1 / 2 : ℂ) = 1 := by simp
  rw [h1, one_mul, ← tsum_mul_left]
  have hrhs : (fun n : ℤ ↦ pref * Complex.exp (-(π : ℂ) / 1 * ((n : ℂ) + I * b) ^ 2)) =
      fun n : ℤ ↦ Complex.exp (-π * ((τ : ℂ) - (-n : ℤ)) ^ 2 - 2 * π * I * (-n : ℤ) * u) := by
    ext n
    dsimp only [pref, b]
    rw [← Complex.exp_add, Int.cast_neg]
    congr 1
    calc -π * (u : ℂ) ^ 2 - 2 * π * I * (u : ℂ) * τ +
          -(π : ℂ) / 1 * ((n : ℂ) + I * -((u : ℂ) + I * τ)) ^ 2
        = -π * (u : ℂ) ^ 2 - 2 * π * I * (u : ℂ) * τ -
            π * ((n : ℂ) - I * (u : ℂ) - I ^ 2 * τ) ^ 2 := by ring
      _ = -π * (u : ℂ) ^ 2 - 2 * π * I * (u : ℂ) * τ -
            π * ((n : ℂ) - I * (u : ℂ) + τ) ^ 2 := by rw [I_sq]; ring_nf
      _ = -π * ((τ : ℂ) - -(n : ℂ)) ^ 2 - 2 * π * I * -(n : ℂ) * (u : ℂ) := by
          ring_nf; rw [I_sq]; ring
  rw [hrhs]
  exact Equiv.tsum_eq (Equiv.neg ℤ)
    (fun m : ℤ ↦ Complex.exp (-π * ((τ : ℂ) - m) ^ 2 - 2 * π * I * m * u))

private lemma summable_norm_cexp_shifted_gaussian_1d (u τ : ℝ) :
    Summable (fun k : ℤ ↦
      ‖Complex.exp (-π * ((u : ℂ) + k) ^ 2 - 2 * π * I * ((u : ℂ) + k) * τ)‖) := by
  have hbd : ∀ k : ℤ,
      ‖Complex.exp (-π * ((u : ℂ) + k) ^ 2 - 2 * π * I * ((u : ℂ) + k) * τ)‖ ≤
        Real.exp ((π * u ^ 2 + π) - (π / 2) * (k : ℝ) ^ 2) := fun k ↦ by
    rw [Complex.norm_exp]
    have hre : (-π * ((u : ℂ) + k) ^ 2 - 2 * π * I * ((u : ℂ) + k) * τ).re =
        -π * (u + k) ^ 2 := by
      have hexp : -π * ((u : ℂ) + k) ^ 2 - 2 * π * I * ((u : ℂ) + k) * τ =
          ((-π * (u + k) ^ 2 : ℝ) : ℂ) + ((-2 * π * (u + k) * τ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg ((k : ℝ) + 2 * u), Real.pi_pos]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
    (summable_exp_quad_majorant (half_pos Real.pi_pos) (π * u ^ 2 + π))

private lemma summable_norm_cexp_dual_gaussian_1d (u τ : ℝ) :
    Summable (fun m : ℤ ↦
      ‖Complex.exp (-π * ((τ : ℂ) - m) ^ 2 - 2 * π * I * m * u)‖) := by
  have heq : (fun m : ℤ ↦ ‖Complex.exp (-π * ((τ : ℂ) - m) ^ 2 - 2 * π * I * m * u)‖) =
      fun m : ℤ ↦ ‖Complex.exp (-π * ((-τ : ℝ) + (m : ℂ)) ^ 2 -
        2 * π * I * ((-τ : ℝ) + (m : ℂ)) * 0)‖ := by
    ext m
    rw [Complex.norm_exp, Complex.norm_exp]
    congr 1
    have h1 : -π * ((τ : ℂ) - m) ^ 2 - 2 * π * I * m * u =
        ((-π * (τ - m) ^ 2 : ℝ) : ℂ) + ((-2 * π * m * u : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : -π * (((-τ : ℝ) : ℂ) + m) ^ 2 - 2 * π * I * (((-τ : ℝ) : ℂ) + m) * 0 =
        ((-π * (-τ + m) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, Complex.ofReal_re]
    ring
  rw [heq]
  exact summable_norm_cexp_shifted_gaussian_1d (-τ) 0

private lemma tsum_exp_half_pi_shifted_le (τ : ℝ) :
    (∑' m : ℤ, Real.exp (-(π / 2) * (τ - m) ^ 2)) ≤
      ∑' j : ℤ, Real.exp (π / 2 - (π / 4) * (j : ℝ) ^ 2) := by
  let k₀ : ℤ := Int.floor τ
  let r : ℝ := τ - k₀
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le τ)
  have hr1 : r ≤ 1 := by linarith [Int.lt_floor_add_one τ]
  have hshift := (Equiv.addRight k₀).tsum_eq (fun m : ℤ ↦ Real.exp (-(π / 2) * (τ - m) ^ 2))
  rw [← hshift]
  have hsum_dom := summable_exp_quad_majorant (by positivity : 0 < π / 4) (π / 2)
  have hle : ∀ j : ℤ,
      Real.exp (-(π / 2) * (τ - ((j + k₀ : ℤ) : ℝ)) ^ 2) ≤
        Real.exp (π / 2 - (π / 4) * (j : ℝ) ^ 2) := fun j ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hsub : τ - ((j + k₀ : ℤ) : ℝ) = r - j := by push_cast [r]; ring
    rw [hsub]
    have hsq : (j : ℝ) ^ 2 / 2 - 1 ≤ (r - j) ^ 2 := by
      nlinarith [sq_nonneg ((j : ℝ) - 2 * r)]
    nlinarith [Real.pi_pos]
  have hsum_lhs : Summable (fun j : ℤ ↦
      Real.exp (-(π / 2) * (τ - ((j + k₀ : ℤ) : ℝ)) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hle hsum_dom
  exact hsum_lhs.tsum_le_tsum hle hsum_dom

private lemma norm_sub_mE_sq {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (m : Fin n → ℤ) :
    ‖ξ - WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖ ^ 2 =
      ∑ i : Fin n, (ξ.ofLp i - (m i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

/-- **Multivariate unit torus Ingham--Levinson uniqueness theorem (`L¹` version).**
For any `n : ℕ`, if `f ∈ L¹(UnitAddTorus (Fin n); ℂ)` vanishes almost everywhere on a nonempty
open set `U ⊆ UnitAddTorus (Fin n)` and its Fourier coefficients satisfy
`‖UnitAddTorus.mFourierCoeff f m‖ ≤ C * Real.exp (-θ ‖m‖₂ * ‖m‖₂)` for an Ingham decay profile `θ`,
then `f = 0` almost everywhere on `UnitAddTorus (Fin n)`. -/
theorem ingham_levinson_unitAddTorus {n : ℕ} {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {U : Set (UnitAddTorus (Fin n))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    (hvan : ∀ᵐ z : UnitAddTorus (Fin n) ∂volume, z ∈ U → f z = 0)
    (hdec : ∃ C : ℝ, ∀ m : Fin n → ℤ,
      ‖UnitAddTorus.mFourierCoeff f m‖ ≤
        C * Real.exp (-θ ‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖ *
          ‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖)) :
    f =ᵐ[volume] 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain ⟨z₀, hz₀⟩ := hU_ne
    filter_upwards [hvan] with z hz
    exact hz (Subsingleton.elim z z₀ ▸ hz₀)
  obtain ⟨z₀, hz₀⟩ := hU_ne
  let f₀ : UnitAddTorus (Fin n) → ℂ := fun z ↦ f (z + z₀)
  let U₀ : Set (UnitAddTorus (Fin n)) := (· + z₀) ⁻¹' U
  have hU₀_open : IsOpen U₀ := hU_open.preimage (continuous_id.add continuous_const)
  have h0U₀ : (0 : UnitAddTorus (Fin n)) ∈ U₀ := by simp [U₀, hz₀]
  have hf₀_int : Integrable f₀ volume := hf.comp_add_right z₀
  have hf₀_van : ∀ᵐ z : UnitAddTorus (Fin n) ∂volume, z ∈ U₀ → f₀ z = 0 :=
    (measurePreserving_add_right volume z₀).quasiMeasurePreserving.ae hvan
  obtain ⟨C, hC⟩ := hdec
  have hf₀_dec : ∀ m : Fin n → ℤ,
      ‖UnitAddTorus.mFourierCoeff f₀ m‖ ≤
        C * Real.exp (-θ ‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖ *
          ‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖) := fun m ↦ by
    rw [UnitAddTorus.mFourierCoeff_comp_add, norm_smul]
    have hnorm1 : ‖UnitAddTorus.mFourier m z₀‖ = 1 := by
      simp [UnitAddTorus.mFourier, norm_prod]
    rw [hnorm1, one_mul]
    exact hC m
  let E := EuclideanSpace ℝ (Fin n)
  let q_E : E → UnitAddTorus (Fin n) := fun x ↦ torusQuot n x.ofLp
  have hqE_cont : Continuous q_E := (continuous_torusQuot n).comp (PiLp.continuous_ofLp 2 _)
  have hqE_zero : q_E 0 = 0 := by ext i; simp [q_E, torusQuot]
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (hU₀_open.preimage hqE_cont) 0
    (by simp [hqE_zero, h0U₀])
  let H : E → ℂ := fun x ↦ f₀ (q_E x) * Complex.exp (-π * (‖x‖ : ℂ) ^ 2)
  let H_pi : (Fin n → ℝ) → ℂ := fun y ↦
    f₀ (torusQuot n y) * Complex.exp (-π * ∑ i : Fin n, (y i : ℂ) ^ 2)
  have hH_comp : H ∘ WithLp.toLp 2 = H_pi := by
    ext y
    dsimp only [Function.comp_apply, H, H_pi, q_E]
    congr 2
    have hsq : ‖(WithLp.toLp 2 y : E)‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    have hsqC : ((‖(WithLp.toLp 2 y : E)‖ : ℂ) ^ 2) = ∑ i : Fin n, (y i : ℂ) ^ 2 := by
      exact_mod_cast hsq
    rw [hsqC]
  -- Cube majorant B(k) = ∏ i, exp(π - (π/2) * (k i)^2)
  let B1 : ℤ → ℝ := fun m ↦ Real.exp (π - (π / 2) * (m : ℝ) ^ 2)
  let B : (Fin n → ℤ) → ℝ := fun k ↦ ∏ i : Fin n, B1 (k i)
  have hB1_sum : Summable (fun m : ℤ ↦ ‖B1 m‖) := by
    simpa [B1, abs_of_pos (Real.exp_pos _)] using
      summable_exp_quad_majorant (half_pos Real.pi_pos) π
  have hB_sum : Summable B := by
    refine (TauCeti.summable_norm_prod_of_summable_norm (f := fun _ : Fin n ↦ B1)
      (fun _ ↦ hB1_sum)).congr fun k ↦ ?_
    simp [B, B1, norm_prod, abs_of_pos (Real.exp_pos _)]
  have hcube_gauss_le : ∀ (u : Fin n → ℝ), u ∈ unitCube n 0 → ∀ (k : Fin n → ℤ),
      Real.exp (-π * ∑ i : Fin n, (u i + (k i : ℝ)) ^ 2) ≤ B k := fun u hu k ↦ by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
    have hui : (0 : ℝ) < u i ∧ u i ≤ 1 := by simpa [unitCube] using hu i
    refine Real.exp_le_exp.mpr ?_
    have hsq : (k i : ℝ) ^ 2 / 2 - 1 ≤ (u i + (k i : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((k i : ℝ) + 2 * u i), hui.1, hui.2]
    nlinarith [Real.pi_pos, hsq]
  -- Measurability and integrability of H_pi and H
  have hf₀_pull_meas : AEStronglyMeasurable (fun y : Fin n → ℝ ↦ f₀ (torusQuot n y)) volume := by
    have hsm : StronglyMeasurable
        (fun y : Fin n → ℝ ↦ hf₀_int.aestronglyMeasurable.mk f₀ (torusQuot n y)) :=
      hf₀_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (continuous_torusQuot n).measurable
    have hae_rev :
        (fun y : Fin n → ℝ ↦ hf₀_int.aestronglyMeasurable.mk f₀ (torusQuot n y)) =ᵐ[volume]
          fun y : Fin n → ℝ ↦ f₀ (torusQuot n y) := by
      filter_upwards [ae_torusQuot_of_ae hf₀_int.aestronglyMeasurable.ae_eq_mk] with y hy
      exact hy.symm
    exact hsm.aestronglyMeasurable.congr hae_rev
  have hH_pi_meas : AEStronglyMeasurable H_pi volume :=
    hf₀_pull_meas.mul (by fun_prop : Continuous fun y : Fin n → ℝ ↦
      Complex.exp (-π * ∑ i : Fin n, (y i : ℂ) ^ 2)).aestronglyMeasurable
  have hH_pi_norm : ∀ y : Fin n → ℝ,
      ‖H_pi y‖ = ‖f₀ (torusQuot n y)‖ * Real.exp (-π * ∑ i : Fin n, (y i) ^ 2) := fun y ↦ by
    dsimp only [H_pi]
    rw [norm_mul, Complex.norm_exp]
    congr 2
    have hre : (-π * ∑ i : Fin n, (y i : ℂ) ^ 2) =
        ((-π * ∑ i : Fin n, (y i) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.ofReal_re]
  have hshift_cube : ∀ k : Fin n → ℤ,
      (fun u : Fin n → ℝ ↦ u + fun i ↦ (k i : ℝ)) ⁻¹' unitCube n k = unitCube n 0 := fun k ↦ by
    ext u
    simp only [Set.mem_preimage, unitCube, Set.mem_ofPred_eq, Pi.add_apply, Set.mem_Ioc,
      Pi.zero_apply, Int.cast_zero, zero_add]
    exact forall_congr' fun i ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hper_quot : ∀ (u : Fin n → ℝ) (k : Fin n → ℤ),
      torusQuot n (u + fun i ↦ (k i : ℝ)) = torusQuot n u := fun u k ↦
    TauCeti.UnitAddTorus.periodic_comp_coe id k u
  have hH_pi_int : Integrable H_pi volume := by
    refine ⟨hH_pi_meas, ?_⟩
    rw [HasFiniteIntegral,
      show ∫⁻ y : Fin n → ℝ, ‖H_pi y‖ₑ ∂volume =
          ∑' k : Fin n → ℤ, ∫⁻ y in unitCube n k, ‖H_pi y‖ₑ ∂volume by
        rw [← lintegral_iUnion (measurableSet_unitCube n) (pairwise_disjoint_unitCube n),
          iUnion_unitCube, Measure.restrict_univ]]
    have hterm_le : ∀ k : Fin n → ℤ,
        ∫⁻ y in unitCube n k, ‖H_pi y‖ₑ ∂volume ≤
          ENNReal.ofReal (B k) * ∫⁻ z : UnitAddTorus (Fin n), ‖f₀ z‖ₑ ∂volume := fun k ↦ by
      let sh : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.addRight (fun i ↦ (k i : ℝ))
      have hmp := measurePreserving_add_right volume (fun i ↦ (k i : ℝ))
      have hcov : ∫⁻ y in unitCube n k, ‖H_pi y‖ₑ ∂volume =
          ∫⁻ u in unitCube n 0, ‖H_pi (sh u)‖ₑ ∂volume := by
        rw [← hmp.setLIntegral_comp_preimage_emb sh.measurableEmbedding
          (fun y ↦ ‖H_pi y‖ₑ) (unitCube n k), hshift_cube k]
        rfl
      rw [hcov, ← lintegral_unitCube_torusQuot (fun z ↦ ‖f₀ z‖ₑ) 0, ← lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' (measurableSet_unitCube n 0) (.of_forall fun u hu ↦ ?_)
      rw [← ofReal_norm, hH_pi_norm (sh u), show sh u = u + fun i ↦ (k i : ℝ) from rfl,
        hper_quot u k, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hcube_gauss_le u hu k)) zero_le
    refine (tsum_le_tsum hterm_le).trans_lt ?_
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top
      (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hB_sum]
          exact ENNReal.ofReal_lt_top)
      hf₀_int.2
  have hH_int : Integrable H volume := by
    rw [← hH_comp] at hH_pi_int
    exact ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding).mp hH_pi_int
  have hH_van : ∀ᵐ x : E ∂volume, x ∈ Metric.ball 0 R → H x = 0 := by
    have hae_pi : ∀ᵐ y : Fin n → ℝ ∂volume, torusQuot n y ∈ U₀ → f₀ (torusQuot n y) = 0 :=
      ae_torusQuot_of_ae hf₀_van
    filter_upwards [(PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae hae_pi]
      with x hx hmem
    have hq_mem : q_E x ∈ U₀ := hball hmem
    dsimp only [H, q_E] at hq_mem ⊢
    rw [hx hq_mem, zero_mul]
  -- Exact Gaussian-weighted Fourier series formula for 𝓕 H ξ
  let m_E : (Fin n → ℤ) → E := fun m ↦ WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))
  have hFH_eq : ∀ ξ : E,
      𝓕 H ξ = ∑' m : Fin n → ℤ,
        UnitAddTorus.mFourierCoeff f₀ m * Complex.exp (-π * (‖ξ - m_E m‖ : ℂ) ^ 2) := fun ξ ↦ by
    let g : (Fin n → ℝ) → ℂ := fun y ↦
      Complex.exp (-2 * π * I * ∑ i : Fin n, (y i : ℂ) * (ξ.ofLp i : ℂ)) * H_pi y
    have hg_norm : ∀ y : Fin n → ℝ, ‖g y‖ = ‖H_pi y‖ := fun y ↦ by
      dsimp only [g]
      have hexp : -2 * π * I * ∑ i : Fin n, (y i : ℂ) * (ξ.ofLp i : ℂ) =
          ((-2 * π * ∑ i : Fin n, y i * ξ.ofLp i : ℝ) : ℂ) * I := by push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hg_int : Integrable g volume :=
      hH_pi_int.mono ((by fun_prop : Continuous fun y : Fin n → ℝ ↦
        Complex.exp (-2 * π * I * ∑ i : Fin n, (y i : ℂ) * (ξ.ofLp i : ℂ))).aestronglyMeasurable.mul
        hH_pi_meas) (.of_forall fun y ↦ (hg_norm y).le)
    have hFH_int_pi : 𝓕 H ξ = ∫ y : Fin n → ℝ, g y ∂volume := by
      rw [Real.fourier_eq,
        ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
          (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
          (fun x : E ↦ 𝐞 (-inner ℝ x ξ) • H x)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hH_y : H (WithLp.toLp 2 y) = H_pi y := congrFun hH_comp y
      change 𝐞 (-inner ℝ (WithLp.toLp 2 y : E) ξ) • H (WithLp.toLp 2 y) = g y
      rw [hH_y, Circle.smul_def, Real.fourierChar_apply]
      dsimp only [g]
      congr 1
      have hin : inner ℝ (WithLp.toLp 2 y : E) ξ = ∑ i : Fin n, y i * ξ.ofLp i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      rw [hin]; congr 1; push_cast; ring
    rw [hFH_int_pi]
    have hsplit_cubes : ∫ y : Fin n → ℝ, g y ∂volume =
        ∑' k : Fin n → ℤ, ∫ y in unitCube n k, g y ∂volume := by
      have hi := integral_iUnion (measurableSet_unitCube n) (pairwise_disjoint_unitCube n)
        hg_int.integrableOn
      rwa [iUnion_unitCube, Measure.restrict_univ] at hi
    rw [hsplit_cubes]
    let K_lhs : (Fin n → ℤ) → (Fin n → ℝ) → ℂ := fun k u ↦
      f₀ (torusQuot n u) * ∏ i : Fin n,
        Complex.exp (-π * ((u i : ℂ) + k i) ^ 2 - 2 * π * I * ((u i : ℂ) + k i) * (ξ.ofLp i : ℂ))
    have hcube_shift : ∀ k : Fin n → ℤ,
        ∫ y in unitCube n k, g y ∂volume = ∫ u in unitCube n 0, K_lhs k u ∂volume := fun k ↦ by
      let sh : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.addRight (fun i ↦ (k i : ℝ))
      have hmp := measurePreserving_add_right volume (fun i ↦ (k i : ℝ))
      rw [← hmp.setIntegral_preimage_emb sh.measurableEmbedding g (unitCube n k), hshift_cube k]
      refine setIntegral_congr_fun (measurableSet_unitCube n 0) fun u _ ↦ ?_
      dsimp only [g, H_pi, K_lhs]
      rw [hper_quot u k, mul_comm _ (f₀ _ * _), mul_assoc, ← Complex.exp_add, ← Complex.exp_sum]
      congr 2
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Complex.ofReal_add, Complex.ofReal_intCast]; ring
    simp_rw [hcube_shift]
    have hK_lhs_meas : ∀ k : Fin n → ℤ,
        AEStronglyMeasurable (K_lhs k) (volume.restrict (unitCube n 0)) := fun k ↦
      (hf₀_pull_meas.mul (by fun_prop : Continuous fun u : Fin n → ℝ ↦ ∏ i : Fin n,
        Complex.exp (-π * ((u i : ℂ) + k i) ^ 2 -
          2 * π * I * ((u i : ℂ) + k i) * (ξ.ofLp i : ℂ))).aestronglyMeasurable).restrict
    have hK_lhs_dom : (∑' k : Fin n → ℤ,
        ∫⁻ u in unitCube n 0, ‖K_lhs k u‖ₑ ∂volume) ≠ ⊤ := by
      have hle_k : ∀ k : Fin n → ℤ,
          ∫⁻ u in unitCube n 0, ‖K_lhs k u‖ₑ ∂volume ≤
            ENNReal.ofReal (B k) * ∫⁻ z : UnitAddTorus (Fin n), ‖f₀ z‖ₑ ∂volume := fun k ↦ by
        rw [← lintegral_unitCube_torusQuot (fun z ↦ ‖f₀ z‖ₑ) 0,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono_ae' (measurableSet_unitCube n 0) (.of_forall fun u hu ↦ ?_)
        rw [← ofReal_norm]
        have hnorm_K : ‖K_lhs k u‖ =
            ‖f₀ (torusQuot n u)‖ * Real.exp (-π * ∑ i : Fin n, (u i + (k i : ℝ)) ^ 2) := by
          dsimp only [K_lhs]
          rw [norm_mul, ← Complex.exp_sum, Complex.norm_exp]
          congr 2
          have hre : (∑ i : Fin n, (-π * ((u i : ℂ) + k i) ^ 2 -
              2 * π * I * ((u i : ℂ) + k i) * (ξ.ofLp i : ℂ))) =
              ((-π * ∑ i : Fin n, (u i + (k i : ℝ)) ^ 2 : ℝ) : ℂ) +
                ((-2 * π * ∑ i : Fin n, (u i + (k i : ℝ)) * ξ.ofLp i : ℝ) : ℂ) * I := by
            push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hre, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
            neg_zero, add_zero]
        rw [hnorm_K, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hcube_gauss_le u hu k)) zero_le
      refine ne_of_lt ((tsum_le_tsum hle_k).trans_lt ?_)
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top
        (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hB_sum]
            exact ENNReal.ofReal_lt_top)
        hf₀_int.2
    rw [← integral_tsum hK_lhs_meas hK_lhs_dom]
    let W : (Fin n → ℤ) → ℂ := fun m ↦ Complex.exp (-π * (‖ξ - m_E m‖ : ℂ) ^ 2)
    have hW_eq : ∀ m : Fin n → ℤ,
        W m = ∏ i : Fin n, Complex.exp (-π * ((ξ.ofLp i : ℂ) - m i) ^ 2) := fun m ↦ by
      dsimp only [W, m_E]
      rw [← Complex.exp_sum]
      congr 1
      have hsqC : ((‖ξ - WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖ : ℂ) ^ 2) =
          ∑ i : Fin n, ((ξ.ofLp i : ℂ) - m i) ^ 2 := by
        exact_mod_cast norm_sub_mE_sq ξ m
      rw [hsqC, Finset.mul_sum]
    have hinner_poisson : ∀ u : Fin n → ℝ,
        (∑' k : Fin n → ℤ, K_lhs k u) =
          f₀ (torusQuot n u) * ∑' m : Fin n → ℤ,
            UnitAddTorus.mFourier (-m) (torusQuot n u) * W m := fun u ↦ by
      dsimp only [K_lhs]
      rw [tsum_mul_left]
      congr 1
      rw [← TauCeti.prod_tsum_of_summable_norm (fun i ↦
        summable_norm_cexp_shifted_gaussian_1d (u i) (ξ.ofLp i))]
      have h1d : (∏ i : Fin n, ∑' k : ℤ,
          Complex.exp (-π * ((u i : ℂ) + k) ^ 2 - 2 * π * I * ((u i : ℂ) + k) * (ξ.ofLp i : ℂ))) =
          ∏ i : Fin n, ∑' m : ℤ,
            Complex.exp (-π * ((ξ.ofLp i : ℂ) - m) ^ 2 - 2 * π * I * m * (u i : ℂ)) :=
        Finset.prod_congr rfl fun i _ ↦ tsum_cexp_shifted_gaussian_1d (u i) (ξ.ofLp i)
      rw [h1d, TauCeti.prod_tsum_of_summable_norm (fun i ↦
        summable_norm_cexp_dual_gaussian_1d (u i) (ξ.ofLp i))]
      refine tsum_congr fun m ↦ ?_
      have hchar : UnitAddTorus.mFourier (-m) (torusQuot n u) =
          ∏ i : Fin n, Complex.exp (-2 * π * I * (m i : ℂ) * (u i : ℂ)) := by
        rw [TauCeti.UnitAddTorus.mFourier_coe_apply, ← Complex.exp_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.neg_apply, Int.cast_neg]; ring
      rw [hchar, hW_eq m, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Complex.exp_add]; congr 1; ring
    have hrew_int : ∫ u in unitCube n 0, (∑' k : Fin n → ℤ, K_lhs k u) ∂volume =
        ∫ z : UnitAddTorus (Fin n),
          (∑' m : Fin n → ℤ, (UnitAddTorus.mFourier (-m) z • f₀ z) * W m) ∂volume := by
      have h1 : ∫ u in unitCube n 0, (∑' k : Fin n → ℤ, K_lhs k u) ∂volume =
          ∫ u in unitCube n 0,
            (fun z : UnitAddTorus (Fin n) ↦
              ∑' m : Fin n → ℤ, (UnitAddTorus.mFourier (-m) z • f₀ z) * W m)
            (torusQuot n u) ∂volume := by
        refine setIntegral_congr_fun (measurableSet_unitCube n 0) fun u _ ↦ ?_
        rw [hinner_poisson u, ← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        simp only [smul_eq_mul]; ring
      rw [h1]
      exact integral_unitCube_zero_torusQuot
        (fun z ↦ ∑' m : Fin n → ℤ, (UnitAddTorus.mFourier (-m) z • f₀ z) * W m)
    rw [hrew_int]
    have hW_norm : ∀ m : Fin n → ℤ, ‖W m‖ = Real.exp (-π * ‖ξ - m_E m‖ ^ 2) := fun m ↦ by
      dsimp only [W]
      rw [Complex.norm_exp]
      congr 1
      have hre : (-π * (‖ξ - m_E m‖ : ℂ) ^ 2) = ((-π * ‖ξ - m_E m‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hre, Complex.ofReal_re]
    have hW_sum : Summable (fun m : Fin n → ℤ ↦ ‖W m‖) := by
      have h1d_sum : ∀ i : Fin n,
          Summable (fun k : ℤ ↦ ‖(Real.exp (-π * (ξ.ofLp i - k) ^ 2) : ℝ)‖) := fun i ↦ by
        refine (summable_norm_cexp_dual_gaussian_1d 0 (ξ.ofLp i)).congr fun k ↦ ?_
        rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        congr 1
        have hre : -π * ((ξ.ofLp i : ℂ) - k) ^ 2 - 2 * π * I * k * (0 : ℝ) =
            ((-π * (ξ.ofLp i - k) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hre, Complex.ofReal_re]
      refine (TauCeti.summable_norm_prod_of_summable_norm h1d_sum).congr fun m ↦ ?_
      rw [hW_norm m, norm_prod, norm_sub_mE_sq ξ m, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ Real.norm_of_nonneg (Real.exp_pos _).le
    have h_m_meas : ∀ m : Fin n → ℤ,
        AEStronglyMeasurable
          (fun z : UnitAddTorus (Fin n) ↦ (UnitAddTorus.mFourier (-m) z • f₀ z) * W m) volume :=
      fun m ↦ (((UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable.smul
        hf₀_int.aestronglyMeasurable).mul aestronglyMeasurable_const)
    have h_m_dom : (∑' m : Fin n → ℤ,
        ∫⁻ z : UnitAddTorus (Fin n),
          ‖(UnitAddTorus.mFourier (-m) z • f₀ z) * W m‖ₑ ∂volume) ≠ ⊤ := by
      have hle_m : ∀ m : Fin n → ℤ,
          ∫⁻ z : UnitAddTorus (Fin n),
            ‖(UnitAddTorus.mFourier (-m) z • f₀ z) * W m‖ₑ ∂volume ≤
            ENNReal.ofReal ‖W m‖ * ∫⁻ z : UnitAddTorus (Fin n), ‖f₀ z‖ₑ ∂volume := fun m ↦ by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun z ↦ ?_
        rw [← ofReal_norm, norm_mul, norm_smul]
        have hmf : ‖UnitAddTorus.mFourier (-m) z‖ = 1 := by
          simp [UnitAddTorus.mFourier, norm_prod]
        rw [hmf, one_mul, mul_comm, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      refine ne_of_lt ((tsum_le_tsum hle_m).trans_lt ?_)
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top
        (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ norm_nonneg _) hW_sum]
            exact ENNReal.ofReal_lt_top)
        hf₀_int.2
    rw [integral_tsum h_m_meas h_m_dom]
    exact tsum_congr fun m ↦ by
      rw [integral_mul_const, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  -- Decay bound on 𝓕 H ξ with scaled profile θ₂(t) = (1/2) * θ((3/2) * t)
  let θ₂ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * θ ((3 / 2 : ℝ) * t)
  have hθ₂ : IsInghamDecayProfile θ₂ := hθ.scale (by norm_num) (by norm_num)
  let M₁ : ℝ := ∑' j : ℤ, Real.exp (π / 2 - (π / 4) * (j : ℝ) ^ 2)
  have hM₁_nn : 0 ≤ M₁ := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  let C₀ : ℝ := max C 0
  let K₀ : ℝ := Real.exp (2 * (θ₂ 0) ^ 2 / π)
  have hK₀_ge1 : 1 ≤ K₀ := Real.one_le_exp (by positivity)
  have hH_dec : ∃ C' : ℝ, ∀ ξ : E, ‖𝓕 H ξ‖ ≤ C' * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖) := by
    refine ⟨C₀ * K₀ * M₁ ^ n, fun ξ ↦ ?_⟩
    rw [hFH_eq ξ]
    have hhalf_1d : ∀ i : Fin n,
        Summable (fun k : ℤ ↦ ‖Real.exp (-(π / 2) * (ξ.ofLp i - k) ^ 2)‖) := fun i ↦ by
      have hle : ∀ k : ℤ,
          ‖Real.exp (-(π / 2) * (ξ.ofLp i - k) ^ 2)‖ ≤
            Real.exp ((π / 2 * (ξ.ofLp i) ^ 2 + π / 2) - (π / 4) * (k : ℝ) ^ 2) := fun k ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [sq_nonneg ((k : ℝ) - 2 * ξ.ofLp i), Real.pi_pos]
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
        (summable_exp_quad_majorant (by positivity) (π / 2 * (ξ.ofLp i) ^ 2 + π / 2))
    have hhalf_sum : Summable (fun m : Fin n → ℤ ↦ Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2)) := by
      refine (TauCeti.summable_norm_prod_of_summable_norm hhalf_1d).congr fun m ↦ ?_
      rw [norm_prod, norm_sub_mE_sq ξ m, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ Real.norm_of_nonneg (Real.exp_pos _).le
    have hhalf_tsum_le :
        (∑' m : Fin n → ℤ, Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2)) ≤ M₁ ^ n := by
      have hprod_eq : (∑' m : Fin n → ℤ, Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2)) =
          ∏ i : Fin n, ∑' k : ℤ, Real.exp (-(π / 2) * (ξ.ofLp i - k) ^ 2) := by
        rw [TauCeti.prod_tsum_of_summable_norm hhalf_1d]
        refine tsum_congr fun m ↦ ?_
        rw [norm_sub_mE_sq ξ m, Finset.mul_sum, Real.exp_sum]
      rw [hprod_eq]
      calc ∏ i : Fin n, ∑' k : ℤ, Real.exp (-(π / 2) * (ξ.ofLp i - k) ^ 2)
          ≤ ∏ _ : Fin n, M₁ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
              (fun i _ ↦ tsum_exp_half_pi_shifted_le (ξ.ofLp i))
        _ = M₁ ^ n := by simp
    have hterm_bd : ∀ m : Fin n → ℤ,
        ‖UnitAddTorus.mFourierCoeff f₀ m * Complex.exp (-π * (‖ξ - m_E m‖ : ℂ) ^ 2)‖ ≤
          (C₀ * K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖)) *
            Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2) := fun m ↦ by
      rw [norm_mul, Complex.norm_exp]
      have hre : (-π * (‖ξ - m_E m‖ : ℂ) ^ 2).re = -π * ‖ξ - m_E m‖ ^ 2 := by
        have hc : -π * (‖ξ - m_E m‖ : ℂ) ^ 2 = ((-π * ‖ξ - m_E m‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hc, Complex.ofReal_re]
      rw [hre]
      have hfm : ‖UnitAddTorus.mFourierCoeff f₀ m‖ ≤
          C₀ * Real.exp (-θ ‖m_E m‖ * ‖m_E m‖) :=
        (hf₀_dec m).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
      by_cases hm : ‖ξ - m_E m‖ ≤ ‖ξ‖ / 2
      · have hm_ge : ‖ξ‖ / 2 ≤ ‖m_E m‖ := by
          have htri := norm_le_norm_add_norm_sub' ξ (m_E m); linarith
        have hm_le : ‖m_E m‖ ≤ (3 / 2 : ℝ) * ‖ξ‖ := by
          have htri := norm_le_norm_add_norm_sub' (m_E m) ξ
          rw [norm_sub_rev] at htri; linarith
        have hanti : θ ((3 / 2 : ℝ) * ‖ξ‖) ≤ θ ‖m_E m‖ :=
          hθ.antitoneOn (Set.mem_Ici.mpr (norm_nonneg _))
            (Set.mem_Ici.mpr (by positivity)) hm_le
        have hθ_prod : θ₂ ‖ξ‖ * ‖ξ‖ ≤ θ ‖m_E m‖ * ‖m_E m‖ := by
          dsimp only [θ₂]
          have hnn3 : 0 ≤ θ ((3 / 2 : ℝ) * ‖ξ‖) := hθ.nonneg _ (by positivity)
          calc (1 / 2 : ℝ) * θ ((3 / 2 : ℝ) * ‖ξ‖) * ‖ξ‖
              = θ ((3 / 2 : ℝ) * ‖ξ‖) * (‖ξ‖ / 2) := by ring
            _ ≤ θ ‖m_E m‖ * ‖m_E m‖ :=
                mul_le_mul hanti hm_ge (by positivity) (hθ.nonneg _ (norm_nonneg _))
        have hexp1 : Real.exp (-θ ‖m_E m‖ * ‖m_E m‖) ≤ K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖) :=
          (Real.exp_le_exp.mpr (by linarith)).trans
            (le_mul_of_one_le_left (Real.exp_pos _).le hK₀_ge1)
        have hexp2 : Real.exp (-π * ‖ξ - m_E m‖ ^ 2) ≤
            Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖ξ - m_E m‖, Real.pi_pos])
        calc ‖UnitAddTorus.mFourierCoeff f₀ m‖ * Real.exp (-π * ‖ξ - m_E m‖ ^ 2)
            ≤ (C₀ * (K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖))) *
                Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2) :=
              mul_le_mul (hfm.trans (mul_le_mul_of_nonneg_left hexp1 (le_max_right C 0)))
                hexp2 (Real.exp_pos _).le (by positivity)
          _ = (C₀ * K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖)) *
                Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2) := by ring
      · push Not at hm
        have hfm_C₀ : ‖UnitAddTorus.mFourierCoeff f₀ m‖ ≤ C₀ := by
          have hexp_le1 : Real.exp (-θ ‖m_E m‖ * ‖m_E m‖) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (by nlinarith [hθ.nonneg ‖m_E m‖ (norm_nonneg _), norm_nonneg (m_E m)])
          exact (hfm.trans (mul_le_mul_of_nonneg_left hexp_le1 (le_max_right C 0))).trans_eq
            (mul_one C₀)
        have hsq_gt : (‖ξ‖ / 2) ^ 2 ≤ ‖ξ - m_E m‖ ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
            exact hm.le)
        have hθ₂_le0 : θ₂ ‖ξ‖ ≤ θ₂ 0 :=
          hθ₂.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _)
        have hquad : -(π / 8) * ‖ξ‖ ^ 2 ≤ 2 * (θ₂ 0) ^ 2 / π - θ₂ ‖ξ‖ * ‖ξ‖ := by
          have h1 : -(π / 8) * ‖ξ‖ ^ 2 ≤ 2 * (θ₂ 0) ^ 2 / π - θ₂ 0 * ‖ξ‖ := by
            rw [le_sub_iff_add_le, le_div_iff₀ Real.pi_pos]
            nlinarith [sq_nonneg (π * ‖ξ‖ - 4 * θ₂ 0)]
          nlinarith [norm_nonneg ξ]
        have hexp_split : Real.exp (-π * ‖ξ - m_E m‖ ^ 2) ≤
            (K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖)) * Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2) := by
          dsimp only [K₀]
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsq_quarter : ‖ξ‖ ^ 2 / 4 ≤ ‖ξ - m_E m‖ ^ 2 := by
            linarith [show (‖ξ‖ / 2) ^ 2 = ‖ξ‖ ^ 2 / 4 by ring]
          have hpi_split : -(π / 2) * ‖ξ - m_E m‖ ^ 2 ≤ -(π / 8) * ‖ξ‖ ^ 2 := by
            nlinarith [Real.pi_pos]
          linarith
        calc ‖UnitAddTorus.mFourierCoeff f₀ m‖ * Real.exp (-π * ‖ξ - m_E m‖ ^ 2)
            ≤ C₀ * ((K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖)) *
                Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2)) :=
              mul_le_mul hfm_C₀ hexp_split (Real.exp_pos _).le (le_max_right C 0)
          _ = (C₀ * K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖)) *
                Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2) := by ring
    have hnorm_sum : Summable (fun m : Fin n → ℤ ↦
        ‖UnitAddTorus.mFourierCoeff f₀ m * Complex.exp (-π * (‖ξ - m_E m‖ : ℂ) ^ 2)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
        (hhalf_sum.mul_left (C₀ * K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖)))
    calc ‖∑' m : Fin n → ℤ,
            UnitAddTorus.mFourierCoeff f₀ m * Complex.exp (-π * (‖ξ - m_E m‖ : ℂ) ^ 2)‖
        ≤ ∑' m : Fin n → ℤ,
            ‖UnitAddTorus.mFourierCoeff f₀ m * Complex.exp (-π * (‖ξ - m_E m‖ : ℂ) ^ 2)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' m : Fin n → ℤ,
            (C₀ * K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖)) *
              Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2) :=
          hnorm_sum.tsum_le_tsum hterm_bd (hhalf_sum.mul_left _)
      _ = (C₀ * K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖)) *
            ∑' m : Fin n → ℤ, Real.exp (-(π / 2) * ‖ξ - m_E m‖ ^ 2) := tsum_mul_left
      _ ≤ (C₀ * K₀ * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖)) * M₁ ^ n :=
          mul_le_mul_of_nonneg_left hhalf_tsum_le
            (mul_nonneg (mul_nonneg (le_max_right C 0) (Real.exp_pos _).le) (Real.exp_pos _).le)
      _ = (C₀ * K₀ * M₁ ^ n) * Real.exp (-θ₂ ‖ξ‖ * ‖ξ‖) := by ring
  have hH_ae := ingham_levinson_euclidean hθ₂ hR hH_int hH_van hH_dec
  have hH_pi_ae : H_pi =ᵐ[volume] 0 := by
    rw [← hH_comp]
    exact (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae hH_ae
  have hf₀_pull_ae : (fun y : Fin n → ℝ ↦ f₀ (torusQuot n y)) =ᵐ[volume] 0 := by
    filter_upwards [hH_pi_ae] with y hy
    exact (mul_eq_zero.mp hy).resolve_right (Complex.exp_ne_zero _)
  have hf₀_lin_zero : ∫⁻ z : UnitAddTorus (Fin n), ‖f₀ z‖ₑ ∂volume = 0 := by
    rw [← lintegral_unitCube_torusQuot (fun z ↦ ‖f₀ z‖ₑ) 0]
    have hae_enorm : (fun y : Fin n → ℝ ↦ ‖f₀ (torusQuot n y)‖ₑ) =ᵐ[volume.restrict (unitCube n 0)]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [ae_restrict_of_ae hf₀_pull_ae] with y hy
      simp [hy]
    rw [lintegral_congr_ae hae_enorm, lintegral_zero]
  have hf₀_ae : f₀ =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff' hf₀_int.aestronglyMeasurable.eNorm).mp hf₀_lin_zero |>.mono
      fun z hz ↦ eNorm_eq_zero.mp hz
  filter_upwards [(measurePreserving_add_right volume (-z₀)).quasiMeasurePreserving.ae
    hf₀_ae] with z hz
  simpa [f₀] using hz

/-- **Multivariate unit torus Ingham--Levinson uniqueness theorem (continuous version).** -/
theorem ingham_levinson_unitAddTorus_continuous {n : ℕ} {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {U : Set (UnitAddTorus (Fin n))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {f : UnitAddTorus (Fin n) → ℂ} (hc : Continuous f)
    (hvan : ∀ z ∈ U, f z = 0)
    (hdec : ∃ C : ℝ, ∀ m : Fin n → ℤ,
      ‖UnitAddTorus.mFourierCoeff f m‖ ≤
        C * Real.exp (-θ ‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖ *
          ‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖)) :
    ∀ z : UnitAddTorus (Fin n), f z = 0 :=
  congrFun ((Continuous.ae_eq_iff_eq volume hc continuous_zero).mp
    (ingham_levinson_unitAddTorus hθ hU_open hU_ne
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall hvan) hdec))

/-! ### Section 3: Radial Torus Bridge and Logarithmic Corollary -/

/-- **Radial-profile multivariate unit torus Ingham--Levinson uniqueness (`L¹` version).**
For a radial profile `Θ : EuclideanSpace ℝ (Fin n) → ℝ` given by `Θ y = θ ‖y‖` with `θ` an
Ingham decay profile, `L¹` functions on `UnitAddTorus (Fin n)` vanishing a.e. on a nonempty open
set `U` and satisfying `‖UnitAddTorus.mFourierCoeff f m‖ ≤ C * Real.exp (-Θ m_E * ‖m_E‖)` vanish
almost everywhere. -/
theorem ingham_levinson_unitAddTorus_radial {n : ℕ} {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {Θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΘ : ∀ y : EuclideanSpace ℝ (Fin n), Θ y = θ ‖y‖)
    {U : Set (UnitAddTorus (Fin n))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    (hvan : ∀ᵐ z : UnitAddTorus (Fin n) ∂volume, z ∈ U → f z = 0)
    (hdec : ∃ C : ℝ, ∀ m : Fin n → ℤ,
      ‖UnitAddTorus.mFourierCoeff f m‖ ≤
        C * Real.exp (-Θ (WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))) *
          ‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖)) :
    f =ᵐ[volume] 0 := by
  obtain ⟨C, hC⟩ := hdec
  exact ingham_levinson_unitAddTorus hθ hU_open hU_ne hf hvan
    ⟨C, fun m ↦ by simpa only [hΘ] using hC m⟩

/-- **Radial-profile multivariate unit torus Ingham--Levinson uniqueness (continuous version).** -/
theorem ingham_levinson_unitAddTorus_radial_continuous {n : ℕ} {θ : ℝ → ℝ}
    (hθ : IsInghamDecayProfile θ) {Θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΘ : ∀ y : EuclideanSpace ℝ (Fin n), Θ y = θ ‖y‖)
    {U : Set (UnitAddTorus (Fin n))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {f : UnitAddTorus (Fin n) → ℂ} (hc : Continuous f)
    (hvan : ∀ z ∈ U, f z = 0)
    (hdec : ∃ C : ℝ, ∀ m : Fin n → ℤ,
      ‖UnitAddTorus.mFourierCoeff f m‖ ≤
        C * Real.exp (-Θ (WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))) *
          ‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖)) :
    ∀ z : UnitAddTorus (Fin n), f z = 0 := by
  obtain ⟨C, hC⟩ := hdec
  exact ingham_levinson_unitAddTorus_continuous hθ hU_open hU_ne hc hvan
    ⟨C, fun m ↦ by simpa only [hΘ] using hC m⟩

/-- **Critical logarithmic torus uniqueness corollary:**
Fourier decay `O(exp (-‖m‖₂ / log (e + ‖m‖₂)))` forces any `f ∈ L¹(UnitAddTorus (Fin n); ℂ)`
vanishing a.e. on a nonempty open set to vanish almost everywhere. -/
theorem ingham_levinson_unitAddTorus_inv_log {n : ℕ}
    {U : Set (UnitAddTorus (Fin n))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume)
    (hvan : ∀ᵐ z : UnitAddTorus (Fin n) ∂volume, z ∈ U → f z = 0)
    (hdec : ∃ C : ℝ, ∀ m : Fin n → ℤ,
      ‖UnitAddTorus.mFourierCoeff f m‖ ≤
        C * Real.exp (-‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖ /
          Real.log (Real.exp 1 + ‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖))) :
    f =ᵐ[volume] 0 := by
  obtain ⟨C, hC⟩ := hdec
  refine ingham_levinson_unitAddTorus isInghamDecayProfile_inv_log hU_open hU_ne hf hvan
    ⟨C, fun m ↦ (hC m).trans_eq ?_⟩
  congr 2
  rw [abs_of_nonneg (norm_nonneg _)]
  ring

end UnitTorus

/-! ### Section 4: Circle Ingham--Levinson Uniqueness on `AddCircle T` -/

section Circle

/-- **Circle Ingham--Levinson uniqueness theorem (`L¹` version) on `AddCircle T` (`T > 0`).** -/
theorem ingham_levinson_addCircle {T : ℝ} [hT : Fact (0 < T)] {θ : ℝ → ℝ}
    (hθ : IsInghamDecayProfile θ) {U : Set (AddCircle T)} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) {f : AddCircle T → ℂ} (hf : Integrable f volume)
    (hvan : ∀ᵐ t : AddCircle T ∂volume, t ∈ U → f t = 0)
    (hdec : ∃ C : ℝ, ∀ k : ℤ, ‖fourierCoeff f k‖ ≤ C * Real.exp (-θ |(k : ℝ)| * |(k : ℝ)|)) :
    f =ᵐ[volume] 0 := by
  have hT_pos : 0 < T := hT.out
  let Φ : UnitAddCircle ≃ₜ AddCircle T := AddCircle.homeomorphAddCircle 1 T one_ne_zero hT_pos.ne'
  let P : UnitAddTorus (Fin 1) ≃ₜ UnitAddCircle := Homeomorph.piUnique (fun _ : Fin 1 ↦ _)
  let Ψ : UnitAddTorus (Fin 1) ≃ₜ AddCircle T := P.trans Φ
  have hmp_P : MeasurePreserving P volume volume :=
    MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 ↦ UnitAddCircle)
  have hmap_Φ : (volume : Measure UnitAddCircle).map Φ = AddCircle.haarAddCircle := by
    ext S hS
    rw [Measure.map_apply Φ.continuous.measurable hS]
    have hlin1 : (volume : Measure UnitAddCircle) (Φ ⁻¹' S) =
        volume {x : ℝ | x ∈ Set.Ioc 0 1 ∧ ((x : UnitAddCircle) ∈ Φ ⁻¹' S)} := by
      have heq := AddCircle.lintegral_preimage 1 0 ((Φ ⁻¹' S).indicator (1 : UnitAddCircle → ℝ≥0∞))
      rw [lintegral_indicator_one (hS.preimage Φ.continuous.measurable), zero_add] at heq
      have hmeas1 : MeasurableSet {x : ℝ | (x : UnitAddCircle) ∈ Φ ⁻¹' S} :=
        (hS.preimage Φ.continuous.measurable).preimage (AddCircle.continuous_mk' 1).measurable
      change ∫⁻ (a : ℝ) in Set.Ioc 0 1, (Φ ⁻¹' S).indicator 1 ↑a ∂volume = _ at heq
      have hind : (fun x : ℝ ↦ (Φ ⁻¹' S).indicator (1 : UnitAddCircle → ℝ≥0∞) x) =
          {x : ℝ | (x : UnitAddCircle) ∈ Φ ⁻¹' S}.indicator 1 := rfl
      rw [hind, lintegral_indicator_one hmeas1, Measure.restrict_apply hmeas1,
        Set.inter_comm] at heq
      exact heq.symm
    have hlinT : AddCircle.haarAddCircle S =
        (ENNReal.ofReal T)⁻¹ * volume {y : ℝ | y ∈ Set.Ioc 0 T ∧ ((y : AddCircle T) ∈ S)} := by
      have heq := AddCircle.lintegral_preimage T 0 (S.indicator (1 : AddCircle T → ℝ≥0∞))
      rw [AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure,
        lintegral_indicator_one hS, zero_add] at heq
      have hind : (fun y : ℝ ↦ S.indicator (1 : AddCircle T → ℝ≥0∞) y) =
          {y : ℝ | (y : AddCircle T) ∈ S}.indicator 1 := rfl
      have hmeasS : MeasurableSet {y : ℝ | (y : AddCircle T) ∈ S} :=
        hS.preimage (AddCircle.continuous_mk' T).measurable
      change ∫⁻ (a : ℝ) in Set.Ioc 0 T, S.indicator 1 ↑a ∂volume = _ at heq
      rw [hind, lintegral_indicator_one hmeasS, Measure.restrict_apply hmeasS,
        Set.inter_comm] at heq
      have hT_ne0 : ENNReal.ofReal T ≠ 0 := ENNReal.ofReal_pos.mpr hT_pos |>.ne'
      calc AddCircle.haarAddCircle S
          = (ENNReal.ofReal T)⁻¹ * (ENNReal.ofReal T * AddCircle.haarAddCircle S) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hT_ne0 ENNReal.ofReal_ne_top, one_mul]
        _ = (ENNReal.ofReal T)⁻¹ *
              volume {y : ℝ | y ∈ Set.Ioc 0 T ∧ (y : AddCircle T) ∈ S} := by
              change (ENNReal.ofReal T)⁻¹ * (ENNReal.ofReal T • AddCircle.haarAddCircle S) = _
              rw [← heq]; rfl
    rw [hlin1, hlinT]
    have hset : {y : ℝ | y ∈ Set.Ioc 0 T ∧ (y : AddCircle T) ∈ S} =
        (fun x : ℝ ↦ T • x) '' {x : ℝ | x ∈ Set.Ioc 0 1 ∧ (x : UnitAddCircle) ∈ Φ ⁻¹' S} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, smul_eq_mul, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨hy0, hyT⟩, hyS⟩
        refine ⟨y / T, ⟨⟨div_pos hy0 hT_pos, (div_le_one hT_pos).mpr hyT⟩, ?_⟩,
          mul_div_cancel₀ y hT_pos.ne'⟩
        dsimp only [Φ]
        rw [AddCircle.homeomorphAddCircle_apply_mk]
        have hmul : y / T * (1⁻¹ * T) = y := by field_simp [hT_pos.ne']
        rwa [hmul]
      · rintro ⟨x, ⟨⟨hx0, hx1⟩, hxS⟩, rfl⟩
        refine ⟨⟨mul_pos hT_pos hx0, mul_le_of_le_one_right hT_pos.le hx1⟩, ?_⟩
        dsimp only [Φ] at hxS
        rw [AddCircle.homeomorphAddCircle_apply_mk] at hxS
        rwa [show T * x = x * (1⁻¹ * T) by ring]
    rw [hset, Set.image_smul, Measure.addHaar_smul volume T, Module.finrank_self, pow_one,
      abs_of_pos hT_pos, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hmp_Φ : MeasurePreserving Φ volume AddCircle.haarAddCircle :=
    ⟨Φ.continuous.measurable, hmap_Φ⟩
  have hmp_Ψ : MeasurePreserving Ψ volume AddCircle.haarAddCircle := hmp_Φ.comp hmp_P
  have hf_haar : Integrable f AddCircle.haarAddCircle := by
    rw [← memLp_one_iff_integrable] at hf ⊢
    exact memLp_haarAddCircle_iff.mpr hf
  have hT_nnreal : (ENNReal.ofReal T).toNNReal ≠ 0 :=
    (ENNReal.toNNReal_pos (ENNReal.ofReal_pos.mpr hT_pos).ne' ENNReal.ofReal_ne_top).ne'
  have hsmul : (volume : Measure (AddCircle T)) =
      (ENNReal.ofReal T).toNNReal • AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.smul_def,
      ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  have hvan_haar : ∀ᵐ t : AddCircle T ∂AddCircle.haarAddCircle, t ∈ U → f t = 0 := by
    rwa [hsmul, Measure.ae_smul_measure_iff hT_nnreal] at hvan
  let g₁ : UnitAddTorus (Fin 1) → ℂ := f ∘ Ψ
  have hg₁_int : Integrable g₁ volume :=
    (hmp_Ψ.integrable_comp_emb Ψ.measurableEmbedding).mpr hf_haar
  have hU₁_open : IsOpen (Ψ ⁻¹' U) := hU_open.preimage Ψ.continuous
  have hU₁_ne : (Ψ ⁻¹' U).Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hU_ne
    exact ⟨Ψ.symm t₀, by simp [ht₀]⟩
  have hg₁_van : ∀ᵐ z : UnitAddTorus (Fin 1) ∂volume, z ∈ Ψ ⁻¹' U → g₁ z = 0 :=
    hmp_Ψ.quasiMeasurePreserving.ae hvan_haar
  have hg₁_coeff : ∀ m : Fin 1 → ℤ, UnitAddTorus.mFourierCoeff g₁ m = fourierCoeff f (m 0) :=
      fun m ↦ by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, fourierCoeff,
      ← hmp_Ψ.integral_comp Ψ.measurableEmbedding (fun t ↦ fourier (-(m 0)) t • f t)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [g₁, Ψ, Homeomorph.trans_apply, Function.comp_apply]
    congr 1
    have hmf : UnitAddTorus.mFourier (-m) z = fourier (-(m 0)) (P z) := by
      simp [UnitAddTorus.mFourier, P]
    rw [hmf]
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (P z)
    rw [← hx]
    change (@fourier 1 (-(m 0)) (x : UnitAddCircle) : ℂ) =
      @fourier T (-(m 0)) (Φ (x : UnitAddCircle))
    dsimp only [Φ]
    rw [AddCircle.homeomorphAddCircle_apply_mk, fourier_coe_apply, fourier_coe_apply]
    congr 1
    push_cast
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
    field_simp [hTC]
  obtain ⟨C, hC⟩ := hdec
  have hg₁_dec : ∃ C' : ℝ, ∀ m : Fin 1 → ℤ,
      ‖UnitAddTorus.mFourierCoeff g₁ m‖ ≤
        C' * Real.exp (-θ ‖WithLp.toLp 2 (fun i : Fin 1 ↦ (m i : ℝ))‖ *
          ‖WithLp.toLp 2 (fun i : Fin 1 ↦ (m i : ℝ))‖) := by
    refine ⟨C, fun m ↦ ?_⟩
    have hnorm_m : ‖WithLp.toLp 2 (fun i : Fin 1 ↦ (m i : ℝ))‖ = |(m 0 : ℝ)| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.sqrt_sq_eq_abs]
    rw [hg₁_coeff m, hnorm_m]
    exact hC (m 0)
  have hg₁_ae := ingham_levinson_unitAddTorus hθ hU₁_open hU₁_ne hg₁_int hg₁_van hg₁_dec
  have hf_haar_ae : f =ᵐ[AddCircle.haarAddCircle] 0 := by
    have hsymm : MeasurePreserving Ψ.symm AddCircle.haarAddCircle volume :=
      ⟨Ψ.symm.continuous.measurable, by
        rw [← hmp_Ψ.map_eq, Measure.map_map Ψ.symm.continuous.measurable Ψ.continuous.measurable]
        simp⟩
    filter_upwards [hsymm.quasiMeasurePreserving.ae hg₁_ae] with t ht
    simpa [g₁, Function.comp_apply] using ht
  change f =ᵐ[(volume : Measure (AddCircle T))] 0
  rw [hsmul]
  exact (Measure.ae_smul_measure_iff hT_nnreal).mpr hf_haar_ae

/-- **Circle Ingham--Levinson uniqueness theorem (continuous version) on `AddCircle T`.** -/
theorem ingham_levinson_addCircle_continuous {T : ℝ} [hT : Fact (0 < T)] {θ : ℝ → ℝ}
    (hθ : IsInghamDecayProfile θ) {U : Set (AddCircle T)} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) {f : AddCircle T → ℂ} (hc : Continuous f)
    (hvan : ∀ t ∈ U, f t = 0)
    (hdec : ∃ C : ℝ, ∀ k : ℤ, ‖fourierCoeff f k‖ ≤ C * Real.exp (-θ |(k : ℝ)| * |(k : ℝ)|)) :
    ∀ t : AddCircle T, f t = 0 :=
  congrFun ((Continuous.ae_eq_iff_eq volume hc continuous_zero).mp
    (ingham_levinson_addCircle hθ hU_open hU_ne
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall hvan) hdec))

end Circle

/-! ### Section 5: Smooth Inverse-Square Decay Witnesses on Torus and Circle -/

section TorusWitnesses

/-- **Smooth sharpness witness on `UnitAddTorus (Fin n)` (`n ≥ 1`):**
there exists a nonzero continuous (smooth) function `f : UnitAddTorus (Fin n) → ℂ` vanishing on a
nonempty open set `U` whose Fourier coefficients satisfy
`‖UnitAddTorus.mFourierCoeff f m‖ ≤ C / (1 + ‖m‖₂)²`. -/
theorem exists_ne_zero_unitAddTorus_vanishing_open_inv_sq_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : UnitAddTorus (Fin n) → ℂ) (U : Set (UnitAddTorus (Fin n))),
      Continuous f ∧ IsOpen U ∧ U.Nonempty ∧
      (∀ z ∈ U, f z = 0) ∧
      (∃ z : UnitAddTorus (Fin n), f z ≠ 0) ∧
      (∃ C : ℝ, ∀ m : Fin n → ℤ,
        ‖UnitAddTorus.mFourierCoeff f m‖ ≤
          C / (1 + ‖WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))‖) ^ 2) := by
  let φ₁ : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let B : (Fin n → ℝ) → ℂ := fun x ↦ ∏ i : Fin n, (φ₁ (x i) : ℂ)
  have hB_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B :=
    contDiff_prod fun i _ ↦
      (Complex.ofRealCLM.contDiff.comp φ₁.contDiff).comp (contDiff_apply ℝ (fun _ ↦ ℝ) i)
  let K_box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (1 / 4 : ℝ) (3 / 4)
  have hB_supp_sub : Function.support B ⊆ K_box := fun x hx i _ ↦ by
    rw [Function.mem_support] at hx
    have hxi : (φ₁ (x i) : ℂ) ≠ 0 := fun h0 ↦
      hx (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hlt : dist (x i) (1 / 2) < φ₁.rOut := by
      by_contra hge
      exact hxi (by rw [φ₁.zero_of_le_dist (not_lt.mp hge), Complex.ofReal_zero])
    rw [Real.dist_eq, abs_lt] at hlt
    dsimp only [φ₁] at hlt
    exact ⟨by linarith, by linarith⟩
  have hB_supp : HasCompactSupport B :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) hB_supp_sub
  let f : UnitAddTorus (Fin n) → ℂ := UnitAddTorus.periodize B
  have hf_lift_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Fin n → ℝ ↦ f (torusQuot n x)) := by
    have heq : (fun x : Fin n → ℝ ↦ f (torusQuot n x)) =
        fun x : Fin n → ℝ ↦ ∑' ℓ : Fin n → ℤ, B (x + fun i ↦ (ℓ i : ℝ)) :=
      funext fun x ↦ UnitAddTorus.periodize_coe B x
    rw [heq]
    exact UnitAddTorus.contDiff_tsum_comp_add hB_cd hB_supp
  have hf_cont : Continuous f :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.mpr
      hf_lift_cd.continuous
  let V : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-1 / 8 : ℝ) (1 / 8)
  let U : Set (UnitAddTorus (Fin n)) := torusQuot n '' V
  have hU_open : IsOpen U :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isOpenMap V
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  have hU_ne : U.Nonempty := ⟨torusQuot n 0, ⟨0, fun _ _ ↦ by norm_num, rfl⟩⟩
  have hf_van : ∀ z ∈ U, f z = 0 := by
    rintro _ ⟨x, hxV, rfl⟩
    dsimp only [f]
    rw [UnitAddTorus.periodize_coe]
    have hzero : (fun ℓ : Fin n → ℤ ↦ B (x + fun i ↦ (ℓ i : ℝ))) = 0 := funext fun ℓ ↦ by
      let i₀ : Fin n := ⟨0, hn⟩
      have hx0 : x i₀ ∈ Set.Ioo (-1 / 8 : ℝ) (1 / 8) := hxV i₀ (Set.mem_univ i₀)
      have hdist : φ₁.rOut ≤ dist (x i₀ + (ℓ i₀ : ℝ)) (1 / 2) := by
        rw [Real.dist_eq]
        dsimp only [φ₁]
        rcases le_or_gt (ℓ i₀) 0 with hℓ | hℓ
        · have hle : (ℓ i₀ : ℝ) ≤ 0 := Int.cast_nonpos.mpr hℓ
          rw [abs_of_nonpos (by linarith [hx0.2])]
          linarith [hx0.2]
        · have hge : (1 : ℝ) ≤ ℓ i₀ := by exact_mod_cast hℓ
          rw [abs_of_nonneg (by linarith [hx0.1])]
          linarith [hx0.1]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        change (φ₁ (x i₀ + (ℓ i₀ : ℝ)) : ℂ) = 0
        rw [φ₁.zero_of_le_dist hdist, Complex.ofReal_zero])
    rw [hzero]; exact tsum_zero
  have hf_ne : ∃ z : UnitAddTorus (Fin n), f z ≠ 0 := by
    let x₁ : Fin n → ℝ := fun _ ↦ 1 / 2
    let S : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1
    have hS_sep : ∀ x ∈ S, ∀ ℓ : Fin n → ℤ,
        x + (fun i ↦ (ℓ i : ℝ)) ∈ S → ℓ = 0 := fun x hx ℓ hxℓ ↦ by
      ext i
      have h1 := hx i (Set.mem_univ i)
      have h2 := hxℓ i (Set.mem_univ i)
      simp only [Set.mem_Ioo, Pi.add_apply] at h1 h2
      have hz1 : (-1 : ℤ) < ℓ i := by exact_mod_cast (by linarith : (-1 : ℝ) < ℓ i)
      have hz2 : ℓ i < (1 : ℤ) := by exact_mod_cast (by linarith : (ℓ i : ℝ) < 1)
      change ℓ i = (0 : Fin n → ℤ) i
      rw [Pi.zero_apply]
      omega
    have hB_S : Function.support B ⊆ S :=
      hB_supp_sub.trans fun x hx i hi ↦ ⟨by linarith [(hx i hi).1], by linarith [(hx i hi).2]⟩
    refine ⟨torusQuot n x₁, ?_⟩
    dsimp only [f]
    rw [UnitAddTorus.periodize_coe_of_mem hS_sep hB_S (fun _ _ ↦ by norm_num : x₁ ∈ S)]
    dsimp only [B, x₁]
    have hφ1 : φ₁ (1 / 2) = 1 :=
      φ₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 8))
    rw [Finset.prod_eq_one fun _ _ ↦ by rw [hφ1, Complex.ofReal_one]]
    exact one_ne_zero
  have hf_cd_nat : ∀ k : ℕ, ContDiff ℝ k (fun x : Fin n → ℝ ↦ f (torusQuot n x)) := fun k ↦
    hf_lift_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C₀, hC₀⟩ := TauCeti.UnitAddTorus.exists_pow_mul_norm_mFourierCoeff_le (hf_cd_nat 0)
  obtain ⟨C₂, hC₂⟩ := TauCeti.UnitAddTorus.exists_pow_mul_norm_mFourierCoeff_le (hf_cd_nat 2)
  let C_tot : ℝ := 2 * max C₀ 0 + 2 * (n : ℝ) * max C₂ 0
  refine ⟨f, U, hf_cont, hU_open, hU_ne, hf_van, hf_ne, C_tot, fun m ↦ ?_⟩
  let m_E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ (m i : ℝ))
  have hmE_sq : ‖m_E‖ ^ 2 ≤ (n : ℝ) * ‖m‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ i : Fin n, ‖(m i : ℝ)‖ ^ 2
        ≤ ∑ _ : Fin n, ‖m‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : ‖(m i : ℝ)‖ ≤ ‖m‖ := by
            simpa only [Real.norm_eq_abs, Int.norm_eq_abs, Int.cast_abs] using norm_le_pi_norm m i
          exact sq_le_sq' (by linarith [norm_nonneg (m i : ℝ)]) hi
      _ = (n : ℝ) * ‖m‖ ^ 2 := by simp
  have h1_sq : (1 + ‖m_E‖) ^ 2 ≤ 2 + 2 * (n : ℝ) * ‖m‖ ^ 2 := by
    nlinarith [sq_nonneg (1 - ‖m_E‖)]
  have hb0 : ‖UnitAddTorus.mFourierCoeff f m‖ ≤ max C₀ 0 := by
    have h := hC₀ m
    simp only [pow_zero, one_mul] at h
    exact h.trans (le_max_left C₀ 0)
  have hb2 : ‖m‖ ^ 2 * ‖UnitAddTorus.mFourierCoeff f m‖ ≤ max C₂ 0 :=
    (hC₂ m).trans (le_max_left C₂ 0)
  rw [le_div_iff₀' (by positivity)]
  calc (1 + ‖m_E‖) ^ 2 * ‖UnitAddTorus.mFourierCoeff f m‖
      ≤ (2 + 2 * (n : ℝ) * ‖m‖ ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ :=
        mul_le_mul_of_nonneg_right h1_sq (norm_nonneg _)
    _ = 2 * ‖UnitAddTorus.mFourierCoeff f m‖ +
          2 * (n : ℝ) * (‖m‖ ^ 2 * ‖UnitAddTorus.mFourierCoeff f m‖) := by ring
    _ ≤ 2 * max C₀ 0 + 2 * (n : ℝ) * max C₂ 0 := by gcongr

/-- **Smooth sharpness witness on `UnitAddCircle`:**
there exists a nonzero continuous function `f : UnitAddCircle → ℂ` vanishing on a nonempty open
set `U` whose Fourier coefficients satisfy `‖fourierCoeff f k‖ ≤ C / (1 + |k|)²`. -/
theorem exists_ne_zero_unitAddCircle_vanishing_open_inv_sq_decay :
    ∃ (f : UnitAddCircle → ℂ) (U : Set UnitAddCircle),
      Continuous f ∧ IsOpen U ∧ U.Nonempty ∧
      (∀ t ∈ U, f t = 0) ∧
      (∃ t : UnitAddCircle, f t ≠ 0) ∧
      (∃ C : ℝ, ∀ k : ℤ, ‖fourierCoeff f k‖ ≤ C / (1 + |(k : ℝ)|) ^ 2) := by
  obtain ⟨g, V, hg_cont, hV_open, ⟨v₀, hv₀⟩, hg_van, ⟨z₀, hz₀⟩, C, hC⟩ :=
    exists_ne_zero_unitAddTorus_vanishing_open_inv_sq_decay (le_refl 1)
  let P : UnitAddTorus (Fin 1) ≃ₜ UnitAddCircle := Homeomorph.piUnique (fun _ : Fin 1 ↦ _)
  have hmp_P : MeasurePreserving P volume volume :=
    MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 ↦ UnitAddCircle)
  let f : UnitAddCircle → ℂ := g ∘ P.symm
  let U : Set UnitAddCircle := P.symm ⁻¹' V
  refine ⟨f, U, hg_cont.comp P.symm.continuous, hV_open.preimage P.symm.continuous,
    ⟨P v₀, by simpa [U] using hv₀⟩, fun t ht ↦ hg_van (P.symm t) ht,
    ⟨P z₀, by simpa [f] using hz₀⟩, C, fun k ↦ ?_⟩
  let m : Fin 1 → ℤ := fun _ ↦ k
  have hvol_unit : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have hcoeff : fourierCoeff f k = UnitAddTorus.mFourierCoeff g m := by
    rw [fourierCoeff, ← hvol_unit, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← hmp_P.integral_comp P.measurableEmbedding (fun t ↦ fourier (-k) t • f t)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [f, Function.comp_apply]
    rw [P.symm_apply_apply z, show UnitAddTorus.mFourier (-m) z = fourier (-k) (P z) by
      simp [UnitAddTorus.mFourier, m, P]]
  have hnorm_m : ‖WithLp.toLp 2 (fun i : Fin 1 ↦ (m i : ℝ))‖ = |(k : ℝ)| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [m, Real.sqrt_sq_eq_abs]
  rw [hcoeff, ← hnorm_m]
  exact hC m

end TorusWitnesses

end MeasureTheory
