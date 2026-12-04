module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Statistics.HighDimensional.RestrictedCurvature

import PaperLib.Probability.Moments.GaussianVectorNorm
import PaperLib.Probability.RandomMatrix.GordonSmoothComparison
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Bases

/-!
# Gaussian Shell Tail Bounds via Gordon Comparison and Borell–TIS Concentration

Finite-shell lower and upper deviation bounds and countable dense approximation for standard
Gaussian design matrices `stdGaussianMatrix N d` acting on Covariance-whitened directions
`S = CFC.sqrt Cov`.

## Main declarations

* `ProbabilityTheory.stdGaussianMatrix_lower_shell_tail`: Borell–TIS + Gordon min-max finite-shell
  lower tail bound for `(1 / √N) * ‖G (S v)‖ < lo`.
* `ProbabilityTheory.stdGaussianMatrix_upper_shell_tail`: Borell–TIS + Gordon min-max finite-shell
  upper tail bound for `hi < (1 / √N) * ‖G (S v)‖`.
* `ProbabilityTheory.stdGaussianMatrix_shell_measure_le_of_finite`: separable dense approximation
  lifting finite-shell probability bounds to the continuous shell `{v | ‖S v‖ = 1 ∧ ‖v‖₁ ≤ r}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace ProbabilityTheory

section ShellHelpers

private lemma mul_inf'_of_nonneg {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    c * s.inf' hs f = s.inf' hs (fun a ↦ c * f a) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' hs _ fun a ha ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le f ha) hc
  · obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' hs f
    calc (s.inf' hs fun a ↦ c * f a)
        ≤ c * f a₀ := Finset.inf'_le (fun a ↦ c * f a) ha₀
      _ = c * s.inf' hs f := by rw [hmin]

private lemma mul_sup'_of_nonneg {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    c * s.sup' hs f = s.sup' hs (fun a ↦ c * f a) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
    calc c * s.sup' hs f
        = c * f a₀ := by rw [hmax]
      _ ≤ s.sup' hs fun a ↦ c * f a := Finset.le_sup' (fun a ↦ c * f a) ha₀
  · exact Finset.sup'_le hs _ fun a ha ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f ha) hc

private lemma exists_fin_indexing {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    ∃ (n : ℕ) (_ : 0 < n) (f : Fin n → α), (∀ i, f i ∈ s) ∧ (∀ x ∈ s, ∃ i, f i = x) := by
  classical
  let e : { x // x ∈ s } ≃ Fin (Fintype.card { x // x ∈ s }) := Fintype.equivFin { x // x ∈ s }
  have hcard : 0 < Fintype.card { x // x ∈ s } := by
    rw [Fintype.card_coe]; exact hs.card_pos
  refine ⟨Fintype.card { x // x ∈ s }, hcard, fun i ↦ (e.symm i).1, fun i ↦ (e.symm i).2,
    fun x hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩

private lemma inf'_univ_fin_eq_neg_sup'_fin {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f) =
      -(Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ -f i) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ -f i)
    have hle := Finset.inf'_le f (Finset.mem_univ i₀)
    linarith
  · refine Finset.le_inf' hne _ fun i _ ↦ ?_
    have hle := Finset.le_sup' (fun j ↦ -f j) (Finset.mem_univ i)
    linarith

private lemma sup'_fin_indexing_eq {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {n : ℕ} (hn : 0 < n) (f : Fin n → α)
    (hmem : ∀ i, f i ∈ s) (hsurj : ∀ x ∈ s, ∃ i, f i = x) (g : α → ℝ) :
    (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ g (f i)) = s.sup' hs g := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' g (hmem i)
  · exact Finset.sup'_le _ _ fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hsurj x hx
      exact Finset.le_sup' (fun i ↦ g (f i)) (Finset.mem_univ i)

private lemma inf'_fin_indexing_eq_neg_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {n : ℕ} (hn : 0 < n) (f : Fin n → α)
    (hmem : ∀ i, f i ∈ s) (hsurj : ∀ x ∈ s, ∃ i, f i = x) (g : α → ℝ) :
    (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ g (f i)) =
      -(s.sup' hs fun x ↦ -g x) := by
  rw [inf'_univ_fin_eq_neg_sup'_fin hn, sup'_fin_indexing_eq hs hn f hmem hsurj (fun x ↦ -g x)]

private lemma isSubgaussianVec_id_stdGaussian (ι : Type*) [Fintype ι] :
    IsSubgaussianVec (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 1
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let μπ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hind : iIndepFun (fun i : ι ↦ fun x : ι → ℝ ↦ x i) μπ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hsg_pi : ∀ i : ι, HasSubgaussianMGF (fun x : ι → ℝ ↦ x i) 1 μπ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · exact (hmp.integrable_comp (integrable_exp_mul_gaussianReal t).aestronglyMeasurable).mpr
        (integrable_exp_mul_gaussianReal t)
    · have hmgf : mgf (fun x : ι → ℝ ↦ x i) μπ t = mgf id (gaussianReal 0 1) t := by
        have hf : Continuous (fun y : ℝ ↦ Real.exp (t * y)) := by fun_prop
        rw [mgf, mgf, ← hmp.map_eq]
        exact (integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)).symm
      rw [hmgf, mgf_id_gaussianReal]
      simp
  have hvec_pi : IsSubgaussianVec (fun x : ι → ℝ ↦ WithLp.toLp 2 x) 1 μπ :=
    isSubgaussianVec_euclideanSpace_of_iIndepFun hind hsg_pi
  have hmp_toLp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) μπ
      (stdGaussian (EuclideanSpace ℝ ι)) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  rw [isSubgaussianVec_iff] at hvec_pi ⊢
  intro u
  have hu := hvec_pi u
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · exact (hmp_toLp.integrable_comp ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable)).mp
      (hu.integrable_exp_mul t)
  · rw [mgf]
    change ∫ x : EuclideanSpace ℝ ι, Real.exp (t * ⟪u, x⟫_ℝ) ∂(stdGaussian (EuclideanSpace ℝ ι)) ≤ _
    rw [← hmp_toLp.map_eq, integral_map hmp_toLp.measurable.aemeasurable (by
      rw [hmp_toLp.map_eq]
      exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).aestronglyMeasurable)]
    exact hu.mgf_le t

private lemma hasSubgaussianMGF_inner_stdGaussian {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) {c : ℝ≥0} (hc : ‖u‖ ^ 2 ≤ (c : ℝ)) :
    HasSubgaussianMGF (fun g : EuclideanSpace ℝ ι ↦ ⟪u, g⟫_ℝ) c
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hbase := (isSubgaussianVec_id_stdGaussian ι).hasSubgaussianMGF_inner u
  rw [mul_one] at hbase
  have hle : ‖u‖₊ ^ 2 ≤ c := by
    change ((‖u‖₊ ^ 2 : ℝ≥0) : ℝ) ≤ (c : ℝ)
    simpa [coe_nnNorm] using hc
  exact hbase.mono hle

private lemma norm_sqrt_single_sq {d : ℕ} {Cov : Matrix (Fin d) (Fin d) ℝ}
    (hCov : Cov.PosSemidef) (j : Fin d) :
    ‖(CFC.sqrt Cov).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 = Cov j j := by
  have hsingle : EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 (Pi.single j (1 : ℝ)) := rfl
  rw [hsingle, ← Matrix.dotProduct_mulVec_eq_norm_sq_sqrt hCov]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private lemma integral_sup'_abs_inner_sqrt_le {d : ℕ} (hd : 2 ≤ d)
    {Cov : Matrix (Fin d) (Fin d) ℝ} (hCov : Cov.PosSemidef) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hdiag : ∀ j : Fin d, Cov j j ≤ ζ) :
    let S := CFC.sqrt Cov
    let col : Fin d → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ S.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))
    ∫ h : EuclideanSpace ℝ (Fin d),
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |⟪col j, h⟫_ℝ|)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      2 * Real.sqrt (ζ * Real.log d) := by
  intro S col
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hsub : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      HasSubgaussianMGF (fun h : EuclideanSpace ℝ (Fin d) ↦ ⟪col j, h⟫_ℝ) ζ.toNNReal
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun j _ ↦ by
    refine hasSubgaussianMGF_inner_stdGaussian (col j) ?_
    rw [norm_sqrt_single_sq hCov j, Real.coe_toNNReal ζ hζ]
    exact hdiag j
  have hint := integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF Finset.univ_nonempty hsub
  refine hint.trans ?_
  rw [Real.coe_toNNReal ζ hζ, Finset.card_univ, Fintype.card_fin]
  have hlog2d : Real.log (2 * (d : ℝ)) ≤ 2 * Real.log d := by
    have hle : 2 * (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    calc Real.log (2 * (d : ℝ))
        ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log d := by rw [Real.log_pow]; norm_num
  have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  calc Real.sqrt (2 * ζ * Real.log (2 * (d : ℝ)))
      ≤ Real.sqrt (2 * ζ * (2 * Real.log d)) := by gcongr
    _ = Real.sqrt (4 * (ζ * Real.log d)) := by ring_nf
    _ = 2 * Real.sqrt (ζ * Real.log d) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

private lemma gordon_diff_sq_identity {N d : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin d))
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (w₁ w₂ : EuclideanSpace ℝ (Fin N)) :
    let A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) →
        EuclideanSpace ℝ (Fin N × Fin d) :=
      fun u w ↦ WithLp.toLp 2 fun p : Fin N × Fin d ↦ w p.1 * u p.2
    let B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) →
        EuclideanSpace ℝ (Fin N ⊕ Fin d) :=
      fun u w ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ w i) (fun k ↦ u k))
    ‖B u₁ w₁ - B u₂ w₂‖ ^ 2 - ‖A u₁ w₁ - A u₂ w₂‖ ^ 2 =
      2 * (1 - ⟪u₁, u₂⟫_ℝ) * (1 - ⟪w₁, w₂⟫_ℝ) := by
  intro A B
  have hnorm_d (u : EuclideanSpace ℝ (Fin d)) : ∑ k : Fin d, (u k) ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hnorm_N (w : EuclideanSpace ℝ (Fin N)) : ∑ i : Fin N, (w i) ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hinner_d : ∑ k : Fin d, u₁ k * u₂ k = ⟪u₁, u₂⟫_ℝ := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hinner_N : ∑ i : Fin N, w₁ i * w₂ i = ⟪w₁, w₂⟫_ℝ := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hA : ‖A u₁ w₁ - A u₂ w₂‖ ^ 2 =
      ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 - 2 * ⟪w₁, w₂⟫_ℝ * ⟪u₁, u₂⟫_ℝ := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, A, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
    have hexp (i : Fin N) (k : Fin d) :
        (w₁ i * u₁ k - w₂ i * u₂ k) ^ 2 =
          (w₁ i) ^ 2 * (u₁ k) ^ 2 + (w₂ i) ^ 2 * (u₂ k) ^ 2 -
            2 * ((w₁ i * w₂ i) * (u₁ k * u₂ k)) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin N, ∑ k : Fin d, (w₁ i) ^ 2 * (u₁ k) ^ 2 = ‖w₁‖ ^ 2 * ‖u₁‖ ^ 2 := by
      rw [← Finset.sum_mul_sum, hnorm_N, hnorm_d]
    have h2 : ∑ i : Fin N, ∑ k : Fin d, (w₂ i) ^ 2 * (u₂ k) ^ 2 = ‖w₂‖ ^ 2 * ‖u₂‖ ^ 2 := by
      rw [← Finset.sum_mul_sum, hnorm_N, hnorm_d]
    have h3 : ∑ i : Fin N, ∑ k : Fin d, 2 * ((w₁ i * w₂ i) * (u₁ k * u₂ k)) =
        2 * (⟪w₁, w₂⟫_ℝ * ⟪u₁, u₂⟫_ℝ) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hinner_N, hinner_d]
    rw [h1, h2, h3, hu₁, hu₂, one_pow, mul_one, mul_one]; ring
  have hB : ‖B u₁ w₁ - B u₂ w₂‖ ^ 2 =
      ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 - 2 * ⟪w₁, w₂⟫_ℝ + 2 - 2 * ⟪u₁, u₂⟫_ℝ := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, B, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    have hN : ∑ i : Fin N, (w₁ i - w₂ i) ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 - 2 * ⟪w₁, w₂⟫_ℝ := by
      have hexp (i : Fin N) : (w₁ i - w₂ i) ^ 2 = (w₁ i) ^ 2 + (w₂ i) ^ 2 - 2 * (w₁ i * w₂ i) := by
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm_N,
        hinner_N]
    have hd' : ∑ k : Fin d, (u₁ k - u₂ k) ^ 2 = 2 - 2 * ⟪u₁, u₂⟫_ℝ := by
      have hexp (k : Fin d) : (u₁ k - u₂ k) ^ 2 = (u₁ k) ^ 2 + (u₂ k) ^ 2 - 2 * (u₁ k * u₂ k) := by
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm_d,
        hu₁, hu₂, one_pow, hinner_d]
      ring
    rw [hN, hd']; ring
  rw [hB, hA]; ring

private lemma inf'_sup'_add_sep {I J : Type*}
    (sI : Finset I) (hsI : sI.Nonempty) (sJ : Finset J) (hsJ : sJ.Nonempty)
    (f : I → ℝ) (g : J → ℝ) :
    (sI.inf' hsI fun i ↦ sJ.sup' hsJ fun j ↦ g j + f i) = sJ.sup' hsJ g + sI.inf' hsI f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hsI f
    refine (Finset.inf'_le (fun i ↦ sJ.sup' hsJ fun j ↦ g j + f i) hi₀).trans ?_
    obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hsJ (fun j ↦ g j + f i₀)
    have hgj := Finset.le_sup' g hj₀
    linarith
  · refine Finset.le_inf' hsI _ fun i hi ↦ ?_
    obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hsJ g
    have hfi := Finset.inf'_le f hi
    have hsup := Finset.le_sup' (fun j ↦ g j + f i) hj₀
    linarith

private lemma sup'_univ_prod_add_sep {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (f : I → ℝ) (g : J → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun p : I × J ↦ g p.2 + f p.1) =
      Finset.univ.sup' Finset.univ_nonempty g + Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    exact add_le_add (Finset.le_sup' g (Finset.mem_univ p.2))
      (Finset.le_sup' f (Finset.mem_univ p.1))
  · obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty) f
    obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset J).Nonempty) g
    have hmax := Finset.le_sup' (fun p : I × J ↦ g p.2 + f p.1) (Finset.mem_univ (i₀, j₀))
    linarith

private lemma integral_sum_sumType_stdGaussian {N d : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : Integrable F (stdGaussian (EuclideanSpace ℝ (Fin N))))
    (hG : Integrable G (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ z : EuclideanSpace ℝ (Fin N ⊕ Fin d),
        (F (WithLp.toLp 2 (z.ofLp ∘ Sum.inl)) + G (WithLp.toLp 2 (z.ofLp ∘ Sum.inr)))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d))) =
      (∫ x, F x ∂(stdGaussian (EuclideanSpace ℝ (Fin N)))) +
        (∫ y, G y ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  let μN := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let μd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let μπ := Measure.pi fun _ : Fin N ⊕ Fin d ↦ gaussianReal 0 1
  have hmp_split : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin d ↦ ℝ)) μπ (μN.prod μd) :=
    measurePreserving_sumPiEquivProdPi fun _ ↦ gaussianReal 0 1
  have hmpN : MeasurePreserving (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) μN
      (stdGaussian (EuclideanSpace ℝ (Fin N))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hmpd : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) μd
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hmp_std : MeasurePreserving (WithLp.toLp 2 : (Fin N ⊕ Fin d → ℝ) → _) μπ
      (stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  let projL : EuclideanSpace ℝ (Fin N ⊕ Fin d) → EuclideanSpace ℝ (Fin N) :=
    fun z ↦ WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
  let projR : EuclideanSpace ℝ (Fin N ⊕ Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
  have hmpL : MeasurePreserving projL (stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d)))
      (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    refine ⟨by fun_prop, ?_⟩
    have hpiL : MeasurePreserving (fun z : Fin N ⊕ Fin d → ℝ ↦ z ∘ Sum.inl) μπ μN :=
      (MeasureTheory.measurePreserving_fst (μ := μN) (ν := μd)).comp hmp_split
    have hcomp : projL ∘ (WithLp.toLp 2 : (Fin N ⊕ Fin d → ℝ) → _) =
        (WithLp.toLp 2 : (Fin N → ℝ) → _) ∘ (fun z : Fin N ⊕ Fin d → ℝ ↦ z ∘ Sum.inl) := rfl
    rw [← hmp_std.map_eq, Measure.map_map (by fun_prop) hmp_std.measurable, hcomp,
      ← Measure.map_map hmpN.measurable (by fun_prop), hpiL.map_eq, hmpN.map_eq]
  have hmpR : MeasurePreserving projR (stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d)))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨by fun_prop, ?_⟩
    have hpiR : MeasurePreserving (fun z : Fin N ⊕ Fin d → ℝ ↦ z ∘ Sum.inr) μπ μd :=
      (MeasureTheory.measurePreserving_snd (μ := μN) (ν := μd)).comp hmp_split
    have hcomp : projR ∘ (WithLp.toLp 2 : (Fin N ⊕ Fin d → ℝ) → _) =
        (WithLp.toLp 2 : (Fin d → ℝ) → _) ∘ (fun z : Fin N ⊕ Fin d → ℝ ↦ z ∘ Sum.inr) := rfl
    rw [← hmp_std.map_eq, Measure.map_map (by fun_prop) hmp_std.measurable, hcomp,
      ← Measure.map_map hmpd.measurable (by fun_prop), hpiR.map_eq, hmpd.map_eq]
  have hFL : Integrable (fun z ↦ F (projL z)) (stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d))) :=
    (hmpL.integrable_comp hF.aestronglyMeasurable).mpr hF
  have hGR : Integrable (fun z ↦ G (projR z)) (stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d))) :=
    (hmpR.integrable_comp hG.aestronglyMeasurable).mpr hG
  change ∫ z, (F (projL z) + G (projR z)) ∂(stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d))) = _
  rw [integral_add hFL hGR]
  have hintL : ∫ z, F (projL z) ∂(stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d))) =
      ∫ x, F x ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    rw [← hmpL.map_eq]
    exact (integral_map hmpL.measurable.aemeasurable
      (by rw [hmpL.map_eq]; exact hF.aestronglyMeasurable)).symm
  have hintR : ∫ z, G (projR z) ∂(stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d))) =
      ∫ y, G y ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← hmpR.map_eq]
    exact (integral_map hmpR.measurable.aemeasurable
      (by rw [hmpR.map_eq]; exact hG.aestronglyMeasurable)).symm
  rw [hintL, hintR]

private lemma integrable_sup'_inner_stdGaussian {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (hs : s.Nonempty) (u : κ → EuclideanSpace ℝ ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ s.sup' hs fun k ↦ ⟪u k, x⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hsg : ∀ k ∈ s, HasSubgaussianMGF (fun x : EuclideanSpace ℝ ι ↦ ⟪u k, x⟫_ℝ)
      (s.sup' hs fun m ↦ ‖u m‖₊ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) := fun k hk ↦
    hasSubgaussianMGF_inner_stdGaussian (u k) <| by
      have hle := Finset.le_sup' (fun m ↦ ‖u m‖₊ ^ 2) hk
      change (‖u k‖ ^ 2 : ℝ) ≤ ((s.sup' hs fun m ↦ ‖u m‖₊ ^ 2 : ℝ≥0) : ℝ)
      simpa [coe_nnNorm] using NNReal.coe_le_coe.mpr hle
  exact integrable_sup'_of_hasSubgaussianMGF hs hsg

private lemma sup'_inner_sub_cov_bound {N d : ℕ} (hd : 2 ≤ d)
    {Cov : Matrix (Fin d) (Fin d) ℝ} (hCov : Cov.PosSemidef)
    {ζ r : ℝ} (hζ : 0 ≤ ζ) (hr : 0 ≤ r) (hdiag : ∀ j : Fin d, Cov j j ≤ ζ)
    (I : Finset (EuclideanSpace ℝ (Fin d))) (hI : I.Nonempty)
    (hIr : ∀ v ∈ I, PaperLib.Matrix.vecL1Norm v.ofLp ≤ r) (hN : 1 ≤ N) :
    let S := CFC.sqrt Cov
    let ε₀ := Real.sqrt (ζ * (Real.log d / N))
    (∫ h : EuclideanSpace ℝ (Fin d),
        I.sup' hI (fun v ↦ ⟪-S.toEuclideanLin v, h⟫_ℝ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      2 * ε₀ * r * Real.sqrt N) ∧
    (∫ h : EuclideanSpace ℝ (Fin d),
        I.sup' hI (fun v ↦ ⟪S.toEuclideanLin v, h⟫_ℝ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      2 * ε₀ * r * Real.sqrt N) := by
  intro S ε₀
  have hne_d : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let col : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ S.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))
  have hcol_int := integral_sup'_abs_inner_sqrt_le hd hCov hζ hdiag
  have hsup_le_col (s : ℝ) (hs : s = 1 ∨ s = -1) (v : EuclideanSpace ℝ (Fin d)) (hv : v ∈ I)
      (h : EuclideanSpace ℝ (Fin d)) :
      ⟪s • S.toEuclideanLin v, h⟫_ℝ ≤
        r * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |⟪col j, h⟫_ℝ|) := by
    have hdecomp : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hSv : S.toEuclideanLin v = ∑ j : Fin d, v j • col j := by
      conv_lhs => rw [hdecomp]
      simp [map_sum, map_smul, col]
    have hinner : ⟪s • S.toEuclideanLin v, h⟫_ℝ = ∑ j : Fin d, (s * v j) * ⟪col j, h⟫_ℝ := by
      rw [hSv, Finset.smul_sum, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, real_inner_smul_left]
    have hM_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j ↦ |⟪col j, h⟫_ℝ|) :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |⟪col j, h⟫_ℝ|) (Finset.mem_univ ⟨0, by omega⟩))
    calc ⟪s • S.toEuclideanLin v, h⟫_ℝ
        ≤ ∑ j : Fin d, |s * v j| * |⟪col j, h⟫_ℝ| := by
          rw [hinner]
          exact Finset.sum_le_sum fun j _ ↦ by rw [← abs_mul]; exact le_abs_self _
      _ = ∑ j : Fin d, |v j| * |⟪col j, h⟫_ℝ| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
          rw [abs_mul, hs_abs, one_mul]
      _ ≤ ∑ j : Fin d, |v j| *
            Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j' ↦ |⟪col j', h⟫_ℝ|) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j' ↦ |⟪col j', h⟫_ℝ|) (Finset.mem_univ j)) (abs_nonneg _)
      _ = PaperLib.Matrix.vecL1Norm v.ofLp *
            Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j' ↦ |⟪col j', h⟫_ℝ|) := by
          rw [← Finset.sum_mul, PaperLib.Matrix.vecL1Norm_def]
      _ ≤ r * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j' ↦ |⟪col j', h⟫_ℝ|) :=
          mul_le_mul_of_nonneg_right (hIr v hv) hM_nn
  have hcol_sg : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      HasSubgaussianMGF (fun h : EuclideanSpace ℝ (Fin d) ↦ ⟪col j, h⟫_ℝ) ζ.toNNReal
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun j _ ↦ by
    refine hasSubgaussianMGF_inner_stdGaussian (col j) ?_
    rw [norm_sqrt_single_sq hCov j, Real.coe_toNNReal ζ hζ]
    exact hdiag j
  have hcol_intg := integrable_sup'_abs_of_hasSubgaussianMGF
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hcol_sg
  have hsqrt_id : 2 * ε₀ * r * Real.sqrt N = r * (2 * Real.sqrt (ζ * Real.log d)) := by
    have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    calc 2 * Real.sqrt (ζ * (Real.log d / N)) * r * Real.sqrt N
        = r * (2 * (Real.sqrt ((ζ * Real.log d) / N) * Real.sqrt N)) := by
          rw [mul_div_assoc]; ring
      _ = r * (2 * Real.sqrt (((ζ * Real.log d) / N) * N)) := by
          rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hζ hlog_nn) hNpos.le)]
      _ = r * (2 * Real.sqrt (ζ * Real.log d)) := by
          rw [div_mul_cancel₀ _ hNpos.ne']
  constructor
  · have hintL := integrable_sup'_inner_stdGaussian I hI (fun v ↦ -S.toEuclideanLin v)
    calc ∫ h, I.sup' hI (fun v ↦ ⟪-S.toEuclideanLin v, h⟫_ℝ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        ≤ ∫ h, r * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |⟪col j, h⟫_ℝ|)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          refine integral_mono hintL (hcol_intg.const_mul r) fun h ↦ ?_
          exact Finset.sup'_le hI _ fun v hv ↦ by
            simpa only [neg_one_smul] using hsup_le_col (-1) (Or.inr rfl) v hv h
      _ = r * ∫ h, Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |⟪col j, h⟫_ℝ|)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := integral_const_mul _ _
      _ ≤ r * (2 * Real.sqrt (ζ * Real.log d)) := mul_le_mul_of_nonneg_left hcol_int hr
      _ = 2 * ε₀ * r * Real.sqrt N := hsqrt_id.symm
  · have hintR := integrable_sup'_inner_stdGaussian I hI (fun v ↦ S.toEuclideanLin v)
    calc ∫ h, I.sup' hI (fun v ↦ ⟪S.toEuclideanLin v, h⟫_ℝ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        ≤ ∫ h, r * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |⟪col j, h⟫_ℝ|)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          refine integral_mono hintR (hcol_intg.const_mul r) fun h ↦ ?_
          exact Finset.sup'_le hI _ fun v hv ↦ by
            simpa only [one_smul] using hsup_le_col 1 (Or.inl rfl) v hv h
      _ = r * ∫ h, Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |⟪col j, h⟫_ℝ|)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := integral_const_mul _ _
      _ ≤ r * (2 * Real.sqrt (ζ * Real.log d)) := mul_le_mul_of_nonneg_left hcol_int hr
      _ = 2 * ε₀ * r * Real.sqrt N := hsqrt_id.symm

private lemma exp_borell_tis_le {N : ℕ} {δ : ℝ} (hN : 1 ≤ N) :
    Real.exp (-δ ^ 2 / (2 * ((NNReal.pi : ℝ) ^ 2 / 4 * ((1 / Real.sqrt N : ℝ) ^ 2)))) ≤
      Real.exp (-(N : ℝ) * δ ^ 2 / 5) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpi_pos : (0 : ℝ) < (NNReal.pi : ℝ) := Real.pi_pos
  have hpi_sq : (NNReal.pi : ℝ) ^ 2 < 10 := by
    have hpi : (NNReal.pi : ℝ) < 3.15 := by simpa using Real.pi_lt_d2
    nlinarith [NNReal.coe_nonneg NNReal.pi]
  have hden : 2 * ((NNReal.pi : ℝ) ^ 2 / 4 * ((1 / Real.sqrt N : ℝ) ^ 2)) =
      (NNReal.pi : ℝ) ^ 2 / (2 * N) := by
    rw [one_div_pow, Real.sq_sqrt hNpos.le]
    ring
  have hfrac : (N : ℝ) * δ ^ 2 / 5 ≤ δ ^ 2 / ((NNReal.pi : ℝ) ^ 2 / (2 * N)) := by
    rw [div_div_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hNpos.le (sq_nonneg δ)]
  rw [hden, neg_div]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma inner_prodEuc_mul_eq {N d : ℕ} (G : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin N)) :
    ⟪WithLp.toLp 2 (fun p : Fin N × Fin d ↦ w p.1 * y p.2),
        WithLp.toLp 2 (fun p : Fin N × Fin d ↦ G p.1 p.2)⟫_ℝ =
      ⟪w, G.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fintype.sum_prod_type, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma norm_rankOne_prod_le_one {N d : ℕ}
    {w : EuclideanSpace ℝ (Fin N)} (hw : ‖w‖ ≤ 1)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = 1) :
    ‖WithLp.toLp 2 (fun p : Fin N × Fin d ↦ w p.1 * y p.2)‖ ≤ 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_one.mpr ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  have hfac (i : Fin N) (k : Fin d) : (w i * y k) ^ 2 = (w i) ^ 2 * (y k) ^ 2 := by ring
  simp_rw [hfac, ← Finset.sum_mul_sum]
  have hy_sq : ∑ k : Fin d, (y k) ^ 2 = 1 := by
    have hsq : ‖y‖ ^ 2 = ∑ k : Fin d, (y k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [← hsq, hy, one_pow]
  have hw_sq : ∑ i : Fin N, (w i) ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hy_sq, mul_one, hw_sq]
  nlinarith [norm_nonneg w]

end ShellHelpers

section PublicShellTails

/-- **Finite-shell lower tail bound**: for a finite nonempty set `I ⊂ {v : ‖S v‖ = 1, ‖v‖₁ ≤ r}`
with `S = CFC.sqrt Cov`, `N ≥ 4`, and margin `lo + δ ≤ 199/250 - 2 ε₀ r`, the probability under
`stdGaussianMatrix N d` that some `v ∈ I` satisfies `(1 / √N) * ‖G (S v)‖ < lo` is at most
`exp(-N δ² / 5)`. -/
theorem stdGaussianMatrix_lower_shell_tail {N d : ℕ} (hd : 2 ≤ d) (hN : 4 ≤ N)
    {Cov : Matrix (Fin d) (Fin d) ℝ} (hCov : Cov.PosSemidef)
    {ζ r lo δ : ℝ} (hζ : 0 ≤ ζ) (hr : 0 ≤ r) (hdiag : ∀ j : Fin d, Cov j j ≤ ζ)
    (hδ : 0 < δ) (hmargin : lo + δ ≤ 199 / 250 - 2 * Real.sqrt (ζ * (Real.log d / N)) * r)
    (I : Finset (EuclideanSpace ℝ (Fin d))) (hI : I.Nonempty)
    (hInorm : ∀ v ∈ I, ‖(CFC.sqrt Cov).toEuclideanLin v‖ = 1)
    (hIr : ∀ v ∈ I, PaperLib.Matrix.vecL1Norm v.ofLp ≤ r) :
    (TauCeti.Probability.stdGaussianMatrix N d)
      { G : Matrix (Fin N) (Fin d) ℝ |
        ∃ v ∈ I, (1 / Real.sqrt N) * ‖G.toEuclideanLin ((CFC.sqrt Cov).toEuclideanLin v)‖ < lo } ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) * δ ^ 2 / 5)) := by
  classical
  let S := CFC.sqrt Cov
  let ε₀ := Real.sqrt (ζ * (Real.log d / N))
  have hNpos : (0 : ℝ) < N := by positivity
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  obtain ⟨Nw, hNw, hNw_sub, hNw_cov, _⟩ :=
    exists_finset_isCover_closedBall_card_le N (ε := (1 / 200 : ℝ≥0)) (by norm_num)
  obtain ⟨nI, hnI, vfn, hvfn_mem, hvfn_surj⟩ := exists_fin_indexing I hI
  obtain ⟨nNw, hnNw, wfn, hwfn_mem, hwfn_surj⟩ := exists_fin_indexing Nw hNw
  have hneI : Nonempty (Fin nI) := ⟨⟨0, hnI⟩⟩
  have hneNw : Nonempty (Fin nNw) := ⟨⟨0, hnNw⟩⟩
  let Af : Fin nI → Fin nNw → EuclideanSpace ℝ (Fin N × Fin d) := fun i j ↦
    WithLp.toLp 2 fun p : Fin N × Fin d ↦ (wfn j) p.1 * (S.toEuclideanLin (vfn i)) p.2
  let Bf : Fin nI → Fin nNw → EuclideanSpace ℝ (Fin N ⊕ Fin d) := fun i j ↦
    WithLp.toLp 2 (Sum.elim (fun r' ↦ (wfn j) r') (fun k ↦ (S.toEuclideanLin (vfn i)) k))
  let Af_s : Fin nI → Fin nNw → EuclideanSpace ℝ (Fin N × Fin d) :=
    fun i j ↦ (1 / Real.sqrt N) • Af i j
  let Φ : EuclideanSpace ℝ (Fin N × Fin d) → ℝ := fun g ↦
    Finset.univ.inf' Finset.univ_nonempty fun i : Fin nI ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin nNw ↦ ⟪Af_s i j, g⟫_ℝ
  let toEuc : Matrix (Fin N) (Fin d) ℝ → EuclideanSpace ℝ (Fin N × Fin d) :=
    fun G ↦ WithLp.toLp 2 fun p : Fin N × Fin d ↦ G p.1 p.2
  have hΦ_eq (g : EuclideanSpace ℝ (Fin N × Fin d)) :
      Φ g = (1 / Real.sqrt N) * Finset.univ.inf' Finset.univ_nonempty fun i : Fin nI ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin nNw ↦ ⟪Af i j, g⟫_ℝ := by
    rw [mul_inf'_of_nonneg Finset.univ Finset.univ_nonempty (by positivity)]
    refine congrArg (Finset.inf' Finset.univ Finset.univ_nonempty) (funext fun i ↦ ?_)
    rw [mul_sup'_of_nonneg Finset.univ Finset.univ_nonempty (by positivity)]
    refine congrArg (Finset.sup' Finset.univ Finset.univ_nonempty) (funext fun j ↦ ?_)
    dsimp [Af_s]; rw [real_inner_smul_left]
  have hsub :
      { G : Matrix (Fin N) (Fin d) ℝ |
        ∃ v ∈ I, (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ < lo } ⊆
        { G : Matrix (Fin N) (Fin d) ℝ | Φ (toEuc G) ≤ lo } := by
    intro G ⟨v, hv, hlt⟩
    obtain ⟨i₀, rfl⟩ := hvfn_surj v hv
    change Φ (toEuc G) ≤ lo
    rw [hΦ_eq]
    have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin nI ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin nNw ↦ ⟪Af i j, toEuc G⟫_ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin nNw ↦ ⟪Af i₀ j, toEuc G⟫_ℝ :=
      Finset.inf'_le (fun i : Fin nI ↦ Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin nNw ↦ ⟪Af i j, toEuc G⟫_ℝ) (Finset.mem_univ i₀)
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin nNw ↦
        ⟪Af i₀ j, toEuc G⟫_ℝ) ≤ ‖G.toEuclideanLin (S.toEuclideanLin (vfn i₀))‖ := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [show ⟪Af i₀ j, toEuc G⟫_ℝ = ⟪wfn j, G.toEuclideanLin (S.toEuclideanLin (vfn i₀))⟫_ℝ
        from inner_prodEuc_mul_eq G (S.toEuclideanLin (vfn i₀)) (wfn j)]
      have hw1 : ‖wfn j‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (hNw_sub (Finset.mem_coe.mpr (hwfn_mem j)))
      exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hw1)
    calc (1 / Real.sqrt N) * (Finset.univ.inf' Finset.univ_nonempty fun i : Fin nI ↦
            Finset.univ.sup' Finset.univ_nonempty fun j : Fin nNw ↦ ⟪Af i j, toEuc G⟫_ℝ)
        ≤ (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin (vfn i₀))‖ :=
          mul_le_mul_of_nonneg_left (hinf.trans hsup_le) (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt N)
      _ ≤ lo := hlt.le
  have hsame : ∀ i : Fin nI, ∀ j₁ j₂ : Fin nNw,
      ‖Bf i j₁ - Bf i j₂‖ ^ 2 ≤ ‖Af i j₁ - Af i j₂‖ ^ 2 := fun i j₁ j₂ ↦ by
    have hid := gordon_diff_sq_identity (S.toEuclideanLin (vfn i)) (S.toEuclideanLin (vfn i))
      (hInorm (vfn i) (hvfn_mem i)) (hInorm (vfn i) (hvfn_mem i)) (wfn j₁) (wfn j₂)
    have hin : ⟪S.toEuclideanLin (vfn i), S.toEuclideanLin (vfn i)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hInorm (vfn i) (hvfn_mem i), one_pow]
    rw [hin, sub_self, mul_zero, zero_mul, sub_eq_zero] at hid
    exact hid.le
  have hdiff : ∀ i₁ i₂ : Fin nI, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin nNw,
      ‖Af i₁ j₁ - Af i₂ j₂‖ ^ 2 ≤ ‖Bf i₁ j₁ - Bf i₂ j₂‖ ^ 2 := fun i₁ i₂ _ j₁ j₂ ↦ by
    have hid := gordon_diff_sq_identity (S.toEuclideanLin (vfn i₁)) (S.toEuclideanLin (vfn i₂))
      (hInorm (vfn i₁) (hvfn_mem i₁)) (hInorm (vfn i₂) (hvfn_mem i₂)) (wfn j₁) (wfn j₂)
    have h1 : 0 ≤ 1 - ⟪S.toEuclideanLin (vfn i₁), S.toEuclideanLin (vfn i₂)⟫_ℝ := by
      have hcs := real_inner_le_norm (S.toEuclideanLin (vfn i₁)) (S.toEuclideanLin (vfn i₂))
      rw [hInorm (vfn i₁) (hvfn_mem i₁), hInorm (vfn i₂) (hvfn_mem i₂), mul_one] at hcs
      linarith
    have h2 : 0 ≤ 1 - ⟪wfn j₁, wfn j₂⟫_ℝ := by
      have hw1 : ‖wfn j₁‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (hNw_sub (Finset.mem_coe.mpr (hwfn_mem j₁)))
      have hw2 : ‖wfn j₂‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (hNw_sub (Finset.mem_coe.mpr (hwfn_mem j₂)))
      have hcs := real_inner_le_norm (wfn j₁) (wfn j₂)
      nlinarith [norm_nonneg (wfn j₁), norm_nonneg (wfn j₂)]
    linarith [mul_nonneg (mul_nonneg zero_le_two h1) h2]
  have hcmp := gordon_minmax_inner_le Af Bf hsame hdiff
  have hB_sep (z : EuclideanSpace ℝ (Fin N ⊕ Fin d)) :
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin nI ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin nNw ↦ ⟪Bf i j, z⟫_ℝ) =
        (Nw.sup' hNw fun w ↦ ⟪w, WithLp.toLp 2 (z.ofLp ∘ Sum.inl)⟫_ℝ) +
          (-(I.sup' hI fun v ↦ ⟪-S.toEuclideanLin v, WithLp.toLp 2 (z.ofLp ∘ Sum.inr)⟫_ℝ)) := by
    have hsplit (i : Fin nI) (j : Fin nNw) : ⟪Bf i j, z⟫_ℝ =
        ⟪wfn j, WithLp.toLp 2 (z.ofLp ∘ Sum.inl)⟫_ℝ +
          ⟪S.toEuclideanLin (vfn i), WithLp.toLp 2 (z.ofLp ∘ Sum.inr)⟫_ℝ := by
      simp only [Bf, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr]
      rfl
    simp_rw [hsplit]
    rw [inf'_sup'_add_sep Finset.univ Finset.univ_nonempty Finset.univ Finset.univ_nonempty
      (fun i : Fin nI ↦ ⟪S.toEuclideanLin (vfn i), WithLp.toLp 2 (z.ofLp ∘ Sum.inr)⟫_ℝ)
      (fun j : Fin nNw ↦ ⟪wfn j, WithLp.toLp 2 (z.ofLp ∘ Sum.inl)⟫_ℝ)]
    exact congr_arg₂ (· + ·)
      (sup'_fin_indexing_eq hNw hnNw wfn hwfn_mem hwfn_surj
        (fun w ↦ ⟪w, WithLp.toLp 2 (z.ofLp ∘ Sum.inl)⟫_ℝ))
      ((inf'_fin_indexing_eq_neg_sup' hI hnI vfn hvfn_mem hvfn_surj
        (fun v ↦ ⟪S.toEuclideanLin v, WithLp.toLp 2 (z.ofLp ∘ Sum.inr)⟫_ℝ)).trans
        (by simp [inner_neg_left]))
  let FN : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Nw.sup' hNw fun w ↦ ⟪w, x⟫_ℝ
  let Gd : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ -(I.sup' hI fun v ↦ ⟪-S.toEuclideanLin v, y⟫_ℝ)
  have hFN_int : Integrable FN (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
    integrable_sup'_inner_stdGaussian Nw hNw id
  have hGd_int : Integrable Gd (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_sup'_inner_stdGaussian I hI (fun v ↦ -S.toEuclideanLin v)).neg
  have hB_eq : ∫ z, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin nI ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin nNw ↦ ⟪Bf i j, z⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d))) =
      (∫ x, FN x ∂(stdGaussian (EuclideanSpace ℝ (Fin N)))) +
        (∫ y, Gd y ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    simp_rw [hB_sep]
    exact integral_sum_sumType_stdGaussian FN Gd hFN_int hGd_int
  have hFN_lb : (199 / 250 : ℝ) * Real.sqrt N ≤
      ∫ x, FN x ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    have hpt (x : EuclideanSpace ℝ (Fin N)) : (199 / 200 : ℝ) * ‖x‖ ≤ FN x := by
      simpa only [FN, show (1 - ((1 / 200 : ℝ≥0) : ℝ)) = 199 / 200 by norm_num] using
        one_sub_mul_norm_le_sup'_inner_of_isCover_closedBall hNw hNw_cov x
    have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖)
        (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
      (isSubgaussianVec_id_stdGaussian (Fin N)).integrable_norm_euclideanSpace
    have hcm : (199 / 200 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖
          ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) =
        ∫ x : EuclideanSpace ℝ (Fin N), (199 / 200 : ℝ) * ‖x‖
          ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) :=
      (integral_const_mul (199 / 200) (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖)).symm
    have hint_lb : (199 / 200 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖
          ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) ≤
        ∫ x, FN x ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) :=
      hcm.trans_le (integral_mono (hnorm_int.const_mul (199 / 200)) hFN_int hpt)
    have hnorm4 := four_fifths_sqrt_le_integral_norm_stdGaussian (ι := Fin N) (by simp; omega)
    rw [Fintype.card_fin] at hnorm4
    calc (199 / 250 : ℝ) * Real.sqrt N
        = (199 / 200 : ℝ) * ((4 / 5 : ℝ) * Real.sqrt N) := by ring
      _ ≤ (199 / 200 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖
            ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) :=
          mul_le_mul_of_nonneg_left hnorm4 (by norm_num)
      _ ≤ ∫ x, FN x ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) := hint_lb
  have hGd_lb : -(2 * ε₀ * r * Real.sqrt N) ≤
      ∫ y, Gd y ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    dsimp [Gd]
    rw [integral_neg]
    linarith [(sup'_inner_sub_cov_bound (N := N) hd hCov hζ hr hdiag I hI hIr (by omega)).1]
  have hEPhi : 199 / 250 - 2 * ε₀ * r ≤
      ∫ g, Φ g ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) := by
    simp_rw [hΦ_eq]
    rw [integral_const_mul]
    have hA_lb : (199 / 250 - 2 * ε₀ * r) * Real.sqrt N ≤
        ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin nI ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin nNw ↦ ⟪Af i j, g⟫_ℝ)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) := by
      have : (199 / 250 - 2 * ε₀ * r) * Real.sqrt N ≤
          (∫ x, FN x ∂(stdGaussian (EuclideanSpace ℝ (Fin N)))) +
            (∫ y, Gd y ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by linarith
      exact this.trans (hB_eq.symm.le.trans hcmp)
    rw [one_div_mul_eq_div, le_div_iff₀ hsqrtN_pos]
    exact hA_lb.trans_eq (by ring)
  let σ : ℝ≥0 := ⟨1 / Real.sqrt N, by positivity⟩
  have hσ_bd : ∀ i : Fin nI, ∀ j : Fin nNw, ‖Af_s i j‖ ≤ (σ : ℝ) := fun i j ↦ by
    have hw1 : ‖wfn j‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (hNw_sub (Finset.mem_coe.mpr (hwfn_mem j)))
    have hAf_norm : ‖Af i j‖ ≤ 1 := norm_rankOne_prod_le_one hw1 (hInorm (vfn i) (hvfn_mem i))
    dsimp [Af_s, σ]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hAf_norm
  have hsg := (hasSubgaussianMGF_inf_sup_inner_sub_integral Af_s hσ_bd).neg
  let c : ℝ≥0 := NNReal.pi ^ 2 / 4 * σ ^ 2
  have hc_pos : 0 < c := by
    have hpi_pos : (0 : ℝ≥0) < NNReal.pi := by exact_mod_cast Real.pi_pos
    have hσ_pos : 0 < σ := by change (0 : ℝ) < 1 / Real.sqrt N; positivity
    positivity
  have htail := hsg.measure_ge_le_of_pos hc_pos hδ.le
  have hsub_g : { g : EuclideanSpace ℝ (Fin N × Fin d) | Φ g ≤ lo } ⊆
      { g : EuclideanSpace ℝ (Fin N × Fin d) |
        δ ≤ -(Φ g - ∫ y, Φ y ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d)))) } := by
    intro g hg
    change δ ≤ -(Φ g - ∫ y, Φ y ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))))
    have h1 : lo + δ ≤ ∫ y, Φ y ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) :=
      hmargin.trans hEPhi
    linarith [show Φ g ≤ lo from hg]
  have hmeas_g : MeasurableSet { g : EuclideanSpace ℝ (Fin N × Fin d) | Φ g ≤ lo } := by
    have hcont : Continuous Φ := Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix N d
  have hreal_le : (TauCeti.Probability.stdGaussianMatrix N d).real
      { G : Matrix (Fin N) (Fin d) ℝ |
        ∃ v ∈ I, (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ < lo } ≤
      Real.exp (-(N : ℝ) * δ ^ 2 / 5) := by
    calc (TauCeti.Probability.stdGaussianMatrix N d).real
          { G : Matrix (Fin N) (Fin d) ℝ |
            ∃ v ∈ I, (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ < lo }
        ≤ (TauCeti.Probability.stdGaussianMatrix N d).real
            { G : Matrix (Fin N) (Fin d) ℝ | Φ (toEuc G) ≤ lo } := measureReal_mono hsub
      _ = (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))).real
            { g : EuclideanSpace ℝ (Fin N × Fin d) | Φ g ≤ lo } := by
          change (TauCeti.Probability.stdGaussianMatrix N d).real
            (toEuc ⁻¹' { g | Φ g ≤ lo }) = _
          rw [Measure.real_def, hmp.measure_preimage hmeas_g.nullMeasurableSet, Measure.real_def]
      _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))).real
            { g | δ ≤ -(Φ g - ∫ y, Φ y ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d)))) } :=
          measureReal_mono hsub_g
      _ ≤ Real.exp (-δ ^ 2 / (2 * (c : ℝ))) := htail
      _ ≤ Real.exp (-(N : ℝ) * δ ^ 2 / 5) := by
          have hcoe : (c : ℝ) = (NNReal.pi : ℝ) ^ 2 / 4 * ((1 / Real.sqrt N : ℝ) ^ 2) := by
            simp only [c, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
            rfl
          rw [hcoe]
          exact exp_borell_tis_le (N := N) (δ := δ) (by omega)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (TauCeti.Probability.stdGaussianMatrix N d) _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Finite-shell upper tail bound**: for a finite nonempty set `I ⊂ {v : ‖S v‖ = 1, ‖v‖₁ ≤ r}`
with `S = CFC.sqrt Cov`, `N ≥ 1`, and margin `1 + 2 ε₀ r + δ ≤ (999/1000) hi`, the probability
under `stdGaussianMatrix N d` that some `v ∈ I` satisfies `hi < (1 / √N) * ‖G (S v)‖` is at most
`exp(-N δ² / 5)`. -/
theorem stdGaussianMatrix_upper_shell_tail {N d : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {Cov : Matrix (Fin d) (Fin d) ℝ} (hCov : Cov.PosSemidef)
    {ζ r hi δ : ℝ} (hζ : 0 ≤ ζ) (hr : 0 ≤ r) (hdiag : ∀ j : Fin d, Cov j j ≤ ζ)
    (hδ : 0 < δ)
    (hmargin : 1 + 2 * Real.sqrt (ζ * (Real.log d / N)) * r + δ ≤ (999 / 1000) * hi)
    (I : Finset (EuclideanSpace ℝ (Fin d))) (hI : I.Nonempty)
    (hInorm : ∀ v ∈ I, ‖(CFC.sqrt Cov).toEuclideanLin v‖ = 1)
    (hIr : ∀ v ∈ I, PaperLib.Matrix.vecL1Norm v.ofLp ≤ r) :
    (TauCeti.Probability.stdGaussianMatrix N d)
      { G : Matrix (Fin N) (Fin d) ℝ |
        ∃ v ∈ I, hi < (1 / Real.sqrt N) * ‖G.toEuclideanLin ((CFC.sqrt Cov).toEuclideanLin v)‖ } ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) * δ ^ 2 / 5)) := by
  classical
  let S := CFC.sqrt Cov
  let ε₀ := Real.sqrt (ζ * (Real.log d / N))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  obtain ⟨Nw, hNw, hNw_sub, hNw_cov, _⟩ :=
    exists_finset_isCover_closedBall_card_le N (ε := (1 / 1000 : ℝ≥0)) (by norm_num)
  obtain ⟨nI, hnI, vfn, hvfn_mem, hvfn_surj⟩ := exists_fin_indexing I hI
  obtain ⟨nNw, hnNw, wfn, hwfn_mem, hwfn_surj⟩ := exists_fin_indexing Nw hNw
  have hneI : Nonempty (Fin nI) := ⟨⟨0, hnI⟩⟩
  have hneNw : Nonempty (Fin nNw) := ⟨⟨0, hnNw⟩⟩
  let Af : Fin 1 → (Fin nI × Fin nNw) → EuclideanSpace ℝ (Fin N × Fin d) := fun _ p ↦
    WithLp.toLp 2 fun q : Fin N × Fin d ↦ (wfn p.2) q.1 * (S.toEuclideanLin (vfn p.1)) q.2
  let Bf : Fin 1 → (Fin nI × Fin nNw) → EuclideanSpace ℝ (Fin N ⊕ Fin d) := fun _ p ↦
    WithLp.toLp 2 (Sum.elim (fun i ↦ (wfn p.2) i) (fun k ↦ (S.toEuclideanLin (vfn p.1)) k))
  let Af_s : Fin 1 → (Fin nI × Fin nNw) → EuclideanSpace ℝ (Fin N × Fin d) :=
    fun i p ↦ (1 / Real.sqrt N) • Af i p
  let Ψ : EuclideanSpace ℝ (Fin N × Fin d) → ℝ := fun g ↦
    Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin nI × Fin nNw ↦ ⟪Af_s i p, g⟫_ℝ
  let toEuc : Matrix (Fin N) (Fin d) ℝ → EuclideanSpace ℝ (Fin N × Fin d) :=
    fun G ↦ WithLp.toLp 2 fun q : Fin N × Fin d ↦ G q.1 q.2
  have hΨ_eq (g : EuclideanSpace ℝ (Fin N × Fin d)) :
      Ψ g = (1 / Real.sqrt N) * Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin nI × Fin nNw ↦ ⟪Af i p, g⟫_ℝ := by
    rw [mul_inf'_of_nonneg Finset.univ Finset.univ_nonempty (by positivity)]
    refine congrArg (Finset.inf' Finset.univ Finset.univ_nonempty) (funext fun i ↦ ?_)
    rw [mul_sup'_of_nonneg Finset.univ Finset.univ_nonempty (by positivity)]
    refine congrArg (Finset.sup' Finset.univ Finset.univ_nonempty) (funext fun p ↦ ?_)
    dsimp [Af_s]; rw [real_inner_smul_left]
  have hsub :
      { G : Matrix (Fin N) (Fin d) ℝ |
        ∃ v ∈ I, hi < (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ } ⊆
        { G : Matrix (Fin N) (Fin d) ℝ | (999 / 1000 : ℝ) * hi ≤ Ψ (toEuc G) } := by
    intro G ⟨v, hv, hlt⟩
    obtain ⟨i₀, rfl⟩ := hvfn_surj v hv
    change (999 / 1000 : ℝ) * hi ≤ Ψ (toEuc G)
    have hnet := one_sub_mul_norm_le_sup'_inner_of_isCover_closedBall hNw hNw_cov
      (G.toEuclideanLin (S.toEuclideanLin (vfn i₀)))
    have h999 : (999 / 1000 : ℝ) * ‖G.toEuclideanLin (S.toEuclideanLin (vfn i₀))‖ ≤
        Nw.sup' hNw fun w ↦ ⟪w, G.toEuclideanLin (S.toEuclideanLin (vfn i₀))⟫_ℝ := by
      simpa only [show (1 - ((1 / 1000 : ℝ≥0) : ℝ)) = 999 / 1000 by norm_num] using hnet
    have hstep := mul_le_mul_of_nonneg_left h999 (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt N)
    have hsup_eq : (1 / Real.sqrt N) * Nw.sup' hNw
        (fun w ↦ ⟪w, G.toEuclideanLin (S.toEuclideanLin (vfn i₀))⟫_ℝ) ≤ Ψ (toEuc G) := by
      rw [← sup'_fin_indexing_eq hNw hnNw wfn hwfn_mem hwfn_surj,
        mul_sup'_of_nonneg Finset.univ Finset.univ_nonempty (by positivity)]
      refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hid : (1 / Real.sqrt N) * ⟪wfn j, G.toEuclideanLin (S.toEuclideanLin (vfn i₀))⟫_ℝ =
          ⟪Af_s 0 (i₀, j), toEuc G⟫_ℝ := by
        dsimp [Af_s]
        rw [real_inner_smul_left,
          show ⟪Af 0 (i₀, j), toEuc G⟫_ℝ =
              ⟪wfn j, G.toEuclideanLin (S.toEuclideanLin (vfn i₀))⟫_ℝ from
            inner_prodEuc_mul_eq G (S.toEuclideanLin (vfn i₀)) (wfn j)]
      rw [hid]
      dsimp [Ψ]
      have h0 : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 1 ↦
          Finset.univ.sup' Finset.univ_nonempty fun p : Fin nI × Fin nNw ↦
            ⟪Af_s i p, toEuc G⟫_ℝ) =
          Finset.univ.sup' Finset.univ_nonempty fun p : Fin nI × Fin nNw ↦
            ⟪Af_s 0 p, toEuc G⟫_ℝ := by simp
      rw [h0]
      exact Finset.le_sup' (fun p : Fin nI × Fin nNw ↦ ⟪Af_s 0 p, toEuc G⟫_ℝ)
        (Finset.mem_univ (i₀, j))
    have hlt' : (999 / 1000 : ℝ) * hi ≤
        (1 / Real.sqrt N) *
          ((999 / 1000 : ℝ) * ‖G.toEuclideanLin (S.toEuclideanLin (vfn i₀))‖) := by
      have : (999 / 1000 : ℝ) * hi ≤
          (999 / 1000 : ℝ) *
            ((1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin (vfn i₀))‖) :=
        mul_le_mul_of_nonneg_left hlt.le (by norm_num)
      linarith
    exact hlt'.trans (hstep.trans hsup_eq)
  have hsame : ∀ i : Fin 1, ∀ p₁ p₂ : Fin nI × Fin nNw,
      ‖Af i p₁ - Af i p₂‖ ^ 2 ≤ ‖Bf i p₁ - Bf i p₂‖ ^ 2 := fun _ p₁ p₂ ↦ by
    have hid := gordon_diff_sq_identity (S.toEuclideanLin (vfn p₁.1)) (S.toEuclideanLin (vfn p₂.1))
      (hInorm (vfn p₁.1) (hvfn_mem p₁.1)) (hInorm (vfn p₂.1) (hvfn_mem p₂.1))
      (wfn p₁.2) (wfn p₂.2)
    have h1 : 0 ≤ 1 - ⟪S.toEuclideanLin (vfn p₁.1), S.toEuclideanLin (vfn p₂.1)⟫_ℝ := by
      have hcs := real_inner_le_norm (S.toEuclideanLin (vfn p₁.1)) (S.toEuclideanLin (vfn p₂.1))
      rw [hInorm (vfn p₁.1) (hvfn_mem p₁.1), hInorm (vfn p₂.1) (hvfn_mem p₂.1), mul_one] at hcs
      linarith
    have h2 : 0 ≤ 1 - ⟪wfn p₁.2, wfn p₂.2⟫_ℝ := by
      have hw1 : ‖wfn p₁.2‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (hNw_sub (Finset.mem_coe.mpr (hwfn_mem p₁.2)))
      have hw2 : ‖wfn p₂.2‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (hNw_sub (Finset.mem_coe.mpr (hwfn_mem p₂.2)))
      have hcs := real_inner_le_norm (wfn p₁.2) (wfn p₂.2)
      nlinarith [norm_nonneg (wfn p₁.2), norm_nonneg (wfn p₂.2)]
    linarith [mul_nonneg (mul_nonneg zero_le_two h1) h2]
  have hdiff : ∀ i₁ i₂ : Fin 1, i₁ ≠ i₂ → ∀ p₁ p₂ : Fin nI × Fin nNw,
      ‖Bf i₁ p₁ - Bf i₂ p₂‖ ^ 2 ≤ ‖Af i₁ p₁ - Af i₂ p₂‖ ^ 2 :=
    fun i₁ i₂ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne
  have hcmp := gordon_minmax_inner_le Bf Af hsame hdiff
  have hB_sep (z : EuclideanSpace ℝ (Fin N ⊕ Fin d)) :
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
          Finset.univ.sup' Finset.univ_nonempty fun p : Fin nI × Fin nNw ↦ ⟪Bf i p, z⟫_ℝ) =
        (Nw.sup' hNw fun w ↦ ⟪w, WithLp.toLp 2 (z.ofLp ∘ Sum.inl)⟫_ℝ) +
          (I.sup' hI fun v ↦ ⟪S.toEuclideanLin v, WithLp.toLp 2 (z.ofLp ∘ Sum.inr)⟫_ℝ) := by
    have h0 : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin nI × Fin nNw ↦ ⟪Bf i p, z⟫_ℝ) =
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin nI × Fin nNw ↦ ⟪Bf 0 p, z⟫_ℝ := by simp
    rw [h0]
    have hsplit (p : Fin nI × Fin nNw) : ⟪Bf 0 p, z⟫_ℝ =
        ⟪wfn p.2, WithLp.toLp 2 (z.ofLp ∘ Sum.inl)⟫_ℝ +
          ⟪S.toEuclideanLin (vfn p.1), WithLp.toLp 2 (z.ofLp ∘ Sum.inr)⟫_ℝ := by
      simp only [Bf, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr]
      rfl
    simp_rw [hsplit]
    rw [sup'_univ_prod_add_sep
      (fun i : Fin nI ↦ ⟪S.toEuclideanLin (vfn i), WithLp.toLp 2 (z.ofLp ∘ Sum.inr)⟫_ℝ)
      (fun j : Fin nNw ↦ ⟪wfn j, WithLp.toLp 2 (z.ofLp ∘ Sum.inl)⟫_ℝ)]
    exact congr_arg₂ (· + ·)
      (sup'_fin_indexing_eq hNw hnNw wfn hwfn_mem hwfn_surj
        (fun w ↦ ⟪w, WithLp.toLp 2 (z.ofLp ∘ Sum.inl)⟫_ℝ))
      (sup'_fin_indexing_eq hI hnI vfn hvfn_mem hvfn_surj
        (fun v ↦ ⟪S.toEuclideanLin v, WithLp.toLp 2 (z.ofLp ∘ Sum.inr)⟫_ℝ))
  let FN : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Nw.sup' hNw fun w ↦ ⟪w, x⟫_ℝ
  let Gd : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ I.sup' hI fun v ↦ ⟪S.toEuclideanLin v, y⟫_ℝ
  have hFN_int : Integrable FN (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
    integrable_sup'_inner_stdGaussian Nw hNw id
  have hGd_int : Integrable Gd (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_sup'_inner_stdGaussian I hI S.toEuclideanLin
  have hB_eq : ∫ z, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin nI × Fin nNw ↦ ⟪Bf i p, z⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin d))) =
      (∫ x, FN x ∂(stdGaussian (EuclideanSpace ℝ (Fin N)))) +
        (∫ y, Gd y ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    simp_rw [hB_sep]
    exact integral_sum_sumType_stdGaussian FN Gd hFN_int hGd_int
  have hFN_ub : ∫ x, FN x ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) ≤ Real.sqrt N := by
    have hpt (x : EuclideanSpace ℝ (Fin N)) : FN x ≤ ‖x‖ := by
      refine Finset.sup'_le hNw _ fun w hw ↦ ?_
      have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hNw_sub (Finset.mem_coe.mpr hw))
      exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hw1)
    have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖)
        (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
      (isSubgaussianVec_id_stdGaussian (Fin N)).integrable_norm_euclideanSpace
    have hjensen := integral_norm_stdGaussian_le_sqrt (ι := Fin N)
    rw [Fintype.card_fin] at hjensen
    exact (integral_mono hFN_int hnorm_int hpt).trans hjensen
  have hGd_ub : ∫ y, Gd y ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ 2 * ε₀ * r * Real.sqrt N :=
    (sup'_inner_sub_cov_bound hd hCov hζ hr hdiag I hI hIr hN).2
  have hEPsi : ∫ g, Ψ g ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) ≤ 1 + 2 * ε₀ * r := by
    simp_rw [hΨ_eq]
    rw [integral_const_mul, one_div_mul_eq_div, div_le_iff₀ hsqrtN_pos]
    have hA_ub : ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin nI × Fin nNw ↦ ⟪Af i p, g⟫_ℝ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) ≤
        (1 + 2 * ε₀ * r) * Real.sqrt N := by
      calc ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
              Finset.univ.sup' Finset.univ_nonempty fun p : Fin nI × Fin nNw ↦ ⟪Af i p, g⟫_ℝ)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d)))
          ≤ (∫ x, FN x ∂(stdGaussian (EuclideanSpace ℝ (Fin N)))) +
              (∫ y, Gd y ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := hcmp.trans_eq hB_eq
        _ ≤ Real.sqrt N + 2 * ε₀ * r * Real.sqrt N := add_le_add hFN_ub hGd_ub
        _ = (1 + 2 * ε₀ * r) * Real.sqrt N := by ring
    exact hA_ub.trans_eq (by ring)
  let σ : ℝ≥0 := ⟨1 / Real.sqrt N, by positivity⟩
  have hσ_bd : ∀ i : Fin 1, ∀ p : Fin nI × Fin nNw, ‖Af_s i p‖ ≤ (σ : ℝ) := fun _ p ↦ by
    have hw1 : ‖wfn p.2‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (hNw_sub (Finset.mem_coe.mpr (hwfn_mem p.2)))
    have hAf_norm : ‖Af 0 p‖ ≤ 1 := norm_rankOne_prod_le_one hw1 (hInorm (vfn p.1) (hvfn_mem p.1))
    dsimp [Af_s, σ]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hAf_norm
  have hsg := hasSubgaussianMGF_inf_sup_inner_sub_integral Af_s hσ_bd
  let c : ℝ≥0 := NNReal.pi ^ 2 / 4 * σ ^ 2
  have hc_pos : 0 < c := by
    have hpi_pos : (0 : ℝ≥0) < NNReal.pi := by exact_mod_cast Real.pi_pos
    have hσ_pos : 0 < σ := by change (0 : ℝ) < 1 / Real.sqrt N; positivity
    positivity
  have htail :
      (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))).real
          { g : EuclideanSpace ℝ (Fin N × Fin d) |
            δ ≤ Ψ g - ∫ y, Ψ y ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) } ≤
        Real.exp (-δ ^ 2 / (2 * (c : ℝ))) :=
    hsg.measure_ge_le_of_pos hc_pos hδ.le
  have hsub_g : { g : EuclideanSpace ℝ (Fin N × Fin d) | (999 / 1000 : ℝ) * hi ≤ Ψ g } ⊆
      { g : EuclideanSpace ℝ (Fin N × Fin d) |
        δ ≤ Ψ g - ∫ y, Ψ y ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) } := by
    intro g hg
    change δ ≤ Ψ g - ∫ y, Ψ y ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d)))
    linarith [show (999 / 1000 : ℝ) * hi ≤ Ψ g from hg]
  have hmeas_g : MeasurableSet
      { g : EuclideanSpace ℝ (Fin N × Fin d) | (999 / 1000 : ℝ) * hi ≤ Ψ g } := by
    have hcont : Continuous Ψ := Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦ by fun_prop
    exact (isClosed_le continuous_const hcont).measurableSet
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix N d
  have hreal_le : (TauCeti.Probability.stdGaussianMatrix N d).real
      { G : Matrix (Fin N) (Fin d) ℝ |
        ∃ v ∈ I, hi < (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ } ≤
      Real.exp (-(N : ℝ) * δ ^ 2 / 5) := by
    calc (TauCeti.Probability.stdGaussianMatrix N d).real
          { G : Matrix (Fin N) (Fin d) ℝ |
            ∃ v ∈ I, hi < (1 / Real.sqrt N) * ‖G.toEuclideanLin (S.toEuclideanLin v)‖ }
        ≤ (TauCeti.Probability.stdGaussianMatrix N d).real
            { G : Matrix (Fin N) (Fin d) ℝ | (999 / 1000 : ℝ) * hi ≤ Ψ (toEuc G) } :=
          measureReal_mono hsub
      _ = (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))).real
            { g : EuclideanSpace ℝ (Fin N × Fin d) | (999 / 1000 : ℝ) * hi ≤ Ψ g } := by
          change (TauCeti.Probability.stdGaussianMatrix N d).real
            (toEuc ⁻¹' { g | (999 / 1000 : ℝ) * hi ≤ Ψ g }) = _
          rw [Measure.real_def, hmp.measure_preimage hmeas_g.nullMeasurableSet, Measure.real_def]
      _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))).real
            { g | δ ≤ Ψ g - ∫ y, Ψ y ∂(stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) } :=
          measureReal_mono hsub_g
      _ ≤ Real.exp (-δ ^ 2 / (2 * (c : ℝ))) := htail
      _ ≤ Real.exp (-(N : ℝ) * δ ^ 2 / 5) := by
          have hcoe : (c : ℝ) = (NNReal.pi : ℝ) ^ 2 / 4 * ((1 / Real.sqrt N : ℝ) ^ 2) := by
            simp only [c, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
            rfl
          rw [hcoe]
          exact exp_borell_tis_le (N := N) (δ := δ) hN
  rw [← ENNReal.ofReal_toReal (measure_ne_top (TauCeti.Probability.stdGaussianMatrix N d) _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Separable dense shell approximation**: lifts any finite-subset tail bound `≤ B` under
`stdGaussianMatrix N d` for an open-in-`v` condition `P G v` to the continuous shell
`{v | ‖(CFC.sqrt Cov) v‖ = 1 ∧ ‖v‖₁ ≤ r}`. -/
theorem stdGaussianMatrix_shell_measure_le_of_finite {N d : ℕ}
    (Cov : Matrix (Fin d) (Fin d) ℝ) (r : ℝ)
    (P : Matrix (Fin N) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → Prop)
    (hP_open : ∀ G : Matrix (Fin N) (Fin d) ℝ,
      IsOpen { v : EuclideanSpace ℝ (Fin d) | P G v })
    (B : ENNReal)
    (hfin : ∀ I : Finset (EuclideanSpace ℝ (Fin d)), I.Nonempty →
      (∀ v ∈ I, ‖(CFC.sqrt Cov).toEuclideanLin v‖ = 1 ∧ PaperLib.Matrix.vecL1Norm v.ofLp ≤ r) →
      (TauCeti.Probability.stdGaussianMatrix N d)
        { G : Matrix (Fin N) (Fin d) ℝ | ∃ v ∈ I, P G v } ≤ B) :
    (TauCeti.Probability.stdGaussianMatrix N d)
      { G : Matrix (Fin N) (Fin d) ℝ |
        ∃ v : EuclideanSpace ℝ (Fin d),
          ‖(CFC.sqrt Cov).toEuclideanLin v‖ = 1 ∧ PaperLib.Matrix.vecL1Norm v.ofLp ≤ r ∧
            P G v } ≤ B := by
  classical
  let T : Set (EuclideanSpace ℝ (Fin d)) :=
    { v | ‖(CFC.sqrt Cov).toEuclideanLin v‖ = 1 ∧ PaperLib.Matrix.vecL1Norm v.ofLp ≤ r }
  by_cases hT : T.Nonempty
  · have : Nonempty T := hT.coe_sort
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq T
    let I : ℕ → Finset (EuclideanSpace ℝ (Fin d)) :=
      fun n ↦ Finset.image (fun k : Fin (n + 1) ↦ (u k).1) Finset.univ
    have hI_ne (n : ℕ) : (I n).Nonempty := ⟨(u 0).1, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    have hI_sub (n : ℕ) : ∀ v ∈ I n,
        ‖(CFC.sqrt Cov).toEuclideanLin v‖ = 1 ∧ PaperLib.Matrix.vecL1Norm v.ofLp ≤ r := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
      exact (u k).2
    let E : ℕ → Set (Matrix (Fin N) (Fin d) ℝ) := fun n ↦ { G | ∃ v ∈ I n, P G v }
    have hE_mono : Monotone E := by
      intro m n hmn G ⟨v, hv, hPG⟩
      rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
      refine ⟨(u k).1, Finset.mem_image.mpr ⟨Fin.castLE (Nat.succ_le_succ hmn) k,
        Finset.mem_univ _, rfl⟩, hPG⟩
    have hE_eq :
        { G : Matrix (Fin N) (Fin d) ℝ |
          ∃ v : EuclideanSpace ℝ (Fin d),
            ‖(CFC.sqrt Cov).toEuclideanLin v‖ = 1 ∧ PaperLib.Matrix.vecL1Norm v.ofLp ≤ r ∧
              P G v } =
          ⋃ n : ℕ, E n := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
      constructor
      · rintro ⟨v, hvnorm, hvr, hPG⟩
        let U : Set T := { x : T | P G x.1 }
        have hU_open : IsOpen U := (hP_open G).preimage continuous_subtype_val
        have hU_ne : U.Nonempty := ⟨⟨v, hvnorm, hvr⟩, hPG⟩
        obtain ⟨k, hk⟩ := hu.exists_mem_open hU_open hU_ne
        exact ⟨k, (u k).1, Finset.mem_image.mpr ⟨Fin.last k, Finset.mem_univ _, rfl⟩, hk⟩
      · rintro ⟨n, v, hv, hPG⟩
        exact ⟨v, (hI_sub n v hv).1, (hI_sub n v hv).2, hPG⟩
    rw [hE_eq]
    have htend :=
      MeasureTheory.tendsto_measure_iUnion_atTop (μ := TauCeti.Probability.stdGaussianMatrix N d)
        hE_mono
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hfin (I n) (hI_ne n) (hI_sub n))
  · have hempty :
        { G : Matrix (Fin N) (Fin d) ℝ |
          ∃ v : EuclideanSpace ℝ (Fin d),
            ‖(CFC.sqrt Cov).toEuclideanLin v‖ = 1 ∧ PaperLib.Matrix.vecL1Norm v.ofLp ≤ r ∧
              P G v } = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro v hv1 hv2 _
      exact hT ⟨v, hv1, hv2⟩
    rw [hempty, measure_empty]
    simp

end PublicShellTails

end ProbabilityTheory
