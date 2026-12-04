module

public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import TauCeti.Topology.Order.DecreasingRearrangement

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Mercer Eigenbasis and Finite-Measure Trace Identity

This module establishes the spectral eigenbasis, finite-rank reproducing-kernel Hilbert space
eigenprojections, and singular-value trace identity for continuous positive-semidefinite kernels
`K : C(X × X, ℝ)` on compact metric spaces `X` equipped with arbitrary finite Borel measures:

1. **Kernel smoothing and general spectral Hilbert basis**: continuity of
   `x ↦ ∫ y, K (x, y) * u y ∂μ` for `u ∈ Lp ℝ 2 μ`, existence of an orthonormal eigenbasis of
   `T_{K, μ}` whose nonnegative eigenvalues rearrange decreasingly to `T_{K, μ}.singularValue`,
   and the finite-measure Mercer trace identity
   `∑' m, T_{K, μ}.singularValue m = ∫ x, K (x, x) ∂μ`.
2. **Countable continuous eigenbasis and RKHS eigenprojections**: countable continuous eigenbasis
   `(e_j, ν_j, φ_j)` when `T_{K, P}` is injective on infinite-dimensional `Lp ℝ 2 P`, and
   orthonormal RKHS eigenprojection families realizing `∫ y, ⟪ψ i, kx y⟫_ℝ ^ 2 ∂μ = nu i`.

## Main declarations

* `MeasureTheory.continuous_integral_kernel_mul`,
  `MeasureTheory.exists_hilbertBasis_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.exists_continuous_eigenbasis_of_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.summable_singularValue_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.tsum_singularValue_hilbertSchmidtIntegralCLM_eq`,
  `MeasureTheory.exists_rkhs_eigenProjection_of_posSemidef`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Finset Function InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix Topology

namespace MeasureTheory

universe u

section MercerComparison

variable {X : Type u} [MetricSpace X]

private lemma continuousMap_integrable {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsFiniteMeasure ν] (f : C(α, ℝ)) :
    Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma bessel_sum_sq_inner_le {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : ι → H} (hψ : Orthonormal ℝ ψ) (S : Finset ι) (x : H) :
    ∑ j ∈ S, ⟪ψ j, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have h0 : 0 ≤ ‖x - ∑ j ∈ S, ⟪ψ j, x⟫_ℝ • ψ j‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq] at h0
  have h1 : ⟪x, ∑ j ∈ S, ⟪ψ j, x⟫_ℝ • ψ j⟫_ℝ = ∑ j ∈ S, ⟪ψ j, x⟫_ℝ ^ 2 := by
    simp only [inner_sum, inner_smul_right, real_inner_comm x (ψ _), sq]
  have h2 : ⟪∑ j ∈ S, ⟪ψ j, x⟫_ℝ • ψ j, x⟫_ℝ = ∑ j ∈ S, ⟪ψ j, x⟫_ℝ ^ 2 := by
    rw [real_inner_comm, h1]
  have h3 : ⟪∑ j ∈ S, ⟪ψ j, x⟫_ℝ • ψ j, ∑ j ∈ S, ⟪ψ j, x⟫_ℝ • ψ j⟫_ℝ =
      ∑ j ∈ S, ⟪ψ j, x⟫_ℝ ^ 2 := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hψ.inner_eq_zero hkj, mul_zero])
      (fun hm ↦ absurd hj hm), real_inner_self_eq_norm_sq, hψ.1 j, one_pow, mul_one, sq]
  linarith

/-- For any finite Borel measure `P`, continuous kernel `K : C(X × X, ℝ)` on compact metric `X`,
and `u ∈ Lp ℝ 2 P`, the integral `x ↦ ∫ y, K (x, y) * u y ∂P` is continuous on `X`. -/
theorem continuous_integral_kernel_mul [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsFiniteMeasure P] (K : C(X × X, ℝ)) (u : Lp ℝ 2 P) :
    Continuous (fun x : X ↦ ∫ y : X, K (x, y) * u y ∂P) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hu_int : Integrable (fun y : X ↦ |u y|) P := by
    simpa using ((Lp.memLp u).integrable one_le_two).norm
  set I : ℝ := ∫ y : X, |u y| ∂P
  have hI_pos : 0 < I + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous K.continuous)) (ε / (I + 1)) (div_pos hε hI_pos)
  refine ⟨δ, hδ_pos, fun x' hx' ↦ ?_⟩
  have hint_x (z : X) : Integrable (fun y : X ↦ K (z, y) * u y) P :=
    memLp_one_iff_integrable.1 (((⟨fun y ↦ K (z, y),
      K.continuous.comp (Continuous.prodMk_right z)⟩ : C(X, ℝ)).memLp (p := 2) (μ := P) ℝ).mul
      (Lp.memLp u))
  rw [Real.dist_eq, ← integral_sub (hint_x x') (hint_x x)]
  calc
    |∫ y : X, (K (x', y) * u y - K (x, y) * u y) ∂P|
        = ‖∫ y : X, (K (x', y) * u y - K (x, y) * u y) ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y : X, ‖K (x', y) * u y - K (x, y) * u y‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ y : X, (ε / (I + 1)) * |u y| ∂P := by
        refine integral_mono ((hint_x x').sub (hint_x x)).norm (hu_int.const_mul _) fun y ↦ ?_
        have hp : dist (x', y) (x, y) < δ := by
          rw [Prod.dist_eq, dist_self]; exact max_lt hx' hδ_pos
        have hK : |K (x', y) - K (x, y)| ≤ ε / (I + 1) := (Real.dist_eq _ _ ▸ hδ_uc hp).le
        rw [Real.norm_eq_abs, show K (x', y) * u y - K (x, y) * u y =
          (K (x', y) - K (x, y)) * u y by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    _ = (ε / (I + 1)) * I := integral_const_mul _ _
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hI_pos]; linarith

private lemma exists_equiv_nat_antitone_of_pos_of_tendsto {ι : Type*} [Infinite ι]
    {r : ι → ℝ} (hpos : ∀ i, 0 < r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ e : ℕ ≃ ι, Antitone (r ∘ e) := by
  classical
  have hmax (s : Finset ι) : ∃ m : {i : ι // i ∉ s}, ∀ j : {i : ι // i ∉ s}, r j ≤ r m := by
    obtain ⟨x₀, hx₀⟩ := s.finite_toSet.infinite_compl.nonempty
    let i₀ : {i : ι // i ∉ s} := ⟨x₀, hx₀⟩
    have hfin : {j : {i : ι // i ∉ s} | r i₀.1 ≤ r j.1}.Finite := by
      have hrsub : Tendsto (fun j : {i : ι // i ∉ s} ↦ r j.1) cofinite (𝓝 0) :=
        hr.comp Subtype.val_injective.tendsto_cofinite
      simpa only [Filter.eventually_cofinite, not_lt] using hrsub.eventually_lt_const (hpos i₀)
    have hi₀_mem : i₀ ∈ hfin.toFinset := hfin.mem_toFinset.2 (le_refl (r i₀.1))
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image hfin.toFinset (fun j ↦ r j.1) ⟨i₀, hi₀_mem⟩
    refine ⟨m, fun j ↦ ?_⟩
    by_cases hj : j ∈ hfin.toFinset
    · exact hm j hj
    · exact (not_le.1 fun hle ↦ hj (hfin.mem_toFinset.2 hle)).le.trans (hm i₀ hi₀_mem)
  choose pick hpick using hmax
  let step : ∀ n : ℕ, Fin n → ι :=
    Nat.rec Fin.elim0 fun _ prev ↦ Fin.snoc prev (pick (Finset.univ.image prev)).1
  let f : ℕ → ι := fun n ↦ (pick (Finset.univ.image (step n))).1
  have hstep_val (n : ℕ) : ∀ k : Fin n, step n k = f k.1 := by
    induction n with
    | zero => intro k; exact Fin.elim0 k
    | succ n ih =>
      intro k
      change Fin.snoc (α := fun _ ↦ ι) (step n) (f n) k = f k.1
      refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) k
      rw [Fin.snoc_castSucc, ih j]; rfl
  have hf_notMem (n : ℕ) : f n ∉ Finset.univ.image (step n) :=
    (pick (Finset.univ.image (step n))).2
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · exfalso; exact hf_notMem b (Finset.mem_image.2 ⟨⟨a, hlt⟩, Finset.mem_univ _,
        (hstep_val b ⟨a, hlt⟩).trans hab⟩)
    · rfl
    · exfalso; exact hf_notMem a (Finset.mem_image.2 ⟨⟨b, hlt⟩, Finset.mem_univ _,
        (hstep_val a ⟨b, hlt⟩).symm ▸ hab.symm⟩)
  have hf_anti : Antitone (r ∘ f) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hmem : f (n + 1) ∉ Finset.univ.image (step n) := fun h ↦ by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h
      have hval : f (k.1) = f (n + 1) := by rw [← hstep_val n k, hk]
      have := hf_inj hval; omega
    exact hpick (Finset.univ.image (step n)) ⟨f (n + 1), hmem⟩
  have hf_surj : Function.Surjective f := by
    intro i
    by_contra hnot
    have hfin : {k : ι | r i ≤ r k}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const (hpos i)
    have hsub : ∀ n : ℕ, f n ∈ hfin.toFinset := fun n ↦ by
      rw [hfin.mem_toFinset]
      have hni : i ∉ Finset.univ.image (step n) := fun h ↦ by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h
        exact hnot ⟨k.1, (hstep_val n k).symm.trans hk⟩
      exact hpick (Finset.univ.image (step n)) ⟨i, hni⟩
    let inj : Fin (hfin.toFinset.card + 1) → hfin.toFinset := fun m ↦ ⟨f m.1, hsub m.1⟩
    have hinj : Function.Injective inj := fun a b hab ↦
      Fin.ext (hf_inj (congrArg Subtype.val hab))
    have hcard := Fintype.card_le_of_injective inj hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_anti⟩

private lemma rkhs_of_continuous_psd {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X ℝ), ∀ x y : X, RKHS.kernel H x y 1 = K (x, y) := by
  classical
  have hKmat : Matrix.PosSemidef (fun x y : X ↦ K (x, y)) := by
    refine TauCeti.posSemidef_of_support_posSemidef (fun x y : X ↦ K (x, y)) ?_ fun c ↦ ?_
    · ext x y
      have h2 := (hK_psd 2 ![x, y]).isHermitian
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h2 1) 0).symm
    · let e : Fin (Fintype.card c.support) ≃ c.support := (Fintype.equivFin c.support).symm
      have heq : (Matrix.of fun i j : c.support ↦ K (i.1, j.1)) =
          (Matrix.of fun i j : Fin (Fintype.card c.support) ↦ K ((e i).1, (e j).1)).submatrix
            e.symm e.symm := by
        ext i j; simp
      rw [heq]
      exact (hK_psd (Fintype.card c.support) fun i ↦ (e i).1).submatrix e.symm
  obtain ⟨H, _, _, _, _, hker⟩ :=
    (TauCeti.posSemidef_feature_rkhs_tfae (fun x y : X ↦ K (x, y))).out 1 4 |>.mp hKmat
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hker⟩

private lemma continuous_kerFun_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : C(X × X, ℝ)}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K (x, y)) :
    Continuous (fun x : X ↦ RKHS.kerFun H x 1) := by
  have hinner := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hc : Continuous (fun x : X ↦ K (x, x) - 2 * K (x, x₀) + K (x₀, x₀)) := by
    refine ((K.continuous.comp (continuous_id.prodMk continuous_id)).sub
      (continuous_const.mul (K.continuous.comp (continuous_id.prodMk continuous_const)))).add
      continuous_const
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hc.continuousAt (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hsq : ‖RKHS.kerFun H x 1 - RKHS.kerFun H x₀ 1‖ ^ 2 < ε ^ 2 := by
    have hnorm : ‖RKHS.kerFun H x 1 - RKHS.kerFun H x₀ 1‖ ^ 2 =
        K (x, x) - 2 * K (x, x₀) + K (x₀, x₀) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        hinner x x, hinner x x₀, hinner x₀ x, hinner x₀ x₀,
        show K (x₀, x) = K (x, x₀) by rw [← hinner x₀ x, ← hinner x x₀, real_inner_comm]]
      ring
    have hval := hδ hx
    simp only [Real.dist_eq, show K (x₀, x₀) - 2 * K (x₀, x₀) + K (x₀, x₀) = 0 by ring, sub_zero]
      at hval
    rw [hnorm]; exact (le_abs_self _).trans_lt hval
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private def eigenContFun (μ : Measure X) [IsFiniteMeasure μ] (K : C(X × X, ℝ))
    {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ) (i : ι) : C(X, ℝ) :=
  ⟨fun x ↦ (nu i)⁻¹ * ∫ y, K (x, y) * (e i) y ∂μ,
    continuous_const.mul (continuous_integral_kernel_mul μ K (e i))⟩

private lemma eigenContFun_toLp {μ : Measure X} [IsFiniteMeasure μ] {K : C(X × X, ℝ)}
    {ι : Type*} {e : HilbertBasis ι ℝ (Lp ℝ 2 μ)} {nu : ι → ℝ}
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i)
    {i : ι} (hpos : 0 < nu i) :
    (eigenContFun μ K e nu i).toLp 2 μ ℝ = e i := by
  have h1 : (eigenContFun μ K e nu i).toLp 2 μ ℝ =
      (nu i)⁻¹ • hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) := by
    refine Lp.ext ?_
    filter_upwards [(eigenContFun μ K e nu i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
      Lp.coeFn_smul (nu i)⁻¹ (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i)),
      coeFn_hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i),
      Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))]
      with x hφx hsmul hTx hKx
    rw [hφx, hsmul, Pi.smul_apply, hTx, smul_eq_mul]
    dsimp only [eigenContFun, ContinuousMap.coe_mk]
    congr 1; refine integral_congr_ae ?_; filter_upwards [hKx] with y hy; rw [hy]
  rw [h1, hTe i, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

private lemma integral_kernel_mul_eigenContFun {μ : Measure X} [IsFiniteMeasure μ]
    {K : C(X × X, ℝ)} {ι : Type*} {e : HilbertBasis ι ℝ (Lp ℝ 2 μ)} {nu : ι → ℝ}
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i)
    {i : ι} (hpos : 0 < nu i) (x : X) :
    ∫ y, K (x, y) * eigenContFun μ K e nu i y ∂μ = nu i * eigenContFun μ K e nu i x := by
  have hcongr : ∫ y, K (x, y) * eigenContFun μ K e nu i y ∂μ = ∫ y, K (x, y) * (e i) y ∂μ := by
    rw [← eigenContFun_toLp hTe hpos]
    refine integral_congr_ae ?_
    filter_upwards [(eigenContFun μ K e nu i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
    rw [hy]
  rw [hcongr]; dsimp only [eigenContFun, ContinuousMap.coe_mk]
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private def eigenRKHSUnit (μ : Measure X) [IsFiniteMeasure μ] (K : C(X × X, ℝ))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ) (i : {i : ι // 0 < nu i}) : H :=
  (Real.sqrt (nu i.1))⁻¹ • ∫ y, eigenContFun μ K e nu i.1 y • RKHS.kerFun H y 1 ∂μ

private lemma eigenRKHSUnit_properties {μ : Measure X} [IsFiniteMeasure μ] {K : C(X × X, ℝ)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K (x, y))
    {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ)
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i) :
    let ψ := eigenRKHSUnit μ K (H := H) e nu
    Orthonormal ℝ ψ ∧
      ∀ i : {i : ι // 0 < nu i}, ∀ x : X,
        ⟪ψ i, RKHS.kerFun H x 1⟫_ℝ ^ 2 = nu i.1 * (eigenContFun μ K e nu i.1 x) ^ 2 := by
  classical
  let kx : X → H := fun x ↦ RKHS.kerFun H x 1
  have hkx_inner (x y : X) : ⟪kx x, kx y⟫_ℝ = K (x, y) :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2 x y
  have hkx_cont : Continuous kx := continuous_kerFun_one hker
  let v (i : {i : ι // 0 < nu i}) : H := ∫ y, eigenContFun μ K e nu i.1 y • kx y ∂μ
  let ψ (i : {i : ι // 0 < nu i}) : H := (Real.sqrt (nu i.1))⁻¹ • v i
  have hv_int (i : {i : ι // 0 < nu i}) :
      Integrable (fun y : X ↦ eigenContFun μ K e nu i.1 y • kx y) μ :=
    ((eigenContFun μ K e nu i.1).continuous.smul hkx_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hkx_v (i : {i : ι // 0 < nu i}) (x : X) :
      ⟪kx x, v i⟫_ℝ = nu i.1 * eigenContFun μ K e nu i.1 x := by
    have hcomm := (innerSL ℝ (kx x)).integral_comp_comm (hv_int i)
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]
    refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans
      (integral_kernel_mul_eigenContFun hTe i.2 x)
    rw [real_inner_smul_right, hkx_inner x y, mul_comm]
  have hv_v (i j : {i : ι // 0 < nu i}) : ⟪v i, v j⟫_ℝ = if i = j then nu i.1 else 0 := by
    have hcomm := (innerSL ℝ (v j)).integral_comp_comm (hv_int i)
    simp only [innerSL_apply_apply] at hcomm
    rw [real_inner_comm]
    dsimp only [v]
    rw [← hcomm]
    have hrew : (∫ x, ⟪v j, eigenContFun μ K e nu i.1 x • kx x⟫_ℝ ∂μ) =
        nu j.1 * ⟪e i.1, e j.1⟫_ℝ := by
      have hint : (∫ x, ⟪v j, eigenContFun μ K e nu i.1 x • kx x⟫_ℝ ∂μ) =
          nu j.1 * ∫ x, eigenContFun μ K e nu i.1 x * eigenContFun μ K e nu j.1 x ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [real_inner_smul_right, real_inner_comm, hkx_v j x]; ring
      rw [hint, ← eigenContFun_toLp hTe i.2, ← eigenContFun_toLp hTe j.2, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [(eigenContFun μ K e nu i.1).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
        (eigenContFun μ K e nu j.1).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx₁ hx₂
      rw [hx₁, hx₂, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hrew]
    by_cases hij : i = j
    · subst hij; simp [e.orthonormal.1]
    · simp [hij, e.orthonormal.inner_eq_zero fun h ↦ hij (Subtype.ext h)]
  have hψ_ortho : Orthonormal ℝ ψ := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right, hv_v i j]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hsq : Real.sqrt (nu i.1) ^ 2 = nu i.1 := Real.sq_sqrt i.2.le
      field_simp [(Real.sqrt_pos.2 i.2).ne', i.2.ne']
      exact hsq.symm
    · simp [hij]
  refine ⟨hψ_ortho, fun i x ↦ ?_⟩
  change ⟪ψ i, kx x⟫_ℝ ^ 2 = nu i.1 * (eigenContFun μ K e nu i.1 x) ^ 2
  rw [real_inner_smul_left, real_inner_comm, hkx_v i x, mul_pow, inv_pow,
    Real.sq_sqrt i.2.le]
  field_simp [i.2.ne']

private lemma summable_eigenvalues_of_hilbertBasis {μ : Measure X} [IsFiniteMeasure μ]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ) (hnu_nn : ∀ i, 0 ≤ nu i)
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i) :
    Summable nu ∧ ∀ g : Finset ι, (∑ i ∈ g, nu i) ≤ ∫ x, K (x, x) ∂μ := by
  classical
  obtain ⟨H, _, _, _, _, hker⟩ := rkhs_of_continuous_psd hK_psd
  have hkx_inner := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2
  obtain ⟨hψ_ortho, hψ_sq⟩ := eigenRKHSUnit_properties hker e nu hTe
  have hfin_le (g : Finset ι) : (∑ i ∈ g, nu i) ≤ ∫ x, K (x, x) ∂μ := by
    let f : Finset {i : ι // 0 < nu i} := g.subtype fun i ↦ 0 < nu i
    have hsum_eq : ∑ i ∈ g, nu i = ∑ j ∈ f, nu j.1 := by
      rw [Finset.sum_subtype_eq_sum_filter]; symm
      refine Finset.sum_subset (Finset.filter_subset _ g) fun i hig hnot ↦ ?_
      simp only [Finset.mem_filter, hig, true_and, not_lt] at hnot
      exact le_antisymm hnot (hnu_nn i)
    rw [hsum_eq]
    have hdiag (x : X) : ∑ i ∈ f, nu i.1 * (eigenContFun μ K e nu i.1 x) ^ 2 ≤ K (x, x) := by
      calc ∑ i ∈ f, nu i.1 * (eigenContFun μ K e nu i.1 x) ^ 2
          = ∑ i ∈ f, ⟪eigenRKHSUnit μ K (H := H) e nu i, RKHS.kerFun H x 1⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ (hψ_sq i x).symm
        _ ≤ ‖RKHS.kerFun H x 1‖ ^ 2 := bessel_sum_sq_inner_le hψ_ortho f (RKHS.kerFun H x 1)
        _ = K (x, x) := by rw [← real_inner_self_eq_norm_sq, hkx_inner x x]
    have hint_term (i : {i : ι // 0 < nu i}) :
        Integrable (fun x : X ↦ nu i.1 * (eigenContFun μ K e nu i.1 x) ^ 2) μ :=
      continuousMap_integrable ⟨_, ((eigenContFun μ K e nu i.1).continuous.pow 2).const_mul _⟩
    have hdiag_int : Integrable (fun x : X ↦ K (x, x)) μ :=
      continuousMap_integrable ⟨_, K.continuous.comp (continuous_id.prodMk continuous_id)⟩
    have hsum_int :
        ∑ i ∈ f, nu i.1 = ∫ x, ∑ i ∈ f, nu i.1 * (eigenContFun μ K e nu i.1 x) ^ 2 ∂μ := by
      rw [integral_finsetSum f fun i _ ↦ hint_term i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
      have hnorm1 : ∫ x, (eigenContFun μ K e nu i.1 x) ^ 2 ∂μ = 1 := by
        have he1 : ‖(eigenContFun μ K e nu i.1).toLp 2 μ ℝ‖ ^ 2 = 1 := by
          rw [eigenContFun_toLp hTe i.2, e.orthonormal.1 i.1, one_pow]
        rw [← real_inner_self_eq_norm_sq, L2.inner_def] at he1
        rw [← he1]
        refine integral_congr_ae ?_
        filter_upwards [(eigenContFun μ K e nu i.1).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with
          x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [hnorm1, mul_one]
    rw [hsum_int]
    exact integral_mono (integrable_finsetSum f fun i _ ↦ hint_term i) hdiag_int hdiag
  exact ⟨summable_of_sum_le hnu_nn hfin_le, hfin_le⟩

private lemma exists_measurable_partition_diam_lt (Y : Type*) [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (E : Fin m → Set Y),
      (∀ k, MeasurableSet (E k)) ∧ Pairwise (Disjoint on E) ∧ (⋃ k, E k) = Set.univ ∧
      ∀ k, ∀ y ∈ E k, ∀ y' ∈ E k, dist y y' < δ := by
  obtain ⟨t, ht_univ⟩ := CompactSpace.elim_nhds_subcover (fun x : Y ↦ Metric.ball x (δ / 2))
    fun x ↦ Metric.ball_mem_nhds x (half_pos hδ)
  let e : t ≃ Fin t.card := t.equivFin
  let B : Fin t.card → Set Y := fun k ↦ Metric.ball (e.symm k : Y) (δ / 2)
  let E : Fin t.card → Set Y := disjointed B
  refine ⟨t.card, E, fun k ↦ ?_, disjoint_disjointed B, ?_, fun k y hy y' hy' ↦ ?_⟩
  · dsimp only [E]; rw [disjointed_eq_inter_compl]
    exact measurableSet_ball.inter
      (MeasurableSet.biInter (Set.to_countable _) fun _ _ ↦ measurableSet_ball.compl)
  · rw [iUnion_disjointed]; ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ (⊤ : Set Y) := trivial
    rw [← ht_univ, Set.mem_iUnion₂] at hx; obtain ⟨c, hc, hxc⟩ := hx
    exact ⟨e ⟨c, hc⟩, by simpa [B] using hxc⟩
  · have hyB := Metric.mem_ball.1 (disjointed_subset B k hy)
    have hy'B := Metric.mem_ball.1 (disjointed_subset B k hy')
    calc dist y y' ≤ dist y (e.symm k : Y) + dist (e.symm k : Y) y' := dist_triangle _ _ _
      _ = dist y (e.symm k : Y) + dist y' (e.symm k : Y) := by rw [dist_comm (e.symm k : Y) y']
      _ < δ / 2 + δ / 2 := add_lt_add hyB hy'B
      _ = δ := add_halves δ

private lemma inner_hilbertBasis_eigen_eq_tsum {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) (e : HilbertBasis ι ℝ H)
    (ν : ι → ℝ) (hTe : ∀ i, T (e i) = ν i • e i) (u : H) :
    ⟪u, T u⟫_ℝ = ∑' i : ι, ν i * ⟪e i, u⟫_ℝ ^ 2 := by
  refine ((innerSL ℝ u).hasSum
    (ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul T e ν hTe u)).tsum_eq.symm.trans
    (tsum_congr fun i ↦ ?_)
  rw [innerSL_apply_apply, e.repr_apply_apply, smul_smul, inner_smul_right, real_inner_comm u,
    sq, mul_assoc]

private lemma integral_diag_le_tsum_eigenvalue {μ : Measure X} [IsFiniteMeasure μ]
    {K : C(X × X, ℝ)} {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ)
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i)
    (hnu_nn : ∀ i, 0 ≤ nu i) (hnu_sum : Summable nu) :
    ∫ x, K (x, x) ∂μ ≤ ∑' i : ι, nu i := by
  classical
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
  rcases eq_or_ne (μ Set.univ) 0 with hμ0 | hμ_pos
  · rw [Measure.measure_univ_eq_zero.1 hμ0, integral_zero_measure]; exact tsum_nonneg hnu_nn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have huniv_pos : 0 < μ.real Set.univ :=
    lt_of_le_of_ne measureReal_nonneg
      (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top μ _)).2 hμ_pos))
  have hη_pos : 0 < ε / μ.real Set.univ := div_pos hε huniv_pos
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous K.continuous)) (ε / μ.real Set.univ) hη_pos
  obtain ⟨m, E, hE_meas, hE_disj, hE_univ, hE_diam⟩ :=
    exists_measurable_partition_diam_lt X hδ_pos
  have hdiag_cont : Continuous (fun x : X ↦ K (x, x)) :=
    K.continuous.comp (continuous_id.prodMk continuous_id)
  have hdiag_int : Integrable (fun x : X ↦ K (x, x)) μ :=
    continuousMap_integrable ⟨fun x ↦ K (x, x), hdiag_cont⟩
  let posCells : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < μ.real (E k)
  let u_cell (k : Fin m) : Lp ℝ 2 μ :=
    indicatorConstLp 2 (hE_meas k) (measure_ne_top μ (E k)) (1 : ℝ)
  have hcs_cell (k : Fin m) (i : ι) :
      (⟪e i, u_cell k⟫_ℝ) ^ 2 ≤ μ.real (E k) * ∫ x in E k, (e i x) ^ 2 ∂μ := by
    have hinner_eq : ⟪e i, u_cell k⟫_ℝ = ∫ x in E k, e i x ∂μ := by
      rw [L2.inner_def, ← integral_indicator (hE_meas k)]; refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hE_meas k)
        (hμs := measure_ne_top μ (E k)) (c := (1 : ℝ))] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]; by_cases hxk : x ∈ E k <;> simp [hxk]
    rw [hinner_eq]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := E k)) with h0 | hpos_k
    · have hmz : μ (E k) = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top μ _)).1 h0.symm
      simp [Measure.restrict_eq_zero.2 hmz, ← h0]
    · set c : ℝ := (∫ x in E k, e i x ∂μ) / μ.real (E k)
      have hei_sq_int : IntegrableOn (fun x : X ↦ (e i x) ^ 2) (E k) μ := by
        simpa only [sq] using ((Lp.memLp (e i)).integrable_sq).integrableOn
      have hei_int : IntegrableOn (e i) (E k) μ :=
        ((Lp.memLp (e i)).integrable one_le_two).integrableOn
      have hquad_nn : 0 ≤ ∫ x in E k, (e i x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun x : X ↦ (e i x - c) ^ 2) =
          fun x ↦ ((e i x) ^ 2 - (2 * c) * e i x) + c ^ 2 := by ext x; ring
      rw [hexp, integral_add (f := fun x ↦ (e i x) ^ 2 - (2 * c) * e i x) (g := fun _ ↦ c ^ 2)
          (Integrable.sub hei_sq_int (hei_int.const_mul (2 * c)))
          (integrableOn_const (measure_ne_top μ (E k))),
        integral_sub (f := fun x ↦ (e i x) ^ 2) (g := fun x ↦ (2 * c) * e i x)
          hei_sq_int (hei_int.const_mul (2 * c)),
        integral_const_mul, setIntegral_const, smul_eq_mul] at hquad_nn
      nlinarith [div_mul_cancel₀ (∫ x in E k, e i x ∂μ) hpos_k.ne',
        mul_le_mul_of_nonneg_left hquad_nn hpos_k.le]
  have hsum_cells_ei (i : ι) :
      (∑ k ∈ posCells, (⟪e i, u_cell k⟫_ℝ) ^ 2 / μ.real (E k)) ≤ 1 := by
    have hei_sq_int : Integrable (fun x : X ↦ (e i x) ^ 2) μ := by
      simpa only [sq] using (Lp.memLp (e i)).integrable_sq
    calc ∑ k ∈ posCells, (⟪e i, u_cell k⟫_ℝ) ^ 2 / μ.real (E k)
        ≤ ∑ k ∈ posCells, ∫ x in E k, (e i x) ^ 2 ∂μ := Finset.sum_le_sum fun k hk ↦ by
          rw [div_le_iff₀ (Finset.mem_filter.1 hk).2, mul_comm]; exact hcs_cell k i
      _ ≤ ∑ k : Fin m, ∫ x in E k, (e i x) ^ 2 ∂μ :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      _ = ∫ x in ⋃ k, E k, (e i x) ^ 2 ∂μ :=
          (integral_iUnion_fintype hE_meas hE_disj fun _ ↦ hei_sq_int.integrableOn).symm
      _ = ∫ x, (e i x) ^ 2 ∂μ := by rw [hE_univ, setIntegral_univ]
      _ = 1 := by
          have hnorm1 : ‖e i‖ ^ 2 = 1 := by rw [e.orthonormal.1 i, one_pow]
          rw [← real_inner_self_eq_norm_sq, L2.inner_def] at hnorm1
          simpa only [RCLike.inner_apply, conj_trivial, sq] using hnorm1
  have hsum_quad_le_tsum :
      (∑ k ∈ posCells, ⟪u_cell k, T_K (u_cell k)⟫_ℝ / μ.real (E k)) ≤ ∑' i : ι, nu i := by
    have hcell_summ (k : Fin m) :
        Summable fun i : ι ↦ nu i * ((⟪e i, u_cell k⟫_ℝ) ^ 2 / μ.real (E k)) := by
      by_cases hk : k ∈ posCells
      · refine .of_nonneg_of_le (fun i ↦ mul_nonneg (hnu_nn i)
          (div_nonneg (sq_nonneg _) measureReal_nonneg)) (fun i ↦ ?_) hnu_sum
        exact mul_le_of_le_one_right (hnu_nn i)
          ((Finset.single_le_sum (f := fun k' ↦ (⟪e i, u_cell k'⟫_ℝ) ^ 2 / μ.real (E k'))
            (fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg) hk).trans (hsum_cells_ei i))
      · simp only [posCells, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        simp [le_antisymm hk measureReal_nonneg]
    have hterm_eq (k : Fin m) :
        ⟪u_cell k, T_K (u_cell k)⟫_ℝ / μ.real (E k) =
          ∑' i : ι, nu i * ((⟪e i, u_cell k⟫_ℝ) ^ 2 / μ.real (E k)) := by
      rw [inner_hilbertBasis_eigen_eq_tsum T_K e nu hTe, ← tsum_div_const]
      exact tsum_congr fun _ ↦ mul_div_assoc _ _ _
    simp_rw [hterm_eq]
    rw [← Summable.tsum_finsetSum fun k _ ↦ hcell_summ k]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) (summable_sum fun k _ ↦ hcell_summ k) hnu_sum
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (hnu_nn i) (hsum_cells_ei i)
  have hinner_ucell (k : Fin m) :
      ⟪u_cell k, T_K (u_cell k)⟫_ℝ = ∫ p in E k ×ˢ E k, K p ∂(μ.prod μ) := by
    rw [inner_hilbertSchmidtIntegralCLM_right]
    have hae1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hE_meas k)
        (hμs := measure_ne_top μ (E k)) (c := (1 : ℝ)))
    have hae2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hE_meas k)
        (hμs := measure_ne_top μ (E k)) (c := (1 : ℝ)))
    rw [← integral_indicator ((hE_meas k).prod (hE_meas k))]
    refine integral_congr_ae ?_
    filter_upwards [hae1, hae2, K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)] with p hp1 hp2 hKp
    dsimp only [Function.comp_apply] at hp1 hp2
    rw [hp1, hp2, hKp, conj_trivial]
    by_cases h1 : p.1 ∈ E k <;> by_cases h2 : p.2 ∈ E k
    · have hm : p ∈ E k ×ˢ E k := ⟨h1, h2⟩; simp [h1, h2, hm]
    · have hm : p ∉ E k ×ˢ E k := fun h ↦ h2 h.2; simp [h1, h2, hm]
    · have hm : p ∉ E k ×ˢ E k := fun h ↦ h1 h.1; simp [h1, h2, hm]
    · have hm : p ∉ E k ×ˢ E k := fun h ↦ h1 h.1; simp [h1, h2, hm]
  have hdiag_decomp : ∫ x, K (x, x) ∂μ = ∑ k ∈ posCells, ∫ x in E k, K (x, x) ∂μ := by
    rw [← setIntegral_univ, ← hE_univ,
      integral_iUnion_fintype hE_meas hE_disj fun _ ↦ hdiag_int.integrableOn]
    symm; refine Finset.sum_subset (Finset.subset_univ posCells) fun k _ hk_not ↦ ?_
    simp only [posCells, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_not
    have hmz : μ (E k) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ _)).1 (le_antisymm hk_not measureReal_nonneg)
    simp [Measure.restrict_eq_zero.2 hmz]
  have hcell_diag_diff (k : Fin m) (hk : k ∈ posCells) :
      (∫ x in E k, K (x, x) ∂μ) - (∫ p in E k ×ˢ E k, K p ∂(μ.prod μ)) / μ.real (E k) ≤
        (ε / μ.real Set.univ) * μ.real (E k) := by
    have hk_pos : 0 < μ.real (E k) := (Finset.mem_filter.1 hk).2
    have h1 : ∫ x in E k, K (x, x) ∂μ =
        (∫ p in E k ×ˢ E k, K (p.1, p.1) ∂(μ.prod μ)) / μ.real (E k) := by
      have hfub : ∫ p in E k ×ˢ E k, K (p.1, p.1) ∂(μ.prod μ) =
          (∫ x in E k, K (x, x) ∂μ) * μ.real (E k) := by
        have hrew : (fun p : X × X ↦ K (p.1, p.1)) = fun p ↦ K (p.1, p.1) * (1 : ℝ) := by
          ext p; ring
        rw [hrew, setIntegral_prod_mul (fun x ↦ K (x, x)) (fun _ : X ↦ (1 : ℝ))]; simp
      rw [hfub, mul_div_cancel_right₀ _ hk_pos.ne']
    have hK1_int : IntegrableOn (fun p : X × X ↦ K (p.1, p.1)) (E k ×ˢ E k) (μ.prod μ) :=
      (continuousMap_integrable ⟨_, hdiag_cont.comp continuous_fst⟩).integrableOn
    have hK_int : IntegrableOn K (E k ×ˢ E k) (μ.prod μ) :=
      (continuousMap_integrable K).integrableOn
    rw [h1, ← sub_div, ← integral_sub hK1_int hK_int, div_le_iff₀ hk_pos]
    have hprod_meas_real : (μ.prod μ).real (E k ×ˢ E k) = μ.real (E k) * μ.real (E k) := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def]
    calc ∫ p in E k ×ˢ E k, (K (p.1, p.1) - K p) ∂(μ.prod μ)
        ≤ ‖∫ p in E k ×ˢ E k, (K (p.1, p.1) - K p) ∂(μ.prod μ)‖ :=
          (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
      _ ≤ ∫ p in E k ×ˢ E k, ‖K (p.1, p.1) - K p‖ ∂(μ.prod μ) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in E k ×ˢ E k, (ε / μ.real Set.univ) ∂(μ.prod μ) :=
          setIntegral_mono_on (hK1_int.sub hK_int).norm
            (integrableOn_const (measure_ne_top _ _)) ((hE_meas k).prod (hE_meas k)) fun p hp ↦ by
            have hp_dist : dist (p.1, p.1) p < δ := by
              rw [Prod.dist_eq, dist_self]; exact max_lt hδ_pos (hE_diam k p.1 hp.1 p.2 hp.2)
            rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hδ_uc hp_dist).le
      _ = (ε / μ.real Set.univ) * μ.real (E k) * μ.real (E k) := by
          rw [setIntegral_const, smul_eq_mul, hprod_meas_real]; ring
  have hsum_meas_le : ∑ k ∈ posCells, μ.real (E k) ≤ μ.real Set.univ := by
    calc ∑ k ∈ posCells, μ.real (E k)
        ≤ ∑ k : Fin m, μ.real (E k) := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
      _ = ∑ k : Fin m, ∫ _ in E k, (1 : ℝ) ∂μ := by simp
      _ = ∫ _ in ⋃ k, E k, (1 : ℝ) ∂μ :=
          (integral_iUnion_fintype hE_meas hE_disj
            fun _ ↦ (integrable_const (1 : ℝ)).integrableOn).symm
      _ = μ.real Set.univ := by rw [hE_univ, setIntegral_univ, integral_const, smul_eq_mul, mul_one]
  have htot_diff :
      (∫ x, K (x, x) ∂μ) - ∑ k ∈ posCells, ⟪u_cell k, T_K (u_cell k)⟫_ℝ / μ.real (E k) ≤ ε := by
    rw [hdiag_decomp, ← Finset.sum_sub_distrib]
    calc ∑ k ∈ posCells, ((∫ x in E k, K (x, x) ∂μ) -
            ⟪u_cell k, T_K (u_cell k)⟫_ℝ / μ.real (E k))
        = ∑ k ∈ posCells, ((∫ x in E k, K (x, x) ∂μ) -
            (∫ p in E k ×ˢ E k, K p ∂(μ.prod μ)) / μ.real (E k)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hinner_ucell k]
      _ ≤ ∑ k ∈ posCells, (ε / μ.real Set.univ) * μ.real (E k) := Finset.sum_le_sum hcell_diag_diff
      _ = (ε / μ.real Set.univ) * ∑ k ∈ posCells, μ.real (E k) := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / μ.real Set.univ) * μ.real Set.univ :=
          mul_le_mul_of_nonneg_left hsum_meas_le hη_pos.le
      _ = ε := div_mul_cancel₀ ε huniv_pos.ne'
  linarith

/-- Existence of an orthogonal Hilbert basis of `L²(X, μ)` diagonalizing `T_{K, μ}` with
nonnegative eigenvalues summing to `∫ x, K (x, x) ∂μ` and decreasing rearrangement equal to
`T_{K, μ}.singularValue`. -/
theorem exists_hilbertBasis_hilbertSchmidtIntegralCLM {μ : Measure X} [IsFiniteMeasure μ]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∃ (s : Set (Lp ℝ 2 μ)) (b : HilbertBasis s ℝ (Lp ℝ 2 μ)) (mu : s → ℝ),
      (∀ i, 0 ≤ mu i) ∧ Tendsto mu cofinite (𝓝 0) ∧
      (∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (b i) = mu i • b i) ∧
      (Summable mu ∧ ∑' i : s, mu i = ∫ x, K (x, x) ∂μ) ∧
      (∀ m : ℕ, ((hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)).singularValue m : ℝ) =
        TauCeti.decreasingRearrangement mu m) := by
  set T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)
  have hT_pos : T.IsPositive := isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hK_psd
  have hT_comp : IsCompactOperator T := isCompactOperator_hilbertSchmidtIntegralCLM _
  obtain ⟨s, b, mu, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hT_comp hT_pos.isSymmetric
  have hTb (i : s) : T (b i) = mu i • b i := by rw [hb_coe]; exact (hev i).apply_eq_smul
  have hmu_nn (i : s) : 0 ≤ mu i := by
    have hpos := hT_pos.inner_nonneg_right (b i)
    rwa [hTb, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      at hpos
  have hnorm_eq (i : s) : ‖T (b i)‖ = mu i := by
    rw [hTb i, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, abs_of_nonneg (hmu_nn i)]
  have hnull : Tendsto mu cofinite (𝓝 0) := by
    simpa only [hnorm_eq] using b.orthonormal.tendsto_norm_apply_cofinite hT_comp
  have horth : Pairwise fun i₁ i₂ ↦ ⟪T (b i₁), T (b i₂)⟫_ℝ = 0 := fun i₁ i₂ hij ↦ by
    dsimp only; rw [hTb i₁, hTb i₂, inner_smul_left, inner_smul_right,
      b.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  have hsum_pair := summable_eigenvalues_of_hilbertBasis hK_psd b mu hmu_nn hTb
  have htr : ∑' i : s, mu i = ∫ x, K (x, x) ∂μ :=
    le_antisymm (hsum_pair.1.tsum_le_of_sum_le hsum_pair.2)
      (integral_diag_le_tsum_eigenvalue b mu hTb hmu_nn hsum_pair.1)
  refine ⟨s, b, mu, hmu_nn, hnull, hTb, ⟨hsum_pair.1, htr⟩, fun m ↦ ?_⟩
  simpa only [hnorm_eq] using b.singularValue_eq_decreasingRearrangement horth m

/-- Existence of a countable continuous orthonormal eigenbasis of `T_{K, P}` on `L²(X, P)` when
`T_{K, P}` is injective and `L²(X, P)` is infinite-dimensional. -/
theorem exists_continuous_eigenbasis_of_hilbertSchmidtIntegralCLM
    {P : Measure X} [IsFiniteMeasure P] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hP_inj : Function.Injective (hilbertSchmidtIntegralCLM (K.toLp 2 (P.prod P) ℝ)))
    (hP_inf : ¬ FiniteDimensional ℝ (Lp ℝ 2 P)) :
    ∃ (e : HilbertBasis ℕ ℝ (Lp ℝ 2 P)) (ν : ℕ → ℝ) (φ : ℕ → C(X, ℝ)),
      (∀ j, 0 < ν j) ∧ Antitone ν ∧ Summable ν ∧
      (∀ j, (φ j).toLp 2 P ℝ = e j) ∧
      (∀ j, hilbertSchmidtIntegralCLM (K.toLp 2 (P.prod P) ℝ) (e j) = ν j • e j) ∧
      (∀ j x, ∫ y, K (x, y) * φ j y ∂P = ν j * φ j x) ∧
      (∀ j, ((hilbertSchmidtIntegralCLM (K.toLp 2 (P.prod P) ℝ)).singularValue j : ℝ) = ν j) := by
  set T_P : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := hilbertSchmidtIntegralCLM (K.toLp 2 (P.prod P) ℝ)
  obtain ⟨s, b, mu, hmu_nn, hnull, hTb, -, _⟩ :=
    exists_hilbertBasis_hilbertSchmidtIntegralCLM (μ := P) hK_psd
  have hmu_pos (i : s) : 0 < mu i := by
    refine lt_of_le_of_ne (hmu_nn i) (Ne.symm fun h0 ↦ ?_)
    have hzero : T_P (b i) = 0 := by rw [hTb, h0, zero_smul]
    have hbi0 : b i = 0 := hP_inj (hzero.trans (map_zero T_P).symm)
    have hn : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    rw [hbi0, norm_zero] at hn; norm_num at hn
  have hinf_s : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite s := hfin
    have hsp_fd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    have hclosed : (Submodule.span ℝ (Set.range b)).topologicalClosure =
        Submodule.span ℝ (Set.range b) :=
      (Submodule.span ℝ (Set.range b)).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq
    rw [b.dense_span] at hclosed
    have : FiniteDimensional ℝ (⊤ : Submodule ℝ (Lp ℝ 2 P)) := hclosed ▸ hsp_fd
    exact hP_inf Submodule.topEquiv.finiteDimensional
  obtain ⟨σ, hσ_anti⟩ := exists_equiv_nat_antitone_of_pos_of_tendsto hmu_pos hnull
  let e : HilbertBasis ℕ ℝ (Lp ℝ 2 P) :=
    HilbertBasis.mkOfOrthogonalEqBot (v := fun j : ℕ ↦ b (σ j))
      (b.orthonormal.comp σ σ.injective) <| by
      refine (Submodule.eq_bot_iff _).2 fun x hx ↦ b.repr.injective ?_
      rw [map_zero]; ext i
      rw [b.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
      rw [Submodule.mem_orthogonal] at hx
      have hmem : b (σ (σ.symm i)) ∈ Submodule.span ℝ (Set.range fun j : ℕ ↦ b (σ j)) :=
        Submodule.subset_span ⟨σ.symm i, rfl⟩
      simpa [real_inner_comm] using hx _ hmem
  have he_apply (j : ℕ) : e j = b (σ j) := by
    simp [e, HilbertBasis.coe_mkOfOrthogonalEqBot]
  let ν : ℕ → ℝ := fun j ↦ mu (σ j)
  have hTe (j : ℕ) : T_P (e j) = ν j • e j := by rw [he_apply j, hTb]
  let φ : ℕ → C(X, ℝ) := fun j ↦ eigenContFun P K e ν j
  have hφ_toLp (j : ℕ) : (φ j).toLp 2 P ℝ = e j := eigenContFun_toLp hTe (hmu_pos (σ j))
  have horth_e : Pairwise fun j₁ j₂ ↦ ⟪T_P (e j₁), T_P (e j₂)⟫_ℝ = 0 := fun j₁ j₂ hj ↦ by
    dsimp only; rw [hTe j₁, hTe j₂, inner_smul_left, inner_smul_right,
      e.orthonormal.inner_eq_zero hj, mul_zero, mul_zero]
  have hsing (j : ℕ) : (T_P.singularValue j : ℝ) = ν j := by
    have hnorm_e (k : ℕ) : ‖T_P (e k)‖ = ν k := by
      rw [hTe k, norm_smul, Real.norm_eq_abs, e.orthonormal.1 k, mul_one,
        abs_of_nonneg (hmu_pos (σ k)).le]
    rw [e.singularValue_eq_decreasingRearrangement horth_e j]
    simp_rw [hnorm_e]
    have hbdd : BddAbove (Set.range ν) :=
      ⟨ν 0, Set.forall_mem_range.2 fun k ↦ hσ_anti (Nat.zero_le k)⟩
    refine le_antisymm
      (TauCeti.decreasingRearrangement_le_of_card_le (hmu_pos (σ j)).le
        (s := Finset.range j) (by simp) fun k hk ↦ hσ_anti (not_lt.1 (Finset.mem_range.not.1 hk)))
      (TauCeti.le_decreasingRearrangement hbdd (s := Finset.range (j + 1)) (by simp) fun k hk ↦
        hσ_anti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  have hφ_eig (j : ℕ) (x : X) : ∫ y, K (x, y) * φ j y ∂P = ν j * φ j x :=
    integral_kernel_mul_eigenContFun hTe (hmu_pos (σ j)) x
  have hsum_nu : Summable ν :=
    (summable_eigenvalues_of_hilbertBasis hK_psd e ν (fun j ↦ (hmu_pos (σ j)).le) hTe).1
  exact ⟨e, ν, φ, fun j ↦ hmu_pos (σ j), hσ_anti, hsum_nu, hφ_toLp, hTe, hφ_eig, hsing⟩

/-- For any finite Borel measure `ρ` on a compact metric space `X` and continuous positive
semidefinite kernel `K : C(X × X, ℝ)`, the singular values of `T_{K, ρ}` are summable. -/
theorem summable_singularValue_hilbertSchmidtIntegralCLM {ρ : Measure X}
    [IsFiniteMeasure ρ] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    Summable fun m : ℕ ↦
      ((hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ)).singularValue m : ℝ) := by
  obtain ⟨_, _, mu, hmu_nn, hnull, _, hsum_tr, hsing⟩ :=
    exists_hilbertBasis_hilbertSchmidtIntegralCLM (μ := ρ) hK_psd
  simp_rw [hsing]
  exact (TauCeti.summable_decreasingRearrangement_iff hmu_nn hnull).2 hsum_tr.1

/-- **Finite-measure Mercer trace identity**: for any finite Borel measure `ρ` on a compact metric
space `X` and continuous positive-semidefinite kernel `K : C(X × X, ℝ)`,
`∑' m, (hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ)).singularValue m = ∫ x, K (x, x) ∂ρ`. -/
theorem tsum_singularValue_hilbertSchmidtIntegralCLM_eq {ρ : Measure X} [IsFiniteMeasure ρ]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    ∑' m : ℕ, ((hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ)).singularValue m : ℝ) =
      ∫ x, K (x, x) ∂ρ := by
  obtain ⟨_, _, mu, hmu_nn, hnull, _, hsum_tr, hsing⟩ :=
    exists_hilbertBasis_hilbertSchmidtIntegralCLM (μ := ρ) hK_psd
  simp_rw [hsing]
  exact (TauCeti.tsum_decreasingRearrangement hmu_nn hnull).trans hsum_tr.2


/-- Given an orthonormal eigenbasis `(e, nu)` of `T_{K, μ}` for a continuous positive-semidefinite
kernel `K : C(X × X, ℝ)` and a finite index set `F` of strictly positive eigenvalues `0 < nu i`,
there exist a real Hilbert space `H`, a continuous feature map `kx : X → H` realizing
`⟪kx x, kx y⟫_ℝ = K (x, y)`, and an orthonormal RKHS family `ψ : F → H` with
`∫ y, ⟪ψ i, kx y⟫_ℝ ^ 2 ∂μ = nu i.1` for every `i : F`. -/
theorem exists_rkhs_eigenProjection_of_posSemidef {μ : Measure X} [IsFiniteMeasure μ]
    {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (nu : ι → ℝ)
    (hTe : ∀ i, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (e i) = nu i • e i)
    (F : Finset ι) (hF_pos : ∀ i ∈ F, 0 < nu i) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (kx : X → H) (ψ : F → H),
      Continuous kx ∧ (∀ x y, ⟪kx x, kx y⟫_ℝ = K (x, y)) ∧ Orthonormal ℝ ψ ∧
      ∀ i : F, ∫ y, ⟪ψ i, kx y⟫_ℝ ^ 2 ∂μ = nu i.1 := by
  obtain ⟨H, _, _, _, _, hker⟩ := rkhs_of_continuous_psd hK_psd
  let kx : X → H := fun x ↦ RKHS.kerFun H x 1
  have hkx_inner (x y : X) : ⟪kx x, kx y⟫_ℝ = K (x, y) :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2 x y
  have hkx_cont : Continuous kx := continuous_kerFun_one hker
  obtain ⟨hψ_ortho, hψ_sq⟩ := eigenRKHSUnit_properties hker e nu hTe
  let inc : F → {i : ι // 0 < nu i} := fun i ↦ ⟨i.1, hF_pos i.1 i.2⟩
  let ψ : F → H := fun i ↦ eigenRKHSUnit μ K (H := H) e nu (inc i)
  have hinc_inj : Function.Injective inc :=
    fun _ _ hab ↦ Subtype.ext (congrArg (fun x : {i : ι // 0 < nu i} ↦ x.1) hab)
  refine ⟨H, inferInstance, inferInstance, inferInstance, kx, ψ, hkx_cont, hkx_inner,
    hψ_ortho.comp inc hinc_inj, fun i ↦ ?_⟩
  have hpt (y : X) : ⟪ψ i, kx y⟫_ℝ ^ 2 = nu i.1 * (eigenContFun μ K e nu i.1 y) ^ 2 :=
    hψ_sq (inc i) y
  simp_rw [hpt, integral_const_mul]
  have hnorm1 : ∫ y, (eigenContFun μ K e nu i.1 y) ^ 2 ∂μ = 1 := by
    have he1 : ‖(eigenContFun μ K e nu i.1).toLp 2 μ ℝ‖ ^ 2 = 1 := by
      rw [eigenContFun_toLp hTe (hF_pos i.1 i.2), e.orthonormal.1 i.1, one_pow]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def] at he1
    rw [← he1]
    refine integral_congr_ae ?_
    filter_upwards [(eigenContFun μ K e nu i.1).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with
      y hy
    rw [hy, RCLike.inner_apply, conj_trivial, sq]
  rw [hnorm1, mul_one]

end MercerComparison

end MeasureTheory
