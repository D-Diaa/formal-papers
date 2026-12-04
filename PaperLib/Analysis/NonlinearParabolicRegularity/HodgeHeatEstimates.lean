module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HodgeHeatOp

import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Density of Tangential Hodge Eigenfunctions and Winkler–Cao Clauses 4 and 5a

This module proves density of finite linear combinations of tangential Hodge eigenfunctions in
`L^q(Ω; ℝⁿ)` (`1 ≤ q < ∞`) and lifts the finite-sum Bochner short-time bounds of `HodgeHeatOp`
to establish Winkler–Cao Clauses 4 and 5a for `hodgeGradPropOp`:

* `exists_hodgeFiniteSum_approx_vecLp`: finite linear combinations of Hodge eigenfunctions are
  dense in `L^q(Ω; ℝⁿ)` for every `1 ≤ q < ∞`.
* `exists_norm_hodgeGradPropOp_bounds`: uniform dispersive (`2 ≤ q ≤ p < ∞`, `t > 0`) and
  `p`-independent self-norm (`2 ≤ p < ∞`, `t ≥ 0`) exponential decay estimates for
  `hodgeGradPropOp H` at spectral gap `H.gap > 0`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal ContDiff Distributions InnerProductSpace BigOperators

namespace TauCeti.PDE

/-! ### Section 1: Density of Finite Hodge Eigenfunction Sums in `L^q(Ω; ℝⁿ)` (`1 ≤ q < ∞`) -/

section HodgeDensity

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma denseRange_toLp_of_regular {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Opens E} {μ : Measure U} {q : ℝ≥0∞} [Fact (1 ≤ q)] [μ.Regular] (hq : q ≠ ⊤) :
    DenseRange (TestFunction.toLp (n := (⊤ : ℕ∞)) (F := F) q μ) :=
  TestFunction.denseRange_toLp hq

/-- Test functions `𝓓(Ω, ℝⁿ)` are dense in `L^q(Ω; ℝⁿ)` for `1 ≤ q < ∞`. -/
private theorem exists_testFunction_approx_vecLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqt : q < ⊤)
    (V : Lp (EuclideanSpace ℝ (Fin n)) q
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin n)),
      ‖V - TestFunction.ambientToLp q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) φ‖ < ε := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  let μΩ : Measure Ω := volume.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))
  have hmp : MeasurePreserving (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) μΩ μ :=
    ⟨continuous_subtype_val.measurable, map_comap_subtype_coe Ω.isOpen.measurableSet volume⟩
  have hreg : μΩ.Regular :=
    Measure.Regular.comap' volume Ω.isOpen.isOpenEmbedding_subtypeVal
  let L : Lp (EuclideanSpace ℝ (Fin n)) q μ →ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin n)) q μΩ :=
    Lp.compMeasurePreservingₗᵢ ℝ Subtype.val hmp
  have hdense := @denseRange_toLp_of_regular _ (EuclideanSpace ℝ (Fin n)) _ _ _ _ _ _ _ _
    Ω μΩ q _ hreg hqt.ne
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hdense (L V)) ε hε
  refine ⟨φ, ?_⟩
  have hLφ : L (TestFunction.ambientToLp q μ φ) = TestFunction.toLp q μΩ φ := by
    rw [Lp.ext_iff]
    have h1 : (L (TestFunction.ambientToLp q μ φ) : Ω → EuclideanSpace ℝ (Fin n))
        =ᵐ[μΩ] (TestFunction.ambientToLp q μ φ : _ → _) ∘ Subtype.val :=
      Lp.coeFn_compMeasurePreserving _ hmp
    have h2 : ((TestFunction.ambientToLp q μ φ : _ → _) ∘ Subtype.val)
        =ᵐ[μΩ] fun x : Ω ↦ φ x :=
      hmp.quasiMeasurePreserving.ae_eq_comp (TestFunction.coeFn_ambientToLp φ)
    exact (h1.trans h2).trans (TestFunction.coeFn_toLp φ).symm
  have hnorm : ‖V - TestFunction.ambientToLp q μ φ‖ =
      dist (L V) (TestFunction.toLp q μΩ φ) := by
    rw [dist_eq_norm, ← hLφ, ← map_sub, L.norm_map]
  rwa [hnorm]

/-- Iterated Euclidean Laplacian `Δ^k` on vector-valued maps `ℝⁿ → ℝⁿ`. -/
private def iterLapVec :
    ℕ → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  | 0, f => f
  | k + 1, f => Laplacian.laplacian (iterLapVec k f)

private lemma iterLapVec_contDiff (k : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iterLapVec k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.laplacian (m := ∞) (by simp)

private lemma tsupport_iterLapVec_subset (k : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    tsupport (iterLapVec k f) ⊆ tsupport f := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (TauCeti.tsupport_laplacian_subset (iterLapVec k f)).trans ih

private lemma integral_inner_hodgeEigfun_laplacian_of_tsupport
    (H : HodgeEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (j : H.idx) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : tsupport f ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∫ x in (Ω : Set _), ⟪H.eigfun j x, Laplacian.laplacian f x⟫_ℝ =
      (-(H.eigval j)) * ∫ x in (Ω : Set _), ⟪H.eigfun j x, f x⟫_ℝ := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  have hcoord : ∀ i : Fin n,
      ∫ x in SΩ, H.eigfun j x i * (Laplacian.laplacian f x i) =
        (-(H.eigval j)) * ∫ x in SΩ, H.eigfun j x i * f x i := fun i ↦ by
    let ui : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ H.eigfun j x i
    let vi : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x i
    have hui_cd : ContDiff ℝ 2 ui :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        (H.eigfun_contDiff j)).of_le (by simp)
    have hvi_cd : ContDiff ℝ 2 vi :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        hf_cd).of_le (by simp)
    have hlap_vi : ∀ x, Laplacian.laplacian f x i = Laplacian.laplacian vi x := fun x ↦ by
      have hproj := (hf_cd.of_le (by simp)).contDiffAt (x := x)
        |>.laplacian_CLM_comp_left
          (l := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      exact hproj.symm
    have hvi_fr : ∀ x ∈ frontier SΩ, vi x = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport f := fun h ↦ hx.2 (Ω.isOpen.interior_eq.symm ▸ hf_supp h)
      simp [vi, image_eq_zero_of_notMem_tsupport hnot]
    have hgrad_vi_fr : ∀ x ∈ frontier SΩ, gradient vi x = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport f := fun h ↦ hx.2 (Ω.isOpen.interior_eq.symm ▸ hf_supp h)
      have hnot_vi : x ∉ tsupport vi := fun h ↦
        hnot (closure_mono (fun y hy ↦ by
          intro h0; exact hy (by simp [vi, h0])) h)
      have hfd0 : fderiv ℝ vi x = 0 := fderiv_of_notMem_tsupport ℝ hnot_vi
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ vi x) = 0
      rw [hfd0, map_zero]
    have hg1 := greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hvi_cd
      (hui_cd.of_le (by norm_num))
    have hg2 := greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hui_cd
      (hvi_cd.of_le (by norm_num))
    have hsurf1 : ∫ x, ui x * ⟪gradient vi x, gradient ρ x⟫_ℝ ∂(surfaceMeasure SΩ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_surfaceMeasure_frontier SΩ] with x hx
      change ui x * ⟪gradient vi x, gradient ρ x⟫_ℝ = 0
      rw [hgrad_vi_fr x hx, inner_zero_left, mul_zero]
    have hsurf2 : ∫ x, vi x * ⟪gradient ui x, gradient ρ x⟫_ℝ ∂(surfaceMeasure SΩ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_surfaceMeasure_frontier SΩ] with x hx
      change vi x * ⟪gradient ui x, gradient ρ x⟫_ℝ = 0
      rw [hvi_fr x hx, zero_mul]
    rw [hsurf1, sub_zero] at hg1
    rw [hsurf2, sub_zero] at hg2
    have hsym : ∫ x in SΩ, ⟪gradient vi x, gradient ui x⟫_ℝ =
        ∫ x in SΩ, ⟪gradient ui x, gradient vi x⟫_ℝ :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
    have hlap_eq : ∫ x in SΩ, Laplacian.laplacian vi x * ui x =
        ∫ x in SΩ, Laplacian.laplacian ui x * vi x := by
      rw [hg1, hsym, ← hg2]
    have hleft : ∫ x in SΩ, H.eigfun j x i * (Laplacian.laplacian f x i) =
        ∫ x in SΩ, Laplacian.laplacian vi x * ui x :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by
        rw [hlap_vi x, mul_comm]
    have hright : ∫ x in SΩ, Laplacian.laplacian ui x * vi x =
        (-(H.eigval j)) * ∫ x in SΩ, H.eigfun j x i * f x i := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
      change Laplacian.laplacian (fun y ↦ H.eigfun j y i) x * f x i =
        -(H.eigval j) * (H.eigfun j x i * f x i)
      rw [H.eigfun_laplacian j i x (subset_closure hx), mul_assoc]
    rw [hleft, hlap_eq, hright]
  have hinner_eq : ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Continuous g →
      ∫ x in SΩ, ⟪H.eigfun j x, g x⟫_ℝ = ∑ i : Fin n, ∫ x in SΩ, H.eigfun j x i * g x i := by
    intro g hg
    have hpt : ∀ x, ⟪H.eigfun j x, g x⟫_ℝ = ∑ i : Fin n, H.eigfun j x i * g x i := fun x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    simp_rw [hpt]
    exact integral_finsetSum Finset.univ fun i _ ↦
      ((((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
        (H.eigfun_contDiff j).continuous).mul
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
          hg)).continuousOn.integrableOn_compact
            hΩ.isCompact_closure).mono_set subset_closure
  have hlap_cont : Continuous (Laplacian.laplacian f) :=
    (hf_cd.of_le (by simp)).continuous_laplacian
  rw [hinner_eq (Laplacian.laplacian f) hlap_cont, hinner_eq f hf_cd.continuous, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

private lemma eigval_pow_mul_inner_testFunction
    (H : HodgeEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (j : H.idx) (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    ∫ x in (Ω : Set _), ⟪H.eigfun j x, iterLapVec k φ x⟫_ℝ =
      (-(H.eigval j)) ^ k * ∫ x in (Ω : Set _), ⟪H.eigfun j x, φ x⟫_ℝ := by
  induction k with
  | zero => simp [iterLapVec]
  | succ k ih =>
    change ∫ x in (Ω : Set _), ⟪H.eigfun j x, Laplacian.laplacian (iterLapVec k φ) x⟫_ℝ = _
    rw [integral_inner_hodgeEigfun_laplacian_of_tsupport H hρ_cd hρ_pos hρ_zero hρ_norm j
      (iterLapVec_contDiff k φ.contDiff)
      ((tsupport_iterLapVec_subset k φ).trans φ.tsupport_subset), ih, pow_succ', mul_assoc]

private lemma tsum_sub_finset_norm_le {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ι → E} {a : ι → ℝ} (ha_nn : ∀ j, 0 ≤ a j) (ha_sum : Summable a)
    (hbd : ∀ j, ‖f j‖ ≤ a j) (F : Finset ι) :
    ‖(∑' j, f j) - ∑ j ∈ F, f j‖ ≤ (∑' j, a j) - ∑ j ∈ F, a j := by
  classical
  let fF : ι → E := fun j ↦ if j ∈ F then f j else 0
  let fC : ι → E := fun j ↦ if j ∈ F then 0 else f j
  let aF : ι → ℝ := fun j ↦ if j ∈ F then a j else 0
  let aC : ι → ℝ := fun j ↦ if j ∈ F then 0 else a j
  have hf_sum : Summable f := Summable.of_norm_bounded ha_sum hbd
  have hfF_sum : Summable fF :=
    summable_of_ne_finset_zero (s := F) (fun j hj ↦ by simp [fF, hj])
  have haF_sum : Summable aF :=
    summable_of_ne_finset_zero (s := F) (fun j hj ↦ by simp [aF, hj])
  have haC_sum : Summable aC :=
    Summable.of_nonneg_of_le
      (fun j ↦ by dsimp only [aC]; split_ifs <;> [exact le_rfl; exact ha_nn j])
      (fun j ↦ by dsimp only [aC]; split_ifs <;> [exact ha_nn j; exact le_rfl]) ha_sum
  have hfC_bd : ∀ j, ‖fC j‖ ≤ aC j := fun j ↦ by
    dsimp only [fC, aC]
    by_cases hj : j ∈ F <;> simp [hj, hbd j]
  have hfC_sum : Summable fC := Summable.of_norm_bounded haC_sum hfC_bd
  have hsum_fF : ∑ j ∈ F, f j = ∑' j, fF j := by
    rw [tsum_eq_sum (s := F) (fun j hj ↦ by simp [fF, hj])]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [fF, hj]
  have hsum_aF : ∑ j ∈ F, a j = ∑' j, aF j := by
    rw [tsum_eq_sum (s := F) (fun j hj ↦ by simp [aF, hj])]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [aF, hj]
  have hsub_f : (∑' j, f j) - ∑ j ∈ F, f j = ∑' j, fC j := by
    rw [hsum_fF, ← hf_sum.tsum_sub hfF_sum]
    exact tsum_congr fun j ↦ by dsimp only [fF, fC]; by_cases hj : j ∈ F <;> simp [hj]
  have hsub_a : (∑' j, a j) - ∑ j ∈ F, a j = ∑' j, aC j := by
    rw [hsum_aF, ← ha_sum.tsum_sub haF_sum]
    exact tsum_congr fun j ↦ by dsimp only [aF, aC]; by_cases hj : j ∈ F <;> simp [hj]
  have hfC_norm_sum : Summable (fun j ↦ ‖fC j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfC_bd haC_sum
  rw [hsub_f, hsub_a]
  exact (norm_tsum_le_tsum_norm hfC_norm_sum).trans
    (hfC_norm_sum.tsum_le_tsum hfC_bd haC_sum)

/-- Every test function `φ ∈ 𝓓(Ω, ℝⁿ)` is approximated arbitrarily closely in `L^q(Ω; ℝⁿ)`
(`1 ≤ q < ∞`) by a finite linear combination of tangential Hodge eigenfunctions. -/
private theorem exists_hodgeFiniteSum_approx_testFunction
    (H : HodgeEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqt : q < ⊤)
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset H.idx) (c : H.idx → ℝ)
      (W : Lp (EuclideanSpace ℝ (Fin n)) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      ((W : _ → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ ∑ j ∈ F, c j • H.eigfun j x) ∧
      ‖TestFunction.ambientToLp q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) φ - W‖ < ε := by
  classical
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let φ_L2 : Lp (EuclideanSpace ℝ (Fin n)) 2 μ := TestFunction.ambientToLp 2 μ φ
  let c : H.idx → ℝ := fun j ↦ H.basis.repr φ_L2 j
  have hc_int : ∀ j : H.idx, c j = ∫ x in SΩ, ⟪H.eigfun j x, φ x⟫_ℝ := fun j ↦ by
    dsimp only [c]
    rw [H.basis.repr_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [H.eigfun_ae j,
      TestFunction.coeFn_ambientToLp (p := 2) (ν := μ) φ] with x hx1 hx2
    rw [hx1, hx2]
  -- Rapid decay of Fourier coefficients `c j` via `m`-fold integration by parts.
  let m : ℕ := H.polyBoundDeg 0 + H.traceOrder
  have hiter_cont : Continuous (iterLapVec m φ) := (iterLapVec_contDiff m φ.contDiff).continuous
  have hiter_mem2 : MemLp (iterLapVec m φ) 2 μ := by
    obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hiter_cont.continuousOn
    exact MemLp.of_bound
      ((hiter_cont.continuousOn.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) B
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
  let ψ_L2 : Lp (EuclideanSpace ℝ (Fin n)) 2 μ := hiter_mem2.toLp (iterLapVec m φ)
  let C_m : ℝ := 2 ^ m * (‖φ_L2‖ + ‖ψ_L2‖)
  have hCm_nn : 0 ≤ C_m := by positivity
  have hc_decay : ∀ j : H.idx, |c j| ≤ C_m * (1 + H.eigval j)⁻¹ ^ m := fun j ↦ by
    have hμj : 0 ≤ H.eigval j := H.eigval_nonneg j
    have h1_pos : 0 < 1 + H.eigval j := by linarith
    have hc_le_phi : |c j| ≤ ‖φ_L2‖ := by
      dsimp only [c]
      rw [H.basis.repr_apply_apply]
      calc |⟪H.basis j, φ_L2⟫_ℝ| ≤ ‖H.basis j‖ * ‖φ_L2‖ := abs_real_inner_le_norm _ _
        _ = ‖φ_L2‖ := by rw [H.basis.orthonormal.1 j, one_mul]
    have hpow_le_psi : (H.eigval j) ^ m * |c j| ≤ ‖ψ_L2‖ := by
      have heq := eigval_pow_mul_inner_testFunction H hρ_cd hρ_pos hρ_zero hρ_norm j φ m
      rw [← hc_int j] at heq
      have hinner_psi : ⟪H.basis j, ψ_L2⟫_ℝ = ∫ x in SΩ, ⟪H.eigfun j x, iterLapVec m φ x⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [H.eigfun_ae j, hiter_mem2.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]
      have habs : |⟪H.basis j, ψ_L2⟫_ℝ| = (H.eigval j) ^ m * |c j| := by
        rw [hinner_psi, heq, abs_mul, abs_pow, abs_neg, abs_of_nonneg hμj]
      rw [← habs]
      calc |⟪H.basis j, ψ_L2⟫_ℝ| ≤ ‖H.basis j‖ * ‖ψ_L2‖ := abs_real_inner_le_norm _ _
        _ = ‖ψ_L2‖ := by rw [H.basis.orthonormal.1 j, one_mul]
    have hmul_le : (1 + H.eigval j) ^ m * |c j| ≤ C_m := by
      rcases le_or_gt (H.eigval j) 1 with hle1 | hgt1
      · calc (1 + H.eigval j) ^ m * |c j|
            ≤ 2 ^ m * ‖φ_L2‖ :=
              mul_le_mul (pow_le_pow_left₀ h1_pos.le (by linarith) m) hc_le_phi (abs_nonneg _)
                (by positivity)
          _ ≤ 2 ^ m * (‖φ_L2‖ + ‖ψ_L2‖) := by
              have : 0 ≤ ‖ψ_L2‖ := norm_nonneg _
              nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]
      · calc (1 + H.eigval j) ^ m * |c j|
            ≤ (2 * H.eigval j) ^ m * |c j| :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1_pos.le (by linarith) m) (abs_nonneg _)
          _ = 2 ^ m * ((H.eigval j) ^ m * |c j|) := by rw [mul_pow, mul_assoc]
          _ ≤ 2 ^ m * ‖ψ_L2‖ := mul_le_mul_of_nonneg_left hpow_le_psi (by positivity)
          _ ≤ 2 ^ m * (‖φ_L2‖ + ‖ψ_L2‖) := by
              have : 0 ≤ ‖φ_L2‖ := norm_nonneg _
              nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]
    have hinv_pos : 0 < (1 + H.eigval j)⁻¹ ^ m := pow_pos (inv_pos.mpr h1_pos) m
    have hmul2 := mul_le_mul_of_nonneg_right hmul_le hinv_pos.le
    rw [mul_comm ((1 + H.eigval j) ^ m) |c j|, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ h1_pos.ne', one_pow, mul_one] at hmul2
    exact hmul2
  -- Uniform majorant `a j = C_m * C_0 * (1 + μ_j)^{-N}` on `ℝⁿ`.
  let a : H.idx → ℝ := fun j ↦ (C_m * H.polyBoundC 0) * (1 + H.eigval j)⁻¹ ^ H.traceOrder
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
    have := H.polyBoundC_nonneg 0; have := H.eigval_nonneg j; positivity
  have ha_sum : Summable a := H.summable_inv_pow.mul_left (C_m * H.polyBoundC 0)
  have hterm_le : ∀ j (x : EuclideanSpace ℝ (Fin n)), ‖c j • H.eigfun j x‖ ≤ a j := fun j x ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have h1_pos : 0 < 1 + H.eigval j := by linarith [H.eigval_nonneg j]
    have hC0 : 0 ≤ H.polyBoundC 0 := H.polyBoundC_nonneg 0
    calc |c j| * ‖H.eigfun j x‖
        ≤ (C_m * (1 + H.eigval j)⁻¹ ^ m) *
            (H.polyBoundC 0 * (1 + H.eigval j) ^ H.polyBoundDeg 0) :=
          mul_le_mul (hc_decay j) (norm_hodgeEigfun_le H j x) (norm_nonneg _) (by positivity)
      _ = (C_m * H.polyBoundC 0) *
            (((1 + H.eigval j)⁻¹ ^ H.polyBoundDeg 0 * (1 + H.eigval j) ^ H.polyBoundDeg 0) *
              (1 + H.eigval j)⁻¹ ^ H.traceOrder) := by
          dsimp only [m]; rw [pow_add]; ring
      _ = a j := by
          rw [← mul_pow, inv_mul_cancel₀ h1_pos.ne', one_pow, one_mul]
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ∑' j : H.idx, c j • H.eigfun j x
  have hg_cont : Continuous g :=
    continuous_tsum (fun j ↦ (H.eigfun_contDiff j).continuous.const_smul (c j)) ha_sum hterm_le
  have htail_bound : ∀ (F : Finset H.idx) (x : EuclideanSpace ℝ (Fin n)),
      ‖g x - ∑ j ∈ F, c j • H.eigfun j x‖ ≤ (∑' j : H.idx, a j) - ∑ j ∈ F, a j :=
    fun F x ↦ tsum_sub_finset_norm_le ha_nn ha_sum (fun j ↦ hterm_le j x) F
  -- Identify `g =ᵐ[μ] φ` via uniqueness of `L²` limits.
  have hg_mem2 : MemLp g 2 μ := by
    obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hg_cont.continuousOn
    exact MemLp.of_bound
      ((hg_cont.continuousOn.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) B
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
  have hg_eq_phi : g =ᵐ[μ] φ := by
    have htend_g : Tendsto (fun F : Finset H.idx ↦ ∑ j ∈ F, c j • H.basis j)
        atTop (𝓝 (hg_mem2.toLp g)) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      let Mv : ℝ := Real.sqrt (volume.real SΩ) + 1
      have hMv_pos : 0 < Mv := by positivity
      have hhas := Metric.tendsto_nhds.mp ha_sum.hasSum (δ / Mv) (div_pos hδ hMv_pos)
      have hsum_cont : ∀ F : Finset H.idx, Continuous (fun x ↦ ∑ j ∈ F, c j • H.eigfun j x) := by
        intro F
        induction F using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert b s hb ih =>
          simp_rw [Finset.sum_insert hb]
          exact (((H.eigfun_contDiff b).continuous.const_smul (c b)).add ih)
      have hF_ae_all : ∀ F : Finset H.idx,
          ((∑ j ∈ F, c j • H.basis j :
              Lp (EuclideanSpace ℝ (Fin n)) 2 μ) : _ → EuclideanSpace ℝ (Fin n))
            =ᵐ[μ] fun x ↦ ∑ j ∈ F, c j • H.eigfun j x := by
        intro F
        induction F using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 μ
        | insert b s hb ih =>
          rw [Finset.sum_insert hb]
          filter_upwards [Lp.coeFn_add (c b • H.basis b) (∑ j ∈ s, c j • H.basis j),
            Lp.coeFn_smul (c b) (H.basis b), H.eigfun_ae b, ih] with x hadd hsm hae hs
          rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hae, hs, Finset.sum_insert hb]
      filter_upwards [hhas] with F hF
      rw [dist_eq_norm, Lp.norm_def]
      have hae_sub : ((∑ j ∈ F, c j • H.basis j - hg_mem2.toLp g :
          Lp (EuclideanSpace ℝ (Fin n)) 2 μ) : _ → EuclideanSpace ℝ (Fin n))
          =ᵐ[μ] fun x ↦ (∑ j ∈ F, c j • H.eigfun j x) - g x := by
        filter_upwards [Lp.coeFn_sub (∑ j ∈ F, c j • H.basis j) (hg_mem2.toLp g),
          hF_ae_all F, hg_mem2.coeFn_toLp] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
      have hrem_nn : 0 ≤ (∑' j : H.idx, a j) - ∑ j ∈ F, a j :=
        sub_nonneg.mpr (ha_sum.sum_le_tsum F fun j _ ↦ ha_nn j)
      have hrem_lt : (∑' j : H.idx, a j) - ∑ j ∈ F, a j < δ / Mv := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hrem_nn] at hF
        exact hF
      have hdiff_meas : AEStronglyMeasurable (fun x ↦ (∑ j ∈ F, c j • H.eigfun j x) - g x) μ :=
        ((hsum_cont F).sub hg_cont).aestronglyMeasurable
      have heLp_le : eLpNorm (fun x ↦ (∑ j ∈ F, c j • H.eigfun j x) - g x) 2 μ ≤
          (μ univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
            ENNReal.ofReal ((∑' j : H.idx, a j) - ∑ j ∈ F, a j) := by
        have hbd : ∀ᵐ x ∂μ, ‖(∑ j ∈ F, c j • H.eigfun j x) - g x‖ ≤
            (∑' j : H.idx, a j) - ∑ j ∈ F, a j :=
          Eventually.of_forall fun x ↦ by rw [norm_sub_rev]; exact htail_bound F x
        exact eLpNorm_le_of_ae_bound hdiff_meas hbd
      rw [eLpNorm_congr_ae hae_sub]
      have hμ_fin : μ univ ≠ ⊤ := measure_ne_top μ univ
      have hμ_r : (μ univ).toReal = volume.real SΩ := by simp [μ, Measure.real]
      have htoReal : (eLpNorm (fun x ↦ (∑ j ∈ F, c j • H.eigfun j x) - g x) 2 μ).toReal ≤
          ((∑' j : H.idx, a j) - ∑ j ∈ F, a j) * Real.sqrt (volume.real SΩ) := by
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ_fin)
            ENNReal.ofReal_ne_top)
          heLp_le
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrem_nn, ← ENNReal.toReal_rpow, hμ_r] at htr
        have h2r : (2 : ℝ≥0∞).toReal⁻¹ = (1 : ℝ) / 2 := by norm_num
        rw [h2r, ← Real.sqrt_eq_rpow, mul_comm] at htr
        exact htr
      calc (eLpNorm (fun x ↦ (∑ j ∈ F, c j • H.eigfun j x) - g x) 2 μ).toReal
          ≤ ((∑' j : H.idx, a j) - ∑ j ∈ F, a j) * Real.sqrt (volume.real SΩ) := htoReal
        _ ≤ ((∑' j : H.idx, a j) - ∑ j ∈ F, a j) * Mv :=
            mul_le_mul_of_nonneg_left (by dsimp only [Mv]; linarith) hrem_nn
        _ < (δ / Mv) * Mv := mul_lt_mul_of_pos_right hrem_lt hMv_pos
        _ = δ := div_mul_cancel₀ δ hMv_pos.ne'
    have hL2_eq : hg_mem2.toLp g = φ_L2 :=
      tendsto_nhds_unique htend_g (H.basis.hasSum_repr φ_L2)
    have hcoe := Lp.ext_iff.mp hL2_eq
    exact hg_mem2.coeFn_toLp.symm.trans (hcoe.trans (TestFunction.coeFn_ambientToLp φ))
  -- Choose `F : Finset H.idx` so the uniform error gives `L^q` distance `< ε`.
  have hq_pos : 0 < q.toReal := by
    have h1 : (1 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hqt.ne (Fact.out : (1 : ℝ≥0∞) ≤ q)
    linarith
  let Mq : ℝ := (volume.real SΩ) ^ q.toReal⁻¹ + 1
  have hMq_pos : 0 < Mq := by positivity
  have hhas_q := Metric.tendsto_nhds.mp ha_sum.hasSum (ε / Mq) (div_pos hε hMq_pos)
  obtain ⟨F, hF⟩ := hhas_q.exists
  have hrem_nn : 0 ≤ (∑' j : H.idx, a j) - ∑ j ∈ F, a j :=
    sub_nonneg.mpr (ha_sum.sum_le_tsum F fun j _ ↦ ha_nn j)
  have hrem_lt : (∑' j : H.idx, a j) - ∑ j ∈ F, a j < ε / Mq := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hrem_nn] at hF
    exact hF
  have hsumF_cont : Continuous (fun x ↦ ∑ j ∈ F, c j • H.eigfun j x) := by
    clear hF hrem_nn hrem_lt
    induction F using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact (((H.eigfun_contDiff b).continuous.const_smul (c b)).add ih)
  have hW_mem : MemLp (fun x ↦ ∑ j ∈ F, c j • H.eigfun j x) q μ := by
    obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hsumF_cont.continuousOn
    exact MemLp.of_bound
      ((hsumF_cont.continuousOn.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) B
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
  let W : Lp (EuclideanSpace ℝ (Fin n)) q μ := hW_mem.toLp _
  refine ⟨F, c, W, hW_mem.coeFn_toLp, ?_⟩
  rw [Lp.norm_def]
  have hae_diff : ((TestFunction.ambientToLp q μ φ - W :
      Lp (EuclideanSpace ℝ (Fin n)) q μ) : _ → EuclideanSpace ℝ (Fin n))
      =ᵐ[μ] fun x ↦ g x - ∑ j ∈ F, c j • H.eigfun j x := by
    filter_upwards [Lp.coeFn_sub (TestFunction.ambientToLp q μ φ) W,
      TestFunction.coeFn_ambientToLp (p := q) (ν := μ) φ, hg_eq_phi, hW_mem.coeFn_toLp] with
      x hsub h1 h2 h3
    rw [hsub, Pi.sub_apply, h1, ← h2, h3]
  rw [eLpNorm_congr_ae hae_diff]
  have hdiff_meas : AEStronglyMeasurable (fun x ↦ g x - ∑ j ∈ F, c j • H.eigfun j x) μ :=
    (hg_cont.sub hsumF_cont).aestronglyMeasurable
  have heLp_le : eLpNorm (fun x ↦ g x - ∑ j ∈ F, c j • H.eigfun j x) q μ ≤
      (μ univ) ^ q.toReal⁻¹ * ENNReal.ofReal ((∑' j : H.idx, a j) - ∑ j ∈ F, a j) :=
    eLpNorm_le_of_ae_bound hdiff_meas (Eventually.of_forall fun x ↦ htail_bound F x)
  have hμ_fin : μ univ ≠ ⊤ := measure_ne_top μ univ
  have hμ_r : (μ univ).toReal = volume.real SΩ := by simp [μ, Measure.real]
  have htoReal : (eLpNorm (fun x ↦ g x - ∑ j ∈ F, c j • H.eigfun j x) q μ).toReal ≤
      ((∑' j : H.idx, a j) - ∑ j ∈ F, a j) * (volume.real SΩ) ^ q.toReal⁻¹ := by
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hμ_fin)
        ENNReal.ofReal_ne_top)
      heLp_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrem_nn, ← ENNReal.toReal_rpow, hμ_r,
      mul_comm] at htr
    exact htr
  calc (eLpNorm (fun x ↦ g x - ∑ j ∈ F, c j • H.eigfun j x) q μ).toReal
      ≤ ((∑' j : H.idx, a j) - ∑ j ∈ F, a j) * (volume.real SΩ) ^ q.toReal⁻¹ := htoReal
    _ ≤ ((∑' j : H.idx, a j) - ∑ j ∈ F, a j) * Mq :=
        mul_le_mul_of_nonneg_left (by dsimp only [Mq]; linarith) hrem_nn
    _ < (ε / Mq) * Mq := mul_lt_mul_of_pos_right hrem_lt hMq_pos
    _ = ε := div_mul_cancel₀ ε hMq_pos.ne'

/-- **Density of finite Hodge eigenfunction sums in `L^q(Ω; ℝⁿ)`** (`1 ≤ q < ∞`). -/
theorem exists_hodgeFiniteSum_approx_vecLp
    (H : HodgeEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqt : q < ⊤)
    (V : Lp (EuclideanSpace ℝ (Fin n)) q
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset H.idx) (c : H.idx → ℝ)
      (W : Lp (EuclideanSpace ℝ (Fin n)) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      ((W : _ → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ ∑ j ∈ F, c j • H.eigfun j x) ∧
      ‖V - W‖ < ε := by
  obtain ⟨φ, hφ⟩ := exists_testFunction_approx_vecLp q hqt V (half_pos hε)
  obtain ⟨F, c, W, hW_ae, hW⟩ :=
    exists_hodgeFiniteSum_approx_testFunction H hρ_cd hρ_pos hρ_zero hρ_norm q hqt φ (half_pos hε)
  refine ⟨F, c, W, hW_ae, ?_⟩
  let φ_Lp : Lp (EuclideanSpace ℝ (Fin n)) q
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    TestFunction.ambientToLp q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) φ
  have htri : ‖V - W‖ ≤ ‖V - φ_Lp‖ + ‖φ_Lp - W‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (V - φ_Lp) (φ_Lp - W)
  have h1 : ‖V - φ_Lp‖ < ε / 2 := hφ
  have h2 : ‖φ_Lp - W‖ < ε / 2 := hW
  linarith

private lemma opNorm_bound_of_dense_hodgeFiniteSum
    (H : HodgeEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hqt : q < ⊤)
    (T : Lp (EuclideanSpace ℝ (Fin n)) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hdense : ∀ (F : Finset H.idx) (c : H.idx → ℝ)
      (W : Lp (EuclideanSpace ℝ (Fin n)) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      ((W : _ → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ ∑ j ∈ F, c j • H.eigfun j x) → ‖T W‖ ≤ K * ‖W‖)
    (V : Lp (EuclideanSpace ℝ (Fin n)) q
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖T V‖ ≤ K * ‖V‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let M : ℝ := ‖T‖ + K + 1
  have hM_pos : 0 < M := by have : 0 ≤ ‖T‖ := norm_nonneg T; positivity
  obtain ⟨F, c, W, hW_ae, hVW⟩ :=
    exists_hodgeFiniteSum_approx_vecLp H hρ_cd hρ_pos hρ_zero hρ_norm q hqt V (div_pos hε hM_pos)
  have hTW : ‖T W‖ ≤ K * ‖W‖ := hdense F c W hW_ae
  have hW_le : ‖W‖ ≤ ‖V‖ + ‖V - W‖ := by
    have h1 := norm_add_le V (W - V)
    rw [add_sub_cancel, norm_sub_rev] at h1
    exact h1
  have hTV : ‖T V‖ ≤ ‖T (V - W)‖ + ‖T W‖ := by
    have h1 := norm_add_le (T (V - W)) (T W)
    rw [← map_add, sub_add_cancel] at h1
    exact h1
  have hTdiff : ‖T (V - W)‖ ≤ ‖T‖ * ‖V - W‖ := T.le_opNorm (V - W)
  have hstep : ‖T V‖ ≤ K * ‖V‖ + (‖T‖ + K) * ‖V - W‖ := by
    have hKW : K * ‖W‖ ≤ K * (‖V‖ + ‖V - W‖) := mul_le_mul_of_nonneg_left hW_le hK
    linarith
  have herr : (‖T‖ + K) * ‖V - W‖ ≤ ε := by
    have hnn : 0 ≤ ‖T‖ + K := add_nonneg (norm_nonneg T) hK
    calc (‖T‖ + K) * ‖V - W‖ ≤ M * ‖V - W‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hVW.le hM_pos.le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  linarith

end HodgeDensity

/-! ### Section 2: Winkler–Cao Clauses 4 and 5a for `hodgeGradPropOp` -/

section HodgeDispersiveBounds

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Winkler–Cao Clauses 4 and 5a for `hodgeGradPropOp`**:
there exists `k₃ ≥ 1` such that for all `2 ≤ q ≤ p < ∞`, `t > 0`, and `V ∈ L^q(Ω; ℝⁿ)`:
1. `‖hodgeGradPropOp H q p t V‖ ≤ k₃ (1 + t^{-(n/2)(1/q - 1/p)}) e^{-H.gap · t} ‖V‖`;
2. `‖hodgeGradPropOp H p p t V‖ ≤ k₃ e^{-H.gap · t} ‖V‖` for all `t ≥ 0` and `2 ≤ p < ∞`. -/
theorem exists_norm_hodgeGradPropOp_bounds
    (S : NeumannEigenbasis hn Ω hΩ ρ) (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ k₃ : ℝ, 1 ≤ k₃ ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], 2 ≤ q → q ≤ p → p < ⊤ →
        ∀ {t : ℝ}, 0 < t →
          ∀ V : Lp (EuclideanSpace ℝ (Fin n)) q
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
            ‖hodgeGradPropOp H q p t V‖ ≤
              k₃ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
                Real.exp (-H.gap * t) * ‖V‖) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ⊤ →
        ∀ {t : ℝ}, 0 ≤ t →
          ∀ V : Lp (EuclideanSpace ℝ (Fin n)) p
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
            ‖hodgeGradPropOp H p p t V‖ ≤ k₃ * Real.exp (-H.gap * t) * ‖V‖) := by
  obtain ⟨C_s, hCs_pos, hshort⟩ :=
    exists_norm_hodgeHeatOp_finiteSum_shortTime S H hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨C_0, hC0_pos, hself⟩ :=
    exists_norm_hodgeHeatOp_finiteSum_self_shortTime S H hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨C_H, hCH_nn, hharm⟩ := exists_norm_hodgeHarmonicProjOp_bound H
  obtain ⟨C_L, hCL_nn, hlarge⟩ := exists_norm_hodgeGradPropOp_largeTime H
  let k₃ : ℝ := max 1 (max (Real.exp H.gap * (C_s + C_H))
    (max (Real.exp H.gap * (C_0 + C_H)) C_L))
  have hk₃_ge1 : 1 ≤ k₃ := le_max_left _ _
  have hk₃_short : Real.exp H.gap * (C_s + C_H) ≤ k₃ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hk₃_self : Real.exp H.gap * (C_0 + C_H) ≤ k₃ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hk₃_large : C_L ≤ k₃ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨k₃, hk₃_ge1, ?_, ?_⟩
  · intro q p _ _ hq2 hqp hpt t ht V
    have hqt : q < ⊤ := lt_of_le_of_lt hqp hpt
    rcases le_or_gt t 1 with ht1 | ht1
    · have hheat : ‖hodgeHeatOp H q p t V‖ ≤
          C_s * t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) * ‖V‖ :=
        opNorm_bound_of_dense_hodgeFiniteSum H hρ_cd hρ_pos hρ_zero hρ_norm hqt
          (hodgeHeatOp H q p t) (mul_nonneg hCs_pos.le (Real.rpow_nonneg ht.le _))
          (fun F c W hW ↦ hshort q p hq2 hqp hpt ht ht1 F c W hW) V
      have hpr : ‖hodgeHarmonicProjOp H q p V‖ ≤ C_H * ‖V‖ := hharm q p hqp V
      have hsub : hodgeGradPropOp H q p t V =
          hodgeHeatOp H q p t V - hodgeHarmonicProjOp H q p V :=
        hodgeGradPropOp_eq_sub_harmonic H q p ht V
      rw [hsub]
      have hexp1 : 1 ≤ Real.exp H.gap * Real.exp (-H.gap * t) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [H.gap_pos])
      have hpow_nn : 0 ≤ t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) := Real.rpow_nonneg ht.le _
      calc ‖hodgeHeatOp H q p t V - hodgeHarmonicProjOp H q p V‖
          ≤ ‖hodgeHeatOp H q p t V‖ + ‖hodgeHarmonicProjOp H q p V‖ := norm_sub_le _ _
        _ ≤ C_s * t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) * ‖V‖ + C_H * ‖V‖ :=
            add_le_add hheat hpr
        _ ≤ (C_s + C_H) * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) * ‖V‖ := by
            have h1 : C_s * t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) + C_H ≤
                (C_s + C_H) * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) := by
              nlinarith
            simpa [add_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg V)
        _ ≤ (Real.exp H.gap * (C_s + C_H)) *
              (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-H.gap * t) * ‖V‖ := by
            have hbase_nn : 0 ≤ (C_s + C_H) *
                (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) * ‖V‖ := by positivity
            have h2 := mul_le_mul_of_nonneg_left hexp1 hbase_nn
            nlinarith
        _ ≤ k₃ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-H.gap * t) * ‖V‖ := by
            gcongr
    · have hL := hlarge q p hqp ht1.le V
      have hpow_nn : 0 ≤ t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) := Real.rpow_nonneg ht.le _
      calc ‖hodgeGradPropOp H q p t V‖
          ≤ C_L * Real.exp (-H.gap * t) * ‖V‖ := hL
        _ ≤ k₃ * Real.exp (-H.gap * t) * ‖V‖ := by gcongr
        _ ≤ k₃ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-H.gap * t) * ‖V‖ := by
            have hk_nn : 0 ≤ k₃ := by linarith
            have hexp_nn : 0 ≤ Real.exp (-H.gap * t) := (Real.exp_pos _).le
            have hV_nn : 0 ≤ ‖V‖ := norm_nonneg V
            have h1 : k₃ ≤ k₃ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) := by
              nlinarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hexp_nn) hV_nn
  · intro p _ hp2 hpt t ht V
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hodgeGradPropOp_zero_self H p, ContinuousLinearMap.id_apply, mul_zero, Real.exp_zero,
        mul_one]
      exact le_mul_of_one_le_left (norm_nonneg V) hk₃_ge1
    · rcases le_or_gt t 1 with ht1 | ht1
      · have hheat : ‖hodgeHeatOp H p p t V‖ ≤ C_0 * ‖V‖ :=
          opNorm_bound_of_dense_hodgeFiniteSum H hρ_cd hρ_pos hρ_zero hρ_norm hpt
            (hodgeHeatOp H p p t) hC0_pos.le
            (fun F c W hW ↦ hself p hp2 hpt ht_pos ht1 F c W hW) V
        have hpr : ‖hodgeHarmonicProjOp H p p V‖ ≤ C_H * ‖V‖ := hharm p p le_rfl V
        have hsub : hodgeGradPropOp H p p t V =
            hodgeHeatOp H p p t V - hodgeHarmonicProjOp H p p V :=
          hodgeGradPropOp_eq_sub_harmonic H p p ht_pos V
        rw [hsub]
        have hexp1 : 1 ≤ Real.exp H.gap * Real.exp (-H.gap * t) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [H.gap_pos])
        calc ‖hodgeHeatOp H p p t V - hodgeHarmonicProjOp H p p V‖
            ≤ ‖hodgeHeatOp H p p t V‖ + ‖hodgeHarmonicProjOp H p p V‖ := norm_sub_le _ _
          _ ≤ (C_0 + C_H) * ‖V‖ := by linarith
          _ ≤ (Real.exp H.gap * (C_0 + C_H)) * Real.exp (-H.gap * t) * ‖V‖ := by
              have hbase_nn : 0 ≤ (C_0 + C_H) * ‖V‖ := by positivity
              have h2 := mul_le_mul_of_nonneg_left hexp1 hbase_nn
              nlinarith
          _ ≤ k₃ * Real.exp (-H.gap * t) * ‖V‖ := by gcongr
      · exact (hlarge p p le_rfl ht1.le V).trans (by gcongr)

end HodgeDispersiveBounds

end TauCeti.PDE
