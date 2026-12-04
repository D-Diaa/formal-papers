module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Parseval

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.RingTheory.Polynomial.Chebyshev.Basis

/-!
# Chebyshev Subspace Projector and Integer-Order Weighted Chebyshev--Sobolev Spaces

Reusable $L^2(\mu_T)$ Chebyshev subspace projections, weighted-to-Lebesgue and $L^q(\mu_T)$
embeddings, and integer-order Chebyshev-weighted Sobolev Hilbert spaces $H^m_T((-1, 1))$.

## Main definitions

* `PaperLib.Polynomial.Chebyshev.chebyshevSubspace`,
  `PaperLib.Polynomial.Chebyshev.chebyshevProjectorSub`,
  `PaperLib.Polynomial.Chebyshev.chebyshevProjector`: degree-$N$ polynomial subspace in
  $L^2(\mu_T)$ and its orthogonal projection.
* `PaperLib.Polynomial.Chebyshev.lpTwoToLqMeasureT`: continuous embedding
  $L^2(\mu_T) \to_L L^q(\mu_T)$ for $1 \le q \le 2$.
* `PaperLib.Polynomial.Chebyshev.chebyshevSobolevJetSubmodule`,
  `PaperLib.Polynomial.Chebyshev.ChebyshevSobolevNat`: integer-order Chebyshev-weighted Sobolev
  Hilbert spaces $H^m_T((-1, 1))$ with derivative coordinate maps `derivCoord`, `toL2`,
  `zeroEquivL2`, `lowerOrder`, `derivStep`, `ofPolynomial`, `ofContDiffOn`, and continuous
  representative embedding `toContinuousMap` ($H^1_T \hookrightarrow C([-1, 1])$).

## Main results

* `PaperLib.Polynomial.Chebyshev.finrank_chebyshevSubspace`,
  `PaperLib.Polynomial.Chebyshev.eq_chebyshevProjector_iff`,
  `PaperLib.Polynomial.Chebyshev.chebyshevProjector_eq_sum_normalized`,
  `PaperLib.Polynomial.Chebyshev.opNorm_chebyshevProjector_eq_one`,
  `PaperLib.Polynomial.Chebyshev.norm_sub_chebyshevProjector_sq`,
  `PaperLib.Polynomial.Chebyshev.tendsto_chebyshevProjector`,
  `PaperLib.Polynomial.Chebyshev.tendstoUniformlyOn_chebyshevProjector_of_isCompact`:
  dimension, variational characterization, truncated orthonormal expansion, unit operator norm,
  Parseval tail formula, and strong/compact-uniform convergence of the Chebyshev projector.
* `PaperLib.Polynomial.Chebyshev.ae_measureT_iff_ae_Ioo`,
  `PaperLib.Polynomial.Chebyshev.memLp_two_Ioo_of_lp_measureT`,
  `PaperLib.Polynomial.Chebyshev.integrableOn_Ioo_of_lp_measureT`,
  `PaperLib.Polynomial.Chebyshev.integral_sq_Ioo_le_norm_sq`,
  `PaperLib.Polynomial.Chebyshev.integral_abs_Ioo_le_norm`,
  `PaperLib.Polynomial.Chebyshev.norm_lpTwoToLqMeasureT_le`: weighted-to-Lebesgue and
  $L^2(\mu_T) \to L^q(\mu_T)$ embedding bounds.
* `PaperLib.Polynomial.Chebyshev.isClosed_chebyshevSobolevJetSubmodule`,
  `PaperLib.Polynomial.Chebyshev.ChebyshevSobolevNat.toL2_injective`,
  `PaperLib.Polynomial.Chebyshev.ChebyshevSobolevNat.exists_continuousOn_rep`,
  `PaperLib.Polynomial.Chebyshev.ChebyshevSobolevNat.toL2_ae_eq_toContinuousMap`:
  Hilbert completeness, injectivity into $L^2(\mu_T)$, and continuous representative embedding.

## References

* J. Shen, T. Tang, and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics, vol. 41, Springer, Berlin, 2011,
  DOI `10.1007/978-3-540-71041-7`.
* A. Quarteroni and A. Valli, *Numerical Approximation of Partial Differential Equations*,
  Springer Series in Computational Mathematics, vol. 23, Springer, Berlin, 1994,
  DOI `10.1007/978-3-540-85268-1`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Universitext, Springer, New York, 2010, DOI `10.1007/978-0-387-70914-7`.

## Tags

Chebyshev polynomials, spectral methods, weighted Sobolev spaces, orthogonal projection
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Polynomial Polynomial.Chebyshev
open scoped ENNReal InnerProductSpace NNReal Polynomial

namespace PaperLib.Polynomial.Chebyshev

/-! ### 1. Degree-$N$ Chebyshev Subspace and Orthogonal Projector -/

section SubspaceAndProjector

/-- The subspace of $L^2(\mu_T)$ spanned by real polynomials of degree at most $N$. -/
def chebyshevSubspace (N : ℕ) : Submodule ℝ (MeasureTheory.Lp ℝ 2 measureT) :=
  (Polynomial.degreeLE ℝ N).map (TauCeti.polynomialEvalChebyshevLp ℝ)

theorem chebyshevSubspace_def (N : ℕ) :
    chebyshevSubspace N =
      (Polynomial.degreeLE ℝ N).map (TauCeti.polynomialEvalChebyshevLp ℝ) := by
  rfl

theorem chebyshevSubspace_eq_span_T (N : ℕ) :
    chebyshevSubspace N =
      Submodule.span ℝ {u | ∃ k ≤ N, u = TauCeti.polynomialEvalChebyshevLp ℝ (T ℝ k)} := by
  have hunit : ∀ i ≤ N, IsUnit ((chebyshevTSequence ℝ) i).leadingCoeff := by
    intro i _
    change IsUnit (T ℝ i).leadingCoeff
    rw [leadingCoeff_T]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hspan : Polynomial.degreeLE ℝ N =
      Submodule.span ℝ (chebyshevTSequence ℝ '' Set.Iic N) :=
    ((chebyshevTSequence ℝ).span_degreeLE hunit).symm
  rw [chebyshevSubspace_def, hspan, Submodule.map_span]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_Iic, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  exact exists_congr fun k ↦ and_congr_right fun _ ↦ eq_comm

theorem chebyshevSubspace_eq_span_normalized (N : ℕ) :
    chebyshevSubspace N =
      Submodule.span ℝ {u | ∃ k ≤ N, u = TauCeti.normalizedChebyshevTLp ℝ k} := by
  rw [chebyshevSubspace_eq_span_T]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, hk, rfl⟩
    rw [TauCeti.polynomialEvalChebyshevLp_T ℝ k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  · rintro _ ⟨k, hk, rfl⟩
    have hpos : 0 < √(TauCeti.chebyshevTNormSq k) :=
      Real.sqrt_pos.mpr (TauCeti.chebyshevTNormSq_pos k)
    have hnorm : TauCeti.normalizedChebyshevTLp ℝ k =
        (√(TauCeti.chebyshevTNormSq k))⁻¹ • TauCeti.polynomialEvalChebyshevLp ℝ (T ℝ k) := by
      rw [TauCeti.polynomialEvalChebyshevLp_T ℝ k, inv_smul_smul₀ hpos.ne']
    rw [hnorm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

theorem chebyshevSubspace_mono {M N : ℕ} (h : M ≤ N) :
    chebyshevSubspace M ≤ chebyshevSubspace N := by
  rw [chebyshevSubspace_def, chebyshevSubspace_def]
  exact Submodule.map_mono (Polynomial.degreeLE_mono (WithBot.coe_le_coe.mpr h))

instance instFiniteDimensionalChebyshevSubspace (N : ℕ) :
    FiniteDimensional ℝ (chebyshevSubspace N) := by
  have hfg : (Polynomial.degreeLE ℝ N).FG := ⟨_, Polynomial.degreeLE_eq_span_X_pow.symm⟩
  have : Module.Finite ℝ (Polynomial.degreeLE ℝ N) := Module.Finite.iff_fg.mpr hfg
  rw [chebyshevSubspace_def]
  exact Module.Finite.map (Polynomial.degreeLE ℝ N) (TauCeti.polynomialEvalChebyshevLp ℝ)

instance instCompleteSpaceChebyshevSubspace (N : ℕ) :
    CompleteSpace (chebyshevSubspace N) :=
  FiniteDimensional.completeSpace ℝ (chebyshevSubspace N)

theorem finrank_chebyshevSubspace (N : ℕ) :
    Module.finrank ℝ (chebyshevSubspace N) = N + 1 := by
  have hset : {u : MeasureTheory.Lp ℝ 2 measureT |
      ∃ k ≤ N, u = TauCeti.normalizedChebyshevTLp ℝ k} =
      Set.range (fun k : Fin (N + 1) ↦ TauCeti.normalizedChebyshevTLp ℝ k) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k.1, Nat.lt_succ_iff.mp k.2, rfl⟩
  rw [chebyshevSubspace_eq_span_normalized, hset]
  have horth : Orthonormal ℝ (fun k : Fin (N + 1) ↦ TauCeti.normalizedChebyshevTLp ℝ k) :=
    TauCeti.orthonormal_normalizedChebyshevTLp_real.comp _ Fin.val_injective
  simpa using finrank_span_eq_card horth.linearIndependent

/-- The orthogonal projection of $L^2(\mu_T)$ onto `chebyshevSubspace N`, valued in the subspace. -/
def chebyshevProjectorSub (N : ℕ) :
    MeasureTheory.Lp ℝ 2 measureT →L[ℝ] chebyshevSubspace N :=
  (chebyshevSubspace N).orthogonalProjectionOnto

/-- The orthogonal projector of $L^2(\mu_T)$ onto the degree-$N$ Chebyshev polynomial subspace
`chebyshevSubspace N`. -/
def chebyshevProjector (N : ℕ) :
    MeasureTheory.Lp ℝ 2 measureT →L[ℝ] MeasureTheory.Lp ℝ 2 measureT :=
  (chebyshevSubspace N).subtypeL.comp (chebyshevSubspace N).orthogonalProjectionOnto

theorem chebyshevProjector_def (N : ℕ) :
    chebyshevProjector N =
      (chebyshevSubspace N).subtypeL.comp (chebyshevSubspace N).orthogonalProjectionOnto := by
  rfl

private lemma chebyshevProjector_eq_starProjection (N : ℕ) :
    chebyshevProjector N = (chebyshevSubspace N).starProjection :=
  rfl

@[simp]
theorem chebyshevProjector_mem (N : ℕ) (u : MeasureTheory.Lp ℝ 2 measureT) :
    chebyshevProjector N u ∈ chebyshevSubspace N :=
  (chebyshevSubspace N).starProjection_apply_mem u

theorem inner_sub_chebyshevProjector_eq_zero (N : ℕ) (u : MeasureTheory.Lp ℝ 2 measureT)
    {φ : MeasureTheory.Lp ℝ 2 measureT} (hφ : φ ∈ chebyshevSubspace N) :
    inner ℝ (u - chebyshevProjector N u) φ = 0 :=
  (chebyshevSubspace N).starProjection_inner_eq_zero u φ hφ

theorem eq_chebyshevProjector_iff (N : ℕ) (u v : MeasureTheory.Lp ℝ 2 measureT) :
    v = chebyshevProjector N u ↔
      v ∈ chebyshevSubspace N ∧ ∀ φ ∈ chebyshevSubspace N, inner ℝ (u - v) φ = 0 := by
  constructor
  · rintro rfl
    exact ⟨chebyshevProjector_mem N u, fun φ hφ ↦ inner_sub_chebyshevProjector_eq_zero N u hφ⟩
  · rintro ⟨hv, hperp⟩
    exact ((chebyshevSubspace N).eq_starProjection_of_mem_of_inner_eq_zero hv hperp).symm

theorem chebyshevProjector_eq_sum_normalized (N : ℕ) (u : MeasureTheory.Lp ℝ 2 measureT) :
    chebyshevProjector N u =
      ∑ k ∈ Finset.range (N + 1),
        inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k) u •
          TauCeti.normalizedChebyshevTLp ℝ k := by
  have horth : Orthonormal ℝ (fun k : Fin (N + 1) ↦ TauCeti.normalizedChebyshevTLp ℝ k) :=
    TauCeti.orthonormal_normalizedChebyshevTLp_real.comp _ Fin.val_injective
  have hspan : Submodule.span ℝ (Set.range (fun k : Fin (N + 1) ↦
      TauCeti.normalizedChebyshevTLp ℝ k)) = chebyshevSubspace N := by
    rw [chebyshevSubspace_eq_span_normalized]
    congr 1
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, Nat.lt_succ_iff.mp k.2, hk.symm⟩,
      fun ⟨k, hk, hv⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hv.symm⟩⟩
  rw [chebyshevProjector_eq_starProjection, horth.starProjection_apply_eq_sum hspan u,
    Fin.sum_univ_eq_sum_range (fun k ↦
      inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k) u • TauCeti.normalizedChebyshevTLp ℝ k)]

@[simp]
theorem chebyshevProjector_eq_self_of_mem (N : ℕ) {u : MeasureTheory.Lp ℝ 2 measureT}
    (hu : u ∈ chebyshevSubspace N) : chebyshevProjector N u = u :=
  (chebyshevSubspace N).starProjection_eq_self_iff.mpr hu

theorem chebyshevProjector_idem (N : ℕ) (u : MeasureTheory.Lp ℝ 2 measureT) :
    chebyshevProjector N (chebyshevProjector N u) = chebyshevProjector N u :=
  chebyshevProjector_eq_self_of_mem N (chebyshevProjector_mem N u)

theorem inner_chebyshevProjector_left (N : ℕ) (u v : MeasureTheory.Lp ℝ 2 measureT) :
    inner ℝ (chebyshevProjector N u) v = inner ℝ u (chebyshevProjector N v) :=
  (chebyshevSubspace N).inner_starProjection_left_eq_right u v

theorem norm_chebyshevProjector_le (N : ℕ) (u : MeasureTheory.Lp ℝ 2 measureT) :
    ‖chebyshevProjector N u‖ ≤ ‖u‖ :=
  (chebyshevSubspace N).norm_starProjection_apply_le u

theorem opNorm_chebyshevProjector_eq_one (N : ℕ) :
    ‖chebyshevProjector N‖ = 1 := by
  refine (chebyshevSubspace N).norm_starProjection ?_
  rw [Submodule.ne_bot_iff]
  refine ⟨TauCeti.normalizedChebyshevTLp ℝ 0, ?_, ?_⟩
  · rw [chebyshevSubspace_eq_span_normalized]
    exact Submodule.subset_span ⟨0, Nat.zero_le N, rfl⟩
  · intro h0
    have h1 := TauCeti.inner_normalizedChebyshevTLp_real 0 0
    simp [h0] at h1

theorem norm_sub_chebyshevProjector_sq (N : ℕ) (u : MeasureTheory.Lp ℝ 2 measureT) :
    ‖u - chebyshevProjector N u‖ ^ 2 =
      ∑' k : ℕ, ‖inner ℝ (TauCeti.normalizedChebyshevTLp ℝ (N + 1 + k)) u‖ ^ 2 := by
  have hsum : HasSum (fun k : ℕ ↦ ‖inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k) u‖ ^ 2)
      (‖u‖ ^ 2) := by
    simpa only [TauCeti.coe_chebyshevTHilbertBasis] using
      (TauCeti.chebyshevTHilbertBasis ℝ).hasSum_norm_sq_inner u
  have hsplit := hsum.tsum_eq.symm
  have hadd := hsum.summable.sum_add_tsum_nat_add (N + 1)
  have horth_inner : inner ℝ (u - chebyshevProjector N u) (chebyshevProjector N u) = 0 :=
    inner_sub_chebyshevProjector_eq_zero N u (chebyshevProjector_mem N u)
  have hpyth : ‖u‖ ^ 2 = ‖u - chebyshevProjector N u‖ ^ 2 + ‖chebyshevProjector N u‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (u - chebyshevProjector N u) (chebyshevProjector N u) horth_inner
    rw [sub_add_cancel] at h
    simpa only [sq] using h
  have hproj_sq : ‖chebyshevProjector N u‖ ^ 2 =
      ∑ k ∈ Finset.range (N + 1), ‖inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k) u‖ ^ 2 := by
    have horth : Orthonormal ℝ (fun k : Fin (N + 1) ↦ TauCeti.normalizedChebyshevTLp ℝ k) :=
      TauCeti.orthonormal_normalizedChebyshevTLp_real.comp _ Fin.val_injective
    have hspan : Submodule.span ℝ (Set.range (fun k : Fin (N + 1) ↦
        TauCeti.normalizedChebyshevTLp ℝ k)) = chebyshevSubspace N := by
      rw [chebyshevSubspace_eq_span_normalized]
      congr 1
      ext v
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, Nat.lt_succ_iff.mp k.2, hk.symm⟩,
        fun ⟨k, hk, hv⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hv.symm⟩⟩
    rw [chebyshevProjector_eq_starProjection, horth.norm_starProjection_sq_eq_sum hspan u,
      Fin.sum_univ_eq_sum_range (fun k ↦ ‖inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k) u‖ ^ 2)]
  have hrew : ∑' k : ℕ, ‖inner ℝ (TauCeti.normalizedChebyshevTLp ℝ (k + (N + 1))) u‖ ^ 2 =
      ∑' k : ℕ, ‖inner ℝ (TauCeti.normalizedChebyshevTLp ℝ (N + 1 + k)) u‖ ^ 2 := by
    congr 1
    ext k
    rw [add_comm k (N + 1)]
  linarith

theorem tendsto_chebyshevProjector (u : MeasureTheory.Lp ℝ 2 measureT) :
    Tendsto (fun N ↦ chebyshevProjector N u) atTop (𝓝 u) := by
  have hsum : HasSum (fun k : ℕ ↦
      inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k) u •
        TauCeti.normalizedChebyshevTLp ℝ k) u := by
    simpa only [(TauCeti.chebyshevTHilbertBasis ℝ).repr_apply_apply,
      TauCeti.coe_chebyshevTHilbertBasis] using
      (TauCeti.chebyshevTHilbertBasis ℝ).hasSum_repr u
  have ht := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ht.congr fun N ↦ ?_
  exact (chebyshevProjector_eq_sum_normalized N u).symm

theorem tendstoUniformlyOn_chebyshevProjector_of_isCompact
    {K : Set (MeasureTheory.Lp ℝ 2 measureT)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N u ↦ chebyshevProjector N u) id Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨t, _, ht⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x (ε / 3))
    (fun x _ ↦ Metric.ball_mem_nhds x (by positivity))
  have hN : ∀ᶠ N in atTop, ∀ x ∈ t, dist (chebyshevProjector N x) x < ε / 3 := by
    rw [eventually_all_finset]
    intro x _
    exact (tendsto_chebyshevProjector x).eventually (Metric.ball_mem_nhds x (by positivity))
  filter_upwards [hN] with N hNx u huK
  obtain ⟨x, hxt, hux⟩ := Set.mem_iUnion₂.mp (ht huK)
  have hux' : dist u x < ε / 3 := hux
  have hproj_dist : dist (chebyshevProjector N u) (chebyshevProjector N x) ≤ dist u x := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_chebyshevProjector_le N (u - x)
  have htri : dist (id u) (chebyshevProjector N u) ≤
      dist u x + dist x (chebyshevProjector N x) +
        dist (chebyshevProjector N x) (chebyshevProjector N u) := by
    calc dist (id u) (chebyshevProjector N u) = dist u (chebyshevProjector N u) := rfl
      _ ≤ dist u (chebyshevProjector N x) +
            dist (chebyshevProjector N x) (chebyshevProjector N u) :=
          dist_triangle _ _ _
      _ ≤ (dist u x + dist x (chebyshevProjector N x)) +
            dist (chebyshevProjector N x) (chebyshevProjector N u) := by
          gcongr
          exact dist_triangle _ _ _
  have h1 : dist (chebyshevProjector N x) x < ε / 3 := hNx x hxt
  rw [dist_comm] at h1 hproj_dist
  linarith

end SubspaceAndProjector

/-! ### 2. Weighted-to-Lebesgue and $L^q(\mu_T)$ Embeddings -/

section Embeddings

theorem ae_measureT_iff_ae_Ioo {P : ℝ → Prop} :
    (∀ᵐ x ∂measureT, P x) ↔ ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), P x := by
  have hac1 : volume.restrict (Set.Ioo (-1 : ℝ) 1) ≪ measureT := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact TauCeti.volume_restrict_absolutelyContinuous_measureT
  have hac2 : measureT ≪ volume.restrict (Set.Ioo (-1 : ℝ) 1) := by
    rw [TauCeti.chebyshevMeasureT_eq_withDensity, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact withDensity_absolutelyContinuous _ _
  exact ⟨fun h ↦ hac1 h, fun h ↦ hac2 h⟩

private lemma measure_Ioo_neg_one_one :
    volume (Set.Ioo (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
  rw [Real.volume_Ioo]
  norm_num

private lemma measure_le_measureT_Ioo :
    volume.restrict (Set.Ioo (-1 : ℝ) 1) ≤ measureT := by
  rw [TauCeti.chebyshevMeasureT_eq_withDensity, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  set ν := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have hle : ∀ᵐ x ∂ν, (1 : ℝ≥0∞) ≤ ENNReal.ofReal √(1 - x ^ 2)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1x_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1x_le : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hsqrt : 1 ≤ √(1 - x ^ 2)⁻¹ := by
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(1 - x ^ 2)⁻¹ := Real.sqrt_le_sqrt ((one_le_inv₀ h1x_pos).mpr h1x_le)
    exact ENNReal.one_le_ofReal.mpr hsqrt
  calc ν = ν.withDensity (fun _ ↦ 1) := by simp
    _ ≤ ν.withDensity (fun x ↦ ENNReal.ofReal √(1 - x ^ 2)⁻¹) :=
        withDensity_mono hle

theorem memLp_two_Ioo_of_lp_measureT (u : MeasureTheory.Lp ℝ 2 measureT) :
    MemLp u 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  (Lp.memLp u).mono_measure measure_le_measureT_Ioo

theorem integrableOn_Ioo_of_lp_measureT (u : MeasureTheory.Lp ℝ 2 measureT) :
    IntegrableOn u (Set.Ioo (-1 : ℝ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, measure_Ioo_neg_one_one]; exact ENNReal.ofReal_lt_top⟩
  exact (memLp_two_Ioo_of_lp_measureT u).integrable one_le_two

theorem integral_sq_Ioo_le_norm_sq (u : MeasureTheory.Lp ℝ 2 measureT) :
    ∫ x in Set.Ioo (-1 : ℝ) 1, (u x) ^ 2 ≤ ‖u‖ ^ 2 := by
  have hu_Ioo := memLp_two_Ioo_of_lp_measureT u
  set uIoo : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := hu_Ioo.toLp u
  have hnorm_le : ‖uIoo‖ ≤ ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
    exact eLpNorm_mono_measure u measure_le_measureT_Ioo
  have hsq : ∫ x in Set.Ioo (-1 : ℝ) 1, (u x) ^ 2 = ‖uIoo‖ ^ 2 := by
    rw [hu_Ioo.norm_toLp_sq]
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

theorem integral_abs_Ioo_le_norm (u : MeasureTheory.Lp ℝ 2 measureT) :
    ∫ x in Set.Ioo (-1 : ℝ) 1, |u x| ≤ √2 * ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, measure_Ioo_neg_one_one]; exact ENNReal.ofReal_lt_top⟩
  have hu_Ioo := memLp_two_Ioo_of_lp_measureT u
  set uIoo : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := hu_Ioo.toLp u
  have h1 := Lp.integral_norm_le_mul_norm uIoo
  have hmeas :
      ((volume.restrict (Set.Ioo (-1 : ℝ) 1)) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
        √2 := by
    rw [Measure.restrict_apply_univ, measure_Ioo_neg_one_one, ENNReal.toReal_ofNat,
      show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  rw [hmeas] at h1
  have hint_eq : ∫ x in Set.Ioo (-1 : ℝ) 1, |u x| = ∫ x in Set.Ioo (-1 : ℝ) 1, ‖uIoo x‖ := by
    refine integral_congr_ae ?_
    filter_upwards [hu_Ioo.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs]
  have hnorm_le : ‖uIoo‖ ≤ ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure u measure_le_measureT_Ioo)
  calc ∫ x in Set.Ioo (-1 : ℝ) 1, |u x| = ∫ x in Set.Ioo (-1 : ℝ) 1, ‖uIoo x‖ := hint_eq
    _ ≤ √2 * ‖uIoo‖ := h1
    _ ≤ √2 * ‖u‖ := mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)

private lemma eLpNorm_lp_le_mul_norm {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (u : MeasureTheory.Lp ℝ 2 measureT) :
    (eLpNorm (u : ℝ → ℝ) (ENNReal.ofReal q) measureT).toReal ≤
      Real.pi ^ (1 / q - 1 / 2) * ‖u‖ := by
  have hq_pos : 0 < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr (by linarith)
  have hq_le : ENNReal.ofReal q ≤ 2 :=
    (ENNReal.ofReal_le_ofReal hq2).trans_eq (by norm_num)
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := measureT) hq_le hq_pos
    (f := (u : ℝ → ℝ))
  have hpow : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal (by linarith)
  have hexp : 0 ≤ 1 / q - 1 / 2 := by
    have : 1 / 2 ≤ 1 / q := one_div_le_one_div_of_le (by linarith) hq2
    linarith
  rw [hpow, ENNReal.toReal_ofNat, TauCeti.chebyshevMeasureT_univ] at he
  calc (eLpNorm (u : ℝ → ℝ) (ENNReal.ofReal q) measureT).toReal
      ≤ (eLpNorm (u : ℝ → ℝ) 2 measureT * ENNReal.ofReal Real.pi ^ (1 / q - 1 / 2)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u)
          (ENNReal.rpow_ne_top_of_nonneg hexp ENNReal.ofReal_ne_top)) he
    _ = ‖u‖ * Real.pi ^ (1 / q - 1 / 2) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
          ENNReal.toReal_ofReal Real.pi_pos.le, Lp.norm_def]
    _ = Real.pi ^ (1 / q - 1 / 2) * ‖u‖ := mul_comm _ _

/-- The continuous embedding $L^2(\mu_T) \to_L L^q(\mu_T)$ for $1 \le q \le 2$ on the finite
Chebyshev measure space. -/
def lpTwoToLqMeasureT (q : ℝ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) [Fact (1 ≤ ENNReal.ofReal q)] :
    MeasureTheory.Lp ℝ 2 measureT →L[ℝ] MeasureTheory.Lp ℝ (ENNReal.ofReal q) measureT :=
  have hq_le : ENNReal.ofReal q ≤ 2 :=
    (ENNReal.ofReal_le_ofReal hq2).trans_eq (by norm_num)
  let f : MeasureTheory.Lp ℝ 2 measureT →ₗ[ℝ] MeasureTheory.Lp ℝ (ENNReal.ofReal q) measureT :=
    { toFun := fun u ↦ ((Lp.memLp u).mono_exponent hq_le).toLp u
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (u + v)).mono_exponent hq_le).coeFn_toLp,
          ((Lp.memLp u).mono_exponent hq_le).coeFn_toLp,
          ((Lp.memLp v).mono_exponent hq_le).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp u).mono_exponent hq_le).toLp u)
            (((Lp.memLp v).mono_exponent hq_le).toLp v),
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • u)).mono_exponent hq_le).coeFn_toLp,
          ((Lp.memLp u).mono_exponent hq_le).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp u).mono_exponent hq_le).toLp u),
          Lp.coeFn_smul c u] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply] }
  f.mkContinuous (Real.pi ^ (1 / q - 1 / 2)) fun u ↦ by
    have hnorm : ‖f u‖ = (eLpNorm (u : ℝ → ℝ) (ENNReal.ofReal q) measureT).toReal := by
      rw [Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae (((Lp.memLp u).mono_exponent hq_le).coeFn_toLp)
    rw [hnorm]
    exact eLpNorm_lp_le_mul_norm hq1 hq2 u

theorem coeFn_lpTwoToLqMeasureT {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal q)] (u : MeasureTheory.Lp ℝ 2 measureT) :
    lpTwoToLqMeasureT q hq1 hq2 u =ᵐ[measureT] u := by
  have hq_le : ENNReal.ofReal q ≤ 2 :=
    (ENNReal.ofReal_le_ofReal hq2).trans_eq (by norm_num)
  exact ((Lp.memLp u).mono_exponent hq_le).coeFn_toLp

theorem norm_lpTwoToLqMeasureT_le {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal q)] (u : MeasureTheory.Lp ℝ 2 measureT) :
    ‖lpTwoToLqMeasureT q hq1 hq2 u‖ ≤ Real.pi ^ (1 / q - 1 / 2) * ‖u‖ := by
  have hnorm : ‖lpTwoToLqMeasureT q hq1 hq2 u‖ =
      (eLpNorm (u : ℝ → ℝ) (ENNReal.ofReal q) measureT).toReal := by
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (coeFn_lpTwoToLqMeasureT hq1 hq2 u)
  rw [hnorm]
  exact eLpNorm_lp_le_mul_norm hq1 hq2 u

end Embeddings

/-! ### 3. Integer-Order Chebyshev-Weighted Sobolev Space $H^m_T((-1, 1))$ -/

section ChebyshevSobolevNatSpace

private def openIoo : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private noncomputable def lpMeasureTToIoo :
    MeasureTheory.Lp ℝ 2 measureT →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  let f : MeasureTheory.Lp ℝ 2 measureT →ₗ[ℝ]
      MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    { toFun := fun u ↦ (memLp_two_Ioo_of_lp_measureT u).toLp u
      map_add' := fun u v ↦ by
        apply Lp.ext
        have hae : (u + v : MeasureTheory.Lp ℝ 2 measureT) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
            (u : ℝ → ℝ) + (v : ℝ → ℝ) :=
          ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_add u v)
        filter_upwards [(memLp_two_Ioo_of_lp_measureT (u + v)).coeFn_toLp,
          (memLp_two_Ioo_of_lp_measureT u).coeFn_toLp,
          (memLp_two_Ioo_of_lp_measureT v).coeFn_toLp,
          Lp.coeFn_add ((memLp_two_Ioo_of_lp_measureT u).toLp u)
            ((memLp_two_Ioo_of_lp_measureT v).toLp v),
          hae] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        have hae : (c • u : MeasureTheory.Lp ℝ 2 measureT) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
            c • (u : ℝ → ℝ) :=
          ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_smul c u)
        filter_upwards [(memLp_two_Ioo_of_lp_measureT (c • u)).coeFn_toLp,
          (memLp_two_Ioo_of_lp_measureT u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_Ioo_of_lp_measureT u).toLp u),
          hae] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply] }
  f.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    have hnorm : ‖f u‖ = (eLpNorm (u : ℝ → ℝ) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))).toReal := by
      rw [Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae (memLp_two_Ioo_of_lp_measureT u).coeFn_toLp
    rw [hnorm, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
      (eLpNorm_mono_measure (u : ℝ → ℝ) measure_le_measureT_Ioo)

private lemma coeFn_lpMeasureTToIoo (u : MeasureTheory.Lp ℝ 2 measureT) :
    lpMeasureTToIoo u =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] u :=
  (memLp_two_Ioo_of_lp_measureT u).coeFn_toLp

private lemma lpMeasureTToIoo_injective : Function.Injective lpMeasureTToIoo := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply Lp.ext
  have hae : (u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
    have h0 : ((0 : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 :=
      Lp.coeFn_zero ℝ 2 _
    filter_upwards [coeFn_lpMeasureTToIoo u, Lp.ext_iff.mp hu, h0] with x h1 h2 h0x
    exact h1.symm.trans (h2.trans h0x)
  have hae_meas : (u : ℝ → ℝ) =ᵐ[measureT] (0 : ℝ → ℝ) := ae_measureT_iff_ae_Ioo.mpr hae
  filter_upwards [hae_meas, Lp.coeFn_zero ℝ 2 measureT] with x hx h0
  exact hx.trans h0.symm

/-- The closed jet submodule of `(m + 1)`-tuples `(u, u', ..., u⁽ᵐ⁾)` in
`PiLp 2 (fun _ : Fin (m + 1) ↦ Lp ℝ 2 measureT)` such that each `u k.succ` is the weak
derivative of `u k.castSucc` on `(-1, 1)` with respect to Lebesgue measure. -/
def chebyshevSobolevJetSubmodule (m : ℕ) :
    Submodule ℝ (PiLp 2 (fun _ : Fin (m + 1) ↦ MeasureTheory.Lp ℝ 2 measureT)) where
  carrier := {u | ∀ k : Fin m,
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (u k.castSucc) (u k.succ) 1}
  zero_mem' := fun k ↦ by
    have h0 := TauCeti.hasWeakLineDerivOn_zero (μ := volume)
      (Ω := (⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) (F := ℝ) (v := 1)
    have hz : ((0 : PiLp 2 (fun _ : Fin (m + 1) ↦ MeasureTheory.Lp ℝ 2 measureT))
        k.castSucc : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 :=
      ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_zero ℝ 2 measureT)
    have hzs : ((0 : PiLp 2 (fun _ : Fin (m + 1) ↦ MeasureTheory.Lp ℝ 2 measureT))
        k.succ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 :=
      ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_zero ℝ 2 measureT)
    exact (h0.congr_ae hz.symm).congr_ae_deriv hzs.symm
  add_mem' := fun {u v} hu hv k ↦ by
    have ha1 : ((u + v) k.castSucc : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun x ↦ u k.castSucc x + v k.castSucc x :=
      ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_add (u k.castSucc) (v k.castSucc))
    have ha2 : ((u + v) k.succ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun x ↦ u k.succ x + v k.succ x :=
      ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_add (u k.succ) (v k.succ))
    exact (((hu k).add (hv k)).congr_ae ha1.symm).congr_ae_deriv ha2.symm
  smul_mem' := fun c u hu k ↦ by
    have hs1 : ((c • u) k.castSucc : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun x ↦ c • u k.castSucc x :=
      ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_smul c (u k.castSucc))
    have hs2 : ((c • u) k.succ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun x ↦ c • u k.succ x :=
      ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_smul c (u k.succ))
    exact (((hu k).const_smul c).congr_ae hs1.symm).congr_ae_deriv hs2.symm

theorem mem_chebyshevSobolevJetSubmodule_iff {m : ℕ}
    {u : PiLp 2 (fun _ : Fin (m + 1) ↦ MeasureTheory.Lp ℝ 2 measureT)} :
    u ∈ chebyshevSobolevJetSubmodule m ↔
      ∀ k : Fin m, TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
        (u k.castSucc) (u k.succ) 1 :=
  Iff.rfl

private lemma locallyIntegrableOn_Ioo_of_lp_measureT (u : MeasureTheory.Lp ℝ 2 measureT) :
    LocallyIntegrableOn (u : ℝ → ℝ) (Set.Ioo (-1 : ℝ) 1) volume :=
  (integrableOn_Ioo_of_lp_measureT u).locallyIntegrableOn

theorem isClosed_chebyshevSobolevJetSubmodule (m : ℕ) :
    IsClosed (chebyshevSobolevJetSubmodule m : Set
      (PiLp 2 (fun _ : Fin (m + 1) ↦ MeasureTheory.Lp ℝ 2 measureT))) := by
  refine IsSeqClosed.isClosed fun seq u hseq hlim ↦ ?_
  rw [SetLike.mem_coe, mem_chebyshevSobolevJetSubmodule_iff]
  intro k
  have h1 : Tendsto (fun n ↦ seq n k.castSucc) atTop (𝓝 (u k.castSucc)) :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin (m + 1) ↦ MeasureTheory.Lp ℝ 2 measureT)
      k.castSucc).continuous.tendsto u).comp hlim
  have h2 : Tendsto (fun n ↦ seq n k.succ) atTop (𝓝 (u k.succ)) :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin (m + 1) ↦ MeasureTheory.Lp ℝ 2 measureT)
      k.succ).continuous.tendsto u).comp hlim
  have h1_Ioo : Tendsto (fun n ↦ lpMeasureTToIoo (seq n k.castSucc)) atTop
      (𝓝 (lpMeasureTToIoo (u k.castSucc))) :=
    (lpMeasureTToIoo.continuous.tendsto _).comp h1
  have h2_Ioo : Tendsto (fun n ↦ lpMeasureTToIoo (seq n k.succ)) atTop
      (𝓝 (lpMeasureTToIoo (u k.succ))) :=
    (lpMeasureTToIoo.continuous.tendsto _).comp h2
  have hl1 : Tendsto (fun n ↦ ∫⁻ x in Set.Ioo (-1 : ℝ) 1,
      ‖seq n k.castSucc x - u k.castSucc x‖ₑ ∂volume) atTop (𝓝 0) := by
    have hbound : ∀ n, ∫⁻ x in Set.Ioo (-1 : ℝ) 1,
        ‖seq n k.castSucc x - u k.castSucc x‖ₑ ∂volume ≤
          ENNReal.ofReal √2 * ‖lpMeasureTToIoo (seq n k.castSucc) -
            lpMeasureTToIoo (u k.castSucc)‖ₑ := by
      intro n
      have hae : (fun x ↦ ‖seq n k.castSucc x - u k.castSucc x‖ₑ) =ᵐ[
          volume.restrict (Set.Ioo (-1 : ℝ) 1)]
          fun x ↦ ‖(lpMeasureTToIoo (seq n k.castSucc) -
            lpMeasureTToIoo (u k.castSucc)) x‖ₑ := by
        filter_upwards [coeFn_lpMeasureTToIoo (seq n k.castSucc),
          coeFn_lpMeasureTToIoo (u k.castSucc),
          Lp.coeFn_sub (lpMeasureTToIoo (seq n k.castSucc))
            (lpMeasureTToIoo (u k.castSucc))] with x ha hb hsub
        rw [hsub, Pi.sub_apply, ha, hb]
      rw [lintegral_congr_ae hae]
      set d := lpMeasureTToIoo (seq n k.castSucc) - lpMeasureTToIoo (u k.castSucc)
      have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
        (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1)) one_le_two one_pos (f := (d : ℝ → ℝ))
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable d), ENNReal.toReal_one,
        ENNReal.toReal_ofNat, div_one, show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num,
        Measure.restrict_apply_univ, measure_Ioo_neg_one_one, ← MeasureTheory.Lp.eNorm_def] at hcs
      refine hcs.trans_eq ?_
      rw [mul_comm, Real.sqrt_eq_rpow]
      congr 1
      exact ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2) (p := 1 / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hbound
    have h0 : Tendsto (fun n ↦ ‖lpMeasureTToIoo (seq n k.castSucc) -
        lpMeasureTToIoo (u k.castSucc)‖ₑ) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ ‖lpMeasureTToIoo (seq n k.castSucc) -
          lpMeasureTToIoo (u k.castSucc)‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp h1_Ioo
      have hen : Tendsto (fun n ↦ ENNReal.ofReal ‖lpMeasureTToIoo (seq n k.castSucc) -
          lpMeasureTToIoo (u k.castSucc)‖) atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
      simpa only [ofReal_norm, ENNReal.ofReal_zero] using hen
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top)
  have hl2 : Tendsto (fun n ↦ ∫⁻ x in Set.Ioo (-1 : ℝ) 1,
      ‖seq n k.succ x - u k.succ x‖ₑ ∂volume) atTop (𝓝 0) := by
    have hbound : ∀ n, ∫⁻ x in Set.Ioo (-1 : ℝ) 1,
        ‖seq n k.succ x - u k.succ x‖ₑ ∂volume ≤
          ENNReal.ofReal √2 * ‖lpMeasureTToIoo (seq n k.succ) -
            lpMeasureTToIoo (u k.succ)‖ₑ := by
      intro n
      have hae : (fun x ↦ ‖seq n k.succ x - u k.succ x‖ₑ) =ᵐ[
          volume.restrict (Set.Ioo (-1 : ℝ) 1)]
          fun x ↦ ‖(lpMeasureTToIoo (seq n k.succ) -
            lpMeasureTToIoo (u k.succ)) x‖ₑ := by
        filter_upwards [coeFn_lpMeasureTToIoo (seq n k.succ),
          coeFn_lpMeasureTToIoo (u k.succ),
          Lp.coeFn_sub (lpMeasureTToIoo (seq n k.succ))
            (lpMeasureTToIoo (u k.succ))] with x ha hb hsub
        rw [hsub, Pi.sub_apply, ha, hb]
      rw [lintegral_congr_ae hae]
      set d := lpMeasureTToIoo (seq n k.succ) - lpMeasureTToIoo (u k.succ)
      have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
        (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1)) one_le_two one_pos (f := (d : ℝ → ℝ))
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable d), ENNReal.toReal_one,
        ENNReal.toReal_ofNat, div_one, show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num,
        Measure.restrict_apply_univ, measure_Ioo_neg_one_one, ← MeasureTheory.Lp.eNorm_def] at hcs
      refine hcs.trans_eq ?_
      rw [mul_comm, Real.sqrt_eq_rpow]
      congr 1
      exact ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2) (p := 1 / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hbound
    have h0 : Tendsto (fun n ↦ ‖lpMeasureTToIoo (seq n k.succ) -
        lpMeasureTToIoo (u k.succ)‖ₑ) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ ‖lpMeasureTToIoo (seq n k.succ) -
          lpMeasureTToIoo (u k.succ)‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp h2_Ioo
      have hen : Tendsto (fun n ↦ ENNReal.ofReal ‖lpMeasureTToIoo (seq n k.succ) -
          lpMeasureTToIoo (u k.succ)‖) atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
      simpa only [ofReal_norm, ENNReal.ofReal_zero] using hen
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top)
  exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (locallyIntegrableOn_Ioo_of_lp_measureT (u k.castSucc))
    (locallyIntegrableOn_Ioo_of_lp_measureT (u k.succ))
    (fun n ↦ hseq n k) hl1 hl2

/-- The integer-order Chebyshev-weighted Sobolev Hilbert space $H^m_T((-1, 1))$ of functions whose
weak derivatives up to order $m$ belong to $L^2(\mu_T)$, equipped with the norm
$\|u\|_{H^m_T} = \bigl(\sum_{k=0}^m \|u^{(k)}\|_{L^2(\mu_T)}^2\bigr)^{1/2}$. -/
@[expose]
def ChebyshevSobolevNat (m : ℕ) : Type :=
  ↥(chebyshevSobolevJetSubmodule m)

namespace ChebyshevSobolevNat

/-- Normed additive commutative group structure inherited from `chebyshevSobolevJetSubmodule m`. -/
instance instNormedAddCommGroup (m : ℕ) : NormedAddCommGroup (ChebyshevSobolevNat m) :=
  inferInstanceAs (NormedAddCommGroup ↥(chebyshevSobolevJetSubmodule m))

/-- Real inner-product space structure inherited from `chebyshevSobolevJetSubmodule m`. -/
instance instInnerProductSpace (m : ℕ) : InnerProductSpace ℝ (ChebyshevSobolevNat m) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(chebyshevSobolevJetSubmodule m))

/-- Completeness of `ChebyshevSobolevNat m` as a closed subspace of the Hilbert jet product. -/
instance instCompleteSpace (m : ℕ) : CompleteSpace (ChebyshevSobolevNat m) := by
  have : IsClosed (chebyshevSobolevJetSubmodule m : Set
      (PiLp 2 (fun _ : Fin (m + 1) ↦ MeasureTheory.Lp ℝ 2 measureT))) :=
    isClosed_chebyshevSobolevJetSubmodule m
  exact IsClosed.completeSpace_coe (s := (chebyshevSobolevJetSubmodule m : Set
    (PiLp 2 (fun _ : Fin (m + 1) ↦ MeasureTheory.Lp ℝ 2 measureT))))

/-- Continuous linear map extracting the $k$-th weak derivative ($0 \le k \le m$) in
$L^2(\mu_T)$. -/
def derivCoord (m : ℕ) (k : Fin (m + 1)) :
    ChebyshevSobolevNat m →L[ℝ] MeasureTheory.Lp ℝ 2 measureT :=
  (PiLp.proj 2 (fun _ : Fin (m + 1) ↦ MeasureTheory.Lp ℝ 2 measureT) k).comp
    (chebyshevSobolevJetSubmodule m).subtypeL

@[simp]
theorem derivCoord_apply (m : ℕ) (k : Fin (m + 1)) (u : ChebyshevSobolevNat m) :
    derivCoord m k u = u.1 k := by
  rfl

@[ext]
theorem ext_coord {m : ℕ} {u v : ChebyshevSobolevNat m}
    (h : ∀ k : Fin (m + 1), derivCoord m k u = derivCoord m k v) : u = v := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext k
  exact h k

/-- Continuous linear embedding $H^m_T((-1, 1)) \to_L L^2(\mu_T)$ sending $u$ to its $0$-th
coordinate. -/
def toL2 (m : ℕ) : ChebyshevSobolevNat m →L[ℝ] MeasureTheory.Lp ℝ 2 measureT :=
  derivCoord m 0

theorem toL2_def (m : ℕ) : toL2 m = derivCoord m 0 := by
  rfl

@[simp]
theorem toL2_apply (m : ℕ) (u : ChebyshevSobolevNat m) : toL2 m u = derivCoord m 0 u := by
  rfl

theorem norm_sq_eq_sum {m : ℕ} (u : ChebyshevSobolevNat m) :
    ‖u‖ ^ 2 = ∑ k : Fin (m + 1), ‖derivCoord m k u‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u.1

theorem hasWeakLineDerivOn_derivCoord {m : ℕ} (u : ChebyshevSobolevNat m) (k : Fin m) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (derivCoord m k.castSucc u) (derivCoord m k.succ u) 1 :=
  u.2 k

private lemma derivCoord_eq_zero_of_toL2_eq_zero {m : ℕ} {u : ChebyshevSobolevNat m}
    (hu : toL2 m u = 0) (k : Fin (m + 1)) : derivCoord m k u = 0 := by
  induction k using Fin.induction with
  | zero => exact hu
  | succ k ih =>
    have hw := hasWeakLineDerivOn_derivCoord u k
    have h0 : (derivCoord m k.castSucc u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
      rw [ih]
      exact ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_zero ℝ 2 measureT)
    have hz : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
        (0 : ℝ → ℝ) (derivCoord m k.succ u) 1 :=
      hw.congr_ae h0
    have hae : (derivCoord m k.succ u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 :=
      hz.ae_eq (TauCeti.hasWeakLineDerivOn_zero (μ := volume) (F := ℝ))
    apply Lp.ext
    filter_upwards [ae_measureT_iff_ae_Ioo.mpr hae, Lp.coeFn_zero ℝ 2 measureT] with x hx h0x
    exact hx.trans h0x.symm

theorem toL2_injective (m : ℕ) : Function.Injective (toL2 m) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply ext_coord
  intro k
  exact (derivCoord_eq_zero_of_toL2_eq_zero hu k).trans rfl

/-- The order-zero Sobolev space $H^0_T((-1, 1))$ is linearly isometric to $L^2(\mu_T)$. -/
def zeroEquivL2 : ChebyshevSobolevNat 0 ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 measureT where
  toFun := toL2 0
  map_add' := map_add (toL2 0)
  map_smul' := map_smul (toL2 0)
  invFun f := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ f), fun k ↦ Fin.elim0 k⟩
  left_inv u := by
    apply ext_coord
    intro k
    fin_cases k
    rfl
  right_inv f := rfl
  norm_map' u := by
    have hsq : ‖toL2 0 u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_sum, Fin.sum_univ_one]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Forgetful continuous linear embedding $H^{m+1}_T((-1, 1)) \to_L H^m_T((-1, 1))$. -/
def lowerOrder {m : ℕ} : ChebyshevSobolevNat (m + 1) →L[ℝ] ChebyshevSobolevNat m :=
  let f : ChebyshevSobolevNat (m + 1) →ₗ[ℝ] ChebyshevSobolevNat m :=
    { toFun := fun u ↦ ⟨WithLp.toLp 2 (fun k : Fin (m + 1) ↦ derivCoord (m + 1) k.castSucc u),
        fun k ↦ by
          have hk := hasWeakLineDerivOn_derivCoord u k.castSucc
          simpa only [Fin.succ_castSucc] using hk⟩
      map_add' := fun u v ↦ by
        apply ext_coord
        intro k
        rfl
      map_smul' := fun c u ↦ by
        apply ext_coord
        intro k
        rfl }
  f.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    change ∑ k : Fin (m + 1), ‖derivCoord (m + 1) k.castSucc u‖ ^ 2 ≤
      ∑ k : Fin (m + 2), ‖derivCoord (m + 1) k u‖ ^ 2
    rw [Fin.sum_univ_castSucc (n := m + 1) (fun k ↦ ‖derivCoord (m + 1) k u‖ ^ 2)]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem toL2_lowerOrder {m : ℕ} (u : ChebyshevSobolevNat (m + 1)) :
    toL2 m (lowerOrder u) = toL2 (m + 1) u := by
  rfl

/-- Weak differentiation step $H^{m+1}_T((-1, 1)) \to_L H^m_T((-1, 1))$, $u \mapsto u'$. -/
def derivStep {m : ℕ} : ChebyshevSobolevNat (m + 1) →L[ℝ] ChebyshevSobolevNat m :=
  let f : ChebyshevSobolevNat (m + 1) →ₗ[ℝ] ChebyshevSobolevNat m :=
    { toFun := fun u ↦ ⟨WithLp.toLp 2 (fun k : Fin (m + 1) ↦ derivCoord (m + 1) k.succ u),
        fun k ↦ by
          have hk := hasWeakLineDerivOn_derivCoord u k.succ
          simpa only [Fin.succ_castSucc] using hk⟩
      map_add' := fun u v ↦ by
        apply ext_coord
        intro k
        rfl
      map_smul' := fun c u ↦ by
        apply ext_coord
        intro k
        rfl }
  f.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    change ∑ k : Fin (m + 1), ‖derivCoord (m + 1) k.succ u‖ ^ 2 ≤
      ∑ k : Fin (m + 2), ‖derivCoord (m + 1) k u‖ ^ 2
    rw [Fin.sum_univ_succ (n := m + 1) (fun k ↦ ‖derivCoord (m + 1) k u‖ ^ 2)]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem derivCoord_derivStep {m : ℕ} (u : ChebyshevSobolevNat (m + 1)) (k : Fin (m + 1)) :
    derivCoord m k (derivStep u) = derivCoord (m + 1) k.succ u := by
  rfl

/-- Canonical embedding of real polynomials $\mathbb{R}[X] \to_{\mathbb{R}} H^m_T((-1, 1))$. -/
def ofPolynomial (m : ℕ) : ℝ[X] →ₗ[ℝ] ChebyshevSobolevNat m where
  toFun p := ⟨WithLp.toLp 2 (fun k : Fin (m + 1) ↦
      TauCeti.polynomialEvalChebyshevLp ℝ (derivative^[k.1] p)), fun k ↦ by
    have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        HasLineDerivAt ℝ (fun y ↦ (derivative^[k.1] p).eval y)
          ((derivative^[k.succ.1] p).eval x) x 1 := fun x _ ↦ by
      rw [Fin.val_succ, Function.iterate_succ_apply']
      simpa using (Polynomial.hasDerivAt (derivative^[k.1] p) x).hasFDerivAt.hasLineDerivAt 1
    have hcont1 : Continuous fun x ↦ (derivative^[k.1] p).eval x := by fun_prop
    have hcont2 : Continuous fun x ↦ (derivative^[k.succ.1] p).eval x := by fun_prop
    have hweak := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt (μ := volume)
      (Ω := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩) (v := 1)
      (hcont1.continuousOn.locallyIntegrableOn isOpen_Ioo.measurableSet)
      (hcont2.continuousOn.locallyIntegrableOn isOpen_Ioo.measurableSet)
      hderiv
    have hae1 : (fun x ↦ (derivative^[k.1] p).eval x) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        (TauCeti.polynomialEvalChebyshevLp ℝ (derivative^[k.1] p) : ℝ → ℝ) := by
      have h : (TauCeti.polynomialEvalChebyshevLp ℝ (derivative^[k.1] p) : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun x ↦ (derivative^[k.1] p).eval x :=
        ae_measureT_iff_ae_Ioo.mp
          (TauCeti.coeFn_polynomialEvalChebyshevLp ℝ (derivative^[k.1] p))
      exact h.symm
    have hae2 : (fun x ↦ (derivative^[k.succ.1] p).eval x) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        (TauCeti.polynomialEvalChebyshevLp ℝ (derivative^[k.succ.1] p) : ℝ → ℝ) := by
      have h : (TauCeti.polynomialEvalChebyshevLp ℝ (derivative^[k.succ.1] p) : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun x ↦ (derivative^[k.succ.1] p).eval x :=
        ae_measureT_iff_ae_Ioo.mp
          (TauCeti.coeFn_polynomialEvalChebyshevLp ℝ (derivative^[k.succ.1] p))
      exact h.symm
    exact (hweak.congr_ae hae1).congr_ae_deriv hae2⟩
  map_add' p q := by
    apply ext_coord
    intro k
    change TauCeti.polynomialEvalChebyshevLp ℝ (derivative^[k.1] (p + q)) =
      TauCeti.polynomialEvalChebyshevLp ℝ (derivative^[k.1] p) +
        TauCeti.polynomialEvalChebyshevLp ℝ (derivative^[k.1] q)
    have hiter : ∀ n : ℕ, derivative^[n] (p + q) = derivative^[n] p + derivative^[n] q := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, derivative_add]
    rw [hiter, map_add]
  map_smul' c p := by
    apply ext_coord
    intro k
    change TauCeti.polynomialEvalChebyshevLp ℝ (derivative^[k.1] (c • p)) =
      c • TauCeti.polynomialEvalChebyshevLp ℝ (derivative^[k.1] p)
    have hiter : ∀ n : ℕ, derivative^[n] (c • p) = c • derivative^[n] p := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          derivative_smul]
    rw [hiter, map_smul]

theorem toL2_ofPolynomial (m : ℕ) (p : ℝ[X]) :
    toL2 m (ofPolynomial m p) = TauCeti.polynomialEvalChebyshevLp ℝ p := by
  rfl

/-- Construct an element of $H^m_T((-1, 1))$ from a function $f \in C^m((-1, 1))$ whose iterated
derivatives up to order $m$ belong to $L^2(\mu_T)$. -/
def ofContDiffOn {m : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Ioo (-1 : ℝ) 1))
    (hmem : ∀ k : Fin (m + 1), MemLp (iteratedDerivWithin k.1 f (Set.Ioo (-1 : ℝ) 1)) 2 measureT) :
    ChebyshevSobolevNat m :=
  ⟨WithLp.toLp 2 (fun k : Fin (m + 1) ↦ (hmem k).toLp _), fun k ↦ by
    have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        HasLineDerivAt ℝ (iteratedDerivWithin k.1 f (Set.Ioo (-1 : ℝ) 1))
          (iteratedDerivWithin k.succ.1 f (Set.Ioo (-1 : ℝ) 1) x) x 1 := fun x hx ↦ by
      have hdiff_on : DifferentiableOn ℝ (iteratedDerivWithin k.1 f (Set.Ioo (-1 : ℝ) 1))
          (Set.Ioo (-1 : ℝ) 1) :=
        hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr k.isLt)
          (uniqueDiffOn_Ioo (-1 : ℝ) 1)
      have hdiff : DifferentiableAt ℝ (iteratedDerivWithin k.1 f (Set.Ioo (-1 : ℝ) 1)) x :=
        hdiff_on.differentiableAt (isOpen_Ioo.mem_nhds hx)
      have hval : deriv (iteratedDerivWithin k.1 f (Set.Ioo (-1 : ℝ) 1)) x =
          iteratedDerivWithin k.succ.1 f (Set.Ioo (-1 : ℝ) 1) x := by
        rw [← hdiff.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hx), Fin.val_succ,
          ← iteratedDerivWithin_succ]
      rw [← hval]
      exact hdiff.hasFDerivAt.hasLineDerivAt 1
    have hint1 : IntegrableOn (iteratedDerivWithin k.1 f (Set.Ioo (-1 : ℝ) 1))
        (Set.Ioo (-1 : ℝ) 1) volume :=
      ((hmem k.castSucc).mono_measure measure_le_measureT_Ioo).integrable one_le_two
    have hint2 : IntegrableOn (iteratedDerivWithin k.succ.1 f (Set.Ioo (-1 : ℝ) 1))
        (Set.Ioo (-1 : ℝ) 1) volume :=
      ((hmem k.succ).mono_measure measure_le_measureT_Ioo).integrable one_le_two
    have hweak := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt (μ := volume)
      (Ω := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩) (v := 1)
      hint1.locallyIntegrableOn hint2.locallyIntegrableOn hderiv
    have hae1 : iteratedDerivWithin k.1 f (Set.Ioo (-1 : ℝ) 1) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)] ((hmem k.castSucc).toLp _ : ℝ → ℝ) := by
      have h : ((hmem k.castSucc).toLp _ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
          iteratedDerivWithin k.castSucc.1 f (Set.Ioo (-1 : ℝ) 1) :=
        ae_measureT_iff_ae_Ioo.mp (hmem k.castSucc).coeFn_toLp
      exact h.symm
    have hae2 : iteratedDerivWithin k.succ.1 f (Set.Ioo (-1 : ℝ) 1) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)] ((hmem k.succ).toLp _ : ℝ → ℝ) := by
      have h : ((hmem k.succ).toLp _ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
          iteratedDerivWithin k.succ.1 f (Set.Ioo (-1 : ℝ) 1) :=
        ae_measureT_iff_ae_Ioo.mp (hmem k.succ).coeFn_toLp
      exact h.symm
    exact (hweak.congr_ae hae1).congr_ae_deriv hae2⟩

lemma exists_continuousOn_rep (u : ChebyshevSobolevNat 1) :
    ∃ v : C(Set.Icc (-1 : ℝ) 1, ℝ),
      (toL2 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun t ↦ v (Set.projIcc (-1 : ℝ) 1 (by norm_num) t) := by
  have hw := hasWeakLineDerivOn_derivCoord u 0
  have hint : IntegrableOn (derivCoord 1 1 u : ℝ → ℝ) (Set.Ioo (-1 : ℝ) 1) volume :=
    integrableOn_Ioo_of_lp_measureT (derivCoord 1 1 u)
  obtain ⟨w, hwc, hae⟩ := hw.exists_continuousOn_ae_eq hint
  refine ⟨⟨fun t ↦ w t.1, continuousOn_iff_continuous_domRestrict.mp hwc⟩, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self htI
  have hproj : Set.projIcc (-1 : ℝ) 1 (by norm_num) t = ⟨t, hmem⟩ :=
    Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hmem
  rw [hproj]
  exact ht

private noncomputable def toContinuousMapRep (u : ChebyshevSobolevNat 1) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  (exists_continuousOn_rep u).choose

private lemma toContinuousMapRep_ae (u : ChebyshevSobolevNat 1) :
    (toL2 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun t ↦ toContinuousMapRep u (Set.projIcc (-1 : ℝ) 1 (by norm_num) t) :=
  (exists_continuousOn_rep u).choose_spec

private lemma toContinuousMapRep_add (u v : ChebyshevSobolevNat 1) :
    toContinuousMapRep (u + v) = toContinuousMapRep u + toContinuousMapRep v := by
  have hae : (fun t ↦ toContinuousMapRep (u + v)
      (Set.projIcc (-1 : ℝ) 1 (by norm_num) t)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun t ↦ (toContinuousMapRep u + toContinuousMapRep v)
        (Set.projIcc (-1 : ℝ) 1 (by norm_num) t) := by
    have ha := ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_add (toL2 1 u) (toL2 1 v))
    filter_upwards [toContinuousMapRep_ae (u + v), toContinuousMapRep_ae u,
      toContinuousMapRep_ae v, ha] with t huv hu hv hadd
    have hadd' : (toL2 1 (u + v) : ℝ → ℝ) t = (toL2 1 u : ℝ → ℝ) t + (toL2 1 v : ℝ → ℝ) t := by
      simpa only [map_add, Pi.add_apply] using hadd
    rw [← huv, hadd', hu, hv]
    rfl
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (-1 : ℝ) ≠ 1) hae
    ((toContinuousMapRep (u + v)).continuous.comp continuous_projIcc).continuousOn
    (((toContinuousMapRep u + toContinuousMapRep v).continuous).comp
      continuous_projIcc).continuousOn
  ext t
  simpa only [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) t.2] using heq t.2

private lemma toContinuousMapRep_smul (c : ℝ) (u : ChebyshevSobolevNat 1) :
    toContinuousMapRep (c • u) = c • toContinuousMapRep u := by
  have hae : (fun t ↦ toContinuousMapRep (c • u)
      (Set.projIcc (-1 : ℝ) 1 (by norm_num) t)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun t ↦ (c • toContinuousMapRep u)
        (Set.projIcc (-1 : ℝ) 1 (by norm_num) t) := by
    have hs := ae_measureT_iff_ae_Ioo.mp (Lp.coeFn_smul c (toL2 1 u))
    filter_upwards [toContinuousMapRep_ae (c • u), toContinuousMapRep_ae u, hs] with
      t hcu hu hsm
    have hsm' : (toL2 1 (c • u) : ℝ → ℝ) t = c • (toL2 1 u : ℝ → ℝ) t := by
      simpa only [map_smul, Pi.smul_apply] using hsm
    rw [← hcu, hsm', hu]
    rfl
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (-1 : ℝ) ≠ 1) hae
    ((toContinuousMapRep (c • u)).continuous.comp continuous_projIcc).continuousOn
    (((c • toContinuousMapRep u).continuous).comp continuous_projIcc).continuousOn
  ext t
  simpa only [RingHom.id_apply, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) t.2] using heq t.2

private lemma norm_toContinuousMapRep_le (u : ChebyshevSobolevNat 1) :
    ‖toContinuousMapRep u‖ ≤ √2 * (1 / 2 + 1) * ‖u‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have hw := hasWeakLineDerivOn_derivCoord u 0
  have hint : IntegrableOn (derivCoord 1 1 u : ℝ → ℝ) (Set.Ioo (-1 : ℝ) 1) volume :=
    integrableOn_Ioo_of_lp_measureT (derivCoord 1 1 u)
  have hb := hw.norm_le_setAverage_add_integral (by norm_num : (-1 : ℝ) < 1) hint
    ((toContinuousMapRep u).continuous.comp continuous_projIcc).continuousOn
    (toContinuousMapRep_ae u) t.2
  simp only [Function.comp_apply, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) t.2,
    setAverage_eq, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    at hb
  have h0 : ∫ s in Set.Ioo (-1 : ℝ) 1, ‖toL2 1 u s‖ ≤ √2 * ‖toL2 1 u‖ := by
    simpa only [Real.norm_eq_abs] using integral_abs_Ioo_le_norm (toL2 1 u)
  have h1 : ∫ s in Set.Ioo (-1 : ℝ) 1, ‖derivCoord 1 1 u s‖ ≤ √2 * ‖derivCoord 1 1 u‖ := by
    simpa only [Real.norm_eq_abs] using integral_abs_Ioo_le_norm (derivCoord 1 1 u)
  have hn0 : ‖toL2 1 u‖ ≤ ‖u‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum, Fin.sum_univ_two]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hn1 : ‖derivCoord 1 1 u‖ ≤ ‖u‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum, Fin.sum_univ_two]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hval : ‖toContinuousMapRep u t‖ ≤ 2⁻¹ * (√2 * ‖u‖) + √2 * ‖u‖ := by
    calc ‖toContinuousMapRep u t‖
        ≤ 2⁻¹ * (∫ s in Set.Ioo (-1 : ℝ) 1, ‖toL2 1 u s‖) +
            ∫ s in Set.Ioo (-1 : ℝ) 1, ‖derivCoord 1 1 u s‖ := hb
      _ ≤ 2⁻¹ * (√2 * ‖toL2 1 u‖) + √2 * ‖derivCoord 1 1 u‖ := by gcongr
      _ ≤ 2⁻¹ * (√2 * ‖u‖) + √2 * ‖u‖ := by gcongr
  calc ‖toContinuousMapRep u t‖ ≤ 2⁻¹ * (√2 * ‖u‖) + √2 * ‖u‖ := hval
    _ = √2 * (1 / 2 + 1) * ‖u‖ := by ring

/-- Continuous representative embedding $H^1_T((-1, 1)) \to_L C([-1, 1], \mathbb{R})$ with
explicit Sobolev bound. -/
def toContinuousMap : ChebyshevSobolevNat 1 →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := toContinuousMapRep
      map_add' := toContinuousMapRep_add
      map_smul' := toContinuousMapRep_smul }
    (√2 * (1 / 2 + 1)) norm_toContinuousMapRep_le

theorem toL2_ae_eq_toContinuousMap (u : ChebyshevSobolevNat 1) :
    (toL2 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun t ↦ toContinuousMap u (Set.projIcc (-1 : ℝ) 1 (by norm_num) t) :=
  toContinuousMapRep_ae u

end ChebyshevSobolevNat

end ChebyshevSobolevNatSpace

end PaperLib.Polynomial.Chebyshev
