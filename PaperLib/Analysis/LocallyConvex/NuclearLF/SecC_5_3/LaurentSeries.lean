module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.Meromorphic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Laurent Series Equivalence for Locally Convex Meromorphic Functions

This module proves that an `E`-valued function `f : ℂ → E` into a quasi-complete Hausdorff
locally convex complex space is locally meromorphic at `ξ₀ : ℂ` (`LocallyConvex.IsMeromorphicAtLCS`)
if and only if `f` is represented by a Laurent series
`∑_{m ≥ 0} (z - ξ₀) ^ (k + m) • a (k + m)` converging uniformly on every compact subset of a
punctured neighborhood of `ξ₀`, and that the coefficients `a n` of any such Laurent series are
uniquely determined and coincide with `LocallyConvex.lcsLaurentCoeff f ξ₀ n`.

## Main results

* `LocallyConvex.isMeromorphicAtLCS_iff_exists_laurentSeries`: equivalence between local
  meromorphy and locally uniformly convergent Laurent series expansion on a punctured neighborhood.
* `LocallyConvex.laurentSeries_coeff_eq_lcsLaurentCoeff`: uniqueness of Laurent series
  coefficients.
-/

public noncomputable section

open Filter Set Topology
open scoped Uniformity

namespace LocallyConvex

section LaurentSeries

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Laurent series equivalence**: `f : ℂ → E` is meromorphic at `ξ₀` if and only if there exist
an open neighborhood `U` of `ξ₀`, an integer `k : ℤ`, and coefficients `a : ℤ → E` such that the
Laurent series `∑_{m ≥ 0} (z - ξ₀) ^ (k + m) • a (k + m)` converges uniformly on every compact
subset of `U \ {ξ₀}` to `f`. -/
theorem isMeromorphicAtLCS_iff_exists_laurentSeries [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {ξ₀ : ℂ} :
    IsMeromorphicAtLCS f ξ₀ ↔
      ∃ (U : Set ℂ) (k : ℤ) (a : ℤ → E), IsOpen U ∧ ξ₀ ∈ U ∧
        ∀ K, IsCompact K → K ⊆ U \ {ξ₀} →
          TendstoUniformlyOn
            (fun M z ↦ ∑ m ∈ Finset.range M, (z - ξ₀) ^ (k + (m : ℤ)) • a (k + m))
            f atTop K := by
  constructor
  · intro hf
    obtain ⟨N, g, ⟨U₀, hU₀, hξ₀, hg⟩, heq⟩ := isMeromorphicAtLCS_iff.1 hf
    have heq' := heq
    rw [Filter.EventuallyEq, Filter.Eventually, mem_nhdsWithin] at heq
    obtain ⟨V, hV, hξV, hsub⟩ := heq
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (hU₀.inter hV) ξ₀ ⟨hξ₀, hξV⟩
    refine ⟨Metric.ball ξ₀ R, -(N : ℤ), lcsLaurentCoeff f ξ₀,
      Metric.isOpen_ball, Metric.mem_ball_self hR, ?_⟩
    intro K hK hKsub
    have hKball : K ⊆ Metric.ball ξ₀ R := hKsub.trans sdiff_subset
    have hK_taylor := tendstoUniformlyOn_taylorSeries_of_differentiableOn Metric.isOpen_ball
      (hg.mono (hball.trans inter_subset_left)) hR (Subset.refl _) hK hKball
    have hterm_eq : ∀ (m : ℕ),
        ((m.factorial : ℂ)⁻¹ • deriv^[m] g ξ₀) = lcsLaurentCoeff f ξ₀ (-(N : ℤ) + m) := by
      intro m
      have hidx : 0 ≤ -(N : ℤ) + (m : ℤ) + (N : ℤ) := by omega
      have hnat : (-(N : ℤ) + (m : ℤ) + (N : ℤ)).toNat = m := by omega
      rw [lcsLaurentCoeff_eq_inv_factorial_smul_deriv hU₀ hξ₀ hg heq' hidx, hnat]
    have hφ_cont : ContinuousOn (fun z : ℂ ↦ (z - ξ₀) ^ (-(N : ℤ))) K :=
      (continuousOn_id.sub continuousOn_const).zpow₀ (-(N : ℤ)) fun z hz ↦
        Or.inl (sub_ne_zero.2 (Set.notMem_singleton_iff.1 (hKsub hz).2))
    obtain ⟨C, hC_pos, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖(z - ξ₀) ^ (-(N : ℤ))‖ ≤ C := by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
      · obtain ⟨z₀, -, hz₀⟩ := hK.exists_isMaxOn hKne hφ_cont.norm
        refine ⟨‖(z₀ - ξ₀) ^ (-(N : ℤ))‖ + 1, by positivity, fun z hz ↦ ?_⟩
        have hle : ‖(z - ξ₀) ^ (-(N : ℤ))‖ ≤ ‖(z₀ - ξ₀) ^ (-(N : ℤ))‖ := hz₀ hz
        linarith
    have : PolynormableSpace ℂ E := polynormableSpace_complex
    have hws := PolynormableSpace.withSeminorms ℂ E
    rw [IsTopologicalAddGroup.tendstoUniformlyOn_iff _ _ _ _
      (IsUniformAddGroup.rightUniformSpace_eq (G := E))] at hK_taylor ⊢
    intro W hW
    obtain ⟨V₀, hV₀_basis, hV₀W⟩ := hws.hasBasis.mem_iff.1 hW
    rw [SeminormFamily.basisSets_iff] at hV₀_basis
    obtain ⟨s, ε, hε, rfl⟩ := hV₀_basis
    let P : Seminorm ℂ E := s.sup (fun p : {p : Seminorm ℂ E // Continuous p} ↦ p.1)
    have hW'_mem : P.ball 0 (ε / C) ∈ 𝓝 (0 : E) := by
      refine hws.hasBasis.mem_iff.2 ⟨P.ball 0 (ε / C), ?_, Subset.rfl⟩
      rw [SeminormFamily.basisSets_iff]
      exact ⟨s, ε / C, div_pos hε hC_pos, rfl⟩
    filter_upwards [hK_taylor _ hW'_mem] with M hM z hz
    apply hV₀W
    change _ ∈ P.ball 0 ε
    have hz_ball : z ∈ Metric.ball ξ₀ R := hKball hz
    have hz_ne : z ≠ ξ₀ := Set.notMem_singleton_iff.1 (hKsub hz).2
    have hzeq : (z - ξ₀) ^ N • f z = g z := hsub ⟨(hball hz_ball).2, hz_ne⟩
    have hf_eq : f z = (z - ξ₀) ^ (-(N : ℤ)) • g z := by
      rw [← hzeq, smul_smul, zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero N (sub_ne_zero.2 hz_ne)), one_smul]
    have hsum_eq :
        ∑ m ∈ Finset.range M, (z - ξ₀) ^ (-(N : ℤ) + (m : ℤ)) •
            lcsLaurentCoeff f ξ₀ (-(N : ℤ) + m) =
          (z - ξ₀) ^ (-(N : ℤ)) •
            ∑ m ∈ Finset.range M, ((z - ξ₀) ^ m * (m.factorial : ℂ)⁻¹) • deriv^[m] g ξ₀ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← hterm_eq m, smul_smul, smul_smul, zpow_add₀ (sub_ne_zero.2 hz_ne), zpow_natCast,
        mul_assoc]
    have hdiff :
        (∑ m ∈ Finset.range M, (z - ξ₀) ^ (-(N : ℤ) + (m : ℤ)) •
            lcsLaurentCoeff f ξ₀ (-(N : ℤ) + m)) - f z =
          (z - ξ₀) ^ (-(N : ℤ)) •
            ((∑ m ∈ Finset.range M, ((z - ξ₀) ^ m * (m.factorial : ℂ)⁻¹) • deriv^[m] g ξ₀) -
              g z) := by
      rw [hsum_eq, hf_eq, smul_sub]
    rw [Seminorm.mem_ball_zero, hdiff, map_smul_eq_mul]
    have hlt : P
        ((∑ m ∈ Finset.range M, ((z - ξ₀) ^ m * (m.factorial : ℂ)⁻¹) • deriv^[m] g ξ₀) -
          g z) < ε / C := by
      simpa [Seminorm.mem_ball_zero] using hM z hz
    calc
      ‖(z - ξ₀) ^ (-(N : ℤ))‖ * P _ ≤ C * P _ :=
        mul_le_mul_of_nonneg_right (hC z hz) (apply_nonneg _ _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  · rintro ⟨U, k, a, hU, hξ₀, hunif⟩
    let N : ℕ := (-k).toNat
    have hNk : 0 ≤ (N : ℤ) + k := by omega
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU ξ₀ hξ₀
    let R : ℝ := ε / 2
    have hR : 0 < R := half_pos hε
    have hcb : Metric.closedBall ξ₀ R ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hsphere_sub : Metric.sphere ξ₀ |R| ⊆ U \ {ξ₀} := by
      intro z hz
      rw [abs_of_pos hR, Metric.mem_sphere, dist_eq_norm] at hz
      refine ⟨hcb (Metric.mem_closedBall.2 (by rw [dist_eq_norm, hz])), ?_⟩
      intro hzeq; rw [Set.mem_singleton_iff] at hzeq; subst hzeq; simp at hz; linarith
    have hf_hol : DifferentiableOn ℂ f (U \ {ξ₀}) := by
      rw [differentiableOn_iff_forall_strongDual (hU.sdiff isClosed_singleton)]
      intro ℓ
      have hloc : TendstoLocallyUniformlyOn
          (fun M z ↦ ∑ m ∈ Finset.range M, (z - ξ₀) ^ (k + (m : ℤ)) * ℓ (a (k + m)))
          (fun z ↦ ℓ (f z)) atTop (U \ {ξ₀}) := by
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (hU.sdiff isClosed_singleton)]
        intro K hKsub hK
        have hcomp := ℓ.uniformContinuous.comp_tendstoUniformlyOn (hunif K hK hKsub)
        refine TendstoUniformlyOn.congr hcomp (Eventually.of_forall fun M z _ ↦ ?_)
        simp [map_sum, map_smul, smul_eq_mul]
      refine hloc.differentiableOn (Eventually.of_forall fun M ↦ ?_) (hU.sdiff isClosed_singleton)
      refine DifferentiableOn.fun_sum fun m _ ↦ ?_
      refine DifferentiableOn.mul_const ?_ _
      intro z hz
      have hne : z - ξ₀ ≠ 0 := sub_ne_zero.2 (Set.notMem_singleton_iff.1 hz.2)
      exact ((analyticAt_id.sub analyticAt_const).zpow hne).differentiableAt.differentiableWithinAt
    have hcont_sph : ContinuousOn (fun ζ ↦ (ζ - ξ₀) ^ N • f ζ) (Metric.sphere ξ₀ |R|) :=
      ((continuousOn_id.sub continuousOn_const).pow N).smul
        (hf_hol.continuousOn.mono hsphere_sub)
    let g : ℂ → E := fun z ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      lcsCircleIntegral (fun ζ ↦ (ζ - z)⁻¹ • ((ζ - ξ₀) ^ N • f ζ)) ξ₀ R
    have hg_hol : DifferentiableOn ℂ g (Metric.ball ξ₀ R) := by
      refine differentiableOn_const_smul_tvs Metric.isOpen_ball _ ?_
      intro z hz
      have hzn : z ∉ Metric.sphere ξ₀ |R| := by
        rw [abs_of_pos hR, Metric.mem_sphere]
        exact (Metric.mem_ball.1 hz).ne
      have hd := hasDerivAt_lcsCircleIntegral_sub_zpow_smul (n := -1) hcont_sph hzn
      have hfun : (fun w ↦ lcsCircleIntegral (fun ζ ↦ (ζ - w) ^ (-1 : ℤ) •
          ((ζ - ξ₀) ^ N • f ζ)) ξ₀ R) =
          fun w ↦ lcsCircleIntegral (fun ζ ↦ (ζ - w)⁻¹ • ((ζ - ξ₀) ^ N • f ζ)) ξ₀ R := by
        ext w; congr 1; ext ζ; rw [zpow_neg_one]
      rw [← hfun]
      exact hd.hasFDerivAt.differentiableAt.differentiableWithinAt
    rw [isMeromorphicAtLCS_iff]
    refine ⟨N, g, ⟨Metric.ball ξ₀ R, Metric.isOpen_ball, Metric.mem_ball_self hR, hg_hol⟩, ?_⟩
    have hmem : Metric.ball ξ₀ R \ {ξ₀} ∈ 𝓝[≠] ξ₀ := by
      rw [mem_nhdsWithin]
      exact ⟨Metric.ball ξ₀ R, Metric.isOpen_ball, Metric.mem_ball_self hR, Subset.rfl⟩
    filter_upwards [hmem] with z hz
    rw [eq_iff_forall_strongDual]
    intro ℓ
    have hz_ball : z ∈ Metric.ball ξ₀ R := hz.1
    have hz_ne : z ≠ ξ₀ := Set.notMem_singleton_iff.1 hz.2
    have hcont_z : ContinuousOn (fun ζ ↦ (ζ - z)⁻¹ • ((ζ - ξ₀) ^ N • f ζ))
        (Metric.sphere ξ₀ |R|) := by
      refine ContinuousOn.smul ?_ hcont_sph
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ ?_
      rw [abs_of_pos hR, Metric.mem_sphere, dist_eq_norm] at hζ
      have hz_lt : ‖z - ξ₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
      have htri : ‖ζ - ξ₀‖ ≤ ‖ζ - z‖ + ‖z - ξ₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - ξ₀)
      exact norm_pos_iff.1 (by dsimp; linarith)
    dsimp only [g]
    rw [map_smul, map_smul, map_lcsCircleIntegral hcont_z ℓ]
    let S : ℕ → ℂ → ℂ := fun M w ↦
      ∑ m ∈ Finset.range M, (w - ξ₀) ^ ((N : ℤ) + k + (m : ℤ)).toNat * ℓ (a (k + m))
    have hS_conv_sph : TendstoUniformlyOn S (fun ζ ↦ (ζ - ξ₀) ^ N * ℓ (f ζ))
        atTop (Metric.sphere ξ₀ R) := by
      have hunif_sph := ℓ.uniformContinuous.comp_tendstoUniformlyOn
        (hunif (Metric.sphere ξ₀ |R|) (isCompact_sphere ξ₀ |R|) hsphere_sub)
      rw [abs_of_pos hR] at hunif_sph
      rw [Metric.tendstoUniformlyOn_iff] at hunif_sph ⊢
      intro δ hδ
      have hRpow : 0 < R ^ N := pow_pos hR N
      filter_upwards [hunif_sph (δ / R ^ N) (div_pos hδ hRpow)] with M hM ζ hζ
      have hζ_norm : ‖ζ - ξ₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
      have hζ_ne : ζ - ξ₀ ≠ 0 := norm_pos_iff.1 (by linarith)
      have hS_eq : S M ζ = (ζ - ξ₀) ^ N * ℓ (∑ m ∈ Finset.range M,
          (ζ - ξ₀) ^ (k + (m : ℤ)) • a (k + m)) := by
        simp only [S, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← mul_assoc, ← zpow_natCast (ζ - ξ₀) ((N : ℤ) + k + m).toNat,
          ← zpow_natCast (ζ - ξ₀) N, ← zpow_add₀ hζ_ne]
        congr 2
        omega
      rw [hS_eq, dist_eq_norm, ← mul_sub, norm_mul, norm_pow, hζ_norm]
      have hlt : ‖ℓ (f ζ) - ℓ (∑ m ∈ Finset.range M,
          (ζ - ξ₀) ^ (k + (m : ℤ)) • a (k + m))‖ < δ / R ^ N := by
        simpa [dist_eq_norm, Function.comp_def] using hM ζ hζ
      calc
        R ^ N * ‖ℓ (f ζ) - ℓ (∑ m ∈ Finset.range M, (ζ - ξ₀) ^ (k + (m : ℤ)) • a (k + m))‖
          < R ^ N * (δ / R ^ N) := mul_lt_mul_of_pos_left hlt hRpow
        _ = δ := mul_div_cancel₀ δ hRpow.ne'
    have hS_conv_z : Tendsto (fun M ↦ S M z) atTop (𝓝 ((z - ξ₀) ^ N * ℓ (f z))) := by
      have hz_sub : {z} ⊆ U \ {ξ₀} :=
        Set.singleton_subset_iff.2 ⟨hcb (Metric.ball_subset_closedBall hz_ball), hz_ne⟩
      have ht := (ℓ.uniformContinuous.comp_tendstoUniformlyOn
        (hunif {z} isCompact_singleton hz_sub)).tendsto_at (Set.mem_singleton z)
      have hmul := ht.const_mul ((z - ξ₀) ^ N)
      refine hmul.congr fun M ↦ ?_
      simp only [S, Function.comp_def, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, ← zpow_natCast (z - ξ₀) ((N : ℤ) + k + m).toNat,
        ← zpow_natCast (z - ξ₀) N, ← zpow_add₀ (sub_ne_zero.2 hz_ne)]
      congr 2
      omega
    have hS_cauchy_conv : TendstoUniformlyOn (fun M ζ ↦ (ζ - z)⁻¹ * S M ζ)
        (fun ζ ↦ (ζ - z)⁻¹ * ((ζ - ξ₀) ^ N * ℓ (f ζ))) atTop (Metric.sphere ξ₀ R) := by
      have hz_lt : ‖z - ξ₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
      have hd_pos : 0 < R - ‖z - ξ₀‖ := sub_pos.2 hz_lt
      rw [Metric.tendstoUniformlyOn_iff] at hS_conv_sph ⊢
      intro δ hδ
      filter_upwards [hS_conv_sph (δ * (R - ‖z - ξ₀‖)) (mul_pos hδ hd_pos)] with M hM ζ hζ
      have hζ_norm : ‖ζ - ξ₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
      have hζz_ge : R - ‖z - ξ₀‖ ≤ ‖ζ - z‖ := by
        have htri : ‖ζ - ξ₀‖ ≤ ‖ζ - z‖ + ‖z - ξ₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - ξ₀)
        linarith
      have hinv_le : ‖ζ - z‖⁻¹ ≤ (R - ‖z - ξ₀‖)⁻¹ := inv_anti₀ hd_pos hζz_ge
      rw [dist_eq_norm, ← mul_sub, norm_mul, norm_inv]
      have hlt : ‖(ζ - ξ₀) ^ N * ℓ (f ζ) - S M ζ‖ < δ * (R - ‖z - ξ₀‖) := by
        simpa [dist_eq_norm] using hM ζ hζ
      calc
        ‖ζ - z‖⁻¹ * ‖(ζ - ξ₀) ^ N * ℓ (f ζ) - S M ζ‖
          ≤ (R - ‖z - ξ₀‖)⁻¹ * ‖(ζ - ξ₀) ^ N * ℓ (f ζ) - S M ζ‖ :=
            mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
        _ < (R - ‖z - ξ₀‖)⁻¹ * (δ * (R - ‖z - ξ₀‖)) :=
            mul_lt_mul_of_pos_left hlt (inv_pos.2 hd_pos)
        _ = δ := by field_simp
    have hci_tendsto :
        Tendsto (fun M ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            ∮ ζ in C(ξ₀, R), (ζ - z)⁻¹ * S M ζ)
          atTop
          (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            ∮ ζ in C(ξ₀, R), (ζ - z)⁻¹ * ((ζ - ξ₀) ^ N * ℓ (f ζ)))) := by
      refine Tendsto.const_smul ?_ _
      refine hS_cauchy_conv.tendsto_circleIntegral_of_continuousOn hR.le
        (Eventually.of_forall fun M ↦ ?_)
      refine ContinuousOn.mul ?_ ?_
      · refine (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ ?_
        rw [Metric.mem_sphere, dist_eq_norm] at hζ
        have hz_lt : ‖z - ξ₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
        have htri : ‖ζ - ξ₀‖ ≤ ‖ζ - z‖ + ‖z - ξ₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - ξ₀)
        exact norm_pos_iff.1 (by dsimp; linarith)
      · have hS_diff : Differentiable ℂ (S M) := fun w ↦
          DifferentiableAt.fun_sum fun m _ ↦
            (((differentiableAt_id.sub (differentiableAt_const ξ₀)).pow _).mul_const _)
        exact hS_diff.continuous.continuousOn
    have hci_eq : ∀ M,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (∮ ζ in C(ξ₀, R), (ζ - z)⁻¹ * S M ζ) = S M z := by
      intro M
      have hS_diff : Differentiable ℂ (S M) := fun w ↦
        DifferentiableAt.fun_sum fun m _ ↦
          (((differentiableAt_id.sub (differentiableAt_const ξ₀)).pow _).mul_const _)
      have hdiff_cl : DiffContOnCl ℂ (S M) (Metric.ball ξ₀ R) :=
        ⟨hS_diff.differentiableOn, hS_diff.continuous.continuousOn⟩
      simpa [smul_eq_mul] using
        hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz_ball
    simp_rw [hci_eq] at hci_tendsto
    have huniq := tendsto_nhds_unique hS_conv_z hci_tendsto
    have hcongr_ci :
        (∮ ζ in C(ξ₀, R), (ζ - z)⁻¹ * ((ζ - ξ₀) ^ N * ℓ (f ζ))) =
          ∮ ζ in C(ξ₀, R), ℓ ((ζ - z)⁻¹ • ((ζ - ξ₀) ^ N • f ζ)) :=
      circleIntegral.integral_congr hR.le fun ζ _ ↦ by simp [map_smul, smul_eq_mul]
    rw [← hcongr_ci]
    simpa [smul_eq_mul] using huniq

/-- **Uniqueness of Laurent series coefficients**: if a Laurent series
`∑_{m ≥ 0} (z - ξ₀) ^ (k + m) • a (k + m)` converges uniformly on compact subsets of `U \ {ξ₀}`
to `f`, then `a n = lcsLaurentCoeff f ξ₀ n` for every `n ≥ k`, and `lcsLaurentCoeff f ξ₀ n = 0`
for every `n < k`. -/
theorem laurentSeries_coeff_eq_lcsLaurentCoeff [QuasiCompleteSpace ℂ E] {f : ℂ → E} {U : Set ℂ}
    {ξ₀ : ℂ} {k : ℤ} {a : ℤ → E} (hU : IsOpen U) (hξ₀ : ξ₀ ∈ U)
    (hunif : ∀ K, IsCompact K → K ⊆ U \ {ξ₀} →
      TendstoUniformlyOn
        (fun M z ↦ ∑ m ∈ Finset.range M, (z - ξ₀) ^ (k + (m : ℤ)) • a (k + m))
        f atTop K) :
    (∀ n : ℤ, k ≤ n → a n = lcsLaurentCoeff f ξ₀ n) ∧
      (∀ n : ℤ, n < k → lcsLaurentCoeff f ξ₀ n = 0) := by
  have hf_mero : IsMeromorphicAtLCS f ξ₀ :=
    isMeromorphicAtLCS_iff_exists_laurentSeries.2 ⟨U, k, a, hU, hξ₀, hunif⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 hU ξ₀ hξ₀
  obtain ⟨ε₂, hε₂, hdiff₂⟩ := hf_mero.exists_ball_differentiableOn
  let R : ℝ := min ε₁ ε₂ / 2
  have hR : 0 < R := half_pos (lt_min hε₁ hε₂)
  have hR_lt₁ : R < ε₁ := by
    have h1 : min ε₁ ε₂ ≤ ε₁ := min_le_left ε₁ ε₂
    have h2 : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    change min ε₁ ε₂ / 2 < ε₁
    linarith
  have hR_lt₂ : R < ε₂ := by
    have h1 : min ε₁ ε₂ ≤ ε₂ := min_le_right ε₁ ε₂
    have h2 : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    change min ε₁ ε₂ / 2 < ε₂
    linarith
  have hcb₁ : Metric.closedBall ξ₀ R ⊆ U :=
    (Metric.closedBall_subset_ball hR_lt₁).trans hball₁
  have hcb₂ : Metric.closedBall ξ₀ R ⊆ Metric.ball ξ₀ ε₂ :=
    Metric.closedBall_subset_ball hR_lt₂
  have hsphere_sub : Metric.sphere ξ₀ |R| ⊆ U \ {ξ₀} := by
    intro z hz
    rw [abs_of_pos hR, Metric.mem_sphere, dist_eq_norm] at hz
    refine ⟨hcb₁ (Metric.mem_closedBall.2 (by rw [dist_eq_norm, hz])), ?_⟩
    intro hzeq; rw [Set.mem_singleton_iff] at hzeq; subst hzeq; simp at hz; linarith
  have hkey : ∀ (ℓ : StrongDual ℂ E) (n : ℤ),
      ℓ (lcsLaurentCoeff f ξ₀ n) = if k ≤ n then ℓ (a n) else 0 := by
    intro ℓ n
    have hres_circle :
        (∮ z in C(ξ₀, R), (z - ξ₀) ^ (-(n + 1)) * ℓ (f z)) =
          2 * (Real.pi : ℂ) * Complex.I * ℓ (lcsLaurentCoeff f ξ₀ n) := by
      have hmero_prod : MeromorphicOn (fun z ↦ (z - ξ₀) ^ (-(n + 1)) * ℓ (f z))
          (Metric.closedBall ξ₀ R) := by
        intro z hz
        have hpow : MeromorphicAt (fun w ↦ (w - ξ₀) ^ (-(n + 1))) z := by fun_prop
        have hℓf : MeromorphicAt (fun w ↦ ℓ (f w)) z := by
          rcases eq_or_ne z ξ₀ with rfl | hne
          · exact hf_mero.meromorphicAt_strongDual ℓ
          · have hz_open : z ∈ Metric.ball ξ₀ ε₂ \ {ξ₀} := ⟨hcb₂ hz, hne⟩
            have hopen : IsOpen (Metric.ball ξ₀ ε₂ \ {ξ₀}) :=
              Metric.isOpen_ball.sdiff isClosed_singleton
            exact ((differentiableOn_clm_comp_of_isOpen ℓ hopen hdiff₂).analyticAt
              (hopen.mem_nhds hz_open)).meromorphicAt
        exact hpow.mul hℓf
      have hsupp : ∀ z ∈ Metric.closedBall ξ₀ R,
          meromorphicOrderAt (fun w ↦ (w - ξ₀) ^ (-(n + 1)) * ℓ (f w)) z < 0 →
            z ∈ ({ξ₀} : Finset ℂ) := by
        intro z hz hlt
        rw [Finset.mem_singleton]
        by_contra hne
        have hz_open : z ∈ Metric.ball ξ₀ ε₂ \ {ξ₀} := ⟨hcb₂ hz, hne⟩
        have hopen : IsOpen (Metric.ball ξ₀ ε₂ \ {ξ₀}) :=
          Metric.isOpen_ball.sdiff isClosed_singleton
        have hℓ_an : AnalyticAt ℂ (fun w ↦ ℓ (f w)) z :=
          (differentiableOn_clm_comp_of_isOpen ℓ hopen hdiff₂).analyticAt (hopen.mem_nhds hz_open)
        have hp_an : AnalyticAt ℂ (fun w ↦ (w - ξ₀) ^ (-(n + 1))) z :=
          (analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.2 hne)
        exact absurd (hp_an.mul hℓ_an).meromorphicOrderAt_nonneg hlt.not_ge
      have hct := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR {ξ₀}
        hmero_prod (by simp [Metric.mem_ball_self hR]) hsupp
      rw [Finset.sum_singleton, ← map_lcsLaurentCoeff_eq_residue hf_mero ℓ n] at hct
      exact hct
    have hunif_sph := ℓ.uniformContinuous.comp_tendstoUniformlyOn
      (hunif (Metric.sphere ξ₀ |R|) (isCompact_sphere ξ₀ |R|) hsphere_sub)
    rw [abs_of_pos hR] at hunif_sph
    have hmul_unif : TendstoUniformlyOn
        (fun M z ↦ (z - ξ₀) ^ (-(n + 1)) *
          ℓ (∑ m ∈ Finset.range M, (z - ξ₀) ^ (k + (m : ℤ)) • a (k + m)))
        (fun z ↦ (z - ξ₀) ^ (-(n + 1)) * ℓ (f z)) atTop (Metric.sphere ξ₀ R) := by
      rw [Metric.tendstoUniformlyOn_iff] at hunif_sph ⊢
      intro δ hδ
      have hRp : 0 < R ^ (-(n + 1)) := zpow_pos hR _
      filter_upwards [hunif_sph (δ / R ^ (-(n + 1))) (div_pos hδ hRp)] with M hM z hz
      have hz_norm : ‖z - ξ₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [dist_eq_norm, ← mul_sub, norm_mul, norm_zpow, hz_norm]
      have hlt : ‖ℓ (f z) - ℓ (∑ m ∈ Finset.range M,
          (z - ξ₀) ^ (k + (m : ℤ)) • a (k + m))‖ < δ / R ^ (-(n + 1)) := by
        simpa [dist_eq_norm, Function.comp_def] using hM z hz
      calc
        R ^ (-(n + 1)) * ‖ℓ (f z) - ℓ (∑ m ∈ Finset.range M,
            (z - ξ₀) ^ (k + (m : ℤ)) • a (k + m))‖
          < R ^ (-(n + 1)) * (δ / R ^ (-(n + 1))) := mul_lt_mul_of_pos_left hlt hRp
        _ = δ := mul_div_cancel₀ δ hRp.ne'
    have hci_lim : Tendsto
        (fun M ↦ ∮ z in C(ξ₀, R), (z - ξ₀) ^ (-(n + 1)) *
          ℓ (∑ m ∈ Finset.range M, (z - ξ₀) ^ (k + (m : ℤ)) • a (k + m)))
        atTop (𝓝 (∮ z in C(ξ₀, R), (z - ξ₀) ^ (-(n + 1)) * ℓ (f z))) := by
      refine hmul_unif.tendsto_circleIntegral_of_continuousOn hR.le
        (Eventually.of_forall fun M ↦ ?_)
      have hne_sph : ∀ z ∈ Metric.sphere ξ₀ R, z - ξ₀ ≠ 0 := fun z hz ↦ by
        rw [Metric.mem_sphere, dist_eq_norm] at hz
        exact norm_pos_iff.1 (by linarith)
      refine ContinuousOn.mul
        ((continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz ↦ Or.inl (hne_sph z hz)) ?_
      have hrew : (fun z ↦ ℓ (∑ m ∈ Finset.range M, (z - ξ₀) ^ (k + (m : ℤ)) • a (k + m))) =
          fun z ↦ ∑ m ∈ Finset.range M, (z - ξ₀) ^ (k + (m : ℤ)) * ℓ (a (k + m)) := by
        ext z; simp [map_sum, map_smul, smul_eq_mul]
      rw [hrew]
      refine Finset.induction_on (Finset.range M) (by simpa using continuousOn_const)
        fun m s hm ih ↦ ?_
      have hterm_c : ContinuousOn (fun z : ℂ ↦ (z - ξ₀) ^ (k + (m : ℤ)) * ℓ (a (k + m)))
          (Metric.sphere ξ₀ R) :=
        ((continuousOn_id.sub continuousOn_const).zpow₀ _
          fun z hz ↦ Or.inl (hne_sph z hz)).mul continuousOn_const
      simpa only [Finset.sum_insert hm] using hterm_c.fun_add ih
    have hci_ev :
        (fun M ↦ ∮ z in C(ξ₀, R), (z - ξ₀) ^ (-(n + 1)) *
            ℓ (∑ m ∈ Finset.range M, (z - ξ₀) ^ (k + (m : ℤ)) • a (k + m))) =ᶠ[atTop]
          fun _ ↦ 2 * (Real.pi : ℂ) * Complex.I * (if k ≤ n then ℓ (a n) else 0) := by
      filter_upwards [eventually_gt_atTop (n - k).toNat] with M hM
      have hne_sph : ∀ z ∈ Metric.sphere ξ₀ R, z - ξ₀ ≠ 0 := fun z hz ↦ by
        rw [Metric.mem_sphere, dist_eq_norm] at hz
        exact norm_pos_iff.1 (by linarith)
      have hcongr :
          (∮ z in C(ξ₀, R), (z - ξ₀) ^ (-(n + 1)) *
              ℓ (∑ m ∈ Finset.range M, (z - ξ₀) ^ (k + (m : ℤ)) • a (k + m))) =
            ∮ z in C(ξ₀, R), ∑ m ∈ Finset.range M,
              (z - ξ₀) ^ (k + (m : ℤ) - (n + 1)) * ℓ (a (k + m)) := by
        refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← mul_assoc, ← zpow_add₀ (hne_sph z hz)]
        congr 2
        ring
      rw [hcongr]
      have hint : ∀ m ∈ Finset.range M,
          CircleIntegrable (fun z ↦ (z - ξ₀) ^ (k + (m : ℤ) - (n + 1)) * ℓ (a (k + m))) ξ₀ R := by
        intro m _
        refine ContinuousOn.circleIntegrable' ?_
        rw [abs_of_pos hR]
        exact ((continuousOn_id.sub continuousOn_const).zpow₀ _
          fun z hz ↦ Or.inl (hne_sph z hz)).mul continuousOn_const
      have hsum_ci :
          (∮ z in C(ξ₀, R), ∑ m ∈ Finset.range M,
              (z - ξ₀) ^ (k + (m : ℤ) - (n + 1)) * ℓ (a (k + m))) =
            ∑ m ∈ Finset.range M,
              ∮ z in C(ξ₀, R), (z - ξ₀) ^ (k + (m : ℤ) - (n + 1)) * ℓ (a (k + m)) := by
        simp only [circleIntegral, Finset.smul_sum]
        exact intervalIntegral.integral_finsetSum fun m hm ↦ (hint m hm).out
      rw [hsum_ci]
      have hterm : ∀ m ∈ Finset.range M,
          (∮ z in C(ξ₀, R), (z - ξ₀) ^ (k + (m : ℤ) - (n + 1)) * ℓ (a (k + m))) =
            if k + (m : ℤ) = n then 2 * (Real.pi : ℂ) * Complex.I * ℓ (a n) else 0 := by
        intro m _
        have hsmul : (∮ z in C(ξ₀, R), (z - ξ₀) ^ (k + (m : ℤ) - (n + 1)) * ℓ (a (k + m))) =
            ℓ (a (k + m)) • ∮ z in C(ξ₀, R), (z - ξ₀) ^ (k + (m : ℤ) - (n + 1)) := by
          rw [← circleIntegral.integral_smul]
          refine circleIntegral.integral_congr hR.le fun z _ ↦ ?_
          simp [smul_eq_mul, mul_comm]
        rw [hsmul]
        split_ifs with hkm
        · have hexp : k + (m : ℤ) - (n + 1) = -1 := by omega
          rw [hexp, hkm]
          simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv ξ₀ hR.ne', smul_eq_mul,
            mul_comm]
        · have hexp : k + (m : ℤ) - (n + 1) ≠ -1 := by omega
          rw [circleIntegral.integral_sub_zpow_of_ne hexp, smul_zero]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hkn
      · rw [Finset.sum_eq_single (n - k).toNat]
        · have hidx : k + ((n - k).toNat : ℤ) = n := by omega
          rw [ite_eq_left hidx]
        · intro m _ hm
          have hne : k + (m : ℤ) ≠ n := by omega
          rw [ite_eq_right hne]
        · intro hnot
          exact absurd (Finset.mem_range.2 hM) hnot
      · rw [mul_zero]
        exact Finset.sum_eq_zero fun m _ ↦ by
          have hne : k + (m : ℤ) ≠ n := by omega
          rw [ite_eq_right hne]
    have hlim_val :
        (∮ z in C(ξ₀, R), (z - ξ₀) ^ (-(n + 1)) * ℓ (f z)) =
          2 * (Real.pi : ℂ) * Complex.I * (if k ≤ n then ℓ (a n) else 0) :=
      tendsto_nhds_unique hci_lim (tendsto_const_nhds.congr' hci_ev.symm)
    rw [hres_circle] at hlim_val
    exact mul_left_cancel₀ Complex.two_pi_I_ne_zero hlim_val
  constructor
  · intro n hkn
    rw [eq_iff_forall_strongDual]
    intro ℓ
    simpa [hkn] using (hkey ℓ n).symm
  · intro n hnk
    rw [eq_iff_forall_strongDual]
    intro ℓ
    simpa [map_zero, not_le.2 hnk] using hkey ℓ n

end LaurentSeries

end LocallyConvex
