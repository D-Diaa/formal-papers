module

public import PaperLib.Analysis.LocallyConvex.NormalWaveFront
public import PaperLib.Analysis.LocallyConvex.SequentialWeb

import PaperLib.Analysis.LocallyConvex.WaveFrontLocalization
import PaperLib.Analysis.LocallyConvex.SequentialWebConstructions
import PaperLib.Analysis.LocallyConvex.ValdiviaClosedGraph
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Tight Robertson Web, Mackey Convergence, and Sequential Web on Normal Wave Front Spaces

This module proves that Dabrowski–Brouder's normal wave front distribution space
`WaveFrontDistribution Ω Γ` (`PaperLib.Analysis.LocallyConvex.NormalWaveFront`) admits an
ordered tight Robertson web, satisfies the Mackey convergence condition, and therefore admits a
sequential Robertson web whenever `Γ` is closed and conic in `Ω × (E \ {0})`

1. **Tight Robertson webs on normal wave front spaces**:
   constructing ordered tight Robertson webs on Banach spaces and on the strong duals
   `𝓓^{⊤}_{K}(E, ℝ) →L[ℝ] ℂ`, and embedding `WaveFrontDistribution Ω Γ` into a countable
   product of tight-webbed spaces yields `WaveFrontDistribution.exists_tight_robertsonWeb`.
2. **Mackey convergence condition and sequential web**:
   `WaveFrontDistribution.hasMackeyConvergenceCondition` diagonalizes any `τ_N`-null sequence
   against the countable exhausting family via Arzelà–Ascoli and uniform microlocal decay
   estimates, and `WaveFrontDistribution.instHasSequentialWeb` deduces the sequential web from
   Gilsdorf's characterization.

## Main declarations

- `WaveFrontDistribution.exists_tight_robertsonWeb`: existence of an ordered tight Robertson web
  on `WaveFrontDistribution Ω Γ` when `Γ` is closed and conic on `Ω`.
- `WaveFrontDistribution.hasMackeyConvergenceCondition`: Dabrowski–Brouder's Mackey convergence
  condition on `WaveFrontDistribution Ω Γ` (`[dab, Lemma 21, p. 1363]`).
- `WaveFrontDistribution.instHasSequentialWeb`: canonical `HasSequentialWeb` instance on
  `WaveFrontDistribution Ω Γ`.
-/

public section

noncomputable section

open Bornology Filter Function Metric Set TopologicalSpace TestFunction
open scoped Distributions Topology ContDiff CompactConvergenceCLM Pointwise Uniformity

section DualAndBanachTightWebs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def banachTightRobertsonWeb (B : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B] : RobertsonWeb B where
  sets k _ := Metric.closedBall (0 : B) ((1 / 2 : ℝ) ^ (k + 1))
  absConvex k _ := ⟨balanced_iff_smul_mem.mpr fun c hc x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_of_le_one_left (norm_nonneg x) hc).trans hx,
    convex_closedBall 0 _⟩
  add_subset := by
    rintro k _ _ _ ⟨x, hx, y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
    calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      _ ≤ (1 / 2 : ℝ) ^ (k + 1 + 1) + (1 / 2 : ℝ) ^ (k + 1 + 1) := add_le_add hx hy
      _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  absorbent_zero := (absorbent_nhds_zero (Metric.closedBall_mem_nhds 0 (by positivity))).mono
    (subset_iUnion (fun _ : ℕ ↦ Metric.closedBall (0 : B) ((1 / 2 : ℝ) ^ (0 + 1))) 0)
  absorbsIn_succ k _ x _ := by
    obtain ⟨r, hr, h⟩ := (absorbent_iff_absorbsIn_univ.mp (absorbent_nhds_zero
      (Metric.closedBall_mem_nhds (0 : B) (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2)))))
      x (mem_univ x)
    exact ⟨r, hr, fun c hc ↦ let ⟨y, hy, hyx⟩ := h c hc; ⟨y, mem_iUnion.mpr ⟨0, hy⟩, hyx⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma tail_norm_le {G : Type*} [NormedAddCommGroup G]
    {z : ℕ → G} {C : ℝ} (_hC : 0 ≤ C) {a : ℕ}
    (ha : ∀ r : ℕ, ‖z r‖ ≤ C * (1 / 2 : ℝ) ^ (a + r + 1)) (hsumm : Summable z) :
    ‖∑' r : ℕ, z r‖ ≤ C * (1 / 2 : ℝ) ^ a := by
  have hbd : Summable fun r : ℕ ↦ C * (1 / 2 : ℝ) ^ (a + r + 1) :=
    (summable_geometric_two.comp_injective
      fun x y (hxy : a + x + 1 = a + y + 1) ↦ by omega).mul_left C
  have hts : ∑' r : ℕ, C * (1 / 2 : ℝ) ^ (a + r + 1) = C * (1 / 2 : ℝ) ^ a := by
    simp_rw [show ∀ r : ℕ, C * (1 / 2 : ℝ) ^ (a + r + 1) =
      (C * (1 / 2 : ℝ) ^ (a + 1)) * (1 / 2 : ℝ) ^ r from fun r ↦ by
      rw [mul_assoc, ← pow_add]; congr 2; omega, tsum_mul_left, tsum_geometric_two]; ring
  exact (le_of_tendsto hsumm.hasSum.tendsto_sum_nat.norm
    (Eventually.of_forall fun N ↦ (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ ↦ ha r).trans
      (hbd.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)))).trans hts.le

omit [FiniteDimensional ℝ E] in
private theorem banachTightRobertsonWeb_isOrdered_and_isTight (B : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] :
    (banachTightRobertsonWeb B).IsOrdered ∧ (banachTightRobertsonWeb B).IsTight := by
  refine ⟨fun _ _ _ _ ↦ Subset.rfl, fun s x hx ↦ ?_⟩
  have hnorm : ∀ k, ‖x k‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    simpa [banachTightRobertsonWeb, dist_zero_right] using hx k
  have hsumm : Summable x := Summable.of_norm_bounded
    (summable_geometric_two.comp_injective (add_left_injective 1)) hnorm
  refine ⟨fun m ↦ ∑' r : ℕ, x (m + r),
    fun m ↦ (hsumm.comp_injective (add_right_injective m)).hasSum, fun k ↦ ?_⟩
  rw [RobertsonWeb.strand_apply, banachTightRobertsonWeb, Metric.mem_closedBall, dist_zero_right]
  have htail := tail_norm_le (C := 1) zero_le_one (a := k + 2)
    (fun r ↦ by simpa [add_assoc] using hnorm (k + 2 + r))
    (hsumm.comp_injective (add_right_injective (k + 2)))
  dsimp only [Function.comp_apply] at htail
  have hpow : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith


omit [FiniteDimensional ℝ E] in
private lemma exists_testDualBall_bound {K : Compacts E} (T : 𝓓^{⊤}_{K}(E, ℝ) →L[ℝ] ℂ)
    {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ f ∈ testDualBall K N₀, ‖T f‖ < ε := by
  have hcont : ContinuousAt T 0 := T.continuous.continuousAt
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds] at hcont
  obtain ⟨I, δ, hδ, hI⟩ :=
    ((ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K).mem_nhds_iff 0 _).mp (hcont ε hε)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max (I.sup id) n₀, fun f hf ↦ ?_⟩
  have hball : f ∈ (I.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)).ball 0 δ := by
    rw [Seminorm.mem_ball_zero]
    exact Seminorm.finset_sup_apply_lt hδ fun i hi ↦
      (mem_testDualBall_iff.mp hf i ((Finset.le_sup (f := id) hi).trans (le_max_left _ _))).trans_lt
        ((pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)).trans_lt hn₀)
  simpa [dist_zero_right] using hI hball

private noncomputable def testDualTightRobertsonWeb (K : Compacts E) :
    RobertsonWeb (𝓓^{⊤}_{K}(E, ℝ) →L[ℝ] ℂ) where
  sets k t := ⋂ i : Fin (k + 1),
    {T : 𝓓^{⊤}_{K}(E, ℝ) →L[ℝ] ℂ | ∀ f ∈ testDualBall K (t i),
      ‖T f‖ ≤ ((t i : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1)}
  absConvex k t :=
    ⟨balanced_iInter fun i ↦ balanced_iff_smul_mem.mpr fun c hc T hT f hf ↦ by
      simp only [mem_ofPred_eq, smul_apply, Real.norm_eq_abs, norm_smul] at *
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hT f hf),
    convex_iInter fun i T₁ hT₁ T₂ hT₂ a b ha hb hab f hf ↦ by
      simp only [mem_ofPred_eq, add_apply, smul_apply] at *
      calc ‖a • T₁ f + b • T₂ f‖ ≤ a * ‖T₁ f‖ + b * ‖T₂ f‖ := by
            simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
              norm_add_le (a • T₁ f) (b • T₂ f)
        _ ≤ (a + b) * (((t i : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1)) := by
            nlinarith [hT₁ f hf, hT₂ f hf]
        _ = ((t i : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1) := by rw [hab, one_mul]⟩
  add_subset := by
    rintro k t n _ ⟨T₁, hT₁, T₂, hT₂, rfl⟩
    rw [mem_iInter] at hT₁ hT₂ ⊢; intro i f hf
    have h1 := mem_ofPred_eq.mp (hT₁ (Fin.castSucc i)) f (by simpa using hf)
    have h2 := mem_ofPred_eq.mp (hT₂ (Fin.castSucc i)) f (by simpa using hf)
    simp only [Fin.snoc_castSucc, add_apply] at h1 h2 ⊢
    linarith [norm_add_le (T₁ f) (T₂ f), show ((t i : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1 + 1) +
      ((t i : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1 + 1) = ((t i : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1) by ring]
  absorbent_zero T := by
    obtain ⟨N₀, hN₀⟩ := exists_testDualBall_bound T (by positivity : (0 : ℝ) < 1 / 2)
    refine Absorbs.of_norm ⟨1, fun c hc z hz ↦ ?_⟩; rw [mem_singleton_iff.mp hz]
    refine ⟨c⁻¹ • T, mem_iUnion.mpr ⟨N₀, mem_iInter.mpr fun _ f hf ↦ ?_⟩,
      smul_inv_smul₀ (norm_pos_iff.mp (zero_lt_one.trans_le hc)) T⟩
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_inv]
    have hcinv : |c|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa [Real.norm_eq_abs] using hc)
    have hmul : |c|⁻¹ * ‖T f‖ ≤ ((N₀ : ℝ) + 1) * (1 / 2 : ℝ) ^ (0 + 1) :=
      calc |c|⁻¹ * ‖T f‖ ≤ 1 * (1 / 2 : ℝ) :=
            mul_le_mul hcinv (hN₀ f hf).le (norm_nonneg _) zero_le_one
        _ ≤ ((N₀ : ℝ) + 1) * (1 / 2 : ℝ) ^ (0 + 1) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
    exact hmul
  absorbsIn_succ k t T hT := by
    obtain ⟨N₀, hN₀⟩ :=
      exists_testDualBall_bound T (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2))
    refine ⟨2, by norm_num, fun c hc ↦
      ⟨c⁻¹ • T, mem_iUnion.mpr ⟨N₀, mem_iInter.mpr fun i f hf ↦ ?_⟩,
      smul_inv_smul₀ (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hc)) T⟩⟩
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_inv]
    have hTi : ‖T f‖ ≤ ((Fin.snoc (α := fun _ ↦ ℕ) t N₀ i : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
      refine Fin.lastCases (fun hf' ↦ ?_) (fun j hf' ↦ ?_) i hf
      · simp only [Fin.snoc_last] at hf' ⊢
        have hpow : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        nlinarith [(hN₀ f hf').le, Nat.cast_nonneg (α := ℝ) N₀,
          show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity]
      · simp only [Fin.snoc_castSucc] at hf' ⊢
        exact mem_ofPred_eq.mp (mem_iInter.mp hT j) f hf'
    calc |c|⁻¹ * ‖T f‖ ≤ (1 / 2 : ℝ) * (((Fin.snoc (α := fun _ ↦ ℕ) t N₀ i : ℝ) + 1) *
            (1 / 2 : ℝ) ^ (k + 1)) :=
          mul_le_mul (by rw [one_div, ← Real.norm_eq_abs]; exact inv_anti₀ (by norm_num) hc)
            hTi (norm_nonneg _) (by positivity)
      _ = ((Fin.snoc (α := fun _ ↦ ℕ) t N₀ i : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 2) := by ring

private lemma geom_ico_le (m : ℕ) : ∀ (k a : ℕ),
    ∑ r ∈ Finset.Ico a (a + k), (1 / 2 : ℝ) ^ (m + r + 1) ≤ (1 / 2 : ℝ) ^ (m + a)
  | 0, _ => by simp
  | k + 1, a => by
    have hsp : Finset.Ico a (a + (k + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + k)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    have hh : (1 / 2 : ℝ) ^ (m + a + 1) + (1 / 2 : ℝ) ^ (m + (a + 1)) = (1 / 2 : ℝ) ^ (m + a) := by
      rw [show m + (a + 1) = m + a + 1 by omega]; ring
    linarith [geom_ico_le m k (a + 1)]

omit [FiniteDimensional ℝ E] in
private theorem testDualTightRobertsonWeb_isOrdered_and_isTight (K : Compacts E) :
    (testDualTightRobertsonWeb K).IsOrdered ∧ (testDualTightRobertsonWeb K).IsTight := by
  refine ⟨fun k r s hrs T hT ↦ mem_iInter.mpr fun i f hf ↦ ?_, fun s T hT ↦ ?_⟩
  · have hfr : f ∈ testDualBall K (r i) := mem_testDualBall_iff.mpr fun j hj ↦
      (mem_testDualBall_iff.mp hf j (hj.trans (hrs i))).trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right (hrs i) 1))
    exact (mem_ofPred_eq.mp (mem_iInter.mp hT i) f hfr).trans
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.add_le_add_right (hrs i) 1) (by positivity))
  · have hsumm : ∀ f : 𝓓^{⊤}_{K}(E, ℝ), Summable fun k ↦ T k f := fun f ↦ by
      obtain ⟨r, hr, hrf⟩ :=
        (absorbent_nhds_zero (𝕜 := ℝ) (testDualBall_mem_nhds K (s 0)) f).exists_pos
      obtain ⟨y, hy, hyf⟩ := hrf r (by rw [Real.norm_of_nonneg hr.le]) (mem_singleton f)
      have hmem : r⁻¹ • f ∈ testDualBall K (s 0) :=
        (show y = r⁻¹ • f by rw [← hyf, inv_smul_smul₀ hr.ne']) ▸ hy
      refine Summable.of_norm_bounded
        ((summable_geometric_two.comp_injective (add_left_injective 1)).mul_left
          (r * ((s 0 : ℝ) + 1))) fun k ↦ ?_
      have hk := mem_ofPred_eq.mp (mem_iInter.mp (hT k) ⟨0, Nat.zero_lt_succ k⟩) (r⁻¹ • f) hmem
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_iff₀ hr] at hk
      exact hk.trans (by dsimp only [Function.comp_apply]; ring_nf; rfl)
    let v_lin : ℕ → 𝓓^{⊤}_{K}(E, ℝ) →ₗ[ℝ] ℂ := fun m ↦
      { toFun := fun f ↦ ∑' r : ℕ, T (m + r) f
        map_add' := fun f g ↦ by
          simp only [map_add]
          exact ((hsumm f).comp_injective (add_right_injective m)).tsum_add
            ((hsumm g).comp_injective (add_right_injective m))
        map_smul' := fun c f ↦ by
          simp only [map_smul, RingHom.id_apply, Complex.real_smul]; exact tsum_mul_left }
    have hv_cont : ∀ m : ℕ, Continuous (v_lin m) := fun m ↦ by
      refine continuous_of_continuousAt_zero (v_lin m) ?_
      rw [ContinuousAt, map_zero, Metric.tendsto_nhds]; intro ε hε
      let C : ℝ := ((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ m + 1
      have hC_pos : 0 < C := by positivity
      filter_upwards [(set_smul_mem_nhds_zero_iff (div_pos hε hC_pos).ne').mpr
        (testDualBall_mem_nhds K (s m))] with g hg
      rcases hg with ⟨f, hf, rfl⟩
      rw [dist_zero_right, map_smul, norm_smul, Real.norm_of_nonneg (div_pos hε hC_pos).le]
      have h1 : ‖v_lin m f‖ ≤ ((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
        simpa [v_lin] using tail_norm_le (by positivity)
          (fun r ↦ mem_ofPred_eq.mp (mem_iInter.mp (hT (m + r)) ⟨m, by omega⟩) f hf)
          ((hsumm f).comp_injective (add_right_injective m))
      nlinarith [mul_le_mul_of_nonneg_left h1 (div_pos hε hC_pos).le,
        show (ε / C) * C = ε from div_mul_cancel₀ ε hC_pos.ne']
    let v : ℕ → 𝓓^{⊤}_{K}(E, ℝ) →L[ℝ] ℂ := fun m ↦ ⟨v_lin m, hv_cont m⟩
    refine ⟨v, fun m ↦ ?_, fun k ↦ mem_iInter.mpr fun i f hf ↦ ?_⟩
    · rw [HasSum, ← sub_zero (v m), ← tendsto_sub_nhds_zero_iff,
        ((ContinuousLinearMap.hasBasis_nhds_zero_of_basis
          (Metric.nhds_basis_ball (x := (0 : ℂ)))).tendsto_right_iff)]
      rintro ⟨B, ε⟩ ⟨hB, hε⟩
      obtain ⟨c, hc_pos, hcB⟩ := (hB (testDualBall_mem_nhds K (s m))).exists_pos
      have hsm_nonneg : 0 ≤ ((s m : ℝ) + 1) := by positivity
      let M_den : ℝ := 2 * c * ((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ m
      have hM_pos : 0 < M_den := by positivity
      obtain ⟨N₀, hN₀⟩ :=
        exists_pow_lt_of_lt_one (div_pos hε hM_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine eventually_atTop.mpr ⟨Finset.range N₀, fun A hA g hgB ↦ ?_⟩
      obtain ⟨f, hf, rfl⟩ := hcB c (by rw [Real.norm_of_nonneg hc_pos.le]) hgB
      have h1 := ((hsumm f).comp_injective (add_right_injective m)).sum_add_tsum_nat_add N₀
      simp only [Function.comp_apply] at h1
      have hdiff : ((∑ r ∈ A, T (m + r)) - v m) (c • f) =
          c * ((∑ r ∈ A \ Finset.range N₀, T (m + r) f) - ∑' r : ℕ, T (m + (N₀ + r)) f) := by
        change (∑ r ∈ A, T (m + r)) (c • f) - v_lin m (c • f) = _
        rw [show (∑ r ∈ A, T (m + r)) (c • f) = c * ∑ r ∈ A, T (m + r) f by
          simp [sum_apply, map_smul, Finset.mul_sum], map_smul]; dsimp only [v_lin]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.real_smul, ← h1, ← Finset.sum_sdiff hA,
          tsum_congr fun i ↦ show T (m + (i + N₀)) f = T (m + (N₀ + i)) f by congr 1; ring_nf]
        ring
      simp only [sub_zero, Metric.mem_ball, dist_zero_right]
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
      have htb1 : ‖∑' r : ℕ, T (m + (N₀ + r)) f‖ ≤ ((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + N₀) := by
        simpa [add_assoc] using tail_norm_le (a := m + N₀) hsm_nonneg
          (fun r ↦ by simpa [add_assoc] using
            mem_ofPred_eq.mp (mem_iInter.mp (hT (m + (N₀ + r))) ⟨m, by omega⟩) f hf)
          ((hsumm f).comp_injective fun a b (hab : m + (N₀ + a) = m + (N₀ + b)) ↦ by omega)
      have hsub_ico : A \ Finset.range N₀ ⊆ Finset.Ico N₀ (N₀ + (A.sup id + 1)) := fun r hr ↦ by
        rw [Finset.mem_sdiff, Finset.mem_range] at hr
        have hle := Finset.le_sup (f := id) hr.1; dsimp at hle; rw [Finset.mem_Ico]; omega
      have htb2 : ‖∑ r ∈ A \ Finset.range N₀, T (m + r) f‖ ≤
          ((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + N₀) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ ↦
            mem_ofPred_eq.mp (mem_iInter.mp (hT (m + r)) ⟨m, by omega⟩) f hf).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ ↦ by positivity).trans
            ((Finset.mul_sum _ _ _).symm.le.trans
              (mul_le_mul_of_nonneg_left (geom_ico_le m (A.sup id + 1) N₀) hsm_nonneg))))
      have hsn := (norm_sub_le _ _).trans (add_le_add htb2 htb1)
      calc c * ‖(∑ r ∈ A \ Finset.range N₀, T (m + r) f) - ∑' r : ℕ, T (m + (N₀ + r)) f‖
          ≤ c * (2 * (((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + N₀))) :=
            mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        _ = M_den * (1 / 2 : ℝ) ^ N₀ := by simp [M_den, pow_add]; ring
        _ < M_den * (ε / M_den) := mul_lt_mul_of_pos_left hN₀ hM_pos
        _ = ε := mul_div_cancel₀ _ hM_pos.ne'
    · have hsi_nonneg : 0 ≤ ((s i.1 : ℝ) + 1) := by positivity
      exact (tail_norm_le hsi_nonneg
        (fun r ↦ mem_ofPred_eq.mp (mem_iInter.mp (hT ((k + 2) + r)) ⟨i.1, by omega⟩) f hf)
        ((hsumm f).comp_injective (add_right_injective (k + 2)))).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) hsi_nonneg)


end DualAndBanachTightWebs

section TightWeb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma mem_sets_cast {G : Type*} (S : ∀ k : ℕ, (Fin (k + 1) → ℕ) → Set G)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) {f₁ : Fin (k₁ + 1) → ℕ} {f₂ : Fin (k₂ + 1) → ℕ}
    (hf : ∀ (i : ℕ) (h₁ : i < k₁ + 1) (h₂ : i < k₂ + 1), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩)
    {x : G} (hx : x ∈ S k₁ f₁) : x ∈ S k₂ f₂ := by
  subst hk
  have hfun : f₁ = f₂ := funext fun ⟨i, hi⟩ ↦ hf i hi hi
  rw [← hfun]
  exact hx

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private def orderedPiNat {G : ℕ → Type*} [∀ j, AddCommGroup (G j)] [∀ j, Module ℝ (G j)]
    [∀ j, TopologicalSpace (G j)] (W : ∀ j : ℕ, RobertsonWeb (G j))
    (hW_ord : ∀ j, (W j).IsOrdered) : RobertsonWeb (∀ j : ℕ, G j) where
  sets k t := {x : ∀ j : ℕ, G j | ∀ (j : ℕ) (hj : j ≤ k),
    x j ∈ (W j).sets (k - j) (fun i : Fin (k - j + 1) ↦ t ⟨j + i.1, by omega⟩)}
  absConvex k t :=
    ⟨balanced_iff_smul_mem.mpr fun c hc x hx j hj ↦
        ((W j).absConvex (k - j) _).1.smul_mem hc (hx j hj),
      fun x hx y hy a b ha hb hab j hj ↦
        ((W j).absConvex (k - j) _).2 (hx j hj) (hy j hj) ha hb hab⟩
  add_subset k t n := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ j hj
    let t_j : Fin (k - j + 1) → ℕ := fun i ↦ t ⟨j + i.1, by omega⟩
    have hsn : ∀ (i : ℕ) (h₁ : i < (k + 1) - j + 1) (h₂ : i < (k - j) + 1 + 1),
        Fin.snoc (α := fun _ ↦ ℕ) t n ⟨j + i, by omega⟩ =
          Fin.snoc (α := fun _ ↦ ℕ) t_j n ⟨i, h₂⟩ := fun i h₁ h₂ ↦ by
      by_cases hi : i < k - j + 1
      · have a1 : (⟨j + i, by omega⟩ : Fin (k + 2)) = Fin.castSucc ⟨j + i, by omega⟩ := rfl
        have a2 : (⟨i, h₂⟩ : Fin (k - j + 1 + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
        rw [a1, Fin.snoc_castSucc (α := fun _ ↦ ℕ), a2, Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
      · have a1 : (⟨j + i, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp; omega)
        have a2 : (⟨i, h₂⟩ : Fin (k - j + 1 + 1)) = Fin.last (k - j + 1) :=
          Fin.ext (by simp; omega)
        rw [a1, Fin.snoc_last (α := fun _ ↦ ℕ), a2, Fin.snoc_last (α := fun _ ↦ ℕ)]
    have hx' : x j ∈ (W j).sets ((k - j) + 1) (Fin.snoc t_j n) :=
      mem_sets_cast (W j).sets (by omega) hsn (hx j (by omega))
    have hy' : y j ∈ (W j).sets ((k - j) + 1) (Fin.snoc t_j n) :=
      mem_sets_cast (W j).sets (by omega) hsn (hy j (by omega))
    exact (W j).add_subset (k - j) t_j n (add_mem_add hx' hy')
  absorbent_zero x := by
    obtain ⟨r, hr_pos, hr⟩ :=
      (absorbent_iff_absorbsIn_univ.mp (W 0).absorbent_zero) (x 0) (mem_univ (x 0))
    refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := hr c hc
    dsimp only at hy₀_eq
    obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp hy₀
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
    let y : ∀ j : ℕ, G j := fun j ↦ if h : j = 0 then h ▸ y₀ else c⁻¹ • x j
    refine ⟨y, mem_iUnion.mpr ⟨m₀, fun j hj ↦ ?_⟩, ?_⟩
    · obtain rfl : j = 0 := by omega
      simp only [y, ↓reduceDIte]; exact hm₀
    · ext j; rcases eq_or_ne j 0 with rfl | hj0
      · simp [y, hy₀_eq]
      · simp [y, hj0, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  absorbsIn_succ k t x hx := by
    have hr₁_ex : ∀ j : Fin (k + 1), ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, r ≤ ‖c‖ →
        x j.1 ∈ c • (⋃ m : ℕ, (W j.1).sets ((k - j.1) + 1)
          (Fin.snoc (fun i : Fin (k - j.1 + 1) ↦ t ⟨j.1 + i.1, by omega⟩) m)) :=
      fun j ↦ (W j.1).absorbsIn_succ (k - j.1) _ (x j.1) (hx j.1 (by omega))
    choose r₁ hr₁_pos hr₁ using hr₁_ex
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := (absorbent_iff_absorbsIn_univ.mp (W (k + 1)).absorbent_zero)
      (x (k + 1)) (mem_univ (x (k + 1)))
    let r : ℝ := 1 + r₂ + ∑ j : Fin (k + 1), r₁ j
    have hr_pos : 0 < r := by
      have : 0 ≤ ∑ j : Fin (k + 1), r₁ j := Finset.sum_nonneg fun j _ ↦ (hr₁_pos j).le
      linarith
    refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
    have hm₁_ex : ∀ j : Fin (k + 1), ∃ m : ℕ,
        c⁻¹ • x j.1 ∈ (W j.1).sets ((k - j.1) + 1)
          (Fin.snoc (fun i : Fin (k - j.1 + 1) ↦ t ⟨j.1 + i.1, by omega⟩) m) := fun j ↦ by
      have hle : r₁ j ≤ ‖c‖ := by
        have h1 : r₁ j ≤ ∑ i : Fin (k + 1), r₁ i :=
          Finset.single_le_sum (fun i _ ↦ (hr₁_pos i).le) (Finset.mem_univ j)
        linarith
      obtain ⟨z, hz, hzx⟩ := hr₁ j c hle
      dsimp only at hzx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hz
      refine ⟨m, ?_⟩
      rwa [← hzx, inv_smul_smul₀ hc0]
    choose m₁ hm₁ using hm₁_ex
    obtain ⟨z₂, hz₂, hz₂x⟩ := hr₂ c (by
      have : 0 ≤ ∑ j : Fin (k + 1), r₁ j := Finset.sum_nonneg fun j _ ↦ (hr₁_pos j).le
      linarith)
    dsimp only at hz₂x
    obtain ⟨m₂, hm₂⟩ := mem_iUnion.mp hz₂
    have hz₂_inv : c⁻¹ • x (k + 1) ∈ (W (k + 1)).sets 0 (fun _ ↦ m₂) := by
      rwa [← hz₂x, inv_smul_smul₀ hc0]
    let n : ℕ := max m₂ (Finset.univ.sup m₁)
    refine ⟨c⁻¹ • x, mem_iUnion.mpr ⟨n, fun j hj ↦ ?_⟩, smul_inv_smul₀ hc0 x⟩
    rcases eq_or_lt_of_le hj with rfl | hj_lt
    · exact mem_sets_cast (W (k + 1)).sets (by omega) (fun i _ _ ↦ by
        obtain rfl : i = 0 := by omega
        have hidx : (⟨(k + 1) + 0, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext rfl
        rw [hidx, Fin.snoc_last (α := fun _ ↦ ℕ)])
        (hW_ord (k + 1) 0 (fun _ ↦ m₂) (fun _ ↦ n) (fun _ ↦ le_max_left _ _) hz₂_inv)
    · have hk_eq : k - (⟨j, hj_lt⟩ : Fin (k + 1)).1 + 1 = k + 1 - j := by dsimp only; omega
      have hord := hW_ord j ((k - j) + 1)
        (Fin.snoc (fun i : Fin (k - j + 1) ↦ t ⟨j + i.1, by omega⟩) (m₁ ⟨j, hj_lt⟩))
        (Fin.snoc (fun i : Fin (k - j + 1) ↦ t ⟨j + i.1, by omega⟩) n)
        (Fin.lastCases
          (motive := fun i ↦
            Fin.snoc (α := fun _ ↦ ℕ) (fun r : Fin (k - j + 1) ↦ t ⟨j + r.1, by omega⟩)
              (m₁ ⟨j, hj_lt⟩) i ≤
            Fin.snoc (α := fun _ ↦ ℕ) (fun r : Fin (k - j + 1) ↦ t ⟨j + r.1, by omega⟩) n i)
          (by simp only [Fin.snoc_last, n]
              exact (Finset.le_sup (Finset.mem_univ _)).trans (le_max_right _ _))
          (fun i ↦ by simp only [Fin.snoc_castSucc, le_rfl]))
        (hm₁ ⟨j, hj_lt⟩)
      refine mem_sets_cast (W j).sets hk_eq (fun i h₁ _ ↦ ?_) hord
      by_cases hi : i < k - j + 1
      · have a1 : (⟨i, h₁⟩ : Fin (k - j + 1 + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
        have a2 : (⟨j + i, by omega⟩ : Fin (k + 2)) = Fin.castSucc ⟨j + i, by omega⟩ := rfl
        rw [a1, Fin.snoc_castSucc (α := fun _ ↦ ℕ), a2, Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
      · have a1 : (⟨i, h₁⟩ : Fin (k - j + 1 + 1)) = Fin.last (k - j + 1) :=
          Fin.ext (by simp; omega)
        have a2 : (⟨j + i, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp; omega)
        rw [a1, Fin.snoc_last (α := fun _ ↦ ℕ), a2, Fin.snoc_last (α := fun _ ↦ ℕ)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma orderedPiNat_isOrdered {G : ℕ → Type*} [∀ j, AddCommGroup (G j)]
    [∀ j, Module ℝ (G j)] [∀ j, TopologicalSpace (G j)]
    {W : ∀ j : ℕ, RobertsonWeb (G j)} (hW_ord : ∀ j, (W j).IsOrdered) :
    (orderedPiNat W hW_ord).IsOrdered :=
  fun k r s hrs _ hx j hj ↦ hW_ord j (k - j) _ _ (fun i ↦ hrs ⟨j + i.1, by omega⟩) (hx j hj)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma orderedPiNat_isTight {G : ℕ → Type*} [∀ j, AddCommGroup (G j)]
    [∀ j, Module ℝ (G j)] [∀ j, TopologicalSpace (G j)] [∀ j, IsTopologicalAddGroup (G j)]
    {W : ∀ j : ℕ, RobertsonWeb (G j)} (hW_ord : ∀ j, (W j).IsOrdered)
    (hW : ∀ j, (W j).IsTight) :
    (orderedPiNat W hW_ord).IsTight := by
  intro s x hx
  have hcoord : ∀ j : ℕ, ∃ v_j : ℕ → G j,
      (∀ m, HasSum (fun r ↦ x (j + (m + r)) j) (v_j m)) ∧
        ∀ d : ℕ, v_j (d + 2) ∈ (W j).strand (fun i ↦ s (j + i)) d := fun j ↦ by
    refine hW j (fun i ↦ s (j + i)) (fun d ↦ x (j + d) j) fun d ↦ ?_
    exact mem_sets_cast (W j).sets (by omega)
      (f₂ := fun i ↦ s (j + i.1)) (fun i _ _ ↦ rfl) (hx (j + d) j (by omega))
  choose v_j hv_sum hv_mem using hcoord
  let v : ℕ → (∀ j : ℕ, G j) := fun m j ↦
    if j ≤ m then v_j j (m - j) else (∑ r ∈ Finset.range (j - m), x (m + r) j) + v_j j 0
  have hpi : ∀ (f : ℕ → ∀ j, G j) (g : ∀ j, G j),
      HasSum f g ↔ ∀ j, HasSum (fun r ↦ f r j) (g j) := fun f g ↦ by
    simp only [HasSum, tendsto_pi_nhds, Finset.sum_apply]
  refine ⟨v, fun m ↦ (hpi _ _).mpr fun j ↦ ?_, fun k j hj ↦ ?_⟩
  · by_cases hjm : j ≤ m
    · simp only [v, ite_eq_left hjm]
      have hidx : ∀ r, m + r = j + (m - j + r) := fun r ↦ by omega
      simp_rw [hidx]; exact hv_sum j (m - j)
    · simp only [v, ite_eq_right hjm]
      rw [add_comm, ← hasSum_nat_add_iff (j - m)]
      have hidx : ∀ r, m + (r + (j - m)) = j + (0 + r) := fun r ↦ by omega
      simp_rw [hidx]; exact hv_sum j 0
  · have hjk2 : j ≤ k + 2 := by omega
    simp only [v, ite_eq_left hjk2]
    have hidx : k + 2 - j = (k - j) + 2 := by omega
    rw [hidx]
    exact mem_sets_cast (W j).sets (by omega)
      (f₂ := fun i ↦ s (j + i.1)) (fun i _ _ ↦ rfl) (hv_mem j (k - j))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private def robertsonWebProd {G H : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    (W₁ : RobertsonWeb G) (W₂ : RobertsonWeb H)
    (hW₁_ord : W₁.IsOrdered) (hW₂_ord : W₂.IsOrdered) : RobertsonWeb (G × H) where
  sets k t := W₁.sets k t ×ˢ W₂.sets k t
  absConvex k t :=
    ⟨balanced_iff_smul_mem.mpr fun _ hc _ hp ↦
        ⟨(W₁.absConvex k t).1.smul_mem hc hp.1, (W₂.absConvex k t).1.smul_mem hc hp.2⟩,
      fun _ hx _ hy _ _ ha hb hab ↦
        ⟨(W₁.absConvex k t).2 hx.1 hy.1 ha hb hab, (W₂.absConvex k t).2 hx.2 hy.2 ha hb hab⟩⟩
  add_subset k t n := by
    rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, ⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, rfl⟩
    exact ⟨W₁.add_subset k t n (Set.add_mem_add hx₁ hy₁),
      W₂.add_subset k t n (Set.add_mem_add hx₂ hy₂)⟩
  absorbent_zero p := by
    obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
      (absorbent_iff_absorbsIn_univ.mp W₁.absorbent_zero) p.1 (mem_univ p.1)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
      (absorbent_iff_absorbsIn_univ.mp W₂.absorbent_zero) p.2 (mem_univ p.2)
    refine Absorbs.of_norm ⟨max r₁ r₂, fun c hc z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := hr₁ c ((le_max_left r₁ r₂).trans hc)
    obtain ⟨y₂, hy₂, hy₂_eq⟩ := hr₂ c ((le_max_right r₁ r₂).trans hc)
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hy₁
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hy₂
    exact ⟨(y₁, y₂), mem_iUnion.mpr ⟨max n₁ n₂,
      ⟨hW₁_ord 0 _ _ (fun _ ↦ le_max_left _ _) hn₁,
       hW₂_ord 0 _ _ (fun _ ↦ le_max_right _ _) hn₂⟩⟩,
      Prod.ext hy₁_eq hy₂_eq⟩
  absorbsIn_succ k t p hp := by
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := W₁.absorbsIn_succ k t p.1 hp.1
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := W₂.absorbsIn_succ k t p.2 hp.2
    refine ⟨max r₁ r₂, lt_of_lt_of_le hr₁_pos (le_max_left _ _), fun c hc ↦ ?_⟩
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := hr₁ c ((le_max_left r₁ r₂).trans hc)
    obtain ⟨y₂, hy₂, hy₂_eq⟩ := hr₂ c ((le_max_right r₁ r₂).trans hc)
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hy₁
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hy₂
    refine ⟨(y₁, y₂), mem_iUnion.mpr ⟨max n₁ n₂, ⟨?_, ?_⟩⟩, Prod.ext hy₁_eq hy₂_eq⟩
    · exact hW₁_ord (k + 1) _ _
        (Fin.lastCases (by simp) fun i ↦ by simp) hn₁
    · exact hW₂_ord (k + 1) _ _
        (Fin.lastCases (by simp) fun i ↦ by simp) hn₂

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma robertsonWebProd_isTight {G H : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    {W₁ : RobertsonWeb G} {W₂ : RobertsonWeb H}
    {hW₁_ord : W₁.IsOrdered} {hW₂_ord : W₂.IsOrdered}
    (hW₁ : W₁.IsTight) (hW₂ : W₂.IsTight) :
    (robertsonWebProd W₁ W₂ hW₁_ord hW₂_ord).IsTight := by
  intro s p hp
  obtain ⟨v₁, hv₁_sum, hv₁_mem⟩ := hW₁ s (fun k ↦ (p k).1) fun k ↦ (hp k).1
  obtain ⟨v₂, hv₂_sum, hv₂_mem⟩ := hW₂ s (fun k ↦ (p k).2) fun k ↦ (hp k).2
  exact ⟨fun m ↦ (v₁ m, v₂ m), fun m ↦ (hv₁_sum m).prodMk (hv₂_sum m),
    fun k ↦ ⟨hv₁_mem k, hv₂_mem k⟩⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private def robertsonWebComapLinear {G H : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    (f : G →ₗ[ℝ] H) (W : RobertsonWeb H) :
    RobertsonWeb G where
  sets k t := f ⁻¹' W.sets k t
  absConvex k t :=
    ⟨(W.absConvex k t).1.mulActionHom_preimage f.toMulActionHom,
      (W.absConvex k t).2.linear_preimage f⟩
  add_subset k t n := fun _ ⟨x, hx, y, hy, hxy⟩ ↦ by
    cases hxy; rw [mem_preimage, map_add]; exact W.add_subset k t n (Set.add_mem_add hx hy)
  absorbent_zero := by
    rw [← preimage_iUnion]
    intro x
    obtain ⟨r, hr_pos, hr⟩ :=
      (absorbent_iff_absorbsIn_univ.mp W.absorbent_zero) (f x) (mem_univ (f x))
    refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    obtain ⟨y, hy, hyx⟩ := hr c hc
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
    have hy_eq : y = f (c⁻¹ • x) := by
      rw [map_smul, ← hyx, inv_smul_smul₀ hc0]
    exact ⟨c⁻¹ • x, by rwa [mem_preimage, ← hy_eq], smul_inv_smul₀ hc0 x⟩
  absorbsIn_succ k t x hx := by
    obtain ⟨r, hr_pos, hr⟩ := W.absorbsIn_succ k t (f x) hx
    refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := hr c hc
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
    have hy_eq : y = f (c⁻¹ • x) := by
      rw [map_smul, ← hyx, inv_smul_smul₀ hc0]
    rw [← preimage_iUnion]
    exact ⟨c⁻¹ • x, by rwa [mem_preimage, ← hy_eq], smul_inv_smul₀ hc0 x⟩

omit [FiniteDimensional ℝ E] in
private lemma mem_testDualTightRobertsonWeb_sets {K : Compacts E} {k : ℕ} {t : Fin (k + 1) → ℕ}
    {T : 𝓓^{⊤}_{K}(E, ℝ) →L[ℝ] ℂ} (hT : T ∈ (testDualTightRobertsonWeb K).sets k t)
    (i : Fin (k + 1)) {f : 𝓓^{⊤}_{K}(E, ℝ)} (hf : f ∈ testDualBall K (t i)) :
    ‖T f‖ ≤ ((t i : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1) :=
  mem_ofPred_eq.mp (mem_iInter.mp hT i) f hf

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma mem_banachTightRobertsonWeb_sets {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {k : ℕ} {t : Fin (k + 1) → ℕ}
    {x : B} (hx : x ∈ (banachTightRobertsonWeb B).sets k t) :
    ‖x‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  simpa [banachTightRobertsonWeb, dist_zero_right] using hx

omit [FiniteDimensional ℝ E] in
private noncomputable def evalDualCLM {Ω : Opens E} (K : ℕ → Compacts E)
    (hKΩ : ∀ m, (K m : Set E) ⊆ Ω) (Γ : Set (E × E)) (m : ℕ) :
    WaveFrontDistribution Ω Γ →L[ℝ] (𝓓^{⊤}_{K m}(E, ℝ) →L[ℝ] ℂ) :=
  let L : WaveFrontDistribution Ω Γ →ₗ[ℝ] (𝓓^{⊤}_{K m}(E, ℝ) →L[ℝ] ℂ) :=
    { toFun := fun u ↦ u.val.comp (ofSupportedInCLM ℝ (hKΩ m))
      map_add' := fun u v ↦ by
        ext f
        change (u.val + v.val) (ofSupportedInCLM ℝ (hKΩ m) f) =
          u.val (ofSupportedInCLM ℝ (hKΩ m) f) + v.val (ofSupportedInCLM ℝ (hKΩ m) f)
        rw [FunLike.coe_add, Pi.add_apply]
      map_smul' := fun c u ↦ by
        ext f
        change ((c : ℂ) • u.val) (ofSupportedInCLM ℝ (hKΩ m) f) =
          c • u.val (ofSupportedInCLM ℝ (hKΩ m) f)
        rw [FunLike.coe_smul, Pi.smul_apply, Complex.real_smul]
        rfl }
  { toLinearMap := L
    cont := by
      refine continuous_of_continuousAt_zero L ?_
      rw [ContinuousAt, map_zero, (ContinuousLinearMap.hasBasis_nhds_zero).tendsto_right_iff]
      rintro ⟨B', U⟩ ⟨hB', hU⟩
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
      let B : Set 𝓓(Ω, ℝ) := (ofSupportedInCLM ℝ (hKΩ m)) '' B'
      have hB : IsVonNBounded ℝ B := hB'.image (ofSupportedInCLM ℝ (hKΩ m))
      have hws : WithSeminorms (normalSeminormFamily Ω Γ) :=
        WaveFrontDistribution.withSeminorms
      have hopen : {u : WaveFrontDistribution Ω Γ | strongSeminorm Ω Γ B hB u < ε} ∈
          𝓝 (0 : WaveFrontDistribution Ω Γ) :=
        (hws.mem_nhds_iff 0 _).mpr
          ⟨{.strong B hB}, ε, hε, fun u hu ↦ by
            rw [Seminorm.mem_ball_zero] at hu
            exact (Seminorm.le_def.mp (Finset.le_sup (f := normalSeminormFamily Ω Γ)
              (Finset.mem_singleton_self (.strong B hB))) u).trans_lt hu⟩
      refine Filter.mem_of_superset hopen fun u hu f hf ↦ hεU ?_
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖u.val (ofSupportedInCLM ℝ (hKΩ m) f)‖ ≤ strongSeminorm Ω Γ B hB u := by
        rw [strongSeminorm_apply]
        exact le_csSup (bddAbove_strongSeminorm_image u.val hB)
          (mem_image_of_mem _ (mem_image_of_mem _ hf))
      exact hle.trans_lt hu }

private noncomputable def evalMlCLM {Ω : Opens E} {Γ : Set (E × E)}
    (χ_seq : ℕ → 𝓓(Ω, ℂ)) (V_seq : ℕ → Set E)
    (hχV_seq : ∀ j, IsDisjointWaveFrontTriple Ω Γ (χ_seq j) (V_seq j)) (j N : ℕ) :
    WaveFrontDistribution Ω Γ →L[ℝ] BoundedContinuousFunction (V_seq j) ℂ :=
  let L : WaveFrontDistribution Ω Γ →ₗ[ℝ] BoundedContinuousFunction (V_seq j) ℂ :=
    { toFun := fun u ↦
        { toFun := fun ξ : V_seq j ↦
            ((1 + ‖(ξ : E)‖) ^ N : ℝ) • u.val.localFourier (χ_seq j) (ξ : E)
          continuous_toFun :=
            ((continuous_const.add continuous_subtype_val.norm).pow N).smul
              ((Distribution.continuous_localFourier u.val (χ_seq j)).comp continuous_subtype_val)
          map_bounded' := ⟨2 * microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u,
            fun ξ₁ ξ₂ ↦ by
              have hb (ξ : V_seq j) :
                  ‖((1 + ‖(ξ : E)‖) ^ N : ℝ) • u.val.localFourier (χ_seq j) (ξ : E)‖ ≤
                    microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity), microlocalSeminorm_apply]
                exact le_csSup (bddAbove_microlocalSeminorm_image u.2 (hχV_seq j) N)
                  (mem_image_of_mem _ ξ.2)
              calc dist _ _ ≤ ‖_‖ + ‖_‖ := dist_le_norm_add_norm _ _
                _ ≤ _ + _ := add_le_add (hb ξ₁) (hb ξ₂)
                _ = 2 * microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) u := by ring⟩ }
      map_add' := fun u v ↦ by ext ξ; simp [Distribution.localFourier_add, smul_add]
      map_smul' := fun c u ↦ by
        ext ξ
        change ((1 + ‖(ξ : E)‖) ^ N : ℝ) • ((c : ℂ) • u.val).localFourier (χ_seq j) (ξ : E) =
          c • (((1 + ‖(ξ : E)‖) ^ N : ℝ) • u.val.localFourier (χ_seq j) (ξ : E))
        rw [Distribution.localFourier_smul]
        simp only [Complex.real_smul]
        ring }
  { toLinearMap := L
    cont := by
      refine continuous_of_continuousAt_zero L ?_
      rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
      intro ε hε
      let idx : NormalSeminormIdx Ω Γ := .microlocal N (χ_seq j) (V_seq j) (hχV_seq j)
      have hws : WithSeminorms (normalSeminormFamily Ω Γ) :=
        WaveFrontDistribution.withSeminorms
      have hopen : {u : WaveFrontDistribution Ω Γ | normalSeminormFamily Ω Γ idx u < ε} ∈
          𝓝 (0 : WaveFrontDistribution Ω Γ) :=
        (hws.mem_nhds_iff 0 _).mpr
          ⟨{idx}, ε, hε, fun u hu ↦ by
            rw [Seminorm.mem_ball_zero] at hu
            exact (Seminorm.le_def.mp (Finset.le_sup (f := normalSeminormFamily Ω Γ)
              (Finset.mem_singleton_self idx)) u).trans_lt hu⟩
      refine Filter.mem_of_superset hopen fun u hu ↦ ?_
      have hu' : normalSeminormFamily Ω Γ idx u < ε := hu
      change dist (L u) 0 < ε
      rw [dist_zero_right]
      refine ((BoundedContinuousFunction.norm_le (apply_nonneg _ _)).mpr fun ξ ↦ ?_).trans_lt hu'
      change ‖((1 + ‖(ξ : E)‖) ^ N : ℝ) • u.val.localFourier (χ_seq j) (ξ : E)‖ ≤ _
      rw [normalSeminormFamily_microlocal, norm_smul,
        Real.norm_of_nonneg (by positivity), microlocalSeminorm_apply]
      exact le_csSup (bddAbove_microlocalSeminorm_image u.2 (hχV_seq j) N)
        (mem_image_of_mem _ ξ.2) }

/-- **Tight Robertson Web on `WaveFrontDistribution Ω Γ` (`[dab, §5, p. 1363]`)**: when `Γ` is
closed and conic in `Ω × (E \ {0})`, Dabrowski–Brouder's normal wave front distribution space
`WaveFrontDistribution Ω Γ` admits an ordered tight Robertson web, constructed via its injective
continuous linear embedding into a countable product of strong duals of Fréchet spaces
`𝓓^{⊤}_{K_m}(E, ℝ)` and Banach weighted bounded-continuous function spaces `V_j →ᵇ ℂ`. -/
theorem WaveFrontDistribution.exists_tight_robertsonWeb (Ω : Opens E) {Γ : Set (E × E)}
    (hΓ : IsClosedConicWaveFront Ω Γ) :
    ∃ W : RobertsonWeb (WaveFrontDistribution Ω Γ), W.IsOrdered ∧ W.IsTight := by
  classical
  have : CompleteSpace (WaveFrontDistribution Ω Γ) := WaveFrontDistribution.completeSpace hΓ
  obtain ⟨K, hKΩ, hK_int, hK_cov⟩ := exists_compactExhaustion_testFunction Ω
  obtain ⟨χ_seq, V_seq, hχV_seq, hcov⟩ := exists_countable_disjointWaveFrontTriples hΓ
  let W_dual : ∀ m : ℕ, RobertsonWeb (𝓓^{⊤}_{K m}(E, ℝ) →L[ℝ] ℂ) :=
    fun m ↦ testDualTightRobertsonWeb (K m)
  have hW_dual_ord : ∀ m, (W_dual m).IsOrdered :=
    fun m ↦ (testDualTightRobertsonWeb_isOrdered_and_isTight (K m)).1
  have hW_dual_tight : ∀ m, (W_dual m).IsTight :=
    fun m ↦ (testDualTightRobertsonWeb_isOrdered_and_isTight (K m)).2
  let W_ml : ∀ p : ℕ, RobertsonWeb (BoundedContinuousFunction (V_seq (Nat.unpair p).1) ℂ) :=
    fun p ↦ banachTightRobertsonWeb (BoundedContinuousFunction (V_seq (Nat.unpair p).1) ℂ)
  have hW_ml_ord : ∀ p, (W_ml p).IsOrdered :=
    fun p ↦ (banachTightRobertsonWeb_isOrdered_and_isTight _).1
  have hW_ml_tight : ∀ p, (W_ml p).IsTight :=
    fun p ↦ (banachTightRobertsonWeb_isOrdered_and_isTight _).2
  let Φ₁ : WaveFrontDistribution Ω Γ →L[ℝ] (∀ m : ℕ, 𝓓^{⊤}_{K m}(E, ℝ) →L[ℝ] ℂ) :=
    ContinuousLinearMap.pi fun m ↦ evalDualCLM K hKΩ Γ m
  let Φ₂ : WaveFrontDistribution Ω Γ →L[ℝ]
      (∀ p : ℕ, BoundedContinuousFunction (V_seq (Nat.unpair p).1) ℂ) :=
    ContinuousLinearMap.pi fun p ↦ evalMlCLM χ_seq V_seq hχV_seq (Nat.unpair p).1 (Nat.unpair p).2
  let Φ := Φ₁.prod Φ₂
  let W_pi := robertsonWebProd (orderedPiNat W_dual hW_dual_ord) (orderedPiNat W_ml hW_ml_ord)
    (orderedPiNat_isOrdered hW_dual_ord) (orderedPiNat_isOrdered hW_ml_ord)
  have hW_pi_ord : W_pi.IsOrdered := fun k r s hrs _ ⟨hx₁, hx₂⟩ ↦
    ⟨orderedPiNat_isOrdered hW_dual_ord k r s hrs hx₁,
     orderedPiNat_isOrdered hW_ml_ord k r s hrs hx₂⟩
  have hW_pi_tight : W_pi.IsTight := robertsonWebProd_isTight
    (orderedPiNat_isTight hW_dual_ord hW_dual_tight)
    (orderedPiNat_isTight hW_ml_ord hW_ml_tight)
  let W₀ : RobertsonWeb (WaveFrontDistribution Ω Γ) :=
    robertsonWebComapLinear Φ.toLinearMap W_pi
  have hpow_shift : ∀ {q p : ℕ}, p ≤ q →
      (1 / 2 : ℝ) ^ (q - p + 1) ≤ (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q := by
    intro q p hpq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have h2p : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ (p + d) = (1 / 2 : ℝ) ^ d := by
      rw [pow_add, ← mul_assoc, one_div, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
    rw [Nat.add_sub_cancel_left, h2p]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  refine ⟨W₀, fun k r s hrs _ hx ↦ hW_pi_ord k r s hrs hx, fun s u hu ↦ ?_⟩
  have hu_dual : ∀ (q m : ℕ), m ≤ q →
      Φ₁ (u q) m ∈ (testDualTightRobertsonWeb (K m)).sets (q - m)
        (fun i : Fin (q - m + 1) ↦ s (m + i.1)) :=
    fun q m hqm ↦ (hu q).1 m hqm
  have hu_ml : ∀ (q pj : ℕ), pj ≤ q →
      Φ₂ (u q) pj ∈ (banachTightRobertsonWeb
        (BoundedContinuousFunction (V_seq (Nat.unpair pj).1) ℂ)).sets (q - pj)
          (fun i : Fin (q - pj + 1) ↦ s (pj + i.1)) :=
    fun q pj hqpj ↦ (hu q).2 pj hqpj
  have hdecay : ∀ idx : NormalSeminormIdx Ω Γ,
      ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q ≥ p,
        normalSeminormFamily Ω Γ idx (u q) ≤ C * (1 / 2 : ℝ) ^ q := by
    intro idx
    cases idx with
    | strong B hB =>
      obtain ⟨m, B', hB', hBB'⟩ := exists_loc_of_isVonNBounded K hKΩ hK_int hK_cov hB
      obtain ⟨rB, hrB, hrB_abs⟩ := (hB' (testDualBall_mem_nhds (K m) (s m))).exists_pos
      let C : ℝ := rB * ((s m : ℝ) + 1) * (2 : ℝ) ^ m
      have hC_nonneg : 0 ≤ C := by positivity
      refine ⟨m, C, hC_nonneg, fun q hq ↦ ?_⟩
      rw [normalSeminormFamily_strong, strongSeminorm_apply]
      rcases B.eq_empty_or_nonempty with rfl | hBne
      · simp only [image_empty, Real.sSup_empty]; positivity
      refine csSup_le (hBne.image _) (forall_mem_image.mpr fun φ hφB ↦ ?_)
      obtain ⟨f, hfB', rfl⟩ := hBB' hφB
      obtain ⟨g, hg_ball, hgf⟩ := hrB_abs rB (by rw [Real.norm_of_nonneg hrB.le]) hfB'
      have hfg : f = rB • g := hgf.symm
      have hgb : ‖(u q).val (ofSupportedInCLM ℝ (hKΩ m) g)‖ ≤
          ((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ (q - m + 1) :=
        mem_testDualTightRobertsonWeb_sets (hu_dual q m hq) ⟨0, by omega⟩ (by simpa using hg_ball)
      calc ‖(u q).val (ofSupportedInCLM ℝ (hKΩ m) f)‖
          = rB * ‖(u q).val (ofSupportedInCLM ℝ (hKΩ m) g)‖ := by
            rw [hfg, (ofSupportedInCLM ℝ (hKΩ m)).map_smul, map_smul, norm_smul,
              Real.norm_of_nonneg hrB.le]
        _ ≤ rB * (((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ (q - m + 1)) :=
            mul_le_mul_of_nonneg_left hgb hrB.le
        _ ≤ rB * (((s m : ℝ) + 1) * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_shift hq) (by positivity))
              hrB.le
        _ = C * (1 / 2 : ℝ) ^ q := by dsimp [C]; ring
    | microlocal N χ V hχV =>
      obtain ⟨I, m, hall⟩ :=
        exists_microlocal_bound_of_uniform_order K hKΩ hK_int hK_cov χ_seq V_seq hχV_seq hcov
          (N := N) hχV
      obtain ⟨M₀, M₁, hM₀, hM₁, hbound⟩ := hall (s m)
      let p : ℕ := max m (I.sup fun j ↦ Nat.pair j N)
      let C₀ : ℝ := ((s m : ℝ) + 1) * (2 : ℝ) ^ m
      let C₁ : ℝ := ∑ j ∈ I, (2 : ℝ) ^ (Nat.pair j N)
      let C : ℝ := M₀ * C₀ + M₁ * C₁
      have hC_nonneg : 0 ≤ C := add_nonneg (mul_nonneg hM₀ (by positivity))
        (mul_nonneg hM₁ (Finset.sum_nonneg fun _ _ ↦ by positivity))
      refine ⟨p, C, hC_nonneg, fun q hq ↦ ?_⟩
      have hqm : m ≤ q := (le_max_left _ _).trans hq
      have hord_q : ∀ f ∈ testDualBall (K m) (s m),
          ‖(u q).val (ofSupportedInCLM ℝ (hKΩ m) f)‖ ≤ C₀ * (1 / 2 : ℝ) ^ q := fun f hf ↦ by
        have hgb : ‖(u q).val (ofSupportedInCLM ℝ (hKΩ m) f)‖ ≤
            ((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ (q - m + 1) :=
          mem_testDualTightRobertsonWeb_sets (hu_dual q m hqm) ⟨0, by omega⟩ (by simpa using hf)
        calc ‖(u q).val (ofSupportedInCLM ℝ (hKΩ m) f)‖
            ≤ ((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ (q - m + 1) := hgb
          _ ≤ ((s m : ℝ) + 1) * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ q) :=
              mul_le_mul_of_nonneg_left (hpow_shift hqm) (by positivity)
          _ = C₀ * (1 / 2 : ℝ) ^ q := by dsimp [C₀]; ring
      have hml_q : ∀ j ∈ I, microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) (u q) ≤
          (2 : ℝ) ^ (Nat.pair j N) * (1 / 2 : ℝ) ^ q := fun j hjI ↦ by
        let pj : ℕ := Nat.pair j N
        have hqpj : pj ≤ q := ((Finset.le_sup (f := fun j ↦ Nat.pair j N) hjI).trans
          (le_max_right _ _)).trans hq
        have hhq : ‖Φ₂ (u q) pj‖ ≤ (1 / 2 : ℝ) ^ (q - pj + 1) :=
          mem_banachTightRobertsonWeb_sets (hu_ml q pj hqpj)
        rw [microlocalSeminorm_apply]
        rcases (V_seq j).eq_empty_or_nonempty with hVe | hVne
        · simp only [hVe, image_empty, Real.sSup_empty]; positivity
        refine csSup_le (hVne.image _) (forall_mem_image.mpr fun ξ hξV ↦ ?_)
        have hξV' : ξ ∈ V_seq (Nat.unpair pj).1 := by simpa [pj, Nat.unpair_pair] using hξV
        have hξ_le : ‖Φ₂ (u q) pj ⟨ξ, hξV'⟩‖ ≤ (1 / 2 : ℝ) ^ (q - pj + 1) :=
          (BoundedContinuousFunction.norm_coe_le_norm (Φ₂ (u q) pj) ⟨ξ, hξV'⟩).trans hhq
        have hξ_norm : ‖Φ₂ (u q) pj ⟨ξ, hξV'⟩‖ =
            (1 + ‖ξ‖) ^ N * ‖(u q).val.localFourier (χ_seq j) ξ‖ := by
          dsimp only [Φ₂, ContinuousLinearMap.pi_apply, evalMlCLM,
            ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
          rw [Nat.unpair_pair, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [hξ_norm] at hξ_le
        exact hξ_le.trans (hpow_shift hqpj)
      rw [normalSeminormFamily_microlocal]
      calc microlocalSeminorm Ω Γ N χ V hχV (u q)
          ≤ M₀ * (C₀ * (1 / 2 : ℝ) ^ q) +
              M₁ * ∑ j ∈ I, microlocalSeminorm Ω Γ N (χ_seq j) (V_seq j) (hχV_seq j) (u q) :=
            hbound (u q) (by positivity) hord_q
        _ ≤ M₀ * (C₀ * (1 / 2 : ℝ) ^ q) +
              M₁ * ∑ j ∈ I, (2 : ℝ) ^ (Nat.pair j N) * (1 / 2 : ℝ) ^ q := by
            gcongr; exact hml_q _ ‹_›
        _ = C * (1 / 2 : ℝ) ^ q := by
            dsimp [C, C₁]; rw [← Finset.sum_mul]; ring
  have hws : WithSeminorms (normalSeminormFamily Ω Γ) := WaveFrontDistribution.withSeminorms
  have hsumm_u : Summable u :=
    hws.summable_of_summable_seminorm fun idx ↦ by
      obtain ⟨p, C, _, hdec⟩ := hdecay idx
      rw [← summable_nat_add_iff p]
      refine Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _)
        (fun r ↦ (hdec (r + p) (by omega)).trans (by
          dsimp only [Function.comp_apply]
          rw [add_comm r p, pow_add, one_div, inv_pow, inv_pow]))
        ((summable_geometric_two.comp_injective (add_left_injective p)).mul_left C)
  obtain ⟨y, hy_sum, hy_mem⟩ := hW_pi_tight s (fun k ↦ Φ (u k)) (fun k ↦ hu k)
  refine ⟨fun m ↦ ∑' r : ℕ, u (m + r),
    fun m ↦ (hsumm_u.comp_injective (add_right_injective m)).hasSum, fun k ↦ ?_⟩
  have hΦv : HasSum (fun r ↦ Φ (u ((k + 2) + r))) (Φ (∑' r : ℕ, u ((k + 2) + r))) :=
    ((hsumm_u.comp_injective (add_right_injective (k + 2))).hasSum).map
      Φ.toAddMonoidHom Φ.continuous
  have heq : Φ (∑' r : ℕ, u ((k + 2) + r)) = y (k + 2) :=
    tendsto_nhds_unique hΦv.tendsto_sum_nat (hy_sum (k + 2)).tendsto_sum_nat
  change Φ (∑' r : ℕ, u ((k + 2) + r)) ∈ W_pi.strand s k
  rw [heq]
  exact hy_mem k

end TightWeb

section MackeyAndSequentialWeb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma banach_steinhaus_normed {G : Type*} [AddCommGroup G] [Module ℝ G]
    [UniformSpace G] [IsUniformAddGroup G] [ContinuousSMul ℝ G] [BarrelledSpace ℝ G]
    (T : ℕ → G →L[ℝ] ℂ) (hpt : ∀ x : G, BddAbove (range fun n ↦ ‖T n x‖)) :
    UniformEquicontinuous ((↑) ∘ T) :=
  (norm_withSeminorms ℝ ℂ).banach_steinhaus (𝓕 := T) fun _ x ↦ by
    simpa [coe_normSeminorm] using hpt x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma finiteDimensional_continuousMultilinearMap (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] :
    ∀ n : ℕ, FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ G) ℝ)
  | 0 => (continuousMultilinearCurryFin0 ℝ G ℝ).symm.toLinearEquiv.finiteDimensional
  | n + 1 => by
      have := finiteDimensional_continuousMultilinearMap G n
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) ↦ G) ℝ).symm.toLinearEquiv.finiteDimensional

private lemma tendsto_evalDualCLM_apply {Ω : Opens E} {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) {Γ : Set (E × E)}
    {u : ℕ → WaveFrontDistribution Ω Γ} (hu : Tendsto u atTop (𝓝 0))
    (f : 𝓓^{⊤}_{K}(E, ℝ)) :
    Tendsto (fun n ↦ evalDualCLM (fun _ ↦ K) (fun _ ↦ hKΩ) Γ 0 (u n) f) atTop (𝓝 0) := by
  have h0 : evalDualCLM (fun _ ↦ K) (fun _ ↦ hKΩ) Γ 0
      (0 : WaveFrontDistribution Ω Γ) = 0 := map_zero _
  have hT : Tendsto (fun n ↦ evalDualCLM (fun _ ↦ K) (fun _ ↦ hKΩ) Γ 0 (u n)) atTop (𝓝 0) := by
    rw [← h0]
    exact ((evalDualCLM (fun _ ↦ K) (fun _ ↦ hKΩ) Γ 0).continuous.tendsto 0).comp hu
  rw [(ContinuousLinearMap.hasBasis_nhds_zero).tendsto_right_iff] at hT
  rw [_root_.tendsto_nhds]
  intro U hU h0U
  exact (hT ({f}, U) ⟨Bornology.isVonNBounded_singleton f, hU.mem_nhds h0U⟩).mono
    fun n hn ↦ hn f (Set.mem_singleton f)

omit [FiniteDimensional ℝ E] in
private def testJetMap {K : Compacts E} (r : ℕ) (j : Fin (r + 1)) (f : 𝓓^{⊤}_{K}(E, ℝ)) :
    BoundedContinuousFunction (K : Set E)
      (ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦ E) ℝ) where
  toFun x := iteratedFDeriv ℝ j.1 f x.1
  continuous_toFun :=
    (f.contDiff.continuous_iteratedFDeriv (hm := by simp)).comp continuous_subtype_val
  map_bounded' := ⟨2 * ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K j.1 f, fun x₁ x₂ ↦ by
    have h1 := ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
      (K := K) (i := j.1) (f := f) (x := x₁.1)
    have h2 := ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
      (K := K) (i := j.1) (f := f) (x := x₂.1)
    calc dist (iteratedFDeriv ℝ j.1 f x₁.1) (iteratedFDeriv ℝ j.1 f x₂.1)
        ≤ ‖iteratedFDeriv ℝ j.1 f x₁.1‖ + ‖iteratedFDeriv ℝ j.1 f x₂.1‖ :=
          dist_le_norm_add_norm _ _
      _ ≤ _ + _ := add_le_add h1 h2
      _ = 2 * ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K j.1 f := by ring⟩

omit [FiniteDimensional ℝ E] in
private lemma testJetMap_apply {K : Compacts E} (r : ℕ) (j : Fin (r + 1))
    (f : 𝓓^{⊤}_{K}(E, ℝ)) (x : (K : Set E)) :
    testJetMap r j f x = iteratedFDeriv ℝ j.1 f x.1 := rfl

private lemma tendsto_testDualBall_zero_of_tendsto_zero {Ω : Opens E} {Γ : Set (E × E)}
    {K : Compacts E} (hKΩ : (K : Set E) ⊆ Ω)
    {u : ℕ → WaveFrontDistribution Ω Γ} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ (r : ℕ) (C : ℝ), 0 < C ∧
      (∀ (n : ℕ) (f : 𝓓^{⊤}_{K}(E, ℝ)),
        ‖(u n).val (ofSupportedInCLM ℝ hKΩ f)‖ ≤
          C * ContDiffMapSupportedIn.supSeminorm ℝ E ℝ ⊤ K r f) ∧
      Tendsto (fun n ↦ sSup ((fun f : 𝓓^{⊤}_{K}(E, ℝ) ↦
        ‖(u n).val (ofSupportedInCLM ℝ hKΩ f)‖) '' testDualBall K (r + 1))) atTop (𝓝 0) := by
  classical
  have : FirstCountableTopology 𝓓^{⊤}_{K}(E, ℝ) :=
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K).firstCountableTopology
  have hsb : StrictlyBarrelledSpace 𝓓^{⊤}_{K}(E, ℝ) := StrictlyBarrelledSpace.of_baireSpace
  have hbar : BarrelledSpace ℝ 𝓓^{⊤}_{K}(E, ℝ) := BarrelledSpace.of_strictlyBarrelledSpace
  let T : ℕ → 𝓓^{⊤}_{K}(E, ℝ) →L[ℝ] ℂ :=
    fun n ↦ evalDualCLM (fun _ ↦ K) (fun _ ↦ hKΩ) Γ 0 (u n)
  have hpt : ∀ f : 𝓓^{⊤}_{K}(E, ℝ), BddAbove (range fun n ↦ ‖T n f‖) := fun f ↦
    (tendsto_evalDualCLM_apply hKΩ hu f).norm.bddAbove_range
  have hU_ev := (@banach_steinhaus_normed 𝓓^{⊤}_{K}(E, ℝ) _ _ _ _ _ hbar T hpt)
    {p : ℂ × ℂ | dist p.1 p.2 < 1} (Metric.uniformity_basis_dist.mem_of_mem zero_lt_one)
  let U : Set 𝓓^{⊤}_{K}(E, ℝ) := {f | ∀ n : ℕ, dist (T n 0) (T n f) < 1}
  have hU_nhds : U ∈ 𝓝 (0 : 𝓓^{⊤}_{K}(E, ℝ)) := mem_nhds_left 0 hU_ev
  have hU_dist : ∀ {a : 𝓓^{⊤}_{K}(E, ℝ) × 𝓓^{⊤}_{K}(E, ℝ)},
      a ∈ {(0, f) | f ∈ U} → ∀ n : ℕ, dist (T n a.1) (T n a.2) < 1 := by
    rintro _ ⟨f, hf, rfl⟩ n; exact hf n
  have hwsK : WithSeminorms (topology := UniformSpace.toTopologicalSpace)
      (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) :=
    ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K
  obtain ⟨I, δ, hδ, hI⟩ := (hwsK.mem_nhds_iff 0 U).mp hU_nhds
  let r : ℕ := I.sup id
  let C : ℝ := 2 / δ
  have hC_pos : 0 < C := by positivity
  have hTn_le : ∀ (n : ℕ) (f : 𝓓^{⊤}_{K}(E, ℝ)),
      ‖T n f‖ ≤ C * ContDiffMapSupportedIn.supSeminorm ℝ E ℝ ⊤ K r f := by
    intro n f
    set M : ℝ := ContDiffMapSupportedIn.supSeminorm ℝ E ℝ ⊤ K r f
    have hM_nonneg : 0 ≤ M := apply_nonneg _ _
    have hsub_ball (t : ℝ) (ht : |t| * M < δ) : t • f ∈ U := by
      refine hI ?_
      rw [Seminorm.mem_ball_zero]
      refine Seminorm.finset_sup_apply_lt hδ fun i hi ↦ ?_
      have hir : i ≤ r := Finset.le_sup (f := id) hi
      calc ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K i (t • f)
          ≤ ContDiffMapSupportedIn.supSeminorm ℝ E ℝ ⊤ K r (t • f) :=
            Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr hir)
        _ = |t| * M := by rw [map_smul_eq_mul, Real.norm_eq_abs]
        _ < δ := ht
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
    · rw [← hM0, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      let t : ℝ := (k : ℝ) + 1
      have ht_pos : 0 < t := by positivity
      have htU : t • f ∈ U := hsub_ball t (by rw [← hM0, mul_zero]; exact hδ)
      have hlt1 : ‖T n (t • f)‖ < 1 := by
        simpa [dist_zero_right] using hU_dist (a := (0, t • f)) (by simpa using htU) n
      rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlt1
      have hdiv : ‖T n f‖ ≤ 1 / t := (le_div_iff₀' ht_pos).mpr hlt1.le
      linarith
    · let t : ℝ := δ / (2 * M)
      have ht_pos : 0 < t := by positivity
      have htU : t • f ∈ U := hsub_ball t (by
        rw [abs_of_pos ht_pos]
        calc (δ / (2 * M)) * M = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ)
      have hlt1 : ‖T n (t • f)‖ < 1 := by
        simpa [dist_zero_right] using hU_dist (a := (0, t • f)) (by simpa using htU) n
      rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlt1
      calc ‖T n f‖ = (2 * M / δ) * (t * ‖T n f‖) := by dsimp [t]; field_simp
        _ ≤ (2 * M / δ) * 1 := mul_le_mul_of_nonneg_left hlt1.le (by positivity)
        _ = (2 / δ) * M := by ring
  let X := (K : Set E)
  have : CompactSpace X := isCompact_iff_compactSpace.mp K.isCompact
  let F_j (j : Fin (r + 1)) := ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦ E) ℝ
  let A (j : Fin (r + 1)) : Set (BoundedContinuousFunction X (F_j j)) :=
    (testJetMap r j) '' testDualBall K (r + 1)
  have hA_comp (j : Fin (r + 1)) : IsCompact (closure (A j)) := by
    have : FiniteDimensional ℝ (F_j j) := finiteDimensional_continuousMultilinearMap E j.1
    have : ProperSpace (F_j j) := FiniteDimensional.proper ℝ (F_j j)
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : F_j j) 1)
      (isCompact_closedBall 0 1) (A j) ?_ ?_
    · rintro _ x ⟨f, hf, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, testJetMap_apply]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
        (K := K) (i := j.1) (f := f) (x := x.1)).trans
        ((mem_testDualBall_iff.mp hf j.1 (by omega)).trans
          (pow_le_one₀ (by positivity) (by norm_num)))
    · refine (Metric.uniformEquicontinuous_iff.mpr
        fun ε hε ↦ ⟨ε, hε, fun x y hxy ⟨_, f, hf, rfl⟩ ↦ ?_⟩).equicontinuous
      have hlip : LipschitzWith 1 (iteratedFDeriv ℝ j.1 f) := by
        refine lipschitzWith_of_nnNorm_fderiv_le
          (f.contDiff.differentiable_iteratedFDeriv
            (hm := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j.1)))
          fun y ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_fderiv_iteratedFDeriv]
        by_cases hyK : y ∈ (K : Set E)
        · exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
            (K := K) (i := j.1 + 1) (f := f) (x := y)).trans
            ((mem_testDualBall_iff.mp hf (j.1 + 1) (by omega)).trans
              (pow_le_one₀ (by positivity) (by norm_num)))
        · rw [f.iteratedFDeriv_zero_on_compl hyK]
          simp
      rw [testJetMap_apply, testJetMap_apply]
      refine (hlip.dist_le_mul x.1 y.1).trans_lt ?_
      rw [NNReal.coe_one, one_mul, ← Subtype.dist_eq]
      exact hxy
  let Ψ (f : 𝓓^{⊤}_{K}(E, ℝ)) : ∀ j : Fin (r + 1), BoundedContinuousFunction X (F_j j) :=
    fun j ↦ testJetMap r j f
  have hΨ_sub : Ψ '' testDualBall K (r + 1) ⊆
      {x : ∀ j : Fin (r + 1), BoundedContinuousFunction X (F_j j) |
        ∀ j : Fin (r + 1), x j ∈ closure (A j)} := by
    rintro _ ⟨f, hf, rfl⟩ j
    exact subset_closure (mem_image_of_mem (testJetMap r j) hf)
  have hΨ_tot : TotallyBounded (Ψ '' testDualBall K (r + 1)) :=
    ((isCompact_pi_infinite hA_comp).totallyBounded).subset hΨ_sub
  refine ⟨r, C, hC_pos, hTn_le, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ₀ : ℝ := ε / (8 * C)
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨T₀, hT₀_fin, hT₀⟩ := Metric.totallyBounded_iff.mp hΨ_tot δ₀ hδ₀_pos
  let T₀_fin : Finset (∀ j : Fin (r + 1), BoundedContinuousFunction X (F_j j)) :=
    hT₀_fin.toFinset
  let S : Finset 𝓓^{⊤}_{K}(E, ℝ) :=
    T₀_fin.biUnion fun y ↦
      if h : ∃ f ∈ testDualBall K (r + 1), Ψ f ∈ Metric.ball y δ₀ then
        {Classical.choose h}
      else ∅
  have hS_lim : ∀ g ∈ S, Tendsto (fun n ↦ ‖T n g‖) atTop (𝓝 0) := fun g _ ↦ by
    simpa [T] using (tendsto_evalDualCLM_apply hKΩ hu g).norm
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_all_finset S).mpr fun g hg ↦ (hS_lim g hg).eventually_lt_const (half_pos hε))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ sSup ((fun f : 𝓓^{⊤}_{K}(E, ℝ) ↦
      ‖(u n).val (ofSupportedInCLM ℝ hKΩ f)‖) '' testDualBall K (r + 1)) := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨f, _, rfl⟩
    exact norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have h0_mem : (0 : 𝓓^{⊤}_{K}(E, ℝ)) ∈ testDualBall K (r + 1) :=
    mem_testDualBall_iff.mpr fun _ _ ↦ by simp
  have h0_supp : ofSupportedIn hKΩ (0 : 𝓓^{⊤}_{K}(E, ℝ)) = 0 := by
    ext x; simp [ofSupportedIn]
  have h0_val : (u n).val (ofSupportedIn hKΩ 0) = 0 := by rw [h0_supp, map_zero]
  have hle_eps : sSup ((fun f : 𝓓^{⊤}_{K}(E, ℝ) ↦
      ‖(u n).val (ofSupportedInCLM ℝ hKΩ f)‖) '' testDualBall K (r + 1)) ≤ 3 * ε / 4 := by
    refine csSup_le ⟨0, ⟨0, h0_mem, by simp [h0_val]⟩⟩ (forall_mem_image.mpr fun f hf ↦ ?_)
    obtain ⟨y, hyT₀, hfy⟩ := mem_iUnion₂.mp (hT₀ (mem_image_of_mem Ψ hf))
    have hex_y : ∃ f' ∈ testDualBall K (r + 1), Ψ f' ∈ Metric.ball y δ₀ := ⟨f, hf, hfy⟩
    let g : 𝓓^{⊤}_{K}(E, ℝ) := Classical.choose hex_y
    have hg_spec := Classical.choose_spec hex_y
    have hgS : g ∈ S := by
      refine Finset.mem_biUnion.mpr ⟨y, hT₀_fin.mem_toFinset.mpr hyT₀, ?_⟩
      simp only [hex_y, ↓reduceDIte, Finset.mem_singleton]
      rfl
    have hfg_dist : dist (Ψ f) (Ψ g) < 2 * δ₀ :=
      calc dist (Ψ f) (Ψ g) ≤ dist (Ψ f) y + dist y (Ψ g) := dist_triangle _ _ _
        _ = dist (Ψ f) y + dist (Ψ g) y := by rw [dist_comm y (Ψ g)]
        _ < δ₀ + δ₀ := add_lt_add (Metric.mem_ball.mp hfy) (Metric.mem_ball.mp hg_spec.2)
        _ = 2 * δ₀ := by ring
    have hsup_fg : ContDiffMapSupportedIn.supSeminorm ℝ E ℝ ⊤ K r (f - g) ≤ 2 * δ₀ := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun i hi ↦ ?_
      rw [Finset.mem_Iic] at hi
      refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (by positivity : 0 ≤ 2 * δ₀) i
        (f - g)).mpr fun x hxK ↦ ?_
      let j : Fin (r + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      have hj_le : dist (Ψ f j) (Ψ g j) ≤ 2 * δ₀ :=
        (dist_le_pi_dist (Ψ f) (Ψ g) j).trans hfg_dist.le
      have hx_le : dist (Ψ f j ⟨x, hxK⟩) (Ψ g j ⟨x, hxK⟩) ≤ 2 * δ₀ :=
        (BoundedContinuousFunction.dist_coe_le_dist (f := Ψ f j) (g := Ψ g j) ⟨x, hxK⟩).trans
          hj_le
      have hx_norm : ‖iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i g x‖ ≤ 2 * δ₀ := by
        change dist (testJetMap r j f ⟨x, hxK⟩) (testJetMap r j g ⟨x, hxK⟩) ≤ 2 * δ₀ at hx_le
        rwa [testJetMap_apply, testJetMap_apply, dist_eq_norm] at hx_le
      have hsub_eq : iteratedFDeriv ℝ i (f - g) x =
          iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i g x :=
        iteratedFDeriv_sub_apply (f.contDiff.contDiffAt.of_le (by simp))
          (g.contDiff.contDiffAt.of_le (by simp))
      rwa [hsub_eq]
    calc ‖(u n).val (ofSupportedInCLM ℝ hKΩ f)‖
        = ‖T n f‖ := rfl
      _ = ‖T n (f - g) + T n g‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖T n (f - g)‖ + ‖T n g‖ := norm_add_le _ _
      _ ≤ C * ContDiffMapSupportedIn.supSeminorm ℝ E ℝ ⊤ K r (f - g) + ‖T n g‖ :=
          add_le_add (hTn_le n (f - g)) le_rfl
      _ ≤ C * (2 * δ₀) + ε / 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hsup_fg hC_pos.le) (hN₀ n hn g hgS).le
      _ = 3 * ε / 4 := by dsimp [δ₀]; field_simp; ring
  exact hle_eps.trans_lt (by linarith)

/-- **Mackey convergence condition on `WaveFrontDistribution Ω Γ` (`[dab, Lemma 21, p. 1363]`)**:
when `Γ` is closed and conic in `Ω × (E \ {0})`, every `τ_N`-null sequence in
`WaveFrontDistribution Ω Γ` Mackey-converges to `0`. -/
theorem WaveFrontDistribution.hasMackeyConvergenceCondition {Ω : Opens E} {Γ : Set (E × E)}
    (hΓ : IsClosedConicWaveFront Ω Γ) :
    HasMackeyConvergenceCondition (WaveFrontDistribution Ω Γ) := by
  classical
  refine ⟨fun u hu ↦ ?_⟩
  obtain ⟨K, hKΩ, hK_int, hK_cov⟩ := exists_compactExhaustion_testFunction Ω
  obtain ⟨χ_seq, V_seq, hχV_seq, hcov⟩ := exists_countable_disjointWaveFrontTriples hΓ
  have hr_ex : ∀ m : ℕ, ∃ (r : ℕ) (C : ℝ), 0 < C ∧
      (∀ (n : ℕ) (f : 𝓓^{⊤}_{K m}(E, ℝ)),
        ‖(u n).val (ofSupportedInCLM ℝ (hKΩ m) f)‖ ≤
          C * ContDiffMapSupportedIn.supSeminorm ℝ E ℝ ⊤ (K m) r f) ∧
      Tendsto (fun n ↦ sSup ((fun f : 𝓓^{⊤}_{K m}(E, ℝ) ↦
        ‖(u n).val (ofSupportedInCLM ℝ (hKΩ m) f)‖) '' testDualBall (K m) (r + 1))) atTop (𝓝 0) :=
    fun m ↦ tendsto_testDualBall_zero_of_tendsto_zero (hKΩ m) hu
  choose r_seq C_seq hC_seq_pos hC_seq_bound hr_seq using hr_ex
  have hws : WithSeminorms (normalSeminormFamily Ω Γ) := WaveFrontDistribution.withSeminorms
  let a_seq : ℕ → ℕ → ℝ := fun p n ↦
    if hp : Even p then
      sSup ((fun f : 𝓓^{⊤}_{K (p / 2)}(E, ℝ) ↦
        ‖(u n).val (ofSupportedInCLM ℝ (hKΩ (p / 2)) f)‖) ''
        testDualBall (K (p / 2)) (r_seq (p / 2) + 1))
    else
      let q := Nat.unpair ((p - 1) / 2)
      microlocalSeminorm Ω Γ q.2 (χ_seq q.1) (V_seq q.1) (hχV_seq q.1) (u n)
  have ha_tendsto : ∀ p : ℕ, Tendsto (a_seq p) atTop (𝓝 0) := fun p ↦ by
    by_cases hp : Even p
    · simpa [a_seq, hp] using hr_seq (p / 2)
    · let q := Nat.unpair ((p - 1) / 2)
      let idx : NormalSeminormIdx Ω Γ := .microlocal q.2 (χ_seq q.1) (V_seq q.1) (hχV_seq q.1)
      have hcont := hws.continuous_seminorm idx
      have h0 : normalSeminormFamily Ω Γ idx 0 = 0 := map_zero _
      have hcomp : Tendsto (fun n ↦ normalSeminormFamily Ω Γ idx (u n)) atTop (𝓝 0) := by
        simpa [h0, Function.comp_def] using (hcont.tendsto 0).comp hu
      simpa [a_seq, hp, q, idx, normalSeminormFamily_microlocal] using hcomp
  have hN_ex : ∀ k : ℕ, ∃ N : ℕ, ∀ p ≤ k, ∀ n ≥ N,
      a_seq p n ≤ (1 / ((k : ℝ) + 1)) ^ 2 := fun k ↦ by
    have hev : ∀ᶠ n in atTop, ∀ p ∈ Finset.Iic k, a_seq p n < (1 / ((k : ℝ) + 1)) ^ 2 :=
      (eventually_all_finset (Finset.Iic k)).mpr fun p _ ↦
        (ha_tendsto p).eventually_lt_const (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, fun p hp n hn ↦ (hN n hn p (Finset.mem_Iic.mpr hp)).le⟩
  choose N hN using hN_ex
  let M : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun k ↦ by
    change M k < max (M k + 1) (N (k + 1)); omega
  have hM_ge : ∀ k, N k ≤ M k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let kOf : ℕ → ℕ := fun n ↦
    @dite ℕ (M 0 ≤ n) (Classical.propDecidable _)
      (fun _ ↦ Nat.find (⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM_strict.id_le (n + 1))⟩ :
        ∃ k, n < M (k + 1)))
      (fun _ ↦ 0)
  have hkOf_le : ∀ {n : ℕ}, M 0 ≤ n → M (kOf n) ≤ n := fun {n} hn0 ↦ by
    simp only [kOf, dite_eq_left hn0]
    cases h : Nat.find (⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM_strict.id_le (n + 1))⟩ :
        ∃ k, n < M (k + 1)) with
    | zero => exact hn0
    | succ j =>
      by_contra! hlt
      exact Nat.find_min _ (show j < Nat.find _ by omega) hlt
  have hle_kOf : ∀ {K₀ n : ℕ}, M K₀ ≤ n → K₀ ≤ kOf n := fun {K₀ n} hK₀ ↦ by
    have hn0 : M 0 ≤ n := (hM_strict.monotone (Nat.zero_le K₀)).trans hK₀
    simp only [kOf, dite_eq_left hn0]
    have hspec := Nat.find_spec
      (⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM_strict.id_le (n + 1))⟩ : ∃ k, n < M (k + 1))
    exact Nat.lt_succ_iff.mp (hM_strict.lt_iff_lt.mp (hK₀.trans_lt hspec))
  let lam : ℕ → ℝ := fun n ↦ 1 / ((kOf n : ℝ) + 1)
  have hlam_tendsto : Tendsto lam atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
    refine ⟨M K₀, fun n hn ↦ ?_⟩
    have hlam_pos : 0 < lam n := by simp only [lam]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hle_kOf hn) 1)) hK₀
  let b : ℕ → WaveFrontDistribution Ω Γ := fun n ↦ (lam n)⁻¹ • u n
  have ha_b_le : ∀ (p n : ℕ), M p ≤ n → a_seq p n ≤ (lam n) ^ 2 := fun p n hpn ↦ by
    have hk_ge : p ≤ kOf n := hle_kOf hpn
    have hn0 : M 0 ≤ n := (hM_strict.monotone (Nat.zero_le p)).trans hpn
    have hn_ge : N (kOf n) ≤ n := (hM_ge _).trans (hkOf_le hn0)
    exact hN (kOf n) p hk_ge n hn_ge
  have hb_even : ∀ (m n : ℕ), M (2 * m) ≤ n →
      ∀ f ∈ testDualBall (K m) (r_seq m + 1),
        ‖(b n).val (ofSupportedInCLM ℝ (hKΩ m) f)‖ ≤ lam n := by
    intro m n hmn f hf
    have hev : Even (2 * m) := ⟨m, by ring⟩
    have ha_le : sSup ((fun g : 𝓓^{⊤}_{K m}(E, ℝ) ↦
        ‖(u n).val (ofSupportedInCLM ℝ (hKΩ m) g)‖) ''
        testDualBall (K m) (r_seq m + 1)) ≤ (lam n) ^ 2 := by
      have hm2 : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by decide : 0 < 2)
      have h0 := ha_b_le (2 * m) n hmn
      simp only [a_seq, hev, ↓reduceDIte] at h0
      rw [hm2] at h0
      exact h0
    have hbdd : BddAbove ((fun g : 𝓓^{⊤}_{K m}(E, ℝ) ↦
        ‖(u n).val (ofSupportedInCLM ℝ (hKΩ m) g)‖) '' testDualBall (K m) (r_seq m + 1)) := by
      refine ⟨C_seq m * (1 / 2 : ℝ) ^ (r_seq m + 2), ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      have hsup_le : ContDiffMapSupportedIn.supSeminorm ℝ E ℝ ⊤ (K m) (r_seq m) g ≤
          (1 / 2 : ℝ) ^ (r_seq m + 2) :=
        Seminorm.finset_sup_apply_le (by positivity) fun i hi ↦
          mem_testDualBall_iff.mp hg i ((Finset.mem_Iic.mp hi).trans (Nat.le_succ _))
      exact (hC_seq_bound m n g).trans
        (mul_le_mul_of_nonneg_left hsup_le (hC_seq_pos m).le)
    have hu_le : ‖(u n).val (ofSupportedInCLM ℝ (hKΩ m) f)‖ ≤ (lam n) ^ 2 :=
      (le_csSup hbdd (mem_image_of_mem _ hf)).trans ha_le
    have hlam_pos : 0 < lam n := by simp only [lam]; positivity
    change ‖((lam n)⁻¹ • (u n).val) (ofSupportedInCLM ℝ (hKΩ m) f)‖ ≤ lam n
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
    calc (lam n)⁻¹ * ‖(u n).val (ofSupportedInCLM ℝ (hKΩ m) f)‖
        ≤ (lam n)⁻¹ * (lam n) ^ 2 := mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hlam_pos.le)
      _ = lam n := by field_simp
  have hb_odd : ∀ (j N₀ n : ℕ), M (2 * Nat.pair j N₀ + 1) ≤ n →
      microlocalSeminorm Ω Γ N₀ (χ_seq j) (V_seq j) (hχV_seq j) (b n) ≤ lam n := by
    intro j N₀ n hmn
    let p : ℕ := 2 * Nat.pair j N₀ + 1
    have hodd : ¬ Even p := by simp [p]
    have ha_le : a_seq p n ≤ (lam n) ^ 2 := ha_b_le p n hmn
    have hp1 : (p - 1) / 2 = Nat.pair j N₀ := by simp [p]
    simp only [a_seq, hodd, ↓reduceDIte, hp1, Nat.unpair_pair] at ha_le
    have hlam_pos : 0 < lam n := by simp only [lam]; positivity
    have hsmul : microlocalSeminorm Ω Γ N₀ (χ_seq j) (V_seq j) (hχV_seq j) (b n) =
        (lam n)⁻¹ * microlocalSeminorm Ω Γ N₀ (χ_seq j) (V_seq j) (hχV_seq j) (u n) := by
      have h1 := map_smul_eq_mul (normalSeminormFamily Ω Γ
        (.microlocal N₀ (χ_seq j) (V_seq j) (hχV_seq j))) ((lam n)⁻¹ : ℂ) (u n)
      have hbeq : ((lam n)⁻¹ : ℂ) • u n = b n := by
        ext φ; simp [b, WaveFrontDistribution.real_smul_val]
      rw [hbeq, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le] at h1
      exact h1
    rw [hsmul]
    calc (lam n)⁻¹ * microlocalSeminorm Ω Γ N₀ (χ_seq j) (V_seq j) (hχV_seq j) (u n)
        ≤ (lam n)⁻¹ * (lam n) ^ 2 := mul_le_mul_of_nonneg_left ha_le (inv_nonneg.mpr hlam_pos.le)
      _ = lam n := by field_simp
  have hb_bdd_complex : Bornology.IsVonNBounded ℂ
      (insert (0 : WaveFrontDistribution Ω Γ) (Set.range b)) := by
    refine Bornology.IsVonNBounded.insert (s := Set.range b) (x := 0) ?_
    rw [hws.isVonNBounded_iff_seminorm_bounded]
    intro idx
    cases idx with
    | strong B hB =>
      obtain ⟨m, B', hB', hBB'⟩ := exists_loc_of_isVonNBounded K hKΩ hK_int hK_cov hB
      obtain ⟨rB, hrB, hrB_abs⟩ := (hB' (testDualBall_mem_nhds (K m) (r_seq m + 1))).exists_pos
      let fin_set : Set ℝ :=
        (fun n ↦ normalSeminormFamily Ω Γ (.strong B hB) (b n)) ''
          (Finset.range (M (2 * m)) : Set ℕ)
      have hfin_bdd : BddAbove fin_set :=
        ((Finset.finite_toSet (Finset.range (M (2 * m)))).image _).bddAbove
      obtain ⟨C₀, hC₀⟩ := hfin_bdd.exists_ge 0
      refine ⟨max C₀ (rB * 1) + 1, by positivity, fun z hz ↦ lt_of_le_of_lt ?_ (lt_add_one _)⟩
      rcases hz with ⟨n, rfl⟩
      rcases lt_or_ge n (M (2 * m)) with hn | hn
      · exact (hC₀.2 _ (mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_range.mpr hn)))).trans
          (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        rw [normalSeminormFamily_strong, strongSeminorm_apply]
        rcases B.eq_empty_or_nonempty with rfl | hBne
        · simp only [image_empty, Real.sSup_empty]; positivity
        refine csSup_le (hBne.image _) (forall_mem_image.mpr fun φ hφB ↦ ?_)
        obtain ⟨f, hfB', rfl⟩ := hBB' hφB
        obtain ⟨g, hg_ball, hgf⟩ := hrB_abs rB (by rw [Real.norm_of_nonneg hrB.le]) hfB'
        have hfg : f = rB • g := hgf.symm
        have hgb : ‖(b n).val (ofSupportedInCLM ℝ (hKΩ m) g)‖ ≤ lam n :=
          hb_even m n hn g hg_ball
        have hlam_le1 : lam n ≤ 1 :=
          (one_div_le_one_div_of_le zero_lt_one
            (by exact_mod_cast Nat.le_add_left 1 (kOf n) : (1 : ℝ) ≤ (kOf n : ℝ) + 1)).trans_eq
            (div_one 1)
        calc ‖(b n).val (ofSupportedInCLM ℝ (hKΩ m) f)‖
            = rB * ‖(b n).val (ofSupportedInCLM ℝ (hKΩ m) g)‖ := by
              rw [hfg, (ofSupportedInCLM ℝ (hKΩ m)).map_smul, map_smul, norm_smul,
                Real.norm_of_nonneg hrB.le]
          _ ≤ rB * lam n := mul_le_mul_of_nonneg_left hgb hrB.le
          _ ≤ rB * 1 := mul_le_mul_of_nonneg_left hlam_le1 hrB.le
    | microlocal N₀ χ V hχV =>
      obtain ⟨I, m, hall⟩ :=
        exists_microlocal_bound_of_uniform_order K hKΩ hK_int hK_cov χ_seq V_seq hχV_seq hcov
          (N := N₀) hχV
      obtain ⟨M₀, M₁, hM₀, hM₁, hbound⟩ := hall (r_seq m + 1)
      let N_cut : ℕ := max (M (2 * m)) (I.sup fun j ↦ M (2 * Nat.pair j N₀ + 1))
      let fin_set : Set ℝ :=
        (fun n ↦ normalSeminormFamily Ω Γ (.microlocal N₀ χ V hχV) (b n)) ''
          (Finset.range N_cut : Set ℕ)
      have hfin_bdd : BddAbove fin_set :=
        ((Finset.finite_toSet (Finset.range N_cut)).image _).bddAbove
      obtain ⟨C₀, hC₀⟩ := hfin_bdd.exists_ge 0
      let C_tail : ℝ := M₀ * 1 + M₁ * (I.card : ℝ)
      refine ⟨max C₀ C_tail + 1, by positivity, fun z hz ↦ lt_of_le_of_lt ?_ (lt_add_one _)⟩
      rcases hz with ⟨n, rfl⟩
      rcases lt_or_ge n N_cut with hn | hn
      · exact (hC₀.2 _ (mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_range.mpr hn)))).trans
          (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        rw [normalSeminormFamily_microlocal]
        have hlam_le1 : lam n ≤ 1 :=
          (one_div_le_one_div_of_le zero_lt_one
            (by exact_mod_cast Nat.le_add_left 1 (kOf n) : (1 : ℝ) ≤ (kOf n : ℝ) + 1)).trans_eq
            (div_one 1)
        have hord_n : ∀ f ∈ testDualBall (K m) (r_seq m + 1),
            ‖(b n).val (ofSupportedInCLM ℝ (hKΩ m) f)‖ ≤ 1 := fun f hf ↦
          (hb_even m n ((le_max_left _ _).trans hn) f hf).trans hlam_le1
        have hml_n : ∀ j ∈ I,
            microlocalSeminorm Ω Γ N₀ (χ_seq j) (V_seq j) (hχV_seq j) (b n) ≤ 1 := fun j hjI ↦
          (hb_odd j N₀ n
            (((Finset.le_sup (f := fun j ↦ M (2 * Nat.pair j N₀ + 1)) hjI).trans
              (le_max_right _ _)).trans hn)).trans hlam_le1
        calc microlocalSeminorm Ω Γ N₀ χ V hχV (b n)
            ≤ M₀ * 1 + M₁ * ∑ j ∈ I,
                microlocalSeminorm Ω Γ N₀ (χ_seq j) (V_seq j) (hχV_seq j) (b n) :=
              hbound (b n) zero_le_one hord_n
          _ ≤ M₀ * 1 + M₁ * ∑ _j ∈ I, (1 : ℝ) := by
              gcongr; exact hml_n _ ‹_›
          _ = C_tail := by simp [C_tail]
  have hb_bdd : Bornology.IsVonNBounded ℝ
      (insert (0 : WaveFrontDistribution Ω Γ) (Set.range b)) := fun V hV ↦ by
    filter_upwards [tendsto_algebraMap_cobounded ℝ ℂ (hb_bdd_complex hV)] with c hc
    rintro _ hmem
    obtain ⟨v, hvV, hveq⟩ := hc hmem
    refine ⟨v, hvV, ?_⟩
    ext φ
    simpa [WaveFrontDistribution.real_smul_val, Complex.real_smul] using
      congrArg (fun x ↦ x.val φ) hveq
  refine ⟨absConvexHull ℝ (insert (0 : WaveFrontDistribution Ω Γ) (Set.range b)),
    ⟨subset_absConvexHull (mem_insert 0 _), balanced_absConvexHull, convex_absConvexHull,
      hb_bdd.absConvexHull⟩,
    lam, hlam_tendsto, Eventually.of_forall fun n ↦ ?_⟩
  have hlam_pos : 0 < lam n := by simp only [lam]; positivity
  refine ⟨b n, subset_absConvexHull (mem_insert_of_mem 0 (mem_range_self n)), ?_⟩
  simp [b, smul_smul, mul_inv_cancel₀ hlam_pos.ne']

/-- **Sequential web on `WaveFrontDistribution Ω Γ` (`[dab, §5, p. 1363]`)**: when `Γ` is closed
and conic in `Ω × (E \ {0})`, Dabrowski–Brouder's normal wave front distribution space
`WaveFrontDistribution Ω Γ` admits a sequential Robertson web. -/
theorem WaveFrontDistribution.instHasSequentialWeb {Ω : Opens E} {Γ : Set (E × E)}
    (hΓ : IsClosedConicWaveFront Ω Γ) :
    HasSequentialWeb (WaveFrontDistribution Ω Γ) := by
  have : ConvenientSpace (WaveFrontDistribution Ω Γ) := WaveFrontDistribution.convenientSpace hΓ
  have : HasMackeyConvergenceCondition (WaveFrontDistribution Ω Γ) :=
    WaveFrontDistribution.hasMackeyConvergenceCondition hΓ
  obtain ⟨W, _, hW_tight⟩ := WaveFrontDistribution.exists_tight_robertsonWeb Ω hΓ
  exact HasSequentialWeb.of_tightWeb_of_convenientSpace_of_mackeyConvergence W hW_tight

end MackeyAndSequentialWeb
