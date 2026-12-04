module

public import PaperLib.Dynamics.NilfactorGowers.FurstenbergExtension
public import PaperLib.Dynamics.NilfactorGowers.FurstenbergKernel

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import PaperLib.Dynamics.NilfactorGowers.HostKraSeminorm

/-!
# Relatively Weakly Mixing Extensions Preserve Szemerédi Factors

This module completes Step 3 of the Furstenberg–Katznelson–Ornstein structure proof of
Furstenberg's multiple recurrence theorem: if $(X, \mathcal{B}, \mu, T)$ is an invertible
probability-preserving system on a standard Borel space, $m \le \mathcal{B}$ is a $T$-invariant
`IsSZFactor` sub-$\sigma$-algebra, and the relative independent self-joining $\mu \times_m \mu$ is
ergodic under $T \times T$, then $\mathcal{B}$ itself satisfies `IsSZFactor`.

## Main declarations
- `MeasureTheory.tendsto_cesaro_prod_zero_of_ergodic_relProdMeasure`: van der Corput characteristic
  factor convergence for multiple ergodic averages over a relatively weakly mixing extension.
- `MeasureTheory.isSZFactor_top_of_ergodic_relProdMeasure`: relative weak mixing over an
  `IsSZFactor` sub-$\sigma$-algebra implies `IsSZFactor` for the full $\sigma$-algebra.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace MeasureTheory

section MultipleErgodicVanDerCorput

/-- Iterate of a `MeasurableEquiv` as a `MeasurableEquiv`. -/
private def measEquivIter {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω ≃ᵐ Ω) : ℕ → Ω ≃ᵐ Ω
  | 0 => MeasurableEquiv.refl Ω
  | n + 1 => (measEquivIter e n).trans e

private lemma coe_measEquivIter {Ω : Type*} [MeasurableSpace Ω] (e : Ω ≃ᵐ Ω) (n : ℕ) :
    ⇑(measEquivIter e n) = e^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    change e (measEquivIter e n x) = e^[n + 1] x
    rw [ih, Function.iterate_succ_apply']

/-- Bound the `L²(μ)` norm of a bounded measurable function on a probability space. -/
private lemma norm_toLp_le_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : MemLp f 2 μ) (hbdd : ∀ x, ‖f x‖ ≤ C) :
    ‖MemLp.toLp f hf‖ ≤ C := by
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  have h1 := eLpNorm_le_of_ae_bound (p := 2) hf.aestronglyMeasurable (Eventually.of_forall hbdd)
  simpa [measure_univ] using h1

/-- Product of `k` functions bounded by `M` is bounded by `M ^ k`. -/
lemma norm_fin_prod_le {Ω : Type*} {k : ℕ} {f : Fin k → Ω → ℝ} {M : ℝ}
    (hbdd : ∀ i x, ‖f i x‖ ≤ M) (g : Fin k → Ω) :
    ‖∏ i : Fin k, f i (g i)‖ ≤ M ^ k := by
  rw [Real.norm_eq_abs, Finset.abs_prod]
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin k)), (0 : ℝ) ≤ |f i (g i)| :=
    fun _ _ ↦ abs_nonneg _
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin k)), |f i (g i)| ≤ M := fun i _ ↦ hbdd i (g i)
  exact (Finset.prod_le_prod₀ h0 hle).trans_eq (by simp)

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω}

/-- **Relative weak-mixing characteristic factor theorem (van der Corput induction).**
If `Prod.map T T` is ergodic on `μ ×_m μ`, then for every `k ≥ 1` and bounded measurable
`f : Fin k → Ω → ℝ` with `μ[f j₀ | m] = 0` for some `j₀`, the `L²(μ)` norm of the
Cesàro average of `∏ i : Fin k, f i ∘ T^[(i + 1) * n]` tends to `0`. -/
theorem tendsto_cesaro_prod_zero_of_ergodic_relProdMeasure [IsProbabilityMeasure μ] :
    ∀ (k : ℕ), 1 ≤ k →
    ∀ {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) (hm : IsInvSubSigma m T)
      (_herg : Ergodic (Prod.map T T) (relProdMeasure μ hm.le))
      {f : Fin k → Ω → ℝ} {M : ℝ} (_hM : 0 ≤ M)
      (hf_meas : ∀ i, Measurable (f i)) (hf_bdd : ∀ i x, ‖f i x‖ ≤ M)
      (j₀ : Fin k) (_hj₀ : μ[f j₀ | m] =ᵐ[μ] 0),
      Tendsto
        (fun N : ℕ ↦
          ‖(N : ℝ)⁻¹ • ∑ n ∈ Finset.range N,
            MemLp.toLp (fun x ↦ ∏ i : Fin k, f i (T^[(i.1 + 1) * n] x))
              (MemLp.of_bound (p := 2) (μ := μ)
                (Finset.measurable_prod Finset.univ fun i _ ↦
                  (hf_meas i).comp (hT.measurable.iterate _)).aestronglyMeasurable
                (M ^ k)
                (Eventually.of_forall fun _ ↦ norm_fin_prod_le hf_bdd _))‖)
        atTop (𝓝 0) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro T hT hm herg f M hM hf_meas hf_bdd j₀ hj₀
    have hergT : Ergodic T μ := ergodic_of_ergodic_prodMap_relProdMeasure hT hm herg
    have hf0_L2 : MemLp (f 0) 2 μ :=
      MemLp.of_bound (hf_meas 0).aestronglyMeasurable M (Eventually.of_forall (hf_bdd 0))
    have hmean0 : ⨍ x, f 0 x ∂μ = 0 := by
      have hj0 : j₀ = 0 := Subsingleton.elim j₀ 0
      rw [average_eq_integral, ← integral_condExp hm.le]
      rw [hj0] at hj₀
      rw [integral_congr_ae hj₀]; simp
    have hL2 := hergT.tendsto_eLpNorm_two_birkhoffAverage_sub_average hf0_L2
    have htoReal : Tendsto
        (fun N : ℕ ↦ (eLpNorm (birkhoffAverage ℝ T (f 0) N) 2 μ).toReal) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hL2
      rw [ENNReal.toReal_zero] at h1
      refine h1.congr fun N ↦ ?_
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Eventually.of_forall fun x ↦ by
        simp [hmean0]))
    refine htoReal.congr fun N ↦ ?_
    rw [Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_).symm
    let termLp : ℕ → Lp ℝ 2 μ := fun n ↦
      MemLp.toLp (fun x ↦ ∏ i : Fin 1, f i (T^[(i.1 + 1) * n] x))
        (MemLp.of_bound
          (Finset.measurable_prod Finset.univ fun i _ ↦
            (hf_meas i).comp (hT.measurable.iterate _)).aestronglyMeasurable
          (M ^ 1) (Eventually.of_forall fun x ↦ norm_fin_prod_le hf_bdd _))
    have h1 := Lp.coeFn_smul (N : ℝ)⁻¹ (∑ n ∈ Finset.range N, termLp n)
    have h2 := Lp.coeFn_fun_finsetSum (Finset.range N) termLp
    have h3 : ∀ᵐ x ∂μ, ∀ n ∈ Finset.range N, termLp n x = f 0 (T^[n] x) :=
      (ae_ball_iff (Finset.range N).countable_toSet).mpr fun n _ ↦
        (MemLp.coeFn_toLp _).mono fun x hx ↦ by rw [hx]; simp
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, Pi.smul_apply, hx2, Finset.sum_congr rfl fun n hn ↦ hx3 n hn]
    rfl
  | succ k hk ih =>
    intro T hT hm herg f M hM hf_meas hf_bdd j₀ hj₀
    let B : ℝ := M ^ (k + 1)
    have hB : 0 ≤ B := pow_nonneg hM _
    let uFn : ℕ → Ω → ℝ := fun n x ↦ ∏ i : Fin (k + 1), f i (T^[(i.1 + 1) * n] x)
    have huFn_mem : ∀ n, MemLp (uFn n) 2 μ := fun n ↦
      MemLp.of_bound
        (Finset.measurable_prod Finset.univ fun i _ ↦
          (hf_meas i).comp (hT.measurable.iterate _)).aestronglyMeasurable
        B (Eventually.of_forall fun x ↦ norm_fin_prod_le hf_bdd _)
    let u : ℕ → Lp ℝ 2 μ := fun n ↦ MemLp.toLp (uFn n) (huFn_mem n)
    have hu_bdd : ∀ n, ‖u n‖ ≤ B := fun n ↦
      norm_toLp_le_of_bound hB (huFn_mem n) fun x ↦ norm_fin_prod_le hf_bdd _
    -- Define lag correlation products g i h x = f i x * f i (T^[(i+1)*h] x).
    let g : Fin (k + 1) → ℕ → Ω → ℝ := fun i h x ↦ f i x * f i (T^[(i.1 + 1) * h] x)
    have hg_meas : ∀ i h, Measurable (g i h) := fun i h ↦
      (hf_meas i).mul ((hf_meas i).comp (hT.measurable.iterate _))
    have hg_bdd : ∀ i h x, ‖g i h x‖ ≤ M ^ 2 := fun i h x ↦ by
      rw [norm_mul, sq]; exact mul_le_mul (hf_bdd i _) (hf_bdd i _) (norm_nonneg _) hM
    -- Unify Case A (j₀ ≠ 0, shift by T^[-n]) and Case B (j₀ = 0, shift by T.symm^[(k+1)*n]).
    have hshift :
        ∃ (T' : Ω ≃ᵐ Ω) (_hT' : MeasurePreserving T' μ μ) (hm' : IsInvSubSigma m T')
          (_herg' : Ergodic (Prod.map T' T') (relProdMeasure μ hm'.le))
          (g0 : ℕ → Ω → ℝ) (gRest : ℕ → Fin k → Ω → ℝ) (j₁ : Fin k),
          (∀ h, Measurable (g0 h)) ∧ (∀ h x, ‖g0 h x‖ ≤ M ^ 2) ∧
          (∀ h r, Measurable (gRest h r)) ∧ (∀ h r x, ‖gRest h r x‖ ≤ M ^ 2) ∧
          (∀ h, gRest h j₁ = g j₀ h) ∧
          ∀ h n, inner ℝ (u n) (u (n + h)) =
            ∫ x, g0 h x * ∏ r : Fin k, gRest h r (T'^[(r.1 + 1) * n] x) ∂μ := by
      have hinner_g : ∀ h n, inner ℝ (u n) (u (n + h)) =
          ∫ x, ∏ i : Fin (k + 1), g i h (T^[(i.1 + 1) * n] x) ∂μ := fun h n ↦ by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (huFn_mem n),
          MemLp.coeFn_toLp (huFn_mem (n + h))] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply', conj_trivial]
        dsimp only [uFn, g]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [mul_add, add_comm ((i.1 + 1) * n), Function.iterate_add_apply]
      by_cases hj : j₀.1 = 0
      · -- Case B: j₀ = 0, shift by S = T.symm and reverse indices.
        let S : Ω ≃ᵐ Ω := T.symm
        have hS : MeasurePreserving S μ μ := hT.symm
        have hmS : IsInvSubSigma m S := (isInvSubSigma_iff m S).mpr ⟨hm.le, hm.comap_symm_eq⟩
        have hergS : Ergodic (Prod.map S S) (relProdMeasure μ hmS.le) :=
          ergodic_prodMap_symm_of_ergodic hT hm herg
        let j₁ : Fin k := ⟨k - 1, by omega⟩
        refine ⟨S, hS, hmS, hergS,
          fun h ↦ g (Fin.last k) h,
          fun h r ↦ g (Fin.rev r.succ) h,
          j₁,
          fun h ↦ hg_meas _ h, fun h x ↦ hg_bdd _ h x,
          fun h r ↦ hg_meas _ h, fun h r x ↦ hg_bdd _ h x,
          fun h ↦ ?_, fun h n ↦ ?_⟩
        · dsimp only
          have hrev : Fin.rev j₁.succ = j₀ := by
            ext; simp [Fin.rev, j₁, hj]; omega
          rw [hrev]
        · rw [hinner_g]
          let eKn : Ω ≃ᵐ Ω := measEquivIter S ((k + 1) * n)
          have hmp_kn : MeasurePreserving eKn μ μ := by
            rw [coe_measEquivIter]; exact hS.iterate ((k + 1) * n)
          have hcomp_kn := hmp_kn.integral_comp eKn.measurableEmbedding
            (fun x ↦ ∏ i : Fin (k + 1), g i h (T^[(i.1 + 1) * n] x))
          rw [← hcomp_kn]
          have hpt : ∀ y : Ω,
              (∏ i : Fin (k + 1), g i h (T^[(i.1 + 1) * n] (eKn y))) =
                g (Fin.last k) h y *
                  ∏ r : Fin k, g (Fin.rev r.succ) h (S^[(r.1 + 1) * n] y) := fun y ↦ by
            have heKn_val : eKn y = S^[(k + 1) * n] y := congrFun (coe_measEquivIter S _) y
            rw [heKn_val]
            have hcancel : ∀ i : Fin (k + 1),
                T^[(i.1 + 1) * n] (S^[(k + 1) * n] y) = S^[(k - i.1) * n] y := fun i ↦ by
              have hsplit : (k + 1) * n = (i.1 + 1) * n + (k - i.1) * n := by
                have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
                rw [← add_mul]; congr 1; omega
              rw [hsplit, Function.iterate_add_apply]
              have hinv : ∀ m z, T^[m] (S^[m] z) = z := fun m z ↦ by
                induction m generalizing z with
                | zero => rfl
                | succ m ihm =>
                  rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
                    ihm (S z), T.apply_symm_apply]
              exact hinv _ _
            simp_rw [hcancel]
            rw [← Equiv.prod_comp Fin.revPerm, Fin.prod_univ_succ]
            congr 1
            · simp [Fin.revPerm]
            · refine Finset.prod_congr rfl fun r _ ↦ ?_
              have hrev_val : k - (Fin.rev r.succ).1 = r.1 + 1 := by
                simp only [Fin.val_rev, Fin.val_succ]; omega
              simp only [Fin.revPerm_apply]
              rw [hrev_val]
          exact integral_congr_ae (Eventually.of_forall hpt)
      · -- Case A: j₀ ≠ 0, shift by T^[n].
        let j₁ : Fin k := ⟨j₀.1 - 1, by omega⟩
        refine ⟨T, hT, hm, herg,
          fun h ↦ g 0 h,
          fun h r ↦ g r.succ h,
          j₁,
          fun h ↦ hg_meas 0 h, fun h x ↦ hg_bdd 0 h x,
          fun h r ↦ hg_meas r.succ h, fun h r x ↦ hg_bdd r.succ h x,
          fun h ↦ ?_, fun h n ↦ ?_⟩
        · dsimp only
          have hsucc : j₁.succ = j₀ := by ext; simp [j₁]; omega
          rw [hsucc]
        · rw [hinner_g]
          let eN : Ω ≃ᵐ Ω := measEquivIter T n
          have hmp_n : MeasurePreserving eN μ μ := by
            rw [coe_measEquivIter]; exact hT.iterate n
          have hpt : ∀ x : Ω,
              (∏ i : Fin (k + 1), g i h (T^[(i.1 + 1) * n] x)) =
                ∏ i : Fin (k + 1), g i h (T^[i.1 * n] (eN x)) := fun x ↦ by
            have heN_val : eN x = T^[n] x := congrFun (coe_measEquivIter T n) x
            rw [heN_val]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [add_mul, one_mul, Function.iterate_add_apply]
          have hpt2 : ∀ x : Ω,
              (∏ i : Fin (k + 1), g i h (T^[i.1 * n] x)) =
                g 0 h x * ∏ r : Fin k, g r.succ h (T^[(r.1 + 1) * n] x) := fun x ↦ by
            rw [Fin.prod_univ_succ]; simp
          rw [integral_congr_ae (Eventually.of_forall hpt),
            hmp_n.integral_comp eN.measurableEmbedding
              (fun x ↦ ∏ i : Fin (k + 1), g i h (T^[i.1 * n] x))]
          exact integral_congr_ae (Eventually.of_forall hpt2)
    rcases hshift with ⟨T', hT', hm', herg', g0, gRest, j₁, hg0_m, hg0_b, hgR_m, hgR_b,
      hgR_j1, hinner_eq⟩
    -- Define q h := ∫ (μ[g j₀ h | m])^2 dμ; its Cesàro average tends to 0.
    let q : ℕ → ℝ := fun h ↦ ∫ x, (μ[g j₀ h | m] x) ^ 2 ∂μ
    have hq_nn : ∀ h, 0 ≤ q h := fun h ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hq_ces :
        Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ Finset.Ico 1 H, q h) atTop (𝓝 0) :=
      tendsto_cesaro_condExp_sq_zero hT hm herg hM (hf_meas j₀) (hf_bdd j₀) hj₀
        (Nat.succ_pos j₀.1)
    -- By Cauchy-Schwarz, the Cesàro average of √(q h) also tends to 0.
    have hsqrt_ces :
        Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ Finset.Ico 1 H, Real.sqrt (q h))
          atTop (𝓝 0) := by
      have hsq_lim :
          Tendsto (fun H : ℕ ↦ Real.sqrt ((H : ℝ)⁻¹ * ∑ h ∈ Finset.Ico 1 H, q h))
            atTop (𝓝 0) := by
        have hrt := (Real.continuous_sqrt.tendsto 0).comp hq_ces
        rw [Real.sqrt_zero] at hrt
        exact hrt
      refine squeeze_zero (fun H ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg H))
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)) (fun H ↦ ?_) hsq_lim
      rcases eq_or_ne H 0 with rfl | hH0
      · simp
      · have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH0)
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, inv_pow]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 H)
          (fun _ ↦ (1 : ℝ)) (fun h ↦ Real.sqrt (q h))
        simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hcs
        have hsq_s : ∑ h ∈ Finset.Ico 1 H, (Real.sqrt (q h)) ^ 2 =
            ∑ h ∈ Finset.Ico 1 H, q h :=
          Finset.sum_congr rfl fun h _ ↦ Real.sq_sqrt (hq_nn h)
        rw [hsq_s] at hcs
        have hcard : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (Nat.sub_le H 1)
        have hsum_nn : 0 ≤ ∑ h ∈ Finset.Ico 1 H, q h := Finset.sum_nonneg fun h _ ↦ hq_nn h
        have hle1 : (∑ h ∈ Finset.Ico 1 H, Real.sqrt (q h)) ^ 2 ≤
            (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, q h :=
          hcs.trans (mul_le_mul_of_nonneg_right hcard hsum_nn)
        calc ((H : ℝ) ^ 2)⁻¹ * (∑ h ∈ Finset.Ico 1 H, Real.sqrt (q h)) ^ 2
            ≤ ((H : ℝ) ^ 2)⁻¹ * ((H : ℝ) * ∑ h ∈ Finset.Ico 1 H, q h) :=
              mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (sq_nonneg _))
          _ = (H : ℝ)⁻¹ * ∑ h ∈ Finset.Ico 1 H, q h := by field_simp [hH_pos.ne']
    -- For each fixed h ≥ 1, split gRest h j₁ into conditional expectation + mean-zero part.
    let C : ℝ := (M ^ 2) ^ k
    have hC_nn : 0 ≤ C := pow_nonneg (sq_nonneg M) k
    have hlag_bound : ∀ h ≥ 1, ∀ δ > 0, ∀ᶠ N : ℕ in atTop,
        ‖(N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, inner ℝ (u n) (u (n + h))‖ ≤
          C * Real.sqrt (q h) + δ := fun h _hh δ hδ ↦ by
      let a' : Ω → ℝ := fun x ↦ max (-(M ^ 2)) (min (M ^ 2) (μ[g j₀ h | m] x))
      let b' : Ω → ℝ := fun x ↦ g j₀ h x - a' x
      have ha'_m : Measurable[m] a' :=
        measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
      have ha'_meas : Measurable a' := ha'_m.mono hm.le le_rfl
      have ha'_bdd : ∀ x, ‖a' x‖ ≤ M ^ 2 := fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by nlinarith [sq_nonneg M]) (min_le_left _ _)⟩
      have ha'_ae : a' =ᵐ[μ] μ[g j₀ h | m] := by
        have hg_int : Integrable (g j₀ h) μ :=
          Integrable.of_bound (hg_meas j₀ h).aestronglyMeasurable (M ^ 2)
            (Eventually.of_forall (hg_bdd j₀ h))
        have hhi : μ[g j₀ h | m] ≤ᵐ[μ] fun _ ↦ M ^ 2 := by
          have h1 := condExp_mono (m := m) hg_int (integrable_const (M ^ 2))
            (Eventually.of_forall fun x ↦ le_trans (le_abs_self _) (hg_bdd j₀ h x))
          rwa [condExp_const hm.le] at h1
        have hlo : (fun _ ↦ -(M ^ 2)) ≤ᵐ[μ] μ[g j₀ h | m] := by
          have h1 := condExp_mono (m := m) (integrable_const (-(M ^ 2))) hg_int
            (Eventually.of_forall fun x ↦ (abs_le.mp (hg_bdd j₀ h x)).1)
          rwa [condExp_const hm.le] at h1
        filter_upwards [hlo, hhi] with x hxlo hxhi
        simp [a', min_eq_right hxhi, max_eq_right hxlo]
      have hb'_meas : Measurable b' := (hg_meas j₀ h).sub ha'_meas
      have hb'_bdd : ∀ x, ‖b' x‖ ≤ 2 * M ^ 2 := fun x ↦ by
        calc ‖g j₀ h x - a' x‖ ≤ ‖g j₀ h x‖ + ‖a' x‖ := norm_sub_le _ _
          _ ≤ M ^ 2 + M ^ 2 := add_le_add (hg_bdd j₀ h x) (ha'_bdd x)
          _ = 2 * M ^ 2 := by ring
      have hb'_zero : μ[b' | m] =ᵐ[μ] 0 := by
        have hg_int : Integrable (g j₀ h) μ :=
          Integrable.of_bound (hg_meas j₀ h).aestronglyMeasurable (M ^ 2)
            (Eventually.of_forall (hg_bdd j₀ h))
        have ha'_int : Integrable a' μ :=
          Integrable.of_bound ha'_meas.aestronglyMeasurable (M ^ 2) (Eventually.of_forall ha'_bdd)
        have h1 := condExp_sub hg_int ha'_int m
        have h2 : μ[a' | m] =ᵐ[μ] μ[g j₀ h | m] := by
          rw [condExp_of_stronglyMeasurable hm.le ha'_m.stronglyMeasurable ha'_int]
          exact ha'_ae
        filter_upwards [h1, h2] with x hx1 hx2
        change μ[g j₀ h - a' | m] x = 0
        rw [hx1, Pi.sub_apply, hx2, sub_self]
      let fMod : Fin k → Ω → ℝ := fun r ↦ if r = j₁ then b' else gRest h r
      have hfMod_m : ∀ r, Measurable (fMod r) := fun r ↦ by
        dsimp only [fMod]; split_ifs; exacts [hb'_meas, hgR_m h r]
      have hfMod_b : ∀ r x, ‖fMod r x‖ ≤ 2 * M ^ 2 := fun r x ↦ by
        dsimp only [fMod]; split_ifs
        · exact hb'_bdd x
        · linarith [hgR_b h r x, sq_nonneg M]
      have hfMod_j1 : μ[fMod j₁ | m] =ᵐ[μ] 0 := by simpa [fMod] using hb'_zero
      have hIH := ih hT' hm' herg' (by positivity : 0 ≤ 2 * M ^ 2) hfMod_m hfMod_b j₁ hfMod_j1
      let vA : ℕ → Ω → ℝ := fun n x ↦
        g0 h x * a' (T'^[(j₁.1 + 1) * n] x) *
          ∏ r ∈ Finset.univ.erase j₁, gRest h r (T'^[(r.1 + 1) * n] x)
      let vB : ℕ → Ω → ℝ := fun n x ↦
        ∏ r : Fin k, fMod r (T'^[(r.1 + 1) * n] x)
      have hvA_bound : ∀ n, |∫ x, vA n x ∂μ| ≤ C * Real.sqrt (q h) := fun n ↦ by
        have hpt : ∀ x, |vA n x| ≤ C * |a' (T'^[(j₁.1 + 1) * n] x)| := fun x ↦ by
          dsimp only [vA]
          rw [abs_mul, abs_mul, Finset.abs_prod]
          have hrest : ∏ r ∈ Finset.univ.erase j₁, |gRest h r (T'^[(r.1 + 1) * n] x)| ≤
              (M ^ 2) ^ (k - 1) := by
            have h0 : ∀ r ∈ Finset.univ.erase j₁,
                (0 : ℝ) ≤ |gRest h r (T'^[(r.1 + 1) * n] x)| := fun _ _ ↦ abs_nonneg _
            have hle : ∀ r ∈ Finset.univ.erase j₁,
                |gRest h r (T'^[(r.1 + 1) * n] x)| ≤ M ^ 2 := fun r _ ↦ hgR_b h r _
            exact (Finset.prod_le_prod₀ h0 hle).trans_eq (by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
                Finset.card_univ, Fintype.card_fin])
          calc |g0 h x| * |a' (T'^[(j₁.1 + 1) * n] x)| *
                ∏ r ∈ Finset.univ.erase j₁, |gRest h r (T'^[(r.1 + 1) * n] x)|
              ≤ M ^ 2 * |a' (T'^[(j₁.1 + 1) * n] x)| * (M ^ 2) ^ (k - 1) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right (hg0_b h x) (abs_nonneg _))
                  hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                  (mul_nonneg (sq_nonneg M) (abs_nonneg _))
            _ = (M ^ 2 * (M ^ 2) ^ (k - 1)) * |a' (T'^[(j₁.1 + 1) * n] x)| := by ring
            _ = C * |a' (T'^[(j₁.1 + 1) * n] x)| := by
                congr 1; dsimp only [C]
                rw [← pow_succ', Nat.sub_add_cancel hk]
        have ha'_abs_int : Integrable (fun x ↦ |a' (T'^[(j₁.1 + 1) * n] x)|) μ :=
          (hT'.iterate _).integrable_comp_of_integrable
            (Integrable.of_bound (continuous_abs.measurable.comp ha'_meas).aestronglyMeasurable
              (M ^ 2) (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, Function.comp_apply, abs_abs]; exact ha'_bdd x))
        have hcs_int : ∫ x, |a' x| ∂μ ≤ Real.sqrt (q h) := by
          have ha'_L2 : MemLp (fun x ↦ |a' x|) (ENNReal.ofReal 2) μ := by
            rw [ENNReal.ofReal_ofNat]
            exact MemLp.of_bound (continuous_abs.measurable.comp ha'_meas).aestronglyMeasurable
              (M ^ 2) (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_abs]; exact ha'_bdd x)
          have h1 : (∫ x, |a' x| ∂μ) ^ 2 ≤ ∫ x, (a' x) ^ 2 ∂μ := by
            have hle := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
              (Real.HolderConjugate.two_two)
              (Eventually.of_forall fun _ : Ω ↦ (zero_le_one : (0 : ℝ) ≤ 1))
              (Eventually.of_forall fun x ↦ abs_nonneg (a' x))
              (memLp_const (1 : ℝ)) ha'_L2
            simp only [one_mul, Real.rpow_two, one_pow, integral_const, probReal_univ,
              smul_eq_mul, Real.one_rpow, sq_abs] at hle
            have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hle 2
            have hinv : ((∫ x, (a' x) ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹)) ^ 2 =
                ∫ x, (a' x) ^ 2 ∂μ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
              norm_num
            simpa [hinv] using hsq
          have hq_eq : ∫ x, (a' x) ^ 2 ∂μ = q h :=
            integral_congr_ae (ha'_ae.mono fun x hx ↦ by simp [hx])
          exact Real.le_sqrt_of_sq_le (hq_eq ▸ h1)
        let eJn : Ω ≃ᵐ Ω := measEquivIter T' ((j₁.1 + 1) * n)
        have hmp_jn : MeasurePreserving eJn μ μ := by
          rw [coe_measEquivIter]; exact hT'.iterate _
        calc |∫ x, vA n x ∂μ|
            ≤ ∫ x, |vA n x| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ x, C * |a' (T'^[(j₁.1 + 1) * n] x)| ∂μ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (ha'_abs_int.const_mul C) (Eventually.of_forall hpt)
          _ = C * ∫ x, |a' (T'^[(j₁.1 + 1) * n] x)| ∂μ := integral_const_mul _ _
          _ = C * ∫ x, |a' x| ∂μ := by
              congr 1
              rw [← coe_measEquivIter T']
              exact hmp_jn.integral_comp eJn.measurableEmbedding (fun x ↦ |a' x|)
          _ ≤ C * Real.sqrt (q h) := mul_le_mul_of_nonneg_left hcs_int hC_nn
      have hsplit_inner : ∀ n, inner ℝ (u n) (u (n + h)) =
          (∫ x, vA n x ∂μ) + ∫ x, g0 h x * vB n x ∂μ := fun n ↦ by
        rw [hinner_eq h n]
        have hpt : ∀ x,
            g0 h x * ∏ r : Fin k, gRest h r (T'^[(r.1 + 1) * n] x) =
              vA n x + g0 h x * vB n x := fun x ↦ by
          have hprod_split : ∀ (val : ℝ),
              (∏ r : Fin k, (if r = j₁ then val else gRest h r (T'^[(r.1 + 1) * n] x))) =
                val * ∏ r ∈ Finset.univ.erase j₁,
                  gRest h r (T'^[(r.1 + 1) * n] x) := fun val ↦ by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
            simp only [↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun r hr ↦ by
              simp only [Finset.ne_of_mem_erase hr, ↓reduceIte]
          have hLHS : ∏ r : Fin k, gRest h r (T'^[(r.1 + 1) * n] x) =
              g j₀ h (T'^[(j₁.1 + 1) * n] x) *
                ∏ r ∈ Finset.univ.erase j₁, gRest h r (T'^[(r.1 + 1) * n] x) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁), hgR_j1 h]
          have hRHS : vB n x =
              b' (T'^[(j₁.1 + 1) * n] x) *
                ∏ r ∈ Finset.univ.erase j₁, gRest h r (T'^[(r.1 + 1) * n] x) := by
            dsimp only [vB, fMod]
            have hcond : ∀ r : Fin k,
                (if r = j₁ then b' else gRest h r) (T'^[(r.1 + 1) * n] x) =
                  if r = j₁ then b' (T'^[(j₁.1 + 1) * n] x)
                  else gRest h r (T'^[(r.1 + 1) * n] x) :=
              fun r ↦ by split_ifs with hr <;> simp [hr]
            simp_rw [hcond]
            exact hprod_split _
          rw [hLHS, hRHS]; dsimp only [vA, b']; ring
        have hvA_int : Integrable (vA n) μ := by
          refine Integrable.of_bound
            (((hg0_m h).mul (ha'_meas.comp (hT'.measurable.iterate _))).mul
              (Finset.measurable_prod _ fun r _ ↦
                (hgR_m h r).comp (hT'.measurable.iterate _))).aestronglyMeasurable
            (M ^ 2 * M ^ 2 * (M ^ 2) ^ (k - 1)) (Eventually.of_forall fun x ↦ ?_)
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            Finset.abs_prod]
          have h0 : ∀ r ∈ Finset.univ.erase j₁,
              (0 : ℝ) ≤ |gRest h r (T'^[(r.1 + 1) * n] x)| := fun _ _ ↦ abs_nonneg _
          have hle : ∀ r ∈ Finset.univ.erase j₁,
              |gRest h r (T'^[(r.1 + 1) * n] x)| ≤ M ^ 2 := fun r _ ↦ hgR_b h r _
          have hrest : ∏ r ∈ Finset.univ.erase j₁, |gRest h r (T'^[(r.1 + 1) * n] x)| ≤
              (M ^ 2) ^ (k - 1) :=
            (Finset.prod_le_prod₀ h0 hle).trans_eq (by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
                Finset.card_univ, Fintype.card_fin])
          exact mul_le_mul (mul_le_mul (hg0_b h x) (ha'_bdd _) (abs_nonneg _) (sq_nonneg M))
            hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg (sq_nonneg M) (sq_nonneg M))
        have hvB_int : Integrable (fun x ↦ g0 h x * vB n x) μ := by
          refine Integrable.of_bound
            ((hg0_m h).mul (Finset.measurable_prod Finset.univ fun r _ ↦
              (hfMod_m r).comp (hT'.measurable.iterate _))).aestronglyMeasurable
            (M ^ 2 * (2 * M ^ 2) ^ k) (Eventually.of_forall fun x ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul (hg0_b h x) (norm_fin_prod_le hfMod_b _) (norm_nonneg _) (sq_nonneg M)
        rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hvA_int hvB_int]
      have hB_lim :
          Tendsto
            (fun N : ℕ ↦
              |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, g0 h x * vB n x ∂μ|)
            atTop (𝓝 0) := by
        have hg0_mem : MemLp (g0 h) 2 μ :=
          MemLp.of_bound (hg0_m h).aestronglyMeasurable (M ^ 2) (Eventually.of_forall (hg0_b h))
        let g0Lp : Lp ℝ 2 μ := MemLp.toLp (g0 h) hg0_mem
        have hg0Lp_norm : ‖g0Lp‖ ≤ M ^ 2 :=
          norm_toLp_le_of_bound (sq_nonneg M) hg0_mem (hg0_b h)
        refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun N ↦ ?_)
          (by simpa [mul_zero] using hIH.const_mul (M ^ 2))
        have hvB_mem : ∀ n, MemLp (vB n) 2 μ := fun n ↦
          MemLp.of_bound
            (Finset.measurable_prod Finset.univ fun r _ ↦
              (hfMod_m r).comp (hT'.measurable.iterate _)).aestronglyMeasurable
            ((2 * M ^ 2) ^ k) (Eventually.of_forall fun x ↦ norm_fin_prod_le hfMod_b _)
        let avgLp : Lp ℝ 2 μ := (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N,
          MemLp.toLp (vB n) (hvB_mem n)
        have hinner_avg : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, g0 h x * vB n x ∂μ =
            inner ℝ g0Lp avgLp := by
          rw [inner_smul_right, inner_sum]
          congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hg0_mem, MemLp.coeFn_toLp (hvB_mem n)] with x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply', conj_trivial, mul_comm]
        rw [hinner_avg]
        calc |inner ℝ g0Lp avgLp|
            ≤ ‖g0Lp‖ * ‖avgLp‖ := by
              simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) g0Lp avgLp
          _ ≤ M ^ 2 * ‖avgLp‖ := mul_le_mul_of_nonneg_right hg0Lp_norm (norm_nonneg _)
      filter_upwards [eventually_ge_atTop 1,
        eventually_atTop.mpr (Metric.tendsto_atTop.mp hB_lim δ hδ)] with N hN hBN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hBN
      simp_rw [hsplit_inner, Finset.sum_add_distrib, smul_eq_mul, mul_add]
      rw [Real.norm_eq_abs]
      calc |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, vA n x ∂μ +
              (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, g0 h x * vB n x ∂μ|
          ≤ |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, vA n x ∂μ| +
              |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, g0 h x * vB n x ∂μ| :=
            abs_add_le _ _
        _ ≤ C * Real.sqrt (q h) + δ := by
            refine add_le_add ?_ hBN.le
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
            calc (N : ℝ)⁻¹ * |∑ n ∈ Finset.range N, ∫ x, vA n x ∂μ|
                ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |∫ x, vA n x ∂μ| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                    (inv_nonneg.mpr (Nat.cast_nonneg N))
              _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (C * Real.sqrt (q h)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hvA_bound n)
                    (inv_nonneg.mpr (Nat.cast_nonneg N))
              _ = C * Real.sqrt (q h) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                    inv_mul_cancel₀ (Nat.cast_pos.mpr hN).ne', one_mul]
    -- Apply van der Corput's inequality to conclude ‖(N : ℝ)⁻¹ • ∑ n, u n‖ → 0.
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨H₁, hH₁⟩ := exists_nat_gt (2 * B ^ 2 / (ε ^ 2 / 4))
    have hC_lim : Tendsto
        (fun H : ℕ ↦ (4 * C) * ((H : ℝ)⁻¹ * ∑ h ∈ Finset.Ico 1 H, Real.sqrt (q h)))
        atTop (𝓝 0) := by simpa [mul_zero] using hsqrt_ces.const_mul (4 * C)
    obtain ⟨H₂, hH₂⟩ := Metric.tendsto_atTop.mp hC_lim (ε ^ 2 / 4) hε2
    let H : ℕ := max (max H₁ H₂) 1
    have hH_ge1 : 1 ≤ H := le_max_right _ 1
    have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH_ge1
    have hH1_le : (H₁ : ℝ) ≤ H :=
      Nat.cast_le.mpr (le_trans (le_max_left H₁ H₂) (le_max_left _ 1))
    have hBt : 2 * B ^ 2 / (H : ℝ) < ε ^ 2 / 4 :=
      (div_lt_iff₀ hHp).mpr <| by nlinarith [(div_lt_iff₀ hε2).mp hH₁]
    have hCt : (4 / (H : ℝ)) * ∑ h ∈ Finset.Ico 1 H, C * Real.sqrt (q h) < ε ^ 2 / 4 := by
      have h2 := hH₂ H (le_trans (le_max_right H₁ H₂) (le_max_left _ 1))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (inv_nonneg.mpr hHp.le)
          (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)))] at h2
      have heq : (4 / (H : ℝ)) * ∑ h ∈ Finset.Ico 1 H, C * Real.sqrt (q h) =
          (4 * C) * ((H : ℝ)⁻¹ * ∑ h ∈ Finset.Ico 1 H, Real.sqrt (q h)) := by
        rw [← Finset.mul_sum]; ring
      linarith
    have hall_lag : ∀ᶠ N : ℕ in atTop, ∀ h ∈ Finset.Ico 1 H,
        ‖(N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, inner ℝ (u n) (u (n + h))‖ ≤
          C * Real.sqrt (q h) + ε ^ 2 / 16 :=
      (eventually_all_finset (Finset.Ico 1 H)).mpr fun h hh ↦
        hlag_bound h (Finset.mem_Ico.mp hh).1 (ε ^ 2 / 16) (by positivity)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * B ^ 2 * (H : ℝ) / (ε ^ 2 / 4))
    obtain ⟨N₂, hN2_ev⟩ := eventually_atTop.mp hall_lag
    refine ⟨max (max N₁ N₂) H, fun N hN ↦ ?_⟩
    have hHN : H ≤ N := le_trans (le_max_right _ H) hN
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ H)) hN
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ H)) hN
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans hH_ge1 hHN)
    have hNt : 2 * B ^ 2 * (H : ℝ) / (N : ℝ) < ε ^ 2 / 4 :=
      (div_lt_iff₀ hNp).mpr <| by
        nlinarith [(div_lt_iff₀ hε2).mp hN₁, show (N₁ : ℝ) ≤ N from Nat.cast_le.mpr hN1]
    have hvdc := norm_sq_cesaro_le_vanDerCorput (𝕜 := ℝ) hH_ge1 hHN hu_bdd
    have hsum_le : (4 / (H : ℝ)) * ∑ h ∈ Finset.Ico 1 H,
          ‖(N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, inner ℝ (u n) (u (n + h))‖ ≤
        (4 / (H : ℝ)) * ∑ h ∈ Finset.Ico 1 H, (C * Real.sqrt (q h) + ε ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh ↦ hN2_ev N hN2 h hh) (by positivity)
    have hdelta : (4 / (H : ℝ)) * ∑ _h ∈ Finset.Ico 1 H, (ε ^ 2 / 16) ≤ ε ^ 2 / 4 := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcard : ((H - 1 : ℕ) : ℝ) ≤ H := Nat.cast_le.mpr (Nat.sub_le H 1)
      have h1 : (4 / (H : ℝ)) * (((H - 1 : ℕ) : ℝ) * (ε ^ 2 / 16)) ≤
          (4 / (H : ℝ)) * ((H : ℝ) * (ε ^ 2 / 16)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
      exact h1.trans_eq (by field_simp [hHp.ne']; ring)
    have hsq_lt : ‖(N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, u n‖ ^ 2 < ε ^ 2 := by
      rw [Finset.sum_add_distrib, mul_add] at hsum_le
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg ((N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, u n)]

end MultipleErgodicVanDerCorput

section WeakMixingPreservesSZ

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} {T : Ω ≃ᵐ Ω}

/-- Product telescoping identity: `∏ a_i - ∏ b_i` equals the sum of terms with `a` on `< j`,
`a - b` at `j`, and `b` on `> j`. -/
private lemma prod_sub_prod_eq_sum_fin : ∀ {d : ℕ} (a b : Fin d → ℝ),
    (∏ i : Fin d, a i) - (∏ i : Fin d, b i) =
      ∑ j : Fin d, ∏ i : Fin d, if i < j then a i else if i = j then (a i - b i) else b i
  | 0, _, _ => by simp
  | d + 1, a, b => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin d, a i.castSucc) * a (Fin.last d) -
        (∏ i : Fin d, b i.castSucc) * b (Fin.last d) =
        ((∏ i : Fin d, a i.castSucc) - (∏ i : Fin d, b i.castSucc)) * b (Fin.last d) +
          (∏ i : Fin d, a i.castSucc) * (a (Fin.last d) - b (Fin.last d)) := by ring
    rw [hsplit, prod_sub_prod_eq_sum_fin (fun i : Fin d ↦ a i.castSucc)
      (fun i : Fin d ↦ b i.castSucc), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.prod_univ_castSucc]
      have hlast1 : ¬ (Fin.last d < j.castSucc) := not_lt.mpr (Fin.le_last _)
      have hlast2 : Fin.last d ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      simp only [hlast1, hlast2, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · rw [Fin.prod_univ_castSucc]
      simp only [lt_irrefl, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Fin.castSucc_lt_last i, ↓reduceIte]

/-- **Relatively weakly mixing extensions preserve the Szemerédi factor property.**
If `m ≤ m₀` is a `T`-invariant `IsSZFactor` sub-`σ`-algebra and `Prod.map T T` is ergodic on
`relProdMeasure μ hm.le`, then the full `σ`-algebra `m₀` also satisfies `IsSZFactor`. -/
theorem isSZFactor_top_of_ergodic_relProdMeasure [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hm : IsInvSubSigma m T)
    (hm_sz : IsSZFactor m μ T)
    (herg : Ergodic (Prod.map T T) (relProdMeasure μ hm.le)) :
    IsSZFactor m₀ μ T := by
  rw [isSZFactor_iff]
  intro A hA hA_pos k
  rcases k with _ | _ | d
  · -- k = 0
    have h1 : ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin 0, T^[i.1 * n] ⁻¹' A)) / (N : ℝ) =
          1 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hN).ne'
      simp only [Set.iInter_of_empty, probReal_univ, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      exact div_self hN0
    rw [Filter.liminf_congr h1, liminf_const]; exact zero_lt_one
  · -- k = 1
    have hA_real : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
    have h1 : ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin 1, T^[i.1 * n] ⁻¹' A)) / (N : ℝ) =
          μ.real A := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have ht : ∀ n : ℕ, (⋂ i : Fin 1, T^[i.1 * n] ⁻¹' A) = A := fun n ↦ by ext x; simp
      simp_rw [ht]
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hN).ne'
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact mul_div_cancel_left₀ (μ.real A) hN0
    rw [Filter.liminf_congr h1, liminf_const]; exact hA_real
  · -- k = d + 2 ≥ 2
    let k' : ℕ := d + 2
    let fA : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
    have hfA_meas : Measurable fA := measurable_const.indicator hA
    have hfA_bdd : ∀ x, ‖fA x‖ ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [fA, hx]
    have hfA_int : Integrable fA μ := (integrable_const (1 : ℝ)).indicator hA
    -- Clamp μ[fA | m] to [0, 1] to obtain an m-measurable gA =ᵐ μ[fA | m].
    let gA : Ω → ℝ := fun x ↦ max 0 (min 1 (μ[fA | m] x))
    have hgA_m : Measurable[m] gA :=
      measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
    have hgA_meas : Measurable gA := hgA_m.mono hm.le le_rfl
    have hgA_nn : ∀ x, 0 ≤ gA x := fun x ↦ le_max_left 0 _
    have hgA_le1 : ∀ x, gA x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_left 1 _)
    have hgA_bdd : ∀ x, ‖gA x‖ ≤ 1 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgA_nn x)]; exact hgA_le1 x
    have hgA_ae : gA =ᵐ[μ] μ[fA | m] := by
      have hhi : μ[fA | m] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
        have h1 := condExp_mono (m := m) hfA_int (integrable_const 1)
          (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [fA, hx])
        rwa [condExp_const hm.le] at h1
      have hlo : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fA | m] :=
        condExp_nonneg (m := m)
          (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      filter_upwards [hlo, hhi] with x hxlo hxhi
      have h0x : (0 : ℝ) ≤ μ[fA | m] x := hxlo
      change max 0 (min 1 (μ[fA | m] x)) = μ[fA | m] x
      rw [min_eq_right hxhi, max_eq_right h0x]
    let hA0 : Ω → ℝ := fun x ↦ fA x - gA x
    have hhA0_meas : Measurable hA0 := hfA_meas.sub hgA_meas
    have hhA0_bdd : ∀ x, ‖hA0 x‖ ≤ 1 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hf0 : 0 ≤ fA x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      have hf1 : fA x ≤ 1 := by by_cases hx : x ∈ A <;> simp [fA, hx]
      exact ⟨by linarith [hgA_le1 x], by linarith [hgA_nn x]⟩
    have hhA0_zero : μ[hA0 | m] =ᵐ[μ] 0 := by
      have hgA_int : Integrable gA μ :=
        Integrable.of_bound hgA_meas.aestronglyMeasurable 1 (Eventually.of_forall hgA_bdd)
      have h1 := condExp_sub hfA_int hgA_int m
      have h2 : μ[gA | m] =ᵐ[μ] μ[fA | m] := by
        rw [condExp_of_stronglyMeasurable hm.le hgA_m.stronglyMeasurable hgA_int]
        exact hgA_ae
      filter_upwards [h1, h2] with x hx1 hx2
      change μ[fA - gA | m] x = 0
      rw [hx1, Pi.sub_apply, hx2, sub_self]
    let avgA : ℕ → ℝ := fun N ↦
      (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k', T^[i.1 * n] ⁻¹' A)) / (N : ℝ)
    let avgG : ℕ → ℝ := fun N ↦
      (∑ n ∈ Finset.Icc 1 N, ∫ x, ∏ i : Fin k', gA (T^[i.1 * n] x) ∂μ) / (N : ℝ)
    have hdiff_zero : Tendsto (fun N ↦ avgA N - avgG N) atTop (𝓝 0) := by
      let W : Fin k' → ℕ → Ω → ℝ := fun j n x ↦
        ∏ i : Fin k', (if i < j then fA else if i = j then hA0 else gA) (T^[i.1 * n] x)
      have hW_meas : ∀ j n, Measurable (W j n) := fun j n ↦
        Finset.measurable_prod Finset.univ fun i _ ↦ by
          split_ifs
          · exact hfA_meas.comp (hT.measurable.iterate _)
          · exact hhA0_meas.comp (hT.measurable.iterate _)
          · exact hgA_meas.comp (hT.measurable.iterate _)
      have hW_bdd : ∀ j n x, ‖W j n x‖ ≤ 1 := fun j n x ↦ by
        dsimp only [W]
        have hb : ∀ i : Fin k', ∀ y,
            ‖(if i < j then fA else if i = j then hA0 else gA) y‖ ≤ 1 := fun i y ↦ by
          split_ifs
          · exact hfA_bdd y
          · exact hhA0_bdd y
          · exact hgA_bdd y
        exact (norm_fin_prod_le hb (fun i ↦ T^[i.1 * n] x)).trans_eq (one_pow _)
      have hW_int : ∀ j n, Integrable (W j n) μ := fun j n ↦
        Integrable.of_bound (hW_meas j n).aestronglyMeasurable 1 (Eventually.of_forall (hW_bdd j n))
      have htele_int : ∀ n : ℕ,
          μ.real (⋂ i : Fin k', T^[i.1 * n] ⁻¹' A) -
            ∫ x, ∏ i : Fin k', gA (T^[i.1 * n] x) ∂μ =
            ∑ j : Fin k', ∫ x, W j n x ∂μ := fun n ↦ by
        have hmeas_inter : MeasurableSet (⋂ i : Fin k', T^[i.1 * n] ⁻¹' A) :=
          MeasurableSet.iInter fun i ↦ (hT.measurable.iterate _) hA
        have hind : μ.real (⋂ i : Fin k', T^[i.1 * n] ⁻¹' A) =
            ∫ x, ∏ i : Fin k', fA (T^[i.1 * n] x) ∂μ := by
          have hpt : (⋂ i : Fin k', T^[i.1 * n] ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) =
              fun x ↦ ∏ i : Fin k', fA (T^[i.1 * n] x) := by
            ext x
            by_cases hx : x ∈ ⋂ i : Fin k', T^[i.1 * n] ⁻¹' A
            · rw [Set.indicator_of_mem hx]
              symm; refine Finset.prod_eq_one fun i _ ↦ ?_
              have hi : T^[i.1 * n] x ∈ A := Set.mem_iInter.mp hx i
              exact Set.indicator_of_mem hi _
            · rw [Set.indicator_of_notMem hx]
              simp only [Set.mem_iInter, not_forall] at hx
              rcases hx with ⟨i₀, hi₀⟩
              symm; refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
              have hi₀' : T^[i₀.1 * n] x ∉ A := hi₀
              exact Set.indicator_of_notMem hi₀' _
          rw [← hpt]; simpa [smul_eq_mul, mul_one] using
            (integral_indicator_const (1 : ℝ) hmeas_inter).symm
        have hf_prod_int : Integrable (fun x ↦ ∏ i : Fin k', fA (T^[i.1 * n] x)) μ :=
          Integrable.of_bound
            (Finset.measurable_prod Finset.univ fun i _ ↦
              hfA_meas.comp (hT.measurable.iterate _)).aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦
              (norm_fin_prod_le (fun (_ : Fin k') y ↦ hfA_bdd y)
                (fun i ↦ T^[i.1 * n] x)).trans_eq (one_pow _))
        have hg_prod_int : Integrable (fun x ↦ ∏ i : Fin k', gA (T^[i.1 * n] x)) μ :=
          Integrable.of_bound
            (Finset.measurable_prod Finset.univ fun i _ ↦
              hgA_meas.comp (hT.measurable.iterate _)).aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦
              (norm_fin_prod_le (fun (_ : Fin k') y ↦ hgA_bdd y)
                (fun i ↦ T^[i.1 * n] x)).trans_eq (one_pow _))
        rw [hind, ← integral_sub hf_prod_int hg_prod_int,
          ← integral_finsetSum Finset.univ fun j _ ↦ hW_int j n]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have ht := prod_sub_prod_eq_sum_fin
          (fun i : Fin k' ↦ fA (T^[i.1 * n] x)) (fun i : Fin k' ↦ gA (T^[i.1 * n] x))
        refine ht.trans (Finset.sum_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
        dsimp only [W, hA0]; split_ifs <;> rfl
      have hj_lim : ∀ j : Fin k',
          Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, ∫ x, W j n x ∂μ) / (N : ℝ))
            atTop (𝓝 0) := fun j ↦ by
        by_cases hj0 : j = 0
        · -- j = 0: every factor with i > 0 is m-measurable, so ∫ W 0 n = 0 for all n!
          have h0 : ∀ n : ℕ, ∫ x, W j n x ∂μ = 0 := fun n ↦ by
            let P : Ω → ℝ := fun x ↦ ∏ r : Fin (d + 1), gA (T^[(r.1 + 1) * n] x)
            have hP_m : Measurable[m] P :=
              Finset.measurable_prod Finset.univ fun r _ ↦
                hgA_m.comp (hm.measurable_iterate _)
            have hW0 : ∀ x, W j n x = P x * hA0 x := fun x ↦ by
              dsimp only [W, P]
              rw [hj0, Fin.prod_univ_succ]
              simp only [lt_irrefl, ↓reduceIte, Fin.val_zero, zero_mul, Function.iterate_zero,
                id_eq]
              rw [mul_comm]
              refine congrArg (· * hA0 x) (Finset.prod_congr rfl fun r _ ↦ ?_)
              have hne : r.succ ≠ 0 := Fin.succ_ne_zero r
              have hlt : ¬ (r.succ < 0) := not_lt.mpr (Fin.zero_le _)
              simp only [hlt, hne, ↓reduceIte, Fin.val_succ]
            have hmul_int : Integrable (fun x ↦ P x * hA0 x) μ :=
              (hW_int j n).congr (Eventually.of_forall hW0)
            have hP_sm : StronglyMeasurable[m] P := hP_m.stronglyMeasurable
            have hpull := condExp_mul_of_stronglyMeasurable_left hP_sm hmul_int
              (Integrable.of_bound hhA0_meas.aestronglyMeasurable 1 (Eventually.of_forall hhA0_bdd))
            calc ∫ x, W j n x ∂μ
                = ∫ x, P x * hA0 x ∂μ := integral_congr_ae (Eventually.of_forall hW0)
              _ = ∫ x, μ[fun y ↦ P y * hA0 y | m] x ∂μ := (integral_condExp hm.le).symm
              _ = ∫ x, P x * μ[hA0 | m] x ∂μ := integral_congr_ae hpull
              _ = 0 := by
                  have hz : (fun x ↦ P x * μ[hA0 | m] x) =ᵐ[μ] 0 :=
                    hhA0_zero.mono fun x hx ↦ by simp [hx]
                  rw [integral_congr_ae hz]; simp
          simp_rw [h0, Finset.sum_const_zero, zero_div]
          exact tendsto_const_nhds
        · -- j = r₀.succ with r₀ : Fin (d + 1): apply van der Corput theorem at d + 1.
          let r₀ : Fin (d + 1) := ⟨j.1 - 1, by
            have h1 : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
            have h2 := j.2; omega⟩
          have hr₀_succ : r₀.succ = j := by
            ext; simp only [Fin.val_succ, r₀]
            have h1 : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
            omega
          let fSub : Fin (d + 1) → Ω → ℝ := fun r ↦
            if r < r₀ then fA else if r = r₀ then hA0 else gA
          have hfSub_m : ∀ r, Measurable (fSub r) := fun r ↦ by
            dsimp only [fSub]; split_ifs; exacts [hfA_meas, hhA0_meas, hgA_meas]
          have hfSub_b : ∀ r x, ‖fSub r x‖ ≤ 1 := fun r x ↦ by
            dsimp only [fSub]; split_ifs; exacts [hfA_bdd x, hhA0_bdd x, hgA_bdd x]
          have hfSub_zero : μ[fSub r₀ | m] =ᵐ[μ] 0 := by
            simpa [fSub, lt_irrefl] using hhA0_zero
          have hvdc := tendsto_cesaro_prod_zero_of_ergodic_relProdMeasure (d + 1) (Nat.succ_pos d)
            hT hm herg zero_le_one hfSub_m hfSub_b r₀ hfSub_zero
          have hW_eq : ∀ n x, W j n x =
              fA x * ∏ r : Fin (d + 1), fSub r (T^[(r.1 + 1) * n] x) := fun n x ↦ by
            dsimp only [W]
            rw [← hr₀_succ, Fin.prod_univ_succ]
            simp only [Fin.succ_pos r₀, ↓reduceIte, Fin.val_zero, zero_mul,
              Function.iterate_zero, id_eq]
            congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
            simp [fSub, Fin.succ_lt_succ_iff, Fin.succ_inj]
          have hrange_lim :
              Tendsto
                (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, W j n x ∂μ)
                atTop (𝓝 0) := by
            have hfA_mem : MemLp fA 2 μ :=
              MemLp.of_bound hfA_meas.aestronglyMeasurable 1 (Eventually.of_forall hfA_bdd)
            let fALp : Lp ℝ 2 μ := MemLp.toLp fA hfA_mem
            have hfALp_norm : ‖fALp‖ ≤ 1 := norm_toLp_le_of_bound zero_le_one hfA_mem hfA_bdd
            refine squeeze_zero_norm (fun N ↦ ?_) hvdc
            have hprod_mem : ∀ n,
                MemLp (fun x ↦ ∏ r : Fin (d + 1),
                  fSub r (T^[(r.1 + 1) * n] x)) 2 μ := fun n ↦
              MemLp.of_bound
                (Finset.measurable_prod Finset.univ fun r _ ↦
                  (hfSub_m r).comp (hT.measurable.iterate _)).aestronglyMeasurable
                (1 ^ (d + 1)) (Eventually.of_forall fun x ↦ norm_fin_prod_le hfSub_b _)
            let avgLp : Lp ℝ 2 μ := (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N,
              MemLp.toLp (fun x ↦ ∏ r : Fin (d + 1), fSub r (T^[(r.1 + 1) * n] x)) (hprod_mem n)
            have hinner : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, W j n x ∂μ =
                inner ℝ fALp avgLp := by
              rw [inner_smul_right, inner_sum]
              congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [MemLp.coeFn_toLp hfA_mem, MemLp.coeFn_toLp (hprod_mem n)] with
                x hx1 hx2
              rw [hx1, hx2, RCLike.inner_apply', conj_trivial, hW_eq, mul_comm]
            rw [hinner]
            calc ‖inner ℝ fALp avgLp‖
                ≤ ‖fALp‖ * ‖avgLp‖ := norm_inner_le_norm fALp avgLp
              _ ≤ 1 * ‖avgLp‖ := mul_le_mul_of_nonneg_right hfALp_norm (norm_nonneg _)
              _ = ‖avgLp‖ := one_mul _
          have hshift_zero : Tendsto
              (fun N : ℕ ↦
                (∑ n ∈ Finset.Icc 1 N, ∫ x, W j n x ∂μ) / (N : ℝ) -
                  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, W j n x ∂μ)
              atTop (𝓝 0) := by
            refine squeeze_zero_norm (fun N ↦ ?_)
              (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
            rcases eq_or_ne N 0 with rfl | hN0
            · simp
            · have hN_ge1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
              have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
              have hsum_diff :
                  (∑ n ∈ Finset.Icc 1 N, ∫ x, W j n x ∂μ) -
                    ∑ n ∈ Finset.range N, ∫ x, W j n x ∂μ =
                    (∫ x, W j N x ∂μ) - ∫ x, W j 0 x ∂μ := by
                have h1 : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
                  ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
                have hN_not : N ∉ Finset.Ico 1 N := by simp
                rw [h1, Finset.sum_insert hN_not,
                  Finset.sum_range_eq_add_Ico (fun n ↦ ∫ x, W j n x ∂μ) hN_ge1]
                ring
              rw [div_eq_inv_mul, ← mul_sub, hsum_diff, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (inv_nonneg.mpr hN_pos.le), ← div_eq_inv_mul]
              refine div_le_div_of_nonneg_right ?_ hN_pos.le
              have hb : ∀ n, |∫ x, W j n x ∂μ| ≤ 1 := fun n ↦
                (abs_integral_le_integral_abs).trans <|
                  (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                    (integrable_const 1) (Eventually.of_forall (hW_bdd j n))).trans_eq
                    (by simp [probReal_univ])
              linarith [abs_sub (∫ x, W j N x ∂μ) (∫ x, W j 0 x ∂μ), hb N, hb 0]
          simpa using hshift_zero.add hrange_lim
      have hsum_lim :
          Tendsto
            (fun N : ℕ ↦
              ∑ j : Fin k', (∑ n ∈ Finset.Icc 1 N, ∫ x, W j n x ∂μ) / (N : ℝ))
            atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hj_lim j
      refine hsum_lim.congr fun N ↦ ?_
      dsimp only [avgA, avgG]
      rw [← Finset.sum_div, Finset.sum_comm, ← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ (htele_int n).symm
    -- Lower bound avgG by (a / 2)^k' * avgE where E := {x | a / 2 ≤ gA x} is m-measurable.
    let a : ℝ := μ.real A
    have ha_pos : 0 < a := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
    let E : Set Ω := {x | a / 2 ≤ gA x}
    have hE_m : MeasurableSet[m] E := measurableSet_le measurable_const hgA_m
    have hE_m₀ : MeasurableSet E := hm.le _ hE_m
    have hE_pos : 0 < μ E := by
      have hgA_int : Integrable gA μ :=
        Integrable.of_bound hgA_meas.aestronglyMeasurable 1 (Eventually.of_forall hgA_bdd)
      have hint_gA : ∫ x, gA x ∂μ = a := by
        calc ∫ x, gA x ∂μ = ∫ x, μ[fA | m] x ∂μ := integral_congr_ae hgA_ae
          _ = ∫ x, fA x ∂μ := integral_condExp hm.le
          _ = a := by
              simpa [fA, a, smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hA
      have hsplit := integral_add_compl hE_m₀ hgA_int
      have h1 : ∫ x in E, gA x ∂μ ≤ μ.real E := by
        calc ∫ x in E, gA x ∂μ
            ≤ ∫ _x in E, (1 : ℝ) ∂μ :=
              setIntegral_mono_on hgA_int.integrableOn (integrableOn_const (measure_ne_top μ E))
                hE_m₀ fun x _ ↦ hgA_le1 x
          _ = μ.real E := by simp
      have h2 : ∫ x in Eᶜ, gA x ∂μ ≤ a / 2 := by
        calc ∫ x in Eᶜ, gA x ∂μ
            ≤ ∫ _x in Eᶜ, (a / 2) ∂μ :=
              setIntegral_mono_on hgA_int.integrableOn (integrableOn_const (measure_ne_top μ Eᶜ))
                hE_m₀.compl fun x hx ↦ le_of_not_ge hx
          _ = (a / 2) * μ.real Eᶜ := by simp [mul_comm]
          _ ≤ (a / 2) * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)
          _ = a / 2 := mul_one _
      have hE_real_pos : 0 < μ.real E := by linarith
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      simp [measureReal_def, h0] at hE_real_pos
    let avgE : ℕ → ℝ := fun N ↦
      (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k', T^[i.1 * n] ⁻¹' E)) / (N : ℝ)
    have havgE_le : ∀ N, (a / 2) ^ k' * avgE N ≤ avgG N := fun N ↦ by
      dsimp only [avgE, avgG]
      rw [mul_div_assoc', Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_) (Nat.cast_nonneg N)
      let Sn : Set Ω := ⋂ i : Fin k', T^[i.1 * n] ⁻¹' E
      have hSn : MeasurableSet Sn :=
        MeasurableSet.iInter fun i ↦ (hT.measurable.iterate _) hE_m₀
      have hprod_int : Integrable (fun x ↦ ∏ i : Fin k', gA (T^[i.1 * n] x)) μ :=
        Integrable.of_bound
          (Finset.measurable_prod Finset.univ fun i _ ↦
            hgA_meas.comp (hT.measurable.iterate _)).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦
            (norm_fin_prod_le (fun (_ : Fin k') y ↦ hgA_bdd y)
              (fun i ↦ T^[i.1 * n] x)).trans_eq (one_pow _))
      calc (a / 2) ^ k' * μ.real Sn
          = ∫ _x in Sn, (a / 2) ^ k' ∂μ := by simp [mul_comm]
        _ ≤ ∫ x in Sn, ∏ i : Fin k', gA (T^[i.1 * n] x) ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ Sn))
              hprod_int.integrableOn hSn fun x hx ↦ ?_
            have hx' := Set.mem_iInter.mp hx
            have h0 : ∀ i ∈ (Finset.univ : Finset (Fin k')), (0 : ℝ) ≤ a / 2 :=
              fun _ _ ↦ by positivity
            have hle : ∏ _i : Fin k', (a / 2) ≤ ∏ i : Fin k', gA (T^[i.1 * n] x) :=
              Finset.prod_le_prod₀ h0 fun i _ ↦ hx' i
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
            exact hle
        _ ≤ ∫ x, ∏ i : Fin k', gA (T^[i.1 * n] x) ∂μ :=
            setIntegral_le_integral hprod_int
              (Eventually.of_forall fun x ↦ Finset.prod_nonneg fun _ _ ↦ hgA_nn _)
    have hlimE : 0 < Filter.liminf avgE atTop :=
      (isSZFactor_iff m μ T).mp hm_sz E hE_m hE_pos k'
    let c₀ : ℝ := (a / 2) ^ k' * Filter.liminf avgE atTop
    have hc₀_pos : 0 < c₀ := mul_pos (pow_pos (by positivity) k') hlimE
    have havgE_nn : ∀ N, 0 ≤ avgE N := fun N ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg N)
    have havgA_le1 : ∀ N, avgA N ≤ 1 := fun N ↦ by
      rcases eq_or_ne N 0 with rfl | hN
      · simp [avgA]
      · dsimp only [avgA]
        rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
        exact (Finset.sum_le_sum fun _ _ ↦ measureReal_le_one).trans_eq (by simp [Nat.card_Icc])
    have hlim_ev : ∀ᶠ N in atTop, c₀ / 2 ≤ avgA N := by
      have h1 : ∀ᶠ N in atTop, (3 / 4) * Filter.liminf avgE atTop < avgE N :=
        eventually_lt_of_lt_liminf (by linarith) (isBoundedUnder_of ⟨0, havgE_nn⟩)
      have h2 : ∀ᶠ N in atTop, |avgA N - avgG N| < c₀ / 4 := by
        have ht := Metric.tendsto_atTop.mp hdiff_zero (c₀ / 4) (by positivity)
        exact eventually_atTop.mpr (ht.imp fun M hM N hN ↦ by
          simpa [Real.dist_eq] using hM N hN)
      filter_upwards [h1, h2] with N hE1 hD2
      have hle_G : (3 / 4) * c₀ ≤ avgG N := by
        have hm1 : (a / 2) ^ k' * ((3 / 4) * Filter.liminf avgE atTop) ≤
            (a / 2) ^ k' * avgE N :=
          mul_le_mul_of_nonneg_left hE1.le (pow_nonneg (by positivity) k')
        have heq : (a / 2) ^ k' * ((3 / 4) * Filter.liminf avgE atTop) = (3 / 4) * c₀ := by
          dsimp only [c₀]; ring
        linarith [havgE_le N]
      have hdiff_lb : -(c₀ / 4) < avgA N - avgG N := (abs_lt.mp hD2).1
      linarith
    have hlim_ge : c₀ / 2 ≤ Filter.liminf avgA atTop :=
      le_liminf_of_le (isCoboundedUnder_ge_of_le atTop havgA_le1) (hlim_ev.mono fun _ h ↦ h)
    linarith

end WeakMixingPreservesSZ

end MeasureTheory
