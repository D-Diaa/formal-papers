/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.StatisticalKorovkin.Basic
public import PaperLib.Analysis.SpecificLimits.PowerSeriesMethod

/-!
# Abstract $P$-Statistical Bohman–Korovkin Approximation Theorem

Power-series statistical ($P$-statistical) abstract Bohman–Korovkin approximation theory for
sequences of positive linear operators `C(X, ℝ) →ₚ[ℝ] BoundedFun Y` (relative to an arbitrary map
`π : Y → X`) and `C(X, ℝ) →ₚ[ℝ] C(X, ℝ)` on any nontrivial compact topological space `X`.

## Main declarations

* `PositiveLinearMap.korovkinKernel`: parametrized Korovkin test kernel
  `y ↦ ∑ i, g i x * ψ i y` in `C(X, ℝ)`.
* `PositiveLinearMap.tendstoPStat_korovkinLinearComb`,
  `PositiveLinearMap.tendstoPStat_apply_korovkinKernel`,
  `PositiveLinearMap.exists_hasPDensity_one_bddAbove_opNorm`,
  `PositiveLinearMap.tendstoPStat_diag_of_continuous_prod`: the four abstract $P$-statistical
  Korovkin lemmas for `C(X, ℝ) →ₚ[ℝ] BoundedFun Y`.
* `PositiveLinearMap.tendstoPStat_of_korovkin_boundedFun`: abstract $P$-statistical Korovkin
  theorem for `T : ℕ → C(X, ℝ) →ₚ[ℝ] BoundedFun Y` relative to `π : Y → X`.
* `PositiveLinearMap.tendstoPStat_korovkinLinearComb_continuous`,
  `PositiveLinearMap.tendstoPStat_apply_korovkinKernel_continuous`,
  `PositiveLinearMap.exists_hasPDensity_one_bddAbove_opNorm_continuous`,
  `PositiveLinearMap.tendstoPStat_diag_continuous`,
  `PositiveLinearMap.tendstoPStat_of_korovkin_continuous`: continuous-codomain specializations for
  `T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)`.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology

namespace PositiveLinearMap

section BoundedCodomain

variable {X Y : Type*} [TopologicalSpace X]

/-- The parametrized Korovkin test kernel `y ↦ ∑ i, g i x * ψ i y` in `C(X, ℝ)`. -/
def korovkinKernel {d : ℕ} (ψ g : Fin d → C(X, ℝ)) (x : X) : C(X, ℝ) :=
  ∑ i : Fin d, g i x • ψ i

@[simp, grind =]
theorem korovkinKernel_apply {d : ℕ} (ψ g : Fin d → C(X, ℝ)) (x y : X) :
    korovkinKernel ψ g x y = ∑ i : Fin d, g i x * ψ i y := by
  simp [korovkinKernel, smul_eq_mul]

private lemma exists_pos_korovkinSumKernel [Nontrivial X] {d : ℕ} {ψ g : Fin d → C(X, ℝ)}
    (hq_nonneg : ∀ x y : X, 0 ≤ ∑ i : Fin d, g i x * ψ i y)
    (hq_zero : ∀ x y : X, ∑ i : Fin d, g i x * ψ i y = 0 ↔ y = x) :
    ∃ s t : X, ∃ Z : C(X, ℝ), Z = korovkinKernel ψ g s + korovkinKernel ψ g t ∧
      ∀ y : X, 0 < Z y := by
  obtain ⟨s, t, hst⟩ := exists_pair_ne X
  refine ⟨s, t, korovkinKernel ψ g s + korovkinKernel ψ g t, rfl, fun y ↦ ?_⟩
  have hs0 : 0 ≤ korovkinKernel ψ g s y := by simpa using hq_nonneg s y
  have ht0 : 0 ≤ korovkinKernel ψ g t y := by simpa using hq_nonneg t y
  have hsum0 : 0 ≤ (korovkinKernel ψ g s + korovkinKernel ψ g t) y := add_nonneg hs0 ht0
  refine hsum0.lt_of_ne' fun hzero ↦ hst ?_
  rw [ContinuousMap.add_apply] at hzero
  have hs_eq : korovkinKernel ψ g s y = 0 := by linarith
  have ht_eq : korovkinKernel ψ g t y = 0 := by linarith
  rw [korovkinKernel_apply, hq_zero] at hs_eq ht_eq
  exact hs_eq.symm.trans ht_eq

section CompactDomain

variable [CompactSpace X]

private lemma tendstoPStat_finsetSum_mul_norm {P : PowerSeriesMethod} {d : ℕ}
    {u : Fin d → ℕ → BoundedFun Y} (hu : ∀ i : Fin d, P.TendstoPStat (u i) 0) (w : Fin d → ℝ) :
    P.TendstoPStat (fun j ↦ ∑ i : Fin d, |w i| * ‖u i j‖) 0 := by
  suffices h : ∀ s : Finset (Fin d), P.TendstoPStat (fun j ↦ ∑ i ∈ s, |w i| * ‖u i j‖) 0 from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro ε hε
    exact P.hasPDensity_empty.zero_of_subset fun j hj ↦ by
      simp only [mem_ofPred_eq, dist_self] at hj; linarith
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hterm : P.TendstoPStat (fun j ↦ |w a| * ‖u a j‖) 0 := by
      simpa [smul_eq_mul] using ((PowerSeriesMethod.TendstoPStat.norm_zero_iff _).mp (hu a)).smul
        |w a|
    simpa using hterm.add ih

/-- **Abstract Korovkin Lemma 1**: $P$-statistical convergence on the test functions `ψ i` extends
to every linear combination `∑ i, c i • ψ i`. -/
theorem tendstoPStat_korovkinLinearComb {P : PowerSeriesMethod} {d : ℕ}
    {T : ℕ → C(X, ℝ) →ₚ[ℝ] BoundedFun Y} {π : Y → X} {ψ : Fin d → C(X, ℝ)}
    (hconv : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ T j (ψ i)) (BoundedFun.ofContinuousMapComp π (ψ i)))
    (c : Fin d → ℝ) :
    P.TendstoPStat
      (fun j ↦ T j (∑ i : Fin d, c i • ψ i))
      (BoundedFun.ofContinuousMapComp π (∑ i : Fin d, c i • ψ i)) := by
  rw [PowerSeriesMethod.TendstoPStat.sub_zero_iff, PowerSeriesMethod.TendstoPStat.norm_zero_iff]
  have hconv0 : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ T j (ψ i) - BoundedFun.ofContinuousMapComp π (ψ i)) 0 :=
    fun i ↦ (PowerSeriesMethod.TendstoPStat.sub_zero_iff _ _).mp (hconv i)
  refine PowerSeriesMethod.TendstoPStat.mono_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (tendstoPStat_finsetSum_mul_norm hconv0 c)
  calc
    ‖T j (∑ i, c i • ψ i) - BoundedFun.ofContinuousMapComp π (∑ i, c i • ψ i)‖
        = ‖∑ i : Fin d, c i • (T j (ψ i) - BoundedFun.ofContinuousMapComp π (ψ i))‖ := by
            rw [map_sum, map_sum]
            simp only [map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
    _ ≤ ∑ i : Fin d, |c i| * ‖T j (ψ i) - BoundedFun.ofContinuousMapComp π (ψ i)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs])

/-- **Abstract Korovkin Lemma 2**: If `korovkinKernel ψ g x x = 0` for all `x : X`, then
`sup_{y ∈ Y} |T j (korovkinKernel ψ g (π y)) y|` converges $P$-statistically to `0`. -/
theorem tendstoPStat_apply_korovkinKernel {P : PowerSeriesMethod} {d : ℕ}
    {T : ℕ → C(X, ℝ) →ₚ[ℝ] BoundedFun Y} {π : Y → X} {ψ g : Fin d → C(X, ℝ)}
    (hdiag : ∀ x : X, korovkinKernel ψ g x x = 0)
    (hconv : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ T j (ψ i)) (BoundedFun.ofContinuousMapComp π (ψ i))) :
    P.TendstoPStat
      (fun j ↦ sSup (Set.range fun y : Y ↦ |T j (korovkinKernel ψ g (π y)) y|)) 0 := by
  have hconv0 : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ T j (ψ i) - BoundedFun.ofContinuousMapComp π (ψ i)) 0 :=
    fun i ↦ (PowerSeriesMethod.TendstoPStat.sub_zero_iff _ _).mp (hconv i)
  have hnonneg : ∀ j : ℕ, 0 ≤ sSup (Set.range fun y : Y ↦ |T j (korovkinKernel ψ g (π y)) y|) :=
    fun j ↦ Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)
  have hle : ∀ j : ℕ, sSup (Set.range fun y : Y ↦ |T j (korovkinKernel ψ g (π y)) y|) ≤
      ∑ i : Fin d, |‖g i‖| * ‖T j (ψ i) - BoundedFun.ofContinuousMapComp π (ψ i)‖ := by
    intro j
    refine Real.sSup_le ?_ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
    rintro _ ⟨y, rfl⟩
    have hzero := hdiag (π y)
    rw [korovkinKernel_apply] at hzero
    have heq : T j (korovkinKernel ψ g (π y)) y =
        ∑ i : Fin d, g i (π y) * (T j (ψ i) y - BoundedFun.ofContinuousMapComp π (ψ i) y) := by
      simp only [korovkinKernel, map_sum, map_smul, BoundedFun.coe_sum, BoundedFun.coe_smul,
        BoundedFun.ofContinuousMapComp_apply, mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
    dsimp only
    rw [heq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (norm_nonneg (g i))]
      exact mul_le_mul ((g i).norm_coe_le_norm (π y))
        ((T j (ψ i) - BoundedFun.ofContinuousMapComp π (ψ i)).norm_coe_le_norm y)
        (abs_nonneg _) (norm_nonneg _))
  exact PowerSeriesMethod.TendstoPStat.mono_le hnonneg hle
    (tendstoPStat_finsetSum_mul_norm hconv0 fun i ↦ ‖g i‖)

/-- **Abstract Korovkin Lemma 3**: Under `[Nontrivial X]`, there exists `E ⊆ ℕ` of $P$-density `1`
on which the operator norms `‖(T j).toCLMBoundedFun‖` are uniformly bounded. -/
theorem exists_hasPDensity_one_bddAbove_opNorm [Nontrivial X] {P : PowerSeriesMethod} {d : ℕ}
    {T : ℕ → C(X, ℝ) →ₚ[ℝ] BoundedFun Y} {π : Y → X} {ψ g : Fin d → C(X, ℝ)}
    (hq_nonneg : ∀ x y : X, 0 ≤ ∑ i : Fin d, g i x * ψ i y)
    (hq_zero : ∀ x y : X, ∑ i : Fin d, g i x * ψ i y = 0 ↔ y = x)
    (hconv : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ T j (ψ i)) (BoundedFun.ofContinuousMapComp π (ψ i))) :
    ∃ E : Set ℕ, P.HasPDensity E 1 ∧ ∃ A : ℝ, ∀ j ∈ E, ‖(T j).toCLMBoundedFun‖ ≤ A := by
  obtain ⟨s, t, Z, hZ_eq, hZ_pos⟩ := exists_pos_korovkinSumKernel hq_nonneg hq_zero
  let invZ : C(X, ℝ) := ⟨fun y ↦ (Z y)⁻¹, Continuous.inv₀ Z.continuous fun y ↦ (hZ_pos y).ne'⟩
  have hZ_tend : P.TendstoPStat (fun j ↦ T j Z) (BoundedFun.ofContinuousMapComp π Z) := by
    have hcoeff : Z = ∑ i : Fin d, (g i s + g i t) • ψ i := by
      rw [hZ_eq, korovkinKernel, korovkinKernel, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_smul (g i s) (g i t) (ψ i)).symm
    rw [hcoeff]
    exact tendstoPStat_korovkinLinearComb hconv (fun i ↦ g i s + g i t)
  obtain ⟨E, hE, C, hC⟩ := hZ_tend.exists_hasPDensity_one_bddAbove_norm
  refine ⟨E, hE, ‖invZ‖ * max 0 C, fun j hj ↦ ?_⟩
  rw [opNorm_toCLMBoundedFun]
  have h1_le : (1 : C(X, ℝ)) ≤ ‖invZ‖ • Z := ContinuousMap.le_def.mpr fun y ↦ by
    change 1 ≤ ‖invZ‖ * Z y
    have hinv_le : (Z y)⁻¹ ≤ ‖invZ‖ := invZ.apply_le_norm y
    exact (inv_mul_cancel₀ (hZ_pos y).ne').symm.le.trans
      (mul_le_mul_of_nonneg_right hinv_le (hZ_pos y).le)
  have hTj1 : ‖T j 1‖ ≤ ‖invZ‖ * ‖T j Z‖ :=
    (BoundedFun.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun y ↦ by
      have h0 : 0 ≤ T j 1 y :=
        (T j).map_nonneg (ContinuousMap.le_def.mpr fun _ ↦ zero_le_one) y
      have hle : T j 1 y ≤ T j (‖invZ‖ • Z) y := (T j).monotone h1_le y
      rw [map_smul, BoundedFun.coe_smul] at hle
      rw [abs_of_nonneg h0]
      exact hle.trans (mul_le_mul_of_nonneg_left ((T j Z).apply_le_norm y) (norm_nonneg _))
  exact hTj1.trans (mul_le_mul_of_nonneg_left ((hC j hj).trans (le_max_right 0 C)) (norm_nonneg _))

/-- **Abstract Korovkin Lemma 4**: For any jointly continuous `σ : C(X × X, ℝ)` vanishing on the
diagonal, `sup_{y ∈ Y} |T j (σ.curry (π y)) y|` converges $P$-statistically to `0`. -/
theorem tendstoPStat_diag_of_continuous_prod [Nontrivial X] {P : PowerSeriesMethod} {d : ℕ}
    {T : ℕ → C(X, ℝ) →ₚ[ℝ] BoundedFun Y} {π : Y → X} {ψ g : Fin d → C(X, ℝ)}
    (hq_nonneg : ∀ x y : X, 0 ≤ ∑ i : Fin d, g i x * ψ i y)
    (hq_zero : ∀ x y : X, ∑ i : Fin d, g i x * ψ i y = 0 ↔ y = x)
    (hconv : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ T j (ψ i)) (BoundedFun.ofContinuousMapComp π (ψ i)))
    (σ : C(X × X, ℝ)) (hσ : ∀ x : X, σ (x, x) = 0) :
    P.TendstoPStat (fun j ↦ sSup (Set.range fun y : Y ↦ |T j (σ.curry (π y)) y|)) 0 := by
  obtain ⟨E, hE1, A, hAE⟩ :=
    exists_hasPDensity_one_bddAbove_opNorm hq_nonneg hq_zero hconv
  have hA0 : 0 ≤ A := by
    have hEne : E.Nonempty := by
      by_contra hempty
      have hE_empty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
      exact zero_ne_one ((hE_empty ▸ P.hasPDensity_empty).unique hE1)
    obtain ⟨j₀, hj₀⟩ := hEne
    exact (norm_nonneg _).trans (hAE j₀ hj₀)
  have hQ_lim : P.TendstoPStat
      (fun j ↦ sSup (Set.range fun y : Y ↦ |T j (korovkinKernel ψ g (π y)) y|)) 0 :=
    tendstoPStat_apply_korovkinKernel (fun x ↦ by simp [hq_zero]) hconv
  intro r hr
  let ε : ℝ := r / (2 * (A + 1))
  have hε_pos : 0 < ε := div_pos hr (by positivity)
  have hεA_lt : ε * A < r / 2 := by
    dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  let W : Set (X × X) := {p : X × X | ε ≤ |σ p|}
  have hW_compact : IsCompact W :=
    (isClosed_le continuous_const (continuous_abs.comp σ.continuous)).isCompact
  have hdom : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : X, |σ (x, y)| ≤ ε + M * korovkinKernel ψ g x y := by
    by_cases hW : W.Nonempty
    · let Qfn : X × X → ℝ := fun p ↦ korovkinKernel ψ g p.1 p.2
      have hQ_cont : Continuous Qfn := by
        rw [show Qfn = fun p ↦ ∑ i : Fin d, g i p.1 * ψ i p.2 from
          funext fun p ↦ korovkinKernel_apply ψ g p.1 p.2]
        fun_prop
      obtain ⟨p₀, hp₀W, hp₀_min⟩ := hW_compact.exists_isMinOn hW hQ_cont.continuousOn
      have hp₀_ne : p₀.2 ≠ p₀.1 := by
        intro heq
        have hmem : ε ≤ |σ p₀| := hp₀W
        have hzero : σ p₀ = 0 := by rw [← Prod.eta p₀, heq]; exact hσ p₀.1
        rw [hzero, abs_zero] at hmem; linarith
      have hm_pos : 0 < Qfn p₀ := by
        have h0 : 0 ≤ Qfn p₀ := by
          simpa only [Qfn, korovkinKernel_apply] using hq_nonneg p₀.1 p₀.2
        exact h0.lt_of_ne' fun hzero ↦ hp₀_ne (by
          dsimp only [Qfn] at hzero
          rw [korovkinKernel_apply, hq_zero] at hzero
          exact hzero)
      refine ⟨‖σ‖ / Qfn p₀, div_nonneg (norm_nonneg σ) hm_pos.le, fun x y ↦ ?_⟩
      by_cases hxy : (x, y) ∈ W
      · have hle_norm : |σ (x, y)| ≤ ‖σ‖ := σ.norm_coe_le_norm (x, y)
        have hm_le : Qfn p₀ ≤ korovkinKernel ψ g x y := by simpa [Qfn] using hp₀_min hxy
        have h1 : 1 ≤ korovkinKernel ψ g x y / Qfn p₀ := (one_le_div hm_pos).mpr hm_le
        have hmul : ‖σ‖ ≤ (‖σ‖ / Qfn p₀) * korovkinKernel ψ g x y := by
          calc
            ‖σ‖ = ‖σ‖ * 1 := (mul_one _).symm
            _ ≤ ‖σ‖ * (korovkinKernel ψ g x y / Qfn p₀) :=
                  mul_le_mul_of_nonneg_left h1 (norm_nonneg σ)
            _ = (‖σ‖ / Qfn p₀) * korovkinKernel ψ g x y := by ring
        linarith
      · have hlt : |σ (x, y)| < ε := not_le.mp hxy
        have h0 : 0 ≤ (‖σ‖ / Qfn p₀) * korovkinKernel ψ g x y :=
          mul_nonneg (div_nonneg (norm_nonneg σ) hm_pos.le) (by simpa using hq_nonneg x y)
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hW
      refine ⟨0, le_rfl, fun x y ↦ ?_⟩
      have hnot : (x, y) ∉ W := hW ▸ Set.notMem_empty _
      have hlt : |σ (x, y)| < ε := not_le.mp hnot
      linarith
  obtain ⟨M, hM0, hdom_pt⟩ := hdom
  have hpt : ∀ j : ℕ, sSup (Set.range fun y : Y ↦ |T j (σ.curry (π y)) y|) ≤
      ε * ‖(T j).toCLMBoundedFun‖ +
        M * sSup (Set.range fun y : Y ↦ |T j (korovkinKernel ψ g (π y)) y|) := fun j ↦ by
    have hbdd_Q : BddAbove (Set.range fun y : Y ↦ |T j (korovkinKernel ψ g (π y)) y|) := by
      refine ⟨∑ i : Fin d, ‖g i‖ * ‖T j (ψ i)‖, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only
      rw [korovkinKernel, map_sum, BoundedFun.coe_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [map_smul, BoundedFun.coe_smul, abs_mul]
        exact mul_le_mul ((g i).norm_coe_le_norm (π y)) ((T j (ψ i)).norm_coe_le_norm y)
          (abs_nonneg _) (norm_nonneg _))
    refine Real.sSup_le ?_ (add_nonneg (mul_nonneg hε_pos.le (norm_nonneg _))
      (mul_nonneg hM0 (Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _))))
    rintro _ ⟨y, rfl⟩
    have hdom_y : |σ.curry (π y)| ≤ ε • (1 : C(X, ℝ)) + M • korovkinKernel ψ g (π y) :=
      ContinuousMap.le_def.mpr fun z ↦ by
        simpa [ContinuousMap.abs_apply, smul_eq_mul] using hdom_pt (π y) z
    have hpos_pt : |T j (σ.curry (π y)) y| ≤
        ε * T j 1 y + M * T j (korovkinKernel ψ g (π y)) y := by
      have habs : |T j (σ.curry (π y)) y| ≤ T j |σ.curry (π y)| y := by
        have h1 : T j (σ.curry (π y)) y ≤ T j |σ.curry (π y)| y :=
          (T j).monotone (ContinuousMap.le_def.mpr fun z ↦ by
            simpa [ContinuousMap.abs_apply] using le_abs_self (σ.curry (π y) z)) y
        have h2 : -(T j |σ.curry (π y)| y) ≤ T j (σ.curry (π y)) y := by
          have hneg : T j (-|σ.curry (π y)|) y ≤ T j (σ.curry (π y)) y :=
            (T j).monotone (ContinuousMap.le_def.mpr fun z ↦ by
              simpa [ContinuousMap.abs_apply] using neg_abs_le (σ.curry (π y) z)) y
          simpa using hneg
        exact abs_le.mpr ⟨h2, h1⟩
      have hmon : T j |σ.curry (π y)| y ≤
          T j (ε • (1 : C(X, ℝ)) + M • korovkinKernel ψ g (π y)) y :=
        (T j).monotone hdom_y y
      rw [map_add, map_smul, map_smul] at hmon
      exact habs.trans (by simpa using hmon)
    have hT1 : T j 1 y ≤ ‖(T j).toCLMBoundedFun‖ := by
      rw [opNorm_toCLMBoundedFun]; exact (T j 1).apply_le_norm y
    have hTQ : T j (korovkinKernel ψ g (π y)) y ≤
        sSup (Set.range fun y' : Y ↦ |T j (korovkinKernel ψ g (π y')) y'|) :=
      (le_abs_self _).trans (le_csSup hbdd_Q ⟨y, rfl⟩)
    nlinarith
  have hQ_tail : P.HasPDensity
      {j : ℕ | r / 2 ≤ M * sSup (Set.range fun y : Y ↦ |T j (korovkinKernel ψ g (π y)) y|)} 0 := by
    by_cases hM : M = 0
    · subst hM
      exact P.hasPDensity_empty.zero_of_subset fun j hj ↦ by
        simp only [mem_ofPred_eq, zero_mul] at hj; linarith
    · have hM_pos : 0 < M := hM0.lt_of_ne' hM
      refine (hQ_lim (r / (2 * M)) (by positivity)).zero_of_subset fun j hj ↦ ?_
      simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hj ⊢
      have hnn : 0 ≤ sSup (Set.range fun y : Y ↦ |T j (korovkinKernel ψ g (π y)) y|) :=
        Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)
      rw [abs_of_nonneg hnn]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mpr (by linarith)
  have hEc0 : P.HasPDensity Eᶜ 0 := by simpa using hE1.compl
  refine (hEc0.union_zero hQ_tail).zero_of_subset fun j hj ↦ ?_
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hj
  have hnn : 0 ≤ sSup (Set.range fun y : Y ↦ |T j (σ.curry (π y)) y|) :=
    Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)
  rw [abs_of_nonneg hnn] at hj
  by_cases hjE : j ∈ E
  · refine Or.inr ?_
    have hA_j : ε * ‖(T j).toCLMBoundedFun‖ < r / 2 :=
      (mul_le_mul_of_nonneg_left (hAE j hjE) hε_pos.le).trans_lt hεA_lt
    change r / 2 ≤ M * sSup (Set.range fun y : Y ↦ |T j (korovkinKernel ψ g (π y)) y|)
    linarith [hpt j]
  · exact Or.inl hjE

/-- **Abstract $P$-Statistical Korovkin Theorem (Bounded Codomain)**: Let `X` be nontrivial and
compact, `π : Y → X` any map, and `T : ℕ → C(X, ℝ) →ₚ[ℝ] BoundedFun Y`. If `ψ, g : Fin d → C(X, ℝ)`
form a Korovkin test system (`∑ i, g i x * ψ i y ≥ 0` with equality to `0` iff `y = x`) and
`T j (ψ i) →_{st_P} (ψ i) ∘ π` uniformly on `Y` for every `i`, then `T j f →_{st_P} f ∘ π`
uniformly on `Y` for every `f : C(X, ℝ)`. -/
theorem tendstoPStat_of_korovkin_boundedFun [Nontrivial X] {P : PowerSeriesMethod} {d : ℕ}
    (T : ℕ → C(X, ℝ) →ₚ[ℝ] BoundedFun Y) (π : Y → X) (ψ g : Fin d → C(X, ℝ))
    (hq_nonneg : ∀ x y : X, 0 ≤ ∑ i : Fin d, g i x * ψ i y)
    (hq_zero : ∀ x y : X, ∑ i : Fin d, g i x * ψ i y = 0 ↔ y = x)
    (hconv : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ T j (ψ i)) (BoundedFun.ofContinuousMapComp π (ψ i)))
    (f : C(X, ℝ)) :
    P.TendstoPStat (fun j ↦ T j f) (BoundedFun.ofContinuousMapComp π f) := by
  obtain ⟨s, t, Z, hZ_eq, hZ_pos⟩ := exists_pos_korovkinSumKernel hq_nonneg hq_zero
  let fDivZ : C(X, ℝ) := ⟨fun x ↦ f x / Z x, f.continuous.div Z.continuous fun x ↦ (hZ_pos x).ne'⟩
  let σ : C(X × X, ℝ) :=
    ⟨fun p : X × X ↦ f p.2 - (f p.1 / Z p.1) * Z p.2,
      (f.continuous.comp continuous_snd).sub
        (((f.continuous.comp continuous_fst).div (Z.continuous.comp continuous_fst)
          fun p ↦ (hZ_pos p.1).ne').mul (Z.continuous.comp continuous_snd))⟩
  have hσ_diag : ∀ x : X, σ (x, x) = 0 := fun x ↦ by
    change f x - (f x / Z x) * Z x = 0
    rw [div_mul_cancel₀ _ (hZ_pos x).ne', sub_self]
  have hσ_lim := tendstoPStat_diag_of_continuous_prod hq_nonneg hq_zero hconv σ hσ_diag
  have hZ_lim : P.TendstoPStat (fun j ↦ T j Z - BoundedFun.ofContinuousMapComp π Z) 0 := by
    have hcoeff : Z = ∑ i : Fin d, (g i s + g i t) • ψ i := by
      rw [hZ_eq, korovkinKernel, korovkinKernel, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_smul (g i s) (g i t) (ψ i)).symm
    exact (PowerSeriesMethod.TendstoPStat.sub_zero_iff _ _).mp
      (hcoeff ▸ tendstoPStat_korovkinLinearComb hconv (fun i ↦ g i s + g i t))
  let C : ℝ := max 1 ‖fDivZ‖
  have hC0 : 0 ≤ C := zero_le_one.trans (le_max_left 1 ‖fDivZ‖)
  let err : ℕ → ℝ := fun j ↦
    C * (sSup (Set.range fun y : Y ↦ |T j (σ.curry (π y)) y|) +
      ‖T j Z - BoundedFun.ofContinuousMapComp π Z‖)
  rw [PowerSeriesMethod.TendstoPStat.sub_zero_iff]
  refine PowerSeriesMethod.TendstoPStat.of_norm_le (b := err) (fun j ↦ ?_) ?_
  · have hsup_bdd : BddAbove (Set.range fun y : Y ↦ |T j (σ.curry (π y)) y|) := by
      refine ⟨‖T j 1‖ * ‖σ‖, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hcurry : ‖σ.curry (π y)‖ ≤ ‖σ‖ := (ContinuousMap.norm_le _ (norm_nonneg σ)).mpr fun z ↦
        σ.norm_coe_le_norm (π y, z)
      exact (abs_apply_le_apply_one_mul_norm (T j) (σ.curry (π y)) y).trans
        (mul_le_mul ((T j 1).apply_le_norm y) hcurry (norm_nonneg _) (norm_nonneg _))
    have hsup_nn : 0 ≤ sSup (Set.range fun y : Y ↦ |T j (σ.curry (π y)) y|) :=
      Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)
    refine (BoundedFun.norm_le (mul_nonneg hC0 (add_nonneg hsup_nn (norm_nonneg _)))).mpr
      fun y ↦ ?_
    have hf_eq : f = σ.curry (π y) + (fDivZ (π y)) • Z := ContinuousMap.ext fun z ↦ by
      change f z = (f z - (f (π y) / Z (π y)) * Z z) + (f (π y) / Z (π y)) * Z z
      ring
    have hsplit : T j f y - BoundedFun.ofContinuousMapComp π f y =
        T j (σ.curry (π y)) y +
          fDivZ (π y) * (T j Z y - BoundedFun.ofContinuousMapComp π Z y) := by
      have hdiv_cancel : fDivZ (π y) * Z (π y) = f (π y) := div_mul_cancel₀ _ (hZ_pos (π y)).ne'
      calc
        T j f y - BoundedFun.ofContinuousMapComp π f y
            = T j (σ.curry (π y) + (fDivZ (π y)) • Z) y - f (π y) := by
                rw [← hf_eq, BoundedFun.ofContinuousMapComp_apply]
        _ = T j (σ.curry (π y)) y + fDivZ (π y) * T j Z y - fDivZ (π y) * Z (π y) := by
              rw [map_add, map_smul, BoundedFun.coe_add, BoundedFun.coe_smul, hdiv_cancel]
        _ = T j (σ.curry (π y)) y +
              fDivZ (π y) * (T j Z y - BoundedFun.ofContinuousMapComp π Z y) := by
              rw [BoundedFun.ofContinuousMapComp_apply]; ring
    rw [BoundedFun.coe_sub, hsplit]
    have h1 : |T j (σ.curry (π y)) y| ≤
        sSup (Set.range fun y' : Y ↦ |T j (σ.curry (π y')) y'|) :=
      le_csSup hsup_bdd ⟨y, rfl⟩
    have h2 : |fDivZ (π y) * (T j Z y - BoundedFun.ofContinuousMapComp π Z y)| ≤
        ‖fDivZ‖ * ‖T j Z - BoundedFun.ofContinuousMapComp π Z‖ := by
      rw [abs_mul]
      exact mul_le_mul (fDivZ.norm_coe_le_norm (π y))
        ((T j Z - BoundedFun.ofContinuousMapComp π Z).norm_coe_le_norm y)
        (abs_nonneg _) (norm_nonneg _)
    calc
      |T j (σ.curry (π y)) y + fDivZ (π y) * (T j Z y - BoundedFun.ofContinuousMapComp π Z y)|
          ≤ |T j (σ.curry (π y)) y| +
              |fDivZ (π y) * (T j Z y - BoundedFun.ofContinuousMapComp π Z y)| := abs_add_le _ _
      _ ≤ 1 * sSup (Set.range fun y' : Y ↦ |T j (σ.curry (π y')) y'|) +
            ‖fDivZ‖ * ‖T j Z - BoundedFun.ofContinuousMapComp π Z‖ := by linarith
      _ ≤ C * sSup (Set.range fun y' : Y ↦ |T j (σ.curry (π y')) y'|) +
            C * ‖T j Z - BoundedFun.ofContinuousMapComp π Z‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left 1 ‖fDivZ‖) hsup_nn)
            (mul_le_mul_of_nonneg_right (le_max_right 1 ‖fDivZ‖) (norm_nonneg _))
      _ = err j := by simp only [err, mul_add]
  · have hZ_norm : P.TendstoPStat (fun j ↦ ‖T j Z - BoundedFun.ofContinuousMapComp π Z‖) 0 :=
      (PowerSeriesMethod.TendstoPStat.norm_zero_iff _).mp hZ_lim
    simpa [err, smul_eq_mul] using (hσ_lim.add hZ_norm).smul C

end CompactDomain

end BoundedCodomain

section ContinuousCodomain

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private lemma tendstoPStat_ofContinuousMap_iff {P : PowerSeriesMethod}
    (u : ℕ → C(X, ℝ)) (L : C(X, ℝ)) :
    P.TendstoPStat (fun j ↦ BoundedFun.ofContinuousMap X (u j)) (BoundedFun.ofContinuousMap X L) ↔
      P.TendstoPStat u L := by
  simp [PowerSeriesMethod.tendstoPStat_def, dist_eq_norm, ← map_sub,
    BoundedFun.norm_ofContinuousMap]

/-- Continuous-codomain specialization of Lemma 1 for `T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)`. -/
theorem tendstoPStat_korovkinLinearComb_continuous {P : PowerSeriesMethod} {d : ℕ}
    {T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)} {ψ : Fin d → C(X, ℝ)}
    (hconv : ∀ i : Fin d, P.TendstoPStat (fun j ↦ T j (ψ i)) (ψ i)) (c : Fin d → ℝ) :
    P.TendstoPStat (fun j ↦ T j (∑ i : Fin d, c i • ψ i)) (∑ i : Fin d, c i • ψ i) := by
  have hconv' : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ (BoundedFun.ofContinuousMap X).comp (T j) (ψ i))
        (BoundedFun.ofContinuousMapComp id (ψ i)) := fun i ↦
    (tendstoPStat_ofContinuousMap_iff (fun j ↦ T j (ψ i)) (ψ i)).mpr (hconv i)
  exact (tendstoPStat_ofContinuousMap_iff (fun j ↦ T j (∑ i, c i • ψ i)) _).mp
    (tendstoPStat_korovkinLinearComb (T := fun j ↦ (BoundedFun.ofContinuousMap X).comp (T j))
      hconv' c)

/-- Continuous-codomain specialization of Lemma 2 for `T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)`. -/
theorem tendstoPStat_apply_korovkinKernel_continuous {P : PowerSeriesMethod} {d : ℕ}
    {T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)} {ψ g : Fin d → C(X, ℝ)}
    (hdiag : ∀ x : X, korovkinKernel ψ g x x = 0)
    (hconv : ∀ i : Fin d, P.TendstoPStat (fun j ↦ T j (ψ i)) (ψ i)) :
    P.TendstoPStat
      (fun j ↦ sSup (Set.range fun x : X ↦ |T j (korovkinKernel ψ g x) x|)) 0 := by
  have hconv' : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ (BoundedFun.ofContinuousMap X).comp (T j) (ψ i))
        (BoundedFun.ofContinuousMapComp id (ψ i)) := fun i ↦
    (tendstoPStat_ofContinuousMap_iff (fun j ↦ T j (ψ i)) (ψ i)).mpr (hconv i)
  exact tendstoPStat_apply_korovkinKernel
    (T := fun j ↦ (BoundedFun.ofContinuousMap X).comp (T j)) hdiag hconv'

/-- Continuous-codomain specialization of Lemma 3 for `T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)`. -/
theorem exists_hasPDensity_one_bddAbove_opNorm_continuous [Nontrivial X]
    {P : PowerSeriesMethod} {d : ℕ} {T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)} {ψ g : Fin d → C(X, ℝ)}
    (hq_nonneg : ∀ x y : X, 0 ≤ ∑ i : Fin d, g i x * ψ i y)
    (hq_zero : ∀ x y : X, ∑ i : Fin d, g i x * ψ i y = 0 ↔ y = x)
    (hconv : ∀ i : Fin d, P.TendstoPStat (fun j ↦ T j (ψ i)) (ψ i)) :
    ∃ E : Set ℕ, P.HasPDensity E 1 ∧
      ∃ A : ℝ, ∀ j ∈ E, ‖(T j).toContinuousLinearMapOfCompact‖ ≤ A := by
  have hconv' : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ (BoundedFun.ofContinuousMap X).comp (T j) (ψ i))
        (BoundedFun.ofContinuousMapComp id (ψ i)) := fun i ↦
    (tendstoPStat_ofContinuousMap_iff (fun j ↦ T j (ψ i)) (ψ i)).mpr (hconv i)
  obtain ⟨E, hE, A, hA⟩ := exists_hasPDensity_one_bddAbove_opNorm
    (T := fun j ↦ (BoundedFun.ofContinuousMap X).comp (T j)) hq_nonneg hq_zero hconv'
  refine ⟨E, hE, A, fun j hj ↦ ?_⟩
  have hnorm : ‖(T j).toContinuousLinearMapOfCompact‖ =
      ‖((BoundedFun.ofContinuousMap X).comp (T j)).toCLMBoundedFun‖ := by
    simp [opNorm_toContinuousLinearMapOfCompact, opNorm_toCLMBoundedFun]
  exact hnorm.le.trans (hA j hj)

/-- Continuous-codomain specialization of Lemma 4 for `T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)`. -/
theorem tendstoPStat_diag_continuous [Nontrivial X] {P : PowerSeriesMethod} {d : ℕ}
    {T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)} {ψ g : Fin d → C(X, ℝ)}
    (hq_nonneg : ∀ x y : X, 0 ≤ ∑ i : Fin d, g i x * ψ i y)
    (hq_zero : ∀ x y : X, ∑ i : Fin d, g i x * ψ i y = 0 ↔ y = x)
    (hconv : ∀ i : Fin d, P.TendstoPStat (fun j ↦ T j (ψ i)) (ψ i))
    (σ : C(X × X, ℝ)) (hσ : ∀ x : X, σ (x, x) = 0) :
    P.TendstoPStat (fun j ↦ sSup (Set.range fun x : X ↦ |T j (σ.curry x) x|)) 0 := by
  have hconv' : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ (BoundedFun.ofContinuousMap X).comp (T j) (ψ i))
        (BoundedFun.ofContinuousMapComp id (ψ i)) := fun i ↦
    (tendstoPStat_ofContinuousMap_iff (fun j ↦ T j (ψ i)) (ψ i)).mpr (hconv i)
  exact tendstoPStat_diag_of_continuous_prod
    (T := fun j ↦ (BoundedFun.ofContinuousMap X).comp (T j)) hq_nonneg hq_zero hconv' σ hσ

/-- Continuous-codomain specialization of the abstract $P$-statistical Korovkin theorem for
`T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)`. -/
theorem tendstoPStat_of_korovkin_continuous [Nontrivial X] {P : PowerSeriesMethod} {d : ℕ}
    (T : ℕ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ)) (ψ g : Fin d → C(X, ℝ))
    (hq_nonneg : ∀ x y : X, 0 ≤ ∑ i : Fin d, g i x * ψ i y)
    (hq_zero : ∀ x y : X, ∑ i : Fin d, g i x * ψ i y = 0 ↔ y = x)
    (hconv : ∀ i : Fin d, P.TendstoPStat (fun j ↦ T j (ψ i)) (ψ i))
    (f : C(X, ℝ)) : P.TendstoPStat (fun j ↦ T j f) f := by
  have hconv' : ∀ i : Fin d,
      P.TendstoPStat (fun j ↦ (BoundedFun.ofContinuousMap X).comp (T j) (ψ i))
        (BoundedFun.ofContinuousMapComp id (ψ i)) := fun i ↦
    (tendstoPStat_ofContinuousMap_iff (fun j ↦ T j (ψ i)) (ψ i)).mpr (hconv i)
  exact (tendstoPStat_ofContinuousMap_iff (fun j ↦ T j f) f).mp
    (tendstoPStat_of_korovkin_boundedFun
      (fun j ↦ (BoundedFun.ofContinuousMap X).comp (T j)) id ψ g hq_nonneg hq_zero hconv' f)

end ContinuousCodomain

end PositiveLinearMap
