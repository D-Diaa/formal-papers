/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesPatchDeriv

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Half-Space Trace Interpolation and Stokes Pressure Compactness Bound

This helper module establishes the trace interpolation inequality and Rellich–Kondrachov
compactness `L²` pressure bound used by
`PaperLib.Analysis.EllipticBoundarySystems.StokesPressureCommutator`:

1. `norm_halfSpaceTrace_sq_le`:
   `‖W1p.halfSpaceTrace w‖² ≤ 2 * ‖W1p.value w‖ * ‖W1p.gradient w‖`.
2. `exists_norm_value_stokesPressure_le`: on a connected bounded $C^{k,\gamma}$ ($k \ge 2$) domain,
   for every `δ > 0` there exists `C ≥ 0` such that
   `‖W1p.value p_s‖ ≤ δ * ‖vecRealLaplacianL u‖ + C * ‖sobolevGradL u₁‖`.

## Main declarations

* `TauCeti.PDE.norm_halfSpaceTrace_sq_le`
* `TauCeti.PDE.exists_norm_value_stokesPressure_le`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal

namespace TauCeti.PDE

section TraceAndCompactness

/-- **Half-space trace multiplicative interpolation inequality**: for every `w ∈ W^{1,2}(H)` on
`H = normalHalfSpace 0`,
`‖W1p.halfSpaceTrace w‖² ≤ 2 * ‖W1p.value w‖ * ‖W1p.gradient w‖`. -/
theorem norm_halfSpaceTrace_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w‖ ^ 2 ≤
      2 * ‖W1p.value w‖ * ‖W1p.gradient w‖ := by
  let H := normalHalfSpace (E := E) 0
  let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
  have hibp := setIntegral_halfSpace_product_ibp 0 w w e₀
  rw [show e₀.fst = 1 from rfl, one_mul] at hibp
  let g₀ : Lp ℝ 2 μH := (innerSL ℝ e₀).compLpL 2 μH (W1p.gradient w)
  have hg₀_ae :
      (g₀ : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH] fun x ↦ ⟪e₀, W1p.gradient w x⟫_ℝ :=
    (innerSL ℝ e₀).coeFn_compLpL (W1p.gradient w)
  have htr_sq : ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w‖ ^ 2 =
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs, sq]
  have hvol_eq : ∫ x in (H : Set _),
        (⟪e₀, W1p.gradient w x⟫_ℝ * W1p.value w x +
          W1p.value w x * ⟪e₀, W1p.gradient w x⟫_ℝ) =
      2 * ⟪g₀, W1p.value w⟫_ℝ := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg₀_ae] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]; ring
  have htr_eq : ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w‖ ^ 2 =
      -(2 * ⟪g₀, W1p.value w⟫_ℝ) := by
    rw [htr_sq]; linarith [hibp, hvol_eq]
  have he0_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp [e₀]
  have hg₀_norm : ‖g₀‖ ≤ ‖W1p.gradient w‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hg₀_ae] with x hx
    rw [hx, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm e₀ (W1p.gradient w x)).trans (by rw [he0_norm, one_mul])
  calc ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w‖ ^ 2
      ≤ |-(2 * ⟪g₀, W1p.value w⟫_ℝ)| := by rw [htr_eq]; exact le_abs_self _
    _ = 2 * |⟪g₀, W1p.value w⟫_ℝ| := by rw [abs_neg, abs_mul, abs_of_pos zero_lt_two]
    _ ≤ 2 * (‖g₀‖ * ‖W1p.value w‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm g₀ (W1p.value w)) zero_le_two
    _ ≤ 2 * (‖W1p.gradient w‖ * ‖W1p.value w‖) := by gcongr
    _ = 2 * ‖W1p.value w‖ * ‖W1p.gradient w‖ := by ring

private lemma tendsto_weak_zero_of_bounded_lowerOrder_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : E →L[ℝ] X)
    (hcompact : ∀ (v : ℕ → E) (R : ℝ), (∀ n, ‖v n‖ ≤ R) →
      ∃ (v₀ : E) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun j ↦ toWeakSpace ℝ E (v (φ j))) atTop (𝓝 (toWeakSpace ℝ E v₀)) ∧
        Tendsto (fun j ↦ T (v (φ j))) atTop (𝓝 (T v₀)))
    (hinj : Function.Injective T)
    {u : ℕ → E} {R : ℝ} (hu_bd : ∀ n, ‖u n‖ ≤ R)
    (hTu : Tendsto (fun n ↦ T (u n)) atTop (𝓝 0))
    (L : StrongDual ℝ E) :
    Tendsto (fun n ↦ L (u n)) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hstep : ∀ N : ℕ, ∃ n, N ≤ n ∧ ε ≤ ‖L (u n)‖ := fun N ↦ by
    obtain ⟨n, hn, hdist⟩ := hfreq N
    exact ⟨n, hn, by simpa [dist_zero_right] using hdist⟩
  let φ : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ k ↦ (hstep (k + 1)).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hstep _).choose_spec.1
  have hφ_ge : ∀ j, ε ≤ ‖L (u (φ j))‖ := fun j ↦ by
    cases j <;> exact (hstep _).choose_spec.2
  obtain ⟨v₀, ψ, hψ_mono, hw, hs⟩ :=
    hcompact (fun j ↦ u (φ j)) R (fun j ↦ hu_bd (φ j))
  have hs0 : Tendsto (fun m ↦ T (u (φ (ψ m)))) atTop (𝓝 0) :=
    hTu.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hv₀ : v₀ = 0 := hinj ((tendsto_nhds_unique hs hs0).trans (map_zero T).symm)
  have hL : Tendsto (fun m ↦ L (u (φ (ψ m)))) atTop (𝓝 0) := by
    have h1 := ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip L).tendsto
      (toWeakSpace ℝ E v₀)).comp hw
    change Tendsto (fun m ↦ L (u (φ (ψ m)))) atTop (𝓝 (L v₀)) at h1
    rwa [hv₀, map_zero] at h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
  have hm := hN N le_rfl
  rw [dist_zero_right] at hm
  exact (hm.trans_le (hφ_ge (ψ N))).false

private def piLpSingleWkp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : Fin d) : Wkp volume Ω 2 2 →L[ℝ] SobolevHkVec Ω 2 :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 2 fun j ↦ if j = i then w else 0
      map_add' := fun _ _ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      map_smul' := fun _ _ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj] }
    1 fun w ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg w)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ j : Fin d, ‖if j = i then w else (0 : Wkp volume Ω 2 2)‖ ^ 2) =
          ∑ j : Fin d, if j = i then ‖w‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hsum, Finset.sum_ite_eq' Finset.univ i]; simp

private lemma sum_piLpSingleWkp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevHkVec Ω 2) : u = ∑ i : Fin d, piLpSingleWkp i (u i) := by
  refine PiLp.ext fun j ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hsum : (∑ i : Fin d, piLpSingleWkp i (u i) j) = ∑ i : Fin d, if j = i then u i else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum, Finset.sum_ite_eq Finset.univ j]; simp

private lemma constW1p_zero_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    constW1p hfin 0 = 0 := by
  refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
  rw [norm_constW1p_sq, sq, zero_mul, zero_mul]

private lemma norm_value_le_pw_of_zeroMean {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) {C_pw : ℝ}
    (hpw : ∀ q : W1p volume Ω 2,
      ‖q - constW1p hfin (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x)‖ ≤
        C_pw * ‖W1p.gradient q‖)
    {p : W1p volume Ω 2}
    (hp_mean : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p x = 0) :
    ‖W1p.value p‖ ≤ C_pw * ‖W1p.gradient p‖ := by
  have hpw' := hpw p
  rw [setAverage_eq, hp_mean, smul_zero, constW1p_zero_eq hfin, sub_zero] at hpw'
  exact (W1p.norm_value_le p).trans hpw'

private lemma norm_sobolevGradL_cast_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (hc : 0 ≤ c) (u : SobolevHkVec Ω 2) :
    ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) (c • u))‖ =
      c * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ := by
  have hcast : sobolevHkVecCastLEL (Ω := Ω) (show 1 ≤ 2 by omega) (c • u) =
      c • sobolevHkVecCastLEL (Ω := Ω) (show 1 ≤ 2 by omega) u :=
    (sobolevHkVecCastLEL (Ω := Ω) (show 1 ≤ 2 by omega)).map_smul c u
  have hgrad : sobolevGradL (c • (sobolevHkVecCastLEL (Ω := Ω) (show 1 ≤ 2 by omega) u :
        SobolevH1Vec Ω)) =
      c • sobolevGradL (sobolevHkVecCastLEL (Ω := Ω) (show 1 ≤ 2 by omega) u) :=
    sobolevGradL.map_smul c _
  rw [hcast, hgrad, norm_smul, Real.norm_of_nonneg hc]

private lemma norm_w1p_gradient_firstOrder_le_sobolevGradL {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SobolevHkVec Ω 2) (i : Fin d) :
    ‖W1p.gradient (Wkp.firstOrder 1 (u i))‖ ≤
      ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ := by
  let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u
  have hw : Wkp.firstOrder 1 (u i) = u₁ i := by
    rw [← Wkp.firstOrderL_apply 1 (u i), ← wkpCastLEL_one_eq_firstOrderL 1 (u i)]
    exact (sobolevHkVecCastLEL_apply (show 1 ≤ 2 by omega) u i).symm
  have hsq : ‖W1p.gradient (u₁ i)‖ ^ 2 ≤ ‖sobolevGradL u₁‖ ^ 2 := by
    rw [norm_sobolevGradL_sq_eq]
    exact Finset.single_le_sum (f := fun j ↦ ‖W1p.gradient (u₁ j)‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [hw]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma exists_norm_value_stokesPressure_contradiction {d k : ℕ} {γ : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {δ C_cz C_pw C_p0 R_p : ℝ} (hδ : 0 < δ) (hC_p0 : 0 < C_p0)
    (hpw : ∀ q : W1p volume Ω 2,
      ‖q - constW1p
        (isBoundedLipschitzDomain_iff.mp hΩ.isBoundedLipschitzDomain).1.measure_lt_top
        (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x)‖ ≤
        C_pw * ‖W1p.gradient q‖)
    (hp0 : ∀ w ∈ w1p0Submodule volume Ω 2, ‖W1p.value w‖ ≤ C_p0 * ‖W1p.gradient w‖)
    (u : ℕ → SobolevHkVec Ω 2) (p : ℕ → W1p volume Ω 2)
    (hu_bd : ∀ n, ‖u n‖ ≤ C_cz) (hp_bd : ∀ n, ‖p n‖ ≤ R_p)
    (hu_dir : ∀ n i, HasZeroDirichletTrace (u n i))
    (hp_mean : ∀ n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (p n) x = 0)
    (hp_grad : ∀ n, W1p.gradientL (p n) =
      stokesPressureGradL (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
        hΩ.isBoundedLipschitzDomain (u n))
    (hbad : ∀ n : ℕ, δ + (n : ℝ) *
      ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) (u n))‖ <
        ‖W1p.value (p n)‖) :
    False := by
  have hLip := hΩ.isBoundedLipschitzDomain
  have hC11 := hΩ.isC11Domain hk
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top
  have hgrad_tend : Tendsto (fun n ↦
      ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) (u n))‖) atTop (𝓝 0) := by
    have hle : ∀ n ≥ 1,
        ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) (u n))‖ ≤
          R_p / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h2 : ‖W1p.value (p n)‖ ≤ R_p := (W1p.norm_value_le _).trans (hp_bd n)
      exact (le_div_iff₀ hn_pos).mpr (by linarith [hbad n])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, hle⟩)
  have hlo_tend : ∀ i : Fin d,
      Tendsto (fun n ↦ Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1 (u n i))
        atTop (𝓝 0) := fun i ↦ by
    have hle : ∀ n, ‖Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1 (u n i)‖ ≤
        (C_p0 + 1) * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) (u n))‖ :=
      fun n ↦ by
      let w : W1p volume Ω 2 := Wkp.lowerOrder 1 (u n i)
      have hw_norm :
          ‖Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1 (u n i)‖ = ‖w‖ := by
        rw [Wkp.lowerOrderL_apply]; rfl
      have hw_eq : w = Wkp.firstOrder 1 (u n i) :=
        W1p.ext_value (by rw [Wkp.value_lowerOrder_one, Wkp.value_firstOrder])
      have hw_mem : w ∈ w1p0Submodule volume Ω 2 := by
        rw [hw_eq, ← hasZeroDirichletTrace_iff]; exact hu_dir n i
      have hg_le : ‖W1p.gradient w‖ ≤
          ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) (u n))‖ :=
        hw_eq ▸ norm_w1p_gradient_firstOrder_le_sobolevGradL (u n) i
      rw [hw_norm]
      calc ‖w‖ ≤ ‖W1p.value w‖ + ‖W1p.gradient w‖ :=
            W1p.norm_le_norm_value_add_norm_gradient w
        _ ≤ C_p0 * ‖W1p.gradient w‖ + ‖W1p.gradient w‖ := add_le_add (hp0 w hw_mem) le_rfl
        _ = (C_p0 + 1) * ‖W1p.gradient w‖ := by ring
        _ ≤ (C_p0 + 1) * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) (u n))‖ :=
            mul_le_mul_of_nonneg_left hg_le (by linarith)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hgrad_tend.const_mul (C_p0 + 1))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hle)
  have hcomp1 : ∀ (v : ℕ → Wkp volume Ω 2 2) (R : ℝ), (∀ n, ‖v n‖ ≤ R) →
      ∃ (v₀ : Wkp volume Ω 2 2) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun j ↦ toWeakSpace ℝ _ (v (φ j))) atTop (𝓝 (toWeakSpace ℝ _ v₀)) ∧
        Tendsto (fun j ↦ Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1 (v (φ j)))
          atTop (𝓝 (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1 v₀)) :=
        fun v R hv ↦ by
    obtain ⟨v₀, φ, hφ, hw, hs⟩ :=
      PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_subseq_tendsto_lowerOrder
        hC11 (by norm_num) (by norm_num) 1 hv
    refine ⟨v₀, φ, hφ, hw, ?_⟩
    rw [show (fun j ↦ Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1 (v (φ j))) =
        fun j ↦ Wkp.lowerOrder 1 (v (φ j)) from funext fun j ↦ Wkp.lowerOrderL_apply 1 _,
      show Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1 v₀ =
        Wkp.lowerOrder 1 v₀ from Wkp.lowerOrderL_apply 1 _]
    exact hs
  have hlo_inj : Function.Injective (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1) :=
    fun a b hab ↦ Wkp.ext_lowerOrder 1 ((Wkp.lowerOrderL_apply 1 a).symm.trans
      (hab.trans (Wkp.lowerOrderL_apply 1 b)))
  have hu_weak_zero : ∀ (i : Fin d) (L : StrongDual ℝ (Wkp volume Ω 2 2)),
      Tendsto (fun n ↦ L (u n i)) atTop (𝓝 0) := fun i L ↦
    tendsto_weak_zero_of_bounded_lowerOrder_tendsto_zero
      (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1)
      hcomp1 hlo_inj (fun n ↦ (PiLp.norm_apply_le (u n) i).trans (hu_bd n)) (hlo_tend i) L
  obtain ⟨p_star_raw, φ, hφ_mono, hp_weak_raw, hp_val_raw⟩ :=
    PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_subseq_tendsto_lowerOrder
      hC11 (p := 2) (by norm_num) (by norm_num) 0 hp_bd
  let p_star : W1p volume Ω 2 := p_star_raw
  have hp_val : Tendsto (fun j ↦ W1p.value (p (φ j))) atTop (𝓝 (W1p.value p_star)) := by
    rw [show W1p.value p_star = Wkp.lowerOrder 0 (p_star : Wkp volume Ω 2 1) from
      (Wkp.lowerOrder_zero p_star).symm]
    exact hp_val_raw.congr fun j ↦ Wkp.lowerOrder_zero (p (φ j))
  have hpair_tend :
      Tendsto (fun j ↦ ⟪divGradSubLaplacianL (u (φ j)), W1p.gradientL p_star⟫_ℝ)
      atTop (𝓝 0) := by
    let L_u : Fin d → StrongDual ℝ (Wkp volume Ω 2 2) := fun i ↦
      ((innerSL ℝ (W1p.gradientL p_star)).comp divGradSubLaplacianL).comp (piLpSingleWkp i)
    have hsum_eq : ∀ n : ℕ, ⟪divGradSubLaplacianL (u n), W1p.gradientL p_star⟫_ℝ =
        ∑ i : Fin d, L_u i (u n i) := fun n ↦ by
      conv_lhs => rw [sum_piLpSingleWkp (u n)]
      rw [map_sum divGradSubLaplacianL, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [L_u, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_comm (W1p.gradientL p_star)]
    have hfull : ∀ s : Finset (Fin d),
        Tendsto (fun n ↦ ∑ i ∈ s, L_u i (u n i)) atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simpa [Finset.sum_insert ha] using (hu_weak_zero a (L_u a)).add ih
    exact ((hfull Finset.univ).comp hφ_mono.tendsto_atTop).congr fun j ↦ (hsum_eq (φ j)).symm
  have hp_grad_tend : Tendsto (fun j ↦ ⟪W1p.gradientL (p (φ j)), W1p.gradientL p_star⟫_ℝ)
      atTop (𝓝 ⟪W1p.gradientL p_star, W1p.gradientL p_star⟫_ℝ) := by
    let L_p : StrongDual ℝ (W1p volume Ω 2) :=
      (innerSL ℝ (W1p.gradientL p_star)).comp
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    have h1 := ((WeakBilin.eval_continuous (topDualPairing ℝ (W1p volume Ω 2)).flip L_p).tendsto
      (toWeakSpace ℝ _ p_star)).comp hp_weak_raw
    change Tendsto (fun j ↦ ⟪W1p.gradientL p_star, W1p.gradientL (p (φ j))⟫_ℝ)
      atTop (𝓝 ⟪W1p.gradientL p_star, W1p.gradientL p_star⟫_ℝ) at h1
    simpa only [real_inner_comm (W1p.gradientL p_star)] using h1
  have hnorm_gp0 : ‖W1p.gradientL p_star‖ ^ 2 = 0 := by
    have heq := tendsto_nhds_unique
      (hp_grad_tend.congr fun j ↦ by
        rw [hp_grad (φ j), stokesPressureGradL_apply, inner_gradProjectionL_gradient])
      hpair_tend
    rwa [real_inner_self_eq_norm_sq] at heq
  have hp_star_grad0 : W1p.gradient p_star = 0 := by
    rw [← W1p.gradientL_apply, norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_gp0)]
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  have hp_star_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p_star x = 0 := by
    let oneLp := Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)
    have hint_eq : ∀ q : W1p volume Ω 2,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x =
          ⟪oneLp, W1p.value q⟫_ℝ :=
      fun q ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (1 : ℝ)] with x hx
      have hx1 : oneLp x = 1 := hx
      rw [RCLike.inner_apply, conj_trivial, hx1, mul_one]
    have ht := ((innerSL ℝ oneLp).continuous.tendsto (W1p.value p_star)).comp hp_val
    have ht0 :
        Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (⟪oneLp, W1p.value p_star⟫_ℝ)) :=
      ht.congr fun j ↦ by
        change ⟪oneLp, W1p.value (p (φ j))⟫_ℝ = 0; rw [← hint_eq, hp_mean]
    rw [hint_eq p_star]
    exact tendsto_nhds_unique ht0 tendsto_const_nhds
  have hval_star0 : W1p.value p_star = 0 := by
    have hle := norm_value_le_pw_of_zeroMean hfin hpw hp_star_int
    rw [hp_star_grad0, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa only [hval_star0, norm_zero] using hp_val.norm) δ hδ
  have hj := hN N le_rfl
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hj
  have hnn : 0 ≤ (φ N : ℝ) * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega)
      (u (φ N)))‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  exact (hj.trans (lt_of_le_of_lt (le_add_of_nonneg_right hnn) (hbad (φ N)))).false

private lemma scale_real_ineq {r δ lap c g₁ g₂ v : ℝ} (hr : 0 < r) (hra : r * lap = 1)
    (hg : g₁ = r * g₂) (hbad : δ * lap + c * g₂ < v) :
    δ + c * g₁ < r * v := by
  have h1 : r * (δ * lap + c * g₂) = δ + c * g₁ := by
    calc r * (δ * lap + c * g₂) = δ * (r * lap) + c * (r * g₂) := by ring
      _ = δ + c * g₁ := by rw [hra, mul_one, hg]
  rw [← h1]
  exact mul_lt_mul_of_pos_left hbad hr

private lemma norm_vecRealLaplacianL_pos_of_bad {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {δ C_cz C_pw : ℝ}
    (hcz : ∀ u : SobolevHkVec Ω 2, (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
      ‖u‖ ≤ C_cz * ‖vecRealLaplacianL u‖)
    (hpw : ∀ q : W1p volume Ω 2,
      ‖q - constW1p (isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top
        (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x)‖ ≤
        C_pw * ‖W1p.gradient q‖)
    (n : ℕ) (u₀ : SobolevHkVec Ω 2) (p₀ : W1p volume Ω 2)
    (hu₀_dir : ∀ i : Fin d, HasZeroDirichletTrace (u₀ i))
    (hp₀_mean : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p₀ x = 0)
    (hp₀_grad : W1p.gradientL p₀ = stokesPressureGradL hd hLip u₀)
    (hbad₀ : δ * ‖vecRealLaplacianL u₀‖ +
      (n : ℝ) * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u₀)‖ <
        ‖W1p.value p₀‖) :
    0 < ‖vecRealLaplacianL u₀‖ := by
  by_contra hle
  have h0 : vecRealLaplacianL u₀ = 0 :=
    norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
  have hu_le := hcz u₀ hu₀_dir
  rw [h0, norm_zero, mul_zero] at hu_le
  have hu_zero : u₀ = 0 := norm_eq_zero.mp (le_antisymm hu_le (norm_nonneg _))
  have hgrad0 : W1p.gradient p₀ = 0 := by
    rw [← W1p.gradientL_apply, hp₀_grad, hu_zero, map_zero]
  have hval0 : W1p.value p₀ = 0 := by
    have hle' := norm_value_le_pw_of_zeroMean
      (isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top hpw hp₀_mean
    rw [hgrad0, norm_zero, mul_zero] at hle'
    exact norm_eq_zero.mp (le_antisymm hle' (norm_nonneg _))
  have hsob0 : sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u₀) = 0 := by
    rw [hu_zero, (sobolevHkVecCastLEL (Ω := Ω) (show 1 ≤ 2 by omega)).map_zero]
    exact sobolevGradL.map_zero
  rw [h0, hsob0, norm_zero, norm_zero, hval0, norm_zero, mul_zero, mul_zero, add_zero] at hbad₀
  exact (lt_irrefl (0 : ℝ) hbad₀).elim

private lemma scale_stokes_pair_props {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {δ C_cz C_pw : ℝ} (hC_pw : 0 < C_pw)
    (hcz : ∀ u : SobolevHkVec Ω 2, (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
      ‖u‖ ≤ C_cz * ‖vecRealLaplacianL u‖)
    (hpw : ∀ q : W1p volume Ω 2,
      ‖q - constW1p (isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top
        (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x)‖ ≤
        C_pw * ‖W1p.gradient q‖)
    (n : ℕ) (u₀ : SobolevHkVec Ω 2) (p₀ : W1p volume Ω 2)
    (hu₀_dir : ∀ i : Fin d, HasZeroDirichletTrace (u₀ i))
    (hp₀_mean : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p₀ x = 0)
    (hp₀_grad : W1p.gradientL p₀ = stokesPressureGradL hd hLip u₀)
    (hbad₀ : δ * ‖vecRealLaplacianL u₀‖ +
      (n : ℝ) * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u₀)‖ <
        ‖W1p.value p₀‖)
    (r : ℝ) (hr_eq : r = ‖vecRealLaplacianL u₀‖⁻¹) :
    ‖r • u₀‖ ≤ C_cz ∧
    ‖r • p₀‖ ≤ C_pw * (‖divGradSubLaplacianL (Ω := Ω)‖ * C_cz) ∧
    (∀ i, HasZeroDirichletTrace ((r • u₀) i)) ∧
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (r • p₀) x = 0) ∧
    W1p.gradientL (r • p₀) = stokesPressureGradL hd hLip (r • u₀) ∧
    δ + (n : ℝ) * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) (r • u₀))‖ <
      ‖W1p.value (r • p₀)‖ := by
  have hlap_pos := norm_vecRealLaplacianL_pos_of_bad hd hLip hcz hpw n u₀ p₀
    hu₀_dir hp₀_mean hp₀_grad hbad₀
  have hr_pos : 0 < r := hr_eq ▸ inv_pos.mpr hlap_pos
  have hra : r * ‖vecRealLaplacianL u₀‖ = 1 := by rw [hr_eq, inv_mul_cancel₀ hlap_pos.ne']
  have hu_lap : ‖vecRealLaplacianL (r • u₀)‖ = 1 := by
    rw [vecRealLaplacianL.map_smul, norm_smul, Real.norm_of_nonneg hr_pos.le, hra]
  have hu_dir : ∀ i, HasZeroDirichletTrace ((r • u₀) i) := fun i ↦ by
    rw [hasZeroDirichletTrace_iff]
    change Wkp.firstOrder 1 (r • u₀ i) ∈ w1p0Submodule volume Ω 2
    rw [← Wkp.firstOrderL_apply, (Wkp.firstOrderL 1).map_smul, Wkp.firstOrderL_apply]
    exact Submodule.smul_mem _ _ (hasZeroDirichletTrace_iff.mp (hu₀_dir i))
  have hu_bd : ‖r • u₀‖ ≤ C_cz := by
    simpa only [hu_lap, mul_one] using hcz (r • u₀) hu_dir
  have hp_mean :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (r • p₀) x = 0 := by
    have hv : W1p.value (r • p₀) = r • W1p.value p₀ := by
      rw [← W1p.valueL_apply (r • p₀),
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).map_smul,
        W1p.valueL_apply]
    rw [hv]
    have hae : (r • W1p.value p₀ : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ r * W1p.value p₀ x := Lp.coeFn_smul _ _
    rw [integral_congr_ae hae, integral_const_mul, hp₀_mean, mul_zero]
  have hp_grad : W1p.gradientL (r • p₀) = stokesPressureGradL hd hLip (r • u₀) := by
    rw [W1p.gradientL.map_smul, (stokesPressureGradL hd hLip).map_smul, hp₀_grad]
  have hp_bd : ‖r • p₀‖ ≤ C_pw * (‖divGradSubLaplacianL (Ω := Ω)‖ * C_cz) := by
    have hg_bd :
        ‖W1p.gradient (r • p₀)‖ ≤ ‖divGradSubLaplacianL (Ω := Ω)‖ * C_cz := by
      rw [← W1p.gradientL_apply, hp_grad, stokesPressureGradL_apply]
      exact (norm_gradProjectionL_le hd hLip _).trans
        ((divGradSubLaplacianL.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu_bd (norm_nonneg _)))
    have hpw_full := hpw (r • p₀)
    have havg :
        (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (r • p₀) x) = 0 := by
      rw [setAverage_eq, hp_mean, smul_zero]
    rw [havg, constW1p_zero_eq (isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top,
      sub_zero] at hpw_full
    exact hpw_full.trans (mul_le_mul_of_nonneg_left hg_bd hC_pw.le)
  have hval_n : ‖W1p.value (r • p₀)‖ = r * ‖W1p.value p₀‖ := by
    rw [← W1p.valueL_apply (r • p₀),
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).map_smul,
      W1p.valueL_apply, norm_smul, Real.norm_of_nonneg hr_pos.le]
  have hgrad_n := norm_sobolevGradL_cast_smul r hr_pos.le u₀
  refine ⟨hu_bd, hp_bd, hu_dir, hp_mean, hp_grad, ?_⟩
  rw [hval_n]
  exact scale_real_ineq
    (g₁ := ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) (r • u₀))‖)
    (g₂ := ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u₀)‖)
    hr_pos hra hgrad_n hbad₀

/-- **Compactness `L²` bound on the zero-mean Stokes pressure**: on any connected bounded
$C^{k,\gamma}$ domain (`k ≥ 2`), for every `δ > 0` there exists `C ≥ 0` such that
`‖W1p.value p_s‖ ≤ δ * ‖vecRealLaplacianL u‖ + C * ‖sobolevGradL u₁‖` whenever
`u ∈ H² ∩ H¹₀(Ω; ℝ^d)` and `p_s ∈ W^{1,2}(Ω)` is its zero-mean Stokes pressure. -/
theorem exists_norm_value_stokesPressure_le {d k : ℕ} {γ : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : SobolevHkVec Ω 2) (p_s : W1p volume Ω 2),
        (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p_s x = 0) →
        W1p.gradientL p_s =
          stokesPressureGradL (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
            hΩ.isBoundedLipschitzDomain u →
        ‖W1p.value p_s‖ ≤
          δ * ‖vecRealLaplacianL u‖ +
            C * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ := by
  have hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hLip := hΩ.isBoundedLipschitzDomain
  have hC11 := hΩ.isC11Domain hk
  obtain ⟨C_cz, _, hcz⟩ := exists_w22_norm_le_vecRealLaplacianL_of_hasZeroDirichletTrace hk hΩ
  obtain ⟨C_pw, hC_pw, hpw⟩ := exists_poincare_wirtinger_connected_w1p hd hLip hconn
  obtain ⟨C_p0, hC_p0, hp0⟩ :=
    PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_poincare_w1p0 hC11 (p := 2)
  by_contra hnot
  push Not at hnot
  choose u₀ p₀ hu₀_dir hp₀_mean hp₀_grad hbad using
    fun n : ℕ ↦ hnot (n : ℝ) (Nat.cast_nonneg n)
  have hprops := fun n : ℕ ↦ scale_stokes_pair_props hd hLip hC_pw hcz hpw n (u₀ n) (p₀ n)
    (hu₀_dir n) (hp₀_mean n) (hp₀_grad n) (hbad n) ‖vecRealLaplacianL (u₀ n)‖⁻¹ rfl
  exact exists_norm_value_stokesPressure_contradiction hk hΩ hδ hC_p0 hpw hp0
    (fun n ↦ ‖vecRealLaplacianL (u₀ n)‖⁻¹ • u₀ n)
    (fun n ↦ ‖vecRealLaplacianL (u₀ n)‖⁻¹ • p₀ n)
    (fun n ↦ (hprops n).1) (fun n ↦ (hprops n).2.1) (fun n ↦ (hprops n).2.2.1)
    (fun n ↦ (hprops n).2.2.2.1) (fun n ↦ (hprops n).2.2.2.2.1) (fun n ↦ (hprops n).2.2.2.2.2)

end TraceAndCompactness

section ChartAndHalfSpaceHelpers

private lemma inner_lp_eq_sum_orthonormalBasis {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Fintype ι] {Ω : Opens F} (e : OrthonormalBasis ι ℝ F)
    (f g : Lp F 2 (volume.restrict (Ω : Set F))) :
    ⟪f, g⟫_ℝ = ∑ α : ι,
      ⟪(innerSL ℝ (e α)).compLpL 2 (volume.restrict (Ω : Set F)) f,
        (innerSL ℝ (e α)).compLpL 2 (volume.restrict (Ω : Set F)) g⟫_ℝ := by
  let μ := (volume : Measure F).restrict (Ω : Set F)
  have hpt : ∀ x, ⟪f x, g x⟫_ℝ = ∑ α : ι, ⟪f x, e α⟫_ℝ * ⟪g x, e α⟫_ℝ :=
    fun x ↦ by
    conv_lhs => rw [← e.sum_repr (f x)]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, e.repr_apply_apply,
      real_inner_comm (e α) (f x), real_inner_comm (e α) (g x)]
  have hint : ∀ α : ι, Integrable (fun x ↦ ⟪f x, e α⟫_ℝ * ⟪g x, e α⟫_ℝ) μ :=
    fun α ↦
    ((Lp.memLp ((innerSL ℝ (e α)).compLpL 2 μ f)).integrable_mul
      (Lp.memLp ((innerSL ℝ (e α)).compLpL 2 μ g))).congr <| by
      filter_upwards [(innerSL ℝ (e α)).coeFn_compLpL f,
        (innerSL ℝ (e α)).coeFn_compLpL g] with x hx1 hx2
      rw [Pi.mul_apply, hx1, hx2, innerSL_apply_apply, innerSL_apply_apply,
        real_inner_comm (e α) (f x), real_inner_comm (e α) (g x)]
  have hterm : ∀ α : ι,
      ⟪(innerSL ℝ (e α)).compLpL 2 μ f, (innerSL ℝ (e α)).compLpL 2 μ g⟫_ℝ =
        ∫ x, ⟪f x, e α⟫_ℝ * ⟪g x, e α⟫_ℝ ∂μ := fun α ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(innerSL ℝ (e α)).coeFn_compLpL f,
      (innerSL ℝ (e α)).coeFn_compLpL g] with x hx1 hx2
    rw [hx1, hx2, innerSL_apply_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      real_inner_comm (e α) (f x), real_inner_comm (e α) (g x), mul_comm]
  rw [L2.inner_def, integral_congr_ae (Eventually.of_forall hpt),
    integral_finsetSum Finset.univ fun α _ ↦ hint α]
  exact Finset.sum_congr rfl fun α _ ↦ (hterm α).symm

private lemma innerSL_compLpL_gradient_eq_wkpLineDerivL {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (v : F) (w : W1p (volume : Measure F) Ω 2) :
    (innerSL ℝ v).compLpL 2 (volume.restrict (Ω : Set F)) (W1p.gradient w) =
      Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v (w : Wkp volume Ω 2 1)) := by
  refine Lp.ext ?_
  filter_upwards [(innerSL ℝ v).coeFn_compLpL (W1p.gradient w),
    wkpLineDerivL_zero_ae (Ω := Ω) v (w : Wkp volume Ω 2 1)] with x hx1 hx2
  rw [hx1, Wkp.value_zero, hx2, innerSL_apply_apply, real_inner_comm]

private lemma inner_wkpLineDerivL_zero_one_test_grad {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (w : Wkp (volume : Measure F) Ω 2 2) (v₁ v₂ v₃ : F) (χ : 𝓓(Ω, ℝ)) :
    ⟪Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v₁ (wkpLineDerivL (Ω := Ω) 1 v₂ w)),
      (innerSL ℝ v₃).compLpL 2 (volume.restrict (Ω : Set F))
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 χ))⟫_ℝ =
      ∫ x, (∂_{v₂} (∂_{v₁} (∂_{v₃} χ)) : 𝓓(Ω, ℝ)) x •
        Wkp.value 2 w x ∂volume := by
  let μ := (volume : Measure F).restrict (Ω : Set F)
  let φ := W1p.ofTestFunctionₗ volume Ω 2 χ
  have hgrad_φ : (W1p.gradient φ : _ → _) =ᵐ[μ] _root_.gradient (χ : _ → ℝ) := by
    rw [show φ = W1p.ofTestFunctionₗ volume Ω 2 χ from rfl, W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 χ
  have hpd_φ : ((innerSL ℝ v₃).compLpL 2 μ (W1p.gradient φ) : _ → ℝ) =ᵐ[μ]
      fun x ↦ (∂_{v₃} χ : 𝓓(Ω, ℝ)) x := by
    filter_upwards [(innerSL ℝ v₃).coeFn_compLpL (W1p.gradient φ), hgrad_φ] with x hx1 hx2
    have hdiff : DifferentiableAt ℝ (χ : _ → ℝ) x :=
      (χ.contDiff.differentiable (by simp)).differentiableAt
    rw [hx1, innerSL_apply_apply, hx2, TestFunction.lineDerivOp_apply,
      hdiff.lineDeriv_eq_fderiv, ← inner_gradient_left, real_inner_comm]
  let θ : 𝓓(Ω, ℝ) := ∂_{v₃} χ
  have h1 : ⟪Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v₁ (wkpLineDerivL (Ω := Ω) 1 v₂ w)),
        (innerSL ℝ v₃).compLpL 2 μ (W1p.gradient φ)⟫_ℝ =
      ∫ x, (θ : _ → ℝ) x • Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v₁
        (wkpLineDerivL (Ω := Ω) 1 v₂ w)) x ∂volume := by
    rw [L2.inner_def]
    have hcongr : ∫ x, ⟪Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v₁
          (wkpLineDerivL (Ω := Ω) 1 v₂ w)) x,
          ((innerSL ℝ v₃).compLpL 2 μ (W1p.gradient φ)) x⟫_ℝ ∂μ =
        ∫ x, (θ : _ → ℝ) x • Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v₁
          (wkpLineDerivL (Ω := Ω) 1 v₂ w)) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hpd_φ] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [hcongr]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (θ.tsupport_subset hm)]
  have h2 := (hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) 0 v₁
    (wkpLineDerivL (Ω := Ω) 1 v₂ w)).integral_lineDeriv_smul_eq_neg_integral_smul θ
  simp_rw [← TestFunction.lineDerivOp_apply] at h2
  have h3 := (hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) 1 v₂ w)
    |>.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{v₁} θ)
  simp_rw [← TestFunction.lineDerivOp_apply] at h3
  linarith [h1, h2, h3]

/-- Half-space inner product of `∇(div u)` with `∇q` expanded in the half-space basis. -/
theorem halfSpace_grad_div_inner_eq {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u_tilde : Option ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 2)
    (q : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    let H := normalHalfSpace (E := E) 0
    let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
    let e := halfSpaceBasis b
    ⟪W1p.gradient (∑ β : Option ι,
        Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β))),
        W1p.gradient q⟫_ℝ =
      ∑ α : Option ι, ∑ β : Option ι,
        ⟪Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e α)
            (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β))),
          (innerSL ℝ (e α)).compLpL 2 μH (W1p.gradient q)⟫_ℝ := by
  intro H μH e
  let div_u : W1p volume H 2 :=
    ∑ β : Option ι, Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β))
  rw [inner_lp_eq_sum_orthonormalBasis e (W1p.gradient div_u) (W1p.gradient q)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [innerSL_compLpL_gradient_eq_wkpLineDerivL (e α) div_u]
  have hdiv_sum : (div_u : Wkp volume H 2 1) =
      ∑ β : Option ι, wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β) := by
    refine Wkp.ext 1 ?_
    have h1 : Wkp.value 1 (div_u : Wkp volume H 2 1) = W1p.value div_u := Wkp.value_one _
    have h2 : W1p.value div_u = ∑ β : Option ι,
        Wkp.value 1 (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β)) := by
      rw [show div_u = ∑ β : Option ι,
            Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β)) from rfl,
        ← W1p.valueL_apply, map_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [W1p.valueL_apply, Wkp.value_firstOrder]
    have h3 : Wkp.value 1 (∑ β : Option ι, wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β)) =
        ∑ β : Option ι, Wkp.value 1 (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β)) := by
      rw [← Wkp.valueL_apply, map_sum]
      exact Finset.sum_congr rfl fun β _ ↦ Wkp.valueL_apply 1 _
    exact h1.trans (h2.trans h3.symm)
  rw [hdiv_sum, map_sum, ← Wkp.valueL_apply, map_sum, sum_inner]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [Wkp.valueL_apply]

private lemma halfSpace_stokes_pairing_eq_zero_of_mem_w1p0 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u_tilde : Option ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 2)
    {q₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    (hq₀ : q₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
    let e := halfSpaceBasis b
    (∑ α : Option ι,
      ⟪∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e β)
          (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde α))),
        (innerSL ℝ (e α)).compLpL 2 μH (W1p.gradient q₀)⟫_ℝ) -
      ⟪W1p.gradient (∑ β : Option ι,
          Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β))),
        W1p.gradient q₀⟫_ℝ = 0 := by
  intro H μH e
  let div_u : W1p volume H 2 :=
    ∑ β : Option ι, Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β))
  let L : W1p volume H 2 →L[ℝ] ℝ :=
    (∑ α : Option ι,
      (innerSL ℝ (∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e β)
        (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde α))))).comp
        (((innerSL ℝ (e α)).compLpL 2 μH).comp (W1p.gradientL (mu := volume) (Omega := H)))) -
    (innerSL ℝ (W1p.gradient div_u)).comp (W1p.gradientL (mu := volume) (Omega := H))
  have hL_eval : ∀ q : W1p volume H 2, L q =
      (∑ α : Option ι,
        ⟪∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e β)
            (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde α))),
          (innerSL ℝ (e α)).compLpL 2 μH (W1p.gradient q)⟫_ℝ) -
        ⟪W1p.gradient div_u, W1p.gradient q⟫_ℝ := fun q ↦ by
    simp only [L, sub_apply, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hgq : W1p.gradientL (mu := volume) (Omega := H) (p := 2) q = W1p.gradient q :=
      W1p.gradientL_apply q
    congr 1
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      exact congrArg (⟪_, (innerSL ℝ (e α)).compLpL 2 μH ·⟫_ℝ) hgq
    · rw [hgq]
  have hsub : (w1p0Submodule volume H 2 : Set (W1p volume H 2)) ⊆ {q | L q = 0} :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const) fun χ ↦ by
      change L (W1p.ofTestFunctionₗ volume H 2 χ) = 0
      rw [hL_eval, sub_eq_zero]
      let φ := W1p.ofTestFunctionₗ volume H 2 χ
      have hLHS : ∑ α : Option ι,
            ⟪∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e β)
                (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde α))),
              (innerSL ℝ (e α)).compLpL 2 μH (W1p.gradient φ)⟫_ℝ =
          ∑ α : Option ι, ∑ β : Option ι,
            ∫ x, (∂_{e β} (∂_{e β} (∂_{e α} χ)) : 𝓓(H, ℝ)) x •
              Wkp.value 2 (u_tilde α) x ∂volume :=
        Finset.sum_congr rfl fun α _ ↦ by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun β _ ↦
            inner_wkpLineDerivL_zero_one_test_grad (u_tilde α) (e β) (e β) (e α) χ
      have hRHS : ⟪W1p.gradient div_u, W1p.gradient φ⟫_ℝ =
          ∑ α : Option ι, ∑ β : Option ι,
            ∫ x, (∂_{e β} (∂_{e α} (∂_{e α} χ)) : 𝓓(H, ℝ)) x •
              Wkp.value 2 (u_tilde β) x ∂volume := by
        rw [show div_u = ∑ β : Option ι,
              Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e β) (u_tilde β)) from rfl,
          halfSpace_grad_div_inner_eq b u_tilde φ]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        exact inner_wkpLineDerivL_zero_one_test_grad (u_tilde β) (e α) (e β) (e α) χ
      have hmid :
          (∑ α : Option ι, ∑ β : Option ι,
            ∫ x, (∂_{e β} (∂_{e β} (∂_{e α} χ)) : 𝓓(H, ℝ)) x •
              Wkp.value 2 (u_tilde α) x ∂volume) =
          ∑ α : Option ι, ∑ β : Option ι,
            ∫ x, (∂_{e β} (∂_{e α} (∂_{e α} χ)) : 𝓓(H, ℝ)) x •
              Wkp.value 2 (u_tilde β) x ∂volume := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        rw [TestFunction.lineDerivOp_comm χ (e α) (e β),
          TestFunction.lineDerivOp_comm (∂_{e α} χ) (e α) (e β)]
      exact hLHS.trans (hmid.trans hRHS.symm)
  have h0 := hsub hq₀
  rwa [Set.mem_ofPred_eq, hL_eval q₀] at h0

private lemma norm_value_firstOrder_wkpLineDeriv_le' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {w : F} (hw : ‖w‖ = 1) (v : Wkp (volume : Measure F) Ω 2 2) :
    ‖W1p.value (Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 w v))‖ ≤
      ‖Wkp.firstOrder 1 v‖ := by
  have hle : ‖W1p.value (Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 w v))‖ ≤
      ‖W1p.gradient (Wkp.firstOrder 1 v)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [value_wkpLineDerivL_eq_inner_gradient (Ω := Ω) 1 w v] with x hx
    rw [Wkp.value_firstOrder, hx, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hw, mul_one])
  exact hle.trans (W1p.norm_gradient_le _)

/-- Integrability of `θ(x)^2 * ‖f(x)‖^2` on `Ω` for bounded continuous `θ` and
`f ∈ L²(Ω)`. -/
theorem integrable_theta_sq_mul_norm_sq {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {θ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hθ_cont : Continuous θ) (hθ_bd : ∀ x, |θ x| ≤ M)
    (f : Lp G 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ θ x ^ 2 * ‖f x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine ((Lp.memLp f).norm.integrable_sq.const_mul (M ^ 2)).mono'
    ((hθ_cont.pow 2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).norm.pow 2)) ?_
  filter_upwards with x
  have hb := pow_le_pow_left₀ (abs_nonneg (θ x)) (hθ_bd x) 2
  rw [sq_abs] at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

/-- Measure preservation of the flattened half-space chart pushforward into `chartEpigraph`. -/
theorem chart_pushforward_measurePreserving {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω) :
    MeasurePreserving (fun z ↦ pt.e.symm
      ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _))
      (volume.restrict (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _)) :=
  have hmp_fl :=
    measurePreserving_graphFlattening_symm_halfSpace pt.hchart.lipschitzWith.continuous
  have hmp_g : MeasurePreserving pt.e.symm
      (volume.restrict (normalEpigraph ⟨pt.psiLoc, pt.hchart.lipschitzWith.continuous⟩ : Set _))
      (volume.restrict (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _)) :=
    (coe_normalEpigraph_eq_preimage' pt.hchart.lipschitzWith.continuous) ▸
      pt.e.symm.measurePreserving.restrict_preimage
        (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous).isOpen.measurableSet
  hmp_g.comp hmp_fl

/-- Flattened pullback of `1_Ω * θ * g` belongs to `L²` on the half-space. -/
theorem memLp_chart_theta_mul {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun z ↦ (Ω : Set _).indicator (fun x ↦ pt.θ x * g x)
      (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))) 2
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) := by
  have hg : MemLp (fun x ↦ pt.θ x * g x) 2 (volume.restrict (Ω : Set _)) :=
    ((Lp.memLp g).norm.const_mul pt.mTheta).mono'
      (pt.hθ_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) <| by
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pt.hθ_bd x) (abs_nonneg _)
  exact (((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
    hg).restrict _).comp_measurePreserving (chart_pushforward_measurePreserving pt)

private lemma abs_setIntegral_theta_mul_le {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ψ : Lp ℝ 2 (volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _))) :
    |∫ z in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        (Ω : Set _).indicator (fun x ↦ pt.θ x * g x)
          (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)) *
          ψ z| ≤
      Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * |g x| ^ 2) * ‖ψ‖ := by
  let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  let mL := memLp_chart_theta_mul pt g
  have hint_eq : ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x * g x)
        (pt.e.symm (fl.symm z)) * ψ z = ⟪mL.toLp _, ψ⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mL.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
  have hmL_norm : ‖mL.toLp _‖ = Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * |g x| ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq (mL.toLp _)]
    congr 1
    have h1 : ∫ z in (H : Set _), ‖mL.toLp _ z‖ ^ 2 =
        ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x ^ 2 * |g x| ^ 2)
          (pt.e.symm (fl.symm z)) := by
      refine integral_congr_ae ?_
      filter_upwards [mL.coeFn_toLp] with z hz
      rw [hz, Real.norm_eq_abs]
      by_cases hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _)
      · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, abs_mul, mul_pow, sq_abs]
      · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, abs_zero, zero_pow two_ne_zero]
    have hF0 : ∀ᵐ x ∂volume.restrict (Ω : Set _),
        x ∉ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) →
        pt.θ x ^ 2 * |g x| ^ 2 = 0 := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ hxU
      have hnt : x ∉ tsupport pt.θ := fun hm ↦
        hxU (inter_tsupport_subset_chartEpigraph pt.hchart pt.hθ_supp_cyl ⟨hxΩ, hm⟩)
      rw [image_eq_zero_of_notMem_tsupport hnt, zero_pow two_ne_zero, zero_mul]
    rw [h1, ← setIntegral_omega_eq_halfSpace_of_chart pt.hchart hF0]
  rw [hint_eq, ← hmL_norm]
  exact abs_real_inner_le_norm _ _

/-- Chart-frame component of `Δu` equals the sum of second directional derivatives of
`rotCompL`. -/
theorem innerSL_chartFrame_vecRealLaplacianL {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u : SobolevHkVec Ω 2) (α : Option (Fin (d - 1))) :
    (innerSL ℝ (chartFrame g α)).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (vecRealLaplacianL u) =
      ∑ β : Option (Fin (d - 1)), Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame g β)
        (wkpLineDerivL (Ω := Ω) 1 (chartFrame g β) (rotCompL g α u))) := by
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let c : Fin d → ℝ := fun i ↦ chartFrame g α i
  have hrot_lap : Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 (rotCompL g α u)) =
      (innerSL ℝ (chartFrame g α)).compLpL 2 μΩ (vecRealLaplacianL u) := by
    refine Lp.ext ?_
    have hval : Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 (rotCompL g α u)) =
        ∑ i : Fin d, c i • Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 (u i)) := by
      let T : Wkp volume Ω 2 2 →L[ℝ] Lp ℝ 2 μΩ :=
        (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 0).comp (wkpLaplacianL (Ω := Ω) 0)
      have hT : ∀ v : Wkp volume Ω 2 2,
          T v = Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 v) := fun v ↦ Wkp.valueL_apply 0 _
      rw [← hT (rotCompL g α u), rotCompL_apply, map_sum T]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [T.map_smul, hT (u i)]
    rw [hval]
    have hsum := Lp.coeFn_finsetSum Finset.univ fun i : Fin d ↦
      c i • Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 (u i))
    have hsm := ae_all_iff.2 fun i : Fin d ↦
      Lp.coeFn_smul (c i) (Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 (u i)))
    have hsymm := ae_all_iff.2 fun i : Fin d ↦
      piLpLpEquiv_symm_apply_ae (vecRealLaplacianL u) i
    filter_upwards [hsum, hsm, hsymm,
      (innerSL ℝ (chartFrame g α)).coeFn_compLpL (vecRealLaplacianL u)] with x hx1 hx2 hx3 hcomp
    rw [hx1, Finset.sum_apply, hcomp, innerSL_apply_apply, real_inner_comm,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hx2 i, Pi.smul_apply, smul_eq_mul, ← symm_piLpLpEquiv_vecRealLaplacianL_eq u i, hx3 i,
      mul_comm]
  have hsum_orth := sum_wkpLineDerivL_orthonormalBasis_eq_laplacian (chartFrameBasis g)
    (rotCompL g α u)
  rw [← hrot_lap, ← hsum_orth]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [chartFrameBasis_apply]

/-- Chart-frame component of `∇(div u)` equals the sum of mixed chart-frame derivatives. -/
theorem innerSL_chartFrame_grad_div {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u : SobolevHkVec Ω 2) (α : Option (Fin (d - 1))) :
    (innerSL ℝ (chartFrame g α)).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (W1p.gradient (Wkp.firstOrder 0 (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)))) =
      ∑ β : Option (Fin (d - 1)), Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame g α)
        (wkpLineDerivL (Ω := Ω) 1 (chartFrame g β) (rotCompL g β u))) := by
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let d_div : W1p volume Ω 2 :=
    Wkp.firstOrder 0 (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u))
  have hd_eq : d_div = ∑ β : Option (Fin (d - 1)),
      Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame g β) (rotCompL g β u)) := by
    dsimp only [d_div]
    rw [Wkp.firstOrder_zero]
    exact sobolevDivHkL_eq_sum_rotCompL g u
  let T : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 μΩ :=
    ((innerSL ℝ (chartFrame g α)).compLpL 2 μΩ).comp
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
  have hT : ∀ q : W1p volume Ω 2,
      T q = (innerSL ℝ (chartFrame g α)).compLpL 2 μΩ (W1p.gradient q) := fun q ↦
    congrArg ((innerSL ℝ (chartFrame g α)).compLpL 2 μΩ) (W1p.gradientL_apply q)
  rw [← hT d_div, hd_eq, map_sum T]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  let term := wkpLineDerivL (Ω := Ω) 1 (chartFrame g β) (rotCompL g β u)
  rw [hT (Wkp.firstOrder 0 term),
    innerSL_compLpL_gradient_eq_wkpLineDerivL (chartFrame g α) (Wkp.firstOrder 0 term),
    Wkp.firstOrder_zero term]

/-- Pointwise a.e. Hessian norm bound for rotated vector components `rotCompL g γ u`. -/
theorem norm_sq_iteratedGradient_rotCompL_ae_le {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u : SobolevHkVec Ω 2) (γ : Option (Fin (d - 1))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖Wkp.iteratedGradient 1 (rotCompL g γ u) x‖ ^ 2 ≤
        ∑ i : Fin d, ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2 := by
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let Y := Lp (IteratedGradient (EuclideanSpace ℝ (Fin d)) 1) 2 μΩ
  let T : Wkp volume Ω 2 2 →L[ℝ] Y := Wkp.iteratedGradientL 1
  have hT : ∀ v : Wkp volume Ω 2 2, T v = Wkp.iteratedGradient 1 v := fun v ↦
    Wkp.iteratedGradientL_apply 1 v
  let c : Fin d → ℝ := fun i ↦ chartFrame g γ i
  have heq : T (rotCompL g γ u) = ∑ i : Fin d, T (c i • u i) := by
    rw [rotCompL_apply, map_sum T]
  have hsum := Lp.coeFn_finsetSum Finset.univ fun i : Fin d ↦ T (c i • u i)
  have hsm : ∀ i : Fin d, ∀ᵐ x ∂μΩ, ‖T (c i • u i) x‖ = |c i| * ‖T (u i) x‖ :=
    fun i ↦ by
    rw [T.map_smul]
    filter_upwards [Lp.coeFn_smul (c i) (T (u i))] with x hx
    rw [hx, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  have hcf_sq : ∑ i : Fin d, c i ^ 2 = 1 := by
    have hnorm : ‖chartFrame g γ‖ = 1 := by
      rw [← chartFrameBasis_apply]; exact (chartFrameBasis g).orthonormal.1 γ
    calc ∑ i : Fin d, c i ^ 2
        = ∑ i : Fin d, ‖chartFrame g γ i‖ ^ 2 := by simp [c, Real.norm_eq_abs, sq_abs]
      _ = ‖chartFrame g γ‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
      _ = 1 := by rw [hnorm, one_pow]
  filter_upwards [hsum, ae_all_iff.2 hsm] with x hx1 hx2
  have hle : ‖Wkp.iteratedGradient 1 (rotCompL g γ u) x‖ ≤
      ∑ i : Fin d, |c i| * ‖Wkp.iteratedGradient 1 (u i) x‖ := by
    rw [← hT (rotCompL g γ u), heq, hx1, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [hx2 i, hT (u i)]
  have hsq : ‖Wkp.iteratedGradient 1 (rotCompL g γ u) x‖ ^ 2 ≤
      (∑ i : Fin d, |c i| * ‖Wkp.iteratedGradient 1 (u i) x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin d ↦ |c i|) (fun i : Fin d ↦ ‖Wkp.iteratedGradient 1 (u i) x‖)
  simp_rw [sq_abs] at hcs
  rw [hcf_sq, one_mul] at hcs
  exact hsq.trans hcs

private lemma sqrt_sum_sq_le_of_le_add {ι : Type*} [Fintype ι] {f g : ι → ℝ} {A c : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i + c)
    (hA : ∑ i, g i ^ 2 ≤ A ^ 2) (hA0 : 0 ≤ A) (hc0 : 0 ≤ c) :
    Real.sqrt (∑ i, f i ^ 2) ≤ A + Real.sqrt (Fintype.card ι) * c := by
  let v₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 g
  let v₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ c
  have hv₁ : ‖v₁‖ ≤ A := by
    refine le_of_sq_le_sq ?_ hA0
    rw [EuclideanSpace.norm_sq_eq]
    simpa [v₁, Real.norm_eq_abs, sq_abs] using hA
  have hv₂ : ‖v₂‖ ≤ Real.sqrt (Fintype.card ι) * c := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hc0)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp [v₂, Real.norm_eq_abs, sq_abs]
  have hnorm : Real.sqrt (∑ i, f i ^ 2) ≤ ‖v₁ + v₂‖ := by
    have hsq : ∑ i, f i ^ 2 ≤ ‖v₁ + v₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : 0 ≤ f i ∧ f i ≤ (v₁ + v₂) i := ⟨hf i, hfg i⟩
      calc f i ^ 2 ≤ ((v₁ + v₂) i) ^ 2 := by nlinarith
        _ = ‖(v₁ + v₂) i‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
  exact hnorm.trans ((norm_add_le v₁ v₂).trans (add_le_add hv₁ hv₂))

private lemma single_patch_halfSpace_lap_comp_le {d k : ℕ} {η_s : ℝ}
    (hd : 0 < d) (hk : 2 ≤ k) (hη_s : 0 < η_s) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pt : SmallSlopeChartPatch d k η_s Ω)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_eq : θ_fl = fun z ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hθ_fl_2 : IsBoundedContDiff 2 θ_fl) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    let H : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
      normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    let C_lo := (secondDeriv_patch_error_bound hk hη_s pt hθ_fl_eq hθ_fl_2).choose
    ∀ (u : SobolevHkVec Ω 2) (u_fl : Option (Fin (d - 1)) → Wkp volume H 2 2),
      (∀ γ, ∀ᵐ z ∂(volume : Measure _).restrict (H : Set _),
        Wkp.value 2 (u_fl γ) z = (Ω : Set _).indicator
          (fun x ↦ pt.η₂ x * Wkp.value 2 (rotCompL pt.e γ u) x) (pt.e.symm (fl.symm z))) →
      (∀ γ, ‖Wkp.firstOrder 1 (u_fl γ)‖ ≤
        C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) →
      ∀ (γ : Option (Fin (d - 1))),
        let L_comp := (innerSL ℝ (chartFrame pt.e γ)).compLpL 2 μΩ (vecRealLaplacianL u)
        ‖∑ β : Option (Fin (d - 1)), Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
            (wkpLineDerivL (Ω := H) 1 (e_H β)
              (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl γ))))‖ ≤
          Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * |L_comp x| ^ 2) +
          d * (η_s * (2 + η_s)) * Real.sqrt (∑ i : Fin d,
            ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) +
          d * C_lo * C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ := by
  intro H e_H μΩ fl C_lo u u_fl hu_fl_ae hu_fl_bd γ L_comp
  have hC_lo : 0 ≤ C_lo :=
    (secondDeriv_patch_error_bound hk hη_s pt hθ_fl_eq hθ_fl_2).choose_spec.1
  have hsec := (secondDeriv_patch_error_bound hk hη_s pt hθ_fl_eq hθ_fl_2).choose_spec.2
  let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
    (H : Set _)
  let ψ : Lp ℝ 2 μH := ∑ β : Option (Fin (d - 1)), Wkp.value 0 (wkpLineDerivL (Ω := H) 0
    (e_H β)
    (wkpLineDerivL (Ω := H) 1 (e_H β) (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl γ))))
  change ‖ψ‖ ≤ _
  let A_hess := Real.sqrt (∑ i : Fin d,
    ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2)
  let G_grad := ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖
  by_cases hψ0 : ‖ψ‖ = 0
  · rw [hψ0]
    have := Real.sqrt_nonneg (∫ x in (Ω : Set _), pt.θ x ^ 2 * |L_comp x| ^ 2)
    have := Real.sqrt_nonneg (∑ i : Fin d,
      ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2)
    have := norm_nonneg (sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u))
    positivity
  have hψ_pos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hψ0)
  have hcard : (Fintype.card (Option (Fin (d - 1))) : ℝ) = d := by
    simp only [Fintype.card_option, Fintype.card_fin]
    exact_mod_cast Nat.sub_add_cancel hd
  have hhess_le : Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 *
      ‖Wkp.iteratedGradient 1 (rotCompL pt.e γ u) x‖ ^ 2) ≤ A_hess := by
    refine Real.sqrt_le_sqrt ?_
    have hint_l := integrable_theta_sq_mul_norm_sq pt.hθ_cd.continuous pt.hθ_bd
      (Wkp.iteratedGradient 1 (rotCompL pt.e γ u))
    have hint_r : ∀ i : Fin d, Integrable
        (fun x ↦ pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) μΩ := fun i ↦
      integrable_theta_sq_mul_norm_sq pt.hθ_cd.continuous pt.hθ_bd (Wkp.iteratedGradient 1 (u i))
    have hpt : (fun x ↦ pt.θ x ^ 2 *
          ‖Wkp.iteratedGradient 1 (rotCompL pt.e γ u) x‖ ^ 2) ≤ᵐ[μΩ]
        fun x ↦ ∑ i : Fin d, pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2 := by
      filter_upwards [norm_sq_iteratedGradient_rotCompL_ae_le pt.e u γ] with x hx
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    calc ∫ x in (Ω : Set _),
          pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (rotCompL pt.e γ u) x‖ ^ 2
        ≤ ∫ x in (Ω : Set _),
            ∑ i : Fin d, pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2 :=
          integral_mono_ae hint_l (integrable_finsetSum Finset.univ fun i _ ↦ hint_r i) hpt
      _ = ∑ i : Fin d,
            ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2 :=
          integral_finsetSum Finset.univ fun i _ ↦ hint_r i
  have hg_eq : ∑ β : Option (Fin (d - 1)),
      Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e β)
      (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) (rotCompL pt.e γ u))) = L_comp :=
    (innerSL_chartFrame_vecRealLaplacianL pt.e u γ).symm
  have h_int_sum : ∑ β : Option (Fin (d - 1)),
      (∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x * Wkp.value 0
        (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e β)
          (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) (rotCompL pt.e γ u))) x)
          (pt.e.symm (fl.symm z)) * ψ z) =
      ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x * L_comp x)
        (pt.e.symm (fl.symm z)) * ψ z := by
    have hint_β : ∀ β : Option (Fin (d - 1)), Integrable (fun z ↦
        (Ω : Set _).indicator (fun x ↦ pt.θ x * Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0
          (chartFrame pt.e β) (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β)
            (rotCompL pt.e γ u))) x) (pt.e.symm (fl.symm z)) * ψ z) μH := fun β ↦
      (memLp_chart_theta_mul pt _).integrable_mul (Lp.memLp ψ)
    rw [← integral_finsetSum Finset.univ fun β _ ↦ hint_β β]
    refine integral_congr_ae ?_
    have hcoe := Lp.coeFn_finsetSum Finset.univ fun β : Option (Fin (d - 1)) ↦
      Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e β)
        (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) (rotCompL pt.e γ u)))
    have hpull := (chart_pushforward_measurePreserving pt).quasiMeasurePreserving.ae
      (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hcoe))
    filter_upwards [hpull] with z hz
    by_cases hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _)
    · simp_rw [indicator_of_mem hxΩ]
      rw [← Finset.sum_mul, ← hg_eq, ← Finset.mul_sum, hz hxΩ, Finset.sum_apply]
    · simp [indicator_of_notMem hxΩ]
  have htri : |∑ β : Option (Fin (d - 1)),
        (⟪Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β) (wkpLineDerivL (Ω := H) 1 (e_H β)
            (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl γ)))), ψ⟫_ℝ -
          ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x * Wkp.value 0
            (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e β)
              (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) (rotCompL pt.e γ u))) x)
            (pt.e.symm (fl.symm z)) * ψ z)| ≤
      d * (η_s * (2 + η_s) * A_hess + C_lo * C₁ * G_grad) * ‖ψ‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hbd : ∀ β, _ ≤ (η_s * (2 + η_s) * A_hess + C_lo * C₁ * G_grad) * ‖ψ‖ :=
      fun β ↦ by
      refine (hsec (rotCompL pt.e γ u) (u_fl γ) (hu_fl_ae γ) β β ψ).trans ?_
      refine mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left hhess_le (by positivity))
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hu_fl_bd γ) hC_lo)) (norm_nonneg _)
    refine (Finset.sum_le_sum fun β _ ↦ hbd β).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  rw [Finset.sum_sub_distrib, h_int_sum] at htri
  have hnorm_sq : ‖ψ‖ * ‖ψ‖ ≤
      (Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * |L_comp x| ^ 2) +
      d * (η_s * (2 + η_s)) * A_hess + d * C_lo * C₁ * G_grad) * ‖ψ‖ := by
    rw [← sq, ← real_inner_self_eq_norm_sq]
    conv_lhs =>
      rw [show ψ = ∑ β : Option (Fin (d - 1)), Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
        (wkpLineDerivL (Ω := H) 1 (e_H β) (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl γ))))
        from rfl, sum_inner]
    linarith [(abs_le.mp htri).2, (abs_le.mp (abs_setIntegral_theta_mul_le pt L_comp ψ)).2]
  exact le_of_mul_le_mul_right hnorm_sq hψ_pos

/-- Tangential half-space Laplacian `L²` norm bound on a single small-slope chart patch. -/
theorem single_patch_halfSpace_laplacian_bound {d k : ℕ} {η_s : ℝ}
    (hd : 0 < d) (hk : 2 ≤ k) (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_eq : θ_fl = fun z ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hθ_fl_2 : IsBoundedContDiff 2 θ_fl) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ K_Δ : ℝ, 0 ≤ K_Δ ∧
      let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
      let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
      let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
      ∀ (u : SobolevHkVec Ω 2) (u_fl : Option (Fin (d - 1)) → Wkp volume H 2 2),
        (∀ γ : Option (Fin (d - 1)), ∀ᵐ z ∂(volume : Measure _).restrict (H : Set _),
          Wkp.value 2 (u_fl γ) z = (Ω : Set _).indicator
            (fun x ↦ pt.η₂ x * Wkp.value 2 (rotCompL pt.e γ u) x)
            (pt.e.symm (fl.symm z))) →
        (∀ γ : Option (Fin (d - 1)), ‖Wkp.firstOrder 1 (u_fl γ)‖ ≤
          C₁ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖) →
        Real.sqrt (∑ i : Fin (d - 1),
          ‖∑ β : Option (Fin (d - 1)), Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
            (wkpLineDerivL (Ω := H) 1 (e_H β)
              (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl (some i)))))‖ ^ 2) ≤
          Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2) +
          Real.sqrt d * d * (η_s * (2 + η_s)) * Real.sqrt (∑ i : Fin d,
            ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2) +
          K_Δ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ := by
  let C_lo := (secondDeriv_patch_error_bound hk hη_s pt hθ_fl_eq hθ_fl_2).choose
  have hC_lo : 0 ≤ C_lo :=
    (secondDeriv_patch_error_bound hk hη_s pt hθ_fl_eq hθ_fl_2).choose_spec.1
  refine ⟨Real.sqrt d * d * C_lo * C₁, by positivity, ?_⟩
  intro H e_H fl u u_fl hu_fl_ae hu_fl_bd
  let A_lap := Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2)
  let A_hess := Real.sqrt (∑ i : Fin d,
    ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2)
  let G_grad := ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  let L_comp : Option (Fin (d - 1)) → Lp ℝ 2 μΩ := fun γ ↦
    (innerSL ℝ (chartFrame pt.e γ)).compLpL 2 μΩ (vecRealLaplacianL u)
  let B_i : Option (Fin (d - 1)) → ℝ := fun γ ↦
    Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * |L_comp γ x| ^ 2)
  have hB_sum_le : ∑ i : Fin (d - 1), B_i (some i) ^ 2 ≤ A_lap ^ 2 := by
    have hB_sq : ∀ i : Fin (d - 1), B_i (some i) ^ 2 =
        ∫ x in (Ω : Set _), pt.θ x ^ 2 * |L_comp (some i) x| ^ 2 := fun i ↦
      Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp_rw [hB_sq]
    have hint_i : ∀ i : Fin (d - 1),
        Integrable (fun x ↦ pt.θ x ^ 2 * |L_comp (some i) x| ^ 2) μΩ := fun i ↦
      (integrable_theta_sq_mul_norm_sq pt.hθ_cd.continuous pt.hθ_bd (L_comp (some i))).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i,
      show A_lap ^ 2 = ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2 from
        Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
      (integrable_theta_sq_mul_norm_sq pt.hθ_cd.continuous pt.hθ_bd (vecRealLaplacianL u)) ?_
    filter_upwards [ae_all_iff.2 fun i : Fin (d - 1) ↦ (innerSL ℝ (chartFrame pt.e
        (some i))).coeFn_compLpL (μ := μΩ) (vecRealLaplacianL u)] with x hx
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hterm : ∀ i : Fin (d - 1), |L_comp (some i) x| ^ 2 =
        ⟪vecRealLaplacianL u x, chartFrame pt.e (some i)⟫_ℝ ^ 2 := fun i ↦ by
      rw [show L_comp (some i) x = _ from hx i, innerSL_apply_apply, real_inner_comm, sq_abs]
    simp_rw [hterm]
    have hb_eq :
        ∑ α : Option (Fin (d - 1)), ⟪vecRealLaplacianL u x, chartFrame pt.e α⟫_ℝ ^ 2 =
        ‖vecRealLaplacianL u x‖ ^ 2 := by
      simpa only [chartFrameBasis_apply, real_inner_comm] using
        (chartFrameBasis pt.e).sum_sq_inner_right (vecRealLaplacianL u x)
    rw [← hb_eq, Fintype.sum_option]; exact le_add_of_nonneg_left (sq_nonneg _)
  let c_err : ℝ := d * (η_s * (2 + η_s)) * A_hess + d * C_lo * C₁ * G_grad
  have hc_nn : 0 ≤ c_err := by
    have := Real.sqrt_nonneg (∑ i : Fin d,
      ∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2)
    have := norm_nonneg (sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u))
    dsimp only [c_err]; positivity
  have hmain := sqrt_sum_sq_le_of_le_add (ι := Fin (d - 1))
    (f := fun i ↦ ‖∑ β : Option (Fin (d - 1)), Wkp.value 0 (wkpLineDerivL (Ω := H) 0
      (e_H β) (wkpLineDerivL (Ω := H) 1 (e_H β)
        (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 (u_fl (some i)))))‖)
    (g := fun i ↦ B_i (some i)) (A := A_lap) (c := c_err) (fun _ ↦ norm_nonneg _)
    (fun i ↦ (single_patch_halfSpace_lap_comp_le hd hk hη_s pt hθ_fl_eq hθ_fl_2 hC₁ u u_fl
      hu_fl_ae hu_fl_bd (some i)).trans_eq (by dsimp only [c_err]; ring))
    hB_sum_le (Real.sqrt_nonneg _) hc_nn
  have h1 : Real.sqrt (Fintype.card (Fin (d - 1))) * c_err ≤ Real.sqrt d * c_err :=
    mul_le_mul_of_nonneg_right
      (by rw [Fintype.card_fin]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d 1)) hc_nn
  have h2 : A_lap + Real.sqrt d * c_err =
      A_lap + Real.sqrt d * d * (η_s * (2 + η_s)) * A_hess +
        Real.sqrt d * d * C_lo * C₁ * G_grad := by dsimp only [c_err]; ring
  linarith [hmain, h1, h2]

private lemma sum_tangential_compLpL_norm_sq_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (htan : ∫ z in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      ‖(W1p.gradient w z).snd‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖W1p.gradient w‖ ^ 2) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
    let e := halfSpaceBasis b
    ∑ i : ι, ‖(innerSL ℝ (e (some i))).compLpL 2 μH (W1p.gradient w)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖W1p.gradient w‖ ^ 2 := by
  intro H μH e
  have hae : ∀ i : ι,
      (fun z ↦ ‖((innerSL ℝ (e (some i))).compLpL 2 μH (W1p.gradient w)) z‖ ^ 2)
      =ᵐ[μH] fun z ↦ ⟪b i, (W1p.gradient w z).snd⟫_ℝ ^ 2 := fun i ↦ by
    filter_upwards [(innerSL ℝ (e (some i))).coeFn_compLpL (W1p.gradient w)] with z hz
    rw [hz, innerSL_apply_apply, halfSpaceBasis_some b i, WithLp.prod_inner_apply,
      WithLp.ofLp_toLp, inner_zero_left, zero_add, Real.norm_eq_abs, sq_abs]
    rfl
  have hnorm : ∀ i : ι, ‖(innerSL ℝ (e (some i))).compLpL 2 μH (W1p.gradient w)‖ ^ 2 =
      ∫ z in (H : Set _), ⟪b i, (W1p.gradient w z).snd⟫_ℝ ^ 2 := fun i ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hae i)
  have hint : ∀ i : ι, Integrable (fun z ↦ ⟪b i, (W1p.gradient w z).snd⟫_ℝ ^ 2) μH :=
    fun i ↦
    (((innerSL ℝ (e (some i))).compLpL 2 μH (W1p.gradient w) |>
      Lp.memLp).norm.integrable_sq).congr
      (hae i)
  simp_rw [hnorm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  exact (le_of_eq (integral_congr_ae (Eventually.of_forall fun z ↦ b.sum_sq_inner_right _))).trans
    htan

/-- Half-space Stokes pairing bound with `1 / √2` tangential gain from the `W^{1,2}_0` split. -/
theorem halfSpace_stokes_pairing_bound {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u_tilde : Option ι →
      Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 2)
    {A_lap_err K_Δ G_grad C₁ : ℝ} (hA : 0 ≤ A_lap_err) (hK : 0 ≤ K_Δ)
    (hG : 0 ≤ G_grad) (hC₁ : 0 ≤ C₁)
    (hu_w1p0 : ∀ γ, Wkp.firstOrder 1 (u_tilde γ) ∈
      w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    (hu_bd : ∀ γ, ‖Wkp.firstOrder 1 (u_tilde γ)‖ ≤ C₁ * G_grad)
    (hlap : Real.sqrt (∑ i : ι, ‖∑ β : Option ι, Wkp.value 0
        (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) 0 (halfSpaceBasis b β)
          (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) 1 (halfSpaceBasis b β)
            (u_tilde (some i))))‖ ^ 2) ≤
      A_lap_err + K_Δ * G_grad)
    (q q₀ q_perp : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hq₀ : q₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    (hq_sum : q = q₀ + q_perp)
    (horth : ∀ ψ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2,
      1 ^ 2 * ⟪W1p.value q_perp, W1p.value ψ⟫_ℝ +
        ⟪W1p.gradient q_perp, W1p.gradient ψ⟫_ℝ = 0)
    (htan : ∫ z in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      ‖(W1p.gradient q_perp z).snd‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖W1p.gradient q_perp‖ ^ 2)
    (hqp_le : ‖W1p.value q_perp‖ ^ 2 + ‖W1p.gradient q_perp‖ ^ 2 ≤
      ‖W1p.value q‖ ^ 2 + ‖W1p.gradient q‖ ^ 2) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
    let e_H := halfSpaceBasis b
    |(∑ α : Option ι, ⟪∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
          (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde α))),
          (innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q)⟫_ℝ) -
        ⟪W1p.gradient (∑ β : Option ι,
            Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde β))),
          W1p.gradient q⟫_ℝ| ≤
      ((1 / Real.sqrt 2) * A_lap_err +
        ((1 / Real.sqrt 2) * K_Δ + Fintype.card ι * C₁) * G_grad) *
        (‖W1p.gradient q‖ + ‖W1p.value q‖) := by
  intro H μH e_H
  let div_H : W1p volume H 2 :=
    ∑ β : Option ι, Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde β))
  have hgrad_split : W1p.gradient q = W1p.gradient q₀ + W1p.gradient q_perp := by
    rw [hq_sum, ← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
  have hL_split : (∑ α : Option ι, ⟪∑ β : Option ι,
        Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
          (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde α))),
        (innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q)⟫_ℝ) -
      ⟪W1p.gradient div_H, W1p.gradient q⟫_ℝ =
      ((∑ α : Option ι, ⟪∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
          (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde α))),
        (innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_perp)⟫_ℝ) -
      ⟪W1p.gradient div_H, W1p.gradient q_perp⟫_ℝ) := by
    have h0 := halfSpace_stokes_pairing_eq_zero_of_mem_w1p0 b u_tilde hq₀
    simp only [hgrad_split, map_add, inner_add_right, Finset.sum_add_distrib]
    linarith [h0]
  obtain ⟨hmem_tan, hcancel⟩ := halfSpace_inner_divGradSubLaplacian_gradient_eq b
    (hu_w1p0 none) (fun i ↦ hu_w1p0 (some i)) q_perp
  rw [Fintype.sum_option] at hcancel
  have heq_cancel : (∑ α : Option ι, ⟪∑ β : Option ι,
        Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
          (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde α))),
        (innerSL ℝ (e_H α)).compLpL 2 μH (W1p.gradient q_perp)⟫_ℝ) -
      ⟪W1p.gradient div_H, W1p.gradient q_perp⟫_ℝ =
      (∑ i : ι, ⟪∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
          (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde (some i)))),
        (innerSL ℝ (e_H (some i))).compLpL 2 μH (W1p.gradient q_perp)⟫_ℝ) +
      ⟪W1p.value q_perp, W1p.value (∑ i : ι,
        Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H (some i)) (u_tilde (some i))))⟫_ℝ := by
    have hdiv_opt : div_H = Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H none) (u_tilde none)) +
        ∑ i : ι, Wkp.firstOrder 0
          (wkpLineDerivL (Ω := H) 1 (e_H (some i)) (u_tilde (some i))) :=
      Fintype.sum_option _
    have ho := horth _ hmem_tan
    rw [one_pow, one_mul] at ho
    have ho' : ⟪W1p.gradient (∑ i : ι, Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1
          (e_H (some i)) (u_tilde (some i)))), W1p.gradient q_perp⟫_ℝ =
        -⟪W1p.value q_perp, W1p.value (∑ i : ι, Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1
          (e_H (some i)) (u_tilde (some i))))⟫_ℝ := by
      rw [real_inner_comm]; linarith
    have hsum_none : (∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
          (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde none)))) =
        Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H none)
          (wkpLineDerivL (Ω := H) 1 (e_H none) (u_tilde none))) +
        ∑ i : ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H (some i))
          (wkpLineDerivL (Ω := H) 1 (e_H (some i)) (u_tilde none))) :=
      Fintype.sum_option _
    rw [Fintype.sum_option, hsum_none, hdiv_opt]
    dsimp only [H, μH, e_H] at hcancel ho' ⊢
    rw [hcancel, ho']; ring
  rw [hL_split, heq_cancel]
  have htan_bd : |∑ i : ι, ⟪∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
          (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde (some i)))),
        (innerSL ℝ (e_H (some i))).compLpL 2 μH (W1p.gradient q_perp)⟫_ℝ| ≤
      (A_lap_err + K_Δ * G_grad) * ((1 / Real.sqrt 2) * ‖W1p.gradient q_perp‖) := by
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i ↦ ‖∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
        (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde (some i))))‖)
      (fun i ↦ ‖(innerSL ℝ (e_H (some i))).compLpL 2 μH (W1p.gradient q_perp)‖)
    have hcs : ∑ i : ι, ‖∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H β)
            (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde (some i))))‖ *
          ‖(innerSL ℝ (e_H (some i))).compLpL 2 μH (W1p.gradient q_perp)‖ ≤
        Real.sqrt (∑ i : ι, ‖∑ β : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0
          (e_H β) (wkpLineDerivL (Ω := H) 1 (e_H β) (u_tilde (some i))))‖ ^ 2) *
        Real.sqrt (∑ i : ι, ‖(innerSL ℝ (e_H (some i))).compLpL 2 μH
          (W1p.gradient q_perp)‖ ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs_sq
    have hq_sqrt : Real.sqrt (∑ i : ι, ‖(innerSL ℝ (e_H (some i))).compLpL 2 μH
          (W1p.gradient q_perp)‖ ^ 2) ≤ (1 / Real.sqrt 2) * ‖W1p.gradient q_perp‖ := by
      refine (Real.sqrt_le_sqrt (sum_tangential_compLpL_norm_sq_le b q_perp htan)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div zero_le_one,
        Real.sqrt_one]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      abs_real_inner_le_norm _ _)).trans (hcs.trans (mul_le_mul hlap hq_sqrt
        (Real.sqrt_nonneg _) (by positivity)))
  have hval_bd : |⟪W1p.value q_perp, W1p.value (∑ i : ι,
        Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H (some i)) (u_tilde (some i))))⟫_ℝ| ≤
      (Fintype.card ι : ℝ) * C₁ * G_grad * ‖W1p.value q_perp‖ := by
    have hdiv_norm : ‖W1p.value (∑ i : ι,
          Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H (some i)) (u_tilde (some i))))‖ ≤
        (Fintype.card ι : ℝ) * C₁ * G_grad := by
      rw [← W1p.valueL_apply, map_sum]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ : ι ↦ C₁ * G_grad) fun i _ ↦ ?_).trans_eq ?_)
      · rw [W1p.valueL_apply]
        exact (norm_value_firstOrder_wkpLineDeriv_le' (e_H.orthonormal.1 (some i)) _).trans
          (hu_bd (some i))
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (by
      calc ‖W1p.value q_perp‖ * ‖W1p.value _‖ ≤
            ‖W1p.value q_perp‖ * ((Fintype.card ι : ℝ) * C₁ * G_grad) :=
            mul_le_mul_of_nonneg_left hdiv_norm (norm_nonneg _)
        _ = (Fintype.card ι : ℝ) * C₁ * G_grad * ‖W1p.value q_perp‖ := by ring)
  have hsum_sq : (‖W1p.gradient q‖ + ‖W1p.value q‖) ^ 2 =
      ‖W1p.gradient q‖ ^ 2 + ‖W1p.value q‖ ^ 2 +
        2 * (‖W1p.gradient q‖ * ‖W1p.value q‖) := by
    ring
  have hmul_nn : 0 ≤ ‖W1p.gradient q‖ * ‖W1p.value q‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgp_le : ‖W1p.gradient q_perp‖ ≤ ‖W1p.gradient q‖ + ‖W1p.value q‖ :=
    le_of_sq_le_sq (by linarith [hqp_le, hsum_sq, hmul_nn, sq_nonneg ‖W1p.value q_perp‖])
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hvp_le : ‖W1p.value q_perp‖ ≤ ‖W1p.gradient q‖ + ‖W1p.value q‖ :=
    le_of_sq_le_sq (by linarith [hqp_le, hsum_sq, hmul_nn, sq_nonneg ‖W1p.gradient q_perp‖])
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcomb : (A_lap_err + K_Δ * G_grad) * ((1 / Real.sqrt 2) * ‖W1p.gradient q_perp‖) +
        (Fintype.card ι : ℝ) * C₁ * G_grad * ‖W1p.value q_perp‖ ≤
      ((1 / Real.sqrt 2) * A_lap_err +
        ((1 / Real.sqrt 2) * K_Δ + Fintype.card ι * C₁) * G_grad) *
        (‖W1p.gradient q‖ + ‖W1p.value q‖) := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgp_le (show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity))
      (add_nonneg hA (mul_nonneg hK hG))
    have h2 := mul_le_mul_of_nonneg_left hvp_le
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hC₁) hG)
    linarith
  exact (abs_add_le _ _).trans ((add_le_add htan_bd hval_bd).trans hcomb)

end ChartAndHalfSpaceHelpers

end TauCeti.PDE
