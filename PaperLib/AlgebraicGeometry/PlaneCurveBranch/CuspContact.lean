module

public import PaperLib.AlgebraicGeometry.PlaneCurveBranch.PuiseuxContact

import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.Analysis.Analytic.Hadamard

/-!
# Cuspidal Plane Curve Branch Family and Contact Benchmark

One-parameter family of `(2, 3)`-cuspidal plane curve branches `t ↦ (t^2, t^3 + c t^6)` on
`TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)` and verification of the intersection multiplicity `9` and
second-step fibre separation for the pair `t ↦ (t^2, t^3 ± (1/2) t^6)`.

## Main declarations

* `AlgebraicGeometry.cuspShiftBranch`: analytic plane curve branch `t ↦ (t^2, t^3 + c t^6)` for
  `c ∈ ℂ`.
* `AlgebraicGeometry.cuspPairContactExample`: complete verification that
  `δ : t ↦ (t^2, t^3 + (1/2) t^6)` and `δ' : t ↦ (t^2, t^3 - (1/2) t^6)` have identical
  coordinates `(2, 3)` and value semigroups `⟨2, 3⟩`, intersection multiplicity `[δ, δ'] = 9`,
  and separating second-pencil fibre branches `ζ₁, ζ₂`.
-/

@[expose] public section

open Filter Function IsLocalRing TauCeti TauCeti.analyticGerms
open scoped TauCeti.AlgebraicGeometry Topology

namespace AlgebraicGeometry

private noncomputable abbrev PlaneGerm := analyticGerms ℂ (0 : Fin 2 → ℂ)

private noncomputable abbrev LineGerm := analyticGerms ℂ (0 : ℂ)

private lemma ofAnalyticAt_pow_ℂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E} (f : E → ℂ) (hf : AnalyticAt ℂ f a) (n : ℕ) :
    ofAnalyticAt (fun x ↦ f x ^ n) (hf.pow n) = ofAnalyticAt f hf ^ n := by
  induction n with
  | zero =>
    calc ofAnalyticAt (fun x ↦ f x ^ 0) (hf.pow 0)
        = ofAnalyticAt (1 : E → ℂ) analyticAt_const :=
          ofAnalyticAt_congr (.of_forall fun _ ↦ pow_zero _)
      _ = 1 := ofAnalyticAt_one (𝕜 := ℂ) (a := a)
      _ = ofAnalyticAt f hf ^ 0 := (pow_zero _).symm
  | succ n ih =>
    rw [pow_succ, ← ih, ← ofAnalyticAt_mul]
    exact ofAnalyticAt_congr (.of_forall fun _ ↦ pow_succ _ n)

private lemma coordBranchY_param_planeCoordGerm (j : Fin 2) :
    coordBranchY.param (planeCoordGerm j) =
      if j = 1 then uniformizer (0 : ℂ) else 0 := by
  rw [coordBranchY_def, coordAxisBranch_param, planeCoordGerm_eq_ofAnalyticAt,
    pullbackAlgHom_apply, pullback_ofAnalyticAt]
  fin_cases j
  · dsimp
    rw [← ofAnalyticAt_zero]
    exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp)
  · dsimp
    rw [uniformizer_def]
    exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp)

section CuspPairBenchmark

private noncomputable def cuspShiftPoly (c : ℂ) : PlaneGerm :=
  (planeCoordGerm 1 - algebraMap ℂ PlaneGerm c * planeCoordGerm 0 ^ 3) ^ 2 -
    planeCoordGerm 0 ^ 3

private lemma cuspShift_analytic (c : ℂ) :
    AnalyticAt ℂ (fun t : ℂ ↦ (![t ^ 2, t ^ 3 + c * t ^ 6] : Fin 2 → ℂ)) 0 :=
  AnalyticAt.pi fun i ↦ by
    fin_cases i
    · exact analyticAt_id.pow 2
    · exact (analyticAt_id.pow 3).add (analyticAt_const.mul (analyticAt_id.pow 6))

private lemma cuspShift_pullback_x (c : ℂ) :
    pullbackAlgHom (fun t : ℂ ↦ (![t ^ 2, t ^ 3 + c * t ^ 6] : Fin 2 → ℂ))
      (cuspShift_analytic c) (by ext i; fin_cases i <;> simp) (planeCoordGerm 0) =
      uniformizer (0 : ℂ) ^ 2 := by
  rw [pullback_planeCoordGerm_general _ _ 0, uniformizer_def, ← ofAnalyticAt_pow_ℂ]
  exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp)

private lemma cuspShift_pullback_y (c : ℂ) :
    pullbackAlgHom (fun t : ℂ ↦ (![t ^ 2, t ^ 3 + c * t ^ 6] : Fin 2 → ℂ))
      (cuspShift_analytic c) (by ext i; fin_cases i <;> simp) (planeCoordGerm 1) =
      uniformizer (0 : ℂ) ^ 3 + algebraMap ℂ LineGerm c * uniformizer (0 : ℂ) ^ 6 := by
  rw [pullback_planeCoordGerm_general _ _ 1, uniformizer_def, ← ofAnalyticAt_pow_ℂ,
    ← ofAnalyticAt_pow_ℂ, ← ofAnalyticAt_const, ← ofAnalyticAt_mul, ← ofAnalyticAt_add]
  exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp)

private lemma cuspShift_pullback_poly (c₁ c₂ : ℂ) :
    pullbackAlgHom (fun t : ℂ ↦ (![t ^ 2, t ^ 3 + c₁ * t ^ 6] : Fin 2 → ℂ))
      (cuspShift_analytic c₁) (by ext i; fin_cases i <;> simp) (cuspShiftPoly c₂) =
    algebraMap ℂ LineGerm (c₁ - c₂) * uniformizer (0 : ℂ) ^ 9 *
      (2 + algebraMap ℂ LineGerm (c₁ - c₂) * uniformizer (0 : ℂ) ^ 3) := by
  dsimp [cuspShiftPoly]
  rw [map_sub, map_pow, map_sub, map_mul, AlgHom.commutes, map_pow,
    cuspShift_pullback_x, cuspShift_pullback_y]
  have h1 :
      uniformizer (0 : ℂ) ^ 3 + algebraMap ℂ LineGerm c₁ * uniformizer (0 : ℂ) ^ 6 -
        algebraMap ℂ LineGerm c₂ * (uniformizer (0 : ℂ) ^ 2) ^ 3 =
      uniformizer (0 : ℂ) ^ 3 + algebraMap ℂ LineGerm (c₁ - c₂) * uniformizer (0 : ℂ) ^ 6 := by
    rw [map_sub]
    ring
  rw [h1]
  ring

/-- The cusp-branch family `t ↦ (t^2, t^3 + c t^6)` on `analyticGerms ℂ (0 : Fin 2 → ℂ)`. -/
noncomputable def cuspShiftBranch (c : ℂ) :
    AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)) where
  param := pullbackAlgHom (fun t : ℂ ↦ (![t ^ 2, t ^ 3 + c * t ^ 6] : Fin 2 → ℂ))
    (AnalyticAt.pi fun i ↦ by
      fin_cases i
      · exact analyticAt_id.pow 2
      · exact (analyticAt_id.pow 3).add (analyticAt_const.mul (analyticAt_id.pow 6)))
    (by ext i; fin_cases i <;> simp)
  ker_ne_bot := by
    rw [Submodule.ne_bot_iff]
    refine ⟨cuspShiftPoly c, ?_, ?_⟩
    · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        cuspShift_pullback_poly c c, sub_self, map_zero, zero_mul, zero_mul]
    · intro h0
      have hp := congrArg coordBranchY.param h0
      dsimp [cuspShiftPoly] at hp
      rw [map_sub, map_pow, map_sub, map_mul, AlgHom.commutes, map_pow,
        coordBranchY_param_planeCoordGerm 1, coordBranchY_param_planeCoordGerm 0, map_zero] at hp
      simp only [↓reduceIte, zero_ne_one, zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero] at hp
      exact pow_ne_zero 2 (uniformizer_ne_zero (0 : ℂ)) hp
  ker_ne_maximalIdeal := by
    intro heq
    have hmem : planeCoordGerm 0 ∈ RingHom.ker
        (pullbackAlgHom (fun t : ℂ ↦ (![t ^ 2, t ^ 3 + c * t ^ 6] : Fin 2 → ℂ))
          (cuspShift_analytic c) (by ext i; fin_cases i <;> simp)).toRingHom := by
      rw [heq, planeCoordGerm_def]
      exact coordGerm_mem_maximalIdeal _ _
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, cuspShift_pullback_x] at hmem
    exact pow_ne_zero 2 (uniformizer_ne_zero (0 : ℂ)) hmem
  finite_quotient_range := by
    let p_c : PlaneGerm →ₐ[ℂ] LineGerm :=
      pullbackAlgHom (fun t : ℂ ↦ (![t ^ 2, t ^ 3 + c * t ^ 6] : Fin 2 → ℂ))
        (cuspShift_analytic c) (by ext i; fin_cases i <;> simp)
    have h_u2 : uniformizer (0 : ℂ) ^ 2 ∈ p_c.range := ⟨planeCoordGerm 0, cuspShift_pullback_x c⟩
    have h_u3 : uniformizer (0 : ℂ) ^ 3 ∈ p_c.range := by
      refine ⟨planeCoordGerm 1 - algebraMap ℂ PlaneGerm c * planeCoordGerm 0 ^ 3, ?_⟩
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, AlgHom.commutes, map_pow]
      dsimp [p_c]
      rw [cuspShift_pullback_x, cuspShift_pullback_y]
      ring
    refine Module.Finite.of_fg_top (Submodule.fg_def.mpr
      ⟨{Submodule.Quotient.mk (1 : analyticGerms ℂ (0 : ℂ)),
          Submodule.Quotient.mk (uniformizer (0 : ℂ))},
        Set.toFinite _, eq_top_iff.mpr fun w _ ↦ ?_⟩)
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective p_c.range.toSubmodule w
    obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    obtain ⟨g₁, hg₁, _, hg₁_eq⟩ := AnalyticAt.exists_analyticAt_eventually_sub_eq hg
    have hg₁_eval : ∀ᶠ t in 𝓝 (0 : ℂ), g t = g 0 + t * g₁ t 1 := by
      filter_upwards [hg₁_eq] with t ht
      rw [sub_zero] at ht
      have hlin : g₁ t t = t * g₁ t 1 := by
        simpa [smul_eq_mul] using (g₁ t).map_smul t (1 : ℂ)
      rw [hlin] at ht
      linear_combination ht
    have hq_an : AnalyticAt ℂ (fun t : ℂ ↦ g₁ t 1) 0 :=
      ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt (g₁ 0)).comp hg₁
    obtain ⟨g₂, hg₂, _, hg₂_eq⟩ := AnalyticAt.exists_analyticAt_eventually_sub_eq hq_an
    have hg₂_eval : ∀ᶠ t in 𝓝 (0 : ℂ), g t = g 0 + t * g₁ 0 1 + t ^ 2 * g₂ t 1 := by
      filter_upwards [hg₁_eval, hg₂_eq] with t ht1 ht2
      rw [sub_zero] at ht2
      have hlin : g₂ t t = t * g₂ t 1 := by
        simpa [smul_eq_mul] using (g₂ t).map_smul t (1 : ℂ)
      rw [hlin] at ht2
      calc g t = g 0 + t * g₁ t 1 := ht1
        _ = g 0 + t * (g₁ 0 1 + t * g₂ t 1) := by rw [← ht2]; ring
        _ = g 0 + t * g₁ 0 1 + t ^ 2 * g₂ t 1 := by ring
    let h_rest : ℂ → ℂ := fun t ↦ g₂ t 1
    have hh_an : AnalyticAt ℂ h_rest 0 :=
      ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt (g₂ 0)).comp hg₂
    let h_even : ℂ → ℂ := fun t ↦ (h_rest t + h_rest (-t)) / 2
    let h_odd_num : ℂ → ℂ := fun t ↦ (h_rest t - h_rest (-t)) / 2
    have hneg_an : AnalyticAt ℂ (fun t : ℂ ↦ -t) 0 := (analyticAt_id (𝕜 := ℂ) (z := 0)).neg
    have heven_an : AnalyticAt ℂ h_even 0 :=
      (hh_an.add (hh_an.comp_of_eq hneg_an (by simp))).div_const
    have hodd_num_an : AnalyticAt ℂ h_odd_num 0 :=
      (hh_an.sub (hh_an.comp_of_eq hneg_an (by simp))).div_const
    obtain ⟨h_odd_rem, hodd_an, _, hodd_eq⟩ :=
      AnalyticAt.exists_analyticAt_eventually_sub_eq hodd_num_an
    have hodd_eval : ∀ᶠ t in 𝓝 (0 : ℂ), h_odd_num t = t * h_odd_rem t 1 := by
      filter_upwards [hodd_eq] with t ht
      have h0_val : h_odd_num 0 = 0 := by dsimp [h_odd_num]; simp
      rw [sub_zero, h0_val, sub_zero] at ht
      have hlin : h_odd_rem t t = t * h_odd_rem t 1 := by
        simpa [smul_eq_mul] using (h_odd_rem t).map_smul t (1 : ℂ)
      rw [hlin] at ht
      simpa using ht
    let o_fun : ℂ → ℂ := fun t ↦ h_odd_rem t 1
    have ho_an : AnalyticAt ℂ o_fun 0 :=
      ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt (h_odd_rem 0)).comp hodd_an
    let o_fun_symm : ℂ → ℂ := fun t ↦ (o_fun t + o_fun (-t)) / 2
    have ho_symm_an : AnalyticAt ℂ o_fun_symm 0 :=
      (ho_an.add (ho_an.comp_of_eq hneg_an (by simp))).div_const
    have hζ : Complex.exp (2 * ↑Real.pi * Complex.I / 2) = -1 := by
      rw [mul_div_right_comm, mul_div_cancel_left₀ _ (by norm_num), Complex.exp_pi_mul_I]
    have he_inv :
        ∀ s : ℂ, h_even (Complex.exp (2 * ↑Real.pi * Complex.I / ↑(2 : ℕ)) * s) = h_even s :=
      fun s ↦ by
        push_cast
        dsimp [h_even]
        rw [hζ, neg_one_mul, neg_neg, add_comm]
    have ho_symm_inv :
        ∀ s : ℂ,
          o_fun_symm (Complex.exp (2 * ↑Real.pi * Complex.I / ↑(2 : ℕ)) * s) = o_fun_symm s :=
      fun s ↦ by
        push_cast
        dsimp [o_fun_symm]
        rw [hζ, neg_one_mul, neg_neg, add_comm]
    have ho_symm_eq : ∀ᶠ t in 𝓝 (0 : ℂ), o_fun_symm t = o_fun t := by
      have htend : Tendsto (fun t : ℂ ↦ -t) (𝓝 0) (𝓝 0) := by
        simpa using hneg_an.continuousAt.tendsto
      have hneg_ev : ∀ᶠ t in 𝓝 (0 : ℂ), (-t) * o_fun (-t) = -(t * o_fun t) := by
        filter_upwards [hodd_eval, htend.eventually hodd_eval] with t ht1 ht2
        have hsym : h_odd_num (-t) = -h_odd_num t := by dsimp [h_odd_num]; simp; ring
        rw [← ht2, hsym, ht1]
      filter_upwards [hneg_ev] with t ht
      by_cases ht0 : t = 0
      · subst ht0; dsimp [o_fun_symm]; simp
      · have h1 : (-t) * o_fun (-t) = (-t) * o_fun t := by linear_combination ht
        have h2 : o_fun (-t) = o_fun t := mul_left_cancel₀ (neg_ne_zero.mpr ht0) h1
        dsimp [o_fun_symm]
        rw [h2]
        ring
    obtain ⟨E, hE, hE_eq⟩ := exists_analytic_root_of_invariant (by decide : 0 < 2) heven_an he_inv
    obtain ⟨O, hO, hO_eq⟩ := exists_analytic_root_of_invariant (by decide : 0 < 2) ho_symm_an
      ho_symm_inv
    have hg_split :
        ofAnalyticAt g hg =
          algebraMap ℂ LineGerm (g 0) +
          algebraMap ℂ LineGerm (g₁ 0 1) * uniformizer (0 : ℂ) +
          uniformizer (0 : ℂ) ^ 2 * ofAnalyticAt (fun t ↦ E (t ^ 2))
            (hE.comp_of_eq (analyticAt_id.pow 2) (by simp)) +
          uniformizer (0 : ℂ) ^ 3 * ofAnalyticAt (fun t ↦ O (t ^ 2))
            (hO.comp_of_eq (analyticAt_id.pow 2) (by simp)) := by
      rw [uniformizer_def, ← ofAnalyticAt_const, ← ofAnalyticAt_const,
        ← ofAnalyticAt_pow_ℂ, ← ofAnalyticAt_pow_ℂ, ← ofAnalyticAt_mul, ← ofAnalyticAt_mul,
        ← ofAnalyticAt_mul, ← ofAnalyticAt_add, ← ofAnalyticAt_add, ← ofAnalyticAt_add]
      refine ofAnalyticAt_congr ?_
      filter_upwards [hg₂_eval, hodd_eval, hE_eq, hO_eq, ho_symm_eq] with t hgt hoddt hEt hOt hOSt
      have hdecomp : h_rest t = h_even t + h_odd_num t := by dsimp [h_even, h_odd_num]; ring
      have hrest_eq : g₂ t 1 = h_rest t := rfl
      have ho_eq : h_odd_rem t 1 = o_fun t := rfl
      rw [hgt, hrest_eq, hdecomp, hoddt, ← hEt, ho_eq, ← hOSt, ← hOt]
      simp only [Pi.add_apply, Pi.mul_apply, sub_zero]
      ring
    have hE_mem :
        ofAnalyticAt (fun t ↦ E (t ^ 2)) (hE.comp_of_eq (analyticAt_id.pow 2) (by simp)) ∈
          p_c.range := by
      refine ⟨ofAnalyticAt (fun z : Fin 2 → ℂ ↦ E (z 0))
        (hE.comp_of_eq
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0)
          (by simp)), ?_⟩
      dsimp [p_c]
      rw [pullbackAlgHom_apply, pullback_ofAnalyticAt]
      exact ofAnalyticAt_congr (.of_forall fun _ ↦ rfl)
    have hO_mem :
        ofAnalyticAt (fun t ↦ O (t ^ 2)) (hO.comp_of_eq (analyticAt_id.pow 2) (by simp)) ∈
          p_c.range := by
      refine ⟨ofAnalyticAt (fun z : Fin 2 → ℂ ↦ O (z 0))
        (hO.comp_of_eq
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0)
          (by simp)), ?_⟩
      dsimp [p_c]
      rw [pullbackAlgHom_apply, pullback_ofAnalyticAt]
      exact ofAnalyticAt_congr (.of_forall fun _ ↦ rfl)
    have hrem_mem :
        uniformizer (0 : ℂ) ^ 2 * ofAnalyticAt (fun t ↦ E (t ^ 2))
            (hE.comp_of_eq (analyticAt_id.pow 2) (by simp)) +
          uniformizer (0 : ℂ) ^ 3 * ofAnalyticAt (fun t ↦ O (t ^ 2))
            (hO.comp_of_eq (analyticAt_id.pow 2) (by simp)) ∈ p_c.range :=
      p_c.range.add_mem (p_c.range.mul_mem h_u2 hE_mem) (p_c.range.mul_mem h_u3 hO_mem)
    rw [hg_split]
    have hmk_eq :
        Submodule.Quotient.mk (p := p_c.range.toSubmodule)
          (algebraMap ℂ LineGerm (g 0) +
            algebraMap ℂ LineGerm (g₁ 0 1) * uniformizer (0 : ℂ) +
            uniformizer (0 : ℂ) ^ 2 * ofAnalyticAt (fun t ↦ E (t ^ 2))
              (hE.comp_of_eq (analyticAt_id.pow 2) (by simp)) +
            uniformizer (0 : ℂ) ^ 3 * ofAnalyticAt (fun t ↦ O (t ^ 2))
              (hO.comp_of_eq (analyticAt_id.pow 2) (by simp))) =
        g 0 • Submodule.Quotient.mk (1 : LineGerm) +
          g₁ 0 1 • Submodule.Quotient.mk (uniformizer (0 : ℂ)) := by
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
        Submodule.Quotient.eq]
      have hsub :
          algebraMap ℂ LineGerm (g 0) +
            algebraMap ℂ LineGerm (g₁ 0 1) * uniformizer (0 : ℂ) +
            uniformizer (0 : ℂ) ^ 2 * ofAnalyticAt (fun t ↦ E (t ^ 2))
              (hE.comp_of_eq (analyticAt_id.pow 2) (by simp)) +
            uniformizer (0 : ℂ) ^ 3 * ofAnalyticAt (fun t ↦ O (t ^ 2))
              (hO.comp_of_eq (analyticAt_id.pow 2) (by simp)) -
          (g 0 • (1 : LineGerm) + g₁ 0 1 • uniformizer (0 : ℂ)) =
          uniformizer (0 : ℂ) ^ 2 * ofAnalyticAt (fun t ↦ E (t ^ 2))
            (hE.comp_of_eq (analyticAt_id.pow 2) (by simp)) +
          uniformizer (0 : ℂ) ^ 3 * ofAnalyticAt (fun t ↦ O (t ^ 2))
            (hO.comp_of_eq (analyticAt_id.pow 2) (by simp)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one]
        ring
      rw [hsub]
      exact hrem_mem
    rw [hmk_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma cuspShiftBranch_natInterMult_x (c : ℂ) :
    (cuspShiftBranch c).natInterMult (planeCoordGerm 0) = 2 := by
  rw [AnalyticBranch.natInterMult_def, AnalyticBranch.interMult_def]
  dsimp [cuspShiftBranch]
  rw [cuspShift_pullback_x, map_pow, taylorSeriesAlgHom_uniformizer, PowerSeries.order_X_pow]
  rfl

private lemma cuspShiftBranch_natInterMult_y (c : ℂ) :
    (cuspShiftBranch c).natInterMult (planeCoordGerm 1) = 3 := by
  rw [AnalyticBranch.natInterMult_def, AnalyticBranch.interMult_def]
  dsimp [cuspShiftBranch]
  rw [cuspShift_pullback_y, map_add, map_pow, map_mul, AlgHom.commutes, map_pow,
    taylorSeriesAlgHom_uniformizer]
  have hord :
      PowerSeries.order (PowerSeries.X ^ 3 +
        algebraMap ℂ (PowerSeries ℂ) c * PowerSeries.X ^ 6 : PowerSeries ℂ) = 3 := by
    have hfac :
        (PowerSeries.X ^ 3 + algebraMap ℂ (PowerSeries ℂ) c * PowerSeries.X ^ 6 : PowerSeries ℂ) =
          PowerSeries.X ^ 3 * (1 + algebraMap ℂ (PowerSeries ℂ) c * PowerSeries.X ^ 3) := by ring
    have hu : IsUnit (1 + algebraMap ℂ (PowerSeries ℂ) c * PowerSeries.X ^ 3 : PowerSeries ℂ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    rw [hfac, PowerSeries.order_mul, PowerSeries.order_X_pow,
      PowerSeries.order_zero_of_isUnit hu, add_zero]
    rfl
  rw [hord]
  rfl

private lemma cuspShiftBranch_branchPrime (c : ℂ) :
    (cuspShiftBranch c).branchPrime = Ideal.span {cuspShiftPoly c} := by
  have hn : 0 < (cuspShiftBranch c).natInterMult (planeCoordGerm 0) := by
    rw [cuspShiftBranch_natInterMult_x]; decide
  have hmem : cuspShiftPoly c ∈ (cuspShiftBranch c).branchPrime := by
    rw [AnalyticBranch.mem_branchPrime_iff]
    dsimp [cuspShiftBranch]
    rw [cuspShift_pullback_poly, sub_self, map_zero, zero_mul, zero_mul]
  rw [branchPrime_eq_span_planeBranchGenerator] at hmem ⊢
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
  have hy_poly : coordBranchY.interMult (cuspShiftPoly c) = 2 := by
    rw [AnalyticBranch.interMult_def]
    dsimp [cuspShiftPoly]
    simp only [map_sub, map_pow, map_mul, AlgHom.commutes, coordBranchY_param_planeCoordGerm,
      ↓reduceIte, zero_ne_one, zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero,
      taylorSeriesAlgHom_uniformizer, PowerSeries.order_X_pow]
    rfl
  have hy_gen : coordBranchY.interMult (planeBranchGenerator (cuspShiftBranch c)) = 2 := by
    rw [planeBranchGenerator_def, dite_eq_left hn, AnalyticBranch.interMult_def,
      weierstrassPolyOfBranch_def]
    dsimp only
    rw [map_add, map_pow, map_sum]
    have hsum0 :
        ∑ j ∈ Finset.range ((cuspShiftBranch c).natInterMult (planeCoordGerm 0)),
          coordBranchY.param
            (pullbackAlgHom (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0) rfl
              (ofAnalyticAt ((exists_weierstrassCoeff_analytic (cuspShiftBranch c) hn).choose j)
                ((exists_weierstrassCoeff_analytic (cuspShiftBranch c) hn).choose_spec.choose j)) *
              planeCoordGerm 1 ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have h0 :
          coordBranchY.param
            (pullbackAlgHom (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0) rfl
              (ofAnalyticAt ((exists_weierstrassCoeff_analytic (cuspShiftBranch c) hn).choose j)
                ((exists_weierstrassCoeff_analytic (cuspShiftBranch c) hn).choose_spec.choose j))) =
            0 := by
        rw [coordBranchY_def, coordAxisBranch_param, pullbackAlgHom_apply, pullbackAlgHom_apply,
          pullback_ofAnalyticAt _ _ rfl _ (by simpa using
            (exists_weierstrassCoeff_analytic (cuspShiftBranch c) hn).choose_spec.choose j),
          pullback_ofAnalyticAt, ← ofAnalyticAt_zero]
        exact ofAnalyticAt_congr (.of_forall fun t ↦ by
          simp [(exists_weierstrassCoeff_analytic (cuspShiftBranch c) hn).choose_spec.choose_spec.1
            j hj])
      rw [map_mul, h0, zero_mul]
    rw [hsum0, add_zero, map_pow, PowerSeries.order_pow, coordBranchY_param_planeCoordGerm 1,
      ite_eq_left rfl, taylorSeriesAlgHom_uniformizer, PowerSeries.order_X,
      cuspShiftBranch_natInterMult_x, nsmul_one]
    rfl
  rw [ha, AnalyticBranch.interMult_mul, hy_gen] at hy_poly
  have ha0 : coordBranchY.interMult a = 0 := by
    cases h : coordBranchY.interMult a with
    | top => rw [h] at hy_poly; simp at hy_poly
    | coe m =>
      rw [h] at hy_poly
      norm_cast at hy_poly
      have : m = 0 := by omega
      subst this; rfl
  have ha_unit : IsUnit a := (coordBranchY.interMult_eq_zero_iff).mp ha0
  rw [ha, Ideal.span_singleton_mul_right_unit ha_unit]

private lemma cuspShiftBranch_interMult {c₁ c₂ : ℂ} (hne : c₁ ≠ c₂) :
    planeCurveInterMult (cuspShiftBranch c₁) (cuspShiftBranch c₂) = 9 := by
  rw [planeCurveInterMult_eq_interMult_of_span (cuspShiftBranch c₁) (cuspShiftBranch c₂)
    (cuspShiftBranch_branchPrime c₂), AnalyticBranch.interMult_def]
  dsimp [cuspShiftBranch]
  rw [cuspShift_pullback_poly c₁ c₂, map_mul, map_mul, AlgHom.commutes, map_pow,
    taylorSeriesAlgHom_uniformizer]
  have hu1 : IsUnit (algebraMap ℂ (PowerSeries ℂ) (c₁ - c₂)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [sub_eq_zero] using hne
  have hu2 :
      IsUnit (taylorSeriesAlgHom (0 : ℂ)
        (2 + algebraMap ℂ LineGerm (c₁ - c₂) * uniformizer (0 : ℂ) ^ 3)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul,
      ← map_ofNat (algebraMap ℂ LineGerm) 2, AlgHom.commutes, AlgHom.commutes, map_pow,
      taylorSeriesAlgHom_uniformizer]
    simp
  rw [PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit hu1,
    PowerSeries.order_X_pow, PowerSeries.order_zero_of_isUnit hu2, zero_add, add_zero]
  rfl

private lemma cuspShiftBranch_interMult_y (c : ℂ) :
    (cuspShiftBranch c).interMult (planeCoordGerm 1) = 3 := by
  rw [← AnalyticBranch.natCast_natInterMult _ (fun hm ↦ by
    have h2 := congrArg ENat.toNat ((AnalyticBranch.interMult_eq_top_iff _).mpr hm)
    rw [← AnalyticBranch.natInterMult_def, cuspShiftBranch_natInterMult_y] at h2
    simp at h2), cuspShiftBranch_natInterMult_y]
  rfl

private lemma addVal_algebraMap_ℂ {a : ℂ} (ha : a ≠ 0) :
    TauCeti.puiseuxField.addVal ℂ (algebraMap ℂ (TauCeti.puiseuxField ℂ) a) = 0 := by
  simp [TauCeti.puiseuxField.addVal_apply, HahnSeries.algebraMap_apply',
    HahnSeries.orderTop_single ha]

private lemma branchCoordXUnit_cuspShiftBranch (c : ℂ)
    (hn : 0 < (cuspShiftBranch c).natInterMult (planeCoordGerm 0)) :
    branchCoordXUnit (cuspShiftBranch c) hn = 1 := by
  have hspec := branchCoordXUnit_spec (cuspShiftBranch c) hn
  have hx : (cuspShiftBranch c).param (planeCoordGerm 0) = uniformizer (0 : ℂ) ^ 2 := by
    dsimp [cuspShiftBranch]
    exact cuspShift_pullback_x c
  rw [hx, cuspShiftBranch_natInterMult_x c] at hspec
  have ht := congrArg (taylorSeriesAlgHom (0 : ℂ)) hspec
  rw [map_pow, map_mul, map_pow, taylorSeriesAlgHom_uniformizer] at ht
  have hunit1 :
      taylorSeriesAlgHom (0 : ℂ) (branchCoordXUnit (cuspShiftBranch c) hn : LineGerm) = 1 := by
    have hmul :
        PowerSeries.X ^ 2 *
          taylorSeriesAlgHom (0 : ℂ) (branchCoordXUnit (cuspShiftBranch c) hn : LineGerm) =
        PowerSeries.X ^ 2 * 1 := by
      rw [mul_one]; exact ht.symm
    exact mul_left_cancel₀ (pow_ne_zero 2 PowerSeries.X_ne_zero) hmul
  apply Units.ext
  exact taylorSeriesAlgHom_injective (0 : ℂ) (hunit1.trans (map_one _).symm)

private lemma exists_choose_congr {α : Sort*} {p q : α → Prop} (hpq : p = q)
    (hp : ∃ x, p x) (hq : ∃ x, q x) : hp.choose = hq.choose := by
  subst hpq; rfl

private lemma branchNormCoord_cuspShiftBranch_eq (c d : ℂ)
    (hn : 0 < (cuspShiftBranch c).natInterMult (planeCoordGerm 0))
    (hm : 0 < (cuspShiftBranch d).natInterMult (planeCoordGerm 0)) :
    branchNormCoord (cuspShiftBranch c) hn = branchNormCoord (cuspShiftBranch d) hm := by
  have hur : branchUnitRoot (cuspShiftBranch c) hn = branchUnitRoot (cuspShiftBranch d) hm := by
    refine exists_choose_congr ?_ (exists_branchUnitRoot (cuspShiftBranch c) hn)
      (exists_branchUnitRoot (cuspShiftBranch d) hm)
    funext v
    rw [cuspShiftBranch_natInterMult_x c, cuspShiftBranch_natInterMult_x d,
      branchCoordXUnit_cuspShiftBranch c hn, branchCoordXUnit_cuspShiftBranch d hm]
  change (⟨PowerSeries.X * branchUnitRoot (cuspShiftBranch c) hn, _, _⟩ :
      TauCeti.FormalCoordinate ℂ) =
    ⟨PowerSeries.X * branchUnitRoot (cuspShiftBranch d) hm, _, _⟩
  congr 1
  rw [hur]

private lemma cuspShiftBranch_diag_val (c d : ℂ) (hcd : c ≠ d)
    (hn : 0 < (cuspShiftBranch c).natInterMult (planeCoordGerm 0))
    (hm : 0 < (cuspShiftBranch d).natInterMult (planeCoordGerm 0))
    (a : Fin ((cuspShiftBranch c).natInterMult (planeCoordGerm 0)))
    (b : Fin ((cuspShiftBranch d).natInterMult (planeCoordGerm 0)))
    (hab : a.1 = b.1) :
    TauCeti.puiseuxField.addVal ℂ
      (puiseuxRootsOfBranch (cuspShiftBranch c) hn a -
        puiseuxRootsOfBranch (cuspShiftBranch d) hm b) = ((3 : ℚ) : WithTop ℚ) := by
  have hn_eq : (cuspShiftBranch c).natInterMult (planeCoordGerm 0) = 2 :=
    cuspShiftBranch_natInterMult_x c
  have hm_eq : (cuspShiftBranch d).natInterMult (planeCoordGerm 0) = 2 :=
    cuspShiftBranch_natInterMult_x d
  have hnc : branchNormCoord (cuspShiftBranch c) hn = branchNormCoord (cuspShiftBranch d) hm :=
    branchNormCoord_cuspShiftBranch_eq c d hn hm
  let φ := (branchNormCoord (cuspShiftBranch d) hm)⁻¹.substAlgEquiv
  have hφX_sq : (φ PowerSeries.X) ^ 2 = PowerSeries.X ^ 2 := by
    have hpow :
        (branchNormCoord (cuspShiftBranch d) hm).toPowerSeries ^
          (cuspShiftBranch d).natInterMult (planeCoordGerm 0) =
        taylorSeriesAlgHom (0 : ℂ) ((cuspShiftBranch d).param (planeCoordGerm 0)) := by
      change (PowerSeries.X * branchUnitRoot (cuspShiftBranch d) hm) ^
        (cuspShiftBranch d).natInterMult (planeCoordGerm 0) = _
      rw [mul_pow, branchUnitRoot_pow, branchCoordXUnit_spec (cuspShiftBranch d) hm,
        map_mul, map_pow, taylorSeriesAlgHom_uniformizer]
    have hx : (cuspShiftBranch d).param (planeCoordGerm 0) = uniformizer (0 : ℂ) ^ 2 := by
      dsimp [cuspShiftBranch]; exact cuspShift_pullback_x d
    rw [hm_eq, hx, map_pow, taylorSeriesAlgHom_uniformizer] at hpow
    have hinv : φ (branchNormCoord (cuspShiftBranch d) hm).toPowerSeries = PowerSeries.X := by
      dsimp [φ]
      rw [TauCeti.FormalCoordinate.substAlgEquiv_apply,
        ← TauCeti.FormalCoordinate.toPowerSeries_mul, mul_inv_cancel,
        TauCeti.FormalCoordinate.toPowerSeries_one]
    calc (φ PowerSeries.X) ^ 2
        = φ (PowerSeries.X ^ 2) := (map_pow φ PowerSeries.X 2).symm
      _ = φ ((branchNormCoord (cuspShiftBranch d) hm).toPowerSeries ^ 2) := by rw [← hpow]
      _ = (φ (branchNormCoord (cuspShiftBranch d) hm).toPowerSeries) ^ 2 := map_pow φ _ 2
      _ = PowerSeries.X ^ 2 := by rw [hinv]
  have hy_taylor : ∀ k : ℂ,
      taylorSeriesAlgHom (0 : ℂ) ((cuspShiftBranch k).param (planeCoordGerm 1)) =
        PowerSeries.X ^ 3 + PowerSeries.C k * PowerSeries.X ^ 6 := by
    intro k
    have hy : (cuspShiftBranch k).param (planeCoordGerm 1) =
        uniformizer (0 : ℂ) ^ 3 + algebraMap ℂ LineGerm k * uniformizer (0 : ℂ) ^ 6 := by
      dsimp [cuspShiftBranch]; exact cuspShift_pullback_y k
    rw [hy, map_add, map_pow, map_mul, AlgHom.commutes, map_pow, taylorSeriesAlgHom_uniformizer]
    rfl
  have hns_diff :
      branchNormSeries (cuspShiftBranch c) hn - branchNormSeries (cuspShiftBranch d) hm =
        PowerSeries.C (c - d) * PowerSeries.X ^ 6 := by
    change (branchNormCoord (cuspShiftBranch c) hn)⁻¹.substAlgEquiv
        (taylorSeriesAlgHom (0 : ℂ) ((cuspShiftBranch c).param (planeCoordGerm 1))) -
      (branchNormCoord (cuspShiftBranch d) hm)⁻¹.substAlgEquiv
        (taylorSeriesAlgHom (0 : ℂ) ((cuspShiftBranch d).param (planeCoordGerm 1))) = _
    rw [hnc]
    change φ (taylorSeriesAlgHom (0 : ℂ) ((cuspShiftBranch c).param (planeCoordGerm 1))) -
      φ (taylorSeriesAlgHom (0 : ℂ) ((cuspShiftBranch d).param (planeCoordGerm 1))) = _
    rw [hy_taylor c, hy_taylor d, ← map_sub]
    have hsub :
        PowerSeries.X ^ 3 + PowerSeries.C c * PowerSeries.X ^ 6 -
          (PowerSeries.X ^ 3 + PowerSeries.C d * PowerSeries.X ^ 6) =
        PowerSeries.C (c - d) * PowerSeries.X ^ 6 := by
      rw [map_sub]; ring
    rw [hsub, map_mul, ← PowerSeries.algebraMap_eq, AlgEquiv.commutes,
      PowerSeries.algebraMap_eq, map_pow]
    have hX6 : (φ PowerSeries.X) ^ 6 = PowerSeries.X ^ 6 := by
      calc (φ PowerSeries.X) ^ 6 = ((φ PowerSeries.X) ^ 2) ^ 3 := by ring
        _ = (PowerSeries.X ^ 2) ^ 3 := by rw [hφX_sq]
        _ = PowerSeries.X ^ 6 := by ring
    rw [hX6]
  let n₂ : ℕ+ := ⟨2, by decide⟩
  have hn_pnat : (⟨(cuspShiftBranch c).natInterMult (planeCoordGerm 0), hn⟩ : ℕ+) = n₂ :=
    Subtype.ext hn_eq
  have hm_pnat : (⟨(cuspShiftBranch d).natInterMult (planeCoordGerm 0), hm⟩ : ℕ+) = n₂ :=
    Subtype.ext hm_eq
  let a₂ : Fin 2 := ⟨a.1, by omega⟩
  have hω_eq :
      rootOfUnityℂ ((cuspShiftBranch c).natInterMult (planeCoordGerm 0)) a =
        rootOfUnityℂ 2 a₂ := by
    change Complex.exp (2 * Real.pi * Complex.I /
        ((cuspShiftBranch c).natInterMult (planeCoordGerm 0) : ℕ)) ^ a.1 =
      Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) ^ a₂.1
    congr 2
    rw [hn_eq]
  have hω_eq' :
      rootOfUnityℂ ((cuspShiftBranch d).natInterMult (planeCoordGerm 0)) b =
        rootOfUnityℂ 2 a₂ := by
    change Complex.exp (2 * Real.pi * Complex.I /
        ((cuspShiftBranch d).natInterMult (planeCoordGerm 0) : ℕ)) ^ b.1 =
      Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) ^ a₂.1
    congr 1
    · congr 2
      rw [hm_eq]
    · exact hab.symm
  have hdiff_single :
      puiseuxRootsOfBranch (cuspShiftBranch c) hn a -
        puiseuxRootsOfBranch (cuspShiftBranch d) hm b =
      TauCeti.puiseuxField.single ℂ 3 (c - d) := by
    change TauCeti.puiseuxField.levelEmbedding ℂ
        ⟨(cuspShiftBranch c).natInterMult (planeCoordGerm 0), hn⟩
        (PowerSeries.rescale
          (rootOfUnityℂ ((cuspShiftBranch c).natInterMult (planeCoordGerm 0)) a)
          (branchNormSeries (cuspShiftBranch c) hn) : LaurentSeries ℂ) -
      TauCeti.puiseuxField.levelEmbedding ℂ
        ⟨(cuspShiftBranch d).natInterMult (planeCoordGerm 0), hm⟩
        (PowerSeries.rescale
          (rootOfUnityℂ ((cuspShiftBranch d).natInterMult (planeCoordGerm 0)) b)
          (branchNormSeries (cuspShiftBranch d) hm) : LaurentSeries ℂ) = _
    rw [hn_pnat, hm_pnat, hω_eq, hω_eq', ← map_sub]
    have hps_res :
        PowerSeries.rescale (rootOfUnityℂ 2 a₂) (PowerSeries.C (c - d) * PowerSeries.X ^ 6) =
          PowerSeries.C (c - d) * PowerSeries.X ^ 6 := by
      ext m
      simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs with hm6
      · subst hm6
        have hω6 : rootOfUnityℂ 2 a₂ ^ 6 = 1 := by
          calc rootOfUnityℂ 2 a₂ ^ 6 = (rootOfUnityℂ 2 a₂ ^ 2) ^ 3 := by ring
            _ = 1 ^ 3 := by rw [rootOfUnityℂ_pow_eq_one (by decide : 0 < 2) a₂]
            _ = 1 := one_pow 3
        rw [hω6, one_mul, mul_one]
      · simp
    have hls_sub :
        (PowerSeries.rescale (rootOfUnityℂ 2 a₂) (branchNormSeries (cuspShiftBranch c) hn) :
          LaurentSeries ℂ) -
        (PowerSeries.rescale (rootOfUnityℂ 2 a₂) (branchNormSeries (cuspShiftBranch d) hm) :
          LaurentSeries ℂ) =
        HahnSeries.single (6 : ℤ) (c - d) := by
      rw [← map_sub, ← map_sub, hns_diff, hps_res, map_mul, map_pow, HahnSeries.ofPowerSeries_X,
        HahnSeries.single_pow, ← PowerSeries.algebraMap_eq, ← HahnSeries.algebraMap_apply']
      simp [HahnSeries.algebraMap_apply', sub_mul, HahnSeries.single_mul_single]
    rw [hls_sub]
    apply Subtype.ext
    rw [TauCeti.puiseuxField.coe_levelEmbedding, _root_.LaurentSeries.ramifiedEmbedding_single,
      TauCeti.puiseuxField.coe_single]
    dsimp [n₂]
    norm_num
  rw [hdiff_single]
  exact TauCeti.puiseuxField.addVal_single 3 (sub_ne_zero.mpr hcd)

private lemma cuspShiftBranch_isPuiseuxApprox (c : ℂ) :
    IsPuiseuxApprox (cuspShiftBranch c) (cuspShiftBranch 1) 1 := by
  have hn : 0 < (cuspShiftBranch c).natInterMult (planeCoordGerm 0) := by
    rw [cuspShiftBranch_natInterMult_x]; decide
  have hm : 0 < (cuspShiftBranch 1).natInterMult (planeCoordGerm 0) := by
    rw [cuspShiftBranch_natInterMult_x]; decide
  refine ⟨hn, hm, by decide, by simp [cuspShiftBranch_natInterMult_x], ?_, ?_⟩
  · intro r₁ r₂ s₁ s₂ h1 h2
    have hn_eq : (cuspShiftBranch c).natInterMult (planeCoordGerm 0) = 2 :=
      cuspShiftBranch_natInterMult_x c
    have hm_eq : (cuspShiftBranch 1).natInterMult (planeCoordGerm 0) = 2 :=
      cuspShiftBranch_natInterMult_x 1
    have hrs1 : r₁.1 = s₁.1 := by
      have hmod : r₁.1 % (cuspShiftBranch 1).natInterMult (planeCoordGerm 0) = r₁.1 :=
        Nat.mod_eq_of_lt (by rw [hm_eq]; exact lt_of_lt_of_eq r₁.2 hn_eq)
      exact hmod.symm.trans h1
    have hrs2 : r₂.1 = s₂.1 := by
      have hmod : r₂.1 % (cuspShiftBranch 1).natInterMult (planeCoordGerm 0) = r₂.1 :=
        Nat.mod_eq_of_lt (by rw [hm_eq]; exact lt_of_lt_of_eq r₂.2 hn_eq)
      exact hmod.symm.trans h2
    by_cases h01 : r₁.1 = r₂.1
    · have hs_eq : s₁ = s₂ := Fin.ext (hrs1.symm.trans (h01.trans hrs2))
      have hr_eq : r₁ = r₂ := Fin.ext h01
      subst hr_eq; subst hs_eq; rfl
    · by_cases hc1 : c = 1
      · subst hc1
        have hr1_s1 : r₁ = s₁ := Fin.ext hrs1
        have hr2_s2 : r₂ = s₂ := Fin.ext hrs2
        rw [hr1_s1, hr2_s2, sub_self, sub_self]
      · rw [cuspShiftBranch_diag_val c 1 hc1 hn hm r₁ s₁ hrs1,
          cuspShiftBranch_diag_val c 1 hc1 hn hm r₂ s₂ hrs2]
  · intro r s₁ s₂ h1 hsne
    have hn_eq : (cuspShiftBranch c).natInterMult (planeCoordGerm 0) = 2 :=
      cuspShiftBranch_natInterMult_x c
    have hm_eq : (cuspShiftBranch 1).natInterMult (planeCoordGerm 0) = 2 :=
      cuspShiftBranch_natInterMult_x 1
    have hrs1 : r.1 = s₁.1 := by
      have hmod : r.1 % (cuspShiftBranch 1).natInterMult (planeCoordGerm 0) = r.1 :=
        Nat.mod_eq_of_lt (by rw [hm_eq]; exact lt_of_lt_of_eq r.2 hn_eq)
      exact hmod.symm.trans h1
    have hdiag_ge : ((3 : ℚ) : WithTop ℚ) ≤
        TauCeti.puiseuxField.addVal ℂ
          (puiseuxRootsOfBranch (cuspShiftBranch c) hn r -
            puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₁) := by
      by_cases hc1 : c = 1
      · subst hc1
        have hrs_eq : r = s₁ := Fin.ext hrs1
        rw [hrs_eq, sub_self, (TauCeti.puiseuxField.addVal ℂ).map_zero]
        exact le_top
      · rw [cuspShiftBranch_diag_val c 1 hc1 hn hm r s₁ hrs1]
    have hroots_eq :
        (puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₁ -
          puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₂) ^ 2 =
        4 * puiseuxBranchAlgHom (cuspShiftBranch 1) hm s₁ (planeCoordGerm 0) ^ 3 := by
      have hs_distinct : puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₁ ≠
          puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₂ :=
        fun h ↦ hsne (puiseuxRootsOfBranch_injective (cuspShiftBranch 1) hm h)
      have hsq : ∀ s : Fin ((cuspShiftBranch 1).natInterMult (planeCoordGerm 0)),
          (puiseuxRootsOfBranch (cuspShiftBranch 1) hm s -
            puiseuxBranchAlgHom (cuspShiftBranch 1) hm s (planeCoordGerm 0) ^ 3) ^ 2 =
          puiseuxBranchAlgHom (cuspShiftBranch 1) hm s (planeCoordGerm 0) ^ 3 := by
        intro s
        have hpoly0 : puiseuxBranchAlgHom (cuspShiftBranch 1) hm s (cuspShiftPoly 1) = 0 := by
          have hmem1 : cuspShiftPoly 1 ∈ (cuspShiftBranch 1).branchPrime := by
            rw [cuspShiftBranch_branchPrime 1]; exact Ideal.subset_span rfl
          have hval := addVal_puiseuxBranchAlgHom (cuspShiftBranch 1) hm s (cuspShiftPoly 1)
          rw [(AnalyticBranch.interMult_eq_top_iff _).mpr hmem1, ENat.map_top] at hval
          exact (TauCeti.puiseuxField.addVal ℂ).top_iff.mp hval
        dsimp [cuspShiftPoly] at hpoly0
        rw [map_sub, map_pow, map_sub, map_mul, AlgHom.commutes, map_one, map_pow,
          puiseuxBranchAlgHom_coordY, one_mul, sub_eq_zero] at hpoly0
        exact hpoly0
      have hx_s :
          puiseuxBranchAlgHom (cuspShiftBranch 1) hm s₁ (planeCoordGerm 0) =
            puiseuxBranchAlgHom (cuspShiftBranch 1) hm s₂ (planeCoordGerm 0) := by
        rw [puiseuxBranchAlgHom_coordX, puiseuxBranchAlgHom_coordX]
      have h1_sq := hsq s₁
      have h2_sq := hsq s₂
      rw [← hx_s] at h2_sq
      set X := puiseuxBranchAlgHom (cuspShiftBranch 1) hm s₁ (planeCoordGerm 0) ^ 3
      set A := puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₁ - X
      set B := puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₂ - X
      have hAB_ne : A - B ≠ 0 := by
        have : A - B = puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₁ -
            puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₂ := by dsimp [A, B]; ring
        rw [this]; exact sub_ne_zero.mpr hs_distinct
      have hAB_sum : A + B = 0 := by
        have hdiff_sq : (A - B) * (A + B) = 0 := by
          calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
            _ = X - X := by rw [h1_sq, h2_sq]
            _ = 0 := sub_self X
        exact (mul_eq_zero.mp hdiff_sq).resolve_left hAB_ne
      have hB_eq : B = -A := eq_neg_of_add_eq_zero_right hAB_sum
      have hroot_diff :
          puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₁ -
            puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₂ = 2 * A := by
        calc puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₁ -
              puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₂ = A - B := by dsimp [A, B]; ring
          _ = 2 * A := by rw [hB_eq]; ring
      rw [hroot_diff]
      calc (2 * A) ^ 2 = 4 * A ^ 2 := by ring
        _ = 4 * X := by rw [h1_sq]
    have hval_diff :
        TauCeti.puiseuxField.addVal ℂ
          (puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₁ -
            puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₂) = ((3 / 2 : ℚ) : WithTop ℚ) := by
      have h2v :
          2 • TauCeti.puiseuxField.addVal ℂ
            (puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₁ -
              puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₂) = ((3 : ℚ) : WithTop ℚ) := by
        rw [← (TauCeti.puiseuxField.addVal ℂ).map_pow, hroots_eq,
          (TauCeti.puiseuxField.addVal ℂ).map_mul, (TauCeti.puiseuxField.addVal ℂ).map_pow,
          puiseuxBranchAlgHom_coordX, TauCeti.puiseuxField.addVal_single 1 one_ne_zero,
          ← map_ofNat (algebraMap ℂ (TauCeti.puiseuxField ℂ)) 4,
          addVal_algebraMap_ℂ (by norm_num : (4 : ℂ) ≠ 0)]
        norm_num
      cases hv : TauCeti.puiseuxField.addVal ℂ
          (puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₁ -
            puiseuxRootsOfBranch (cuspShiftBranch 1) hm s₂) with
      | top => rw [hv, two_nsmul, top_add] at h2v; simp at h2v
      | coe q =>
        rw [hv] at h2v
        norm_cast at h2v ⊢
        rw [nsmul_eq_mul] at h2v
        norm_num at h2v
        linarith
    rw [hval_diff]
    refine lt_of_lt_of_le ?_ hdiag_ge
    rw [WithTop.coe_lt_coe]
    norm_num

private lemma cuspShiftBranch_isPuiseuxApprox_neg (c : ℂ) :
    IsPuiseuxApprox (cuspShiftBranch c) (cuspShiftBranch (-1)) 1 := by
  have hn : 0 < (cuspShiftBranch c).natInterMult (planeCoordGerm 0) := by
    rw [cuspShiftBranch_natInterMult_x]; decide
  have hm : 0 < (cuspShiftBranch (-1)).natInterMult (planeCoordGerm 0) := by
    rw [cuspShiftBranch_natInterMult_x]; decide
  refine ⟨hn, hm, by decide, by simp [cuspShiftBranch_natInterMult_x], ?_, ?_⟩
  · intro r₁ r₂ s₁ s₂ h1 h2
    have hn_eq : (cuspShiftBranch c).natInterMult (planeCoordGerm 0) = 2 :=
      cuspShiftBranch_natInterMult_x c
    have hm_eq : (cuspShiftBranch (-1)).natInterMult (planeCoordGerm 0) = 2 :=
      cuspShiftBranch_natInterMult_x (-1)
    have hrs1 : r₁.1 = s₁.1 := by
      have hmod : r₁.1 % (cuspShiftBranch (-1)).natInterMult (planeCoordGerm 0) = r₁.1 :=
        Nat.mod_eq_of_lt (by rw [hm_eq]; exact lt_of_lt_of_eq r₁.2 hn_eq)
      exact hmod.symm.trans h1
    have hrs2 : r₂.1 = s₂.1 := by
      have hmod : r₂.1 % (cuspShiftBranch (-1)).natInterMult (planeCoordGerm 0) = r₂.1 :=
        Nat.mod_eq_of_lt (by rw [hm_eq]; exact lt_of_lt_of_eq r₂.2 hn_eq)
      exact hmod.symm.trans h2
    by_cases h01 : r₁.1 = r₂.1
    · have hs_eq : s₁ = s₂ := Fin.ext (hrs1.symm.trans (h01.trans hrs2))
      have hr_eq : r₁ = r₂ := Fin.ext h01
      subst hr_eq; subst hs_eq; rfl
    · by_cases hc1 : c = -1
      · subst hc1
        have hr1_s1 : r₁ = s₁ := Fin.ext hrs1
        have hr2_s2 : r₂ = s₂ := Fin.ext hrs2
        rw [hr1_s1, hr2_s2, sub_self, sub_self]
      · rw [cuspShiftBranch_diag_val c (-1) hc1 hn hm r₁ s₁ hrs1,
          cuspShiftBranch_diag_val c (-1) hc1 hn hm r₂ s₂ hrs2]
  · intro r s₁ s₂ h1 hsne
    have hn_eq : (cuspShiftBranch c).natInterMult (planeCoordGerm 0) = 2 :=
      cuspShiftBranch_natInterMult_x c
    have hm_eq : (cuspShiftBranch (-1)).natInterMult (planeCoordGerm 0) = 2 :=
      cuspShiftBranch_natInterMult_x (-1)
    have hrs1 : r.1 = s₁.1 := by
      have hmod : r.1 % (cuspShiftBranch (-1)).natInterMult (planeCoordGerm 0) = r.1 :=
        Nat.mod_eq_of_lt (by rw [hm_eq]; exact lt_of_lt_of_eq r.2 hn_eq)
      exact hmod.symm.trans h1
    have hdiag_ge : ((3 : ℚ) : WithTop ℚ) ≤
        TauCeti.puiseuxField.addVal ℂ
          (puiseuxRootsOfBranch (cuspShiftBranch c) hn r -
            puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₁) := by
      by_cases hc1 : c = -1
      · subst hc1
        have hrs_eq : r = s₁ := Fin.ext hrs1
        rw [hrs_eq, sub_self, (TauCeti.puiseuxField.addVal ℂ).map_zero]; exact le_top
      · rw [cuspShiftBranch_diag_val c (-1) hc1 hn hm r s₁ hrs1]
    have hroots_eq :
        (puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₁ -
          puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₂) ^ 2 =
        4 * puiseuxBranchAlgHom (cuspShiftBranch (-1)) hm s₁ (planeCoordGerm 0) ^ 3 := by
      have hs_distinct : puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₁ ≠
          puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₂ :=
        fun h ↦ hsne (puiseuxRootsOfBranch_injective (cuspShiftBranch (-1)) hm h)
      have hsq : ∀ s : Fin ((cuspShiftBranch (-1)).natInterMult (planeCoordGerm 0)),
          (puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s +
            puiseuxBranchAlgHom (cuspShiftBranch (-1)) hm s (planeCoordGerm 0) ^ 3) ^ 2 =
          puiseuxBranchAlgHom (cuspShiftBranch (-1)) hm s (planeCoordGerm 0) ^ 3 := by
        intro s
        have hpoly0 : puiseuxBranchAlgHom (cuspShiftBranch (-1)) hm s (cuspShiftPoly (-1)) = 0 := by
          have hmem1 : cuspShiftPoly (-1) ∈ (cuspShiftBranch (-1)).branchPrime := by
            rw [cuspShiftBranch_branchPrime (-1)]; exact Ideal.subset_span rfl
          have hval := addVal_puiseuxBranchAlgHom (cuspShiftBranch (-1)) hm s (cuspShiftPoly (-1))
          rw [(AnalyticBranch.interMult_eq_top_iff _).mpr hmem1, ENat.map_top] at hval
          exact (TauCeti.puiseuxField.addVal ℂ).top_iff.mp hval
        dsimp [cuspShiftPoly] at hpoly0
        rw [map_sub, map_pow, map_sub, map_mul, AlgHom.commutes, map_pow,
          puiseuxBranchAlgHom_coordY, map_neg, map_one, neg_one_mul, sub_neg_eq_add,
          sub_eq_zero] at hpoly0
        exact hpoly0
      have hx_s :
          puiseuxBranchAlgHom (cuspShiftBranch (-1)) hm s₁ (planeCoordGerm 0) =
            puiseuxBranchAlgHom (cuspShiftBranch (-1)) hm s₂ (planeCoordGerm 0) := by
        rw [puiseuxBranchAlgHom_coordX, puiseuxBranchAlgHom_coordX]
      have h1_sq := hsq s₁
      have h2_sq := hsq s₂
      rw [← hx_s] at h2_sq
      set X := puiseuxBranchAlgHom (cuspShiftBranch (-1)) hm s₁ (planeCoordGerm 0) ^ 3
      set A := puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₁ + X
      set B := puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₂ + X
      have hAB_ne : A - B ≠ 0 := by
        have : A - B = puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₁ -
            puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₂ := by dsimp [A, B]; ring
        rw [this]; exact sub_ne_zero.mpr hs_distinct
      have hAB_sum : A + B = 0 := by
        have hdiff_sq : (A - B) * (A + B) = 0 := by
          calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
            _ = X - X := by rw [h1_sq, h2_sq]
            _ = 0 := sub_self X
        exact (mul_eq_zero.mp hdiff_sq).resolve_left hAB_ne
      have hB_eq : B = -A := eq_neg_of_add_eq_zero_right hAB_sum
      have hroot_diff :
          puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₁ -
            puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₂ = 2 * A := by
        calc puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₁ -
              puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₂ = A - B := by dsimp [A, B]; ring
          _ = 2 * A := by rw [hB_eq]; ring
      rw [hroot_diff]
      calc (2 * A) ^ 2 = 4 * A ^ 2 := by ring
        _ = 4 * X := by rw [h1_sq]
    have hval_diff :
        TauCeti.puiseuxField.addVal ℂ
          (puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₁ -
            puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₂) = ((3 / 2 : ℚ) : WithTop ℚ) := by
      have h2v :
          2 • TauCeti.puiseuxField.addVal ℂ
            (puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₁ -
              puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₂) = ((3 : ℚ) : WithTop ℚ) := by
        rw [← (TauCeti.puiseuxField.addVal ℂ).map_pow, hroots_eq,
          (TauCeti.puiseuxField.addVal ℂ).map_mul, (TauCeti.puiseuxField.addVal ℂ).map_pow,
          puiseuxBranchAlgHom_coordX, TauCeti.puiseuxField.addVal_single 1 one_ne_zero,
          ← map_ofNat (algebraMap ℂ (TauCeti.puiseuxField ℂ)) 4,
          addVal_algebraMap_ℂ (by norm_num : (4 : ℂ) ≠ 0)]
        norm_num
      cases hv : TauCeti.puiseuxField.addVal ℂ
          (puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₁ -
            puiseuxRootsOfBranch (cuspShiftBranch (-1)) hm s₂) with
      | top => rw [hv, two_nsmul, top_add] at h2v; simp at h2v
      | coe q =>
        rw [hv] at h2v
        norm_cast at h2v ⊢
        rw [nsmul_eq_mul] at h2v
        norm_num at h2v
        linarith
    rw [hval_diff]
    refine lt_of_lt_of_le ?_ hdiag_ge
    rw [WithTop.coe_lt_coe]
    norm_num

private lemma cuspShiftBranch_isPuiseuxApprox_coordX (c : ℂ) :
    IsPuiseuxApprox (cuspShiftBranch c) coordBranchX 2 := by
  have hn : 0 < (cuspShiftBranch c).natInterMult (planeCoordGerm 0) := by
    rw [cuspShiftBranch_natInterMult_x]; decide
  have hm : 0 < coordBranchX.natInterMult (planeCoordGerm 0) := by
    rw [AnalyticBranch.natInterMult_def, interMult_coordBranchX_planeCoordGerm.1]; decide
  refine ⟨hn, hm, by decide, by
    rw [cuspShiftBranch_natInterMult_x, AnalyticBranch.natInterMult_def,
      interMult_coordBranchX_planeCoordGerm.1]; norm_num, ?_, ?_⟩
  · intro r₁ r₂ s₁ s₂ _ _
    have hy1 := addVal_puiseuxBranchAlgHom (cuspShiftBranch c) hn r₁ (planeCoordGerm 1)
    have hy2 := addVal_puiseuxBranchAlgHom (cuspShiftBranch c) hn r₂ (planeCoordGerm 1)
    have hys1 := addVal_puiseuxBranchAlgHom coordBranchX hm s₁ (planeCoordGerm 1)
    have hys2 := addVal_puiseuxBranchAlgHom coordBranchX hm s₂ (planeCoordGerm 1)
    rw [puiseuxBranchAlgHom_coordY] at hy1 hy2 hys1 hys2
    rw [interMult_coordBranchX_planeCoordGerm.2] at hys1 hys2
    simp only [ENat.map_top] at hys1 hys2
    have hz1 : puiseuxRootsOfBranch coordBranchX hm s₁ = 0 :=
      (TauCeti.puiseuxField.addVal ℂ).top_iff.mp hys1
    have hz2 : puiseuxRootsOfBranch coordBranchX hm s₂ = 0 :=
      (TauCeti.puiseuxField.addVal ℂ).top_iff.mp hys2
    rw [hz1, hz2, sub_zero, sub_zero]
    exact hy1.trans hy2.symm
  · intro r s₁ s₂ _ hsne
    exfalso
    have hm1 : coordBranchX.natInterMult (planeCoordGerm 0) = 1 := by
      rw [AnalyticBranch.natInterMult_def, interMult_coordBranchX_planeCoordGerm.1]; rfl
    have h1 : s₁.1 < 1 := lt_of_lt_of_eq s₁.2 hm1
    have h2 : s₂.1 < 1 := lt_of_lt_of_eq s₂.2 hm1
    exact hsne (Fin.ext (by omega))

/-- **Concrete cusp-pair contact benchmark**: for `δ : t ↦ (t^2, t^3 + (1/2) t^6)` and
`δ' : t ↦ (t^2, t^3 - (1/2) t^6)` separated at step `ℓ = 2` by `ζ₁ : t ↦ (t^2, t^3 + t^6)` and
`ζ₂ : t ↦ (t^2, t^3 - t^6)` (with `e₁ = e'₁ = 1`, while at `ℓ = 1` the smooth approximation
`coordBranchX : t ↦ (t, 0)` has `e₀ = e'₀ = 2` and equal ratios `3/2`), we have
`planeCurveInterMult δ δ' = 9 = min (1 * planeCurveInterMult δ' ζ₁) (1 * planeCurveInterMult δ ζ₁)`
and
`planeCurveInterMult δ δ' = 9 =`
`min (1 * planeCurveInterMult δ' ζ₂) (1 * planeCurveInterMult δ ζ₂)`. -/
theorem cuspPairContactExample :
    let δ := cuspShiftBranch (1 / 2)
    let δ' := cuspShiftBranch (-1 / 2)
    let ζ₁ := cuspShiftBranch 1
    let ζ₂ := cuspShiftBranch (-1)
    let ζSeq : ℕ → AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)) :=
      fun k ↦ if k ≤ 1 then coordBranchX else δ
    have hsep : ∃ k, IsPuiseuxSepStep δ δ' ζSeq k := by
      refine ⟨2, ?_⟩
      rw [isPuiseuxSepStep_def]
      dsimp [ζSeq]
      rw [(planeCurveInterMult_eq_top_iff δ δ).mpr rfl,
        cuspShiftBranch_interMult (by norm_num : (-1 / 2 : ℂ) ≠ 1 / 2),
        cuspShiftBranch_natInterMult_x]
      simp
    puiseuxStepIndex δ δ' ζSeq hsep = 2 ∧
    planeCurveInterMult δ δ' = 9 ∧
    IsPuiseuxApprox δ coordBranchX 2 ∧
    IsPuiseuxApprox δ' coordBranchX 2 ∧
    IsPuiseuxApprox δ ζ₁ 1 ∧
    IsPuiseuxApprox δ' ζ₁ 1 ∧
    IsPuiseuxApprox δ ζ₂ 1 ∧
    IsPuiseuxApprox δ' ζ₂ 1 ∧
    planeCurveInterMult δ δ' =
      min ((1 : ℕ∞) * planeCurveInterMult δ' ζ₁) ((1 : ℕ∞) * planeCurveInterMult δ ζ₁) ∧
    planeCurveInterMult δ δ' =
      min ((1 : ℕ∞) * planeCurveInterMult δ' ζ₂) ((1 : ℕ∞) * planeCurveInterMult δ ζ₂) := by
  dsimp only
  let δ := cuspShiftBranch (1 / 2)
  let δ' := cuspShiftBranch (-1 / 2)
  let ζ₁ := cuspShiftBranch 1
  let ζ₂ := cuspShiftBranch (-1)
  let ζSeq : ℕ → AnalyticBranch PlaneGerm := fun k ↦ if k ≤ 1 then coordBranchX else δ
  have hsep2 : IsPuiseuxSepStep δ δ' ζSeq 2 := by
    rw [isPuiseuxSepStep_def]
    dsimp [ζSeq]
    rw [(planeCurveInterMult_eq_top_iff δ δ).mpr rfl,
      cuspShiftBranch_interMult (by norm_num : (-1 / 2 : ℂ) ≠ 1 / 2),
      cuspShiftBranch_natInterMult_x]
    simp
  have hsep : ∃ k, IsPuiseuxSepStep δ δ' ζSeq k := ⟨2, hsep2⟩
  have hspan_x : coordBranchX.branchPrime = Ideal.span {planeCoordGerm 1} := by
    have hn_cx : 0 < coordBranchX.natInterMult (planeCoordGerm 0) := by
      rw [AnalyticBranch.natInterMult_def, interMult_coordBranchX_planeCoordGerm.1]; decide
    have hmem : planeCoordGerm 1 ∈ coordBranchX.branchPrime :=
      (AnalyticBranch.interMult_eq_top_iff coordBranchX).mp interMult_coordBranchX_planeCoordGerm.2
    rw [branchPrime_eq_span_planeBranchGenerator] at hmem ⊢
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
    have hy1 : coordBranchY.interMult (planeCoordGerm 1) = 1 := by
      rw [AnalyticBranch.interMult_def, coordBranchY_param_planeCoordGerm 1, ite_eq_left rfl,
        taylorSeriesAlgHom_uniformizer, PowerSeries.order_X]
    have hy_gen : coordBranchY.interMult (planeBranchGenerator coordBranchX) = 1 := by
      rw [planeBranchGenerator_def, dite_eq_left hn_cx, AnalyticBranch.interMult_def,
        weierstrassPolyOfBranch_def]
      dsimp only
      rw [map_add, map_pow, map_sum]
      have hsum0 :
          ∑ j ∈ Finset.range (coordBranchX.natInterMult (planeCoordGerm 0)),
            coordBranchY.param
              (pullbackAlgHom (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
                ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0) rfl
                (ofAnalyticAt ((exists_weierstrassCoeff_analytic coordBranchX hn_cx).choose j)
                  ((exists_weierstrassCoeff_analytic coordBranchX hn_cx).choose_spec.choose j)) *
                planeCoordGerm 1 ^ j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have h0 :
            coordBranchY.param
              (pullbackAlgHom (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
                ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0) rfl
                (ofAnalyticAt ((exists_weierstrassCoeff_analytic coordBranchX hn_cx).choose j)
                  ((exists_weierstrassCoeff_analytic coordBranchX hn_cx).choose_spec.choose j))) =
              0 := by
          rw [coordBranchY_def, coordAxisBranch_param, pullbackAlgHom_apply, pullbackAlgHom_apply,
            pullback_ofAnalyticAt _ _ rfl _ (by simpa using
              (exists_weierstrassCoeff_analytic coordBranchX hn_cx).choose_spec.choose j),
            pullback_ofAnalyticAt, ← ofAnalyticAt_zero]
          exact ofAnalyticAt_congr (.of_forall fun t ↦ by
            simp [(exists_weierstrassCoeff_analytic coordBranchX hn_cx).choose_spec.choose_spec.1
              j hj])
        rw [map_mul, h0, zero_mul]
      rw [hsum0, add_zero, map_pow, PowerSeries.order_pow, coordBranchY_param_planeCoordGerm 1,
        ite_eq_left rfl, taylorSeriesAlgHom_uniformizer, PowerSeries.order_X,
        AnalyticBranch.natInterMult_def, interMult_coordBranchX_planeCoordGerm.1]
      rfl
    rw [ha, AnalyticBranch.interMult_mul, hy_gen] at hy1
    have ha0 : coordBranchY.interMult a = 0 := by
      cases h : coordBranchY.interMult a with
      | top => rw [h] at hy1; simp at hy1
      | coe m =>
        rw [h] at hy1
        norm_cast at hy1
        have : m = 0 := by omega
        subst this; rfl
    rw [ha, Ideal.span_singleton_mul_right_unit ((coordBranchY.interMult_eq_zero_iff).mp ha0)]
  have hinter_cx : ∀ c : ℂ, planeCurveInterMult (cuspShiftBranch c) coordBranchX = 3 := by
    intro c
    rw [planeCurveInterMult_eq_interMult_of_span (cuspShiftBranch c) coordBranchX hspan_x,
      ← AnalyticBranch.natCast_natInterMult _ (fun hm ↦ by
        have h1 : (cuspShiftBranch c).interMult (planeCoordGerm 1) = ⊤ :=
          (AnalyticBranch.interMult_eq_top_iff _).mpr hm
        have h2 := congrArg ENat.toNat h1
        rw [← AnalyticBranch.natInterMult_def, cuspShiftBranch_natInterMult_y] at h2
        simp at h2),
      cuspShiftBranch_natInterMult_y]
    rfl
  have hidx : puiseuxStepIndex δ δ' ζSeq hsep = 2 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      exact puiseuxStepIndex_min δ δ' ζSeq hsep hgt hsep2
    · by_contra hlt
      push Not at hlt
      have hspec := puiseuxStepIndex_spec δ δ' ζSeq hsep
      have hle1 : puiseuxStepIndex δ δ' ζSeq hsep ≤ 1 := Nat.le_of_lt_succ hlt
      rw [isPuiseuxSepStep_def] at hspec
      dsimp [ζSeq] at hspec
      rw [ite_eq_left hle1, hinter_cx, hinter_cx, cuspShiftBranch_natInterMult_x,
        cuspShiftBranch_natInterMult_x] at hspec
      exact hspec rfl
  refine ⟨hidx,
    cuspShiftBranch_interMult (by norm_num : (1 / 2 : ℂ) ≠ -1 / 2),
    cuspShiftBranch_isPuiseuxApprox_coordX (1 / 2),
    cuspShiftBranch_isPuiseuxApprox_coordX (-1 / 2),
    cuspShiftBranch_isPuiseuxApprox (1 / 2),
    cuspShiftBranch_isPuiseuxApprox (-1 / 2),
    cuspShiftBranch_isPuiseuxApprox_neg (1 / 2),
    cuspShiftBranch_isPuiseuxApprox_neg (-1 / 2),
    ?_, ?_⟩
  · rw [cuspShiftBranch_interMult (by norm_num : (1 / 2 : ℂ) ≠ -1 / 2),
      cuspShiftBranch_interMult (by norm_num : (-1 / 2 : ℂ) ≠ 1),
      cuspShiftBranch_interMult (by norm_num : (1 / 2 : ℂ) ≠ 1)]
    norm_num
  · rw [cuspShiftBranch_interMult (by norm_num : (1 / 2 : ℂ) ≠ -1 / 2),
      cuspShiftBranch_interMult (by norm_num : (-1 / 2 : ℂ) ≠ -1),
      cuspShiftBranch_interMult (by norm_num : (1 / 2 : ℂ) ≠ -1)]
    norm_num

end CuspPairBenchmark

end AlgebraicGeometry
