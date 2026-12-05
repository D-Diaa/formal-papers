module

public import PaperLib.AlgebraicGeometry.PlaneCurveBranch.PuiseuxParametrization

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Order.WithBot
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.Analysis.Analytic.Hadamard
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.RingTheory.LaurentSeries.Puiseux.Valuation

/-!
# Weierstrass Polynomials and Symmetric Plane Curve Intersection Multiplicity

Convergent Weierstrass polynomial generators for branch prime ideals in
`TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)`, symmetric plane curve intersection multiplicity
`[δ, δ'] ∈ ℕ∞`, the sum-of-Puiseux-valuations formula over conjugate roots, and the coincidence
criterion `[δ, δ'] = ⊤ ↔ δ.branchPrime = δ'.branchPrime`.

## Main declarations

* `AlgebraicGeometry.weierstrassPolyOfBranch`,
  `AlgebraicGeometry.exists_weierstrassPolyOfBranch_eq`,
  `AlgebraicGeometry.planeBranchGenerator`,
  `AlgebraicGeometry.branchPrime_eq_span_planeBranchGenerator`: convergent Weierstrass polynomial
  and principal generator of `δ.branchPrime` for every analytic plane curve branch.
* `AlgebraicGeometry.natInterMult_coordX_pos_iff_notMem_branchPrime`,
  `AlgebraicGeometry.natInterMult_coordX_pos_iff_interMult_ne_top`: equivalences showing that
  `0 < δ.natInterMult (planeCoordGerm 0)` encodes non-verticality
  `planeCoordGerm 0 ∉ δ.branchPrime` (i.e., `δ.interMult (planeCoordGerm 0) ≠ ⊤`).
* `AlgebraicGeometry.planeCurveInterMult`, `AlgebraicGeometry.planeCurveInterMult_symm`,
  `AlgebraicGeometry.planeCurveInterMult_eq_top_iff`,
  `AlgebraicGeometry.planeCurveInterMult_eq_interMult_of_span`,
  `AlgebraicGeometry.planeCurveInterMult_eq_sum_puiseuxVal`: symmetric plane curve intersection
  multiplicity `[δ, δ'] ∈ ℕ∞`, agreement with `δ.interMult h` when
  `δ'.branchPrime = Ideal.span {h}`, and the sum-of-valuations formula over Puiseux roots.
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

private lemma analyticAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E} (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) a) :
    AnalyticAt ℂ (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | @insert i s hi ih =>
    have h1 : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [h1]
    exact (hf i).add ih

private lemma ofAnalyticAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E} (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) a) :
    ofAnalyticAt (fun x ↦ ∑ i ∈ s, f i x) (analyticAt_finset_sum s f hf) =
      ∑ i ∈ s, ofAnalyticAt (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ofAnalyticAt_zero
  | @insert i s hi ih =>
    have h1 : ofAnalyticAt (fun x ↦ ∑ j ∈ insert i s, f j x)
        (analyticAt_finset_sum (insert i s) f hf) =
      ofAnalyticAt (fun x ↦ f i x + ∑ j ∈ s, f j x)
        ((hf i).add (analyticAt_finset_sum s f hf)) :=
      ofAnalyticAt_congr (.of_forall fun x ↦ Finset.sum_insert hi)
    have h2 : ofAnalyticAt (fun x ↦ f i x + ∑ j ∈ s, f j x)
        ((hf i).add (analyticAt_finset_sum s f hf)) =
      ofAnalyticAt (f i) (hf i) +
        ofAnalyticAt (fun x ↦ ∑ j ∈ s, f j x) (analyticAt_finset_sum s f hf) :=
      (ofAnalyticAt_congr (.of_forall fun _ ↦ rfl)).trans
        (ofAnalyticAt_add (f i) (fun x ↦ ∑ j ∈ s, f j x) (hf i)
          (analyticAt_finset_sum s f hf))
    rw [h1, h2, ih, Finset.sum_insert hi]

section WeierstrassAndGenerators

private noncomputable def pullbackProj0 : LineGerm →ₐ[ℂ] PlaneGerm :=
  pullbackAlgHom (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0) rfl

private lemma pullbackProj0_ofAnalyticAt (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    pullbackProj0 (ofAnalyticAt f hf) =
      ofAnalyticAt (fun z : Fin 2 → ℂ ↦ f (z 0))
        (hf.comp_of_eq
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0) rfl) :=
  (pullbackAlgHom_apply _ _ _ _).trans (pullback_ofAnalyticAt _ _ _ _ _)

/-- The convergent Weierstrass polynomial `w_δ ∈ analyticGerms ℂ (0 : Fin 2 → ℂ)` of degree
`n = δ.natInterMult (planeCoordGerm 0)` associated to a non-vertical analytic plane branch `δ`. -/
noncomputable def weierstrassPolyOfBranch
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    analyticGerms ℂ (0 : Fin 2 → ℂ) :=
  let c := (exists_weierstrassCoeff_analytic δ hn).choose
  let hc := (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose
  let proj₀ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
  planeCoordGerm 1 ^ δ.natInterMult (planeCoordGerm 0) +
    ∑ j ∈ Finset.range (δ.natInterMult (planeCoordGerm 0)),
      pullbackAlgHom proj₀ (proj₀.analyticAt 0) rfl (ofAnalyticAt (c j) (hc j)) *
        planeCoordGerm 1 ^ j

/-- Definitional unfolding of `weierstrassPolyOfBranch`. Prefer
`exists_weierstrassPolyOfBranch_eq` when internal choice witnesses are not needed. -/
theorem weierstrassPolyOfBranch_def
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    weierstrassPolyOfBranch δ hn =
      let c := (exists_weierstrassCoeff_analytic δ hn).choose
      let hc := (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose
      let proj₀ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
      planeCoordGerm 1 ^ δ.natInterMult (planeCoordGerm 0) +
        ∑ j ∈ Finset.range (δ.natInterMult (planeCoordGerm 0)),
          pullbackAlgHom proj₀ (proj₀.analyticAt 0) rfl (ofAnalyticAt (c j) (hc j)) *
            planeCoordGerm 1 ^ j := rfl

/-- Characterization of `weierstrassPolyOfBranch` without exposing internal choice witnesses:
it is a monic polynomial in `y` of degree `n = δ.natInterMult (planeCoordGerm 0)` whose
coefficients are analytic germs in `x` vanishing at `0`. -/
theorem exists_weierstrassPolyOfBranch_eq
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    ∃ (c : ℕ → ℂ → ℂ) (hc : ∀ j, AnalyticAt ℂ (c j) 0),
      (∀ j < δ.natInterMult (planeCoordGerm 0), c j 0 = 0) ∧
      weierstrassPolyOfBranch δ hn =
        planeCoordGerm 1 ^ δ.natInterMult (planeCoordGerm 0) +
          ∑ j ∈ Finset.range (δ.natInterMult (planeCoordGerm 0)),
            pullbackAlgHom
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0)
              rfl (ofAnalyticAt (c j) (hc j)) *
              planeCoordGerm 1 ^ j :=
  ⟨(exists_weierstrassCoeff_analytic δ hn).choose,
    (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose,
    (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose_spec.1,
    rfl⟩

/-- The Weierstrass polynomial `weierstrassPolyOfBranch δ hn` lies in `δ.branchPrime`. -/
theorem weierstrassPolyOfBranch_mem_branchPrime
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    weierstrassPolyOfBranch δ hn ∈ δ.branchPrime := by
  rw [AnalyticBranch.mem_branchPrime_iff]
  let n := δ.natInterMult (planeCoordGerm 0)
  let c := (exists_weierstrassCoeff_analytic δ hn).choose
  let hc := (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose
  let hvan := (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose_spec.2.1
  obtain ⟨gx, hgx, hgx_eq⟩ := exists_ofAnalyticAt (δ.param (planeCoordGerm 0))
  obtain ⟨gy, hgy, hgy_eq⟩ := exists_ofAnalyticAt (δ.param (planeCoordGerm 1))
  have hgx0 : gx 0 = 0 := by
    have h0 : eval 0 (δ.param (planeCoordGerm 0)) = 0 := by
      rw [← localEval_analyticGerms, localEval_map, localEval_analyticGerms,
        planeCoordGerm_def, eval_coordGerm]
    rwa [← hgx_eq, eval_ofAnalyticAt] at h0
  have hgy0 : gy 0 = 0 := by
    have h0 : eval 0 (δ.param (planeCoordGerm 1)) = 0 := by
      rw [← localEval_analyticGerms, localEval_map, localEval_analyticGerms,
        planeCoordGerm_def, eval_coordGerm]
    rwa [← hgy_eq, eval_ofAnalyticAt] at h0
  have hg_pair : AnalyticAt ℂ (fun t : ℂ ↦ ![gx t, gy t]) 0 :=
    AnalyticAt.pi fun i ↦ by fin_cases i <;> assumption
  have hg_pair0 : (![gx 0, gy 0] : Fin 2 → ℂ) = 0 := by ext i; fin_cases i <;> simp [hgx0, hgy0]
  have hpull : pullbackAlgHom (fun t : ℂ ↦ ![gx t, gy t]) hg_pair hg_pair0 = δ.param := by
    refine planeGerm_algHom_ext ?_ ?_
    · rw [pullback_planeCoordGerm_general hg_pair hg_pair0 0]; exact hgx_eq
    · rw [pullback_planeCoordGerm_general hg_pair hg_pair0 1]; exact hgy_eq
  have hy_pull :
      pullbackAlgHom (fun t : ℂ ↦ ![gx t, gy t]) hg_pair hg_pair0 (planeCoordGerm 1) =
        ofAnalyticAt gy hgy := by
    rw [pullback_planeCoordGerm_general hg_pair hg_pair0 1]
    exact ofAnalyticAt_congr (.of_forall fun _ ↦ rfl)
  rw [← hpull, weierstrassPolyOfBranch_def]
  change (pullbackAlgHom (fun t : ℂ ↦ ![gx t, gy t]) hg_pair hg_pair0)
    (planeCoordGerm 1 ^ n + ∑ j ∈ Finset.range n,
      pullbackProj0 (ofAnalyticAt (c j) (hc j)) * planeCoordGerm 1 ^ j) = 0
  rw [map_add, map_pow, map_sum, hy_pull]
  let f_term : ℕ → ℂ → ℂ := fun j t ↦ c j (gx t) * gy t ^ j
  have hf_term : ∀ j : ℕ, AnalyticAt ℂ (f_term j) 0 := fun j ↦
    ((hc j).comp_of_eq hgx hgx0).mul (hgy.pow j)
  have hterm : ∀ j ∈ Finset.range n,
      pullbackAlgHom (fun t : ℂ ↦ ![gx t, gy t]) hg_pair hg_pair0
        (pullbackProj0 (ofAnalyticAt (c j) (hc j)) * planeCoordGerm 1 ^ j) =
      ofAnalyticAt (f_term j) (hf_term j) := by
    intro j _
    rw [map_mul, map_pow, hy_pull, pullbackProj0_ofAnalyticAt, pullbackAlgHom_apply,
      pullback_ofAnalyticAt (fun t : ℂ ↦ ![gx t, gy t]) hg_pair hg_pair0,
      ← ofAnalyticAt_pow_ℂ, ← ofAnalyticAt_mul]
    exact ofAnalyticAt_congr (.of_forall fun _ ↦ rfl)
  rw [Finset.sum_congr rfl hterm, ← ofAnalyticAt_finset_sum (Finset.range n) f_term hf_term,
    ← ofAnalyticAt_pow_ℂ, ← ofAnalyticAt_add (fun t ↦ gy t ^ n)
      (fun t ↦ ∑ j ∈ Finset.range n, f_term j t) (hgy.pow n)
      (analyticAt_finset_sum (Finset.range n) f_term hf_term), ← ofAnalyticAt_zero]
  refine ofAnalyticAt_congr ?_
  filter_upwards [hvan gx gy hgx hgy hgx_eq hgy_eq] with t ht
  simpa [f_term] using ht

private lemma puiseuxBranchAlgHom_pullback_proj0
    (δ : AnalyticBranch PlaneGerm) (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (r : Fin (δ.natInterMult (planeCoordGerm 0)))
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    puiseuxBranchAlgHom δ hn r
        (pullbackAlgHom (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0) rfl
          (ofAnalyticAt f hf)) =
      TauCeti.puiseuxField.levelEmbedding ℂ 1
        (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt f hf) : LaurentSeries ℂ) := by
  change puiseuxBranchAlgHom δ hn r (pullbackProj0 (ofAnalyticAt f hf)) = _
  let Φ := puiseuxBranchAlgHom δ hn r
  let lhs := Φ (pullbackProj0 (ofAnalyticAt f hf))
  let rhs := TauCeti.puiseuxField.levelEmbedding ℂ 1
    (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt f hf) : LaurentSeries ℂ)
  rw [← sub_eq_zero, ← ZeroMemClass.coe_eq_zero, ← HahnSeries.orderTop_eq_top,
    ← TauCeti.puiseuxField.addVal_apply, WithTop.eq_top_iff_forall_gt]
  intro q
  obtain ⟨N, hNq⟩ := exists_nat_gt q
  let P : Polynomial ℂ := (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt f hf)).trunc (N + 1)
  have hline_ord :
      (N + 1 : ℕ∞) ≤
        PowerSeries.order (taylorSeriesAlgHom (0 : ℂ)
          (ofAnalyticAt f hf - Polynomial.aeval (uniformizer (0 : ℂ)) P)) := by
    rw [PowerSeries.le_order_iff]
    intro m hm
    have hm' : m < N + 1 := by exact_mod_cast hm
    simp only [map_sub, Polynomial.aeval_eq_sum_range, map_sum]
    have hP_coeff :
        (∑ i ∈ Finset.range (P.natDegree + 1),
          PowerSeries.coeff m ((taylorSeriesAlgHom (0 : ℂ))
            (P.coeff i • uniformizer (0 : ℂ) ^ i))) =
        P.coeff m := by
      simp_rw [map_smul, map_pow, taylorSeriesAlgHom_uniformizer]
      simp only [PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single m]
      · simp
      · intro i _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm
      · intro hnot
        rw [Finset.mem_range, not_lt] at hnot
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hnot]
    rw [hP_coeff, PowerSeries.coeff_trunc,
      ite_eq_left_iff.mpr (fun hnot ↦ (hnot hm').elim),
      sub_self]
  have hline_div : uniformizer (0 : ℂ) ^ (N + 1) ∣
      (ofAnalyticAt f hf - Polynomial.aeval (uniformizer (0 : ℂ)) P) := by
    by_cases h0 : ofAnalyticAt f hf - Polynomial.aeval (uniformizer (0 : ℂ)) P = 0
    · rw [h0]; exact dvd_zero _
    · obtain ⟨k, u, hk, -⟩ := exists_eq_uniformizer_pow_mul_unit h0
      rw [hk, map_mul, map_pow, taylorSeriesAlgHom_uniformizer, PowerSeries.order_mul,
        PowerSeries.order_X_pow, PowerSeries.order_zero_of_isUnit (u.isUnit.map _), add_zero]
        at hline_ord
      have hle_k : N + 1 ≤ k := WithTop.coe_le_coe.mp (by exact_mod_cast hline_ord)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle_k
      conv_rhs => rw [hk, pow_add, mul_assoc]
      exact dvd_mul_right _ _
  obtain ⟨q_line, hq_line⟩ := hline_div
  have hplane_eq :
      pullbackProj0 (ofAnalyticAt f hf) - Polynomial.aeval (planeCoordGerm 0) P =
      planeCoordGerm 0 ^ (N + 1) * pullbackProj0 q_line := by
    have hproj_u : pullbackProj0 (uniformizer (0 : ℂ)) = planeCoordGerm 0 := by
      rw [uniformizer_def, pullbackProj0_ofAnalyticAt, planeCoordGerm_eq_ofAnalyticAt]
      exact ofAnalyticAt_congr (.of_forall fun z ↦ by simp)
    have hP_pull :
        pullbackProj0 (Polynomial.aeval (uniformizer (0 : ℂ)) P) =
        Polynomial.aeval (planeCoordGerm 0) P := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_pow, hproj_u]
    rw [← hP_pull, ← map_sub, hq_line, map_mul, map_pow, hproj_u]
  have hP_puiseux :
      Φ (Polynomial.aeval (planeCoordGerm 0) P) =
        TauCeti.puiseuxField.levelEmbedding ℂ 1 ((P : PowerSeries ℂ) : LaurentSeries ℂ) := by
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.coe_add, ihp, ihq]
    | monomial i a =>
      have hmon : PowerSeries.monomial i a = a • (PowerSeries.X ^ i : PowerSeries ℂ) := by
        ext m
        simp [PowerSeries.coeff_monomial, PowerSeries.coeff_X_pow]
      rw [Polynomial.aeval_monomial, map_mul, AlgHom.commutes,
        map_pow, puiseuxBranchAlgHom_coordX, TauCeti.puiseuxField.single_pow, one_pow,
        mul_one, Polynomial.coe_monomial, hmon, PowerSeries.smul_eq_C_mul,
        map_mul (HahnSeries.ofPowerSeries ℤ ℂ), HahnSeries.ofPowerSeries_C,
        map_mul (TauCeti.puiseuxField.levelEmbedding ℂ 1)]
      have hCa : HahnSeries.C a = algebraMap ℂ (LaurentSeries ℂ) a := by
        rw [IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) (LaurentSeries ℂ),
          PowerSeries.algebraMap_eq]
        exact (HahnSeries.ofPowerSeries_C a).symm
      rw [hCa, AlgHom.commutes (TauCeti.puiseuxField.levelEmbedding ℂ 1)]
      congr 1
      apply Subtype.ext
      rw [TauCeti.puiseuxField.coe_levelEmbedding,
        HahnSeries.ofPowerSeries_X_pow, _root_.LaurentSeries.ramifiedEmbedding_single,
        TauCeti.puiseuxField.coe_single]
      simp
  have hsplit :
      lhs - rhs =
        Φ (pullbackProj0 (ofAnalyticAt f hf) - Polynomial.aeval (planeCoordGerm 0) P) -
        TauCeti.puiseuxField.levelEmbedding ℂ 1
          ((taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt f hf) - (P : PowerSeries ℂ) :
            PowerSeries ℂ) : LaurentSeries ℂ) := by
    dsimp [lhs, rhs]
    rw [map_sub, hP_puiseux, map_sub (HahnSeries.ofPowerSeries ℤ ℂ), map_sub]
    ring
  have hval1 :
      (((N + 1 : ℕ) : ℚ) : WithTop ℚ) ≤
        TauCeti.puiseuxField.addVal ℂ
          (Φ (pullbackProj0 (ofAnalyticAt f hf) - Polynomial.aeval (planeCoordGerm 0) P)) := by
    have hnonneg : (0 : WithTop ℚ) ≤
        TauCeti.puiseuxField.addVal ℂ (Φ (pullbackProj0 q_line)) := by
      dsimp [Φ]
      rw [addVal_puiseuxBranchAlgHom]
      cases δ.interMult (pullbackProj0 q_line) with
      | top => exact le_top
      | coe m => exact WithTop.coe_le_coe.mpr (by positivity)
    rw [hplane_eq, map_mul, map_pow, puiseuxBranchAlgHom_coordX,
      (TauCeti.puiseuxField.addVal ℂ).map_mul, (TauCeti.puiseuxField.addVal ℂ).map_pow,
      TauCeti.puiseuxField.addVal_single 1 one_ne_zero, ← WithTop.coe_nsmul,
      nsmul_eq_mul, mul_one]
    calc (((N + 1 : ℕ) : ℚ) : WithTop ℚ)
        = (((N + 1 : ℕ) : ℚ) : WithTop ℚ) + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add le_rfl hnonneg
  have hval2 :
      (((N + 1 : ℕ) : ℚ) : WithTop ℚ) ≤
        TauCeti.puiseuxField.addVal ℂ
          (TauCeti.puiseuxField.levelEmbedding ℂ 1
            ((taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt f hf) - (P : PowerSeries ℂ) :
              PowerSeries ℂ) : LaurentSeries ℂ)) := by
    rw [TauCeti.puiseuxField.addVal_levelEmbedding 1, PowerSeries.orderTop_coe]
    have hle : (N + 1 : ℕ∞) ≤
        (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt f hf) - (P : PowerSeries ℂ)).order := by
      rw [PowerSeries.le_order_iff]
      intro m hm
      have hm' : m < N + 1 := by exact_mod_cast hm
      rw [map_sub (PowerSeries.coeff m), Polynomial.coeff_coe, PowerSeries.coeff_trunc,
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot hm').elim), sub_self]
    cases hord : (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt f hf) - (P : PowerSeries ℂ)).order with
    | top => simp
    | coe k =>
      rw [hord] at hle
      have hle_k : N + 1 ≤ k := by exact_mod_cast hle
      dsimp [ENat.map, WithTop.map, Option.map]
      refine WithTop.coe_le_coe.mpr ?_
      rw [← div_one ((N + 1 : ℕ) : ℚ)]
      exact div_le_div_of_nonneg_right (c := (1 : ℚ))
        (by exact_mod_cast hle_k) (by norm_num)
  rw [hsplit]
  have hlt : (q : WithTop ℚ) < (((N + 1 : ℕ) : ℚ) : WithTop ℚ) := by
    rw [WithTop.coe_lt_coe]
    exact lt_trans hNq (by exact_mod_cast Nat.lt_succ_self N)
  exact lt_of_lt_of_le hlt ((TauCeti.puiseuxField.addVal ℂ).map_sub_le hval1 hval2)

/-- Evaluation of `puiseuxBranchAlgHom` on a convergent Weierstrass polynomial. -/
theorem puiseuxBranchAlgHom_weierstrassPoly
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (hn' : 0 < δ'.natInterMult (planeCoordGerm 0))
    (r : Fin (δ.natInterMult (planeCoordGerm 0))) :
    puiseuxBranchAlgHom δ hn r (weierstrassPolyOfBranch δ' hn') =
      ∏ r' : Fin (δ'.natInterMult (planeCoordGerm 0)),
        (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r') := by
  let c' := (exists_weierstrassCoeff_analytic δ' hn').choose
  let hc' := (exists_weierstrassCoeff_analytic δ' hn').choose_spec.choose
  let hroots := (exists_weierstrassCoeff_analytic δ' hn').choose_spec.choose_spec.2.2.1
  rw [weierstrassPolyOfBranch_def]
  dsimp only
  rw [map_add, map_pow, map_sum, puiseuxBranchAlgHom_coordY]
  have hsum :
      ∑ j ∈ Finset.range (δ'.natInterMult (planeCoordGerm 0)),
        puiseuxBranchAlgHom δ hn r
          (pullbackAlgHom (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0) rfl
            (ofAnalyticAt (c' j) (hc' j)) * planeCoordGerm 1 ^ j) =
      ∑ j ∈ Finset.range (δ'.natInterMult (planeCoordGerm 0)),
        TauCeti.puiseuxField.levelEmbedding ℂ 1
          (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (c' j) (hc' j)) : LaurentSeries ℂ) *
          puiseuxRootsOfBranch δ hn r ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, puiseuxBranchAlgHom_coordY,
      puiseuxBranchAlgHom_pullback_proj0 δ hn r (c' j) (hc' j)]
  rw [hsum]
  exact hroots hn' (puiseuxRootsOfBranch δ hn r)

/-- Canonical principal generator of `δ.branchPrime` in `analyticGerms ℂ (0 : Fin 2 → ℂ)`:
`weierstrassPolyOfBranch δ hn` when `0 < δ.natInterMult (planeCoordGerm 0)`, and
`planeCoordGerm 0` for the vertical branch. -/
noncomputable def planeBranchGenerator
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) :
    analyticGerms ℂ (0 : Fin 2 → ℂ) :=
  if hn : 0 < δ.natInterMult (planeCoordGerm 0) then
    weierstrassPolyOfBranch δ hn
  else
    planeCoordGerm 0

/-- Definitional unfolding of `planeBranchGenerator`. -/
theorem planeBranchGenerator_def
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) :
    planeBranchGenerator δ =
      if hn : 0 < δ.natInterMult (planeCoordGerm 0) then
        weierstrassPolyOfBranch δ hn
      else
        planeCoordGerm 0 :=
  rfl

/-- The canonical generator `planeBranchGenerator δ` lies in `δ.branchPrime`. -/
theorem planeBranchGenerator_mem_branchPrime
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) :
    planeBranchGenerator δ ∈ δ.branchPrime := by
  rw [planeBranchGenerator_def]
  split_ifs with hn
  · exact weierstrassPolyOfBranch_mem_branchPrime δ hn
  · rw [AnalyticBranch.natInterMult_def, not_lt, Nat.le_zero, ENat.toNat_eq_zero,
      AnalyticBranch.interMult_eq_top_iff] at hn
    rcases hn with h0 | hmem
    · exfalso
      have h1 : (1 : ℕ∞) ≤ δ.interMult (planeCoordGerm 0) :=
        δ.one_le_interMult_iff.mpr (by
          rw [TauCeti.analyticGerms.mem_maximalIdeal_iff, planeCoordGerm_def, eval_coordGerm])
      rw [h0] at h1
      exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) h1
    · exact hmem

/-- **Symmetric plane curve intersection multiplicity** `[δ, δ'] ∈ ℕ∞` of two analytic plane
curve branches in `analyticGerms ℂ (0 : Fin 2 → ℂ)`. -/
noncomputable def planeCurveInterMult
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) : ℕ∞ :=
  δ.interMult (planeBranchGenerator δ')

/-- Definitional unfolding of `planeCurveInterMult`. -/
theorem planeCurveInterMult_def
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) :
    planeCurveInterMult δ δ' = δ.interMult (planeBranchGenerator δ') :=
  rfl

/-- **Sum-of-Puiseux-valuations formula**: for non-vertical plane curve branches `δ, δ'` with
`n = δ.natInterMult (planeCoordGerm 0) > 0` and `n' = δ'.natInterMult (planeCoordGerm 0) > 0`,
`planeCurveInterMult δ δ'` equals the sum of the rational valuations `v_x(y^{(r)} - y'^{(r')})`
over all `r : Fin n` and `r' : Fin n'`. -/
theorem planeCurveInterMult_eq_sum_puiseuxVal
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (hn' : 0 < δ'.natInterMult (planeCoordGerm 0)) :
    ((planeCurveInterMult δ δ').map (Nat.cast : ℕ → ℚ)) =
      ∑ r : Fin (δ.natInterMult (planeCoordGerm 0)),
        ∑ r' : Fin (δ'.natInterMult (planeCoordGerm 0)),
          TauCeti.puiseuxField.addVal ℂ
            (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r') := by
  let n := δ.natInterMult (planeCoordGerm 0)
  have hgen : planeBranchGenerator δ' = weierstrassPolyOfBranch δ' hn' := dite_eq_left hn'
  rw [planeCurveInterMult_def, hgen]
  have hper_r : ∀ r : Fin n,
      (δ.interMult (weierstrassPolyOfBranch δ' hn')).map
          (fun m : ℕ ↦ (m : ℚ) / n) =
        ∑ r' : Fin (δ'.natInterMult (planeCoordGerm 0)),
          TauCeti.puiseuxField.addVal ℂ
            (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r') := by
    intro r
    have hprod_val :
        TauCeti.puiseuxField.addVal ℂ
            (∏ r' : Fin (δ'.natInterMult (planeCoordGerm 0)),
              (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r')) =
          ∑ r' : Fin (δ'.natInterMult (planeCoordGerm 0)),
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r') := by
      induction (Finset.univ : Finset (Fin (δ'.natInterMult (planeCoordGerm 0)))) using
        Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          (TauCeti.puiseuxField.addVal ℂ).map_mul, ih]
    rw [← addVal_puiseuxBranchAlgHom δ hn r (weierstrassPolyOfBranch δ' hn'),
      puiseuxBranchAlgHom_weierstrassPoly δ δ' hn hn' r, hprod_val]
  have hsum_r := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun r _ ↦ hper_r r
  rw [Finset.sum_const, Finset.card_fin] at hsum_r
  rw [← hsum_r]
  cases δ.interMult (weierstrassPolyOfBranch δ' hn') with
  | top =>
    simp only [ENat.map_top]
    cases h_n : n with
    | zero => exact (Nat.lt_irrefl 0 (h_n ▸ hn)).elim
    | succ m => rfl
  | coe m =>
    dsimp [ENat.map, WithTop.map, Option.map]
    simp only [← WithTop.coe_natCast]
    congr 1
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact (mul_div_cancel₀ (m : ℚ) hn_ne).symm

private lemma exists_differentiableOn_mul_prod_sub {ι : Type*} (S : Finset ι)
    {R : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    {a : ι → ℂ} (hinj : Function.Injective a)
    (ha : ∀ r ∈ S, a r ∈ Metric.ball (0 : ℂ) R ∧ f (a r) = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.closedBall 0 R) ∧
      ∀ y ∈ Metric.closedBall (0 : ℂ) R, f y = (∏ r ∈ S, (y - a r)) * h y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, fun y _ ↦ by simp⟩
  | @insert r S hr ih =>
    obtain ⟨hS, hhS_diff, hhS_eq⟩ := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    obtain ⟨har_ball, hfar⟩ := ha r (Finset.mem_insert_self r S)
    have hhar : hS (a r) = 0 := by
      have h0 := hhS_eq (a r) (Metric.ball_subset_closedBall har_ball)
      rw [hfar, eq_comm, mul_eq_zero] at h0
      refine h0.resolve_left (Finset.prod_ne_zero_iff.mpr fun i hi hsub ↦ ?_)
      exact hr (hinj (sub_eq_zero.mp hsub) ▸ hi)
    have hmem_nhds : Metric.closedBall (0 : ℂ) R ∈ 𝓝 (a r) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds har_ball) Metric.ball_subset_closedBall
    refine ⟨dslope hS (a r),
      (Complex.differentiableOn_dslope hmem_nhds).mpr hhS_diff, fun y hy ↦ ?_⟩
    rw [Finset.prod_insert hr, mul_assoc (y - a r), mul_left_comm (y - a r),
      ← smul_eq_mul (a := y - a r), sub_smul_dslope, hhar, sub_zero, hhS_eq y hy]

/-- The branch prime ideal `δ.branchPrime` is principal, generated by `planeBranchGenerator δ`. -/
theorem branchPrime_eq_span_planeBranchGenerator
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) :
    δ.branchPrime = Ideal.span {planeBranchGenerator δ} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr
    (planeBranchGenerator_mem_branchPrime δ))
  intro f hf
  by_cases hn : 0 < δ.natInterMult (planeCoordGerm 0)
  · rw [planeBranchGenerator_def, dite_eq_left hn, Ideal.mem_span_singleton]
    obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt f
    let n := δ.natInterMult (planeCoordGerm 0)
    let c := (exists_weierstrassCoeff_analytic δ hn).choose
    let hc := (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose
    let hc0 := (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose_spec.1
    obtain ⟨y_conj, hy_conj, hy_conj0, hy_sep, hw_fac, hg_van⟩ :=
      (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose_spec.2.2.2
    let w : (Fin 2 → ℂ) → ℂ := fun z ↦ z 1 ^ n + ∑ j ∈ Finset.range n, c j (z 0) * z 1 ^ j
    let f_term : ℕ → (Fin 2 → ℂ) → ℂ := fun j z ↦ c j (z 0) * z 1 ^ j
    have hf_term : ∀ j : ℕ, AnalyticAt ℂ (f_term j) 0 := fun j ↦
      ((hc j).comp_of_eq
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0) rfl).mul
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0).pow j)
    have hw_an : AnalyticAt ℂ w 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0).pow n |>.add
        (analyticAt_finset_sum (Finset.range n) f_term hf_term)
    have hw_eq : ofAnalyticAt w hw_an = weierstrassPolyOfBranch δ hn := by
      rw [weierstrassPolyOfBranch_def]
      change ofAnalyticAt w hw_an =
        planeCoordGerm 1 ^ n +
          ∑ j ∈ Finset.range n, pullbackProj0 (ofAnalyticAt (c j) (hc j)) * planeCoordGerm 1 ^ j
      have hterm_eq : ∀ j ∈ Finset.range n,
          pullbackProj0 (ofAnalyticAt (c j) (hc j)) * planeCoordGerm 1 ^ j =
          ofAnalyticAt (f_term j) (hf_term j) := by
        intro j _
        rw [pullbackProj0_ofAnalyticAt, planeCoordGerm_eq_ofAnalyticAt 1,
          ← ofAnalyticAt_pow_ℂ, ← ofAnalyticAt_mul]
        exact ofAnalyticAt_congr (.of_forall fun z ↦ by simp [f_term])
      rw [Finset.sum_congr rfl hterm_eq,
        ← ofAnalyticAt_finset_sum (Finset.range n) f_term hf_term,
        planeCoordGerm_eq_ofAnalyticAt 1, ← ofAnalyticAt_pow_ℂ, ← ofAnalyticAt_add]
      exact ofAnalyticAt_congr (.of_forall fun z ↦ by simp [w, f_term])
    obtain ⟨pg, rg, hpg⟩ := hg
    obtain ⟨R₀, hR₀_pos, hR₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpg.r_pos
    have hR₀_real : (0 : ℝ) < (R₀ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hR₀_pos)
    have hc_ev : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range n, AnalyticAt ℂ (c j) x :=
      (eventually_all_finset (Finset.range n)).mpr fun j _ ↦ (hc j).eventually_analyticAt
    obtain ⟨δc, hδc_pos, hδc⟩ := Metric.eventually_nhds_iff.mp hc_ev
    let R : ℝ := min (R₀ / 4) (δc / 2)
    have hR_pos : 0 < R := lt_min (by linarith) (by linarith)
    have hR_enorm : ENNReal.ofReal R ≤ (R₀ : ENNReal) :=
      le_of_lt (by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hR₀_real).mpr
          (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    have hR_lt_rg : ENNReal.ofReal R < rg := lt_of_le_of_lt hR_enorm hR₀_lt
    let q : (Fin 2 → ℂ) → ℂ := fun z ↦
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, R), g ![z 0, ζ] / (w ![z 0, ζ] * (ζ - z 1))
    have hq_an : AnalyticAt ℂ q 0 := by
      have hint_an : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|,
          AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦
            g ![p.1 0, p.2] / (w ![p.1 0, p.2] * (p.2 - p.1 1))) ((0 : Fin 2 → ℂ), ζ) := by
        intro ζ hζ
        rw [abs_of_pos hR_pos, Metric.mem_sphere, dist_zero_right] at hζ
        have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ ▸ hR_pos.ne')
        have hw0 : w ![(0 : Fin 2 → ℂ) 0, ζ] ≠ 0 := by
          have hw_val : w ![(0 : Fin 2 → ℂ) 0, ζ] = ζ ^ n := by
            dsimp [w]
            rw [Finset.sum_eq_zero (fun j hj ↦ by
                have hc0_j : c j 0 = 0 := hc0 j (Finset.mem_range.mp hj)
                rw [hc0_j, zero_mul]),
              add_zero]
          rw [hw_val]; exact pow_ne_zero n hζ_ne
        let hfst : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦ p.1) ((0 : Fin 2 → ℂ), ζ) :=
          analyticAt_fst
        have hproj0 :
            AnalyticAt ℂ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
              (0 : Fin 2 → ℂ) :=
          ContinuousLinearMap.analyticAt _ _
        have hproj1 :
            AnalyticAt ℂ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1)
              (0 : Fin 2 → ℂ) :=
          ContinuousLinearMap.analyticAt _ _
        have hmap_g : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦ g ![p.1 0, p.2]) (0, ζ) := by
          have hm : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦ (![p.1 0, p.2] : Fin 2 → ℂ)) (0, ζ) :=
            AnalyticAt.pi fun i ↦ by
              fin_cases i
              · exact hproj0.comp_of_eq hfst rfl
              · exact analyticAt_snd
          have hball_mem :
              (![(0 : Fin 2 → ℂ) 0, ζ] : Fin 2 → ℂ) ∈ Metric.eball (0 : Fin 2 → ℂ) rg := by
            rw [Metric.mem_eball, edist_zero_right]
            have hnorm_le : ‖(![(0 : Fin 2 → ℂ) 0, ζ] : Fin 2 → ℂ)‖ ≤ R := by
              rw [pi_norm_le_iff_of_nonneg hR_pos.le]
              intro i; fin_cases i <;> simp [hζ, hR_pos.le]
            have h_enorm : ‖(![(0 : Fin 2 → ℂ) 0, ζ] : Fin 2 → ℂ)‖ₑ ≤ ENNReal.ofReal R :=
              (ofReal_norm (![(0 : Fin 2 → ℂ) 0, ζ] : Fin 2 → ℂ)) ▸
                (ENNReal.ofReal_le_ofReal hnorm_le)
            exact lt_of_le_of_lt h_enorm hR_lt_rg
          exact (hpg.analyticAt_of_mem hball_mem).comp_of_eq hm rfl
        have hmap_w : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦ w ![p.1 0, p.2]) (0, ζ) := by
          have hp0 : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦ p.1 0) ((0 : Fin 2 → ℂ), ζ) :=
            hproj0.comp_of_eq hfst rfl
          have hterm : ∀ j : ℕ,
              AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦ c j (p.1 0) * p.2 ^ j)
                ((0 : Fin 2 → ℂ), ζ) := fun j ↦
            ((hc j).comp_of_eq hp0 rfl).mul (analyticAt_snd.pow j)
          exact (analyticAt_snd.pow n).add (analyticAt_finset_sum (Finset.range n) _ hterm)
        refine hmap_g.div (hmap_w.mul (analyticAt_snd.sub (hproj1.comp_of_eq hfst rfl)))
          (mul_ne_zero hw0 (by simpa using hζ_ne))
      exact analyticAt_const.mul (TauCeti.analyticAt_circleIntegral hint_an)
    refine ⟨ofAnalyticAt q hq_an, ?_⟩
    rw [← hw_eq, ← ofAnalyticAt_mul]
    refine ofAnalyticAt_congr ?_
    have hs_ev : ∀ᶠ s in 𝓝 (0 : ℂ),
        ‖s ^ n‖ < R ∧
        (∀ r : Fin n, y_conj r s ∈ Metric.ball (0 : ℂ) (R / 2)) ∧
        (∀ y : ℂ, w ![s ^ n, y] = ∏ r : Fin n, (y - y_conj r s)) ∧
        (∀ r : Fin n, g ![s ^ n, y_conj r s] = 0) := by
      refine (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)))
      · have hcont : ContinuousAt (fun s : ℂ ↦ ‖s ^ n‖) 0 := by fun_prop
        exact hcont.eventually (gt_mem_nhds
          (by simpa using (by rw [zero_pow hn.ne']; exact hR_pos : (0 : ℝ) ^ n < R)))
      · have hall : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ r ∈ (Finset.univ : Finset (Fin n)),
            y_conj r s ∈ Metric.ball (0 : ℂ) (R / 2) := by
          refine (eventually_all_finset Finset.univ).mpr fun r _ ↦ ?_
          have hcont := (hy_conj r).continuousAt.norm
          simp only [Metric.mem_ball, dist_zero_right]
          exact hcont.eventually (gt_mem_nhds (by dsimp only; rw [hy_conj0 r, norm_zero]; linarith))
        exact hall.mono fun s hs r ↦ hs r (Finset.mem_univ r)
      · filter_upwards [hw_fac] with s hs y
        exact hs y
      · exact ((eventually_all_finset Finset.univ).mpr fun r _ ↦
          hg_van g ⟨pg, rg, hpg⟩ hf r).mono fun s hs r ↦ hs r (Finset.mem_univ r)
    have hsep_ev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (fun r : Fin n ↦ y_conj r s) := by
      have hall_pairs : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
          ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
            y_conj p.1 s ≠ y_conj p.2 s :=
        (eventually_all_finset _).mpr fun p hp ↦
          hy_sep p.1 p.2 (Finset.mem_filter.mp hp).2
      filter_upwards [hall_pairs] with s hs r₁ r₂ heq
      by_contra hne
      exact hs (r₁, r₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) heq
    obtain ⟨δs, hδs_pos, hδs⟩ := Metric.eventually_nhds_iff.mp
      (hs_ev.and (eventually_nhdsWithin_iff.mp hsep_ev))
    let r_both : ℝ := min (δs ^ n) (R / 2)
    have hr_both_pos : 0 < r_both := lt_min (pow_pos hδs_pos n) (by linarith)
    have hdense_eq : ∀ z ∈ Metric.ball (0 : Fin 2 → ℂ) r_both, z 0 ≠ 0 → g z = w z * q z := by
      intro z hz hz0
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hz0_lt : ‖z 0‖ < δs ^ n :=
        lt_of_le_of_lt (norm_le_pi_norm z 0) (lt_of_lt_of_le hz (min_le_left _ _))
      have hz1_lt : ‖z 1‖ < R / 2 :=
        lt_of_le_of_lt (norm_le_pi_norm z 1) (lt_of_lt_of_le hz (min_le_right _ _))
      let s : ℂ := Complex.exp (Complex.log (z 0) / n)
      have hsn : s ^ n = z 0 := by
        dsimp [s]
        rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
          Complex.exp_log hz0]
      have hs_ne : s ≠ 0 := Complex.exp_ne_zero _
      have hs_norm : ‖s‖ < δs := by
        have hpow_lt : ‖s‖ ^ n < δs ^ n := by rw [← norm_pow, hsn]; exact hz0_lt
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (pow_le_pow_left₀ hδs_pos.le hge n) hpow_lt
      obtain ⟨⟨hsn_ltR, hyc_ball, hw_s, hg_s⟩, hinj_s⟩ :=
        hδs (by simpa [dist_zero_right] using hs_norm)
      have hinj_s' := hinj_s hs_ne
      have hg_diff : DifferentiableOn ℂ (fun y : ℂ ↦ g ![s ^ n, y]) (Metric.closedBall 0 R) := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        have hm : AnalyticAt ℂ (fun y' : ℂ ↦ (![s ^ n, y'] : Fin 2 → ℂ)) y :=
          AnalyticAt.pi fun i ↦ by fin_cases i <;> [exact analyticAt_const; exact analyticAt_id]
        have hball_mem : (![s ^ n, y] : Fin 2 → ℂ) ∈ Metric.eball (0 : Fin 2 → ℂ) rg := by
          rw [Metric.mem_eball, edist_zero_right]
          have hnorm_le : ‖(![s ^ n, y] : Fin 2 → ℂ)‖ ≤ R := by
            rw [pi_norm_le_iff_of_nonneg hR_pos.le]
            intro i; fin_cases i
            · simpa using hsn_ltR.le
            · simpa using hy
          have h_enorm : ‖(![s ^ n, y] : Fin 2 → ℂ)‖ₑ ≤ ENNReal.ofReal R :=
            (ofReal_norm (![s ^ n, y] : Fin 2 → ℂ)) ▸ (ENNReal.ofReal_le_ofReal hnorm_le)
          exact lt_of_le_of_lt h_enorm hR_lt_rg
        exact ((hpg.analyticAt_of_mem hball_mem).comp_of_eq
          hm rfl).differentiableAt.differentiableWithinAt
      obtain ⟨h_s, hh_diff, hh_eq⟩ :=
        exists_differentiableOn_mul_prod_sub Finset.univ hg_diff hinj_s'
          fun r _ ↦ ⟨Metric.ball_subset_ball (by linarith) (hyc_ball r), hg_s r⟩
      have hcircle :
          (∮ ζ in C(0, R), g ![s ^ n, ζ] / (w ![s ^ n, ζ] * (ζ - z 1))) =
            (2 * Real.pi * Complex.I) * h_s (z 1) := by
        have hcongr : Set.EqOn
            (fun ζ : ℂ ↦ g ![s ^ n, ζ] / (w ![s ^ n, ζ] * (ζ - z 1)))
            (fun ζ : ℂ ↦ (ζ - z 1)⁻¹ • h_s ζ) (Metric.sphere (0 : ℂ) R) := by
          intro ζ hζ
          dsimp only
          rw [Metric.mem_sphere, dist_zero_right] at hζ
          have hw_ne : w ![s ^ n, ζ] ≠ 0 := by
            rw [hw_s]; refine Finset.prod_ne_zero_iff.mpr fun r _ hsub ↦ ?_
            have hyr := hyc_ball r; rw [Metric.mem_ball, dist_zero_right] at hyr
            have hlt : ‖y_conj r s‖ < ‖ζ‖ := by linarith
            exact hlt.ne (congrArg norm (sub_eq_zero.mp hsub)).symm
          rw [hw_s] at hw_ne
          rw [hh_eq ζ (by rw [Metric.mem_closedBall, dist_zero_right, hζ]), hw_s, smul_eq_mul,
            mul_div_mul_left _ _ hw_ne, div_eq_inv_mul]
        rw [circleIntegral.integral_congr hR_pos.le hcongr,
          hh_diff.circleIntegral_sub_inv_smul (by rw [Metric.mem_ball, dist_zero_right]; linarith),
          smul_eq_mul]
      have hz_eq : z = ![s ^ n, z 1] := by ext i; fin_cases i <;> simp [hsn]
      rw [hz_eq]
      dsimp [q]
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      rw [hcircle, inv_mul_cancel_left₀ h2pi_ne, hw_s (z 1),
        ← hh_eq (z 1) (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)]
    obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
      Metric.eventually_nhds_iff.mp (hw_an.mul hq_an).eventually_analyticAt
    let r₂ : ℝ := min r_both r₁
    have hr₂_pos : 0 < r₂ := lt_min hr_both_pos hr₁_pos
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hr₂_pos] with z hz
    by_cases hz0 : z 0 ≠ 0
    · exact hdense_eq z (Metric.ball_subset_ball (min_le_left _ _) hz) hz0
    · push Not at hz0
      have hz_r₁ : z ∈ Metric.ball (0 : Fin 2 → ℂ) r₁ :=
        Metric.ball_subset_ball (min_le_right _ _) hz
      have hball_g : z ∈ Metric.eball (0 : Fin 2 → ℂ) rg := by
        rw [Metric.mem_ball, dist_zero_right] at hz
        rw [Metric.mem_eball, edist_zero_right]
        have hR_lt : R < (R₀ : ℝ) := by
          dsimp [R]
          exact lt_of_le_of_lt (min_le_left _ _)
            (by linarith [NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hR₀_pos)])
        have hz_lt_R0 : ‖z‖ < (R₀ : ℝ) :=
          lt_of_lt_of_le hz (le_trans (min_le_left _ _)
            (le_trans (min_le_right _ _) (le_trans (by linarith) hR_lt.le)))
        exact lt_trans (eNorm_lt_coe.mpr hz_lt_R0) hR₀_lt
      have hcont_gz : ContinuousAt g z := (hpg.analyticAt_of_mem hball_g).continuousAt
      have hcont_wqz : ContinuousAt (fun z' ↦ w z' * q z') z :=
        (hr₁ (by simpa [dist_zero_right] using Metric.mem_ball.mp hz_r₁)).continuousAt
      let seq : ℕ → Fin 2 → ℂ := fun k ↦ ![((k : ℂ) + 1)⁻¹, z 1]
      have hseq_tend : Tendsto seq atTop (𝓝 z) := by
        rw [tendsto_pi_nhds]
        intro i; fin_cases i
        · dsimp [seq]
          rw [hz0, Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
          refine ⟨N, fun k hk ↦ ?_⟩
          rw [dist_zero_right, norm_inv]
          have hre : (k : ℝ) + 1 ≤ ‖(k : ℂ) + 1‖ := by
            simpa using Complex.re_le_norm ((k : ℂ) + 1)
          have hlt : ε⁻¹ < ‖(k : ℂ) + 1‖ :=
            lt_of_lt_of_le hN (le_trans (Nat.cast_le.mpr hk) (by linarith))
          exact inv_lt_of_inv_lt₀ hε hlt
        · simp [seq]
      have hev_eq : ∀ᶠ k in atTop, g (seq k) = w (seq k) * q (seq k) := by
        filter_upwards [hseq_tend.eventually (Metric.isOpen_ball.mem_nhds hz)] with k hk
        refine hdense_eq (seq k) (Metric.ball_subset_ball (min_le_left _ _) hk) ?_
        simp only [seq, Matrix.cons_val_zero, ne_eq, inv_eq_zero]
        exact_mod_cast Nat.succ_ne_zero k
      exact tendsto_nhds_unique (hcont_gz.tendsto.comp hseq_tend)
        ((hcont_wqz.tendsto.comp hseq_tend).congr' (hev_eq.mono fun _ h ↦ h.symm))
  · rw [planeBranchGenerator_def, dite_eq_right hn, Ideal.mem_span_singleton]
    have hx0_mem : planeCoordGerm 0 ∈ δ.branchPrime := by
      have := planeBranchGenerator_mem_branchPrime δ
      rwa [planeBranchGenerator_def, dite_eq_right hn] at this
    have hy_notMem : planeCoordGerm 1 ∉ δ.branchPrime :=
      (branch_coordX_or_coordY_notMem δ).resolve_left (not_not.mpr hx0_mem)
    obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt f
    obtain ⟨gy, hgy, hgy_eq⟩ := exists_ofAnalyticAt (δ.param (planeCoordGerm 1))
    have hgy0 : gy 0 = 0 := by
      have h0 : eval 0 (δ.param (planeCoordGerm 1)) = 0 := by
        rw [← localEval_analyticGerms, localEval_map, localEval_analyticGerms,
          planeCoordGerm_def, eval_coordGerm]
      rwa [← hgy_eq, eval_ofAnalyticAt] at h0
    have hgy_ne : ¬ (gy =ᶠ[𝓝 (0 : ℂ)] 0) := fun h0 ↦ hy_notMem <| by
      rw [AnalyticBranch.mem_branchPrime_iff, ← hgy_eq, ← ofAnalyticAt_zero]
      exact ofAnalyticAt_congr h0
    have hg_along : ∀ᶠ t in 𝓝 (0 : ℂ), g ![0, gy t] = 0 := by
      have h0gy_an : AnalyticAt ℂ (fun t : ℂ ↦ (![0, gy t] : Fin 2 → ℂ)) 0 :=
        AnalyticAt.pi fun i ↦ by
          fin_cases i
          · exact analyticAt_const
          · exact hgy
      have h0gy0 : (![0, gy 0] : Fin 2 → ℂ) = 0 := by ext i; fin_cases i <;> simp [hgy0]
      have hpull : pullbackAlgHom (fun t : ℂ ↦ ![0, gy t]) h0gy_an h0gy0 = δ.param := by
        refine planeGerm_algHom_ext ?_ ?_
        · conv_lhs =>
            rw [planeCoordGerm_eq_ofAnalyticAt 0, pullbackAlgHom_apply, pullback_ofAnalyticAt]
          rw [(AnalyticBranch.mem_branchPrime_iff δ).mp hx0_mem, ← ofAnalyticAt_zero]
          exact ofAnalyticAt_congr (.of_forall fun _ ↦ rfl)
        · conv_lhs =>
            rw [planeCoordGerm_eq_ofAnalyticAt 1, pullbackAlgHom_apply, pullback_ofAnalyticAt]
          rw [← hgy_eq]
          exact ofAnalyticAt_congr (.of_forall fun _ ↦ rfl)
      have h0 : pullbackAlgHom (fun t : ℂ ↦ ![0, gy t]) h0gy_an h0gy0 (ofAnalyticAt g hg) = 0 := by
        rw [hpull]; exact (AnalyticBranch.mem_branchPrime_iff δ).mp hf
      rw [pullbackAlgHom_apply, pullback_ofAnalyticAt, ← ofAnalyticAt_zero] at h0
      exact ofAnalyticAt_eq_ofAnalyticAt_iff.mp h0
    have hy_slice0 : (fun y : ℂ ↦ g ![0, y]) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      have han_slice : AnalyticAt ℂ (fun y : ℂ ↦ g ![0, y]) 0 :=
        hg.comp_of_eq
          (AnalyticAt.pi fun i ↦ by
            fin_cases i
            · exact analyticAt_const
            · exact analyticAt_id)
          (by ext i; fin_cases i <;> simp)
      rcases han_slice.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
      · exact hzero
      · exfalso
        have hgy_punc : ∀ᶠ t in 𝓝[≠] (0 : ℂ), gy t ≠ 0 := by
          rcases hgy.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
          · exact (hgy_ne h0).elim
          · exact h1
        have ht_tend : Tendsto gy (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [hgy0] using hgy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hgy_punc
        obtain ⟨t, ht1, ht2⟩ := ((ht_tend.eventually hne).and
          (hg_along.filter_mono nhdsWithin_le_nhds)).exists
        exact ht1 ht2
    obtain ⟨pg, rg, hpg⟩ := hg
    obtain ⟨R₀, hR₀_pos, hR₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpg.r_pos
    have hR₀_real : (0 : ℝ) < (R₀ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hR₀_pos)
    let R : ℝ := R₀ / 2
    have hR_pos : 0 < R := by dsimp [R]; linarith
    have hR_lt_R0 : R < (R₀ : ℝ) := by dsimp [R]; linarith
    have hR_enorm : ENNReal.ofReal R ≤ (R₀ : ENNReal) :=
      le_of_lt (by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hR₀_real).mpr hR_lt_R0)
    have hR_lt_rg : ENNReal.ofReal R < rg := lt_of_le_of_lt hR_enorm hR₀_lt
    let q_x : (Fin 2 → ℂ) → ℂ := fun z ↦
      (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, R), g ![ζ, z 1] / (ζ * (ζ - z 0))
    have hqx_an : AnalyticAt ℂ q_x 0 := by
      have hint_an : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|,
          AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦
            g ![p.2, p.1 1] / (p.2 * (p.2 - p.1 0))) ((0 : Fin 2 → ℂ), ζ) := by
        intro ζ hζ
        rw [abs_of_pos hR_pos, Metric.mem_sphere, dist_zero_right] at hζ
        have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ ▸ hR_pos.ne')
        let hfst : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦ p.1) ((0 : Fin 2 → ℂ), ζ) :=
          analyticAt_fst
        have hproj0 :
            AnalyticAt ℂ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)
              (0 : Fin 2 → ℂ) :=
          ContinuousLinearMap.analyticAt _ _
        have hproj1 :
            AnalyticAt ℂ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1)
              (0 : Fin 2 → ℂ) :=
          ContinuousLinearMap.analyticAt _ _
        have hmap_g : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦ g ![p.2, p.1 1]) (0, ζ) := by
          have hm : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ℂ ↦ (![p.2, p.1 1] : Fin 2 → ℂ)) (0, ζ) :=
            AnalyticAt.pi fun i ↦ by
              fin_cases i
              · exact analyticAt_snd
              · exact hproj1.comp_of_eq hfst rfl
          have hball_mem :
              (![ζ, (0 : Fin 2 → ℂ) 1] : Fin 2 → ℂ) ∈ Metric.eball (0 : Fin 2 → ℂ) rg := by
            rw [Metric.mem_eball, edist_zero_right]
            have hnorm_le : ‖(![ζ, (0 : Fin 2 → ℂ) 1] : Fin 2 → ℂ)‖ ≤ R := by
              rw [pi_norm_le_iff_of_nonneg hR_pos.le]
              intro i; fin_cases i
              · simpa using hζ.le
              · simp [hR_pos.le]
            have h_enorm : ‖(![ζ, (0 : Fin 2 → ℂ) 1] : Fin 2 → ℂ)‖ₑ ≤ ENNReal.ofReal R :=
              (ofReal_norm (![ζ, (0 : Fin 2 → ℂ) 1] : Fin 2 → ℂ)) ▸
                (ENNReal.ofReal_le_ofReal hnorm_le)
            exact lt_of_le_of_lt h_enorm hR_lt_rg
          exact (hpg.analyticAt_of_mem hball_mem).comp_of_eq hm rfl
        refine hmap_g.div (analyticAt_snd.mul (analyticAt_snd.sub (hproj0.comp_of_eq hfst rfl)))
          (mul_ne_zero hζ_ne (by simpa using hζ_ne))
      exact analyticAt_const.mul (TauCeti.analyticAt_circleIntegral hint_an)
    refine ⟨ofAnalyticAt q_x hqx_an, ?_⟩
    rw [planeCoordGerm_eq_ofAnalyticAt, ← ofAnalyticAt_mul]
    refine ofAnalyticAt_congr ?_
    have hproj1_cont :
        Continuous (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) :=
      ContinuousLinearMap.continuous _
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hR_pos,
      hproj1_cont.continuousAt.tendsto.eventually hy_slice0] with z hz hyz
    simp only [ContinuousLinearMap.proj_apply, Pi.zero_apply] at hyz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz0_lt : ‖z 0‖ < R := lt_of_le_of_lt (norm_le_pi_norm z 0) hz
    have hz1_lt : ‖z 1‖ < R := lt_of_le_of_lt (norm_le_pi_norm z 1) hz
    have hz_eq : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    by_cases hz0 : z 0 = 0
    · have hz0' : z = ![0, z 1] := by ext i; fin_cases i <;> simp [hz0]
      change g z = z 0 * q_x z
      rw [hz0, zero_mul, hz0', hyz]
    · have hg_diff : DifferentiableOn ℂ (fun x : ℂ ↦ g ![x, z 1]) (Metric.closedBall 0 R) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        have hm : AnalyticAt ℂ (fun x' : ℂ ↦ (![x', z 1] : Fin 2 → ℂ)) x :=
          AnalyticAt.pi fun i ↦ by
            fin_cases i
            · exact analyticAt_id
            · exact analyticAt_const
        have hball_mem : (![x, z 1] : Fin 2 → ℂ) ∈ Metric.eball (0 : Fin 2 → ℂ) rg := by
          rw [Metric.mem_eball, edist_zero_right]
          have hnorm_le : ‖(![x, z 1] : Fin 2 → ℂ)‖ ≤ R := by
            rw [pi_norm_le_iff_of_nonneg hR_pos.le]
            intro i; fin_cases i
            · simpa using hx
            · simpa using hz1_lt.le
          have h_enorm : ‖(![x, z 1] : Fin 2 → ℂ)‖ₑ ≤ ENNReal.ofReal R :=
            (ofReal_norm (![x, z 1] : Fin 2 → ℂ)) ▸ (ENNReal.ofReal_le_ofReal hnorm_le)
          exact lt_of_le_of_lt h_enorm hR_lt_rg
        exact ((hpg.analyticAt_of_mem hball_mem).comp_of_eq
          hm rfl).differentiableAt.differentiableWithinAt
      have hcongr : Set.EqOn
          (fun ζ : ℂ ↦ g ![ζ, z 1] / (ζ * (ζ - z 0)))
          (fun ζ : ℂ ↦ (z 0)⁻¹ * ((ζ - z 0)⁻¹ • g ![ζ, z 1] - (ζ - 0)⁻¹ • g ![ζ, z 1]))
          (Metric.sphere (0 : ℂ) R) := by
        intro ζ hζ
        rw [Metric.mem_sphere, dist_zero_right] at hζ
        have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ ▸ hR_pos.ne')
        have hζz_ne : ζ - z 0 ≠ 0 := sub_ne_zero.mpr fun heq ↦ by linarith [congrArg norm heq]
        simp only [smul_eq_mul, sub_zero]
        field_simp [hζ_ne, hζz_ne, hz0]
        ring
      have hci1 : CircleIntegrable (fun ζ : ℂ ↦ (ζ - z 0)⁻¹ • g ![ζ, z 1]) 0 R := by
        refine ContinuousOn.circleIntegrable hR_pos.le ?_
        refine ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ ?_).smul
          (hg_diff.continuousOn.mono Metric.sphere_subset_closedBall)
        rw [Metric.mem_sphere, dist_zero_right] at hζ
        exact sub_ne_zero.mpr fun heq ↦ by simp only [id_eq] at heq; linarith [congrArg norm heq]
      have hci2 : CircleIntegrable (fun ζ : ℂ ↦ (ζ - 0)⁻¹ • g ![ζ, z 1]) 0 R := by
        refine ContinuousOn.circleIntegrable hR_pos.le ?_
        refine ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦ ?_).smul
          (hg_diff.continuousOn.mono Metric.sphere_subset_closedBall)
        rw [Metric.mem_sphere, dist_zero_right] at hζ
        exact sub_ne_zero.mpr fun heq ↦ norm_ne_zero_iff.mp (hζ ▸ hR_pos.ne') heq
      have hcircle :
          (∮ ζ in C(0, R), g ![ζ, z 1] / (ζ * (ζ - z 0))) =
            (z 0)⁻¹ * ((2 * Real.pi * Complex.I) * g ![z 0, z 1]) := by
        rw [circleIntegral.integral_congr hR_pos.le hcongr,
          circleIntegral.integral_const_mul, circleIntegral.integral_sub hci1 hci2,
          hg_diff.circleIntegral_sub_inv_smul
            (by rw [Metric.mem_ball, dist_zero_right]; exact hz0_lt),
          hg_diff.circleIntegral_sub_inv_smul
            (by rw [Metric.mem_ball, dist_zero_right, norm_zero]; exact hR_pos)]
        simp [hyz, smul_eq_mul]
      dsimp [q_x]
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      rw [hcircle, mul_left_comm (z 0), mul_inv_cancel_left₀ hz0,
        inv_mul_cancel_left₀ h2pi_ne, ← hz_eq]

/-- Agreement of `planeCurveInterMult δ δ'` with `δ.interMult h` whenever `δ'.branchPrime` is
generated by `h`. -/
theorem planeCurveInterMult_eq_interMult_of_span
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    {h : analyticGerms ℂ (0 : Fin 2 → ℂ)}
    (hspan : δ'.branchPrime = Ideal.span {h}) :
    planeCurveInterMult δ δ' = δ.interMult h := by
  have h1 : planeBranchGenerator δ' ∈ Ideal.span {h} :=
    hspan ▸ planeBranchGenerator_mem_branchPrime δ'
  have h2 : h ∈ Ideal.span {planeBranchGenerator δ'} := by
    rw [← branchPrime_eq_span_planeBranchGenerator δ', hspan]
    exact Ideal.subset_span rfl
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp h1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h2
  have hh_ne : h ≠ 0 := by
    intro h0; subst h0; rw [Ideal.span_singleton_eq_bot.mpr rfl] at hspan
    exact δ'.branchPrime_ne_bot hspan
  have hab : a * b = 1 := by
    have hmul : (a * b) * h = 1 * h := by
      calc (a * b) * h = (h * a) * b := by ring
        _ = planeBranchGenerator δ' * b := by rw [← ha]
        _ = h := hb.symm
        _ = 1 * h := (one_mul h).symm
    exact mul_right_cancel₀ hh_ne hmul
  rw [planeCurveInterMult_def, ha, AnalyticBranch.interMult_mul,
    δ.interMult_eq_zero_iff.mpr (IsUnit.of_mul_eq_one b hab), add_zero]

private lemma planeCurveInterMult_vertical_right
    (δ δ' : AnalyticBranch PlaneGerm)
    (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (hn' : ¬ 0 < δ'.natInterMult (planeCoordGerm 0)) :
    planeCurveInterMult δ δ' = (δ.natInterMult (planeCoordGerm 0) : ℕ∞) ∧
      planeCurveInterMult δ' δ = (δ.natInterMult (planeCoordGerm 0) : ℕ∞) := by
  have hgen' : planeBranchGenerator δ' = planeCoordGerm 0 := dite_eq_right hn'
  have hgen : planeBranchGenerator δ = weierstrassPolyOfBranch δ hn := dite_eq_left hn
  have hspan' : δ'.branchPrime = Ideal.span {planeCoordGerm 0} := by
    rw [branchPrime_eq_span_planeBranchGenerator δ', hgen']
  have hx0_mem' : planeCoordGerm 0 ∈ δ'.branchPrime := by
    rw [hspan']; exact Ideal.subset_span rfl
  have hy_notMem' : planeCoordGerm 1 ∉ δ'.branchPrime :=
    (branch_coordX_or_coordY_notMem δ').resolve_left (not_not.mpr hx0_mem')
  have hy_inter1 : δ'.interMult (planeCoordGerm 1) = 1 := by
    set k := δ'.natInterMult (planeCoordGerm 1)
    have hk_eq : δ'.interMult (planeCoordGerm 1) = (k : ℕ∞) :=
      (δ'.natCast_natInterMult hy_notMem').symm
    have hk_pos : 1 ≤ k := by
      have h1 : (1 : ℕ∞) ≤ δ'.interMult (planeCoordGerm 1) :=
        δ'.one_le_interMult_iff.mpr (by
          rw [TauCeti.analyticGerms.mem_maximalIdeal_iff, planeCoordGerm_def, eval_coordGerm])
      rw [hk_eq, ← Nat.cast_one, Nat.cast_le] at h1
      exact h1
    have hdvd_of_eq : ∀ (N : ℕ) (g : PlaneGerm), δ'.interMult g = (N : ℕ∞) → k ∣ N := by
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro g hg
        rcases eq_or_ne N 0 with rfl | hN0
        · exact dvd_zero k
        · have hg_max : g ∈ IsLocalRing.maximalIdeal PlaneGerm := by
            rw [← δ'.one_le_interMult_iff, hg, ← Nat.cast_one, Nat.cast_le]
            exact Nat.one_le_iff_ne_zero.mpr hN0
          rw [TauCeti.analyticGerms.mem_maximalIdeal_iff] at hg_max
          obtain ⟨q, hq, -⟩ := TauCeti.analyticGerms.exists_eq_sum_coordGerm_mul
            (Pi.basisFun ℂ (Fin 2)) hg_max
          have hcoord_eq : ∀ i : Fin 2,
              coordGerm (0 : Fin 2 → ℂ)
                (LinearMap.toContinuousLinearMap ((Pi.basisFun ℂ (Fin 2)).coord i)) =
              planeCoordGerm i := by
            intro i
            rw [coordGerm_def, planeCoordGerm_def, coordGerm_def]
            exact ofAnalyticAt_congr (.of_forall fun z ↦ by simp)
          have hg_decomp : g = planeCoordGerm 0 * q 0 + planeCoordGerm 1 * q 1 := by
            calc g = ∑ i : Fin 2,
                  coordGerm (0 : Fin 2 → ℂ)
                    (LinearMap.toContinuousLinearMap ((Pi.basisFun ℂ (Fin 2)).coord i)) * q i := hq
              _ = planeCoordGerm 0 * q 0 + planeCoordGerm 1 * q 1 := by
                rw [Fin.sum_univ_two, hcoord_eq 0, hcoord_eq 1]
          have hparam_g : δ'.param g = δ'.param (planeCoordGerm 1) * δ'.param (q 1) := by
            rw [hg_decomp, map_add, map_mul, map_mul,
              (AnalyticBranch.mem_branchPrime_iff δ').mp hx0_mem', zero_mul, zero_add]
          have hmult_g :
              δ'.interMult g = δ'.interMult (planeCoordGerm 1) + δ'.interMult (q 1) := by
            rw [AnalyticBranch.interMult_def, AnalyticBranch.interMult_def,
              AnalyticBranch.interMult_def, hparam_g, map_mul, PowerSeries.order_mul]
          rw [hg, hk_eq] at hmult_g
          have hq1_ne_top : δ'.interMult (q 1) ≠ ⊤ := by
            intro htop
            rw [htop, add_top] at hmult_g
            exact ENat.natCast_ne_top N hmult_g
          obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hq1_ne_top
          rw [← hM, ← Nat.cast_add, Nat.cast_inj] at hmult_g
          have hM_lt : M < N := by omega
          have hkM : k ∣ M := ih M hM_lt (q 1) hM.symm
          rw [hmult_g]
          exact dvd_add (dvd_refl k) hkM
    obtain ⟨c, hc⟩ := δ'.exists_uniformizer_pow_le_range
    obtain ⟨a, ha⟩ := hc 1
    obtain ⟨b, hb⟩ := hc (uniformizer (0 : ℂ))
    change δ'.param a = uniformizer (0 : ℂ) ^ c * 1 at ha
    change δ'.param b = uniformizer (0 : ℂ) ^ c * uniformizer (0 : ℂ) at hb
    rw [mul_one] at ha
    rw [← pow_succ] at hb
    have ha_mult : δ'.interMult a = (c : ℕ∞) := by
      rw [AnalyticBranch.interMult_def, ha, map_pow, taylorSeriesAlgHom_uniformizer,
        PowerSeries.order_X_pow]
    have hb_mult : δ'.interMult b = ((c + 1 : ℕ) : ℕ∞) := by
      rw [AnalyticBranch.interMult_def, hb, map_pow, taylorSeriesAlgHom_uniformizer,
        PowerSeries.order_X_pow]
    have hk_dvd1 : k ∣ 1 := by
      have hsub : (c + 1) - c = 1 := Nat.add_sub_cancel_left c 1
      rw [← hsub]
      exact Nat.dvd_sub (hdvd_of_eq (c + 1) b hb_mult) (hdvd_of_eq c a ha_mult)
    have hk1 : k = 1 := le_antisymm (Nat.le_of_dvd zero_lt_one hk_dvd1) hk_pos
    rw [hk_eq, hk1, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [planeCurveInterMult_def, hgen', branch_interMult_coordX_eq hn]
  · rw [planeCurveInterMult_def, hgen, weierstrassPolyOfBranch_def]
    dsimp only
    rw [AnalyticBranch.interMult_def, map_add, map_pow, map_sum]
    let c := (exists_weierstrassCoeff_analytic δ hn).choose
    let hc := (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose
    let hc0 := (exists_weierstrassCoeff_analytic δ hn).choose_spec.choose_spec.1
    let proj₀ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
    have hsum0 :
        ∑ j ∈ Finset.range (δ.natInterMult (planeCoordGerm 0)),
          δ'.param
            (pullbackAlgHom proj₀ (proj₀.analyticAt 0) rfl (ofAnalyticAt (c j) (hc j)) *
              planeCoordGerm 1 ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      obtain ⟨h1, h1_an, _, h1_eq⟩ := (hc j).exists_analyticAt_eventually_sub_eq
      have h1_one_an : AnalyticAt ℂ (fun x : ℂ ↦ h1 x 1) 0 :=
        ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt (h1 0)).comp h1_an
      have hmem0 :
          pullbackAlgHom proj₀ (proj₀.analyticAt 0) rfl (ofAnalyticAt (c j) (hc j)) ∈
            δ'.branchPrime := by
        rw [hspan', Ideal.mem_span_singleton, pullbackAlgHom_apply,
          pullback_ofAnalyticAt proj₀ (proj₀.analyticAt 0) rfl (c j) (by simpa using hc j),
          planeCoordGerm_eq_ofAnalyticAt]
        refine ⟨ofAnalyticAt (fun z : Fin 2 → ℂ ↦ h1 (z 0) 1)
          (h1_one_an.comp_of_eq (proj₀.analyticAt (0 : Fin 2 → ℂ)) rfl), ?_⟩
        rw [← ofAnalyticAt_mul]
        refine ofAnalyticAt_congr ?_
        filter_upwards [proj₀.continuous.continuousAt.tendsto.eventually h1_eq] with z hz
        rw [sub_zero, hc0 j hj, sub_zero] at hz
        have hlin : h1 (proj₀ z) (proj₀ z) = proj₀ z * h1 (proj₀ z) 1 := by
          simpa [smul_eq_mul] using (h1 (proj₀ z)).map_smul (proj₀ z) (1 : ℂ)
        rw [hlin] at hz
        exact hz
      rw [map_mul, (AnalyticBranch.mem_branchPrime_iff δ').mp hmem0, zero_mul]
    rw [hsum0, add_zero, map_pow, PowerSeries.order_pow, ← AnalyticBranch.interMult_def,
      hy_inter1, nsmul_one]

/-- Symmetry of the plane curve intersection multiplicity `[δ, δ'] = [δ', δ]`. -/
theorem planeCurveInterMult_symm
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) :
    planeCurveInterMult δ δ' = planeCurveInterMult δ' δ := by
  by_cases hn : 0 < δ.natInterMult (planeCoordGerm 0)
  · by_cases hn' : 0 < δ'.natInterMult (planeCoordGerm 0)
    · have h1 := planeCurveInterMult_eq_sum_puiseuxVal δ δ' hn hn'
      have h2 := planeCurveInterMult_eq_sum_puiseuxVal δ' δ hn' hn
      have hsum_eq :
          ((planeCurveInterMult δ δ').map (Nat.cast : ℕ → ℚ)) =
            ((planeCurveInterMult δ' δ).map (Nat.cast : ℕ → ℚ)) := by
        rw [h1, h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← neg_sub (puiseuxRootsOfBranch δ hn r) (puiseuxRootsOfBranch δ' hn' r'),
          (TauCeti.puiseuxField.addVal ℂ).map_neg]
      cases hL : planeCurveInterMult δ δ' with
      | top =>
        cases hR : planeCurveInterMult δ' δ with
        | top => rfl
        | coe b =>
          rw [hL, hR] at hsum_eq
          simp at hsum_eq
      | coe a =>
        cases hR : planeCurveInterMult δ' δ with
        | top =>
          rw [hL, hR] at hsum_eq
          simp at hsum_eq
        | coe b =>
          rw [hL, hR] at hsum_eq
          have hab : a = b := Nat.cast_injective (WithTop.coe_inj.mp hsum_eq)
          rw [hab]
    · obtain ⟨h1, h2⟩ := planeCurveInterMult_vertical_right δ δ' hn hn'
      rw [h1, h2]
  · by_cases hn' : 0 < δ'.natInterMult (planeCoordGerm 0)
    · obtain ⟨h1, h2⟩ := planeCurveInterMult_vertical_right δ' δ hn' hn
      rw [h2, h1]
    · have hgen : planeBranchGenerator δ = planeCoordGerm 0 := dite_eq_right hn
      have hgen' : planeBranchGenerator δ' = planeCoordGerm 0 := dite_eq_right hn'
      rw [planeCurveInterMult_def, planeCurveInterMult_def, hgen, hgen',
        (AnalyticBranch.interMult_eq_top_iff δ).mpr (by
          have := planeBranchGenerator_mem_branchPrime δ; rwa [hgen] at this),
        (AnalyticBranch.interMult_eq_top_iff δ').mpr (by
          have := planeBranchGenerator_mem_branchPrime δ'; rwa [hgen'] at this)]

/-- `planeCurveInterMult δ δ' = ⊤` if and only if `δ` and `δ'` define the same analytic curve
branch (`δ.branchPrime = δ'.branchPrime`). -/
@[simp, grind =]
theorem planeCurveInterMult_eq_top_iff
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) :
    planeCurveInterMult δ δ' = ⊤ ↔ δ.branchPrime = δ'.branchPrime := by
  constructor
  · intro htop
    have hle1 : δ'.branchPrime ≤ δ.branchPrime := by
      rw [branchPrime_eq_span_planeBranchGenerator δ', Ideal.span_singleton_le_iff_mem]
      exact (AnalyticBranch.interMult_eq_top_iff δ).mp htop
    have hle2 : δ.branchPrime ≤ δ'.branchPrime := by
      rw [branchPrime_eq_span_planeBranchGenerator δ, Ideal.span_singleton_le_iff_mem]
      exact (AnalyticBranch.interMult_eq_top_iff δ').mp
        ((planeCurveInterMult_symm δ δ').symm.trans htop)
    exact le_antisymm hle2 hle1
  · intro heq
    rw [planeCurveInterMult_def, AnalyticBranch.interMult_eq_top_iff, heq]
    exact planeBranchGenerator_mem_branchPrime δ'

end WeierstrassAndGenerators

end AlgebraicGeometry
