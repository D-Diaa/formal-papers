module

public import PaperLib.AlgebraicGeometry.SurfaceSingularity.PencilDiscriminant

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Analysis.Analytic.Hadamard
import TauCeti.Analysis.Analytic.Order

/-!
# Point-Blowup Divisorial Resolution and Concrete Discriminant Pencil Witnesses

Explicit point-blowup divisorial resolution at `(0, 0) ∈ ℂ²` and concrete instantiations of
graded discriminant pencil trees and critical-locus decompositions on smooth and cuspidal plane
projections in `TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)`.

## Main declarations

* `PaperLib.AlgebraicGeometry.originBlowupGraph`: single-vertex `(-1)`-curve weighted dual
  resolution graph of the point blowup of `(ℂ², 0)`.
* `PaperLib.AlgebraicGeometry.linePullback`, `PaperLib.AlgebraicGeometry.lineDirOrder`,
  `PaperLib.AlgebraicGeometry.originMultiplicity`,
  `PaperLib.AlgebraicGeometry.branchMultiplicityAtOrigin`:
  directional vanishing order along complex lines through `(0, 0)`, germ multiplicity at the
  origin, and branch multiplicity at `(0, 0)`.
* `PaperLib.AlgebraicGeometry.originBlowupResolution`: concrete `DivisorialPencilResolution` over
  `TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)` realized by blowing up `(0, 0) ∈ ℂ²`.
* `PaperLib.AlgebraicGeometry.smoothCoordPencilTree`,
  `PaperLib.AlgebraicGeometry.smoothCoordMaximalBranch`,
  `PaperLib.AlgebraicGeometry.smoothCoordPencilDecomposition`: smooth coordinate projection witness
  `(x, y)` with empty critical locus.
* `PaperLib.AlgebraicGeometry.cuspMapHom`,
  `PaperLib.AlgebraicGeometry.cuspMapHom_planeCoordGerm_zero`,
  `PaperLib.AlgebraicGeometry.cuspMapHom_planeCoordGerm_one`,
  `PaperLib.AlgebraicGeometry.isCriticalBranch_cuspMapHom_coordBranchX`,
  `PaperLib.AlgebraicGeometry.isCriticalBranch_cuspMapHom_coordBranchY`,
  `PaperLib.AlgebraicGeometry.cuspPencilTree`,
  `PaperLib.AlgebraicGeometry.cuspPencilMaximalBranch`,
  `PaperLib.AlgebraicGeometry.cuspPencilDecomposition`: ramified cusp-monomial projection witness
  `(x² + y⁶, x⁶ + y³)` with critical branches `coordBranchX` (`k = 2 > 1`) and `coordBranchY`
  (`k = 3 > 1`) and two singleton critical-branch packets of weights `1/3` and `2`.
-/

public section

open AlgebraicGeometry Filter Function IsLocalRing TauCeti TauCeti.analyticGerms
  TauCeti.AlgebraicGeometry
open scoped Matrix Topology

namespace PaperLib.AlgebraicGeometry

section ConcreteWitnesses
/-- Single-vertex `(-1)`-curve resolution graph of the point blowup of `(ℂ², 0)`. -/
def originBlowupGraph : ResolutionGraph Unit where
  interMatrix := fun _ _ ↦ -1
  genus := fun _ ↦ 0
  interMatrix_isSymm := by ext _ _; rfl
  interMatrix_diag_neg := fun _ ↦ by norm_num
  interMatrix_offDiag_nonneg := fun _ _ hne ↦ (hne rfl).elim
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext _ _; rfl, fun x hx ↦ ?_⟩
    have hx0 : x () ≠ 0 := fun h0 ↦ hx (funext fun () ↦ h0)
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, star_trivial, Matrix.neg_apply]
    norm_num [Matrix.map]
    exact hx0

/-- Pullback homomorphism along the complex line `t ↦ t • v` in `ℂ²`. -/
noncomputable def linePullback (v : Fin 2 → ℂ) :
    analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : ℂ) :=
  pullbackAlgHom (fun t : ℂ ↦ t • v) (analyticAt_id.smul analyticAt_const) (zero_smul ℂ v)

/-- Vanishing order of `h ∈ ℂ{x, y}` along the complex line `t ↦ t • v`. -/
noncomputable def lineDirOrder (v : Fin 2 → ℂ) (h : analyticGerms ℂ (0 : Fin 2 → ℂ)) : ℕ∞ :=
  PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) (linePullback v h))

/-- Multiplicity `m_0(h) = inf_{v ∈ ℂ²} ord_t h(t v) ∈ ℕ∞` of a germ `h ∈ ℂ{x, y}` at `(0, 0)`. -/
noncomputable def originMultiplicity (h : analyticGerms ℂ (0 : Fin 2 → ℂ)) : ℕ∞ :=
  ⨅ v : Fin 2 → ℂ, lineDirOrder v h

private lemma lineDirOrder_zero (v : Fin 2 → ℂ) : lineDirOrder v 0 = ⊤ := by simp [lineDirOrder]
private lemma lineDirOrder_one (v : Fin 2 → ℂ) : lineDirOrder v 1 = 0 := by simp [lineDirOrder]
private lemma lineDirOrder_mul (v : Fin 2 → ℂ) (h₁ h₂ : analyticGerms ℂ (0 : Fin 2 → ℂ)) :
    lineDirOrder v (h₁ * h₂) = lineDirOrder v h₁ + lineDirOrder v h₂ := by
  simp [lineDirOrder, PowerSeries.order_mul]

@[simp]
lemma originMultiplicity_zero : originMultiplicity 0 = ⊤ := by
  simp [originMultiplicity, lineDirOrder_zero]

@[simp]
lemma originMultiplicity_one : originMultiplicity 1 = 0 := by
  simp [originMultiplicity, lineDirOrder_one]

lemma min_le_originMultiplicity_add (h₁ h₂ : analyticGerms ℂ (0 : Fin 2 → ℂ)) :
    min (originMultiplicity h₁) (originMultiplicity h₂) ≤ originMultiplicity (h₁ + h₂) := by
  refine le_iInf fun v ↦ ?_
  have hmin : min (originMultiplicity h₁) (originMultiplicity h₂) ≤
      min (lineDirOrder v h₁) (lineDirOrder v h₂) :=
    min_le_min (iInf_le _ v) (iInf_le _ v)
  refine hmin.trans ?_
  simp only [lineDirOrder, map_add]
  exact PowerSeries.min_order_le_order_add _ _

private lemma linePullback_ofAnalyticAt (v : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) :
    linePullback v (ofAnalyticAt f hf) =
      ofAnalyticAt (fun t : ℂ ↦ f (t • v))
        (hf.comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul ℂ v)) := by
  rw [linePullback, pullbackAlgHom_apply, pullback_ofAnalyticAt]; rfl

private lemma one_le_lineDirOrder_of_mem_maximalIdeal (v : Fin 2 → ℂ)
    {a : analyticGerms ℂ (0 : Fin 2 → ℂ)}
    (ha : a ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ))) :
    (1 : ℕ∞) ≤ lineDirOrder v a := by
  rw [lineDirOrder, Order.one_le_iff_ne_zero]
  intro h0
  have hc0 := (PowerSeries.order_eq_nat.mp h0).1
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at hc0
  obtain ⟨fa, hfa, rfl⟩ := exists_ofAnalyticAt a
  rw [linePullback_ofAnalyticAt, taylorSeriesAlgHom_ofAnalyticAt,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_taylorSeries, Function.iterate_zero_apply,
    zero_smul] at hc0
  rw [mem_maximalIdeal_iff, eval_ofAnalyticAt] at ha
  exact hc0 ha

lemma originMultiplicity_eq_top_iff (h : analyticGerms ℂ (0 : Fin 2 → ℂ)) :
    originMultiplicity h = ⊤ ↔ h = 0 := by
  refine ⟨fun htop ↦ ?_, fun h0 ↦ h0 ▸ originMultiplicity_zero⟩
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt h
  suffices hfeq : f =ᶠ[𝓝 (0 : Fin 2 → ℂ)] 0 by
    rw [← ofAnalyticAt_zero]; exact ofAnalyticAt_congr hfeq
  rw [hf.eventuallyEq_zero_iff_forall_line]
  intro v
  have hv : lineDirOrder v (ofAnalyticAt f hf) = ⊤ := iInf_eq_top.mp htop v
  rw [lineDirOrder, PowerSeries.order_eq_top,
    map_eq_zero_iff _ (taylorSeriesAlgHom_injective (0 : ℂ)), linePullback_ofAnalyticAt,
    ← ofAnalyticAt_zero] at hv
  have hgerm := congrArg Subtype.val hv
  rw [coe_ofAnalyticAt, coe_ofAnalyticAt] at hgerm
  simpa using Germ.coe_eq.mp hgerm

private lemma coeff_line_eq_series (f : (Fin 2 → ℂ) → ℂ)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p 0 r) (v : Fin 2 → ℂ) (k : ℕ) :
    PowerSeries.coeff k
        (taylorSeriesAlgHom (0 : ℂ) (linePullback v (ofAnalyticAt f hp.analyticAt))) =
      p k (fun _ ↦ v) := by
  let L : ℂ →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
  have h0 : L 0 = 0 := map_zero L
  have hfp : HasFPowerSeriesAt f p (L 0) := h0.symm ▸ hp.hasFPowerSeriesAt
  have hline : HasFPowerSeriesAt (fun t : ℂ ↦ f (t • v)) (p.compContinuousLinearMap L) 0 := by
    simpa [L, Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      HasFPowerSeriesAt.compContinuousLinearMap hfp
  rw [linePullback_ofAnalyticAt, taylorSeriesAlgHom_ofAnalyticAt, hline.coeff_taylorSeries]
  simp [FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap, L]

private lemma exists_leading_series_ne_zero {f : (Fin 2 → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p 0 r) {n : ℕ}
    (hn : (n : ℕ∞) = originMultiplicity (ofAnalyticAt f hp.analyticAt)) :
    ∃ v : Fin 2 → ℂ, p n (fun _ ↦ v) ≠ 0 := by
  by_contra! hall
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ originMultiplicity (ofAnalyticAt f hp.analyticAt) := by
    refine le_iInf fun v ↦ ?_
    have hle_v : (n : ℕ∞) ≤ lineDirOrder v (ofAnalyticAt f hp.analyticAt) := by
      rw [hn]; exact iInf_le _ v
    rw [lineDirOrder, Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top _)]
    refine lt_of_le_of_ne hle_v fun heq ↦ ?_
    have hcoeff := (PowerSeries.order_eq_nat.mp heq.symm).1
    rw [coeff_line_eq_series f hp v n, hall v] at hcoeff
    exact hcoeff rfl
  rw [← hn, Nat.cast_le] at hle; omega

private noncomputable def homogPolyRow
    (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (k : ℕ) : Polynomial ℂ := by
  classical
  exact ∑ i ∈ Finset.range (k + 1),
    Polynomial.monomial i
      (∑ m ∈ Finset.univ.filter (fun m : Fin k → Fin 2 ↦
        (Finset.univ.filter (fun j : Fin k ↦ m j = 1)).card = i),
        p k (fun j ↦ Pi.single (m j) 1))

private lemma eval_homogPolyRow (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (k : ℕ) (c : ℂ) :
    (homogPolyRow p k).eval c = p k (fun _ ↦ ![1, c]) := by
  classical
  have hvec : (![1, c] : Fin 2 → ℂ) = c • Pi.single 1 1 + Pi.single 0 1 := by
    ext j; fin_cases j <;> simp
  rw [hvec, ← ContinuousMultilinearMap.coe_coe]
  change (Polynomial.evalRingHom c) (homogPolyRow p k) =
    (p k).toMultilinearMap ((fun _ ↦ c • Pi.single 1 1) + (fun _ ↦ Pi.single 0 1))
  rw [(p k).toMultilinearMap.map_add_univ, homogPolyRow, map_sum]
  let S : Finset ℕ := Finset.range (k + 1)
  have hpart : (Finset.univ : Finset (Finset (Fin k))) =
      S.biUnion (fun i ↦ Finset.univ.filter (fun s : Finset (Fin k) ↦ s.card = i)) := by
    ext s; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and,
      S, Finset.mem_range]
    exact ⟨fun _ ↦ ⟨s.card, Nat.lt_succ_of_le (le_trans (Finset.card_le_univ s) (by simp)), rfl⟩,
      fun _ ↦ trivial⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, Finset.sum_mul]
    refine Finset.sum_bij
      (fun (m : Fin k → Fin 2) _ ↦ Finset.univ.filter (fun j : Fin k ↦ m j = 1))
      (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h12 ↦ ?_) (fun s hs ↦ ?_) (fun m hm ↦ ?_)
    · simpa using hm
    · ext j
      have hj : j ∈ Finset.univ.filter (fun j : Fin k ↦ m₁ j = 1) ↔
          j ∈ Finset.univ.filter (fun j : Fin k ↦ m₂ j = 1) := by rw [h12]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      generalize h₁ : m₁ j = a₁
      generalize h₂ : m₂ j = a₂
      fin_cases a₁ <;> fin_cases a₂ <;> simp_all
    · refine ⟨fun j : Fin k ↦ if j ∈ s then (1 : Fin 2) else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        convert hs using 2; ext j; simp
      · ext j; simp
    · set s := Finset.univ.filter (fun j : Fin k ↦ m j = 1)
      have hs_card : s.card = i := (Finset.mem_filter.mp hm).2
      have hpw : s.piecewise (fun _ : Fin k ↦ c • Pi.single (1 : Fin 2) (1 : ℂ))
          (fun _ : Fin k ↦ Pi.single (0 : Fin 2) (1 : ℂ)) =
          fun j : Fin k ↦ (if j ∈ s then c else (1 : ℂ)) • Pi.single (m j) (1 : ℂ) := by
        ext j
        by_cases hj : j ∈ s
        · have hmj : m j = 1 := (Finset.mem_filter.mp hj).2
          simp [Finset.piecewise, hj, hmj]
        · have hmj1 : m j ≠ 1 := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          generalize hmj : m j = a
          fin_cases a
          · simp [Finset.piecewise, hj]
          · exact (hmj1 hmj).elim
      change p k (fun j ↦ Pi.single (m j) 1) * c ^ i =
        (p k) (s.piecewise (fun _ : Fin k ↦ c • Pi.single (1 : Fin 2) (1 : ℂ))
          (fun _ : Fin k ↦ Pi.single (0 : Fin 2) (1 : ℂ)))
      rw [hpw, (p k).map_smul_univ, smul_eq_mul, mul_comm]
      congr 1
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hs_card]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun s hsi hsj ↦
      hij ((Finset.mem_filter.mp hsi).2.symm.trans (Finset.mem_filter.mp hsj).2)

private lemma homogPolyRow_ne_zero_of_exists (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (k : ℕ) {v : Fin 2 → ℂ} (hv : p k (fun _ ↦ v) ≠ 0) :
    homogPolyRow p k ≠ 0 := by
  intro h0
  by_cases hv0 : v 0 = 0
  · have hvec : v = v 1 • ![0, 1] := by ext j; fin_cases j <;> simp [hv0]
    have hcoeff_k : (homogPolyRow p k).coeff k = p k (fun _ ↦ ![0, 1]) := by
      rw [homogPolyRow, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single k]
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same]
        have huniq : Finset.univ.filter (fun m : Fin k → Fin 2 ↦
            (Finset.univ.filter (fun j : Fin k ↦ m j = 1)).card = k) = {fun _ ↦ 1} := by
          rw [Finset.eq_singleton_iff_unique_mem]
          refine ⟨by simp, fun m hm ↦ ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          by_contra hne
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
          have hsub : Finset.univ.filter (fun i : Fin k ↦ m i = 1) ⊆ Finset.univ.erase j := by
            intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_erase.mpr ⟨fun hji ↦ hj (hji ▸ hi), Finset.mem_univ i⟩
          have hlt := lt_of_le_of_lt (Finset.card_le_card hsub)
            (Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ j)))
          rw [Finset.card_univ, Fintype.card_fin] at hlt
          exact hlt.ne (by convert hm)
        rw [huniq, Finset.sum_singleton]; congr 1; ext j i; fin_cases i <;> simp
      · intro i _ hik; rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hik.symm]
      · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
    have hzero_y : p k (fun _ ↦ ![0, 1]) = 0 := by rw [← hcoeff_k, h0, Polynomial.coeff_zero]
    rw [hvec, (p k).map_smul_univ, hzero_y, smul_zero] at hv; exact hv rfl
  · have hvec : v = v 0 • ![1, v 1 / v 0] := by
      ext j; fin_cases j <;> simp [mul_div_cancel₀ _ hv0]
    have heval := eval_homogPolyRow p k (v 1 / v 0)
    rw [h0, Polynomial.eval_zero] at heval
    rw [hvec, (p k).map_smul_univ, heval.symm, smul_zero] at hv; exact hv rfl

lemma originMultiplicity_mul (h₁ h₂ : analyticGerms ℂ (0 : Fin 2 → ℂ)) :
    originMultiplicity (h₁ * h₂) = originMultiplicity h₁ + originMultiplicity h₂ := by
  refine le_antisymm ?_ (le_iInf fun v ↦ ?_)
  · by_cases hh₁ : h₁ = 0
    · subst hh₁; simp [originMultiplicity_zero]
    by_cases hh₂ : h₂ = 0
    · subst hh₂; simp [originMultiplicity_zero]
    set n₁ := (originMultiplicity h₁).toNat
    set n₂ := (originMultiplicity h₂).toNat
    have hn₁ : (n₁ : ℕ∞) = originMultiplicity h₁ :=
      ENat.natCast_toNat ((originMultiplicity_eq_top_iff h₁).not.mpr hh₁)
    have hn₂ : (n₂ : ℕ∞) = originMultiplicity h₂ :=
      ENat.natCast_toNat ((originMultiplicity_eq_top_iff h₂).not.mpr hh₂)
    obtain ⟨f₁, hf₁, rfl⟩ := exists_ofAnalyticAt h₁
    obtain ⟨f₂, hf₂, rfl⟩ := exists_ofAnalyticAt h₂
    obtain ⟨p₁, r₁, hp₁⟩ := hf₁
    obtain ⟨p₂, r₂, hp₂⟩ := hf₂
    obtain ⟨v₁, hv₁⟩ := exists_leading_series_ne_zero hp₁ hn₁
    obtain ⟨v₂, hv₂⟩ := exists_leading_series_ne_zero hp₂ hn₂
    have hpoly_ne : homogPolyRow p₁ n₁ * homogPolyRow p₂ n₂ ≠ 0 :=
      mul_ne_zero (homogPolyRow_ne_zero_of_exists p₁ n₁ hv₁)
        (homogPolyRow_ne_zero_of_exists p₂ n₂ hv₂)
    obtain ⟨c, hc⟩ : ∃ c : ℂ, (homogPolyRow p₁ n₁ * homogPolyRow p₂ n₂).eval c ≠ 0 := by
      by_contra! hall
      exact hpoly_ne (Polynomial.eq_zero_of_infinite_isRoot _
        (Set.infinite_univ.mono fun c _ ↦ hall c))
    rw [Polynomial.eval_mul, mul_ne_zero_iff, eval_homogPolyRow, eval_homogPolyRow] at hc
    let v : Fin 2 → ℂ := ![1, c]
    have hord₁ : lineDirOrder v (ofAnalyticAt f₁ hp₁.analyticAt) = n₁ :=
      le_antisymm (PowerSeries.order_le (n := n₁)
        (by rw [coeff_line_eq_series f₁ hp₁ v n₁]; exact hc.1)) (hn₁ ▸ iInf_le _ v)
    have hord₂ : lineDirOrder v (ofAnalyticAt f₂ hp₂.analyticAt) = n₂ :=
      le_antisymm (PowerSeries.order_le (n := n₂)
        (by rw [coeff_line_eq_series f₂ hp₂ v n₂]; exact hc.2)) (hn₂ ▸ iInf_le _ v)
    rw [← hn₁, ← hn₂, ← hord₁, ← hord₂, ← lineDirOrder_mul v]
    exact iInf_le _ v
  · rw [lineDirOrder_mul]; exact add_le_add (iInf_le _ v) (iInf_le _ v)

private lemma order_taylorSeries_eq_analyticOrderAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    PowerSeries.order (taylorSeries g 0) = analyticOrderAt g 0 := by
  by_cases htop : analyticOrderAt g 0 = ⊤
  · have h0_ser : HasFPowerSeriesAt (fun _ : ℂ ↦ (0 : ℂ))
        (constFormalMultilinearSeries ℂ ℂ (0 : ℂ)) 0 := hasFPowerSeriesAt_const
    rw [htop, PowerSeries.order_eq_top, taylorSeries_congr (analyticOrderAt_eq_top.mp htop)]
    ext n; rw [h0_ser.coeff_taylorSeries]
    cases n <;> simp [FormalMultilinearSeries.coeff, constFormalMultilinearSeries]
  · set m := analyticOrderNatAt g 0
    have hm : (m : ℕ∞) = analyticOrderAt g 0 := Nat.cast_analyticOrderNatAt htop
    obtain ⟨h, hh, hh0, hgh⟩ := hg.analyticOrderAt_eq_natCast.1 hm.symm
    have hprod : taylorSeries g 0 = PowerSeries.X ^ m * taylorSeries h 0 := by
      have heq_germ : ofAnalyticAt g hg = uniformizer (0 : ℂ) ^ m * ofAnalyticAt h hh := by
        apply Subtype.ext
        rw [Subring.coe_mul, Subring.coe_pow, uniformizer_def, coe_ofAnalyticAt, coe_ofAnalyticAt,
          coe_ofAnalyticAt]
        exact Germ.coe_eq.2 hgh
      simpa [taylorSeriesAlgHom_ofAnalyticAt, taylorSeriesAlgHom_uniformizer] using
        congrArg (taylorSeriesAlgHom (0 : ℂ)) heq_germ
    rw [← hm, hprod, PowerSeries.order_mul, PowerSeries.order_X_pow]
    have hh_ord : PowerSeries.order (taylorSeries h 0) = 0 :=
      PowerSeries.order_eq_nat.mpr ⟨by simpa [coeff_taylorSeries] using hh0,
        fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
    rw [hh_ord, add_zero]

private lemma hadamard_slice_analyticAt {f : (Fin 2 → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (i : Fin 2) :
    AnalyticAt ℂ
      (fun z : Fin 2 → ℂ ↦ ∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • z) (Pi.single i 1)) 0 := by
  let L : ℝ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    fun s ↦ (s : ℂ) • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)
  have hLc : Continuous L := by
    rw [show L = fun s : ℝ ↦ (s : ℂ) • ContinuousLinearMap.id ℂ (Fin 2 → ℂ) from rfl]; fun_prop
  have hL1 : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖L s‖ ≤ 1 := fun s hs ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hs
    refine (L s).opNorm_le_bound zero_le_one fun w ↦ ?_
    simpa [L, norm_smul, abs_of_nonneg hs.1.le] using mul_le_of_le_one_left (norm_nonneg w) hs.2
  have hG_an :
      AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ ∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • z)) 0 := by
    simpa [L] using hf.fderiv.intervalIntegral_comp hLc.aestronglyMeasurable (.of_forall hL1)
  have hcomp := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt _).comp hG_an
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  refine hcomp.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hρ] with z hz
  dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
  have hmem : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (s : ℂ) • z ∈ Metric.ball (0 : Fin 2 → ℂ) ρ := by
    intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz
  have hcont : ContinuousOn (fun s : ℝ ↦ fderiv ℂ f ((s : ℂ) • z)) (Set.uIcc 0 1) :=
    fun s hs ↦ ((hball _ (hmem s hs)).fderiv.continuousAt.comp
      (f := fun s : ℝ ↦ (s : ℂ) • z) (by fun_prop)).continuousWithinAt
  exact ContinuousLinearMap.intervalIntegral_apply hcont.intervalIntegrable (Pi.single i 1)

private lemma originMultiplicity_le_of_hadamard
    {f : (Fin 2 → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℕ∞) ≤ originMultiplicity (ofAnalyticAt f hf))
    (i : Fin 2) :
    (n : ℕ∞) ≤ originMultiplicity
      (ofAnalyticAt (fun z : Fin 2 → ℂ ↦
          ∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • z) (Pi.single i 1))
        (hadamard_slice_analyticAt hf i)) := by
  have hqi_an := hadamard_slice_analyticAt hf i
  obtain ⟨p, r, hp⟩ := hf
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos with ⟨r₁, hr₁_pos_en, hr₁_lt⟩
  have hr₁_pos : (0 : NNReal) < r₁ := ENNReal.coe_pos.mp hr₁_pos_en
  have hp1 : HasFPowerSeriesOnBall f p 0 r₁ := hp.mono hr₁_pos_en hr₁_lt.le
  have hfd_series : HasFPowerSeriesOnBall (fderiv ℂ f) p.derivSeries 0 r₁ := hp1.fderiv
  have hp_lt : ∀ k < n + 1, ∀ w : Fin 2 → ℂ, p k (fun _ ↦ w) = 0 := by
    intro k hk w
    have hlt : (k : ℕ∞) < PowerSeries.order
        (taylorSeriesAlgHom (0 : ℂ) (linePullback w (ofAnalyticAt f hp.analyticAt))) :=
      lt_of_lt_of_le (Nat.cast_lt.mpr hk) (hn.trans (iInf_le _ w))
    rw [← coeff_line_eq_series f hp w k]; exact PowerSeries.coeff_of_lt_order k hlt
  have hderivSeries_lt : ∀ k < n, ∀ z : Fin 2 → ℂ, p.derivSeries k (fun _ ↦ z) = 0 := by
    intro k hk z
    let q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ :=
      fun m ↦ if h : m = k + 1 then h ▸ p (k + 1) else 0
    have hq_rad : (r₁ : ENNReal) ≤ q.radius := by
      refine hp1.r_le.trans (iSup₂_le fun r C ↦ iSup_le fun hC ↦ ?_)
      refine le_iSup₂_of_le r C (le_iSup_of_le (fun m ↦ ?_) le_rfl)
      refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg r.2 m)).trans (hC m)
      dsimp only [q]; split_ifs with hm
      · subst hm; exact le_rfl
      · simp
    have hq_series : HasFPowerSeriesOnBall (0 : (Fin 2 → ℂ) → ℂ) q 0 r₁ := by
      refine ⟨hq_rad, hr₁_pos_en, fun {x} _ ↦ ?_⟩
      have hterm0 : ∀ m : ℕ, q m (fun _ ↦ x) = 0 := by
        intro m; dsimp only [q]; split_ifs with hm
        · subst hm; exact hp_lt (k + 1) (by omega) x
        · rfl
      simp [hterm0]
    have hq_fderiv :
        HasFPowerSeriesAt (0 : (Fin 2 → ℂ) → (Fin 2 → ℂ) →L[ℂ] ℂ) q.derivSeries 0 := by
      have hfd0 : fderiv ℂ (0 : (Fin 2 → ℂ) → ℂ) = 0 := by ext x v; simp
      exact hfd0 ▸ hq_series.fderiv.hasFPowerSeriesAt
    have hq_eq : q.derivSeries k (fun _ ↦ z) = 0 := hq_fderiv.apply_eq_zero k z
    have hpq : p.derivSeries k (fun _ ↦ z) = q.derivSeries k (fun _ ↦ z) := by
      ext y
      simp only [FormalMultilinearSeries.derivSeries,
        ContinuousLinearMap.compFormalMultilinearSeries_apply,
        FormalMultilinearSeries.changeOriginSeries,
        ContinuousLinearMap.compContinuousMultilinearMap_coe,
        Function.comp_apply]
      congr 2
      ext u
      simp only [sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hu : u = fun _ ↦ u 0 := by ext i; fin_cases i; rfl
      rw [hu, FormalMultilinearSeries.changeOriginSeriesTerm_apply,
        FormalMultilinearSeries.changeOriginSeriesTerm_apply]
      congr 1
      generalize hm : 1 + k = m
      dsimp only [q]
      split_ifs with h1k
      · subst h1k; rfl
      · omega
    rw [hpq, hq_eq]
  let r₂ : NNReal := r₁ / 2
  have hr₂_pos : 0 < r₂ := half_pos hr₁_pos
  have hr₂_lt : (r₂ : ENNReal) < r₁ := ENNReal.coe_lt_coe.mpr (NNReal.half_lt_self hr₁_pos.ne')
  have hsum_norm : Summable (fun m : ℕ ↦ ‖p.derivSeries m‖ * (r₂ : ℝ) ^ m) :=
    p.derivSeries.summable_norm_mul_pow (hr₂_lt.trans_le hfd_series.r_le)
  let C : ℝ := ∑' m : ℕ, ‖p.derivSeries (m + n)‖ * (r₂ : ℝ) ^ m
  have hC_nonneg : 0 ≤ C :=
    tsum_nonneg fun m ↦ mul_nonneg (norm_nonneg (p.derivSeries (m + n))) (pow_nonneg r₂.2 _)
  have hfderiv_bound : ∀ z : Fin 2 → ℂ, ‖z‖ ≤ r₂ → ‖fderiv ℂ f z‖ ≤ C * ‖z‖ ^ n := by
    intro z hz
    have hzeball : z ∈ Metric.eball (0 : Fin 2 → ℂ) r₁ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hz).trans_lt (by simpa using hr₂_lt)
    have hhas := hfd_series.hasSum hzeball
    rw [zero_add] at hhas
    have hshift : HasSum (fun m : ℕ ↦ p.derivSeries (m + n) (fun _ ↦ z)) (fderiv ℂ f z) := by
      rw [← hasSum_nat_add_iff' n] at hhas
      have hzero_sum : ∑ k ∈ Finset.range n, p.derivSeries k (fun _ ↦ z) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hderivSeries_lt k (Finset.mem_range.mp hk) z
      rwa [hzero_sum, sub_zero] at hhas
    have hterm_le : ∀ m : ℕ, ‖p.derivSeries (m + n) (fun _ ↦ z)‖ ≤
        (‖p.derivSeries (m + n)‖ * (r₂ : ℝ) ^ m) * ‖z‖ ^ n := by
      intro m
      calc ‖p.derivSeries (m + n) (fun _ ↦ z)‖
          ≤ ‖p.derivSeries (m + n)‖ * ∏ _ : Fin (m + n), ‖z‖ :=
            (p.derivSeries (m + n)).le_opNorm _
        _ = ‖p.derivSeries (m + n)‖ * ‖z‖ ^ (m + n) := by simp
        _ = (‖p.derivSeries (m + n)‖ * ‖z‖ ^ m) * ‖z‖ ^ n := by rw [pow_add]; ring
        _ ≤ (‖p.derivSeries (m + n)‖ * (r₂ : ℝ) ^ m) * ‖z‖ ^ n := by gcongr
    have hsum_dom :
        Summable (fun m : ℕ ↦ (‖p.derivSeries (m + n)‖ * (r₂ : ℝ) ^ m) * ‖z‖ ^ n) := by
      have hsum_shift : Summable (fun m : ℕ ↦ ‖p.derivSeries (m + n)‖ * (r₂ : ℝ) ^ (m + n)) :=
        (summable_nat_add_iff n).mpr hsum_norm
      have hbase : Summable (fun m : ℕ ↦ ‖p.derivSeries (m + n)‖ * (r₂ : ℝ) ^ m) := by
        refine (hsum_shift.mul_right ((r₂ : ℝ) ^ n)⁻¹).congr fun m ↦ ?_
        rw [pow_add]
        have hr2_ne : ((r₂ : ℝ) ^ n) ≠ 0 := pow_ne_zero n (NNReal.coe_ne_zero.mpr hr₂_pos.ne')
        field_simp
      exact hbase.mul_right (‖z‖ ^ n)
    have hsum_norm_z : Summable (fun m : ℕ ↦ ‖p.derivSeries (m + n) (fun _ ↦ z)‖) :=
      hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    calc ‖fderiv ℂ f z‖
        = ‖∑' m : ℕ, p.derivSeries (m + n) (fun _ ↦ z)‖ := by rw [hshift.tsum_eq]
      _ ≤ ∑' m : ℕ, ‖p.derivSeries (m + n) (fun _ ↦ z)‖ := norm_tsum_le_tsum_norm hsum_norm_z
      _ ≤ ∑' m : ℕ, (‖p.derivSeries (m + n)‖ * (r₂ : ℝ) ^ m) * ‖z‖ ^ n :=
          hsum_norm_z.tsum_le_tsum hterm_le hsum_dom
      _ = C * ‖z‖ ^ n := tsum_mul_right
  refine le_iInf fun v ↦ ?_
  have hline_an : AnalyticAt ℂ
      (fun t : ℂ ↦ ∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • (t • v)) (Pi.single i 1)) 0 :=
    hqi_an.comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul ℂ v)
  rw [lineDirOrder, linePullback_ofAnalyticAt, taylorSeriesAlgHom_ofAnalyticAt,
    order_taylorSeries_eq_analyticOrderAt hline_an]
  have hpow_ord : analyticOrderAt ((· - (0 : ℂ)) ^ n) 0 = (n : ℕ∞) :=
    analyticOrderAt_centeredMonomial
  have hpow_eq : (fun t : ℂ ↦ t ^ n) = ((· - (0 : ℂ)) ^ n) := by ext t; simp
  rw [← hpow_ord, ← hpow_eq]
  refine hline_an.analyticOrderAt_le_of_isBigO ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * ‖v‖ ^ n, ?_⟩
  have hrad : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ * ‖v‖ ≤ r₂ := by
    have hcont : Continuous fun t : ℂ ↦ ‖t‖ * ‖v‖ := by fun_prop
    exact (by simpa using hcont.tendsto (0 : ℂ) :
      Filter.Tendsto (fun t : ℂ ↦ ‖t‖ * ‖v‖) (𝓝 0) (𝓝 0)).eventually
      (Iic_mem_nhds (NNReal.coe_pos.mpr hr₂_pos))
  filter_upwards [hrad] with t ht
  have hint_le : ‖∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • (t • v)) (Pi.single i 1)‖ ≤
      C * ‖v‖ ^ n * ‖t ^ n‖ := by
    have hbound_s : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖fderiv ℂ f ((s : ℂ) • (t • v)) (Pi.single i 1)‖ ≤ C * ‖v‖ ^ n * ‖t‖ ^ n := by
      intro s hs; rw [Set.uIoc_of_le zero_le_one] at hs
      have hsnorm : ‖(s : ℂ) • (t • v)‖ ≤ ‖t‖ * ‖v‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
        exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg t) (norm_nonneg v)) hs.2
      calc ‖fderiv ℂ f ((s : ℂ) • (t • v)) (Pi.single i 1)‖
          ≤ ‖fderiv ℂ f ((s : ℂ) • (t • v))‖ * ‖(Pi.single i (1 : ℂ) : Fin 2 → ℂ)‖ :=
            (fderiv ℂ f _).le_opNorm _
        _ ≤ ‖fderiv ℂ f ((s : ℂ) • (t • v))‖ * 1 := by gcongr; simp [Pi.norm_single]
        _ = ‖fderiv ℂ f ((s : ℂ) • (t • v))‖ := mul_one _
        _ ≤ C * ‖(s : ℂ) • (t • v)‖ ^ n := hfderiv_bound _ (hsnorm.trans ht)
        _ ≤ C * (‖t‖ * ‖v‖) ^ n := by gcongr
        _ = C * ‖v‖ ^ n * ‖t‖ ^ n := by rw [mul_pow]; ring
    simpa [sub_zero, norm_pow] using intervalIntegral.norm_integral_le_of_norm_le_const hbound_s
  simpa [Real.norm_of_nonneg (mul_nonneg hC_nonneg (pow_nonneg (norm_nonneg v) n))] using hint_le

private lemma mem_maximalIdeal_pow_of_le_originMultiplicity :
    ∀ (n : ℕ) {h : analyticGerms ℂ (0 : Fin 2 → ℂ)},
      (n : ℕ∞) ≤ originMultiplicity h →
        h ∈ (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ))) ^ n
  | 0, h, _ => by simp
  | n + 1, h, hn => by
      obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt h
      have hf0 : f 0 = 0 := by
        have h1 : (1 : ℕ∞) ≤ lineDirOrder 0 (ofAnalyticAt f hf) :=
          (Nat.cast_le.mpr (Nat.le_add_left 1 n)).trans (hn.trans (iInf_le _ 0))
        rw [lineDirOrder, linePullback_ofAnalyticAt, taylorSeriesAlgHom_ofAnalyticAt] at h1
        have hc0 := PowerSeries.coeff_of_lt_order 0 (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) h1)
        rw [coeff_taylorSeries, Function.iterate_zero_apply, zero_smul] at hc0
        exact hc0
      let q (i : Fin 2) : analyticGerms ℂ (0 : Fin 2 → ℂ) :=
        ofAnalyticAt (fun z : Fin 2 → ℂ ↦
            ∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • z) (Pi.single i 1))
          (hadamard_slice_analyticAt hf i)
      have hfactor : ofAnalyticAt f hf = planeCoordGerm 0 * q 0 + planeCoordGerm 1 * q 1 := by
        apply Subtype.ext
        rw [coe_ofAnalyticAt, Subring.coe_add, Subring.coe_mul, Subring.coe_mul]
        have hev : f =ᶠ[𝓝 (0 : Fin 2 → ℂ)]
            (fun z : Fin 2 → ℂ ↦ z 0 *
              ∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • z) (Pi.single 0 1)) +
            (fun z : Fin 2 → ℂ ↦ z 1 *
              ∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • z) (Pi.single 1 1)) := by
          obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
          filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hρ] with z hz
          have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) • z ∈ Metric.ball (0 : Fin 2 → ℂ) ρ := by
            intro s hs; rw [Metric.mem_ball, dist_zero_right] at hz ⊢
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz
          have hcont : ContinuousOn (fun s : ℝ ↦ fderiv ℂ f ((s : ℂ) • z)) (Set.Icc 0 1) :=
            fun s hs ↦ ((hball _ (hmem s hs)).fderiv.continuousAt.comp
              (f := fun s : ℝ ↦ (s : ℂ) • z) (by fun_prop)).continuousWithinAt
          have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
              HasDerivAt (fun t : ℂ ↦ f (t • z))
                (fderiv ℂ f ((0 + s • (1 : ℂ)) • z) z) (0 + s • (1 : ℂ)) := by
            intro s hs
            rw [show (0 + s • (1 : ℂ)) = (s : ℂ) by simp [RCLike.real_smul_eq_coe_mul]]
            simpa [Function.comp_def] using
              (hball _ (hmem s hs)).differentiableAt.hasFDerivAt.comp_hasDerivAt (s : ℂ)
                (HasDerivAt.smul_const (hasDerivAt_id (s : ℂ)) z)
          have hFTC := intervalIntegral.integral_unitInterval_deriv_eq_sub
            (f := fun t : ℂ ↦ f (t • z))
            (f' := fun t : ℂ ↦ fderiv ℂ f (t • z) z) (z₀ := 0) (z₁ := 1)
            (by simpa [RCLike.real_smul_eq_coe_mul] using
              hcont.clm_apply (continuousOn_const (c := z))) hderiv
          simp only [RCLike.real_smul_eq_coe_mul, mul_one, one_smul, zero_smul, zero_add,
            hf0, sub_zero] at hFTC
          rw [Pi.add_apply, ← hFTC]
          have hz_decomp : z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 := by
            ext j; fin_cases j <;> simp
          have h_integrand : ∀ s : ℝ, fderiv ℂ f ((s : ℂ) • z) z =
              z 0 * fderiv ℂ f ((s : ℂ) • z) (Pi.single 0 1) +
              z 1 * fderiv ℂ f ((s : ℂ) • z) (Pi.single 1 1) := fun s ↦ by
            conv_lhs => arg 2; rw [hz_decomp]
            simp only [map_add, map_smul, smul_eq_mul]
          calc ∫ t : ℝ in (0 : ℝ)..1, fderiv ℂ f ((t : ℂ) • z) z
              = ∫ s : ℝ in (0 : ℝ)..1, (z 0 * fderiv ℂ f ((s : ℂ) • z) (Pi.single 0 1) +
                  z 1 * fderiv ℂ f ((s : ℂ) • z) (Pi.single 1 1)) :=
                intervalIntegral.integral_congr fun s _ ↦ h_integrand s
            _ = (∫ s : ℝ in (0 : ℝ)..1, z 0 * fderiv ℂ f ((s : ℂ) • z) (Pi.single 0 1)) +
                  (∫ s : ℝ in (0 : ℝ)..1, z 1 * fderiv ℂ f ((s : ℂ) • z) (Pi.single 1 1)) :=
                intervalIntegral.integral_add
                  (((ContinuousLinearMap.apply ℂ ℂ (Pi.single 0 1)).continuous.comp_continuousOn
                    hcont).const_mul (z 0) |>.intervalIntegrable_of_Icc zero_le_one)
                  (((ContinuousLinearMap.apply ℂ ℂ (Pi.single 1 1)).continuous.comp_continuousOn
                    hcont).const_mul (z 1) |>.intervalIntegrable_of_Icc zero_le_one)
            _ = (z 0 * ∫ s : ℝ in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • z) (Pi.single 0 1)) +
                  z 1 * ∫ s : ℝ in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • z) (Pi.single 1 1) := by
                rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hgerm : (↑f : Filter.Germ (𝓝 (0 : Fin 2 → ℂ)) ℂ) =
            ↑(fun z : Fin 2 → ℂ ↦ z 0 *
              ∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • z) (Pi.single 0 1)) +
            ↑(fun z : Fin 2 → ℂ ↦ z 1 *
              ∫ s in (0 : ℝ)..1, fderiv ℂ f ((s : ℂ) • z) (Pi.single 1 1)) :=
          Germ.coe_eq.2 hev
        rw [hgerm]
        simp only [planeCoordGerm_def, coordGerm_def, coe_ofAnalyticAt, q]
        exact Germ.coe_eq.2 (.of_forall fun z ↦ by simp)
      rw [hfactor, pow_succ']
      refine Ideal.add_mem _ (Ideal.mul_mem_mul ?_ ?_) (Ideal.mul_mem_mul ?_ ?_)
      · rw [planeCoordGerm_def, mem_maximalIdeal_iff, eval_coordGerm]
      · exact mem_maximalIdeal_pow_of_le_originMultiplicity n
          (originMultiplicity_le_of_hadamard hf hn 0)
      · rw [planeCoordGerm_def, mem_maximalIdeal_iff, eval_coordGerm]
      · exact mem_maximalIdeal_pow_of_le_originMultiplicity n
          (originMultiplicity_le_of_hadamard hf hn 1)

/-- Multiplicity `min(I_0(x, γ), I_0(y, γ)) ∈ ℕ` of an analytic branch `γ` at `(0, 0) ∈ ℂ²`. -/
noncomputable def branchMultiplicityAtOrigin
    (γ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) : ℕ :=
  (min (γ.interMult (planeCoordGerm 0)) (γ.interMult (planeCoordGerm 1))).toNat

private lemma branchMultiplicityAtOrigin_le_interMult
    (γ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) (i : Fin 2) :
    (branchMultiplicityAtOrigin γ : ℕ∞) ≤ γ.interMult (planeCoordGerm i) := by
  have hle : min (γ.interMult (planeCoordGerm 0)) (γ.interMult (planeCoordGerm 1)) ≤
      γ.interMult (planeCoordGerm i) := by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hne_top : min (γ.interMult (planeCoordGerm 0)) (γ.interMult (planeCoordGerm 1)) ≠ ⊤ := by
    intro htop
    rw [min_eq_top, γ.interMult_eq_top_iff, γ.interMult_eq_top_iff] at htop
    apply γ.ker_ne_maximalIdeal
    refine le_antisymm γ.branchPrime_le_maximalIdeal ?_
    rw [maximalIdeal_eq_span_coordGerm (Pi.basisFun ℂ (Fin 2)) (0 : Fin 2 → ℂ), Ideal.span_le]
    rintro _ ⟨j, rfl⟩; fin_cases j
    · exact htop.1
    · exact htop.2
  rw [branchMultiplicityAtOrigin, ENat.natCast_toNat hne_top]; exact hle

private lemma branchMultiplicityAtOrigin_mul_le_of_mem_maximalIdeal_pow
    (γ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) :
    ∀ (m : ℕ) (h : analyticGerms ℂ (0 : Fin 2 → ℂ)),
      h ∈ (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ))) ^ m →
        (branchMultiplicityAtOrigin γ : ℕ∞) * m ≤ γ.interMult h
  | 0, _, _ => by simp
  | m + 1, h, hmem => by
      rw [pow_succ'] at hmem
      refine Submodule.mul_induction_on hmem ?_ ?_
      · intro a ha b hb
        rw [γ.interMult_mul, Nat.cast_succ, mul_add, mul_one, add_comm]
        have ha_le : (branchMultiplicityAtOrigin γ : ℕ∞) ≤ γ.interMult a := by
          rw [maximalIdeal_eq_span_coordGerm (Pi.basisFun ℂ (Fin 2)) (0 : Fin 2 → ℂ)] at ha
          refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ ?_)
            (fun r x _ hx ↦ ?_) ha
          · rintro _ ⟨i, rfl⟩; exact branchMultiplicityAtOrigin_le_interMult γ i
          · exact (le_min hx hy).trans (γ.min_le_interMult_add x y)
          · rw [smul_eq_mul, γ.interMult_mul]; exact hx.trans le_add_self
        exact add_le_add ha_le
          (branchMultiplicityAtOrigin_mul_le_of_mem_maximalIdeal_pow γ m b hb)
      · intro x y hx hy; exact (le_min hx hy).trans (γ.min_le_interMult_add x y)

lemma branchMultiplicityAtOrigin_mul_originMultiplicity_le
    (γ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (h : analyticGerms ℂ (0 : Fin 2 → ℂ)) :
    (branchMultiplicityAtOrigin γ : ℕ∞) * originMultiplicity h ≤ γ.interMult h := by
  by_cases hh : h = 0
  · subst hh; simp
  have hne : originMultiplicity h ≠ ⊤ := (originMultiplicity_eq_top_iff h).not.mpr hh
  generalize hm : (originMultiplicity h).toNat = m
  have hn : (m : ℕ∞) = originMultiplicity h := by rw [← hm]; exact ENat.natCast_toNat hne
  rw [← hn]
  exact branchMultiplicityAtOrigin_mul_le_of_mem_maximalIdeal_pow γ m h
    (mem_maximalIdeal_pow_of_le_originMultiplicity m hn.le)

/-- Concrete point-blowup `DivisorialPencilResolution` over `analyticGerms ℂ (0 : Fin 2 → ℂ)` with
single `(-1)`-curve `E_0` (`ι = Unit`), where `divVal () h` is the vanishing multiplicity of `h` at
the origin `(0, 0)` and `excInterMult () γ` is the branch multiplicity at `(0, 0)`. -/
noncomputable def originBlowupResolution :
    DivisorialPencilResolution (analyticGerms ℂ (0 : Fin 2 → ℂ)) Unit := by
  classical
  refine {
  graph := originBlowupGraph
  divVal := fun () h ↦ originMultiplicity h
  divVal_zero := fun () ↦ originMultiplicity_zero
  divVal_one := fun () ↦ originMultiplicity_one
  divVal_mul := fun () h₁ h₂ ↦ originMultiplicity_mul h₁ h₂
  min_le_divVal_add := fun () h₁ h₂ ↦ min_le_originMultiplicity_add h₁ h₂
  divVal_eq_top_iff := fun () h ↦ originMultiplicity_eq_top_iff h
  strictInterMult := fun h γ ↦
    if h = 0 then ⊤
    else γ.interMult h - (branchMultiplicityAtOrigin γ : ℕ∞) * originMultiplicity h
  strictInterMult_zero := fun _ ↦ by simp
  strictInterMult_one := fun _ ↦ by simp
  strictInterMult_mul := fun h₁ h₂ γ ↦ by
    by_cases hh₁ : h₁ = 0
    · subst hh₁; simp
    by_cases hh₂ : h₂ = 0
    · subst hh₂; simp
    have hh12 : h₁ * h₂ ≠ 0 := mul_ne_zero hh₁ hh₂
    simp only [hh₁, hh₂, hh12, ↓reduceIte]
    rw [γ.interMult_mul, originMultiplicity_mul, mul_add]
    have hle1 := branchMultiplicityAtOrigin_mul_originMultiplicity_le γ h₁
    have hle2 := branchMultiplicityAtOrigin_mul_originMultiplicity_le γ h₂
    have hm1_ne : (branchMultiplicityAtOrigin γ : ℕ∞) * originMultiplicity h₁ ≠ ⊤ :=
      WithTop.mul_ne_top (ENat.natCast_ne_top _) ((originMultiplicity_eq_top_iff h₁).not.mpr hh₁)
    have hm2_ne : (branchMultiplicityAtOrigin γ : ℕ∞) * originMultiplicity h₂ ≠ ⊤ :=
      WithTop.mul_ne_top (ENat.natCast_ne_top _) ((originMultiplicity_eq_top_iff h₂).not.mpr hh₂)
    obtain ⟨nm₁, hnm₁⟩ := ENat.ne_top_iff_exists.mp hm1_ne
    obtain ⟨nm₂, hnm₂⟩ := ENat.ne_top_iff_exists.mp hm2_ne
    rw [← hnm₁] at hle1 ⊢
    rw [← hnm₂] at hle2 ⊢
    cases hgm1 : γ.interMult h₁ with
    | top =>
        rw [← Nat.cast_add]
        change (⊤ : ℕ∞) = (⊤ : ℕ∞) + (γ.interMult h₂ - ↑nm₂)
        exact (top_add _).symm
    | coe na₁ =>
        cases hgm2 : γ.interMult h₂ with
        | top =>
            rw [← Nat.cast_add]
            change (⊤ : ℕ∞) = (↑na₁ - ↑nm₁) + (⊤ : ℕ∞)
            exact (add_top _).symm
        | coe na₂ =>
            rw [hgm1] at hle1
            rw [hgm2] at hle2
            simp only [Nat.cast_le] at hle1 hle2
            simp only [← Nat.cast_add, ← ENat.natCast_sub, Nat.cast_inj]; omega
  excInterMult := fun () γ ↦ branchMultiplicityAtOrigin γ
  totalTransform_decomp := fun h γ ↦ by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    by_cases hh : h = 0
    · subst hh; simp [originMultiplicity_zero]
    · simp only [hh, ↓reduceIte]
      exact (tsub_add_cancel_of_le
        (branchMultiplicityAtOrigin_mul_originMultiplicity_le γ h)).symm }

/-- The planar coordinates `planeCoordGerm 0` and `planeCoordGerm 1` both have divisorial valuation
`1` on `originBlowupResolution`. -/
theorem originBlowupResolution_divVal_planeCoordGerm (i : Fin 2) :
    originBlowupResolution.divVal () (planeCoordGerm i) = 1 := by
  have hmain : originMultiplicity (planeCoordGerm i) = 1 := by
    refine le_antisymm ?_ (le_iInf fun v ↦ one_le_lineDirOrder_of_mem_maximalIdeal v ?_)
    · have hle : originMultiplicity (planeCoordGerm i) ≤
          lineDirOrder (Pi.single i 1) (planeCoordGerm i) := iInf_le _ (Pi.single i 1)
      have hord : lineDirOrder (Pi.single i 1) (planeCoordGerm i) = 1 := by
        rw [lineDirOrder, linePullback, planeCoordGerm_def, coordGerm_def, pullbackAlgHom_apply,
          pullback_ofAnalyticAt]
        dsimp only [Function.comp_def]
        have heq : ofAnalyticAt (fun t : ℂ ↦
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i
              (t • Pi.single i (1 : ℂ) - 0))
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt _).comp
              ((analyticAt_id.smul analyticAt_const).sub analyticAt_const)) =
            uniformizer (0 : ℂ) := by
          rw [uniformizer_def]; exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp)
        rw [heq, taylorSeriesAlgHom_uniformizer, PowerSeries.order_X]
      exact hord ▸ hle
    · rw [planeCoordGerm_def, mem_maximalIdeal_iff, eval_coordGerm]
  exact hmain

/-- The cusp curve `y² - x³` has divisorial valuation `2` on `originBlowupResolution`. -/
theorem originBlowupResolution_divVal_cusp :
    originBlowupResolution.divVal () (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3) = 2 := by
  have hmain : originMultiplicity (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3) = 2 := by
    refine le_antisymm ?_ (le_iInf fun v ↦ ?_)
    · have hle : originMultiplicity (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3) ≤
          lineDirOrder (Pi.single 1 1) (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3) :=
        iInf_le _ (Pi.single 1 1)
      have hord :
          lineDirOrder (Pi.single 1 1) (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3) = 2 := by
        rw [lineDirOrder, map_sub, map_pow, map_pow]
        have hp0 : linePullback (Pi.single 1 1) (planeCoordGerm 0) = 0 := by
          rw [linePullback, planeCoordGerm_def, coordGerm_def, pullbackAlgHom_apply,
            pullback_ofAnalyticAt, ← ofAnalyticAt_zero]
          exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp)
        have hp1 : linePullback (Pi.single 1 1) (planeCoordGerm 1) = uniformizer (0 : ℂ) := by
          rw [linePullback, planeCoordGerm_def, coordGerm_def, pullbackAlgHom_apply,
            pullback_ofAnalyticAt, uniformizer_def]
          exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp)
        rw [hp0, hp1, zero_pow (by decide), sub_zero, map_pow, taylorSeriesAlgHom_uniformizer,
          PowerSeries.order_X_pow]; rfl
      exact hord ▸ hle
    · have hmem : planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3 ∈
          (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ))) ^ 2 := by
        have h0 :
            planeCoordGerm 0 ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ)) := by
          rw [planeCoordGerm_def, mem_maximalIdeal_iff, eval_coordGerm]
        have h1 :
            planeCoordGerm 1 ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ)) := by
          rw [planeCoordGerm_def, mem_maximalIdeal_iff, eval_coordGerm]
        refine Ideal.sub_mem _ (Ideal.pow_mem_pow h1 2) ?_
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ (planeCoordGerm 0) 2]
        exact Ideal.mul_mem_right (planeCoordGerm 0) _ (Ideal.pow_mem_pow h0 2)
      have hm2 : ∀ h ∈ (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ))) ^ 2,
          (2 : ℕ∞) ≤ lineDirOrder v h := by
        intro h hh; rw [pow_two] at hh
        refine Submodule.mul_induction_on hh ?_ ?_
        · intro a ha b hb; rw [lineDirOrder_mul]
          exact add_le_add (one_le_lineDirOrder_of_mem_maximalIdeal v ha)
            (one_le_lineDirOrder_of_mem_maximalIdeal v hb)
        · intro x y hx hy
          refine (le_min hx hy).trans ?_
          change PowerSeries.order (taylorSeriesAlgHom 0 (linePullback v (x + y))) ≥ _
          rw [map_add, map_add]; exact PowerSeries.min_order_le_order_add _ _
      exact hm2 _ hmem
  exact hmain

/-- **Disjoint and non-disjoint strict-transform verification on `originBlowupResolution`**:
along `coordBranchX` (`t ↦ (t, 0)`), `x²` has disjoint strict transform (`strictInterMult = 0`) and
`I_0(x², coordBranchX) = 2`, while `y² - x³` meets `coordBranchX` with strict-transform multiplicity
`1` and total-transform decomposition `I_0(y² - x³, coordBranchX) = 1 + 1 · 2 = 3`. -/
theorem originBlowupResolution_coordBranchX_decomp :
    originBlowupResolution.excInterMult () coordBranchX = 1 ∧
      originBlowupResolution.strictInterMult (planeCoordGerm 0 ^ 2) coordBranchX = 0 ∧
      coordBranchX.interMult (planeCoordGerm 0 ^ 2) = 2 ∧
      originBlowupResolution.strictInterMult (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3)
        coordBranchX = 1 ∧
      coordBranchX.interMult (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3) = 3 := by
  have hexc : originBlowupResolution.excInterMult () coordBranchX = 1 := by
    dsimp only [originBlowupResolution, branchMultiplicityAtOrigin]
    rw [interMult_coordBranchX_planeCoordGerm.1, interMult_coordBranchX_planeCoordGerm.2]; rfl
  have hvx2 : originBlowupResolution.divVal () (planeCoordGerm 0 ^ 2) = 2 := by
    rw [originBlowupResolution.divVal_pow, originBlowupResolution_divVal_planeCoordGerm]; rfl
  have hix2 : coordBranchX.interMult (planeCoordGerm 0 ^ 2) = 2 := by
    rw [coordBranchX.interMult_pow, interMult_coordBranchX_planeCoordGerm.1]; rfl
  have hx2_ne : planeCoordGerm 0 ^ 2 ≠ 0 := fun h0 ↦ by
    have hi := congrArg coordBranchX.interMult h0
    rw [hix2, coordBranchX.interMult_zero] at hi; exact ENat.natCast_ne_top 2 hi
  have hsx2 : originBlowupResolution.strictInterMult (planeCoordGerm 0 ^ 2) coordBranchX = 0 := by
    classical
    dsimp only [originBlowupResolution]; rw [ite_eq_right_iff.mpr fun h ↦ (hx2_ne h).elim]
    have hmul : (branchMultiplicityAtOrigin coordBranchX : ℕ∞) *
        originMultiplicity (planeCoordGerm 0 ^ 2) = 2 := by
      change (originBlowupResolution.excInterMult () coordBranchX : ℕ∞) *
        originBlowupResolution.divVal () (planeCoordGerm 0 ^ 2) = 2
      rw [hexc, hvx2]; rfl
    rw [hix2, hmul, tsub_self]
  have hicusp : coordBranchX.interMult (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3) = 3 := by
    have hy0 : coordBranchX.param (planeCoordGerm 1) = 0 :=
      (coordBranchX.mem_branchPrime_iff).mp (by
        rw [← coordBranchX.interMult_eq_top_iff, interMult_coordBranchX_planeCoordGerm.2])
    rw [coordBranchX.interMult_def, map_sub, map_pow, map_pow, hy0, zero_pow (by decide),
      zero_sub, map_neg, PowerSeries.order_neg, ← map_pow, ← coordBranchX.interMult_def,
      coordBranchX.interMult_pow, interMult_coordBranchX_planeCoordGerm.1]; rfl
  have hcusp_ne : planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3 ≠ 0 := fun h0 ↦ by
    have hi := congrArg coordBranchX.interMult h0
    rw [hicusp, coordBranchX.interMult_zero] at hi; exact ENat.natCast_ne_top 3 hi
  have hscusp :
      originBlowupResolution.strictInterMult (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3)
        coordBranchX = 1 := by
    classical
    dsimp only [originBlowupResolution]; rw [ite_eq_right_iff.mpr fun h ↦ (hcusp_ne h).elim]
    have hmul : (branchMultiplicityAtOrigin coordBranchX : ℕ∞) *
        originMultiplicity (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3) = 2 := by
      change (originBlowupResolution.excInterMult () coordBranchX : ℕ∞) *
        originBlowupResolution.divVal () (planeCoordGerm 1 ^ 2 - planeCoordGerm 0 ^ 3) = 2
      rw [hexc, originBlowupResolution_divVal_cusp]; rfl
    rw [hicusp, hmul]; rfl
  exact ⟨hexc, hsx2, hix2, hscusp, hicusp⟩

/-- **Trivial smooth coordinate projection tree**: single `.nodalZone` root of weight `0` at every
depth, modeling a regular submersion / local biholomorphism `(x, y) : (ℂ², 0) → (ℂ², 0)`. -/
def smoothCoordPencilTree : DiscriminantPencilTree where
  level _ := PUnit
  boundaryType _ _ := .nodalZone
  parent _ u := u
  weight _ _ := 0
  weight_eq_top_iff _ _ := by simp
  weight_parent_le _ _ := le_rfl
  inftyLeaf_stable _ _ h := by cases h

/-- Unique maximal branch of `smoothCoordPencilTree`. -/
def smoothCoordMaximalBranch : MaximalBranch smoothCoordPencilTree where
  seq _ := ⟨⟩
  parent_seq _ := rfl

/-- **Smooth coordinate projection witness**: for `φ = (x, y)` on `analyticGerms ℂ (0 : Fin 2 → ℂ)`,
the critical locus `𝒞(φ)` is empty (`∅`), `ℬ⁰ = PEmpty`, and `𝒞(φ₁) = 𝒞(φ) = ∅`. -/
noncomputable def smoothCoordPencilDecomposition :
    HasPencilDiscriminantDecomposition smoothCoordPencilTree
      (planeCoordGerm 0) (planeCoordGerm 1) where
  BoundaryIdx := PEmpty
  boundaryLevel e := PEmpty.elim e
  boundaryNode e := PEmpty.elim e
  boundaryNode_ne_inftyLeaf e := PEmpty.elim e
  critBranches := ∅
  packet e := PEmpty.elim e
  packet_pairwiseDisjoint a _ _ _ _ := PEmpty.elim a
  mem_critBranches_iff γ := by simp
  packet_polarRatio e := PEmpty.elim e
  pencilShear := 0
  specialFiberCurve e := PEmpty.elim e
  specialFiberUnit e := PEmpty.elim e
  specialFiberCurve_eq e := PEmpty.elim e
  φ := AlgHom.id ℂ (analyticGerms ℂ (0 : Fin 2 → ℂ))
  φ_coord_zero := rfl
  φ_coord_one := rfl
  critBranches_isCritical _ h := (Finset.notMem_empty _ h).elim

/-- Polynomial map `(z₀, z₁) ↦ (z₀² + z₁⁶, z₀⁶ + z₁³)` on `ℂ²`. -/
@[expose]
def cuspMapFun : (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
  fun z ↦ ![z 0 ^ 2 + z 1 ^ 6, z 0 ^ 6 + z 1 ^ 3]

/-- Analyticity of `cuspMapFun` at `0 : Fin 2 → ℂ`. -/
theorem cuspMapFun_analytic : AnalyticAt ℂ cuspMapFun 0 :=
  AnalyticAt.pi fun i ↦ by
    fin_cases i
    · exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0).pow
        2).add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0).pow 6)
    · exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0).pow
        6).add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0).pow 3)

/-- Basepoint preservation `cuspMapFun 0 = 0`. -/
theorem cuspMapFun_zero : cuspMapFun 0 = 0 := by
  ext i; fin_cases i <;> simp [cuspMapFun]

/-- **Ramified cusp-monomial plane projection** `(x, y) ↦ (x² + y⁶, x⁶ + y³)` on
`analyticGerms ℂ (0 : Fin 2 → ℂ)`, which maps `coordBranchX` (`t ↦ (t, 0)`) onto `v = u³` with
direct image degree `k = 2` and `coordBranchY` (`t ↦ (0, t)`) onto `u = v²` with direct image
degree `k = 3`. -/
@[expose]
noncomputable def cuspMapHom :
    analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : Fin 2 → ℂ) :=
  pullbackAlgHom cuspMapFun cuspMapFun_analytic cuspMapFun_zero

/-- Definitional unfolding of `cuspMapHom`. -/
theorem cuspMapHom_def :
    cuspMapHom = pullbackAlgHom cuspMapFun cuspMapFun_analytic cuspMapFun_zero := rfl

/-- Evaluation of `cuspMapHom` on the first coordinate germ `x`. -/
theorem cuspMapHom_planeCoordGerm_zero :
    cuspMapHom (planeCoordGerm 0) = planeCoordGerm 0 ^ 2 + planeCoordGerm 1 ^ 6 := by
  rw [cuspMapHom_def, planeCoordGerm_def, planeCoordGerm_def, coordGerm_def, coordGerm_def,
    pullbackAlgHom_apply, pullback_ofAnalyticAt]
  apply Subtype.ext
  simp only [coe_ofAnalyticAt, Subring.coe_add, Subring.coe_pow]
  exact Germ.coe_eq.2 (.of_forall fun z ↦ by simp [cuspMapFun])

/-- Evaluation of `cuspMapHom` on the second coordinate germ `y`. -/
theorem cuspMapHom_planeCoordGerm_one :
    cuspMapHom (planeCoordGerm 1) = planeCoordGerm 0 ^ 6 + planeCoordGerm 1 ^ 3 := by
  rw [cuspMapHom_def, planeCoordGerm_def, planeCoordGerm_def, coordGerm_def, coordGerm_def,
    pullbackAlgHom_apply, pullback_ofAnalyticAt]
  apply Subtype.ext
  simp only [coe_ofAnalyticAt, Subring.coe_add, Subring.coe_pow]
  exact Germ.coe_eq.2 (.of_forall fun z ↦ by simp [cuspMapFun])

private lemma not_moduleFinite_quotient_of_order_mul
    (S : Subalgebra ℂ (analyticGerms ℂ (0 : ℂ))) {d : ℕ} (hd : 2 ≤ d)
    (hord : ∀ y ∈ S, y ≠ 0 →
      d ∣ (PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) y)).toNat) :
    ¬ Module.Finite ℂ (analyticGerms ℂ (0 : ℂ) ⧸ S.toSubmodule) := by
  intro hfin
  let N := Module.finrank ℂ (analyticGerms ℂ (0 : ℂ) ⧸ S.toSubmodule)
  let v : Fin (N + 1) → analyticGerms ℂ (0 : ℂ) ⧸ S.toSubmodule :=
    fun j ↦ S.toSubmodule.mkQ (uniformizer (0 : ℂ) ^ (d * j.val + 1))
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set y : analyticGerms ℂ (0 : ℂ) :=
      ∑ j : Fin (N + 1), algebraMap ℂ (analyticGerms ℂ (0 : ℂ)) (c j) *
        uniformizer (0 : ℂ) ^ (d * j.val + 1)
    have hmk : S.toSubmodule.mkQ y = 0 := by
      have hc' : S.toSubmodule.mkQ (∑ j : Fin (N + 1), c j •
          uniformizer (0 : ℂ) ^ (d * j.val + 1)) = 0 := by
        simpa [v] using hc
      simpa [y, Algebra.smul_def] using hc'
    have hyS : y ∈ S := (Submodule.Quotient.mk_eq_zero _).mp hmk
    have hseries : taylorSeriesAlgHom (0 : ℂ) y =
        ∑ j : Fin (N + 1), PowerSeries.C (c j) * PowerSeries.X ^ (d * j.val + 1) := by
      simp only [y, map_sum, map_mul, map_pow, AlgHom.commutes, taylorSeriesAlgHom_uniformizer]
      rfl
    have hcoeff : ∀ k : ℕ, PowerSeries.coeff k (taylorSeriesAlgHom (0 : ℂ) y) =
        ∑ j : Fin (N + 1), if d * j.val + 1 = k then c j else 0 := by
      intro k
      rw [hseries, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, eq_comm]
    by_contra hc_ne
    push Not at hc_ne
    obtain ⟨j_ex, hj_ex⟩ := hc_ne
    have hex : ∃ n : ℕ, ∃ (hn : n < N + 1), c ⟨n, hn⟩ ≠ 0 :=
      ⟨j_ex.val, j_ex.isLt, hj_ex⟩
    classical
    let n₀ := Nat.find hex
    have hn₀_lt : n₀ < N + 1 := (Nat.find_spec hex).1
    have hc_n₀ : c ⟨n₀, hn₀_lt⟩ ≠ 0 := (Nat.find_spec hex).2
    have hcoeff_n₀ :
        PowerSeries.coeff (d * n₀ + 1) (taylorSeriesAlgHom (0 : ℂ) y) =
          c ⟨n₀, hn₀_lt⟩ := by
      rw [hcoeff, Finset.sum_eq_single ⟨n₀, hn₀_lt⟩]
      · simp
      · intro j _ hjne
        have hval_ne : d * j.val + 1 ≠ d * n₀ + 1 := fun heq ↦
          hjne (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (Nat.succ.inj heq)))
        rw [ite_eq_right_iff]
        intro heq
        exact (hval_ne (by simpa using heq)).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hy_ne : y ≠ 0 := fun hy0 ↦ by
      rw [hy0, map_zero, map_zero] at hcoeff_n₀
      exact hc_n₀ hcoeff_n₀.symm
    have hord_eq :
        PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) y) = ((d * n₀ + 1 : ℕ) : ℕ∞) := by
      refine PowerSeries.order_eq_nat.mpr ⟨?_, fun k hk ↦ ?_⟩
      · rw [hcoeff_n₀]; exact hc_n₀
      · rw [hcoeff]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with heq
        · have hjlt : j.val < n₀ := by nlinarith
          by_contra hcj
          exact Nat.find_min hex hjlt ⟨j.isLt, hcj⟩
        · rfl
    have hdvd := hord y hyS hy_ne
    rw [hord_eq, ENat.toNat_natCast] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    rcases le_or_gt q n₀ with hle | hgt
    · have hmul_le : d * q ≤ d * n₀ := Nat.mul_le_mul_left d hle
      omega
    · have hmul_ge : d * (n₀ + 1) ≤ d * q := Nat.mul_le_mul_left d hgt
      rw [mul_add, mul_one] at hmul_ge
      omega
  have hcard := hli.fintype_card_le_finrank
  simp [N] at hcard

private lemma interMult_coordBranchY_planeCoordGerm :
    coordBranchY.interMult (planeCoordGerm 0) = ⊤ ∧
      coordBranchY.interMult (planeCoordGerm 1) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [AnalyticBranch.interMult_def, coordBranchY_def, coordAxisBranch_param,
      pullbackAlgHom_apply, planeCoordGerm_def, coordGerm_def, pullback_ofAnalyticAt]
    dsimp only [Function.comp_def]
    have heq : ofAnalyticAt (fun t : ℂ ↦
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
          (t • Pi.single 1 (1 : ℂ) - 0))
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt _).comp
          ((analyticAt_id.smul analyticAt_const).sub analyticAt_const)) =
        (0 : analyticGerms ℂ (0 : ℂ)) := by
      rw [← ofAnalyticAt_zero]; exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp)
    rw [heq, map_zero, PowerSeries.order_zero]
  · rw [AnalyticBranch.interMult_def, coordBranchY_def, coordAxisBranch_param,
      pullbackAlgHom_apply, planeCoordGerm_def, coordGerm_def, pullback_ofAnalyticAt]
    dsimp only [Function.comp_def]
    have heq : ofAnalyticAt (fun t : ℂ ↦
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
          (t • Pi.single 1 (1 : ℂ) - 0))
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt _).comp
          ((analyticAt_id.smul analyticAt_const).sub analyticAt_const)) =
        uniformizer (0 : ℂ) := by
      rw [uniformizer_def]; exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp)
    rw [heq, taylorSeriesAlgHom_uniformizer, PowerSeries.order_X]

private lemma pullback_planeCoordGerm_zero_pair (g : ℂ → Fin 2 → ℂ) (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) (j : Fin 2) :
    pullbackAlgHom g hg hg0 (planeCoordGerm j) =
      ofAnalyticAt (fun s : ℂ ↦ g s j)
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j).analyticAt 0).comp_of_eq
          hg (by simp [hg0])) := by
  rw [planeCoordGerm_def, coordGerm_def, pullbackAlgHom_apply, pullback_ofAnalyticAt]
  exact ofAnalyticAt_congr (.of_forall fun s ↦ by simp)

private lemma planeCoordGerm_eq_uniformizer_of_proj {g : ℂ → Fin 2 → ℂ}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (i : Fin 2) (hi : ∀ s : ℂ, g s i = s) :
    pullbackAlgHom g hg hg0 (planeCoordGerm i) = uniformizer (0 : ℂ) := by
  rw [pullback_planeCoordGerm_zero_pair, uniformizer_def]
  exact ofAnalyticAt_congr (.of_forall fun s ↦ by simp [hi s])

private noncomputable def analyticBranch_of_param_surj_witness
    (p : analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : ℂ))
    (hsurj : Function.Surjective p) {w : analyticGerms ℂ (0 : Fin 2 → ℂ)}
    (hw_ker : p w = 0) (hw_ne : w ≠ 0) {i : Fin 2}
    (hi : p (planeCoordGerm i) = uniformizer (0 : ℂ)) :
    AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)) where
  param := p
  ker_ne_bot := by
    rw [Submodule.ne_bot_iff]
    exact ⟨w, hw_ker, hw_ne⟩
  ker_ne_maximalIdeal heq := by
    have hmem : planeCoordGerm i ∈ RingHom.ker p.toRingHom :=
      heq ▸ mem_maximalIdeal_iff.mpr (by rw [planeCoordGerm_def, eval_coordGerm])
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hi] at hmem
    exact uniformizer_ne_zero (0 : ℂ) hmem
  finite_quotient_range := by
    refine Module.Finite.of_fg_top ⟨∅, eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective p.range.toSubmodule x
    obtain ⟨φ, rfl⟩ := hsurj ψ
    have hzero : Submodule.Quotient.mk (p := p.range.toSubmodule) (p φ) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ, rfl⟩
    rw [hzero]; exact Submodule.zero_mem _

private lemma analyticBranch_of_param_surj_witness_param
    (p : analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : ℂ))
    (hsurj : Function.Surjective p) {w : analyticGerms ℂ (0 : Fin 2 → ℂ)}
    (hw_ker : p w = 0) (hw_ne : w ≠ 0) {i : Fin 2}
    (hi : p (planeCoordGerm i) = uniformizer (0 : ℂ)) :
    (analyticBranch_of_param_surj_witness p hsurj hw_ker hw_ne hi).param = p := rfl

private lemma cuspBranch_isCritical_aux
    (γ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (i : Fin 2) (k : ℕ) (hk : 2 ≤ k) (hγi : γ.interMult (cuspMapHom (planeCoordGerm i)) = k)
    (δ₀ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (pRel : analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : ℂ))
    (himg₀ : δ₀.branchPrime = γ.branchPrime.comap cuspMapHom.toRingHom)
    (hfactor : ∀ δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)),
      δ.branchPrime = γ.branchPrime.comap cuspMapHom.toRingHom →
      ∀ h : analyticGerms ℂ (0 : Fin 2 → ℂ),
        δ.param h = δ.param (pullbackAlgHom
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt 0)
          (map_zero _) (pRel h))) :
    IsCriticalBranch cuspMapHom γ := by
  rw [isCriticalBranch_def]
  refine ⟨⟨δ₀, himg₀⟩, fun δ himg ↦ ?_⟩
  have hmul := interMult_pullback_eq_mul cuspMapHom γ δ himg (planeCoordGerm i)
  rw [hγi] at hmul
  have hδi_ne_top : δ.interMult (planeCoordGerm i) ≠ ⊤ := fun htop ↦ by
    have hpos := branchDirectImageDegree_pos cuspMapHom γ δ himg
    rw [htop, ENat.mul_top (Nat.cast_ne_zero.mpr hpos.ne')] at hmul
    exact ENat.natCast_ne_top k hmul
  have hnat : k = branchDirectImageDegree cuspMapHom γ δ himg *
      δ.natInterMult (planeCoordGerm i) := by
    rw [← δ.natCast_natInterMult (δ.interMult_eq_top_iff.not.mp hδi_ne_top), ← Nat.cast_mul] at hmul
    exact Nat.cast_inj.mp hmul
  have hk_ne_one : branchDirectImageDegree cuspMapHom γ δ himg ≠ 1 := by
    intro hk1
    have hmk : δ.natInterMult (planeCoordGerm i) = k := by
      rw [hk1, one_mul] at hnat; exact hnat.symm
    let πi : analyticGerms ℂ (0 : ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : Fin 2 → ℂ) :=
      pullbackAlgHom
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt 0)
        (map_zero _)
    refine not_moduleFinite_quotient_of_order_mul δ.param.range (d := k) hk
      (fun y hy hy_ne ↦ ?_) δ.finite_quotient_range
    obtain ⟨h, rfl⟩ := hy
    change δ.param h ≠ 0 at hy_ne
    change k ∣ (PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) (δ.param h))).toNat
    have hfac_eq := hfactor δ himg h
    change δ.param h = δ.param (πi (pRel h)) at hfac_eq
    rw [hfac_eq] at hy_ne ⊢
    have hp_ne : pRel h ≠ 0 := fun h0 ↦ hy_ne (by rw [h0, map_zero, map_zero])
    obtain ⟨r, u, hfac, -⟩ := exists_eq_uniformizer_pow_mul_unit hp_ne
    have hπ_unif : πi (uniformizer (0 : ℂ)) = planeCoordGerm i := by
      dsimp only [πi]
      rw [planeCoordGerm_def, coordGerm_def, uniformizer_def, pullbackAlgHom_apply,
        pullback_ofAnalyticAt]
      exact ofAnalyticAt_congr (.of_forall fun z ↦ by simp)
    have hord_i :
        PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) (δ.param (planeCoordGerm i))) =
          (k : ℕ∞) := by
      rw [← δ.interMult_def, ← δ.natCast_natInterMult (δ.interMult_eq_top_iff.not.mp hδi_ne_top),
        hmk]
    have hu_unit : IsUnit (δ.param (πi u)) := u.isUnit.map (δ.param.comp πi).toRingHom
    have hord_u : PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) (δ.param (πi u))) = 0 := by
      obtain ⟨fu, hfu, hfu_eq⟩ := exists_ofAnalyticAt (δ.param (πi u))
      rw [← hfu_eq, taylorSeriesAlgHom_ofAnalyticAt]
      refine PowerSeries.order_eq_nat.mpr ⟨?_, fun n hn ↦ (Nat.not_lt_zero n hn).elim⟩
      rw [coeff_taylorSeries, Function.iterate_zero_apply, ← eval_ofAnalyticAt (hf := hfu),
        hfu_eq]
      exact (isUnit_iff (a := (0 : ℂ))).mp hu_unit
    rw [hfac, map_mul, map_pow, map_mul, map_pow, hπ_unif, map_mul, map_pow,
      PowerSeries.order_mul, PowerSeries.order_pow, hord_i, hord_u, add_zero, nsmul_eq_mul,
      mul_comm, ← Nat.cast_mul, ENat.toNat_natCast]
    exact dvd_mul_right k r
  have hk_pos := branchDirectImageDegree_pos cuspMapHom γ δ himg
  omega

/-- `coordBranchX` (`t ↦ (t, 0)`) is a critical branch of `cuspMapHom` with direct image
degree `k = 2 > 1` onto `v = u³`. -/
theorem isCriticalBranch_cuspMapHom_coordBranchX :
    IsCriticalBranch cuspMapHom coordBranchX := by
  let gX : ℂ → Fin 2 → ℂ := fun s ↦ ![s, s ^ 3]
  have hgX : AnalyticAt ℂ gX 0 := AnalyticAt.pi fun i ↦ by
    fin_cases i
    · exact analyticAt_id
    · exact analyticAt_id.pow 3
  have hgX0 : gX 0 = 0 := by ext i; fin_cases i <;> simp [gX]
  let pX := pullbackAlgHom gX hgX hgX0
  have hpX_surj : Function.Surjective pX := fun ψ ↦ by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt ψ
    refine ⟨ofAnalyticAt _ (hf.comp_of_eq
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0) rfl), ?_⟩
    rw [pullbackAlgHom_apply, pullback_ofAnalyticAt]
    exact ofAnalyticAt_congr (.of_forall fun s ↦ by simp [gX])
  have hw_ker : pX (planeCoordGerm 1 - planeCoordGerm 0 ^ 3) = 0 := by
    rw [map_sub, map_pow, planeCoordGerm_def, planeCoordGerm_def, coordGerm_def, coordGerm_def,
      pullbackAlgHom_apply, pullbackAlgHom_apply, pullback_ofAnalyticAt, pullback_ofAnalyticAt,
      sub_eq_zero]
    apply Subtype.ext
    rw [coe_ofAnalyticAt, Subring.coe_pow, coe_ofAnalyticAt]
    exact Germ.coe_eq.2 (.of_forall fun s ↦ by simp [gX])
  have hw_ne : planeCoordGerm 1 - planeCoordGerm 0 ^ 3 ≠ 0 := fun h0 ↦ by
    have hval := congrArg coordBranchY.interMult h0
    have hy : coordBranchY.interMult (planeCoordGerm 1 - planeCoordGerm 0 ^ 3) = 1 := by
      have h0p : coordBranchY.param (planeCoordGerm 0) = 0 :=
        (coordBranchY.mem_branchPrime_iff).mp (by
          rw [← coordBranchY.interMult_eq_top_iff, interMult_coordBranchY_planeCoordGerm.1])
      rw [AnalyticBranch.interMult_def, map_sub, map_pow, h0p, zero_pow (by decide), sub_zero,
        ← AnalyticBranch.interMult_def, interMult_coordBranchY_planeCoordGerm.2]
    rw [hy, coordBranchY.interMult_zero] at hval
    exact ENat.natCast_ne_top 1 hval
  have hpX0 : pX (planeCoordGerm 0) = uniformizer (0 : ℂ) :=
    planeCoordGerm_eq_uniformizer_of_proj hgX hgX0 0 fun s ↦ rfl
  let δX := analyticBranch_of_param_surj_witness pX hpX_surj hw_ker hw_ne hpX0
  have himgX : δX.branchPrime = coordBranchX.branchPrime.comap cuspMapHom.toRingHom := by
    ext h
    rw [δX.mem_branchPrime_iff, Ideal.mem_comap, coordBranchX.mem_branchPrime_iff, cuspMapHom_def,
      coordBranchX_def, coordAxisBranch_param, analyticBranch_of_param_surj_witness_param]
    obtain ⟨fh, hfh, rfl⟩ := exists_ofAnalyticAt h
    let sq : ℂ → ℂ := fun t ↦ t ^ 2
    have hsq_an : AnalyticAt ℂ sq 0 := analyticAt_id.pow 2
    have hsq0 : sq 0 = 0 := by norm_num [sq]
    let σ := pullbackAlgHom sq hsq_an hsq0
    have hrel : σ (pX (ofAnalyticAt fh hfh)) =
        pullbackAlgHom (fun t : ℂ ↦ t • Pi.single 0 (1 : ℂ))
          (analyticAt_id.smul analyticAt_const) (zero_smul ℂ _)
          (pullbackAlgHom cuspMapFun cuspMapFun_analytic cuspMapFun_zero
            (ofAnalyticAt fh hfh)) := by
      simp only [σ, pX, pullbackAlgHom_apply, pullback_ofAnalyticAt]
      refine ofAnalyticAt_congr (.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_def, gX, sq, cuspMapFun]
      exact congrArg fh (by ext i; fin_cases i <;> simp [← pow_mul])
    change pX (ofAnalyticAt fh hfh) = 0 ↔
      pullbackAlgHom (fun t : ℂ ↦ t • Pi.single 0 (1 : ℂ))
        (analyticAt_id.smul analyticAt_const) (zero_smul ℂ _)
        (pullbackAlgHom cuspMapFun cuspMapFun_analytic cuspMapFun_zero
          (ofAnalyticAt fh hfh)) = 0
    constructor
    · intro hp; rw [← hrel, hp, map_zero]
    · intro hcp
      by_contra hp_ne
      obtain ⟨n, u, hfac, -⟩ := exists_eq_uniformizer_pow_mul_unit hp_ne
      have hσ_unif : σ (uniformizer (0 : ℂ)) = uniformizer (0 : ℂ) ^ 2 := by
        rw [uniformizer_def, pullbackAlgHom_apply, pullback_ofAnalyticAt]
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow, coe_ofAnalyticAt, coe_ofAnalyticAt, ← Germ.coe_pow,
          Germ.coe_eq]
        exact .of_forall fun t ↦ by simp [sq]
      have hσ_unit : IsUnit (σ u) := u.isUnit.map σ.toRingHom
      have hσ_eq : σ (pX (ofAnalyticAt fh hfh)) = 0 := hrel.trans hcp
      rw [hfac, map_mul, map_pow, hσ_unif] at hσ_eq
      rcases mul_eq_zero.mp hσ_eq with hpow | hu0
      · exact pow_ne_zero _ (pow_ne_zero _ (uniformizer_ne_zero (0 : ℂ))) hpow
      · exact hσ_unit.ne_zero hu0
  have hfx : coordBranchX.interMult (cuspMapHom (planeCoordGerm 0)) = 2 := by
    have hyx0 : coordBranchX.param (planeCoordGerm 1) = 0 :=
      (coordBranchX.mem_branchPrime_iff).mp (by
        rw [← coordBranchX.interMult_eq_top_iff, interMult_coordBranchX_planeCoordGerm.2])
    rw [cuspMapHom_planeCoordGerm_zero, coordBranchX.interMult_def, map_add, map_pow,
      map_pow, hyx0, zero_pow (by decide), add_zero, ← map_pow,
      ← coordBranchX.interMult_def, coordBranchX.interMult_pow,
      interMult_coordBranchX_planeCoordGerm.1]; rfl
  refine cuspBranch_isCritical_aux coordBranchX 0 2 le_rfl hfx δX pX himgX ?_
  intro δ himg h
  obtain ⟨fh, hfh, rfl⟩ := exists_ofAnalyticAt h
  rw [← sub_eq_zero, ← map_sub, ← δ.mem_branchPrime_iff, himg, Ideal.mem_comap,
    coordBranchX.mem_branchPrime_iff, cuspMapHom_def, coordBranchX_def, coordAxisBranch_param]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, pX, pullbackAlgHom_apply,
    pullback_ofAnalyticAt]
  exact sub_eq_zero.mpr (ofAnalyticAt_congr (.of_forall fun t ↦ by
    dsimp only [Function.comp_def, gX, cuspMapFun]
    exact congrArg fh (by ext i; fin_cases i <;> simp [← pow_mul])))

/-- `coordBranchY` (`t ↦ (0, t)`) is a critical branch of `cuspMapHom` with direct image
degree `k = 3 > 1` onto `u = v²`. -/
theorem isCriticalBranch_cuspMapHom_coordBranchY :
    IsCriticalBranch cuspMapHom coordBranchY := by
  let gY : ℂ → Fin 2 → ℂ := fun s ↦ ![s ^ 2, s]
  have hgY : AnalyticAt ℂ gY 0 := AnalyticAt.pi fun i ↦ by
    fin_cases i
    · exact analyticAt_id.pow 2
    · exact analyticAt_id
  have hgY0 : gY 0 = 0 := by ext i; fin_cases i <;> simp [gY]
  let pY := pullbackAlgHom gY hgY hgY0
  have hpY_surj : Function.Surjective pY := fun ψ ↦ by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt ψ
    refine ⟨ofAnalyticAt _ (hf.comp_of_eq
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0) rfl), ?_⟩
    rw [pullbackAlgHom_apply, pullback_ofAnalyticAt]
    exact ofAnalyticAt_congr (.of_forall fun s ↦ by simp [gY])
  have hw_ker : pY (planeCoordGerm 0 - planeCoordGerm 1 ^ 2) = 0 := by
    rw [map_sub, map_pow, planeCoordGerm_def, planeCoordGerm_def, coordGerm_def, coordGerm_def,
      pullbackAlgHom_apply, pullbackAlgHom_apply, pullback_ofAnalyticAt, pullback_ofAnalyticAt,
      sub_eq_zero]
    apply Subtype.ext
    rw [coe_ofAnalyticAt, Subring.coe_pow, coe_ofAnalyticAt]
    exact Germ.coe_eq.2 (.of_forall fun s ↦ by simp [gY])
  have hw_ne : planeCoordGerm 0 - planeCoordGerm 1 ^ 2 ≠ 0 := fun h0 ↦ by
    have hval := congrArg coordBranchX.interMult h0
    have hx : coordBranchX.interMult (planeCoordGerm 0 - planeCoordGerm 1 ^ 2) = 1 := by
      have h1p : coordBranchX.param (planeCoordGerm 1) = 0 :=
        (coordBranchX.mem_branchPrime_iff).mp (by
          rw [← coordBranchX.interMult_eq_top_iff, interMult_coordBranchX_planeCoordGerm.2])
      rw [AnalyticBranch.interMult_def, map_sub, map_pow, h1p, zero_pow (by decide), sub_zero,
        ← AnalyticBranch.interMult_def, interMult_coordBranchX_planeCoordGerm.1]
    rw [hx, coordBranchX.interMult_zero] at hval
    exact ENat.natCast_ne_top 1 hval
  have hpY1 : pY (planeCoordGerm 1) = uniformizer (0 : ℂ) :=
    planeCoordGerm_eq_uniformizer_of_proj hgY hgY0 1 fun s ↦ rfl
  let δY := analyticBranch_of_param_surj_witness pY hpY_surj hw_ker hw_ne hpY1
  have himgY : δY.branchPrime = coordBranchY.branchPrime.comap cuspMapHom.toRingHom := by
    ext h
    rw [δY.mem_branchPrime_iff, Ideal.mem_comap, coordBranchY.mem_branchPrime_iff, cuspMapHom_def,
      coordBranchY_def, coordAxisBranch_param, analyticBranch_of_param_surj_witness_param]
    obtain ⟨fh, hfh, rfl⟩ := exists_ofAnalyticAt h
    let cu : ℂ → ℂ := fun t ↦ t ^ 3
    have hcu_an : AnalyticAt ℂ cu 0 := analyticAt_id.pow 3
    have hcu0 : cu 0 = 0 := by norm_num [cu]
    let σ := pullbackAlgHom cu hcu_an hcu0
    have hrel : σ (pY (ofAnalyticAt fh hfh)) =
        pullbackAlgHom (fun t : ℂ ↦ t • Pi.single 1 (1 : ℂ))
          (analyticAt_id.smul analyticAt_const) (zero_smul ℂ _)
          (pullbackAlgHom cuspMapFun cuspMapFun_analytic cuspMapFun_zero
            (ofAnalyticAt fh hfh)) := by
      simp only [σ, pY, pullbackAlgHom_apply, pullback_ofAnalyticAt]
      refine ofAnalyticAt_congr (.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_def, gY, cu, cuspMapFun]
      exact congrArg fh (by ext i; fin_cases i <;> simp [← pow_mul])
    change pY (ofAnalyticAt fh hfh) = 0 ↔
      pullbackAlgHom (fun t : ℂ ↦ t • Pi.single 1 (1 : ℂ))
        (analyticAt_id.smul analyticAt_const) (zero_smul ℂ _)
        (pullbackAlgHom cuspMapFun cuspMapFun_analytic cuspMapFun_zero
          (ofAnalyticAt fh hfh)) = 0
    constructor
    · intro hp; rw [← hrel, hp, map_zero]
    · intro hcp
      by_contra hp_ne
      obtain ⟨n, u, hfac, -⟩ := exists_eq_uniformizer_pow_mul_unit hp_ne
      have hσ_unif : σ (uniformizer (0 : ℂ)) = uniformizer (0 : ℂ) ^ 3 := by
        rw [uniformizer_def, pullbackAlgHom_apply, pullback_ofAnalyticAt]
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow, coe_ofAnalyticAt, coe_ofAnalyticAt, ← Germ.coe_pow,
          Germ.coe_eq]
        exact .of_forall fun t ↦ by simp [cu]
      have hσ_unit : IsUnit (σ u) := u.isUnit.map σ.toRingHom
      have hσ_eq : σ (pY (ofAnalyticAt fh hfh)) = 0 := hrel.trans hcp
      rw [hfac, map_mul, map_pow, hσ_unif] at hσ_eq
      rcases mul_eq_zero.mp hσ_eq with hpow | hu0
      · exact pow_ne_zero _ (pow_ne_zero _ (uniformizer_ne_zero (0 : ℂ))) hpow
      · exact hσ_unit.ne_zero hu0
  have hgy : coordBranchY.interMult (cuspMapHom (planeCoordGerm 1)) = 3 := by
    have hxy0 : coordBranchY.param (planeCoordGerm 0) = 0 :=
      (coordBranchY.mem_branchPrime_iff).mp (by
        rw [← coordBranchY.interMult_eq_top_iff, interMult_coordBranchY_planeCoordGerm.1])
    rw [cuspMapHom_planeCoordGerm_one, coordBranchY.interMult_def, map_add, map_pow,
      map_pow, hxy0, zero_pow (by decide), zero_add, ← map_pow,
      ← coordBranchY.interMult_def, coordBranchY.interMult_pow,
      interMult_coordBranchY_planeCoordGerm.2]; rfl
  refine cuspBranch_isCritical_aux coordBranchY 1 3 (by decide) hgy δY pY himgY ?_
  intro δ himg h
  obtain ⟨fh, hfh, rfl⟩ := exists_ofAnalyticAt h
  rw [← sub_eq_zero, ← map_sub, ← δ.mem_branchPrime_iff, himg, Ideal.mem_comap,
    coordBranchY.mem_branchPrime_iff, cuspMapHom_def, coordBranchY_def, coordAxisBranch_param]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, pY, pullbackAlgHom_apply,
    pullback_ofAnalyticAt]
  exact sub_eq_zero.mpr (ofAnalyticAt_congr (.of_forall fun t ↦ by
    dsimp only [Function.comp_def, gY, cuspMapFun]
    exact congrArg fh (by ext i; fin_cases i <;> simp [← pow_mul])))

/-- **Non-trivial ramified cusp-monomial discriminant tree**: graded tree with depth-`0`
`.nodalZone` of weight `1/3`, depth-`1` `.dicriticalCriticalPoint` of weight `2`, and
`.inftyLeaf` of weight `⊤` at all depths `n ≥ 2`. -/
def cuspPencilTree : DiscriminantPencilTree where
  level _ := PUnit
  boundaryType | 0, _ => .nodalZone | 1, _ => .dicriticalCriticalPoint | _ + 2, _ => .inftyLeaf
  parent _ u := u
  weight | 0, _ => ((1 / 3 : ℚ) : WithTop ℚ) | 1, _ => ((2 : ℚ) : WithTop ℚ) | _ + 2, _ => ⊤
  weight_eq_top_iff n _ := by rcases n with _ | _ | n <;> simp
  weight_parent_le n _ := by
    rcases n with _ | _ | n
    · dsimp only
      exact_mod_cast (by norm_num : (1 / 3 : ℚ) ≤ 2)
    · exact le_top
    · exact le_rfl
  inftyLeaf_stable n _ h := by rcases n with _ | _ | n <;> simp_all

/-- Maximal branch of `cuspPencilTree` ascending from weight `1/3` through `2` to `.inftyLeaf`. -/
def cuspPencilMaximalBranch : MaximalBranch cuspPencilTree where
  seq _ := ⟨⟩
  parent_seq _ := rfl

/-- The maximal branch `cuspPencilMaximalBranch` has eventual weight `⊤`. -/
theorem isEventualWeight_cuspPencilMaximalBranch : cuspPencilMaximalBranch.IsEventualWeight ⊤ :=
  cuspPencilMaximalBranch.isEventualWeight_top_of_inftyLeaf (m := 2) rfl

/-- **Non-trivial ramified cusp-monomial projection witness**: for `cuspMapHom`
`φ = (x² + y⁶, x⁶ + y³)` on `analyticGerms ℂ (0 : Fin 2 → ℂ)` (whose Jacobian determinant
`6xy²(1 - 6x⁴y³)` has reduced critical locus `{coordBranchX, coordBranchY}`) with nonzero shear
`λ = 1` (`g₁ = (x⁶ + y³) + (x² + y⁶)`):
* `𝒞(φ) = {coordBranchX, coordBranchY}` consists of genuinely critical branches (`k = 2 > 1` and
  `k = 3 > 1`) and decomposes into two disjoint singleton packets `𝒥_{B₀} = {coordBranchX}` (at
  depth `0`, weight `1/3`, matching `I_0(f, γ_x) / I_0(g, γ_x) = 2/6 = 1/3`) and
  `𝒥_{B₁} = {coordBranchY}` (at depth `1`, weight `2`, matching `I_0(f, γ_y) / I_0(g, γ_y) = 6/3`);
* the special-fibre curves align with `g₁` (`u_B = 1`), and `𝒞(φ₁) = 𝒞(φ)`. -/
noncomputable def cuspPencilDecomposition :
    HasPencilDiscriminantDecomposition cuspPencilTree
      (planeCoordGerm 0 ^ 2 + planeCoordGerm 1 ^ 6)
      (planeCoordGerm 0 ^ 6 + planeCoordGerm 1 ^ 3) := by
  classical
  refine {
  BoundaryIdx := Fin 2
  boundaryLevel b := if b.val = 0 then 0 else 1
  boundaryNode _ := ⟨⟩
  boundaryNode_ne_inftyLeaf b := by fin_cases b <;> simp [cuspPencilTree]
  critBranches := {coordBranchX, coordBranchY}
  packet b := if b.val = 0 then {coordBranchX} else {coordBranchY}
  packet_pairwiseDisjoint := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · simpa [Finset.disjoint_singleton] using coordBranchX_ne_coordBranchY
    · simpa [Finset.disjoint_singleton] using coordBranchX_ne_coordBranchY.symm
    · exact (hab rfl).elim
  mem_critBranches_iff γ := by simp [Fin.exists_fin_two]
  packet_polarRatio b γ hγ := by
    have hyx0 : coordBranchX.param (planeCoordGerm 1) = 0 :=
      (coordBranchX.mem_branchPrime_iff).mp (by
        rw [← coordBranchX.interMult_eq_top_iff, interMult_coordBranchX_planeCoordGerm.2])
    have hxy0 : coordBranchY.param (planeCoordGerm 0) = 0 :=
      (coordBranchY.mem_branchPrime_iff).mp (by
        rw [← coordBranchY.interMult_eq_top_iff, interMult_coordBranchY_planeCoordGerm.1])
    fin_cases b
    · simp only [↓reduceIte, Finset.mem_singleton] at hγ; subst hγ
      have hfx : coordBranchX.interMult (planeCoordGerm 0 ^ 2 + planeCoordGerm 1 ^ 6) = 2 := by
        rw [coordBranchX.interMult_def, map_add, map_pow, map_pow, hyx0, zero_pow (by decide),
          add_zero, ← map_pow, ← coordBranchX.interMult_def, coordBranchX.interMult_pow,
          interMult_coordBranchX_planeCoordGerm.1]; rfl
      have hgx : coordBranchX.interMult (planeCoordGerm 0 ^ 6 + planeCoordGerm 1 ^ 3) = 6 := by
        rw [coordBranchX.interMult_def, map_add, map_pow, map_pow, hyx0, zero_pow (by decide),
          add_zero, ← map_pow, ← coordBranchX.interMult_def, coordBranchX.interMult_pow,
          interMult_coordBranchX_planeCoordGerm.1]; rfl
      rw [hfx, hgx]
      change ((2 : ℚ) : WithTop ℚ) = ((1 / 3 : ℚ) : WithTop ℚ) * ((6 : ℚ) : WithTop ℚ)
      exact_mod_cast (by norm_num : (2 : ℚ) = (1 / 3) * 6)
    · simp only [Nat.one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hγ; subst hγ
      have hfy : coordBranchY.interMult (planeCoordGerm 0 ^ 2 + planeCoordGerm 1 ^ 6) = 6 := by
        rw [coordBranchY.interMult_def, map_add, map_pow, map_pow, hxy0, zero_pow (by decide),
          zero_add, ← map_pow, ← coordBranchY.interMult_def, coordBranchY.interMult_pow,
          interMult_coordBranchY_planeCoordGerm.2]; rfl
      have hgy : coordBranchY.interMult (planeCoordGerm 0 ^ 6 + planeCoordGerm 1 ^ 3) = 3 := by
        rw [coordBranchY.interMult_def, map_add, map_pow, map_pow, hxy0, zero_pow (by decide),
          zero_add, ← map_pow, ← coordBranchY.interMult_def, coordBranchY.interMult_pow,
          interMult_coordBranchY_planeCoordGerm.2]; rfl
      rw [hfy, hgy]
      change ((6 : ℚ) : WithTop ℚ) = ((2 : ℚ) : WithTop ℚ) * ((3 : ℚ) : WithTop ℚ)
      exact_mod_cast (by norm_num : (6 : ℚ) = 2 * 3)
  pencilShear := 1
  specialFiberCurve _ :=
    (planeCoordGerm 0 ^ 6 + planeCoordGerm 1 ^ 3) +
      (planeCoordGerm 0 ^ 2 + planeCoordGerm 1 ^ 6)
  specialFiberUnit _ := 1
  specialFiberCurve_eq _ := by simp
  φ := cuspMapHom
  φ_coord_zero := cuspMapHom_planeCoordGerm_zero
  φ_coord_one := cuspMapHom_planeCoordGerm_one
  critBranches_isCritical γ hγ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl
    · exact isCriticalBranch_cuspMapHom_coordBranchX
    · exact isCriticalBranch_cuspMapHom_coordBranchY }

end ConcreteWitnesses

end PaperLib.AlgebraicGeometry
