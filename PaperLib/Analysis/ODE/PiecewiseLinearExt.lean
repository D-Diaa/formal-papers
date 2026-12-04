module

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Piecewise-Continuous Periodic Paths and Linear Matrix Carathéodory Fundamental Matrices

Piecewise-continuous periodic paths on `[0, 1)` and global Carathéodory fundamental matrices of
linear matrix ODEs `X' = A(t) X` with locally integrable coefficients (under `L∞` operator norm):

1. `ODE.IsPiecewiseContinuousOnUnit`, common-refinement algebraic closure, piecewise-constant and
   canonical `1`-periodic two- and three-piece step paths (`ODE.twoPiecePeriodic`,
   `ODE.threePiecePeriodic`), global norm bounds, strong measurability, interval/local
   integrability, integer-period integral scaling, and everywhere right-continuity.
2. `ODE.caratheodoryFundMat`: global continuity, integral equation, uniqueness, Dyson-series bridge,
   time reversal, invertibility and backward inverse integral equation, pointwise/right derivatives,
   integral and piecewise-`C¹` vector trajectory uniqueness, two-time cocycle, periodic monodromy
   power law, time-rescaling, scalar-identity shift, exact matrix-exponential step and two- and
   three-piece monodromy formulas, `L¹`-Grönwall stability, affine parameter continuity, quadratic
   small-`T` Taylor bound, and Metzler entrywise nonnegativity.
3. Concrete `Fin 2` witnesses: discontinuous two-season Metzler path and non-Metzler counterexample.

## Main declarations

* `ODE.IsPiecewiseContinuousOnUnit`, `ODE.isPiecewiseContinuousOnUnit_{def,iff,const}`,
  `Continuous.isPiecewiseContinuousOnUnit`,
  `ODE.IsPiecewiseContinuousOnUnit.{comp_continuous,prodMk,add,neg,sub,const_smul,smul,mul}`,
  `ODE.IsPiecewiseContinuousOnUnit.{of_piecewise_const,of_two_piece_const,of_three_piece_const}`,
  `ODE.twoPiecePeriodic`, `ODE.threePiecePeriodic`,
  `ODE.IsPiecewiseContinuousOnUnit.{exists_norm_le_of_periodic,aestronglyMeasurable_of_periodic}`,
  `ODE.IsPiecewiseContinuousOnUnit.{intervalIntegrable_of_periodic,locallyIntegrable_of_periodic}`,
  `ODE.integral_natCast_of_periodic`,
  `ODE.IsPiecewiseContinuousOnUnit.continuousWithinAt_Ici_of_periodic`.
* `ODE.locallyIntegrable_of_aestronglyMeasurable_locally_bounded`, `ODE.caratheodoryFundMat`,
  `ODE.caratheodoryFundMat_{zero,congr_ae,eq_one_add_integral,eq_dysonSeriesLeft,neg_time}`,
  `ODE.continuous_caratheodoryFundMat`, `ODE.eq_caratheodoryFundMat_of_eq_one_add_integral`,
  `ODE.isUnit_caratheodoryFundMat`, `ODE.inv_caratheodoryFundMat_{mul_self,eq_one_sub_integral}`,
  `ODE.mul_inv_caratheodoryFundMat_self`, `ODE.hasDerivAt_caratheodoryFundMat_of_continuousAt`,
  `ODE.hasDerivWithinAt_caratheodoryFundMat_Ici`, `ODE.caratheodoryFundMat_mulVec_eq_add_integral`,
  `ODE.eq_caratheodoryFundMat_mulVec`, `ODE.eq_caratheodoryFundMat_mulVec_of_piecewise_hasDerivAt`,
  `ODE.caratheodoryFundMat_{add,add_period,natCast_mul_of_periodic,comp_div_mul,comp_div_self}`,
  `ODE.caratheodoryFundMat_{add_smul_one,const,piecewise_const_step,two_piece_const}`,
  `ODE.caratheodoryFundMat_three_piece_const`, `ODE.norm_caratheodoryFundMat_{le,sub_le}`,
  `ODE.continuous_caratheodoryFundMat_add_smul`,
  `ODE.exists_norm_caratheodoryFundMat_smul_sub_le_sq`,
  `ODE.isEntrywiseNonneg_caratheodoryFundMat_of_isMetzler`,
  `ODE.IsPiecewiseContinuousOnUnit.isEntrywiseNonneg_caratheodoryFundMat_of_periodic`.
* `ODE.twoSeasonMetzlerGen₁`, `ODE.twoSeasonMetzlerGen₂`, `ODE.twoSeasonMetzlerPath`,
  `ODE.twoSeasonMetzlerPath_witness`,
  `ODE.exists_not_isMetzler_caratheodoryFundMat_apply_neg_fin_two`.
-/

@[expose] public section

open Filter Function MeasureTheory Set intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology

namespace ODE

/-! ### 1. Piecewise-Continuous Periodic Paths on `[0, 1)` -/
section PiecewiseContinuousOnUnit
section Topological
/-- A path `A : ℝ → E` is **piecewise continuous on `[0, 1)`** if there exists a strictly
increasing partition `0 = τ₀ < ⋯ < τ_{N+1} = 1` with `A` continuous on each `[τ_k, τ_{k+1})` and
admitting a finite left limit at each `τ_{k+1}`. -/
def IsPiecewiseContinuousOnUnit {E : Type*} [TopologicalSpace E] (A : ℝ → E) : Prop :=
  ∃ (N : ℕ) (τ : Fin (N + 2) → ℝ),
    StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last (N + 1)) = 1 ∧
    (∀ k : Fin (N + 1), ContinuousOn A (Set.Ico (τ k.castSucc) (τ k.succ))) ∧
    (∀ k : Fin (N + 1), ∃ L : E, Filter.Tendsto A (𝓝[<] (τ k.succ)) (𝓝 L))
theorem isPiecewiseContinuousOnUnit_def {E : Type*} [TopologicalSpace E] (A : ℝ → E) :
    IsPiecewiseContinuousOnUnit A =
      (∃ (N : ℕ) (τ : Fin (N + 2) → ℝ), StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last (N + 1)) = 1 ∧
        (∀ k : Fin (N + 1), ContinuousOn A (Set.Ico (τ k.castSucc) (τ k.succ))) ∧
        (∀ k : Fin (N + 1), ∃ L : E, Filter.Tendsto A (𝓝[<] (τ k.succ)) (𝓝 L))) := rfl
@[grind =]
theorem isPiecewiseContinuousOnUnit_iff {E : Type*} [TopologicalSpace E] {A : ℝ → E} :
    IsPiecewiseContinuousOnUnit A ↔
      ∃ (N : ℕ) (τ : Fin (N + 2) → ℝ), StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last (N + 1)) = 1 ∧
        (∀ k : Fin (N + 1), ContinuousOn A (Set.Ico (τ k.castSucc) (τ k.succ))) ∧
        (∀ k : Fin (N + 1), ∃ L : E, Filter.Tendsto A (𝓝[<] (τ k.succ)) (𝓝 L)) := Iff.rfl
end Topological
end PiecewiseContinuousOnUnit
end ODE

/-- Every globally continuous path `A : ℝ → E` is piecewise continuous on `[0, 1)`. -/
theorem Continuous.isPiecewiseContinuousOnUnit {E : Type*} [TopologicalSpace E]
    {A : ℝ → E} (hA : Continuous A) : ODE.IsPiecewiseContinuousOnUnit A :=
  let g : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hg : StrictMono g := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
  ⟨0, g, hg, rfl, rfl, fun _ ↦ hA.continuousOn,
    fun k ↦ ⟨A (g k.succ), (hA.tendsto (g k.succ)).mono_left nhdsWithin_le_nhds⟩⟩

namespace ODE
section PiecewiseContinuousOnUnit
section Topological
@[simp] theorem isPiecewiseContinuousOnUnit_const {E : Type*} [TopologicalSpace E] (c : E) :
    IsPiecewiseContinuousOnUnit (fun _ : ℝ ↦ c) := continuous_const.isPiecewiseContinuousOnUnit
theorem IsPiecewiseContinuousOnUnit.comp_continuous {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] {A : ℝ → E} {g : E → F}
    (hA : IsPiecewiseContinuousOnUnit A) (hg : Continuous g) :
    IsPiecewiseContinuousOnUnit (g ∘ A) := by
  rcases hA with ⟨N, τ, hmono, h0, h1, hcont, hlim⟩
  exact ⟨N, τ, hmono, h0, h1, fun k ↦ hg.comp_continuousOn (hcont k), fun k ↦
    let ⟨L, hL⟩ := hlim k; ⟨g L, (hg.tendsto L).comp hL⟩⟩
private lemma exists_subinterval_of_disjoint_Ioo {N : ℕ} {τ : Fin (N + 2) → ℝ}
    (hmono : StrictMono τ) {a b : ℝ} (ha : τ 0 ≤ a)
    (hb : b ≤ τ (Fin.last (N + 1))) (hdisj : ∀ i : Fin (N + 2), τ i ∉ Set.Ioo a b) :
    ∃ k : Fin (N + 1), τ k.castSucc ≤ a ∧ b ≤ τ k.succ := by
  induction N with
  | zero => exact ⟨0, ha, hb⟩
  | succ M ih =>
    let p := τ (Fin.castSucc (Fin.last (M + 1)))
    rcases le_or_gt p a with hpa | hap
    · exact ⟨Fin.last (M + 1), hpa, hb⟩
    · have hbp : b ≤ p := not_lt.mp fun hbp ↦ hdisj (Fin.castSucc (Fin.last (M + 1))) ⟨hap, hbp⟩
      obtain ⟨j, hj1, hj2⟩ := ih (τ := τ ∘ Fin.castSucc)
        (hmono.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h) ha hbp
        (fun i ↦ hdisj i.castSucc)
      exact ⟨j.castSucc, hj1, by simpa only [Function.comp_apply, Fin.succ_castSucc] using hj2⟩
private lemma continuousOn_and_tendsto_of_disjoint_Ioo {E : Type*} [TopologicalSpace E]
    {A : ℝ → E} {N : ℕ} {τ : Fin (N + 2) → ℝ} (hmono : StrictMono τ)
    (hcont : ∀ k : Fin (N + 1), ContinuousOn A (Set.Ico (τ k.castSucc) (τ k.succ)))
    (hlim : ∀ k : Fin (N + 1), ∃ L : E, Filter.Tendsto A (𝓝[<] (τ k.succ)) (𝓝 L))
    {a b : ℝ} (ha : τ 0 ≤ a) (hab : a < b) (hb : b ≤ τ (Fin.last (N + 1)))
    (hdisj : ∀ i : Fin (N + 2), τ i ∉ Set.Ioo a b) :
    ContinuousOn A (Set.Ico a b) ∧ ∃ L : E, Filter.Tendsto A (𝓝[<] b) (𝓝 L) := by
  obtain ⟨k, hka, hbk⟩ := exists_subinterval_of_disjoint_Ioo hmono ha hb hdisj
  refine ⟨(hcont k).mono (Set.Ico_subset_Ico hka hbk), ?_⟩
  rcases hbk.eq_or_lt with rfl | hlt
  · exact hlim k
  · exact ⟨A b, ((hcont k).continuousAt
      (Ico_mem_nhds (hka.trans_lt hab) hlt)).tendsto.mono_left nhdsWithin_le_nhds⟩
/-- Pointwise product of two piecewise-continuous paths on `[0, 1)`, via common refinement. -/
theorem IsPiecewiseContinuousOnUnit.prodMk {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] {A : ℝ → E₁} {B : ℝ → E₂}
    (hA : IsPiecewiseContinuousOnUnit A) (hB : IsPiecewiseContinuousOnUnit B) :
    IsPiecewiseContinuousOnUnit (fun t ↦ (A t, B t)) := by
  classical
  rcases hA with ⟨N₁, τ₁, hmono₁, h0₁, h1₁, hcont₁, hlim₁⟩
  rcases hB with ⟨N₂, τ₂, hmono₂, h0₂, h1₂, hcont₂, hlim₂⟩
  let S : Finset ℝ := Finset.univ.image τ₁ ∪ Finset.univ.image τ₂
  have hmem₁ (i) : τ₁ i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hmem₂ (j) : τ₂ j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have h0S : (0 : ℝ) ∈ S := h0₁ ▸ hmem₁ 0
  have h1S : (1 : ℝ) ∈ S := h1₁ ▸ hmem₁ (Fin.last (N₁ + 1))
  have hbounds : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨i, _, rfl⟩
      exact ⟨h0₁ ▸ hmono₁.monotone (Fin.zero_le i), h1₁ ▸ hmono₁.monotone (Fin.le_last i)⟩
    · rcases Finset.mem_image.mp hx₂ with ⟨j, _, rfl⟩
      exact ⟨h0₂ ▸ hmono₂.monotone (Fin.zero_le j), h1₂ ▸ hmono₂.monotone (Fin.le_last j)⟩
  have hcard2 : 2 ≤ S.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ S := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact h0S
      · exact (Finset.mem_singleton.mp hx1) ▸ h1S
    simpa [Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)] using Finset.card_le_card hsub
  let N : ℕ := S.card - 2
  let e : Fin (N + 2) ≃o S := S.orderIsoOfFin (by omega)
  let τ : Fin (N + 2) → ℝ := fun k ↦ (e k : ℝ)
  have hmono : StrictMono τ := fun _ _ hij ↦ Subtype.coe_lt_coe.mpr (e.strictMono hij)
  have hτ0 : τ 0 = 0 := by
    have hle : e 0 ≤ ⟨0, h0S⟩ := by
      simpa only [OrderIso.apply_symm_apply] using e.monotone (Fin.zero_le (e.symm ⟨0, h0S⟩))
    exact le_antisymm hle (hbounds (τ 0) (e 0).2).1
  have hτ1 : τ (Fin.last (N + 1)) = 1 := by
    have hle : (⟨1, h1S⟩ : S) ≤ e (Fin.last (N + 1)) := by
      simpa only [OrderIso.apply_symm_apply] using e.monotone (Fin.le_last (e.symm ⟨1, h1S⟩))
    exact le_antisymm (hbounds _ (e _).2).2 hle
  have hnoS (k : Fin (N + 1)) (x : ℝ) (hxS : x ∈ S) :
      x ∉ Set.Ioo (τ k.castSucc) (τ k.succ) := fun hxIoo ↦ by
    let idx : Fin (N + 2) := e.symm ⟨x, hxS⟩
    have hτidx : τ idx = x := by simp [τ, idx]
    rw [← hτidx] at hxIoo
    have h1 : (k : ℕ) < (idx : ℕ) := hmono.lt_iff_lt.mp hxIoo.1
    have h2 : (idx : ℕ) < (k : ℕ) + 1 := hmono.lt_iff_lt.mp hxIoo.2
    omega
  have hAk (k : Fin (N + 1)) := continuousOn_and_tendsto_of_disjoint_Ioo hmono₁ hcont₁ hlim₁
    (by rw [h0₁, ← hτ0]; exact hmono.monotone (Fin.zero_le _)) (hmono k.castSucc_lt_succ)
    (by rw [h1₁, ← hτ1]; exact hmono.monotone (Fin.le_last _)) (fun i ↦ hnoS k (τ₁ i) (hmem₁ i))
  have hBk (k : Fin (N + 1)) := continuousOn_and_tendsto_of_disjoint_Ioo hmono₂ hcont₂ hlim₂
    (by rw [h0₂, ← hτ0]; exact hmono.monotone (Fin.zero_le _)) (hmono k.castSucc_lt_succ)
    (by rw [h1₂, ← hτ1]; exact hmono.monotone (Fin.le_last _)) (fun j ↦ hnoS k (τ₂ j) (hmem₂ j))
  refine ⟨N, τ, hmono, hτ0, hτ1, fun k ↦ (hAk k).1.prodMk (hBk k).1, fun k ↦ ?_⟩
  rcases (hAk k).2 with ⟨L₁, hL₁⟩; rcases (hBk k).2 with ⟨L₂, hL₂⟩
  exact ⟨(L₁, L₂), hL₁.prodMk_nhds hL₂⟩
theorem IsPiecewiseContinuousOnUnit.add {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {A B : ℝ → E} (hA : IsPiecewiseContinuousOnUnit A) (hB : IsPiecewiseContinuousOnUnit B) :
    IsPiecewiseContinuousOnUnit (fun t ↦ A t + B t) := (hA.prodMk hB).comp_continuous continuous_add
theorem IsPiecewiseContinuousOnUnit.neg {E : Type*} [TopologicalSpace E] [Neg E] [ContinuousNeg E]
    {A : ℝ → E} (hA : IsPiecewiseContinuousOnUnit A) :
    IsPiecewiseContinuousOnUnit (fun t ↦ -A t) := hA.comp_continuous continuous_neg
theorem IsPiecewiseContinuousOnUnit.sub {E : Type*} [TopologicalSpace E] [Sub E] [ContinuousSub E]
    {A B : ℝ → E} (hA : IsPiecewiseContinuousOnUnit A) (hB : IsPiecewiseContinuousOnUnit B) :
    IsPiecewiseContinuousOnUnit (fun t ↦ A t - B t) := (hA.prodMk hB).comp_continuous continuous_sub
theorem IsPiecewiseContinuousOnUnit.const_smul {𝕜 E : Type*} [TopologicalSpace E] [SMul 𝕜 E]
    [ContinuousConstSMul 𝕜 E] {A : ℝ → E} (hA : IsPiecewiseContinuousOnUnit A) (c : 𝕜) :
    IsPiecewiseContinuousOnUnit (fun t ↦ c • A t) := hA.comp_continuous (continuous_const_smul c)
theorem IsPiecewiseContinuousOnUnit.smul {𝕜 E : Type*} [TopologicalSpace 𝕜] [TopologicalSpace E]
    [SMul 𝕜 E] [ContinuousSMul 𝕜 E] {c : ℝ → 𝕜} {A : ℝ → E}
    (hc : IsPiecewiseContinuousOnUnit c) (hA : IsPiecewiseContinuousOnUnit A) :
    IsPiecewiseContinuousOnUnit (fun t ↦ c t • A t) :=
  (hc.prodMk hA).comp_continuous continuous_smul
theorem IsPiecewiseContinuousOnUnit.mul {R : Type*} [TopologicalSpace R] [Mul R] [ContinuousMul R]
    {A B : ℝ → R} (hA : IsPiecewiseContinuousOnUnit A) (hB : IsPiecewiseContinuousOnUnit B) :
    IsPiecewiseContinuousOnUnit (fun t ↦ A t * B t) := (hA.prodMk hB).comp_continuous continuous_mul
/-- Piecewise-constant constructor on a strictly increasing partition of `[0, 1]`. -/
theorem IsPiecewiseContinuousOnUnit.of_piecewise_const {E : Type*} [TopologicalSpace E]
    {A : ℝ → E} {N : ℕ} {τ : Fin (N + 2) → ℝ} (v : Fin (N + 1) → E)
    (hmono : StrictMono τ) (h0 : τ 0 = 0) (h1 : τ (Fin.last (N + 1)) = 1)
    (hval : ∀ k : Fin (N + 1), ∀ t ∈ Set.Ico (τ k.castSucc) (τ k.succ), A t = v k) :
    IsPiecewiseContinuousOnUnit A := by
  refine ⟨N, τ, hmono, h0, h1, fun k ↦ continuousOn_const.congr (fun t ht ↦ hval k t ht),
    fun k ↦ ⟨v k, tendsto_const_nhds.congr' ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsLT (hmono k.castSucc_lt_succ)] with t ht
  exact (hval k t ⟨ht.1.le, ht.2⟩).symm
theorem IsPiecewiseContinuousOnUnit.of_two_piece_const {E : Type*} [TopologicalSpace E]
    {A : ℝ → E} {A₁ A₂ : E} (h₁ : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), A t = A₁)
    (h₂ : ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, A t = A₂) : IsPiecewiseContinuousOnUnit A := by
  let τ : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 / 2 else 1
  refine IsPiecewiseContinuousOnUnit.of_piecewise_const (N := 1) (τ := τ)
    (fun k ↦ if k = 0 then A₁ else A₂)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [τ] at hij ⊢; norm_num)
    rfl rfl fun k t ht ↦ by fin_cases k; exacts [h₁ t ht, h₂ t ht]
theorem IsPiecewiseContinuousOnUnit.of_three_piece_const {E : Type*} [TopologicalSpace E]
    {A : ℝ → E} {A₁ A₂ A₃ : E} (h₁ : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 3), A t = A₁)
    (h₂ : ∀ t ∈ Set.Ico (1 / 3 : ℝ) (2 / 3), A t = A₂)
    (h₃ : ∀ t ∈ Set.Ico (2 / 3 : ℝ) 1, A t = A₃) : IsPiecewiseContinuousOnUnit A := by
  let τ : Fin 4 → ℝ := fun i ↦
    if i = 0 then 0 else if i = 1 then 1 / 3 else if i = 2 then 2 / 3 else 1
  refine IsPiecewiseContinuousOnUnit.of_piecewise_const (N := 2) (τ := τ)
    (fun k ↦ if k = 0 then A₁ else if k = 1 then A₂ else A₃)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [τ] at hij ⊢; all_goals norm_num)
    rfl rfl fun k t ht ↦ by fin_cases k; exacts [h₁ t ht, h₂ t ht, h₃ t ht]
/-- Canonical `1`-periodic two-piece constant path on `[0, 1/2) + ℤ` and `[1/2, 1) + ℤ`. -/
noncomputable def twoPiecePeriodic {E : Type*} (A₁ A₂ : E) (t : ℝ) : E :=
  if Int.fract t < 1 / 2 then A₁ else A₂
theorem twoPiecePeriodic_def {E : Type*} (A₁ A₂ : E) (t : ℝ) :
    twoPiecePeriodic A₁ A₂ t = (if Int.fract t < 1 / 2 then A₁ else A₂) := rfl
@[simp] theorem twoPiecePeriodic_zero {E : Type*} (A₁ A₂ : E) :
    twoPiecePeriodic A₁ A₂ 0 = A₁ := by simp [twoPiecePeriodic]
theorem periodic_twoPiecePeriodic {E : Type*} (A₁ A₂ : E) :
    Function.Periodic (twoPiecePeriodic A₁ A₂) 1 :=
  fun t ↦ by simp [twoPiecePeriodic, Int.fract_add_one]
theorem twoPiecePeriodic_of_mem_Ico_first {E : Type*} (A₁ A₂ : E) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (1 / 2)) : twoPiecePeriodic A₁ A₂ t = A₁ := by
  rw [twoPiecePeriodic, Int.fract_eq_iff.mpr ⟨ht.1, by linarith [ht.2], ⟨0, by ring⟩⟩,
    ite_eq_left ht.2]
theorem twoPiecePeriodic_of_mem_Ico_second {E : Type*} (A₁ A₂ : E) {t : ℝ}
    (ht : t ∈ Set.Ico (1 / 2 : ℝ) 1) : twoPiecePeriodic A₁ A₂ t = A₂ := by
  rw [twoPiecePeriodic, Int.fract_eq_iff.mpr ⟨by linarith [ht.1], ht.2, ⟨0, by ring⟩⟩,
    ite_eq_right (not_lt.mpr ht.1)]
theorem isPiecewiseContinuousOnUnit_twoPiecePeriodic {E : Type*} [TopologicalSpace E]
    (A₁ A₂ : E) : IsPiecewiseContinuousOnUnit (twoPiecePeriodic A₁ A₂) :=
  IsPiecewiseContinuousOnUnit.of_two_piece_const
    (fun _ ht ↦ twoPiecePeriodic_of_mem_Ico_first A₁ A₂ ht)
    (fun _ ht ↦ twoPiecePeriodic_of_mem_Ico_second A₁ A₂ ht)
/-- Canonical `1`-periodic three-piece constant path on `[0, 1/3)`, `[1/3, 2/3)`, `[2/3, 1)`. -/
noncomputable def threePiecePeriodic {E : Type*} (A₁ A₂ A₃ : E) (t : ℝ) : E :=
  if Int.fract t < 1 / 3 then A₁ else if Int.fract t < 2 / 3 then A₂ else A₃
theorem threePiecePeriodic_def {E : Type*} (A₁ A₂ A₃ : E) (t : ℝ) :
    threePiecePeriodic A₁ A₂ A₃ t =
      (if Int.fract t < 1 / 3 then A₁ else if Int.fract t < 2 / 3 then A₂ else A₃) := rfl
@[simp] theorem threePiecePeriodic_zero {E : Type*} (A₁ A₂ A₃ : E) :
    threePiecePeriodic A₁ A₂ A₃ 0 = A₁ := by norm_num [threePiecePeriodic]
theorem periodic_threePiecePeriodic {E : Type*} (A₁ A₂ A₃ : E) :
    Function.Periodic (threePiecePeriodic A₁ A₂ A₃) 1 :=
  fun t ↦ by simp [threePiecePeriodic, Int.fract_add_one]
theorem threePiecePeriodic_of_mem_Ico_first {E : Type*} (A₁ A₂ A₃ : E) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (1 / 3)) : threePiecePeriodic A₁ A₂ A₃ t = A₁ := by
  rw [threePiecePeriodic, Int.fract_eq_iff.mpr ⟨ht.1, by linarith [ht.2], ⟨0, by ring⟩⟩,
    ite_eq_left ht.2]
theorem threePiecePeriodic_of_mem_Ico_second {E : Type*} (A₁ A₂ A₃ : E) {t : ℝ}
    (ht : t ∈ Set.Ico (1 / 3 : ℝ) (2 / 3)) : threePiecePeriodic A₁ A₂ A₃ t = A₂ := by
  have hfr : Int.fract t = t :=
    Int.fract_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2], ⟨0, by ring⟩⟩
  rw [threePiecePeriodic, hfr, ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]
theorem threePiecePeriodic_of_mem_Ico_third {E : Type*} (A₁ A₂ A₃ : E) {t : ℝ}
    (ht : t ∈ Set.Ico (2 / 3 : ℝ) 1) : threePiecePeriodic A₁ A₂ A₃ t = A₃ := by
  rw [threePiecePeriodic, Int.fract_eq_iff.mpr ⟨by linarith [ht.1], ht.2, ⟨0, by ring⟩⟩,
    ite_eq_right (by linarith [ht.1]), ite_eq_right (not_lt.mpr ht.1)]
theorem isPiecewiseContinuousOnUnit_threePiecePeriodic {E : Type*} [TopologicalSpace E]
    (A₁ A₂ A₃ : E) : IsPiecewiseContinuousOnUnit (threePiecePeriodic A₁ A₂ A₃) :=
  IsPiecewiseContinuousOnUnit.of_three_piece_const
    (fun _ ht ↦ threePiecePeriodic_of_mem_Ico_first A₁ A₂ A₃ ht)
    (fun _ ht ↦ threePiecePeriodic_of_mem_Ico_second A₁ A₂ A₃ ht)
    (fun _ ht ↦ threePiecePeriodic_of_mem_Ico_third A₁ A₂ A₃ ht)
private lemma mem_iUnion_Ico_of_strictMono {N : ℕ} {τ : Fin (N + 2) → ℝ} (hmono : StrictMono τ)
    {t : ℝ} (ht : t ∈ Set.Ico (τ 0) (τ (Fin.last (N + 1)))) :
    ∃ k : Fin (N + 1), t ∈ Set.Ico (τ k.castSucc) (τ k.succ) := by
  induction N with
  | zero => exact ⟨0, ht⟩
  | succ M ih =>
    rcases lt_or_ge t (τ (Fin.castSucc (Fin.last (M + 1)))) with hlt | hge
    · obtain ⟨j, hj⟩ := ih (τ := τ ∘ Fin.castSucc)
        (hmono.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h) ⟨ht.1, hlt⟩
      exact ⟨j.castSucc, hj.1, by simpa only [Function.comp_apply, Fin.succ_castSucc] using hj.2⟩
    · exact ⟨Fin.last (M + 1), hge, ht.2⟩
private lemma periodic_one_apply_fract {E : Type*} {A : ℝ → E} (hper : Function.Periodic A 1)
    (t : ℝ) : A (Int.fract t) = A t := by
  simpa only [mul_one, Int.fract_add_floor] using (hper.int_mul ⌊t⌋ (Int.fract t)).symm
/-- **Everywhere right-continuity of `1`-periodic piecewise-continuous paths.** -/
theorem IsPiecewiseContinuousOnUnit.continuousWithinAt_Ici_of_periodic {E : Type*}
    [TopologicalSpace E] {A : ℝ → E} (hA : IsPiecewiseContinuousOnUnit A)
    (hper : Function.Periodic A 1) (t : ℝ) : ContinuousWithinAt A (Set.Ici t) t := by
  rcases hA with ⟨N, τ, hmono, h0, h1, hcont, _⟩
  let s : ℝ := Int.fract t
  obtain ⟨k, hk⟩ := mem_iUnion_Ico_of_strictMono hmono
    (by rw [h0, h1]; exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ : s ∈ _)
  have hcont_s : ContinuousWithinAt A (Set.Ici s) s :=
    ((hcont k).continuousWithinAt hk).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hk.2)] with u hu₁ hu₂
      exact ⟨hk.1.trans hu₁, hu₂⟩)
  have hcomp : ContinuousWithinAt (fun u ↦ A (u - (⌊t⌋ : ℝ))) (Set.Ici t) t :=
    hcont_s.comp (f := fun u : ℝ ↦ u - (⌊t⌋ : ℝ))
      (continuous_id.sub continuous_const).continuousWithinAt
      (fun _ hu ↦ sub_le_sub_right hu (⌊t⌋ : ℝ))
  have heq : (fun u ↦ A (u - (⌊t⌋ : ℝ))) = A :=
    funext fun u ↦ by simpa only [mul_one] using hper.sub_int_mul_eq ⌊t⌋ (x := u)
  rwa [heq] at hcomp
end Topological
section Normed
/-- **Global boundedness of `1`-periodic piecewise-continuous paths.** -/
theorem IsPiecewiseContinuousOnUnit.exists_norm_le_of_periodic {E : Type*} [NormedAddCommGroup E]
    {A : ℝ → E} (hA : IsPiecewiseContinuousOnUnit A) (hper : Function.Periodic A 1) :
    ∃ M : ℝ, ∀ t : ℝ, ‖A t‖ ≤ M := by
  rcases hA with ⟨N, τ, hmono, h0, h1, hcont, hlim⟩
  have hsub : ∀ k : Fin (N + 1), ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ s ∈ Set.Ico (τ k.castSucc) (τ k.succ), ‖A s‖ ≤ M_k := fun k ↦ by
    rcases hlim k with ⟨L, hL⟩
    obtain ⟨c, hc_lt, hc_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hL (Metric.ball_mem_nhds L zero_lt_one))
    have hct : c < τ k.succ := hc_lt
    have htail : ∀ s ∈ Set.Ioo c (τ k.succ), ‖A s‖ ≤ ‖L‖ + 1 := fun s hs ↦ by
      have hd : dist (A s) L < 1 := hc_sub hs
      rw [dist_eq_norm] at hd; linarith [norm_sub_norm_le (A s) L]
    rcases lt_or_ge c (τ k.castSucc) with hca | hac
    · exact ⟨‖L‖ + 1, by positivity, fun s hs ↦ htail s ⟨hca.trans_le hs.1, hs.2⟩⟩
    · let m : ℝ := (c + τ k.succ) / 2
      have hcm : c < m := by dsimp [m]; linarith [hct]
      have hmb : m < τ k.succ := by dsimp [m]; linarith [hct]
      obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hcont k).mono (fun s hs ↦ ⟨hs.1, hs.2.trans_lt hmb⟩))
      refine ⟨max (max M₁ 0) (‖L‖ + 1), le_trans (le_max_right M₁ 0) (le_max_left _ _),
        fun s hs ↦ ?_⟩
      rcases le_or_gt s m with hsm | hms
      · exact (hM₁ s ⟨hs.1, hsm⟩).trans ((le_max_left M₁ 0).trans (le_max_left _ _))
      · exact (htail s ⟨hcm.trans hms, hs.2⟩).trans (le_max_right _ _)
  choose M_k hM_nonneg hM_bound using hsub
  refine ⟨∑ k : Fin (N + 1), M_k k, fun t ↦ ?_⟩
  rw [← periodic_one_apply_fract hper t]
  obtain ⟨k, hk⟩ := mem_iUnion_Ico_of_strictMono hmono
    (by rw [h0, h1]; exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩)
  exact (hM_bound k (Int.fract t) hk).trans
    (Finset.single_le_sum (fun j _ ↦ hM_nonneg j) (Finset.mem_univ k))
/-- **Strong measurability of `1`-periodic piecewise-continuous paths.** -/
theorem IsPiecewiseContinuousOnUnit.aestronglyMeasurable_of_periodic {E : Type*}
    [NormedAddCommGroup E] {A : ℝ → E} (hA : IsPiecewiseContinuousOnUnit A)
    (hper : Function.Periodic A 1) : AEStronglyMeasurable A volume := by
  rcases hA with ⟨N, τ, hmono, h0, h1, hcont, _⟩
  have hcov01 : Set.Ico (0 : ℝ) 1 = ⋃ k : Fin (N + 1), Set.Ico (τ k.castSucc) (τ k.succ) := by
    ext s; simp only [Set.mem_iUnion]
    exact ⟨fun hs ↦ mem_iUnion_Ico_of_strictMono hmono (by rwa [h0, h1]), fun ⟨k, hk⟩ ↦
      ⟨(h0 ▸ hmono.monotone (Fin.zero_le k.castSucc)).trans hk.1,
        hk.2.trans_le (h1 ▸ hmono.monotone (Fin.le_last k.succ))⟩⟩
  have hmeas01 : AEStronglyMeasurable A (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [hcov01, aestronglyMeasurable_iUnion_iff]
    exact fun k ↦ (hcont k).aestronglyMeasurable measurableSet_Ico
  have hcov_univ : (Set.univ : Set ℝ) = ⋃ m : ℤ, Set.Ico (m : ℝ) ((m : ℝ) + 1) := by
    ext t; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ico, true_iff]
    exact ⟨⌊t⌋, Int.floor_le t, Int.lt_floor_add_one t⟩
  rw [← Measure.restrict_univ (μ := volume), hcov_univ, aestronglyMeasurable_iUnion_iff]; intro m
  have hpre : (fun t : ℝ ↦ t - (m : ℝ)) ⁻¹' Set.Ico (0 : ℝ) 1 =
      Set.Ico (m : ℝ) ((m : ℝ) + 1) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - (m : ℝ))
      (volume.restrict (Set.Ico (m : ℝ) ((m : ℝ) + 1))) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    have h := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
      (m : ℝ)).restrict_preimage (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
    rwa [hpre] at h
  have hcomp := hmeas01.comp_measurePreserving hmp
  have heq : (A ∘ fun t : ℝ ↦ t - (m : ℝ)) = A :=
    funext fun t ↦ by simpa only [Function.comp_apply, mul_one] using hper.sub_int_mul_eq m (x := t)
  rwa [heq] at hcomp
/-- **Interval integrability of `1`-periodic piecewise-continuous paths** over every `[a, b]`. -/
theorem IsPiecewiseContinuousOnUnit.intervalIntegrable_of_periodic {E : Type*}
    [NormedAddCommGroup E] {A : ℝ → E} (hA : IsPiecewiseContinuousOnUnit A)
    (hper : Function.Periodic A 1) (a b : ℝ) : IntervalIntegrable A volume a b := by
  obtain ⟨M, hM⟩ := hA.exists_norm_le_of_periodic hper
  exact intervalIntegrable_iff.mpr
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
      (hA.aestronglyMeasurable_of_periodic hper).restrict (Eventually.of_forall hM))
theorem IsPiecewiseContinuousOnUnit.locallyIntegrable_of_periodic {E : Type*}
    [NormedAddCommGroup E] {A : ℝ → E} (hA : IsPiecewiseContinuousOnUnit A)
    (hper : Function.Periodic A 1) : LocallyIntegrable A volume := by
  obtain ⟨M, hM⟩ := hA.exists_norm_le_of_periodic hper
  exact fun t ↦ ⟨Set.Icc (t - 1) (t + 1), Icc_mem_nhds (by linarith) (by linarith),
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M)).mono'
      (hA.aestronglyMeasurable_of_periodic hper).restrict (Eventually.of_forall hM)⟩
theorem integral_natCast_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E} (hA : IsPiecewiseContinuousOnUnit A) (hper : Function.Periodic A 1) (N : ℕ) :
    (∫ t in (0 : ℝ)..(N : ℝ), A t) = (N : ℝ) • ∫ t in (0 : ℝ)..1, A t := by
  have hz := hper.intervalIntegral_add_zsmul_eq (N : ℤ) 0 (hA.intervalIntegrable_of_periodic hper)
  rwa [zero_add, zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one,
    ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at hz
end Normed
end PiecewiseContinuousOnUnit

/-! ### 2. Carathéodory Linear Matrix ODE Fundamental Matrix -/
section CaratheodoryFundMat
/-- Any almost-everywhere strongly measurable map `A : ℝ → E` that is essentially bounded on every
bounded open interval is `LocallyIntegrable` on `ℝ`. -/
theorem locallyIntegrable_of_aestronglyMeasurable_locally_bounded {E : Type*}
    [NormedAddCommGroup E] {A : ℝ → E} (hmeas : AEStronglyMeasurable A volume)
    (hbdd : ∀ a b : ℝ, ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioo a b), ‖A t‖ ≤ K) :
    LocallyIntegrable A volume := fun t ↦ by
  obtain ⟨K, hK⟩ := hbdd (t - 1) (t + 1)
  exact ⟨Set.Ioo (t - 1) (t + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := K)).mono' hmeas.restrict hK⟩
attribute [local instance] Matrix.linftyOpTopologicalSpace
section Core
/-- The **Carathéodory fundamental matrix** `caratheodoryFundMat A t` of `X' = A(t) X` with
`X(0) = 1`, defined at
each `t : ℝ` as the value at `t` of the unique continuous Carathéodory solution of
`X τ = 1 + ∫ s in (0 : ℝ)..τ, A s * X s` on `Set.uIcc 0 t` (or `1` if none exists). -/
noncomputable def caratheodoryFundMat {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ := by
  classical
  exact if h : ∃ X : ℝ → Matrix n n ℝ, ContinuousOn X (Set.uIcc 0 t) ∧
      ∀ τ ∈ Set.uIcc 0 t, X τ = 1 + ∫ s in (0 : ℝ)..τ, A s * X s then
    h.choose t else 1
private abbrev IsCaratheodoryFundMatSolOn {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℝ) (t : ℝ) (X : ℝ → Matrix n n ℝ) : Prop :=
  ContinuousOn X (Set.uIcc 0 t) ∧ ∀ τ ∈ Set.uIcc 0 t, X τ = 1 + ∫ s in (0 : ℝ)..τ, A s * X s
@[simp, grind =]
theorem caratheodoryFundMat_zero {n : Type*} [Fintype n] [DecidableEq n] (A : ℝ → Matrix n n ℝ) :
    caratheodoryFundMat A 0 = 1 := by
  classical
  have hex : ∃ X : ℝ → Matrix n n ℝ, ContinuousOn X (Set.uIcc 0 0) ∧
      ∀ τ ∈ Set.uIcc 0 0, X τ = 1 + ∫ s in (0 : ℝ)..τ, A s * X s :=
    ⟨fun _ ↦ 1, continuousOn_const, fun τ hτ ↦ by
      rw [Set.uIcc_self, Set.mem_singleton_iff] at hτ; subst hτ; simp⟩
  rw [caratheodoryFundMat, dite_eq_left hex]
  exact (hex.choose_spec.2 0 (by simp)).trans (by simp)
/-- `ODE.caratheodoryFundMat A t` depends only on the a.e. restriction of `A` to `Set.uIoc 0 t`. -/
theorem caratheodoryFundMat_congr_ae {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ : ℝ → Matrix n n ℝ} {t : ℝ}
    (h : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 t), A₁ s = A₂ s) :
    caratheodoryFundMat A₁ t = caratheodoryFundMat A₂ t := by
  classical
  have hpred : (fun X : ℝ → Matrix n n ℝ ↦ ContinuousOn X (Set.uIcc 0 t) ∧
      ∀ τ ∈ Set.uIcc 0 t, X τ = 1 + ∫ s in (0 : ℝ)..τ, A₁ s * X s) =
      (fun X : ℝ → Matrix n n ℝ ↦ ContinuousOn X (Set.uIcc 0 t) ∧
      ∀ τ ∈ Set.uIcc 0 t, X τ = 1 + ∫ s in (0 : ℝ)..τ, A₂ s * X s) := by
    ext X; refine and_congr_right fun _ ↦ forall₂_congr fun τ hτ ↦ ?_
    have hsub : Set.uIoc 0 τ ⊆ Set.uIoc 0 t := fun s hs ↦ by
      have hs_icc := uIcc_subset_uIcc left_mem_uIcc hτ (uIoc_subset_uIcc hs)
      rcases le_or_gt 0 t with ht | ht
      · rw [Set.uIoc_of_le (Set.uIcc_of_le ht ▸ hτ).1] at hs; rw [Set.uIoc_of_le ht]
        exact ⟨hs.1, (Set.uIcc_of_le ht ▸ hs_icc).2⟩
      · have hτ_icc : τ ∈ Set.Icc t 0 := Set.uIcc_of_ge ht.le ▸ hτ
        rw [Set.uIoc_of_ge hτ_icc.2] at hs; rw [Set.uIoc_of_ge ht.le]
        exact ⟨hτ_icc.1.trans_lt hs.1, hs.2⟩
    rw [intervalIntegral.integral_congr_ae_restrict
      ((ae_restrict_of_ae_restrict_of_subset hsub h).mono fun s hs ↦ by rw [hs])]
  exact congrArg (fun P : (ℝ → Matrix n n ℝ) → Prop ↦
    if h : ∃ X, P X then h.choose t else (1 : Matrix n n ℝ)) hpred
end Core
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma norm_one_matrix_le_one : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (Finset.univ.sup fun i : n ↦ ∑ j : n, ‖(1 : Matrix n n ℝ) i j‖₊) ≤ (1 : NNReal) :=
    Finset.sup_le fun i _ ↦ (by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
        (fun h ↦ False.elim (h (Finset.mem_univ i)))]
      simp : (∑ j : n, ‖(1 : Matrix n n ℝ) i j‖₊) = 1).le
  exact_mod_cast hle
private lemma abs_entry_le_norm (B : Matrix n n ℝ) (i j : n) : |B i j| ≤ ‖B‖ := by
  have hle : (‖B i j‖₊ : ℝ) ≤ ‖B‖ := by
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast (Finset.single_le_sum (f := fun k ↦ ‖B i k‖₊) (fun _ _ ↦ zero_le)
      (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun r : n ↦ ∑ k : n, ‖B r k‖₊) (Finset.mem_univ i))
  simpa only [coe_nnNorm, Real.norm_eq_abs] using hle
private lemma isCaratheodoryLipschitzOn_leftMul {A : ℝ → Matrix n n ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hA : IntegrableOn A (Set.Icc 0 R)) :
    IsCaratheodoryLipschitzOn (fun s (X : Matrix n n ℝ) ↦ A s * X) 0 R (fun s ↦ ‖A s‖) :=
  ⟨hR, hA.norm, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun X ↦ ((ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip X).continuous.comp_aestronglyMeasurable
      hA.aestronglyMeasurable, by simpa only [mul_zero] using integrableOn_zero,
    Eventually.of_forall fun s X Y ↦ by rw [← mul_sub]; exact norm_mul_le (A s) (X - Y)⟩
private lemma locallyIntegrable_comp_homeomorph {E : Type*} [NormedAddCommGroup E] {A : ℝ → E}
    (hA : LocallyIntegrable A volume) (e : ℝ ≃ₜ ℝ) (hmp : MeasurePreserving e volume volume) :
    LocallyIntegrable (fun s ↦ A (e s)) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  have h1 := (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr
    (hA.integrableOn_isCompact (hK.image e.continuous))
  change IntegrableOn (fun s ↦ A (e s)) (e ⁻¹' (e '' K)) volume at h1
  rwa [Set.preimage_image_eq K e.injective] at h1
private lemma locallyIntegrable_neg_comp_neg {E : Type*} [NormedAddCommGroup E] {A : ℝ → E}
    (hA : LocallyIntegrable A volume) : LocallyIntegrable (fun s ↦ -A (-s)) volume :=
  (locallyIntegrable_comp_homeomorph hA (Homeomorph.neg ℝ)
    (Measure.measurePreserving_neg (volume : Measure ℝ))).neg
private lemma locallyIntegrable_comp_add_left {E : Type*} [NormedAddCommGroup E] {A : ℝ → E}
    (hA : LocallyIntegrable A volume) (a : ℝ) : LocallyIntegrable (fun u ↦ A (a + u)) volume :=
  locallyIntegrable_comp_homeomorph hA (Homeomorph.addLeft a)
    (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) a)
private lemma locallyIntegrable_comp_div_pos {E : Type*} [NormedAddCommGroup E] {A : ℝ → E}
    (hA : LocallyIntegrable A volume) {T : ℝ} (hT : 0 < T) :
    LocallyIntegrable (fun t ↦ A (t / T)) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · obtain ⟨a, ha⟩ := hK.bddBelow; obtain ⟨b, hb⟩ := hK.bddAbove
    have hcomp := (intervalIntegrable_iff.mpr
      ((hA.integrableOn_isCompact (isCompact_uIcc (a := a / T) (b := b / T))).mono_set
        uIoc_subset_uIcc)).comp_mul_left (c := T⁻¹) (by finiteness) (by finiteness)
    rw [show (a / T) / T⁻¹ = a by field_simp [hT.ne'],
      show (b / T) / T⁻¹ = b by field_simp [hT.ne']] at hcomp
    have hcomp' : IntervalIntegrable (fun x ↦ A (x / T)) volume a b := by
      simpa only [inv_mul_eq_div] using hcomp
    exact ((integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        ((ha hKne.some_mem).trans (hb hKne.some_mem))).mp hcomp')).mono_set
      fun x hx ↦ ⟨ha hx, hb hx⟩
private lemma existsUnique_sol_Icc_nonneg {A : ℝ → Matrix n n ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hA : LocallyIntegrable A volume) :
    ∃ X : ℝ → Matrix n n ℝ, IsCaratheodoryFundMatSolOn A R X ∧
      ∀ Y : ℝ → Matrix n n ℝ, IsCaratheodoryFundMatSolOn A R Y → EqOn Y X (Set.uIcc 0 R) := by
  have hLip := isCaratheodoryLipschitzOn_leftMul hR (hA.integrableOn_isCompact isCompact_Icc)
  refine ⟨hLip.forwardSol 1,
    ⟨by rw [Set.uIcc_of_le hR]; exact hLip.continuousOn_forwardSol 1,
      fun τ hτ ↦ hLip.forwardSol_eq_add_intervalIntegral 1 τ (Set.uIcc_of_le hR ▸ hτ)⟩,
    fun Y hY ↦ by
      rw [Set.uIcc_of_le hR]
      exact hLip.eqOn_forwardSol_of_eq_add_intervalIntegral
        (by rw [← Set.uIcc_of_le hR]; exact hY.1) (fun τ hτ ↦ hY.2 τ (by rwa [Set.uIcc_of_le hR]))⟩
private lemma integral_neg_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (u : ℝ) : (∫ r in (0 : ℝ)..u, -f (-r)) = ∫ s in (0 : ℝ)..(-u), f s := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg f (a := 0) (b := u),
    neg_zero, intervalIntegral.integral_symm, neg_neg]
private lemma isCaratheodoryFundMatSolOn_neg_iff {A : ℝ → Matrix n n ℝ} {R : ℝ}
    {Y : ℝ → Matrix n n ℝ} :
    IsCaratheodoryFundMatSolOn A (-R) (fun s ↦ Y (-s)) ↔
      IsCaratheodoryFundMatSolOn (fun s ↦ -A (-s)) R Y := by
  have hmaps : ∀ c : ℝ, MapsTo (fun s : ℝ ↦ -s) (Set.uIcc 0 c) (Set.uIcc 0 (-c)) := fun c s hs ↦ by
    rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩
    · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  have hint_eq (u : ℝ) :
      (∫ r in (0 : ℝ)..u, (-A (-r)) * Y r) = ∫ s in (0 : ℝ)..(-u), A s * Y (-s) := by
    simpa only [neg_mul, neg_neg] using integral_neg_comp_neg (fun s ↦ A s * Y (-s)) u
  refine ⟨fun ⟨hcont, hsol⟩ ↦ ⟨(hcont.comp continuous_neg.continuousOn (hmaps R)).congr
      fun _ _ ↦ by simp, fun u hu ↦ by
        simpa only [neg_neg, hint_eq u] using hsol (-u) (hmaps R hu)⟩,
    fun ⟨hcont, hsol⟩ ↦ ⟨hcont.comp continuous_neg.continuousOn (by simpa using hmaps (-R)),
      fun τ hτ ↦ ?_⟩⟩
  have h1 := hsol (-τ) (by simpa only [neg_neg] using hmaps (-R) hτ)
  have h2 := hint_eq (-τ); rw [neg_neg] at h2; rwa [← h2]
private lemma existsUnique_sol_uIcc {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    (t : ℝ) :
    ∃ X : ℝ → Matrix n n ℝ, IsCaratheodoryFundMatSolOn A t X ∧
      ∀ Y : ℝ → Matrix n n ℝ, IsCaratheodoryFundMatSolOn A t Y → EqOn Y X (Set.uIcc 0 t) := by
  rcases le_or_gt 0 t with ht | ht
  · exact existsUnique_sol_Icc_nonneg ht hA
  · obtain ⟨Z, hZ, hZuniq⟩ := existsUnique_sol_Icc_nonneg (neg_nonneg.mpr ht.le)
      (locallyIntegrable_neg_comp_neg hA)
    refine ⟨fun s ↦ Z (-s), ?_, fun Y hY s hs ↦ ?_⟩
    · have h := isCaratheodoryFundMatSolOn_neg_iff (A := A) (R := -t) (Y := Z)
      rw [neg_neg] at h; exact h.mpr hZ
    · have hY' : IsCaratheodoryFundMatSolOn (fun u ↦ -A (-u)) (-t) (fun u ↦ Y (-u)) := by
        have h := isCaratheodoryFundMatSolOn_neg_iff (A := A) (R := -t) (Y := fun u ↦ Y (-u))
        rw [neg_neg] at h; exact h.mp (by simpa using hY)
      have hneg_s : -s ∈ Set.uIcc 0 (-t) := by
        rw [Set.uIcc_of_ge ht.le] at hs; rw [Set.uIcc_of_le (neg_nonneg.mpr ht.le)]
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simpa using hZuniq (fun u ↦ Y (-u)) hY' hneg_s
private lemma eqOn_caratheodoryFundMat_of_solOn {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) {R : ℝ} {X : ℝ → Matrix n n ℝ}
    (hX : IsCaratheodoryFundMatSolOn A R X) : EqOn X (caratheodoryFundMat A) (Set.uIcc 0 R) := by
  classical
  intro τ hτ
  have hsub : Set.uIcc 0 τ ⊆ Set.uIcc 0 R := uIcc_subset_uIcc left_mem_uIcc hτ
  have hXτ : IsCaratheodoryFundMatSolOn A τ X := ⟨hX.1.mono hsub, fun u hu ↦ hX.2 u (hsub hu)⟩
  have hex : ∃ Y, IsCaratheodoryFundMatSolOn A τ Y := ⟨X, hXτ⟩
  obtain ⟨W, _, hWuniq⟩ := existsUnique_sol_uIcc hA τ
  rw [caratheodoryFundMat, dite_eq_left hex]
  exact (hWuniq X hXτ right_mem_uIcc).trans (hWuniq hex.choose hex.choose_spec right_mem_uIcc).symm
/-- **Continuity of the Carathéodory fundamental matrix** on `ℝ`. -/
theorem continuous_caratheodoryFundMat {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume) :
    Continuous (caratheodoryFundMat A) := by
  rw [continuous_iff_continuousAt]; intro t₀
  let R : ℝ := |t₀| + 1; have hR : 0 ≤ R := by positivity
  obtain ⟨Xpos, hXpos, _⟩ := existsUnique_sol_uIcc hA R
  obtain ⟨Xneg, hXneg, _⟩ := existsUnique_sol_uIcc hA (-R)
  have hcont_all : ContinuousOn (caratheodoryFundMat A) (Set.Icc (-R) R) := by
    rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr hR) hR]
    exact ((Set.uIcc_of_ge (neg_nonpos.mpr hR) ▸ hXneg.1).congr
        (Set.uIcc_of_ge (neg_nonpos.mpr hR) ▸ eqOn_caratheodoryFundMat_of_solOn hA hXneg).symm
      ).union_of_isClosed ((Set.uIcc_of_le hR ▸ hXpos.1).congr
        (Set.uIcc_of_le hR ▸ eqOn_caratheodoryFundMat_of_solOn hA hXpos).symm)
      isClosed_Icc isClosed_Icc
  exact hcont_all.continuousAt (Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le t₀])
    (by dsimp [R]; linarith [le_abs_self t₀]))
/-- **Integral equation for `ODE.caratheodoryFundMat`.** -/
theorem caratheodoryFundMat_eq_one_add_integral {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) (t : ℝ) :
    caratheodoryFundMat A t = 1 + ∫ s in (0 : ℝ)..t, A s * caratheodoryFundMat A s := by
  obtain ⟨X, hX, _⟩ := existsUnique_sol_uIcc hA t
  have heq := eqOn_caratheodoryFundMat_of_solOn hA hX
  rw [← heq right_mem_uIcc, hX.2 t right_mem_uIcc]
  congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by rw [heq hs]

/-- **Global uniqueness of the Carathéodory fundamental matrix.** -/
theorem eq_caratheodoryFundMat_of_eq_one_add_integral {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) {X : ℝ → Matrix n n ℝ} (hX : Continuous X)
    (hsol : ∀ t : ℝ, X t = 1 + ∫ s in (0 : ℝ)..t, A s * X s) (t : ℝ) :
    X t = caratheodoryFundMat A t :=
  eqOn_caratheodoryFundMat_of_solOn hA ⟨hX.continuousOn, fun τ _ ↦ hsol τ⟩ right_mem_uIcc

/-- **Time-reversal symmetry of `ODE.caratheodoryFundMat`.** -/
theorem caratheodoryFundMat_neg_time {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    (t : ℝ) : caratheodoryFundMat A (-t) = caratheodoryFundMat (fun s ↦ -A (-s)) t := by
  have hfn : (fun s ↦ caratheodoryFundMat A (- -s)) = caratheodoryFundMat A :=
    funext fun s ↦ congrArg (caratheodoryFundMat A) (neg_neg s)
  have hY : IsCaratheodoryFundMatSolOn (fun s ↦ -A (-s)) t (fun s ↦ caratheodoryFundMat A (-s)) :=
    isCaratheodoryFundMatSolOn_neg_iff.mp (hfn.symm ▸
      ⟨(continuous_caratheodoryFundMat hA).continuousOn,
        fun τ _ ↦ caratheodoryFundMat_eq_one_add_integral hA τ⟩)
  exact eqOn_caratheodoryFundMat_of_solOn (locallyIntegrable_neg_comp_neg hA) hY right_mem_uIcc
/-- **Bridge to `TauCeti.dysonSeriesLeft`** for globally continuous `A`. -/
theorem caratheodoryFundMat_eq_dysonSeriesLeft {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t : ℝ) :
    caratheodoryFundMat A t = TauCeti.dysonSeriesLeft A t := by
  symm; refine eq_caratheodoryFundMat_of_eq_one_add_integral hA.locallyIntegrable
    (TauCeti.continuous_dysonSeriesLeft hA) (fun τ ↦ ?_) t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ TauCeti.hasDerivAt_dysonSeriesLeft hA s)
    ((hA.mul (TauCeti.continuous_dysonSeriesLeft hA)).intervalIntegrable 0 τ)
  rw [TauCeti.dysonSeriesLeft_zero] at hftc; exact eq_add_of_sub_eq' hftc.symm
private lemma integrableOn_mul_continuousOn_matrix {m : Type*} [Fintype m]
    {A X : ℝ → Matrix m m ℝ} {a b : ℝ}
    (hA : IntegrableOn A (Set.Icc a b)) (hX : ContinuousOn X (Set.Icc a b)) :
    IntegrableOn (fun s ↦ A s * X s) (Set.Icc a b) := by
  classical
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  refine (hA.norm.mul_const (max C 0)).mono'
    (continuous_mul.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk (hX.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _))
private lemma intervalIntegrable_mul_continuous {m : Type*} [Fintype m]
    {A X : ℝ → Matrix m m ℝ} (hA : LocallyIntegrable A volume) (hX : Continuous X) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ A s * X s) volume a b :=
  intervalIntegrable_iff.mpr ((integrableOn_mul_continuousOn_matrix
    (hA.integrableOn_isCompact isCompact_uIcc) hX.continuousOn).mono_set uIoc_subset_uIcc)
private noncomputable def evalMatrixCLM (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
private noncomputable def transposeCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  ({ toFun := fun M ↦ Mᵀ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ).toContinuousLinearMap

/-- **Pointwise differentiability of `ODE.caratheodoryFundMat` at continuity points of `A`.** -/
theorem hasDerivAt_caratheodoryFundMat_of_continuousAt {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) {t : ℝ} (hAt : ContinuousAt A t) :
    HasDerivAt (caratheodoryFundMat A) (A t * caratheodoryFundMat A t) t := by
  let g : ℝ → Matrix n n ℝ := fun s ↦ A s * caratheodoryFundMat A s
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_mul_continuous hA (continuous_caratheodoryFundMat hA) 0 t)
    ⟨Set.Icc (t - 1) (t + 1), Icc_mem_nhds (by linarith) (by linarith),
      (integrableOn_mul_continuousOn_matrix (hA.integrableOn_isCompact isCompact_Icc)
        (continuous_caratheodoryFundMat hA).continuousOn).aestronglyMeasurable⟩
    (hAt.mul (continuous_caratheodoryFundMat hA).continuousAt)).const_add 1
  rwa [show (fun u ↦ (1 : Matrix n n ℝ) + ∫ s in (0 : ℝ)..u, g s) = caratheodoryFundMat A from
    funext fun u ↦ (caratheodoryFundMat_eq_one_add_integral hA u).symm] at hd

/-- **Right-differentiability of `ODE.caratheodoryFundMat` on `Set.Ici t`.** -/
theorem hasDerivWithinAt_caratheodoryFundMat_Ici {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) {t : ℝ} (hAt : ContinuousWithinAt A (Set.Ici t) t) :
    HasDerivWithinAt (caratheodoryFundMat A) (A t * caratheodoryFundMat A t) (Set.Ici t) t := by
  let g : ℝ → Matrix n n ℝ := fun s ↦ A s * caratheodoryFundMat A s
  have hd := (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici t) (t := Set.Ioi t)
    (intervalIntegrable_mul_continuous hA (continuous_caratheodoryFundMat hA) 0 t)
    ⟨Set.Icc (t - 1) (t + 1), nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)),
      (integrableOn_mul_continuousOn_matrix (hA.integrableOn_isCompact isCompact_Icc)
        (continuous_caratheodoryFundMat hA).continuousOn).aestronglyMeasurable⟩
    ((hAt.mul (continuous_caratheodoryFundMat hA).continuousWithinAt).mono
      Ioi_subset_Ici_self)).const_add 1
  rwa [show (fun u ↦ (1 : Matrix n n ℝ) + ∫ s in (0 : ℝ)..u, g s) = caratheodoryFundMat A from
    funext fun u ↦ (caratheodoryFundMat_eq_one_add_integral hA u).symm] at hd
private noncomputable def caratheodoryFundMatAdjointInv (A : ℝ → Matrix n n ℝ) (t : ℝ) :
    Matrix n n ℝ := (caratheodoryFundMat (fun s ↦ -(A s)ᵀ) t)ᵀ
omit [DecidableEq n] in
private lemma locallyIntegrable_neg_transpose {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) : LocallyIntegrable (fun s ↦ -(A s)ᵀ) volume := by
  let Tmap : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    ({ toFun := fun M ↦ Mᵀ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ).toContinuousLinearMap
  exact fun t ↦ let ⟨U, hU, hInt⟩ := hA t; ⟨U, hU, (Tmap.integrable_comp hInt).neg⟩
private lemma caratheodoryFundMatAdjointInv_eq_one_sub_integral {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) (t : ℝ) :
    caratheodoryFundMatAdjointInv A t =
      1 - ∫ s in (0 : ℝ)..t, caratheodoryFundMatAdjointInv A s * A s := by
  have hB := locallyIntegrable_neg_transpose hA
  have htr := congrArg (transposeCLM (n := n)) (caratheodoryFundMat_eq_one_add_integral hB t)
  rw [map_add, show transposeCLM (1 : Matrix n n ℝ) = 1 from Matrix.transpose_one,
    ← (transposeCLM (n := n)).intervalIntegral_comp_comm
      (intervalIntegrable_mul_continuous hB (continuous_caratheodoryFundMat hB) 0 t)] at htr
  have hcongr : (∫ s in (0 : ℝ)..t, transposeCLM ((-(A s)ᵀ) *
      caratheodoryFundMat (fun u ↦ -(A u)ᵀ) s)) =
      -∫ s in (0 : ℝ)..t, caratheodoryFundMatAdjointInv A s * A s := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (-(A s)ᵀ * caratheodoryFundMat (fun u ↦ -(A u)ᵀ) s)ᵀ =
      -(caratheodoryFundMatAdjointInv A s * A s)
    simp [Matrix.transpose_mul, caratheodoryFundMatAdjointInv]
  rw [hcongr, ← sub_eq_add_neg] at htr; exact htr
private lemma ac_sum_fin {m : Type*} [Fintype m] {f : m → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ k : m, AbsolutelyContinuousOnInterval (f k) a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ ∑ k : m, f k s) a b := by
  classical
  have h : ∀ s : Finset m, AbsolutelyContinuousOnInterval (fun t ↦ ∑ k ∈ s, f k t) a b := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    | @insert k s hk ih => exact ((hf k).add ih).congr fun t _ ↦ by simp [Finset.sum_insert hk]
  exact h Finset.univ
private lemma caratheodoryFundMatAdjointInv_mul_nonneg {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) {t : ℝ} (ht : 0 ≤ t) :
    caratheodoryFundMatAdjointInv A t * caratheodoryFundMat A t = 1 := by
  let X := caratheodoryFundMat A; let Y := caratheodoryFundMatAdjointInv A
  have hB := locallyIntegrable_neg_transpose hA
  have hgx := integrableOn_mul_continuousOn_matrix (hA.integrableOn_isCompact isCompact_Icc)
    (continuous_caratheodoryFundMat hA).continuousOn (a := 0) (b := t)
  have hgy : IntegrableOn (fun s ↦ -(Y s * A s)) (Set.Icc 0 t) := by
    have hcontY : Continuous Y :=
      (transposeCLM (n := n)).continuous.comp (continuous_caratheodoryFundMat hB)
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hcontY.continuousOn (s := Set.Icc 0 t))
    have hIntA : IntegrableOn A (Set.Icc 0 t) := hA.integrableOn_isCompact isCompact_Icc
    refine (hIntA.norm.const_mul (max C 0)).mono'
      ((continuous_mul.comp_aestronglyMeasurable
        ((hcontY.continuousOn.aestronglyMeasurable measurableSet_Icc).prodMk
          hIntA.aestronglyMeasurable)).neg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _))
  obtain ⟨hX_ac, hX_ae⟩ :=
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht hgx).mpr
      fun τ _ ↦ by
        change X τ = X 0 + ∫ s in (0 : ℝ)..τ, A s * X s
        rw [show X 0 = 1 from caratheodoryFundMat_zero A]
        exact caratheodoryFundMat_eq_one_add_integral hA τ
  obtain ⟨hY_ac, hY_ae⟩ :=
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht hgy).mpr
      fun τ _ ↦ by
        change Y τ = Y 0 + ∫ s in (0 : ℝ)..τ, -(Y s * A s)
        rw [show Y 0 = 1 by simp [Y, caratheodoryFundMatAdjointInv], intervalIntegral.integral_neg,
          ← sub_eq_add_neg]; exact caratheodoryFundMatAdjointInv_eq_one_sub_integral hA τ
  ext i j; let φ : ℝ → ℝ := fun s ↦ (Y s * X s) i j
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 t := by
    rw [show φ = fun s ↦ ∑ k : n, Y s i k * X s k j from funext fun _ ↦ Matrix.mul_apply]
    exact ac_sum_fin fun k ↦
      ((evalMatrixCLM i k).lipschitzWith.comp_absolutelyContinuousOnInterval hY_ac).mul
        ((evalMatrixCLM k j).lipschitzWith.comp_absolutelyContinuousOnInterval hX_ac)
  have hφ_deriv : ∀ᵐ s, s ∈ Set.uIcc 0 t → HasDerivAt φ 0 s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hY_ae,
      (ae_restrict_iff' measurableSet_Icc).mp hX_ae] with s hsY hsX hs
    have hs' : s ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ hs
    have hprod : HasDerivAt (fun u ↦ Y u * X u) 0 s :=
      ((hsY hs').mul (hsX hs')).congr_deriv (by simp only [neg_mul, mul_assoc]; abel)
    exact ((evalMatrixCLM i j).hasFDerivAt.comp_hasDerivAt s hprod).congr_deriv (by simp)
  obtain ⟨C, hC⟩ := hφ_ac.const_of_ae_hasDerivAt_zero hφ_deriv
  exact (hC t right_mem_uIcc).trans ((hC 0 left_mem_uIcc).symm.trans
    (by simp [φ, X, Y, caratheodoryFundMatAdjointInv]))
private lemma caratheodoryFundMatAdjointInv_mul {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) (t : ℝ) :
    caratheodoryFundMatAdjointInv A t * caratheodoryFundMat A t = 1 := by
  rcases le_or_gt 0 t with ht | ht
  · exact caratheodoryFundMatAdjointInv_mul_nonneg hA ht
  · have hpos := caratheodoryFundMatAdjointInv_mul_nonneg (locallyIntegrable_neg_comp_neg hA)
      (neg_nonneg.mpr ht.le)
    have hX : caratheodoryFundMat (fun s ↦ -A (-s)) (-t) = caratheodoryFundMat A t := by
      simpa using (caratheodoryFundMat_neg_time hA (-t)).symm
    have hY : caratheodoryFundMatAdjointInv (fun s ↦ -A (-s)) (-t) =
        caratheodoryFundMatAdjointInv A t := by
      dsimp [caratheodoryFundMatAdjointInv]; congr 1
      simpa only [neg_neg, Matrix.transpose_neg] using
        (caratheodoryFundMat_neg_time (locallyIntegrable_neg_transpose hA) (-t)).symm
    rwa [hX, hY] at hpos

/-- **Invertibility of `ODE.caratheodoryFundMat` for all `t : ℝ`.** -/
theorem isUnit_caratheodoryFundMat {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    (t : ℝ) : IsUnit (caratheodoryFundMat A t) :=
  have hleft := caratheodoryFundMatAdjointInv_mul hA t
  ⟨⟨caratheodoryFundMat A t, caratheodoryFundMatAdjointInv A t,
    mul_eq_one_comm.mp hleft, hleft⟩, rfl⟩
theorem inv_caratheodoryFundMat_mul_self {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    (t : ℝ) : (caratheodoryFundMat A t)⁻¹ * caratheodoryFundMat A t = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_caratheodoryFundMat hA t))
theorem mul_inv_caratheodoryFundMat_self {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    (t : ℝ) : caratheodoryFundMat A t * (caratheodoryFundMat A t)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_caratheodoryFundMat hA t))
theorem inv_caratheodoryFundMat_eq_one_sub_integral {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) (t : ℝ) :
    (caratheodoryFundMat A t)⁻¹ = 1 - ∫ s in (0 : ℝ)..t, (caratheodoryFundMat A s)⁻¹ * A s := by
  have heq : ∀ s : ℝ, (caratheodoryFundMat A s)⁻¹ = caratheodoryFundMatAdjointInv A s := fun s ↦
    Matrix.inv_eq_left_inv (caratheodoryFundMatAdjointInv_mul hA s)
  simp_rw [heq]; exact caratheodoryFundMatAdjointInv_eq_one_sub_integral hA t

/-! ### Vector Trajectories and Piecewise-`C¹` Uniqueness -/

/-- Applying `ODE.caratheodoryFundMat A` to `v` solves `x t = v + ∫ s in 0..t, A s *ᵥ x s`. -/
theorem caratheodoryFundMat_mulVec_eq_add_integral {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) (v : n → ℝ) (t : ℝ) :
    caratheodoryFundMat A t *ᵥ v =
      v + ∫ s in (0 : ℝ)..t, A s *ᵥ (caratheodoryFundMat A s *ᵥ v) := by
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) := ((Matrix.mulVecBilin ℝ ℝ).flip v).toContinuousLinearMap
  have h1 := congrArg L (caratheodoryFundMat_eq_one_add_integral hA t)
  rw [map_add, ← L.intervalIntegral_comp_comm
    (intervalIntegrable_mul_continuous hA (continuous_caratheodoryFundMat hA) 0 t)] at h1
  simpa only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply,
    Matrix.mulVecBilin_apply, Matrix.one_mulVec, Matrix.mulVec_mulVec] using h1

omit [DecidableEq n] in
private lemma eqOn_mulVec_nonneg {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    {x y : ℝ → n → ℝ} {R : ℝ} (hR : 0 ≤ R) (hx : ContinuousOn x (Set.Icc 0 R))
    (hy : ContinuousOn y (Set.Icc 0 R)) (h0 : x 0 = y 0)
    (hx_sol : ∀ τ ∈ Set.Icc 0 R, x τ = x 0 + ∫ s in (0 : ℝ)..τ, A s *ᵥ x s)
    (hy_sol : ∀ τ ∈ Set.Icc 0 R, y τ = y 0 + ∫ s in (0 : ℝ)..τ, A s *ᵥ y s) :
    EqOn x y (Set.Icc 0 R) := by
  have hIntA : IntegrableOn A (Set.Icc 0 R) := hA.integrableOn_isCompact isCompact_Icc
  let evalVec (w : n → ℝ) : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    ((Matrix.mulVecBilin ℝ ℝ).flip w).toContinuousLinearMap
  have hLip : IsCaratheodoryLipschitzOn (fun s (w : n → ℝ) ↦ A s *ᵥ w) 0 R (fun s ↦ ‖A s‖) :=
    ⟨hR, hIntA.norm, Eventually.of_forall fun _ ↦ norm_nonneg _,
      fun w ↦ (evalVec w).continuous.comp_aestronglyMeasurable hIntA.aestronglyMeasurable,
      by simpa only [Matrix.mulVec_zero] using integrableOn_zero,
      Eventually.of_forall fun s u v ↦ by
        rw [← Matrix.mulVec_sub]; exact Matrix.linfty_opNorm_mulVec (A s) (u - v)⟩
  exact fun τ hτ ↦ (hLip.eqOn_forwardSol_of_eq_add_intervalIntegral hx hx_sol hτ).trans
    (hLip.eqOn_forwardSol_of_eq_add_intervalIntegral hy (h0 ▸ hy_sol) hτ).symm

/-- **Uniqueness of continuous Carathéodory vector trajectories.** -/
theorem eq_caratheodoryFundMat_mulVec {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    {x : ℝ → n → ℝ} (hx : Continuous x)
    (hsol : ∀ t : ℝ, x t = x 0 + ∫ s in (0 : ℝ)..t, A s *ᵥ x s) (t : ℝ) :
    x t = caratheodoryFundMat A t *ᵥ x 0 := by
  let y : ℝ → n → ℝ := fun s ↦ caratheodoryFundMat A s *ᵥ x 0
  have hy_cont : Continuous y :=
    (((Matrix.mulVecBilin ℝ ℝ).flip (x 0)).toContinuousLinearMap).continuous.comp
      (continuous_caratheodoryFundMat hA)
  have hy_sol : ∀ τ : ℝ, y τ = y 0 + ∫ s in (0 : ℝ)..τ, A s *ᵥ y s := fun τ ↦ by
    simpa [y] using caratheodoryFundMat_mulVec_eq_add_integral hA (x 0) τ
  have h0 : x 0 = y 0 := by simp [y]
  rcases le_or_gt 0 t with ht | ht
  · exact eqOn_mulVec_nonneg hA ht hx.continuousOn hy_cont.continuousOn h0
      (fun τ _ ↦ hsol τ) (fun τ _ ↦ hy_sol τ) ⟨ht, le_rfl⟩
  · have hrev : ∀ {z : ℝ → n → ℝ},
        (∀ τ : ℝ, z τ = z 0 + ∫ s in (0 : ℝ)..τ, A s *ᵥ z s) →
        ∀ u ∈ Set.Icc 0 (-t), z (-u) = z (-0) + ∫ r in (0 : ℝ)..u, (-A (-r)) *ᵥ z (-r) := by
      intro z hz u _
      have hint : (∫ r in (0 : ℝ)..u, (-A (-r)) *ᵥ z (-r)) =
          ∫ s in (0 : ℝ)..(-u), A s *ᵥ z s := by
        simpa only [Matrix.neg_mulVec, neg_neg] using
          integral_neg_comp_neg (fun s ↦ A s *ᵥ z s) u
      rw [neg_zero, hint, ← hz (-u)]
    have heq := eqOn_mulVec_nonneg (locallyIntegrable_neg_comp_neg hA) (neg_nonneg.mpr ht.le)
      (hx.comp continuous_neg).continuousOn (hy_cont.comp continuous_neg).continuousOn
      (by simpa only [Function.comp_apply, neg_zero] using h0)
      (hrev hsol) (hrev hy_sol) ⟨neg_nonneg.mpr ht.le, le_rfl⟩
    simpa only [Function.comp_apply, neg_neg] using heq
private lemma piecewise_ftc_vec {m : Type*} [Fintype m] {x q : ℝ → m → ℝ} (B : Finset ℝ)
    {a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hq : IntervalIntegrable q volume a b)
    (hd : ∀ s ∈ Set.Ioo a b, s ∉ B → HasDerivAt x (q s) s) : ∫ s in a..b, q s = x b - x a := by
  classical
  induction B using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hx
      (fun s hs ↦ hd s hs (by simp)) hq
  | @insert c B _ ih =>
    by_cases hc : c ∈ Set.Ioo a b
    · have hm : c ∈ Set.uIcc a b := Set.mem_uIcc.mpr (Or.inl ⟨hc.1.le, hc.2.le⟩)
      have hq1 := hq.mono_set (uIcc_subset_uIcc_left hm)
      have hq2 := hq.mono_set (uIcc_subset_uIcc_right hm)
      rw [← intervalIntegral.integral_add_adjacent_intervals hq1 hq2,
        ih hc.1.le (hx.mono (Icc_subset_Icc_right hc.2.le)) hq1
          (fun s hs hsB ↦ hd s ⟨hs.1, hs.2.trans hc.2⟩ (by simp [hs.2.ne, hsB])),
        ih hc.2.le (hx.mono (Icc_subset_Icc_left hc.1.le)) hq2
          (fun s hs hsB ↦ hd s ⟨hc.1.trans hs.1, hs.2⟩ (by simp [hs.1.ne', hsB]))]; abel
    · exact ih hab hx hq fun s hs hsB ↦
        hd s hs (by simp [show s ≠ c from fun h ↦ hc (h ▸ hs), hsB])

/-- **Uniqueness of continuous piecewise-`C¹` vector trajectories.** -/
theorem eq_caratheodoryFundMat_mulVec_of_piecewise_hasDerivAt {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) {x : ℝ → n → ℝ} (hx : Continuous x)
    (hd : ∀ a b : ℝ, a ≤ b → ∃ B : Finset ℝ,
      ∀ s ∈ Set.Ioo a b, s ∉ B → HasDerivAt x (A s *ᵥ x s) s) (t : ℝ) :
    x t = caratheodoryFundMat A t *ᵥ x 0 := by
  have hq_int : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ A s *ᵥ x s) volume a b := fun a b ↦ by
    rw [intervalIntegrable_iff]
    have hIntA := (hA.integrableOn_isCompact (isCompact_uIcc (a := a) (b := b))).mono_set
      uIoc_subset_uIcc
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hx.continuousOn (s := uIcc a b))
    have hbil : Continuous (fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1 *ᵥ p.2) :=
      continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
          ((continuous_apply j).comp continuous_snd)
    refine (hIntA.norm.mul_const (max C 0)).mono'
      (hbil.comp_aestronglyMeasurable
        (hIntA.aestronglyMeasurable.prodMk hx.aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left
      ((hC s (uIoc_subset_uIcc hs)).trans (le_max_left C 0)) (norm_nonneg _))
  refine eq_caratheodoryFundMat_mulVec hA hx (fun τ ↦ ?_) t
  rcases le_or_gt 0 τ with hτ | hτ
  · obtain ⟨B, hB⟩ := hd 0 τ hτ
    exact eq_add_of_sub_eq' (piecewise_ftc_vec B hτ hx.continuousOn (hq_int 0 τ) hB).symm
  · obtain ⟨B, hB⟩ := hd τ 0 hτ.le
    rw [intervalIntegral.integral_symm, piecewise_ftc_vec B hτ.le hx.continuousOn (hq_int τ 0) hB]
    abel

/-! ### Two-Time Cocycle, Periodicity, Time-Rescaling, and Scalar Identity Shift -/

/-- **Two-time transition cocycle for `ODE.caratheodoryFundMat`.** -/
theorem caratheodoryFundMat_add {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume) (a τ : ℝ) :
    caratheodoryFundMat A (a + τ) =
      caratheodoryFundMat (fun u ↦ A (a + u)) τ * caratheodoryFundMat A a := by
  have hshift := locallyIntegrable_comp_add_left hA a
  let Z : ℝ → Matrix n n ℝ := fun u ↦ caratheodoryFundMat A (a + u) * (caratheodoryFundMat A a)⁻¹
  have hZ_cont : Continuous Z :=
    ((continuous_caratheodoryFundMat hA).comp (continuous_const.add continuous_id)).mul
      continuous_const
  have hZ_eq : Z τ = caratheodoryFundMat (fun u ↦ A (a + u)) τ := by
    refine eq_caratheodoryFundMat_of_eq_one_add_integral hshift hZ_cont (fun u ↦ ?_) τ
    let g : ℝ → Matrix n n ℝ := fun s ↦ A s * caratheodoryFundMat A s
    have hsplit : caratheodoryFundMat A (a + u) =
        caratheodoryFundMat A a + ∫ s in a..(a + u), g s := by
      rw [caratheodoryFundMat_eq_one_add_integral hA (a + u),
        caratheodoryFundMat_eq_one_add_integral hA a, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_mul_continuous hA (continuous_caratheodoryFundMat hA) 0 a)
          (intervalIntegrable_mul_continuous hA (continuous_caratheodoryFundMat hA) a (a + u))]
    let Rmul : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip (caratheodoryFundMat A a)⁻¹
    have hmul := congrArg Rmul hsplit
    rw [map_add, ← show (∫ r in (0 : ℝ)..u, g (a + r)) = ∫ s in a..(a + u), g s from by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left g a (a := 0) (b := u),
      ← Rmul.intervalIntegral_comp_comm (by
        simpa [g] using intervalIntegrable_mul_continuous hshift
          ((continuous_caratheodoryFundMat hA).comp (continuous_const.add continuous_id)) 0 u)]
      at hmul
    simpa only [Z, Rmul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      mul_inv_caratheodoryFundMat_self hA a, g, Matrix.mul_assoc] using hmul
  calc caratheodoryFundMat A (a + τ)
      = Z τ * caratheodoryFundMat A a := by
          dsimp [Z]; rw [Matrix.mul_assoc, inv_caratheodoryFundMat_mul_self hA a, Matrix.mul_one]
    _ = caratheodoryFundMat (fun u ↦ A (a + u)) τ * caratheodoryFundMat A a := by rw [hZ_eq]

/-- **Floquet monodromy cocycle for periodic coefficients.** -/
theorem caratheodoryFundMat_add_period {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hper : Function.Periodic A T) (t : ℝ) :
    caratheodoryFundMat A (t + T) = caratheodoryFundMat A t * caratheodoryFundMat A T := by
  have h := caratheodoryFundMat_add hA T t
  rwa [add_comm T t, show (fun u ↦ A (T + u)) = A from funext fun u ↦ by rw [add_comm, hper u]] at h
theorem caratheodoryFundMat_natCast_mul_of_periodic {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) {T : ℝ} (hper : Function.Periodic A T) (k : ℕ) :
    caratheodoryFundMat A ((k : ℝ) * T) = caratheodoryFundMat A T ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_one_mul, caratheodoryFundMat_add_period hA hper, ih, pow_succ]

/-- **Time-rescaling law for `ODE.caratheodoryFundMat`.** -/
theorem caratheodoryFundMat_comp_div_mul {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hT : 0 < T) (τ : ℝ) :
    caratheodoryFundMat (fun t ↦ A (t / T)) (T * τ) = caratheodoryFundMat (fun s ↦ T • A s) τ := by
  have hdiv := locallyIntegrable_comp_div_pos hA hT
  refine eq_caratheodoryFundMat_of_eq_one_add_integral (hA.smul T)
    ((continuous_caratheodoryFundMat hdiv).comp (continuous_const.mul continuous_id)) (fun u ↦ ?_) τ
  change caratheodoryFundMat (fun t ↦ A (t / T)) (T * u) =
    1 + ∫ s in (0 : ℝ)..u, (T • A s) * caratheodoryFundMat (fun t ↦ A (t / T)) (T * s)
  rw [caratheodoryFundMat_eq_one_add_integral hdiv (T * u)]
  congr 1; simp_rw [Matrix.smul_mul]; rw [intervalIntegral.integral_smul]
  have hdiv_int := intervalIntegral.integral_comp_div
    (fun r ↦ A r * caratheodoryFundMat (fun t ↦ A (t / T)) (T * r)) hT.ne' (a := 0) (b := T * u)
  rw [zero_div, mul_div_cancel_left₀ u hT.ne'] at hdiv_int; rw [← hdiv_int]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [mul_div_cancel₀ s hT.ne']
theorem caratheodoryFundMat_comp_div_self {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hT : 0 < T) :
    caratheodoryFundMat (fun t ↦ A (t / T)) T = caratheodoryFundMat (fun s ↦ T • A s) 1 := by
  simpa only [mul_one] using caratheodoryFundMat_comp_div_mul hA hT 1
private lemma caratheodoryFundMat_add_smul_one_nonneg {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    caratheodoryFundMat (fun s ↦ A s + r • (1 : Matrix n n ℝ)) t =
      Real.exp (r * t) • caratheodoryFundMat A t := by
  have hAr : LocallyIntegrable (fun s ↦ A s + r • (1 : Matrix n n ℝ)) volume :=
    hA.add (locallyIntegrable_const (r • (1 : Matrix n n ℝ)))
  let Y : ℝ → Matrix n n ℝ := fun u ↦ Real.exp (r * u) • caratheodoryFundMat A u
  have hY_cont : Continuous Y :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_caratheodoryFundMat hA)
  obtain ⟨hX_ac, hX_ae⟩ :=
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
      (integrableOn_mul_continuousOn_matrix (hA.integrableOn_isCompact isCompact_Icc)
        (continuous_caratheodoryFundMat hA).continuousOn)).mpr fun τ _ ↦ by
      change caratheodoryFundMat A τ = caratheodoryFundMat A 0 + _
      rw [caratheodoryFundMat_zero]; exact caratheodoryFundMat_eq_one_add_integral hA τ
  have hLin_lip : LipschitzWith ‖r‖₊ (fun s : ℝ ↦ r * s) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, Real.dist_eq, ← Real.norm_eq_abs, coe_nnNorm]
  have hExp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (r * s)) 0 t :=
    (hLin_lip.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hY_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      HasDerivAt Y ((A s + r • (1 : Matrix n n ℝ)) * Y s) s := by
    filter_upwards [hX_ae] with s hsX
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (r * τ)) (r * Real.exp (r * s)) s :=
      (((hasDerivAt_id s).const_mul r).congr_deriv (mul_one r)).exp.congr_deriv (mul_comm _ _)
    refine (hexp.smul hsX).congr_deriv ?_
    simp only [Y, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_add,
      smul_smul, mul_comm r]
  have hY_sol := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
    (integrableOn_mul_continuousOn_matrix (hAr.integrableOn_isCompact isCompact_Icc)
      hY_cont.continuousOn)).mp ⟨hExp_ac.smul hX_ac, hY_ae⟩
  exact (eqOn_caratheodoryFundMat_of_solOn hAr
    ⟨hY_cont.continuousOn, fun τ hτ ↦ by simpa [Y] using hY_sol τ (Set.uIcc_of_le ht ▸ hτ)⟩
    right_mem_uIcc).symm

/-- **Scalar-identity shift law**: shifting `A` by `r • 1` multiplies by `Real.exp (r * t)`. -/
theorem caratheodoryFundMat_add_smul_one {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    (r t : ℝ) :
    caratheodoryFundMat (fun s ↦ A s + r • (1 : Matrix n n ℝ)) t =
      Real.exp (r * t) • caratheodoryFundMat A t := by
  rcases le_or_gt 0 t with ht | ht
  · exact caratheodoryFundMat_add_smul_one_nonneg hA r ht
  · have hAr : LocallyIntegrable (fun s ↦ A s + r • (1 : Matrix n n ℝ)) volume :=
      hA.add (locallyIntegrable_const _)
    have hpos := caratheodoryFundMat_add_smul_one_nonneg (locallyIntegrable_neg_comp_neg hA) (-r)
      (neg_nonneg.mpr ht.le)
    have h1 := caratheodoryFundMat_neg_time hAr (-t)
    have h2 := caratheodoryFundMat_neg_time hA (-t)
    rw [neg_neg] at h1 h2
    have hfun : (fun s ↦ -(A (-s) + r • (1 : Matrix n n ℝ))) =
        fun s ↦ -A (-s) + (-r) • (1 : Matrix n n ℝ) := funext fun _ ↦ by simp [neg_smul, add_comm]
    rw [h1, hfun, hpos, ← h2, neg_mul_neg]

/-! ### Piecewise-Constant Exact Formulas -/
@[simp] theorem caratheodoryFundMat_const (M : Matrix n n ℝ) (t : ℝ) :
    caratheodoryFundMat (fun _ ↦ M) t = NormedSpace.exp (t • M) := by
  rw [caratheodoryFundMat_eq_dysonSeriesLeft continuous_const t, TauCeti.dysonSeriesLeft_const]
/-- **Piecewise-constant interval propagation step.** -/
theorem caratheodoryFundMat_piecewise_const_step {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) {a b : ℝ} (hab : a ≤ b) (M : Matrix n n ℝ)
    (hconst : ∀ s ∈ Set.Ioo a b, A s = M) :
    caratheodoryFundMat A b = NormedSpace.exp ((b - a) • M) * caratheodoryFundMat A a := by
  rw [show b = a + (b - a) by ring, caratheodoryFundMat_add hA a (b - a)]
  have hcongr : caratheodoryFundMat (fun u ↦ A (a + u)) (b - a) =
      caratheodoryFundMat (fun _ ↦ M) (b - a) := by
    refine caratheodoryFundMat_congr_ae ?_
    rw [Set.uIoc_of_le (sub_nonneg.mpr hab)]
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ b - a := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with u hu hne'
    exact hconst (a + u) ⟨by linarith [hu.1], by linarith [lt_of_le_of_ne hu.2 hne']⟩
  rw [hcongr, caratheodoryFundMat_const, add_sub_cancel_left]
theorem caratheodoryFundMat_two_piece_const {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hT : 0 ≤ T) (A₁ A₂ : Matrix n n ℝ) (h₁ : ∀ s ∈ Set.Ioo (0 : ℝ) (T / 2), A s = A₁)
    (h₂ : ∀ s ∈ Set.Ioo (T / 2) T, A s = A₂) :
    caratheodoryFundMat A T = NormedSpace.exp ((T / 2) • A₂) * NormedSpace.exp ((T / 2) • A₁) := by
  have h1 := caratheodoryFundMat_piecewise_const_step hA (by positivity : (0 : ℝ) ≤ T / 2) A₁ h₁
  rw [sub_zero, caratheodoryFundMat_zero, Matrix.mul_one] at h1
  rw [caratheodoryFundMat_piecewise_const_step hA (by linarith) A₂ h₂, h1,
    show T - T / 2 = T / 2 by ring]
theorem caratheodoryFundMat_three_piece_const {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume) {T : ℝ} (hT : 0 ≤ T) (A₁ A₂ A₃ : Matrix n n ℝ)
    (h₁ : ∀ s ∈ Set.Ioo (0 : ℝ) (T / 3), A s = A₁)
    (h₂ : ∀ s ∈ Set.Ioo (T / 3) (2 * T / 3), A s = A₂)
    (h₃ : ∀ s ∈ Set.Ioo (2 * T / 3) T, A s = A₃) :
    caratheodoryFundMat A T =
      NormedSpace.exp ((T / 3) • A₃) * NormedSpace.exp ((T / 3) • A₂) *
        NormedSpace.exp ((T / 3) • A₁) := by
  have h1 := caratheodoryFundMat_piecewise_const_step hA (by positivity : (0 : ℝ) ≤ T / 3) A₁ h₁
  rw [sub_zero, caratheodoryFundMat_zero, Matrix.mul_one] at h1
  rw [caratheodoryFundMat_piecewise_const_step hA (by linarith) A₃ h₃,
    caratheodoryFundMat_piecewise_const_step hA (by linarith) A₂ h₂, h1,
    show 2 * T / 3 - T / 3 = T / 3 by ring, show T - 2 * T / 3 = T / 3 by ring, Matrix.mul_assoc]

/-! ### Grönwall Bounds, Continuous Parameter Dependence, and Small-`T` Taylor Expansion -/
private lemma integrableOn_real_mul_continuousOn {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Set.Icc a b)) (hu : ContinuousOn u (Set.Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)
/-- **Grönwall norm bound for `ODE.caratheodoryFundMat`.** -/
theorem norm_caratheodoryFundMat_le {A : ℝ → Matrix n n ℝ} (hA : LocallyIntegrable A volume)
    {t : ℝ} (ht : 0 ≤ t) : ‖caratheodoryFundMat A t‖ ≤ Real.exp (∫ s in (0 : ℝ)..t, ‖A s‖) := by
  have hIntA : IntegrableOn A (Set.Icc 0 t) := hA.integrableOn_isCompact isCompact_Icc
  have hX_cont : ContinuousOn (fun τ ↦ ‖caratheodoryFundMat A τ‖) (Set.Icc 0 t) :=
    (continuous_caratheodoryFundMat hA).norm.continuousOn
  have hgr : ∀ τ ∈ Set.Icc 0 t,
      ‖caratheodoryFundMat A τ‖ ≤ 1 + ∫ s in (0 : ℝ)..τ, ‖A s‖ * ‖caratheodoryFundMat A s‖ := by
    intro τ hτ
    have hnorm_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
      (integrableOn_real_mul_continuousOn (hIntA.mono_set (Icc_subset_Icc_right hτ.2)).norm
        (hX_cont.mono (Icc_subset_Icc_right hτ.2)))
    rw [caratheodoryFundMat_eq_one_add_integral hA τ]
    have h1 := norm_add_le (1 : Matrix n n ℝ) (∫ s in (0 : ℝ)..τ, A s * caratheodoryFundMat A s)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le hτ.1
      (Eventually.of_forall fun s _ ↦ norm_mul_le (A s) (caratheodoryFundMat A s)) hnorm_int
    linarith [norm_one_matrix_le_one (n := n)]
  simpa only [one_mul] using le_mul_exp_integral_of_le_add_integral_mul_l1 hX_cont hIntA.norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hgr t ⟨ht, le_rfl⟩

/-- **Quantitative `L¹`-Grönwall stability bound for `ODE.caratheodoryFundMat`.** -/
theorem norm_caratheodoryFundMat_sub_le {A₁ A₂ : ℝ → Matrix n n ℝ}
    (hA₁ : LocallyIntegrable A₁ volume) (hA₂ : LocallyIntegrable A₂ volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖caratheodoryFundMat A₁ t - caratheodoryFundMat A₂ t‖ ≤
      Real.exp (∫ s in (0 : ℝ)..t, (‖A₁ s‖ + ‖A₂ s‖)) * ∫ s in (0 : ℝ)..t, ‖A₁ s - A₂ s‖ := by
  have hIntA₁ := hA₁.integrableOn_isCompact (isCompact_Icc (a := 0) (b := t))
  have hIntA₂ := hA₂.integrableOn_isCompact (isCompact_Icc (a := 0) (b := t))
  have hx₂ := (continuous_caratheodoryFundMat hA₂).continuousOn (s := Set.Icc 0 t)
  have hf₂ := integrableOn_mul_continuousOn_matrix hIntA₂ hx₂
  have hbound := norm_sub_le_of_eq_add_intervalIntegral
    (f₁ := fun s (X : Matrix n n ℝ) ↦ A₁ s * X) (f₂ := fun s (X : Matrix n n ℝ) ↦ A₂ s * X)
    (isCaratheodoryLipschitzOn_leftMul ht hIntA₁)
    (continuous_caratheodoryFundMat hA₁).continuousOn hx₂ hf₂
    (fun τ _ ↦ by rw [caratheodoryFundMat_zero]
                  exact caratheodoryFundMat_eq_one_add_integral hA₁ τ)
    (fun τ _ ↦ by rw [caratheodoryFundMat_zero]
                  exact caratheodoryFundMat_eq_one_add_integral hA₂ τ)
    t ⟨ht, le_rfl⟩
  rw [caratheodoryFundMat_zero, caratheodoryFundMat_zero, sub_self, norm_zero, zero_add] at hbound
  have hInt_n₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hIntA₁.norm
  have hInt_n₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hIntA₂.norm
  have hInt_diff := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hIntA₁.sub hIntA₂).norm
  have hInt_l := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    (((integrableOn_mul_continuousOn_matrix hIntA₁ hx₂).sub hf₂).norm)
  have hmono : (∫ s in (0 : ℝ)..t, ‖A₁ s * caratheodoryFundMat A₂ s -
      A₂ s * caratheodoryFundMat A₂ s‖) ≤
      Real.exp (∫ s in (0 : ℝ)..t, ‖A₂ s‖) * ∫ s in (0 : ℝ)..t, ‖A₁ s - A₂ s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict ht hInt_l (hInt_diff.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hX₂s : ‖caratheodoryFundMat A₂ s‖ ≤ Real.exp (∫ u in (0 : ℝ)..t, ‖A₂ u‖) :=
      (norm_caratheodoryFundMat_le hA₂ hs.1).trans (Real.exp_le_exp.mpr
        (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hInt_n₂))
    rw [← sub_mul, mul_comm (Real.exp _)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hX₂s (norm_nonneg _))
  calc ‖caratheodoryFundMat A₁ t - caratheodoryFundMat A₂ t‖
      ≤ (Real.exp (∫ s in (0 : ℝ)..t, ‖A₂ s‖) * ∫ s in (0 : ℝ)..t, ‖A₁ s - A₂ s‖) *
          Real.exp (∫ s in (0 : ℝ)..t, ‖A₁ s‖) :=
        hbound.trans (mul_le_mul_of_nonneg_right hmono (Real.exp_nonneg _))
    _ = Real.exp (∫ s in (0 : ℝ)..t, (‖A₁ s‖ + ‖A₂ s‖)) *
          ∫ s in (0 : ℝ)..t, ‖A₁ s - A₂ s‖ := by
        rw [intervalIntegral.integral_add hInt_n₁ hInt_n₂, Real.exp_add]; ring

/-- **Continuity of affine generator perturbations**
`m ↦ caratheodoryFundMat (fun s ↦ R s + m • L s) T` for locally integrable `R, L` and `T : ℝ`. -/
theorem continuous_caratheodoryFundMat_add_smul {R L : ℝ → Matrix n n ℝ}
    (hR : LocallyIntegrable R volume) (hL : LocallyIntegrable L volume) (T : ℝ) :
    Continuous (fun m : ℝ ↦ caratheodoryFundMat (fun s ↦ R s + m • L s) T) := by
  wlog hT : 0 ≤ T generalizing R L T
  · have hneg := this (locallyIntegrable_neg_comp_neg hR) (locallyIntegrable_neg_comp_neg hL)
      (-T) (by linarith)
    have heq : (fun m : ℝ ↦ caratheodoryFundMat (fun s ↦ R s + m • L s) T) =
        fun m : ℝ ↦ caratheodoryFundMat (fun s ↦ (-R (-s)) + m • (-L (-s))) (-T) := funext fun m ↦
      by
      have hrev := caratheodoryFundMat_neg_time (hR.add (hL.smul m)) (-T); rw [neg_neg] at hrev
      exact hrev.trans (congrArg (fun F ↦ caratheodoryFundMat F (-T))
        (funext fun _ ↦ by simp [smul_neg, add_comm]))
    rw [heq]; exact hneg
  rw [Metric.continuous_iff]; intro m₀ ε hε
  let A₀ : ℝ → Matrix n n ℝ := fun s ↦ R s + m₀ • L s
  have hA₀ : LocallyIntegrable A₀ volume := hR.add (hL.smul m₀)
  have hInt_A₀ := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (hA₀.integrableOn_isCompact isCompact_Icc).norm
  have hInt_L := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (hL.integrableOn_isCompact isCompact_Icc).norm
  let I_A₀ := ∫ s in (0 : ℝ)..T, ‖A₀ s‖; let I_L := ∫ s in (0 : ℝ)..T, ‖L s‖
  have hI_L_nn : 0 ≤ I_L := intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  let K : ℝ := Real.exp (2 * I_A₀ + I_L) * I_L + 1; have hK_pos : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK_pos), fun m hm ↦ ?_⟩
  rw [Real.dist_eq] at hm; have hm1 : |m - m₀| < 1 := hm.trans_le (min_le_left _ _)
  let A_m : ℝ → Matrix n n ℝ := fun s ↦ R s + m • L s
  have hA_m : LocallyIntegrable A_m volume := hR.add (hL.smul m)
  have hInt_Am := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (hA_m.integrableOn_isCompact isCompact_Icc).norm
  have hdiff : (∫ s in (0 : ℝ)..T, ‖A_m s - A₀ s‖) = |m - m₀| * I_L := by
    rw [show (fun s ↦ ‖A_m s - A₀ s‖) = fun s ↦ |m - m₀| * ‖L s‖ from funext fun s ↦ by
      rw [show A_m s - A₀ s = (m - m₀) • L s by simp only [A_m, A₀, sub_smul]; abel,
        norm_smul, Real.norm_eq_abs], intervalIntegral.integral_const_mul]
  have hsum_le : (∫ s in (0 : ℝ)..T, (‖A_m s‖ + ‖A₀ s‖)) ≤ 2 * I_A₀ + I_L := by
    have h1 : (∫ s in (0 : ℝ)..T, ‖A_m s‖) ≤ I_A₀ + I_L := by
      have h2 := intervalIntegral.integral_mono_ae_restrict hT hInt_Am (hInt_A₀.add hInt_L)
        (Eventually.of_forall fun s ↦ by
          dsimp only; rw [show A_m s = A₀ s + (m - m₀) • L s by simp only [A_m, A₀, sub_smul]; abel]
          exact (norm_add_le _ _).trans (by
            gcongr; rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) hm1.le))
      rwa [intervalIntegral.integral_add hInt_A₀ hInt_L] at h2
    rw [intervalIntegral.integral_add hInt_Am hInt_A₀]; linarith
  rw [dist_eq_norm]
  calc ‖caratheodoryFundMat A_m T - caratheodoryFundMat A₀ T‖
      ≤ Real.exp (∫ s in (0 : ℝ)..T, (‖A_m s‖ + ‖A₀ s‖)) * ∫ s in (0 : ℝ)..T, ‖A_m s - A₀ s‖ :=
        norm_caratheodoryFundMat_sub_le hA_m hA₀ hT
    _ ≤ Real.exp (2 * I_A₀ + I_L) * (|m - m₀| * I_L) := by
        rw [hdiff]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le)
          (mul_nonneg (abs_nonneg _) hI_L_nn)
    _ ≤ |m - m₀| * K := by
        have : Real.exp (2 * I_A₀ + I_L) * I_L ≤ K := by dsimp [K]; linarith
        nlinarith [abs_nonneg (m - m₀)]
    _ < (ε / K) * K := mul_lt_mul_of_pos_right (hm.trans_le (min_le_right _ _)) hK_pos
    _ = ε := div_mul_cancel₀ ε hK_pos.ne'

/-- **Quadratic small-`T` Taylor expansion** for `1`-periodic piecewise-continuous matrix paths. -/
theorem exists_norm_caratheodoryFundMat_smul_sub_le_sq {A : ℝ → Matrix n n ℝ}
    (hA : IsPiecewiseContinuousOnUnit A) (hper : Function.Periodic A 1) :
    ∃ C ≥ 0, ∀ T ∈ Set.Icc (0 : ℝ) 1,
      ‖caratheodoryFundMat (fun s ↦ T • A s) 1 - (1 + T • ∫ s in (0 : ℝ)..1, A s)‖ ≤ C * T ^ 2 := by
  obtain ⟨M, hM⟩ := hA.exists_norm_le_of_periodic hper
  let M' : ℝ := max M 0
  have hM' (s : ℝ) : ‖A s‖ ≤ M' := (hM s).trans (le_max_left _ _)
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hloc := hA.locallyIntegrable_of_periodic hper
  refine ⟨M' ^ 2 * Real.exp M', by positivity, fun T hT ↦ ?_⟩
  have hTloc : LocallyIntegrable (fun s ↦ T • A s) volume := hloc.smul T
  have hsub : caratheodoryFundMat (fun s ↦ T • A s) 1 - (1 + T • ∫ s in (0 : ℝ)..1, A s) =
      ∫ s in (0 : ℝ)..1, (T • A s) * (caratheodoryFundMat (fun u ↦ T • A u) s - 1) := by
    have hg1 := intervalIntegrable_mul_continuous hTloc (continuous_caratheodoryFundMat hTloc) 0 1
    have hg2 : IntervalIntegrable (fun s ↦ T • A s) volume 0 1 :=
      (hA.intervalIntegrable_of_periodic hper 0 1).smul T
    rw [caratheodoryFundMat_eq_one_add_integral hTloc 1, ← intervalIntegral.integral_smul,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hg1 hg2]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [mul_sub, mul_one]
  rw [hsub]
  have hdiff_s : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖caratheodoryFundMat (fun u ↦ T • A u) s - 1‖ ≤ T * M' * Real.exp M' := fun s hs ↦ by
    rw [show (1 : Matrix n n ℝ) = caratheodoryFundMat (fun _ ↦ 0) s by simp]
    have hst : ‖caratheodoryFundMat (fun u ↦ T • A u) s - caratheodoryFundMat (fun _ ↦ 0) s‖ ≤
        Real.exp (∫ u in (0 : ℝ)..s, ‖T • A u‖) * ∫ u in (0 : ℝ)..s, ‖T • A u‖ := by
      simpa only [norm_zero, add_zero, sub_zero] using
        norm_caratheodoryFundMat_sub_le hTloc (locallyIntegrable_const 0) hs.1.le
    have hInt_n := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le).mpr
      (hTloc.integrableOn_isCompact isCompact_Icc).norm
    have hInt_le : (∫ u in (0 : ℝ)..s, ‖T • A u‖) ≤ T * M' := by
      have h1 := intervalIntegral.integral_mono_ae_restrict hs.1.le hInt_n
        (intervalIntegrable_const (c := T * M')) (Eventually.of_forall fun u ↦ by
          dsimp only; rw [norm_smul, Real.norm_of_nonneg hT.1]
          exact mul_le_mul_of_nonneg_left (hM' u) hT.1)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1.trans (mul_le_of_le_one_left (mul_nonneg hT.1 hM'_nn) hs.2)
    calc ‖caratheodoryFundMat (fun u ↦ T • A u) s - caratheodoryFundMat (fun _ ↦ 0) s‖
        ≤ Real.exp (∫ u in (0 : ℝ)..s, ‖T • A u‖) * ∫ u in (0 : ℝ)..s, ‖T • A u‖ := hst
      _ ≤ Real.exp M' * (T * M') := mul_le_mul
          (Real.exp_le_exp.mpr (hInt_le.trans (mul_le_of_le_one_left hM'_nn hT.2))) hInt_le
          (intervalIntegral.integral_nonneg hs.1.le fun _ _ ↦ norm_nonneg _) (Real.exp_nonneg _)
      _ = T * M' * Real.exp M' := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun s hs ↦ ?_)
    (intervalIntegrable_const (c := M' ^ 2 * Real.exp M' * T ^ 2))).trans_eq (by simp)
  calc ‖(T • A s) * (caratheodoryFundMat (fun u ↦ T • A u) s - 1)‖
      ≤ ‖T • A s‖ * ‖caratheodoryFundMat (fun u ↦ T • A u) s - 1‖ := norm_mul_le _ _
    _ ≤ (T * M') * (T * M' * Real.exp M') := by
        rw [norm_smul, Real.norm_of_nonneg hT.1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hM' s) hT.1) (hdiff_s s hs) (norm_nonneg _)
          (mul_nonneg hT.1 hM'_nn)
    _ = M' ^ 2 * Real.exp M' * T ^ 2 := by ring

/-! ### Metzler Positivity for Nonnegative Times -/
omit [DecidableEq n] in
private lemma isEntrywiseNonneg_intervalIntegral {F : ℝ → Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b)
    (hnn : ∀ s ∈ Set.Icc a b, (F s).IsEntrywiseNonneg) : (∫ s in a..b, F s).IsEntrywiseNonneg := by
  let ev (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
    ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  intro i j
  rw [show (∫ s in a..b, F s) i j = ∫ s in a..b, F s i j from
    ((ev i j).intervalIntegral_comp_comm hF).symm]
  exact intervalIntegral.integral_nonneg hab fun s hs ↦ hnn s hs i j
private noncomputable def picardIter (B : ℝ → Matrix n n ℝ) : ℕ → ℝ → Matrix n n ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => fun τ ↦ 1 + ∫ s in (0 : ℝ)..τ, B s * picardIter B k s
/-- **Metzler positivity for Carathéodory fundamental matrices.** -/
theorem isEntrywiseNonneg_caratheodoryFundMat_of_isMetzler {A : ℝ → Matrix n n ℝ}
    (hA : LocallyIntegrable A volume)
    (hbdd : ∀ t : ℝ, 0 ≤ t → ∃ M : ℝ, ∀ s ∈ Set.Icc 0 t, ‖A s‖ ≤ M)
    (hMetz : ∀ s : ℝ, (A s).IsMetzler) {t : ℝ} (ht : 0 ≤ t) :
    (caratheodoryFundMat A t).IsEntrywiseNonneg := by
  obtain ⟨M, hM⟩ := hbdd t ht; let r : ℝ := max M 0; have hr_nn : 0 ≤ r := le_max_right M 0
  let B : ℝ → Matrix n n ℝ := fun s ↦ A s + r • (1 : Matrix n n ℝ)
  have hB_loc : LocallyIntegrable B volume := hA.add (locallyIntegrable_const _)
  have hIntB : IntegrableOn B (Set.Icc 0 t) := hB_loc.integrableOn_isCompact isCompact_Icc
  have hB_nn : ∀ s ∈ Set.Icc 0 t, (B s).IsEntrywiseNonneg := fun s hs i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hlo : -r ≤ A s i i := by
        linarith [(abs_le.mp ((abs_entry_le_norm (A s) i i).trans (hM s hs))).1, le_max_left M 0]
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith
    · simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero,
        add_zero]; exact hMetz s i j hij
  let L : ℝ := max (M + r) 0; have hL_nn : 0 ≤ L := le_max_right _ _
  have hB_le : ∀ s ∈ Set.Icc 0 t, ‖B s‖ ≤ L := fun s hs ↦
    ((norm_add_le _ _).trans (add_le_add (hM s hs) (by
      rw [norm_smul, Real.norm_of_nonneg hr_nn]
      exact mul_le_of_le_one_right hr_nn norm_one_matrix_le_one))).trans (le_max_left _ _)
  have hpic_cont : ∀ k : ℕ, ContinuousOn (picardIter B k) (Set.Icc 0 t) := fun k ↦ by
    induction k with
    | zero => exact continuousOn_const
    | succ k ih =>
      exact continuousOn_const.add (Set.uIcc_of_le ht ▸
        intervalIntegral.continuousOn_primitive_interval (by
          rw [Set.uIcc_of_le ht]; exact integrableOn_mul_continuousOn_matrix hIntB ih))
  have hpic_nn : ∀ k : ℕ, ∀ τ ∈ Set.Icc 0 t, (picardIter B k τ).IsEntrywiseNonneg := fun k ↦ by
    induction k with
    | zero => intro _ _; exact Matrix.isEntrywiseNonneg_one
    | succ k ih =>
      intro τ hτ
      have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        ((integrableOn_mul_continuousOn_matrix hIntB (hpic_cont k)).mono_set
          (Icc_subset_Icc_right hτ.2))
      exact Matrix.isEntrywiseNonneg_one.add (isEntrywiseNonneg_intervalIntegral hτ.1 hint
        fun s hs ↦ (hB_nn s ⟨hs.1, hs.2.trans hτ.2⟩).mul (ih s ⟨hs.1, hs.2.trans hτ.2⟩))
  have hdiff_cont : ContinuousOn (fun s ↦ (1 : Matrix n n ℝ) - caratheodoryFundMat B s)
      (Set.Icc 0 t) := continuousOn_const.sub (continuous_caratheodoryFundMat hB_loc).continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiff_cont; let D' : ℝ := max D 0
  have hbound : ∀ k : ℕ, ∀ τ ∈ Set.Icc 0 t,
      ‖picardIter B k τ - caratheodoryFundMat B τ‖ ≤
        D' * (L * τ) ^ k / (k.factorial : ℝ) := fun k ↦ by
    induction k with
    | zero =>
      intro τ hτ
      simpa only [picardIter, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] using
        (hD τ hτ).trans (le_max_left D 0)
    | succ k ih =>
      intro τ hτ
      have hint1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        ((integrableOn_mul_continuousOn_matrix hIntB (hpic_cont k)).mono_set
          (Icc_subset_Icc_right hτ.2))
      have hint2 :=
        intervalIntegrable_mul_continuous hB_loc (continuous_caratheodoryFundMat hB_loc) 0 τ
      rw [picardIter, caratheodoryFundMat_eq_one_add_integral hB_loc τ, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hint1 hint2]
      have hdom : IntervalIntegrable (fun s ↦ L * (D' * (L * s) ^ k / (k.factorial : ℝ)))
          volume 0 τ := Continuous.intervalIntegrable (by fun_prop) _ _
      refine (intervalIntegral.norm_integral_le_of_norm_le hτ.1
        (Eventually.of_forall fun s hs ↦ ?_) hdom).trans_eq ?_
      · have hs_icc : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2.trans hτ.2⟩
        rw [← Matrix.mul_sub]
        exact (norm_mul_le _ _).trans (mul_le_mul (hB_le s hs_icc) (ih s hs_icc)
          (norm_nonneg _) hL_nn)
      · have hpull : (∫ s in (0 : ℝ)..τ, L * (D' * (L * s) ^ k / (k.factorial : ℝ))) =
            D' * L ^ (k + 1) / (k.factorial : ℝ) * ∫ s in (0 : ℝ)..τ, s ^ k := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; rw [mul_pow, pow_succ]; ring
        rw [hpull, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ,
          mul_pow]; push_cast; field_simp
  have htend : Filter.Tendsto (fun k : ℕ ↦ picardIter B k t) atTop
      (𝓝 (caratheodoryFundMat B t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun k : ℕ ↦ D' * ((L * t) ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop (L * t)).const_mul D'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ norm_nonneg _) (fun k ↦ by rw [← mul_div_assoc]; exact hbound k t ⟨ht, le_rfl⟩)
  have hB_nn_t : (caratheodoryFundMat B t).IsEntrywiseNonneg :=
    Matrix.isEntrywiseNonneg_of_tendsto
      (by convert htend; exact (Matrix.linftyOpTopologicalSpace_eq n n ℝ).symm)
      (Eventually.of_forall fun k ↦ hpic_nn k t ⟨ht, le_rfl⟩)
  rw [show caratheodoryFundMat A t = Real.exp (-(r * t)) • caratheodoryFundMat B t by
    rw [show caratheodoryFundMat B t = Real.exp (r * t) • caratheodoryFundMat A t from
      caratheodoryFundMat_add_smul_one hA r t, smul_smul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_smul]]
  exact hB_nn_t.smul (Real.exp_pos _).le
theorem IsPiecewiseContinuousOnUnit.isEntrywiseNonneg_caratheodoryFundMat_of_periodic
    {A : ℝ → Matrix n n ℝ} (hA : IsPiecewiseContinuousOnUnit A) (hper : Function.Periodic A 1)
    (hMetz : ∀ s : ℝ, (A s).IsMetzler) {t : ℝ} (ht : 0 ≤ t) :
    (caratheodoryFundMat A t).IsEntrywiseNonneg := by
  obtain ⟨M, hM⟩ := hA.exists_norm_le_of_periodic hper
  exact isEntrywiseNonneg_caratheodoryFundMat_of_isMetzler (hA.locallyIntegrable_of_periodic hper)
    (fun _ _ ↦ ⟨M, fun s _ ↦ hM s⟩) hMetz ht

/-! ### 3. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

/-- First seasonal `2 × 2` Metzler generator `![![-2, 1], ![0, -1]]`. -/
def twoSeasonMetzlerGen₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -2 else 1) else (if j = 0 then 0 else -1)
/-- Second seasonal `2 × 2` Metzler generator `![![-1, 0], ![3, -4]]`. -/
def twoSeasonMetzlerGen₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 0) else (if j = 0 then 3 else -4)
/-- Discontinuous `1`-periodic two-season `Fin 2` Metzler path. -/
noncomputable def twoSeasonMetzlerPath : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  twoPiecePeriodic twoSeasonMetzlerGen₁ twoSeasonMetzlerGen₂

/-- Concrete `[Nontrivial]` witness: discontinuous `1`-periodic two-season `Fin 2` Metzler path
verifying `IsPiecewiseContinuousOnUnit`, exact two-piece monodromy, and entrywise nonnegativity. -/
theorem twoSeasonMetzlerPath_witness :
    IsPiecewiseContinuousOnUnit twoSeasonMetzlerPath ∧ Function.Periodic twoSeasonMetzlerPath 1 ∧
      ¬ Continuous twoSeasonMetzlerPath ∧ (∀ t : ℝ, (twoSeasonMetzlerPath t).IsMetzler) ∧
      caratheodoryFundMat twoSeasonMetzlerPath 1 =
        NormedSpace.exp ((1 / 2 : ℝ) • twoSeasonMetzlerGen₂) *
          NormedSpace.exp ((1 / 2 : ℝ) • twoSeasonMetzlerGen₁) ∧
      ∀ t : ℝ, 0 ≤ t → (caratheodoryFundMat twoSeasonMetzlerPath t).IsEntrywiseNonneg := by
  have hpc := isPiecewiseContinuousOnUnit_twoPiecePeriodic twoSeasonMetzlerGen₁ twoSeasonMetzlerGen₂
  have hper := periodic_twoPiecePeriodic twoSeasonMetzlerGen₁ twoSeasonMetzlerGen₂
  have hnot_cont : ¬ Continuous twoSeasonMetzlerPath := fun hcont ↦ by
    have hlimR : Filter.Tendsto twoSeasonMetzlerPath (𝓝[>] (1 / 2 : ℝ))
        (𝓝 twoSeasonMetzlerGen₂) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
      exact (twoPiecePeriodic_of_mem_Ico_second _ _ ⟨hs.1.le, hs.2⟩).symm)
    have hlimL : Filter.Tendsto twoSeasonMetzlerPath (𝓝[<] (1 / 2 : ℝ))
        (𝓝 twoSeasonMetzlerGen₁) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      exact (twoPiecePeriodic_of_mem_Ico_first _ _ ⟨hs.1.le, hs.2⟩).symm)
    have h1 := tendsto_nhds_unique (hcont.continuousAt.mono_left nhdsWithin_le_nhds) hlimL
    have h2 := tendsto_nhds_unique (hcont.continuousAt.mono_left nhdsWithin_le_nhds) hlimR
    have heq12 := congrFun (congrFun (h1.symm.trans h2) 0) 0
    norm_num [twoSeasonMetzlerGen₁, twoSeasonMetzlerGen₂] at heq12
  have hMetz : ∀ t : ℝ, (twoSeasonMetzlerPath t).IsMetzler := fun t i j hij ↦ by
    dsimp only [twoSeasonMetzlerPath, twoPiecePeriodic]; split_ifs
    · fin_cases i <;> fin_cases j <;> simp [twoSeasonMetzlerGen₁] at hij ⊢
    · fin_cases i <;> fin_cases j <;> simp [twoSeasonMetzlerGen₂] at hij ⊢
  exact ⟨hpc, hper, hnot_cont, hMetz,
    caratheodoryFundMat_two_piece_const (hpc.locallyIntegrable_of_periodic hper) zero_le_one _ _
      (fun _ hs ↦ twoPiecePeriodic_of_mem_Ico_first _ _ ⟨hs.1.le, hs.2⟩)
      (fun _ hs ↦ twoPiecePeriodic_of_mem_Ico_second _ _ ⟨hs.1.le, hs.2⟩),
    fun t ht ↦ hpc.isEntrywiseNonneg_caratheodoryFundMat_of_periodic hper hMetz ht⟩

/-- Sharpness witness: constant non-Metzler `Fin 2` nilpotent shear matrix `![![0, -1], ![0, 0]]`
whose unit-time fundamental matrix has `(0, 1)` entry `-1 < 0`. -/
theorem exists_not_isMetzler_caratheodoryFundMat_apply_neg_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, ¬ A.IsMetzler ∧ caratheodoryFundMat (fun _ ↦ A) 1 0 1 < 0 ∧
        ¬ (caratheodoryFundMat (fun _ ↦ A) 1).IsEntrywiseNonneg := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else 0
  have hnotM : ¬ N.IsMetzler := fun h ↦ by
    have h01 : (0 : ℝ) ≤ -1 := by simpa [N] using h 0 1 (by decide)
    linarith
  have hN2 : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, pow_two, Matrix.mul_apply]
  have hNpow : ∀ k : ℕ, 2 ≤ k → N ^ k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [pow_add, hN2, Matrix.zero_mul]
  have hexpN : caratheodoryFundMat (fun _ ↦ N) 1 = 1 + N := by
    rw [caratheodoryFundMat_const, one_smul, NormedSpace.exp_eq_tsum ℝ]; dsimp only
    rw [tsum_eq_sum (s := {0, 1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hNpow k (by omega), smul_zero]]; simp
  have h01 : caratheodoryFundMat (fun _ ↦ N) 1 0 1 = -1 := by rw [hexpN]; simp [N]
  exact ⟨N, hnotM, by linarith, fun h ↦ by linarith [h 0 1]⟩

end CaratheodoryFundMat
end ODE
