module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Harder–Narasimhan Filtrations for Arakelov Degree Functionals

This module defines Harder–Narasimhan filtrations (`Submodule.HarderNarasimhanFiltration`) for
supermodular Arakelov degree functionals `d : Submodule K V → ℝ` over a division ring `K`, proves
polygon upper-envelope dominance (`HarderNarasimhanFiltration.le_sum_finrank_inf_mul_slope`),
identifies the initial step and initial slope with `Submodule.maximalDestabilizing` and
`Submodule.maximalArakelovSlope`, and establishes existence and uniqueness
(`Submodule.harderNarasimhanFiltration`, `Submodule.harderNarasimhanFiltration_unique`,
`Submodule.instUniqueHarderNarasimhanFiltration`) on every finite-dimensional vector space `V`.

## Main declarations

* `Submodule.HarderNarasimhanFiltration`, `Submodule.HarderNarasimhanFiltration.ext`,
  `Submodule.HarderNarasimhanFiltration.slope`, `Submodule.HarderNarasimhanFiltration.length_pos`,
  `Submodule.HarderNarasimhanFiltration.quotientArakelovSlope_succ_lt`.
* `Submodule.HarderNarasimhanFiltration.le_sum_finrank_inf_mul_slope`: Harder–Narasimhan polygon
  upper-envelope dominance.
* `Submodule.HarderNarasimhanFiltration.step_one_eq_maximalDestabilizing`,
  `Submodule.HarderNarasimhanFiltration.slope_zero_eq_maximalArakelovSlope`: characterization of
  the initial step and slope.
* `Submodule.harderNarasimhanFiltration`, `Submodule.harderNarasimhanFiltration_unique`,
  `Submodule.instUniqueHarderNarasimhanFiltration`: canonical existence and uniqueness of the
  Harder–Narasimhan filtration.
-/

public section

namespace Submodule

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-! ### Existence, Uniqueness, and Polygon Dominance of the Harder–Narasimhan Filtration -/

/-- A *Harder–Narasimhan filtration* of `V` with respect to `d : Submodule K V → ℝ` is a strictly
increasing flag `⊥ = E_0 < E_1 < ⋯ < E_m = ⊤` whose successive quotients `E_{i+1} / E_i` are
slope-semistable for the induced quotient functional and have strictly decreasing slopes. -/
structure HarderNarasimhanFiltration (d : Submodule K V → ℝ) where
  /-- Number of steps in the filtration (`0` when `V` is trivial). -/
  length : ℕ
  /-- The submodules `E_0, …, E_length` forming the flag. -/
  step : Fin (length + 1) → Submodule K V
  /-- The filtration starts at `⊥`. -/
  step_zero : step 0 = ⊥
  /-- The filtration ends at `⊤`. -/
  step_last : step (Fin.last length) = ⊤
  /-- The filtration steps are strictly increasing. -/
  strictMono : StrictMono step
  /-- Each successive quotient `E_{i+1} / E_i` is slope-semistable in `V ⧸ E_i`. -/
  semistable_quotient : ∀ i : Fin length,
    IsSlopeSemistable (quotientArakelovDegree d (step i.castSucc))
      ((step i.succ).map (step i.castSucc).mkQ)
  /-- The successive quotient slopes strictly decrease. -/
  strictAnti_slope : StrictAnti (fun i : Fin length ↦
    quotientArakelovSlope d (step i.castSucc) (step i.succ))

namespace HarderNarasimhanFiltration

/-- Two Harder–Narasimhan filtrations with equal length and equal steps are equal. -/
@[ext (iff := false)]
theorem ext {d : Submodule K V → ℝ} {F₁ F₂ : HarderNarasimhanFiltration d}
    (hlen : F₁.length = F₂.length)
    (hstep : ∀ i : Fin (F₁.length + 1), F₁.step i = F₂.step (i.cast (congrArg (· + 1) hlen))) :
    F₁ = F₂ := by
  cases F₁; cases F₂; cases hlen; congr 1; exact funext hstep

/-- The `i`-th successive quotient slope of a Harder–Narasimhan filtration `F`. -/
noncomputable def slope {d : Submodule K V → ℝ} (F : HarderNarasimhanFiltration d)
    (i : Fin F.length) : ℝ :=
  quotientArakelovSlope d (F.step i.castSucc) (F.step i.succ)

/-- Definitional unfolding of `Submodule.HarderNarasimhanFiltration.slope`. -/
theorem slope_def {d : Submodule K V → ℝ} (F : HarderNarasimhanFiltration d)
    (i : Fin F.length) :
    F.slope i = quotientArakelovSlope d (F.step i.castSucc) (F.step i.succ) := by rfl

/-- When `V` is nontrivial, every Harder–Narasimhan filtration has positive length. -/
theorem length_pos [Nontrivial V] {d : Submodule K V → ℝ} (F : HarderNarasimhanFiltration d) :
    0 < F.length := by
  by_contra h
  have hlast : (Fin.last F.length : Fin (F.length + 1)) = 0 := by
    ext; simp [Nat.eq_zero_of_not_pos h]
  exact top_ne_bot (F.step_last.symm.trans ((congrArg F.step hlast).trans F.step_zero))

/-- Strict slope concavity: consecutive quotient slopes of a Harder–Narasimhan filtration strictly
decrease (`F.slope ⟨i + 1, hi⟩ < F.slope ⟨i, ...⟩`). -/
theorem quotientArakelovSlope_succ_lt {d : Submodule K V → ℝ} (F : HarderNarasimhanFiltration d)
    {i : ℕ} (hi : i + 1 < F.length) :
    quotientArakelovSlope d (F.step ⟨i + 1, Nat.lt_succ_of_lt hi⟩)
        (F.step ⟨i + 2, Nat.succ_lt_succ hi⟩) <
      quotientArakelovSlope d (F.step ⟨i, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hi)⟩)
        (F.step ⟨i + 1, Nat.lt_succ_of_lt hi⟩) :=
  F.strictAnti_slope (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin F.length) < ⟨i + 1, hi⟩ from
    Nat.lt_succ_self i)

end HarderNarasimhanFiltration

private lemma map_mkQ_ne_bot_iff {E W : Submodule K V} (hEW : E ≤ W) :
    W.map E.mkQ ≠ ⊥ ↔ E < W := by
  rw [ne_eq, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
  exact ⟨fun h ↦ lt_of_le_of_ne hEW fun hEq ↦ h hEq.symm.le, fun hlt hle ↦ hlt.not_ge hle⟩

private lemma map_mkQ_strictMono {E A B : Submodule K V} (hEA : E ≤ A) (hAB : A < B) :
    A.map E.mkQ < B.map E.mkQ := by
  refine lt_of_le_of_ne (Submodule.map_mono hAB.le) fun hEq ↦ hAB.ne ?_
  simpa only [Submodule.comap_map_mkQ, sup_eq_right.mpr hEA, sup_eq_right.mpr (hEA.trans hAB.le)]
    using congrArg (Submodule.comap E.mkQ) hEq

section HarderNarasimhanProofs

variable [FiniteDimensional K V]

private lemma finrank_pos_of_ne_bot {U : Submodule K V} (hU : U ≠ ⊥) :
    0 < (Module.finrank K U : ℝ) := by exact_mod_cast Submodule.one_le_finrank_iff.mpr hU

private lemma finrank_sub_pos_of_lt {U W : Submodule K V} (hUW : U < W) :
    0 < (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) :=
  sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hUW)

private lemma finrank_mul_arakelovSlope_eq (d : Submodule K V → ℝ) {U : Submodule K V}
    (hU : U ≠ ⊥) : (Module.finrank K U : ℝ) * arakelovSlope d U = d U := by
  rw [arakelovSlope_def]
  exact mul_div_cancel₀ (d U) (finrank_pos_of_ne_bot hU).ne'

private lemma finrank_sub_mul_quotientArakelovSlope_eq (d : Submodule K V → ℝ)
    {U W : Submodule K V} (hUW : U < W) :
    ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) * quotientArakelovSlope d U W =
      d W - d U := by
  rw [quotientArakelovSlope_def]
  exact mul_div_cancel₀ (d W - d U) (finrank_sub_pos_of_lt hUW).ne'

private lemma finrank_map_mkQ_cast {E W : Submodule K V} (hEW : E ≤ W) :
    (Module.finrank K (W.map E.mkQ) : ℝ) = (Module.finrank K W : ℝ) - (Module.finrank K E : ℝ) := by
  let f : W →ₗ[K] V ⧸ E := E.mkQ.comp W.subtype
  have hker_map : (LinearMap.ker f).map W.subtype = E := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hyE, hyx⟩ ↦ hyx ▸ hyE, fun hxE ↦ ⟨⟨x, hEW hxE⟩, hxE, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq W (LinearMap.ker f), hker_map] at hrn
  exact eq_sub_of_add_eq (by exact_mod_cast hrn)

private lemma sum_fin_succ_sub_castSucc : ∀ n (g : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by have := g 0; simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [sum_fin_succ_sub_castSucc n (fun j ↦ g j.castSucc)]
    simp [Fin.succ_last, Fin.castSucc_zero]

private lemma quotientArakelovSlope_quotientArakelovDegree_map (d : Submodule K V → ℝ)
    {E A B : Submodule K V} (hEA : E ≤ A) (hEB : E ≤ B) :
    quotientArakelovSlope (quotientArakelovDegree d E) (A.map E.mkQ) (B.map E.mkQ) =
      quotientArakelovSlope d A B := by
  simp only [quotientArakelovSlope_def, quotientArakelovDegree_map_mkQ d hEA,
    quotientArakelovDegree_map_mkQ d hEB, finrank_map_mkQ_cast hEA, finrank_map_mkQ_cast hEB]
  congr 1 <;> ring

private lemma isSlopeSemistable_quotient_iff {d : Submodule K V → ℝ} {E W : Submodule K V}
    (hEW : E < W) :
    IsSlopeSemistable (quotientArakelovDegree d E) (W.map E.mkQ) ↔
      ∀ F : Submodule K V, E < F → F ≤ W →
        quotientArakelovSlope d E F ≤ quotientArakelovSlope d E W := by
  rw [isSlopeSemistable_iff]
  refine ⟨fun ⟨_, hss⟩ F hEF hFW ↦ ?_,
    fun h ↦ ⟨(map_mkQ_ne_bot_iff hEW.le).mpr hEW, fun Q hQ hQW ↦ ?_⟩⟩
  · simpa only [arakelovSlope_quotientArakelovDegree_map d hEF,
      arakelovSlope_quotientArakelovDegree_map d hEW] using
      hss (F.map E.mkQ) ((map_mkQ_ne_bot_iff hEF.le).mpr hEF) (Submodule.map_mono hFW)
  · have hQ_eq : (Q.comap E.mkQ).map E.mkQ = Q :=
      Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])
    have hEF : E < Q.comap E.mkQ :=
      (map_mkQ_ne_bot_iff (Submodule.le_comap_mkQ E Q)).mp (hQ_eq.symm ▸ hQ)
    have hFW : Q.comap E.mkQ ≤ W := by
      simpa only [Submodule.comap_map_mkQ, sup_eq_right.mpr hEW.le] using
        Submodule.comap_mono (f := E.mkQ) hQW
    rw [← hQ_eq, arakelovSlope_quotientArakelovDegree_map d hEF,
      arakelovSlope_quotientArakelovDegree_map d hEW]
    exact h _ hEF hFW

private lemma isSlopeSemistable_doubleQuotient_iff {d : Submodule K V → ℝ}
    {E A B : Submodule K V} (hEA : E ≤ A) (hAB : A < B) :
    IsSlopeSemistable (quotientArakelovDegree (quotientArakelovDegree d E) (A.map E.mkQ))
      ((B.map E.mkQ).map (A.map E.mkQ).mkQ) ↔
      IsSlopeSemistable (quotientArakelovDegree d A) (B.map A.mkQ) := by
  have hEB : E ≤ B := hEA.trans hAB.le
  rw [isSlopeSemistable_quotient_iff (map_mkQ_strictMono hEA hAB),
    isSlopeSemistable_quotient_iff hAB]
  refine ⟨fun h F hAF hFB ↦ ?_, fun h Q hAQ hQB ↦ ?_⟩
  · simpa only [quotientArakelovSlope_quotientArakelovDegree_map d hEA (hEA.trans hAF.le),
      quotientArakelovSlope_quotientArakelovDegree_map d hEA hEB] using
      h (F.map E.mkQ) (map_mkQ_strictMono hEA hAF) (Submodule.map_mono hFB)
  · set C := Q.comap E.mkQ
    have hQ_eq : C.map E.mkQ = Q := Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])
    have hAC : A < C := by
      have hc : (A.map E.mkQ).comap E.mkQ < C :=
        (Submodule.comapMkQOrderEmbedding E).lt_iff_lt.mpr hAQ
      rwa [Submodule.comap_map_mkQ, sup_eq_right.mpr hEA] at hc
    have hCB : C ≤ B := by
      simpa only [Submodule.comap_map_mkQ, sup_eq_right.mpr hEB] using
        Submodule.comap_mono (f := E.mkQ) hQB
    rw [← hQ_eq,
      quotientArakelovSlope_quotientArakelovDegree_map d hEA (Submodule.le_comap_mkQ E Q),
      quotientArakelovSlope_quotientArakelovDegree_map d hEA hEB]
    exact h C hAC hCB

private lemma deg_inf_step_sub_le {d : Submodule K V → ℝ} [IsArakelovDegree d]
    (F : HarderNarasimhanFiltration d) (U : Submodule K V) (i : Fin F.length) :
    d (U ⊓ F.step i.succ) - d (U ⊓ F.step i.castSucc) ≤
      ((Module.finrank K (U ⊓ F.step i.succ : Submodule K V) : ℝ) -
        (Module.finrank K (U ⊓ F.step i.castSucc : Submodule K V) : ℝ)) * F.slope i := by
  set E₀ := F.step i.castSucc
  set E₁ := F.step i.succ
  have hlt : E₀ < E₁ := F.strictMono i.castSucc_lt_succ
  have hinf_eq : (U ⊓ E₁) ⊓ E₀ = U ⊓ E₀ := by rw [inf_assoc, inf_eq_right.mpr hlt.le]
  set S : Submodule K V := (U ⊓ E₁) ⊔ E₀
  have hsm : d (U ⊓ E₁) + d E₀ ≤ d (U ⊓ E₀) + d S := by
    simpa only [hinf_eq, S] using IsArakelovDegree.supermodular (d := d) (U ⊓ E₁) E₀
  have hrk : (Module.finrank K S : ℝ) + (Module.finrank K (U ⊓ E₀ : Submodule K V) : ℝ) =
      (Module.finrank K (U ⊓ E₁ : Submodule K V) : ℝ) + (Module.finrank K E₀ : ℝ) := by
    have hnat := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ E₁) E₀
    rw [hinf_eq] at hnat; exact_mod_cast hnat
  rcases eq_or_lt_of_le (le_sup_right : E₀ ≤ S) with hEq | hE₀S_lt
  · have hEq' : S = E₀ := hEq.symm; rw [hEq'] at hsm hrk
    have hrk_sub : (Module.finrank K (U ⊓ E₁ : Submodule K V) : ℝ) -
        (Module.finrank K (U ⊓ E₀ : Submodule K V) : ℝ) = 0 := by linarith
    rw [hrk_sub, zero_mul]; linarith
  · have hq_le := (isSlopeSemistable_quotient_iff hlt).mp (F.semistable_quotient i) S hE₀S_lt
      (sup_le inf_le_right hlt.le)
    have hdS : d S - d E₀ ≤ ((Module.finrank K S : ℝ) - (Module.finrank K E₀ : ℝ)) * F.slope i := by
      have hmul := mul_le_mul_of_nonneg_left hq_le (finrank_sub_pos_of_lt hE₀S_lt).le
      rwa [finrank_sub_mul_quotientArakelovSlope_eq d hE₀S_lt] at hmul
    have hrk_eq : ((Module.finrank K S : ℝ) - (Module.finrank K E₀ : ℝ)) * F.slope i =
        ((Module.finrank K (U ⊓ E₁ : Submodule K V) : ℝ) -
          (Module.finrank K (U ⊓ E₀ : Submodule K V) : ℝ)) * F.slope i := by congr 1; linarith
    linarith

/-- **Harder–Narasimhan polygon upper-envelope dominance**: for every submodule `U ≤ V`,
`d U ≤ ∑ i, (finrank (U ⊓ E_{i+1}) - finrank (U ⊓ E_i)) * F.slope i`. -/
theorem HarderNarasimhanFiltration.le_sum_finrank_inf_mul_slope {d : Submodule K V → ℝ}
    [IsArakelovDegree d] (F : HarderNarasimhanFiltration d) (U : Submodule K V) :
    d U ≤ ∑ i : Fin F.length,
      ((Module.finrank K (U ⊓ F.step i.succ : Submodule K V) : ℝ) -
        (Module.finrank K (U ⊓ F.step i.castSucc : Submodule K V) : ℝ)) * F.slope i := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ deg_inf_step_sub_le F U i
  have hlhs := sum_fin_succ_sub_castSucc F.length (fun k ↦ d (U ⊓ F.step k))
  rw [F.step_last, inf_top_eq, F.step_zero, inf_bot_eq,
    IsArakelovDegree.map_bot (d := d), sub_zero] at hlhs
  linarith

/-- When `V` is nontrivial, the first nontrivial step `F.step ⟨1, ...⟩` of any Harder–Narasimhan
filtration equals `maximalDestabilizing d top_ne_bot`. -/
theorem HarderNarasimhanFiltration.step_one_eq_maximalDestabilizing [Nontrivial V]
    {d : Submodule K V → ℝ} [IsArakelovDegree d] (F : HarderNarasimhanFiltration d) :
    F.step ⟨1, Nat.succ_lt_succ F.length_pos⟩ =
      maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥) := by
  set E₁ := F.step ⟨1, Nat.succ_lt_succ F.length_pos⟩
  set i₀ : Fin F.length := ⟨0, F.length_pos⟩
  have h0_eq : F.step i₀.castSucc = ⊥ := F.step_zero
  have h1_eq : F.step i₀.succ = E₁ := by rfl
  have hE₁_ne : E₁ ≠ ⊥ := (h0_eq ▸ F.strictMono i₀.castSucc_lt_succ).ne'
  have hμ₀ : F.slope i₀ = arakelovSlope d E₁ := by
    rw [HarderNarasimhanFiltration.slope_def, h0_eq, h1_eq, quotientArakelovSlope_bot_left]
  have hdom (U : Submodule K V) (hU : U ≠ ⊥) :
      arakelovSlope d U ≤ F.slope i₀ ∧ (arakelovSlope d U = F.slope i₀ → U ≤ E₁) := by
    have hpoly := F.le_sum_finrank_inf_mul_slope U
    let w : Fin F.length → ℝ := fun i ↦
      (Module.finrank K (U ⊓ F.step i.succ : Submodule K V) : ℝ) -
        (Module.finrank K (U ⊓ F.step i.castSucc : Submodule K V) : ℝ)
    have hw_nonneg (i : Fin F.length) : 0 ≤ w i := by
      refine sub_nonneg.mpr ?_
      exact_mod_cast Submodule.finrank_mono
        (inf_le_inf_left U (F.strictMono i.castSucc_lt_succ).le)
    have hw_sum : ∑ i : Fin F.length, w i = (Module.finrank K U : ℝ) := by
      have h := sum_fin_succ_sub_castSucc F.length
        (fun k ↦ (Module.finrank K (U ⊓ F.step k : Submodule K V) : ℝ))
      rwa [F.step_last, inf_top_eq, F.step_zero, inf_bot_eq, finrank_bot, Nat.cast_zero, sub_zero]
        at h
    have hterm_le (i : Fin F.length) : w i * F.slope i ≤ w i * F.slope i₀ :=
      (eq_or_lt_of_le (show i₀ ≤ i from Nat.zero_le i.1)).elim (fun h ↦ h ▸ le_rfl) fun hi_pos ↦
        mul_le_mul_of_nonneg_left (F.strictAnti_slope hi_pos).le (hw_nonneg i)
    have hsum_ub : ∑ i : Fin F.length, w i * F.slope i₀ = (Module.finrank K U : ℝ) * F.slope i₀ :=
      (Finset.sum_mul _ _ _).symm.trans (congrArg (· * F.slope i₀) hw_sum)
    have hd_le : (Module.finrank K U : ℝ) * arakelovSlope d U ≤
        (Module.finrank K U : ℝ) * F.slope i₀ := by
      rw [finrank_mul_arakelovSlope_eq d hU]
      exact hpoly.trans ((Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq hsum_ub)
    refine ⟨le_of_mul_le_mul_left hd_le (finrank_pos_of_ne_bot hU), fun hslope_eq ↦ ?_⟩
    have hsum_eq : ∑ i : Fin F.length, w i * F.slope i = ∑ i : Fin F.length, w i * F.slope i₀ :=
      le_antisymm (Finset.sum_le_sum fun i _ ↦ hterm_le i)
        (hsum_ub.trans_le (by rw [← hslope_eq, finrank_mul_arakelovSlope_eq d hU]; exact hpoly))
    have hall_eq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm_le i).mp hsum_eq
    have hw0_eq : w i₀ = (Module.finrank K U : ℝ) := by
      rw [← hw_sum]; symm
      refine Finset.sum_eq_single i₀ (fun i _ hi_ne ↦ ?_) fun h ↦ (h (Finset.mem_univ _)).elim
      have hi : i₀ < i := lt_of_le_of_ne (show i₀ ≤ i from Nat.zero_le i.1) hi_ne.symm
      have heq := hall_eq i (Finset.mem_univ i)
      exact (mul_eq_zero.mp (by linarith : w i * (F.slope i - F.slope i₀) = 0)).resolve_right
        (sub_ne_zero.mpr (F.strictAnti_slope hi).ne)
    have hrk_inf : Module.finrank K (U ⊓ E₁ : Submodule K V) = Module.finrank K U := by
      have h0 : w i₀ = (Module.finrank K (U ⊓ E₁ : Submodule K V) : ℝ) := by
        dsimp only [w]; rw [h0_eq, h1_eq, inf_bot_eq, finrank_bot, Nat.cast_zero, sub_zero]
      exact_mod_cast h0.symm.trans hw0_eq
    exact (eq_of_le_of_not_lt inf_le_left fun hlt ↦
      (Submodule.finrank_lt_finrank_of_lt hlt).ne hrk_inf) ▸ (inf_le_right : U ⊓ E₁ ≤ E₁)
  have hmax_eq : maximalArakelovSlope d ⊤ = arakelovSlope d E₁ := by
    rw [maximalArakelovSlope_def]
    exact le_antisymm (csSup_le ⟨_, ⟨E₁, ⟨hE₁_ne, le_top⟩, rfl⟩⟩
        (by rintro _ ⟨U, ⟨hU, _⟩, rfl⟩; exact hμ₀ ▸ (hdom U hU).1))
      (maximalArakelovSlope_def d ⊤ ▸ arakelovSlope_le_maximalArakelovSlope hE₁_ne le_top)
  exact (maximalDestabilizing_eq top_ne_bot hE₁_ne le_top hmax_eq.symm
    fun U hU _ hU_eq ↦ (hdom U hU).2 (by rw [hU_eq, hmax_eq, hμ₀])).symm

/-- When `V` is nontrivial, the initial quotient slope `F.slope ⟨0, ...⟩` of any Harder–Narasimhan
filtration equals `maximalArakelovSlope d ⊤`. -/
@[simp, grind =]
theorem HarderNarasimhanFiltration.slope_zero_eq_maximalArakelovSlope [Nontrivial V]
    {d : Submodule K V → ℝ} [IsArakelovDegree d] (F : HarderNarasimhanFiltration d) :
    F.slope ⟨0, F.length_pos⟩ = maximalArakelovSlope d ⊤ := by
  have h0 : F.step (⟨0, F.length_pos⟩ : Fin F.length).castSucc = ⊥ := F.step_zero
  have h1 : F.step (⟨0, F.length_pos⟩ : Fin F.length).succ =
      maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥) :=
    F.step_one_eq_maximalDestabilizing
  rw [HarderNarasimhanFiltration.slope_def, h0, h1, quotientArakelovSlope_bot_left,
    arakelovSlope_maximalDestabilizing]

private noncomputable def hnZero (d : Submodule K V → ℝ) (hbot : (⊤ : Submodule K V) = ⊥) :
    HarderNarasimhanFiltration d where
  length := 0
  step _ := ⊥
  step_zero := by rfl
  step_last := hbot.symm
  strictMono i j hij := by omega
  semistable_quotient := Fin.elim0
  strictAnti_slope i := Fin.elim0 i

private noncomputable def hnCons {d : Submodule K V → ℝ} [IsArakelovDegree d] {E₁ : Submodule K V}
    (hE₁_pos : ⊥ < E₁) (hE₁_ss : IsSlopeSemistable d E₁)
    (FQ : HarderNarasimhanFiltration (quotientArakelovDegree d E₁))
    (hhead_lt : ∀ h0 : 0 < FQ.length,
      quotientArakelovSlope d E₁ ((FQ.step ⟨1, Nat.succ_lt_succ h0⟩).comap E₁.mkQ) <
        arakelovSlope d E₁) :
    HarderNarasimhanFiltration d where
  length := FQ.length + 1
  step := Fin.cons ⊥ (fun j : Fin (FQ.length + 1) ↦ (FQ.step j).comap E₁.mkQ)
  step_zero := by rfl
  step_last := by
    change (FQ.step (Fin.last FQ.length)).comap E₁.mkQ = ⊤; rw [FQ.step_last, Submodule.comap_top]
  strictMono a b := by
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro hab
    · exact (lt_irrefl _ hab).elim
    · exact hE₁_pos.trans_le (Submodule.le_comap_mkQ E₁ _)
    · exact (Fin.not_lt_zero _ hab).elim
    · exact (Submodule.comapMkQOrderEmbedding E₁).lt_iff_lt.mpr
        (FQ.strictMono (Fin.succ_lt_succ_iff.mp hab))
  semistable_quotient := Fin.cases
    (by
      change IsSlopeSemistable (quotientArakelovDegree d ⊥)
        (((FQ.step 0).comap E₁.mkQ).map (⊥ : Submodule K V).mkQ)
      rw [FQ.step_zero, Submodule.comap_bot, Submodule.ker_mkQ,
        isSlopeSemistable_quotient_iff hE₁_pos]
      intro F hF_pos hFE₁
      rw [quotientArakelovSlope_bot_left, quotientArakelovSlope_bot_left]
      exact (isSlopeSemistable_iff.mp hE₁_ss).2 F hF_pos.ne' hFE₁)
    fun j ↦ by
      set A := (FQ.step j.castSucc).comap E₁.mkQ; set B := (FQ.step j.succ).comap E₁.mkQ
      change IsSlopeSemistable (quotientArakelovDegree d A) (B.map A.mkQ)
      have hAB : A < B :=
        (Submodule.comapMkQOrderEmbedding E₁).lt_iff_lt.mpr (FQ.strictMono j.castSucc_lt_succ)
      rw [← isSlopeSemistable_doubleQuotient_iff (Submodule.le_comap_mkQ E₁ _) hAB,
        Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ]),
        Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])]
      exact FQ.semistable_quotient j
  strictAnti_slope := by
    let s : Fin (FQ.length + 2) → Submodule K V :=
      Fin.cons ⊥ (fun j : Fin (FQ.length + 1) ↦ (FQ.step j).comap E₁.mkQ)
    have h0 : quotientArakelovSlope d (s (0 : Fin (FQ.length + 1)).castSucc)
        (s (0 : Fin (FQ.length + 1)).succ) = arakelovSlope d E₁ := by
      change quotientArakelovSlope d ⊥ ((FQ.step 0).comap E₁.mkQ) = arakelovSlope d E₁
      rw [FQ.step_zero, Submodule.comap_bot, Submodule.ker_mkQ, quotientArakelovSlope_bot_left]
    have hsucc (j : Fin FQ.length) :
        quotientArakelovSlope d (s j.succ.castSucc) (s j.succ.succ) = FQ.slope j := by
      rw [Fin.castSucc_succ]
      change quotientArakelovSlope d ((FQ.step j.castSucc).comap E₁.mkQ)
        ((FQ.step j.succ).comap E₁.mkQ) = FQ.slope j
      rw [← quotientArakelovSlope_quotientArakelovDegree_map d
          (Submodule.le_comap_mkQ E₁ _) (Submodule.le_comap_mkQ E₁ _),
        Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ]),
        Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ]),
        HarderNarasimhanFiltration.slope_def]
    intro a b hab
    change quotientArakelovSlope d (s b.castSucc) (s b.succ) <
      quotientArakelovSlope d (s a.castSucc) (s a.succ)
    revert hab
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro hab
    · exact (lt_irrefl _ hab).elim
    · rw [h0, hsucc j]
      have hlen_pos : 0 < FQ.length := Nat.zero_lt_of_lt j.isLt
      let j₀ : Fin FQ.length := ⟨0, hlen_pos⟩
      have hj₀_slope : FQ.slope j₀ < arakelovSlope d E₁ := by
        have hstep0 : FQ.step j₀.castSucc = ⊥ := FQ.step_zero
        have hlt1 : E₁ < (FQ.step ⟨1, Nat.succ_lt_succ hlen_pos⟩).comap E₁.mkQ := by
          have hc := (Submodule.comapMkQOrderEmbedding E₁).lt_iff_lt.mpr
            (FQ.strictMono (show (0 : Fin (FQ.length + 1)) < ⟨1, Nat.succ_lt_succ hlen_pos⟩ from
              Nat.zero_lt_one))
          simpa [FQ.step_zero, Submodule.comap_bot, Submodule.ker_mkQ] using hc
        have hmap1 : ((FQ.step ⟨1, Nat.succ_lt_succ hlen_pos⟩).comap E₁.mkQ).map E₁.mkQ =
            FQ.step j₀.succ :=
          Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])
        rw [HarderNarasimhanFiltration.slope_def, hstep0, quotientArakelovSlope_bot_left,
          ← hmap1, arakelovSlope_quotientArakelovDegree_map d hlt1]
        exact hhead_lt hlen_pos
      exact (eq_or_lt_of_le (show j₀ ≤ j from Nat.zero_le j.1)).elim
        (fun hEq ↦ hEq ▸ hj₀_slope) fun hlt_j ↦ (FQ.strictAnti_slope hlt_j).trans hj₀_slope
    · exact (Fin.not_lt_zero _ hab).elim
    · rw [hsucc i, hsucc j]; exact FQ.strictAnti_slope (Fin.succ_lt_succ_iff.mp hab)

private noncomputable def hnTailAux {d : Submodule K V → ℝ} {l : ℕ} {E₁ : Submodule K V}
    (step : Fin (l + 2) → Submodule K V) (h1 : step 1 = E₁)
    (hlast : step (Fin.last (l + 1)) = ⊤) (hmono : StrictMono step)
    (hss : ∀ i : Fin (l + 1),
      IsSlopeSemistable (quotientArakelovDegree d (step i.castSucc))
        ((step i.succ).map (step i.castSucc).mkQ))
    (hanti : StrictAnti (fun i : Fin (l + 1) ↦
      quotientArakelovSlope d (step i.castSucc) (step i.succ))) :
    HarderNarasimhanFiltration (quotientArakelovDegree d E₁) where
  length := l
  step j := (step j.succ).map E₁.mkQ
  step_zero := by rw [Fin.succ_zero_eq_one, h1, Submodule.mkQ_map_self]
  step_last := by rw [Fin.succ_last, hlast, Submodule.map_top, Submodule.range_mkQ]
  strictMono a b hab := map_mkQ_strictMono
    (h1 ▸ hmono.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le a)))
    (hmono (Fin.succ_lt_succ_iff.mpr hab))
  semistable_quotient j := by
    change IsSlopeSemistable
      (quotientArakelovDegree (quotientArakelovDegree d E₁) ((step j.castSucc.succ).map E₁.mkQ))
      (((step j.succ.succ).map E₁.mkQ).map ((step j.castSucc.succ).map E₁.mkQ).mkQ)
    rw [← Fin.castSucc_succ]
    have hEA : E₁ ≤ step j.succ.castSucc :=
      h1 ▸ hmono.monotone (show (1 : Fin (l + 2)) ≤ j.succ.castSucc from Nat.le_add_left 1 j.1)
    exact (isSlopeSemistable_doubleQuotient_iff hEA (hmono j.succ.castSucc_lt_succ)).mpr
      (hss j.succ)
  strictAnti_slope := by
    have hsl (j : Fin l) :
        quotientArakelovSlope (quotientArakelovDegree d E₁)
          ((step j.castSucc.succ).map E₁.mkQ) ((step j.succ.succ).map E₁.mkQ) =
          quotientArakelovSlope d (step j.succ.castSucc) (step j.succ.succ) := by
      rw [← Fin.castSucc_succ]
      exact quotientArakelovSlope_quotientArakelovDegree_map d
        (h1 ▸ hmono.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le j.castSucc)))
        (h1 ▸ hmono.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le j.succ)))
    intro a b hab; dsimp only; rw [hsl a, hsl b]; exact hanti (Fin.succ_lt_succ_iff.mpr hab)

end HarderNarasimhanProofs

end DivisionRing

section ExistenceAndUniqueness

universe u v

private noncomputable def harderNarasimhanFiltrationAux {K : Type u} [DivisionRing K] :
    ∀ (n : ℕ) (W : Type v) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (d : Submodule K W → ℝ) [IsArakelovDegree d],
      Module.finrank K W = n → HarderNarasimhanFiltration d :=
  fun n ↦ Nat.strongRecOn n fun m ih W _ _ _ d _ hn ↦ by
    by_cases hbot : (⊤ : Submodule K W) = ⊥
    · exact hnZero d hbot
    · let E₁ := maximalDestabilizing d hbot
      have hE₁_ne : E₁ ≠ ⊥ := maximalDestabilizing_ne_bot d hbot
      have hrk_add : Module.finrank K (W ⧸ E₁) + Module.finrank K E₁ = m :=
        hn ▸ Submodule.finrank_quotient_add_finrank E₁
      have hrk_pos : 1 ≤ Module.finrank K E₁ := Submodule.one_le_finrank_iff.mpr hE₁_ne
      let FQ := ih (Module.finrank K (W ⧸ E₁)) (by omega) (W ⧸ E₁)
        (quotientArakelovDegree d E₁) rfl
      refine hnCons (bot_lt_iff_ne_bot.mpr hE₁_ne)
        (isSlopeSemistable_maximalDestabilizing d hbot) FQ fun h0 ↦ ?_
      have hc := (Submodule.comapMkQOrderEmbedding E₁).lt_iff_lt.mpr
        (FQ.strictMono (show (0 : Fin (FQ.length + 1)) < ⟨1, Nat.succ_lt_succ h0⟩ from
          Nat.zero_lt_one))
      exact quotientArakelovSlope_maximalDestabilizing_lt hbot
        (by simpa [FQ.step_zero, Submodule.comap_bot, Submodule.ker_mkQ] using hc) le_top

/-- **Existence of the Harder–Narasimhan filtration**: every finite-dimensional vector space `V`
over a division ring `K` equipped with an Arakelov degree functional `d` admits a
Harder–Narasimhan filtration. -/
noncomputable def harderNarasimhanFiltration {K : Type u} {V : Type v} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (d : Submodule K V → ℝ)
    [IsArakelovDegree d] : HarderNarasimhanFiltration d :=
  harderNarasimhanFiltrationAux (Module.finrank K V) V d rfl

private lemma harderNarasimhanFiltration_unique_aux {K : Type u} [DivisionRing K] (n : ℕ) :
    ∀ (W : Type v) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (d : Submodule K W → ℝ) [IsArakelovDegree d],
      Module.finrank K W = n → ∀ F₁ F₂ : HarderNarasimhanFiltration d, F₁ = F₂ := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro W instG instM instFD d instDeg hn F₁ F₂
    by_cases hbot : (⊤ : Submodule K W) = ⊥
    · have hlen_zero (F : HarderNarasimhanFiltration d) : F.length = 0 := by
        by_contra hne
        have hlt := F.strictMono
          (show (0 : Fin (F.length + 1)) < Fin.last F.length from Nat.pos_of_ne_zero hne)
        rw [F.step_zero, F.step_last, hbot] at hlt; exact lt_irrefl _ hlt
      have h1 := hlen_zero F₁; have h2 := hlen_zero F₂
      refine HarderNarasimhanFiltration.ext (h1.trans h2.symm) fun i ↦ ?_
      rw [show i.cast (congrArg (· + 1) (h1.trans h2.symm)) = 0 from Fin.ext (by simp; omega),
        show i = 0 from Fin.ext (by omega), F₁.step_zero, F₂.step_zero]
    · have : Nontrivial W := by
        obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hbot)
        exact ⟨⟨x, 0, by simpa using hx⟩⟩
      set E₁ := maximalDestabilizing d (top_ne_bot : (⊤ : Submodule K W) ≠ ⊥)
      have hrk_add : Module.finrank K (W ⧸ E₁) + Module.finrank K E₁ = m :=
        hn ▸ Submodule.finrank_quotient_add_finrank E₁
      have hrk_pos : 1 ≤ Module.finrank K E₁ :=
        Submodule.one_le_finrank_iff.mpr (maximalDestabilizing_ne_bot d top_ne_bot)
      have hm1 := F₁.length_pos; have hm2 := F₂.length_pos
      have hs1 := F₁.step_one_eq_maximalDestabilizing
      have hs2 := F₂.step_one_eq_maximalDestabilizing
      rcases F₁ with ⟨_ | l₁, step₁, h0₁, hlast₁, hmono₁, hss₁, hanti₁⟩
      · exact (Nat.lt_irrefl 0 hm1).elim
      rcases F₂ with ⟨_ | l₂, step₂, h0₂, hlast₂, hmono₂, hss₂, hanti₂⟩
      · exact (Nat.lt_irrefl 0 hm2).elim
      have hs1' : step₁ 1 = E₁ := hs1; have hs2' : step₂ 1 = E₁ := hs2
      have htail : hnTailAux step₁ hs1' hlast₁ hmono₁ hss₁ hanti₁ =
          hnTailAux step₂ hs2' hlast₂ hmono₂ hss₂ hanti₂ :=
        ih (Module.finrank K (W ⧸ E₁)) (by omega) (W ⧸ E₁) (quotientArakelovDegree d E₁) rfl _ _
      have hl : l₁ = l₂ := congrArg HarderNarasimhanFiltration.length htail
      subst hl
      refine HarderNarasimhanFiltration.ext rfl
        (Fin.cases (h0₁.trans h0₂.symm) fun j : Fin (l₁ + 1) ↦ ?_)
      have hmap : (step₁ j.succ).map E₁.mkQ = (step₂ j.succ).map E₁.mkQ := by
        have hstep : ∀ T : HarderNarasimhanFiltration (quotientArakelovDegree d E₁),
            T = hnTailAux step₂ hs2' hlast₂ hmono₂ hss₂ hanti₂ →
              ∀ hT : T.length = l₁,
                T.step (j.cast (congrArg (· + 1) hT.symm)) = (step₂ j.succ).map E₁.mkQ := by
          rintro _ rfl _; rfl
        exact hstep _ htail rfl
      have hE_le1 : E₁ ≤ step₁ j.succ :=
        hs1' ▸ hmono₁.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))
      have hE_le2 : E₁ ≤ step₂ j.succ :=
        hs2' ▸ hmono₂.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))
      simpa only [Submodule.comap_map_mkQ, sup_eq_right.mpr hE_le1, sup_eq_right.mpr hE_le2,
        Fin.cast_refl, id_eq] using congrArg (Submodule.comap E₁.mkQ) hmap

/-- **Uniqueness of the Harder–Narasimhan filtration**: any two Harder–Narasimhan filtrations of a
finite-dimensional vector space `V` with respect to an Arakelov degree functional `d` coincide. -/
theorem harderNarasimhanFiltration_unique {K : Type u} {V : Type v} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {d : Submodule K V → ℝ}
    [IsArakelovDegree d] (F₁ F₂ : HarderNarasimhanFiltration d) : F₁ = F₂ :=
  harderNarasimhanFiltration_unique_aux (Module.finrank K V) V d rfl F₁ F₂

/-- Canonical existence and uniqueness instance for the Harder–Narasimhan filtration. -/
noncomputable instance instUniqueHarderNarasimhanFiltration {K : Type u} {V : Type v}
    [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (d : Submodule K V → ℝ)
    [IsArakelovDegree d] : Unique (HarderNarasimhanFiltration d) where
  default := harderNarasimhanFiltration d
  uniq F := harderNarasimhanFiltration_unique F (harderNarasimhanFiltration d)

end ExistenceAndUniqueness

end Submodule
