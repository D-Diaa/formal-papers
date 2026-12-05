module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.AdelicBundle

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bost's Evaluation-Filtration Slope Inequalities and Line-Bundle Twist Equivariance

This module develops the combinatorial and linear-algebraic core of J.-B. Bost's evaluation-method
slope inequalities (Duke Math. J. 82 (1996), 21–70, §3–§4, Proposition 4.3) for supermodular
Arakelov degree functionals `Submodule.IsArakelovDegree` over a division ring `K`: line-bundle
rank-shift twists (`Submodule.rankShiftDegree`) and their slope/Harder–Narasimhan invariance,
evaluation-map kernel pullbacks (`Submodule.bostPullbackFiltration`,
`Submodule.bostSubspacePullbackFiltration`) with rank-drop bounds, Abel summation by parts and
Bost's weighted filtration slope inequalities (`Submodule.bostFiltrationBound`,
`Submodule.bostWeightedSum_le`), and concrete sharpness/strictness/monotonicity witnesses over `ℚ²`.

## Main declarations

* `Submodule.rankShiftDegree`, `Submodule.isArakelovDegree_rankShiftDegree`,
  `Submodule.rankShiftDegree_arakelovSlope`, `Submodule.rankShiftDegree_maximalArakelovSlope`,
  `Submodule.rankShiftDegree_isSlopeSemistable_iff`, `Submodule.rankShiftDegree_isSlopeStable_iff`,
  `Submodule.rankShiftDegree_maximalDestabilizing`,
  `Submodule.rankShiftDegree_harderNarasimhanFiltration_step`,
  `Submodule.rankShiftDegree_harderNarasimhanFiltration_slope`.
* `Submodule.bostPullbackFiltration`, `Submodule.bostSubspacePullbackFiltration`,
  `Submodule.arakelovDegree_le_bostFiltration`,
  `Submodule.bostSubspacePullbackFiltration_finrank_sub_le`.
* `Submodule.bostAbelSum_init_eq`, `Submodule.bostFiltrationBound`, `Submodule.bostWeightedSum_le`,
  `Submodule.bostWeightedSum_zero_init_le`, `Submodule.bostWeightedSum_ascending_antitone_le`,
  `Submodule.bostSubspacePullbackFiltration_weighted_le_max_zero`,
  `Submodule.bostWeightedSum_eq_iff`.
* `Submodule.bostRatFinTwo_rankShiftDegree_adelicTwist_eq`,
  `Submodule.bostRatFinTwo_subspaceBoost_nondestabilizing_lt`,
  `Submodule.bostRatFinTwo_adelicTwist_diagonal_lt`,
  `Submodule.bostRatFinTwo_not_monotone_counterexample`.
-/

@[expose] public section

namespace Submodule

/-! ### 1. Line-Bundle Rank-Shift Twist `rankShiftDegree` and Stability Invariance -/
section RankShiftTwist
variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
/-- The *line-bundle rank-shifted degree functional* `U ↦ deg U + c * finrank K U`, modeling the
Arakelov degree of the tensor twist `Ē ⊗ L̄` by a metrized line bundle of degree `c`. -/
noncomputable def rankShiftDegree (deg : Submodule K E → ℝ) (c : ℝ) (U : Submodule K E) : ℝ :=
  deg U + c * (Module.finrank K U : ℝ)

/-- Definitional unfolding of `Submodule.rankShiftDegree`. -/
theorem rankShiftDegree_def (deg : Submodule K E → ℝ) (c : ℝ) (U : Submodule K E) :
    rankShiftDegree deg c U = deg U + c * (Module.finrank K U : ℝ) := by rfl

/-- For an Arakelov degree functional `deg`, the rank-shifted functional vanishes on `⊥`. -/
@[simp, grind =] theorem rankShiftDegree_bot {deg : Submodule K E → ℝ} [IsArakelovDegree deg]
    (c : ℝ) : rankShiftDegree deg c ⊥ = 0 := by
  simp [rankShiftDegree, IsArakelovDegree.map_bot (d := deg)]

/-- Shifting `deg` by `0` acts as the identity on degree functionals. -/
@[simp, grind =] theorem rankShiftDegree_zero (deg : Submodule K E → ℝ) :
    rankShiftDegree deg 0 = deg := by
  ext U
  simp [rankShiftDegree]

/-- Successive rank shifts compose additively (`(deg_[c₁])_[c₂] = deg_[c₁ + c₂]`). -/
@[simp, grind =] theorem rankShiftDegree_add (deg : Submodule K E → ℝ) (c₁ c₂ : ℝ) :
    rankShiftDegree (rankShiftDegree deg c₁) c₂ = rankShiftDegree deg (c₁ + c₂) := by
  ext U
  simp only [rankShiftDegree]
  ring

/-- Shifting by `c` and then by `-c` recovers `deg`. -/
theorem rankShiftDegree_neg_cancel (deg : Submodule K E → ℝ) (c : ℝ) :
    rankShiftDegree (rankShiftDegree deg c) (-c) = deg := by
  rw [rankShiftDegree_add, add_neg_cancel, rankShiftDegree_zero]

/-- `rankShiftDegree deg c` agrees with `subspaceBoostDegree deg ⊤ c` on every submodule `U`. -/
theorem rankShiftDegree_eq_subspaceBoostDegree_top (deg : Submodule K E → ℝ) (c : ℝ)
    (U : Submodule K E) : rankShiftDegree deg c U = subspaceBoostDegree deg ⊤ c U := by
  rw [rankShiftDegree_def, subspaceBoostDegree_def, inf_top_eq]

private lemma finrank_pos_of_ne_bot_aux [FiniteDimensional K E] {U : Submodule K E} (hU : U ≠ ⊥) :
    0 < (Module.finrank K U : ℝ) := by exact_mod_cast Submodule.one_le_finrank_iff.mpr hU

private lemma finrank_sub_pos_of_lt_aux [FiniteDimensional K E] {U W : Submodule K E}
    (hUW : U < W) : 0 < (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) :=
  sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hUW)

private lemma finrank_mul_arakelovSlope_eq_aux [FiniteDimensional K E]
    (deg : Submodule K E → ℝ) {U : Submodule K E} (hU : U ≠ ⊥) :
    (Module.finrank K U : ℝ) * arakelovSlope deg U = deg U := by
  rw [arakelovSlope_def]
  exact mul_div_cancel₀ (deg U) (finrank_pos_of_ne_bot_aux hU).ne'

private lemma finrank_map_mkQ_add_finrank_aux [FiniteDimensional K E] {A W : Submodule K E}
    (hAW : A ≤ W) : Module.finrank K (W.map A.mkQ) + Module.finrank K A = Module.finrank K W := by
  let f : W →ₗ[K] E ⧸ A := A.mkQ.comp W.subtype
  have hker_map : (LinearMap.ker f).map W.subtype = A := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hyA, hyx⟩ ↦ hyx ▸ hyA, fun hxA ↦ ⟨⟨x, hAW hxA⟩, hxA, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rwa [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq W (LinearMap.ker f), hker_map] at hrn

/-- Twisting an Arakelov degree functional `deg` on a finite-dimensional space `E` by any real
parameter `c : ℝ` (positive, zero, or negative) yields an Arakelov degree functional. -/
theorem isArakelovDegree_rankShiftDegree {deg : Submodule K E → ℝ} [FiniteDimensional K E]
    [IsArakelovDegree deg] (c : ℝ) : IsArakelovDegree (rankShiftDegree deg c) where
  map_bot := rankShiftDegree_bot c
  supermodular U W := by
    have hrk : (Module.finrank K (U ⊔ W : Submodule K E) : ℝ) +
        (Module.finrank K (U ⊓ W : Submodule K E) : ℝ) =
        (Module.finrank K U : ℝ) + (Module.finrank K W : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U W
    have hmul := congrArg (c * ·) hrk
    have hsm := IsArakelovDegree.supermodular (d := deg) U W
    simp only [rankShiftDegree, mul_add] at hmul ⊢
    linarith
  finite_ge b := by
    let M : ℝ := max 0 (c * (Module.finrank K E : ℝ))
    refine (IsArakelovDegree.finite_ge (d := deg) (b - M)).subset fun U hU ↦ ?_
    have hrk_le : (Module.finrank K U : ℝ) ≤ (Module.finrank K E : ℝ) := by
      exact_mod_cast Submodule.finrank_le U
    have hterm_le : c * (Module.finrank K U : ℝ) ≤ M :=
      (le_total 0 c).elim
        (fun hc ↦ (mul_le_mul_of_nonneg_left hrk_le hc).trans (le_max_right _ _))
        (fun hc ↦ (mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg _)).trans (le_max_left _ _))
    simp only [Set.mem_ofPred_eq, rankShiftDegree] at hU ⊢
    linarith

local instance instIsArakelovDegreeRankShift {deg : Submodule K E → ℝ} [FiniteDimensional K E]
    [IsArakelovDegree deg] (c : ℝ) : IsArakelovDegree (rankShiftDegree deg c) :=
  isArakelovDegree_rankShiftDegree c

/-- Equivalence of `IsArakelovDegree` under line-bundle rank shifts of arbitrary sign. -/
@[simp, grind =] theorem rankShiftDegree_isArakelovDegree_iff {deg : Submodule K E → ℝ}
    [FiniteDimensional K E] (c : ℝ) :
    IsArakelovDegree (rankShiftDegree deg c) ↔ IsArakelovDegree deg :=
  ⟨fun h ↦ by
    have hneg := @isArakelovDegree_rankShiftDegree K E _ _ _ (rankShiftDegree deg c) _ h (-c)
    rwa [rankShiftDegree_neg_cancel] at hneg, fun _ ↦ isArakelovDegree_rankShiftDegree c⟩

/-- On every nonzero subspace `U`, `rankShiftDegree deg c` translates `arakelovSlope` by `+ c`. -/
theorem rankShiftDegree_arakelovSlope (deg : Submodule K E → ℝ) [FiniteDimensional K E] (c : ℝ)
    {U : Submodule K E} (hU : U ≠ ⊥) :
    arakelovSlope (rankShiftDegree deg c) U = arakelovSlope deg U + c := by
  rw [arakelovSlope_def, arakelovSlope_def, rankShiftDegree_def, add_div,
    mul_div_cancel_right₀ c (finrank_pos_of_ne_bot_aux hU).ne']

/-- On nested subspaces `U < W`, `rankShiftDegree deg c` shifts `quotientArakelovSlope` by `+ c`. -/
theorem rankShiftDegree_quotientArakelovSlope (deg : Submodule K E → ℝ) [FiniteDimensional K E]
    (c : ℝ) {U W : Submodule K E} (hUW : U < W) :
    quotientArakelovSlope (rankShiftDegree deg c) U W = quotientArakelovSlope deg U W + c := by
  rw [quotientArakelovSlope_def, quotientArakelovSlope_def, rankShiftDegree_def,
    rankShiftDegree_def]
  have hnum : deg W + c * (Module.finrank K W : ℝ) - (deg U + c * (Module.finrank K U : ℝ)) =
      (deg W - deg U) + c * ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) := by ring
  rw [hnum, add_div, mul_div_cancel_right₀ c (finrank_sub_pos_of_lt_aux hUW).ne']

/-- `quotientArakelovDegree` commutes with `rankShiftDegree` on every quotient space `E ⧸ A`. -/
@[simp, grind =] theorem rankShiftDegree_quotientArakelovDegree (deg : Submodule K E → ℝ)
    [FiniteDimensional K E] (c : ℝ) (A : Submodule K E) :
    quotientArakelovDegree (rankShiftDegree deg c) A =
      rankShiftDegree (quotientArakelovDegree deg A) c := by
  ext Q
  have hmap : (Q.comap A.mkQ).map A.mkQ = Q :=
    Submodule.map_comap_eq_self (by simp [Submodule.range_mkQ])
  have hrk_nat := finrank_map_mkQ_add_finrank_aux (Submodule.le_comap_mkQ A Q)
  rw [hmap] at hrk_nat
  have hrk : (Module.finrank K Q : ℝ) =
      (Module.finrank K (Q.comap A.mkQ) : ℝ) - (Module.finrank K A : ℝ) :=
    eq_sub_of_add_eq (by exact_mod_cast hrk_nat)
  simp only [quotientArakelovDegree_def, rankShiftDegree_def, hrk]
  ring

/-- On `W ≠ ⊥`, `rankShiftDegree deg c` shifts `maximalArakelovSlope` by `+ c`. -/
theorem rankShiftDegree_maximalArakelovSlope {deg : Submodule K E → ℝ} [FiniteDimensional K E]
    [IsArakelovDegree deg] (c : ℝ) {W : Submodule K E} (hW : W ≠ ⊥) :
    maximalArakelovSlope (rankShiftDegree deg c) W = maximalArakelovSlope deg W + c := by
  have hle_gen : ∀ (d : Submodule K E → ℝ) [IsArakelovDegree d] (t : ℝ),
      maximalArakelovSlope d W + t ≤ maximalArakelovSlope (rankShiftDegree d t) W := fun d _ t ↦ by
    obtain ⟨U₀, hU₀_ne, hU₀_le, hU₀_eq⟩ := exists_arakelovSlope_eq_maximalArakelovSlope (d := d) hW
    rw [← hU₀_eq, ← rankShiftDegree_arakelovSlope d t hU₀_ne]
    exact arakelovSlope_le_maximalArakelovSlope hU₀_ne hU₀_le
  refine le_antisymm ?_ (hle_gen deg c)
  have hrev := hle_gen (rankShiftDegree deg c) (-c)
  rw [rankShiftDegree_neg_cancel] at hrev
  linarith

/-- Twisting `deg` by `-maximalArakelovSlope deg W` normalizes `maximalArakelovSlope` on `W ≠ ⊥`
to `0`. -/
@[simp, grind =] theorem rankShiftDegree_normalize_maximalArakelovSlope {deg : Submodule K E → ℝ}
    [FiniteDimensional K E] [IsArakelovDegree deg] {W : Submodule K E} (hW : W ≠ ⊥) :
    maximalArakelovSlope (rankShiftDegree deg (-maximalArakelovSlope deg W)) W = 0 := by
  rw [rankShiftDegree_maximalArakelovSlope (-maximalArakelovSlope deg W) hW, add_neg_cancel]

/-- Slope-semistability is invariant under `rankShiftDegree`. -/
theorem rankShiftDegree_isSlopeSemistable_iff {deg : Submodule K E → ℝ} [FiniteDimensional K E]
    (c : ℝ) {W : Submodule K E} :
    IsSlopeSemistable (rankShiftDegree deg c) W ↔ IsSlopeSemistable deg W := by
  rw [isSlopeSemistable_iff, isSlopeSemistable_iff]
  refine and_congr_right fun hW ↦ forall_congr' fun U ↦ imp_congr_right fun hU ↦
    imp_congr_right fun _ ↦ ?_
  rw [rankShiftDegree_arakelovSlope deg c hU, rankShiftDegree_arakelovSlope deg c hW,
    add_le_add_iff_right]

/-- Slope-stability is invariant under `rankShiftDegree`. -/
theorem rankShiftDegree_isSlopeStable_iff {deg : Submodule K E → ℝ} [FiniteDimensional K E]
    (c : ℝ) {W : Submodule K E} :
    IsSlopeStable (rankShiftDegree deg c) W ↔ IsSlopeStable deg W := by
  rw [isSlopeStable_iff, isSlopeStable_iff]
  refine and_congr_right fun hW ↦ forall_congr' fun U ↦ imp_congr_right fun hU ↦
    imp_congr_right fun _ ↦ ?_
  rw [rankShiftDegree_arakelovSlope deg c hU, rankShiftDegree_arakelovSlope deg c hW,
    add_lt_add_iff_right]

/-- The maximal destabilizing subspace of `W ≠ ⊥` is invariant under `rankShiftDegree`. -/
@[simp, grind =] theorem rankShiftDegree_maximalDestabilizing {deg : Submodule K E → ℝ}
    [FiniteDimensional K E] [IsArakelovDegree deg] (c : ℝ) {W : Submodule K E} (hW : W ≠ ⊥) :
    maximalDestabilizing (rankShiftDegree deg c) hW = maximalDestabilizing deg hW := by
  refine maximalDestabilizing_eq hW (maximalDestabilizing_ne_bot deg hW)
    (maximalDestabilizing_le deg hW) ?_ fun U hU hUW hslope ↦ ?_
  · rw [rankShiftDegree_arakelovSlope deg c (maximalDestabilizing_ne_bot deg hW),
      arakelovSlope_maximalDestabilizing, rankShiftDegree_maximalArakelovSlope c hW]
  · rw [rankShiftDegree_arakelovSlope deg c hU,
      rankShiftDegree_maximalArakelovSlope c hW] at hslope
    exact le_maximalDestabilizing_of_arakelovSlope_eq hW hU hUW (add_right_cancel hslope)

private noncomputable def hnRankShiftAux {deg : Submodule K E → ℝ} [FiniteDimensional K E]
    (c : ℝ) (F : HarderNarasimhanFiltration deg) :
    HarderNarasimhanFiltration (rankShiftDegree deg c) where
  length := F.length
  step := F.step
  step_zero := F.step_zero
  step_last := F.step_last
  strictMono := F.strictMono
  semistable_quotient i := by
    rw [rankShiftDegree_quotientArakelovDegree, rankShiftDegree_isSlopeSemistable_iff]
    exact F.semistable_quotient i
  strictAnti_slope i j hij := by
    dsimp only
    rw [rankShiftDegree_quotientArakelovSlope deg c (F.strictMono j.castSucc_lt_succ),
      rankShiftDegree_quotientArakelovSlope deg c (F.strictMono i.castSucc_lt_succ),
      add_lt_add_iff_right]
    exact F.strictAnti_slope hij

/-- The Harder–Narasimhan filtration length is invariant under `rankShiftDegree`. -/
@[simp, grind =] theorem rankShiftDegree_harderNarasimhanFiltration_length {deg : Submodule K E → ℝ}
    [FiniteDimensional K E] [IsArakelovDegree deg] (c : ℝ) :
    (harderNarasimhanFiltration (rankShiftDegree deg c)).length =
      (harderNarasimhanFiltration deg).length :=
  congrArg HarderNarasimhanFiltration.length (harderNarasimhanFiltration_unique
    (harderNarasimhanFiltration (rankShiftDegree deg c))
    (hnRankShiftAux c (harderNarasimhanFiltration deg)))

/-- Every filtration step of `harderNarasimhanFiltration` is invariant under `rankShiftDegree`. -/
theorem rankShiftDegree_harderNarasimhanFiltration_step {deg : Submodule K E → ℝ}
    [FiniteDimensional K E] [IsArakelovDegree deg] (c : ℝ)
    (i : Fin ((harderNarasimhanFiltration deg).length + 1)) :
    (harderNarasimhanFiltration (rankShiftDegree deg c)).step
      (i.cast (congrArg (· + 1) (rankShiftDegree_harderNarasimhanFiltration_length c).symm)) =
      (harderNarasimhanFiltration deg).step i := by
  have haux : ∀ (G : HarderNarasimhanFiltration (rankShiftDegree deg c))
      (_ : G = hnRankShiftAux c (harderNarasimhanFiltration deg))
      (hlen : G.length = (harderNarasimhanFiltration deg).length),
      G.step (i.cast (congrArg (· + 1) hlen.symm)) = (harderNarasimhanFiltration deg).step i := by
    rintro _ rfl _
    rfl
  exact haux _ (harderNarasimhanFiltration_unique _ _)
    (rankShiftDegree_harderNarasimhanFiltration_length c)

/-- Each successive Harder–Narasimhan quotient slope shifts by `+ c` under `rankShiftDegree`. -/
theorem rankShiftDegree_harderNarasimhanFiltration_slope {deg : Submodule K E → ℝ}
    [FiniteDimensional K E] [IsArakelovDegree deg] (c : ℝ)
    (i : Fin (harderNarasimhanFiltration deg).length) :
    (harderNarasimhanFiltration (rankShiftDegree deg c)).slope
      (i.cast (rankShiftDegree_harderNarasimhanFiltration_length c).symm) =
      (harderNarasimhanFiltration deg).slope i + c := by
  have haux : ∀ (G : HarderNarasimhanFiltration (rankShiftDegree deg c))
      (_ : G = hnRankShiftAux c (harderNarasimhanFiltration deg))
      (hlen : G.length = (harderNarasimhanFiltration deg).length),
      G.slope (i.cast hlen.symm) = (harderNarasimhanFiltration deg).slope i + c := by
    rintro _ rfl _
    rw [HarderNarasimhanFiltration.slope_def, HarderNarasimhanFiltration.slope_def]
    exact rankShiftDegree_quotientArakelovSlope deg c
      ((harderNarasimhanFiltration deg).strictMono i.castSucc_lt_succ)
  exact haux _ (harderNarasimhanFiltration_unique _ _)
    (rankShiftDegree_harderNarasimhanFiltration_length c)
end RankShiftTwist
/-! ### 2. Evaluation-Map Pullback Filtrations and Rank-Drop Inequalities -/
section BostPullbackAndRankDrop
variable {K V T ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup T] [Module K T]
/-- **Ambient evaluation-map pullback filtration**: `Submodule.comap φ (F i)`. -/
def bostPullbackFiltration (φ : V →ₗ[K] T) (F : ι → Submodule K T) (i : ι) : Submodule K V :=
  Submodule.comap φ (F i)

/-- Definitional unfolding of `Submodule.bostPullbackFiltration`. -/
theorem bostPullbackFiltration_def (φ : V →ₗ[K] T) (F : ι → Submodule K T) (i : ι) :
    bostPullbackFiltration φ F i = Submodule.comap φ (F i) := by rfl

/-- Membership characterization for `Submodule.bostPullbackFiltration`. -/
@[simp, grind =] theorem bostPullbackFiltration_mem_iff (φ : V →ₗ[K] T) (F : ι → Submodule K T)
    (i : ι) (v : V) : v ∈ bostPullbackFiltration φ F i ↔ φ v ∈ F i := Iff.rfl

/-- Pulling back `⊤` at step `i` gives `⊤`. -/
@[simp, grind =] theorem bostPullbackFiltration_of_eq_top (φ : V →ₗ[K] T) {F : ι → Submodule K T}
    {i : ι} (hi : F i = ⊤) : bostPullbackFiltration φ F i = ⊤ := by
  rw [bostPullbackFiltration_def, hi, Submodule.comap_top]

/-- Pulling back `⊥` at step `i` gives `LinearMap.ker φ`. -/
theorem bostPullbackFiltration_of_eq_bot (φ : V →ₗ[K] T) {F : ι → Submodule K T} {i : ι}
    (hi : F i = ⊥) : bostPullbackFiltration φ F i = LinearMap.ker φ := by
  rw [bostPullbackFiltration_def, hi, Submodule.comap_bot]

/-- When `φ` is injective, pulling back `⊥` at step `i` gives `⊥`. -/
theorem bostPullbackFiltration_eq_bot_of_injective {φ : V →ₗ[K] T} (hφ : Function.Injective φ)
    {F : ι → Submodule K T} {i : ι} (hi : F i = ⊥) : bostPullbackFiltration φ F i = ⊥ := by
  rw [bostPullbackFiltration_of_eq_bot φ hi, LinearMap.ker_eq_bot.mpr hφ]

/-- Along `LinearMap.id`, `bostPullbackFiltration` acts as the identity on filtration families. -/
@[simp, grind =] theorem bostPullbackFiltration_id (F : ι → Submodule K V) :
    bostPullbackFiltration (LinearMap.id : V →ₗ[K] V) F = F := by
  ext i x
  simp [bostPullbackFiltration]

/-- `bostPullbackFiltration φ` preserves `Antitone` descending filtrations. -/
theorem bostPullbackFiltration_antitone [Preorder ι] (φ : V →ₗ[K] T) {F : ι → Submodule K T}
    (hF : Antitone F) : Antitone (bostPullbackFiltration φ F) :=
  fun _ _ hij ↦ Submodule.comap_mono (hF hij)

/-- **Restricted evaluation-map pullback filtration** on `W ≤ V`: `W ⊓ Submodule.comap φ (F i)`. -/
def bostSubspacePullbackFiltration (W : Submodule K V) (φ : V →ₗ[K] T) (F : ι → Submodule K T)
    (i : ι) : Submodule K V := W ⊓ Submodule.comap φ (F i)

/-- Definitional unfolding of `Submodule.bostSubspacePullbackFiltration`. -/
theorem bostSubspacePullbackFiltration_def (W : Submodule K V) (φ : V →ₗ[K] T)
    (F : ι → Submodule K T) (i : ι) :
    bostSubspacePullbackFiltration W φ F i = W ⊓ Submodule.comap φ (F i) := by rfl

/-- Membership characterization for `Submodule.bostSubspacePullbackFiltration`. -/
@[simp, grind =] theorem bostSubspacePullbackFiltration_mem_iff (W : Submodule K V) (φ : V →ₗ[K] T)
    (F : ι → Submodule K T) (i : ι) (v : V) :
    v ∈ bostSubspacePullbackFiltration W φ F i ↔ v ∈ W ∧ φ v ∈ F i := Iff.rfl

/-- Restricting to `W = ⊤` recovers `bostPullbackFiltration φ F`. -/
@[simp, grind =] theorem bostSubspacePullbackFiltration_top_left (φ : V →ₗ[K] T)
    (F : ι → Submodule K T) :
    bostSubspacePullbackFiltration ⊤ φ F = bostPullbackFiltration φ F := by
  ext i v
  simp [bostSubspacePullbackFiltration, bostPullbackFiltration]

/-- At any index `i` with `F i = ⊤`, the restricted pullback filtration equals `W`. -/
@[simp, grind =] theorem bostSubspacePullbackFiltration_of_eq_top (W : Submodule K V)
    (φ : V →ₗ[K] T) {F : ι → Submodule K T} {i : ι} (hi : F i = ⊤) :
    bostSubspacePullbackFiltration W φ F i = W := by
  rw [bostSubspacePullbackFiltration_def, hi, Submodule.comap_top, inf_top_eq]

/-- At any index `i` with `F i = ⊥` and `W ⊓ LinearMap.ker φ = ⊥`, the pullback vanishes. -/
theorem bostSubspacePullbackFiltration_eq_bot_of_inf_ker_eq_bot {W : Submodule K V}
    {φ : V →ₗ[K] T} (hker : W ⊓ LinearMap.ker φ = ⊥) {F : ι → Submodule K T} {i : ι}
    (hi : F i = ⊥) : bostSubspacePullbackFiltration W φ F i = ⊥ := by
  rw [bostSubspacePullbackFiltration_def, hi, Submodule.comap_bot, hker]

/-- `bostSubspacePullbackFiltration W φ` preserves `Antitone` descending filtrations. -/
theorem bostSubspacePullbackFiltration_antitone [Preorder ι] (W : Submodule K V) (φ : V →ₗ[K] T)
    {F : ι → Submodule K T} (hF : Antitone F) :
    Antitone (bostSubspacePullbackFiltration W φ F) :=
  fun _ _ hij ↦ inf_le_inf_left W (Submodule.comap_mono (hF hij))

/-- **Pointwise degree bound**: for `U ≤ W`, `deg U ≤ finrank K U * maximalArakelovSlope deg W`. -/
theorem bostDeg_le_finrank_mul_maximalArakelovSlope {deg : Submodule K V → ℝ}
    [FiniteDimensional K V] [IsArakelovDegree deg] {U W : Submodule K V} (hUW : U ≤ W) :
    deg U ≤ (Module.finrank K U : ℝ) * maximalArakelovSlope deg W := by
  rcases eq_or_ne U ⊥ with rfl | hU
  · simp [IsArakelovDegree.map_bot (d := deg)]
  · rw [← finrank_mul_arakelovSlope_eq_aux deg hU]
    exact mul_le_mul_of_nonneg_left (arakelovSlope_le_maximalArakelovSlope hU hUW)
      (Nat.cast_nonneg _)

/-- Equality in `bostDeg_le_finrank_mul_maximalArakelovSlope` holds iff `U = ⊥` or
`arakelovSlope deg U = maximalArakelovSlope deg W`. -/
theorem bostDeg_eq_finrank_mul_maximalArakelovSlope_iff {deg : Submodule K V → ℝ}
    [FiniteDimensional K V] [IsArakelovDegree deg] {U W : Submodule K V} (hUW : U ≤ W) :
    deg U = (Module.finrank K U : ℝ) * maximalArakelovSlope deg W ↔
      U = ⊥ ∨ arakelovSlope deg U = maximalArakelovSlope deg W := by
  rcases eq_or_ne U ⊥ with rfl | hU
  · simp [IsArakelovDegree.map_bot (d := deg)]
  · simp only [hU, false_or]
    rw [← finrank_mul_arakelovSlope_eq_aux deg hU]
    exact mul_right_inj' (finrank_pos_of_ne_bot_aux hU).ne'

/-- **Bost's pointwise filtration degree inequality**: along any descending filtration
`W = E 0 ≥ E 1 ≥ ⋯ ≥ E m`, every step `E i` satisfies `deg (E i) ≤ finrank K (E i) * μ_max(W)`. -/
theorem arakelovDegree_le_bostFiltration {deg : Submodule K V → ℝ} [FiniteDimensional K V]
    [IsArakelovDegree deg] {W : Submodule K V} {m : ℕ} {E : Fin (m + 1) → Submodule K V}
    (hanti : Antitone E) (h0 : E 0 = W) (i : Fin (m + 1)) :
    deg (E i) ≤ (Module.finrank K (E i) : ℝ) * maximalArakelovSlope deg W :=
  bostDeg_le_finrank_mul_maximalArakelovSlope (h0 ▸ hanti (Fin.zero_le i))

/-- Any step `E i` of a descending filtration of `W ≠ ⊥` attaining equality in
`arakelovDegree_le_bostFiltration` is contained in `maximalDestabilizing deg hW`. -/
theorem bostFiltration_le_maximalDestabilizing_of_deg_eq {deg : Submodule K V → ℝ}
    [FiniteDimensional K V] [IsArakelovDegree deg] {W : Submodule K V} (hW : W ≠ ⊥) {m : ℕ}
    {E : Fin (m + 1) → Submodule K V} (hanti : Antitone E) (h0 : E 0 = W) (i : Fin (m + 1))
    (heq : deg (E i) = (Module.finrank K (E i) : ℝ) * maximalArakelovSlope deg W) :
    E i ≤ maximalDestabilizing deg hW := by
  have hEi_le : E i ≤ W := h0 ▸ hanti (Fin.zero_le i)
  rcases eq_or_ne (E i) ⊥ with hbot | hEi_ne
  · rw [hbot]
    exact bot_le
  · exact le_maximalDestabilizing_of_arakelovSlope_eq hW hEi_ne hEi_le
      (((bostDeg_eq_finrank_mul_maximalArakelovSlope_iff hEi_le).mp heq).resolve_left hEi_ne)

/-- **Evaluation rank-drop bound in `ℕ`**: for nested target subspaces `F₂ ≤ F₁ ≤ T`, the rank drop
between `W ⊓ φ⁻¹(F₁)` and `W ⊓ φ⁻¹(F₂)` is at most `finrank K F₁ - finrank K F₂`. -/
theorem bostSubspacePullbackFiltration_finrank_sub_le [FiniteDimensional K V]
    [FiniteDimensional K T] (W : Submodule K V) (φ : V →ₗ[K] T) {F₁ F₂ : Submodule K T}
    (hF : F₂ ≤ F₁) :
    Module.finrank K (W ⊓ Submodule.comap φ F₁ : Submodule K V) -
      Module.finrank K (W ⊓ Submodule.comap φ F₂ : Submodule K V) ≤
      Module.finrank K F₁ - Module.finrank K F₂ := by
  set E₁ : Submodule K V := W ⊓ Submodule.comap φ F₁
  set E₂ : Submodule K V := W ⊓ Submodule.comap φ F₂
  let ψ : E₁ →ₗ[K] T ⧸ F₂ := (F₂.mkQ.comp φ).comp E₁.subtype
  have hker_map : (LinearMap.ker ψ).map E₁.subtype = E₂ := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, ψ, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨⟨_, hyW, _⟩, hyF₂, hyx⟩ ↦ hyx ▸ ⟨hyW, hyF₂⟩,
      fun ⟨hxW, hxF₂⟩ ↦ ⟨⟨x, hxW, hF hxF₂⟩, hxF₂, rfl⟩⟩
  have hrng_le : LinearMap.range ψ ≤ F₁.map F₂.mkQ := by
    rintro _ ⟨⟨_, _, hxF₁⟩, rfl⟩
    exact Submodule.mem_map_of_mem hxF₁
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [← Submodule.finrank_map_subtype_eq E₁ (LinearMap.ker ψ), hker_map] at hrn
  have hrmono := Submodule.finrank_mono hrng_le
  have hF_add := finrank_map_mkQ_add_finrank_aux hF
  omega

/-- **Evaluation rank-drop bound in `ℝ`** for `bostSubspacePullbackFiltration`. -/
theorem bostSubspacePullbackFiltration_finrank_cast_sub_le [FiniteDimensional K V]
    [FiniteDimensional K T] [Preorder ι] (W : Submodule K V) (φ : V →ₗ[K] T)
    {F : ι → Submodule K T} (hF : Antitone F) {i j : ι} (hij : i ≤ j) :
    (Module.finrank K (bostSubspacePullbackFiltration W φ F i) : ℝ) -
      (Module.finrank K (bostSubspacePullbackFiltration W φ F j) : ℝ) ≤
      (Module.finrank K (F i) : ℝ) - (Module.finrank K (F j) : ℝ) := by
  rw [← Nat.cast_sub (Submodule.finrank_mono (bostSubspacePullbackFiltration_antitone W φ hF hij)),
    ← Nat.cast_sub (Submodule.finrank_mono (hF hij))]
  exact_mod_cast bostSubspacePullbackFiltration_finrank_sub_le W φ (hF hij)

/-- **Evaluation rank-drop bound in `ℕ`** for `bostPullbackFiltration`. -/
theorem bostPullbackFiltration_finrank_sub_le [FiniteDimensional K V] [FiniteDimensional K T]
    [Preorder ι] (φ : V →ₗ[K] T) {F : ι → Submodule K T} (hF : Antitone F) {i j : ι}
    (hij : i ≤ j) :
    Module.finrank K (bostPullbackFiltration φ F i) -
      Module.finrank K (bostPullbackFiltration φ F j) ≤
      Module.finrank K (F i) - Module.finrank K (F j) := by
  have h := bostSubspacePullbackFiltration_finrank_sub_le (⊤ : Submodule K V) φ (hF hij)
  rwa [top_inf_eq, top_inf_eq, ← bostPullbackFiltration_def, ← bostPullbackFiltration_def] at h

/-- **Evaluation rank-drop bound in `ℝ`** for `bostPullbackFiltration`. -/
theorem bostPullbackFiltration_finrank_cast_sub_le [FiniteDimensional K V]
    [FiniteDimensional K T] [Preorder ι] (φ : V →ₗ[K] T) {F : ι → Submodule K T}
    (hF : Antitone F) {i j : ι} (hij : i ≤ j) :
    (Module.finrank K (bostPullbackFiltration φ F i) : ℝ) -
      (Module.finrank K (bostPullbackFiltration φ F j) : ℝ) ≤
      (Module.finrank K (F i) : ℝ) - (Module.finrank K (F j) : ℝ) := by
  have h := bostSubspacePullbackFiltration_finrank_cast_sub_le (⊤ : Submodule K V) φ hF hij
  rwa [bostSubspacePullbackFiltration_top_left] at h
end BostPullbackAndRankDrop
/-! ### 3. Abel Summation by Parts and Bost's Weighted Filtration Slope Inequalities -/
section BostWeightedFiltrationInequalities
private lemma sum_fin_succ_sub_castSucc_aux : ∀ m (g : Fin (m + 1) → ℝ),
    ∑ j : Fin m, (g j.succ - g j.castSucc) = g (Fin.last m) - g 0
  | 0, _ => by simp
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [sum_fin_succ_sub_castSucc_aux m (fun j ↦ g j.castSucc)]
    simp [Fin.succ_last, Fin.castSucc_zero]

/-- **Abel summation by parts (initial-term form)**: when `b (Fin.last m) = 0`,
`γ 0 * b 0 + ∑ j, (γ j.succ - γ j.castSucc) * b j.succ` equals
`∑ j, γ j.castSucc * (b j.castSucc - b j.succ)`. -/
theorem bostAbelSum_init_eq {m : ℕ} (γ b : Fin (m + 1) → ℝ) (hb : b (Fin.last m) = 0) :
    γ 0 * b 0 + ∑ j : Fin m, (γ j.succ - γ j.castSucc) * b j.succ =
      ∑ j : Fin m, γ j.castSucc * (b j.castSucc - b j.succ) := by
  have htel := sum_fin_succ_sub_castSucc_aux m (fun k ↦ γ k * b k)
  have hdiff : ∑ j : Fin m, (γ j.succ * b j.succ - γ j.castSucc * b j.castSucc) =
      (∑ j : Fin m, (γ j.succ - γ j.castSucc) * b j.succ) -
        ∑ j : Fin m, γ j.castSucc * (b j.castSucc - b j.succ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hb, mul_zero, zero_sub] at htel
  linarith

/-- **Abel summation by parts (zero-initial-weight form)**: when `γ 0 = 0` and `b (Fin.last m) = 0`,
`∑ j, (γ j.succ - γ j.castSucc) * b j.castSucc = ∑ j, γ j.succ * (b j.castSucc - b j.succ)`. -/
theorem bostAbelSum_zero_init_eq {m : ℕ} (γ b : Fin (m + 1) → ℝ) (hγ0 : γ 0 = 0)
    (hb : b (Fin.last m) = 0) :
    ∑ j : Fin m, (γ j.succ - γ j.castSucc) * b j.castSucc =
      ∑ j : Fin m, γ j.succ * (b j.castSucc - b j.succ) := by
  have htel := sum_fin_succ_sub_castSucc_aux m (fun k ↦ γ k * b k)
  have hdiff : ∑ j : Fin m, (γ j.succ * b j.succ - γ j.castSucc * b j.castSucc) =
      (∑ j : Fin m, (γ j.succ - γ j.castSucc) * b j.castSucc) -
        ∑ j : Fin m, γ j.succ * (b j.castSucc - b j.succ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hb, hγ0, mul_zero, zero_mul, sub_zero] at htel
  linarith

/-- **Dual Abel summation by parts (antitone-weight ascending form)**: for `a 0 = 0` and
`w (Fin.last m) = 0`,
`∑ j, (w j.castSucc - w j.succ) * a j.succ = ∑ j, w j.castSucc * (a j.succ - a j.castSucc)`. -/
theorem bostAbelSum_antitone_eq {m : ℕ} (w a : Fin (m + 1) → ℝ) (ha0 : a 0 = 0)
    (hw : w (Fin.last m) = 0) :
    ∑ j : Fin m, (w j.castSucc - w j.succ) * a j.succ =
      ∑ j : Fin m, w j.castSucc * (a j.succ - a j.castSucc) := by
  have htel := sum_fin_succ_sub_castSucc_aux m (fun k ↦ w k * a k)
  have hdiff : ∑ j : Fin m, (w j.succ * a j.succ - w j.castSucc * a j.castSucc) =
      (∑ j : Fin m, w j.castSucc * (a j.succ - a j.castSucc)) -
        ∑ j : Fin m, (w j.castSucc - w j.succ) * a j.succ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hw, ha0, zero_mul, mul_zero, sub_zero] at htel
  linarith
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
/-- **Bost's weighted filtration slope bound**:
`(∑ j : Fin m, γ j.castSucc * (finrank (E j.castSucc) - finrank (E j.succ))) * μ_max(W)`. -/
noncomputable def bostFiltrationBound (deg : Submodule K V → ℝ) (W : Submodule K V) {m : ℕ}
    (E : Fin (m + 1) → Submodule K V) (γ : Fin (m + 1) → ℝ) : ℝ :=
  (∑ j : Fin m, γ j.castSucc *
    ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ))) *
    maximalArakelovSlope deg W

/-- Definitional unfolding of `Submodule.bostFiltrationBound`. -/
theorem bostFiltrationBound_def (deg : Submodule K V → ℝ) (W : Submodule K V) {m : ℕ}
    (E : Fin (m + 1) → Submodule K V) (γ : Fin (m + 1) → ℝ) :
    bostFiltrationBound deg W E γ =
      (∑ j : Fin m, γ j.castSucc *
        ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ))) *
        maximalArakelovSlope deg W := by rfl

/-- For the identically zero weight profile, `bostFiltrationBound` vanishes. -/
@[simp, grind =] theorem bostFiltrationBound_zero_weights (deg : Submodule K V → ℝ)
    (W : Submodule K V) {m : ℕ} (E : Fin (m + 1) → Submodule K V) :
    bostFiltrationBound deg W E 0 = 0 := by simp [bostFiltrationBound]

private lemma bostFiltrationBound_expand_aux (deg : Submodule K V → ℝ) (W : Submodule K V)
    {m : ℕ} {E : Fin (m + 1) → Submodule K V} (h0 : E 0 = W) (hlast : E (Fin.last m) = ⊥)
    (γ : Fin (m + 1) → ℝ) :
    bostFiltrationBound deg W E γ =
      γ 0 * ((Module.finrank K W : ℝ) * maximalArakelovSlope deg W) +
        ∑ j : Fin m, (γ j.succ - γ j.castSucc) *
          ((Module.finrank K (E j.succ) : ℝ) * maximalArakelovSlope deg W) := by
  have hrk_last : (Module.finrank K (E (Fin.last m)) : ℝ) = 0 := by
    rw [hlast, finrank_bot, Nat.cast_zero]
  have habel := bostAbelSum_init_eq γ (fun k ↦ (Module.finrank K (E k) : ℝ)) hrk_last
  rw [bostFiltrationBound_def, ← habel, h0, add_mul, mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Twist equivariance of Bost's weighted sum**: replacing `deg` by `rankShiftDegree deg c`
shifts the weighted filtration degree sum by `c * ∑ γ_j Δ_j`. -/
theorem bostWeightedSum_rankShiftDegree_eq (deg : Submodule K V → ℝ) (c : ℝ)
    {W : Submodule K V} {m : ℕ} {E : Fin (m + 1) → Submodule K V}
    (h0 : E 0 = W) (hlast : E (Fin.last m) = ⊥) (γ : Fin (m + 1) → ℝ) :
    γ 0 * rankShiftDegree deg c W +
        ∑ j : Fin m, (γ j.succ - γ j.castSucc) * rankShiftDegree deg c (E j.succ) =
      (γ 0 * deg W + ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ)) +
        c * ∑ j : Fin m, γ j.castSucc *
          ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ)) := by
  have hrk_last : (Module.finrank K (E (Fin.last m)) : ℝ) = 0 := by
    rw [hlast, finrank_bot, Nat.cast_zero]
  have habel := bostAbelSum_init_eq γ (fun k ↦ (Module.finrank K (E k) : ℝ)) hrk_last
  simp only [rankShiftDegree_def]
  have hsum_split : ∑ j : Fin m, (γ j.succ - γ j.castSucc) *
        (deg (E j.succ) + c * (Module.finrank K (E j.succ) : ℝ)) =
      (∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ)) +
        c * ∑ j : Fin m, (γ j.succ - γ j.castSucc) * (Module.finrank K (E j.succ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_split, ← habel, h0]
  ring
section FiniteDimensionalBost
variable [FiniteDimensional K V]
local instance instIsArakelovDegreeRankShiftBost {deg : Submodule K V → ℝ}
    [IsArakelovDegree deg] (c : ℝ) : IsArakelovDegree (rankShiftDegree deg c) :=
  isArakelovDegree_rankShiftDegree c

/-- Under `rankShiftDegree deg c` on `W ≠ ⊥`, `bostFiltrationBound` shifts by `c * ∑ γ_j Δ_j`. -/
theorem bostFiltrationBound_rankShiftDegree {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    (c : ℝ) {W : Submodule K V} (hW : W ≠ ⊥) {m : ℕ} (E : Fin (m + 1) → Submodule K V)
    (γ : Fin (m + 1) → ℝ) :
    bostFiltrationBound (rankShiftDegree deg c) W E γ =
      bostFiltrationBound deg W E γ +
        c * ∑ j : Fin m, γ j.castSucc *
          ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ)) := by
  rw [bostFiltrationBound_def, bostFiltrationBound_def, rankShiftDegree_maximalArakelovSlope c hW]
  ring

/-- **Bost's Fundamental Weighted Evaluation-Filtration Slope Inequality**
(Bost 1996, Proposition 4.3): for any descending filtration `W = E 0 ≥ ⋯ ≥ E m = ⊥` and any
nondecreasing weight sequence `0 ≤ γ 0 ≤ ⋯ ≤ γ m`,
`γ 0 * deg W + ∑ j, (γ j.succ - γ j.castSucc) * deg (E j.succ)` is at most `bostFiltrationBound`. -/
theorem bostWeightedSum_le {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    {W : Submodule K V} {m : ℕ} {E : Fin (m + 1) → Submodule K V}
    (hanti : Antitone E) (h0 : E 0 = W) (hlast : E (Fin.last m) = ⊥)
    {γ : Fin (m + 1) → ℝ} (hγ0 : 0 ≤ γ 0) (hγ : Monotone γ) :
    γ 0 * deg W + ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ) ≤
      (∑ j : Fin m, γ j.castSucc *
        ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ))) *
        maximalArakelovSlope deg W := by
  rw [← bostFiltrationBound_def, bostFiltrationBound_expand_aux deg W h0 hlast γ]
  refine add_le_add
    (mul_le_mul_of_nonneg_left (bostDeg_le_finrank_mul_maximalArakelovSlope le_rfl) hγ0) ?_
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (arakelovDegree_le_bostFiltration hanti h0 j.succ)
      (sub_nonneg.mpr (hγ j.castSucc_le_succ))

/-- Packaged form of `bostWeightedSum_le` in terms of `Submodule.bostFiltrationBound`. -/
theorem bostWeightedSum_le_bostFiltrationBound {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    {W : Submodule K V} {m : ℕ} {E : Fin (m + 1) → Submodule K V}
    (hanti : Antitone E) (h0 : E 0 = W) (hlast : E (Fin.last m) = ⊥)
    {γ : Fin (m + 1) → ℝ} (hγ0 : 0 ≤ γ 0) (hγ : Monotone γ) :
    γ 0 * deg W + ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ) ≤
      bostFiltrationBound deg W E γ := bostWeightedSum_le hanti h0 hlast hγ0 hγ

/-- **Bost's Weighted Filtration Bound (zero-initial-weight form)**: for `γ 0 = 0` and `Monotone γ`,
`∑ j, (γ j.succ - γ j.castSucc) * deg (E j.castSucc)` is bounded above by
`(∑ j, γ j.succ * (finrank (E j.castSucc) - finrank (E j.succ))) * maximalArakelovSlope deg W`. -/
theorem bostWeightedSum_zero_init_le {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    {W : Submodule K V} {m : ℕ} {E : Fin (m + 1) → Submodule K V}
    (hanti : Antitone E) (h0 : E 0 = W) (hlast : E (Fin.last m) = ⊥)
    {γ : Fin (m + 1) → ℝ} (hγ0 : γ 0 = 0) (hγ : Monotone γ) :
    ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.castSucc) ≤
      (∑ j : Fin m, γ j.succ *
        ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ))) *
        maximalArakelovSlope deg W := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j : Fin m ↦ fun _ ↦
    mul_le_mul_of_nonneg_left (arakelovDegree_le_bostFiltration (deg := deg) hanti h0 j.castSucc)
      (sub_nonneg.mpr (hγ j.castSucc_le_succ))
  have hrk_last : (Module.finrank K (E (Fin.last m)) : ℝ) = 0 := by
    rw [hlast, finrank_bot, Nat.cast_zero]
  have habel := bostAbelSum_zero_init_eq γ (fun k ↦ (Module.finrank K (E k) : ℝ)) hγ0 hrk_last
  have hrhs_eq : ∑ j : Fin m, (γ j.succ - γ j.castSucc) *
        ((Module.finrank K (E j.castSucc) : ℝ) * maximalArakelovSlope deg W) =
      (∑ j : Fin m, (γ j.succ - γ j.castSucc) * (Module.finrank K (E j.castSucc) : ℝ)) *
        maximalArakelovSlope deg W := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rwa [hrhs_eq, habel] at hsum

/-- **Dual Ascending-Filtration Antitone-Weight Slope Inequality**: for any ascending filtration
`⊥ = A 0 ≤ ⋯ ≤ A m = W` and nonincreasing weights `w 0 ≥ ⋯ ≥ w m = 0`,
`∑ j, (w j.castSucc - w j.succ) * deg (A j.succ)` is bounded above by the `w`-weighted rank-drop
multiple of `maximalArakelovSlope deg W`. -/
theorem bostWeightedSum_ascending_antitone_le {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    {W : Submodule K V} {m : ℕ} {A : Fin (m + 1) → Submodule K V}
    (hmono : Monotone A) (h0 : A 0 = ⊥) (hlast : A (Fin.last m) = W)
    {w : Fin (m + 1) → ℝ} (hw : Antitone w) (hw_last : w (Fin.last m) = 0) :
    ∑ j : Fin m, (w j.castSucc - w j.succ) * deg (A j.succ) ≤
      (∑ j : Fin m, w j.castSucc *
        ((Module.finrank K (A j.succ) : ℝ) - (Module.finrank K (A j.castSucc) : ℝ))) *
        maximalArakelovSlope deg W := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j : Fin m ↦ fun _ ↦
    mul_le_mul_of_nonneg_left
      (bostDeg_le_finrank_mul_maximalArakelovSlope (deg := deg)
        (hlast ▸ hmono (Fin.le_last j.succ)))
      (sub_nonneg.mpr (hw j.castSucc_le_succ))
  have hrk0 : (Module.finrank K (A 0) : ℝ) = 0 := by
    rw [h0, finrank_bot, Nat.cast_zero]
  have habel := bostAbelSum_antitone_eq w (fun k ↦ (Module.finrank K (A k) : ℝ)) hrk0 hw_last
  have hrhs_eq : ∑ j : Fin m, (w j.castSucc - w j.succ) *
        ((Module.finrank K (A j.succ) : ℝ) * maximalArakelovSlope deg W) =
      (∑ j : Fin m, (w j.castSucc - w j.succ) * (Module.finrank K (A j.succ) : ℝ)) *
        maximalArakelovSlope deg W := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rwa [hrhs_eq, habel] at hsum

/-- **Linear jet-multiplicity specialization (tail sum)**: setting `γ k = (k : ℝ)` bounds
`∑ j : Fin m, deg (E j.succ)` by `(∑ j, j * Δ_j) * maximalArakelovSlope deg W`. -/
theorem bostWeightedSum_linear_tail_le {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    {W : Submodule K V} {m : ℕ} {E : Fin (m + 1) → Submodule K V}
    (hanti : Antitone E) (h0 : E 0 = W) (hlast : E (Fin.last m) = ⊥) :
    ∑ j : Fin m, deg (E j.succ) ≤
      (∑ j : Fin m, (j.1 : ℝ) *
        ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ))) *
        maximalArakelovSlope deg W := by
  have hbost := bostWeightedSum_le (deg := deg) hanti h0 hlast (γ := fun k ↦ (k.1 : ℝ))
    (by simp) (fun _ _ hab ↦ Nat.cast_le.mpr hab)
  have hdiff (j : Fin m) : ((j.succ.1 : ℝ) - (j.castSucc.1 : ℝ)) = 1 := by simp
  simpa [hdiff] using hbost

/-- **Linear step-weight specialization (initial sum)**: setting `γ k = (k : ℝ)` in
`bostWeightedSum_zero_init_le` bounds `∑ j : Fin m, deg (E j.castSucc)` by
`(∑ j, (j + 1) * Δ_j) * maximalArakelovSlope deg W`. -/
theorem bostWeightedSum_linear_init_le {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    {W : Submodule K V} {m : ℕ} {E : Fin (m + 1) → Submodule K V}
    (hanti : Antitone E) (h0 : E 0 = W) (hlast : E (Fin.last m) = ⊥) :
    ∑ j : Fin m, deg (E j.castSucc) ≤
      (∑ j : Fin m, ((j.1 : ℝ) + 1) *
        ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ))) *
        maximalArakelovSlope deg W := by
  have hbost := bostWeightedSum_zero_init_le (deg := deg) hanti h0 hlast (γ := fun k ↦ (k.1 : ℝ))
    (by simp) (fun _ _ hab ↦ Nat.cast_le.mpr hab)
  have hdiff (j : Fin m) : ((j.succ.1 : ℝ) - (j.castSucc.1 : ℝ)) = 1 := by simp
  simpa [hdiff] using hbost

/-- **Bost's Evaluation-Pullback Jet Slope Inequality** (Bost 1996, Proposition 4.3 with
`μ_max⁺ = max (maximalArakelovSlope deg W) 0`): for `φ : V →ₗ[K] T` with `W ⊓ ker φ = ⊥` and a
descending jet filtration `⊤ = F 0 ≥ ⋯ ≥ F m = ⊥`, `E i = W ⊓ φ⁻¹(F i)` satisfies Bost's bound. -/
theorem bostSubspacePullbackFiltration_weighted_le_max_zero {T : Type*} [AddCommGroup T]
    [Module K T] [FiniteDimensional K T] {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    {W : Submodule K V} {φ : V →ₗ[K] T} (hker : W ⊓ LinearMap.ker φ = ⊥) {m : ℕ}
    {F : Fin (m + 1) → Submodule K T} (hF : Antitone F) (hF0 : F 0 = ⊤)
    (hFlast : F (Fin.last m) = ⊥) {γ : Fin (m + 1) → ℝ} (hγ0 : 0 ≤ γ 0) (hγ : Monotone γ) :
    let E := bostSubspacePullbackFiltration W φ F
    γ 0 * deg W + ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ) ≤
      (∑ j : Fin m, γ j.castSucc *
        ((Module.finrank K (F j.castSucc) : ℝ) - (Module.finrank K (F j.succ) : ℝ))) *
        max (maximalArakelovSlope deg W) 0 := by
  intro E
  have hE_anti : Antitone E := bostSubspacePullbackFiltration_antitone W φ hF
  have hbost := bostWeightedSum_le (deg := deg) hE_anti
    (bostSubspacePullbackFiltration_of_eq_top W φ hF0)
    (bostSubspacePullbackFiltration_eq_bot_of_inf_ker_eq_bot hker hFlast) hγ0 hγ
  have hΔ_nonneg : 0 ≤ ∑ j : Fin m, γ j.castSucc *
      ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ)) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ0.trans (hγ (Fin.zero_le j.castSucc)))
      (sub_nonneg.mpr (by exact_mod_cast Submodule.finrank_mono (hE_anti j.castSucc_le_succ)))
  have hΔ_le : ∑ j : Fin m, γ j.castSucc *
      ((Module.finrank K (E j.castSucc) : ℝ) - (Module.finrank K (E j.succ) : ℝ)) ≤
      ∑ j : Fin m, γ j.castSucc *
        ((Module.finrank K (F j.castSucc) : ℝ) - (Module.finrank K (F j.succ) : ℝ)) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (bostSubspacePullbackFiltration_finrank_cast_sub_le W φ hF j.castSucc_le_succ)
      (hγ0.trans (hγ (Fin.zero_le j.castSucc)))
  exact hbost.trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) hΔ_nonneg).trans
    (mul_le_mul_of_nonneg_right hΔ_le (le_max_right _ _)))

/-- Ambient `W = ⊤` evaluation-pullback jet slope bound for injective `φ : V →ₗ[K] T`. -/
theorem bostPullbackFiltration_weighted_le_max_zero {T : Type*} [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    {φ : V →ₗ[K] T} (hφ : Function.Injective φ) {m : ℕ}
    {F : Fin (m + 1) → Submodule K T} (hF : Antitone F) (hF0 : F 0 = ⊤)
    (hFlast : F (Fin.last m) = ⊥) {γ : Fin (m + 1) → ℝ} (hγ0 : 0 ≤ γ 0) (hγ : Monotone γ) :
    let E := bostPullbackFiltration φ F
    γ 0 * deg ⊤ + ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ) ≤
      (∑ j : Fin m, γ j.castSucc *
        ((Module.finrank K (F j.castSucc) : ℝ) - (Module.finrank K (F j.succ) : ℝ))) *
        max (maximalArakelovSlope deg ⊤) 0 := by
  have hker : (⊤ : Submodule K V) ⊓ LinearMap.ker φ = ⊥ := by
    rw [top_inf_eq, LinearMap.ker_eq_bot.mpr hφ]
  have h := bostSubspacePullbackFiltration_weighted_le_max_zero
    (deg := deg) hker hF hF0 hFlast hγ0 hγ
  dsimp only at h ⊢
  rwa [bostSubspacePullbackFiltration_top_left] at h

/-- **Sharpness and exact equality characterization**: when `0 < γ 0` and `StrictMono γ`, equality
holds in Bost's weighted filtration bound iff every nonzero step `E i` attains `μ_max(W)`. -/
theorem bostWeightedSum_eq_iff {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    {W : Submodule K V} {m : ℕ} {E : Fin (m + 1) → Submodule K V}
    (hanti : Antitone E) (h0 : E 0 = W) (hlast : E (Fin.last m) = ⊥)
    {γ : Fin (m + 1) → ℝ} (hγ0 : 0 < γ 0) (hγ : StrictMono γ) :
    γ 0 * deg W + ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ) =
      bostFiltrationBound deg W E γ ↔
      ∀ i : Fin (m + 1), E i ≠ ⊥ → arakelovSlope deg (E i) = maximalArakelovSlope deg W := by
  rw [bostFiltrationBound_expand_aux deg W h0 hlast γ]
  set μ := maximalArakelovSlope deg W
  have hhead_le : γ 0 * deg W ≤ γ 0 * ((Module.finrank K W : ℝ) * μ) :=
    mul_le_mul_of_nonneg_left (bostDeg_le_finrank_mul_maximalArakelovSlope le_rfl) hγ0.le
  have hstep_le (j : Fin m) :
      (γ j.succ - γ j.castSucc) * deg (E j.succ) ≤
        (γ j.succ - γ j.castSucc) * ((Module.finrank K (E j.succ) : ℝ) * μ) :=
    mul_le_mul_of_nonneg_left (arakelovDegree_le_bostFiltration hanti h0 j.succ)
      (sub_pos.mpr (hγ j.castSucc_lt_succ)).le
  constructor
  · intro heq i hEi_ne
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hstep_le j
    have hhead_eq : γ 0 * deg W = γ 0 * ((Module.finrank K W : ℝ) * μ) := by linarith
    have hall := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hstep_le j).mp (by linarith)
    have hd_eq : deg (E i) = (Module.finrank K (E i) : ℝ) * μ := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [h0]
        exact mul_left_cancel₀ hγ0.ne' hhead_eq
      · exact mul_left_cancel₀ (sub_pos.mpr (hγ j.castSucc_lt_succ)).ne'
          (hall j (Finset.mem_univ j))
    exact ((bostDeg_eq_finrank_mul_maximalArakelovSlope_iff
      (h0 ▸ hanti (Fin.zero_le i))).mp hd_eq).resolve_left hEi_ne
  · intro hall
    have hd_all (i : Fin (m + 1)) : deg (E i) = (Module.finrank K (E i) : ℝ) * μ :=
      (bostDeg_eq_finrank_mul_maximalArakelovSlope_iff (h0 ▸ hanti (Fin.zero_le i))).mpr
        ((eq_or_ne (E i) ⊥).imp id (hall i))
    have hdW : deg W = (Module.finrank K W : ℝ) * μ := h0 ▸ hd_all 0
    rw [hdW]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [hd_all j.succ])

/-- Equality in `bostWeightedSum_le` for `W ≠ ⊥` with `0 < γ 0` and `Monotone γ` forces `W` to be
slope-semistable (`IsSlopeSemistable deg W`). -/
theorem bostWeightedSum_isSlopeSemistable_of_eq {deg : Submodule K V → ℝ} [IsArakelovDegree deg]
    {W : Submodule K V} (hW : W ≠ ⊥) {m : ℕ} {E : Fin (m + 1) → Submodule K V}
    (hanti : Antitone E) (h0 : E 0 = W) (hlast : E (Fin.last m) = ⊥)
    {γ : Fin (m + 1) → ℝ} (hγ0 : 0 < γ 0) (hγ : Monotone γ)
    (heq : γ 0 * deg W + ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ) =
      bostFiltrationBound deg W E γ) :
    IsSlopeSemistable deg W := by
  rw [bostFiltrationBound_expand_aux deg W h0 hlast γ] at heq
  set μ := maximalArakelovSlope deg W
  have hstep_le : ∑ j : Fin m, (γ j.succ - γ j.castSucc) * deg (E j.succ) ≤
      ∑ j : Fin m, (γ j.succ - γ j.castSucc) * ((Module.finrank K (E j.succ) : ℝ) * μ) :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (arakelovDegree_le_bostFiltration hanti h0 j.succ)
        (sub_nonneg.mpr (hγ j.castSucc_le_succ))
  have hhead_le : γ 0 * deg W ≤ γ 0 * ((Module.finrank K W : ℝ) * μ) :=
    mul_le_mul_of_nonneg_left (bostDeg_le_finrank_mul_maximalArakelovSlope le_rfl) hγ0.le
  have hW_deg : deg W = (Module.finrank K W : ℝ) * μ := mul_left_cancel₀ hγ0.ne' (by linarith)
  exact (isSlopeSemistable_iff_maximalArakelovSlope_eq hW).mpr
    (((bostDeg_eq_finrank_mul_maximalArakelovSlope_iff le_rfl).mp hW_deg).resolve_left hW).symm
end FiniteDimensionalBost
end BostWeightedFiltrationInequalities
/-! ### 4. Concrete Sharpness, Strictness, and Monotonicity Witnesses over `ℚ²` -/
section BostRatFinTwoWitnesses
local instance instIsArakelovDegreeRankShiftRatTwo {deg : Submodule ℚ (Fin 2 → ℚ) → ℝ}
    [IsArakelovDegree deg] (c : ℝ) : IsArakelovDegree (rankShiftDegree deg c) :=
  isArakelovDegree_rankShiftDegree c

private lemma pair_ne_zero_bost {a b : ℚ} (h : a ≠ 0 ∨ b ≠ 0) : ![a, b] ≠ 0 := fun hz ↦
  h.elim (fun ha ↦ ha (by simpa using congrFun hz 0)) (fun hb ↦ hb (by simpa using congrFun hz 1))

private lemma span_e0_ne_bot_bost : (ℚ ∙ ![(1 : ℚ), 0] : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥ := fun h ↦
  pair_ne_zero_bost (Or.inl one_ne_zero)
    ((Submodule.mem_bot ℚ).mp (h ▸ Submodule.mem_span_singleton_self _))

private lemma finrank_span_pair_bost {a b : ℚ} (h : a ≠ 0 ∨ b ≠ 0) :
    Module.finrank ℚ (ℚ ∙ ![a, b] : Submodule ℚ (Fin 2 → ℚ)) = 1 :=
  finrank_span_singleton (pair_ne_zero_bost h)

private lemma finrank_top_rat_two_bost :
    Module.finrank ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ)) = 2 := by
  rw [finrank_top, Module.finrank_fin_fun]

private lemma flag3_weighted_sum_bost (d : Submodule ℚ (Fin 2 → ℚ) → ℝ)
    (M : Submodule ℚ (Fin 2 → ℚ)) (a b c : ℝ) :
    (![a, b, c] : Fin 3 → ℝ) 0 * d ⊤ +
        ∑ j : Fin 2, ((![a, b, c] : Fin 3 → ℝ) j.succ - (![a, b, c] : Fin 3 → ℝ) j.castSucc) *
          d ((![⊤, M, ⊥] : Fin 3 → Submodule ℚ (Fin 2 → ℚ)) j.succ) =
      a * d ⊤ + (b - a) * d M + (c - b) * d ⊥ := by
  rw [Fin.sum_univ_two]
  change a * d ⊤ + ((b - a) * d M + (c - b) * d ⊥) = a * d ⊤ + (b - a) * d M + (c - b) * d ⊥
  ring

private lemma flag3_bostFiltrationBound_bost (d : Submodule ℚ (Fin 2 → ℚ) → ℝ)
    {M : Submodule ℚ (Fin 2 → ℚ)} (hM : Module.finrank ℚ M = 1) (a b c : ℝ) :
    bostFiltrationBound d ⊤ ![⊤, M, ⊥] ![a, b, c] = (a + b) * maximalArakelovSlope d ⊤ := by
  rw [bostFiltrationBound_def, Fin.sum_univ_two]
  change (a * ((Module.finrank ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ)) : ℝ) - (Module.finrank ℚ M : ℝ)) +
      b * ((Module.finrank ℚ M : ℝ) - (Module.finrank ℚ (⊥ : Submodule ℚ (Fin 2 → ℚ)) : ℝ))) *
      maximalArakelovSlope d ⊤ = (a + b) * maximalArakelovSlope d ⊤
  rw [finrank_top_rat_two_bost, hM, finrank_bot]
  norm_num

private lemma adelicTwistDegree_refl_span_eq_bost (v : Fin 2 → ℚ) :
    adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (ℚ ∙ v) =
      -TauCeti.arakelovLogHeight v := by
  rw [adelicTwistDegree_def, show (ℚ ∙ v).map
      (LinearEquiv.refl ℚ (Fin 2 → ℚ)).toLinearMap = (ℚ ∙ v) from Submodule.map_id _,
    relativeSubspaceArakelovLogHeight_span_singleton]

private lemma adelicTwistDegree_refl_span_e0_bost :
    adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (ℚ ∙ ![(1 : ℚ), 0]) = 0 := by
  have heq : ![(1 : ℚ), 0] =
      (fun o : Option (Fin 1) ↦ o.elim (1 : ℚ) (0 : Fin 1 → ℚ)) ∘ finSuccEquiv 1 :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hmul : TauCeti.arakelovMulHeight
      (fun o : Option (Fin 1) ↦ o.elim (1 : ℚ) (0 : Fin 1 → ℚ)) = 1 := by
    rw [← TauCeti.arakelovMulHeightAff_def, TauCeti.arakelovMulHeightAff_zero]
  rw [adelicTwistDegree_refl_span_eq_bost, heq, TauCeti.arakelovLogHeight_comp_equiv,
    TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight, hmul, Real.log_one, neg_zero]

private lemma adelicTwistDegree_refl_span_e1_bost :
    adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (ℚ ∙ ![(0 : ℚ), 1]) = 0 := by
  have hswap : ![(0 : ℚ), 1] = ![(1 : ℚ), 0] ∘ Equiv.swap (0 : Fin 2) 1 :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [adelicTwistDegree_refl_span_eq_bost, hswap, TauCeti.arakelovLogHeight_comp_equiv,
    ← adelicTwistDegree_refl_span_eq_bost, adelicTwistDegree_refl_span_e0_bost]

private lemma adelicTwistDegree_refl_span_diag_bost :
    adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (ℚ ∙ ![(1 : ℚ), 1]) =
      -(Real.log 2 / 2) := by
  let z : Fin 2 → ℤ := ![(1 : ℤ), 1]
  have hz_cast : ![(1 : ℚ), 1] = (((↑) : ℤ → ℚ) ∘ z) :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hgcd : (Finset.univ.gcd z : ℤ) = 1 :=
    Int.eq_one_of_dvd_one Finset.Int.finsetGcd_nonneg (Finset.gcd_dvd (Finset.mem_univ (0 : Fin 2)))
  have hh2 := TauCeti.gcd_mul_height2_intCast z
  rw [hgcd, Int.cast_one, one_mul, Fin.sum_univ_two] at hh2
  have hh2_val : TauCeti.height2 ![(1 : ℚ), 1] = √2 := by
    rw [hz_cast, hh2]
    norm_num [z]
  have hmul : TauCeti.arakelovMulHeight ![(1 : ℚ), 1] = √2 := by
    rw [TauCeti.arakelovMulHeight_of_ne_zero (pair_ne_zero_bost (Or.inl one_ne_zero)),
      Module.finrank_self, pow_one, hh2_val]
  rw [adelicTwistDegree_refl_span_eq_bost, TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
    hmul, Real.log_sqrt zero_le_two]

private lemma maximalArakelovSlope_adelicTwist_refl_top_bost :
    maximalArakelovSlope (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) ⊤ = 0 := by
  rw [(isSlopeSemistable_iff_maximalArakelovSlope_eq top_ne_bot).mp
    isSlopeSemistable_adelicTwistDegree_refl_rat_fin_two, arakelovSlope_adelicTwistDegree_top]

private lemma antitone_flag_three_bost (M : Submodule ℚ (Fin 2 → ℚ)) :
    Antitone (![⊤, M, ⊥] : Fin 3 → Submodule ℚ (Fin 2 → ℚ)) :=
  Fin.antitone_iff_succ_le.mpr (Fin.forall_fin_two.mpr ⟨le_top, bot_le⟩)

/-- **Concrete nonzero exact equality witness over `ℚ²`**: on the rank-shifted adelic degree
functional `d = rankShiftDegree (adelicTwistDegree (.refl ℚ (Fin 2 → ℚ))) 3` along
`E = bostPullbackFiltration LinearMap.id ![⊤, ℚ ∙ ![1, 0], ⊥]` with `γ = ![1, 2, 5]`, every nonzero
step attains `maximalArakelovSlope d ⊤ = 3` and both sides of Bost's bound equal `9`. -/
theorem bostRatFinTwo_rankShiftDegree_adelicTwist_eq :
    let d := rankShiftDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) 3
    let E := bostPullbackFiltration (LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))
      ![⊤, ℚ ∙ ![(1 : ℚ), 0], ⊥]
    let γ : Fin 3 → ℝ := ![1, 2, 5]
    maximalArakelovSlope d ⊤ = 3 ∧ (∀ i : Fin 3, E i ≠ ⊥ → arakelovSlope d (E i) = 3) ∧
      γ 0 * d ⊤ + ∑ j : Fin 2, (γ j.succ - γ j.castSucc) * d (E j.succ) = 9 ∧
      bostFiltrationBound d ⊤ E γ = 9 := by
  dsimp only
  have hmax : maximalArakelovSlope
      (rankShiftDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) 3) ⊤ = 3 := by
    rw [rankShiftDegree_maximalArakelovSlope 3 top_ne_bot,
      maximalArakelovSlope_adelicTwist_refl_top_bost, zero_add]
  have hd_top : rankShiftDegree
      (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) 3 ⊤ = 6 := by
    rw [rankShiftDegree_def, adelicTwistDegree_top, finrank_top_rat_two_bost]
    norm_num
  have hd_L0 : rankShiftDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) 3
      (ℚ ∙ ![(1 : ℚ), 0]) = 3 := by
    rw [rankShiftDegree_def, adelicTwistDegree_refl_span_e0_bost,
      finrank_span_pair_bost (Or.inl one_ne_zero)]
    norm_num
  refine ⟨hmax, ?_, ?_, ?_⟩
  · rw [bostPullbackFiltration_id]
    refine Fin.forall_fin_succ.mpr ⟨fun _ ↦ ?_, Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun h ↦ ?_⟩⟩
    · rw [Matrix.cons_val_zero, rankShiftDegree_arakelovSlope _ 3 top_ne_bot,
        arakelovSlope_adelicTwistDegree_top, zero_add]
    · rw [Matrix.cons_val_succ, Matrix.cons_val_zero,
        rankShiftDegree_arakelovSlope _ 3 span_e0_ne_bot_bost, arakelovSlope_def,
        adelicTwistDegree_refl_span_e0_bost, zero_div, zero_add]
    · exact absurd rfl h
  · rw [bostPullbackFiltration_id, flag3_weighted_sum_bost _ (ℚ ∙ ![(1 : ℚ), 0]) 1 2 5,
      hd_top, hd_L0, rankShiftDegree_bot]
    norm_num
  · rw [bostPullbackFiltration_id,
      flag3_bostFiltrationBound_bost _ (finrank_span_pair_bost (Or.inl one_ne_zero)) 1 2 5, hmax]
    norm_num

/-- **Untwisted adelic equality witness over `ℚ²`** via `bostSubspacePullbackFiltration`. -/
theorem bostRatFinTwo_adelicTwist_eq :
    let d₀ := adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    let E := bostSubspacePullbackFiltration ⊤ (LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))
      ![⊤, ℚ ∙ ![(1 : ℚ), 0], ⊥]
    let γ : Fin 3 → ℝ := ![1, 2, 3]
    γ 0 * d₀ ⊤ + ∑ j : Fin 2, (γ j.succ - γ j.castSucc) * d₀ (E j.succ) =
      bostFiltrationBound d₀ ⊤ E γ := by
  dsimp only
  rw [bostSubspacePullbackFiltration_top_left, bostPullbackFiltration_id,
    flag3_weighted_sum_bost _ (ℚ ∙ ![(1 : ℚ), 0]) 1 2 3,
    flag3_bostFiltrationBound_bost _ (finrank_span_pair_bost (Or.inl one_ne_zero)) 1 2 3,
    adelicTwistDegree_top, adelicTwistDegree_refl_span_e0_bost, adelicTwistDegree_bot,
    maximalArakelovSlope_adelicTwist_refl_top_bost]
  norm_num

/-- **Strict inequality witness on `subspaceBoostDegree` over `ℚ²`**: boosting along `L₀` with
weight `1` leaves `L₁ = ℚ ∙ ![0, 1]` non-destabilizing, and along `![⊤, L₁, ⊥]` with
`γ = ![1, 2, 3]` Bost's weighted sum equals `1 < 3 = bostFiltrationBound`. -/
theorem bostRatFinTwo_subspaceBoost_nondestabilizing_lt :
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let L₁ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(0 : ℚ), 1]
    let d := subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
    let E : Fin 3 → Submodule ℚ (Fin 2 → ℚ) := ![⊤, L₁, ⊥]
    let γ : Fin 3 → ℝ := ![1, 2, 3]
    have : IsArakelovDegree d := isArakelovDegree_subspaceBoostDegree L₀ zero_le_one
    ¬ (L₁ ≤ maximalDestabilizing d top_ne_bot) ∧
      γ 0 * d ⊤ + ∑ j : Fin 2, (γ j.succ - γ j.castSucc) * d (E j.succ) = 1 ∧
      bostFiltrationBound d ⊤ E γ = 3 ∧
      γ 0 * d ⊤ + ∑ j : Fin 2, (γ j.succ - γ j.castSucc) * d (E j.succ) <
        bostFiltrationBound d ⊤ E γ := by
  dsimp only
  let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
  let L₁ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(0 : ℚ), 1]
  let d := subspaceBoostDegree (adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))) L₀ 1
  let _ : IsArakelovDegree d := isArakelovDegree_subspaceBoostDegree L₀ zero_le_one
  obtain ⟨_, _, hstep1, _, hslope0, _⟩ := harderNarasimhanFiltration_subspaceBoostDegree_rat_fin_two
  have hmax_sub : maximalDestabilizing d (top_ne_bot : (⊤ : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥) = L₀ :=
    (harderNarasimhanFiltration d).step_one_eq_maximalDestabilizing.symm.trans hstep1
  have hmax_slope : maximalArakelovSlope d ⊤ = 1 :=
    (harderNarasimhanFiltration d).slope_zero_eq_maximalArakelovSlope.symm.trans hslope0
  have hinf_bot : L₁ ⊓ L₀ = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hv1, hv0⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv0
    have hb0 : b = 0 := by simpa using congrFun hb 0
    have ha1 : a = 0 := by
      have h1 := congrFun hb 1
      simp [hb0] at h1
      exact h1.symm
    simp [ha1]
  have hd_L1 : d L₁ = 0 := by
    change subspaceBoostDegree _ L₀ 1 L₁ = 0
    rw [subspaceBoostDegree_def, hinf_bot, adelicTwistDegree_refl_span_e1_bost, finrank_bot]
    norm_num
  have hd_top : d ⊤ = 1 := by
    change subspaceBoostDegree _ L₀ 1 ⊤ = 1
    rw [subspaceBoostDegree_def, top_inf_eq, adelicTwistDegree_top,
      finrank_span_pair_bost (Or.inl one_ne_zero)]
    norm_num
  have hnot_le : ¬ (L₁ ≤ maximalDestabilizing d top_ne_bot) := by
    rw [hmax_sub]
    intro hle
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle (Submodule.mem_span_singleton_self _))
    have h1 := congrFun hc 1
    norm_num at h1
  rw [flag3_weighted_sum_bost d L₁ 1 2 3,
    flag3_bostFiltrationBound_bost d (finrank_span_pair_bost (a := 0) (Or.inr one_ne_zero)) 1 2 3,
    hd_top, hd_L1, show d ⊥ = 0 from subspaceBoostDegree_bot L₀ 1, hmax_slope]
  exact ⟨hnot_le, by norm_num, by norm_num, by norm_num⟩

/-- **Strict inequality witness on a slope-semistable adelic bundle over `ℚ²`**: along the diagonal
flag `![⊤, ℚ ∙ ![1, 1], ⊥]` with `γ = ![1, 2, 3]`, Bost's sum equals `-(Real.log 2 / 2) < 0`. -/
theorem bostRatFinTwo_adelicTwist_diagonal_lt :
    let d₀ := adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    let E : Fin 3 → Submodule ℚ (Fin 2 → ℚ) := ![⊤, ℚ ∙ ![(1 : ℚ), 1], ⊥]
    let γ : Fin 3 → ℝ := ![1, 2, 3]
    γ 0 * d₀ ⊤ + ∑ j : Fin 2, (γ j.succ - γ j.castSucc) * d₀ (E j.succ) = -(Real.log 2 / 2) ∧
      bostFiltrationBound d₀ ⊤ E γ = 0 ∧
      γ 0 * d₀ ⊤ + ∑ j : Fin 2, (γ j.succ - γ j.castSucc) * d₀ (E j.succ) <
        bostFiltrationBound d₀ ⊤ E γ := by
  dsimp only
  rw [flag3_weighted_sum_bost _ (ℚ ∙ ![(1 : ℚ), 1]) 1 2 3,
    flag3_bostFiltrationBound_bost _ (finrank_span_pair_bost (b := 1) (Or.inl one_ne_zero)) 1 2 3,
    adelicTwistDegree_top, adelicTwistDegree_refl_span_diag_bost, adelicTwistDegree_bot,
    maximalArakelovSlope_adelicTwist_refl_top_bost, mul_zero]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨by ring, by ring, by linarith⟩

/-- **Counterexample over `ℚ²` when weight monotonicity is dropped**: on `adelicTwistDegree` along
`E = ![⊤, ℚ ∙ ![1, 1], ⊥]` with nonnegative non-monotone weights `γ = ![1, 0, 0]`, Bost's bound
fails (`0 < Real.log 2 / 2`). -/
theorem bostRatFinTwo_not_monotone_counterexample :
    let d₀ := adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    let E : Fin 3 → Submodule ℚ (Fin 2 → ℚ) := ![⊤, ℚ ∙ ![(1 : ℚ), 1], ⊥]
    let γ : Fin 3 → ℝ := ![1, 0, 0]
    Antitone E ∧ (∀ i : Fin 3, 0 ≤ γ i) ∧ ¬ Monotone γ ∧
      bostFiltrationBound d₀ ⊤ E γ <
        γ 0 * d₀ ⊤ + ∑ j : Fin 2, (γ j.succ - γ j.castSucc) * d₀ (E j.succ) := by
  dsimp only
  have hnn : ∀ i : Fin 3, 0 ≤ (![1, 0, 0] : Fin 3 → ℝ) i :=
    Fin.forall_fin_succ.mpr ⟨by norm_num, Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩
  have hnot_mono : ¬ Monotone (![1, 0, 0] : Fin 3 → ℝ) := fun hmono ↦ by
    have h01 := hmono (show (0 : Fin 3) ≤ 1 by decide)
    norm_num at h01
  rw [flag3_weighted_sum_bost _ (ℚ ∙ ![(1 : ℚ), 1]) 1 0 0,
    flag3_bostFiltrationBound_bost _ (finrank_span_pair_bost (b := 1) (Or.inl one_ne_zero)) 1 0 0,
    adelicTwistDegree_top, adelicTwistDegree_refl_span_diag_bost, adelicTwistDegree_bot,
    maximalArakelovSlope_adelicTwist_refl_top_bost, mul_zero]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨antitone_flag_three_bost _, hnn, hnot_mono, by linarith⟩
end BostRatFinTwoWitnesses

end Submodule
