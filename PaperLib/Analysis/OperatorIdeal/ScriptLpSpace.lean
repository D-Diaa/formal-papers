module

public import PaperLib.Analysis.OperatorIdeal.MaureyStableSumming

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# `ℒ_q`-Spaces and the Diestel--Jarchow--Tonge `C₀(ℕ) → Y` Summing Theorem

Theory (under standard Lean axioms) of Lindenstrauss--Pełczyński `ℒ_q`-spaces (`1 ≤ q ≤ ∞`), their
Rademacher cotype
and cotype index, and the Diestel--Jarchow--Tonge Corollary 10.10 summing theorem for operators out
of `C₀(ℕ, 𝕜)`:

1. **Definition (`TauCeti.IsScriptLpSpace`)**: a normed space `Y` over `𝕜` is an `ℒ_q`-space if
   there exists `λ ≥ 1` such that every finite-dimensional subspace `E ≤ Y` embeds into a
   finite-dimensional subspace `F ≤ Y` that is `λ`-isomorphic to `PiLp q (fun _ : Fin n ↦ 𝕜)`.
2. **Cotype and exact cotype index**: every `ℒ_q`-space (`2 ≤ q < ∞`) has Rademacher cotype `q`
   (`TauCeti.IsScriptLpSpace.hasCotype`), satisfies `cotypeIndex Y ≤ q`
   (`TauCeti.IsScriptLpSpace.cotypeIndex_le`), and has exact `cotypeIndex Y = q` when
   infinite-dimensional (`TauCeti.IsScriptLpSpace.cotypeIndex_eq`).
3. **Diestel--Jarchow--Tonge Corollary 10.10**: for `2 ≤ q < r < ∞` and any `ℒ_q`-space `Y`, every
   bounded operator `C₀(ℕ, 𝕜) → Y` is absolutely `r`-summing
   (`TauCeti.IsScriptLpSpace.mem_absolutelySummingOperators_zeroAtInfty`).
4. **Non-vacuity witnesses**: `lp (fun _ : ℕ ↦ 𝕜) q` is an `ℒ_q`-space for `1 ≤ q < ∞`
   (`lp.isScriptLpSpace`), while `lp (fun _ : ℕ ↦ 𝕜) ∞` is not an `ℒ_q`-space for `2 ≤ q < ∞`
   (`TauCeti.not_isScriptLpSpace_lp_top`).

## Main declarations

- `TauCeti.IsScriptLpSpace`, `TauCeti.isScriptLpSpace_def`.
- `TauCeti.IsScriptLpSpace.hasCotype`, `TauCeti.IsScriptLpSpace.cotypeIndex_le`,
  `TauCeti.IsScriptLpSpace.cotypeIndex_eq`.
- `TauCeti.IsScriptLpSpace.mem_absolutelySummingOperators_zeroAtInfty`.
- `lp.isScriptLpSpace`, `TauCeti.not_isScriptLpSpace_lp_top`.
-/

public section

noncomputable section

open Filter Finset Real
open scoped BigOperators ENNReal NNReal Topology ZeroAtInfty

private lemma piLp_norm_mono {ι : Type*} [Fintype ι] {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {p : ℝ≥0∞} (hp : 0 < p.toReal)
    {x : ι → E} {y : ι → F} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) :
    ‖WithLp.toLp p x‖ ≤ ‖WithLp.toLp p y‖ := by
  rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
  exact Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity)
    (sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (h i) hp.le) (by positivity)

private lemma exists_finrank_submodule {𝕜 Y : Type*} [DivisionRing 𝕜] [AddCommGroup Y]
    [Module 𝕜 Y] (hinf : ¬FiniteDimensional 𝕜 Y) :
    ∀ k : ℕ, ∃ E : Submodule 𝕜 Y, FiniteDimensional 𝕜 E ∧ Module.finrank 𝕜 E = k := by
  intro k; induction k with
  | zero => exact ⟨⊥, inferInstance, finrank_bot 𝕜 Y⟩
  | succ k ih =>
    obtain ⟨E, hEfin, hErank⟩ := ih
    have hne : E ≠ ⊤ := fun h ↦ hinf (by
      rw [h] at hEfin; exact Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := Y)))
    obtain ⟨x, hx⟩ : ∃ x : Y, x ∉ E := by
      by_contra hall; push Not at hall; exact hne (eq_top_iff.2 fun x _ ↦ hall x)
    have hinf_bot : E ⊓ Submodule.span 𝕜 {x} = ⊥ := eq_bot_iff.2 fun y ⟨hyE, hyx⟩ ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hyx
      by_cases hc : c = 0
      · simp [hc]
      · exact (hx (by simpa [hc] using E.smul_mem c⁻¹ hyE)).elim
    refine ⟨E ⊔ Submodule.span 𝕜 {x}, inferInstance, ?_⟩
    have h := Submodule.finrank_sup_add_finrank_inf_eq E (Submodule.span 𝕜 {x})
    rwa [hinf_bot, finrank_bot, add_zero, hErank,
      finrank_span_singleton (fun h0 ↦ hx (by rw [h0]; exact E.zero_mem))] at h

namespace TauCeti

/-- A normed space `Y` over `𝕜` is an **`ℒ_q`-space** (`1 ≤ q ≤ ∞`, Lindenstrauss--Pełczyński) if
there exists `λ ≥ 1` such that every finite-dimensional subspace `E ≤ Y` is contained in a
finite-dimensional subspace `F ≤ Y` that is `λ`-isomorphic to `PiLp q (fun _ : Fin n ↦ 𝕜)`. -/
def IsScriptLpSpace (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] : Prop :=
  ∃ lam : ℝ, 1 ≤ lam ∧
    ∀ E : Submodule 𝕜 Y, FiniteDimensional 𝕜 E →
      ∃ F : Submodule 𝕜 Y, E ≤ F ∧ FiniteDimensional 𝕜 F ∧
        ∃ (n : ℕ) (e : F ≃L[𝕜] PiLp q (fun _ : Fin n ↦ 𝕜)),
          ‖(e : F →L[𝕜] PiLp q (fun _ : Fin n ↦ 𝕜))‖ *
            ‖(e.symm : PiLp q (fun _ : Fin n ↦ 𝕜) →L[𝕜] F)‖ ≤ lam

/-- Unfolding lemma for `TauCeti.IsScriptLpSpace`. -/
theorem isScriptLpSpace_def {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    IsScriptLpSpace 𝕜 Y q ↔
      ∃ lam : ℝ, 1 ≤ lam ∧
        ∀ E : Submodule 𝕜 Y, FiniteDimensional 𝕜 E →
          ∃ F : Submodule 𝕜 Y, E ≤ F ∧ FiniteDimensional 𝕜 F ∧
            ∃ (n : ℕ) (e : F ≃L[𝕜] PiLp q (fun _ : Fin n ↦ 𝕜)),
              ‖(e : F →L[𝕜] PiLp q (fun _ : Fin n ↦ 𝕜))‖ *
                ‖(e.symm : PiLp q (fun _ : Fin n ↦ 𝕜) →L[𝕜] F)‖ ≤ lam := Iff.rfl

/-- Every `ℒ_q`-space (`2 ≤ q < ∞`) has Rademacher cotype `q`. -/
theorem IsScriptLpSpace.hasCotype {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q) (hq_top : q ≠ ∞) (hY : IsScriptLpSpace 𝕜 Y q) :
    ∃ C : ℝ≥0, HasCotype Y q C := by
  obtain ⟨lam, hlam1, hlam⟩ := hY
  have hq0 : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq_top
  set C₀ : ℝ≥0 := Real.toNNReal √(3 * (2 * (max 1 ⌈q.toReal / 2⌉₊ : ℝ) - 1))
  refine ⟨Real.toNNReal lam * C₀, hasCotype_iff.2 fun n y ↦ ?_⟩
  obtain ⟨F, hEF, _, m, e, he⟩ := hlam _ (FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y))
  have hyF (i : Fin n) : y i ∈ F := hEF (Submodule.subset_span ⟨i, rfl⟩)
  let z : Fin n → PiLp q (fun _ : Fin m ↦ 𝕜) := fun i ↦ e ⟨y i, hyF i⟩
  have hpi := (hasCotype_iff.1 (hasCotype_piLp (𝕜 := 𝕜) (κ := Fin m) hq2 hq_top)) n z
  have hL : ‖WithLp.toLp q y‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖WithLp.toLp q z‖ := by
    rw [show ‖e.symm.toContinuousLinearMap‖ * ‖WithLp.toLp q z‖ =
        ‖WithLp.toLp q (fun i ↦ ‖e.symm.toContinuousLinearMap‖ * ‖z i‖)‖ by
      rw [← PiLp.norm_norm (WithLp.toLp q z), ← norm_smul_of_nonneg (norm_nonneg _)]; rfl]
    exact piLp_norm_mono hq0 fun i ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : ‖y i‖ = ‖(⟨y i, hyF i⟩ : F)‖ := rfl
      rw [h1, ← e.symm_apply_apply ⟨y i, hyF i⟩]; exact e.symm.toContinuousLinearMap.le_opNorm _
  have hR : rademacherSecondMoment z ≤ ‖e.toContinuousLinearMap‖ * rademacherSecondMoment y := by
    rw [rademacherSecondMoment_def, rademacherSecondMoment_def,
      ← Real.sqrt_sq (norm_nonneg e.toContinuousLinearMap),
      ← Real.sqrt_mul (sq_nonneg _), mul_expect]
    refine Real.sqrt_le_sqrt (expect_le_expect fun ε _ ↦ ?_)
    have hsum : ∑ i : Fin n, ε i • z i = e (∑ i : Fin n, ε i • (⟨y i, hyF i⟩ : F)) := by
      rw [map_sum]; exact sum_congr rfl fun i _ ↦ by rw [Units.smul_def, Units.smul_def, map_zsmul]
    have hcoe : ‖∑ i : Fin n, ε i • (⟨y i, hyF i⟩ : F)‖ = ‖∑ i : Fin n, ε i • y i‖ :=
      congrArg norm (show ((∑ i : Fin n, ε i • (⟨y i, hyF i⟩ : F) : F) : Y) =
        ∑ i : Fin n, ε i • y i by simp [Units.smul_def])
    rw [hsum, ← mul_pow, ← hcoe]
    exact pow_le_pow_left₀ (norm_nonneg _) (e.toContinuousLinearMap.le_opNorm _) 2
  have hrm_nn : 0 ≤ rademacherSecondMoment y := by rw [rademacherSecondMoment_def]; positivity
  calc ‖WithLp.toLp q y‖
      ≤ ‖e.symm.toContinuousLinearMap‖ * ((C₀ : ℝ) *
          (‖e.toContinuousLinearMap‖ * rademacherSecondMoment y)) :=
        hL.trans (mul_le_mul_of_nonneg_left
          (hpi.trans (mul_le_mul_of_nonneg_left hR C₀.coe_nonneg)) (norm_nonneg _))
    _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * (C₀ : ℝ) *
          rademacherSecondMoment y := by ring
    _ ≤ ((Real.toNNReal lam * C₀ : ℝ≥0) : ℝ) * rademacherSecondMoment y := by
        rw [NNReal.coe_mul, Real.coe_toNNReal lam (by linarith)]; gcongr

/-- Every `ℒ_q`-space (`2 ≤ q < ∞`) satisfies `cotypeIndex Y ≤ q`. -/
theorem IsScriptLpSpace.cotypeIndex_le {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q) (hq_top : q ≠ ∞)
    (hY : IsScriptLpSpace 𝕜 Y q) : cotypeIndex Y ≤ q := by
  obtain ⟨C, hC⟩ := hY.hasCotype hq2 hq_top; exact hC.cotypeIndex_le hq2

/-- Every infinite-dimensional `ℒ_q`-space (`2 ≤ q < ∞`) has exact cotype index `q`. -/
theorem IsScriptLpSpace.cotypeIndex_eq {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q) (hq_top : q ≠ ∞)
    (hinf : ¬FiniteDimensional 𝕜 Y) (hY : IsScriptLpSpace 𝕜 Y q) : cotypeIndex Y = q := by
  classical
  refine le_antisymm (hY.cotypeIndex_le hq2 hq_top) ?_
  obtain ⟨lam, hlam1, hlam⟩ := hY
  have hq0 : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq_top
  refine FinitelyFactorsLpInfty.le_cotypeIndex (𝕜 := 𝕜) (p := q)
    (finitelyFactorsLpInfty_iff.2 ⟨lam, finitelyFactorsLpInftyWith_iff.2
      ⟨Fact.out, by linarith, fun k ↦ ?_⟩⟩)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨0, 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ by simp, by simp; linarith⟩
  obtain ⟨E, hEfin, hErank⟩ := exists_finrank_submodule (𝕜 := 𝕜) hinf k
  obtain ⟨F, hEF, _, m, e, he⟩ := hlam E hEfin
  have hkm : k ≤ m := by
    have h1 := Submodule.finrank_mono hEF
    rw [e.toLinearEquiv.finrank_eq,
      (PiLp.continuousLinearEquiv q 𝕜 (fun _ : Fin m ↦ 𝕜)).toLinearEquiv.finrank_eq,
      Module.finrank_fin_fun] at h1
    linarith
  have heinv_pos : 0 < ‖e.symm.toContinuousLinearMap‖ := (norm_nonneg _).lt_of_ne' fun h0 ↦ by
    let e0 : PiLp q (fun _ : Fin m ↦ 𝕜) := PiLp.single q ⟨0, hk_pos.trans_le hkm⟩ (1 : 𝕜)
    have h1 := e.toContinuousLinearMap.le_opNorm (e.symm e0)
    change ‖e (e.symm e0)‖ ≤ _ at h1
    rw [e.apply_symm_apply, PiLp.norm_single, norm_one] at h1
    have h2 : ‖e.symm e0‖ = 0 :=
      le_antisymm (by simpa [h0] using e.symm.toContinuousLinearMap.le_opNorm e0) (norm_nonneg _)
    rw [h2, mul_zero] at h1; linarith
  let ι : (Fin k → 𝕜) →L[𝕜] PiLp q (fun _ : Fin m ↦ 𝕜) := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ WithLp.toLp q (fun j : Fin m ↦ if h : j.1 < k then a ⟨j.1, h⟩ else 0)
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> simp }
  have hι_norm (a : Fin k → 𝕜) : ‖ι a‖ = ‖WithLp.toLp q a‖ := by
    rw [PiLp.norm_eq_sum hq0, PiLp.norm_eq_sum hq0]; congr 1
    rw [← sum_subset (subset_univ (univ.image (Fin.castLE hkm))) fun j _ hj ↦ by
      have hnot : ¬j.1 < k := fun h ↦ hj (mem_image.2 ⟨⟨j.1, h⟩, mem_univ _, Fin.ext rfl⟩)
      simp [ι, hnot, Real.zero_rpow hq0.ne'],
      sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hkm h]
    exact sum_congr rfl fun j _ ↦ by simp [ι, j.2]
  let c : 𝕜 := (‖e.symm.toContinuousLinearMap‖ : 𝕜)
  let R : (Fin k → 𝕜) →L[𝕜] Y :=
    c⁻¹ • (F.subtypeL.comp (e.symm.toContinuousLinearMap.comp ι))
  let coordF (i : Fin k) : StrongDual 𝕜 F := c •
    (((ContinuousLinearMap.proj (Fin.castLE hkm i)).comp
      (PiLp.continuousLinearEquiv q 𝕜 _).toContinuousLinearMap).comp e.toContinuousLinearMap)
  choose φ hφ_ext hφ_norm using fun i : Fin k ↦ exists_extension_norm_eq F (coordF i)
  have hc_ne : c ≠ 0 := by
    intro h; apply heinv_pos.ne'
    have := congrArg norm h; rwa [RCLike.norm_ofReal, abs_of_pos heinv_pos, norm_zero] at this
  refine ⟨R, ContinuousLinearMap.pi φ, fun a ↦ funext fun i ↦ ?_, fun a ↦ ?_, ?_⟩
  · change φ i (c⁻¹ • (e.symm (ι a) : Y)) = a i
    rw [map_smul, hφ_ext i (e.symm (ι a))]
    change c⁻¹ • (c • (e (e.symm (ι a))).ofLp (Fin.castLE hkm i)) = a i
    rw [e.apply_symm_apply, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]; simp [ι, i.2]
  · change ‖c⁻¹ • (e.symm (ι a) : Y)‖ ≤ _
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos heinv_pos]
    exact (mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm _)
      (inv_nonneg.2 heinv_pos.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ heinv_pos.ne', one_mul, hι_norm])
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun y ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ((φ i).le_opNorm y).trans <|
        mul_le_mul_of_nonneg_right (by
          rw [hφ_norm i]; refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z ↦ ?_
          change ‖c • (e z).ofLp (Fin.castLE hkm i)‖ ≤ lam * ‖z‖
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos heinv_pos]
          exact (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (e z) _).trans
            (e.toContinuousLinearMap.le_opNorm z)) heinv_pos.le).trans (by
              rw [← mul_assoc, mul_comm ‖e.symm.toContinuousLinearMap‖]; gcongr)) (norm_nonneg y)

/-- **Diestel--Jarchow--Tonge Corollary 10.10.** If `Y` is an `ℒ_q`-space (`2 ≤ q < ∞`) and
`q < r < ∞`, then every bounded linear operator `T : C₀(ℕ, 𝕜) →L[𝕜] Y` is absolutely
`r`-summing. -/
theorem IsScriptLpSpace.mem_absolutelySummingOperators_zeroAtInfty {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hq2 : 2 ≤ q) (hqr : q < r) (hr_top : r ≠ ∞) (hY : IsScriptLpSpace 𝕜 Y q)
    (T : ZeroAtInftyContinuousMap ℕ 𝕜 →L[𝕜] Y) :
    T ∈ absolutelySummingOperators 𝕜 r (ZeroAtInftyContinuousMap ℕ 𝕜) Y := by
  classical
  obtain ⟨lam, hlam1, hlam⟩ := hY
  have hr0 : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr_top
  obtain ⟨C, hC_nn, hMaurey⟩ :=
    ContinuousLinearMap.exists_summingENorm_piLp_top_le (𝕜 := 𝕜) hq2 hqr hr_top
  rw [mem_absolutelySummingOperators]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := lam * C * ‖T‖))
  rw [ContinuousLinearMap.summingENorm_le_ofReal_iff (by positivity)]; intro n f
  have htrunc (N : ℕ) : ‖WithLp.toLp r (fun i : Fin n ↦
        T (ZeroAtInftyContinuousMap.indicatorCLM 𝕜 (Finset.range N : Set ℕ) (f i)))‖ ≤
      lam * C * ‖T‖ * weakLpNorm (𝕜 := 𝕜) r f := by
    let ιNₗ : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →ₗ[𝕜] ZeroAtInftyContinuousMap ℕ 𝕜 :=
      { toFun := fun a ↦ ∑ m : Fin N, ZeroAtInftyContinuousMap.single (m : ℕ) (a.ofLp m)
        map_add' := fun a₁ a₂ ↦ by
          ext k; simp only [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, FunLike.coe_add,
            Pi.add_apply, ZeroAtInftyContinuousMap.single_apply, WithLp.ofLp_add]
          rw [← sum_add_distrib]; exact sum_congr rfl fun m _ ↦ by split_ifs <;> simp
        map_smul' := fun c a ↦ by
          ext k; simp only [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, FunLike.coe_smul,
            Pi.smul_apply, ZeroAtInftyContinuousMap.single_apply, WithLp.ofLp_smul, smul_eq_mul,
            RingHom.id_apply]
          rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by split_ifs <;> simp }
    have hιN_bdd (a : PiLp ∞ (fun _ : Fin N ↦ 𝕜)) : ‖ιNₗ a‖ ≤ 1 * ‖a‖ := by
      rw [one_mul]; refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg a)).2 fun k ↦ ?_
      change ‖(∑ m : Fin N, ZeroAtInftyContinuousMap.single (m : ℕ) (a.ofLp m)) k‖ ≤ ‖a‖
      rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
      by_cases hk : k < N
      · rw [sum_eq_single ⟨k, hk⟩ (fun m _ hm ↦ by
            have hne : k ≠ m.1 := fun h ↦ hm (Fin.ext h.symm)
            simp [ZeroAtInftyContinuousMap.single_apply, hne])
          (fun h ↦ absurd (mem_univ _) h), ZeroAtInftyContinuousMap.single_eq_same]
        exact PiLp.norm_apply_le a ⟨k, hk⟩
      · rw [sum_eq_zero fun m _ ↦ by
            have hne : k ≠ m.1 := fun h ↦ hk (h ▸ m.2)
            simp [ZeroAtInftyContinuousMap.single_apply, hne], norm_zero]; exact norm_nonneg a
    let ιN := ιNₗ.mkContinuous 1 hιN_bdd
    have hιN_norm : ‖ιN‖ ≤ 1 := ιNₗ.mkContinuous_norm_le zero_le_one hιN_bdd
    let ρNₗ : ZeroAtInftyContinuousMap ℕ 𝕜 →ₗ[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜) :=
      ⟨⟨fun g ↦ WithLp.toLp ∞ (fun m : Fin N ↦ g m.1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hρN_bdd (g : ZeroAtInftyContinuousMap ℕ 𝕜) : ‖ρNₗ g‖ ≤ 1 * ‖g‖ := by
      rw [one_mul, PiLp.norm_eq_ciSup]
      exact Real.iSup_le (fun m ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm g m.1) (norm_nonneg g)
    let ρN := ρNₗ.mkContinuous 1 hρN_bdd
    have hρN_norm : ‖ρN‖ ≤ 1 := ρNₗ.mkContinuous_norm_le zero_le_one hρN_bdd
    have hind_eq (g : ZeroAtInftyContinuousMap ℕ 𝕜) :
        ZeroAtInftyContinuousMap.indicatorCLM 𝕜 (Finset.range N : Set ℕ) g = ιN (ρN g) := by
      rw [ZeroAtInftyContinuousMap.indicatorCLM_finset_apply]
      exact (Fin.sum_univ_eq_sum_range (fun m ↦ ZeroAtInftyContinuousMap.single m (g m)) N).symm
    obtain ⟨F, hEF, _, m, e, he⟩ := hlam _ (Module.Finite.range (T.comp ιN).toLinearMap)
    let cod : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] F :=
      (T.comp ιN).codRestrict F fun a ↦ hEF ⟨a, rfl⟩
    let V : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] PiLp q (fun _ : Fin m ↦ 𝕜) :=
      e.toContinuousLinearMap.comp cod
    have hV_norm : ‖V‖ ≤ ‖e.toContinuousLinearMap‖ * ‖T‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <| mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun a ↦
          ((T.comp ιN).le_opNorm a).trans (mul_le_mul_of_nonneg_right
            ((ContinuousLinearMap.opNorm_comp_le T ιN).trans
              (mul_le_of_le_one_right (norm_nonneg T) hιN_norm)) (norm_nonneg a))) (norm_nonneg _)
    have hVM := (ContinuousLinearMap.summingENorm_le_ofReal_iff
      (mul_nonneg hC_nn (norm_nonneg V))).1 (hMaurey V) n (fun i ↦ ρN (f i))
    have hweak : weakLpNorm (𝕜 := 𝕜) r (fun i ↦ ρN (f i)) ≤ weakLpNorm (𝕜 := 𝕜) r f := by
      rw [weakLpNorm_le_iff r _ (apply_nonneg _ _)]; intro φ
      exact (norm_eval_le_weakLpNorm (𝕜 := 𝕜) r f (φ.comp ρN)).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le φ ρN).trans
          (mul_le_of_le_one_right (norm_nonneg φ) hρN_norm)) (apply_nonneg _ _))
    have hL : ‖WithLp.toLp r (fun i : Fin n ↦ T (ιN (ρN (f i))))‖ ≤
        ‖e.symm.toContinuousLinearMap‖ * ‖WithLp.toLp r (fun i : Fin n ↦ V (ρN (f i)))‖ := by
      rw [show ‖e.symm.toContinuousLinearMap‖ * ‖WithLp.toLp r (fun i ↦ V (ρN (f i)))‖ =
          ‖WithLp.toLp r (fun i ↦ ‖e.symm.toContinuousLinearMap‖ * ‖V (ρN (f i))‖)‖ by
        rw [← PiLp.norm_norm (WithLp.toLp r _), ← norm_smul_of_nonneg (norm_nonneg _)]; rfl]
      exact piLp_norm_mono hr0 fun i ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have h := e.symm.toContinuousLinearMap.le_opNorm (V (ρN (f i)))
        have happly : ((e.symm (V (ρN (f i))) : F) : Y) = T (ιN (ρN (f i))) :=
          congrArg Subtype.val (e.symm_apply_apply (cod (ρN (f i))))
        rwa [← happly]
    simp_rw [hind_eq]
    calc ‖WithLp.toLp r (fun i : Fin n ↦ T (ιN (ρN (f i))))‖
        ≤ ‖e.symm.toContinuousLinearMap‖ *
            (C * (‖e.toContinuousLinearMap‖ * ‖T‖) * weakLpNorm (𝕜 := 𝕜) r f) :=
          hL.trans (mul_le_mul_of_nonneg_left (hVM.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hV_norm hC_nn) hweak (apply_nonneg _ _) (by positivity)))
            (norm_nonneg _))
      _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * C * ‖T‖ *
            weakLpNorm (𝕜 := 𝕜) r f := by ring
      _ ≤ lam * C * ‖T‖ * weakLpNorm (𝕜 := 𝕜) r f := by gcongr
  refine le_of_tendsto (((PiLp.continuous_toLp r _).norm.tendsto _).comp <|
    tendsto_pi_nhds.2 fun i ↦ (T.continuous.tendsto (f i)).comp <|
      ZeroAtInftyContinuousMap.tendsto_indicatorCLM 𝕜 (s := fun N : ℕ ↦ (Finset.range N : Set ℕ))
        (fun m ↦ eventually_atTop.2 ⟨m + 1, fun N hN ↦ Finset.mem_range.2 hN⟩) (f i))
    (Eventually.of_forall htrunc)

/-- Negative `[Nontrivial]` witness: `ℓ_∞(ℕ, 𝕜)` is not an `ℒ_q`-space (`2 ≤ q < ∞`). -/
theorem not_isScriptLpSpace_lp_top (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq2 : 2 ≤ q) (hq_top : q ≠ ∞) : ¬IsScriptLpSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) q := by
  intro h; have hle := h.cotypeIndex_le hq2 hq_top
  rw [cotypeIndex_lp_top 𝕜] at hle; exact hq_top (top_le_iff.1 hle)

end TauCeti

/-! ### Positive witness: `ℓ_q(ℕ, 𝕜)` is an `ℒ_q`-space (`1 ≤ q < ∞`) -/

private lemma lp_fin_embed_norm {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq0 : 0 < q.toReal) (N : ℕ) (a : PiLp q (fun _ : Fin N ↦ 𝕜)) :
    ‖∑ m : Fin N, lp.single (E := fun _ : ℕ ↦ 𝕜) q (m : ℕ) (a.ofLp m)‖ = ‖a‖ := by
  classical
  let f : ℕ → 𝕜 := fun m ↦ if hm : m < N then a.ofLp ⟨m, hm⟩ else 0
  have h1 : (∑ m : Fin N, lp.single (E := fun _ : ℕ ↦ 𝕜) q (m : ℕ) (a.ofLp m)) =
      ∑ m ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ 𝕜) q m (f m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) q m (f m)) N]
    exact sum_congr rfl fun m _ ↦ by simp [f, m.2]
  rw [h1, PiLp.norm_eq_sum hq0]
  have hpow := lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) hq0 f (Finset.range N)
  have h2 := congrArg (· ^ (1 / q.toReal)) hpow
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one] at h2
  rw [h2]; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ ‖f m‖ ^ q.toReal) N]
  exact sum_congr rfl fun m _ ↦ by simp [f, m.2]

private lemma lp_fin_embed_apply {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞}
    (N : ℕ) (a : PiLp q (fun _ : Fin N ↦ 𝕜)) (m : Fin N) :
    (∑ j : Fin N, lp.single (E := fun _ : ℕ ↦ 𝕜) q (j : ℕ) (a.ofLp j)) m.1 = a.ofLp m := by
  classical
  let ev : lp (fun _ : ℕ ↦ 𝕜) q →+ 𝕜 := ⟨⟨fun z ↦ z m.1, rfl⟩, fun _ _ ↦ rfl⟩
  change ev (∑ j : Fin N, lp.single q (j : ℕ) (a.ofLp j)) = a.ofLp m
  rw [map_sum, sum_eq_single m (fun j _ hjm ↦ by
    change lp.single (E := fun _ : ℕ ↦ 𝕜) q (j : ℕ) (a.ofLp j) m.1 = 0
    simp [lp.single_apply, Fin.val_ne_of_ne hjm.symm]) (fun h ↦ absurd (mem_univ m) h)]
  change lp.single (E := fun _ : ℕ ↦ 𝕜) q (m : ℕ) (a.ofLp m) m.1 = a.ofLp m
  simp [lp.single_apply]

private lemma exists_perturb_equiv_of_opNorm_le {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (R : X →L[𝕜] X) (hR : ‖R‖ ≤ 1 / 4) :
    ∃ U : X ≃L[𝕜] X, (∀ x, U x = x - R x) ∧
      ‖U.toContinuousLinearMap‖ ≤ 5 / 4 ∧ ‖U.symm.toContinuousLinearMap‖ ≤ 4 / 3 := by
  let u := Units.oneSub R (by linarith : ‖R‖ < 1)
  let U : X ≃L[𝕜] X :=
    { toFun := u.val
      invFun := u.inv
      left_inv := fun x ↦ by change (u.inv * u.val) x = x; rw [u.inv_val]; rfl
      right_inv := fun x ↦ by change (u.val * u.inv) x = x; rw [u.val_inv]; rfl
      map_add' := map_add u.val
      map_smul' := map_smul u.val
      continuous_toFun := u.val.continuous
      continuous_invFun := u.inv.continuous }
  have hU_apply (x : X) : U x = x - R x := by
    change u.val x = x - R x; rw [Units.val_oneSub]; rfl
  have hU_norm : ‖U.toContinuousLinearMap‖ ≤ 5 / 4 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by
      change ‖U x‖ ≤ _; rw [hU_apply]
      linarith [norm_sub_le x (R x), R.le_opNorm x,
        mul_le_mul_of_nonneg_right hR (norm_nonneg x)]
  have hUinv_norm : ‖U.symm.toContinuousLinearMap‖ ≤ 4 / 3 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by
      change ‖U.symm x‖ ≤ _
      have hid : U.symm x = x + R (U.symm x) := by
        have h1 : U (U.symm x) = x := U.apply_symm_apply x
        rw [hU_apply] at h1; exact eq_add_of_sub_eq h1
      have h1 : ‖U.symm x‖ = ‖x + R (U.symm x)‖ := congrArg norm hid
      linarith [norm_add_le x (R (U.symm x)), R.le_opNorm (U.symm x),
        mul_le_mul_of_nonneg_right hR (norm_nonneg (U.symm x))]
  exact ⟨U, hU_apply, hU_norm, hUinv_norm⟩

namespace lp

/-- Positive `[Nontrivial]` witness: `lp (fun _ : ℕ ↦ 𝕜) q` is an `ℒ_q`-space (`1 ≤ q < ∞`). -/
theorem isScriptLpSpace (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞) :
    TauCeti.IsScriptLpSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q) q := by
  classical
  have hq0 : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq_top
  refine ⟨2, by norm_num, fun E hEfin ↦ ?_⟩
  let b := Module.finBasis 𝕜 E; let d := Module.finrank 𝕜 E
  choose φ hφ using fun i : Fin d ↦ (exists_extension_norm_eq E (⟨b.coord i,
    (b.coord i).continuous_of_finiteDimensional⟩ : StrongDual 𝕜 E)).imp fun _ h ↦ h.1
  let P : ℕ → lp (fun _ : ℕ ↦ 𝕜) q → lp (fun _ : ℕ ↦ 𝕜) q :=
    fun N x ↦ ∑ m ∈ Finset.range N, lp.single q m (x m)
  have hsum_nn : 0 ≤ ∑ i : Fin d, ‖φ i‖ := sum_nonneg fun i _ ↦ norm_nonneg (φ i)
  have hden_pos : 0 < 4 * (∑ i : Fin d, ‖φ i‖ + 1) := by linarith
  set ε : ℝ := (4 * (∑ i : Fin d, ‖φ i‖ + 1))⁻¹
  have hev : ∀ᶠ N in atTop, ∀ i : Fin d, ‖(b i : lp (fun _ : ℕ ↦ 𝕜) q) - P N (b i)‖ < ε :=
    eventually_all.2 fun i ↦ by
      have ht := ((lp.hasSum_single hq_top (b i : lp (fun _ : ℕ ↦ 𝕜) q)).comp
        tendsto_finset_range).const_sub (b i : lp (fun _ : ℕ ↦ 𝕜) q)
      rw [sub_self] at ht
      exact (tendsto_norm_zero.comp ht).eventually (gt_mem_nhds (inv_pos.2 hden_pos))
  obtain ⟨N, hN⟩ := hev.exists
  let R : lp (fun _ : ℕ ↦ 𝕜) q →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) q :=
    ∑ i : Fin d, (φ i).smulRight ((b i : lp (fun _ : ℕ ↦ 𝕜) q) - P N (b i))
  have hR_norm : ‖R‖ ≤ 1 / 4 := by
    calc ‖R‖
        ≤ ∑ i : Fin d, ‖(φ i).smulRight ((b i : lp (fun _ : ℕ ↦ 𝕜) q) - P N (b i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin d, ‖φ i‖ * ε := sum_le_sum fun i _ ↦ by
          rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul_of_nonneg_left (hN i).le (norm_nonneg _)
      _ ≤ 1 / 4 := by
          rw [← sum_mul]; dsimp [ε]
          rw [← div_eq_mul_inv, div_le_div_iff₀ hden_pos (by norm_num)]; linarith
  obtain ⟨U, hU_apply, hU_norm, hUinv_norm⟩ := exists_perturb_equiv_of_opNorm_le R hR_norm
  let ιN : PiLp q (fun _ : Fin N ↦ 𝕜) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) q :=
    { toFun := fun a ↦ ∑ m : Fin N, lp.single q (m : ℕ) (a.ofLp m)
      map_add' := fun a₁ a₂ ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, lp.single_add, sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, smul_sum]
        exact sum_congr rfl fun m _ ↦ by rw [← lp.single_smul]; rfl
      norm_map' := fun a ↦ lp_fin_embed_norm hq0 N a }
  let W : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q) := LinearMap.range ιN.toLinearMap
  let F : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q) := W.comap U.toLinearMap
  have hEF : E ≤ F := fun y hy ↦ by
    have hyb : y = ∑ i : Fin d, b.coord i ⟨y, hy⟩ • (b i : lp (fun _ : ℕ ↦ 𝕜) q) := by
      simpa only [Module.Basis.coord_apply, Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨y, hy⟩).symm
    change U y ∈ W; rw [hyb, map_sum]; refine W.sum_mem fun i _ ↦ ?_
    rw [map_smul]; refine W.smul_mem _ ?_
    have hRb : R (b i : lp (fun _ : ℕ ↦ 𝕜) q) = (b i : lp (fun _ : ℕ ↦ 𝕜) q) - P N (b i) := by
      simp only [R, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply, hφ]
      rw [sum_eq_single i (fun j _ hji ↦ by simp [Module.Basis.coord_apply, b.repr_self, hji.symm])
        (fun h ↦ absurd (mem_univ i) h)]; simp [Module.Basis.coord_apply, b.repr_self]
    rw [hU_apply, hRb, sub_sub_cancel]
    exact ⟨WithLp.toLp q (fun m : Fin N ↦ (b i : lp (fun _ : ℕ ↦ 𝕜) q) m.1),
      Fin.sum_univ_eq_sum_range (fun m ↦ lp.single q m ((b i : lp (fun _ : ℕ ↦ 𝕜) q) m)) N⟩
  let e_lin : F ≃ₗ[𝕜] PiLp q (fun _ : Fin N ↦ 𝕜) :=
    { toFun := fun y ↦ WithLp.toLp q (fun m : Fin N ↦ (U y.1) m.1)
      invFun := fun a ↦ ⟨U.symm (ιN a), by
        change U (U.symm (ιN a)) ∈ W; rw [U.apply_symm_apply]; exact ⟨a, rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext <| by
        obtain ⟨a, ha⟩ := y.2; have ha' : ιN a = U y.1 := ha
        have ha_eq : WithLp.toLp q (fun m : Fin N ↦ (U y.1) m.1) = a := by
          ext m; change (U y.1) m.1 = a.ofLp m; rw [← ha']; exact lp_fin_embed_apply N a m
        change U.symm (ιN (WithLp.toLp q (fun m : Fin N ↦ (U y.1) m.1))) = y.1
        rw [ha_eq, ha', U.symm_apply_apply]
      right_inv := fun a ↦ by ext m; simp only [U.apply_symm_apply]; exact lp_fin_embed_apply N a m
      map_add' := fun _ _ ↦ by ext m; simp
      map_smul' := fun _ _ ↦ by ext m; simp }
  have : FiniteDimensional 𝕜 F := Module.Finite.equiv e_lin.symm
  let e : F ≃L[𝕜] PiLp q (fun _ : Fin N ↦ 𝕜) := e_lin.toContinuousLinearEquiv
  have he_norm : ‖e.toContinuousLinearMap‖ ≤ 5 / 4 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ by
      have h1 : ‖e y‖ ≤ ‖U y.1‖ := by
        rw [PiLp.norm_eq_sum hq0]
        change (∑ m : Fin N, ‖(U y.1) m.1‖ ^ q.toReal) ^ (1 / q.toReal) ≤ ‖U y.1‖
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ ‖(U y.1) m‖ ^ q.toReal) N]
        exact (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity)
          (lp.sum_rpow_le_norm_rpow hq0 (U y.1) (Finset.range N)) (by positivity)).trans_eq <| by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
      exact h1.trans ((U.toContinuousLinearMap.le_opNorm y.1).trans
        (mul_le_mul_of_nonneg_right hU_norm (norm_nonneg y.1)))
  have heinv_norm : ‖e.symm.toContinuousLinearMap‖ ≤ 4 / 3 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a ↦ by
      change ‖U.symm (ιN a)‖ ≤ _
      exact (U.symm.toContinuousLinearMap.le_opNorm (ιN a)).trans <| by
        rw [ιN.norm_map]; exact mul_le_mul_of_nonneg_right hUinv_norm (norm_nonneg a)
  exact ⟨F, hEF, inferInstance, N, e,
    (mul_le_mul he_norm heinv_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)⟩

end lp

end
