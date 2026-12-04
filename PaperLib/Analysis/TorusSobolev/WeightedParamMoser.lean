module

public import PaperLib.Analysis.TorusSobolev.WeightedParamProduct

import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Weighted Parameter and Sobolev Moser Composition Estimates

Develops scalar and Sobolev Moser composition estimates in the weighted parameter spaces
`W^{q,∞,γ}(O, E)` and `W^{q,∞,γ}(O, H^s)` on `UnitAddTorus (ι₁ ⊕ ι₂)`:

* General scalar composition `HasParamBound.comp` and `paramNorm_comp_sub_zero_le` on open
  domains `O ⊆ Fin p → ℝ`.
* One-dimensional and multi-dimensional box Landau–Kolmogorov derivative interpolation
  `norm_iteratedDeriv_Ioo_le_interp` and `norm_multiIdxDeriv_box_le_interp`, together with the
  domain-dependent scalar composition bounds on open boxes and balls.

## Main declarations

* `UnitAddTorus.HasParamBound.comp`, `UnitAddTorus.HasParamBound.comp_of_deriv_bdd`,
  `UnitAddTorus.paramNorm_comp_sub_zero_le`.
* `UnitAddTorus.norm_iteratedDeriv_Ioo_le_interp_scale`,
  `UnitAddTorus.norm_iteratedDeriv_Ioo_le_interp`,
  `UnitAddTorus.norm_multiIdxDeriv_box_le_interp`,
  `UnitAddTorus.paramNorm_comp_sub_zero_le_box`,
  `UnitAddTorus.paramNorm_comp_sub_zero_le_box_of_le`,
  `UnitAddTorus.paramNorm_comp_sub_zero_le_ball_of_le`.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped Real

namespace UnitAddTorus

/-! ### 1. General Scalar Composition in `W^{q,∞,γ}(O, E)` -/

section ScalarComp

private theorem norm_multiIdxDeriv_le_iteratedFDeriv {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    (α : Fin p → ℕ) (f : (Fin p → ℝ) → E) {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    ‖multiIdxDeriv O α f μ‖ ≤ ‖iteratedFDeriv ℝ (multiIdxOrder α) f μ‖ := by
  rw [multiIdxDeriv_apply, iteratedFDerivWithin_of_isOpen _ hO hμ]
  have h := (iteratedFDeriv ℝ (multiIdxOrder α) f μ).le_opNorm (multiIdxBasis α)
  rwa [Finset.prod_eq_one (fun m _ ↦ norm_multiIdxBasis α m), mul_one] at h

private theorem norm_iteratedFDeriv_le_sum_multiIdxDeriv {p k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {f : (Fin p → ℝ) → E} (hf : ContDiffOn ℝ k f O) {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    ‖iteratedFDeriv ℝ k f μ‖ ≤ ∑ φ : Fin k → Fin p,
      ‖multiIdxDeriv O (fun i ↦ (Finset.univ.filter fun m : Fin k ↦ φ m = i).card) f μ‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun v ↦ ?_
  nth_rw 1 [show v = fun m ↦ ∑ i : Fin p, v m i • Pi.single i (1 : ℝ) from
    funext fun m ↦ pi_eq_sum_univ' (v m)]
  rw [ContinuousMultilinearMap.map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun φ _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
  have hprod : ∏ m : Fin k, |v m (φ m)| ≤ ∏ m : Fin k, ‖v m‖ := Finset.prod_le_prod₀
    (fun _ _ ↦ abs_nonneg _) fun m _ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v m) (φ m)
  rw [(iteratedFDeriv_comp_single hO hf hμ φ).2]
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem term_le_paramNorm_loc {p q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 ≤ γ) {O : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → E}
    (hf : HasParamBound q O f) {β : Fin p → ℕ} (hβ : multiIdxOrder β ≤ q) {μ : Fin p → ℝ}
    (hμ : μ ∈ O) :
    γ ^ multiIdxOrder β * ‖multiIdxDeriv O β f μ‖ ≤ paramNorm q γ O f := by
  obtain ⟨_, hfb⟩ := (hasParamBound_iff q O f).1 hf
  rw [paramNorm_apply]
  have hsum : γ ^ multiIdxOrder β * sSup ((fun μ ↦ ‖multiIdxDeriv O β f μ‖) '' O) ≤
      ∑ b ∈ multiIdxSet q, γ ^ multiIdxOrder b * sSup ((fun μ ↦ ‖multiIdxDeriv O b f μ‖) '' O) :=
    Finset.single_le_sum
      (f := fun b ↦ γ ^ multiIdxOrder b * sSup ((fun μ ↦ ‖multiIdxDeriv O b f μ‖) '' O))
      (fun b _ ↦ mul_nonneg (pow_nonneg hγ _)
        (Real.sSup_nonneg (s := (fun μ ↦ ‖multiIdxDeriv O b f μ‖) '' O) fun _ hx ↦ by
          obtain ⟨_, _, rfl⟩ := hx; exact norm_nonneg _))
      (mem_multiIdxSet.2 hβ)
  exact (mul_le_mul_of_nonneg_left (le_csSup (hfb β hβ) (mem_image_of_mem _ hμ))
    (pow_nonneg hγ _)).trans hsum

private theorem pow_mul_norm_iteratedFDeriv_le_paramNorm {p q k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 ≤ γ) {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) {f : (Fin p → ℝ) → E} (hf : HasParamBound q O f) (hk : k ≤ q)
    {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    γ ^ k * ‖iteratedFDeriv ℝ k f μ‖ ≤ (p : ℝ) ^ k * paramNorm q γ O f := by
  classical
  obtain ⟨hfc, _⟩ := (hasParamBound_iff q O f).1 hf
  have hle := mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_le_sum_multiIdxDeriv hO (hfc.of_le (by exact_mod_cast hk)) hμ)
    (pow_nonneg hγ k)
  rw [Finset.mul_sum] at hle
  refine hle.trans ((Finset.sum_le_sum (g := fun _ ↦ paramNorm q γ O f) fun φ _ ↦ ?_).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]))
  have hord := (iteratedFDeriv_comp_single hO (hfc.of_le (by exact_mod_cast hk)) hμ φ).1
  simpa only [hord] using term_le_paramNorm_loc hγ hf (hord.le.trans hk) hμ

private theorem norm_zero_le_paramNorm {p q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 ≤ γ) {O : Set (Fin p → ℝ)}
    {f : (Fin p → ℝ) → E} (hf : HasParamBound q O f) {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    ‖f μ‖ ≤ paramNorm q γ O f := by
  have h := term_le_paramNorm_loc hγ hf (by rw [multiIdxOrder_zero]; exact Nat.zero_le q) hμ
  rwa [multiIdxOrder_zero, pow_zero, one_mul, multiIdxDeriv_zero] at h

private theorem pow_mul_sSup_le {X : Type*} {O : Set X} {g : X → ℝ} {γ B : ℝ} {k : ℕ}
    (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hle : ∀ μ ∈ O, γ ^ k * g μ ≤ B) :
    γ ^ k * sSup (g '' O) ≤ B := by
  rcases eq_or_lt_of_le hγ with rfl | hγpos
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hs : sSup (g '' O) ≤ B := Real.sSup_le (fun _ hx ↦ by
        obtain ⟨μ, hμ, rfl⟩ := hx; simpa using hle μ hμ) hB
      simpa only [pow_zero, one_mul] using hs
    · simpa [zero_pow hk.ne'] using hB
  · have hpow : 0 < γ ^ k := pow_pos hγpos k
    have hs : sSup (g '' O) ≤ B / γ ^ k := Real.sSup_le (fun _ hx ↦ by
        obtain ⟨μ, hμ, rfl⟩ := hx
        exact (le_div_iff₀ hpow).2 (by simpa [mul_comm] using hle μ hμ))
      (div_nonneg hB hpow.le)
    calc γ ^ k * sSup (g '' O) ≤ γ ^ k * (B / γ ^ k) := mul_le_mul_of_nonneg_left hs hpow.le
      _ = B := mul_div_cancel₀ B hpow.ne'

private theorem orderedFinpartition_sum_partSize {k : ℕ} (c : OrderedFinpartition k) :
    ∑ i : Fin c.length, c.partSize i = k := by
  simpa using Fintype.card_congr c.equivSigma

/-- Closure of `W^{q,∞}(O, E)` under composition with a `C^q` map `f : E → F` on an open set `U`
whose derivatives up to order `q` are bounded along `ρ '' O`. -/
theorem HasParamBound.comp {p q : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set (Fin p → ℝ)} (hO : IsOpen O) {U : Set E} (hU : IsOpen U) {f : E → F}
    {ρ : (Fin p → ℝ) → E} (hf : ContDiffOn ℝ q f U) (hmaps : MapsTo ρ O U)
    (hfb : ∀ k ≤ q, BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ k f y‖) '' (ρ '' O)))
    (hρ : HasParamBound q O ρ) :
    HasParamBound q O (f ∘ ρ) := by
  obtain ⟨hρc, _⟩ := (hasParamBound_iff q O ρ).1 hρ
  refine (hasParamBound_iff_hasParamFDerivBound hO (f ∘ ρ)).2
    ((hasParamFDerivBound_iff q O (f ∘ ρ)).2 ⟨hf.comp hρc hmaps, fun k hk ↦ ?_⟩)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain ⟨B, hB⟩ := hfb 0 (Nat.zero_le q)
    exact ⟨B, fun _ ⟨μ, hμ, h⟩ ↦ h ▸ by
      simpa [iteratedFDerivWithin_of_isOpen _ hO hμ] using
        hB (mem_image_of_mem _ (mem_image_of_mem ρ hμ))⟩
  · let M : ℝ := ∑ j ∈ Finset.range (k + 1),
      max 0 (sSup ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' (ρ '' O)))
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    refine ⟨∑ c : OrderedFinpartition k,
        M * ∏ i : Fin c.length, ((p : ℝ) ^ c.partSize i * paramNorm q 1 O ρ),
      fun _ ⟨μ, hμ, h⟩ ↦ h ▸ ?_⟩
    dsimp only
    rw [iteratedFDerivWithin_of_isOpen _ hO hμ,
      iteratedFDeriv_comp (hf.contDiffAt (hU.mem_nhds (hmaps hμ)))
        (hρc.contDiffAt (hO.mem_nhds hμ)) (by exact_mod_cast hk)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
      (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_)
    have hf_le : ‖iteratedFDeriv ℝ c.length f (ρ μ)‖ ≤ M :=
      (le_csSup (hfb c.length (c.length_le.trans hk))
        (mem_image_of_mem (fun y ↦ ‖iteratedFDeriv ℝ c.length f y‖)
          (mem_image_of_mem ρ hμ))).trans
        ((le_max_right 0 _).trans (Finset.single_le_sum
          (f := fun j ↦ max 0 (sSup ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' (ρ '' O))))
          (fun _ _ ↦ le_max_left (0 : ℝ) _) (Finset.mem_range_succ_iff.2 c.length_le)))
    refine mul_le_mul hf_le (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM0
    have hpow := pow_mul_norm_iteratedFDeriv_le_paramNorm zero_le_one hO hρ
      ((c.partSize_le i).trans hk) hμ
    rw [one_pow, one_mul] at hpow
    exact hpow

/-- Closure of `W^{q,∞}(O, E)` under composition with `f : E → F` on a convex open set `U`
containing `0` when derivatives of orders `1 ≤ k ≤ q` are uniformly bounded on `U`. -/
theorem HasParamBound.comp_of_deriv_bdd {p q : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set (Fin p → ℝ)} (hO : IsOpen O) {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hU0 : (0 : E) ∈ U) {f : E → F} {ρ : (Fin p → ℝ) → E} (hf : ContDiffOn ℝ (max 1 q) f U)
    (hmaps : MapsTo ρ O U)
    {M : ℝ} (hM : ∀ k, 1 ≤ k → k ≤ max 1 q → ∀ y ∈ U, ‖iteratedFDeriv ℝ k f y‖ ≤ M)
    (hρ : HasParamBound q O ρ) :
    HasParamBound q O (f ∘ ρ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 le_rfl (le_max_left 1 q) 0 hU0)
  have hf1 : ∀ y ∈ U, ‖fderiv ℝ f y‖ ≤ M := fun y hy ↦ by
    simpa only [← norm_iteratedFDeriv_one] using hM 1 le_rfl (le_max_left 1 q) y hy
  have hdiff := (hf.of_le (le_max_left _ _)).differentiableOn one_ne_zero
  refine HasParamBound.comp hO hU (hf.of_le (le_max_right _ _)) hmaps (fun k hk ↦ ?_) hρ
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨‖f 0‖ + M * paramNorm q 1 O ρ, ?_⟩
    rintro _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
    have hmvt := hUc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hdiff z hz).differentiableAt (hU.mem_nhds hz)) hf1 hU0 (hmaps hμ)
    rw [sub_zero] at hmvt
    simpa only [norm_iteratedFDeriv_zero] using (norm_le_insert' _ _).trans
      (add_le_add le_rfl (hmvt.trans (mul_le_mul_of_nonneg_left
        (norm_zero_le_paramNorm zero_le_one hρ hμ) hM0)))
  · refine ⟨M, fun _ hx ↦ ?_⟩
    obtain ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩ := hx
    exact hM k hk_pos (hk.trans (le_max_right 1 q)) _ (hmaps hμ)

/-- **General `W^{q,∞,γ}(O, F)` composition bound** on arbitrary open sets `O ⊆ Fin p → ℝ`:
for `C^{max 1 q}` maps `f : E → F` on an open convex set `U ∋ 0` with `1 ≤ k ≤ max 1 q`
derivatives bounded by `M`,
`‖f ∘ ρ - f(0)‖_{W^{q,∞,γ}(O, F)} ≤ C(p, q) * M * ‖ρ‖ * (1 + ‖ρ‖^{q - 1})`. -/
theorem paramNorm_comp_sub_zero_le (p q : ℕ) :
    ∃ C > 0, ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ}, 0 ≤ γ →
      ∀ {O : Set (Fin p → ℝ)}, IsOpen O → ∀ {U : Set E}, IsOpen U → Convex ℝ U → (0 : E) ∈ U →
      ∀ {f : E → F} {ρ : (Fin p → ℝ) → E}, ContDiffOn ℝ (max 1 q) f U → MapsTo ρ O U →
      ∀ {M : ℝ}, (∀ k, 1 ≤ k → k ≤ max 1 q → ∀ y ∈ U, ‖iteratedFDeriv ℝ k f y‖ ≤ M) →
      HasParamBound q O ρ →
      paramNorm q γ O (fun μ ↦ f (ρ μ) - f 0) ≤
        C * M * paramNorm q γ O ρ * (1 + paramNorm q γ O ρ ^ (q - 1)) := by
  let Cα (α : Fin p → ℕ) : ℝ :=
    if multiIdxOrder α = 0 then 1
    else ∑ _c : OrderedFinpartition (multiIdxOrder α), (p : ℝ) ^ (multiIdxOrder α)
  let C : ℝ := ∑ α ∈ (multiIdxSet (p := p) q), Cα α
  have hCα0 (α) : 0 ≤ Cα α := by dsimp [Cα]; split_ifs <;> positivity
  have hC0 : Cα 0 = 1 := ite_eq_left_iff.2 fun h ↦ absurd (multiIdxOrder_zero p) h
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (hC0 ▸ Finset.single_le_sum
    (fun α _ ↦ hCα0 α) (mem_multiIdxSet.2 (by rw [multiIdxOrder_zero]; exact Nat.zero_le q)))
  refine ⟨C, hC_pos,
    fun {E F} _ _ _ _ {γ} hγ {O} hO {U} hU hUc hU0 {f ρ} hf hmaps {M} hM hρ ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 le_rfl (le_max_left 1 q) 0 hU0)
  have hf1 : ∀ y ∈ U, ‖fderiv ℝ f y‖ ≤ M := fun y hy ↦ by
    simpa only [← norm_iteratedFDeriv_one] using hM 1 le_rfl (le_max_left 1 q) y hy
  have hdiff := (hf.of_le (le_max_left _ _)).differentiableOn one_ne_zero
  obtain ⟨hρc, _⟩ := (hasParamBound_iff q O ρ).1 hρ
  have hN0 : 0 ≤ paramNorm q γ O ρ := paramNorm_nonneg hγ O ρ
  rw [paramNorm_apply, show C * M * paramNorm q γ O ρ * (1 + paramNorm q γ O ρ ^ (q - 1)) =
      ∑ α ∈ (multiIdxSet (p := p) q),
        Cα α * M * paramNorm q γ O ρ * (1 + paramNorm q γ O ρ ^ (q - 1)) by
      simp only [C, Finset.sum_mul]]
  refine Finset.sum_le_sum fun α hα ↦ pow_mul_sSup_le hγ (by positivity) fun μ hμ ↦ ?_
  have hα_q : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
  rcases Nat.eq_zero_or_pos (multiIdxOrder α) with hk0 | hk_pos
  · have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <|
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
        (by simpa only [multiIdxOrder_apply] using hk0)
    subst hα0; rw [multiIdxOrder_zero, pow_zero, one_mul, multiIdxDeriv_zero, hC0, one_mul]
    have hmvt := hUc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hdiff z hz).differentiableAt (hU.mem_nhds hz)) hf1 hU0 (hmaps hμ)
    rw [sub_zero] at hmvt
    calc ‖f (ρ μ) - f 0‖ ≤ M * ‖ρ μ‖ := hmvt
      _ ≤ M * paramNorm q γ O ρ :=
          mul_le_mul_of_nonneg_left (norm_zero_le_paramNorm hγ hρ hμ) hM0
      _ ≤ M * paramNorm q γ O ρ * (1 + paramNorm q γ O ρ ^ (q - 1)) :=
          le_mul_of_one_le_right (mul_nonneg hM0 hN0) (le_add_of_nonneg_right (pow_nonneg hN0 _))
  · have hcomp_eq : multiIdxDeriv O α (fun ν ↦ f (ρ ν) - f 0) μ = multiIdxDeriv O α (f ∘ ρ) μ := by
      rw [multiIdxDeriv_apply, multiIdxDeriv_apply, iteratedFDerivWithin_of_isOpen _ hO hμ,
        iteratedFDerivWithin_of_isOpen _ hO hμ]
      have hcd : ContDiffAt ℝ (multiIdxOrder α : ℕ) (f ∘ ρ) μ :=
        (((hf.of_le (le_max_right _ _)).comp hρc hmaps).of_le
          (by exact_mod_cast hα_q)).contDiffAt (hO.mem_nhds hμ)
      rw [show (fun ν ↦ f (ρ ν) - f 0) = (f ∘ ρ) - (fun _ ↦ f 0) from rfl,
        iteratedFDeriv_sub_apply hcd contDiffAt_const, iteratedFDeriv_const_of_ne hk_pos.ne']
      simp
    rw [hcomp_eq]
    have hmult := mul_le_mul_of_nonneg_left
      (norm_multiIdxDeriv_le_iteratedFDeriv hO α (f ∘ ρ) hμ) (pow_nonneg hγ (multiIdxOrder α))
    rw [iteratedFDeriv_comp ((hf.of_le (le_max_right _ _)).contDiffAt (hU.mem_nhds (hmaps hμ)))
      (hρc.contDiffAt (hO.mem_nhds hμ)) (by exact_mod_cast hα_q)] at hmult
    refine hmult.trans ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hγ _)).trans ?_)
    have hCα_eq : Cα α =
        ∑ _c : OrderedFinpartition (multiIdxOrder α), (p : ℝ) ^ (multiIdxOrder α) :=
      ite_eq_right_iff.2 fun h ↦ absurd h hk_pos.ne'
    rw [Finset.mul_sum, hCα_eq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ ↦
      (mul_le_mul_of_nonneg_left (c.norm_compAlongOrderedFinpartition_le _ _)
        (pow_nonneg hγ _)).trans ?_
    have hf_le := hM c.length (c.length_pos hk_pos)
      (c.length_le.trans (hα_q.trans (le_max_right 1 q))) (ρ μ) (hmaps hμ)
    have hγs : γ ^ multiIdxOrder α = ∏ i : Fin c.length, γ ^ c.partSize i := by
      nth_rw 1 [← orderedFinpartition_sum_partSize c]
      exact (Finset.prod_pow_eq_pow_sum Finset.univ _ γ).symm
    have hps : (p : ℝ) ^ multiIdxOrder α = ∏ i : Fin c.length, (p : ℝ) ^ c.partSize i := by
      nth_rw 1 [← orderedFinpartition_sum_partSize c]
      exact (Finset.prod_pow_eq_pow_sum Finset.univ _ (p : ℝ)).symm
    have hc_pow : paramNorm q γ O ρ ^ c.length ≤
        paramNorm q γ O ρ * (1 + paramNorm q γ O ρ ^ (q - 1)) := by
      have hc_pos : 1 ≤ c.length := c.length_pos (Nat.succ_le_iff.1 hk_pos)
      rw [show paramNorm q γ O ρ ^ c.length =
          paramNorm q γ O ρ * paramNorm q γ O ρ ^ (c.length - 1) from by
        rw [← pow_succ', Nat.sub_add_cancel hc_pos]]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      rcases le_total (paramNorm q γ O ρ) 1 with h1 | h1
      · exact (pow_le_one₀ hN0 h1).trans (le_add_of_nonneg_right (pow_nonneg hN0 _))
      · exact (pow_le_pow_right₀ h1 (Nat.sub_le_sub_right (c.length_le.trans hα_q) 1)).trans
          (le_add_of_nonneg_left zero_le_one)
    calc γ ^ multiIdxOrder α * (‖iteratedFDeriv ℝ c.length f (ρ μ)‖ *
            ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) ρ μ‖)
        = ‖iteratedFDeriv ℝ c.length f (ρ μ)‖ *
            ∏ i : Fin c.length, (γ ^ c.partSize i * ‖iteratedFDeriv ℝ (c.partSize i) ρ μ‖) := by
          rw [hγs, Finset.prod_mul_distrib]; ring
      _ ≤ M * ∏ i : Fin c.length, ((p : ℝ) ^ c.partSize i * paramNorm q γ O ρ) :=
          mul_le_mul hf_le (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
            pow_mul_norm_iteratedFDeriv_le_paramNorm hγ hO hρ ((c.partSize_le i).trans hα_q) hμ)
            (Finset.prod_nonneg fun _ _ ↦ by positivity) hM0
      _ = (p : ℝ) ^ multiIdxOrder α * M * paramNorm q γ O ρ ^ c.length := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← hps]
          ring
      _ ≤ (p : ℝ) ^ multiIdxOrder α * M * paramNorm q γ O ρ *
            (1 + paramNorm q γ O ρ ^ (q - 1)) := by
          rw [mul_assoc ((p : ℝ) ^ multiIdxOrder α * M)]
          exact mul_le_mul_of_nonneg_left hc_pow (by positivity)

end ScalarComp

/-! ### 2. 1D and Box Landau–Kolmogorov Interpolation and Box/Ball Composition -/

section BoxAndIntervalInterp

private theorem contDiffOn_iteratedDeriv_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {k m : ℕ} {g : ℝ → E} (hg : ContDiffOn ℝ k g (Ioo a b)) (hm : m ≤ k) :
    ContDiffOn ℝ (k - m : ℕ) (iteratedDeriv m g) (Ioo a b) := fun x hx ↦ by
  have hev : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) E (fun _ ↦ 1)) ∘
      iteratedFDeriv ℝ m g = iteratedDeriv m g := by
    ext y; simp [iteratedDeriv_eq_iteratedFDeriv]
  exact (hev ▸ ((ContinuousLinearMap.contDiff _).contDiffAt.comp x
    ((hg.contDiffAt (isOpen_Ioo.mem_nhds hx)).iteratedFDeriv_right (m := (k - m : ℕ)) (i := m)
      (by exact_mod_cast (Nat.sub_add_cancel hm).le)))).contDiffWithinAt

private theorem bddAbove_iteratedDeriv_Ioo_of_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) {k : ℕ} {g : ℝ → E}
    (hg : ContDiffOn ℝ k g (Ioo a b))
    (hbk : BddAbove ((fun x ↦ ‖iteratedDeriv k g x‖) '' Ioo a b)) :
    ∀ d ≤ k, BddAbove ((fun x ↦ ‖iteratedDeriv (k - d) g x‖) '' Ioo a b) := by
  intro d; induction d with
  | zero => intro _; simpa using hbk
  | succ d ih =>
    intro hdk
    obtain ⟨B, hB⟩ := ih (Nat.le_of_succ_le hdk)
    have hsucc : k - d = (k - (d + 1)) + 1 := by omega
    let c : ℝ := (a + b) / 2
    have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    have hdiff := ((contDiffOn_iteratedDeriv_Ioo hg (by omega : k - (d + 1) ≤ k)).of_le
      (by exact_mod_cast (by omega : 1 ≤ k - (k - (d + 1))))).differentiableOn one_ne_zero
    refine ⟨‖iteratedDeriv (k - (d + 1)) g c‖ + max 0 B * (b - a), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hfd : ∀ y ∈ Ioo a b, ‖fderiv ℝ (iteratedDeriv (k - (d + 1)) g) y‖ ≤ max 0 B := fun y hy ↦
      ContinuousLinearMap.opNorm_le_bound _ (le_max_left 0 B) fun v ↦ by
        rw [show fderiv ℝ (iteratedDeriv (k - (d + 1)) g) y v =
            v • deriv (iteratedDeriv (k - (d + 1)) g) y from by simp [fderiv_eq_smul_deriv],
          norm_smul, ← iteratedDeriv_succ, ← hsucc]
        exact (mul_le_mul_of_nonneg_left ((hB (mem_image_of_mem _ hy)).trans (le_max_right 0 B))
          (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hmvt := (convex_Ioo a b).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hdiff y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)) hfd hc hx
    have hdist : ‖x - c‖ ≤ b - a := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2, hc.1, hc.2]
    exact (norm_le_insert' _ _).trans (add_le_add le_rfl (hmvt.trans
      (mul_le_mul_of_nonneg_left hdist (le_max_left 0 B))))

private theorem norm_deriv_Ioo_two_step_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s : ℝ} (hs0 : 0 < s) (hsb : s < (b - a) / 2) {h : ℝ → E}
    (hh : ContDiffOn ℝ 2 h (Ioo a b)) {M₀ M₂ : ℝ} (hM₀ : ∀ y ∈ Ioo a b, ‖h y‖ ≤ M₀)
    (hM₂ : ∀ y ∈ Ioo a b, ‖iteratedDeriv 2 h y‖ ≤ M₂) {x : ℝ} (hxa : a < x)
    (hxc : x ≤ (a + b) / 2) : ‖deriv h x‖ ≤ 2 / s * M₀ + s * M₂ := by
  have hsub : Icc x (x + s) ⊆ Ioo a b := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hu : UniqueDiffOn ℝ (Icc x (x + s)) := uniqueDiffOn_Icc (by linarith)
  have htay := taylor_mean_remainder_bound (n := 1) (hh.mono hsub)
    (right_mem_Icc.2 (by linarith : x ≤ x + s)) fun y hy ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        ((hh.contDiffAt (isOpen_Ioo.mem_nhds (hsub hy))).of_le le_rfl) hy]
      exact hM₂ y (hsub hy)
  have heval : taylorWithinEval h 1 (Icc x (x + s)) x (x + s) = h x + s • deriv h x := by
    have hx_in : x ∈ Icc x (x + s) := left_mem_Icc.2 (by linarith)
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_eq_iteratedDeriv hu
      ((hh.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx_in))).of_le (by norm_num)) hx_in,
      iteratedDeriv_one]
    simp
  rw [heval, add_sub_cancel_left, Nat.factorial_one, Nat.cast_one, div_one] at htay
  have hnorm_smul : s * ‖deriv h x‖ ≤ 2 * M₀ + s ^ 2 * M₂ := by
    calc s * ‖deriv h x‖ = ‖s • deriv h x‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
      _ = ‖(h (x + s) - h x) - (h (x + s) - (h x + s • deriv h x))‖ := by congr 1; abel
      _ ≤ (‖h (x + s)‖ + ‖h x‖) + M₂ * s ^ 2 :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) htay)
      _ ≤ (M₀ + M₀) + M₂ * s ^ 2 := add_le_add
          (add_le_add (hM₀ _ (hsub (right_mem_Icc.2 (by linarith))))
            (hM₀ _ (hsub (left_mem_Icc.2 (by linarith))))) le_rfl
      _ = 2 * M₀ + s ^ 2 * M₂ := by ring
  exact ((le_div_iff₀ hs0).2 (by simpa [mul_comm] using hnorm_smul)).trans_eq
    (by field_simp [hs0.ne'])

private theorem norm_deriv_Ioo_two_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s : ℝ} (hs0 : 0 < s) (hsb : s < (b - a) / 2) {h : ℝ → E}
    (hh : ContDiffOn ℝ 2 h (Ioo a b)) {M₀ M₂ : ℝ} (hM₀ : ∀ y ∈ Ioo a b, ‖h y‖ ≤ M₀)
    (hM₂ : ∀ y ∈ Ioo a b, ‖iteratedDeriv 2 h y‖ ≤ M₂) {x : ℝ} (hx : x ∈ Ioo a b) :
    ‖deriv h x‖ ≤ 2 / s * M₀ + s * M₂ := by
  rcases le_or_gt x ((a + b) / 2) with hxc | hcx
  · exact norm_deriv_Ioo_two_step_right hs0 hsb hh hM₀ hM₂ hx.1 hxc
  · have hmap : MapsTo Neg.neg (Ioo (-b) (-a)) (Ioo a b) := fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hbd := norm_deriv_Ioo_two_step_right (a := -b) (b := -a) hs0 (by linarith)
      (hh.comp contDiff_neg.contDiffOn hmap) (fun y hy ↦ hM₀ (-y) (hmap hy))
      (fun y hy ↦ by
        change ‖iteratedDeriv 2 (fun t ↦ h (-t)) y‖ ≤ M₂
        rw [iteratedDeriv_comp_neg]; simp [hM₂ (-y) (hmap hy)])
      (x := -x) (by linarith [hx.2]) (by linarith)
    have heq : iteratedDeriv 1 (fun t ↦ h (-t)) (-x) = -deriv h x := by
      rw [iteratedDeriv_comp_neg]; simp [iteratedDeriv_one]
    change ‖deriv (fun t ↦ h (-t)) (-x)‖ ≤ _ at hbd
    rwa [← iteratedDeriv_one, heq, norm_neg] at hbd

private theorem seq_interp_step (k : ℕ) :
    ∀ n : ℕ, n < k → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ C > 0, ∀ N : ℕ → ℝ, (∀ m, 0 ≤ N m) →
        (∀ m, m + 2 ≤ k → ∀ t : ℝ, 0 < t → t ≤ 1 → N (m + 1) ≤ 2 / t * N m + t * N (m + 2)) →
        N n ≤ C * N 0 + ε * N (n + 1) := by
  intro n; induction n with
  | zero =>
    intro _ ε hε _
    exact ⟨1, zero_lt_one, fun N hN _ ↦ by linarith [mul_nonneg hε.le (hN 1)]⟩
  | succ n ih =>
    intro hnk ε hε0 hε1
    obtain ⟨C', _, hC'⟩ := ih (Nat.lt_of_succ_lt hnk) (ε / 8) (by linarith) (by linarith)
    refine ⟨8 / ε * C', by positivity, fun N hN hstep ↦ ?_⟩
    have h2 := hstep n (by omega) (ε / 2) (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hC' N hN hstep) (by positivity : 0 ≤ 2 / (ε / 2))
    have hcomb : N (n + 1) ≤ (4 / ε * C') * N 0 + (1 / 2) * N (n + 1) + (ε / 2) * N (n + 2) := by
      calc N (n + 1) ≤ 2 / (ε / 2) * (C' * N 0 + (ε / 8) * N (n + 1)) + (ε / 2) * N (n + 2) :=
            h2.trans (add_le_add hmul le_rfl)
        _ = (4 / ε * C') * N 0 + (1 / 2) * N (n + 1) + (ε / 2) * N (n + 2) := by
            field_simp [hε0.ne']; ring
    rw [Nat.add_assoc n 1 1]
    calc N (n + 1) = 2 * (N (n + 1) - (1 / 2) * N (n + 1)) := by ring
      _ ≤ 2 * ((4 / ε * C') * N 0 + (ε / 2) * N (n + (1 + 1))) := by linarith
      _ = (8 / ε * C') * N 0 + ε * N (n + (1 + 1)) := by field_simp [hε0.ne']; ring

private theorem seq_interp_bound (k : ℕ) :
    ∀ d : ℕ, d ≤ k → ∃ C > 0, ∀ N : ℕ → ℝ, (∀ m, 0 ≤ N m) →
      (∀ m, m + 2 ≤ k → ∀ t : ℝ, 0 < t → t ≤ 1 → N (m + 1) ≤ 2 / t * N m + t * N (m + 2)) →
      N (k - d) ≤ C * (N 0 + N k) := by
  intro d; induction d with
  | zero =>
    exact fun _ ↦ ⟨1, zero_lt_one, fun N hN _ ↦ by
      simpa only [Nat.sub_zero, one_mul] using le_add_of_nonneg_left (hN 0)⟩
  | succ d ih =>
    intro hdk
    obtain ⟨C₁, hC₁, hstep1⟩ := seq_interp_step k (k - (d + 1)) (by omega) 1 zero_lt_one le_rfl
    obtain ⟨C₂, hC₂, hstep2⟩ := ih (Nat.le_of_succ_le hdk)
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun N hN hstep ↦ ?_⟩
    have h1 := hstep1 N hN hstep
    have h2 := hstep2 N hN hstep
    rw [show k - (d + 1) + 1 = k - d from by omega, one_mul] at h1
    linarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hN k) (a := N 0)) hC₁.le]

/-- **Scaled 1D Landau–Kolmogorov derivative interpolation** on an open interval `(a, b)`:
for `j ≤ k` and `0 < h ≤ (b - a) / 3`,
`‖iteratedDeriv j g x‖ ≤ C(k, j) * (h⁻¹ ^ j * M₀ + h ^ (k - j) * Mₖ)`. -/
theorem norm_iteratedDeriv_Ioo_le_interp_scale (k j : ℕ) (hj : j ≤ k) :
    ∃ C > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a b : ℝ}, a < b → {g : ℝ → E} → ContDiffOn ℝ k g (Ioo a b) →
      ∀ {M₀ Mₖ : ℝ}, (∀ x ∈ Ioo a b, ‖g x‖ ≤ M₀) →
      (∀ x ∈ Ioo a b, ‖iteratedDeriv k g x‖ ≤ Mₖ) →
      ∀ {h : ℝ}, 0 < h → h ≤ (b - a) / 3 →
      ∀ x ∈ Ioo a b, ‖iteratedDeriv j g x‖ ≤ C * (h⁻¹ ^ j * M₀ + h ^ (k - j) * Mₖ) := by
  obtain ⟨C, hC0, hC⟩ := seq_interp_bound k (k - j) (Nat.sub_le k j)
  refine ⟨C, hC0, fun {E} _ _ {a b} hab {g} hg {M₀ Mₖ} hM₀ hMₖ {h} hh0 hhb x hx ↦ ?_⟩
  have hbdd (m : ℕ) (hm : m ≤ k) : BddAbove ((fun y ↦ ‖iteratedDeriv m g y‖) '' Ioo a b) := by
    simpa [Nat.sub_sub_self hm] using bddAbove_iteratedDeriv_Ioo_of_top hab hg
      ⟨Mₖ, by rintro _ ⟨y, hy, rfl⟩; exact hMₖ y hy⟩ (k - m) (Nat.sub_le k m)
  let N (m : ℕ) : ℝ :=
    if m ≤ k then h ^ m * sSup ((fun y ↦ ‖iteratedDeriv m g y‖) '' Ioo a b) else 0
  have hN0 (m : ℕ) : 0 ≤ N m := by
    dsimp [N]; split_ifs
    · exact mul_nonneg (pow_nonneg hh0.le _)
        (Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ norm_nonneg _)
    · exact le_rfl
  have hNstep : ∀ m, m + 2 ≤ k → ∀ t : ℝ, 0 < t → t ≤ 1 →
      N (m + 1) ≤ 2 / t * N m + t * N (m + 2) := by
    intro m hm2 t ht0 ht1
    have hsm : m ≤ k := by omega
    have hsm1 : m + 1 ≤ k := by omega
    simp only [N, hsm, hsm1, hm2, ↓reduceIte]
    have hcd := (contDiffOn_iteratedDeriv_Ioo hg hsm).of_le
      (Nat.cast_le.2 (by omega : 2 ≤ k - m))
    have hs_le : sSup ((fun z ↦ ‖iteratedDeriv (m + 1) g z‖) '' Ioo a b) ≤
        2 / (h * t) * sSup ((fun z ↦ ‖iteratedDeriv m g z‖) '' Ioo a b) +
          (h * t) * sSup ((fun z ↦ ‖iteratedDeriv (m + 2) g z‖) '' Ioo a b) :=
      Real.sSup_le (by
        rintro _ ⟨y, hy, rfl⟩; rw [iteratedDeriv_succ]
        refine norm_deriv_Ioo_two_step (mul_pos hh0 ht0) (by nlinarith) hcd
          (fun z hz ↦ le_csSup (hbdd m hsm) (mem_image_of_mem _ hz))
          (fun z hz ↦ ?_) hy
        have heq : iteratedDeriv 2 (iteratedDeriv m g) z = iteratedDeriv (m + 2) g z := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
        exact heq ▸ le_csSup (hbdd (m + 2) hm2) (mem_image_of_mem _ hz))
        (by
          have h00 := Real.sSup_nonneg (s := (fun z ↦ ‖iteratedDeriv m g z‖) '' Ioo a b)
            fun _ ⟨_, _, heq⟩ ↦ heq ▸ norm_nonneg _
          have h02 := Real.sSup_nonneg (s := (fun z ↦ ‖iteratedDeriv (m + 2) g z‖) '' Ioo a b)
            fun _ ⟨_, _, heq⟩ ↦ heq ▸ norm_nonneg _
          positivity)
    calc h ^ (m + 1) * sSup ((fun z ↦ ‖iteratedDeriv (m + 1) g z‖) '' Ioo a b)
        ≤ h ^ (m + 1) * _ := mul_le_mul_of_nonneg_left hs_le (pow_nonneg hh0.le _)
      _ = 2 / t * (h ^ m * sSup ((fun z ↦ ‖iteratedDeriv m g z‖) '' Ioo a b)) +
            t * (h ^ (m + 2) * sSup ((fun z ↦ ‖iteratedDeriv (m + 2) g z‖) '' Ioo a b)) := by
          field_simp [hh0.ne', ht0.ne']; ring
  have hmain := hC N hN0 hNstep
  rw [Nat.sub_sub_self hj] at hmain
  simp only [N, hj, Nat.zero_le, le_refl, ↓reduceIte] at hmain
  have hN0_le : sSup ((fun y ↦ ‖iteratedDeriv 0 g y‖) '' Ioo a b) ≤ M₀ := Real.sSup_le
    (fun _ ⟨y, hy, heq⟩ ↦ heq ▸ by simpa using hM₀ y hy) ((norm_nonneg (g x)).trans (hM₀ x hx))
  have hNk_le : sSup ((fun y ↦ ‖iteratedDeriv k g y‖) '' Ioo a b) ≤ Mₖ := Real.sSup_le
    (fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hMₖ y hy) ((norm_nonneg (iteratedDeriv k g x)).trans (hMₖ x hx))
  refine (le_csSup (hbdd j hj) (mem_image_of_mem _ hx)).trans
    (le_of_mul_le_mul_left ?_ (pow_pos hh0 j))
  have h2 : h ^ j * (C * (h⁻¹ ^ j * M₀ + h ^ (k - j) * Mₖ)) = C * (h ^ 0 * M₀ + h ^ k * Mₖ) := by
    have hk_split : h ^ j * h ^ (k - j) = h ^ k := by rw [← pow_add, Nat.add_sub_of_le hj]
    have hinv : h ^ j * h⁻¹ ^ j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hh0.ne', one_pow]
    calc h ^ j * (C * (h⁻¹ ^ j * M₀ + h ^ (k - j) * Mₖ))
        = C * ((h ^ j * h⁻¹ ^ j) * M₀ + (h ^ j * h ^ (k - j)) * Mₖ) := by ring
      _ = C * (h ^ 0 * M₀ + h ^ k * Mₖ) := by rw [hinv, hk_split, pow_zero]
  exact hmain.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hN0_le (pow_nonneg hh0.le _))
    (mul_le_mul_of_nonneg_left hNk_le (pow_nonneg hh0.le _))) hC0.le).trans_eq h2.symm)

private theorem tendsto_add_rpow_zero {a θ : ℝ} (hθ : 0 ≤ θ) :
    Filter.Tendsto (fun ε : ℝ ↦ (a + ε) ^ θ) (𝓝 0) (𝓝 (a ^ θ)) := by
  rcases eq_or_lt_of_le hθ with rfl | hpos
  · simp
  · have hc : Continuous fun ε : ℝ ↦ (a + ε) ^ θ :=
      (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hpos.le
    simpa only [add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto

private theorem interp_opt_of_forall_scale {k j : ℕ} (hj : j ≤ k) (hk_pos : 0 < k)
    {L M₀ Mₖ Cs x : ℝ} (hL : 0 < L) (hM₀ : 0 ≤ M₀) (hMₖ : 0 ≤ Mₖ) (hCs : 0 < Cs)
    (hscale : ∀ ⦃h : ℝ⦄, 0 < h → h ≤ L / 3 → x ≤ Cs * (h⁻¹ ^ j * M₀ + h ^ (k - j) * Mₖ)) :
    x ≤ Cs * (2 + 3 ^ j) * max 1 L⁻¹ ^ j *
      (M₀ + M₀ ^ (1 - (j : ℝ) / k) * Mₖ ^ ((j : ℝ) / k)) := by
  have h1_le : 1 ≤ max 1 L⁻¹ ^ j := one_le_pow₀ (le_max_left 1 _)
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      x ≤ Cs * (2 + 3 ^ j) * max 1 L⁻¹ ^ j *
        ((M₀ + ε) + (M₀ + ε) ^ (1 - (j : ℝ) / k) * (Mₖ + ε) ^ ((j : ℝ) / k)) := by
    intro ε hε
    let M₀' := M₀ + ε
    let Mₖ' := Mₖ + ε
    have hM₀' : 0 < M₀' := by linarith
    have hMₖ' : 0 < Mₖ' := by linarith
    have hM₀_le : M₀ ≤ M₀' := le_add_of_nonneg_right hε.le
    have hMₖ_le : Mₖ ≤ Mₖ' := le_add_of_nonneg_right hε.le
    let r : ℝ := (M₀' / Mₖ') ^ (1 / (k : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hM₀' hMₖ') _
    have hr_pow : r ^ k = M₀' / Mₖ' := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul (div_pos hM₀' hMₖ').le, one_div,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk_pos.ne'), Real.rpow_one]
    have hgeom : r⁻¹ ^ j * M₀' = M₀' ^ (1 - (j : ℝ) / k) * Mₖ' ^ ((j : ℝ) / k) := by
      have h1 : r⁻¹ ^ j * M₀' = (M₀' / Mₖ') ^ (-((j : ℝ) / k)) * M₀' := by
        rw [← Real.rpow_natCast r⁻¹ j, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le,
          ← Real.rpow_mul (div_pos hM₀' hMₖ').le]
        congr 1; ring_nf
      rw [h1, Real.div_rpow hM₀'.le hMₖ'.le, Real.rpow_neg hM₀'.le, Real.rpow_neg hMₖ'.le,
        show M₀' ^ (1 - (j : ℝ) / k) = M₀' * (M₀' ^ ((j : ℝ) / k))⁻¹ from by
          rw [Real.rpow_sub hM₀', Real.rpow_one, div_eq_mul_inv]]
      field_simp [(Real.rpow_pos_of_pos hM₀' _).ne', (Real.rpow_pos_of_pos hMₖ' _).ne']
    have hgeom2 : r ^ (k - j) * Mₖ' = M₀' ^ (1 - (j : ℝ) / k) * Mₖ' ^ ((j : ℝ) / k) := by
      rw [← hgeom]
      exact mul_left_cancel₀ (pow_pos hr_pos j).ne' <| by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj, hr_pow,
          show r ^ j * (r⁻¹ ^ j * M₀') = (r * r⁻¹) ^ j * M₀' from by rw [mul_pow]; ring,
          mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul, div_mul_cancel₀ M₀' hMₖ'.ne']
    let h := min (L / 3) r
    have hh0 : 0 < h := lt_min (by linarith) hr_pos
    have hstep := (hscale hh0 (min_le_left _ _)).trans <| mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hM₀_le (by positivity))
        (mul_le_mul_of_nonneg_left hMₖ_le (by positivity))) hCs.le
    have hopt : h⁻¹ ^ j * M₀' + h ^ (k - j) * Mₖ' ≤
        (3 ^ j * max 1 L⁻¹ ^ j) * M₀' +
          2 * M₀' ^ (1 - (j : ℝ) / k) * Mₖ' ^ ((j : ℝ) / k) := by
      rcases le_or_gt (L / 3) r with hLr | hrL
      · have heq : h = L / 3 := min_eq_left hLr
        rw [heq]
        have hinv : (L / 3)⁻¹ ^ j * M₀' ≤ (3 ^ j * max 1 L⁻¹ ^ j) * M₀' := by
          rw [show (L / 3)⁻¹ = 3 * L⁻¹ from by field_simp [hL.ne'], mul_pow]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (inv_nonneg.2 hL.le) (le_max_right 1 L⁻¹) j) (by positivity)) hM₀'.le
        have hpow : (L / 3) ^ (k - j) * Mₖ' ≤ r ^ (k - j) * Mₖ' :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hLr (k - j)) hMₖ'.le
        linarith [hpow.trans_eq hgeom2,
          show 0 ≤ M₀' ^ (1 - (j : ℝ) / k) * Mₖ' ^ ((j : ℝ) / k) by positivity]
      · have heq : h = r := min_eq_right hrL.le
        rw [heq, hgeom, hgeom2]
        linarith [show 0 ≤ (3 ^ j * max 1 L⁻¹ ^ j) * M₀' by positivity]
    have hprod : (3 ^ j * max 1 L⁻¹ ^ j) * M₀' +
          2 * M₀' ^ (1 - (j : ℝ) / k) * Mₖ' ^ ((j : ℝ) / k) ≤
        (2 + 3 ^ j) * max 1 L⁻¹ ^ j *
          (M₀' + M₀' ^ (1 - (j : ℝ) / k) * Mₖ' ^ ((j : ℝ) / k)) := by
      have h2 : 2 ≤ (2 + 3 ^ j) * max 1 L⁻¹ ^ j := by
        nlinarith [show (0 : ℝ) ≤ 3 ^ j by positivity]
      have hnn : 0 ≤ M₀' ^ (1 - (j : ℝ) / k) * Mₖ' ^ ((j : ℝ) / k) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h2 hnn,
        show 0 ≤ max 1 L⁻¹ ^ j * M₀' by positivity]
    exact (hstep.trans (mul_le_mul_of_nonneg_left (hopt.trans hprod) hCs.le)).trans_eq (by ring)
  have hθ1 : 0 ≤ 1 - (j : ℝ) / k :=
    sub_nonneg.2 ((div_le_one (Nat.cast_pos.2 hk_pos)).2 (Nat.cast_le.2 hj))
  have hθ2 : 0 ≤ (j : ℝ) / k := by positivity
  have hlim0 : Filter.Tendsto (fun ε : ℝ ↦ M₀ + ε) (𝓝[>] 0) (𝓝 M₀) := by
    simpa only [id_eq, add_zero] using
      (tendsto_const_nhds (x := M₀)).add (continuousWithinAt_id (x := (0 : ℝ)) (s := Set.Ioi 0))
  have htend : Filter.Tendsto (fun ε : ℝ ↦ Cs * (2 + 3 ^ j) * max 1 L⁻¹ ^ j *
      ((M₀ + ε) + (M₀ + ε) ^ (1 - (j : ℝ) / k) * (Mₖ + ε) ^ ((j : ℝ) / k))) (𝓝[>] 0)
      (𝓝 (Cs * (2 + 3 ^ j) * max 1 L⁻¹ ^ j *
        (M₀ + M₀ ^ (1 - (j : ℝ) / k) * Mₖ ^ ((j : ℝ) / k)))) :=
    (hlim0.add ((tendsto_add_rpow_zero hθ1).mono_left nhdsWithin_le_nhds |>.mul
      ((tendsto_add_rpow_zero hθ2).mono_left nhdsWithin_le_nhds))).const_mul _
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)

/-- **Interval Landau–Kolmogorov derivative interpolation** on `(a, b)`:
`‖iteratedDeriv j g x‖ ≤ C(k, j) * max 1 ((b - a)⁻¹) ^ j * (M₀ + M₀^{1 - j/k} Mₖ^{j/k})`. -/
theorem norm_iteratedDeriv_Ioo_le_interp (k j : ℕ) (hj : j ≤ k) :
    ∃ C > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a b : ℝ}, a < b → {g : ℝ → E} → ContDiffOn ℝ k g (Ioo a b) →
      ∀ {M₀ Mₖ : ℝ}, (∀ x ∈ Ioo a b, ‖g x‖ ≤ M₀) →
      (∀ x ∈ Ioo a b, ‖iteratedDeriv k g x‖ ≤ Mₖ) →
      ∀ x ∈ Ioo a b, ‖iteratedDeriv j g x‖ ≤
        C * max 1 ((b - a)⁻¹) ^ j * (M₀ + M₀ ^ (1 - (j : ℝ) / k) * Mₖ ^ ((j : ℝ) / k)) := by
  obtain ⟨Cs, hCs0, hCs⟩ := norm_iteratedDeriv_Ioo_le_interp_scale k j hj
  refine ⟨max 1 (Cs * (2 + 3 ^ j)), by positivity,
    fun {E} _ _ {a b} hab {g} hg {M₀ Mₖ} hM₀ hMₖ x hx ↦ ?_⟩
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (g x)).trans (hM₀ x hx)
  have hMₖ_nn : 0 ≤ Mₖ := (norm_nonneg (iteratedDeriv k g x)).trans (hMₖ x hx)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain rfl := Nat.le_zero.1 hj
    simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.cast_zero, div_zero, sub_zero,
      Real.rpow_one, Real.rpow_zero]
    have h1C : (1 : ℝ) ≤ max 1 (Cs * (2 + 3 ^ 0)) := le_max_left _ _
    rw [pow_zero] at h1C
    exact (hM₀ x hx).trans (by nlinarith)
  · exact (interp_opt_of_forall_scale hj hk_pos (sub_pos.2 hab) hM₀_nn hMₖ_nn hCs0
      fun h hh0 hhb ↦ hCs hab hg hM₀ hMₖ hh0 hhb x hx).trans <| by
      gcongr; exact le_max_right _ _

private theorem iteratedDeriv_update_multiIdxDeriv {p q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : Fin p → ℝ} (_hab : ∀ i, a i < b i)
    (α : Fin p → ℕ) (hαq : multiIdxOrder α ≤ q) (i₀ : Fin p) {f : (Fin p → ℝ) → E}
    (hf : ContDiffOn ℝ q f (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)))
    {μ : Fin p → ℝ} (hμ : μ ∈ Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) :
    let O : Set (Fin p → ℝ) := Set.pi Set.univ fun i ↦ Ioo (a i) (b i)
    ContDiffOn ℝ (q - multiIdxOrder α : ℕ)
        (fun t ↦ multiIdxDeriv O α f (Function.update μ i₀ t)) (Ioo (a i₀) (b i₀)) ∧
      ∀ m : ℕ, multiIdxOrder α + m ≤ q → ∀ t ∈ Ioo (a i₀) (b i₀),
        iteratedDeriv m (fun s ↦ multiIdxDeriv O α f (Function.update μ i₀ s)) t =
          multiIdxDeriv O (α + Pi.single i₀ m) f (Function.update μ i₀ t) := by
  classical
  let O : Set (Fin p → ℝ) := Set.pi Set.univ fun i ↦ Ioo (a i) (b i)
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hmaps : MapsTo (Function.update μ i₀) (Ioo (a i₀) (b i₀)) O := fun t ht i _ ↦ by
    by_cases hi : i = i₀
    · subst hi; simpa using ht
    · simpa [hi] using hμ i (Set.mem_univ i)
  have hline_eq : Function.update μ i₀ = fun t : ℝ ↦ Function.update μ i₀ 0 + t • Pi.single i₀ 1 :=
    funext fun t ↦ funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]
  have hline : ContDiff ℝ ⊤ (Function.update μ i₀) :=
    hline_eq ▸ contDiff_const.add (contDiff_id.smul contDiff_const)
  have hcd_all : ∀ β : Fin p → ℕ, multiIdxOrder β ≤ q →
      ContDiffOn ℝ (q - multiIdxOrder β : ℕ) (multiIdxDeriv O β f) O := by
    intro β hβ
    have heq : EqOn (multiIdxDeriv O β f)
        (fun ν ↦ iteratedFDeriv ℝ (multiIdxOrder β) f ν (multiIdxBasis β)) O := fun ν hν ↦ by
      rw [multiIdxDeriv_apply, iteratedFDerivWithin_of_isOpen _ hO hν]
    refine ContDiffOn.congr (fun ν hν ↦ ?_) heq
    have hit := (hf.contDiffAt (hO.mem_nhds hν)).iteratedFDeriv_right
      (m := (q - multiIdxOrder β : ℕ)) (i := multiIdxOrder β)
      (by exact_mod_cast (Nat.sub_add_cancel hβ).le)
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (multiIdxOrder β) ↦ Fin p → ℝ) E
      (multiIdxBasis β)).contDiff.contDiffAt.comp ν hit).contDiffWithinAt
  refine ⟨(hcd_all α hαq).comp (hline.contDiffOn.of_le le_top) hmaps, fun m ↦ ?_⟩
  induction m with
  | zero => intro _ t _; simp
  | succ m ih =>
    intro hm t ht
    have hord_m : multiIdxOrder (α + Pi.single i₀ m) = multiIdxOrder α + m := by
      rw [multiIdxOrder_add, multiIdxOrder_single]
    have hm1 : multiIdxOrder α + m ≤ q := Nat.le_of_succ_le hm
    have hev : iteratedDeriv m (fun s ↦ multiIdxDeriv O α f (Function.update μ i₀ s)) =ᶠ[𝓝 t]
        fun s ↦ multiIdxDeriv O (α + Pi.single i₀ m) f (Function.update μ i₀ s) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ih hm1 s hs
    have hd_line : HasDerivAt (Function.update μ i₀) (Pi.single i₀ (1 : ℝ)) t := by
      rw [hline_eq]
      simpa using ((hasDerivAt_id t).smul_const (Pi.single i₀ (1 : ℝ))).const_add
        (Function.update μ i₀ 0)
    have hdiff_f : DifferentiableAt ℝ (multiIdxDeriv O (α + Pi.single i₀ m) f)
        (Function.update μ i₀ t) :=
      ((hcd_all _ (hord_m ▸ hm1)).of_le (Nat.cast_le.2 (by omega : 1 ≤ q - _))).contDiffAt
        (hO.mem_nhds (hmaps ht)) |>.differentiableAt one_ne_zero
    rw [iteratedDeriv_succ, hev.deriv_eq,
      show (fun s ↦ multiIdxDeriv O (α + Pi.single i₀ m) f (Function.update μ i₀ s)) =
          multiIdxDeriv O (α + Pi.single i₀ m) f ∘ Function.update μ i₀ from rfl,
      (hdiff_f.hasFDerivAt.comp_hasDerivAt t hd_line).deriv]
    have hmul := multiIdxDeriv_add_single hO (α + Pi.single i₀ m) i₀
      (hf.of_le (Nat.cast_le.2 (hord_m ▸ hm))) (hmaps ht)
    have hidx : (α + Pi.single i₀ m) + Pi.single i₀ 1 = α + Pi.single i₀ (m + 1) := by
      ext i; by_cases hi : i = i₀
      · subst hi; simp [Pi.add_apply, Nat.add_assoc]
      · simp [Pi.add_apply, hi]
    change _ = multiIdxDeriv O (α + Pi.single i₀ (m + 1)) f (Function.update μ i₀ t)
    rw [← hidx, hmul]

private theorem norm_multiIdxDeriv_box_le_interp_scale_prefix (p q : ℕ) :
    ∀ r : ℕ, r ≤ p → ∃ C > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a b : Fin p → ℝ}, (∀ i, a i < b i) →
      {f : (Fin p → ℝ) → E} → ContDiffOn ℝ q f (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) →
      ∀ {M₀ Mq : ℝ}, 0 ≤ Mq → (∀ μ ∈ Set.pi Set.univ fun i ↦ Ioo (a i) (b i), ‖f μ‖ ≤ M₀) →
      (∀ β : Fin p → ℕ, multiIdxOrder β = q →
        ∀ μ ∈ Set.pi Set.univ fun i ↦ Ioo (a i) (b i),
          ‖multiIdxDeriv (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) β f μ‖ ≤ Mq) →
      ∀ {α : Fin p → ℕ}, multiIdxOrder α ≤ q → (∀ i : Fin p, r ≤ i.1 → α i = 0) →
      ∀ {h : ℝ}, 0 < h → (∀ i : Fin p, h ≤ (b i - a i) / 3) →
      ∀ μ ∈ Set.pi Set.univ fun i ↦ Ioo (a i) (b i),
        ‖multiIdxDeriv (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) α f μ‖ ≤
          C * (h⁻¹ ^ multiIdxOrder α * M₀ + h ^ (q - multiIdxOrder α) * Mq) := by
  intro r; induction r with
  | zero =>
    refine fun _ ↦ ⟨1, zero_lt_one, fun {E} _ _ {a b} _ {f} _ {M₀ Mq} hMq0 hM₀ _ {α} _ h0
        {h} hh0 _ μ hμ ↦ ?_⟩
    have hα0 : α = 0 := funext fun i ↦ h0 i (Nat.zero_le _)
    subst hα0; rw [multiIdxDeriv_zero, multiIdxOrder_zero, pow_zero, one_mul, one_mul, Nat.sub_zero]
    exact (hM₀ μ hμ).trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hh0.le _) hMq0))
  | succ r ih =>
    intro hrp
    obtain ⟨C0, hC0_pos, hC0⟩ := ih (Nat.le_of_succ_le hrp)
    let C1d (k n : ℕ) : ℝ :=
      if h : n ≤ k then (norm_iteratedDeriv_Ioo_le_interp_scale k n h).choose else 0
    have hC1d_nn (k n : ℕ) : 0 ≤ C1d k n := by
      by_cases h : n ≤ k
      · simpa only [C1d, h, ↓reduceDIte] using
          (norm_iteratedDeriv_Ioo_le_interp_scale k n h).choose_spec.1.le
      · simp only [C1d, h, ↓reduceDIte, le_refl]
    let C1 : ℝ := 1 + ∑ j ∈ Finset.range (q + 1), ∑ n ∈ Finset.range (q + 1), C1d (q - j) n
    have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC1d_nn _ _))
    refine ⟨C1 * (C0 + 1), by positivity, fun {E} _ _ {a b} hab {f} hf {M₀ Mq} hMq0 hM₀ hMq {α}
        hαq hr1 {h} hh0 hhba μ hμ ↦ ?_⟩
    let O : Set (Fin p → ℝ) := Set.pi Set.univ fun i ↦ Ioo (a i) (b i)
    let i₀ : Fin p := ⟨r, hrp⟩
    let n : ℕ := α i₀
    let α' : Fin p → ℕ := Function.update α i₀ 0
    have hα'_zero : ∀ i : Fin p, r ≤ i.1 → α' i = 0 := fun i hi ↦ by
      rcases eq_or_lt_of_le hi with hEq | hGt
      · have hieq : i = i₀ := Fin.ext hEq.symm; subst hieq; simp [α']
      · simp [α', show i ≠ i₀ from fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hGt),
          hr1 i hGt]
    have hα_eq : α = α' + Pi.single i₀ n := funext fun i ↦ by
      by_cases hi : i = i₀ <;> simp [α', hi, n]
    have hord_eq : multiIdxOrder α = multiIdxOrder α' + n := by
      rw [hα_eq, multiIdxOrder_add, multiIdxOrder_single]
    let j' : ℕ := multiIdxOrder α'
    let k : ℕ := q - j'
    have hj'q : j' ≤ q := by dsimp [j']; omega
    have hnk : n ≤ k := by dsimp [k]; omega
    have hmaps : MapsTo (Function.update μ i₀) (Ioo (a i₀) (b i₀)) O := fun t ht i _ ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa using ht
      · simpa [hi] using hμ i (Set.mem_univ i)
    obtain ⟨hcd_g, hit_g⟩ := iteratedDeriv_update_multiIdxDeriv hab α' hj'q i₀ hf hμ
    have h1d := (norm_iteratedDeriv_Ioo_le_interp_scale k n hnk).choose_spec.2 (hab i₀) hcd_g
      (fun t ht ↦ hC0 hab hf hMq0 hM₀ hMq hj'q hα'_zero hh0 hhba _ (hmaps ht))
      (fun t ht ↦ by
        rw [hit_g k (by omega) t ht]
        exact hMq _ (by rw [multiIdxOrder_add, multiIdxOrder_single]; exact Nat.add_sub_of_le hj'q)
          _ (hmaps ht))
      hh0 (hhba i₀) (μ i₀) (hμ i₀ (Set.mem_univ i₀))
    rw [hit_g n (by omega) (μ i₀) (hμ i₀ (Set.mem_univ i₀)), Function.update_eq_self, ← hα_eq]
      at h1d
    have hC1d_le : (norm_iteratedDeriv_Ioo_le_interp_scale k n hnk).choose ≤ C1 := by
      have hterm : (norm_iteratedDeriv_Ioo_le_interp_scale k n hnk).choose = C1d (q - j') n := by
        dsimp only [C1d, k]; split_ifs with h
        · rfl
        · exact absurd hnk h
      rw [hterm]
      exact ((Finset.single_le_sum (f := fun m ↦ C1d (q - j') m) (fun _ _ ↦ hC1d_nn _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (by omega)))).trans (Finset.single_le_sum
        (f := fun j ↦ ∑ m ∈ Finset.range (q + 1), C1d (q - j) m)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC1d_nn _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj'q)))).trans (le_add_of_nonneg_left zero_le_one)
    have hpow_M₀ : h⁻¹ ^ n * (h⁻¹ ^ j' * M₀) = h⁻¹ ^ multiIdxOrder α * M₀ := by
      rw [hord_eq, pow_add]; ring
    have hpow_Mq1 : h⁻¹ ^ n * (h ^ k * Mq) = h ^ (q - multiIdxOrder α) * Mq := by
      have hkn : k = n + (q - multiIdxOrder α) := by dsimp [k]; omega
      rw [hkn, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh0.ne', one_pow,
        one_mul]
    have hM0_nn : 0 ≤ M₀ := (norm_nonneg (f μ)).trans (hM₀ μ hμ)
    refine h1d.trans ((mul_le_mul_of_nonneg_right hC1d_le (by positivity)).trans ?_)
    have hinner : h⁻¹ ^ n * (C0 * (h⁻¹ ^ j' * M₀ + h ^ k * Mq)) + h ^ (k - n) * Mq ≤
        (C0 + 1) * (h⁻¹ ^ multiIdxOrder α * M₀ + h ^ (q - multiIdxOrder α) * Mq) := by
      calc h⁻¹ ^ n * (C0 * (h⁻¹ ^ j' * M₀ + h ^ k * Mq)) + h ^ (k - n) * Mq
          = C0 * (h⁻¹ ^ n * (h⁻¹ ^ j' * M₀) + h⁻¹ ^ n * (h ^ k * Mq)) + h ^ (k - n) * Mq := by
            ring
        _ = C0 * (h⁻¹ ^ multiIdxOrder α * M₀ + h ^ (q - multiIdxOrder α) * Mq) +
              h ^ (q - multiIdxOrder α) * Mq := by
            rw [hpow_M₀, hpow_Mq1, show k - n = q - multiIdxOrder α by dsimp [k]; omega]
        _ ≤ C0 * (h⁻¹ ^ multiIdxOrder α * M₀ + h ^ (q - multiIdxOrder α) * Mq) +
              (h⁻¹ ^ multiIdxOrder α * M₀ + h ^ (q - multiIdxOrder α) * Mq) :=
            add_le_add le_rfl (le_add_of_nonneg_left (by positivity))
        _ = (C0 + 1) * (h⁻¹ ^ multiIdxOrder α * M₀ + h ^ (q - multiIdxOrder α) * Mq) := by ring
    exact (mul_le_mul_of_nonneg_left hinner hC1_pos.le).trans_eq (by ring)

/-- **Multi-dimensional box Landau–Kolmogorov derivative interpolation** on
`O = Set.pi Set.univ fun i ↦ Ioo (a i) (b i)` with side lengths bounded below by `w > 0`:
`‖multiIdxDeriv O α f μ‖ ≤ C * max 1 w⁻¹ ^ |α| * (M₀ + M₀^{1 - |α|/q} M_q^{|α|/q})`. -/
theorem norm_multiIdxDeriv_box_le_interp (p q : ℕ) :
    ∃ C > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a b : Fin p → ℝ} {w : ℝ}, 0 < w → (∀ i, w ≤ b i - a i) →
      {f : (Fin p → ℝ) → E} → ContDiffOn ℝ q f (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) →
      ∀ {M₀ Mq : ℝ}, (∀ μ ∈ Set.pi Set.univ fun i ↦ Ioo (a i) (b i), ‖f μ‖ ≤ M₀) →
      (∀ β : Fin p → ℕ, multiIdxOrder β = q →
        ∀ μ ∈ Set.pi Set.univ fun i ↦ Ioo (a i) (b i),
          ‖multiIdxDeriv (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) β f μ‖ ≤ Mq) →
      ∀ {α : Fin p → ℕ}, multiIdxOrder α ≤ q →
      ∀ μ ∈ Set.pi Set.univ fun i ↦ Ioo (a i) (b i),
        ‖multiIdxDeriv (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) α f μ‖ ≤
          C * max 1 w⁻¹ ^ multiIdxOrder α *
            (M₀ + M₀ ^ (1 - (multiIdxOrder α : ℝ) / q) * Mq ^ ((multiIdxOrder α : ℝ) / q)) := by
  obtain ⟨Cs, hCs0, hCs⟩ := norm_multiIdxDeriv_box_le_interp_scale_prefix p q p le_rfl
  refine ⟨max 1 (Cs * (2 + 3 ^ q)), by positivity,
    fun {E} _ _ {a b w} hw hba {f} hf {M₀ Mq} hM₀ hMq {α} hαq μ hμ ↦ ?_⟩
  have hab : ∀ i, a i < b i := fun i ↦ by linarith [hba i]
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (f μ)).trans (hM₀ μ hμ)
  have hvac : ∀ i : Fin p, p ≤ i.1 → α i = 0 := fun i hi ↦ absurd i.2 (not_lt.2 hi)
  by_cases hp0 : p = 0
  · subst hp0
    have hα0 : α = 0 := Subsingleton.elim α 0
    subst hα0; rw [multiIdxDeriv_zero, multiIdxOrder_zero, pow_zero, mul_one]
    simp only [Nat.cast_zero, zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    exact (hM₀ μ hμ).trans (by nlinarith [le_max_left (1 : ℝ) (Cs * (2 + 3 ^ q))])
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    have hMq_nn : 0 ≤ Mq :=
      (norm_nonneg _).trans (hMq (Pi.single ⟨0, hp_pos⟩ q) (multiIdxOrder_single _ _) μ hμ)
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
          (by simpa only [multiIdxOrder_apply] using Nat.le_zero.1 hαq)
      subst hα0
      simp only [multiIdxDeriv_zero, multiIdxOrder_zero, pow_zero, mul_one, Nat.cast_zero,
        div_zero, sub_zero, Real.rpow_one, Real.rpow_zero]
      have h1C : (1 : ℝ) ≤ max 1 (Cs * (2 + 3 ^ 0)) := le_max_left _ _
      rw [pow_zero] at h1C
      exact (hM₀ μ hμ).trans (by nlinarith)
    · refine (interp_opt_of_forall_scale hαq hq_pos hw hM₀_nn hMq_nn hCs0
        fun h hh0 hhw ↦ hCs hab hf hMq_nn hM₀ hMq hαq hvac hh0
          (fun i ↦ hhw.trans (by linarith [hba i])) μ hμ).trans ?_
      have h3 : (3 : ℝ) ^ multiIdxOrder α ≤ 3 ^ q := pow_le_pow_right₀ (by norm_num) hαq
      have hCsC : Cs * (2 + 3 ^ multiIdxOrder α) ≤ max 1 (Cs * (2 + 3 ^ q)) :=
        (mul_le_mul_of_nonneg_left (by linarith) hCs0.le).trans (le_max_right _ _)
      gcongr

private theorem box_prod_interp_le {q k m : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hmq : m ≤ q)
    {R₀ N : ℝ} (hR₀pos : 0 < R₀) (hR₀N : R₀ ≤ N) {j : Fin k → ℕ}
    (hj_sum : ∑ i : Fin k, j i = m) :
    ∏ i : Fin k, (R₀ + R₀ ^ (1 - (j i : ℝ) / q) * N ^ ((j i : ℝ) / q)) ≤
      (2 : ℝ) ^ k * (N * (1 + R₀ ^ (q - 1))) := by
  have hq_pos : 0 < q := lt_of_lt_of_le hk1 (hkm.trans hmq)
  have hNpos : 0 < N := lt_of_lt_of_le hR₀pos hR₀N
  let θ (i : Fin k) : ℝ := (j i : ℝ) / q
  have hθ_sum : ∑ i : Fin k, θ i = (m : ℝ) / q := by
    simp only [θ, ← Finset.sum_div, ← Nat.cast_sum, hj_sum]
  have hθ1 : ∑ i : Fin k, θ i ≤ 1 := by
    rw [hθ_sum]; exact (div_le_one (Nat.cast_pos.2 hq_pos)).2 (Nat.cast_le.2 hmq)
  have hterm (i : Fin k) : R₀ + R₀ ^ (1 - θ i) * N ^ θ i ≤ 2 * (R₀ ^ (1 - θ i) * N ^ θ i) := by
    have hθi0 : 0 ≤ θ i := by positivity
    have hle : R₀ ≤ R₀ ^ (1 - θ i) * N ^ θ i := by
      calc R₀ = R₀ ^ (1 - θ i) * R₀ ^ θ i := by
            rw [← Real.rpow_add hR₀pos, sub_add_cancel, Real.rpow_one]
        _ ≤ R₀ ^ (1 - θ i) * N ^ θ i := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hR₀pos.le hR₀N hθi0) (by positivity)
    linarith
  calc ∏ i : Fin k, (R₀ + R₀ ^ (1 - θ i) * N ^ θ i)
      ≤ ∏ i : Fin k, (2 * (R₀ ^ (1 - θ i) * N ^ θ i)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hterm i
    _ = (2 : ℝ) ^ k * ((∏ i : Fin k, R₀ ^ (1 - θ i)) * ∏ i : Fin k, N ^ θ i) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 : ℝ) ^ k * (R₀ ^ ((k : ℝ) - ∑ i : Fin k, θ i) * N ^ (∑ i : Fin k, θ i)) := by
        rw [← Real.rpow_sum_of_pos hR₀pos, ← Real.rpow_sum_of_pos hNpos]
        simp [Finset.sum_sub_distrib]
    _ = (2 : ℝ) ^ k *
          (R₀ ^ (k - 1 : ℕ) * (R₀ ^ (1 - ∑ i : Fin k, θ i) * N ^ (∑ i : Fin k, θ i))) := by
        have hexp : (k : ℝ) - ∑ i : Fin k, θ i = ((k - 1 : ℕ) : ℝ) + (1 - ∑ i : Fin k, θ i) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]; ring
        rw [hexp, Real.rpow_add hR₀pos, Real.rpow_natCast, mul_assoc]
    _ ≤ (2 : ℝ) ^ k * (N * (1 + R₀ ^ (q - 1))) := by
        have hgeo : R₀ ^ (1 - ∑ i : Fin k, θ i) * N ^ (∑ i : Fin k, θ i) ≤ N := by
          calc R₀ ^ (1 - ∑ i : Fin k, θ i) * N ^ (∑ i : Fin k, θ i)
              ≤ N ^ (1 - ∑ i : Fin k, θ i) * N ^ (∑ i : Fin k, θ i) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hR₀pos.le hR₀N (sub_nonneg.2 hθ1)) (by positivity)
            _ = N := by rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
        have hR_pow : R₀ ^ (k - 1) ≤ 1 + R₀ ^ (q - 1) := by
          rcases le_total R₀ 1 with hR1 | hR1
          · exact (pow_le_one₀ hR₀pos.le hR1).trans (le_add_of_nonneg_right (by positivity))
          · exact (pow_le_pow_right₀ hR1 (Nat.sub_le_sub_right (hkm.trans hmq) 1)).trans
              (le_add_of_nonneg_left zero_le_one)
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hgeo (by positivity)).trans
          ((mul_le_mul_of_nonneg_right hR_pow hNpos.le).trans_eq (mul_comm _ _))) (by positivity)

/-- **Box scalar composition bound** in `W^{q,∞,γ}(O, F)` with factor
`(1 + sup_{μ ∈ O} ‖ρ μ‖ ^ (q - 1))` on any open box `O = Π i, Ioo (a i) (b i)` with
`∀ i, w ≤ b i - a i` (`0 < w`). -/
theorem paramNorm_comp_sub_zero_le_box (p q : ℕ) :
    ∃ C > 0, ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ}, 0 ≤ γ →
      ∀ {a b : Fin p → ℝ} {w : ℝ}, 0 < w → (∀ i, w ≤ b i - a i) →
      ∀ {U : Set E}, IsOpen U → Convex ℝ U → (0 : E) ∈ U →
      ∀ {f : E → F} {ρ : (Fin p → ℝ) → E}, ContDiffOn ℝ (max 1 q) f U →
      MapsTo ρ (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) U →
      ∀ {M : ℝ}, (∀ k, 1 ≤ k → k ≤ max 1 q → ∀ y ∈ U, ‖iteratedFDeriv ℝ k f y‖ ≤ M) →
      HasParamBound q (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ρ →
      paramNorm q γ (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) (fun μ ↦ f (ρ μ) - f 0) ≤
        C * (max 1 γ * max 1 w⁻¹) ^ q * M *
          paramNorm q γ (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ρ *
          (1 + sSup ((fun μ ↦ ‖ρ μ‖) '' Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ^ (q - 1)) := by
  obtain ⟨Cb, _, hCb⟩ := norm_multiIdxDeriv_box_le_interp p q
  let Cb' : ℝ := max 1 Cb
  let Cα (α : Fin p → ℕ) : ℝ :=
    if multiIdxOrder α = 0 then 1
    else ∑ c : OrderedFinpartition (multiIdxOrder α),
      (p : ℝ) ^ multiIdxOrder α * Cb' ^ c.length * (2 : ℝ) ^ c.length
  let C : ℝ := ∑ α ∈ (multiIdxSet (p := p) q), Cα α
  have hCα0 (α) : 0 ≤ Cα α := by dsimp [Cα]; split_ifs <;> positivity
  have hC0 : Cα 0 = 1 := ite_eq_left_iff.2 fun h ↦ absurd (multiIdxOrder_zero p) h
  have hC_ge1 : 1 ≤ C := hC0 ▸ Finset.single_le_sum (fun α _ ↦ hCα0 α)
    (mem_multiIdxSet.2 (by rw [multiIdxOrder_zero]; exact Nat.zero_le q))
  refine ⟨C, by linarith,
    fun {E F} _ _ _ _ {γ} hγ {a b w} hw hba {U} hU hUc hU0 {f ρ} hf hmaps {M} hM hρ ↦ ?_⟩
  let O : Set (Fin p → ℝ) := Set.pi Set.univ fun i ↦ Ioo (a i) (b i)
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  let R₀ : ℝ := sSup ((fun μ ↦ ‖ρ μ‖) '' O)
  let N : ℝ := paramNorm q γ O ρ
  have hR₀0 : 0 ≤ R₀ := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  have hN0 : 0 ≤ N := paramNorm_nonneg hγ O ρ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 le_rfl (le_max_left 1 q) 0 hU0)
  have hf1 : ∀ y ∈ U, ‖fderiv ℝ f y‖ ≤ M := fun y hy ↦ by
    simpa only [← norm_iteratedFDeriv_one] using hM 1 le_rfl (le_max_left 1 q) y hy
  have hdiff := (hf.of_le (le_max_left _ _)).differentiableOn one_ne_zero
  obtain ⟨hρc, hρb⟩ := (hasParamBound_iff q O ρ).1 hρ
  have hR₀_le_N : R₀ ≤ N := Real.sSup_le
    (fun _ ⟨μ, hμ, h⟩ ↦ h ▸ norm_zero_le_paramNorm hγ hρ hμ) hN0
  have hfac1 : 1 ≤ max 1 γ * max 1 w⁻¹ :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  rcases eq_or_lt_of_le hR₀0 with hR₀z | hR₀pos
  · have hρ0 : ∀ μ ∈ O, ρ μ = 0 := fun μ hμ ↦ norm_le_zero_iff.1 <| by
      simpa only [multiIdxDeriv_zero, hR₀z] using
        le_csSup (hρb 0 (by rw [multiIdxOrder_zero]; exact Nat.zero_le q)) (mem_image_of_mem _ hμ)
    have hp0 : paramNorm q γ O (fun μ ↦ f (ρ μ) - f 0) = 0 := by
      rw [paramNorm_apply]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hs : sSup ((fun μ ↦ ‖multiIdxDeriv O α (fun ν ↦ f (ρ ν) - f 0) μ‖) '' O) = 0 := by
        refine le_antisymm (Real.sSup_le ?_ le_rfl)
          (Real.sSup_nonneg (s := (fun μ ↦ ‖multiIdxDeriv O α (fun ν ↦ f (ρ ν) - f 0) μ‖) '' O)
            fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)
        rintro _ ⟨μ, hμ, rfl⟩
        have hz : multiIdxDeriv O α (fun ν ↦ f (ρ ν) - f 0) μ = 0 := by
          rcases Nat.eq_zero_or_pos (multiIdxOrder α) with hk0 | hk0
          · have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <|
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
                (by simpa only [multiIdxOrder_apply] using hk0)
            subst hα0; rw [multiIdxDeriv_zero, hρ0 μ hμ, sub_self]
          · have heq0 : EqOn (fun ν ↦ f (ρ ν) - f 0) (fun _ ↦ (0 : F)) O := fun ν hν ↦ by
              simp [hρ0 ν hν]
            rw [multiIdxDeriv_apply, iteratedFDerivWithin_congr heq0 hμ,
              iteratedFDerivWithin_of_isOpen _ hO hμ, iteratedFDeriv_const_of_ne hk0.ne']
            simp
        dsimp only; rw [hz, norm_zero]
      rw [hs, mul_zero]
    rw [hp0]; positivity
  · rw [paramNorm_apply,
      show C * (max 1 γ * max 1 w⁻¹) ^ q * M * N * (1 + R₀ ^ (q - 1)) =
        ∑ α ∈ (multiIdxSet (p := p) q),
          Cα α * (max 1 γ * max 1 w⁻¹) ^ q * M * N * (1 + R₀ ^ (q - 1)) by
        simp only [C, Finset.sum_mul]]
    refine Finset.sum_le_sum fun α hα ↦ pow_mul_sSup_le hγ (by positivity) fun μ hμ ↦ ?_
    have hα_q : multiIdxOrder α ≤ q := mem_multiIdxSet.1 hα
    rcases Nat.eq_zero_or_pos (multiIdxOrder α) with hk0 | hk_pos
    · have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
          (by simpa only [multiIdxOrder_apply] using hk0)
      subst hα0; rw [multiIdxOrder_zero, pow_zero, one_mul, multiIdxDeriv_zero, hC0, one_mul]
      have hmvt := hUc.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hdiff z hz).differentiableAt (hU.mem_nhds hz)) hf1 hU0 (hmaps hμ)
      rw [sub_zero] at hmvt
      have hmvt' := hmvt.trans (mul_le_mul_of_nonneg_left (norm_zero_le_paramNorm hγ hρ hμ) hM0)
      have hfacq : 1 ≤ (max 1 γ * max 1 w⁻¹) ^ q := one_le_pow₀ hfac1
      calc ‖f (ρ μ) - f 0‖ ≤ 1 * (M * N) * 1 := by simpa only [one_mul, mul_one] using hmvt'
        _ ≤ (max 1 γ * max 1 w⁻¹) ^ q * (M * N) * (1 + R₀ ^ (q - 1)) := by
            gcongr; exact le_add_of_nonneg_right (pow_nonneg hR₀0 _)
        _ = (max 1 γ * max 1 w⁻¹) ^ q * M * N * (1 + R₀ ^ (q - 1)) := by ring
    · rcases eq_or_lt_of_le hγ with rfl | hγpos
      · rw [zero_pow hk_pos.ne', zero_mul]; positivity
      · have hq_pos : 0 < q := lt_of_lt_of_le hk_pos hα_q
        have hcomp_eq : multiIdxDeriv O α (fun ν ↦ f (ρ ν) - f 0) μ =
            multiIdxDeriv O α (f ∘ ρ) μ := by
          rw [multiIdxDeriv_apply, multiIdxDeriv_apply, iteratedFDerivWithin_of_isOpen _ hO hμ,
            iteratedFDerivWithin_of_isOpen _ hO hμ]
          have hcd : ContDiffAt ℝ (multiIdxOrder α : ℕ) (f ∘ ρ) μ :=
            (((hf.of_le (le_max_right _ _)).comp hρc hmaps).of_le
              (by exact_mod_cast hα_q)).contDiffAt (hO.mem_nhds hμ)
          rw [show (fun ν ↦ f (ρ ν) - f 0) = (f ∘ ρ) - (fun _ ↦ f 0) from rfl,
            iteratedFDeriv_sub_apply hcd contDiffAt_const,
            iteratedFDeriv_const_of_ne hk_pos.ne']
          simp
        rw [hcomp_eq]
        have hmult := mul_le_mul_of_nonneg_left
          (norm_multiIdxDeriv_le_iteratedFDeriv hO α (f ∘ ρ) hμ) (pow_nonneg hγ (multiIdxOrder α))
        rw [iteratedFDeriv_comp ((hf.of_le (le_max_right _ _)).contDiffAt (hU.mem_nhds (hmaps hμ)))
          (hρc.contDiffAt (hO.mem_nhds hμ)) (by exact_mod_cast hα_q)] at hmult
        refine hmult.trans
          ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hγ _)).trans ?_)
        have hCα_eq : Cα α = ∑ _c : OrderedFinpartition (multiIdxOrder α),
            (p : ℝ) ^ multiIdxOrder α * Cb' ^ _c.length * (2 : ℝ) ^ _c.length :=
          ite_eq_right_iff.2 fun h ↦ absurd h hk_pos.ne'
        rw [Finset.mul_sum, hCα_eq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun c _ ↦
          (mul_le_mul_of_nonneg_left (c.norm_compAlongOrderedFinpartition_le _ _)
            (pow_nonneg hγ _)).trans ?_
        have hf_le := hM c.length (c.length_pos hk_pos)
          (c.length_le.trans (hα_q.trans (le_max_right 1 q))) (ρ μ) (hmaps hμ)
        have hγs : γ ^ multiIdxOrder α = ∏ i : Fin c.length, γ ^ c.partSize i := by
          nth_rw 1 [← orderedFinpartition_sum_partSize c]
          exact (Finset.prod_pow_eq_pow_sum Finset.univ _ γ).symm
        have hps : (p : ℝ) ^ multiIdxOrder α = ∏ i : Fin c.length, (p : ℝ) ^ c.partSize i := by
          nth_rw 1 [← orderedFinpartition_sum_partSize c]
          exact (Finset.prod_pow_eq_pow_sum Finset.univ _ (p : ℝ)).symm
        have hstep (i : Fin c.length) :
            γ ^ c.partSize i * ‖iteratedFDeriv ℝ (c.partSize i) ρ μ‖ ≤
              (p : ℝ) ^ c.partSize i * Cb' * (max 1 γ * max 1 w⁻¹) ^ c.partSize i *
                (R₀ + R₀ ^ (1 - (c.partSize i : ℝ) / q) * N ^ ((c.partSize i : ℝ) / q)) := by
          let j := c.partSize i
          have hjq : j ≤ q := (c.partSize_le i).trans hα_q
          have hrpow_cancel : γ ^ j * (γ⁻¹ ^ q * N) ^ ((j : ℝ) / q) = N ^ ((j : ℝ) / q) := by
            have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq_pos.ne'
            rw [Real.mul_rpow (pow_nonneg (inv_nonneg.2 hγpos.le) _) hN0,
              ← Real.rpow_natCast γ⁻¹ q, ← Real.rpow_natCast γ j,
              ← Real.rpow_mul (inv_nonneg.2 hγpos.le), Real.inv_rpow hγpos.le,
              ← Real.rpow_neg hγpos.le, show -((q : ℝ) * ((j : ℝ) / q)) = -(j : ℝ) by
                field_simp [hqne], ← mul_assoc, ← Real.rpow_add hγpos, add_neg_cancel,
              Real.rpow_zero, one_mul]
          have hsum := mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_sum_multiIdxDeriv hO
            (hρc.of_le (by exact_mod_cast hjq)) hμ) (pow_nonneg hγpos.le j)
          rw [Finset.mul_sum] at hsum
          refine hsum.trans ((Finset.sum_le_sum
            (g := fun _ ↦ Cb' * (max 1 γ * max 1 w⁻¹) ^ j *
              (R₀ + R₀ ^ (1 - (j : ℝ) / q) * N ^ ((j : ℝ) / q))) fun φ _ ↦ ?_).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, j]; ring))
          have hord := (iteratedFDeriv_comp_single hO (hρc.of_le (by exact_mod_cast hjq)) hμ φ).1
          have h0_le : ∀ ν ∈ O, ‖ρ ν‖ ≤ R₀ := fun ν hν ↦ by
            have hmem : ‖ρ ν‖ ∈ (fun μ ↦ ‖ρ μ‖) '' O := mem_image_of_mem (fun μ ↦ ‖ρ μ‖) hν
            have hbdd : BddAbove ((fun μ ↦ ‖ρ μ‖) '' O) := by
              simpa only [multiIdxDeriv_zero] using
                hρb 0 (by rw [multiIdxOrder_zero]; exact Nat.zero_le q)
            exact le_csSup hbdd hmem
          have hq_le : ∀ β : Fin p → ℕ, multiIdxOrder β = q → ∀ ν ∈ O,
              ‖multiIdxDeriv O β ρ ν‖ ≤ γ⁻¹ ^ q * N := fun β hβ ν hν ↦
            ((le_inv_mul_iff₀ (pow_pos hγpos q)).2
              (hβ ▸ term_le_paramNorm_loc hγpos.le hρ hβ.le hν)).trans_eq (by rw [inv_pow])
          have hbd := hCb hw hba (hρc.of_le le_rfl) h0_le hq_le (hord.le.trans hjq) μ hμ
          rw [hord] at hbd
          have hγ_le : γ ^ j ≤ max 1 γ ^ j := pow_le_pow_left₀ hγpos.le (le_max_right _ _) j
          have h1_le : (1 : ℝ) ≤ max 1 γ ^ j := one_le_pow₀ (le_max_left _ _)
          calc γ ^ j * ‖multiIdxDeriv O _ ρ μ‖
              ≤ γ ^ j * (Cb * max 1 w⁻¹ ^ j * (R₀ + R₀ ^ (1 - (j : ℝ) / q) *
                  (γ⁻¹ ^ q * N) ^ ((j : ℝ) / q))) := mul_le_mul_of_nonneg_left hbd (by positivity)
            _ = Cb * max 1 w⁻¹ ^ j * (γ ^ j * R₀ + R₀ ^ (1 - (j : ℝ) / q) * N ^ ((j : ℝ) / q)) := by
                rw [← hrpow_cancel]; ring
            _ ≤ Cb' * max 1 w⁻¹ ^ j * (max 1 γ ^ j * R₀ +
                  max 1 γ ^ j * (R₀ ^ (1 - (j : ℝ) / q) * N ^ ((j : ℝ) / q))) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
                  (add_le_add (mul_le_mul_of_nonneg_right hγ_le hR₀0)
                    (le_mul_of_one_le_left (by positivity) h1_le)) (by positivity) (by positivity)
            _ = Cb' * (max 1 γ * max 1 w⁻¹) ^ j *
                  (R₀ + R₀ ^ (1 - (j : ℝ) / q) * N ^ ((j : ℝ) / q)) := by rw [mul_pow]; ring
        have hprod := box_prod_interp_le (c.length_pos hk_pos) c.length_le hα_q hR₀pos hR₀_le_N
          (orderedFinpartition_sum_partSize c)
        have hfac_le : (max 1 γ * max 1 w⁻¹) ^ multiIdxOrder α ≤ (max 1 γ * max 1 w⁻¹) ^ q :=
          pow_le_pow_right₀ hfac1 hα_q
        calc γ ^ multiIdxOrder α * (‖iteratedFDeriv ℝ c.length f (ρ μ)‖ *
                ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) ρ μ‖)
            = ‖iteratedFDeriv ℝ c.length f (ρ μ)‖ *
                ∏ i : Fin c.length, (γ ^ c.partSize i * ‖iteratedFDeriv ℝ (c.partSize i) ρ μ‖) := by
              rw [hγs, Finset.prod_mul_distrib]; ring
          _ ≤ M * ∏ i : Fin c.length, ((p : ℝ) ^ c.partSize i * Cb' *
                (max 1 γ * max 1 w⁻¹) ^ c.partSize i *
                (R₀ + R₀ ^ (1 - (c.partSize i : ℝ) / q) * N ^ ((c.partSize i : ℝ) / q))) :=
              mul_le_mul hf_le (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hstep i)
                (Finset.prod_nonneg fun _ _ ↦ by positivity) hM0
          _ = M * ((p : ℝ) ^ multiIdxOrder α * Cb' ^ c.length *
                (max 1 γ * max 1 w⁻¹) ^ multiIdxOrder α *
                ∏ i : Fin c.length,
                  (R₀ + R₀ ^ (1 - (c.partSize i : ℝ) / q) * N ^ ((c.partSize i : ℝ) / q))) := by
              simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, ← hps, ← orderedFinpartition_sum_partSize c,
                Finset.prod_pow_eq_pow_sum]
          _ ≤ M * ((p : ℝ) ^ multiIdxOrder α * Cb' ^ c.length * (max 1 γ * max 1 w⁻¹) ^ q *
                ((2 : ℝ) ^ c.length * (N * (1 + R₀ ^ (q - 1))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul
                (mul_le_mul_of_nonneg_left hfac_le (by positivity)) hprod
                (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)) hM0
          _ = (p : ℝ) ^ multiIdxOrder α * Cb' ^ c.length * (2 : ℝ) ^ c.length *
                (max 1 γ * max 1 w⁻¹) ^ q * M * N * (1 + R₀ ^ (q - 1)) := by ring

/-- **Box scalar composition bound** on `O = Π i, Ioo (a i) (b i)` for bounded `0 ≤ γ ≤ Γ`. -/
theorem paramNorm_comp_sub_zero_le_box_of_le (p q : ℕ) :
    ∃ C > 0, ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] {γ Γ : ℝ}, 0 ≤ γ → γ ≤ Γ →
      ∀ {a b : Fin p → ℝ} {w : ℝ}, 0 < w → (∀ i, w ≤ b i - a i) →
      ∀ {U : Set E}, IsOpen U → Convex ℝ U → (0 : E) ∈ U →
      ∀ {f : E → F} {ρ : (Fin p → ℝ) → E}, ContDiffOn ℝ (max 1 q) f U →
      MapsTo ρ (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) U →
      ∀ {M : ℝ}, (∀ k, 1 ≤ k → k ≤ max 1 q → ∀ y ∈ U, ‖iteratedFDeriv ℝ k f y‖ ≤ M) →
      HasParamBound q (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ρ →
      paramNorm q γ (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) (fun μ ↦ f (ρ μ) - f 0) ≤
        C * (max 1 Γ * max 1 w⁻¹) ^ q * M *
          paramNorm q γ (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ρ *
          (1 + sSup ((fun μ ↦ ‖ρ μ‖) '' Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ^ (q - 1)) := by
  obtain ⟨C, hC0, hC⟩ := paramNorm_comp_sub_zero_le_box p q
  refine ⟨C, hC0,
    fun {E F} _ _ _ _ {γ Γ} hγ hγΓ {a b w} hw hba {U} hU hUc hU0 {f ρ} hf hmaps {M} hM hρ ↦ ?_⟩
  have hbd := hC hγ hw hba hU hUc hU0 hf hmaps hM hρ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 le_rfl (le_max_left 1 q) 0 hU0)
  have hpow : (max 1 γ * max 1 w⁻¹) ^ q ≤ (max 1 Γ * max 1 w⁻¹) ^ q :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (max_le_max le_rfl hγΓ)
      (by positivity)) q
  refine hbd.trans ?_
  have hN0 : 0 ≤ paramNorm q γ (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ρ :=
    paramNorm_nonneg hγ _ ρ
  have hs_nn : 0 ≤ sSup ((fun μ ↦ ‖ρ μ‖) '' Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) :=
    Real.sSup_nonneg (s := (fun μ ↦ ‖ρ μ‖) '' Set.pi Set.univ fun i ↦ Ioo (a i) (b i))
      fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := hx; exact norm_nonneg _
  have hR0 : 0 ≤ 1 + sSup ((fun μ ↦ ‖ρ μ‖) '' Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ^ (q - 1) :=
    by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hC0.le) hM0) hN0) hR0

/-- **Ball scalar composition bound** on `Metric.ball c r` (`0 < r`, `0 ≤ γ ≤ Γ`) with factor
`(1 + sup_{μ ∈ ball c r} ‖ρ μ‖ ^ (q - 1))`. -/
theorem paramNorm_comp_sub_zero_le_ball_of_le (p q : ℕ) :
    ∃ C > 0, ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] {γ Γ : ℝ}, 0 ≤ γ → γ ≤ Γ →
      ∀ (c : Fin p → ℝ) {r : ℝ}, 0 < r →
      ∀ {U : Set E}, IsOpen U → Convex ℝ U → (0 : E) ∈ U →
      ∀ {f : E → F} {ρ : (Fin p → ℝ) → E}, ContDiffOn ℝ (max 1 q) f U →
      MapsTo ρ (Metric.ball c r) U →
      ∀ {M : ℝ}, (∀ k, 1 ≤ k → k ≤ max 1 q → ∀ y ∈ U, ‖iteratedFDeriv ℝ k f y‖ ≤ M) →
      HasParamBound q (Metric.ball c r) ρ →
      paramNorm q γ (Metric.ball c r) (fun μ ↦ f (ρ μ) - f 0) ≤
        C * (max 1 Γ * max 1 (2 * r)⁻¹) ^ q * M *
          paramNorm q γ (Metric.ball c r) ρ *
          (1 + sSup ((fun μ ↦ ‖ρ μ‖) '' Metric.ball c r) ^ (q - 1)) := by
  obtain ⟨C, hC0, hC⟩ := paramNorm_comp_sub_zero_le_box_of_le p q
  refine ⟨C, hC0,
    fun {E F} _ _ _ _ {γ Γ} hγ hγΓ c {r} hr {U} hU hUc hU0 {f ρ} hf hmaps {M} hM hρ ↦ ?_⟩
  have hball : Metric.ball c r = Set.pi Set.univ fun i ↦ Ioo (c i - r) (c i + r) := by
    ext μ; rw [Metric.mem_ball, dist_pi_lt_iff hr, Set.mem_univ_pi]
    refine forall_congr' fun i ↦ ?_
    rw [Real.dist_eq, abs_lt, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hball] at hmaps hρ ⊢
  exact hC hγ hγΓ (by linarith : 0 < 2 * r) (fun i ↦ by linarith) hU hUc hU0 hf hmaps hM hρ

end BoxAndIntervalInterp

end UnitAddTorus
