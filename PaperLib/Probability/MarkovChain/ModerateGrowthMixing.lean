module

public import PaperLib.Probability.MarkovChain.WalkHeatKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Diaconis–Saloff-Coste Moderate-Growth Mixing

Quantitative two-sided total-variation mixing bounds for symmetric random walks on finite groups
of $(A, d)$-moderate volume growth (Diaconis–Saloff-Coste, 1994), built on `TauCeti.groupConvPow`,
`TauCeti.uniformProb`, `ProbabilityTheory.tvDistVec`, and
`PaperLib.Probability.MarkovChain.WalkHeatKernel`. For the finite Heisenberg group
$H_3(n)$ instantiation, see `PaperLib.Probability.MarkovChain.HeisenbergMixing`.

## Main declarations

- `HasModerateGrowth`, `hasModerateGrowth_def`, `hasModerateGrowth_iff`,
  `HasModerateGrowth.card_div_growth_le`, `HasModerateGrowth.one_le`: $(A, d)$-moderate volume
  growth $V(k) / V(\Delta) \ge A^{-1} (k / \Delta)^d$ for $1 \le k \le \Delta$.
- `dscUpperConst`, `dscUpperConst_pos`, `one_le_dscUpperConst`,
  `tvDistVec_groupConvPow_le_of_hasModerateGrowth`: exact Diaconis–Saloff-Coste upper bound
  $\|\nu^{\star k} - \pi\|_{\mathrm{TV}} \le 2^{d(d+3)/4}\sqrt{A}\,e^{-c}$ for
  $k \ge (1 + c)\,\Delta^2 / L$.
- `dscLowerRateConst`, `dscLowerRateConst_pos`,
  `spectralGap_groupWalkKernel_le_of_hasModerateGrowth`,
  `tvDistVec_groupConvPow_ge_of_hasModerateGrowth`,
  `tvDistVec_groupConvPow_ge_exp_neg_of_hasModerateGrowth`: geodesic two-ball test-function upper
  bound on the spectral gap ($\frac{25}{4} 5^d A / \Delta^2$ for $\Delta \ge 20$) and matching
  exponential total-variation lower bounds (including the $2^{4d+2} A^2$ scale).
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Moderate volume growth -/

section ModerateGrowthDefs
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Predicate that a generating set $S \subseteq G$ has $(A, d)$-moderate volume growth:
$V(k) / V(\Delta) \ge A^{-1} (k / \Delta)^d$ for all $1 \le k \le \Delta(S)$. -/
def HasModerateGrowth (S : Finset G) (A : ℝ) (d : ℕ) : Prop :=
  0 < A ∧ ∀ k : ℕ, 1 ≤ k → k ≤ cayleyDiameter S →
    (1 / A) * ((k : ℝ) / (cayleyDiameter S : ℝ)) ^ d ≤
      (cayleyGrowth S k : ℝ) / (cayleyGrowth S (cayleyDiameter S) : ℝ)

lemma hasModerateGrowth_def (S : Finset G) (A : ℝ) (d : ℕ) :
    HasModerateGrowth S A d = (0 < A ∧ ∀ k : ℕ, 1 ≤ k → k ≤ cayleyDiameter S →
      (1 / A) * ((k : ℝ) / (cayleyDiameter S : ℝ)) ^ d ≤
        (cayleyGrowth S k : ℝ) / (cayleyGrowth S (cayleyDiameter S) : ℝ)) := rfl

@[simp, grind =] lemma hasModerateGrowth_iff (S : Finset G) (A : ℝ) (d : ℕ) :
    HasModerateGrowth S A d ↔ 0 < A ∧ ∀ k : ℕ, 1 ≤ k → k ≤ cayleyDiameter S →
      (1 / A) * ((k : ℝ) / (cayleyDiameter S : ℝ)) ^ d ≤
        (cayleyGrowth S k : ℝ) / (cayleyGrowth S (cayleyDiameter S) : ℝ) := Iff.rfl

/-- Reciprocal volume bound under moderate growth:
$|G| / V(k) \le A\,(\Delta / k)^d$ for $1 \le k \le \Delta$. -/
theorem HasModerateGrowth.card_div_growth_le {S : Finset G} {A : ℝ} {d : ℕ}
    (hmg : HasModerateGrowth S A d) (h1 : (1 : G) ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {k : ℕ} (hk1 : 1 ≤ k) (hkΔ : k ≤ cayleyDiameter S) :
    (Fintype.card G : ℝ) / (cayleyGrowth S k : ℝ) ≤
      A * ((cayleyDiameter S : ℝ) / (k : ℝ)) ^ d := by
  have hVk : (0 : ℝ) < cayleyGrowth S k :=
    Nat.cast_pos.mpr <| Finset.card_pos.mpr ⟨1, one_mem_cayleyPow h1 k⟩
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < cayleyDiameter S := Nat.cast_pos.mpr (by omega)
  have hA := hmg.1; have hbd := hmg.2 k hk1 hkΔ
  rw [cayleyGrowth_cayleyDiameter h1 hgen] at hbd; rw [div_le_iff₀ hVk]
  have hmul := mul_le_mul_of_nonneg_left hbd (mul_nonneg hA.le hcard.le)
  rw [show A * (Fintype.card G : ℝ) * ((cayleyGrowth S k : ℝ) / (Fintype.card G : ℝ)) =
      A * (cayleyGrowth S k : ℝ) by field_simp [hcard.ne'],
    show A * (Fintype.card G : ℝ) * ((1 / A) * ((k : ℝ) / (cayleyDiameter S : ℝ)) ^ d) =
      (Fintype.card G : ℝ) * ((k : ℝ) / (cayleyDiameter S : ℝ)) ^ d by field_simp [hA.ne']] at hmul
  have hinv := mul_le_mul_of_nonneg_right hmul (pow_nonneg (div_nonneg hΔ_pos.le hk_pos.le) d)
  have hprod : ((k : ℝ) / (cayleyDiameter S : ℝ)) ^ d *
      ((cayleyDiameter S : ℝ) / (k : ℝ)) ^ d = 1 := by
    rw [← mul_pow]; field_simp [hk_pos.ne', hΔ_pos.ne']; exact one_pow d
  have h1' : (Fintype.card G : ℝ) * ((k : ℝ) / (cayleyDiameter S : ℝ)) ^ d *
      ((cayleyDiameter S : ℝ) / (k : ℝ)) ^ d = (Fintype.card G : ℝ) := by
    rw [mul_assoc, hprod, mul_one]
  linarith [h1', show A * (cayleyGrowth S k : ℝ) * ((cayleyDiameter S : ℝ) / (k : ℝ)) ^ d =
      A * ((cayleyDiameter S : ℝ) / (k : ℝ)) ^ d * (cayleyGrowth S k : ℝ) by ring]

/-- Whenever `1 ≤ cayleyDiameter S`, $(A, d)$-moderate volume growth forces `1 ≤ A`. -/
theorem HasModerateGrowth.one_le {S : Finset G} {A : ℝ} {d : ℕ}
    (hmg : HasModerateGrowth S A d) (h1 : (1 : G) ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hΔ1 : 1 ≤ cayleyDiameter S) : 1 ≤ A := by
  have h := hmg.card_div_growth_le h1 hgen hΔ1 (le_refl _)
  have hΔ_pos : (0 : ℝ) < cayleyDiameter S := Nat.cast_pos.mpr hΔ1
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rwa [cayleyGrowth_cayleyDiameter h1 hgen, div_self hcard.ne', div_self hΔ_pos.ne', one_pow,
    mul_one] at h

end ModerateGrowthDefs

/-! ### 2. Diaconis–Saloff-Coste moderate-growth total-variation upper bound -/

section ModerateGrowthUpper

/-- Exact Diaconis–Saloff-Coste prefactor $B(A, d) = 2^{d(d+3)/4}\sqrt{A}$ in the moderate-growth
total-variation upper bound. -/
noncomputable def dscUpperConst (A : ℝ) (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 4) * Real.sqrt A

lemma dscUpperConst_def (A : ℝ) (d : ℕ) :
    dscUpperConst A d = (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 4) * Real.sqrt A := rfl

lemma dscUpperConst_pos {A : ℝ} {d : ℕ} (hA : 0 < A) : 0 < dscUpperConst A d := by
  rw [dscUpperConst_def]; positivity

lemma one_le_dscUpperConst {A : ℝ} {d : ℕ} (hA : 1 ≤ A) : 1 ≤ dscUpperConst A d := by
  rw [dscUpperConst_def]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
    (by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith)

variable {G : Type*} [Group G] [Fintype G]

private lemma heatKernel_stage1a [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (hsym : ∀ s : G, ν s⁻¹ = ν s) (h1 : (1 : G) ∈ walkSupport ν)
    (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {L : ℝ} (hL : 0 < L) (hνL : ∀ s ∈ walkSupport ν, L ≤ ν s)
    {A : ℝ} {d : ℕ} (hd : 0 < d) (hmg : HasModerateGrowth (walkSupport ν) A d)
    (hΔ2 : 2 ≤ cayleyDiameter (walkSupport ν))
    (hHerm : (groupWalkMatrix ν).IsHermitian) :
    let s₁ : ℝ := (1 / 20 : ℝ) * (cayleyDiameter (walkSupport ν) : ℝ) ^ 2 / L
    ∑ i : G, Real.exp (-2 * s₁ * (1 - hHerm.eigenvalues i)) ≤
      4 * (2 : ℝ) ^ d * A * (cayleyDiameter (walkSupport ν) : ℝ) ^ d := by
  intro s₁; set S := walkSupport ν; set Δ := cayleyDiameter S
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  have hΔ_ge2 : (2 : ℝ) ≤ Δ := Nat.ofNat_le_cast.mpr hΔ2
  have hV1_pos : (0 : ℝ) < cayleyGrowth S 1 :=
    Nat.cast_pos.mpr <| Finset.card_pos.mpr ⟨1, one_mem_cayleyPow h1 1⟩
  have hA := hmg.1; let ev := hHerm.eigenvalues
  obtain ⟨hH_nn, hf_mean, hu_eq_l2, hu_dirichlet⟩ := heatKernel_identities hν hsym hHerm
  obtain ⟨hu_deriv, hu_anti⟩ := heatKernel_u_deriv_and_anti hν hsym hHerm
  let u : ℝ → ℝ := fun t ↦ ∑ i : G, Real.exp (-2 * t * (1 - ev i))
  have hcap : (Fintype.card G : ℝ) / (cayleyGrowth S 1 : ℝ) ≤ A * (Δ : ℝ) ^ d := by
    simpa using hmg.card_div_growth_le h1 hgen (le_refl 1) (by omega)
  have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
  suffices h1a : u s₁ ≤ 8 * ((Fintype.card G : ℝ) / (cayleyGrowth S 1 : ℝ)) by
    nlinarith only [h1a, hcap, h2d, mul_pos hA (pow_pos hΔ_pos d)]
  by_contra hgt; push Not at hgt
  let α : ℝ := L * (cayleyGrowth S 1 : ℝ) / 4
  let g : ℝ → ℝ := fun t ↦ Real.exp (α * t) * u t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (α * t) *
      (α * u t + -2 * ∑ i : G, (1 - ev i) * Real.exp (-2 * t * (1 - ev i)))) t := fun t ↦ by
    have he : HasDerivAt (fun τ : ℝ ↦ Real.exp (α * τ)) (Real.exp (α * t) * α) t :=
      (by simpa using (hasDerivAt_id t).const_mul α : HasDerivAt (fun τ : ℝ ↦ α * τ) α t).exp
    convert he.mul (hu_deriv t) using 1; ring
  have hg_anti : AntitoneOn g (Set.Icc 0 s₁) := antitoneOn_of_deriv_nonpos (convex_Icc 0 s₁)
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
    rw [interior_Icc] at ht; rw [(hg_deriv t).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hut : 8 * ((Fintype.card G : ℝ) / (cayleyGrowth S 1 : ℝ)) < u t :=
      lt_of_lt_of_le hgt (hu_anti ht.2.le)
    let f : G → ℝ := fun x ↦ (Fintype.card G : ℝ) * walkHeatKernel hHerm t x
    have hquarter : (Fintype.card G : ℝ)⁻¹ * ∑ x : G,
        ((cayleyGrowth S 1 : ℝ)⁻¹ * ∑ y ∈ cayleyPow S 1, f (y * x)) ^ 2 ≤
        (1 / 4 : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2) := by
      rw [← hu_eq_l2 t]
      have hb2 := ballAvg_l2_sq_le h1 1 (fun x ↦ mul_nonneg hcard.le (hH_nn t ht.1.le x))
        (hf_mean t)
      linarith only [hb2, hut, div_pos hcard hV1_pos]
    have h4 := (hu_eq_l2 t).symm ▸ l2Sq_le_four_mul_sub_of_quarter hquarter
    set E : ℝ := (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
      ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2
    have hb1 : (Fintype.card G : ℝ)⁻¹ * ∑ x : G,
        (f x - (cayleyGrowth S 1 : ℝ)⁻¹ * ∑ y ∈ cayleyPow S 1, f (y * x)) ^ 2 ≤
        (2 / (L * (cayleyGrowth S 1 : ℝ))) * E := by
      refine (ballAvg_sub_sq_le h1 1 f).trans ?_
      rw [cayleyPow_one, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_support_sq_le_dirichlet hν hL hνL f)
        (inv_nonneg.mpr hV1_pos.le)).trans_eq (by dsimp [E]; field_simp [hL.ne', hV1_pos.ne'])
    have hstep : u t ≤ (8 / (L * (cayleyGrowth S 1 : ℝ))) * E :=
      h4.trans ((mul_le_mul_of_nonneg_left hb1 (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))
    have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ α by positivity)
    rw [show α * (8 / (L * (cayleyGrowth S 1 : ℝ)) * E) = 2 * E by
      dsimp [α]; field_simp [hL.ne', hV1_pos.ne']; ring] at hmul
    rw [hu_dirichlet t]; change α * u t + -2 * E ≤ 0; linarith only [hmul]
  have hs₁_nn : 0 ≤ s₁ := by positivity
  have hg_le : g s₁ ≤ (Fintype.card G : ℝ) := by
    simpa [g, u] using hg_anti (Set.left_mem_Icc.mpr hs₁_nn) (Set.right_mem_Icc.mpr hs₁_nn) hs₁_nn
  have hu_exp : u s₁ ≤ (Fintype.card G : ℝ) * Real.exp (-(α * s₁)) := by
    have h2' := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (-(α * s₁))).le
    rwa [show Real.exp (-(α * s₁)) * g s₁ = u s₁ by
      dsimp [g]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul],
      mul_comm] at h2'
  have hαs₁ : (cayleyGrowth S 1 : ℝ) / 20 ≤ α * s₁ := by
    have hEq : α * s₁ = (cayleyGrowth S 1 : ℝ) * (Δ : ℝ) ^ 2 / 80 := by
      dsimp [α, s₁]; field_simp [hL.ne']; ring
    have hΔsq : (4 : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith only [hΔ_ge2]
    rw [hEq]; nlinarith only [hΔsq, hV1_pos]
  have hexp_bound : Real.exp (-(α * s₁)) < 8 / (cayleyGrowth S 1 : ℝ) := by
    have h1' := Real.exp_le_exp.mpr
      (by linarith only [hαs₁] : -(α * s₁) ≤ -((cayleyGrowth S 1 : ℝ) / 20))
    have h2' : (cayleyGrowth S 1 : ℝ) / 20 ≤
        Real.exp ((cayleyGrowth S 1 : ℝ) / 20) / Real.exp 1 := by
      rw [← Real.exp_sub]; linarith only [Real.add_one_le_exp ((cayleyGrowth S 1 : ℝ) / 20 - 1)]
    have he : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hmul := mul_le_mul_of_nonneg_right h2' (Real.exp_pos 1).le
    rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at hmul
    have h3' : (cayleyGrowth S 1 : ℝ) / 8 < Real.exp ((cayleyGrowth S 1 : ℝ) / 20) := by
      nlinarith only [hmul, he, hV1_pos]
    have h4' : Real.exp (-((cayleyGrowth S 1 : ℝ) / 20)) < 8 / (cayleyGrowth S 1 : ℝ) := by
      rw [Real.exp_neg, lt_div_iff₀ hV1_pos, inv_mul_lt_iff₀ (Real.exp_pos _)]; linarith only [h3']
    exact lt_of_le_of_lt h1' h4'
  have hlt : u s₁ < 8 * ((Fintype.card G : ℝ) / (cayleyGrowth S 1 : ℝ)) :=
    (hu_exp.trans_lt (mul_lt_mul_of_pos_left hexp_bound hcard)).trans_eq (by ring)
  linarith only [hgt, hlt]

private lemma heatKernel_spectral_burnin [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (hsym : ∀ s : G, ν s⁻¹ = ν s) (h1 : (1 : G) ∈ walkSupport ν)
    (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {L : ℝ} (hL : 0 < L) (hνL : ∀ s ∈ walkSupport ν, L ≤ ν s)
    {A : ℝ} {d : ℕ} (hd : 0 < d) (hmg : HasModerateGrowth (walkSupport ν) A d)
    (hΔ2 : 2 ≤ cayleyDiameter (walkSupport ν))
    (hHerm : (groupWalkMatrix ν).IsHermitian) :
    let s : ℝ := ((1 / 20 : ℝ) + (d : ℝ) / 4) * (cayleyDiameter (walkSupport ν) : ℝ) ^ 2 / L
    ∑ i : G, Real.exp (-2 * s * (1 - hHerm.eigenvalues i)) ≤
      4 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * A := by
  intro s; set S := walkSupport ν; set Δ := cayleyDiameter S
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  have hA := hmg.1; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let ev := hHerm.eigenvalues
  obtain ⟨hH_nn, hf_mean, hu_eq_l2, hu_dirichlet⟩ := heatKernel_identities hν hsym hHerm
  obtain ⟨hu_deriv, hu_anti⟩ := heatKernel_u_deriv_and_anti hν hsym hHerm
  let u : ℝ → ℝ := fun t ↦ ∑ i : G, Real.exp (-2 * t * (1 - ev i))
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  set s₁ : ℝ := (1 / 20 : ℝ) * (Δ : ℝ) ^ 2 / L
  set s₂ : ℝ := ((d : ℝ) / 4) * (Δ : ℝ) ^ 2 / L
  set M : ℝ := 4 * (2 : ℝ) ^ d * A
  have hs₁_nn : 0 ≤ s₁ := by positivity
  have hs₂_nn : 0 ≤ s₂ := by positivity
  have hM_pos : 0 < M := by positivity
  have hu_s1 : u s₁ ≤ M * (Δ : ℝ) ^ d :=
    heatKernel_stage1a hν hsym h1 hgen hL hνL hd hmg hΔ2 hHerm
  have hpow_eq : 4 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * A = (8 : ℝ) ^ ((d : ℝ) / 2) * M := by
    dsimp [M]
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) d, show (5 : ℝ) * (d : ℝ) / 2 = 3 * ((d : ℝ) / 2) + (d : ℝ) by
        ring, Real.rpow_add (by norm_num)]
    ring
  rw [show s = s₁ + s₂ by dsimp [s, s₁, s₂]; ring, hpow_eq]
  change u (s₁ + s₂) ≤ (8 : ℝ) ^ ((d : ℝ) / 2) * M
  by_cases hdone : u (s₁ + s₂) ≤ M
  · exact hdone.trans (le_mul_of_one_le_left hM_pos.le
      (Real.one_le_rpow (by norm_num) (by positivity)))
  push Not at hdone
  set p : ℝ := 2 / (d : ℝ); set c₀ : ℝ := L / (2 * (d : ℝ) * (Δ : ℝ) ^ 2 * M ^ p)
  have hp_pos : 0 < p := by positivity
  let ψ : ℝ → ℝ := fun t ↦ (u t) ^ (-p) - c₀ * t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      (-p * (u t) ^ (-p - 1) * (-2 * ∑ i : G, (1 - ev i) * Real.exp (-2 * t * (1 - ev i))) - c₀)
      t := fun t ↦
    ((Real.hasDerivAt_rpow_const (Or.inl (hu_pos t).ne')).comp t (hu_deriv t)).sub
      (by simpa using (hasDerivAt_id t).const_mul c₀)
  have hψ_mono : MonotoneOn ψ (Set.Icc s₁ (s₁ + s₂)) := monotoneOn_of_deriv_nonneg
    (convex_Icc s₁ (s₁ + s₂))
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
    rw [interior_Icc] at ht; rw [(hψ_deriv t).deriv]
    have ht_nn : 0 ≤ t := hs₁_nn.trans ht.1.le
    have hut_pos : 0 < u t := hu_pos t
    have hut_gt : M < u t := lt_of_lt_of_le hdone (hu_anti ht.2.le)
    have hut_le : u t ≤ M * (Δ : ℝ) ^ d := (hu_anti ht.1.le).trans hu_s1
    set tr : ℝ := (Δ : ℝ) * (M / u t) ^ ((d : ℝ)⁻¹)
    have htr_lt_Δ : tr < (Δ : ℝ) :=
      (mul_lt_mul_of_pos_left (Real.rpow_lt_one (by positivity) ((div_lt_one hut_pos).mpr hut_gt)
        (by positivity)) hΔ_pos).trans_eq (mul_one _)
    have htr_ge_1 : (1 : ℝ) ≤ tr := by
      have hrat : (Δ : ℝ) ^ (-(d : ℝ)) ≤ M / u t := by
        rw [Real.rpow_neg hΔ_pos.le, Real.rpow_natCast, inv_eq_one_div,
          div_le_div_iff₀ (pow_pos hΔ_pos d) hut_pos, one_mul]; exact hut_le
      have hpow := Real.rpow_le_rpow (by positivity) hrat (inv_pos.mpr hd_pos).le
      rw [← Real.rpow_mul hΔ_pos.le, neg_mul, mul_inv_cancel₀ hd_pos.ne', Real.rpow_neg_one] at hpow
      exact (mul_inv_cancel₀ hΔ_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hpow hΔ_pos.le)
    set r : ℕ := Nat.floor tr
    have hr1 : 1 ≤ r := Nat.le_floor (by exact_mod_cast htr_ge_1)
    have hr_le_tr : (r : ℝ) ≤ tr := Nat.floor_le (by linarith only [htr_ge_1])
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have htr_lt_2r : tr < 2 * (r : ℝ) := by
      linarith only [Nat.lt_floor_add_one tr, show (1 : ℝ) ≤ r from Nat.one_le_cast.mpr hr1]
    let f : G → ℝ := fun x ↦ (Fintype.card G : ℝ) * walkHeatKernel hHerm t x
    have hquarter : (Fintype.card G : ℝ)⁻¹ * ∑ x : G,
        ((cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r, f (y * x)) ^ 2 ≤
        (1 / 4 : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2) := by
      rw [← hu_eq_l2 t]
      have hratio : ((Δ : ℝ) / (r : ℝ)) ^ d ≤ (2 : ℝ) ^ d * ((Δ : ℝ) / tr) ^ d := by
        rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d
        rw [div_le_iff₀ hr_pos,
          show 2 * ((Δ : ℝ) / tr) * (r : ℝ) = (Δ : ℝ) * (2 * (r : ℝ) / tr) by ring]
        exact le_mul_of_one_le_right hΔ_pos.le
          ((one_le_div (by linarith only [htr_ge_1])).mpr htr_lt_2r.le)
      have htrd : ((Δ : ℝ) / tr) ^ d = u t / M := by
        have h1' : (Δ : ℝ) / tr = (M / u t) ^ (-(d : ℝ)⁻¹) := by
          dsimp [tr]; rw [div_mul_eq_div_div, div_self hΔ_pos.ne', one_div,
            Real.rpow_neg (by positivity)]
        rw [h1', ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), neg_mul,
          inv_mul_cancel₀ hd_pos.ne', Real.rpow_neg_one, inv_div]
      have hhb := (ballAvg_l2_sq_le h1 r (fun x ↦ mul_nonneg hcard.le (hH_nn t ht_nn x))
        (hf_mean t)).trans (hmg.card_div_growth_le h1 hgen hr1 (Nat.floor_le_of_le htr_lt_Δ.le))
      refine hhb.trans ((mul_le_mul_of_nonneg_left hratio hA.le).trans_eq ?_)
      rw [htrd]; dsimp [M]; field_simp [hA.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) d).ne']
      exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
    have h4 := (hu_eq_l2 t).symm ▸ l2Sq_le_four_mul_sub_of_quarter hquarter
    have hVr : (0 : ℝ) < cayleyGrowth S r :=
      Nat.cast_pos.mpr <| Finset.card_pos.mpr ⟨1, one_mem_cayleyPow h1 r⟩
    set E : ℝ := (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
      ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2
    have hE_nn : 0 ≤ E := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hν.nonneg _) (sq_nonneg _))
    have hsub : (Fintype.card G : ℝ)⁻¹ * ∑ x : G,
        (f x - (cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r, f (y * x)) ^ 2 ≤
        (2 * (r : ℝ) ^ 2 / L) * E := by
      refine (ballAvg_sub_sq_le h1 r f).trans ?_
      have hsum_le := Finset.sum_le_sum (s := cayleyPow S r) fun y hy ↦ mul_le_mul_of_nonneg_left
        (sum_sq_sub_mul_le_cayleyPow (S := S) f r y hy) (inv_nonneg.mpr hcard.le)
      rw [Finset.sum_const, nsmul_eq_mul, ← cayleyGrowth_def] at hsum_le
      have h2nd : (cayleyGrowth S r : ℝ)⁻¹ * ∑ y ∈ cayleyPow S r,
          ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f (y * x) - f x) ^ 2) ≤
          (r : ℝ) ^ 2 * ((Fintype.card G : ℝ)⁻¹ * ∑ s ∈ S, ∑ w : G, (f (s * w) - f w) ^ 2) :=
        (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hVr.le)).trans_eq
          (by field_simp [hVr.ne'])
      exact h2nd.trans ((mul_le_mul_of_nonneg_left (sum_support_sq_le_dirichlet hν hL hνL f)
        (sq_nonneg (r : ℝ))).trans_eq (by dsimp [E]; ring))
    have htr_sq : tr ^ 2 = (Δ : ℝ) ^ 2 * M ^ p * (u t) ^ (-p) := by
      dsimp [tr, p]; rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
        show (d : ℝ)⁻¹ * (2 : ℕ) = 2 / (d : ℝ) by push_cast; ring,
        Real.div_rpow hM_pos.le hut_pos.le, div_eq_mul_inv, ← Real.rpow_neg hut_pos.le]; ring
    have hstep : u t ≤ (8 * ((Δ : ℝ) ^ 2 * M ^ p * (u t) ^ (-p)) / L) * E := by
      have hrt : (r : ℝ) ^ 2 ≤ tr ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le_tr 2
      have h1' : 4 * ((2 * (r : ℝ) ^ 2 / L) * E) = (8 * (r : ℝ) ^ 2 / L) * E := by ring
      have h2' : (8 * (r : ℝ) ^ 2 / L) * E ≤ (8 * tr ^ 2 / L) * E := by gcongr
      rw [← htr_sq]
      exact h4.trans ((mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 4)).trans
        (h1' ▸ h2'))
    have hMp_ne : M ^ p ≠ 0 := (Real.rpow_pos_of_pos hM_pos p).ne'
    have hup_ne : (u t) ^ (-p) ≠ 0 := (Real.rpow_pos_of_pos hut_pos (-p)).ne'
    have hE_lb : L / (8 * (Δ : ℝ) ^ 2 * M ^ p) * (u t) ^ (1 + p) ≤ E := by
      have hmul := mul_le_mul_of_nonneg_left hstep
        (show 0 ≤ L / (8 * (Δ : ℝ) ^ 2 * M ^ p * (u t) ^ (-p)) by positivity)
      rw [← mul_assoc, show L / (8 * (Δ : ℝ) ^ 2 * M ^ p * (u t) ^ (-p)) *
          (8 * ((Δ : ℝ) ^ 2 * M ^ p * (u t) ^ (-p)) / L) = 1 by
            field_simp [hL.ne', hΔ_pos.ne', hMp_ne, hup_ne], one_mul] at hmul
      refine le_trans (le_of_eq ?_) hmul
      rw [Real.rpow_add hut_pos, Real.rpow_one, Real.rpow_neg hut_pos.le]
      field_simp [(Real.rpow_pos_of_pos hut_pos p).ne', hΔ_pos.ne', hMp_ne]
    have hfinal := mul_le_mul_of_nonneg_left hE_lb (show 0 ≤ 2 * p * (u t) ^ (-p - 1) by positivity)
    have hlhs : 2 * p * (u t) ^ (-p - 1) * (L / (8 * (Δ : ℝ) ^ 2 * M ^ p) * (u t) ^ (1 + p)) =
        c₀ := by
      rw [show 2 * p * (u t) ^ (-p - 1) * (L / (8 * (Δ : ℝ) ^ 2 * M ^ p) * (u t) ^ (1 + p)) =
          (2 * p * (L / (8 * (Δ : ℝ) ^ 2 * M ^ p))) * ((u t) ^ (-p - 1) * (u t) ^ (1 + p)) by ring,
        ← Real.rpow_add hut_pos, show -p - 1 + (1 + p) = 0 by ring, Real.rpow_zero, mul_one]
      have hEq : c₀ = L / (2 * (d : ℝ) * (Δ : ℝ) ^ 2 * M ^ p) := rfl
      have hpEq : p = 2 / (d : ℝ) := rfl
      rw [hEq, hpEq]; field_simp [hd_pos.ne', hΔ_pos.ne', hMp_ne]; ring
    rw [hu_dirichlet t]; change 0 ≤ -p * (u t) ^ (-p - 1) * (-2 * E) - c₀
    nlinarith only [hfinal, hlhs]
  have hψ_le := hψ_mono (Set.left_mem_Icc.mpr (by linarith only [hs₂_nn]))
    (Set.right_mem_Icc.mpr (by linarith only [hs₂_nn])) (by linarith only [hs₂_nn])
  have hcs2 : c₀ * s₂ = (1 / 8 : ℝ) * M ^ (-p) := by
    dsimp [c₀, s₂]; rw [Real.rpow_neg hM_pos.le]
    field_simp [hd_pos.ne', hΔ_pos.ne', hL.ne', (Real.rpow_pos_of_pos hM_pos p).ne']; ring
  have hlb : (1 / 8 : ℝ) * M ^ (-p) ≤ (u (s₁ + s₂)) ^ (-p) := by
    dsimp [ψ] at hψ_le
    linarith only [hψ_le, hcs2, Real.rpow_pos_of_pos (hu_pos s₁) (-p),
      show c₀ * (s₁ + s₂) - c₀ * s₁ = c₀ * s₂ by ring]
  have hinv := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 / 8 : ℝ) * M ^ (-p)) hlb
    (show -((d : ℝ) / 2) ≤ 0 by linarith only [hd_pos])
  rw [← Real.rpow_mul (hu_pos (s₁ + s₂)).le,
    show -p * -((d : ℝ) / 2) = 1 by dsimp [p]; field_simp [hd_pos.ne'], Real.rpow_one,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg hM_pos.le _), ← Real.rpow_mul hM_pos.le,
    show -p * -((d : ℝ) / 2) = 1 by dsimp [p]; field_simp [hd_pos.ne'], Real.rpow_one,
    Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), one_div, inv_inv] at hinv
  exact hinv

private lemma dsc_upper_algebra {d : ℕ} (hd : 0 < d) :
    4 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * Real.exp ((d : ℝ) / 2 - 19 / 10) +
      8 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * Real.exp (-4) ≤
      4 * (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2) := by
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have he1 : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  have hterm1 : 4 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * Real.exp ((d : ℝ) / 2 - 19 / 10) ≤
      3 * (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2) := by
    have he_lt : Real.exp 1 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num, h23]
      nlinarith only [lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 2.8),
        Real.exp_pos 1]
    have hed : Real.exp ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) * (d : ℝ) / 4) := by
      rw [show Real.exp ((d : ℝ) / 2) = (Real.exp 1) ^ ((d : ℝ) / 2) by
        rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]]
      exact (Real.rpow_le_rpow (Real.exp_pos 1).le he_lt (by positivity)).trans_eq
        (by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring)
    have hexp_exp : (13 : ℝ) * (d : ℝ) / 4 ≤ ((d * (d + 3) : ℕ) : ℝ) / 2 + 3 / 2 := by
      have hnat : 13 * d ≤ 2 * (d * (d + 3)) + 6 := by
        rcases eq_or_ne d 1 with rfl | h1
        · omega
        · have : 2 ≤ d := by omega
          nlinarith
      have hreal : (13 * d : ℝ) ≤ (2 * (d * (d + 3)) + 6 : ℝ) := by exact_mod_cast hnat
      push_cast at hreal ⊢; linarith only [hreal]
    have hconst : 4 * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(19 / 10 : ℝ)) ≤ 3 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num, h23, mul_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * (19 / 10 : ℝ) = 19 / 5 by norm_num]
      have he3 : (15 : ℝ) ≤ Real.exp 3 := by
        rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
        nlinarith only [he1, sq_nonneg (Real.exp 1), Real.exp_pos 1]
      linarith only [he3, Real.exp_le_exp.mpr (by norm_num : (3 : ℝ) ≤ 19 / 5)]
    calc 4 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * Real.exp ((d : ℝ) / 2 - 19 / 10)
        = 4 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) *
            (Real.exp ((d : ℝ) / 2) * Real.exp (-(19 / 10 : ℝ))) := by
              rw [← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ 4 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) *
            ((2 : ℝ) ^ ((3 : ℝ) * (d : ℝ) / 4) * Real.exp (-(19 / 10 : ℝ))) := by gcongr
      _ = 4 * Real.exp (-(19 / 10 : ℝ)) * (2 : ℝ) ^ ((13 : ℝ) * (d : ℝ) / 4) := by
            rw [show (13 : ℝ) * (d : ℝ) / 4 = (5 : ℝ) * (d : ℝ) / 2 + (3 : ℝ) * (d : ℝ) / 4 by ring,
              Real.rpow_add (by norm_num)]; ring
      _ ≤ 4 * Real.exp (-(19 / 10 : ℝ)) * (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2 + 3 / 2) := by
            gcongr; norm_num
      _ = (4 * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(19 / 10 : ℝ))) *
            (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2) := by rw [Real.rpow_add (by norm_num)]; ring
      _ ≤ 3 * (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2) := by gcongr
  have hterm2 : 8 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * Real.exp (-4) ≤
      (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2) := by
    have hexp_le : (5 : ℝ) * (d : ℝ) / 2 ≤ ((d * (d + 3) : ℕ) : ℝ) / 2 + 1 := by
      push_cast; nlinarith only [hd_ge1]
    have h16 : 16 * Real.exp (-4) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul,
        show Real.exp 4 = (Real.exp 1 ^ 2) ^ 2 by rw [← pow_mul, ← Real.exp_nat_mul]; norm_num]
      have hsq : (6 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith only [he1, Real.exp_pos 1]
      nlinarith only [hsq]
    calc 8 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * Real.exp (-4)
        ≤ 8 * (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2 + 1) * Real.exp (-4) := by gcongr; norm_num
      _ = (16 * Real.exp (-4)) * (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      _ ≤ 1 * (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2) := by gcongr
      _ = (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2) := one_mul _
  linarith only [hterm1, hterm2]

/-- **Diaconis–Saloff-Coste moderate-growth total-variation upper bound**: for a symmetric random
walk on a finite group $G$ whose support contains $1$, generates $G$, has $(A, d)$-moderate volume
growth ($d \ge 1$), and satisfies $\nu(s) \ge L > 0$ on its support,
$$\|\nu^{\star k} - \pi\|_{\mathrm{TV}} \le 2^{d(d+3)/4}\sqrt{A}\,e^{-c}$$
whenever $k \ge (1 + c)\,\Delta^2 / L$ ($c \ge 0$). -/
theorem tvDistVec_groupConvPow_le_of_hasModerateGrowth [DecidableEq G]
    {ν : G → ℝ} (hν : IsProbDist ν) (hsym : ∀ s : G, ν s⁻¹ = ν s)
    (h1 : (1 : G) ∈ walkSupport ν) (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {L : ℝ} (hL : 0 < L) (hνL : ∀ s ∈ walkSupport ν, L ≤ ν s)
    {A : ℝ} {d : ℕ} (hd : 0 < d) (hmg : HasModerateGrowth (walkSupport ν) A d)
    {c : ℝ} (hc : 0 ≤ c) {k : ℕ}
    (hk : (1 + c) * (cayleyDiameter (walkSupport ν) : ℝ) ^ 2 / L ≤ (k : ℝ)) :
    tvDistVec (TauCeti.groupConvPow ν k) (TauCeti.uniformProb G) ≤
      dscUpperConst A d * Real.exp (-c) := by
  set S := walkSupport ν; set Δ := cayleyDiameter S
  rcases eq_or_ne Δ 0 with hΔ0 | hΔ_ne
  · have huniv := cayleyPow_cayleyDiameter_eq_univ h1 hgen
    rw [show cayleyDiameter S = 0 from hΔ0, cayleyPow_zero] at huniv
    have hcard1 : Fintype.card G = 1 := by
      have := congrArg Finset.card huniv; simpa using this.symm
    have heq : TauCeti.groupConvPow ν k = TauCeti.uniformProb G := by
      ext x; have hx1 : x = 1 := Finset.mem_singleton.mp (huniv.symm ▸ Finset.mem_univ x)
      have hsum := (TauCeti.isProbDist_groupConvPow hν k).sum_eq_one
      rw [← huniv, Finset.sum_singleton] at hsum
      rw [hx1, hsum, TauCeti.uniformProb_apply, hcard1]; simp
    rw [heq, tvDistVec_self]; exact mul_nonneg (dscUpperConst_pos hmg.1).le (Real.exp_pos _).le
  have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ_ne
  have hA1 : 1 ≤ A := hmg.one_le h1 hgen hΔ1
  have hB1 : 1 ≤ dscUpperConst A d := one_le_dscUpperConst hA1
  have hcard_ge2 : 2 ≤ Fintype.card G := by
    by_contra hlt; push Not at hlt
    have hcard1 : Fintype.card G = 1 := by have := Fintype.card_pos (α := G); omega
    exact hΔ_ne (Nat.eq_zero_of_le_zero <| Nat.sInf_le (s := {n | cayleyPow S n = Finset.univ}) <|
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [cayleyPow_zero, Finset.card_singleton, Finset.card_univ, hcard1]))
  rcases eq_or_ne Δ 1 with hΔ_eq1 | hΔ_ne1
  · have hS_univ : S = Finset.univ := by
      have h := cayleyPow_cayleyDiameter_eq_univ h1 hgen
      rwa [show cayleyDiameter S = 1 from hΔ_eq1, cayleyPow_one] at h
    have hlow : ∀ s : G, L ≤ TauCeti.groupConvPow ν 1 s := fun s ↦ by
      rw [TauCeti.groupConvPow_one]; exact hνL s (hS_univ ▸ Finset.mem_univ s)
    have hsep := (tvDistVec_le_sepDist (TauCeti.isProbDist_groupConvPow hν k)).trans
      (by simpa [mul_one] using sepDist_groupConvPow_mul_le_of_lower hν hlow k)
    have hcardL_le1 : (Fintype.card G : ℝ) * L ≤ 1 :=
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
          (Fintype.card G : ℝ) * L = ∑ _ : G, L).trans_le
        ((Finset.sum_le_sum fun s _ ↦ hνL s (hS_univ ▸ Finset.mem_univ s)).trans_eq hν.sum_eq_one)
    have hkL : 1 + c ≤ (k : ℝ) * L := (div_le_iff₀ hL).mp (by simpa [hΔ_eq1] using hk)
    have hpow_le : (1 - (Fintype.card G : ℝ) * L) ^ k ≤ Real.exp (-c) := by
      have h1' : (1 - (Fintype.card G : ℝ) * L) ^ k ≤
          Real.exp (-((k : ℝ) * ((Fintype.card G : ℝ) * L))) := by
        calc (1 - (Fintype.card G : ℝ) * L) ^ k
            ≤ (Real.exp (-((Fintype.card G : ℝ) * L))) ^ k :=
              pow_le_pow_left₀ (by linarith only [hcardL_le1])
                (by linarith only [Real.add_one_le_exp (-((Fintype.card G : ℝ) * L))]) k
          _ = Real.exp (-((k : ℝ) * ((Fintype.card G : ℝ) * L))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have hcard2 : (2 : ℝ) ≤ Fintype.card G := Nat.ofNat_le_cast.mpr hcard_ge2
      exact h1'.trans (Real.exp_le_exp.mpr (by nlinarith only [hkL, hc, hcard2, hL]))
    exact hsep.trans (hpow_le.trans (le_mul_of_one_le_left (Real.exp_pos _).le hB1))
  have hΔ2 : 2 ≤ Δ := by omega
  by_cases htriv : 1 ≤ dscUpperConst A d * Real.exp (-c)
  · exact (tvDistVec_le_one (TauCeti.isProbDist_groupConvPow hν k)
      TauCeti.isProbDist_uniformProb).trans htriv
  push Not at htriv
  have hc_quad : (d : ℝ) * ((d : ℝ) + 3) / 8 < c := by
    have h1' := mul_lt_mul_of_pos_right htriv (Real.exp_pos c)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul,
      dscUpperConst_def] at h1'
    have hsqrtA : 1 ≤ Real.sqrt A := by
      rw [Real.le_sqrt (by norm_num) (by linarith only [hA1])]; linarith only [hA1]
    have hc_lb : (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 4) < Real.exp c := by
      nlinarith only [h1', hsqrtA,
        Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (((d * (d + 3) : ℕ) : ℝ) / 4)]
    have hc_log : (((d * (d + 3) : ℕ) : ℝ) / 4) * Real.log 2 < c := by
      have := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hc_lb
      rwa [Real.log_rpow (by norm_num), Real.log_exp] at this
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [show (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) by rw [Real.log_exp]]
      refine Real.log_lt_log (Real.exp_pos _) (lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_)
      rw [← Real.exp_nat_mul]; norm_num; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2' := mul_lt_mul_of_pos_left hlog2_gt
      (show (0 : ℝ) < ((d * (d + 3) : ℕ) : ℝ) / 4 by positivity)
    push_cast at h2' hc_log; linarith only [h2', hc_log]
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ1
  have hΔ_ge2 : (2 : ℝ) ≤ Δ := Nat.ofNat_le_cast.mpr hΔ2
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hL_half : L ≤ 1 / 2 := by
    have hS_ge2 : 2 ≤ S.card := by
      by_contra hlt; push Not at hlt
      have hS1 : S = {1} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, fun s hs ↦ by
        by_contra hne
        have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨1, h1, s, hs, Ne.symm hne⟩; omega⟩
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card hcard_ge2
      have htop : ∀ g : G, g = 1 := fun g ↦ by
        have hg : g ∈ Subgroup.closure (S : Set G) := hgen ▸ Subgroup.mem_top g
        rwa [hS1, Finset.coe_singleton, Subgroup.closure_singleton_one] at hg
      exact hxy (by rw [htop x, htop y])
    have hsum : (S.card : ℝ) * L ≤ 1 :=
      (by rw [Finset.sum_const, nsmul_eq_mul] : (S.card : ℝ) * L = ∑ _ ∈ S, L).trans_le
        ((Finset.sum_le_sum hνL).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ hν.nonneg _).trans_eq hν.sum_eq_one))
    have hS2 : (2 : ℝ) ≤ S.card := Nat.ofNat_le_cast.mpr hS_ge2; nlinarith only [hsum, hS2, hL]
  have hHerm : (groupWalkMatrix ν).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_groupWalkMatrix_iff ν).mpr hsym
  let ev := hHerm.eigenvalues
  have hev_lb : ∀ i : G, -1 + 2 * L ≤ ev i := fun i ↦
    eigenvalue_ge_neg_one_add_two_mul hν (hνL 1 h1) (hHerm.mulVec_eigenvectorBasis i) fun h0 ↦ by
      have hn := hHerm.eigenvectorBasis.orthonormal.1 i
      have hzero : hHerm.eigenvectorBasis i = 0 := by ext x; exact congrFun h0 x
      rw [hzero, norm_zero] at hn; norm_num at hn
  obtain ⟨i₀, hi₀_eq, hi₀_le⟩ := exists_trivial_eigenvalue_and_gap hν h1 hgen hL hνL hΔ1 hHerm
  have hl2_eq : (Fintype.card G : ℝ) * TauCeti.groupConvPow ν (2 * k) 1 - 1 =
      ∑ i ∈ Finset.univ.erase i₀, ev i ^ (2 * k) := by
    rw [← trace_groupWalkMatrix_pow ν hHerm (2 * k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_eq, one_pow]; dsimp [ev]; ring
  set s : ℝ := ((1 / 20 : ℝ) + (d : ℝ) / 4) * (Δ : ℝ) ^ 2 / L
  have hburn := heatKernel_spectral_burnin hν hsym h1 hgen hL hνL hd hmg hΔ2 hHerm
  have hs_le_k : s ≤ (k : ℝ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith only [hc_quad, hd_ge1] : (1 / 20 : ℝ) + (d : ℝ) / 4 ≤ 1 + c)
      (sq_nonneg _)) hL.le).trans hk
  let Ipos := (Finset.univ.erase i₀).filter (fun i ↦ 0 ≤ ev i)
  let Ineg := (Finset.univ.erase i₀).filter (fun i ↦ ¬ 0 ≤ ev i)
  have hpos_bound : ∑ i ∈ Ipos, ev i ^ (2 * k) ≤
      4 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * Real.exp ((d : ℝ) / 2 - 19 / 10) *
        A * Real.exp (-2 * c) := by
    have hpt : ∀ i ∈ Ipos, ev i ^ (2 * k) ≤
        Real.exp (-2 * s * (1 - ev i)) *
          Real.exp ((d : ℝ) / 2 - 19 / 10) * Real.exp (-2 * c) := fun i hi ↦ by
      have hne : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
      have hnn : 0 ≤ ev i := (Finset.mem_filter.mp hi).2
      have h1' : ev i ^ (2 * k) ≤ Real.exp (-2 * (k : ℝ) * (1 - ev i)) := by
        calc ev i ^ (2 * k)
            ≤ (Real.exp (-(1 - ev i))) ^ (2 * k) :=
              pow_le_pow_left₀ hnn (by linarith only [Real.add_one_le_exp (-(1 - ev i))]) (2 * k)
          _ = Real.exp (-2 * (k : ℝ) * (1 - ev i)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hks : (19 / 20 + c - (d : ℝ) / 4) * (Δ : ℝ) ^ 2 / L ≤ (k : ℝ) - s := by
        have : (1 + c) * (Δ : ℝ) ^ 2 / L - s = (19 / 20 + c - (d : ℝ) / 4) * (Δ : ℝ) ^ 2 / L := by
          dsimp [s]; ring
        linarith only [hk, this]
      have h2' : -2 * ((k : ℝ) - s) * (1 - ev i) ≤ ((d : ℝ) / 2 - 19 / 10) + (-2 * c) := by
        have hmul1 : (19 / 20 + c - (d : ℝ) / 4) * (Δ : ℝ) ^ 2 / L * (L / (Δ : ℝ) ^ 2) ≤
            ((k : ℝ) - s) * (1 - ev i) :=
          (mul_le_mul_of_nonneg_right hks (by positivity)).trans
            (mul_le_mul_of_nonneg_left (by linarith only [hi₀_le i hne])
              (by linarith only [hs_le_k]))
        rw [show (19 / 20 + c - (d : ℝ) / 4) * (Δ : ℝ) ^ 2 / L * (L / (Δ : ℝ) ^ 2) =
            19 / 20 + c - (d : ℝ) / 4 by field_simp [hL.ne', hΔ_pos.ne']] at hmul1
        linarith only [hmul1]
      calc ev i ^ (2 * k)
          ≤ Real.exp (-2 * (k : ℝ) * (1 - ev i)) := h1'
        _ = Real.exp (-2 * s * (1 - ev i)) * Real.exp (-2 * ((k : ℝ) - s) * (1 - ev i)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-2 * s * (1 - ev i)) *
            Real.exp (((d : ℝ) / 2 - 19 / 10) + (-2 * c)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2') (Real.exp_pos _).le
        _ = Real.exp (-2 * s * (1 - ev i)) * Real.exp ((d : ℝ) / 2 - 19 / 10) *
            Real.exp (-2 * c) := by rw [Real.exp_add]; ring
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ipos)
      fun i _ _ ↦ (Real.exp_pos (-2 * s * (1 - ev i))).le
    calc ∑ i ∈ Ipos, ev i ^ (2 * k)
        ≤ (∑ i ∈ Ipos, Real.exp (-2 * s * (1 - ev i))) *
            Real.exp ((d : ℝ) / 2 - 19 / 10) * Real.exp (-2 * c) := by
              rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_le_sum hpt
      _ ≤ (4 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * A) *
            Real.exp ((d : ℝ) / 2 - 19 / 10) * Real.exp (-2 * c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsub.trans hburn)
            (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = _ := by ring
  have hneg_bound : ∑ i ∈ Ineg, ev i ^ (2 * k) ≤
      8 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * Real.exp (-4) * A * Real.exp (-2 * c) := by
    set m : ℕ := Nat.ceil (2 * s)
    have h2s_le_m : 2 * s ≤ (m : ℝ) := Nat.le_ceil (2 * s)
    have h1_le_eighth : (1 : ℝ) ≤ (1 / 8 : ℝ) * (Δ : ℝ) ^ 2 / L := by
      rw [le_div_iff₀ hL]; nlinarith only [hΔ_ge2, hL_half, hL]
    have hm_le_bound : (m : ℝ) ≤ (9 / 40 + (d : ℝ) / 2) * (Δ : ℝ) ^ 2 / L := by
      have : 2 * s + (1 / 8 : ℝ) * (Δ : ℝ) ^ 2 / L = (9 / 40 + (d : ℝ) / 2) * (Δ : ℝ) ^ 2 / L := by
        dsimp [s]; ring
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * s), h1_le_eighth, this]
    have hm_le_k : m ≤ k := Nat.cast_le.mp <|
      hm_le_bound.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by nlinarith only [hc_quad, hd_ge1] : (9 / 40 : ℝ) + (d : ℝ) / 2 ≤ 1 + c)
        (sq_nonneg _)) hL.le).trans hk)
    set r : ℕ := k - m
    have hr_ge : (31 / 40 + c - (d : ℝ) / 2) * (Δ : ℝ) ^ 2 / L ≤ (r : ℝ) := by
      rw [Nat.cast_sub hm_le_k]
      have : (1 + c) * (Δ : ℝ) ^ 2 / L - (9 / 40 + (d : ℝ) / 2) * (Δ : ℝ) ^ 2 / L =
          (31 / 40 + c - (d : ℝ) / 2) * (Δ : ℝ) ^ 2 / L := by ring
      linarith only [hk, hm_le_bound, this]
    have hsum_m : ∑ i ∈ Ineg, ev i ^ (2 * m) ≤ 8 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * A := by
      have h1' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ineg)
        fun i _ _ ↦ show 0 ≤ ev i ^ (2 * m) by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
      have h2' := sum_eig_pow_le_two_mul_heat hν hsym hHerm
        (fun i ↦ by linarith only [hev_lb i, hL]) m
      have h3' : ∑ i : G, Real.exp (-(m : ℝ) * (1 - ev i)) ≤
          ∑ i : G, Real.exp (-2 * s * (1 - ev i)) := Finset.sum_le_sum fun i _ ↦ by
        refine Real.exp_le_exp.mpr ?_
        have h1m : 0 ≤ 1 - ev i := by
          by_cases hi : i = i₀
          · rw [hi]; dsimp [ev]; rw [hi₀_eq]; norm_num
          · linarith only [hi₀_le i hi, show (0 : ℝ) ≤ L / (Δ : ℝ) ^ 2 by positivity]
        nlinarith only [h2s_le_m, h1m]
      linarith only [h1', h2', h3', hburn]
    have h4rL : 4 + 2 * c ≤ 4 * (r : ℝ) * L := by
      have hmul := mul_le_mul_of_nonneg_right hr_ge (show 0 ≤ 4 * L by positivity)
      rw [show (31 / 40 + c - (d : ℝ) / 2) * (Δ : ℝ) ^ 2 / L * (4 * L) =
          4 * (31 / 40 + c - (d : ℝ) / 2) * (Δ : ℝ) ^ 2 by field_simp [hL.ne']] at hmul
      have hpos_c : 0 ≤ 31 / 40 + c - (d : ℝ) / 2 := by nlinarith only [hc_quad, hd_ge1]
      have hΔsq : (4 : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith only [hΔ_ge2]
      have h16 : 4 + 2 * c ≤ 16 * (31 / 40 + c - (d : ℝ) / 2) := by
        nlinarith only [hc_quad, hd_ge1]
      nlinarith only [hmul, hΔsq, hpos_c, h16]
    have hneg_decay : ∀ i ∈ Ineg, ev i ^ (2 * k) ≤
        Real.exp (-4) * Real.exp (-2 * c) * ev i ^ (2 * m) := fun i hi ↦ by
      have hlt0 : ev i < 0 := lt_of_not_ge (Finset.mem_filter.mp hi).2
      rw [show 2 * k = 2 * r + 2 * m by omega, pow_add]
      refine mul_le_mul_of_nonneg_right ?_ (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)
      rw [show ev i ^ (2 * r) = (-ev i) ^ (2 * r) by rw [pow_mul, pow_mul, neg_sq]]
      have h1' : (-ev i) ^ (2 * r) ≤ Real.exp (-4 * (r : ℝ) * L) := by
        calc (-ev i) ^ (2 * r)
            ≤ (Real.exp (-2 * L)) ^ (2 * r) :=
              pow_le_pow_left₀ (by linarith only [hlt0])
                (by linarith only [hev_lb i, Real.add_one_le_exp (-2 * L)]) (2 * r)
          _ = Real.exp (-4 * (r : ℝ) * L) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      exact h1'.trans ((Real.exp_le_exp.mpr (by linarith only [h4rL])).trans_eq
        (Real.exp_add (-4) (-2 * c)))
    calc ∑ i ∈ Ineg, ev i ^ (2 * k)
        ≤ Real.exp (-4) * Real.exp (-2 * c) * ∑ i ∈ Ineg, ev i ^ (2 * m) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hneg_decay
      _ ≤ Real.exp (-4) * Real.exp (-2 * c) * (8 * (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ) / 2) * A) := by
            gcongr
      _ = _ := by ring
  have htotal : (Fintype.card G : ℝ) * TauCeti.groupConvPow ν (2 * k) 1 - 1 ≤
      4 * (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2) * A * Real.exp (-2 * c) := by
    rw [hl2_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i₀) (fun i ↦ 0 ≤ ev i)]
    have hmul := mul_le_mul_of_nonneg_right (dsc_upper_algebra hd)
      (mul_nonneg hmg.1.le (Real.exp_pos (-2 * c)).le)
    linarith only [hpos_bound, hneg_bound, hmul]
  have htv := tvDistVec_le_half_sqrt_l2Sq (TauCeti.groupConvPow ν k)
  rw [l2Sq_sub_one_eq_card_mul_two_mul hν hsym k] at htv
  refine htv.trans
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htotal) (by norm_num)).trans_eq ?_)
  have hsq_eq : 4 * (2 : ℝ) ^ (((d * (d + 3) : ℕ) : ℝ) / 2) * A * Real.exp (-2 * c) =
      (2 * dscUpperConst A d * Real.exp (-c)) ^ 2 := by
    rw [dscUpperConst_def, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num), Real.sq_sqrt hmg.1.le, ← Real.exp_nat_mul,
      show (((d * (d + 3) : ℕ) : ℝ) / 4) * ((2 : ℕ) : ℝ) = ((d * (d + 3) : ℕ) : ℝ) / 2 by
        push_cast; ring,
      show ((2 : ℕ) : ℝ) * -c = -2 * c by push_cast; ring]
    norm_num; ring
  rw [hsq_eq, Real.sqrt_sq (by positivity)]; ring

end ModerateGrowthUpper

/-! ### 3. Diaconis–Saloff-Coste spectral-gap upper bound and total-variation lower bound -/

section ModerateGrowthLower

/-- Explicit rate constant $\frac{25}{4} \cdot 5^d \cdot A$ in the moderate-growth spectral-gap
upper bound and total-variation lower bound. -/
noncomputable def dscLowerRateConst (A : ℝ) (d : ℕ) : ℝ := (25 / 4 : ℝ) * (5 : ℝ) ^ d * A

lemma dscLowerRateConst_def (A : ℝ) (d : ℕ) :
    dscLowerRateConst A d = (25 / 4 : ℝ) * (5 : ℝ) ^ d * A := rfl

lemma dscLowerRateConst_pos {A : ℝ} (hA : 0 < A) (d : ℕ) : 0 < dscLowerRateConst A d := by
  rw [dscLowerRateConst_def]; positivity

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
private lemma cayleyLen_mul_sub_le_one [Finite G] [DecidableEq G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {s : G} (hs : s ∈ S) (x : G) :
    |(cayleyLen S (s * x) : ℝ) - (cayleyLen S x : ℝ)| ≤ 1 := by
  have hs1 : cayleyLen S s ≤ 1 := cayleyLen_le_of_mem_cayleyPow (by simpa using hs)
  have hsi1 : cayleyLen S s⁻¹ ≤ 1 := cayleyLen_le_of_mem_cayleyPow (by simpa using hsym s hs)
  have h1 : cayleyLen S (s * x) ≤ cayleyLen S x + 1 := by have := cayleyLen_mul_le hgen s x; omega
  have h2 : cayleyLen S x ≤ cayleyLen S (s * x) + 1 := by
    have := cayleyLen_mul_le hgen s⁻¹ (s * x); rw [inv_mul_cancel_left] at this; omega
  rw [abs_le]
  constructor <;> linarith [show (cayleyLen S (s * x) : ℝ) ≤ (cayleyLen S x : ℝ) + 1 by
    exact_mod_cast h1, show (cayleyLen S x : ℝ) ≤ (cayleyLen S (s * x) : ℝ) + 1 by
    exact_mod_cast h2]

private lemma exists_max_cayleyLen [DecidableEq G] {S : Finset G} (h1 : (1 : G) ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (hΔ : 1 ≤ cayleyDiameter S) :
    ∃ x₀ : G, cayleyLen S x₀ = cayleyDiameter S := by
  set Δ := cayleyDiameter S
  have hne : cayleyPow S (Δ - 1) ≠ Finset.univ := fun heq ↦ by
    have : Δ ≤ Δ - 1 := Nat.sInf_le (s := {k | cayleyPow S k = Finset.univ}) heq; omega
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : G, x₀ ∉ cayleyPow S (Δ - 1) := by
    by_contra h; push Not at h; exact hne (Finset.eq_univ_iff_forall.mpr h)
  refine ⟨x₀, le_antisymm (cayleyLen_le_cayleyDiameter h1 hgen x₀) ?_⟩
  by_contra hlt; push Not at hlt
  exact hx₀ ((cayleyLen_le_iff_mem_cayleyPow h1 hgen (Δ - 1) x₀).mp (by omega))

private lemma exists_testFunc_dirichlet_le [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (hsym : ∀ s : G, ν s⁻¹ = ν s) (h1 : (1 : G) ∈ walkSupport ν)
    (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {A : ℝ} {d : ℕ} (hmg : HasModerateGrowth (walkSupport ν) A d)
    (hΔ20 : 20 ≤ cayleyDiameter (walkSupport ν)) :
    ∃ f : G → ℝ, (∑ x : G, f x = 0) ∧
      (0 < (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2) ∧
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2 ≤
        (dscLowerRateConst A d / (cayleyDiameter (walkSupport ν) : ℝ) ^ 2) *
          ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2) := by
  set S := walkSupport ν; set Δ := cayleyDiameter S
  have hS_sym : ∀ s ∈ S, s⁻¹ ∈ S := fun s hs ↦
    (mem_walkSupport_iff ν s⁻¹).mpr (by rw [hsym s]; exact (mem_walkSupport_iff ν s).mp hs)
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  obtain ⟨x₀, hx₀⟩ := exists_max_cayleyLen h1 hgen (by omega)
  set R : ℕ := (Δ - 1) / 2; set r : ℕ := R / 2
  let φ : G → ℝ := fun x ↦ max 0 ((R : ℝ) - (cayleyLen S x : ℝ))
  let f : G → ℝ := fun x ↦ φ x - φ (x * x₀⁻¹)
  have hf_sum : ∑ x : G, f x = 0 := by
    simp only [f, Finset.sum_sub_distrib]
    rw [show ∑ x : G, φ (x * x₀⁻¹) = ∑ x : G, φ x from Equiv.sum_comp (Equiv.mulRight x₀⁻¹) φ,
      sub_self]
  have hdisj : Disjoint (cayleyPow S R) ((cayleyPow S R).image (· * x₀)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz2 with ⟨y, hy, rfl⟩
    have hm := mul_mem_cayleyPow_add ((inv_mem_cayleyPow_iff hS_sym R y).mpr hy) hz1
    rw [inv_mul_cancel_left, ← two_mul] at hm
    have := cayleyLen_le_of_mem_cayleyPow hm; omega
  have hVR_half : 2 * (cayleyGrowth S R : ℝ) ≤ (Fintype.card G : ℝ) := by
    have hle := Finset.card_le_univ (cayleyPow S R ∪ (cayleyPow S R).image (· * x₀))
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (mul_left_injective x₀), ← cayleyGrowth_def] at hle
    exact_mod_cast (show 2 * cayleyGrowth S R ≤ Fintype.card G by omega)
  have hφ_zero : ∀ x : G, x ∉ cayleyPow S R → φ x = 0 := fun x hx ↦ by
    have hgt : R < cayleyLen S x := by
      by_contra hle; exact hx ((cayleyLen_le_iff_mem_cayleyPow h1 hgen R x).mp (by omega))
    exact max_eq_left (by linarith [show (R : ℝ) < cayleyLen S x from Nat.cast_lt.mpr hgt])
  have hφ_diff_zero : ∀ s ∈ S, ∀ x : G, x ∉ cayleyPow S R → φ (s * x) - φ x = 0 :=
    fun s hs x hx ↦ by
    have hx_gt : R + 1 ≤ cayleyLen S x := by
      by_contra hle; exact hx ((cayleyLen_le_iff_mem_cayleyPow h1 hgen R x).mp (by omega))
    have hsx_ge : R ≤ cayleyLen S (s * x) := by
      have h1' : cayleyLen S s⁻¹ ≤ 1 := cayleyLen_le_of_mem_cayleyPow (by simpa using hS_sym s hs)
      have h2' := cayleyLen_mul_le hgen s⁻¹ (s * x); rw [inv_mul_cancel_left] at h2'; omega
    have hφsx : φ (s * x) = 0 :=
      max_eq_left (by linarith [show (R : ℝ) ≤ cayleyLen S (s * x) from Nat.cast_le.mpr hsx_ge])
    rw [hφsx, hφ_zero x hx, sub_self]
  have hφ_lip : ∀ s ∈ S, ∀ x : G, (φ (s * x) - φ x) ^ 2 ≤ 1 := fun s hs x ↦ by
    have h2' := abs_max_sub_max_le_abs ((R : ℝ) - (cayleyLen S (s * x) : ℝ))
      ((R : ℝ) - (cayleyLen S x : ℝ)) 0
    rw [show (R : ℝ) - (cayleyLen S (s * x) : ℝ) - ((R : ℝ) - (cayleyLen S x : ℝ)) =
      -((cayleyLen S (s * x) : ℝ) - (cayleyLen S x : ℝ)) by ring, abs_neg] at h2'
    have habs : |φ (s * x) - φ x| ≤ 1 := by
      simpa [φ, max_comm] using h2'.trans (cayleyLen_mul_sub_le_one hS_sym hgen hs x)
    exact (sq_abs _).symm.trans_le (pow_le_one₀ (abs_nonneg _) habs)
  have hE_le : (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
      ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2 ≤ 1 / 2 := by
    have hpt : ∀ x s : G, ν s * (f (s * x) - f x) ^ 2 ≤
        ν s * ((if x ∈ cayleyPow S R then (1 : ℝ) else 0) +
          (if x ∈ (cayleyPow S R).image (· * x₀) then (1 : ℝ) else 0)) := fun x s ↦ by
      by_cases hs : s ∈ S
      · refine mul_le_mul_of_nonneg_left ?_ (hν.nonneg s)
        rw [show f (s * x) - f x = (φ (s * x) - φ x) - (φ (s * (x * x₀⁻¹)) - φ (x * x₀⁻¹)) by
          dsimp [f]; rw [mul_assoc]; ring]
        by_cases hx1 : x ∈ cayleyPow S R
        · have hx2 := Finset.disjoint_left.mp hdisj hx1
          have hsh : x * x₀⁻¹ ∉ cayleyPow S R := fun hm ↦
            hx2 (Finset.mem_image.mpr ⟨x * x₀⁻¹, hm, by simp⟩)
          rw [hφ_diff_zero s hs _ hsh, sub_zero, ite_eq_left hx1, ite_eq_right hx2, add_zero]
          exact hφ_lip s hs x
        · by_cases hx2 : x ∈ (cayleyPow S R).image (· * x₀)
          · rw [hφ_diff_zero s hs x hx1, zero_sub, neg_sq, ite_eq_right hx1, ite_eq_left hx2,
              zero_add]; exact hφ_lip s hs (x * x₀⁻¹)
          · have hsh : x * x₀⁻¹ ∉ cayleyPow S R := fun hm ↦
              hx2 (Finset.mem_image.mpr ⟨x * x₀⁻¹, hm, by simp⟩)
            rw [hφ_diff_zero s hs x hx1, hφ_diff_zero s hs _ hsh, ite_eq_right hx1,
              ite_eq_right hx2]; norm_num
      · have hν0 : ν s = 0 := le_antisymm (le_of_not_gt fun hpos ↦
          hs ((mem_walkSupport_iff ν s).mpr hpos)) (hν.nonneg s)
        simp [hν0]
    have hsum_le : ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2 ≤ 2 * (cayleyGrowth S R : ℝ) :=
      (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun s _ ↦ hpt x s).trans_eq <| by
        simp_rw [← Finset.sum_mul, hν.sum_eq_one, one_mul, Finset.sum_add_distrib,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_image_of_injective _ (mul_left_injective x₀), ← cayleyGrowth_def]; ring
    calc (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2
        ≤ (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ) := by
            gcongr; exact hsum_le.trans hVR_half
      _ = 1 / 2 := by field_simp [hcard.ne']
  have hVar_ge : (Δ : ℝ) ^ 2 / (2 * dscLowerRateConst A d) ≤
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2 := by
    have hsum_f2 : ∑ x : G, (f x) ^ 2 = 2 * ∑ x : G, (φ x) ^ 2 := by
      have hf_sq : ∀ x : G, (f x) ^ 2 = (φ x) ^ 2 + (φ (x * x₀⁻¹)) ^ 2 := fun x ↦ by
        by_cases hx1 : x ∈ cayleyPow S R
        · have hsh : x * x₀⁻¹ ∉ cayleyPow S R := fun hm ↦
            Finset.disjoint_left.mp hdisj hx1 (Finset.mem_image.mpr ⟨x * x₀⁻¹, hm, by simp⟩)
          rw [show f x = φ x - φ (x * x₀⁻¹) from rfl, hφ_zero _ hsh]; ring
        · rw [show f x = φ x - φ (x * x₀⁻¹) from rfl, hφ_zero x hx1]; ring
      simp_rw [hf_sq, Finset.sum_add_distrib]
      rw [show ∑ x : G, (φ (x * x₀⁻¹)) ^ 2 = ∑ x : G, (φ x) ^ 2 from
        Equiv.sum_comp (Equiv.mulRight x₀⁻¹) (fun y ↦ (φ y) ^ 2)]; ring
    have hφ_lower : (cayleyGrowth S r : ℝ) * ((R : ℝ) / 2) ^ 2 ≤ ∑ x : G, (φ x) ^ 2 :=
      (by rw [Finset.sum_const, nsmul_eq_mul, cayleyGrowth_def] :
          (cayleyGrowth S r : ℝ) * ((R : ℝ) / 2) ^ 2 =
            ∑ _ ∈ cayleyPow S r, ((R : ℝ) / 2) ^ 2).trans_le
        ((Finset.sum_le_sum fun x hx ↦ by
            have hRr : (R : ℝ) ≤ 2 * ((R - r : ℕ) : ℝ) := by
              exact_mod_cast (show R ≤ 2 * (R - r) by omega)
            rw [Nat.cast_sub (Nat.div_le_self R 2)] at hRr
            have hle : (cayleyLen S x : ℝ) ≤ r := Nat.cast_le.mpr (cayleyLen_le_of_mem_cayleyPow hx)
            exact pow_le_pow_left₀ (by positivity)
              (le_trans (by linarith) (le_max_right 0 _)) 2).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _))
    have hmg_r := hmg.2 r (by omega) (by omega)
    rw [cayleyGrowth_cayleyDiameter h1 hgen] at hmg_r
    have hA := hmg.1
    have hVr_div : 1 / (A * (5 : ℝ) ^ d) ≤ (cayleyGrowth S r : ℝ) / (Fintype.card G : ℝ) := by
      have hrat : (1 / 5 : ℝ) ^ d ≤ ((r : ℝ) / (Δ : ℝ)) ^ d :=
        pow_le_pow_left₀ (by norm_num) (by
          rw [div_le_div_iff₀ (by norm_num) hΔ_pos, one_mul]
          linarith [show (Δ : ℝ) ≤ 5 * (r : ℝ) by exact_mod_cast (show Δ ≤ 5 * r by omega)]) d
      exact (le_of_eq (by rw [one_div_pow]; ring)).trans
        ((mul_le_mul_of_nonneg_left hrat (by positivity)).trans hmg_r)
    have hR2 : (4 / 25 : ℝ) * (Δ : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
      nlinarith [show 2 * (Δ : ℝ) ≤ 5 * (R : ℝ) by exact_mod_cast (show 2 * Δ ≤ 5 * R by omega)]
    rw [hsum_f2]
    calc (Δ : ℝ) ^ 2 / (2 * dscLowerRateConst A d)
        = ((4 / 25 : ℝ) * (Δ : ℝ) ^ 2 / 2) * (1 / (A * (5 : ℝ) ^ d)) := by
            rw [dscLowerRateConst_def]
            field_simp [hA.ne', (pow_pos (by norm_num : (0 : ℝ) < 5) d).ne']
      _ ≤ ((R : ℝ) ^ 2 / 2) * ((cayleyGrowth S r : ℝ) / (Fintype.card G : ℝ)) :=
          mul_le_mul (by linarith only [hR2]) hVr_div (by positivity) (by positivity)
      _ = (Fintype.card G : ℝ)⁻¹ * (2 * ((cayleyGrowth S r : ℝ) * ((R : ℝ) / 2) ^ 2)) := by ring
      _ ≤ (Fintype.card G : ℝ)⁻¹ * (2 * ∑ x : G, (φ x) ^ 2) := by gcongr
  have hC_pos := dscLowerRateConst_pos hmg.1 d
  refine ⟨f, hf_sum, lt_of_lt_of_le (div_pos (sq_pos_of_pos hΔ_pos) (by positivity)) hVar_ge,
    hE_le.trans <| (le_of_eq (by field_simp [hC_pos.ne', hΔ_pos.ne'])).trans
      (mul_le_mul_of_nonneg_left hVar_ge (by positivity))⟩

/-- **Diaconis–Saloff-Coste spectral-gap upper bound**: under $(A, d)$-moderate growth with
$\Delta \ge 20$, $\gamma(P_\nu, \pi) \le \frac{25}{4} \cdot 5^d \cdot A / \Delta^2$. -/
theorem spectralGap_groupWalkKernel_le_of_hasModerateGrowth [DecidableEq G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    {ν : G → ℝ} (hν : IsProbDist ν) (hsym : ∀ s : G, ν s⁻¹ = ν s)
    (h1 : (1 : G) ∈ walkSupport ν) (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {A : ℝ} {d : ℕ} (hmg : HasModerateGrowth (walkSupport ν) A d)
    (hΔ20 : 20 ≤ cayleyDiameter (walkSupport ν)) :
    (groupWalkKernel ν hν).spectralGap (uniformOn (Set.univ : Set G)) ≤
      dscLowerRateConst A d / (cayleyDiameter (walkSupport ν) : ℝ) ^ 2 := by
  obtain ⟨f, hf_sum, hf_var_pos, hf_E⟩ := exists_testFunc_dirichlet_le hν hsym h1 hgen hmg hΔ20
  have hpoinc := (invariant_uniformOn_groupWalkKernel ν hν).isPoincareConstant_spectralGap f
  rw [stationaryVar_uniformOn_eq_half_sum, half_sum_sq_sub_eq_unifL2Sq hf_sum,
    dirichletEnergy_groupWalkKernel_eq hν f] at hpoinc
  exact le_of_mul_le_mul_right (hpoinc.trans hf_E) hf_var_pos

private lemma exists_zero_mean_eigenvector_ge {ν : G → ℝ} (hν : IsProbDist ν)
    (hsym : ∀ s : G, ν s⁻¹ = ν s) {α : ℝ} {f : G → ℝ} (hf_sum : ∑ x : G, f x = 0)
    (hf_pos : 0 < (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2)
    (hE : (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2 ≤
      α * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2)) :
    ∃ (e : G → ℝ) (lam : ℝ), (∑ x : G, e x = 0) ∧ e ≠ 0 ∧
      groupWalkMatrix ν *ᵥ e = lam • e ∧ 1 - α ≤ lam := by
  classical
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hHerm : (groupWalkMatrix ν).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_groupWalkMatrix_iff ν).mpr hsym
  let b := hHerm.eigenvectorBasis; let ev := hHerm.eigenvalues
  have hone : groupWalkMatrix ν *ᵥ (fun _ : G ↦ (1 : ℝ)) = fun _ : G ↦ (1 : ℝ) := by
    ext s; rw [Matrix.mulVec, dotProduct]; simp only [mul_one]; exact sum_groupWalkMatrix_row hν s
  let g : G → G → ℝ := fun i x ↦ (b i).ofLp x - (Fintype.card G : ℝ)⁻¹ * ∑ y : G, (b i).ofLp y
  have hg_sum : ∀ i : G, ∑ x : G, g i x = 0 := fun i ↦ by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard.ne']; ring
  have hg_eig : ∀ i : G, groupWalkMatrix ν *ᵥ g i = (ev i) • g i := fun i ↦ by
    have hmean : ev i * (∑ y : G, (b i).ofLp y) = ∑ y : G, (b i).ofLp y := by
      have hsum := sum_mulVec_groupWalkMatrix hν (b i).ofLp
      rw [hHerm.mulVec_eigenvectorBasis i] at hsum
      simpa [ev, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using hsum
    ext x
    have hsub : g i = (b i).ofLp -
        ((Fintype.card G : ℝ)⁻¹ * ∑ y : G, (b i).ofLp y) • (fun _ : G ↦ (1 : ℝ)) := by
      ext z; simp [g]
    rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_smul, hHerm.mulVec_eigenvectorBasis i, hone]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    linarith [show ev i * ((Fintype.card G : ℝ)⁻¹ * ∑ y : G, (b i).ofLp y) =
      (Fintype.card G : ℝ)⁻¹ * ∑ y : G, (b i).ofLp y by rw [mul_left_comm, hmean]]
  by_contra hnone; push Not at hnone
  have hlt : ∀ i : G, g i ≠ 0 → ev i < 1 - α :=
    fun i hne ↦ hnone (g i) (ev i) (hg_sum i) hne (hg_eig i)
  let vf : EuclideanSpace ℝ G := WithLp.toLp 2 f
  have hinner_eq : ∀ i : G, ⟪b i, vf⟫ = ∑ x : G, f x * (b i).ofLp x := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hcoeff_zero : ∀ i : G, g i = 0 → ⟪b i, vf⟫ = 0 := fun i hg0 ↦ by
    have hconst : ∀ x : G, (b i).ofLp x = (Fintype.card G : ℝ)⁻¹ * ∑ y : G, (b i).ofLp y :=
      fun x ↦ sub_eq_zero.mp (congrFun hg0 x)
    rw [hinner_eq i, Finset.sum_congr rfl fun x _ ↦ by rw [hconst x], ← Finset.sum_mul, hf_sum,
      zero_mul]
  have hnorm_sq : ∑ x : G, (f x) ^ 2 = ∑ i : G, ⟪b i, vf⟫ ^ 2 := by
    rw [b.sum_sq_inner_right vf, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hPf_inner : ∑ x : G, f x * (∑ s : G, ν s * f (s * x)) = ∑ i : G, ev i * ⟪b i, vf⟫ ^ 2 := by
    have hf_eq : f = ∑ i : G, ⟪b i, vf⟫ • (b i).ofLp := by
      ext x
      simpa [vf, Finset.sum_apply] using congrArg (fun w : EuclideanSpace ℝ G ↦ w.ofLp x)
        (b.sum_repr' vf).symm
    have hPf_eq : groupWalkMatrix ν *ᵥ f = ∑ i : G, (⟪b i, vf⟫ * ev i) • (b i).ofLp := by
      rw [hf_eq, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.mulVec_smul, hHerm.mulVec_eigenvectorBasis i, smul_smul]
    simp_rw [congrFun (walkStepOp_eq_mulVec ν f), hPf_eq, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ x : G, f x * (⟪b i, vf⟫ * ev i * (b i).ofLp x)
        = (⟪b i, vf⟫ * ev i) * ∑ x : G, f x * (b i).ofLp x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ev i * ⟪b i, vf⟫ ^ 2 := by rw [← hinner_eq i]; ring
  have hsum_pos : 0 < ∑ i : G, ⟪b i, vf⟫ ^ 2 := by
    rw [← hnorm_sq]; exact (mul_pos_iff_of_pos_left (inv_pos.mpr hcard)).mp hf_pos
  obtain ⟨i₀, hi₀⟩ : ∃ i : G, ⟪b i, vf⟫ ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hsum_pos
  have hstrict : ∑ i : G, ev i * ⟪b i, vf⟫ ^ 2 < (1 - α) * ∑ i : G, ⟪b i, vf⟫ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_)
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hlt i₀ fun h0 ↦ hi₀ (hcoeff_zero i₀ h0))
        (sq_pos_of_ne_zero hi₀)⟩
    by_cases hg0 : g i = 0
    · rw [hcoeff_zero i hg0]; simp
    · exact mul_le_mul_of_nonneg_right (hlt i hg0).le (sq_nonneg _)
  rw [unifDirichlet_eq_inner_sub hν f] at hE
  have hE' := mul_le_mul_of_nonneg_left hE hcard.le
  rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul,
    show (Fintype.card G : ℝ) * (α * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2)) =
      α * ∑ x : G, (f x) ^ 2 by field_simp [hcard.ne']] at hE'
  have hl : ∑ x : G, f x * (f x - ∑ s : G, ν s * f (s * x)) =
      ∑ x : G, (f x) ^ 2 - ∑ x : G, f x * ∑ s : G, ν s * f (s * x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← sq]
  rw [hl, hnorm_sq, hPf_inner] at hE'; linarith only [hE', hstrict]

private lemma half_abs_eig_pow_le_tvDistVec [DecidableEq G] {ν : G → ℝ}
    {e : G → ℝ} {lam : ℝ} (he_sum : ∑ x : G, e x = 0) (he_ne : e ≠ 0)
    (heig : groupWalkMatrix ν *ᵥ e = lam • e) (k : ℕ) :
    (1 / 2 : ℝ) * |lam| ^ k ≤ tvDistVec (TauCeti.groupConvPow ν k) (TauCeti.uniformProb G) := by
  obtain ⟨y₀, -, hy₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset G) (fun y ↦ |e y|)
    Finset.univ_nonempty
  have hy₀_pos : 0 < |e y₀| := by
    obtain ⟨z, hz⟩ := Function.ne_iff.mp he_ne
    exact lt_of_lt_of_le (abs_pos.mpr hz) (hy₀_max z (Finset.mem_univ z))
  have heval : (lam ^ k) * e y₀ =
      ∑ s : G, (TauCeti.groupConvPow ν k s - TauCeti.uniformProb G s) * e (s * y₀) := by
    have h1 := congrFun (mulVec_eig_pow heig k) y₀
    rw [Pi.smul_apply, smul_eq_mul, groupWalkMatrix_pow_eq] at h1
    have hzero : ∑ s : G, TauCeti.uniformProb G s * e (s * y₀) = 0 := by
      simp_rw [TauCeti.uniformProb_apply, ← Finset.mul_sum,
        show ∑ s : G, e (s * y₀) = ∑ x : G, e x from Equiv.sum_comp (Equiv.mulRight y₀) e,
        he_sum, mul_zero]
    rw [← h1, ← congrFun (walkStepOp_eq_mulVec (TauCeti.groupConvPow ν k) e) y₀]
    simp_rw [sub_mul, Finset.sum_sub_distrib, hzero, sub_zero]
  have habs : |lam| ^ k * |e y₀| ≤
      2 * tvDistVec (TauCeti.groupConvPow ν k) (TauCeti.uniformProb G) * |e y₀| := by
    rw [← abs_pow, ← abs_mul, heval, tvDistVec_apply]
    calc |∑ s : G, (TauCeti.groupConvPow ν k s - TauCeti.uniformProb G s) * e (s * y₀)|
        ≤ ∑ s : G, |(TauCeti.groupConvPow ν k s - TauCeti.uniformProb G s) * e (s * y₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : G, |TauCeti.groupConvPow ν k s - TauCeti.uniformProb G s| * |e y₀| :=
          Finset.sum_le_sum fun s _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy₀_max (s * y₀) (Finset.mem_univ _))
              (abs_nonneg _)
      _ = 2 * ((1 / 2 : ℝ) *
            ∑ s : G, |TauCeti.groupConvPow ν k s - TauCeti.uniformProb G s|) * |e y₀| := by
          rw [← Finset.sum_mul]; ring
  nlinarith only [le_of_mul_le_mul_right habs hy₀_pos]

/-- **Diaconis–Saloff-Coste moderate-growth total-variation lower bound**: under $(A, d)$-moderate
growth with $\Delta \ge 20$ and $2 \cdot \mathrm{dscLowerRateConst}(A, d) \le \Delta^2$,
$\|\nu^{\star k} - \pi\|_{\mathrm{TV}} \ge
  \frac{1}{2} \exp(-2\,\mathrm{dscLowerRateConst}(A, d)\,k / \Delta^2)$
for every $k \in \mathbb{N}$. -/
theorem tvDistVec_groupConvPow_ge_of_hasModerateGrowth [DecidableEq G]
    {ν : G → ℝ} (hν : IsProbDist ν) (hsym : ∀ s : G, ν s⁻¹ = ν s)
    (h1 : (1 : G) ∈ walkSupport ν) (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {A : ℝ} {d : ℕ} (hmg : HasModerateGrowth (walkSupport ν) A d)
    (hΔ20 : 20 ≤ cayleyDiameter (walkSupport ν))
    (hΔ_rate : 2 * dscLowerRateConst A d ≤ (cayleyDiameter (walkSupport ν) : ℝ) ^ 2)
    (k : ℕ) :
    (1 / 2 : ℝ) * Real.exp (-2 * dscLowerRateConst A d * (k : ℝ) /
        (cayleyDiameter (walkSupport ν) : ℝ) ^ 2) ≤
      tvDistVec (TauCeti.groupConvPow ν k) (TauCeti.uniformProb G) := by
  set Δ := cayleyDiameter (walkSupport ν); set α : ℝ := dscLowerRateConst A d / (Δ : ℝ) ^ 2
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  have hC_pos := dscLowerRateConst_pos hmg.1 d
  have hα_half : α ≤ 1 / 2 := by
    dsimp [α]; rw [div_le_div_iff₀ (sq_pos_of_pos hΔ_pos) (by norm_num)]; linarith only [hΔ_rate]
  obtain ⟨f, hf_sum, hf_pos, hf_E⟩ := exists_testFunc_dirichlet_le hν hsym h1 hgen hmg hΔ20
  obtain ⟨e, lam, he_sum, he_ne, heig, hlam_ge⟩ :=
    exists_zero_mean_eigenvector_ge hν hsym hf_sum hf_pos hf_E
  have hexp_le : Real.exp (-2 * α) ≤ 1 - α := by
    rw [show -2 * α = -(2 * α) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hα_nn : 0 ≤ α := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * α))
      (by linarith only [hα_half] : 0 ≤ 1 - α), hα_nn, hα_half]
  have hpow : Real.exp (-2 * dscLowerRateConst A d * (k : ℝ) / (Δ : ℝ) ^ 2) ≤ |lam| ^ k :=
    (by rw [← Real.exp_nat_mul]; congr 1; dsimp [α]; ring :
      Real.exp (-2 * dscLowerRateConst A d * (k : ℝ) / (Δ : ℝ) ^ 2) =
        (Real.exp (-2 * α)) ^ k).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le (hexp_le.trans (hlam_ge.trans (le_abs_self lam))) k)
  exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans
    (half_abs_eig_pow_le_tvDistVec he_sum he_ne heig k)

/-- **Diaconis–Saloff-Coste moderate-growth lower bound at the $2^{4d+2} A^2$ scale**: for
$d \ge 1$, $\Delta \ge 20$, $\frac{25}{2} 5^d A \le \Delta^2$, and
$k \le c\,\Delta^2 / (2^{4d+2} A^2)$,
$$\|\nu^{\star k} - \pi\|_{\mathrm{TV}} \ge \frac{1}{2}\,e^{-c}.$$ -/
theorem tvDistVec_groupConvPow_ge_exp_neg_of_hasModerateGrowth [DecidableEq G]
    {ν : G → ℝ} (hν : IsProbDist ν) (hsym : ∀ s : G, ν s⁻¹ = ν s)
    (h1 : (1 : G) ∈ walkSupport ν) (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {A : ℝ} {d : ℕ} (hd : 0 < d) (hmg : HasModerateGrowth (walkSupport ν) A d)
    (hΔ20 : 20 ≤ cayleyDiameter (walkSupport ν))
    (hΔ_rate : (25 / 2 : ℝ) * (5 : ℝ) ^ d * A ≤ (cayleyDiameter (walkSupport ν) : ℝ) ^ 2)
    {c : ℝ} {k : ℕ}
    (hk : (k : ℝ) ≤ c * (cayleyDiameter (walkSupport ν) : ℝ) ^ 2 /
      ((2 : ℝ) ^ (4 * d + 2) * A ^ 2)) :
    (1 / 2 : ℝ) * Real.exp (-c) ≤
      tvDistVec (TauCeti.groupConvPow ν k) (TauCeti.uniformProb G) := by
  set Δ := cayleyDiameter (walkSupport ν)
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  have hA1 : 1 ≤ A := hmg.one_le h1 hgen (by omega)
  have hrate : 2 * dscLowerRateConst A d ≤ (Δ : ℝ) ^ 2 := by
    rw [dscLowerRateConst_def]; linarith only [hΔ_rate]
  have hconst_le : 2 * dscLowerRateConst A d ≤ (2 : ℝ) ^ (4 * d + 2) * A ^ 2 := by
    rw [dscLowerRateConst_def]
    have hpow : (25 / 2 : ℝ) * (5 : ℝ) ^ d ≤ (2 : ℝ) ^ (4 * d + 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ, show 4 * (m + 1) + 2 = 4 * m + 6 by omega, pow_add, pow_mul]
      have h5_le : (5 : ℝ) ^ m ≤ ((2 : ℝ) ^ 4) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      have hnn : (0 : ℝ) ≤ (5 : ℝ) ^ m := by positivity
      norm_num at h5_le ⊢; linarith only [h5_le, hnn]
    exact (le_of_eq (by ring)).trans (mul_le_mul hpow (by nlinarith only [hA1])
      (by positivity) (by positivity))
  have hexp : Real.exp (-c) ≤ Real.exp (-2 * dscLowerRateConst A d * (k : ℝ) / (Δ : ℝ) ^ 2) :=
    Real.exp_le_exp.mpr <| by
      have hk' := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ (4 * d + 2) * A ^ 2 by positivity)).mp hk
      have h1' : 2 * dscLowerRateConst A d * (k : ℝ) ≤ c * (Δ : ℝ) ^ 2 :=
        ((mul_le_mul_of_nonneg_right hconst_le (Nat.cast_nonneg k)).trans_eq
          (mul_comm _ _)).trans hk'
      rw [show -2 * dscLowerRateConst A d * (k : ℝ) / (Δ : ℝ) ^ 2 =
          -(2 * dscLowerRateConst A d * (k : ℝ) / (Δ : ℝ) ^ 2) by ring, neg_le_neg_iff,
        div_le_iff₀ (sq_pos_of_pos hΔ_pos)]
      exact h1'
  exact (mul_le_mul_of_nonneg_left hexp (by norm_num)).trans
    (tvDistVec_groupConvPow_ge_of_hasModerateGrowth hν hsym h1 hgen hmg hΔ20 hrate k)

end ModerateGrowthLower

end ProbabilityTheory
