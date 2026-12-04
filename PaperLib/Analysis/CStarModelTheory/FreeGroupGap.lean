module

public import PaperLib.Analysis.CStarModelTheory.FreeGroupPowers

import Mathlib.Basic.Real.Basic
import TauCeti.GroupTheory.FreeGroup.StartsWith

/-!
# Unique Trace and Murray–von Neumann Conjugation Gap for Free Group $C^*$-Algebras

This module builds on `PaperLib.Analysis.CStarModelTheory.FreeGroupPowers` to transfer Powers'
tracial evaluation and the Murray–von Neumann conjugation spectral gap via continuous first-order
sentences (`CStarSentence`) to every unital $C^*$-algebra `B₀` elementarily equivalent to
`ReducedGroupCStarAlgebra (FreeGroup S)` (`2 ≤ ENat.card S`), establishing existence and
uniqueness of the tracial state `τ`, infinite-dimensionality of its GNS Hilbert space `τ.GNS`,
and a finite obstruction set `F : Finset B₀` with threshold `ε > 0` refuting approximately
central contractions in `(B₀, τ)`.

## Main declarations

- `existsUnique_tracialState_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup`:
  existence and uniqueness of `τ : B₀ →ₚ[ℂ] ℂ` and infinite-dimensionality of `τ.GNS` when `B₀`
  is elementarily equivalent to `ReducedGroupCStarAlgebra (FreeGroup S)` (`2 ≤ ENat.card S`).
- `not_approxCentral_contraction_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup`:
  failure of approximately central contractions in `(B₀, τ)` (in `namespace CStarAlgebra`).
-/

@[expose] public section

open Filter Function Topology
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace

namespace CStarAlgebra

open FreeGroupLogic

universe u v

/-! ### 1. Continuous-logic Powers transfer, unique trace, and infinite-dimensional GNS -/

section ContinuousLogicUniqueTrace

private def unitRad {B : Type*} [Norm B] (x : B) : ℝ := max ‖x‖ 1

private lemma norm_inv_rad_smul_le_one {B : Type*} [CStarAlgebra B] (x : B) {r : ℝ}
    (hr : 1 ≤ r) (hxr : ‖x‖ ≤ r) : ‖((r : ℂ)⁻¹) • x‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact inv_mul_le_one_of_le₀ hxr (by linarith)

private noncomputable def extendUnitState {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τ₀ : B → ℂ)
    (hscale : ∀ (c : ℂ), ‖c‖ ≤ 1 → ∀ x : B, ‖x‖ ≤ 1 → τ₀ (c • x) = c * τ₀ x)
    (hadd : ∀ x y : B, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      τ₀ (((1 / 2 : ℂ)) • (x + y)) = (1 / 2 : ℂ) * (τ₀ x + τ₀ y))
    (hpos : ∀ x : B, ‖x‖ ≤ 1 → 0 ≤ τ₀ (star x * x)) :
    { τ : B →ₚ[ℂ] ℂ // ∀ x : B, ∀ r : ℝ, 1 ≤ r → ‖x‖ ≤ r →
        (r : ℂ) * τ₀ (((r : ℂ)⁻¹) • x) = τ x } := by
  let extF (x : B) : ℂ := (unitRad x : ℂ) * τ₀ (((unitRad x : ℂ)⁻¹) • x)
  have hresc : ∀ x : B, ∀ r : ℝ, 1 ≤ r → ‖x‖ ≤ r → (r : ℂ) * τ₀ (((r : ℂ)⁻¹) • x) = extF x := by
    intro x r hr hxr; let M : ℝ := max r (unitRad x)
    have hstep : ∀ s : ℝ, 1 ≤ s → ‖x‖ ≤ s → s ≤ M →
        (s : ℂ) * τ₀ (((s : ℂ)⁻¹) • x) = (M : ℂ) * τ₀ (((M : ℂ)⁻¹) • x) := fun s hs hxs hsM ↦ by
      have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
      have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by linarith : M ≠ 0)
      have hc : ‖((s / M : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
        exact (div_le_one (by linarith)).mpr hsM
      rw [show ((M : ℂ)⁻¹) • x = ((s / M : ℝ) : ℂ) • (((s : ℂ)⁻¹) • x) by
        rw [smul_smul]; congr 1; push_cast; field_simp,
        hscale _ hc _ (norm_inv_rad_smul_le_one x hs hxs)]; push_cast; field_simp
    exact (hstep r hr hxr (le_max_left _ _)).trans
      (hstep (unitRad x) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)).symm
  refine ⟨PositiveLinearMap.mk₀
    { toFun := extF
      map_add' := fun x y ↦ by
        let R : ℝ := 2 * max (unitRad x) (unitRad y)
        have hmx : 1 ≤ max (unitRad x) (unitRad y) :=
          (le_max_right ‖x‖ 1).trans (le_max_left (unitRad x) (unitRad y))
        have hR2 : 1 ≤ R / 2 := by dsimp [R]; linarith
        have hRx : ‖x‖ ≤ R / 2 := (le_max_left ‖x‖ 1).trans
          ((le_max_left (unitRad x) (unitRad y)).trans (by dsimp [R]; linarith))
        have hRy : ‖y‖ ≤ R / 2 := (le_max_left ‖y‖ 1).trans
          ((le_max_right (unitRad x) (unitRad y)).trans (by dsimp [R]; linarith))
        rw [← hresc (x + y) R (by linarith) ((norm_add_le x y).trans (by linarith)),
          ← hresc x (R / 2) hR2 hRx, ← hresc y (R / 2) hR2 hRy]
        have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast (by linarith : R ≠ 0)
        rw [show ((R : ℂ)⁻¹) • (x + y) =
            ((1 / 2 : ℂ)) • ((((R / 2 : ℝ) : ℂ)⁻¹) • x + (((R / 2 : ℝ) : ℂ)⁻¹) • y) by
          rw [smul_add, smul_add, smul_smul, smul_smul,
            show ((1 / 2 : ℂ)) * (((R / 2 : ℝ) : ℂ)⁻¹) = (R : ℂ)⁻¹ by push_cast; field_simp],
          hadd _ _ (norm_inv_rad_smul_le_one x hR2 hRx)
            (norm_inv_rad_smul_le_one y hR2 hRy)]; push_cast; ring
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]; by_cases hc0 : c = 0
        · subst hc0
          have hz : τ₀ 0 = 0 := by simpa using hscale 0 (by simp) 0 (by simp)
          simp [show extF 0 = 0 by simpa [hz] using (hresc 0 1 le_rfl (by simp)).symm]
        · let R : ℝ := max (‖c‖ * unitRad x) (unitRad x)
          have hu1 : 1 ≤ unitRad x := le_max_right ‖x‖ 1
          have hR1 : 1 ≤ R := hu1.trans (le_max_right _ _)
          have hRcx : ‖c • x‖ ≤ R := (norm_smul c x).le.trans
            ((mul_le_mul_of_nonneg_left (le_max_left ‖x‖ 1) (norm_nonneg c)).trans
              (le_max_left _ _))
          have hr0 : (unitRad x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : unitRad x ≠ 0)
          have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast (by linarith : R ≠ 0)
          have hsc : ‖c * ((unitRad x : ℂ) / (R : ℂ))‖ ≤ 1 := by
            rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
              mul_div_assoc', div_le_one (by linarith)]; exact le_max_left _ _
          rw [← hresc (c • x) R hR1 hRcx, show ((R : ℂ)⁻¹) • (c • x) =
            (c * ((unitRad x : ℂ) / (R : ℂ))) • (((unitRad x : ℂ)⁻¹) • x) by
              rw [smul_smul, smul_smul]; congr 1; field_simp,
            hscale _ hsc _ (norm_inv_rad_smul_le_one x hu1 (le_max_left ‖x‖ 1))]
          dsimp [extF]; field_simp }
    (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      change 0 ≤ extF (star y * y); let r : ℝ := unitRad y; have hr1 : 1 ≤ r := le_max_right ‖y‖ 1
      have hyy : ‖star y * y‖ ≤ r ^ 2 := by
        rw [CStarRing.norm_star_mul_self, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg y) (le_max_left ‖y‖ 1) 2
      rw [← hresc (star y * y) (r ^ 2) (by nlinarith) hyy,
        show (((r ^ 2 : ℝ) : ℂ)⁻¹) • (star y * y) =
          star (((r : ℂ)⁻¹) • y) * (((r : ℂ)⁻¹) • y) by
            rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_inv,
              Complex.conj_ofReal]; congr 1; push_cast; ring]
      exact mul_nonneg (by exact_mod_cast (sq_nonneg r))
        (hpos _ (norm_inv_rad_smul_le_one y hr1 (le_max_left ‖y‖ 1)))), hresc⟩

private lemma tendsto_const_div_succ (C : ℝ) :
    Tendsto (fun k : ℕ ↦ C / (k + 1 : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)

private lemma transfer_nonpos_of_lipschitz {A : Type u} {B₀ : Type v}
    [CStarAlgebra A] [CStarAlgebra B₀] (hAB : ElementarilyEquivalent A B₀)
    {n r : ℕ} (g : (Fin r → ℝ) → ℝ) (hg : Continuous g) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ v w : Fin r → ℝ, g v - g w ≤ L * ∑ i : Fin r, |v i - w i|)
    (φ : ℕ → Fin r → CStarFormula n)
    (valA : Fin r → (Fin n → A) → ℝ) (valB : Fin r → (Fin n → B₀) → ℝ)
    (hA_err : ∀ (k : ℕ) (ρ : Fin n → A), (∀ j, ‖ρ j‖ ≤ 1) →
      ∀ i, |(φ k i).eval A ρ - valA i ρ| ≤ 510 / (k + 1 : ℝ))
    (hA_le : ∀ ρ : Fin n → A, (∀ j, ‖ρ j‖ ≤ 1) → g (fun i ↦ valA i ρ) ≤ 0)
    (ρ : Fin n → B₀) (hρ : ∀ j, ‖ρ j‖ ≤ 1)
    (hB_lim : ∀ i, Tendsto (fun k ↦ (φ k i).eval B₀ ρ) atTop (𝓝 (valB i ρ))) :
    g (fun i ↦ valB i ρ) ≤ 0 := by
  let ψ (k : ℕ) : CStarFormula n := CStarFormula.connective g hg (φ k)
  have hψA : ∀ k : ℕ, (sSupMany₀ (ψ k)).eval A ≤ (L * (r * 510)) / (k + 1 : ℝ) := fun k ↦ by
    refine sSupMany₀_eval_le (ψ k) fun ρA hρA ↦ ?_
    rw [CStarFormula.eval_connective]
    have h1 := hlip (fun i ↦ (φ k i).eval A ρA) (fun i ↦ valA i ρA)
    have h2 : ∑ i : Fin r, |(φ k i).eval A ρA - valA i ρA| ≤ r * (510 / (k + 1 : ℝ)) := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hA_err k ρA hρA i
    have h3 := mul_le_mul_of_nonneg_left h2 hL; have h4 := hA_le ρA hρA
    have heq : L * (r * (510 / (k + 1 : ℝ))) = (L * (r * 510)) / (k + 1 : ℝ) := by ring
    linarith
  have hψB : ∀ k : ℕ, (ψ k).eval B₀ ρ ≤ (L * (r * 510)) / (k + 1 : ℝ) := fun k ↦
    (le_sSupMany₀_eval (ψ k) ρ hρ).trans
      ((elementarilyEquivalent_iff.mp hAB (sSupMany₀ (ψ k))).symm.trans_le (hψA k))
  have hlim_lhs : Tendsto (fun k ↦ (ψ k).eval B₀ ρ) atTop (𝓝 (g fun i ↦ valB i ρ)) := by
    simp only [ψ, CStarFormula.eval_connective]
    exact (hg.continuousAt.tendsto).comp (tendsto_pi_nhds.mpr hB_lim)
  exact le_of_tendsto_of_tendsto' hlim_lhs (tendsto_const_div_succ _) hψB

private lemma linear_combo_lipschitz {r : ℕ} (w : Fin r → ℝ) (c₀ : ℝ) {L : ℝ}
    (hw : ∀ i, |w i| ≤ L) (v u : Fin r → ℝ) :
    |∑ i : Fin r, w i * v i - c₀| - |∑ i : Fin r, w i * u i - c₀| ≤
      L * ∑ i : Fin r, |v i - u i| := by
  have h := abs_sub_abs_le_abs_sub (∑ i : Fin r, w i * v i - c₀) (∑ i : Fin r, w i * u i - c₀)
  rw [show (∑ i : Fin r, w i * v i - c₀) - (∑ i : Fin r, w i * u i - c₀) =
    ∑ i : Fin r, w i * (v i - u i) by
      rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm] at h
  refine h.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)

private lemma cauchySeq_of_approx_freeGroup {A : Type u} {B₀ : Type v}
    [CStarAlgebra A] [CStarAlgebra B₀] (hAB : ElementarilyEquivalent A B₀)
    (F : ℕ → CStarFormula 1) (valA : A → ℝ)
    (hFA : ∀ (k : ℕ) (X : A), ‖X‖ ≤ 1 → |(F k).eval A ![X] - valA X| ≤ 510 / (k + 1 : ℝ))
    (x : B₀) (hx : ‖x‖ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun k ↦ (F k).eval B₀ ![x]) atTop (𝓝 L) ∧
      ∀ k : ℕ, |(F k).eval B₀ ![x] - L| ≤ 1020 / (k + 1 : ℝ) := by
  have hpair : ∀ k l : ℕ, |(F k).eval B₀ ![x] - (F l).eval B₀ ![x]| ≤
      510 / (k + 1 : ℝ) + 510 / (l + 1 : ℝ) := fun k l ↦ by
    let ψ : CStarFormula 1 := CStarFormula.connective (fun v : Fin 2 → ℝ ↦ |v 0 - v 1|)
      (by fun_prop) ![F k, F l]
    have hψA : (sSupMany₀ ψ).eval A ≤ 510 / (k + 1 : ℝ) + 510 / (l + 1 : ℝ) := by
      refine sSupMany₀_eval_le ψ fun ρ hρ ↦ ?_
      have h0 : ‖ρ 0‖ ≤ 1 := hρ 0
      rw [show ρ = ![ρ 0] by ext i; fin_cases i; rfl]
      change |(F k).eval A ![ρ 0] - (F l).eval A ![ρ 0]| ≤ _
      rw [show (F k).eval A ![ρ 0] - (F l).eval A ![ρ 0] =
        ((F k).eval A ![ρ 0] - valA (ρ 0)) - ((F l).eval A ![ρ 0] - valA (ρ 0)) by ring]
      exact (abs_sub _ _).trans (add_le_add (hFA k (ρ 0) h0) (hFA l (ρ 0) h0))
    have hψB : ψ.eval B₀ ![x] ≤ 510 / (k + 1 : ℝ) + 510 / (l + 1 : ℝ) :=
      (le_sSupMany₀_eval ψ ![x] (fun i ↦ by fin_cases i; exact hx)).trans
        ((elementarilyEquivalent_iff.mp hAB (sSupMany₀ ψ)).symm.trans_le hψA)
    simpa [ψ, CStarFormula.eval_connective] using hψB
  have hcauchy : CauchySeq (fun k ↦ (F k).eval B₀ ![x]) := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ 1020 / (N + 1 : ℝ)) (fun k l N hk hl ↦ ?_)
      (tendsto_const_div_succ 1020)
    rw [Real.dist_eq]
    have hk' := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 510) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1 : (N + 1 : ℝ) ≤ k + 1)
    have hl' := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 510) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hl 1 : (N + 1 : ℝ) ≤ l + 1)
    have hsum : 510 / (N + 1 : ℝ) + 510 / (N + 1 : ℝ) = 1020 / (N + 1 : ℝ) := by ring
    linarith [hpair k l]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, fun k ↦ ?_⟩
  have hle := le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub hL).abs)
    (Filter.Tendsto.add tendsto_const_nhds (tendsto_const_div_succ 510)) (fun l ↦ hpair k l)
  have h510 : 510 / (k + 1 : ℝ) ≤ 1020 / (k + 1 : ℝ) := by gcongr; norm_num
  linarith

private lemma freeGroup_pow_ne {S : Type*} (s : S) {i j : ℕ} (hij : i ≠ j) :
    ((FreeGroup.of s) ^ i)⁻¹ * (FreeGroup.of s) ^ j ≠ 1 := by
  classical
  let φ : FreeGroup S →* Multiplicative ℤ :=
    FreeGroup.lift fun t ↦ if t = s then Multiplicative.ofAdd (1 : ℤ) else 1
  have hpow : ∀ n : ℕ, φ ((FreeGroup.of s) ^ n) = Multiplicative.ofAdd (n : ℤ) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, map_mul, ih, show φ (FreeGroup.of s) = Multiplicative.ofAdd 1 by simp [φ],
        ← ofAdd_add, Nat.cast_add, Nat.cast_one]
  intro h1; have hmap := congrArg φ h1
  rw [map_mul, map_inv, hpow i, hpow j, MonoidHom.map_one, ← ofAdd_neg, ← ofAdd_add] at hmap
  have := Multiplicative.ofAdd.injective hmap; omega

private lemma gns_infinite_of_sep {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hsep : ∀ k : ℕ, 1 ≤ k → ∃ u : Fin k → B, (∀ i, ‖u i‖ ≤ 1) ∧
      ∀ i j : Fin k, i ≠ j → (1 / 2 : ℝ) ≤ ‖τ.toGNS (u i - u j)‖) :
    ¬ FiniteDimensional ℂ τ.GNS := by
  intro hfd; have : ProperSpace τ.GNS := FiniteDimensional.proper ℂ τ.GNS
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : τ.GNS) 1).totallyBounded (1 / 4) (by norm_num)
  classical
  let T : Finset τ.GNS := ht_fin.toFinset; let k : ℕ := T.card + 1
  obtain ⟨u, hu_norm, hu_sep⟩ := hsep k (Nat.le_add_left 1 _)
  have hmem_ball : ∀ i : Fin k, ∃ y ∈ T, dist (τ.toGNS (u i)) y < 1 / 4 := fun i ↦ by
    have hnorm_le : ‖τ.toGNS (u i)‖ ≤ 1 := by
      have hle : star (u i) * u i ≤ (1 : B) := (star_mul_self_le_norm_sq (u i)).trans (by
        have hsub : (0 : B) ≤ ((1 - ‖u i‖ ^ 2 : ℝ) • (1 : B)) :=
          smul_nonneg (by nlinarith [hu_norm i, norm_nonneg (u i)]) zero_le_one
        simpa [sub_smul, one_smul] using hsub)
      have hsq : ‖τ.toGNS (u i)‖ ^ 2 ≤ 1 := by
        rw [norm_toGNS_sq_eq_re]
        have hre := (Complex.le_def.mp (OrderHomClass.mono τ hle)).1
        simpa [hτ.map_one] using hre
      nlinarith [norm_nonneg (τ.toGNS (u i))]
    have hcb : τ.toGNS (u i) ∈ Metric.closedBall (0 : τ.GNS) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_le
    obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hcb)
    exact ⟨y, ht_fin.mem_toFinset.mpr hy_mem, Metric.mem_ball.mp hy_ball⟩
  let c : Fin k → T := fun i ↦ ⟨(hmem_ball i).choose, (hmem_ball i).choose_spec.1⟩
  obtain ⟨i, j, hij, hcij⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp [k])
  have hdi : dist (τ.toGNS (u i)) (c i).1 < 1 / 4 := (hmem_ball i).choose_spec.2
  have hdj : dist (τ.toGNS (u j)) (c j).1 < 1 / 4 := (hmem_ball j).choose_spec.2
  rw [hcij] at hdi
  have hlt : ‖τ.toGNS (u i - u j)‖ < 1 / 2 := by
    rw [map_sub, ← dist_eq_norm]; exact (dist_triangle_right _ _ (c j).1).trans_lt (by linarith)
  linarith [hu_sep i j hij]

private lemma norm_smul_pair_eval_le_one {D : Type*} [CStarAlgebra D] {c : ℂ} (hc : ‖c‖ ≤ 1)
    (ρ : Fin 1 → D) (hρ : ∀ j, ‖ρ j‖ ≤ 1) (i : Fin 2) :
    ‖(![CStarTerm.smul c (.var 0), .var 0] i).eval D ρ‖ ≤ 1 := by
  fin_cases i
  · exact (norm_smul c (ρ 0)).le.trans
      ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by rw [one_mul]; exact hρ 0))
  · exact hρ 0

private lemma norm_half_add_triple_eval_le_one {D : Type*} [CStarAlgebra D]
    (ρ : Fin 2 → D) (hρ : ∀ j, ‖ρ j‖ ≤ 1) (i : Fin 3) :
    ‖(![CStarTerm.smul (1 / 2) (.add (.var 0) (.var 1)), .var 0, .var 1] i).eval D ρ‖ ≤ 1 := by
  fin_cases i
  · dsimp; rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have := (norm_add_le (ρ 0) (ρ 1)).trans (add_le_add (hρ 0) (hρ 1)); linarith
  · exact hρ 0
  · exact hρ 1

private lemma norm_star_mul_var_eval_le_one {D : Type*} [CStarAlgebra D]
    (ρ : Fin 1 → D) (hρ : ∀ j, ‖ρ j‖ ≤ 1) :
    ‖(CStarTerm.mul (.star (.var 0)) (.var 0)).eval D ρ‖ ≤ 1 := by
  dsimp; rw [CStarRing.norm_star_mul_self]; nlinarith [hρ 0, norm_nonneg (ρ 0)]

private lemma norm_mul_comm_pair_eval_le_one {D : Type*} [CStarAlgebra D]
    (ρ : Fin 2 → D) (hρ : ∀ j, ‖ρ j‖ ≤ 1) (i : Fin 2) :
    ‖(![CStarTerm.mul (.var 0) (.var 1), .mul (.var 1) (.var 0)] i).eval D ρ‖ ≤ 1 := by
  fin_cases i <;> exact (norm_mul_le _ _).trans
    ((mul_le_mul (hρ _) (hρ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma norm_sub_const_eval_le_three {D : Type*} [CStarAlgebra D]
    {z : ℂ} (hz : ‖z‖ ≤ 1) (w : D) (hw : ‖w‖ ≤ 1) :
    ‖(CStarTerm.add (.var 0) (.neg (.smul z .one))).eval D ![w]‖ ≤ 3 := by
  simpa only [CStarTerm.eval_add, CStarTerm.eval_var, Matrix.cons_val_zero,
    CStarTerm.eval_neg, CStarTerm.eval_smul, CStarTerm.eval_one] using
    (norm_add_le w (-(z • (1 : D)))).trans (by
      have := mul_le_mul_of_nonneg_left (norm_one_le_one (A := D)) (norm_nonneg z)
      rw [norm_neg, norm_smul]; linarith)

private lemma norm_sep_sqTerm_eval_le_one {D : Type*} [CStarAlgebra D] {n : ℕ}
    (dTerm : Fin (n * n) → CStarTerm n)
    (hdTerm : ∀ (q : Fin (n * n)),
      dTerm q = .smul (1 / 2 : ℂ) (.add (.var ⟨q.1 / n, Nat.div_lt_of_lt_mul (by linarith [q.2])⟩)
        (.neg (.var ⟨q.1 % n, Nat.mod_lt _ (by
          have : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at q; exact q.elim0
          exact this)⟩))))
    (ρ : Fin n → D) (hρ : ∀ i, ‖ρ i‖ ≤ 1) (q : Fin (n * n)) :
    ‖(CStarTerm.mul (.star (dTerm q)) (dTerm q)).eval D ρ‖ ≤ 1 := by
  have hd : ‖(dTerm q).eval D ρ‖ ≤ 1 := by
    rw [hdTerm q]; dsimp only [CStarTerm.eval_smul, CStarTerm.eval_add, CStarTerm.eval_neg,
      CStarTerm.eval_var]
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ← sub_eq_add_neg]
    have hsub := (norm_sub_le (ρ ⟨q.1 / n, Nat.div_lt_of_lt_mul (by linarith [q.2])⟩)
      (ρ ⟨q.1 % n, Nat.mod_lt _ (by
        have : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at q; exact q.elim0
        exact this)⟩)).trans (add_le_add (hρ _) (hρ _))
    linarith
  dsimp [CStarTerm.eval_mul, CStarTerm.eval_star]
  rw [CStarRing.norm_star_mul_self]; nlinarith [norm_nonneg ((dTerm q).eval D ρ)]

private lemma powersReIm_ite_eval_freeGroup_abs
    {S : Type u} (hS : 2 ≤ ENat.card S) {n : ℕ} (isRe : Bool) (s : CStarTerm n)
    (k : ℕ) (ρA : Fin n → ReducedGroupCStarAlgebra (FreeGroup S))
    (hsA : ‖s.eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρA‖ ≤ 1) :
    |((if isRe = true then powersReOf ((k + 1) ^ 2) s
        else powersImOf ((k + 1) ^ 2) s).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρA) -
      (if isRe = true then
        (canonicalReducedGroupTrace (FreeGroup S)
          (s.eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρA)).re
       else
        (canonicalReducedGroupTrace (FreeGroup S)
          (s.eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρA)).im)| ≤ 510 / (k + 1 : ℝ) := by
  have hsqrt_sq : Real.sqrt (((k + 1) ^ 2 : ℕ) : ℝ) = (k + 1 : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one]
  have hri := powersReIm_eval_freeGroup_abs hS (Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k))
    (s.eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρA) hsA
  rw [hsqrt_sq] at hri
  have hev := powersReImOf_eval_eq (ReducedGroupCStarAlgebra (FreeGroup S)) ((k + 1) ^ 2) s ρA
  by_cases hbi : isRe = true
  · simp only [hbi, ite_true]; rw [hev.1]; exact hri.1
  · simp only [hbi, Bool.false_eq_true, ite_false]; rw [hev.2]; exact hri.2

private lemma powersReIm_ite_tendsto
    {B₀ : Type v} [CStarAlgebra B₀] {n : ℕ} (τ₀ : B₀ → ℂ)
    (hlim : ∀ (x : B₀), ‖x‖ ≤ 1 →
      Tendsto (fun k ↦ (powersReFormula ((k + 1) ^ 2)).eval B₀ ![x]) atTop (𝓝 (τ₀ x).re) ∧
      Tendsto (fun k ↦ (powersImFormula ((k + 1) ^ 2)).eval B₀ ![x]) atTop (𝓝 (τ₀ x).im))
    (isRe : Bool) (s : CStarTerm n) (ρ : Fin n → B₀) (hsB : ‖s.eval B₀ ρ‖ ≤ 1) :
    Tendsto (fun k ↦ (if isRe = true then powersReOf ((k + 1) ^ 2) s
        else powersImOf ((k + 1) ^ 2) s).eval B₀ ρ) atTop
      (𝓝 (if isRe = true then (τ₀ (s.eval B₀ ρ)).re else (τ₀ (s.eval B₀ ρ)).im)) := by
  by_cases hbi : isRe = true
  · simp only [hbi, ite_true]
    simp_rw [(powersReImOf_eval_eq B₀ _ s ρ).1]; exact (hlim _ hsB).1
  · simp only [hbi, Bool.false_eq_true, ite_false]
    simp_rw [(powersReImOf_eval_eq B₀ _ s ρ).2]; exact (hlim _ hsB).2

private lemma traceRealCombo_transfer
    {S : Type u} (hS : 2 ≤ ENat.card S)
    {B₀ : Type v} [CStarAlgebra B₀]
    (hAB : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B₀)
    (τ₀ : B₀ → ℂ)
    (hlim : ∀ (x : B₀), ‖x‖ ≤ 1 →
      Tendsto (fun k ↦ (powersReFormula ((k + 1) ^ 2)).eval B₀ ![x]) atTop (𝓝 (τ₀ x).re) ∧
      Tendsto (fun k ↦ (powersImFormula ((k + 1) ^ 2)).eval B₀ ![x]) atTop (𝓝 (τ₀ x).im))
    {n r : ℕ} (isRe : Fin r → Bool) (w : Fin r → ℝ) (c₀ : ℝ) (s : Fin r → CStarTerm n)
    (hsA : ∀ ρ : Fin n → ReducedGroupCStarAlgebra (FreeGroup S),
      (∀ j, ‖ρ j‖ ≤ 1) → ∀ i, ‖(s i).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρ‖ ≤ 1)
    (hsB : ∀ ρ : Fin n → B₀, (∀ j, ‖ρ j‖ ≤ 1) → ∀ i, ‖(s i).eval B₀ ρ‖ ≤ 1)
    (hidA : ∀ ρ : Fin n → ReducedGroupCStarAlgebra (FreeGroup S), (∀ j, ‖ρ j‖ ≤ 1) →
      ∑ i : Fin r, w i * (if isRe i = true then
        (canonicalReducedGroupTrace (FreeGroup S)
          ((s i).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρ)).re
        else (canonicalReducedGroupTrace (FreeGroup S)
          ((s i).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρ)).im) = c₀)
    (ρ : Fin n → B₀) (hρ : ∀ j, ‖ρ j‖ ≤ 1) :
    ∑ i : Fin r, w i *
      (if isRe i = true then (τ₀ ((s i).eval B₀ ρ)).re else (τ₀ ((s i).eval B₀ ρ)).im) = c₀ := by
  have hle0 := transfer_nonpos_of_lipschitz hAB
    (fun v : Fin r → ℝ ↦ |∑ i : Fin r, w i * v i - c₀|) (by fun_prop)
    (Finset.sum_nonneg fun j _ ↦ abs_nonneg (w j))
    (linear_combo_lipschitz w c₀ fun i ↦
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ i))
    (fun k i ↦ if isRe i = true then powersReOf ((k + 1) ^ 2) (s i)
      else powersImOf ((k + 1) ^ 2) (s i))
    (fun i ρA ↦ if isRe i = true then
      (canonicalReducedGroupTrace (FreeGroup S)
        ((s i).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρA)).re
      else (canonicalReducedGroupTrace (FreeGroup S)
        ((s i).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρA)).im)
    (fun i ρB ↦ if isRe i = true then (τ₀ ((s i).eval B₀ ρB)).re
      else (τ₀ ((s i).eval B₀ ρB)).im)
    (fun k ρA hρA i ↦ powersReIm_ite_eval_freeGroup_abs hS (isRe i) (s i) k ρA (hsA ρA hρA i))
    (fun ρA hρA ↦ by rw [hidA ρA hρA, sub_self, abs_zero]) ρ hρ
    (fun i ↦ powersReIm_ite_tendsto τ₀ hlim (isRe i) (s i) ρ (hsB ρ hρ i))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

private lemma traceComplexCombo_transfer
    {S : Type u} (hS : 2 ≤ ENat.card S)
    {B₀ : Type v} [CStarAlgebra B₀]
    (hAB : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B₀)
    (τ₀ : B₀ → ℂ)
    (hlim : ∀ (x : B₀), ‖x‖ ≤ 1 →
      Tendsto (fun k ↦ (powersReFormula ((k + 1) ^ 2)).eval B₀ ![x]) atTop (𝓝 (τ₀ x).re) ∧
      Tendsto (fun k ↦ (powersImFormula ((k + 1) ^ 2)).eval B₀ ![x]) atTop (𝓝 (τ₀ x).im))
    {n r : ℕ} (w : Fin r → ℂ) (c₀ : ℂ) (s : Fin r → CStarTerm n)
    (hsA : ∀ ρ : Fin n → ReducedGroupCStarAlgebra (FreeGroup S),
      (∀ j, ‖ρ j‖ ≤ 1) → ∀ i, ‖(s i).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρ‖ ≤ 1)
    (hsB : ∀ ρ : Fin n → B₀, (∀ j, ‖ρ j‖ ≤ 1) → ∀ i, ‖(s i).eval B₀ ρ‖ ≤ 1)
    (hidA : ∀ ρ : Fin n → ReducedGroupCStarAlgebra (FreeGroup S), (∀ j, ‖ρ j‖ ≤ 1) →
      ∑ i : Fin r, w i * canonicalReducedGroupTrace (FreeGroup S)
        ((s i).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρ) = c₀)
    (ρ : Fin n → B₀) (hρ : ∀ j, ‖ρ j‖ ≤ 1) :
    ∑ i : Fin r, w i * τ₀ ((s i).eval B₀ ρ) = c₀ := by
  let isRe : Fin (r + r) → Bool := fun q ↦ q.1 < r
  let s2 : Fin (r + r) → CStarTerm n := fun q ↦
    if h : q.1 < r then s ⟨q.1, h⟩ else s ⟨q.1 - r, by omega⟩
  have hs2A : ∀ ρA, (∀ j, ‖ρA j‖ ≤ 1) →
      ∀ q, ‖(s2 q).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ρA‖ ≤ 1 := fun ρA hρA q ↦ by
    dsimp [s2]; split_ifs <;> exact hsA ρA hρA _
  have hs2B : ∀ ρB, (∀ j, ‖ρB j‖ ≤ 1) → ∀ q, ‖(s2 q).eval B₀ ρB‖ ≤ 1 := fun ρB hρB q ↦ by
    dsimp [s2]; split_ifs <;> exact hsB ρB hρB _
  apply Complex.ext
  · have hsB' := traceRealCombo_transfer hS hAB τ₀ hlim isRe
      (fun q ↦ if h : q.1 < r then (w ⟨q.1, h⟩).re else -(w ⟨q.1 - r, by omega⟩).im)
      c₀.re s2 hs2A hs2B (fun ρA hρA ↦ by
        have h1 := congrArg Complex.re (hidA ρA hρA)
        simp only [Complex.re_sum, Complex.mul_re] at h1
        rw [← h1, Fin.sum_univ_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [isRe, s2, i.2, sub_eq_add_neg]) ρ hρ
    simp only [Complex.re_sum, Complex.mul_re]
    rw [← hsB', Fin.sum_univ_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [isRe, s2, i.2, sub_eq_add_neg]
  · have hsB' := traceRealCombo_transfer hS hAB τ₀ hlim isRe
      (fun q ↦ if h : q.1 < r then (w ⟨q.1, h⟩).im else (w ⟨q.1 - r, by omega⟩).re)
      c₀.im s2 hs2A hs2B (fun ρA hρA ↦ by
        have h1 := congrArg Complex.im (hidA ρA hρA)
        simp only [Complex.im_sum, Complex.mul_im] at h1
        rw [← h1, Fin.sum_univ_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [isRe, s2, i.2]; ring) ρ hρ
    simp only [Complex.im_sum, Complex.mul_im]
    rw [← hsB', Fin.sum_univ_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [isRe, s2, i.2]; ring

private lemma unitTraceCandidate_exists
    {S : Type u} (hS : 2 ≤ ENat.card S)
    {B₀ : Type v} [CStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    (hAB : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B₀) :
    ∃ (τ : B₀ →ₚ[ℂ] ℂ), τ.IsTracialState ∧
      (∀ (k : ℕ) (x : B₀), ‖x‖ ≤ 1 →
        |(powersReFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ x).re| ≤ 1020 / (k + 1 : ℝ) ∧
        |(powersImFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ x).im| ≤ 1020 / (k + 1 : ℝ)) := by
  have htrA := isTracialState_canonicalReducedGroupTrace (FreeGroup S)
  have hsqrt_sq : ∀ k : ℕ, Real.sqrt ((k + 1) ^ 2 : ℕ) = (k + 1 : ℝ) := fun k ↦ by
    rw [Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one]
  have hFA_re : ∀ (k : ℕ) (X : ReducedGroupCStarAlgebra (FreeGroup S)), ‖X‖ ≤ 1 →
      |(powersReFormula ((k + 1) ^ 2)).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X] -
        (canonicalReducedGroupTrace (FreeGroup S) X).re| ≤ 510 / (k + 1 : ℝ) :=
    fun k X hX ↦ by
      have h := powersReIm_eval_freeGroup_abs hS (Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)) X hX
      rw [hsqrt_sq] at h; exact h.1
  have hFA_im : ∀ (k : ℕ) (X : ReducedGroupCStarAlgebra (FreeGroup S)), ‖X‖ ≤ 1 →
      |(powersImFormula ((k + 1) ^ 2)).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X] -
        (canonicalReducedGroupTrace (FreeGroup S) X).im| ≤ 510 / (k + 1 : ℝ) :=
    fun k X hX ↦ by
      have h := powersReIm_eval_freeGroup_abs hS (Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)) X hX
      rw [hsqrt_sq] at h; exact h.2
  let τ₀ : B₀ → ℂ := fun x ↦
    if hx : ‖x‖ ≤ 1 then
      ⟨(cauchySeq_of_approx_freeGroup hAB (fun k ↦ powersReFormula ((k + 1) ^ 2))
          (fun X ↦ (canonicalReducedGroupTrace (FreeGroup S) X).re) hFA_re x hx).choose,
       (cauchySeq_of_approx_freeGroup hAB (fun k ↦ powersImFormula ((k + 1) ^ 2))
          (fun X ↦ (canonicalReducedGroupTrace (FreeGroup S) X).im) hFA_im x hx).choose⟩
    else 0
  have hlimB : ∀ x : B₀, ‖x‖ ≤ 1 →
      (Tendsto (fun k ↦ (powersReFormula ((k + 1) ^ 2)).eval B₀ ![x]) atTop (𝓝 (τ₀ x).re) ∧
        ∀ k, |(powersReFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ₀ x).re| ≤
          1020 / (k + 1 : ℝ)) ∧
      (Tendsto (fun k ↦ (powersImFormula ((k + 1) ^ 2)).eval B₀ ![x]) atTop (𝓝 (τ₀ x).im) ∧
        ∀ k, |(powersImFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ₀ x).im| ≤
          1020 / (k + 1 : ℝ)) := fun x hx ↦ by
    simp only [τ₀, dite_eq_left_of_eq_true (eq_true hx)]
    exact ⟨(cauchySeq_of_approx_freeGroup hAB _ _ hFA_re x hx).choose_spec,
           (cauchySeq_of_approx_freeGroup hAB _ _ hFA_im x hx).choose_spec⟩
  have hlimT : ∀ x : B₀, ‖x‖ ≤ 1 →
      Tendsto (fun k ↦ (powersReFormula ((k + 1) ^ 2)).eval B₀ ![x]) atTop (𝓝 (τ₀ x).re) ∧
      Tendsto (fun k ↦ (powersImFormula ((k + 1) ^ 2)).eval B₀ ![x]) atTop (𝓝 (τ₀ x).im) :=
    fun x hx ↦ ⟨(hlimB x hx).1.1, (hlimB x hx).2.1⟩
  have hscale : ∀ (c : ℂ), ‖c‖ ≤ 1 → ∀ x : B₀, ‖x‖ ≤ 1 → τ₀ (c • x) = c * τ₀ x :=
    fun c hc x hx ↦ by
      have h := traceComplexCombo_transfer hS hAB τ₀ hlimT ![1, -c] 0
        ![.smul c (.var 0), .var 0] (norm_smul_pair_eval_le_one hc)
        (norm_smul_pair_eval_le_one hc) (fun ρ _ ↦ by simp [Fin.sum_univ_two, map_smul])
        ![x] (fun j ↦ by fin_cases j; exact hx)
      simp only [Fin.sum_univ_two] at h; dsimp at h
      exact sub_eq_zero.mp (by linear_combination h)
  have hadd : ∀ x y : B₀, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      τ₀ (((1 / 2 : ℂ)) • (x + y)) = (1 / 2 : ℂ) * (τ₀ x + τ₀ y) := fun x y hx hy ↦ by
    have h := traceComplexCombo_transfer hS hAB τ₀ hlimT ![1, -(1 / 2 : ℂ), -(1 / 2 : ℂ)] 0
      ![.smul (1 / 2) (.add (.var 0) (.var 1)), .var 0, .var 1]
      norm_half_add_triple_eval_le_one norm_half_add_triple_eval_le_one
      (fun ρ _ ↦ by simp [Fin.sum_univ_three, map_smul, map_add])
      ![x, y] (fun j ↦ by fin_cases j <;> assumption)
    simp only [Fin.sum_univ_three] at h; dsimp at h
    exact eq_of_sub_eq_zero (by linear_combination h)
  have hpos : ∀ x : B₀, ‖x‖ ≤ 1 → 0 ≤ τ₀ (star x * x) := fun x hx ↦ by
    let sqT : CStarTerm 1 := .mul (.star (.var 0)) (.var 0)
    have hsqA : ∀ ρ : Fin 1 → ReducedGroupCStarAlgebra (FreeGroup S),
        (∀ j, ‖ρ j‖ ≤ 1) → ∀ i : Fin 1, ‖(![sqT] i).eval _ ρ‖ ≤ 1 :=
      fun ρ hρ i ↦ by fin_cases i; exact norm_star_mul_var_eval_le_one ρ hρ
    have hsqB : ∀ ρ : Fin 1 → B₀, (∀ j, ‖ρ j‖ ≤ 1) → ∀ i : Fin 1, ‖(![sqT] i).eval _ ρ‖ ≤ 1 :=
      fun ρ hρ i ↦ by fin_cases i; exact norm_star_mul_var_eval_le_one ρ hρ
    have him0 := traceRealCombo_transfer hS hAB τ₀ hlimT ![false] ![1] 0 ![sqT] hsqA hsqB
      (fun ρ _ ↦ by
        have him := (Complex.le_def.mp (OrderHomClass.mono
          (canonicalReducedGroupTrace (FreeGroup S)) (star_mul_self_nonneg (ρ 0)))).2
        simp [sqT, him.symm]) ![x] (fun j ↦ by fin_cases j; exact hx)
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, sqT, CStarTerm.eval_mul,
      CStarTerm.eval_star, CStarTerm.eval_var, Bool.false_eq_true, ite_false] at him0
    have hre0 := transfer_nonpos_of_lipschitz hAB (fun v : Fin 1 → ℝ ↦ -v 0) (by fun_prop)
      zero_le_one (fun v w ↦ by
        simp only [Fin.sum_univ_one, one_mul]
        have h1 := le_abs_self (w 0 - v 0); rw [abs_sub_comm] at h1; linarith)
      (fun k _ ↦ powersReOf ((k + 1) ^ 2) sqT)
      (fun _ ρA ↦ (canonicalReducedGroupTrace (FreeGroup S) (star (ρA 0) * ρA 0)).re)
      (fun _ ρB ↦ (τ₀ (star (ρB 0) * ρB 0)).re)
      (fun k ρA hρA _ ↦ by
        simpa [sqT, (powersReImOf_eval_eq _ _ _ ρA).1] using
          hFA_re k (star (ρA 0) * ρA 0) (norm_star_mul_var_eval_le_one ρA hρA))
      (fun ρA _ ↦ by
        have hre := (Complex.le_def.mp (OrderHomClass.mono
          (canonicalReducedGroupTrace (FreeGroup S)) (star_mul_self_nonneg (ρA 0)))).1
        rw [map_zero, Complex.zero_re] at hre
        change -((canonicalReducedGroupTrace (FreeGroup S) (star (ρA 0) * ρA 0)).re) ≤ 0
        linarith)
      ![x] (fun j ↦ by fin_cases j; exact hx)
      (fun _ ↦ by
        simpa only [sqT, CStarTerm.eval_mul, CStarTerm.eval_star, CStarTerm.eval_var,
          Matrix.cons_val_zero, (powersReImOf_eval_eq B₀ _ _ ![x]).1] using
          (hlimT (star x * x) (norm_star_mul_var_eval_le_one ![x]
            (fun j ↦ by fin_cases j; exact hx))).1)
    have hre_nonneg : 0 ≤ (τ₀ (star x * x)).re := by
      change -(τ₀ (star x * x)).re ≤ 0 at hre0; linarith
    rw [Complex.le_def, Complex.zero_re, Complex.zero_im]
    exact ⟨hre_nonneg, him0.symm⟩
  obtain ⟨τ, hresc⟩ := extendUnitState τ₀ hscale hadd hpos
  have hτ_unit : ∀ x : B₀, ‖x‖ ≤ 1 → τ x = τ₀ x := fun x hx ↦ by
    simpa using (hresc x 1 le_rfl hx).symm
  have hτ1 : τ 1 = 1 := by
    rw [hτ_unit 1 norm_one_le_one]
    simpa [Fin.sum_univ_one] using traceComplexCombo_transfer hS hAB τ₀ hlimT (n := 0) ![1] 1
      ![.one] (fun _ _ i ↦ by fin_cases i; exact norm_one_le_one)
      (fun _ _ i ↦ by fin_cases i; exact norm_one_le_one)
      (fun _ _ ↦ by simp) Fin.elim0 (fun j ↦ j.elim0)
  have hτ_comm : ∀ x y : B₀, τ (x * y) = τ (y * x) := fun x y ↦ by
    let r : ℝ := unitRad x; let s : ℝ := unitRad y
    have hr1 : 1 ≤ r := le_max_right ‖x‖ 1; have hs1 : 1 ≤ s := le_max_right ‖y‖ 1
    let x' := ((r : ℂ)⁻¹) • x; let y' := ((s : ℂ)⁻¹) • y
    have hx' : ‖x'‖ ≤ 1 := norm_inv_rad_smul_le_one x hr1 (le_max_left ‖x‖ 1)
    have hy' : ‖y'‖ ≤ 1 := norm_inv_rad_smul_le_one y hs1 (le_max_left ‖y‖ 1)
    have hunit : τ (x' * y') = τ (y' * x') := by
      have hx'y' : ‖x' * y'‖ ≤ 1 :=
        norm_mul_comm_pair_eval_le_one ![x', y'] (fun j ↦ by fin_cases j <;> assumption) 0
      have hy'x' : ‖y' * x'‖ ≤ 1 :=
        norm_mul_comm_pair_eval_le_one ![x', y'] (fun j ↦ by fin_cases j <;> assumption) 1
      rw [hτ_unit _ hx'y', hτ_unit _ hy'x']
      have h := traceComplexCombo_transfer hS hAB τ₀ hlimT ![1, -1] 0
        ![.mul (.var 0) (.var 1), .mul (.var 1) (.var 0)]
        norm_mul_comm_pair_eval_le_one norm_mul_comm_pair_eval_le_one
        (fun ρ _ ↦ by simp [Fin.sum_univ_two, htrA.map_mul_comm])
        ![x', y'] (fun j ↦ by fin_cases j <;> assumption)
      simp only [Fin.sum_univ_two] at h; dsimp at h
      exact sub_eq_zero.mp (by linear_combination h)
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
    have hxy : x * y = ((r : ℂ) * (s : ℂ)) • (x' * y') := by
      dsimp [x', y']; rw [smul_mul_smul_comm, smul_smul,
        show ((r : ℂ) * (s : ℂ)) * ((r : ℂ)⁻¹ * (s : ℂ)⁻¹) = 1 by field_simp, one_smul]
    have hyx : y * x = ((r : ℂ) * (s : ℂ)) • (y' * x') := by
      dsimp [x', y']; rw [smul_mul_smul_comm, smul_smul,
        show ((r : ℂ) * (s : ℂ)) * ((s : ℂ)⁻¹ * (r : ℂ)⁻¹) = 1 by field_simp, one_smul]
    rw [hxy, hyx, map_smul, map_smul, hunit]
  exact ⟨τ, ⟨hτ1, hτ_comm⟩, fun k x hx ↦
    ⟨hτ_unit x hx ▸ (hlimB x hx).1.2 k, hτ_unit x hx ▸ (hlimB x hx).2.2 k⟩⟩

private lemma tracialState_unique_of_powersTransfer
    {S : Type u} (hS : 2 ≤ ENat.card S)
    {B₀ : Type v} [CStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    (hAB : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B₀)
    {τ : B₀ →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hlim : ∀ (k : ℕ) (x : B₀), ‖x‖ ≤ 1 →
      |(powersReFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ x).re| ≤ 1020 / (k + 1 : ℝ) ∧
      |(powersImFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ x).im| ≤ 1020 / (k + 1 : ℝ))
    {φ : B₀ →ₚ[ℂ] ℂ} (hφ : φ.IsTracialState) : φ = τ := by
  have hsqrt_sq : ∀ k : ℕ, Real.sqrt ((k + 1) ^ 2 : ℕ) = (k + 1 : ℝ) := fun k ↦ by
    rw [Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one]
  ext x; let r : ℝ := unitRad x; have hr1 : 1 ≤ r := le_max_right ‖x‖ 1
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
  let z : B₀ := ((r : ℂ)⁻¹) • x
  have hz : ‖z‖ ≤ 1 := norm_inv_rad_smul_le_one x hr1 (le_max_left _ _)
  suffices hzu : φ z = τ z by
    calc φ x = φ ((r : ℂ) • z) := congrArg φ (by simp [z, smul_smul, hr0])
      _ = (r : ℂ) * φ z := by simp
      _ = (r : ℂ) * τ z := by rw [hzu]
      _ = τ ((r : ℂ) • z) := by simp
      _ = τ x := congrArg τ (by simp [z, smul_smul, hr0])
  have hbd : ∀ k : ℕ, ‖φ z - τ z‖ ≤ 3090 / (k + 1 : ℝ) := fun k ↦ by
    let m := (k + 1) ^ 2; have hm1 : 1 ≤ m := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
    let t₀ : CStarTerm 1 := .add (.var 0) (.neg (.smul (τ z) .one))
    have hτz_le : ‖τ z‖ ≤ 1 := (norm_apply_le_of_isTracialState hτ z).trans hz
    have hφ_le := norm_trace_le_powersDist hφ hm1 t₀ z (norm_sub_const_eval_le_three hτz_le z hz)
    simp only [t₀, CStarTerm.eval_add, CStarTerm.eval_var, Matrix.cons_val_zero,
      CStarTerm.eval_neg, CStarTerm.eval_smul, CStarTerm.eval_one, ← sub_eq_add_neg, map_sub,
      map_smul, hφ.map_one, smul_eq_mul, mul_one] at hφ_le
    let ψ : CStarFormula 1 := CStarFormula.connective
      (fun v : Fin 3 → ℝ ↦ v 0 - |v 1 - (τ z).re| - |v 2 - (τ z).im|) (by fun_prop)
      ![powersDistFormula m t₀, powersReFormula m, powersImFormula m]
    have hψA : (sSupMany₀ ψ).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ≤ 1050 / (k + 1 : ℝ) :=
      by
      refine sSupMany₀_eval_le ψ fun ρ hρ ↦ ?_
      have h0 : ‖ρ 0‖ ≤ 1 := hρ 0; rw [show ρ = ![ρ 0] by ext i; fin_cases i; rfl]
      change (powersDistFormula m t₀).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] -
        |(powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - (τ z).re| -
        |(powersImFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - (τ z).im| ≤ _
      have hd := hsqrt_sq k ▸ (powersDist_eval_freeGroup_abs hS hm1 t₀ (ρ 0) h0
        (norm_sub_const_eval_le_three hτz_le (ρ 0) h0))
      simp only [t₀, CStarTerm.eval_add, CStarTerm.eval_var, Matrix.cons_val_zero,
        CStarTerm.eval_neg, CStarTerm.eval_smul, CStarTerm.eval_one, ← sub_eq_add_neg, map_sub,
        map_smul, canonicalReducedGroupTrace_one, smul_eq_mul, mul_one] at hd
      have hri := powersReIm_eval_freeGroup_abs hS hm1 (ρ 0) h0
      rw [hsqrt_sq k] at hri
      let τ0 := canonicalReducedGroupTrace (FreeGroup S) (ρ 0)
      have hc_l1 : ‖τ0 - τ z‖ ≤ |τ0.re - (τ z).re| + |τ0.im - (τ z).im| := by
        simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (τ0 - τ z)
      have hrt : |τ0.re - (τ z).re| ≤
          |(powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - (τ z).re| +
          |(powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - τ0.re| := by
        rw [show τ0.re - (τ z).re =
          ((powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - (τ z).re) -
          ((powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - τ0.re) by
            ring]
        exact abs_sub _ _
      have hit : |τ0.im - (τ z).im| ≤
          |(powersImFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - (τ z).im| +
          |(powersImFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - τ0.im| := by
        rw [show τ0.im - (τ z).im =
          ((powersImFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - (τ z).im) -
          ((powersImFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - τ0.im) by
            ring]
        exact abs_sub _ _
      have h_tri : ‖τ0 - τ z‖ ≤
          |(powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - (τ z).re| +
          |(powersImFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![ρ 0] - (τ z).im| +
          510 / (k + 1 : ℝ) + 510 / (k + 1 : ℝ) := by
        linarith [hri.1, hri.2]
      have h1050 : 30 / (k + 1 : ℝ) + 510 / (k + 1 : ℝ) + 510 / (k + 1 : ℝ) =
          1050 / (k + 1 : ℝ) := by ring
      linarith [(abs_le.mp hd).2]
    have hψB : ψ.eval B₀ ![z] ≤ 1050 / (k + 1 : ℝ) :=
      (le_sSupMany₀_eval ψ ![z] (fun i ↦ by fin_cases i; exact hz)).trans
        ((elementarilyEquivalent_iff.mp hAB (sSupMany₀ ψ)).symm.trans_le hψA)
    simp only [ψ, CStarFormula.eval_connective, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hψB
    have h3090 : 1050 / (k + 1 : ℝ) + 1020 / (k + 1 : ℝ) + 1020 / (k + 1 : ℝ) =
        3090 / (k + 1 : ℝ) := by ring
    linarith [(hlim k z hz).1, (hlim k z hz).2]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_div_succ 3090) hbd))

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i t hit ih =>
    have hfn : (fun a ↦ ∑ j ∈ insert i t, f j a) = fun a ↦ f i a + ∑ j ∈ t, f j a :=
      funext fun a ↦ Finset.sum_insert hit
    rw [hfn]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma sepBody_eval_freeGroup_le {S : Type u} (hS : 2 ≤ ENat.card S)
    {n : ℕ} (hn : 1 ≤ n) (s₁ : S) (K : ℕ) (hK_ge : (9000 : ℝ) ≤ K + 1) :
    let m : ℕ := (K + 1) ^ 2
    let dTerm (q : Fin (n * n)) : CStarTerm n :=
      .smul (1 / 2 : ℂ) (.add (.var ⟨q.1 / n, Nat.div_lt_of_lt_mul (by linarith [q.2])⟩)
        (.neg (.var ⟨q.1 % n, Nat.mod_lt _ (by omega)⟩)))
    let sqTerm (q : Fin (n * n)) : CStarTerm n := .mul (.star (dTerm q)) (dTerm q)
    let sepFn : (Fin (n * n) → ℝ) → ℝ := fun v ↦
      ∑ q : Fin (n * n), (if q.1 / n = q.1 % n then (0 : ℝ) else 1) * max 0 ((3 / 8 : ℝ) - v q)
    (CStarFormula.connective sepFn (continuous_finset_sum_real _ _ fun q _ ↦
      continuous_const.mul (continuous_const.max (continuous_const.sub (continuous_apply q))))
      (fun q ↦ powersReOf m (sqTerm q))).eval (ReducedGroupCStarAlgebra (FreeGroup S))
        (fun i ↦ ReducedGroupCStarAlgebra.ofGroup (FreeGroup S)
          ((FreeGroup.of s₁) ^ i.1)) ≤ 0 := by
  intro m dTerm sqTerm sepFn
  let uA : Fin n → ReducedGroupCStarAlgebra (FreeGroup S) :=
    fun i ↦ ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) ((FreeGroup.of s₁) ^ i.1)
  rw [CStarFormula.eval_connective]; dsimp only [sepFn]
  refine Finset.sum_nonpos fun q _ ↦ ?_
  by_cases hdiag : q.1 / n = q.1 % n
  · simp [hdiag]
  · simp only [hdiag, ite_false, one_mul, max_le_iff]; refine ⟨le_rfl, ?_⟩
    rw [(powersReImOf_eval_eq (ReducedGroupCStarAlgebra (FreeGroup S)) m (sqTerm q) uA).1]
    have htr_sq : (canonicalReducedGroupTrace (FreeGroup S)
        ((sqTerm q).eval (ReducedGroupCStarAlgebra (FreeGroup S)) uA)).re = 1 / 2 := by
      let gi : FreeGroup S := (FreeGroup.of s₁) ^ (q.1 / n)
      let gj : FreeGroup S := (FreeGroup.of s₁) ^ (q.1 % n)
      let ogi : ReducedGroupCStarAlgebra (FreeGroup S) :=
        ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) gi
      let ogj : ReducedGroupCStarAlgebra (FreeGroup S) :=
        ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) gj
      have hval : (sqTerm q).eval (ReducedGroupCStarAlgebra (FreeGroup S)) uA =
          (1 / 4 : ℂ) • ((2 : ℂ) • (1 : ReducedGroupCStarAlgebra (FreeGroup S)) -
            (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (gi⁻¹ * gj) :
              ReducedGroupCStarAlgebra (FreeGroup S)) -
            (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (gj⁻¹ * gi) :
              ReducedGroupCStarAlgebra (FreeGroup S))) := by
        have hds : (sqTerm q).eval (ReducedGroupCStarAlgebra (FreeGroup S)) uA =
            star ((1 / 2 : ℂ) • (ogi - ogj)) * ((1 / 2 : ℂ) • (ogi - ogj)) := rfl
        rw [hds, star_smul, star_sub, smul_mul_smul_comm,
          show star (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) by norm_num]
        congr 1
        have hii := (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) gi).2.1
        have hjj := (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) gj).2.1
        have hij : star ogi * ogj =
            (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (gi⁻¹ * gj) :
              ReducedGroupCStarAlgebra (FreeGroup S)) := by
          rw [unitary_coe_star_eq_inv, ← map_inv, ← Submonoid.coe_mul, ← map_mul]
        have hji : star ogj * ogi =
            (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (gj⁻¹ * gi) :
              ReducedGroupCStarAlgebra (FreeGroup S)) := by
          rw [unitary_coe_star_eq_inv, ← map_inv, ← Submonoid.coe_mul, ← map_mul]
        rw [sub_mul, mul_sub, mul_sub, hii, hjj, hij, hji, two_smul]; abel
      rw [hval, map_smul, map_sub, map_sub, map_smul, canonicalReducedGroupTrace_one,
        canonicalReducedGroupTrace_ofGroup_of_ne_one (freeGroup_pow_ne s₁ hdiag),
        canonicalReducedGroupTrace_ofGroup_of_ne_one (freeGroup_pow_ne s₁ (Ne.symm hdiag))]
      norm_num
    have herr := powersReIm_eval_freeGroup_abs hS (Nat.one_le_pow 2 (K + 1) (Nat.succ_pos K))
      ((sqTerm q).eval (ReducedGroupCStarAlgebra (FreeGroup S)) uA)
      (norm_sep_sqTerm_eval_le_one dTerm (fun _ ↦ rfl) uA (fun i ↦ norm_unitary_le_one _) q)
    have hsqrt_K : Real.sqrt (m : ℕ) = (K + 1 : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one]
    have hK : 510 / (K + 1 : ℝ) ≤ 1 / 8 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK_ge).trans (by norm_num)
    rw [hsqrt_K] at herr; linarith [(abs_le.mp herr.1).1]

private lemma gns_infinite_of_powersTransfer
    {S : Type u} (hS : 2 ≤ ENat.card S)
    {B₀ : Type v} [CStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    (hAB : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B₀)
    {τ : B₀ →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hlim : ∀ (k : ℕ) (x : B₀), ‖x‖ ≤ 1 →
      |(powersReFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ x).re| ≤ 1020 / (k + 1 : ℝ) ∧
      |(powersImFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ x).im| ≤ 1020 / (k + 1 : ℝ)) :
    ¬ FiniteDimensional ℂ τ.GNS := by
  refine gns_infinite_of_sep hτ fun n hn ↦ ?_
  obtain ⟨s₁, _, _, _, _, _, _, _⟩ := exists_freeGenerators_of_two_le_card hS
  let K : ℕ := 9000 * (n * n); let m : ℕ := (K + 1) ^ 2
  let dTerm (q : Fin (n * n)) : CStarTerm n :=
    .smul (1 / 2 : ℂ) (.add (.var ⟨q.1 / n, Nat.div_lt_of_lt_mul (by linarith [q.2])⟩)
      (.neg (.var ⟨q.1 % n, Nat.mod_lt _ (by omega)⟩)))
  let sqTerm (q : Fin (n * n)) : CStarTerm n := .mul (.star (dTerm q)) (dTerm q)
  let sepFn : (Fin (n * n) → ℝ) → ℝ := fun v ↦
    ∑ q : Fin (n * n), (if q.1 / n = q.1 % n then (0 : ℝ) else 1) * max 0 ((3 / 8 : ℝ) - v q)
  have hsepCont : Continuous sepFn :=
    continuous_finset_sum_real _ _ fun q _ ↦
      continuous_const.mul (continuous_const.max (continuous_const.sub (continuous_apply q)))
  let sepBody : CStarFormula n := CStarFormula.connective sepFn hsepCont
    (fun q ↦ powersReOf m (sqTerm q))
  have hK_ge : (9000 : ℝ) ≤ K + 1 := by
    have hn1 : 1 ≤ n * n := Nat.mul_le_mul hn hn
    have : 9000 ≤ K := by dsimp [K]; nlinarith
    exact_mod_cast (by omega : 9000 ≤ K + 1)
  have hA_eval : (sInfMany₀ n sepBody).eval (ReducedGroupCStarAlgebra (FreeGroup S)) < 1 / 8 :=
    (sInfMany₀_eval_le sepBody (fun i ↦ norm_unitary_le_one
      (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) ((FreeGroup.of s₁) ^ i.1)))
      (sepBody_eval_freeGroup_le hS hn s₁ K hK_ge)).trans_lt (by norm_num)
  have hB_eval : (sInfMany₀ n sepBody).eval B₀ < 1 / 8 :=
    (elementarilyEquivalent_iff.mp hAB (sInfMany₀ n sepBody)) ▸ hA_eval
  obtain ⟨u, hu_norm, hu_lt⟩ := exists_of_sInfMany₀_eval_lt sepBody hB_eval
  refine ⟨u, hu_norm, fun i j hij ↦ ?_⟩
  rw [CStarFormula.eval_connective] at hu_lt; dsimp only [sepFn] at hu_lt
  let q₀ : Fin (n * n) := ⟨i.1 * n + j.1, by nlinarith [i.2, j.2]⟩
  have hdiv : q₀.1 / n = i.1 := by
    dsimp [q₀]
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.2, zero_add]
  have hmod : q₀.1 % n = j.1 := by
    dsimp [q₀]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have hq_le : (if q₀.1 / n = q₀.1 % n then (0 : ℝ) else 1) *
      max 0 ((3 / 8 : ℝ) - (powersReOf m (sqTerm q₀)).eval B₀ u) < 1 / 8 :=
    (Finset.single_le_sum (fun q _ ↦ by split_ifs <;> positivity) (Finset.mem_univ q₀)).trans_lt
      hu_lt
  simp only [hdiv, hmod, Fin.val_ne_of_ne hij, ite_false, one_mul] at hq_le
  have hre_gt : (1 / 4 : ℝ) < (powersReOf m (sqTerm q₀)).eval B₀ u := by
    linarith [le_max_right (0 : ℝ) ((3 / 8 : ℝ) - (powersReOf m (sqTerm q₀)).eval B₀ u)]
  rw [(powersReImOf_eval_eq B₀ m (sqTerm q₀) u).1] at hre_gt
  have herrB := (hlim K ((sqTerm q₀).eval B₀ u)
    (norm_sep_sqTerm_eval_le_one dTerm (fun _ ↦ rfl) u hu_norm q₀)).1
  have hK_err : 1020 / (K + 1 : ℝ) ≤ 1 / 8 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK_ge).trans (by norm_num)
  have htr_ge : (1 / 8 : ℝ) ≤ (τ ((sqTerm q₀).eval B₀ u)).re := by
    dsimp [m] at herrB hre_gt; linarith [(abs_le.mp herrB).2]
  have hgns_sq : (τ ((sqTerm q₀).eval B₀ u)).re = (1 / 4 : ℝ) * ‖τ.toGNS (u i - u j)‖ ^ 2 := by
    have hsq_eq : (sqTerm q₀).eval B₀ u =
        star ((1 / 2 : ℂ) • (u i - u j)) * ((1 / 2 : ℂ) • (u i - u j)) := by
      have hi_eq : (⟨q₀.1 / n, Nat.div_lt_of_lt_mul (by linarith [q₀.2])⟩ : Fin n) = i :=
        Fin.ext hdiv
      have hj_eq : (⟨q₀.1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := Fin.ext hmod
      dsimp [sqTerm, dTerm]; rw [hi_eq, hj_eq, sub_eq_add_neg]
    rw [hsq_eq, ← norm_toGNS_sq_eq_re, map_smul, norm_smul,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
  rw [hgns_sq] at htr_ge
  nlinarith [norm_nonneg (τ.toGNS (u i - u j))]

private lemma traceTransfer_of_elementarilyEquivalent
    {S : Type u} (hS : 2 ≤ ENat.card S)
    {B₀ : Type v} [CStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    (hAB : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B₀) :
    ∃ (τ : B₀ →ₚ[ℂ] ℂ), τ.IsTracialState ∧
      (∀ φ : B₀ →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ) ∧
      (¬ FiniteDimensional ℂ τ.GNS) ∧
      (∀ (k : ℕ) (x : B₀), ‖x‖ ≤ 1 →
        |(powersReFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ x).re| ≤ 1020 / (k + 1 : ℝ) ∧
        |(powersImFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ x).im| ≤ 1020 / (k + 1 : ℝ)) := by
  obtain ⟨τ, hτ, hlim⟩ := unitTraceCandidate_exists hS hAB
  exact ⟨τ, hτ, fun _ hφ ↦ tracialState_unique_of_powersTransfer hS hAB hτ hlim hφ,
    gns_infinite_of_powersTransfer hS hAB hτ hlim, hlim⟩

/-- Every unital $C^*$-algebra `B₀` elementarily equivalent to the reduced group $C^*$-algebra
`ReducedGroupCStarAlgebra (FreeGroup S)` of a nonabelian free group (`2 ≤ ENat.card S`) admits a
unique tracial state `τ`, and its GNS Hilbert space `τ.GNS` is infinite-dimensional. -/
theorem existsUnique_tracialState_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup
    {S : Type u} (hS : 2 ≤ ENat.card S)
    {B₀ : Type v} [CStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    (hAB : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B₀) :
    ∃ (τ : B₀ →ₚ[ℂ] ℂ),
      τ.IsTracialState ∧
      (∀ φ : B₀ →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ) ∧
      ¬ FiniteDimensional ℂ τ.GNS := by
  obtain ⟨τ, h1, h2, h3, _⟩ := traceTransfer_of_elementarilyEquivalent hS hAB
  exact ⟨τ, h1, h2, h3⟩

end ContinuousLogicUniqueTrace

/-! ### 2. Murray–von Neumann conjugation gap and failure of approximate centrality -/

section MurrayVonNeumannGap

private lemma freeGroup_conj_mem_startsWith_true {S : Type*} [DecidableEq S]
    {s₁ : S} {h : FreeGroup S} (hh1 : h ≠ 1) (hhm : h ∉ FreeGroup.startsWith (s₁, false)) :
    FreeGroup.of s₁ * h * (FreeGroup.of s₁)⁻¹ ∈ FreeGroup.startsWith (s₁, true) := by
  have hhead : h.toWord.head? ≠ some (s₁, false) := by
    intro hheq; exact hhm (FreeGroup.mem_startsWith_iff_head?_eq.mpr hheq)
  have hah : (FreeGroup.of s₁ * h).toWord = (s₁, true) :: h.toWord := by
    rw [FreeGroup.of]; exact FreeGroup.toWord_mk_singleton_mul_of_head?_ne hhead
  have hne_nil : h.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hh1
  obtain ⟨w, t, hwt⟩ := List.exists_cons_of_ne_nil hne_nil
  by_cases hred_last : (FreeGroup.of s₁ * h).toWord.getLast? = some (s₁, true)
  · have hstep : FreeGroup.of s₁ * h * (FreeGroup.of s₁)⁻¹ =
        FreeGroup.mk (((s₁, true) :: h.toWord).dropLast) := by
      have hdrop : (FreeGroup.of s₁ * h).toWord.dropLast ++ [(s₁, true)] =
          (FreeGroup.of s₁ * h).toWord :=
        List.dropLast_append_getLast? (s₁, true) hred_last
      rw [← FreeGroup.mk_toWord (x := FreeGroup.of s₁ * h), ← hdrop, ← FreeGroup.mul_mk,
        mul_assoc, show FreeGroup.mk [(s₁, true)] = FreeGroup.of s₁ from rfl,
        mul_inv_cancel, mul_one, hah]
    have hred_ah : FreeGroup.IsReduced ((s₁, true) :: h.toWord) := by
      rw [← hah]; exact FreeGroup.isReduced_toWord
    have hred_drop : FreeGroup.IsReduced (((s₁, true) :: h.toWord).dropLast) :=
      hred_ah.prefix (List.dropLast_prefix _)
    rw [hstep, hwt, List.dropLast_cons_of_ne_nil (by simp)]
    exact FreeGroup.mk_cons_mem_startsWith (by simpa [hwt] using hred_drop)
  · have hconcat_red : FreeGroup.IsReduced (((s₁, true) :: h.toWord) ++ [(s₁, false)]) := by
      refine List.isChain_append.mpr ⟨hah ▸ FreeGroup.isReduced_toWord, List.IsChain.singleton _,
        ?_⟩
      intro x hx y hy hxy
      rw [hah, Option.mem_def.mp hx] at hred_last
      rw [List.head?_singleton] at hy
      have hy' := Option.some.inj (Option.mem_def.mp hy)
      subst hy'
      cases x with
      | mk x₁ x₂ =>
        cases x₂
        · rfl
        · exact False.elim (hred_last (by simp [show x₁ = s₁ from hxy]))
    have hstep : FreeGroup.of s₁ * h * (FreeGroup.of s₁)⁻¹ =
        FreeGroup.mk (((s₁, true) :: h.toWord) ++ [(s₁, false)]) := by
      rw [← FreeGroup.mk_toWord (x := FreeGroup.of s₁ * h), hah, ← FreeGroup.mul_mk, FreeGroup.of,
        FreeGroup.inv_mk_singleton, Bool.not_true]
    rw [hstep, List.cons_append]
    exact FreeGroup.mk_cons_mem_startsWith hconcat_red

private lemma freeGroup_conj_other_mem_startsWith {S : Type*} [DecidableEq S]
    {s₁ s₂ : S} (hne : s₁ ≠ s₂) {h : FreeGroup S}
    (hh : h ∈ FreeGroup.startsWith (s₁, true) ∪ FreeGroup.startsWith (s₁, false)) :
    FreeGroup.of s₂ * h * (FreeGroup.of s₂)⁻¹ ∈ FreeGroup.startsWith (s₂, true) := by
  have hh1 : h ≠ 1 := by
    rcases hh with ha | ha <;> exact FreeGroup.startsWith.ne_one h ha
  have hnot : h ∉ FreeGroup.startsWith (s₂, false) := by
    intro h2
    rcases hh with h1 | h1 <;>
      exact (Set.disjoint_left.mp ((FreeGroup.startsWith.disjoint_iff_ne).mpr (by simp [hne]))
        h1 h2).elim
  exact freeGroup_conj_mem_startsWith_true hh1 hnot

private noncomputable def conjL2 {Γ : Type*} [Group Γ] (g : Γ) :
    L2Group Γ ≃ₗᵢ[ℂ] L2Group Γ :=
  (leftRegularEquiv g).trans (rightRegularEquiv g)

private lemma conjL2_apply {Γ : Type*} [Group Γ] (g : Γ) (ξ : L2Group Γ) (h : Γ) :
    conjL2 g ξ h = ξ (g⁻¹ * h * g) := by
  dsimp [conjL2]; simp [mul_assoc]

private lemma conjL2_symm_eq {Γ : Type*} [Group Γ] (g : Γ) :
    (conjL2 g).symm = conjL2 g⁻¹ := by
  ext ξ h; simp [conjL2, mul_assoc]

private lemma norm_conjL2_sub_eq_comm_GNS {Γ : Type*} [Group Γ] [DecidableEq Γ] (g : Γ)
    (y : ReducedGroupCStarAlgebra Γ) :
    ‖conjL2 g (ReducedGroupCStarAlgebra.subtype Γ y (lp.single 2 (1 : Γ) (1 : ℂ))) -
        ReducedGroupCStarAlgebra.subtype Γ y (lp.single 2 (1 : Γ) (1 : ℂ))‖ =
      ‖(canonicalReducedGroupTrace Γ).toGNS
        (y * (ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ) -
          (ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ) * y)‖ := by
  let δ₁ : L2Group Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  let ug : ReducedGroupCStarAlgebra Γ := ReducedGroupCStarAlgebra.ofGroup Γ g
  have h1 : conjL2 g (ReducedGroupCStarAlgebra.subtype Γ y δ₁) =
      rightRegularEquiv g (leftRegularEquiv g (ReducedGroupCStarAlgebra.subtype Γ y δ₁)) := rfl
  have h2 : leftRegularEquiv g (ReducedGroupCStarAlgebra.subtype Γ y δ₁) =
      ReducedGroupCStarAlgebra.subtype Γ (ug * y) δ₁ := by
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ReducedGroupCStarAlgebra.subtype_ofGroup, coe_leftRegularUnitary]; rfl
  have h3 : ReducedGroupCStarAlgebra.subtype Γ y δ₁ =
      rightRegularEquiv g (ReducedGroupCStarAlgebra.subtype Γ (y * ug) δ₁) := by
    have hδ : rightRegularEquiv g⁻¹ δ₁ = leftRegularEquiv g δ₁ :=
      (leftRegularEquiv_single_one g).symm
    have hact : ReducedGroupCStarAlgebra.subtype Γ (y * ug) δ₁ =
        ReducedGroupCStarAlgebra.subtype Γ y (leftRegularEquiv g δ₁) := by
      rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ReducedGroupCStarAlgebra.subtype_ofGroup, coe_leftRegularUnitary]; rfl
    rw [hact, ← hδ, commute_rightRegular_apply]; ext k; simp [mul_assoc]
  have heq : conjL2 g (ReducedGroupCStarAlgebra.subtype Γ y δ₁) -
      ReducedGroupCStarAlgebra.subtype Γ y δ₁ =
      rightRegularEquiv g (ReducedGroupCStarAlgebra.subtype Γ (ug * y - y * ug) δ₁) := by
    rw [h1, h2, h3, ← map_sub, map_sub]; ext k; simp
  rw [heq, (rightRegularEquiv g).norm_map, ← norm_toGNS_canonicalReducedGroupTrace,
    ← neg_sub (y * ug) (ug * y), map_neg, norm_neg]

private noncomputable def restrictL2Gap {Γ : Type*} (E : Set Γ) (ξ : L2Group Γ) : L2Group Γ :=
  let _ : DecidablePred (· ∈ E) := Classical.decPred (· ∈ E)
  ⟨fun h ↦ if h ∈ E then ξ h else 0, by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    exact (memℓp_gen_iff hp).mpr <| ((lp.memℓp ξ).summable hp).of_nonneg_of_le
      (fun _ ↦ by positivity) fun h ↦ by by_cases hh : h ∈ E <;> simp [hh]⟩

private lemma restrictL2Gap_apply {Γ : Type*} (E : Set Γ) [DecidablePred (· ∈ E)]
    (ξ : L2Group Γ) (h : Γ) : restrictL2Gap E ξ h = if h ∈ E then ξ h else 0 := by
  dsimp [restrictL2Gap]; by_cases hh : h ∈ E <;> simp [hh]

private lemma norm_restrictL2Gap_sq_eq_tsum {Γ : Type*} (E : Set Γ) [DecidablePred (· ∈ E)]
    (ξ : L2Group Γ) : ‖restrictL2Gap E ξ‖ ^ 2 = ∑' h : Γ, if h ∈ E then ‖ξ h‖ ^ 2 else 0 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [← Real.rpow_two ‖restrictL2Gap E ξ‖, ← h2, lp.norm_rpow_eq_tsum hp, h2]
  exact tsum_congr fun h ↦ by by_cases hh : h ∈ E <;> simp [restrictL2Gap_apply, hh]

private lemma summable_restrictL2Gap_sq {Γ : Type*} (E : Set Γ) [DecidablePred (· ∈ E)]
    (ξ : L2Group Γ) : Summable (fun h : Γ ↦ if h ∈ E then ‖ξ h‖ ^ 2 else 0) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem := (lp.memℓp (restrictL2Gap E ξ)).summable hp
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hmem
  exact hmem.congr fun h ↦ by by_cases hh : h ∈ E <;> simp [restrictL2Gap_apply, hh]

private lemma norm_restrictL2Gap_le_of_conj {Γ : Type*} [Group Γ] (g : Γ) (E F : Set Γ)
    (hmap : ∀ h ∈ E, g * h * g⁻¹ ∈ F) (ξ : L2Group Γ) :
    ‖restrictL2Gap E ((conjL2 g).symm ξ)‖ ≤ ‖restrictL2Gap F ξ‖ := by
  classical
  have hsq : ‖restrictL2Gap E ((conjL2 g).symm ξ)‖ ^ 2 ≤ ‖restrictL2Gap F ξ‖ ^ 2 := by
    rw [norm_restrictL2Gap_sq_eq_tsum, norm_restrictL2Gap_sq_eq_tsum]
    let e : Γ ≃ Γ :=
      { toFun := fun h ↦ g * h * g⁻¹, invFun := fun k ↦ g⁻¹ * k * g,
        left_inv := fun h ↦ by group, right_inv := fun k ↦ by group }
    have hsum1 := summable_restrictL2Gap_sq E ((conjL2 g).symm ξ)
    have hsum2 := summable_restrictL2Gap_sq F ξ
    rw [← e.tsum_eq (fun k : Γ ↦ if k ∈ F then ‖ξ k‖ ^ 2 else 0)]
    refine Summable.tsum_le_tsum (fun h ↦ ?_) hsum1 (e.summable_iff.mpr hsum2)
    have happ : ((conjL2 g).symm ξ) h = ξ (e h) := by
      rw [conjL2_symm_eq, conjL2_apply, inv_inv]; rfl
    rw [happ]; by_cases hh : h ∈ E
    · have hmem : e h ∈ F := hmap h hh; simp [hh, hmem]
    · simp only [hh, ↓reduceIte]; split_ifs <;> positivity
  nlinarith [norm_nonneg (restrictL2Gap E ((conjL2 g).symm ξ)), norm_nonneg (restrictL2Gap F ξ)]

private lemma norm_restrictL2Gap_le_sub {Γ : Type*} [Group Γ] (g : Γ) (E F : Set Γ)
    (hmap : ∀ h ∈ E, g * h * g⁻¹ ∈ F) (ξ : L2Group Γ) :
    ‖restrictL2Gap E ξ‖ ≤ ‖restrictL2Gap F ξ‖ + ‖conjL2 g ξ - ξ‖ := by
  classical
  let η : L2Group Γ := (conjL2 g).symm ξ
  have hsub : restrictL2Gap E ξ - restrictL2Gap E η = restrictL2Gap E (ξ - η) := by
    ext h; simp only [lp.coeFn_sub, Pi.sub_apply, restrictL2Gap_apply]; split_ifs <;> simp
  have hnorm_sub : ‖restrictL2Gap E (ξ - η)‖ ≤ ‖ξ - η‖ := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp ?_
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    refine Summable.tsum_le_tsum (fun h ↦ ?_)
      ((lp.memℓp _).summable hp) ((lp.memℓp _).summable hp)
    by_cases hh : h ∈ E <;> simp [restrictL2Gap_apply, hh]
  have heta : ‖ξ - η‖ = ‖conjL2 g ξ - ξ‖ := by
    rw [← (conjL2 g).norm_map (ξ - η), map_sub, LinearIsometryEquiv.apply_symm_apply,
      norm_sub_rev]
  have htri : ‖restrictL2Gap E ξ‖ ≤
      ‖restrictL2Gap E η‖ + ‖restrictL2Gap E ξ - restrictL2Gap E η‖ := by
    have h := norm_sub_le (restrictL2Gap E η) (restrictL2Gap E η - restrictL2Gap E ξ)
    simpa [sub_sub_cancel, norm_sub_rev] using h
  rw [hsub] at htri; linarith [norm_restrictL2Gap_le_of_conj g E F hmap ξ]

private lemma norm_restrictL2Gap_union_sq {Γ : Type*} (E₁ E₂ : Set Γ) (hdisj : Disjoint E₁ E₂)
    (ξ : L2Group Γ) :
    ‖restrictL2Gap (E₁ ∪ E₂) ξ‖ ^ 2 = ‖restrictL2Gap E₁ ξ‖ ^ 2 + ‖restrictL2Gap E₂ ξ‖ ^ 2 := by
  classical
  have hsum1 := summable_restrictL2Gap_sq E₁ ξ; have hsum2 := summable_restrictL2Gap_sq E₂ ξ
  rw [norm_restrictL2Gap_sq_eq_tsum, norm_restrictL2Gap_sq_eq_tsum, norm_restrictL2Gap_sq_eq_tsum,
    ← Summable.tsum_add hsum1 hsum2]
  refine tsum_congr fun h ↦ ?_
  by_cases h1 : h ∈ E₁ <;> by_cases h2 : h ∈ E₂
  · exact absurd h2 (Set.disjoint_left.mp hdisj h1)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma mvn_real_alg_ineq {α ρ E ε₁ ε₂ : ℝ}
    (hρ0 : 0 ≤ ρ) (hε₁0 : 0 ≤ ε₁) (hε₂0 : 0 ≤ ε₂) (hE0 : 0 ≤ E)
    (h_rho_sq : ρ ^ 2 ≤ 2 * α * ε₁ + ε₁ ^ 2)
    (h_alpha_bound : α ≤ ρ + ε₂) (hb2 : E ≤ ρ + ε₂) :
    E ^ 2 + ρ ^ 2 ≤ 42 * (ε₁ ^ 2 + ε₂ ^ 2) := by
  have h_r_le : ρ ≤ 2 * ε₁ + 2 * ε₂ + (1 / 2 : ℝ) * ρ := by
    by_cases hρ_pos : ρ = 0
    · rw [hρ_pos]; linarith
    · have h1 : ρ ^ 2 ≤ 2 * (ρ + ε₂) * ε₁ + ε₁ ^ 2 := by
        have := mul_le_mul_of_nonneg_right h_alpha_bound (by positivity : 0 ≤ 2 * ε₁); linarith
      have hρ_gt : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ_pos)
      have hprod : 0 ≤ ρ * (4 * ε₁ + 4 * ε₂ - ρ) := by
        nlinarith [sq_nonneg (ρ - 2 * ε₁ - 2 * ε₂), sq_nonneg ε₁, sq_nonneg ε₂]
      by_contra hlt; push Not at hlt
      have : ρ * (4 * ε₁ + 4 * ε₂ - ρ) < 0 := mul_neg_of_pos_of_neg hρ_gt (by linarith)
      linarith
  have h_rho_lin : ρ ≤ 4 * ε₁ + 4 * ε₂ := by linarith
  have h_e_lin : E ≤ 4 * ε₁ + 5 * ε₂ := by linarith
  have h_e_sq : E ^ 2 ≤ (4 * ε₁ + 5 * ε₂) ^ 2 := pow_le_pow_left₀ hE0 h_e_lin 2
  have h_rho_sq2 : ρ ^ 2 ≤ (4 * ε₁ + 4 * ε₂) ^ 2 := pow_le_pow_left₀ hρ0 h_rho_lin 2
  nlinarith [sq_nonneg (ε₁ - ε₂)]

private lemma mvn_conj_gap_l2 {S : Type*} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (ξ : L2Group (FreeGroup S)) (hξ1 : ξ 1 = 0) :
    ‖ξ‖ ^ 2 ≤ 42 * (‖conjL2 (FreeGroup.of s₁) ξ - ξ‖ ^ 2 +
      ‖conjL2 (FreeGroup.of s₂) ξ - ξ‖ ^ 2) := by
  classical
  let Ap : Set (FreeGroup S) := FreeGroup.startsWith (s₁, true)
  let Am : Set (FreeGroup S) := FreeGroup.startsWith (s₁, false)
  let E : Set (FreeGroup S) := Ap ∪ Am; let R : Set (FreeGroup S) := (E ∪ {1})ᶜ
  have hdisj_Ap_Am : Disjoint Ap Am := (FreeGroup.startsWith.disjoint_iff_ne).mpr (by simp)
  have hdisj_E_R : Disjoint E R := Set.disjoint_left.mpr fun h hE hR ↦ hR (Or.inl hE)
  have hdisj_Ap_R : Disjoint Ap R := hdisj_E_R.mono_left Set.subset_union_left
  have hmap_a : ∀ h ∈ Ap ∪ R, FreeGroup.of s₁ * h * (FreeGroup.of s₁)⁻¹ ∈ Ap := by
    rintro h (hAp | hR)
    · exact freeGroup_conj_mem_startsWith_true (FreeGroup.startsWith.ne_one h hAp)
        (Set.disjoint_left.mp hdisj_Ap_Am hAp)
    · exact freeGroup_conj_mem_startsWith_true (fun h1 ↦ hR (Or.inr h1))
        fun hAm ↦ hR (Or.inl (Or.inr hAm))
  have hmap_b : ∀ h ∈ E, FreeGroup.of s₂ * h * (FreeGroup.of s₂)⁻¹ ∈ R := by
    intro h hh; have hBp := freeGroup_conj_other_mem_startsWith hne hh
    rintro ((hAp | hAm) | h1)
    · exact Set.disjoint_left.mp ((FreeGroup.startsWith.disjoint_iff_ne).mpr (by simp [hne.symm]))
        hBp hAp
    · exact Set.disjoint_left.mp ((FreeGroup.startsWith.disjoint_iff_ne).mpr (by simp [hne.symm]))
        hBp hAm
    · exact FreeGroup.startsWith.ne_one _ hBp h1
  have hξ_eq : ‖ξ‖ ^ 2 = ‖restrictL2Gap E ξ‖ ^ 2 + ‖restrictL2Gap R ξ‖ ^ 2 := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hnorm_xi : ‖ξ‖ ^ 2 = ∑' h : FreeGroup S, ‖ξ h‖ ^ 2 := by
      rw [← Real.rpow_two ‖ξ‖, ← h2, lp.norm_rpow_eq_tsum hp, h2]; simp_rw [Real.rpow_two]
    rw [hnorm_xi, norm_restrictL2Gap_sq_eq_tsum, norm_restrictL2Gap_sq_eq_tsum,
      ← Summable.tsum_add (summable_restrictL2Gap_sq E ξ) (summable_restrictL2Gap_sq R ξ)]
    refine tsum_congr fun h ↦ ?_
    by_cases h1 : h = 1
    · subst h1
      have h1E : (1 : FreeGroup S) ∉ E := by
        rintro (hAp | hAm) <;> exact FreeGroup.startsWith.ne_one 1 (by assumption) rfl
      simp [h1E, show (1 : FreeGroup S) ∉ R from fun hR ↦ hR (Or.inr rfl), hξ1]
    · by_cases hE : h ∈ E
      · simp [hE, show h ∉ R from fun hR ↦ hR (Or.inl hE)]
      · simp [hE, show h ∈ R from fun hbad ↦ hbad.elim hE h1]
  have hE_split := norm_restrictL2Gap_union_sq Ap Am hdisj_Ap_Am ξ
  have hAR_split := norm_restrictL2Gap_union_sq Ap R hdisj_Ap_R ξ
  have hb1 := norm_restrictL2Gap_le_sub (FreeGroup.of s₁) (Ap ∪ R) Ap hmap_a ξ
  have hb2 := norm_restrictL2Gap_le_sub (FreeGroup.of s₂) E R hmap_b ξ
  set α := ‖restrictL2Gap Ap ξ‖; set β := ‖restrictL2Gap Am ξ‖
  set ρ := ‖restrictL2Gap R ξ‖; set ε₁ := ‖conjL2 (FreeGroup.of s₁) ξ - ξ‖
  have h_ar_sq : α ^ 2 + ρ ^ 2 ≤ (α + ε₁) ^ 2 := by
    rw [← hAR_split]; exact pow_le_pow_left₀ (norm_nonneg _) hb1 2
  have h_rho_sq : ρ ^ 2 ≤ 2 * α * ε₁ + ε₁ ^ 2 := by linarith
  have h_alpha_le : α ≤ ‖restrictL2Gap E ξ‖ := by
    have h1 : α ^ 2 ≤ ‖restrictL2Gap E ξ‖ ^ 2 := by nlinarith [sq_nonneg β]
    nlinarith [norm_nonneg (restrictL2Gap E ξ)]
  rw [hξ_eq]
  exact mvn_real_alg_ineq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    h_rho_sq (h_alpha_le.trans hb2) hb2

private lemma mvn_trace_ineq_freeGroup {S : Type u} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (y : ReducedGroupCStarAlgebra (FreeGroup S)) :
    let τ := canonicalReducedGroupTrace (FreeGroup S)
    let a := (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (FreeGroup.of s₁) :
      ReducedGroupCStarAlgebra (FreeGroup S))
    let b := (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (FreeGroup.of s₂) :
      ReducedGroupCStarAlgebra (FreeGroup S))
    let d₁ := (1 / 2 : ℂ) • (y * a - a * y)
    let d₂ := (1 / 2 : ℂ) • (y * b - b * y)
    (τ (star y * y)).re - ((τ y).re ^ 2 + (τ y).im ^ 2) ≤
      168 * ((τ (star d₁ * d₁)).re + (τ (star d₂ * d₂)).re) := by
  classical
  intro τ a b d₁ d₂
  let δ₁ : L2Group (FreeGroup S) := lp.single 2 (1 : FreeGroup S) (1 : ℂ)
  let y₀ : ReducedGroupCStarAlgebra (FreeGroup S) :=
    y - τ y • (1 : ReducedGroupCStarAlgebra (FreeGroup S))
  let ξ : L2Group (FreeGroup S) := ReducedGroupCStarAlgebra.subtype (FreeGroup S) y₀ δ₁
  have hξ1 : ξ 1 = 0 := by
    have htr : τ y₀ = 0 := by
      dsimp [τ, y₀]
      rw [map_sub, map_smul, canonicalReducedGroupTrace_one, smul_eq_mul, mul_one, sub_self]
    rw [canonicalReducedGroupTrace_apply] at htr
    have hinner : ⟪δ₁, ξ⟫_ℂ = ξ 1 := by dsimp [δ₁]; rw [lp.inner_single_left]; simp
    exact hinner.symm.trans htr
  have hlhs : ‖ξ‖ ^ 2 = (τ (star y * y)).re - ((τ y).re ^ 2 + (τ y).im ^ 2) := by
    have hnorm_y₀ : ‖ξ‖ ^ 2 = (τ (star y₀ * y₀)).re := by
      dsimp [ξ]; rw [← norm_toGNS_canonicalReducedGroupTrace, norm_toGNS_sq_eq_re]
    have hstar_y₀ : star y₀ * y₀ = star y * y - star (τ y) • y - τ y • star y +
        (star (τ y) * τ y) • (1 : ReducedGroupCStarAlgebra (FreeGroup S)) := by
      dsimp [y₀]; rw [star_sub, star_smul, star_one]; noncomm_ring
      simp [smul_smul, mul_comm]
    have hτ_star : τ (star y) = star (τ y) := by
      dsimp [τ]; rw [canonicalReducedGroupTrace_apply, canonicalReducedGroupTrace_apply,
        map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      exact (inner_conj_symm _ _).symm
    rw [hnorm_y₀, hstar_y₀, map_add, map_sub, map_sub, map_smul, map_smul, map_smul,
      canonicalReducedGroupTrace_one, hτ_star]
    simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hcomm1 : y₀ * a - a * y₀ = (2 : ℂ) • d₁ := by
    dsimp [y₀, d₁]; rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      sub_sub_sub_cancel_right, smul_smul]; norm_num
  have hcomm2 : y₀ * b - b * y₀ = (2 : ℂ) • d₂ := by
    dsimp [y₀, d₂]; rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      sub_sub_sub_cancel_right, smul_smul]; norm_num
  have h1 : ‖conjL2 (FreeGroup.of s₁) ξ - ξ‖ ^ 2 = 4 * (τ (star d₁ * d₁)).re := by
    dsimp [ξ, τ]; rw [norm_conjL2_sub_eq_comm_GNS, hcomm1, map_smul, norm_smul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow, ← norm_toGNS_sq_eq_re]; norm_num
  have h2 : ‖conjL2 (FreeGroup.of s₂) ξ - ξ‖ ^ 2 = 4 * (τ (star d₂ * d₂)).re := by
    dsimp [ξ, τ]; rw [norm_conjL2_sub_eq_comm_GNS, hcomm2, map_smul, norm_smul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow, ← norm_toGNS_sq_eq_re]; norm_num
  have hgap := mvn_conj_gap_l2 hne ξ hξ1; rw [hlhs, h1, h2] at hgap; linarith

private lemma norm_mvn_comm_half_le_one {D : Type*} [CStarAlgebra D] (a b : D)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖(1 / 2 : ℂ) • (a * b - b * a)‖ ≤ 1 := by
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have h1 : ‖a * b‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h2 : ‖b * a‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_mul hb ha (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  linarith [norm_sub_le (a * b) (b * a)]

private lemma mvn_term_norms_le_one {D : Type*} [CStarAlgebra D] (ρ : Fin 3 → D)
    (hρ : ∀ i, ‖ρ i‖ ≤ 1) :
    let y : CStarTerm 3 := .var 0
    let x₁ : CStarTerm 3 := .var 1
    let x₂ : CStarTerm 3 := .var 2
    let d₁ : CStarTerm 3 := .smul (1 / 2 : ℂ) (.add (.mul y x₁) (.neg (.mul x₁ y)))
    let d₂ : CStarTerm 3 := .smul (1 / 2 : ℂ) (.add (.mul y x₂) (.neg (.mul x₂ y)))
    ‖(.mul (.star y) y : CStarTerm 3).eval D ρ‖ ≤ 1 ∧
      ‖y.eval D ρ‖ ≤ 1 ∧
      ‖(.mul (.star d₁) d₁ : CStarTerm 3).eval D ρ‖ ≤ 1 ∧
      ‖(.mul (.star d₂) d₂ : CStarTerm 3).eval D ρ‖ ≤ 1 := by
  refine ⟨?_, hρ 0, ?_, ?_⟩
  · dsimp; rw [CStarRing.norm_star_mul_self]; nlinarith [hρ 0, norm_nonneg (ρ 0)]
  · dsimp; rw [CStarRing.norm_star_mul_self, ← sub_eq_add_neg]
    have h := norm_mvn_comm_half_le_one (ρ 0) (ρ 1) (hρ 0) (hρ 1)
    nlinarith [norm_nonneg ((1 / 2 : ℂ) • (ρ 0 * ρ 1 - ρ 1 * ρ 0))]
  · dsimp; rw [CStarRing.norm_star_mul_self, ← sub_eq_add_neg]
    have h := norm_mvn_comm_half_le_one (ρ 0) (ρ 2) (hρ 0) (hρ 2)
    nlinarith [norm_nonneg ((1 / 2 : ℂ) • (ρ 0 * ρ 2 - ρ 2 * ρ 0))]

private lemma mvn_re_sq_bound (v t e : ℝ) (ht : |t| ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (he : |v - t| ≤ e) : v ^ 2 ≤ t ^ 2 + 3 * e := by
  have htri : |v + t| ≤ 2 * |t| + |v - t| := by
    rw [show v + t = 2 * t + (v - t) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hsum : |v + t| ≤ 3 := by linarith
  have hab : (v - t) * (v + t) ≤ 3 * e := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul he hsum (abs_nonneg _) he0).trans (by rw [mul_comm])
  linarith

private lemma mvn_re_sq_sub_bound (v t e : ℝ) (ht : |t| ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (he : |v - t| ≤ e) : t ^ 2 - v ^ 2 ≤ 3 * e := by
  have htri : |t + v| ≤ 2 * |t| + |v - t| := by
    rw [show t + v = 2 * t + (v - t) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hsum : |t + v| ≤ 3 := by linarith
  have hab : (t - v) * (t + v) ≤ 3 * e := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul he hsum (abs_nonneg _) he0).trans (by rw [mul_comm])
  linarith

private lemma mvn_fg_gap_extract (tbb tre tim td1 td2 w0 v1 v2 w3 w4 e : ℝ)
    (he : e ≤ 1 / 1960000) (hgap : tbb - (tre ^ 2 + tim ^ 2) ≤ 168 * (td1 + td2))
    (h0 : w0 ≤ tbb + e) (h1 : tre ^ 2 - v1 ^ 2 ≤ 3 * e)
    (h2 : tim ^ 2 - v2 ^ 2 ≤ 3 * e) (h3 : td1 - e ≤ w3) (h4 : td2 - e ≤ w4) :
    w0 - (v1 ^ 2 + v2 ^ 2) - 168 * (w3 + w4) ≤ 1 / 1000 := by
  linarith

private lemma mvn_b0_gap_extract (tbb tre tim td1 td2 w0 v1 v2 w3 w4 eB : ℝ)
    (heB : eB ≤ 1 / 900000) (h0 : tbb - eB ≤ w0) (h1 : v1 ^ 2 ≤ tre ^ 2 + 3 * eB)
    (h2 : v2 ^ 2 ≤ tim ^ 2 + 3 * eB) (h3 : w3 ≤ td1 + eB) (h4 : w4 ≤ td2 + eB)
    (hbd : w0 - (v1 ^ 2 + v2 ^ 2) - 168 * (w3 + w4) < 1 / 500) :
    tbb - (tre ^ 2 + tim ^ 2) ≤ 168 * (td1 + td2) + 1 / 100 := by
  linarith

private lemma mvn_gns_gap_contradiction {gn btr d1 d2 : ℝ}
    (hraw : gn ^ 2 - btr ^ 2 ≤ 168 * ((1 / 4 : ℝ) * d1 ^ 2 + (1 / 4 : ℝ) * d2 ^ 2) + 1 / 100)
    (hgns : (99 / 100 : ℝ) ^ 2 < gn ^ 2) (htr : btr ^ 2 < (1 / 100 : ℝ) ^ 2)
    (hd1 : d1 ^ 2 < (1 / 100 : ℝ) ^ 2) (hd2 : d2 ^ 2 < (1 / 100 : ℝ) ^ 2) : False := by
  linarith

private noncomputable def mvnCommHalf (i : Fin 3) : CStarTerm 3 :=
  .smul (1 / 2 : ℂ) (.add (.mul (.var 0) (.var i)) (.neg (.mul (.var i) (.var 0))))

@[irreducible]
private noncomputable def mvnBodyFormula (m : ℕ) : CStarFormula 3 :=
  CStarFormula.connective
    (fun v : Fin 5 → ℝ ↦ v 0 - (v 1 ^ 2 + v 2 ^ 2) - 168 * (v 3 + v 4)) (by fun_prop)
    ![powersReOf m (.mul (.star (.var 0)) (.var 0)),
      powersReOf m (.var 0),
      powersImOf m (.var 0),
      powersReOf m (.mul (.star (mvnCommHalf 1)) (mvnCommHalf 1)),
      powersReOf m (.mul (.star (mvnCommHalf 2)) (mvnCommHalf 2))]

private lemma mvnBodyFormula_eval {D : Type*} [CStarAlgebra D] (m : ℕ) (ρ : Fin 3 → D) :
    (mvnBodyFormula m).eval D ρ =
      (powersReFormula m).eval D ![star (ρ 0) * ρ 0] -
        ((powersReFormula m).eval D ![ρ 0] ^ 2 + (powersImFormula m).eval D ![ρ 0] ^ 2) -
        168 * ((powersReFormula m).eval D ![star ((1 / 2 : ℂ) • (ρ 0 * ρ 1 - ρ 1 * ρ 0)) *
            ((1 / 2 : ℂ) • (ρ 0 * ρ 1 - ρ 1 * ρ 0))] +
          (powersReFormula m).eval D ![star ((1 / 2 : ℂ) • (ρ 0 * ρ 2 - ρ 2 * ρ 0)) *
            ((1 / 2 : ℂ) • (ρ 0 * ρ 2 - ρ 2 * ρ 0))]) := by
  have hd1 : (CStarTerm.mul (.star (mvnCommHalf 1)) (mvnCommHalf 1)).eval D ρ =
      star ((1 / 2 : ℂ) • (ρ 0 * ρ 1 - ρ 1 * ρ 0)) *
        ((1 / 2 : ℂ) • (ρ 0 * ρ 1 - ρ 1 * ρ 0)) := by
    simp [mvnCommHalf, sub_eq_add_neg]
  have hd2 : (CStarTerm.mul (.star (mvnCommHalf 2)) (mvnCommHalf 2)).eval D ρ =
      star ((1 / 2 : ℂ) • (ρ 0 * ρ 2 - ρ 2 * ρ 0)) *
        ((1 / 2 : ℂ) • (ρ 0 * ρ 2 - ρ 2 * ρ 0)) := by
    simp [mvnCommHalf, sub_eq_add_neg]
  rw [mvnBodyFormula, CStarFormula.eval_connective]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [(powersReImOf_eval_eq D m (.mul (.star (.var 0)) (.var 0)) ρ).1,
    (powersReImOf_eval_eq D m (.var 0) ρ).1,
    (powersReImOf_eval_eq D m (.var 0) ρ).2,
    (powersReImOf_eval_eq D m (.mul (.star (mvnCommHalf 1)) (mvnCommHalf 1)) ρ).1,
    (powersReImOf_eval_eq D m (.mul (.star (mvnCommHalf 2)) (mvnCommHalf 2)) ρ).1,
    hd1, hd2]
  simp only [CStarTerm.eval_mul, CStarTerm.eval_star, CStarTerm.eval_var]

private lemma mvnBody_eval_freeGroup_le {S : Type u} (hS : 2 ≤ ENat.card S)
    {s₁ s₂ : S} (hne : s₁ ≠ s₂) (K : ℕ) (hK : (1000000000 : ℝ) ≤ K + 1)
    (y : ReducedGroupCStarAlgebra (FreeGroup S)) (hy : ‖y‖ ≤ 1) :
    let a : ReducedGroupCStarAlgebra (FreeGroup S) :=
      ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (FreeGroup.of s₁)
    let b : ReducedGroupCStarAlgebra (FreeGroup S) :=
      ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (FreeGroup.of s₂)
    (mvnBodyFormula ((K + 1) ^ 2)).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![y, a, b] ≤
      1 / 1000 := by
  classical
  intro a b
  let m : ℕ := (K + 1) ^ 2
  let ρA : Fin 3 → ReducedGroupCStarAlgebra (FreeGroup S) := ![y, a, b]
  have hρA : ∀ i, ‖ρA i‖ ≤ 1 := fun i ↦ by
    fin_cases i
    · exact hy
    · exact norm_unitary_le_one (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (FreeGroup.of s₁))
    · exact norm_unitary_le_one (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (FreeGroup.of s₂))
  have hnorms := mvn_term_norms_le_one ρA hρA
  have hsqrt_K : Real.sqrt (m : ℕ) = (K + 1 : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one]
  have hm1 : 1 ≤ m := Nat.one_le_pow 2 (K + 1) (Nat.succ_pos K)
  let τ := canonicalReducedGroupTrace (FreeGroup S)
  let d₁ : ReducedGroupCStarAlgebra (FreeGroup S) := (1 / 2 : ℂ) • (y * a - a * y)
  let d₂ : ReducedGroupCStarAlgebra (FreeGroup S) := (1 / 2 : ℂ) • (y * b - b * y)
  have h0 := powersReIm_eval_freeGroup_abs hS hm1 (star y * y) hnorms.1
  have h1 := powersReIm_eval_freeGroup_abs hS hm1 y hnorms.2.1
  have h3 := powersReIm_eval_freeGroup_abs hS hm1 (star d₁ * d₁) (by
    simpa [ρA, sub_eq_add_neg, d₁] using hnorms.2.2.1)
  have h4 := powersReIm_eval_freeGroup_abs hS hm1 (star d₂ * d₂) (by
    simpa [ρA, sub_eq_add_neg, d₂] using hnorms.2.2.2)
  rw [hsqrt_K] at h0 h1 h3 h4
  set e : ℝ := 510 / (K + 1 : ℝ)
  have he0 : 0 ≤ e := by positivity
  have he_le : e ≤ 1 / 1960000 := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 510) (by norm_num) hK
    linarith
  have he1 : e ≤ 1 := he_le.trans (by norm_num)
  set v₀ := (powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![star y * y]
  set r₁ := (powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![y]
  set r₂ := (powersImFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![y]
  set v₃ := (powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![star d₁ * d₁]
  set v₄ := (powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![star d₂ * d₂]
  have hτ_bd : ‖τ y‖ ≤ 1 :=
    (norm_apply_le_of_isTracialState (isTracialState_canonicalReducedGroupTrace _) y).trans hy
  have hre_bd : |(τ y).re| ≤ 1 := (Complex.abs_re_le_norm (τ y)).trans hτ_bd
  have him_bd : |(τ y).im| ≤ 1 := (Complex.abs_im_le_norm (τ y)).trans hτ_bd
  have hsq1 : (τ y).re ^ 2 - r₁ ^ 2 ≤ 3 * e :=
    mvn_re_sq_sub_bound r₁ (τ y).re e hre_bd he0 he1 h1.1
  have hsq2 : (τ y).im ^ 2 - r₂ ^ 2 ≤ 3 * e :=
    mvn_re_sq_sub_bound r₂ (τ y).im e him_bd he0 he1 h1.2
  have h0_le : v₀ ≤ (τ (star y * y)).re + e := by linarith [(abs_le.mp h0.1).2]
  have h3_ge : (τ (star d₁ * d₁)).re - e ≤ v₃ := by linarith [(abs_le.mp h3.1).1]
  have h4_ge : (τ (star d₂ * d₂)).re - e ≤ v₄ := by linarith [(abs_le.mp h4.1).1]
  have hgap := mvn_trace_ineq_freeGroup hne y
  rw [mvnBodyFormula_eval]
  dsimp only [ρA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact mvn_fg_gap_extract (τ (star y * y)).re (τ y).re (τ y).im
    (τ (star d₁ * d₁)).re (τ (star d₂ * d₂)).re v₀ r₁ r₂ v₃ v₄ e
    he_le hgap h0_le hsq1 hsq2 h3_ge h4_ge

@[irreducible]
private noncomputable def mvnSentence (m : ℕ) : CStarSentence :=
  sInfMany₀ 2 (CStarFormula.sSup (mvnBodyFormula m))

private lemma mvnSentence_eval_freeGroup_lt {S : Type u} (hS : 2 ≤ ENat.card S)
    {s₁ s₂ : S} (hne : s₁ ≠ s₂) (K : ℕ) (hK : (1000000000 : ℝ) ≤ K + 1) :
    (mvnSentence ((K + 1) ^ 2)).eval (ReducedGroupCStarAlgebra (FreeGroup S)) < 1 / 500 := by
  let aA : ReducedGroupCStarAlgebra (FreeGroup S) :=
    ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (FreeGroup.of s₁)
  let bA : ReducedGroupCStarAlgebra (FreeGroup S) :=
    ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (FreeGroup.of s₂)
  have hle : (mvnSentence ((K + 1) ^ 2)).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ≤
      1 / 1000 := by
    rw [mvnSentence]
    refine sInfMany₀_eval_le (CStarFormula.sSup (mvnBodyFormula ((K + 1) ^ 2))) (u := ![aA, bA])
      (fun r ↦ by fin_cases r <;> exact norm_unitary_le_one _) ?_
    rw [CStarFormula.eval_sSup]
    refine csSup_le (CStarFormula.image_unitBall_nonempty _ _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    have hcons : Fin.cons y ![aA, bA] = ![y, aA, bA] := by ext i; fin_cases i <;> rfl
    rw [hcons]; exact mvnBody_eval_freeGroup_le hS hne K hK y hy
  linarith

private lemma mvn_b0_extract_of_lt {B₀ : Type v} [CStarAlgebra B₀] [PartialOrder B₀]
    [StarOrderedRing B₀] (τ : B₀ →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState)
    (hlim : ∀ (k : ℕ) (x : B₀), ‖x‖ ≤ 1 →
      |(powersReFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ x).re| ≤ 1020 / (k + 1 : ℝ) ∧
      |(powersImFormula ((k + 1) ^ 2)).eval B₀ ![x] - (τ x).im| ≤ 1020 / (k + 1 : ℝ))
    (K : ℕ) (hK : (1000000000 : ℝ) ≤ K + 1)
    {u : Fin 2 → B₀} (hu_norm : ∀ r, ‖u r‖ ≤ 1)
    (hu_lt : (CStarFormula.sSup (mvnBodyFormula ((K + 1) ^ 2))).eval B₀ u < 1 / 500)
    (b : B₀) (hb : ‖b‖ ≤ 1) :
    ‖τ.toGNS b‖ ^ 2 - ‖τ b‖ ^ 2 ≤
      168 * ((1 / 4 : ℝ) * ‖τ.toGNS (b * u 0 - u 0 * b)‖ ^ 2 +
        (1 / 4 : ℝ) * ‖τ.toGNS (b * u 1 - u 1 * b)‖ ^ 2) + 1 / 100 := by
  let m : ℕ := (K + 1) ^ 2; let x₁ : B₀ := u 0; let x₂ : B₀ := u 1
  have hbd_b : (mvnBodyFormula m).eval B₀ (Fin.cons b u) < 1 / 500 :=
    (le_csSup ((mvnBodyFormula m).bddAbove_image_unitBall B₀ hu_norm) ⟨b, hb, rfl⟩).trans_lt
      (by simpa only [CStarFormula.eval_sSup] using hu_lt)
  rw [mvnBodyFormula_eval] at hbd_b
  have hbb_le : ‖star b * b‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]; nlinarith [hb, norm_nonneg b]
  have hd1_le : ‖star ((1 / 2 : ℂ) • (b * x₁ - x₁ * b)) *
      ((1 / 2 : ℂ) • (b * x₁ - x₁ * b))‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    have h := norm_mvn_comm_half_le_one b x₁ hb (hu_norm 0)
    nlinarith [norm_nonneg ((1 / 2 : ℂ) • (b * x₁ - x₁ * b))]
  have hd2_le : ‖star ((1 / 2 : ℂ) • (b * x₂ - x₂ * b)) *
      ((1 / 2 : ℂ) • (b * x₂ - x₂ * b))‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    have h := norm_mvn_comm_half_le_one b x₂ hb (hu_norm 1)
    nlinarith [norm_nonneg ((1 / 2 : ℂ) • (b * x₂ - x₂ * b))]
  have herr0 := (hlim K (star b * b) hbb_le).1
  have herr1 := (hlim K b hb).1
  have herr2 := (hlim K b hb).2
  have herr3 := (hlim K _ hd1_le).1
  have herr4 := (hlim K _ hd2_le).1
  set εB : ℝ := 1020 / (K + 1 : ℝ)
  have hεB0 : 0 ≤ εB := by positivity
  have hεB_le : εB ≤ 1 / 900000 := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1020) (by norm_num) hK
    linarith
  have hεB1 : εB ≤ 1 := hεB_le.trans (by norm_num)
  have hτb_bd : ‖τ b‖ ≤ 1 := (norm_apply_le_of_isTracialState hτ b).trans hb
  have hv₁_sq := mvn_re_sq_bound _ (τ b).re εB
    ((Complex.abs_re_le_norm (τ b)).trans hτb_bd) hεB0 hεB1 herr1
  have hv₂_sq := mvn_re_sq_bound _ (τ b).im εB
    ((Complex.abs_im_le_norm (τ b)).trans hτb_bd) hεB0 hεB1 herr2
  have h0_ge : (τ (star b * b)).re - εB ≤ (powersReFormula m).eval B₀ ![star b * b] := by
    linarith [(abs_le.mp herr0).1]
  have h3_le : (powersReFormula m).eval B₀ ![star ((1 / 2 : ℂ) • (b * x₁ - x₁ * b)) *
      ((1 / 2 : ℂ) • (b * x₁ - x₁ * b))] ≤
      (τ (star ((1 / 2 : ℂ) • (b * x₁ - x₁ * b)) * ((1 / 2 : ℂ) • (b * x₁ - x₁ * b)))).re +
        εB := by linarith [(abs_le.mp herr3).2]
  have h4_le : (powersReFormula m).eval B₀ ![star ((1 / 2 : ℂ) • (b * x₂ - x₂ * b)) *
      ((1 / 2 : ℂ) • (b * x₂ - x₂ * b))] ≤
      (τ (star ((1 / 2 : ℂ) • (b * x₂ - x₂ * b)) * ((1 / 2 : ℂ) • (b * x₂ - x₂ * b)))).re +
        εB := by linarith [(abs_le.mp herr4).2]
  change (powersReFormula m).eval B₀ ![star b * b] -
    ((powersReFormula m).eval B₀ ![b] ^ 2 + (powersImFormula m).eval B₀ ![b] ^ 2) -
    168 * ((powersReFormula m).eval B₀ ![star ((1 / 2 : ℂ) • (b * x₁ - x₁ * b)) *
        ((1 / 2 : ℂ) • (b * x₁ - x₁ * b))] +
      (powersReFormula m).eval B₀ ![star ((1 / 2 : ℂ) • (b * x₂ - x₂ * b)) *
        ((1 / 2 : ℂ) • (b * x₂ - x₂ * b))]) < 1 / 500 at hbd_b
  have hraw := mvn_b0_gap_extract (τ (star b * b)).re (τ b).re (τ b).im
    (τ (star ((1 / 2 : ℂ) • (b * x₁ - x₁ * b)) * ((1 / 2 : ℂ) • (b * x₁ - x₁ * b)))).re
    (τ (star ((1 / 2 : ℂ) • (b * x₂ - x₂ * b)) * ((1 / 2 : ℂ) • (b * x₂ - x₂ * b)))).re
    _ _ _ _ _ εB hεB_le h0_ge hv₁_sq hv₂_sq h3_le h4_le hbd_b
  have h_tau_bb : (τ (star b * b)).re = ‖τ.toGNS b‖ ^ 2 := (norm_toGNS_sq_eq_re τ b).symm
  have h_tau_c : (τ b).re ^ 2 + (τ b).im ^ 2 = ‖τ b‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h_d1 : (τ (star ((1 / 2 : ℂ) • (b * x₁ - x₁ * b)) *
      ((1 / 2 : ℂ) • (b * x₁ - x₁ * b)))).re = (1 / 4 : ℝ) * ‖τ.toGNS (b * x₁ - x₁ * b)‖ ^ 2 := by
    rw [← norm_toGNS_sq_eq_re, map_smul, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
  have h_d2 : (τ (star ((1 / 2 : ℂ) • (b * x₂ - x₂ * b)) *
      ((1 / 2 : ℂ) • (b * x₂ - x₂ * b)))).re = (1 / 4 : ℝ) * ‖τ.toGNS (b * x₂ - x₂ * b)‖ ^ 2 := by
    rw [← norm_toGNS_sq_eq_re, map_smul, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
  rwa [h_tau_bb, h_tau_c, h_d1, h_d2] at hraw

/-- Failure of approximately central unit-ball contractions in every unital $C^*$-algebra `B₀`
elementarily equivalent to `ReducedGroupCStarAlgebra (FreeGroup S)` (`2 ≤ ENat.card S`):
there exist a unique tracial state `τ` with infinite-dimensional GNS Hilbert space `τ.GNS`,
a finite subset `F : Finset B₀`, and `ε > 0` such that any contraction `b` with
`1 - ε < ‖τ.toGNS b‖` and `‖τ b‖ < ε` satisfies `ε ≤ ‖τ.toGNS (b * x - x * b)‖` for some
`x ∈ F`. -/
theorem not_approxCentral_contraction_of_elementarilyEquivalent_reducedGroupCStarAlgebra_freeGroup
    {S : Type u} (hS : 2 ≤ ENat.card S)
    {B₀ : Type v} [CStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    (hAB : ElementarilyEquivalent (ReducedGroupCStarAlgebra (FreeGroup S)) B₀) :
    ∃ (τ : B₀ →ₚ[ℂ] ℂ),
      τ.IsTracialState ∧
      (∀ φ : B₀ →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ) ∧
      (¬ FiniteDimensional ℂ τ.GNS) ∧
      ∃ (F : Finset B₀) (ε : ℝ), 0 < ε ∧
        ∀ b : B₀, ‖b‖ ≤ 1 → 1 - ε < ‖τ.toGNS b‖ → ‖τ b‖ < ε →
          ∃ x ∈ F, ε ≤ ‖τ.toGNS (b * x - x * b)‖ := by
  classical
  obtain ⟨τ, hτ, huniq, hinf, hlim⟩ := traceTransfer_of_elementarilyEquivalent hS hAB
  obtain ⟨s₁, s₂, _, hne, _, _, _, _⟩ := exists_freeGenerators_of_two_le_card hS
  let K : ℕ := 1000000000
  have hB_eval : (mvnSentence ((K + 1) ^ 2)).eval B₀ < 1 / 500 :=
    (elementarilyEquivalent_iff.mp hAB _) ▸ mvnSentence_eval_freeGroup_lt hS hne K (by norm_num)
  rw [mvnSentence] at hB_eval
  obtain ⟨u, hu_norm, hu_lt⟩ := exists_of_sInfMany₀_eval_lt _ hB_eval
  refine ⟨τ, hτ, huniq, hinf, {u 0, u 1}, 1 / 100, by norm_num, fun b hb hbgns hbtr ↦ ?_⟩
  have hraw := mvn_b0_extract_of_lt τ hτ hlim K (by norm_num) hu_norm hu_lt b hb
  have hgns_lb : (99 / 100 : ℝ) ^ 2 < ‖τ.toGNS b‖ ^ 2 := by nlinarith
  have htr_ub : ‖τ b‖ ^ 2 < (1 / 100 : ℝ) ^ 2 := by nlinarith [norm_nonneg (τ b)]
  by_contra hcon; push Not at hcon
  have h1 : ‖τ.toGNS (b * u 0 - u 0 * b)‖ < 1 / 100 := hcon (u 0) (Finset.mem_insert_self _ _)
  have h2 : ‖τ.toGNS (b * u 1 - u 1 * b)‖ < 1 / 100 :=
    hcon (u 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact mvn_gns_gap_contradiction hraw hgns_lb htr_ub
    (by nlinarith [norm_nonneg (τ.toGNS (b * u 0 - u 0 * b))])
    (by nlinarith [norm_nonneg (τ.toGNS (b * u 1 - u 1 * b))])

end MurrayVonNeumannGap

end CStarAlgebra
