/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.CampanatoSpaces

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomEquivalence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Fefferman–Stein–Campanato Duality `(H^{p, ∞, s}_{at}(ℤ^n))^* ≃ L_{p, s}(ℤ^n) / 𝒫_s`

Fefferman–Stein–Campanato continuous linear duality identifying `DiscreteHardyDual n p s` with
`L_{p, s}(ℤ^n) / 𝒫_s` (`1 ≤ n`, `0 < p ≤ 1`, `discreteHardyOrder n p ≤ s`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.stepCube`, `PaperLib.BozaCarroDiscreteHardy.cubeChain`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoCutoff`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoLinearFunctional`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoPairing`,
  `PaperLib.BozaCarroDiscreteHardy.discreteDualCampanatoRep`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoEquivHardyDual`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoEquivStrongDual`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.norm_sum_mul_atom_le_discreteCampanatoNorm`,
  `PaperLib.BozaCarroDiscreteHardy.exists_cubeChain_props`,
  `PaperLib.BozaCarroDiscreteHardy.exists_norm_atomSpanPairingAux_le`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoENorm_discreteDualCampanatoRep_le`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoEquivHardyDual_apply`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoEquivHardyDual_mk_ofAtom`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoEquivHardyDual_symm_apply`,
  `PaperLib.BozaCarroDiscreteHardy.norm_discreteCampanatoEquivHardyDual_le`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
* C. Fefferman and E. M. Stein, *`H^p` spaces of several variables*, Acta Math. **129** (1972),
  137–193.
* S. Campanato, *Proprietà di una famiglia di spazi funzionali*, Ann. Scuola Norm. Sup. Pisa Cl.
  Sci. (3) **18** (1964), 137–160.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### Fefferman–Stein–Campanato Duality `(H^{p, ∞, s}_{at}(ℤ^n))^* ≃ L_{p, s}(ℤ^n) / 𝒫_s` -/

section CampanatoDuality

/-- Pairing a sequence `b ∈ L_{p, s}(ℤ^n)` with a `(p, ∞, s)`-atom is bounded by `‖b‖_{L_{p,s}}`. -/
theorem norm_sum_mul_atom_le_discreteCampanatoNorm {n : ℕ} {p : ℝ} {s : ℕ}
    {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCampanato n p s b)
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p ∞ s Q a) :
    ‖∑ j ∈ Q, b j * a j‖ ≤ discreteCampanatoNorm n p s b := by
  obtain ⟨a₀, L, hL, rfl⟩ := (isDiscreteCube_def Q).mp ha.isDiscreteCube
  have hsub : ∑ j ∈ discreteCube a₀ L, b j * a j =
      ∑ j ∈ discreteCube a₀ L, (b j - discreteCubePolyProj a₀ L s b j) * a j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [ha.sum_of_isPolyOfDeg_eq_zero le_rfl (isPolyOfDeg_discreteCubePolyProj a₀ L s b), sub_zero]
  rw [hsub]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)).trans
    (by rw [← Finset.sum_mul,
      mul_comm]; exact discreteCampanatoOsc_le_discreteCampanatoNorm hb a₀ hL)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ha.norm_le_card_top j) (norm_nonneg _)

/-- Single doubling step of a cube inside `(aH, LH)`, clamping side length at `LH`. -/
@[expose] def stepCube {n : ℕ} (aH : Fin n → ℤ) (LH : ℕ) (p : (Fin n → ℤ) × ℕ) :
    (Fin n → ℤ) × ℕ :=
  let L' := min (2 * p.2) LH
  (fun l ↦ max (aH l) (p.1 l + (p.2 : ℤ) - (L' : ℤ)), L')

/-- Iterated cube-doubling chain from `(a, L)` toward `(aH, LH)`. -/
@[expose] def cubeChain {n : ℕ} (aH : Fin n → ℤ) (LH : ℕ) (a : Fin n → ℤ) (L : ℕ) :
    ℕ → (Fin n → ℤ) × ℕ
  | 0 => (a, L)
  | m + 1 => stepCube aH LH (cubeChain aH LH a L m)

@[simp] theorem cubeChain_zero {n : ℕ} (aH : Fin n → ℤ) (LH : ℕ) (a : Fin n → ℤ) (L : ℕ) :
    cubeChain aH LH a L 0 = (a, L) := rfl

@[simp] theorem cubeChain_succ {n : ℕ} (aH : Fin n → ℤ) (LH : ℕ) (a : Fin n → ℤ) (L : ℕ)
    (m : ℕ) :
    cubeChain aH LH a L (m + 1) = stepCube aH LH (cubeChain aH LH a L m) := rfl

private lemma discreteCube_subset_bounds {n : ℕ} {a aH : Fin n → ℤ} {L LH : ℕ} (hL : 1 ≤ L)
    (hsub : discreteCube a L ⊆ discreteCube aH LH) (l : Fin n) :
    aH l ≤ a l ∧ a l + (L : ℤ) ≤ aH l + (LH : ℤ) := by
  have h1 := (mem_discreteCube.mp (hsub (mem_discreteCube.mpr fun _ ↦ ⟨le_rfl, by omega⟩))) l
  let u := Function.update a l (a l + (L : ℤ) - 1)
  have hu : u ∈ discreteCube a L := mem_discreteCube.mpr fun i ↦ by
    dsimp only [u]; by_cases hi : i = l <;> simp [hi] <;> omega
  have h2 := (mem_discreteCube.mp (hsub hu)) l
  simp only [u, Function.update_self] at h2; omega

private lemma stepCube_props {n : ℕ} {aH : Fin n → ℤ} {LH : ℕ} {p : (Fin n → ℤ) × ℕ}
    (hc : ∀ l : Fin n, aH l ≤ p.1 l ∧ p.1 l + (p.2 : ℤ) ≤ aH l + (LH : ℤ))
    (hp1 : 1 ≤ p.2) (hpH : p.2 ≤ LH) :
    let q := stepCube aH LH p
    (∀ l : Fin n, aH l ≤ q.1 l ∧ q.1 l + (q.2 : ℤ) ≤ aH l + (LH : ℤ)) ∧
    discreteCube p.1 p.2 ⊆ discreteCube q.1 q.2 ∧
    discreteCube q.1 q.2 ⊆ discreteCube aH LH ∧
    1 ≤ q.2 ∧ q.2 ≤ LH ∧ p.2 ≤ q.2 ∧ q.2 ≤ 2 * p.2 ∧
    (LH ≤ 2 * p.2 → q = (aH, LH)) := by
  dsimp only; refine ⟨fun l ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, ?_, ?_, ?_, fun h ↦ ?_⟩
  · have := hc l; dsimp only [stepCube]; omega
  · rw [mem_discreteCube] at hj ⊢; intro l; have := hj l; have := hc l; dsimp only [stepCube]; omega
  · rw [mem_discreteCube] at hj ⊢; intro l
    have hjl := hj l; have hcl := hc l; dsimp only [stepCube] at hjl; omega
  · dsimp only [stepCube]; omega
  · dsimp only [stepCube]; omega
  · dsimp only [stepCube]; omega
  · dsimp only [stepCube]; omega
  · dsimp only [stepCube]; rw [min_eq_right h]; ext l
    · exact max_eq_left (by have := (hc l).2; omega)
    · rfl

/-- Dyadic cube-doubling chain from `Q_{a, L}` to an enclosing cube `Q_{aH, LH}`. -/
theorem exists_cubeChain_props {n : ℕ} {a aH : Fin n → ℤ} {L LH : ℕ} (hL : 1 ≤ L)
    (hLt : L < LH) (hsub : discreteCube a L ⊆ discreteCube aH LH) :
    ∃ K : ℕ, 1 ≤ K ∧
      let c := cubeChain aH LH a L
      c 0 = (a, L) ∧ c K = (aH, LH) ∧
      (∀ m, discreteCube (c m).1 (c m).2 ⊆ discreteCube (c (m + 1)).1 (c (m + 1)).2) ∧
      (∀ m, discreteCube (c m).1 (c m).2 ⊆ discreteCube aH LH) ∧
      (∀ m < K, (c m).2 = 2 ^ m * L ∧ 1 ≤ (c m).2 ∧ L ≤ (c m).2 ∧ (c m).2 ≤ LH ∧
        (c (m + 1)).2 ≤ 2 * (c m).2 ∧ 1 ≤ (c (m + 1)).2 ∧ (c (m + 1)).2 ≤ LH) := by
  classical
  have hex : ∃ k : ℕ, LH ≤ 2 ^ k * L :=
    ⟨LH, le_trans Nat.lt_two_pow_self.le (Nat.le_mul_of_pos_right _ hL)⟩
  let K := Nat.find hex
  have hKpos : 1 ≤ K := by
    by_contra h0; have : K = 0 := by omega
    have hsp : LH ≤ 2 ^ K * L := Nat.find_spec hex
    rw [this, pow_zero, one_mul] at hsp; omega
  have hinv : ∀ m : ℕ,
      (∀ l : Fin n, aH l ≤ (cubeChain aH LH a L m).1 l ∧
        (cubeChain aH LH a L m).1 l + ((cubeChain aH LH a L m).2 : ℤ) ≤ aH l + (LH : ℤ)) ∧
      1 ≤ (cubeChain aH LH a L m).2 ∧ (cubeChain aH LH a L m).2 ≤ LH ∧
      discreteCube (cubeChain aH LH a L m).1 (cubeChain aH LH a L m).2 ⊆
        discreteCube (cubeChain aH LH a L (m + 1)).1 (cubeChain aH LH a L (m + 1)).2 ∧
      discreteCube (cubeChain aH LH a L m).1 (cubeChain aH LH a L m).2 ⊆ discreteCube aH LH ∧
      L ≤ (cubeChain aH LH a L m).2 ∧ (m < K → (cubeChain aH LH a L m).2 = 2 ^ m * L) := by
    intro m; induction m with
    | zero =>
      have hb := discreteCube_subset_bounds hL hsub
      have hst := stepCube_props (p := (a, L)) hb hL hLt.le
      exact ⟨hb, hL, hLt.le, hst.2.1, hsub, le_rfl, fun _ ↦ by simp [cubeChain]⟩
    | succ m ih =>
      have hst := stepCube_props (p := cubeChain aH LH a L m) ih.1 ih.2.1 ih.2.2.1
      have hst2 := stepCube_props (p := stepCube aH LH (cubeChain aH LH a L m))
        hst.1 hst.2.2.2.1 hst.2.2.2.2.1
      refine ⟨hst.1, hst.2.2.2.1, hst.2.2.2.2.1, hst2.2.1, hst.2.2.1, ih.2.2.2.2.2.1.trans
        hst.2.2.2.2.2.1, fun hm ↦ ?_⟩
      have hm1 : m < K := Nat.lt_of_succ_lt hm
      have hmin : 2 ^ (m + 1) * L < LH := Nat.lt_of_not_le (Nat.find_min hex hm)
      have hcm := ih.2.2.2.2.2.2 hm1
      change min (2 * (cubeChain aH LH a L m).2) LH = 2 ^ (m + 1) * L
      rw [hcm, show 2 * (2 ^ m * L) = 2 ^ (m + 1) * L by ring]; exact min_eq_left hmin.le
  have hKeq : cubeChain aH LH a L K = (aH, LH) := by
    have hK1 : K - 1 < K := Nat.sub_lt hKpos zero_lt_one
    have hm := (hinv (K - 1)).2.2.2.2.2.2 hK1
    have hspec : LH ≤ 2 ^ K * L := Nat.find_spec hex
    have h2 : LH ≤ 2 * (cubeChain aH LH a L (K - 1)).2 := by
      rw [hm, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hKpos]; exact hspec
    rw [show K = (K - 1) + 1 by omega]
    exact (stepCube_props (p := cubeChain aH LH a L (K - 1))
      (hinv (K - 1)).1 (hinv (K - 1)).2.1 (hinv (K - 1)).2.2.1).2.2.2.2.2.2.2 h2
  refine ⟨K, hKpos, rfl, hKeq, fun m ↦ (hinv m).2.2.2.1, fun m ↦ (hinv m).2.2.2.2.1, fun m hm ↦ ?_⟩
  have hst := stepCube_props (p := cubeChain aH LH a L m) (hinv m).1 (hinv m).2.1 (hinv m).2.2.1
  exact ⟨(hinv m).2.2.2.2.2.2 hm, (hinv m).2.1, (hinv m).2.2.2.2.2.1, (hinv m).2.2.1,
    hst.2.2.2.2.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1⟩

private noncomputable def bump1D : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def bumpProd {n : ℕ} (R : ℕ) (j : Fin n → ℤ) : ℝ :=
  ∏ l : Fin n, bump1D ((j l : ℝ) / (R : ℝ))

private lemma bumpProd_nonneg {n : ℕ} (R : ℕ) (j : Fin n → ℤ) : 0 ≤ bumpProd R j :=
  Finset.prod_nonneg fun _ _ ↦ bump1D.nonneg

private lemma bumpProd_le_one {n : ℕ} (R : ℕ) (j : Fin n → ℤ) : bumpProd R j ≤ 1 :=
  (Finset.prod_le_prod₀ (fun _ _ ↦ bump1D.nonneg) fun _ _ ↦ bump1D.le_one).trans_eq
    Finset.prod_const_one

private lemma bumpProd_eq_one_of_abs_le {n : ℕ} {R : ℕ} (hR : 1 ≤ R) {j : Fin n → ℤ}
    (hj : ∀ l : Fin n, |(j l : ℝ)| ≤ (R : ℝ)) : bumpProd R j = 1 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  refine Finset.prod_eq_one fun l _ ↦ bump1D.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hRpos]
  exact (div_le_one hRpos).mpr (hj l)

private lemma bumpProd_eq_zero_of_notMem {n : ℕ} {R : ℕ} (hR : 1 ≤ R) {j : Fin n → ℤ}
    (hj : j ∉ discreteCube (fun _ : Fin n ↦ -(2 * R : ℤ)) (4 * R + 1)) : bumpProd R j = 0 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [mem_discreteCube, not_forall] at hj
  obtain ⟨l, hl⟩ := hj
  refine Finset.prod_eq_zero (Finset.mem_univ l) (bump1D.zero_of_le_dist ?_)
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hRpos, le_div_iff₀ hRpos]
  dsimp only [bump1D]
  have h2 : (2 * R : ℤ) ≤ |j l| := by
    rcases le_or_gt 0 (j l) with hj0 | hj0
    · rw [abs_of_nonneg hj0]; omega
    · rw [abs_of_neg hj0]; omega
  exact_mod_cast h2

private lemma norm_prod_sub_prod_le {n : ℕ} (f g : Fin n → ℂ) {B : ℝ} (hB : 1 ≤ B)
    (hf : ∀ l, ‖f l‖ ≤ B) (hg : ∀ l, ‖g l‖ ≤ B) :
    ‖∏ l : Fin n, f l - ∏ l : Fin n, g l‖ ≤ B ^ n * ∑ l : Fin n, ‖f l - g l‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    rw [show f 0 * (∏ i : Fin n, f i.succ) - g 0 * (∏ i : Fin n, g i.succ) =
        (f 0 - g 0) * (∏ i : Fin n, f i.succ) +
          g 0 * (∏ i : Fin n, f i.succ - ∏ i : Fin n, g i.succ) by ring]
    have hpf : ‖∏ i : Fin n, f i.succ‖ ≤ B ^ n := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hf i.succ).trans_eq (by simp)
    have hih := ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ hf i.succ) (fun i ↦ hg i.succ)
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have hpow : B ^ n ≤ B ^ (n + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hB0 _) hB
    have h1 : ‖(f 0 - g 0) * ∏ i : Fin n, f i.succ‖ ≤ B ^ (n + 1) * ‖f 0 - g 0‖ := by
      rw [norm_mul, mul_comm]
      exact (mul_le_mul hpf le_rfl (norm_nonneg _) (pow_nonneg hB0 _)).trans
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    have h2 : ‖g 0 * (∏ i : Fin n, f i.succ - ∏ i : Fin n, g i.succ)‖ ≤
        B ^ (n + 1) * ∑ i : Fin n, ‖f i.succ - g i.succ‖ := by
      rw [norm_mul, pow_succ']
      exact (mul_le_mul (hg 0) hih (norm_nonneg _) hB0).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma multiPow_sub_eq_sum_binom' {n : ℕ} (j a₀ a₁ : Fin n → ℤ) (γ : Fin n → ℕ) :
    multiPow (j - a₁) γ =
      ∑ α ∈ Fintype.piFinset (fun l : Fin n ↦ Finset.range (γ l + 1)),
        (∏ l : Fin n, ((γ l).choose (α l) : ℂ)) * multiPow (j - a₀) α *
          multiPow (a₀ - a₁) (γ - α) := by
  have hsub_add : ∀ l : Fin n, ((j - a₁) l : ℂ) = ((j - a₀) l : ℂ) + ((a₀ - a₁) l : ℂ) :=
    fun l ↦ by simp only [Pi.sub_apply]; push_cast; ring
  have hprod : multiPow (j - a₁) γ = ∏ l : Fin n, ∑ k : Fin (γ l + 1),
      ((γ l).choose (k : ℕ) : ℂ) * ((j - a₀) l : ℂ) ^ (k : ℕ) *
        ((a₀ - a₁) l : ℂ) ^ (γ l - (k : ℕ)) := by
    rw [multiPow_def]; refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [hsub_add l, add_pow, ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ((j - a₀) l : ℂ) ^ k * ((a₀ - a₁) l : ℂ) ^ (γ l - k) * ((γ l).choose k : ℂ)) (γ l + 1)]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hprod, Fintype.prod_sum]
  exact Finset.sum_bij (fun α _ l ↦ (α l : ℕ))
    (fun α _ ↦ Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (α l).isLt)
    (fun _ _ _ _ h ↦ funext fun l ↦ Fin.ext (congrFun h l))
    (fun α hα ↦ ⟨fun l ↦ ⟨α l, Finset.mem_range.mp (Fintype.mem_piFinset.mp hα l)⟩,
      Finset.mem_univ _, rfl⟩)
    (fun α _ ↦ by simp only [multiPow_def, Finset.prod_mul_distrib, Pi.sub_apply])

private lemma exists_poly_shifted_coeff_le (n s : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a a_m : Fin n → ℤ) (L_m : ℕ), s + 1 ≤ L_m →
      (∀ l : Fin n, (|a l - a_m l| : ℝ) ≤ 2 * (L_m : ℝ)) →
      ∀ (P : (Fin n → ℤ) → ℂ) (A : ℝ), P ∈ polySubmodule n s →
        (∀ i ∈ discreteCube a_m L_m, ‖P i‖ ≤ A) →
        ∃ d : (Fin n → ℕ) → ℂ,
          (∀ j : Fin n → ℤ, P j = ∑ β ∈ polyIdxFinset n s, d β * multiPow (j - a) β) ∧
          (∀ β ∈ polyIdxFinset n s, ‖d β‖ * (L_m : ℝ) ^ (∑ l : Fin n, β l) ≤ C * A) := by
  obtain ⟨Ct, hCt, htaylor⟩ := exists_poly_taylorCoeff_markov_le n s
  let B : (Fin n → ℕ) → Finset (Fin n → ℕ) := fun γ ↦
    Fintype.piFinset fun l : Fin n ↦ Finset.range (γ l + 1)
  let Ccomb : ℝ := ∑ γ ∈ polyIdxFinset n s, (2 : ℝ) ^ s * ∏ l : Fin n, ((γ l).choose 0 : ℝ) +
    ∑ γ ∈ polyIdxFinset n s, ∑ β ∈ B γ, (2 : ℝ) ^ s * ∏ l : Fin n, ((γ l).choose (β l) : ℝ) + 1
  have hCcomb : 0 < Ccomb := by
    have h1 : 0 ≤ ∑ γ ∈ polyIdxFinset n s, (2 : ℝ) ^ s * ∏ l : Fin n, ((γ l).choose 0 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have h2 : 0 ≤ ∑ γ ∈ polyIdxFinset n s, ∑ β ∈ B γ,
        (2 : ℝ) ^ s * ∏ l : Fin n, ((γ l).choose (β l) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    linarith
  refine ⟨Ct * Ccomb, mul_pos hCt hCcomb, fun a a_m L_m hL_m hdist P A hP hPA ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L_m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA : 0 ≤ A := (norm_nonneg (P a_m)).trans (hPA a_m (mem_discreteCube.mpr fun _ ↦ by omega))
  obtain ⟨c, hc_eq, hc_bd⟩ := htaylor a_m L_m hL_m P ((isPolyOfDeg_def s P).mpr hP)
  have hE : √(((L_m ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a_m L_m, ‖P i‖ ^ 2) ≤ A := by
    have hsq : ((L_m ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a_m L_m, ‖P i‖ ^ 2 ≤ A ^ 2 := by
      have hcard : (discreteCube a_m L_m).card = L_m ^ n := card_discreteCube a_m L_m
      have hpos : (0 : ℝ) < ((L_m ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
      calc ((L_m ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a_m L_m, ‖P i‖ ^ 2
          ≤ ((L_m ^ n : ℕ) : ℝ)⁻¹ * ∑ _i ∈ discreteCube a_m L_m, A ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
              pow_le_pow_left₀ (norm_nonneg _) (hPA i hi) 2) (by positivity)
        _ = A ^ 2 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne',
              one_mul]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hA)
  let d : (Fin n → ℕ) → ℂ := fun β ↦ ∑ γ ∈ polyIdxFinset n s,
    if β ∈ B γ then c γ * (∏ l : Fin n, ((γ l).choose (β l) : ℂ)) *
      multiPow (a - a_m) (γ - β) else 0
  refine ⟨d, fun j ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [hc_eq j]; simp_rw [multiPow_sub_eq_sum_binom' j a a_m]
    have hswap : (∑ γ ∈ polyIdxFinset n s, c γ * ∑ β ∈ B γ,
        (∏ l : Fin n, ((γ l).choose (β l) : ℂ)) * multiPow (j - a) β *
          multiPow (a - a_m) (γ - β)) =
        ∑ γ ∈ polyIdxFinset n s, ∑ β ∈ polyIdxFinset n s,
          if β ∈ B γ then c γ * (∏ l : Fin n, ((γ l).choose (β l) : ℂ)) *
            multiPow (a - a_m) (γ - β) * multiPow (j - a) β else 0 := by
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hsubB : B γ ⊆ polyIdxFinset n s := fun β hβ ↦ mem_polyIdxFinset.mpr
        ((Finset.sum_le_sum fun l _ ↦ Nat.lt_succ_iff.mp
          (Finset.mem_range.mp (Fintype.mem_piFinset.mp hβ l))).trans (mem_polyIdxFinset.mp hγ))
      rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hsubB]
      exact Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hswap, Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ ↦ by dsimp only [d]; rw [Finset.sum_mul]; simp [ite_mul]
  · calc ‖d β‖ * (L_m : ℝ) ^ (∑ l : Fin n, β l)
        ≤ (∑ γ ∈ polyIdxFinset n s, if β ∈ B γ then
            ‖c γ‖ * (∏ l : Fin n, ((γ l).choose (β l) : ℝ)) *
              ‖multiPow (a - a_m) (γ - β)‖ else 0) * (L_m : ℝ) ^ (∑ l : Fin n, β l) := by
          refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦
            ?_)) (pow_nonneg hL_pos.le _)
          split_ifs
          · simp only [norm_mul, norm_prod, Complex.norm_natCast, le_rfl]
          · simp
      _ = ∑ γ ∈ polyIdxFinset n s, if β ∈ B γ then
            ‖c γ‖ * (L_m : ℝ) ^ (∑ l : Fin n, β l) * ‖multiPow (a - a_m) (γ - β)‖ *
              (∏ l : Fin n, ((γ l).choose (β l) : ℝ)) else 0 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ ↦ by
            split_ifs <;> [ring; simp]
      _ ≤ ∑ γ ∈ polyIdxFinset n s, if β ∈ B γ then
            (Ct * A) * (2 : ℝ) ^ s * (∏ l : Fin n, ((γ l).choose (β l) : ℝ)) else 0 := by
          refine Finset.sum_le_sum fun γ hγ ↦ ?_; split_ifs with hβγ
          · have hsum_eq : ∑ l : Fin n, β l + ∑ l : Fin n, (γ l - β l) = ∑ l : Fin n, γ l := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ ↦
                Nat.add_sub_cancel' (Nat.lt_succ_iff.mp
                  (Finset.mem_range.mp (Fintype.mem_piFinset.mp hβγ l)))
            have hmp : ‖multiPow (a - a_m) (γ - β)‖ ≤
                (2 : ℝ) ^ s * (L_m : ℝ) ^ (∑ l : Fin n, (γ l - β l)) := by
              rw [multiPow_def, norm_prod]
              calc ∏ l : Fin n, ‖((a - a_m) l : ℂ) ^ (γ l - β l)‖
                  ≤ ∏ l : Fin n, (2 * (L_m : ℝ)) ^ (γ l - β l) :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ by
                      rw [norm_pow, Pi.sub_apply, Complex.norm_intCast]
                      exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hdist l) _
                _ ≤ (2 : ℝ) ^ s * (L_m : ℝ) ^ (∑ l : Fin n, (γ l - β l)) := by
                    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
                    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_)
                      (pow_nonneg hL_pos.le _)
                    calc ∑ l : Fin n, (γ l - β l) ≤ ∑ l : Fin n, γ l :=
                          Finset.sum_le_sum fun l _ ↦ Nat.sub_le _ _
                      _ ≤ s := mem_polyIdxFinset.mp hγ
            have hcγ : ‖c γ‖ * (L_m : ℝ) ^ (∑ l : Fin n, γ l) ≤ Ct * A :=
              (hc_bd γ hγ).trans (mul_le_mul_of_nonneg_left hE hCt.le)
            calc ‖c γ‖ * (L_m : ℝ) ^ (∑ l : Fin n, β l) * ‖multiPow (a - a_m) (γ - β)‖ *
                  (∏ l : Fin n, ((γ l).choose (β l) : ℝ))
                ≤ ‖c γ‖ * (L_m : ℝ) ^ (∑ l : Fin n, β l) *
                    ((2 : ℝ) ^ s * (L_m : ℝ) ^ (∑ l : Fin n, (γ l - β l))) *
                    (∏ l : Fin n, ((γ l).choose (β l) : ℝ)) := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmp
                    (mul_nonneg (norm_nonneg _) (pow_nonneg hL_pos.le _)))
                    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
              _ = (‖c γ‖ * (L_m : ℝ) ^ (∑ l : Fin n, γ l)) * (2 : ℝ) ^ s *
                    (∏ l : Fin n, ((γ l).choose (β l) : ℝ)) := by
                  rw [← hsum_eq, pow_add]; ring
              _ ≤ (Ct * A) * (2 : ℝ) ^ s * (∏ l : Fin n, ((γ l).choose (β l) : ℝ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcγ (by positivity))
                    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          · rfl
      _ ≤ (Ct * Ccomb) * A := by
          have hle1 : (∑ γ ∈ polyIdxFinset n s, if β ∈ B γ then
              (2 : ℝ) ^ s * ∏ l : Fin n, ((γ l).choose (β l) : ℝ) else 0) ≤ Ccomb := by
            have hle2 : (∑ γ ∈ polyIdxFinset n s, if β ∈ B γ then
                (2 : ℝ) ^ s * ∏ l : Fin n, ((γ l).choose (β l) : ℝ) else 0) ≤
                ∑ γ ∈ polyIdxFinset n s, ∑ β' ∈ B γ,
                  (2 : ℝ) ^ s * ∏ l : Fin n, ((γ l).choose (β' l) : ℝ) :=
              Finset.sum_le_sum fun γ _ ↦ by
                split_ifs with h
                · exact Finset.single_le_sum (f := fun β' ↦
                    (2 : ℝ) ^ s * ∏ l : Fin n, ((γ l).choose (β' l) : ℝ))
                    (fun _ _ ↦ mul_nonneg (by positivity)
                      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) h
                · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
                    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            dsimp only [Ccomb]
            have : 0 ≤ ∑ γ ∈ polyIdxFinset n s,
                (2 : ℝ) ^ s * ∏ l : Fin n, ((γ l).choose 0 : ℝ) :=
              Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
                (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            linarith
          have hpull : (∑ γ ∈ polyIdxFinset n s, if β ∈ B γ then
              (Ct * A) * (2 : ℝ) ^ s * (∏ l : Fin n, ((γ l).choose (β l) : ℝ)) else 0) =
              (Ct * A) * ∑ γ ∈ polyIdxFinset n s, if β ∈ B γ then
                (2 : ℝ) ^ s * ∏ l : Fin n, ((γ l).choose (β l) : ℝ) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ by
              split_ifs <;> [ring; simp]
          rw [hpull]
          exact (mul_le_mul_of_nonneg_left hle1 (mul_nonneg hCt.le hA)).trans_eq (by ring)

private lemma norm_int_sub_cube_le {n : ℕ} {a j : Fin n → ℤ} {L : ℕ}
    (hj : j ∈ discreteCube a L) (l : Fin n) : ‖((j - a) l : ℂ)‖ ≤ (L : ℝ) := by
  have h := mem_discreteCube.mp hj l
  rw [Pi.sub_apply, Complex.norm_intCast]
  have h1 : |j l - a l| ≤ (L : ℤ) := by
    rcases le_or_gt 0 (j l - a l) with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg h0]; omega
  exact_mod_cast h1

private lemma exists_bumpProd_mul_poly_tail_le (n s : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Fin n → ℤ) (L R M_sc : ℕ),
      s + 1 ≤ L → L ≤ M_sc → L ≤ R → M_sc ≤ 7 * R →
      ∀ (P : (Fin n → ℤ) → ℂ) (d : (Fin n → ℕ) → ℂ) (B : ℝ), 0 ≤ B →
        (∀ j : Fin n → ℤ, P j = ∑ β ∈ polyIdxFinset n s, d β * multiPow (j - a) β) →
        (∀ β ∈ polyIdxFinset n s, ‖d β‖ * (M_sc : ℝ) ^ (∑ l : Fin n, β l) ≤ B) →
        ∃ T ∈ polySubmodule n s, ∀ j ∈ discreteCube a L,
          ‖(bumpProd R j : ℂ) * P j - T j‖ ≤ C * ((L : ℝ) / (M_sc : ℝ)) ^ (s + 1) * B := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := bump1D.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (bump1D.contDiff (n := ((s + 1 : ℕ) : ℕ∞)))
  let Mχ : ℝ := max 1 Cχ
  have hMχ1 : 1 ≤ Mχ := le_max_left 1 Cχ
  have hMχ_bd : ∀ i ≤ s + 1, ∀ y : ℝ, ‖iteratedDeriv i (↑bump1D) y‖ ≤ Mχ := fun i hi y ↦
    (norm_iteratedFDeriv_eq_norm_iteratedDeriv (f := (↑bump1D : ℝ → ℝ))).symm.trans_le
      ((hCχ i hi y).trans (le_max_right 1 Cχ))
  let C_bump : ℝ := (n : ℝ) * (1 + Mχ) ^ n * Mχ + ((s + 1) ^ n : ℝ) * Mχ ^ n
  let C_tot : ℝ :=
    (C_bump * (7 : ℝ) ^ (s + 1) * ((polyIdxFinset n s).card : ℝ) +
      ((polyIdxFinset n s).card : ℝ) ^ 2 * Mχ ^ n * (7 : ℝ) ^ s) + 1
  have hCtot : 0 < C_tot := by positivity
  refine ⟨C_tot, hCtot, fun a L R M_sc hL hLM hLR hMR P d B hB hP hd ↦ ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M_sc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_MR : (M_sc : ℝ) / (R : ℝ) ≤ 7 := (div_le_iff₀ hRpos).mpr (by exact_mod_cast hMR)
  have hratio_LR : (L : ℝ) / (R : ℝ) ≤ 7 * ((L : ℝ) / (M_sc : ℝ)) := by
    calc (L : ℝ) / (R : ℝ) = ((L : ℝ) / (M_sc : ℝ)) * ((M_sc : ℝ) / (R : ℝ)) := by
          field_simp [hMpos.ne', hRpos.ne']
      _ ≤ ((L : ℝ) / (M_sc : ℝ)) * 7 :=
          mul_le_mul_of_nonneg_left hratio_MR (div_nonneg hLpos.le hMpos.le)
      _ = 7 * ((L : ℝ) / (M_sc : ℝ)) := by ring
  let x₀ : Fin n → ℝ := fun l ↦ (a l : ℝ) / (R : ℝ)
  let c1D : Fin n → ℕ → ℂ := fun l k ↦
    ((iteratedDeriv k (↑bump1D) (x₀ l) / ((k.factorial : ℝ) * (R : ℝ) ^ k) : ℝ) : ℂ)
  have hc1D : ∀ l k, k ≤ s + 1 → ‖c1D l k‖ ≤ Mχ * (R : ℝ)⁻¹ ^ k := fun l k hk ↦ by
    dsimp only [c1D]; rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos hRpos k)),
      div_eq_mul_inv, mul_inv, ← mul_assoc]
    have hfac1 : (k.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
    calc |iteratedDeriv k (↑bump1D) (x₀ l)| * (k.factorial : ℝ)⁻¹ * ((R : ℝ) ^ k)⁻¹
        ≤ Mχ * 1 * (R : ℝ)⁻¹ ^ k := by
          rw [inv_pow]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hMχ_bd k hk (x₀ l)) hfac1 (by positivity) (by positivity))
            (by positivity)
      _ = Mχ * (R : ℝ)⁻¹ ^ k := by ring
  let cΨ : (Fin n → ℕ) → ℂ := fun α ↦ ∏ l : Fin n, c1D l (α l)
  let Ψ_poly : (Fin n → ℤ) → ℂ := fun j ↦ ∑ α ∈ polyIdxFinset n s, cΨ α * multiPow (j - a) α
  have hΨ_approx : ∀ j ∈ discreteCube a L,
      ‖(bumpProd R j : ℂ) - Ψ_poly j‖ ≤ C_bump * ((L : ℝ) / (R : ℝ)) ^ (s + 1) := fun j hj ↦ by
    let S : Fin n → ℂ := fun l ↦ ∑ k : Fin (s + 1), c1D l k.1 * ((j l - a l : ℂ) ^ k.1)
    have hS_rem : ∀ l : Fin n,
        ‖(bump1D ((j l : ℝ) / (R : ℝ)) : ℂ) - S l‖ ≤ Mχ * ((L : ℝ) / (R : ℝ)) ^ (s + 1) := by
      intro l
      have hj_bds := mem_discreteCube.mp hj l
      let x := (j l : ℝ) / (R : ℝ)
      have hxIcc : x ∈ Set.Icc (x₀ l) (x₀ l + 1) := ⟨div_le_div_of_nonneg_right
        (by exact_mod_cast hj_bds.1) hRpos.le, by
          have : (j l : ℝ) ≤ (a l : ℝ) + (R : ℝ) := by exact_mod_cast (by omega : j l ≤ a l + R)
          dsimp only [x, x₀]; rw [div_add_one hRpos.ne']
          exact div_le_div_of_nonneg_right this hRpos.le⟩
      have hSl_eq : S l = ((taylorWithinEval (↑bump1D) s (Set.Icc (x₀ l) (x₀ l + 1))
          (x₀ l) x : ℝ) : ℂ) := by
        rw [taylor_within_apply, Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hid : iteratedDerivWithin k.1 (↑bump1D) (Set.Icc (x₀ l) (x₀ l + 1)) (x₀ l) =
            iteratedDeriv k.1 (↑bump1D) (x₀ l) := iteratedDerivWithin_eq_iteratedDeriv
          (uniqueDiffOn_Icc (lt_add_one _))
          ((bump1D.contDiff (n := ((s + 1 : ℕ) : ℕ∞))).contDiffAt.of_le
            (by exact_mod_cast (by omega : k.1 ≤ s + 1)))
          (left_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one))
        rw [hid, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_natCast, Complex.ofReal_pow]
        have hdx : ((x - x₀ l : ℝ) : ℂ) = ((j l - a l : ℂ) / (R : ℂ)) := by
          have hxr : x - x₀ l = ((j l : ℝ) - (a l : ℝ)) / (R : ℝ) := by
            dsimp only [x, x₀]; rw [sub_div]
          rw [hxr]; push_cast; rfl
        rw [hdx, div_pow]; dsimp only [c1D]; push_cast; ring
      have hcdOn : ContDiffOn ℝ ((s : ℕ∞) + 1) (↑bump1D) (Set.Icc (x₀ l) (x₀ l + 1)) := by
        convert (bump1D.contDiff (n := ((s + 1 : ℕ) : ℕ∞))).contDiffOn; norm_cast
      have hder_bd : ∀ y ∈ Set.Icc (x₀ l) (x₀ l + 1),
          ‖iteratedDerivWithin (s + 1) (↑bump1D) (Set.Icc (x₀ l) (x₀ l + 1)) y‖ ≤ Mχ := by
        intro y hy
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (lt_add_one _))
          (bump1D.contDiff (n := ((s + 1 : ℕ) : ℕ∞))).contDiffAt hy]
        exact hMχ_bd (s + 1) le_rfl y
      have htm := taylor_mean_remainder_bound hcdOn hxIcc hder_bd
      rw [hSl_eq, ← Complex.ofReal_sub, Complex.norm_real]
      have hdx_le : x - x₀ l ≤ (L : ℝ) / (R : ℝ) := by
        dsimp only [x, x₀]; rw [← sub_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j l - a l ≤ L)) hRpos.le
      have hdx_nn : 0 ≤ x - x₀ l := sub_nonneg.mpr hxIcc.1
      have hfac1 : (s.factorial : ℝ) ≥ 1 := by exact_mod_cast Nat.factorial_pos s
      calc ‖(bump1D x : ℝ) - taylorWithinEval (↑bump1D) s (Set.Icc (x₀ l) (x₀ l + 1)) (x₀ l) x‖
          ≤ Mχ * (x - x₀ l) ^ (s + 1) / (s.factorial : ℝ) := htm
        _ ≤ Mχ * ((L : ℝ) / (R : ℝ)) ^ (s + 1) / 1 :=
            div_le_div₀ (mul_nonneg (by positivity) (pow_nonneg (by positivity) _))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdx_nn hdx_le _) (by positivity))
              zero_lt_one hfac1
        _ = Mχ * ((L : ℝ) / (R : ℝ)) ^ (s + 1) := div_one _
    have hLR1 : (L : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hLR)
    have hS_bd : ∀ l, ‖S l‖ ≤ 1 + Mχ := fun l ↦ by
      have h1 : ‖(bump1D ((j l : ℝ) / (R : ℝ)) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump1D.nonneg]; exact bump1D.le_one
      have h2 := (hS_rem l).trans (mul_le_mul_of_nonneg_left
        (pow_le_one₀ (div_nonneg hLpos.le hRpos.le) hLR1) (by positivity))
      have h3 : ‖S l‖ ≤ ‖(bump1D ((j l : ℝ) / (R : ℝ)) : ℂ)‖ +
          ‖(bump1D ((j l : ℝ) / (R : ℝ)) : ℂ) - S l‖ := by
        calc ‖S l‖ = ‖(bump1D ((j l : ℝ) / (R : ℝ)) : ℂ) -
                ((bump1D ((j l : ℝ) / (R : ℝ)) : ℂ) - S l)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      linarith
    have hprod_diff := norm_prod_sub_prod_le
      (fun l ↦ (bump1D ((j l : ℝ) / (R : ℝ)) : ℂ)) S (B := 1 + Mχ)
      (by linarith : 1 ≤ 1 + Mχ)
      (fun l ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump1D.nonneg]
        exact bump1D.le_one.trans (by linarith))
      hS_bd
    have hprod_le1 : ‖(bumpProd R j : ℂ) - ∏ l : Fin n, S l‖ ≤
        (n : ℝ) * (1 + Mχ) ^ n * Mχ * ((L : ℝ) / (R : ℝ)) ^ (s + 1) := by
      have hB_eq : (∏ l : Fin n, (bump1D ((j l : ℝ) / (R : ℝ)) : ℂ)) = (bumpProd R j : ℂ) := by
        simp [bumpProd, Complex.ofReal_prod]
      rw [← hB_eq]
      refine hprod_diff.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
        hS_rem l) (by positivity)).trans_eq ?_)
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    let box := Fintype.piFinset fun _ : Fin n ↦ Finset.range (s + 1)
    have hΨfull : ∏ l : Fin n, S l = ∑ α ∈ box, cΨ α * multiPow (j - a) α := by
      dsimp only [S]; rw [Fintype.prod_sum]
      exact Finset.sum_bij (fun α _ l ↦ (α l).1)
        (fun α _ ↦ Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (α l).isLt)
        (fun _ _ _ _ h ↦ funext fun l ↦ Fin.ext (congrFun h l))
        (fun α hα ↦ ⟨fun l ↦ ⟨α l, Finset.mem_range.mp (Fintype.mem_piFinset.mp hα l)⟩,
          Finset.mem_univ _, rfl⟩)
        (fun α _ ↦ by
          simp only [cΨ, multiPow_def, Finset.prod_mul_distrib, Pi.sub_apply, Int.cast_sub])
    have hsub_box : polyIdxFinset n s ⊆ box := fun α hα ↦ Fintype.mem_piFinset.mpr fun l ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ l)).trans (mem_polyIdxFinset.mp hα)))
    have hsplit : (∏ l : Fin n, S l) - Ψ_poly j =
        ∑ α ∈ box.filter (fun α ↦ s + 1 ≤ ∑ l : Fin n, α l), cΨ α * multiPow (j - a) α := by
      rw [hΨfull]; dsimp only [Ψ_poly]
      have hpart := Finset.sum_filter_add_sum_filter_not box (fun α ↦ ∑ l : Fin n, α l ≤ s)
        (fun α ↦ cΨ α * multiPow (j - a) α)
      have hf1 : box.filter (fun α ↦ ∑ l : Fin n, α l ≤ s) = polyIdxFinset n s := by
        ext α; simp only [Finset.mem_filter, mem_polyIdxFinset, and_iff_right_iff_imp]
        exact fun h ↦ hsub_box (mem_polyIdxFinset.mpr h)
      have hf2 : box.filter (fun α ↦ ¬ ∑ l : Fin n, α l ≤ s) =
          box.filter (fun α ↦ s + 1 ≤ ∑ l : Fin n, α l) := by
        ext α; simp only [Finset.mem_filter, not_le, Nat.lt_iff_add_one_le]
      rw [hf1, hf2] at hpart; rw [← hpart, add_sub_cancel_left]
    have htail2 : ‖(∏ l : Fin n, S l) - Ψ_poly j‖ ≤
        ((s + 1) ^ n : ℝ) * Mχ ^ n * ((L : ℝ) / (R : ℝ)) ^ (s + 1) := by
      rw [hsplit]; refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ α ∈ box.filter (fun α ↦ s + 1 ≤ ∑ l : Fin n, α l),
          ‖cΨ α * multiPow (j - a) α‖ ≤ Mχ ^ n * ((L : ℝ) / (R : ℝ)) ^ (s + 1) := by
        intro α hα; obtain ⟨hαb, hαs⟩ := Finset.mem_filter.mp hα
        have hαl : ∀ l, α l ≤ s + 1 := fun l ↦
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hαb l))).trans
            (Nat.le_succ s)
        have hcΨ_bd : ‖cΨ α‖ ≤ Mχ ^ n * (R : ℝ)⁻¹ ^ (∑ l : Fin n, α l) := by
          rw [norm_prod]
          calc ∏ l : Fin n, ‖c1D l (α l)‖ ≤ ∏ l : Fin n, (Mχ * (R : ℝ)⁻¹ ^ (α l)) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ hc1D l (α l) (hαl l)
            _ = Mχ ^ n * (R : ℝ)⁻¹ ^ (∑ l : Fin n, α l) := by
                simp [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hmp_bd : ‖multiPow (j - a) α‖ ≤ (L : ℝ) ^ (∑ l : Fin n, α l) := by
          rw [multiPow_def, norm_prod, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ ?_
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_int_sub_cube_le hj l) _
        rw [norm_mul]
        calc ‖cΨ α‖ * ‖multiPow (j - a) α‖ ≤
              (Mχ ^ n * (R : ℝ)⁻¹ ^ (∑ l : Fin n, α l)) * (L : ℝ) ^ (∑ l : Fin n, α l) :=
            mul_le_mul hcΨ_bd hmp_bd (norm_nonneg _) (by positivity)
          _ = Mχ ^ n * ((L : ℝ) / (R : ℝ)) ^ (∑ l : Fin n, α l) := by
            rw [div_pow, inv_pow]; ring
          _ ≤ Mχ ^ n * ((L : ℝ) / (R : ℝ)) ^ (s + 1) := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (div_nonneg hLpos.le hRpos.le) hLR1 hαs) (by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((box.filter (fun α ↦ s + 1 ≤ ∑ l : Fin n, α l)).card : ℝ) ≤
        ((s + 1) ^ n : ℝ) := by
        have h1 := Finset.card_le_card (Finset.filter_subset (fun α ↦ s + 1 ≤ ∑ l : Fin n, α l) box)
        have h2 : box.card = (s + 1) ^ n := by
          simp [box, Fintype.card_piFinset]
        exact_mod_cast h1.trans_eq h2
      calc ((box.filter _).card : ℝ) * (Mχ ^ n * ((L : ℝ) / (R : ℝ)) ^ (s + 1))
          ≤ ((s + 1) ^ n : ℝ) * (Mχ ^ n * ((L : ℝ) / (R : ℝ)) ^ (s + 1)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ((s + 1) ^ n : ℝ) * Mχ ^ n * ((L : ℝ) / (R : ℝ)) ^ (s + 1) := by ring
    calc ‖(bumpProd R j : ℂ) - Ψ_poly j‖
        ≤ ‖(bumpProd R j : ℂ) - ∏ l : Fin n, S l‖ + ‖(∏ l : Fin n, S l) - Ψ_poly j‖ := by
          simpa using norm_add_le ((bumpProd R j : ℂ) - ∏ l : Fin n, S l)
            ((∏ l : Fin n, S l) - Ψ_poly j)
      _ ≤ C_bump * ((L : ℝ) / (R : ℝ)) ^ (s + 1) := by dsimp only [C_bump]; linarith
  let T : (Fin n → ℤ) → ℂ := ∑ α ∈ polyIdxFinset n s, ∑ β ∈ polyIdxFinset n s,
    if ∑ l : Fin n, (α l + β l) ≤ s then
      (cΨ α * d β) • fun j : Fin n → ℤ ↦ multiPow (j - a) (α + β) else 0
  have hT_mem : T ∈ polySubmodule n s := Submodule.sum_mem _ fun α _ ↦
    Submodule.sum_mem _ fun β _ ↦ by
      split_ifs with h
      · have hab : ∑ l : Fin n, (α + β) l ≤ s := by simpa [Pi.add_apply] using h
        have htr := translate_mem_polySubmodule (multiPow_mem_polySubmodule hab) (-a)
        simp only [← sub_eq_add_neg] at htr
        exact Submodule.smul_mem _ _ htr
      · exact Submodule.zero_mem _
  refine ⟨T, hT_mem, fun j hj ↦ ?_⟩
  have hP_bd : ‖P j‖ ≤ ((polyIdxFinset n s).card : ℝ) * B := by
    rw [hP j]; refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ β ∈ polyIdxFinset n s, ‖d β * multiPow (j - a) β‖ ≤ B := fun β hβ ↦ by
      rw [norm_mul]
      have hmp : ‖multiPow (j - a) β‖ ≤ (M_sc : ℝ) ^ (∑ l : Fin n, β l) := by
        rw [multiPow_def, norm_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ ?_
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_int_sub_cube_le hj l).trans
          (by exact_mod_cast hLM)) _
      exact (mul_le_mul_of_nonneg_left hmp (norm_nonneg _)).trans (hd β hβ)
    exact (Finset.sum_le_sum hterm).trans_eq (by simp)
  have hterm1 : ‖((bumpProd R j : ℂ) - Ψ_poly j) * P j‖ ≤
      C_bump * (7 : ℝ) ^ (s + 1) * ((polyIdxFinset n s).card : ℝ) *
        ((L : ℝ) / (M_sc : ℝ)) ^ (s + 1) * B := by
    rw [norm_mul]
    calc ‖(bumpProd R j : ℂ) - Ψ_poly j‖ * ‖P j‖
        ≤ (C_bump * (7 * ((L : ℝ) / (M_sc : ℝ))) ^ (s + 1)) *
            (((polyIdxFinset n s).card : ℝ) * B) := by
          refine mul_le_mul ((hΨ_approx j hj).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg hLpos.le hRpos.le) hratio_LR _) (by positivity)))
            hP_bd (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hT_split : Ψ_poly j * P j - T j = ∑ α ∈ polyIdxFinset n s, ∑ β ∈ polyIdxFinset n s,
      if s + 1 ≤ ∑ l : Fin n, (α l + β l) then
        (cΨ α * d β) * multiPow (j - a) (α + β) else 0 := by
    dsimp only [Ψ_poly, T]; rw [hP j, Finset.sum_mul]
    simp_rw [Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    split_ifs with h1 h2
    · omega
    · simp [Pi.smul_apply, smul_eq_mul, multiPow_add_exp]; ring
    · simp only [Pi.zero_apply, sub_zero, multiPow_add_exp]; ring
    · omega
  have hLM1 : (L : ℝ) / (M_sc : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast hLM)
  have hterm2 : ‖Ψ_poly j * P j - T j‖ ≤
      ((polyIdxFinset n s).card : ℝ) ^ 2 * Mχ ^ n * (7 : ℝ) ^ s *
        ((L : ℝ) / (M_sc : ℝ)) ^ (s + 1) * B := by
    rw [hT_split]
    have hterm_bd : ∀ α ∈ polyIdxFinset n s, ∀ β ∈ polyIdxFinset n s,
        ‖if s + 1 ≤ ∑ l : Fin n, (α l + β l) then
          (cΨ α * d β) * multiPow (j - a) (α + β) else 0‖ ≤
          Mχ ^ n * (7 : ℝ) ^ s * ((L : ℝ) / (M_sc : ℝ)) ^ (s + 1) * B := by
      intro α hα β hβ
      split_ifs with hsum
      · have hα_sum : ∑ l : Fin n, α l ≤ s := mem_polyIdxFinset.mp hα
        have hcΨ_bd : ‖cΨ α‖ ≤ Mχ ^ n * (R : ℝ)⁻¹ ^ (∑ l : Fin n, α l) := by
          rw [norm_prod]
          calc ∏ l : Fin n, ‖c1D l (α l)‖ ≤ ∏ l : Fin n, (Mχ * (R : ℝ)⁻¹ ^ (α l)) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦
                  hc1D l (α l) ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_univ l)).trans (hα_sum.trans (Nat.le_succ s)))
            _ = Mχ ^ n * (R : ℝ)⁻¹ ^ (∑ l : Fin n, α l) := by
                simp [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hmp_bd : ‖multiPow (j - a) (α + β)‖ ≤
            (L : ℝ) ^ (∑ l : Fin n, α l) * (L : ℝ) ^ (∑ l : Fin n, β l) := by
          rw [multiPow_add_exp, norm_mul]
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (pow_nonneg hLpos.le _) <;>
          · rw [multiPow_def, norm_prod, ← Finset.prod_pow_eq_pow_sum]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ by
              rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_int_sub_cube_le hj l) _
        rw [norm_mul, norm_mul]
        calc ‖cΨ α‖ * ‖d β‖ * ‖multiPow (j - a) (α + β)‖
            ≤ (Mχ ^ n * (R : ℝ)⁻¹ ^ (∑ l : Fin n, α l)) * ‖d β‖ *
                ((L : ℝ) ^ (∑ l : Fin n, α l) * (L : ℝ) ^ (∑ l : Fin n, β l)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcΨ_bd (norm_nonneg _)) hmp_bd
                (norm_nonneg _) (by positivity)
          _ = Mχ ^ n * ((L : ℝ) / (R : ℝ)) ^ (∑ l : Fin n, α l) *
                ((L : ℝ) / (M_sc : ℝ)) ^ (∑ l : Fin n, β l) *
                (‖d β‖ * (M_sc : ℝ) ^ (∑ l : Fin n, β l)) := by
              rw [div_pow, div_pow, inv_pow]; field_simp [hRpos.ne', hMpos.ne']
          _ ≤ Mχ ^ n * (7 * ((L : ℝ) / (M_sc : ℝ))) ^ (∑ l : Fin n, α l) *
                ((L : ℝ) / (M_sc : ℝ)) ^ (∑ l : Fin n, β l) * B := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (div_nonneg hLpos.le hRpos.le) hratio_LR _) (by positivity))
                (by positivity)) (hd β hβ) (by positivity) (by positivity)
          _ = Mχ ^ n * (7 : ℝ) ^ (∑ l : Fin n, α l) *
                ((L : ℝ) / (M_sc : ℝ)) ^ (∑ l : Fin n, (α l + β l)) * B := by
              rw [mul_pow, Finset.sum_add_distrib, pow_add]; ring
          _ ≤ Mχ ^ n * (7 : ℝ) ^ s * ((L : ℝ) / (M_sc : ℝ)) ^ (s + 1) * B := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by norm_num) hα_sum) (by positivity))
                (pow_le_pow_of_le_one (div_nonneg hLpos.le hMpos.le) hLM1 hsum)
                (by positivity) (by positivity)) hB
      · rw [norm_zero]; positivity
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ ↦ hterm_bd α hα β hβ))).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul, sq]; ring)
  refine (le_of_eq (congrArg norm (by ring : (bumpProd R j : ℂ) * P j - T j =
    ((bumpProd R j : ℂ) - Ψ_poly j) * P j + (Ψ_poly j * P j - T j)))).trans
    ((norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_))
  dsimp only [C_tot]; nlinarith [pow_nonneg (div_nonneg hLpos.le hMpos.le) (s + 1), hB]

/-- Smooth coordinate-product truncation `b_R(j) = (∏_l χ(j_l/R)) (b(j) - P_{Q_{4R}}(j))`. -/
noncomputable def discreteCampanatoCutoff {n : ℕ} (R : ℕ)
    (P_big b : (Fin n → ℤ) → ℂ) : (Fin n → ℤ) → ℂ :=
  fun j ↦ (bumpProd R j : ℂ) * (b j - P_big j)

private lemma exists_cutoff_campanato_le {n : ℕ} (_hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C_cut > (0 : ℝ), ∀ (b : (Fin n → ℤ) → ℂ), MemDiscreteCampanato n p s b →
      ∀ R : ℕ, s + 1 ≤ R →
        let P_big := discreteCubePolyProj (fun _ : Fin n ↦ -(2 * R : ℤ)) (4 * R + 1) s b
        let b_R := discreteCampanatoCutoff R P_big b
        MemDiscreteCampanato n p s b_R ∧
          discreteCampanatoNorm n p s b_R ≤ C_cut * discreteCampanatoNorm n p s b := by
  obtain ⟨Cosc, hCosc, hosc_proj⟩ := discreteCampanatoOsc_le_proj_const n s
  obtain ⟨Cp, hCp, hproj⟩ := exists_discreteCubePolyProj_norm_le n s
  obtain ⟨Csub, hCsub, hsub_proj⟩ := discreteCubePolyProj_sub_le_of_subset n s
  obtain ⟨Csh, hCsh, hshift⟩ := exists_poly_shifted_coeff_le n s
  obtain ⟨Ctl, hCtl, htail⟩ := exists_bumpProd_mul_poly_tail_le n s
  let α : ℝ := (n : ℝ) * (p⁻¹ - 1)
  have hα_lt : α < (s : ℝ) + 1 := (lt_discreteHardyOrder_add_one n p).trans_le (by gcongr)
  have hgap : 0 < (s : ℝ) + 1 - α := sub_pos.mpr hα_lt
  let r_geo : ℝ := (2 : ℝ) ^ (-((s : ℝ) + 1 - α))
  have hr_pos : 0 < r_geo := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt : r_geo < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hgap)
  let C₂ : ℝ := Cosc * (1 + Cp) * (7 : ℝ) ^ ((n : ℝ) * p⁻¹)
  let C₄_fac : ℝ := Ctl * Csh * Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹)
  let C₄ : ℝ := Cosc * (1 + C₄_fac * ((1 - r_geo)⁻¹ + 1))
  let Cbase : ℝ := max C₂ C₄
  let Ccut : ℝ := max Cbase (Cosc * ((s + 1 : ℝ) ^ ((n : ℝ) * p⁻¹)) * Cbase)
  have hCcut : 0 < Ccut := lt_of_lt_of_le (lt_max_of_lt_left (by positivity : 0 < C₂))
    (le_max_left _ _)
  refine ⟨Ccut, hCcut, fun b hb R hR ↦ ?_⟩
  let a_big : Fin n → ℤ := fun _ ↦ -(2 * R : ℤ)
  let L_big : ℕ := 4 * R + 1
  let Q_big := discreteCube a_big L_big
  let P_big := discreteCubePolyProj a_big L_big s b
  let b_R := discreteCampanatoCutoff R P_big b
  have hR1 : 1 ≤ R := by omega
  have hLbig : s + 1 ≤ L_big := by dsimp only [L_big]; omega
  have hosc_bound : ∀ (a : Fin n → ℤ) (L : ℕ), 1 ≤ L →
      discreteCampanatoOsc n p s b_R a L ≤ Ccut * discreteCampanatoNorm n p s b := by
    have hcore : ∀ (a : Fin n → ℤ) (L : ℕ), s + 1 ≤ L →
        discreteCampanatoOsc n p s b_R a L ≤ Cbase * discreteCampanatoNorm n p s b := by
      intro a L hL; let Q := discreteCube a L; have hL1 : 1 ≤ L := by omega
      have hQpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (discreteCube_nonempty a hL1).card_pos
      by_cases hdis : Disjoint Q Q_big
      · have h0 : ∑ j ∈ Q, ‖b_R j - (0 : (Fin n → ℤ) → ℂ) j‖ = 0 := Finset.sum_eq_zero fun j hj ↦ by
          simp [b_R, discreteCampanatoCutoff, bumpProd_eq_zero_of_notMem hR1
            (Finset.disjoint_left.mp hdis hj)]
        exact ((hosc_proj p b_R a L hL1 0 (Submodule.zero_mem _)).trans_eq (by
          rw [h0, mul_zero])).trans (mul_nonneg (le_trans (by positivity : 0 ≤ C₂)
          (le_max_left _ _)) (discreteCampanatoNorm_nonneg _ _ _ _))
      · obtain ⟨j₀, hj₀Q, hj₀B⟩ := Finset.not_disjoint_iff.mp hdis
        by_cases hLR : R ≤ L
        · let a_H : Fin n → ℤ := fun _ ↦ -(2 * R : ℤ) - L
          let L_H : ℕ := 4 * R + 2 * L + 1; let Q_H := discreteCube a_H L_H
          have hLH1 : 1 ≤ L_H := by omega
          have hQ_H : Q ⊆ Q_H := fun j hj ↦ mem_discreteCube.mpr fun l ↦ by
            have := mem_discreteCube.mp hj l; have := mem_discreteCube.mp hj₀Q l
            have := mem_discreteCube.mp hj₀B l; dsimp only [a_H, L_H, a_big, L_big] at *; omega
          have hB_H : Q_big ⊆ Q_H := fun j hj ↦ mem_discreteCube.mpr fun l ↦ by
            have := mem_discreteCube.mp hj l; dsimp only [a_H, L_H, a_big, L_big] at *; omega
          let P_H := discreteCubePolyProj a_H L_H s b
          have hP_H_deg : IsPolyOfDeg s P_H := isPolyOfDeg_discreteCubePolyProj a_H L_H s b
          have hsum_R : ∑ j ∈ Q, ‖b_R j‖ ≤ (1 + Cp) * ∑ i ∈ Q_H, ‖b i - P_H i‖ := by
            have h1 : ∑ j ∈ Q, ‖b_R j‖ = ∑ j ∈ Q ∩ Q_big, ‖b_R j‖ := by
              have hzero : ∑ j ∈ Q.filter (· ∉ Q_big), ‖b_R j‖ = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by
                  simp [b_R, discreteCampanatoCutoff,
                    bumpProd_eq_zero_of_notMem hR1 (Finset.mem_filter.mp hj).2]
              rw [← Finset.sum_filter_add_sum_filter_not Q (· ∈ Q_big), hzero, add_zero,
                Finset.filter_mem_eq_inter]
            have h2 : ∑ j ∈ Q ∩ Q_big, ‖b_R j‖ ≤
                ∑ j ∈ Q ∩ Q_big, (‖b j - P_H j‖ + ‖P_big j - P_H j‖) :=
              Finset.sum_le_sum fun j _ ↦ by
                dsimp only [b_R, discreteCampanatoCutoff]
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (bumpProd_nonneg R j)]
                exact (mul_le_of_le_one_left (norm_nonneg _) (bumpProd_le_one R j)).trans
                  ((congrArg norm (by ring : b j - P_big j =
                    (b j - P_H j) - (P_big j - P_H j))).le.trans (norm_sub_le _ _))
            have h3 : ∑ j ∈ Q ∩ Q_big, ‖b j - P_H j‖ ≤ ∑ i ∈ Q_H, ‖b i - P_H i‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left.trans hQ_H)
                fun _ _ _ ↦ norm_nonneg _
            have h4 : ∑ j ∈ Q ∩ Q_big, ‖P_big j - P_H j‖ ≤ Cp * ∑ i ∈ Q_H, ‖b i - P_H i‖ := by
              have hpt : ∀ j ∈ Q ∩ Q_big, ‖P_big j - P_H j‖ ≤
                  Cp * (∑ i ∈ Q_big, ‖b i - P_H i‖) / (Q_big.card : ℝ) := fun j hj ↦ by
                have hjB := (Finset.mem_inter.mp hj).2
                rw [show P_big j - P_H j = discreteCubePolyProj a_big L_big s (b - P_H) j by
                  rw [discreteCubePolyProj_sub a_big L_big s b P_H hjB,
                    discreteCubePolyProj_eqOn_of_isPolyOfDeg a_big L_big s hP_H_deg hjB]]
                exact hproj a_big L_big (by omega) (b - P_H) j hjB
              have hQb : (0 : ℝ) < (Q_big.card : ℝ) :=
                Nat.cast_pos.mpr (discreteCube_nonempty a_big (by omega)).card_pos
              have h4_le : ∑ j ∈ Q ∩ Q_big, ‖P_big j - P_H j‖ ≤ ((Q ∩ Q_big).card : ℝ) *
                  (Cp * (∑ i ∈ Q_big, ‖b i - P_H i‖) / (Q_big.card : ℝ)) :=
                (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
              have h4_mid : ((Q ∩ Q_big).card : ℝ) *
                  (Cp * (∑ i ∈ Q_big, ‖b i - P_H i‖) / (Q_big.card : ℝ)) ≤
                  Cp * ∑ i ∈ Q_big, ‖b i - P_H i‖ :=
                (mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
                  (div_nonneg (mul_nonneg hCp.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
                    hQb.le)).trans_eq (mul_div_cancel₀ _ hQb.ne')
              exact (h4_le.trans h4_mid).trans (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hB_H fun _ _ _ ↦ norm_nonneg _) hCp.le)
            rw [h1]
            exact (h2.trans_eq Finset.sum_add_distrib).trans ((add_le_add h3 h4).trans_eq (by ring))
          have hcard_ratio : ((Q_H.card : ℝ) ^ p⁻¹) / ((Q.card : ℝ) ^ p⁻¹) ≤
              (7 : ℝ) ^ ((n : ℝ) * p⁻¹) := by
            have hle : (Q_H.card : ℝ) ≤ (7 : ℝ) ^ n * (Q.card : ℝ) := by
              rw [card_discreteCube, card_discreteCube]
              exact_mod_cast (Nat.pow_le_pow_left (by dsimp only [L_H]; omega) n).trans_eq
                (mul_pow 7 L n)
            have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (inv_nonneg.mpr hp₀.le)
            rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_natCast 7 n,
              ← Real.rpow_mul (by norm_num)] at hpow
            exact (div_le_iff₀ (Real.rpow_pos_of_pos hQpos _)).mpr hpow
          have hosc_H := discreteCampanatoOsc_le_discreteCampanatoNorm hb a_H hLH1
          rw [discreteCampanatoOsc_def] at hosc_H
          have hQHpos : (0 : ℝ) < (Q_H.card : ℝ) :=
            Nat.cast_pos.mpr (discreteCube_nonempty a_H hLH1).card_pos
          have hosc_bR := hosc_proj p b_R a L hL1 0 (Submodule.zero_mem _)
          simp only [Pi.zero_apply, sub_zero] at hosc_bR
          refine (hosc_bR.trans (mul_le_mul_of_nonneg_left hsum_R (by positivity))).trans ?_
          have hrew : Cosc * (Q.card : ℝ) ^ (-p⁻¹) * ((1 + Cp) * ∑ i ∈ Q_H, ‖b i - P_H i‖) =
              Cosc * (1 + Cp) * (((Q_H.card : ℝ) ^ p⁻¹) / ((Q.card : ℝ) ^ p⁻¹)) *
                ((Q_H.card : ℝ) ^ (-p⁻¹) * ∑ i ∈ Q_H, ‖b i - P_H i‖) := by
            rw [Real.rpow_neg hQpos.le, Real.rpow_neg hQHpos.le]; field_simp
          rw [hrew]
          exact ((mul_le_mul (mul_le_mul_of_nonneg_left hcard_ratio (by positivity)) hosc_H
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (discreteCampanatoNorm_nonneg _ _ _ _)))
        · have hL_lt : L < R := by omega
          let a_H : Fin n → ℤ := fun _ ↦ -(3 * R : ℤ); let L_H : ℕ := 6 * R + 1
          let Q_H := discreteCube a_H L_H
          have hL_lt_H : L < L_H := by dsimp only [L_H]; omega
          have hLH_le : L_H ≤ 7 * R := by dsimp only [L_H]; omega
          have hQ_H : Q ⊆ Q_H := fun j hj ↦ mem_discreteCube.mpr fun l ↦ by
            have := mem_discreteCube.mp hj l; have := mem_discreteCube.mp hj₀Q l
            have := mem_discreteCube.mp hj₀B l; dsimp only [a_H, L_H, a_big, L_big] at *; omega
          have hB_H : Q_big ⊆ Q_H := fun j hj ↦ mem_discreteCube.mpr fun l ↦ by
            have := mem_discreteCube.mp hj l; dsimp only [a_H, L_H, a_big, L_big] at *; omega
          obtain ⟨K, _, hc0, hcK, hcsub, _, hcm⟩ := exists_cubeChain_props hL1 hL_lt_H hQ_H
          let c := cubeChain a_H L_H a L
          have hQ_chain : ∀ k, Q ⊆ discreteCube (c k).1 (c k).2 := fun k ↦ by
            induction k with
            | zero => dsimp only [c]; rw [hc0]
            | succ k ih => exact ih.trans (hcsub k)
          have hpiece : ∀ m ∈ Finset.range K, ∃ T_m ∈ polySubmodule n s, ∀ j ∈ Q,
              ‖(bumpProd R j : ℂ) * (discreteCubePolyProj (c m).1 (c m).2 s b j -
                discreteCubePolyProj (c (m + 1)).1 (c (m + 1)).2 s b j) - T_m j‖ ≤
                C₄_fac * r_geo ^ m * (L : ℝ) ^ α * discreteCampanatoNorm n p s b := by
            intro m hm; obtain ⟨hcm2, h1_m, hL_m, hLH_m, h2_m, h1_m1, _⟩ :=
              hcm m (Finset.mem_range.mp hm)
            have hdiff := fun i (hi : i ∈ discreteCube (c m).1 (c m).2) ↦
              hsub_proj hp₀ hb h1_m h1_m1 (hcsub m) h2_m hi
            have hdist_m : ∀ l : Fin n, (|a l - (c m).1 l| : ℝ) ≤ 2 * ((c m).2 : ℝ) := fun l ↦ by
              have h0m : a ∈ discreteCube (c m).1 (c m).2 :=
                hQ_chain m (mem_discreteCube.mpr fun _ ↦ by omega)
              have ha_b := mem_discreteCube.mp h0m l
              rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ha_b.1))]
              exact_mod_cast (by omega : a l - (c m).1 l ≤ 2 * ((c m).2 : ℤ))
            obtain ⟨d_m, hd_eq, hd_bd⟩ := hshift a (c m).1 (c m).2 (hL.trans hL_m) hdist_m _ _
              (Submodule.sub_mem _ (discreteCubePolyProj_mem_polySubmodule _ _ _ _)
                (discreteCubePolyProj_mem_polySubmodule _ _ _ _)) hdiff
            have hB_m : 0 ≤ Csh * (Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * ((c m).2 : ℝ) ^ α *
                discreteCampanatoNorm n p s b) :=
              mul_nonneg hCsh.le (mul_nonneg (mul_nonneg (mul_nonneg hCsub.le (by positivity))
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (discreteCampanatoNorm_nonneg _ _ _ _))
            obtain ⟨T_m, hTm_mem, hTm_bd⟩ := htail a L R (c m).2 hL hL_m hL_lt.le
              (hLH_m.trans hLH_le) _ d_m _ hB_m hd_eq hd_bd
            refine ⟨T_m, hTm_mem, fun j hj ↦ (hTm_bd j hj).trans_eq ?_⟩
            have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
            have hpow_r : ((L : ℝ) / ((c m).2 : ℝ)) ^ (s + 1) * ((c m).2 : ℝ) ^ α =
                r_geo ^ m * (L : ℝ) ^ α := by
              rw [hcm2]; push_cast
              rw [show (L : ℝ) / ((2 : ℝ) ^ m * (L : ℝ)) = (2 : ℝ)⁻¹ ^ m by
                rw [inv_pow]; field_simp [hLpos.ne']]
              rw [← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ m) (s + 1),
                Real.mul_rpow (by positivity) hLpos.le,
                ← Real.rpow_natCast ((2 : ℝ)⁻¹) m, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
                Real.inv_rpow zero_le_two,
                ← Real.rpow_neg zero_le_two, ← mul_assoc, ← Real.rpow_add zero_lt_two]
              dsimp only [r_geo]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((s : ℝ) + 1 - α))) m,
                ← Real.rpow_mul zero_le_two]; congr 2; push_cast; ring
            rw [show Ctl * ((L : ℝ) / ((c m).2 : ℝ)) ^ (s + 1) *
                  (Csh * (Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * ((c m).2 : ℝ) ^ α *
                    discreteCampanatoNorm n p s b)) =
                C₄_fac * (((L : ℝ) / ((c m).2 : ℝ)) ^ (s + 1) * ((c m).2 : ℝ) ^ α) *
                  discreteCampanatoNorm n p s b by dsimp only [C₄_fac]; ring, hpow_r]; ring
          choose T_m hTm_mem hTm_bd using hpiece
          let T_at : ℕ → (Fin n → ℤ) → ℂ := fun m ↦
            if hm : m ∈ Finset.range K then T_m m hm else 0
          have hTat_mem : ∀ m, T_at m ∈ polySubmodule n s := fun m ↦ by
            dsimp only [T_at]; split_ifs with hm
            · exact hTm_mem m hm
            · exact Submodule.zero_mem _
          have hdist_big : ∀ l : Fin n, (|a l - a_big l| : ℝ) ≤ 2 * (L_big : ℝ) := fun l ↦ by
            have ha_Q : a ∈ Q := mem_discreteCube.mpr fun _ ↦ ⟨le_rfl, by omega⟩
            have ha_b := mem_discreteCube.mp (hQ_H ha_Q) l
            dsimp only [a_H, L_H, a_big, L_big] at ha_b ⊢
            exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ :
              |a l - -(2 * (R : ℤ))| ≤ 2 * (4 * (R : ℤ) + 1))
          obtain ⟨d_big, hd_big_eq, hd_big_bd⟩ := hshift a a_big L_big hLbig hdist_big
            (discreteCubePolyProj a_H L_H s b - discreteCubePolyProj a_big L_big s b)
            (Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * (L_big : ℝ) ^ ((n : ℝ) * (p⁻¹ - 1)) *
              discreteCampanatoNorm n p s b)
            (Submodule.sub_mem _ (discreteCubePolyProj_mem_polySubmodule a_H L_H s b)
              (discreteCubePolyProj_mem_polySubmodule a_big L_big s b))
            (fun i hi ↦ by
              change ‖discreteCubePolyProj a_H L_H s b i -
                discreteCubePolyProj a_big L_big s b i‖ ≤ _
              rw [norm_sub_rev]
              exact hsub_proj hp₀ hb (by omega : 1 ≤ L_big) (by omega : 1 ≤ L_H) hB_H
                (by dsimp [L_big, L_H]; omega) hi)
          have hB_big : 0 ≤ Csh * (Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * (L_big : ℝ) ^ α *
              discreteCampanatoNorm n p s b) :=
            mul_nonneg hCsh.le (mul_nonneg (mul_nonneg (mul_nonneg hCsub.le (by positivity))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (discreteCampanatoNorm_nonneg _ _ _ _))
          obtain ⟨T_big, hTbig_mem, hTbig_bd⟩ := htail a L R L_big hL
            (by dsimp only [L_big]; omega) hL_lt.le (by dsimp only [L_big]; omega) _ d_big _
            hB_big hd_big_eq hd_big_bd
          let T : (Fin n → ℤ) → ℂ := T_big + ∑ m ∈ Finset.range K, T_at m
          have hT_mem : T ∈ polySubmodule n s :=
            Submodule.add_mem _ hTbig_mem (Submodule.sum_mem _ fun m _ ↦ hTat_mem m)
          have hgeo_le : ∑ m ∈ Finset.range K, r_geo ^ m ≤ (1 - r_geo)⁻¹ := by
            rw [geom_sum_eq hr_lt.ne, show (r_geo ^ K - 1) / (r_geo - 1) =
              (1 - r_geo ^ K) / (1 - r_geo) by
                have := hr_lt.ne; have := (sub_pos.mpr hr_lt).ne'; field_simp; ring]
            exact (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le K))
              (sub_pos.mpr hr_lt).le).trans_eq (one_div _)
          have hbig_pow : ((L : ℝ) / (L_big : ℝ)) ^ (s + 1) * (L_big : ℝ) ^ α ≤ (L : ℝ) ^ α := by
            have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
            have hLbpos : (0 : ℝ) < (L_big : ℝ) := Nat.cast_pos.mpr (by omega)
            have hLLb : (L : ℝ) / (L_big : ℝ) ≤ 1 :=
              (div_le_one hLbpos).mpr (by exact_mod_cast (by dsimp [L_big]; omega : L ≤ L_big))
            have heq : ((L : ℝ) / (L_big : ℝ)) ^ (s + 1) * (L_big : ℝ) ^ α =
                (L : ℝ) ^ α * ((L : ℝ) / (L_big : ℝ)) ^ ((s : ℝ) + 1 - α) := by
              rw [← Real.rpow_natCast ((L : ℝ) / (L_big : ℝ)) (s + 1),
                Real.div_rpow hLpos.le hLbpos.le, Real.div_rpow hLpos.le hLbpos.le,
                div_eq_mul_inv, div_eq_mul_inv,
                ← Real.rpow_neg hLbpos.le, ← Real.rpow_neg hLbpos.le]
              have hL_eq : (L : ℝ) ^ ((s + 1 : ℕ) : ℝ) =
                  (L : ℝ) ^ α * (L : ℝ) ^ ((s : ℝ) + 1 - α) := by
                rw [← Real.rpow_add hLpos]; congr 1; push_cast; ring
              have hLb_eq : (L_big : ℝ) ^ (-((s + 1 : ℕ) : ℝ)) * (L_big : ℝ) ^ α =
                  (L_big : ℝ) ^ (-((s : ℝ) + 1 - α)) := by
                rw [← Real.rpow_add hLbpos]; congr 1; push_cast; ring
              rw [mul_assoc, hLb_eq, hL_eq]; ring
            rw [heq]; exact mul_le_of_le_one_right (Real.rpow_nonneg hLpos.le _)
              (Real.rpow_le_one (div_nonneg hLpos.le hLbpos.le) hLLb hgap.le)
          have hpt_T : ∀ j ∈ Q, ‖b_R j - T j‖ ≤ ‖b j - discreteCubePolyProj a L s b j‖ +
              C₄_fac * ((1 - r_geo)⁻¹ + 1) * (L : ℝ) ^ α * discreteCampanatoNorm n p s b := by
            intro j hj
            rw [show b_R j - T j = (bumpProd R j : ℂ) * (b j - discreteCubePolyProj a L s b j) +
                ((bumpProd R j : ℂ) * (discreteCubePolyProj a L s b j -
                  discreteCubePolyProj a_H L_H s b j) - ∑ m ∈ Finset.range K, T_at m j) +
                ((bumpProd R j : ℂ) * (discreteCubePolyProj a_H L_H s b j - P_big j) - T_big j) by
              dsimp only [b_R, discreteCampanatoCutoff, T]
              simp only [Pi.add_apply, Finset.sum_apply]; ring]
            have h1 : ‖(bumpProd R j : ℂ) * (b j - discreteCubePolyProj a L s b j)‖ ≤
                ‖b j - discreteCubePolyProj a L s b j‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (bumpProd_nonneg R j)]
              exact mul_le_of_le_one_left (norm_nonneg _) (bumpProd_le_one R j)
            have hchain : discreteCubePolyProj a L s b j - discreteCubePolyProj a_H L_H s b j =
                ∑ m ∈ Finset.range K, (discreteCubePolyProj (c m).1 (c m).2 s b j -
                  discreteCubePolyProj (c (m + 1)).1 (c (m + 1)).2 s b j) := by
              rw [Finset.sum_range_sub' (fun m ↦ discreteCubePolyProj (c m).1 (c m).2 s b j) K]
              dsimp only [c]; rw [hc0, hcK]
            have h2 : ‖(bumpProd R j : ℂ) * (discreteCubePolyProj a L s b j -
                  discreteCubePolyProj a_H L_H s b j) - ∑ m ∈ Finset.range K, T_at m j‖ ≤
                C₄_fac * (1 - r_geo)⁻¹ * (L : ℝ) ^ α * discreteCampanatoNorm n p s b := by
              rw [hchain, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ by
                dsimp only [T_at]; simp only [hm, ↓reduceDIte]; exact hTm_bd m hm j hj)).trans ?_
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hgeo_le (by positivity))
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (discreteCampanatoNorm_nonneg _ _ _ _)
            have h3 : ‖(bumpProd R j : ℂ) * (discreteCubePolyProj a_H L_H s b j - P_big j) -
                  T_big j‖ ≤ C₄_fac * (L : ℝ) ^ α * discreteCampanatoNorm n p s b := by
              have hbd := (hTbig_bd j hj).trans_eq (by dsimp only [C₄_fac]; ring :
                Ctl * ((L : ℝ) / (L_big : ℝ)) ^ (s + 1) *
                  (Csh * (Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * (L_big : ℝ) ^ α *
                    discreteCampanatoNorm n p s b)) =
                C₄_fac * (((L : ℝ) / (L_big : ℝ)) ^ (s + 1) * (L_big : ℝ) ^ α) *
                  discreteCampanatoNorm n p s b)
              exact hbd.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbig_pow (by positivity))
                (discreteCampanatoNorm_nonneg _ _ _ _))
            exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) h3)).trans (by linarith)
          have hsum_T : ∑ j ∈ Q, ‖b_R j - T j‖ ≤
              (∑ j ∈ Q, ‖b j - discreteCubePolyProj a L s b j‖) +
                (Q.card : ℝ) * (C₄_fac * ((1 - r_geo)⁻¹ + 1) * (L : ℝ) ^ α *
                  discreteCampanatoNorm n p s b) :=
            (Finset.sum_le_sum hpt_T).trans_eq (by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul])
          have hL_cancel : (Q.card : ℝ) ^ (-p⁻¹) * ((Q.card : ℝ) * (L : ℝ) ^ α) = 1 := by
            have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
            rw [show (Q.card : ℝ) = (L : ℝ) ^ (n : ℝ) by rw [card_discreteCube]; norm_cast,
              ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
              show (n : ℝ) * -p⁻¹ + ((n : ℝ) + α) = 0 by dsimp only [α]; ring, Real.rpow_zero]
          have hosc_Q := discreteCampanatoOsc_le_discreteCampanatoNorm hb a hL1
          rw [discreteCampanatoOsc_def] at hosc_Q
          have hq_step : Cosc * ((Q.card : ℝ) ^ (-p⁻¹) * ∑ j ∈ Q, ‖b_R j - T j‖) ≤
              C₄ * discreteCampanatoNorm n p s b := by
            have h1 := mul_le_mul_of_nonneg_left hsum_T
              (Real.rpow_nonneg (Nat.cast_nonneg Q.card) (-p⁻¹))
            have h2 : (Q.card : ℝ) ^ (-p⁻¹) * ∑ j ∈ Q, ‖b_R j - T j‖ ≤
                discreteCampanatoNorm n p s b +
                  C₄_fac * ((1 - r_geo)⁻¹ + 1) * discreteCampanatoNorm n p s b := by
              calc (Q.card : ℝ) ^ (-p⁻¹) * ∑ j ∈ Q, ‖b_R j - T j‖
                  ≤ ((Q.card : ℝ) ^ (-p⁻¹) * ∑ j ∈ Q, ‖b j - discreteCubePolyProj a L s b j‖) +
                      ((Q.card : ℝ) ^ (-p⁻¹) * ((Q.card : ℝ) * (L : ℝ) ^ α)) *
                        (C₄_fac * ((1 - r_geo)⁻¹ + 1) * discreteCampanatoNorm n p s b) :=
                    h1.trans_eq (by ring)
                _ ≤ discreteCampanatoNorm n p s b +
                      C₄_fac * ((1 - r_geo)⁻¹ + 1) * discreteCampanatoNorm n p s b := by
                    rw [hL_cancel, one_mul]; exact add_le_add hosc_Q le_rfl
            exact (mul_le_mul_of_nonneg_left h2 hCosc.le).trans_eq (by dsimp only [C₄]; ring)
          refine ((hosc_proj p b_R a L hL1 T hT_mem).trans ?_).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (discreteCampanatoNorm_nonneg _ _ _ _))
          rw [mul_assoc]; exact hq_step
    intro a L hL
    by_cases hsL : s + 1 ≤ L
    · exact (hcore a L hsL).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (discreteCampanatoNorm_nonneg _ _ _ _))
    · have hsub : discreteCube a L ⊆ discreteCube a (s + 1) := fun j hj ↦ mem_discreteCube.mpr
        fun l ↦ by have := mem_discreteCube.mp hj l; omega
      let P_star := discreteCubePolyProj a (s + 1) s b_R
      have hQpos : (0 : ℝ) < ((discreteCube a L).card : ℝ) :=
        Nat.cast_pos.mpr (discreteCube_nonempty a hL).card_pos
      have hQstar : (0 : ℝ) < ((discreteCube a (s + 1)).card : ℝ) :=
        Nat.cast_pos.mpr (discreteCube_nonempty a (by omega)).card_pos
      have hratio : ((discreteCube a (s + 1)).card : ℝ) ^ p⁻¹ /
            ((discreteCube a L).card : ℝ) ^ p⁻¹ ≤ (s + 1 : ℝ) ^ ((n : ℝ) * p⁻¹) := by
        have h1 : ((discreteCube a (s + 1)).card : ℝ) ≤
            (s + 1 : ℝ) ^ n * ((discreteCube a L).card : ℝ) := by
          rw [card_discreteCube, card_discreteCube]
          exact_mod_cast Nat.le_mul_of_pos_right ((s + 1) ^ n) (pow_pos hL n)
        have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (inv_nonneg.mpr hp₀.le)
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_natCast (s + 1 : ℝ) n,
          ← Real.rpow_mul (by positivity)] at h2
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hQpos _)).mpr h2
      have hcore_star := hcore a (s + 1) le_rfl; rw [discreteCampanatoOsc_def] at hcore_star
      refine ((hosc_proj p b_R a L hL P_star (discreteCubePolyProj_mem_polySubmodule _ _ _ _)).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          norm_nonneg _) (by positivity))).trans ?_
      rw [show Cosc * ((discreteCube a L).card : ℝ) ^ (-p⁻¹) *
            ∑ j ∈ discreteCube a (s + 1), ‖b_R j - P_star j‖ =
          Cosc * (((discreteCube a (s + 1)).card : ℝ) ^ p⁻¹ /
            ((discreteCube a L).card : ℝ) ^ p⁻¹) * (((discreteCube a (s + 1)).card : ℝ) ^ (-p⁻¹) *
              ∑ j ∈ discreteCube a (s + 1), ‖b_R j - P_star j‖) by
        rw [Real.rpow_neg hQpos.le, Real.rpow_neg hQstar.le]; field_simp]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hratio hCosc.le) hcore_star
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun _ _ ↦
          norm_nonneg _)) (by positivity)).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (discreteCampanatoNorm_nonneg _ _ _ _))
  refine ⟨(discreteCampanatoENorm_le fun a L hL ↦ ENNReal.ofReal_le_ofReal
    (hosc_bound a L hL)).trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [discreteCampanatoNorm_def]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (discreteCampanatoENorm_le fun a L hL ↦ ENNReal.ofReal_le_ofReal (hosc_bound a L hL))
  rwa [ENNReal.toReal_ofReal (mul_nonneg hCcut.le (discreteCampanatoNorm_nonneg _ _ _ _))] at htr

private lemma atomSpan_sum_poly_eq_zero {n : ℕ} {p : ℝ} {s : ℕ} [hp₀ : Fact (0 < p)]
    {g : DiscreteAtomicHardySpace n p ∞ s} (hg : g ∈ atomSpan n p ∞ s)
    {P : (Fin n → ℤ) → ℂ} (hP : P ∈ polySubmodule n s) :
    ∑' j : Fin n → ℤ, P j * g.toFun j = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q, a, ha, rfl⟩ := hx
    rw [tsum_eq_sum (s :=
      Q) fun j hj ↦ by simp [DiscreteAtomicHardySpace.coe_ofAtom, ha.eq_zero_of_notMem j hj]]
    simpa [DiscreteAtomicHardySpace.coe_ofAtom] using ha.sum_of_isPolyOfDeg_eq_zero le_rfl hP
  | zero => simp
  | add x y hx hy ihx ihy =>
    obtain ⟨Fx, hFx⟩ := finite_support_of_mem_atomSpan hx
    obtain ⟨Fy, hFy⟩ := finite_support_of_mem_atomSpan hy
    have hsx : Summable fun j ↦ P j * x.toFun j :=
      summable_of_ne_finset_zero (s := Fx) fun j hj ↦ by simp [hFx j hj]
    have hsy : Summable fun j ↦ P j * y.toFun j :=
      summable_of_ne_finset_zero (s := Fy) fun j hj ↦ by simp [hFy j hj]
    simp only [DiscreteAtomicHardySpace.add_toFun, Pi.add_apply, mul_add]
    rw [hsx.tsum_add hsy, ihx, ihy, add_zero]
  | smul c x _ ihx =>
    simp only [DiscreteAtomicHardySpace.smul_toFun, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
      tsum_mul_left, ihx, mul_zero]

/-- Smooth cutoff pairing bound on the dense finite atom span `atomSpan n p ∞ s`. -/
theorem exists_norm_atomSpanPairingAux_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} [hp₀ : Fact (0 < p)]
    [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ {b : (Fin n → ℤ) → ℂ}, MemDiscreteCampanato n p s b →
      ∀ g ∈ atomSpan n p ∞ s,
        ‖atomSpanPairingAux b g‖ ≤ C * discreteCampanatoNorm n p s b *
          discreteAtomicHardyNorm n p ∞ s g.toFun := by
  obtain ⟨Ccut, hCcut, hcut⟩ := exists_cutoff_campanato_le hn hp₀.out hs
  refine ⟨Ccut, hCcut, fun {b} hb g hg ↦ ?_⟩
  obtain ⟨F, hF⟩ := finite_support_of_mem_atomSpan hg
  let R : ℕ := (s + 1) + F.sup fun j ↦ Finset.univ.sup fun l ↦ (j l).natAbs
  have hR : s + 1 ≤ R := Nat.le_add_right _ _
  have hR1 : 1 ≤ R := by omega
  let a_big : Fin n → ℤ := fun _ ↦ -(2 * R : ℤ)
  let L_big : ℕ := 4 * R + 1
  let Q_big := discreteCube a_big L_big
  let P_big := discreteCubePolyProj a_big L_big s b
  let b_R := discreteCampanatoCutoff R P_big b
  obtain ⟨hb_R, hbnorm_R⟩ := hcut b hb R hR
  have heq_aux : atomSpanPairingAux b g = atomSpanPairingAux b_R g := by
    have hP0 :=
      atomSpan_sum_poly_eq_zero hg (discreteCubePolyProj_mem_polySubmodule a_big L_big s b)
    have hsum_b : ∑' j, b j * g.toFun j = ∑ j ∈ F, b j * g.toFun j :=
      tsum_eq_sum fun j hj ↦ by simp [hF j hj]
    have hsum_P : ∑' j, P_big j * g.toFun j = ∑ j ∈ F, P_big j * g.toFun j :=
      tsum_eq_sum fun j hj ↦ by simp [hF j hj]
    have hsum_bR : ∑' j, b_R j * g.toFun j = ∑ j ∈ F, b_R j * g.toFun j :=
      tsum_eq_sum fun j hj ↦ by simp [hF j hj]
    rw [atomSpanPairingAux_def, atomSpanPairingAux_def, hsum_b, hsum_bR]
    rw [hsum_P] at hP0
    rw [← sub_zero (∑ j ∈ F, b j * g.toFun j), ← hP0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 : bumpProd R j = 1 := bumpProd_eq_one_of_abs_le hR1 fun l ↦ by
      have hle1 := Finset.le_sup (f := fun l ↦ (j l).natAbs) (Finset.mem_univ l)
      have hle2 := Finset.le_sup (f := fun k ↦ Finset.univ.sup fun l ↦ (k l).natAbs) hj
      have hna : (j l).natAbs ≤ R := le_trans (hle1.trans hle2) (Nat.le_add_left _ _)
      have h2 : |j l| ≤ (R : ℤ) := by
        rcases le_or_gt 0 (j l) with hj0 | hj0
        · rw [abs_of_nonneg hj0]; omega
        · rw [abs_of_neg hj0]; omega
      exact_mod_cast h2
    dsimp only [b_R, discreteCampanatoCutoff]; rw [h1, Complex.ofReal_one, one_mul, sub_mul]
  rw [heq_aux]
  refine inf_decomp_mul_le hp₀.out g.mem
    (mul_nonneg hCcut.le (discreteCampanatoNorm_nonneg _ _ _ _)) fun lam Q a hdec ↦ ?_
  have hhas_sum : HasSum (fun k ↦ lam k * ∑ j ∈ Q k, b_R j * a k j) (atomSpanPairingAux b_R g) := by
    have h1 : ∀ j ∈ Q_big, HasSum (fun k ↦ lam k * (b_R j * a k j)) (b_R j * g.toFun j) := fun j _ ↦
      by simpa [mul_left_comm] using (hdec.hasSum j).const_smul (b_R j)
    have h2 := hasSum_sum h1
    have hsum_eq : (fun k ↦ ∑ j ∈ Q_big, lam k * (b_R j * a k j)) =
        (fun k ↦ lam k * ∑ j ∈ Q k, b_R j * a k j) := funext fun k ↦ by
      rw [← Finset.mul_sum]; congr 1
      have hi1 : ∑ j ∈ Q_big, b_R j * a k j = ∑ j ∈ Q_big ∩ Q k, b_R j * a k j :=
        (Finset.sum_subset Finset.inter_subset_left fun j hj hjn ↦ by
          have : j ∉ Q k := fun h ↦ hjn (Finset.mem_inter.mpr ⟨hj, h⟩)
          simp [(hdec.atom k).eq_zero_of_notMem j this]).symm
      have hi2 : ∑ j ∈ Q k, b_R j * a k j = ∑ j ∈ Q_big ∩ Q k, b_R j * a k j :=
        (Finset.sum_subset Finset.inter_subset_right fun j hj hjn ↦ by
          have : j ∉ Q_big := fun h ↦ hjn (Finset.mem_inter.mpr ⟨h, hj⟩)
          have hb0 := bumpProd_eq_zero_of_notMem hR1 this
          simp [b_R, discreteCampanatoCutoff, hb0]).symm
      rw [hi1, hi2]
    have hval_eq : ∑ j ∈ Q_big, b_R j * g.toFun j = atomSpanPairingAux b_R g := by
      rw [atomSpanPairingAux_def]
      exact (tsum_eq_sum fun j hj ↦ by
        have hb0 := bumpProd_eq_zero_of_notMem hR1 hj
        simp [b_R, discreteCampanatoCutoff, hb0]).symm
    rwa [hsum_eq, hval_eq] at h2
  exact norm_tsum_hasSum_decomp_le hp₀.out hp₁.out
    (mul_nonneg hCcut.le (discreteCampanatoNorm_nonneg _ _ _ _))
    (fun Q' a' ha' ↦ (norm_sum_mul_atom_le_discreteCampanatoNorm hb_R ha').trans hbnorm_R)
    hdec hhas_sum

/-- Continuous linear functional on `H^{p, ∞, s}_{at}(ℤ^n)` induced by `b ∈ L_{p, s}(ℤ^n)`. -/
noncomputable def discreteCampanatoLinearFunctional {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s)
    {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCampanato n p s b) :
    DiscreteAtomicHardySpace n p ∞ s →L[ℂ] ℂ :=
  let C := (exists_norm_atomSpanPairingAux_le hn hs).choose
  have hC := (exists_norm_atomSpanPairingAux_le hn hs).choose_spec
  extendAtomSpanFunctional b (mul_nonneg hC.1.le (discreteCampanatoNorm_nonneg _ _ _ _))
    fun g hg ↦ (hC.2 hb g hg).trans_eq (by ring)

/-- Evaluation of `discreteCampanatoLinearFunctional` on a single discrete atom. -/
theorem discreteCampanatoLinearFunctional_ofAtom {n : ℕ} (hn : 1 ≤ n) {p : ℝ} [hp₀ : Fact (0 < p)]
    [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p ∞ s Q a) :
    discreteCampanatoLinearFunctional hn hs hb (DiscreteAtomicHardySpace.ofAtom hp₀.out ha) =
      ∑ j ∈ Q, b j * a j :=
  extendAtomSpanFunctional_ofAtom b _ _ ha

/-- Continuous linear map `L_{p, s}(ℤ^n) / 𝒫_s →L[ℂ] DiscreteHardyDual n p s`. -/
@[expose] noncomputable def discreteCampanatoPairing {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    DiscreteCampanatoQuotient n p s →L[ℂ] DiscreteHardyDual n p s :=
  LinearMap.mkContinuous
    ((polyCampanatoSubmodule n p s).liftQ
      { toFun := fun b ↦ ⟨discreteCampanatoLinearFunctional hn hs b.mem⟩
        map_add' := fun b₁ b₂ ↦ DiscreteHardyDual.ext (DiscreteAtomicHardySpace.ext_of_ofAtom
          fun ha ↦ by
            simp only [DiscreteHardyDual.add_toCLM, add_apply,
              discreteCampanatoLinearFunctional_ofAtom, DiscreteCampanatoSpace.add_toFun,
              Pi.add_apply, add_mul, Finset.sum_add_distrib])
        map_smul' := fun c b ↦ DiscreteHardyDual.ext (DiscreteAtomicHardySpace.ext_of_ofAtom
          fun ha ↦ by
            simp only [RingHom.id_apply, DiscreteHardyDual.smul_toCLM, smul_apply, smul_eq_mul,
              discreteCampanatoLinearFunctional_ofAtom, DiscreteCampanatoSpace.smul_toFun,
              Pi.smul_apply, mul_assoc, Finset.mul_sum]) }
      (fun b hb ↦ by
        rw [LinearMap.mem_ker]; refine DiscreteHardyDual.ext (DiscreteAtomicHardySpace.ext_of_ofAtom
          fun ha ↦ ?_)
        simp only [LinearMap.coe_mk, AddHom.coe_mk, DiscreteHardyDual.zero_toCLM, zero_apply,
          discreteCampanatoLinearFunctional_ofAtom]
        exact ha.sum_of_isPolyOfDeg_eq_zero le_rfl (mem_polyCampanatoSubmodule_iff.mp hb)))
    1
    (fun q ↦ by
      induction q using DiscreteCampanatoQuotient.induction_on with
      | h b hb =>
        rw [one_mul, DiscreteCampanatoQuotient.norm_mk]
        exact DiscreteHardyDual.norm_le_of_forall_ofAtom fun ha ↦ by
            change ‖discreteCampanatoLinearFunctional hn hs hb
              (DiscreteAtomicHardySpace.ofAtom hp₀.out ha)‖ ≤ _
            rw [discreteCampanatoLinearFunctional_ofAtom]
            exact norm_sum_mul_atom_le_discreteCampanatoNorm hb ha)

@[simp] theorem discreteCampanatoPairing_mk {n : ℕ} (hn : 1 ≤ n) {p : ℝ} [hp₀ : Fact (0 < p)]
    [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) :
    discreteCampanatoPairing hn hs (DiscreteCampanatoQuotient.mk hb) =
      ⟨discreteCampanatoLinearFunctional hn hs hb⟩ := rfl

/-- Operator norm of `discreteCampanatoPairing` is at most `1`. -/
theorem norm_discreteCampanatoPairing_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} [hp₀ : Fact (0 < p)]
    [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ‖discreteCampanatoPairing hn hs‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Canonical Campanato representer of `Λ : DiscreteHardyDual n p s`. -/
@[expose] noncomputable def discreteDualCampanatoRep {n : ℕ} {p : ℝ} {s : ℕ}
    [Fact (0 < p)] [Fact (p ≤ 1)] (Λ : DiscreteHardyDual n p s) (j : Fin n → ℤ) : ℂ := Λ.rep j

/-- Definitional evaluation of `discreteDualCampanatoRep` via dipole testing `Λ.rep j`. -/
theorem discreteDualCampanatoRep_apply {n : ℕ} {p : ℝ} {s : ℕ} [Fact (0 < p)] [Fact (p ≤ 1)]
    (Λ : DiscreteHardyDual n p s) (j : Fin n → ℤ) :
    discreteDualCampanatoRep Λ j = Λ.rep j := rfl

/-- Uniform Campanato seminorm bound for the dipole representer `discreteDualCampanatoRep Λ`. -/
theorem discreteCampanatoENorm_discreteDualCampanatoRep_le (n : ℕ) {p : ℝ} [hp₀ : Fact (0 < p)]
    [hp₁ : Fact (p ≤ 1)] (s : ℕ) :
    ∃ C > (0 : ℝ), ∀ Λ : DiscreteHardyDual n p s,
      discreteCampanatoENorm n p s (discreteDualCampanatoRep Λ) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖Λ‖ := by
  obtain ⟨Cp, hCp, hproj⟩ := exists_discreteCubePolyProj_norm_le n s
  let C₀ : ℝ := 1 + Cp
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀, fun Λ ↦ discreteCampanatoENorm_le fun a L hL ↦ ?_⟩
  let Q := discreteCube a L
  let b := discreteDualCampanatoRep Λ
  let P_b := discreteCubePolyProj a L s b
  have hQpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (discreteCube_nonempty a hL).card_pos
  let u : (Fin n → ℤ) → ℂ := fun j ↦
    if j ∈ Q ∧ b j - P_b j ≠ 0 then star (b j - P_b j) / (‖b j - P_b j‖ : ℂ) else 0
  have hu_norm : ∀ j, ‖u j‖ ≤ 1 := fun j ↦ by
    dsimp only [u]; split_ifs with h
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr h.2), div_self (norm_pos_iff.mpr h.2).ne']
    · norm_num
  have hu_mul : ∀ j ∈ Q, (b j - P_b j) * u j = (‖b j - P_b j‖ : ℂ) := fun j hj ↦ by
    dsimp only [u]; by_cases h0 : b j - P_b j = 0
    · simp [hj, h0]
    · simp only [hj, h0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hnz : (‖b j - P_b j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
      change (b j - P_b j) * (starRingEnd ℂ (b j - P_b j) / (‖b j - P_b j‖ : ℂ)) = _
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
        Complex.ofReal_mul, mul_div_cancel_right₀ _ hnz]
  let sc : ℝ := C₀⁻¹ * (Q.card : ℝ) ^ (-p⁻¹)
  let a_atom : (Fin n → ℤ) → ℂ := fun j ↦
    if j ∈ Q then (sc : ℂ) * (u j - discreteCubePolyProj a L s u j) else 0
  have ha_atom : IsDiscretePQAtom p ∞ s Q a_atom := by
    rw [isDiscretePQAtom_top_iff]
    refine ⟨isDiscreteCube_discreteCube a hL, fun j hj ↦ by simp [a_atom, hj], fun j ↦ ?_,
      fun β hβ ↦ ?_⟩
    · dsimp only [a_atom]; split_ifs with hj
      · have hpu : ‖discreteCubePolyProj a L s u j‖ ≤ Cp :=
          (hproj a L hL u j hj).trans (by
            rw [div_le_iff₀ hQpos]
            exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hu_norm i).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])) hCp.le)
        have hdiff : ‖u j - discreteCubePolyProj a L s u j‖ ≤ C₀ :=
          (norm_sub_le _ _).trans (add_le_add (hu_norm j) hpu)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hC₀.le) (Real.rpow_nonneg hQpos.le _))]
        calc C₀⁻¹ * (Q.card : ℝ) ^ (-p⁻¹) * ‖u j - discreteCubePolyProj a L s u j‖
            ≤ C₀⁻¹ * (Q.card : ℝ) ^ (-p⁻¹) * C₀ :=
              mul_le_mul_of_nonneg_left hdiff (mul_nonneg (inv_nonneg.mpr hC₀.le)
                (Real.rpow_nonneg hQpos.le _))
          _ = (Q.card : ℝ) ^ (-p⁻¹) := by
              rw [mul_right_comm, inv_mul_cancel₀ hC₀.ne', one_mul]
      · simp [Real.rpow_nonneg hQpos.le _]
    · have hsum_eq : (∑ j ∈ Q, multiPow j β * a_atom j) =
          (sc : ℂ) * ∑ j ∈ Q, multiPow j β * (u j - discreteCubePolyProj a L s u j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
          dsimp only [a_atom]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]; ring
      rw [hsum_eq, sum_mul_sub_discreteCubePolyProj_eq_zero a L s u
        ((isPolyOfDeg_def s _).mpr (multiPow_mem_polySubmodule hβ)), mul_zero]
  have hsum_a : ∑ j ∈ Q, b j * a_atom j = (C₀⁻¹ : ℂ) * (discreteCampanatoOsc n p s b a L : ℂ) := by
    have hc1 : ∑ j ∈ Q, b j * a_atom j = ∑ j ∈ Q, (b j - P_b j) * a_atom j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [ha_atom.sum_of_isPolyOfDeg_eq_zero le_rfl (isPolyOfDeg_discreteCubePolyProj a L s b),
        sub_zero]
    have hc2 : ∑ j ∈ Q, (b j - P_b j) * a_atom j = (sc : ℂ) *
        ∑ j ∈ Q, (b j - P_b j) * (u j - discreteCubePolyProj a L s u j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
        dsimp only [a_atom]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]; ring
    have hc3 : ∑ j ∈ Q, (b j - P_b j) * discreteCubePolyProj a L s u j = 0 := by
      simpa only [mul_comm] using sum_mul_sub_discreteCubePolyProj_eq_zero a L s b
        (isPolyOfDeg_discreteCubePolyProj a L s u)
    rw [hc1, hc2]; simp_rw [mul_sub, Finset.sum_sub_distrib, hc3, sub_zero]
    have hc4 : ∑ j ∈ Q, (b j - P_b j) * u j = ((∑ j ∈ Q, ‖b j - P_b j‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl hu_mul
    rw [hc4, discreteCampanatoOsc_def]; dsimp only [sc]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; ring
  have hbd := DiscreteHardyDual.norm_ofAtom_le Λ ha_atom
  rw [DiscreteHardyDual.apply_ofAtom_eq_sum Λ ha_atom] at hbd
  change ‖∑ j ∈ Q, b j * a_atom j‖ ≤ ‖Λ‖ at hbd
  rw [hsum_a, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC₀),
    abs_of_nonneg (discreteCampanatoOsc_nonneg n p s b a L), inv_mul_le_iff₀ hC₀] at hbd
  rw [← ENNReal.ofReal_mul hC₀.le]; exact ENNReal.ofReal_le_ofReal hbd

/-- Every `Λ : DiscreteHardyDual n p s` has dipole representer in `L_{p, s}(ℤ^n)`. -/
theorem memDiscreteCampanato_discreteDualCampanatoRep {n : ℕ} {p : ℝ} [hp₀ : Fact (0 < p)]
    [hp₁ : Fact (p ≤ 1)] {s : ℕ} (Λ : DiscreteHardyDual n p s) :
    MemDiscreteCampanato n p s (discreteDualCampanatoRep Λ) := by
  obtain ⟨C, _, hC⟩ := discreteCampanatoENorm_discreteDualCampanatoRep_le n (p := p) s
  exact (hC Λ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Fefferman–Stein–Campanato Banach isomorphism
`L_{p, s}(ℤ^n)/𝒫_s ≃L[ℂ] DiscreteHardyDual n p s`. -/
noncomputable def discreteCampanatoEquivHardyDual {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    DiscreteCampanatoQuotient n p s ≃L[ℂ] DiscreteHardyDual n p s :=
  let C_inv := (discreteCampanatoENorm_discreteDualCampanatoRep_le n (p := p) s).choose
  have hC_inv := (discreteCampanatoENorm_discreteDualCampanatoRep_le n (p := p) s).choose_spec
  let invCLM : DiscreteHardyDual n p s →L[ℂ] DiscreteCampanatoQuotient n p s :=
    LinearMap.mkContinuous
      { toFun := fun Λ ↦
          DiscreteCampanatoQuotient.mk (memDiscreteCampanato_discreteDualCampanatoRep Λ)
        map_add' := fun Λ₁ Λ₂ ↦ by
          rw [← DiscreteCampanatoQuotient.mk_add, DiscreteCampanatoQuotient.mk_eq_mk_iff]
          rw [show discreteDualCampanatoRep (Λ₁ + Λ₂) -
              (discreteDualCampanatoRep Λ₁ + discreteDualCampanatoRep Λ₂) = 0 from
            funext fun j ↦ by
              simp [discreteDualCampanatoRep, DiscreteHardyDual.rep_def]]
          exact Submodule.zero_mem _
        map_smul' := fun c Λ ↦ by
          rw [RingHom.id_apply, ← DiscreteCampanatoQuotient.mk_smul,
            DiscreteCampanatoQuotient.mk_eq_mk_iff]
          rw [show discreteDualCampanatoRep (c • Λ) - c • discreteDualCampanatoRep Λ = 0 from
            funext fun j ↦ by
              simp [discreteDualCampanatoRep, DiscreteHardyDual.rep_def]]
          exact Submodule.zero_mem _ }
      C_inv
      (fun Λ ↦ by
        change ‖DiscreteCampanatoQuotient.mk (memDiscreteCampanato_discreteDualCampanatoRep Λ)‖ ≤
          C_inv * ‖Λ‖
        rw [DiscreteCampanatoQuotient.norm_mk, discreteCampanatoNorm_def]
        have htr : (discreteCampanatoENorm n p s (discreteDualCampanatoRep Λ)).toReal ≤
            (ENNReal.ofReal C_inv * ENNReal.ofReal ‖Λ‖).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
            (hC_inv.2 Λ)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_inv.1.le,
          ENNReal.toReal_ofReal (norm_nonneg Λ)] at htr)
  ContinuousLinearEquiv.equivOfInverse
    (discreteCampanatoPairing hn hs)
    invCLM
    (fun q ↦ by
      induction q using DiscreteCampanatoQuotient.induction_on with
      | h b hb =>
        change DiscreteCampanatoQuotient.mk (memDiscreteCampanato_discreteDualCampanatoRep
          (discreteCampanatoPairing hn hs (DiscreteCampanatoQuotient.mk hb))) =
          DiscreteCampanatoQuotient.mk hb
        rw [DiscreteCampanatoQuotient.mk_eq_mk_iff]
        have hrep : ∀ j, discreteDualCampanatoRep (discreteCampanatoPairing hn hs
            (DiscreteCampanatoQuotient.mk hb)) j = b j - interpSimplex n s b j := fun j ↦ by
          let F := insert j (discreteCube (0 : Fin n → ℤ) (s + 1))
          have hdip_mem : dipoleSubSimplexHardy n p s j ∈ atomSpan n p ∞ s :=
            mem_atomSpan_of_finite_support
              (fun k hk ↦ by simpa using dipoleSubSimplex_support s j k hk)
              (fun β hβ ↦ dipoleSubSimplex_sum_poly_eq_zero s j (Finset.mem_insert_self j _)
                (fun α hα ↦ Finset.mem_insert_of_mem (simplexSite_mem_discreteCube hα))
                (multiPow_mem_polySubmodule hβ))
          change discreteCampanatoLinearFunctional hn hs hb (dipoleSubSimplexHardy n p s j) = _
          rw [discreteCampanatoLinearFunctional,
            extendAtomSpanFunctional_apply_of_mem b _ _ hdip_mem, atomSpanPairingAux_def]
          rw [tsum_eq_sum (s := F) fun k hk ↦ by simp [dipoleSubSimplex_support s j k hk]]
          simp_rw [dipoleSubSimplexHardy_toFun, dipoleSubSimplex_def, mul_sub,
            Finset.sum_sub_distrib, Finset.mul_sum]
          have h1 : ∑ k ∈ F, b k * (if k = j then (1 : ℂ) else 0) = b j := by
            rw [Finset.sum_eq_single j (fun k _ hne ↦ by simp [hne])
              (fun h ↦ absurd (Finset.mem_insert_self j _) h)]; simp
          have h2 : ∑ k ∈ F, ∑ α ∈ polyIdxFinset n s, b k *
              (if k = simplexSite α then simplexLagrangePoly n s α j else 0) =
              interpSimplex n s b j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α hα ↦ ?_
            rw [Finset.sum_eq_single (simplexSite α) (fun k _ hne ↦ by simp [hne])
              (fun h ↦ absurd (Finset.mem_insert_of_mem (simplexSite_mem_discreteCube hα)) h)]
            simp
          rw [h1, h2]
        rw [show discreteDualCampanatoRep (discreteCampanatoPairing hn hs
            (DiscreteCampanatoQuotient.mk hb)) - b = -interpSimplex n s b from
          funext fun j ↦ by simp only [Pi.sub_apply, Pi.neg_apply, hrep j]; ring]
        exact Submodule.neg_mem _ (interpSimplex_mem_polySubmodule n s b))
    (fun Λ ↦ DiscreteHardyDual.ext (DiscreteAtomicHardySpace.ext_of_ofAtom fun ha ↦ by
      change discreteCampanatoPairing hn hs
        (DiscreteCampanatoQuotient.mk (memDiscreteCampanato_discreteDualCampanatoRep Λ))
        (DiscreteAtomicHardySpace.ofAtom hp₀.out ha) =
        Λ (DiscreteAtomicHardySpace.ofAtom hp₀.out ha)
      rw [discreteCampanatoPairing_mk, DiscreteHardyDual.coe_mk,
        discreteCampanatoLinearFunctional_ofAtom, DiscreteHardyDual.apply_ofAtom_eq_sum Λ ha]
      rfl))

/-- Forward evaluation of `discreteCampanatoEquivHardyDual` equals `discreteCampanatoPairing`. -/
theorem discreteCampanatoEquivHardyDual_apply {n : ℕ} (hn : 1 ≤ n) {p : ℝ} [hp₀ : Fact (0 < p)]
    [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s)
    (q : DiscreteCampanatoQuotient n p s) :
    discreteCampanatoEquivHardyDual hn hs q = discreteCampanatoPairing hn hs q := by
  unfold discreteCampanatoEquivHardyDual; rfl

/-- Pairing `discreteCampanatoEquivHardyDual` on `[b]` against an atom `a` gives `∑ b_j a_j`. -/
theorem discreteCampanatoEquivHardyDual_mk_ofAtom {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s)
    {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCampanato n p s b)
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p ∞ s Q a) :
    discreteCampanatoEquivHardyDual hn hs (DiscreteCampanatoQuotient.mk hb)
        (DiscreteAtomicHardySpace.ofAtom hp₀.out ha) = ∑ j ∈ Q, b j * a j := by
  rw [discreteCampanatoEquivHardyDual_apply, discreteCampanatoPairing_mk, DiscreteHardyDual.coe_mk]
  exact discreteCampanatoLinearFunctional_ofAtom hn hs hb ha

/-- Inverse of `discreteCampanatoEquivHardyDual` maps `Λ` to `[discreteDualCampanatoRep Λ]`. -/
theorem discreteCampanatoEquivHardyDual_symm_apply {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s)
    (Λ : DiscreteHardyDual n p s) :
    (discreteCampanatoEquivHardyDual hn hs).symm Λ =
      DiscreteCampanatoQuotient.mk (memDiscreteCampanato_discreteDualCampanatoRep Λ) := by
  unfold discreteCampanatoEquivHardyDual; rfl

/-- Operator norm of `discreteCampanatoEquivHardyDual` is at most `1`. -/
theorem norm_discreteCampanatoEquivHardyDual_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ‖((discreteCampanatoEquivHardyDual hn hs) :
      DiscreteCampanatoQuotient n p s →L[ℂ] DiscreteHardyDual n p s)‖ ≤ 1 := by
  change ‖discreteCampanatoPairing hn hs‖ ≤ 1
  exact norm_discreteCampanatoPairing_le hn hs

/-- Algebraic isomorphism `L_{p, s}(ℤ^n)/𝒫_s ≃ₗ[ℂ] (H^{p, ∞, s}_{at}(ℤ^n) →L[ℂ] ℂ)`. -/
@[expose] noncomputable def discreteCampanatoEquivStrongDual {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    DiscreteCampanatoQuotient n p s ≃ₗ[ℂ] (DiscreteAtomicHardySpace n p ∞ s →L[ℂ] ℂ) :=
  (discreteCampanatoEquivHardyDual hn hs).toLinearEquiv.trans DiscreteHardyDual.equivCLM

/-- Evaluation of `discreteCampanatoEquivStrongDual` agrees with `(·).toCLM`. -/
theorem discreteCampanatoEquivStrongDual_apply {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s)
    (q : DiscreteCampanatoQuotient n p s) :
    discreteCampanatoEquivStrongDual hn hs q = (discreteCampanatoEquivHardyDual hn hs q).toCLM :=
  rfl

end CampanatoDuality

end PaperLib.BozaCarroDiscreteHardy
