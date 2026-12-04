/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Asymptotic Sharpness Lower Bounds for $L^p$ Convex-Hull Approximation

Constructs concrete realization and asymptotic rate-sharpness lower bounds in $L^p(\mu)$ for the
Donahue–Darken–Gurvits–Sontag convex-hull approximation theorems, proved unconditionally under
standard Lean axioms:

* `PaperLib.Analysis.Approximation.donahue_finTwo_midpoint`: midpoint realization on
  $\ell^p(\mathrm{Fin}\ 2)$ for $p = 3/2$ and $p = 3$ with $f \in \mathrm{co}(A) \setminus A$ and
  $\|g - f\|_p \le 1$ for all $g \in A$.
* `PaperLib.Analysis.Approximation.donahue_sharp_le_two`: asymptotic lower bound
  $\frac{1}{2} m^{-1/q}$ for $m$-term convex combinations on $\ell^p(\mathrm{Fin}\ (2m))$ when
  $1 < p \le 2$ and $1/p + 1/q = 1$.
* `PaperLib.Analysis.Approximation.donahue_sharp_two_le`: asymptotic lower bound
  $\frac{1}{2} m^{-1/2}$ for $m$-term convex combinations on the discrete hypercube
  $\{0, 1\}^{2m}$ via Rademacher functions when $2 \le p < \infty$.

## Main results

* `PaperLib.Analysis.Approximation.donahue_finTwo_midpoint`
* `PaperLib.Analysis.Approximation.donahue_sharp_le_two`
* `PaperLib.Analysis.Approximation.donahue_sharp_two_le`

## References

* M. J. Donahue, C. Darken, L. Gurvits, and E. Sontag, *Rates of convex approximation in
  non-Hilbert spaces*, Constructive Approximation **13** (1997), 187–220,
  `doi:10.1007/bf02678464`.
* V. Temlyakov, *Greedy Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics **20**, Cambridge University Press, 2008, `doi:10.1017/cbo9780511762291`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics **233**, Springer, 2016, `doi:10.1007/978-3-319-31557-7`.

## Tags

Lp space, convex hull, approximation rate, sharpness, Rademacher functions
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Analysis.Approximation

/-! ### Auxiliary Counting-Measure, Convex-Hull, and Rademacher Helpers -/

private lemma ae_smul_count_iff {β : Type*} [MeasurableSpace β] {c : ℝ≥0} (hc : c ≠ 0)
    {P : β → Prop} :
    (∀ᵐ x ∂(c • (Measure.count : Measure β)), P x) ↔ ∀ x, P x := by
  rw [ae_iff, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero,
    or_iff_right (ENNReal.coe_ne_zero.2 hc), ← ae_iff, Measure.ae_count_iff]

private lemma basisLp_coeFn {N : ℕ} (p : ℝ≥0∞) (j x : Fin N) :
    ((MemLp.of_discrete (μ := Measure.count)).toLp (Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 : ℝ)) :
      Lp ℝ p (Measure.count : Measure (Fin N))) x =
      Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 : ℝ) x :=
  Measure.ae_count_iff.mp (MemLp.of_discrete (μ := Measure.count)).coeFn_toLp x

private lemma norm_basisLp_eq_one {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0)
    (hp_top : p ≠ ∞) (j : Fin N) :
    ‖((MemLp.of_discrete (μ := Measure.count)).toLp (Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 : ℝ)) :
      Lp ℝ p (Measure.count : Measure (Fin N)))‖ = 1 := by
  set u : Lp ℝ p (Measure.count : Measure (Fin N)) :=
    (MemLp.of_discrete (μ := Measure.count)).toLp (Pi.single j (1 : ℝ))
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpow : ‖u‖ ^ p.toReal = 1 := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top u, integral_count]
    have hsum : ∑ x : Fin N, ‖u x‖ ^ p.toReal = ∑ x : Fin N, if x = j then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.norm_eq_abs, basisLp_coeFn]
      by_cases hx : x = j
      · subst hx
        simp
      · simp [hx, Real.zero_rpow hpr.ne']
    rw [hsum]
    simp
  calc
    ‖u‖ = (‖u‖ ^ p.toReal) ^ p.toReal⁻¹ := (Real.rpow_rpow_inv (norm_nonneg u) hpr.ne').symm
    _ = 1 := by rw [hpow, Real.one_rpow]

private lemma uniform_avg_mem_convexHull_and_dist_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hn : 0 < n) (v : Fin n → E) (hv : ∀ j, ‖v j‖ = 1) :
    let f : E := (n : ℝ)⁻¹ • ∑ j : Fin n, v j
    f ∈ convexHull ℝ (Set.range v) ∧ ∀ g ∈ Set.range v, ‖g - f‖ ≤ 2 := by
  intro f
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf_mem : f ∈ convexHull ℝ (Set.range v) := by
    refine mem_convexHull_of_exists_fintype (fun _ ↦ (n : ℝ)⁻¹) v
      (fun _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [hn_pos.ne']) (fun j ↦ ⟨j, rfl⟩) ?_
    rw [← Finset.smul_sum]
  have hf_norm : ‖f‖ ≤ 1 := by
    calc
      ‖f‖ = (n : ℝ)⁻¹ * ‖∑ j : Fin n, v j‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
      _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖v j‖ := by gcongr; exact norm_sum_le _ _
      _ = 1 := by simp [hv, hn_pos.ne']
  refine ⟨hf_mem, ?_⟩
  rintro g ⟨j, rfl⟩
  exact (norm_sub_le (v j) f).trans (by linarith [hv j, hf_norm])

private lemma le_card_univ_sdiff_image {m : ℕ} (idx : Fin m → Fin (2 * m)) :
    m ≤ (Finset.univ \ Finset.image idx Finset.univ).card := by
  have hS_card : (Finset.image idx Finset.univ).card ≤ m :=
    Finset.card_image_le.trans_eq (by simp)
  have hS_le : (Finset.image idx Finset.univ).card ≤
      (Finset.univ : Finset (Fin (2 * m))).card := Finset.card_le_univ _
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin] at hS_le ⊢
  omega

private lemma lp_sum_coeFn_smul_count {β : Type*} [MeasurableSpace β]
    {p : ℝ≥0∞} {ι : Type*} {c : ℝ≥0} (hc : c ≠ 0) (s : Finset ι) (a : ι → ℝ)
    (u : ι → Lp ℝ p (c • (Measure.count : Measure β))) (x : β) :
    (∑ i ∈ s, a i • u i) x = ∑ i ∈ s, a i * u i x := by
  have hsum := (ae_smul_count_iff hc).mp (Lp.coeFn_fun_finsetSum s (fun i ↦ a i • u i)) x
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsm := (ae_smul_count_iff hc).mp (Lp.coeFn_smul (a i) (u i)) x
  simpa [smul_eq_mul] using hsm

/-! ### Realization on `ℓ^p(Fin 2)` -/

private lemma donahue_finTwo_case (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    let e0 : Lp ℝ p (Measure.count : Measure (Fin 2)) :=
      (MemLp.of_discrete (μ := Measure.count)).toLp (Pi.single 0 (1 : ℝ))
    let e1 : Lp ℝ p (Measure.count : Measure (Fin 2)) :=
      (MemLp.of_discrete (μ := Measure.count)).toLp (Pi.single 1 (1 : ℝ))
    let A : Set (Lp ℝ p (Measure.count : Measure (Fin 2))) := {e0, e1}
    let f : Lp ℝ p (Measure.count : Measure (Fin 2)) := (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1
    f ∈ convexHull ℝ A ∧ f ∉ A ∧ ∀ g ∈ A, ‖g - f‖ ≤ 1 := by
  intro e0 e1 A f
  have hf_mem : f ∈ convexHull ℝ A :=
    convex_convexHull ℝ A (subset_convexHull ℝ A (by simp [A]))
      (subset_convexHull ℝ A (by simp [A])) (by norm_num) (by norm_num) (by norm_num)
  have hf_val : ∀ x : Fin 2, f x = (1 / 2 : ℝ) * e0 x + (1 / 2 : ℝ) * e1 x := fun x ↦ by
    have ha1 := Measure.ae_count_iff.mp (Lp.coeFn_add ((1 / 2 : ℝ) • e0) ((1 / 2 : ℝ) • e1)) x
    have ha2 := Measure.ae_count_iff.mp (Lp.coeFn_smul (1 / 2 : ℝ) e0) x
    have ha3 := Measure.ae_count_iff.mp (Lp.coeFn_smul (1 / 2 : ℝ) e1) x
    change ((1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1) x = _
    rw [ha1]
    simp only [Pi.add_apply]
    rw [ha2, ha3]
    simp only [Pi.smul_apply, smul_eq_mul]
  have hf_not : f ∉ A := by
    rintro (h | h)
    · have h0 := congrArg (fun u : Lp ℝ p _ ↦ u 1) h
      have hL := hf_val 1
      rw [basisLp_coeFn, basisLp_coeFn] at hL
      have hR := basisLp_coeFn p (0 : Fin 2) 1
      norm_num [Pi.single_apply] at h0 hL hR
      linarith
    · have h0 := congrArg (fun u : Lp ℝ p _ ↦ u 0) h
      have hL := hf_val 0
      rw [basisLp_coeFn, basisLp_coeFn] at hL
      have hR := basisLp_coeFn p (1 : Fin 2) 0
      norm_num [Pi.single_apply] at h0 hL hR
      linarith
  have hbd : ∀ g ∈ A, ‖g - f‖ ≤ 1 := by
    intro g hg
    have hn0 : ‖e0‖ = 1 := norm_basisLp_eq_one hp0 hp_top 0
    have hn1 : ‖e1‖ = 1 := norm_basisLp_eq_one hp0 hp_top 1
    rcases hg with rfl | rfl
    · rw [show e0 - f = (1 / 2 : ℝ) • e0 - (1 / 2 : ℝ) • e1 by dsimp only [f]; module]
      calc
        ‖(1 / 2 : ℝ) • e0 - (1 / 2 : ℝ) • e1‖
            ≤ ‖(1 / 2 : ℝ) • e0‖ + ‖(1 / 2 : ℝ) • e1‖ := norm_sub_le _ _
        _ = 1 := by
          rw [norm_smul, norm_smul, hn0, hn1, Real.norm_eq_abs]
          norm_num
    · rw [show e1 - f = (1 / 2 : ℝ) • e1 - (1 / 2 : ℝ) • e0 by dsimp only [f]; module]
      calc
        ‖(1 / 2 : ℝ) • e1 - (1 / 2 : ℝ) • e0‖
            ≤ ‖(1 / 2 : ℝ) • e1‖ + ‖(1 / 2 : ℝ) • e0‖ := norm_sub_le _ _
        _ = 1 := by
          rw [norm_smul, norm_smul, hn0, hn1, Real.norm_eq_abs]
          norm_num
  exact ⟨hf_mem, hf_not, hbd⟩

/-- **Midpoint realization on `ℓ^p(Fin 2)`** for both `1 < p ≤ 2` (`p = 3 / 2`) and `2 ≤ p < ∞`
(`p = 3`): for the standard basis `A = {e₀, e₁}` and midpoint `f = (1 / 2) • e₀ + (1 / 2) • e₁`,
one has `f ∈ convexHull ℝ A`, `f ∉ A`, and `‖g - f‖ ≤ 1` for every `g ∈ A`. -/
theorem donahue_finTwo_midpoint :
    let p₁ : ℝ≥0∞ := ENNReal.ofReal (3 / 2)
    let e₁0 : Lp ℝ p₁ (Measure.count : Measure (Fin 2)) :=
      (MemLp.of_discrete (μ := Measure.count)).toLp (Pi.single 0 (1 : ℝ))
    let e₁1 : Lp ℝ p₁ (Measure.count : Measure (Fin 2)) :=
      (MemLp.of_discrete (μ := Measure.count)).toLp (Pi.single 1 (1 : ℝ))
    let A₁ : Set (Lp ℝ p₁ (Measure.count : Measure (Fin 2))) := {e₁0, e₁1}
    let f₁ : Lp ℝ p₁ (Measure.count : Measure (Fin 2)) := (1 / 2 : ℝ) • e₁0 + (1 / 2 : ℝ) • e₁1
    let p₂ : ℝ≥0∞ := 3
    let e₂0 : Lp ℝ p₂ (Measure.count : Measure (Fin 2)) :=
      (MemLp.of_discrete (μ := Measure.count)).toLp (Pi.single 0 (1 : ℝ))
    let e₂1 : Lp ℝ p₂ (Measure.count : Measure (Fin 2)) :=
      (MemLp.of_discrete (μ := Measure.count)).toLp (Pi.single 1 (1 : ℝ))
    let A₂ : Set (Lp ℝ p₂ (Measure.count : Measure (Fin 2))) := {e₂0, e₂1}
    let f₂ : Lp ℝ p₂ (Measure.count : Measure (Fin 2)) := (1 / 2 : ℝ) • e₂0 + (1 / 2 : ℝ) • e₂1
    (f₁ ∈ convexHull ℝ A₁ ∧ f₁ ∉ A₁ ∧ ∀ g ∈ A₁, ‖g - f₁‖ ≤ 1) ∧
    (f₂ ∈ convexHull ℝ A₂ ∧ f₂ ∉ A₂ ∧ ∀ g ∈ A₂, ‖g - f₂‖ ≤ 1) := by
  have hp1_fact : Fact (1 ≤ ENNReal.ofReal (3 / 2)) :=
    ⟨by simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 3 / 2)⟩
  have hp2_fact : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact ⟨donahue_finTwo_case (ENNReal.ofReal (3 / 2)) (by simp) ENNReal.ofReal_ne_top,
    donahue_finTwo_case 3 (by norm_num) (by norm_num)⟩

/-! ### Asymptotic Sharpness Lower Bound for `1 < p ≤ 2` -/

/-- **Asymptotic sharpness lower bound for `1 < p ≤ 2`**: for every `m ≥ 1` and `1 < p ≤ 2` with
`1 / p.toReal + 1 / q = 1`, on `Fin (2 * m)` with counting measure, the standard basis
`A = {e_j}` has `‖g - f‖ ≤ 2` around `f = (2 * m)⁻¹ • ∑ j, e_j ∈ convexHull ℝ A`, yet every
`m`-term convex combination of elements of `A` has `L^p` distance at least
`(1 / 2) * (m : ℝ) ^ (-(1 / q))` from `f`. -/
theorem donahue_sharp_le_two {m : ℕ} (hm : 0 < m) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp2 : p ≤ 2) {q : ℝ} (hq : 1 / p.toReal + 1 / q = 1) :
    let n : ℕ := 2 * m
    let e : Fin n → Lp ℝ p (Measure.count : Measure (Fin n)) :=
      fun j ↦ (MemLp.of_discrete (μ := Measure.count)).toLp (Pi.single j (1 : ℝ))
    let A : Set (Lp ℝ p (Measure.count : Measure (Fin n))) := Set.range e
    let f : Lp ℝ p (Measure.count : Measure (Fin n)) := (n : ℝ)⁻¹ • ∑ j : Fin n, e j
    (∀ g ∈ A, ‖g - f‖ ≤ 2) ∧ f ∈ convexHull ℝ A ∧
      ∀ (w : Fin m → ℝ) (a : Fin m → Lp ℝ p (Measure.count : Measure (Fin n))),
        (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, a i ∈ A) →
          (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / q)) ≤ ‖(∑ i, w i • a i) - f‖ := by
  intro n e A f
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by norm_num)).ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hn_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_nat
  -- Step 1: Membership of the barycenter `f` in `convexHull ℝ A` and radius bound `‖g - f‖ ≤ 2`.
  have he_norm : ∀ j : Fin n, ‖e j‖ = 1 := fun j ↦ norm_basisLp_eq_one hp0 hp_top j
  obtain ⟨hf_mem, hdist⟩ := uniform_avg_mem_convexHull_and_dist_le hn_nat e he_norm
  refine ⟨hdist, hf_mem, ?_⟩
  -- Step 2: Evaluate the error on the complement `T` of the `m`-element support `S`.
  intro w a _hw0 _hw1 haA
  choose idx hidx using haA
  let S : Finset (Fin n) := Finset.image idx Finset.univ
  let T : Finset (Fin n) := Finset.univ \ S
  have hT_card : m ≤ T.card := le_card_univ_sdiff_image idx
  have hcoeff : ∀ x ∈ T, ((∑ i : Fin m, w i • a i) - f) x = -(n : ℝ)⁻¹ := fun x hxT ↦ by
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hxT).2
    have hx_ne : ∀ i : Fin m, idx i ≠ x := fun i hix ↦
      hxS (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hix⟩)
    have hae_sub := Measure.ae_count_iff.mp (Lp.coeFn_sub (∑ i : Fin m, w i • a i) f) x
    have hsum_ae := Measure.ae_count_iff.mp
      (Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin m ↦ w i • a i)) x
    rw [hae_sub, Pi.sub_apply, hsum_ae]
    have hsum0 : ∑ i : Fin m, (w i • a i) x = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have hsm := Measure.ae_count_iff.mp (Lp.coeFn_smul (w i) (a i)) x
      rw [hsm, Pi.smul_apply, smul_eq_mul, ← hidx i, basisLp_coeFn, Pi.single_apply]
      split_ifs with h
      · exact absurd h.symm (hx_ne i)
      · ring
    have hf_x : f x = (n : ℝ)⁻¹ := by
      have hae_smul := Measure.ae_count_iff.mp (Lp.coeFn_smul (n : ℝ)⁻¹ (∑ j : Fin n, e j)) x
      have hae_sum := Measure.ae_count_iff.mp (Lp.coeFn_fun_finsetSum Finset.univ e) x
      rw [hae_smul, Pi.smul_apply, smul_eq_mul, hae_sum]
      dsimp only
      have hsum_e : ∑ j : Fin n, e j x = 1 := by
        trans ∑ j : Fin n, if x = j then (1 : ℝ) else 0
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [basisLp_coeFn, Pi.single_apply]
        · simp
      rw [hsum_e, mul_one]
    simp only [hsum0, hf_x, zero_sub]
  -- Step 3: Lower-bound the `p`-th power of the norm over `T` and take `p`-th roots.
  have hnorm_rpow : (m : ℝ) * (n : ℝ) ^ (-p.toReal) ≤ ‖(∑ i, w i • a i) - f‖ ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top _, integral_count]
    simp only [Real.norm_eq_abs]
    calc
      (m : ℝ) * (n : ℝ) ^ (-p.toReal)
          ≤ (T.card : ℝ) * (n : ℝ) ^ (-p.toReal) := by gcongr
      _ = ∑ _x ∈ T, |-(n : ℝ)⁻¹| ^ p.toReal := by
          rw [abs_neg, abs_of_pos (inv_pos.mpr hn_pos), Real.inv_rpow hn_pos.le,
            ← Real.rpow_neg hn_pos.le, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ T, |((∑ i, w i • a i) - f) x| ^ p.toReal :=
          Finset.sum_congr rfl fun x hxT ↦ by rw [hcoeff x hxT]
      _ ≤ ∑ x : Fin n, |((∑ i, w i • a i) - f) x| ^ p.toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hroot := Real.rpow_le_rpow (by positivity) hnorm_rpow (inv_nonneg.mpr hpr.le)
  rw [Real.rpow_rpow_inv (norm_nonneg _) hpr.ne',
    Real.mul_rpow hm_pos.le (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le, show -p.toReal * p.toReal⁻¹ = -1 by field_simp [hpr.ne'],
    Real.rpow_neg_one] at hroot
  have hq_exp : 1 / q = 1 - p.toReal⁻¹ := by linarith [one_div p.toReal, one_div q, hq]
  have hrate : (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / q)) = (m : ℝ) ^ p.toReal⁻¹ * (n : ℝ)⁻¹ := by
    rw [hq_exp, show n = 2 * m from rfl, Nat.cast_mul, Nat.cast_ofNat, mul_inv,
      ← Real.rpow_neg_one (m : ℝ), ← mul_assoc, mul_comm ((m : ℝ) ^ p.toReal⁻¹) (2 : ℝ)⁻¹,
      mul_assoc, ← Real.rpow_add hm_pos, one_div]
    congr 1
    congr 1
    ring
  linarith

/-! ### Asymptotic Sharpness Lower Bound for `2 ≤ p < ∞` -/

private lemma sum_rademacher_mul {n : ℕ} (j₁ j₂ : Fin n) :
    ∑ x : Fin n → Bool, (if x j₁ then (1 : ℝ) else -1) * (if x j₂ then (1 : ℝ) else -1) =
      if j₁ = j₂ then (2 ^ n : ℝ) else 0 := by
  by_cases h : j₁ = j₂
  · subst h
    simp only [ite_true]
    calc
      ∑ x : Fin n → Bool, (if x j₁ then (1 : ℝ) else -1) * (if x j₁ then (1 : ℝ) else -1)
          = ∑ _x : Fin n → Bool, (1 : ℝ) :=
            Finset.sum_congr rfl fun x _ ↦ by cases x j₁ <;> simp
      _ = (2 ^ n : ℝ) := by simp
  · simp only [h, ↓reduceIte]
    let σ : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x j₁ (!x j₁)
    have hσ_inv : Function.Involutive σ := fun x ↦ by
      ext k
      by_cases hk : k = j₁
      · subst hk
        simp [σ]
      · simp [σ, hk]
    have hneg : ∀ x : Fin n → Bool,
        (if σ x j₁ then (1 : ℝ) else -1) * (if σ x j₂ then (1 : ℝ) else -1) =
          -((if x j₁ then (1 : ℝ) else -1) * (if x j₂ then (1 : ℝ) else -1)) := fun x ↦ by
      have h1 : σ x j₁ = !x j₁ := Function.update_self j₁ (!x j₁) x
      have h2 : σ x j₂ = x j₂ := Function.update_of_ne (Ne.symm h) (!x j₁) x
      rw [h1, h2]
      cases x j₁ <;> cases x j₂ <;> norm_num
    have hsum_eq : ∑ x : Fin n → Bool,
        (if σ x j₁ then (1 : ℝ) else -1) * (if σ x j₂ then (1 : ℝ) else -1) =
        ∑ x : Fin n → Bool,
          (if x j₁ then (1 : ℝ) else -1) * (if x j₂ then (1 : ℝ) else -1) :=
      Fintype.sum_bijective σ hσ_inv.bijective _ _ fun _ ↦ rfl
    have hsum_neg : ∑ x : Fin n → Bool,
        (if σ x j₁ then (1 : ℝ) else -1) * (if σ x j₂ then (1 : ℝ) else -1) =
        -∑ x : Fin n → Bool,
          (if x j₁ then (1 : ℝ) else -1) * (if x j₂ then (1 : ℝ) else -1) := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith

private lemma rademacher_l2_norm_sq {n : ℕ} (coeff : Fin n → ℝ)
    (u2 : Lp ℝ 2 (((((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0)) • (Measure.count : Measure (Fin n → Bool))))
    (hu2 : ∀ x : Fin n → Bool,
      u2 x = ∑ j : Fin n, coeff j * (if x j then (1 : ℝ) else -1)) :
    ‖u2‖ ^ 2 = ∑ j : Fin n, coeff j ^ 2 := by
  let c : ℝ≥0 := ((2 : ℝ≥0) ^ n)⁻¹
  rw [← Lp.integral_norm_sq_eq_norm_sq u2]
  change ∫ x : Fin n → Bool, ‖u2 x‖ ^ 2 ∂(c • Measure.count) = ∑ j, coeff j ^ 2
  rw [integral_smul_nnreal_measure, integral_count, NNReal.smul_def, smul_eq_mul]
  have hsum : ∑ x : Fin n → Bool, ‖u2 x‖ ^ 2 = (2 ^ n : ℝ) * ∑ j : Fin n, coeff j ^ 2 := by
    calc
      ∑ x : Fin n → Bool, ‖u2 x‖ ^ 2
          = ∑ x : Fin n → Bool, (∑ j : Fin n, coeff j * (if x j then (1 : ℝ) else -1)) ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ by simp [hu2 x, Real.norm_eq_abs]
      _ = ∑ x : Fin n → Bool, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (coeff j₁ * coeff j₂) * ((if x j₁ then (1 : ℝ) else -1) *
              (if x j₂ then (1 : ℝ) else -1)) := Finset.sum_congr rfl fun x _ ↦ by
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
      _ = ∑ j₁ : Fin n, ∑ j₂ : Fin n, (coeff j₁ * coeff j₂) * ∑ x : Fin n → Bool,
            (if x j₁ then (1 : ℝ) else -1) * (if x j₂ then (1 : ℝ) else -1) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ ↦ by rw [← Finset.mul_sum]
      _ = ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (coeff j₁ * coeff j₂) * (if j₁ = j₂ then (2 ^ n : ℝ) else 0) :=
          Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by
            rw [sum_rademacher_mul j₁ j₂]
      _ = (2 ^ n : ℝ) * ∑ j : Fin n, coeff j ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          simp [sq, mul_comm]
  rw [hsum]
  simp only [c, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)), one_mul]

/-- **Asymptotic sharpness lower bound for `2 ≤ p < ∞`**: for every `m ≥ 1` and `2 ≤ p < ∞`, on
`Fin (2 * m) → Bool` with uniform probability measure, the Rademacher dictionary `A = {r_j}`
satisfies `‖g - f‖ ≤ 2` around `f = (2 * m)⁻¹ • ∑ j, r_j ∈ convexHull ℝ A`, yet every `m`-term
convex combination of elements of `A` has `L^p` distance at least
`(1 / 2) * (m : ℝ) ^ (-(1 / 2 : ℝ))` from `f`. -/
theorem donahue_sharp_two_le {m : ℕ} (hm : 0 < m) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    let n : ℕ := 2 * m
    let c : ℝ≥0 := ((2 : ℝ≥0) ^ n)⁻¹
    let μ : Measure (Fin n → Bool) := c • Measure.count
    let r : Fin n → Lp ℝ p μ := fun j ↦
      (MemLp.of_discrete (μ := Measure.count)).smul_measure_nnreal.toLp
        (fun x : Fin n → Bool ↦ if x j then (1 : ℝ) else -1)
    let A : Set (Lp ℝ p μ) := Set.range r
    let f : Lp ℝ p μ := (n : ℝ)⁻¹ • ∑ j : Fin n, r j
    IsProbabilityMeasure μ ∧ (∀ g ∈ A, ‖g - f‖ ≤ 2) ∧ f ∈ convexHull ℝ A ∧
      ∀ (w : Fin m → ℝ) (a : Fin m → Lp ℝ p μ),
        (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, a i ∈ A) →
          (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖(∑ i, w i • a i) - f‖ := by
  intro n c μ r A f
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero n (by norm_num))
  have hn_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_nat
  -- Step 1: Verify `μ` is a probability measure and each Rademacher atom `r j` has unit `L^p` norm.
  have hr_coe : ∀ (q : ℝ≥0∞) (j : Fin n) (x : Fin n → Bool),
      ((MemLp.of_discrete (μ := Measure.count)).smul_measure_nnreal.toLp
        (fun y : Fin n → Bool ↦ if y j then (1 : ℝ) else -1) : Lp ℝ q μ) x =
        if x j then (1 : ℝ) else -1 := fun q j x ↦
    (ae_smul_count_iff hc0).mp ((MemLp.of_discrete (μ := Measure.count)
      (f := fun y : Fin n → Bool ↦ if y j then (1 : ℝ) else -1) (p := q)).smul_measure_nnreal
      (c := c) |>.coeFn_toLp) x
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_natCard, Nat.card_fun,
      Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, ENNReal.smul_def, smul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.coe_inv (pow_ne_zero n (by norm_num))]
    push_cast
    exact ENNReal.inv_mul_cancel (pow_ne_zero n (by norm_num)) (ENNReal.pow_ne_top (by norm_num))⟩
  have hr_norm : ∀ j : Fin n, ‖r j‖ = 1 := fun j ↦ by
    have hpow : ‖r j‖ ^ p.toReal = 1 := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (r j)]
      change ∫ x : Fin n → Bool, ‖r j x‖ ^ p.toReal ∂(c • Measure.count) = 1
      rw [integral_smul_nnreal_measure, integral_count, NNReal.smul_def, smul_eq_mul]
      have hsum : ∑ x : Fin n → Bool, ‖r j x‖ ^ p.toReal = (2 ^ n : ℝ) := by
        calc
          ∑ x : Fin n → Bool, ‖r j x‖ ^ p.toReal
              = ∑ _x : Fin n → Bool, (1 : ℝ) := Finset.sum_congr rfl fun x _ ↦ by
                  rw [hr_coe p j x]
                  split_ifs <;> simp
          _ = (2 ^ n : ℝ) := by simp
      rw [hsum]
      simp only [c, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
      exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
    calc
      ‖r j‖ = (‖r j‖ ^ p.toReal) ^ p.toReal⁻¹ :=
        (Real.rpow_rpow_inv (norm_nonneg (r j)) hpr.ne').symm
      _ = 1 := by rw [hpow, Real.one_rpow]
  obtain ⟨hf_mem, hdist⟩ := uniform_avg_mem_convexHull_and_dist_le hn_nat r hr_norm
  refine ⟨hprob, hdist, hf_mem, ?_⟩
  -- Step 2: Expand any `m`-term convex combination minus `f` in the Rademacher basis.
  intro w a _hw0 _hw1 haA
  choose idx hidx using haA
  let S : Finset (Fin n) := Finset.image idx Finset.univ
  let T : Finset (Fin n) := Finset.univ \ S
  have hT_card : m ≤ T.card := le_card_univ_sdiff_image idx
  let coeff : Fin n → ℝ := fun j ↦ (∑ i : Fin m, if idx i = j then w i else 0) - (n : ℝ)⁻¹
  have hdiff_eq : (∑ i : Fin m, w i • a i) - f = ∑ j : Fin n, coeff j • r j := by
    have h1 : ∑ i : Fin m, w i • a i =
        ∑ j : Fin n, (∑ i : Fin m, if idx i = j then w i else 0) • r j := by
      have hwa : ∀ i : Fin m, w i • a i =
          ∑ j : Fin n, (if idx i = j then w i else 0) • r j := fun i ↦ by
        simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hidx i]
      simp_rw [hwa]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
    have h2 : f = ∑ j : Fin n, (n : ℝ)⁻¹ • r j := by
      dsimp only [f]
      rw [Finset.smul_sum]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
  -- Step 3: Compare `L^p(μ)` to `L^2(μ)` and evaluate `‖u2‖^2` by Rademacher orthogonality.
  let r2 : Fin n → Lp ℝ 2 μ := fun j ↦
    (MemLp.of_discrete (μ := Measure.count)).smul_measure_nnreal.toLp
      (fun x : Fin n → Bool ↦ if x j then (1 : ℝ) else -1)
  let u2 : Lp ℝ 2 μ := ∑ j : Fin n, coeff j • r2 j
  have hu2_ae : ∀ x : Fin n → Bool,
      u2 x = ∑ j : Fin n, coeff j * (if x j then (1 : ℝ) else -1) := fun x ↦ by
    rw [lp_sum_coeFn_smul_count hc0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hr_coe 2 j x]
  have hdiff_ae : ∀ x : Fin n → Bool, ((∑ i : Fin m, w i • a i) - f) x = u2 x := fun x ↦ by
    rw [hdiff_eq, lp_sum_coeFn_smul_count hc0, hu2_ae x]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hr_coe p j x]
  have hl2_le_lp : ‖u2‖ ≤ ‖(∑ i : Fin m, w i • a i) - f‖ := by
    have heLp := eLpNorm_le_eLpNorm_of_exponent_le
      (f := ⇑((∑ i : Fin m, w i • a i) - f)) (μ := μ) hp
    have heq_u2 : eLpNorm ⇑u2 2 μ = eLpNorm ⇑((∑ i : Fin m, w i • a i) - f) 2 μ :=
      eLpNorm_congr_ae (Eventually.of_forall fun x ↦ (hdiff_ae x).symm)
    rw [Lp.norm_def, Lp.norm_def, heq_u2]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp
  have hu2_sq : ‖u2‖ ^ 2 = ∑ j : Fin n, coeff j ^ 2 := rademacher_l2_norm_sq coeff u2 hu2_ae
  -- Step 4: Restrict the Parseval sum to `T` (where `coeff j = -(2m)⁻¹`) and take square roots.
  have hcT : ∀ j ∈ T, coeff j = -(n : ℝ)⁻¹ := fun j hjT ↦ by
    have hjS : j ∉ S := (Finset.mem_sdiff.mp hjT).2
    have hsum0 : ∑ i : Fin m, (if idx i = j then w i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hix
        · exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hix⟩) hjS
        · rfl
    simp [coeff, hsum0]
  have hsq_ge : (m : ℝ) * (n : ℝ) ^ (-2 : ℤ) ≤ ‖u2‖ ^ 2 := by
    rw [hu2_sq]
    calc
      (m : ℝ) * (n : ℝ) ^ (-2 : ℤ)
          ≤ (T.card : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by gcongr
      _ = ∑ j ∈ T, coeff j ^ 2 := by
          have hterm : ∀ j ∈ T, coeff j ^ 2 = (n : ℝ) ^ (-2 : ℤ) := fun j hjT ↦ by
            rw [hcT j hjT, neg_sq, inv_pow, ← zpow_natCast, ← zpow_neg]
            norm_num
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin n, coeff j ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt : (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖u2‖ := by
    have h1 := Real.sqrt_le_sqrt hsq_ge
    rw [Real.sqrt_sq (norm_nonneg u2)] at h1
    have hlhs : Real.sqrt ((m : ℝ) * (n : ℝ) ^ (-2 : ℤ)) =
        (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show (n : ℝ) ^ (-2 : ℤ) = (n : ℝ)⁻¹ ^ 2 by rw [zpow_neg, inv_pow]; norm_num,
        Real.sqrt_mul hm_pos.le, Real.sqrt_sq (inv_nonneg.mpr hn_pos.le),
        Real.sqrt_eq_rpow, show n = 2 * m from rfl, Nat.cast_mul, Nat.cast_ofNat, mul_inv,
        ← Real.rpow_neg_one (m : ℝ), ← mul_assoc, mul_comm ((m : ℝ) ^ (1 / 2 : ℝ)) (2 : ℝ)⁻¹,
        mul_assoc, ← Real.rpow_add hm_pos, one_div]
      congr 1
      congr 1
      norm_num
    linarith
  exact hsqrt.trans hl2_le_lp

end PaperLib.Analysis.Approximation
