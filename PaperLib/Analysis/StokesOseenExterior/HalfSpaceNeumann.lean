/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.PoissonHalfSpace

/-!
# Real $L^p$ Multipliers, Cross-Exponent Contractions, and Half-Space Stokes Upgrades

This module provides general $L^p$ contraction and cross-exponent regularity tools under standard
Lean axioms:

1. **Bounded real $L^p$ multipliers and limit uniqueness** (`mulRealLp`, `coeFn_mulRealLp`,
   `norm_mulRealLp_le`, `mulRealLp_ae_congr`, `ae_eq_of_tendsto_Lp_of_ae_eq`): bounded real-valued
   measurable multipliers on `Lp ℂ p μ` and almost-everywhere identification of $L^{p_1}$ and
   $L^{p_2}$ limits of a.e.-agreeing sequences via `tendstoInMeasure_of_tendsto_Lp`.
2. **Cross-exponent Banach contraction regularity upgrade**
   (`exists_fixedPoint_ae_eq_of_contraction`, `memLp_of_fixedPoint_contraction`): for any pair of
   exponents $1 \le p_1, p_2 \le \infty$ and compatible strict contractions $T_1, T_2$ (with
   arbitrary contraction constants $r_1, r_2 \in [0, 1)$) on a finite $L^p$ product space
   `ι → Lp E p μ`, every fixed point of $T_1$ agrees a.e. with the fixed point of $T_2$ and hence
   belongs to $L^{p_2}(\mu; E)$.
3. **Half-space Stokes Neumann series regularity upgrade** (`halfSpace_stokes_neumann_upgrade`):
   specialization to small Lipschitz perturbations of the half-space Stokes solution operators
   `stokesHalfSpaceGradP` and `stokesHalfSpaceHess` on $H \subset \mathbb{R} \times \mathbb{R}^2$.

## Main definitions

* `PaperLib.Analysis.StokesOseenExterior.mulRealLp`

## Main results

* `PaperLib.Analysis.StokesOseenExterior.coeFn_mulRealLp`,
  `PaperLib.Analysis.StokesOseenExterior.mulRealLp_zero`,
  `PaperLib.Analysis.StokesOseenExterior.mulRealLp_add`,
  `PaperLib.Analysis.StokesOseenExterior.mulRealLp_sub`,
  `PaperLib.Analysis.StokesOseenExterior.mulRealLp_smul`,
  `PaperLib.Analysis.StokesOseenExterior.norm_mulRealLp_le`,
  `PaperLib.Analysis.StokesOseenExterior.mulRealLp_ae_congr`
* `PaperLib.Analysis.StokesOseenExterior.ae_eq_of_tendsto_Lp_of_ae_eq`
* `PaperLib.Analysis.StokesOseenExterior.exists_fixedPoint_ae_eq_of_contraction`,
  `PaperLib.Analysis.StokesOseenExterior.memLp_of_fixedPoint_contraction`
* `PaperLib.Analysis.StokesOseenExterior.halfSpace_stokes_neumann_upgrade`

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014.
* S. Ukai, *A solution formula for the Stokes equation in $\mathbb{R}^n_+$*, Comm. Pure Appl. Math.
  40 (1987), 611–621.
* H. Kozono, *Global $L^n$-solution and its decay property for the Navier–Stokes equations in
  half-space $\mathbb{R}^n_+$*, J. Differential Equations 79 (1989), 79–88.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory
open scoped ENNReal Topology

namespace PaperLib.Analysis.StokesOseenExterior

open TauCeti.PDE

/-! ### Section 1: Bounded Real Multipliers on `Lp ℂ p μ` and Limit Uniqueness -/

section MulRealLp

/-- Pointwise multiplication of an `Lp ℂ p μ` function by an a.e.-bounded real measurable
multiplier `m` with `|m x| ≤ C`. -/
def mulRealLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {m : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable m μ)
    (hbd : ∀ᵐ x ∂μ, |m x| ≤ C) (u : Lp ℂ p μ) : Lp ℂ p μ :=
  ((Lp.memLp u).norm.const_mul C |>.mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul (Lp.aestronglyMeasurable u))
    (by
      filter_upwards [hbd] with x hx
      rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))).toLp
    (fun x ↦ (m x : ℂ) * u x)

/-- Almost-everywhere evaluation formula for `mulRealLp`. -/
theorem coeFn_mulRealLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {m : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable m μ)
    (hbd : ∀ᵐ x ∂μ, |m x| ≤ C) (u : Lp ℂ p μ) :
    (mulRealLp hm hbd u : α → ℂ) =ᵐ[μ] fun x ↦ (m x : ℂ) * u x :=
  MemLp.coeFn_toLp _

/-- `mulRealLp` maps `0` to `0`. -/
@[simp]
theorem mulRealLp_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {m : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable m μ)
    (hbd : ∀ᵐ x ∂μ, |m x| ≤ C) :
    mulRealLp hm hbd (0 : Lp ℂ p μ) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulRealLp hm hbd (0 : Lp ℂ p μ), Lp.coeFn_zero ℂ p μ] with x h1 h2
  rw [h1, h2, Pi.zero_apply, mul_zero]

/-- `mulRealLp` preserves addition. -/
theorem mulRealLp_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {m : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable m μ)
    (hbd : ∀ᵐ x ∂μ, |m x| ≤ C) (u v : Lp ℂ p μ) :
    mulRealLp hm hbd (u + v) = mulRealLp hm hbd u + mulRealLp hm hbd v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulRealLp hm hbd (u + v),
    Lp.coeFn_add (mulRealLp hm hbd u) (mulRealLp hm hbd v),
    coeFn_mulRealLp hm hbd u, coeFn_mulRealLp hm hbd v, Lp.coeFn_add u v]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]

/-- `mulRealLp` preserves subtraction. -/
theorem mulRealLp_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {m : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable m μ)
    (hbd : ∀ᵐ x ∂μ, |m x| ≤ C) (u v : Lp ℂ p μ) :
    mulRealLp hm hbd (u - v) = mulRealLp hm hbd u - mulRealLp hm hbd v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulRealLp hm hbd (u - v),
    Lp.coeFn_sub (mulRealLp hm hbd u) (mulRealLp hm hbd v),
    coeFn_mulRealLp hm hbd u, coeFn_mulRealLp hm hbd v, Lp.coeFn_sub u v]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h3, h4, h5, Pi.sub_apply, mul_sub]

/-- `mulRealLp` commutes with complex scalar multiplication. -/
theorem mulRealLp_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {m : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable m μ)
    (hbd : ∀ᵐ x ∂μ, |m x| ≤ C) (c : ℂ) (u : Lp ℂ p μ) :
    mulRealLp hm hbd (c • u) = c • mulRealLp hm hbd u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulRealLp hm hbd (c • u),
    Lp.coeFn_smul c (mulRealLp hm hbd u),
    coeFn_mulRealLp hm hbd u, Lp.coeFn_smul c u] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]
  ring

/-- Operator-norm bound `‖mulRealLp hm hbd u‖ ≤ C * ‖u‖` when `0 ≤ C`. -/
theorem norm_mulRealLp_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {m : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable m μ) (hC : 0 ≤ C)
    (hbd : ∀ᵐ x ∂μ, |m x| ≤ C) (u : Lp ℂ p μ) :
    ‖mulRealLp hm hbd u‖ ≤ C * ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hle_ae : ∀ᵐ x ∂μ, ‖(m x : ℂ) * u x‖ ≤ ‖(C : ℂ) * u x‖ := by
    filter_upwards [hbd] with x hx
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hel : eLpNorm (mulRealLp hm hbd u : α → ℂ) p μ ≤
      ENNReal.ofReal C * eLpNorm (u : α → ℂ) p μ := by
    calc eLpNorm (mulRealLp hm hbd u : α → ℂ) p μ
        = eLpNorm (fun x ↦ (m x : ℂ) * u x) p μ := eLpNorm_congr_ae (coeFn_mulRealLp hm hbd u)
      _ ≤ eLpNorm (fun x ↦ (C : ℂ) * u x) p μ := eLpNorm_mono_ae
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul (Lp.aestronglyMeasurable u))
          hle_ae
      _ = ENNReal.ofReal C * eLpNorm (u : α → ℂ) p μ := by
          rw [show (fun x ↦ (C : ℂ) * u x) = (C : ℂ) • (u : α → ℂ) from rfl,
            eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC]
  calc (eLpNorm (mulRealLp hm hbd u : α → ℂ) p μ).toReal
      ≤ (ENNReal.ofReal C * eLpNorm (u : α → ℂ) p μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hel
    _ = C * (eLpNorm (u : α → ℂ) p μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- Cross-exponent a.e. congruence for `mulRealLp`. -/
theorem mulRealLp_ae_congr {α : Type*} [MeasurableSpace α] {μ : Measure α} {p₁ p₂ : ℝ≥0∞}
    {m : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable m μ)
    (hbd : ∀ᵐ x ∂μ, |m x| ≤ C) {u₁ : Lp ℂ p₁ μ} {u₂ : Lp ℂ p₂ μ}
    (heq : (u₁ : α → ℂ) =ᵐ[μ] (u₂ : α → ℂ)) :
    (mulRealLp hm hbd u₁ : α → ℂ) =ᵐ[μ] (mulRealLp hm hbd u₂ : α → ℂ) := by
  filter_upwards [coeFn_mulRealLp hm hbd u₁, coeFn_mulRealLp hm hbd u₂, heq] with x h1 h2 h3
  rw [h1, h2, h3]

/-- If two sequences in `Lp E p₁ μ` and `Lp E p₂ μ` agree a.e. at every index `n` and converge
in their respective `Lp` norms to `g₁` and `g₂`, then `g₁ =ᵐ[μ] g₂`. -/
theorem ae_eq_of_tendsto_Lp_of_ae_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {u₁ : ℕ → Lp E p₁ μ} {u₂ : ℕ → Lp E p₂ μ} {g₁ : Lp E p₁ μ} {g₂ : Lp E p₂ μ}
    (h1 : Tendsto u₁ atTop (𝓝 g₁)) (h2 : Tendsto u₂ atTop (𝓝 g₂))
    (heq : ∀ n, (u₁ n : α → E) =ᵐ[μ] (u₂ n : α → E)) :
    (g₁ : α → E) =ᵐ[μ] (g₂ : α → E) :=
  tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp h1)
    ((tendstoInMeasure_of_tendsto_Lp h2).congr_left fun n ↦ (heq n).symm)

end MulRealLp

/-! ### Section 2: Abstract Cross-Exponent Contraction Regularity Upgrade -/

section CrossExponentContraction

private lemma picard_geom_bound {V : Type*} [AddCommGroup V] (N : V → ℝ)
    (T : V → V) {r : ℝ} (hr_nn : 0 ≤ r)
    (hT : ∀ x y, N (T x - T y) ≤ r * N (x - y)) :
    let seq : ℕ → V := Nat.rec 0 fun _ x ↦ T x
    ∀ n, N (seq (n + 1) - seq n) ≤ N (seq 1) * r ^ n := by
  intro seq n
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    calc N (seq (n + 2) - seq (n + 1))
        = N (T (seq (n + 1)) - T (seq n)) := rfl
      _ ≤ r * N (seq (n + 1) - seq n) := hT _ _
      _ ≤ r * (N (seq 1) * r ^ n) := mul_le_mul_of_nonneg_left ih hr_nn
      _ = N (seq 1) * r ^ (n + 1) := by ring

private lemma picard_limit_exists {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [CompleteSpace E] [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : (ι → Lp E p μ) → (ι → Lp E p μ)) {r : ℝ} (hr_nn : 0 ≤ r) (hr : r < 1)
    (hT : ∀ X Y : ι → Lp E p μ,
      (∑ k : ι, ‖T X k - T Y k‖) ≤ r * ∑ k : ι, ‖X k - Y k‖) :
    let seq : ℕ → (ι → Lp E p μ) := Nat.rec 0 fun _ x ↦ T x
    ∃ X : ι → Lp E p μ, T X = X ∧ ∀ k : ι, Tendsto (fun n ↦ seq n k) atTop (𝓝 (X k)) := by
  intro seq
  let N : (ι → Lp E p μ) → ℝ := fun X ↦ ∑ k : ι, ‖X k‖
  have hN_nn (X : ι → Lp E p μ) : 0 ≤ N X := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hnorm_le (X : ι → Lp E p μ) (k : ι) : ‖X k‖ ≤ N X :=
    Finset.single_le_sum (f := fun j : ι ↦ ‖X j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
  have hgeom := picard_geom_bound N T hr_nn hT
  have hlim (k : ι) : ∃ g, Tendsto (fun n ↦ seq n k) atTop (𝓝 g) :=
    cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric r (N (seq 1)) hr fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      exact (hnorm_le (seq (n + 1) - seq n) k).trans (hgeom n)
  let X : ι → Lp E p μ := fun k ↦ (hlim k).choose
  have hX_tend (k : ι) : Tendsto (fun n ↦ seq n k) atTop (𝓝 (X k)) := (hlim k).choose_spec
  have hN_tend : Tendsto (fun n ↦ N (seq n - X)) atTop (𝓝 0) := by
    classical
    have hsum : ∀ s : Finset ι, Tendsto (fun n ↦ ∑ k ∈ s, ‖seq n k - X k‖) atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]
        simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 (hX_tend k)).add ih
    exact hsum Finset.univ
  have hX_fix_norm : N (X - T X) = 0 := by
    refine le_antisymm ?_ (hN_nn _)
    have hlim_rhs : Tendsto (fun n ↦ N (seq (n + 1) - X) + r * N (seq n - X)) atTop (𝓝 0) := by
      have hshift := hN_tend.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_apply, mul_zero, add_zero] using hshift.add (hN_tend.const_mul r)
    refine ge_of_tendsto hlim_rhs (Eventually.of_forall fun n ↦ ?_)
    have htri : N (X - T X) ≤ N (seq (n + 1) - X) + N (T (seq n) - T X) := by
      dsimp only [N, Pi.sub_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc ‖X k - T X k‖
          = ‖(X k - seq (n + 1) k) + (T (seq n) k - T X k)‖ := by
            congr 1; change _ = (X k - T (seq n) k) + (T (seq n) k - T X k); abel
        _ ≤ ‖X k - seq (n + 1) k‖ + ‖T (seq n) k - T X k‖ := norm_add_le _ _
        _ = ‖seq (n + 1) k - X k‖ + ‖T (seq n) k - T X k‖ := by rw [norm_sub_rev]
    exact htri.trans (add_le_add le_rfl (hT (seq n) X))
  have hTX : T X = X := by
    funext k
    symm
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
      ((hnorm_le (X - T X) k).trans_eq hX_fix_norm) (norm_nonneg _)))
  exact ⟨X, hTX, hX_tend⟩

/-- **Cross-exponent Banach contraction regularity upgrade on finite `Lp` product spaces**:
if `T₁` and `T₂` are strict contractions (with arbitrary factors `r₁ < 1` and `r₂ < 1` in the
$\ell^1$-product norm) on `ι → Lp E p₁ μ` and `ι → Lp E p₂ μ` that preserve almost-everywhere
equality across exponents `p₁` and `p₂`, then any fixed point `X` of `T₁` agrees a.e.
coordinatewise with a fixed point `Y` of `T₂`. -/
theorem exists_fixedPoint_ae_eq_of_contraction {α E ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [CompleteSpace E] [Fintype ι]
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {T₁ : (ι → Lp E p₁ μ) → (ι → Lp E p₁ μ)}
    {T₂ : (ι → Lp E p₂ μ) → (ι → Lp E p₂ μ)}
    {r₁ r₂ : ℝ} (hr₁_nn : 0 ≤ r₁) (hr₁ : r₁ < 1) (hr₂_nn : 0 ≤ r₂) (hr₂ : r₂ < 1)
    (hT₁ : ∀ X Y : ι → Lp E p₁ μ,
      (∑ k : ι, ‖T₁ X k - T₁ Y k‖) ≤ r₁ * ∑ k : ι, ‖X k - Y k‖)
    (hT₂ : ∀ X Y : ι → Lp E p₂ μ,
      (∑ k : ι, ‖T₂ X k - T₂ Y k‖) ≤ r₂ * ∑ k : ι, ‖X k - Y k‖)
    (hcompat : ∀ (X₁ : ι → Lp E p₁ μ) (X₂ : ι → Lp E p₂ μ),
      (∀ k : ι, (X₁ k : α → E) =ᵐ[μ] (X₂ k : α → E)) →
        ∀ k : ι, (T₁ X₁ k : α → E) =ᵐ[μ] (T₂ X₂ k : α → E))
    {X : ι → Lp E p₁ μ} (hfix : T₁ X = X) :
    ∃ Y : ι → Lp E p₂ μ, T₂ Y = Y ∧ ∀ k : ι, (X k : α → E) =ᵐ[μ] (Y k : α → E) := by
  let seq₁ : ℕ → (ι → Lp E p₁ μ) := Nat.rec 0 fun _ x ↦ T₁ x
  let seq₂ : ℕ → (ι → Lp E p₂ μ) := Nat.rec 0 fun _ x ↦ T₂ x
  obtain ⟨X₁, hX₁_fix, hX₁_tend⟩ := picard_limit_exists T₁ hr₁_nn hr₁ hT₁
  obtain ⟨Y, hY_fix, hY_tend⟩ := picard_limit_exists T₂ hr₂_nn hr₂ hT₂
  have hnorm_eq_zero : (∑ k : ι, ‖X k - X₁ k‖) = 0 := by
    have hle : (∑ k : ι, ‖X k - X₁ k‖) ≤ r₁ * ∑ k : ι, ‖X k - X₁ k‖ := by
      conv_lhs => rw [← hfix, ← hX₁_fix]
      exact hT₁ X X₁
    have hnn : 0 ≤ ∑ k : ι, ‖X k - X₁ k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith
  have hX_eq_X₁ : X = X₁ := by
    funext k
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
      ((Finset.single_le_sum (f := fun j : ι ↦ ‖X j - X₁ j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans_eq hnorm_eq_zero)
      (norm_nonneg _)))
  have hseq_ae : ∀ n k, (seq₁ n k : α → E) =ᵐ[μ] (seq₂ n k : α → E) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact (Lp.coeFn_zero E p₁ _).trans (Lp.coeFn_zero E p₂ _).symm
    | succ n ih => exact hcompat (seq₁ n) (seq₂ n) ih
  refine ⟨Y, hY_fix, fun k ↦ ?_⟩
  rw [hX_eq_X₁]
  exact ae_eq_of_tendsto_Lp_of_ae_eq (hX₁_tend k) (hY_tend k) (fun n ↦ hseq_ae n k)

/-- Every coordinate of a fixed point of `T₁` in `exists_fixedPoint_ae_eq_of_contraction`
belongs to `Lp E p₂ μ`. -/
theorem memLp_of_fixedPoint_contraction {α E ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [CompleteSpace E] [Fintype ι]
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {T₁ : (ι → Lp E p₁ μ) → (ι → Lp E p₁ μ)}
    {T₂ : (ι → Lp E p₂ μ) → (ι → Lp E p₂ μ)}
    {r₁ r₂ : ℝ} (hr₁_nn : 0 ≤ r₁) (hr₁ : r₁ < 1) (hr₂_nn : 0 ≤ r₂) (hr₂ : r₂ < 1)
    (hT₁ : ∀ X Y : ι → Lp E p₁ μ,
      (∑ k : ι, ‖T₁ X k - T₁ Y k‖) ≤ r₁ * ∑ k : ι, ‖X k - Y k‖)
    (hT₂ : ∀ X Y : ι → Lp E p₂ μ,
      (∑ k : ι, ‖T₂ X k - T₂ Y k‖) ≤ r₂ * ∑ k : ι, ‖X k - Y k‖)
    (hcompat : ∀ (X₁ : ι → Lp E p₁ μ) (X₂ : ι → Lp E p₂ μ),
      (∀ k : ι, (X₁ k : α → E) =ᵐ[μ] (X₂ k : α → E)) →
        ∀ k : ι, (T₁ X₁ k : α → E) =ᵐ[μ] (T₂ X₂ k : α → E))
    {X : ι → Lp E p₁ μ} (hfix : T₁ X = X) :
    ∀ k : ι, MemLp (X k : α → E) p₂ μ := by
  obtain ⟨Y, _, hXY⟩ :=
    exists_fixedPoint_ae_eq_of_contraction hr₁_nn hr₁ hr₂_nn hr₂ hT₁ hT₂ hcompat hfix
  exact fun k ↦ (Lp.memLp (Y k)).ae_eq (hXY k).symm

end CrossExponentContraction

/-! ### Section 3: Half-Space Stokes Neumann Series Contraction and Cross-Exponent Upgrade -/

section HalfSpaceNeumann

private lemma stokesHalfSpaceGradP_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (f₁ f₂ G₁ G₂ : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (a : Fin 3) :
    stokesHalfSpaceGradP hp hpt (f₁ - f₂) (G₁ - G₂) a =
      stokesHalfSpaceGradP hp hpt f₁ G₁ a - stokesHalfSpaceGradP hp hpt f₂ G₂ a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ f₂, ← neg_one_smul ℂ G₂,
    stokesHalfSpaceGradP_add, stokesHalfSpaceGradP_smul, neg_one_smul, sub_eq_add_neg]

private lemma stokesHalfSpaceHess_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (f₁ f₂ G₁ G₂ : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (i a b : Fin 3) :
    stokesHalfSpaceHess hp hpt (f₁ - f₂) (G₁ - G₂) i a b =
      stokesHalfSpaceHess hp hpt f₁ G₁ i a b - stokesHalfSpaceHess hp hpt f₂ G₂ i a b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ f₂, ← neg_one_smul ℂ G₂,
    stokesHalfSpaceHess_add, stokesHalfSpaceHess_smul, neg_one_smul, sub_eq_add_neg]

private lemma stokesHalfSpace_consistent_Lp {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    {f₁ G₁ : Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)}
    {f₂ G₂ : Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet)}
    (hf : ∀ i, (f₁ i : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (f₂ i : Half3 → ℂ))
    (hG : ∀ a, (G₁ a : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (G₂ a : Half3 → ℂ)) :
    (∀ a : Fin 3,
      (stokesHalfSpaceGradP hp₁ hp₁t f₁ G₁ a : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
        (stokesHalfSpaceGradP hp₂ hp₂t f₂ G₂ a : Half3 → ℂ)) ∧
    (∀ i a b : Fin 3,
      (stokesHalfSpaceHess hp₁ hp₁t f₁ G₁ i a b : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
        (stokesHalfSpaceHess hp₂ hp₂t f₂ G₂ i a b : Half3 → ℂ)) := by
  let fRaw : Fin 3 → Half3 → ℂ := fun i ↦ (f₁ i : Half3 → ℂ)
  let GRaw : Fin 3 → Half3 → ℂ := fun a ↦ (G₁ a : Half3 → ℂ)
  have hf₁ : ∀ i, MemLp (fRaw i) p₁ (volume.restrict halfSpaceSet) := fun i ↦ Lp.memLp (f₁ i)
  have hf₂ : ∀ i, MemLp (fRaw i) p₂ (volume.restrict halfSpaceSet) := fun i ↦
    (Lp.memLp (f₂ i)).ae_eq (hf i).symm
  have hG₁ : ∀ a, MemLp (GRaw a) p₁ (volume.restrict halfSpaceSet) := fun a ↦ Lp.memLp (G₁ a)
  have hG₂ : ∀ a, MemLp (GRaw a) p₂ (volume.restrict halfSpaceSet) := fun a ↦
    (Lp.memLp (G₂ a)).ae_eq (hG a).symm
  have hf₁_eq : (fun i ↦ (hf₁ i).toLp (fRaw i)) = f₁ :=
    funext fun i ↦ Lp.ext (hf₁ i).coeFn_toLp
  have hf₂_eq : (fun i ↦ (hf₂ i).toLp (fRaw i)) = f₂ :=
    funext fun i ↦ Lp.ext ((hf₂ i).coeFn_toLp.trans (hf i))
  have hG₁_eq : (fun a ↦ (hG₁ a).toLp (GRaw a)) = G₁ :=
    funext fun a ↦ Lp.ext (hG₁ a).coeFn_toLp
  have hG₂_eq : (fun a ↦ (hG₂ a).toLp (GRaw a)) = G₂ :=
    funext fun a ↦ Lp.ext ((hG₂ a).coeFn_toLp.trans (hG a))
  have hcons := stokesHalfSpace_consistent hp₁ hp₁t hp₂ hp₂t hf₁ hf₂ hG₁ hG₂
  rwa [hf₁_eq, hf₂_eq, hG₁_eq, hG₂_eq] at hcons

private abbrev StokesIdx : Type := Fin 3 ⊕ (Fin 3 × Fin 3 × Fin 3)

private def packStokes {p : ℝ≥0∞}
    (P : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet))
    (H : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) :
    StokesIdx → Lp ℂ p (volume.restrict halfSpaceSet)
  | .inl a => P a
  | .inr (i, a, b) => H i a b

private lemma sum_packStokes {p : ℝ≥0∞}
    (P : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet))
    (H : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) :
    (∑ k : StokesIdx, ‖packStokes P H k‖) =
      (∑ a : Fin 3, ‖P a‖) + ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖H i a b‖ := by
  rw [Fintype.sum_sum_type]
  congr 1
  simp only [packStokes, Fintype.sum_prod_type]

/-- **Neumann series regularity upgrade for perturbed half-space Stokes systems**:
if `(P, H)` solves a perturbed half-space Stokes fixed-point equation at exponent `p₁` for
Lipschitz perturbation operators `(Δf₁, ΔG₁)` and `(Δf₂, ΔG₂)` preserving cross-exponent a.e.
equality with arbitrary contraction bounds `C₁ * L₁ < 1` and `C₂ * L₂ < 1`, and the remainder
`(Rf₁, RG₁)` agrees a.e. with an `L^{p₂}` tuple `(Rf₂, RG₂)`, then `(P, H)` belongs to
`L^{p₂}(H)`. -/
theorem halfSpace_stokes_neumann_upgrade {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    {C₁ C₂ L₁ L₂ : ℝ} (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hL₁_nn : 0 ≤ L₁) (hL₂_nn : 0 ≤ L₂)
    (hC₁ : C₁ * L₁ < 1) (hC₂ : C₂ * L₂ < 1)
    (hbd_op₁ : ∀ f G : Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet),
      (∑ a : Fin 3, ‖stokesHalfSpaceGradP hp₁ hp₁t f G a‖) +
        (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖stokesHalfSpaceHess hp₁ hp₁t f G i a b‖) ≤
          C₁ * ((∑ i : Fin 3, ‖f i‖) + ∑ β : Fin 3, ‖G β‖))
    (hbd_op₂ : ∀ f G : Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet),
      (∑ a : Fin 3, ‖stokesHalfSpaceGradP hp₂ hp₂t f G a‖) +
        (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖stokesHalfSpaceHess hp₂ hp₂t f G i a b‖) ≤
          C₂ * ((∑ i : Fin 3, ‖f i‖) + ∑ β : Fin 3, ‖G β‖))
    {Δf₁ : (Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)) →
      (Fin 3 → Fin 3 → Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)) →
      Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)}
    {ΔG₁ : (Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)) →
      (Fin 3 → Fin 3 → Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)) →
      Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)}
    {Δf₂ : (Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet)) →
      (Fin 3 → Fin 3 → Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet)) →
      Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet)}
    {ΔG₂ : (Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet)) →
      (Fin 3 → Fin 3 → Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet)) →
      Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet)}
    (hΔ₁ : ∀ P₁ P₂ H₁ H₂,
      (∑ i : Fin 3, ‖Δf₁ P₁ H₁ i - Δf₁ P₂ H₂ i‖) +
        (∑ β : Fin 3, ‖ΔG₁ P₁ H₁ β - ΔG₁ P₂ H₂ β‖) ≤
          L₁ * ((∑ a : Fin 3, ‖P₁ a - P₂ a‖) +
            ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖H₁ i a b - H₂ i a b‖))
    (hΔ₂ : ∀ P₁ P₂ H₁ H₂,
      (∑ i : Fin 3, ‖Δf₂ P₁ H₁ i - Δf₂ P₂ H₂ i‖) +
        (∑ β : Fin 3, ‖ΔG₂ P₁ H₁ β - ΔG₂ P₂ H₂ β‖) ≤
          L₂ * ((∑ a : Fin 3, ‖P₁ a - P₂ a‖) +
            ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖H₁ i a b - H₂ i a b‖))
    (hΔ_compat : ∀ P₁ P₂ H₁ H₂,
      (∀ a, (P₁ a : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (P₂ a : Half3 → ℂ)) →
      (∀ i a b, (H₁ i a b : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (H₂ i a b : Half3 → ℂ)) →
      (∀ i, (Δf₁ P₁ H₁ i : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (Δf₂ P₂ H₂ i : Half3 → ℂ)) ∧
      (∀ β, (ΔG₁ P₁ H₁ β : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (ΔG₂ P₂ H₂ β : Half3 → ℂ)))
    {Rf₁ RG₁ : Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)}
    {Rf₂ RG₂ : Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet)}
    (hRf_ae : ∀ i, (Rf₁ i : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (Rf₂ i : Half3 → ℂ))
    (hRG_ae : ∀ β, (RG₁ β : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (RG₂ β : Half3 → ℂ))
    {P : Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)}
    {H : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)}
    (hfixP : ∀ a : Fin 3, P a = stokesHalfSpaceGradP hp₁ hp₁t
      (fun i ↦ Δf₁ P H i + Rf₁ i) (fun β ↦ ΔG₁ P H β + RG₁ β) a)
    (hfixH : ∀ i a b : Fin 3, H i a b = stokesHalfSpaceHess hp₁ hp₁t
      (fun i ↦ Δf₁ P H i + Rf₁ i) (fun β ↦ ΔG₁ P H β + RG₁ β) i a b) :
    (∀ a : Fin 3, MemLp (P a : Half3 → ℂ) p₂ (volume.restrict halfSpaceSet)) ∧
    (∀ i a b : Fin 3, MemLp (H i a b : Half3 → ℂ) p₂ (volume.restrict halfSpaceSet)) := by
  let unP {q : ℝ≥0∞} (X : StokesIdx → Lp ℂ q (volume.restrict halfSpaceSet)) :
      Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet) := fun a ↦ X (.inl a)
  let unH {q : ℝ≥0∞} (X : StokesIdx → Lp ℂ q (volume.restrict halfSpaceSet)) :
      Fin 3 → Fin 3 → Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet) :=
    fun i a b ↦ X (.inr (i, a, b))
  let mkOp {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hqt : q ≠ ∞)
      (Δf : (Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet)) →
        (Fin 3 → Fin 3 → Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet)) →
        Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet))
      (ΔG : (Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet)) →
        (Fin 3 → Fin 3 → Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet)) →
        Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet))
      (Rf RG : Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet)) :
      (StokesIdx → Lp ℂ q (volume.restrict halfSpaceSet)) →
        (StokesIdx → Lp ℂ q (volume.restrict halfSpaceSet)) := fun X ↦
    packStokes
      (stokesHalfSpaceGradP hq hqt (fun i ↦ Δf (unP X) (unH X) i + Rf i)
        (fun β ↦ ΔG (unP X) (unH X) β + RG β))
      (stokesHalfSpaceHess hq hqt (fun i ↦ Δf (unP X) (unH X) i + Rf i)
        (fun β ↦ ΔG (unP X) (unH X) β + RG β))
  have hcontr {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hqt : q ≠ ∞) {Cq Lq : ℝ}
      (hCq_nn : 0 ≤ Cq)
      (hbd : ∀ f G : Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet),
        (∑ a : Fin 3, ‖stokesHalfSpaceGradP hq hqt f G a‖) +
          (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖stokesHalfSpaceHess hq hqt f G i a b‖) ≤
            Cq * ((∑ i : Fin 3, ‖f i‖) + ∑ β : Fin 3, ‖G β‖))
      (Δf ΔG : (Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet)) →
        (Fin 3 → Fin 3 → Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet)) →
        Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet))
      (hΔ : ∀ P₁ P₂ H₁ H₂,
        (∑ i : Fin 3, ‖Δf P₁ H₁ i - Δf P₂ H₂ i‖) +
          (∑ β : Fin 3, ‖ΔG P₁ H₁ β - ΔG P₂ H₂ β‖) ≤
            Lq * ((∑ a : Fin 3, ‖P₁ a - P₂ a‖) +
              ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖H₁ i a b - H₂ i a b‖))
      (Rf RG : Fin 3 → Lp ℂ q (volume.restrict halfSpaceSet))
      (X Y : StokesIdx → Lp ℂ q (volume.restrict halfSpaceSet)) :
      (∑ k : StokesIdx, ‖mkOp hq hqt Δf ΔG Rf RG X k - mkOp hq hqt Δf ΔG Rf RG Y k‖) ≤
        (Cq * Lq) * ∑ k : StokesIdx, ‖X k - Y k‖ := by
    have hpack_sub : mkOp hq hqt Δf ΔG Rf RG X - mkOp hq hqt Δf ΔG Rf RG Y =
        packStokes
          (stokesHalfSpaceGradP hq hqt
            (fun i ↦ Δf (unP X) (unH X) i - Δf (unP Y) (unH Y) i)
            (fun β ↦ ΔG (unP X) (unH X) β - ΔG (unP Y) (unH Y) β))
          (stokesHalfSpaceHess hq hqt
            (fun i ↦ Δf (unP X) (unH X) i - Δf (unP Y) (unH Y) i)
            (fun β ↦ ΔG (unP X) (unH X) β - ΔG (unP Y) (unH Y) β)) := by
      funext k
      rcases k with a | ⟨i, a, b⟩
      · simp only [Pi.sub_apply, mkOp, packStokes]
        rw [← stokesHalfSpaceGradP_sub]
        congr 1 <;> ext1 m <;> simp
      · simp only [Pi.sub_apply, mkOp, packStokes]
        rw [← stokesHalfSpaceHess_sub]
        congr 1 <;> ext1 m <;> simp
    have hpack_xy : X - Y = packStokes (unP X - unP Y) (unH X - unH Y) := by
      funext k; rcases k with a | ⟨i, a, b⟩ <;> rfl
    change (∑ k : StokesIdx, ‖(mkOp hq hqt Δf ΔG Rf RG X - mkOp hq hqt Δf ΔG Rf RG Y) k‖) ≤
      Cq * Lq * ∑ k : StokesIdx, ‖(X - Y) k‖
    rw [hpack_sub, sum_packStokes, hpack_xy, sum_packStokes]
    exact (hbd _ _).trans <|
      (mul_le_mul_of_nonneg_left (hΔ (unP X) (unP Y) (unH X) (unH Y)) hCq_nn).trans_eq
        (mul_assoc Cq Lq _).symm
  have hcompat : ∀ (X₁ : StokesIdx → Lp ℂ p₁ (volume.restrict halfSpaceSet))
      (X₂ : StokesIdx → Lp ℂ p₂ (volume.restrict halfSpaceSet)),
      (∀ k : StokesIdx, (X₁ k : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (X₂ k : Half3 → ℂ)) →
        ∀ k : StokesIdx,
          (mkOp hp₁ hp₁t Δf₁ ΔG₁ Rf₁ RG₁ X₁ k : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
            (mkOp hp₂ hp₂t Δf₂ ΔG₂ Rf₂ RG₂ X₂ k : Half3 → ℂ) := by
    intro X₁ X₂ hX
    obtain ⟨hf_ae, hG_ae⟩ := hΔ_compat (unP X₁) (unP X₂) (unH X₁) (unH X₂)
      (fun a ↦ hX (.inl a)) (fun i a b ↦ hX (.inr (i, a, b)))
    have hf_tot : ∀ i,
        ((Δf₁ (unP X₁) (unH X₁) i + Rf₁ i :
            Lp ℂ p₁ (volume.restrict halfSpaceSet)) : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
          ((Δf₂ (unP X₂) (unH X₂) i + Rf₂ i :
            Lp ℂ p₂ (volume.restrict halfSpaceSet)) : Half3 → ℂ) := by
      intro i
      filter_upwards [Lp.coeFn_add (Δf₁ (unP X₁) (unH X₁) i) (Rf₁ i),
        Lp.coeFn_add (Δf₂ (unP X₂) (unH X₂) i) (Rf₂ i), hf_ae i, hRf_ae i] with w e1 e2 e3 e4
      rw [e1, e2, Pi.add_apply, Pi.add_apply, e3, e4]
    have hG_tot : ∀ β,
        ((ΔG₁ (unP X₁) (unH X₁) β + RG₁ β :
            Lp ℂ p₁ (volume.restrict halfSpaceSet)) : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
          ((ΔG₂ (unP X₂) (unH X₂) β + RG₂ β :
            Lp ℂ p₂ (volume.restrict halfSpaceSet)) : Half3 → ℂ) := by
      intro β
      filter_upwards [Lp.coeFn_add (ΔG₁ (unP X₁) (unH X₁) β) (RG₁ β),
        Lp.coeFn_add (ΔG₂ (unP X₂) (unH X₂) β) (RG₂ β), hG_ae β, hRG_ae β] with w e1 e2 e3 e4
      rw [e1, e2, Pi.add_apply, Pi.add_apply, e3, e4]
    obtain ⟨hP_cons, hH_cons⟩ := stokesHalfSpace_consistent_Lp hp₁ hp₁t hp₂ hp₂t hf_tot hG_tot
    rintro (a | ⟨i, a, b⟩)
    · exact hP_cons a
    · exact hH_cons i a b
  have hfix : mkOp hp₁ hp₁t Δf₁ ΔG₁ Rf₁ RG₁ (packStokes P H) = packStokes P H := by
    funext k
    rcases k with a | ⟨i, a, b⟩
    · exact (hfixP a).symm
    · exact (hfixH i a b).symm
  have hmem := memLp_of_fixedPoint_contraction
    (mul_nonneg hC₁_nn hL₁_nn) hC₁ (mul_nonneg hC₂_nn hL₂_nn) hC₂
    (hcontr hp₁ hp₁t hC₁_nn hbd_op₁ Δf₁ ΔG₁ hΔ₁ Rf₁ RG₁)
    (hcontr hp₂ hp₂t hC₂_nn hbd_op₂ Δf₂ ΔG₂ hΔ₂ Rf₂ RG₂)
    hcompat hfix
  exact ⟨fun a ↦ hmem (.inl a), fun i a b ↦ hmem (.inr (i, a, b))⟩

end HalfSpaceNeumann

end PaperLib.Analysis.StokesOseenExterior
