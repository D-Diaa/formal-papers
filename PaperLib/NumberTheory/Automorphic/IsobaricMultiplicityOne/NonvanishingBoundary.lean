/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Positivity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Jacquet–Shalika Nonvanishing of Automorphic $L$-Functions on $\mathrm{Re}(s) \ge 1$

Analytic continuation, meromorphic order arithmetic, and boundary nonvanishing on the closed
right half-plane $\mathrm{Re}(s) \ge 1$ following H. Jacquet and J. A. Shalika (1981), *On Euler
products and the classification of automorphic representations I & II*, Amer. J. Math. 103
(Theorem 5.3 and Part II, Section 3.6), and F. Shahidi (1981), *On certain $L$-functions*,
Amer. J. Math. 103 (Theorem 5.2):
* **Partial Riemann zeta function $\zeta^S(s)$**: `partialZeta`, complex differentiability and
  analyticity away from $s = 1$, entire removable-pole extension of $(s - 1)\,\zeta^S(s)$,
  simple-pole order `meromorphicOrderAt_partialZeta_one`, boundary nonvanishing
  `partialZeta_ne_zero_of_one_le_re` and `meromorphicOrderAt_partialZeta_eq_zero_of_one_le_re`,
  and the trivial zero `partialZeta_neg_two`;
* **Isobaric self-conjugate block factorizations and rank $\ge 2$ nonvanishing at $s = 1$**:
  $2$-block ($4$-factor) product `twoBlockShiftedProduct` and $3$-block ($9$-factor) products
  `threeBlockCharProduct` and `threeBlockTwistedProduct`, non-self-dual $+4 - 3 = +1$ order-excess
  nonvanishing `ne_zero_one_of_nonSelfDual_order_excess`, and $2$-block / self-dual Landau
  positivity nonvanishing `ne_zero_one_of_twoBlock_landau` and `ne_zero_one_of_selfDual_landau`
  together with the quadratic Dirichlet character instantiation
  `quadratic_LFunction_one_ne_zero_via_selfDual_landau`;
* **Unconditional $\mathrm{GL}_1$ partial Dirichlet $L$-functions $L^S(s, \chi)$**:
  `partialDirichletL`, nonvanishing `partialDirichletL_ne_zero_of_one_le_re`, order zero
  `meromorphicOrderAt_partialDirichletL_of_one_le_re`, and trivial-character simple pole
  `meromorphicOrderAt_partialDirichletL_triv_one`;
* **Unified $\mathrm{Re}(s) \ge 1$ dichotomy, pairwise Rankin–Selberg order zero, and sharpness**:
  `ne_zero_of_one_le_re_of_cuspidal_dichotomy`, `rank_dichotomy_ne_zero_of_one_le_re`,
  `meromorphicOrderAt_rankinSelberg_of_one_le_re`, and sharpness witnesses
  `partialZeta_empty_neg_two` and `exists_one_le_re_nonUnitaryShiftedZeta_eq_zero`.

## Main declarations

- `IsobaricMultiplicityOne.NonvanishingBoundary.partialZeta`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.meromorphicOrderAt_partialZeta_one`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.partialZeta_ne_zero_of_one_le_re`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.partialZeta_neg_two`
- `IsobaricMultiplicityOne.NonvanishingBoundary.twoBlockShiftedProduct`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.threeBlockCharProduct`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.threeBlockTwistedProduct`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.ne_zero_one_of_nonSelfDual_order_excess`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.ne_zero_one_of_twoBlock_landau`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.ne_zero_one_of_selfDual_landau`
- `IsobaricMultiplicityOne.NonvanishingBoundary.partialDirichletL`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.partialDirichletL_ne_zero_of_one_le_re`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.meromorphicOrderAt_partialDirichletL_of_one_le_re`
- `IsobaricMultiplicityOne.NonvanishingBoundary.ne_zero_of_one_le_re_of_cuspidal_dichotomy`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.rank_dichotomy_ne_zero_of_one_le_re`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.meromorphicOrderAt_rankinSelberg_of_one_le_re`,
  `IsobaricMultiplicityOne.NonvanishingBoundary.exists_one_le_re_nonUnitaryShiftedZeta_eq_zero`
-/

public section

open Complex Filter Finset Set
open scoped Topology ComplexOrder

namespace PaperLib.IsobaricMultiplicityOne.NonvanishingBoundary

/-! ### 1. Partial Riemann Zeta Function $\zeta^S(s)$ -/

/-- The partial Riemann zeta function $\zeta^S(s) = \prod_{p \in S, p \text{ prime}} (1 - p^{-s})
\zeta(s)$ obtained by removing Euler factors at primes in $S$. -/
@[expose]
noncomputable def partialZeta (S : Finset ℕ) (s : ℂ) : ℂ :=
  (∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) * riemannZeta s

/-- Unfolding formula for `partialZeta`. -/
theorem partialZeta_def (S : Finset ℕ) (s : ℂ) :
    partialZeta S s = (∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
  rfl

/-- At the empty prime set $S = \varnothing$, `partialZeta` coincides with `riemannZeta`. -/
@[simp, grind =]
theorem partialZeta_empty (s : ℂ) : partialZeta ∅ s = riemannZeta s := by
  simp [partialZeta]

/-- Every finite prime Euler product $\prod_{p \in S, p \text{ prime}} (1 - c(p) p^{-s})$ is an
entire function on $\mathbb{C}$. -/
theorem differentiable_primeEulerProd (S : Finset ℕ) (c : ℕ → ℂ) :
    Differentiable ℂ (fun s : ℂ ↦ ∏ p ∈ S.filter Nat.Prime, (1 - c p * (p : ℂ) ^ (-s))) := by
  intro s
  refine DifferentiableAt.fun_finsetProd fun p hp ↦ ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  exact differentiableAt_const 1 |>.sub
    ((differentiableAt_const (c p)).mul (differentiableAt_id.neg.const_cpow (.inl hp_ne)))

/-- When $|c(p)| \le 1$ for every prime $p \in S$, the finite prime Euler product
$\prod_{p \in S, p \text{ prime}} (1 - c(p) p^{-s})$ is nonzero on $\mathrm{Re}(s) > 0$. -/
theorem primeEulerProd_ne_zero_of_re_pos (S : Finset ℕ) {c : ℕ → ℂ}
    (hc : ∀ p ∈ S.filter Nat.Prime, ‖c p‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ S.filter Nat.Prime, (1 - c p * (p : ℂ) ^ (-s))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hp_pos : 0 < p := hp_prime.pos
  have h_norm_cpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp_pos (-s), neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt_one (neg_lt_zero.mpr hs)
  have h_norm_mul : ‖c p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc
      ‖c p‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
        mul_le_mul_of_nonneg_right (hc p hp) (norm_nonneg _)
      _ = ‖(p : ℂ) ^ (-s)‖ := one_mul _
      _ < 1 := h_norm_cpow
  intro h_eq
  have h_one : c p * (p : ℂ) ^ (-s) = 1 := sub_eq_zero.mp h_eq |>.symm
  rw [h_one, norm_one] at h_norm_mul
  exact lt_irrefl (1 : ℝ) h_norm_mul

private lemma meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hne : f z ≠ 0) :
    meromorphicOrderAt f z = (0 : ℤ) := by
  rw [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_zero.mpr hne]
  rfl

private lemma one_le_meromorphicOrderAt_of_analyticAt_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hz : f z = 0) :
    (1 : WithTop ℤ) ≤ meromorphicOrderAt f z := by
  have hne : analyticOrderAt f z ≠ 0 := hf.analyticOrderAt_ne_zero.mpr hz
  rw [hf.meromorphicOrderAt_eq]
  cases ha : analyticOrderAt f z with
  | top =>
    exact le_top
  | coe n =>
    rw [ha] at hne
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hne)
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast hn)

/-- For every $s \ne 1$, `partialZeta S` is complex differentiable at $s$. -/
theorem differentiableAt_partialZeta_of_ne_one (S : Finset ℕ) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (partialZeta S) s := by
  have h_prod : DifferentiableAt ℂ (fun z : ℂ ↦ ∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-z))) s :=
    by simpa only [one_mul] using differentiable_primeEulerProd S (fun _ ↦ 1) s
  exact h_prod.mul (differentiableAt_riemannZeta hs)

/-- For every $s \ne 1$, `partialZeta S` is complex analytic at $s$. -/
theorem analyticAt_partialZeta_of_ne_one (S : Finset ℕ) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (partialZeta S) s := by
  have h_diffOn : DifferentiableOn ℂ (partialZeta S) {1}ᶜ := fun z hz ↦
    (differentiableAt_partialZeta_of_ne_one S hz).differentiableWithinAt
  exact (h_diffOn.analyticOnNhd isOpen_compl_singleton) s hs

/-- For every finite set $S \subset \mathbb{N}$, $(s - 1)\,\zeta^S(s)$ extends across $s = 1$ to an
entire function $G$ with $G(1) \ne 0$. -/
theorem exists_differentiable_sub_one_mul_partialZeta (S : Finset ℕ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ G 1 ≠ 0 ∧
      ∀ s : ℂ, s ≠ 1 → (s - 1) * partialZeta S s = G s := by
  let c : ℂ := ∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-(1 : ℂ)))
  let G : ℂ → ℂ := Function.update (fun s : ℂ ↦ (s - 1) * partialZeta S s) 1 c
  have hc_ne : c ≠ 0 := by
    have h1 : 0 < (1 : ℂ).re := by simp
    simpa only [c, one_mul] using
      primeEulerProd_ne_zero_of_re_pos S (c := fun _ ↦ 1) (fun _ _ ↦ by simp) h1
  have hG_ne_diff : ∀ {z : ℂ}, z ≠ 1 → DifferentiableAt ℂ G z := by
    intro z hz
    refine DifferentiableAt.congr_of_eventuallyEq
      ((differentiableAt_id.sub_const 1).mul (differentiableAt_partialZeta_of_ne_one S hz)) ?_
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact Function.update_of_ne hw _ _
  have hG_cont_one : ContinuousAt G 1 := by
    rw [continuousAt_update_same]
    have h_eq : (fun s : ℂ ↦ (s - 1) * partialZeta S s) =
        fun s : ℂ ↦ (∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) *
          ((s - 1) * riemannZeta s) := by
      ext s
      rw [partialZeta_def]
      ring
    rw [h_eq]
    have h_prod_cont :
        Continuous (fun s : ℂ ↦ ∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) := by
      simpa only [one_mul] using (differentiable_primeEulerProd S (fun _ ↦ 1)).continuous
    have h_lim_prod :
        Tendsto (fun s : ℂ ↦ ∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) (𝓝[≠] 1) (𝓝 c) :=
      tendsto_nhdsWithin_of_tendsto_nhds (h_prod_cont.tendsto 1)
    simpa only [mul_one] using h_lim_prod.mul riemannZeta_residue_one
  have hG_diff : Differentiable ℂ G := by
    intro z
    rcases ne_or_eq z 1 with hz | rfl
    · exact hG_ne_diff hz
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        ?_ hG_cont_one).differentiableAt
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact hG_ne_diff hw
  refine ⟨G, hG_diff, ?_, ?_⟩
  · simpa only [G, Function.update_self] using hc_ne
  · intro s hs
    exact (Function.update_of_ne hs c (fun z : ℂ ↦ (z - 1) * partialZeta S z)).symm

/-- `partialZeta S` is meromorphic at every complex number $s \in \mathbb{C}$. -/
theorem meromorphicAt_partialZeta (S : Finset ℕ) (s : ℂ) :
    MeromorphicAt (partialZeta S) s := by
  rcases ne_or_eq s 1 with hs | rfl
  · exact (analyticAt_partialZeta_of_ne_one S hs).meromorphicAt
  · obtain ⟨G, hG_diff, -, hG_eq⟩ := exists_differentiable_sub_one_mul_partialZeta S
    refine ⟨2, ?_⟩
    have h_eq : (fun z : ℂ ↦ (z - 1) ^ 2 • partialZeta S z) = fun z : ℂ ↦ (z - 1) * G z := by
      ext z
      rcases eq_or_ne z 1 with rfl | hz
      · simp
      · calc
          (z - 1) ^ 2 • partialZeta S z = (z - 1) * ((z - 1) * partialZeta S z) := by
            rw [smul_eq_mul]
            ring
          _ = (z - 1) * G z := by rw [hG_eq z hz]
    rw [h_eq]
    exact (analyticAt_id.sub analyticAt_const).mul (hG_diff.analyticAt 1)

/-- At $s = 1$, `partialZeta S` has a simple pole: $\mathrm{ord}_{s = 1}\,\zeta^S(s) = -1$. -/
theorem meromorphicOrderAt_partialZeta_one (S : Finset ℕ) :
    meromorphicOrderAt (partialZeta S) 1 = (-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (meromorphicAt_partialZeta S 1)]
  obtain ⟨G, hG_diff, hG_ne, hG_eq⟩ := exists_differentiable_sub_one_mul_partialZeta S
  refine ⟨G, hG_diff.analyticAt 1, hG_ne, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [zpow_neg_one, smul_eq_mul, ← hG_eq z hz, inv_mul_cancel_left₀ hsub]

/-- For every $s \in \mathbb{C}$ with $1 \le \mathrm{Re}(s)$ and $s \ne 1$, `partialZeta S` is
nonzero and complex analytic at $s$. -/
theorem partialZeta_ne_zero_of_one_le_re (S : Finset ℕ) {s : ℂ}
    (hs : 1 ≤ s.re) (hs₁ : s ≠ 1) :
    partialZeta S s ≠ 0 ∧ AnalyticAt ℂ (partialZeta S) s := by
  refine ⟨?_, analyticAt_partialZeta_of_ne_one S hs₁⟩
  rw [partialZeta_def]
  have hs_pos : 0 < s.re := zero_lt_one.trans_le hs
  have h_prod_ne : (∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
    simpa only [one_mul] using
      primeEulerProd_ne_zero_of_re_pos S (c := fun _ ↦ 1) (fun _ _ ↦ by simp) hs_pos
  exact mul_ne_zero h_prod_ne (riemannZeta_ne_zero_of_one_le_re hs)

/-- For every $s \in \mathbb{C}$ with $1 \le \mathrm{Re}(s)$ and $s \ne 1$, `partialZeta S` has
meromorphic order $0$ at $s$. -/
theorem meromorphicOrderAt_partialZeta_eq_zero_of_one_le_re (S : Finset ℕ) {s : ℂ}
    (hs : 1 ≤ s.re) (hs₁ : s ≠ 1) :
    meromorphicOrderAt (partialZeta S) s = (0 : ℤ) := by
  obtain ⟨hne, han⟩ := partialZeta_ne_zero_of_one_le_re S hs hs₁
  exact meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero han hne

/-- The trivial zero of $\zeta(s)$ at $s = -2$ persists for every partial zeta function
`partialZeta S`. -/
@[simp, grind =]
theorem partialZeta_neg_two (S : Finset ℕ) : partialZeta S (-2) = 0 := by
  have hζ : riemannZeta (-2) = 0 := by
    simpa using riemannZeta_neg_two_mul_nat_add_one 0
  rw [partialZeta_def, hζ, mul_zero]

/-! ### 2. Isobaric Self-Conjugate Products and Higher-Rank Nonvanishing at $s = 1$ -/

/-- Entry $(i, j) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ of the $2$-block shifted
Rankin–Selberg $L$-factor array modeling $\pi \boxplus (\tau \otimes |\mathrm{det}|^{-it})$. -/
@[expose]
def twoBlockEntry (L₁₁ L₂₂ L₁₂ L₂₁ : ℂ → ℂ) (t : ℝ) (i j : Fin 2) (s : ℂ) : ℂ :=
  match i, j with
  | 0, 0 => L₁₁ s
  | 0, 1 => L₁₂ (s + Complex.I * t)
  | 1, 0 => L₂₁ (s - Complex.I * t)
  | 1, 1 => L₂₂ s

/-- Unfolding formula for `twoBlockEntry`. -/
theorem twoBlockEntry_def (L₁₁ L₂₂ L₁₂ L₂₁ : ℂ → ℂ) (t : ℝ) (i j : Fin 2) (s : ℂ) :
    twoBlockEntry L₁₁ L₂₂ L₁₂ L₂₁ t i j s =
      match i, j with
      | 0, 0 => L₁₁ s
      | 0, 1 => L₁₂ (s + Complex.I * t)
      | 1, 0 => L₂₁ (s - Complex.I * t)
      | 1, 1 => L₂₂ s :=
  rfl

/-- The $4$-factor $2$-block shifted Rankin–Selberg product
$L_{11}(s)\,L_{22}(s)\,L_{12}(s + it)\,L_{21}(s - it)$. -/
@[expose]
def twoBlockShiftedProduct (L₁₁ L₂₂ L₁₂ L₂₁ : ℂ → ℂ) (t : ℝ) (s : ℂ) : ℂ :=
  L₁₁ s * L₂₂ s * L₁₂ (s + Complex.I * t) * L₂₁ (s - Complex.I * t)

/-- Unfolding formula for `twoBlockShiftedProduct`. -/
@[grind =]
theorem twoBlockShiftedProduct_def (L₁₁ L₂₂ L₁₂ L₂₁ : ℂ → ℂ) (t : ℝ) (s : ℂ) :
    twoBlockShiftedProduct L₁₁ L₂₂ L₁₂ L₂₁ t s =
      L₁₁ s * L₂₂ s * L₁₂ (s + Complex.I * t) * L₂₁ (s - Complex.I * t) :=
  rfl

/-- Entry $(i, j) \in \mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ of the $3$-block character-twist
Rankin–Selberg array modeling
$(\pi \boxplus |\mathrm{det}|^{it} \boxplus |\mathrm{det}|^{-it}) \times
(\widetilde{\pi} \boxplus |\mathrm{det}|^{-it} \boxplus |\mathrm{det}|^{it})$. -/
@[expose]
noncomputable def threeBlockCharEntry (S : Finset ℕ) (L_π L_dual L_π_dual : ℂ → ℂ) (t : ℝ)
    (i j : Fin 3) (s : ℂ) : ℂ :=
  match i, j with
  | 0, 0 => L_π_dual s
  | 0, 1 => L_π (s - Complex.I * t)
  | 0, 2 => L_π (s + Complex.I * t)
  | 1, 0 => L_dual (s + Complex.I * t)
  | 1, 1 => partialZeta S s
  | 1, 2 => partialZeta S (s + 2 * Complex.I * t)
  | 2, 0 => L_dual (s - Complex.I * t)
  | 2, 1 => partialZeta S (s - 2 * Complex.I * t)
  | 2, 2 => partialZeta S s

/-- Unfolding formula for `threeBlockCharEntry`. -/
theorem threeBlockCharEntry_def (S : Finset ℕ) (L_π L_dual L_π_dual : ℂ → ℂ) (t : ℝ)
    (i j : Fin 3) (s : ℂ) :
    threeBlockCharEntry S L_π L_dual L_π_dual t i j s =
      match i, j with
      | 0, 0 => L_π_dual s
      | 0, 1 => L_π (s - Complex.I * t)
      | 0, 2 => L_π (s + Complex.I * t)
      | 1, 0 => L_dual (s + Complex.I * t)
      | 1, 1 => partialZeta S s
      | 1, 2 => partialZeta S (s + 2 * Complex.I * t)
      | 2, 0 => L_dual (s - Complex.I * t)
      | 2, 1 => partialZeta S (s - 2 * Complex.I * t)
      | 2, 2 => partialZeta S s :=
  rfl

/-- The $9$-factor Jacquet–Shalika $3$-block character-twist product for
$(\pi \boxplus |\mathrm{det}|^{it} \boxplus |\mathrm{det}|^{-it}) \times
(\widetilde{\pi} \boxplus |\mathrm{det}|^{-it} \boxplus |\mathrm{det}|^{it})$. -/
@[expose]
noncomputable def threeBlockCharProduct (S : Finset ℕ) (L_π L_dual L_π_dual : ℂ → ℂ) (t : ℝ)
    (s : ℂ) : ℂ :=
  L_π_dual s * partialZeta S s ^ 2 * partialZeta S (s + 2 * Complex.I * t) *
    partialZeta S (s - 2 * Complex.I * t) * L_π (s + Complex.I * t) *
    L_π (s - Complex.I * t) * L_dual (s + Complex.I * t) * L_dual (s - Complex.I * t)

/-- Unfolding formula for `threeBlockCharProduct`. -/
@[grind =]
theorem threeBlockCharProduct_def (S : Finset ℕ) (L_π L_dual L_π_dual : ℂ → ℂ) (t : ℝ) (s : ℂ) :
    threeBlockCharProduct S L_π L_dual L_π_dual t s =
      L_π_dual s * partialZeta S s ^ 2 * partialZeta S (s + 2 * Complex.I * t) *
        partialZeta S (s - 2 * Complex.I * t) * L_π (s + Complex.I * t) *
        L_π (s - Complex.I * t) * L_dual (s + Complex.I * t) * L_dual (s - Complex.I * t) :=
  rfl

/-- Entry $(i, j) \in \mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ of the $3$-block twisted
Rankin–Selberg array modeling $(\pi_1 \boxplus \widetilde{\pi}_1 \boxplus \mathbf{1}) \times
(\widetilde{\pi}_1 \boxplus \pi_1 \boxplus \mathbf{1})$. -/
@[expose]
noncomputable def threeBlockTwistedEntry (S : Finset ℕ)
    (L_π L_dual L_π_dual L_π_π L_dual_dual : ℂ → ℂ) (i j : Fin 3) (s : ℂ) : ℂ :=
  match i, j with
  | 0, 0 => L_π_dual s
  | 0, 1 => L_π_π s
  | 0, 2 => L_π s
  | 1, 0 => L_dual_dual s
  | 1, 1 => L_π_dual s
  | 1, 2 => L_dual s
  | 2, 0 => L_dual s
  | 2, 1 => L_π s
  | 2, 2 => partialZeta S s

/-- Unfolding formula for `threeBlockTwistedEntry`. -/
theorem threeBlockTwistedEntry_def (S : Finset ℕ)
    (L_π L_dual L_π_dual L_π_π L_dual_dual : ℂ → ℂ) (i j : Fin 3) (s : ℂ) :
    threeBlockTwistedEntry S L_π L_dual L_π_dual L_π_π L_dual_dual i j s =
      match i, j with
      | 0, 0 => L_π_dual s
      | 0, 1 => L_π_π s
      | 0, 2 => L_π s
      | 1, 0 => L_dual_dual s
      | 1, 1 => L_π_dual s
      | 1, 2 => L_dual s
      | 2, 0 => L_dual s
      | 2, 1 => L_π s
      | 2, 2 => partialZeta S s :=
  rfl

/-- The $9$-factor Jacquet–Shalika $3$-block twisted product
$F_3(s) = L_{\pi_1 \times \widetilde{\pi}_1}(s)^2\,\zeta^S(s)\,L_{\pi_1 \times \pi_1}(s)\,
L_{\widetilde{\pi}_1 \times \widetilde{\pi}_1}(s)\,L_{\pi_1}(s)^2\,L_{\widetilde{\pi}_1}(s)^2$. -/
@[expose]
noncomputable def threeBlockTwistedProduct (S : Finset ℕ)
    (L_π L_dual L_π_dual L_π_π L_dual_dual : ℂ → ℂ) (s : ℂ) : ℂ :=
  L_π_dual s ^ 2 * partialZeta S s * L_π_π s * L_dual_dual s * L_π s ^ 2 * L_dual s ^ 2

/-- Unfolding formula for `threeBlockTwistedProduct`. -/
@[grind =]
theorem threeBlockTwistedProduct_def (S : Finset ℕ)
    (L_π L_dual L_π_dual L_π_π L_dual_dual : ℂ → ℂ) (s : ℂ) :
    threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual s =
      L_π_dual s ^ 2 * partialZeta S s * L_π_π s * L_dual_dual s * L_π s ^ 2 * L_dual s ^ 2 :=
  rfl

/-- The $2 \times 2$ block product of `twoBlockEntry` equals `twoBlockShiftedProduct`. -/
theorem prod_twoBlockEntry_eq (L₁₁ L₂₂ L₁₂ L₂₁ : ℂ → ℂ) (t : ℝ) (s : ℂ) :
    (∏ i : Fin 2, ∏ j : Fin 2, twoBlockEntry L₁₁ L₂₂ L₁₂ L₂₁ t i j s) =
      twoBlockShiftedProduct L₁₁ L₂₂ L₁₂ L₂₁ t s := by
  simp only [Fin.prod_univ_two, twoBlockEntry, twoBlockShiftedProduct]
  ring

/-- At shift $t = 0$ with $L_{22} = \zeta^S$ and $L_{12} = L_{21} = L_{\pi_1}$, the $4$-factor
$2$-block product reduces to $L_{\pi_1 \times \widetilde{\pi}_1}(s)\,\zeta^S(s)\,L_{\pi_1}(s)^2$. -/
theorem twoBlockShiftedProduct_zero_selfDual (S : Finset ℕ) (L_π L_π_dual : ℂ → ℂ) (s : ℂ) :
    twoBlockShiftedProduct L_π_dual (partialZeta S) L_π L_π 0 s =
      L_π_dual s * partialZeta S s * L_π s ^ 2 := by
  simp only [twoBlockShiftedProduct, ofReal_zero, mul_zero, add_zero, sub_zero]
  ring

/-- Meromorphic order additivity and shift invariance for `twoBlockShiftedProduct`. -/
theorem meromorphicOrderAt_twoBlockShiftedProduct {L₁₁ L₂₂ L₁₂ L₂₁ : ℂ → ℂ} {t : ℝ} {z : ℂ}
    (h₁₁ : MeromorphicAt L₁₁ z) (h₂₂ : MeromorphicAt L₂₂ z)
    (h₁₂ : MeromorphicAt L₁₂ (z + Complex.I * t))
    (h₂₁ : MeromorphicAt L₂₁ (z - Complex.I * t)) :
    meromorphicOrderAt (twoBlockShiftedProduct L₁₁ L₂₂ L₁₂ L₂₁ t) z =
      meromorphicOrderAt L₁₁ z + meromorphicOrderAt L₂₂ z +
        meromorphicOrderAt L₁₂ (z + Complex.I * t) +
        meromorphicOrderAt L₂₁ (z - Complex.I * t) := by
  have h₁₂_sh : MeromorphicAt (fun s : ℂ ↦ L₁₂ (s + Complex.I * t)) z :=
    meromorphicAt_comp_add_const_iff_meromorphicAt.mpr h₁₂
  have h₂₁_sh : MeromorphicAt (fun s : ℂ ↦ L₂₁ (s - Complex.I * t)) z :=
    meromorphicAt_comp_sub_const_iff_meromorphicAt.mpr h₂₁
  have h_eq : twoBlockShiftedProduct L₁₁ L₂₂ L₁₂ L₂₁ t =
      ((L₁₁ * L₂₂) * fun s : ℂ ↦ L₁₂ (s + Complex.I * t)) *
        fun s : ℂ ↦ L₂₁ (s - Complex.I * t) := by
    ext s
    rfl
  rw [h_eq, meromorphicOrderAt_mul ((h₁₁.mul h₂₂).mul h₁₂_sh) h₂₁_sh,
    meromorphicOrderAt_mul (h₁₁.mul h₂₂) h₁₂_sh, meromorphicOrderAt_mul h₁₁ h₂₂,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt]

/-- The $3 \times 3$ block product of `threeBlockCharEntry` equals `threeBlockCharProduct`. -/
theorem prod_threeBlockCharEntry_eq (S : Finset ℕ) (L_π L_dual L_π_dual : ℂ → ℂ) (t : ℝ)
    (s : ℂ) :
    (∏ i : Fin 3, ∏ j : Fin 3, threeBlockCharEntry S L_π L_dual L_π_dual t i j s) =
      threeBlockCharProduct S L_π L_dual L_π_dual t s := by
  simp only [Fin.prod_univ_three, threeBlockCharEntry, threeBlockCharProduct]
  ring

/-- Pole-zero meromorphic order formula at $s = 1$ for the $9$-factor character-twist product
`threeBlockCharProduct` when $t \ne 0$: the diagonal poles contribute $-3$ while the shifted
partial zeta factors at $1 \pm 2it \ne 1$ have order $0$. -/
theorem meromorphicOrderAt_threeBlockCharProduct_one (S : Finset ℕ)
    {L_π L_dual L_π_dual : ℂ → ℂ} {t : ℝ} (ht : t ≠ 0)
    (h_ord : meromorphicOrderAt L_π_dual 1 = (-1 : ℤ))
    (h_π_pos : MeromorphicAt L_π (1 + Complex.I * t))
    (h_π_neg : MeromorphicAt L_π (1 - Complex.I * t))
    (h_dual_pos : MeromorphicAt L_dual (1 + Complex.I * t))
    (h_dual_neg : MeromorphicAt L_dual (1 - Complex.I * t)) :
    meromorphicOrderAt (threeBlockCharProduct S L_π L_dual L_π_dual t) 1 =
      (-3 : ℤ) + meromorphicOrderAt L_π (1 + Complex.I * t) +
        meromorphicOrderAt L_π (1 - Complex.I * t) +
        meromorphicOrderAt L_dual (1 + Complex.I * t) +
        meromorphicOrderAt L_dual (1 - Complex.I * t) := by
  have h_mero_pd : MeromorphicAt L_π_dual 1 :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (h_ord.trans_ne (by norm_num))
  have h_zeta : MeromorphicAt (partialZeta S) 1 := meromorphicAt_partialZeta S 1
  have h2t_ne : (2 * Complex.I * (t : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) ?_
    exact ofReal_ne_zero.mpr ht
  have h_pos_ne : (1 : ℂ) + 2 * Complex.I * t ≠ 1 := by
    simpa only [ne_eq, add_eq_left] using h2t_ne
  have h_neg_ne : (1 : ℂ) - 2 * Complex.I * t ≠ 1 := by
    simpa only [ne_eq, sub_eq_self] using h2t_ne
  have h_pos_re : 1 ≤ ((1 : ℂ) + 2 * Complex.I * t).re := by
    simp
  have h_neg_re : 1 ≤ ((1 : ℂ) - 2 * Complex.I * t).re := by
    simp
  have h_zp : MeromorphicAt (fun s : ℂ ↦ partialZeta S (s + 2 * Complex.I * t)) 1 :=
    meromorphicAt_comp_add_const_iff_meromorphicAt.mpr
      (meromorphicAt_partialZeta S (1 + 2 * Complex.I * t))
  have h_zn : MeromorphicAt (fun s : ℂ ↦ partialZeta S (s - 2 * Complex.I * t)) 1 :=
    meromorphicAt_comp_sub_const_iff_meromorphicAt.mpr
      (meromorphicAt_partialZeta S (1 - 2 * Complex.I * t))
  have h_pp : MeromorphicAt (fun s : ℂ ↦ L_π (s + Complex.I * t)) 1 :=
    meromorphicAt_comp_add_const_iff_meromorphicAt.mpr h_π_pos
  have h_pn : MeromorphicAt (fun s : ℂ ↦ L_π (s - Complex.I * t)) 1 :=
    meromorphicAt_comp_sub_const_iff_meromorphicAt.mpr h_π_neg
  have h_dp : MeromorphicAt (fun s : ℂ ↦ L_dual (s + Complex.I * t)) 1 :=
    meromorphicAt_comp_add_const_iff_meromorphicAt.mpr h_dual_pos
  have h_dn : MeromorphicAt (fun s : ℂ ↦ L_dual (s - Complex.I * t)) 1 :=
    meromorphicAt_comp_sub_const_iff_meromorphicAt.mpr h_dual_neg
  let A : ℂ → ℂ :=
    ((L_π_dual * (partialZeta S ^ 2)) * fun s : ℂ ↦ partialZeta S (s + 2 * Complex.I * t)) *
      fun s : ℂ ↦ partialZeta S (s - 2 * Complex.I * t)
  have hA_mero : MeromorphicAt A 1 :=
    (((h_mero_pd.mul (h_zeta.pow 2)).mul h_zp).mul h_zn)
  have hA_ord : meromorphicOrderAt A 1 = (-3 : ℤ) := by
    rw [meromorphicOrderAt_mul ((h_mero_pd.mul (h_zeta.pow 2)).mul h_zp) h_zn,
      meromorphicOrderAt_mul (h_mero_pd.mul (h_zeta.pow 2)) h_zp,
      meromorphicOrderAt_mul h_mero_pd (h_zeta.pow 2),
      meromorphicOrderAt_pow h_zeta,
      meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
      meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt,
      h_ord, meromorphicOrderAt_partialZeta_one S,
      meromorphicOrderAt_partialZeta_eq_zero_of_one_le_re S h_pos_re h_pos_ne,
      meromorphicOrderAt_partialZeta_eq_zero_of_one_le_re S h_neg_re h_neg_ne]
    rfl
  have h_eq : threeBlockCharProduct S L_π L_dual L_π_dual t =
      (((A * fun s : ℂ ↦ L_π (s + Complex.I * t)) * fun s : ℂ ↦ L_π (s - Complex.I * t)) *
        fun s : ℂ ↦ L_dual (s + Complex.I * t)) *
        fun s : ℂ ↦ L_dual (s - Complex.I * t) := by
    ext s
    rfl
  rw [h_eq,
    meromorphicOrderAt_mul (((hA_mero.mul h_pp).mul h_pn).mul h_dp) h_dn,
    meromorphicOrderAt_mul ((hA_mero.mul h_pp).mul h_pn) h_dp,
    meromorphicOrderAt_mul (hA_mero.mul h_pp) h_pn,
    meromorphicOrderAt_mul hA_mero h_pp,
    hA_ord,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt]

/-- The $3 \times 3$ block product of `threeBlockTwistedEntry` equals
`threeBlockTwistedProduct`. -/
theorem prod_threeBlockTwistedEntry_eq (S : Finset ℕ)
    (L_π L_dual L_π_dual L_π_π L_dual_dual : ℂ → ℂ) (s : ℂ) :
    (∏ i : Fin 3, ∏ j : Fin 3,
      threeBlockTwistedEntry S L_π L_dual L_π_dual L_π_π L_dual_dual i j s) =
      threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual s := by
  simp only [Fin.prod_univ_three, threeBlockTwistedEntry, threeBlockTwistedProduct]
  ring

/-- Conjugate symmetry $L_{\widetilde{\pi}}(\overline{s}) = \overline{L_\pi(s)}$ implies
simultaneous vanishing at $s = 1$: $L_\pi(1) = 0 \iff L_{\widetilde{\pi}}(1) = 0$. -/
theorem apply_one_eq_zero_iff_of_conj_symm {L_π L_dual : ℂ → ℂ}
    (h_symm : ∀ s : ℂ, L_dual (star s) = star (L_π s)) :
    L_π 1 = 0 ↔ L_dual 1 = 0 := by
  have h1 : L_dual 1 = star (L_π 1) := by
    simpa only [star_one] using h_symm 1
  rw [h1, star_eq_zero]

/-- **Pole-zero order excess (+4 zeros against -3 poles)**: when
$\pi_1 \not\simeq \widetilde{\pi}_1$ so $L_{\pi_1 \times \pi_1}$ and
$L_{\widetilde{\pi}_1 \times \widetilde{\pi}_1}$ have nonnegative meromorphic order at $s = 1$,
any zero $L_{\pi_1}(1) = 0$ forces $\mathrm{ord}_{s = 1}\,F_3(s) \ge 1$. -/
theorem one_le_meromorphicOrderAt_threeBlockTwistedProduct_of_eq_zero (S : Finset ℕ)
    {L_π L_dual L_π_dual L_π_π L_dual_dual : ℂ → ℂ}
    (h_an_π : AnalyticAt ℂ L_π 1) (h_an_dual : AnalyticAt ℂ L_dual 1)
    (h_zero_iff : L_π 1 = 0 ↔ L_dual 1 = 0)
    (h_ord_π_dual : meromorphicOrderAt L_π_dual 1 = (-1 : ℤ))
    (h_mero_π_π : MeromorphicAt L_π_π 1)
    (h_ord_π_π : 0 ≤ meromorphicOrderAt L_π_π 1)
    (h_mero_dual_dual : MeromorphicAt L_dual_dual 1)
    (h_ord_dual_dual : 0 ≤ meromorphicOrderAt L_dual_dual 1)
    (h_zero : L_π 1 = 0) :
    (1 : WithTop ℤ) ≤
      meromorphicOrderAt
        (threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual) 1 := by
  have h_zero_dual : L_dual 1 = 0 := h_zero_iff.mp h_zero
  have h_mero_pd : MeromorphicAt L_π_dual 1 :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (h_ord_π_dual.trans_ne (by norm_num))
  have h_zeta : MeromorphicAt (partialZeta S) 1 := meromorphicAt_partialZeta S 1
  have h_mπ : MeromorphicAt L_π 1 := h_an_π.meromorphicAt
  have h_md : MeromorphicAt L_dual 1 := h_an_dual.meromorphicAt
  have h_ord_π : (1 : WithTop ℤ) ≤ meromorphicOrderAt L_π 1 :=
    one_le_meromorphicOrderAt_of_analyticAt_eq_zero h_an_π h_zero
  have h_ord_d : (1 : WithTop ℤ) ≤ meromorphicOrderAt L_dual 1 :=
    one_le_meromorphicOrderAt_of_analyticAt_eq_zero h_an_dual h_zero_dual
  have h_sq_π : (2 : WithTop ℤ) ≤ meromorphicOrderAt (L_π ^ 2) 1 := by
    rw [sq, meromorphicOrderAt_mul h_mπ h_mπ]
    exact add_le_add h_ord_π h_ord_π
  have h_sq_d : (2 : WithTop ℤ) ≤ meromorphicOrderAt (L_dual ^ 2) 1 := by
    rw [sq, meromorphicOrderAt_mul h_md h_md]
    exact add_le_add h_ord_d h_ord_d
  have h_sq_pd : meromorphicOrderAt (L_π_dual ^ 2) 1 = (-2 : ℤ) := by
    rw [sq, meromorphicOrderAt_mul h_mero_pd h_mero_pd, h_ord_π_dual]
    rfl
  have h_eq : threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual =
      ((((L_π_dual ^ 2 * partialZeta S) * L_π_π) * L_dual_dual) * L_π ^ 2) * L_dual ^ 2 := by
    ext s
    rfl
  rw [h_eq,
    meromorphicOrderAt_mul
      ((((h_mero_pd.pow 2).mul h_zeta).mul h_mero_π_π).mul h_mero_dual_dual |>.mul (h_mπ.pow 2))
      (h_md.pow 2),
    meromorphicOrderAt_mul
      ((((h_mero_pd.pow 2).mul h_zeta).mul h_mero_π_π).mul h_mero_dual_dual)
      (h_mπ.pow 2),
    meromorphicOrderAt_mul (((h_mero_pd.pow 2).mul h_zeta).mul h_mero_π_π) h_mero_dual_dual,
    meromorphicOrderAt_mul ((h_mero_pd.pow 2).mul h_zeta) h_mero_π_π,
    meromorphicOrderAt_mul (h_mero_pd.pow 2) h_zeta,
    h_sq_pd, meromorphicOrderAt_partialZeta_one S]
  have h_base : ((-2 : ℤ) : WithTop ℤ) + (-1 : ℤ) + 0 + 0 + (2 : ℤ) + (2 : ℤ) = (1 : WithTop ℤ) :=
    rfl
  rw [← h_base]
  exact add_le_add
    (add_le_add
      (add_le_add
        (add_le_add (le_refl _) h_ord_π_π)
        h_ord_dual_dual)
      h_sq_π)
    h_sq_d

/-- **Theorem A (Non-Self-Dual Order-Excess Nonvanishing)**: if the $9$-factor Jacquet–Shalika
product $F_3(s)$ satisfies $\mathrm{Re}\,F_3(x) \ge 1$ for real $x > 1$ while its $3$-block factors
satisfy the non-self-dual order hypotheses at $s = 1$, then $L_{\pi_1}(1) \ne 0$. -/
theorem ne_zero_one_of_nonSelfDual_order_excess (S : Finset ℕ)
    {L_π L_dual L_π_dual L_π_π L_dual_dual : ℂ → ℂ}
    (h_an_π : AnalyticAt ℂ L_π 1) (h_an_dual : AnalyticAt ℂ L_dual 1)
    (h_zero_iff : L_π 1 = 0 ↔ L_dual 1 = 0)
    (h_ord_π_dual : meromorphicOrderAt L_π_dual 1 = (-1 : ℤ))
    (h_mero_π_π : MeromorphicAt L_π_π 1)
    (h_ord_π_π : 0 ≤ meromorphicOrderAt L_π_π 1)
    (h_mero_dual_dual : MeromorphicAt L_dual_dual 1)
    (h_ord_dual_dual : 0 ≤ meromorphicOrderAt L_dual_dual 1)
    (h_re_ge_one :
      ∀ x : ℝ, 1 < x →
        1 ≤ (threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual x).re) :
    L_π 1 ≠ 0 := by
  intro h_zero
  have h_ord_ge_one :
      (1 : WithTop ℤ) ≤
        meromorphicOrderAt
          (threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual) 1 :=
    one_le_meromorphicOrderAt_threeBlockTwistedProduct_of_eq_zero S h_an_π h_an_dual h_zero_iff
      h_ord_π_dual h_mero_π_π h_ord_π_π h_mero_dual_dual h_ord_dual_dual h_zero
  have h_pos :
      0 < meromorphicOrderAt
        (threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual) 1 :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega) : (0 : WithTop ℤ) < 1) h_ord_ge_one
  have h_tendsto_zero :
      Tendsto (threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual)
        (𝓝[≠] (1 : ℂ)) (𝓝 0) :=
    tendsto_zero_of_meromorphicOrderAt_pos h_pos
  have h_real_to_punctured : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_one] using
        (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ofReal_ne_one.mpr (ne_of_gt hx)
  have h_re_tendsto :
      Tendsto
        (fun x : ℝ ↦
          (threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual x).re)
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [zero_re, Function.comp_def] using
      (continuous_re.tendsto (0 : ℂ)).comp (h_tendsto_zero.comp h_real_to_punctured)
  have h_ev_lt :
      ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
        (threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual x).re < 1 :=
    h_re_tendsto.eventually (Iio_mem_nhds zero_lt_one)
  have h_both :
      ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
        1 < x ∧ (threeBlockTwistedProduct S L_π L_dual L_π_dual L_π_π L_dual_dual x).re < 1 :=
    eventually_mem_nhdsWithin.and h_ev_lt
  obtain ⟨x, hx_gt, hx_lt⟩ := h_both.exists
  exact (not_le_of_gt hx_lt) (h_re_ge_one x hx_gt)

/-- **General $2$-Block Landau Criterion**: if $L_{12}, L_{21}$ are entire with simultaneous
vanishing at $s = 1$, $(s - 1) L_{11}(s)$ and $(s - 1) L_{22}(s)$ extend to entire functions $R_1,
R_2$ at least one of which vanishes at a real point $x_0 \in \mathbb{R}$, and $L_{11} L_{22} L_{12}
L_{21}$ agrees on $\mathrm{Re}(s) > 1$ with a nonnegative Dirichlet series of positive leading term
$a(1) > 0$ and $\sigma_a \le 1$, then $L_{12}(1) \ne 0$. -/
theorem ne_zero_one_of_twoBlock_landau {L₁₁ L₂₂ L₁₂ L₂₁ R₁ R₂ : ℂ → ℂ} {a : ℕ → ℂ}
    (h₁₂ : Differentiable ℂ L₁₂) (h₂₁ : Differentiable ℂ L₂₁)
    (h_zero_iff : L₁₂ 1 = 0 ↔ L₂₁ 1 = 0)
    (hR₁ : Differentiable ℂ R₁) (hR₁_eq : ∀ s : ℂ, s ≠ 1 → (s - 1) * L₁₁ s = R₁ s)
    (hR₂ : Differentiable ℂ R₂) (hR₂_eq : ∀ s : ℂ, s ≠ 1 → (s - 1) * L₂₂ s = R₂ s)
    (h_triv : ∃ x₀ : ℝ, R₁ x₀ = 0 ∨ R₂ x₀ = 0)
    (ha₀ : 0 ≤ a) (ha₁ : 0 < a 1) (habs : LSeries.abscissaOfAbsConv a ≤ (1 : ℝ))
    (hEq : {s : ℂ | 1 < s.re}.EqOn (fun s ↦ L₁₁ s * L₂₂ s * L₁₂ s * L₂₁ s) (LSeries a)) :
    L₁₂ 1 ≠ 0 := by
  intro h_zero₁₂
  have h_zero₂₁ : L₂₁ 1 = 0 := h_zero_iff.mp h_zero₁₂
  let g₁ : ℂ → ℂ := dslope L₁₂ 1
  let g₂ : ℂ → ℂ := dslope L₂₁ 1
  have hg₁ : Differentiable ℂ g₁ := fun z ↦ ((h₁₂.analyticAt z).dslope 1).differentiableAt
  have hg₂ : Differentiable ℂ g₂ := fun z ↦ ((h₂₁.analyticAt z).dslope 1).differentiableAt
  let F_ext : ℂ → ℂ := fun s ↦ R₁ s * R₂ s * g₁ s * g₂ s
  have hF_diff : Differentiable ℂ F_ext := ((hR₁.mul hR₂).mul hg₁).mul hg₂
  have hF_eq : {s : ℂ | 1 < s.re}.EqOn F_ext (LSeries a) := by
    intro s hs
    have hs_ne : s ≠ 1 := by
      intro h_eq_one
      rw [h_eq_one, mem_ofPred_eq, one_re] at hs
      exact lt_irrefl (1 : ℝ) hs
    have h₁ : (s - 1) * g₁ s = L₁₂ s := by
      simpa only [g₁, smul_eq_mul] using sub_smul_dslope_of_zero h_zero₁₂ s
    have h₂ : (s - 1) * g₂ s = L₂₁ s := by
      simpa only [g₂, smul_eq_mul] using sub_smul_dslope_of_zero h_zero₂₁ s
    calc
      F_ext s = ((s - 1) * L₁₁ s) * ((s - 1) * L₂₂ s) * g₁ s * g₂ s := by
        simp only [F_ext, hR₁_eq s hs_ne, hR₂_eq s hs_ne]
      _ = L₁₁ s * L₂₂ s * ((s - 1) * g₁ s) * ((s - 1) * g₂ s) := by ring
      _ = L₁₁ s * L₂₂ s * L₁₂ s * L₂₁ s := by rw [h₁, h₂]
      _ = LSeries a s := hEq hs
  obtain ⟨x₀, hx₀⟩ := h_triv
  have h_pos : 0 < F_ext x₀ :=
    LSeries.positive_of_differentiable_of_eqOn ha₀ ha₁ hF_diff habs hF_eq x₀
  have h_vanish : F_ext x₀ = 0 := by
    rcases hx₀ with h₁ | h₂
    · simp [F_ext, h₁]
    · simp [F_ext, h₂]
  rw [h_vanish] at h_pos
  exact lt_irrefl (0 : ℂ) h_pos

/-- **Theorem B (Self-Dual Landau Trivial-Zero Nonvanishing)**: when
$\pi_1 \simeq \widetilde{\pi}_1$ has entire standard $L$-function $L_{\pi_1}$,
$(s - 1) L_{\pi_1 \times \widetilde{\pi}_1}(s)$ extends to an entire function on $\mathbb{C}$, and
$F_2(s) = L_{\pi_1 \times \widetilde{\pi}_1}(s)\,\zeta^S(s)\,L_{\pi_1}(s)^2$ agrees on
$\mathrm{Re}(s) > 1$ with a nonnegative Dirichlet series with $a(1) > 0$ and $\sigma_a \le 1$, we
have $L_{\pi_1}(1) \ne 0$. -/
theorem ne_zero_one_of_selfDual_landau (S : Finset ℕ) {L_π L_π_dual : ℂ → ℂ} {a : ℕ → ℂ}
    (h_ent : Differentiable ℂ L_π)
    (h_pole : ∃ R_ext : ℂ → ℂ, Differentiable ℂ R_ext ∧
      ∀ s : ℂ, s ≠ 1 → (s - 1) * L_π_dual s = R_ext s)
    (ha₀ : 0 ≤ a) (ha₁ : 0 < a 1) (habs : LSeries.abscissaOfAbsConv a ≤ (1 : ℝ))
    (hEq : {s : ℂ | 1 < s.re}.EqOn
      (fun s ↦ L_π_dual s * partialZeta S s * L_π s ^ 2) (LSeries a)) :
    L_π 1 ≠ 0 := by
  obtain ⟨R_ext, hR_diff, hR_eq⟩ := h_pole
  obtain ⟨G_S, hG_diff, -, hG_eq⟩ := exists_differentiable_sub_one_mul_partialZeta S
  have hG_neg_two : G_S ((-2 : ℝ) : ℂ) = 0 := by
    have h_ne : ((-2 : ℝ) : ℂ) ≠ 1 := by norm_num
    rw [← hG_eq _ h_ne]
    have h_cast : ((-2 : ℝ) : ℂ) = (-2 : ℂ) := by norm_num
    rw [h_cast, partialZeta_neg_two S, mul_zero]
  refine ne_zero_one_of_twoBlock_landau h_ent h_ent Iff.rfl hR_diff hR_eq hG_diff hG_eq
    ⟨-2, Or.inr hG_neg_two⟩ ha₀ ha₁ habs ?_
  intro s hs
  rw [← hEq hs]
  ring

/-- Concrete unconditional instantiation of Theorem B (`ne_zero_one_of_selfDual_landau`) on any
nontrivial quadratic Dirichlet character $\chi$ ($\chi \ne 1$, $\chi^2 = 1$), recovering
$L(1, \chi) \ne 0$ from the $2$-block isobaric product $(\zeta(s) L(s, \chi))^2$. -/
theorem quadratic_LFunction_one_ne_zero_via_selfDual_landau {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ_ne : χ ≠ 1) (hχ_sq : χ ^ 2 = 1) :
    DirichletCharacter.LFunction χ 1 ≠ 0 := by
  let b : ArithmeticFunction ℂ := χ.zetaMul * χ.zetaMul
  have hb_nonneg : 0 ≤ (b ·) := by
    intro n
    change 0 ≤ (χ.zetaMul * χ.zetaMul) n
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    exact mul_nonneg (DirichletCharacter.zetaMul_nonneg hχ_sq x.1)
      (DirichletCharacter.zetaMul_nonneg hχ_sq x.2)
  have hb_one : 0 < b 1 := by
    have hb_mult : b.IsMultiplicative :=
      χ.isMultiplicative_zetaMul.mul χ.isMultiplicative_zetaMul
    rw [hb_mult.map_one]
    exact zero_lt_one
  have hb_summable : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable (b ·) s := by
    intro s hs
    exact ArithmeticFunction.LSeriesSummable_mul
      (χ.LSeriesSummable_zetaMul hs) (χ.LSeriesSummable_zetaMul hs)
  have hb_abs : LSeries.abscissaOfAbsConv (b ·) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hb_summable (by simpa only [ofReal_re] using hy)
  obtain ⟨G₀, hG₀_diff, -, hG₀_eq⟩ := exists_differentiable_sub_one_mul_partialZeta ∅
  have h_pole_zeta : ∃ R_ext : ℂ → ℂ, Differentiable ℂ R_ext ∧
      ∀ s : ℂ, s ≠ 1 → (s - 1) * riemannZeta s = R_ext s := by
    refine ⟨G₀, hG₀_diff, fun s hs ↦ ?_⟩
    simpa only [partialZeta_empty] using hG₀_eq s hs
  refine ne_zero_one_of_selfDual_landau ∅ (L_π := DirichletCharacter.LFunction χ)
    (L_π_dual := riemannZeta) (a := (b ·))
    (DirichletCharacter.differentiable_LFunction hχ_ne) h_pole_zeta hb_nonneg hb_one hb_abs ?_
  intro s hs
  have h_zm : LSeries (χ.zetaMul ·) s = riemannZeta s * DirichletCharacter.LFunction χ s := by
    rw [DirichletCharacter.zetaMul, ArithmeticFunction.LSeries_mul']
    · congr 1
      · simpa only [ArithmeticFunction.natCoe_apply] using
          ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
      · rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
        exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
    · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
    · exact (LSeriesSummable_congr s fun hn ↦
        (χ.apply_eq_toArithmeticFunction_apply hn).symm).mpr
        (ZMod.LSeriesSummable_of_one_lt_re χ hs)
  have h_bm : LSeries (b ·) s = LSeries (χ.zetaMul ·) s * LSeries (χ.zetaMul ·) s :=
    ArithmeticFunction.LSeries_mul' (χ.LSeriesSummable_zetaMul hs) (χ.LSeriesSummable_zetaMul hs)
  simp only [partialZeta_empty]
  rw [h_bm, h_zm]
  ring

/-! ### 3. Concrete $\mathrm{GL}_1$ Partial Dirichlet $L$-Functions $L^S(s, \chi)$ -/

/-- The partial $\mathrm{GL}_1$ Dirichlet $L$-function
$L^S(s, \chi) = \prod_{p \in S, p \text{ prime}} (1 - \chi(p) p^{-s})\,L(s, \chi)$. -/
@[expose]
noncomputable def partialDirichletL (S : Finset ℕ) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-s))) * DirichletCharacter.LFunction χ s

/-- Unfolding formula for `partialDirichletL`. -/
theorem partialDirichletL_def (S : Finset ℕ) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) :
    partialDirichletL S χ s =
      (∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-s))) *
        DirichletCharacter.LFunction χ s :=
  rfl

/-- At $S = \varnothing$, `partialDirichletL` coincides with `DirichletCharacter.LFunction`. -/
@[simp, grind =]
theorem partialDirichletL_empty {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    partialDirichletL ∅ χ s = DirichletCharacter.LFunction χ s := by
  simp [partialDirichletL]

/-- For modulus $N = 1$, `partialDirichletL S χ` coincides with `partialZeta S`. -/
@[simp, grind =]
theorem partialDirichletL_modOne_eq (S : Finset ℕ) (χ : DirichletCharacter ℂ 1) (s : ℂ) :
    partialDirichletL S χ s = partialZeta S s := by
  have hχ : χ = 1 := Subsingleton.elim χ 1
  subst hχ
  rw [partialDirichletL_def, partialZeta_def, DirichletCharacter.LFunction_modOne_eq]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [MulChar.one_apply (isUnit_of_subsingleton (p : ZMod 1)), one_mul]

/-- `partialDirichletL S χ` is complex differentiable at $s$ whenever $\chi \ne 1$ or $s \ne 1$. -/
theorem differentiableAt_partialDirichletL (S : Finset ℕ) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1) :
    DifferentiableAt ℂ (partialDirichletL S χ) s :=
  (differentiable_primeEulerProd S (fun p ↦ χ p) s).mul
    (DirichletCharacter.differentiableAt_LFunction χ s hχs.symm)

/-- `partialDirichletL S χ` is complex analytic at $s$ whenever $\chi \ne 1$ or $s \ne 1$. -/
theorem analyticAt_partialDirichletL (S : Finset ℕ) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1) :
    AnalyticAt ℂ (partialDirichletL S χ) s := by
  rcases hχs with hχ | hs
  · have h_diff : Differentiable ℂ (partialDirichletL S χ) := fun z ↦
      differentiableAt_partialDirichletL S χ (.inl hχ)
    exact h_diff.analyticAt s
  · have h_diffOn : DifferentiableOn ℂ (partialDirichletL S χ) {1}ᶜ := fun z hz ↦
      (differentiableAt_partialDirichletL S χ (.inr hz)).differentiableWithinAt
    exact (h_diffOn.analyticOnNhd isOpen_compl_singleton) s hs

/-- **Unconditional $\mathrm{GL}_1$ Boundary Nonvanishing**: for every $s \in \mathbb{C}$ with
$1 \le \mathrm{Re}(s)$ and $(\chi \ne 1 \vee s \ne 1)$, `partialDirichletL S χ s ≠ 0`. -/
theorem partialDirichletL_ne_zero_of_one_le_re (S : Finset ℕ) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    partialDirichletL S χ s ≠ 0 := by
  rw [partialDirichletL_def]
  have hs_pos : 0 < s.re := zero_lt_one.trans_le hs
  have h_euler : (∏ p ∈ S.filter Nat.Prime, (1 - χ p * (p : ℂ) ^ (-s))) ≠ 0 :=
    primeEulerProd_ne_zero_of_re_pos S (fun p _ ↦ χ.norm_le_one p) hs_pos
  exact mul_ne_zero h_euler (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs hs)

/-- **Unconditional $\mathrm{GL}_1$ Meromorphic Order Zero**: for every $s \in \mathbb{C}$ with
$1 \le \mathrm{Re}(s)$ and $(\chi \ne 1 \vee s \ne 1)$,
$\mathrm{ord}_{z = s}\,L^S(z, \chi) = 0$. -/
theorem meromorphicOrderAt_partialDirichletL_of_one_le_re (S : Finset ℕ) {N : ℕ}
    [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    meromorphicOrderAt (partialDirichletL S χ) s = (0 : ℤ) :=
  meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
    (analyticAt_partialDirichletL S χ hχs)
    (partialDirichletL_ne_zero_of_one_le_re S χ hs hχs)

/-- At the trivial character $\chi = 1$ modulo $N$ and $s = 1$, `partialDirichletL` has a simple
pole: $\mathrm{ord}_{z = 1}\,L^S(z, 1) = -1$. -/
theorem meromorphicOrderAt_partialDirichletL_triv_one (S : Finset ℕ) {N : ℕ} [NeZero N] :
    meromorphicOrderAt (partialDirichletL S (1 : DirichletCharacter ℂ N)) 1 = (-1 : ℤ) := by
  let E : ℂ → ℂ := fun z ↦ ∏ p ∈ S.filter Nat.Prime, (1 - (1 : DirichletCharacter ℂ N) p *
    (p : ℂ) ^ (-z))
  have hE_an : AnalyticAt ℂ E 1 :=
    (differentiable_primeEulerProd S (fun p ↦ (1 : DirichletCharacter ℂ N) p)).analyticAt 1
  have hE_ne : E 1 ≠ 0 :=
    primeEulerProd_ne_zero_of_re_pos S
      (fun p _ ↦ (1 : DirichletCharacter ℂ N).norm_le_one p) (by simp)
  have h_congr : partialDirichletL S (1 : DirichletCharacter ℂ N) =ᶠ[𝓝[≠] (1 : ℂ)]
      E * partialZeta N.primeFactors := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h_pf : N.primeFactors.filter Nat.Prime = N.primeFactors :=
      Finset.filter_eq_self.mpr fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    have h_triv : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) z =
        (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-z))) * riemannZeta z :=
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hz
    rw [Pi.mul_apply, partialDirichletL_def, h_triv, partialZeta_def, h_pf]
  rw [meromorphicOrderAt_congr h_congr, meromorphicOrderAt_mul_of_ne_zero hE_an hE_ne,
    meromorphicOrderAt_partialZeta_one]

/-! ### 4. Unified $\mathrm{Re}(s) \ge 1$ Dichotomy, Pairwise Order Zero, and Sharpness -/

/-- **Theorem C, Part 1 (Higher-Rank Vertical-Line Dichotomy)**: if $L_\pi$ is nonvanishing on the
Euler-product half-plane $\mathrm{Re}(z) > 1$ and at every vertical height $t \in \mathbb{R}$ the
shifted function $w \mapsto L_\pi(w + it)$ satisfies either the non-self-dual $9$-factor hypothesis
(Theorem A) or the self-dual $2$-block Landau hypothesis (Theorem B), then $L_\pi(s) \ne 0$ for
every $s \in \mathbb{C}$ with $1 \le \mathrm{Re}(s)$. -/
theorem ne_zero_of_one_le_re_of_cuspidal_dichotomy (S : Finset ℕ) {L_π : ℂ → ℂ}
    (h_euler : ∀ z : ℂ, 1 < z.re → L_π z ≠ 0)
    (h_boundary : ∀ t : ℝ,
      (AnalyticAt ℂ (fun w : ℂ ↦ L_π (w + Complex.I * t)) 1 ∧
        ∃ L_dual L_π_dual L_π_π L_dual_dual : ℂ → ℂ,
          AnalyticAt ℂ L_dual 1 ∧
          (L_π (1 + Complex.I * t) = 0 ↔ L_dual 1 = 0) ∧
          meromorphicOrderAt L_π_dual 1 = (-1 : ℤ) ∧
          MeromorphicAt L_π_π 1 ∧ 0 ≤ meromorphicOrderAt L_π_π 1 ∧
          MeromorphicAt L_dual_dual 1 ∧ 0 ≤ meromorphicOrderAt L_dual_dual 1 ∧
          ∀ x : ℝ, 1 < x →
            1 ≤ (threeBlockTwistedProduct S (fun w : ℂ ↦ L_π (w + Complex.I * t))
              L_dual L_π_dual L_π_π L_dual_dual x).re) ∨
      (Differentiable ℂ (fun w : ℂ ↦ L_π (w + Complex.I * t)) ∧
        ∃ (L_π_dual : ℂ → ℂ) (a : ℕ → ℂ),
          (∃ R_ext : ℂ → ℂ, Differentiable ℂ R_ext ∧
            ∀ w : ℂ, w ≠ 1 → (w - 1) * L_π_dual w = R_ext w) ∧
          0 ≤ a ∧ 0 < a 1 ∧ LSeries.abscissaOfAbsConv a ≤ (1 : ℝ) ∧
          {w : ℂ | 1 < w.re}.EqOn
            (fun w ↦ L_π_dual w * partialZeta S w * (L_π (w + Complex.I * t)) ^ 2)
            (LSeries a)))
    {s : ℂ} (hs : 1 ≤ s.re) :
    L_π s ≠ 0 := by
  rcases hs.eq_or_lt with hs_eq | hs_gt
  · have hs_decomp : s = 1 + Complex.I * s.im := by
      apply Complex.ext
      · simp [← hs_eq]
      · simp
    rw [hs_decomp]
    rcases h_boundary s.im with
      ⟨h_an, L_dual, L_π_dual, L_π_π, L_dual_dual, h_an_d, h_iff, h_ord_pd,
        h_m_pp, h_o_pp, h_m_dd, h_o_dd, h_re⟩ |
      ⟨h_ent, L_π_dual, a, h_pole, ha₀, ha₁, habs, hEq⟩
    · exact ne_zero_one_of_nonSelfDual_order_excess S h_an h_an_d h_iff h_ord_pd
        h_m_pp h_o_pp h_m_dd h_o_dd h_re
    · exact ne_zero_one_of_selfDual_landau S h_ent h_pole ha₀ ha₁ habs hEq
  · exact h_euler s hs_gt

/-- **Theorem C, Part 2 (Unified Rank $n \ge 1$ Boundary Nonvanishing & Order Zero)**: combines
unconditional $\mathrm{GL}_1$ partial Dirichlet $L$-function nonvanishing ($n = 1$ with
$\chi \ne 1 \vee s \ne 1$) and the rank $n \ge 2$ Jacquet–Shalika dichotomy on
$1 \le \mathrm{Re}(s)$ into a single nonvanishing and meromorphic order-zero theorem. -/
theorem rank_dichotomy_ne_zero_of_one_le_re (n : ℕ) (hn : 1 ≤ n) (S : Finset ℕ)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {L_π : ℂ → ℂ} {s : ℂ}
    (hs : 1 ≤ s.re) (h_an_s : AnalyticAt ℂ L_π s)
    (h_rank_one : n = 1 → (χ ≠ 1 ∨ s ≠ 1) ∧ L_π = partialDirichletL S χ)
    (h_higher_rank : 2 ≤ n →
      (∀ z : ℂ, 1 < z.re → L_π z ≠ 0) ∧
      ((AnalyticAt ℂ (fun w : ℂ ↦ L_π (w + Complex.I * s.im)) 1 ∧
        ∃ L_dual L_π_dual L_π_π L_dual_dual : ℂ → ℂ,
          AnalyticAt ℂ L_dual 1 ∧
          (L_π (1 + Complex.I * s.im) = 0 ↔ L_dual 1 = 0) ∧
          meromorphicOrderAt L_π_dual 1 = (-1 : ℤ) ∧
          MeromorphicAt L_π_π 1 ∧ 0 ≤ meromorphicOrderAt L_π_π 1 ∧
          MeromorphicAt L_dual_dual 1 ∧ 0 ≤ meromorphicOrderAt L_dual_dual 1 ∧
          ∀ x : ℝ, 1 < x →
            1 ≤ (threeBlockTwistedProduct S (fun w : ℂ ↦ L_π (w + Complex.I * s.im))
              L_dual L_π_dual L_π_π L_dual_dual x).re) ∨
      (Differentiable ℂ (fun w : ℂ ↦ L_π (w + Complex.I * s.im)) ∧
        ∃ (L_π_dual : ℂ → ℂ) (a : ℕ → ℂ),
          (∃ R_ext : ℂ → ℂ, Differentiable ℂ R_ext ∧
            ∀ w : ℂ, w ≠ 1 → (w - 1) * L_π_dual w = R_ext w) ∧
          0 ≤ a ∧ 0 < a 1 ∧ LSeries.abscissaOfAbsConv a ≤ (1 : ℝ) ∧
          {w : ℂ | 1 < w.re}.EqOn
            (fun w ↦ L_π_dual w * partialZeta S w * (L_π (w + Complex.I * s.im)) ^ 2)
            (LSeries a)))) :
    L_π s ≠ 0 ∧ meromorphicOrderAt L_π s = (0 : ℤ) := by
  have h_ne : L_π s ≠ 0 := by
    rcases hn.eq_or_lt with h1 | hgt1
    · obtain ⟨hχs, rfl⟩ := h_rank_one h1.symm
      exact partialDirichletL_ne_zero_of_one_le_re S χ hs hχs
    · obtain ⟨h_euler, h_bd⟩ := h_higher_rank hgt1
      rcases hs.eq_or_lt with hs_eq | hs_gt
      · have hs_decomp : s = 1 + Complex.I * s.im := by
          apply Complex.ext
          · simp [← hs_eq]
          · simp
        rw [hs_decomp]
        rcases h_bd with
          ⟨h_an, L_dual, L_π_dual, L_π_π, L_dual_dual, h_an_d, h_iff, h_ord_pd,
            h_m_pp, h_o_pp, h_m_dd, h_o_dd, h_re⟩ |
          ⟨h_ent, L_π_dual, a, h_pole, ha₀, ha₁, habs, hEq⟩
        · exact ne_zero_one_of_nonSelfDual_order_excess S h_an h_an_d h_iff h_ord_pd
            h_m_pp h_o_pp h_m_dd h_o_dd h_re
        · exact ne_zero_one_of_selfDual_landau S h_ent h_pole ha₀ ha₁ habs hEq
      · exact h_euler s hs_gt
  exact ⟨h_ne, meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero h_an_s h_ne⟩

/-- **Theorem C, Part 3 (Pairwise Rankin–Selberg Meromorphic Order Zero)**:
away from the simple pole $(E, z = 1)$ where $E$ represents $\pi \simeq \tau$, a pairwise
Rankin–Selberg $L$-function $L_{\pi \times \widetilde{\tau}}$ satisfying Euler-product nonvanishing
for $\mathrm{Re}(z) > 1$ and the $2$-block Landau positivity bound along $\mathrm{Re}(z) = 1$
satisfies $L_{\pi \times \widetilde{\tau}}(z) \ne 0$ and
$\mathrm{ord}_{w = z}\,L_{\pi \times \widetilde{\tau}}(w) = 0$ on $1 \le \mathrm{Re}(z)$. -/
theorem meromorphicOrderAt_rankinSelberg_of_one_le_re {equiv : Prop} {L_pair : ℂ → ℂ}
    (h_an : ∀ z : ℂ, (¬ equiv ∨ z ≠ 1) → AnalyticAt ℂ L_pair z)
    (h_euler : ∀ z : ℂ, 1 < z.re → L_pair z ≠ 0)
    (h_crit : ∀ t : ℝ, (¬ equiv ∨ t ≠ 0) →
      Differentiable ℂ (fun w : ℂ ↦ L_pair (w + Complex.I * t)) ∧
      ∃ (L₁₁ L₂₂ L₂₁ R₁ R₂ : ℂ → ℂ) (a : ℕ → ℂ),
        Differentiable ℂ L₂₁ ∧
        (L_pair (1 + Complex.I * t) = 0 ↔ L₂₁ 1 = 0) ∧
        Differentiable ℂ R₁ ∧ (∀ w : ℂ, w ≠ 1 → (w - 1) * L₁₁ w = R₁ w) ∧
        Differentiable ℂ R₂ ∧ (∀ w : ℂ, w ≠ 1 → (w - 1) * L₂₂ w = R₂ w) ∧
        (∃ x₀ : ℝ, R₁ x₀ = 0 ∨ R₂ x₀ = 0) ∧
        0 ≤ a ∧ 0 < a 1 ∧ LSeries.abscissaOfAbsConv a ≤ (1 : ℝ) ∧
        {w : ℂ | 1 < w.re}.EqOn
          (fun w ↦ L₁₁ w * L₂₂ w * L_pair (w + Complex.I * t) * L₂₁ w) (LSeries a))
    {z : ℂ} (hz : 1 ≤ z.re) (h_away : ¬ equiv ∨ z ≠ 1) :
    L_pair z ≠ 0 ∧ meromorphicOrderAt L_pair z = (0 : ℤ) := by
  have h_an_z : AnalyticAt ℂ L_pair z := h_an z h_away
  have h_ne : L_pair z ≠ 0 := by
    rcases hz.eq_or_lt with hz_eq | hz_gt
    · have hz_decomp : z = 1 + Complex.I * z.im := by
        apply Complex.ext
        · simp [← hz_eq]
        · simp
      have h_away_im : ¬ equiv ∨ z.im ≠ 0 := by
        rcases h_away with hne_eq | hne_one
        · exact .inl hne_eq
        · refine .inr fun him_zero ↦ hne_one ?_
          rw [hz_decomp, him_zero, ofReal_zero, mul_zero, add_zero]
      obtain ⟨h_diff_pair, L₁₁, L₂₂, L₂₁, R₁, R₂, a, h₂₁, h_iff, hR₁, hR₁_eq, hR₂, hR₂_eq,
        h_triv, ha₀, ha₁, habs, hEq⟩ := h_crit z.im h_away_im
      rw [hz_decomp]
      exact ne_zero_one_of_twoBlock_landau h_diff_pair h₂₁ h_iff hR₁ hR₁_eq hR₂ hR₂_eq
        h_triv ha₀ ha₁ habs hEq
    · exact h_euler z hz_gt
  exact ⟨h_ne, meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero h_an_z h_ne⟩

/-- Non-unitarily shifted partial zeta function $Z_{-3}(s) := \zeta^\varnothing(s - 3)$, modeling
the non-unitary $\mathrm{GL}_1$ character $|\cdot|^{-3}$ whose zeros reach $\mathrm{Re}(s) = 1$. -/
@[expose]
noncomputable def nonUnitaryShiftedZeta (s : ℂ) : ℂ :=
  partialZeta ∅ (s - 3)

/-- Unfolding formula for `nonUnitaryShiftedZeta`. -/
theorem nonUnitaryShiftedZeta_def (s : ℂ) :
    nonUnitaryShiftedZeta s = partialZeta ∅ (s - 3) :=
  rfl

/-- Sharpness of $\mathrm{Re}(s) \ge 1$: outside $\mathrm{Re}(s) \ge 1$, the unitary $\mathrm{GL}_1$
partial zeta function `partialZeta ∅` vanishes at $s = -2$. -/
theorem partialZeta_empty_neg_two : partialZeta ∅ (-2) = 0 :=
  partialZeta_neg_two ∅

/-- At $s = -2$ outside $\mathrm{Re}(s) \ge 1$, `partialZeta ∅` has nonzero meromorphic order. -/
theorem meromorphicOrderAt_partialZeta_empty_neg_two_ne_zero :
    meromorphicOrderAt (partialZeta ∅) (-2) ≠ 0 := by
  have han : AnalyticAt ℂ (partialZeta ∅) (-2) :=
    analyticAt_partialZeta_of_ne_one ∅ (by norm_num)
  have hge : (1 : WithTop ℤ) ≤ meromorphicOrderAt (partialZeta ∅) (-2) :=
    one_le_meromorphicOrderAt_of_analyticAt_eq_zero han partialZeta_empty_neg_two
  exact ne_of_gt (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega) : (0 : WithTop ℤ) < 1) hge)

/-- `nonUnitaryShiftedZeta` is complex analytic at $s = 1$ (since $1 - 3 = -2 \ne 1$). -/
theorem analyticAt_nonUnitaryShiftedZeta_one :
    AnalyticAt ℂ nonUnitaryShiftedZeta 1 := by
  have han : AnalyticAt ℂ (partialZeta ∅) ((1 : ℂ) - 3) :=
    analyticAt_partialZeta_of_ne_one ∅ (by norm_num)
  have hsub : AnalyticAt ℂ (fun s : ℂ ↦ s - (3 : ℂ)) 1 :=
    analyticAt_id.sub analyticAt_const
  exact AnalyticAt.comp (g := partialZeta ∅) (f := fun s : ℂ ↦ s - (3 : ℂ)) han hsub

/-- Sharpness of unitarity: the non-unitarily shifted $L$-function `nonUnitaryShiftedZeta` vanishes
at $s = 1$ on the boundary $\mathrm{Re}(s) \ge 1$. -/
@[simp, grind =]
theorem nonUnitaryShiftedZeta_one : nonUnitaryShiftedZeta 1 = 0 := by
  rw [nonUnitaryShiftedZeta_def]
  have hsub : (1 : ℂ) - 3 = -2 := by norm_num
  rw [hsub]
  exact partialZeta_empty_neg_two

/-- Unitarity is indispensable for boundary nonvanishing: there exists $s \in \mathbb{C}$ with
$1 \le \mathrm{Re}(s)$ at which the non-unitary twist `nonUnitaryShiftedZeta` is analytic and
vanishes. -/
theorem exists_one_le_re_nonUnitaryShiftedZeta_eq_zero :
    ∃ s : ℂ, 1 ≤ s.re ∧ AnalyticAt ℂ nonUnitaryShiftedZeta s ∧ nonUnitaryShiftedZeta s = 0 :=
  ⟨1, by simp, analyticAt_nonUnitaryShiftedZeta_one, nonUnitaryShiftedZeta_one⟩

end PaperLib.IsobaricMultiplicityOne.NonvanishingBoundary
