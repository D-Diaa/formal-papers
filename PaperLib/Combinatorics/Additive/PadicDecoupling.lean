module

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Martingale $L^{2s}$ 2-Smoothness, Higher-Order Additive Energy, and $p$-Adic Decoupling

This module develops the finite martingale $L^{2s}$ 2-smoothness inequality and applies it
inductively across $p$-adic valuation fibers on $\mathbb{Z}/(p^{J+1} M)\mathbb{Z}$ to establish
Bourgain–Chang's $p$-adic additive energy decoupling inequality on top of the canonical higher
energies `Finset.mulHigherEnergy` and `Finset.addHigherEnergy` from
`PaperLib.Combinatorics.Additive.HigherSidon`:

1. **Higher-order energy helper API (`Finset.mulHigherEnergy_one_left`,
   `Finset.card_pow_le_mulHigherEnergy`, `Finset.mulHigherEnergy_image_of_injective`)**:
   the `s = 1` evaluation, diagonal lower bound `#A ^ s ≤ M_{s,k}(A)`, and injective homomorphism
   invariance for `Finset.mulHigherEnergy` and `Finset.addHigherEnergy`.
2. **Finite martingale $L^{2s}$ 2-smoothness (`Finset.rpow_sum_norm_add_pow_le_of_fiber_mean_zero`,
   `Finset.rpow_sum_norm_sum_le_of_martingale`)**: for finite $\Omega$, a map
   $\pi : \Omega \to \Omega'$, functions $f, g : \Omega \to \mathbb{C}$ with $f$ constant on
   $\pi$-fibers and $g$ having mean $0$ on every $\pi$-fiber, and any integer $s \ge 1$,
   \[
     \Bigl(\sum_{\omega} \|f(\omega) + g(\omega)\|^{2s}\Bigr)^{1/s}
       \le \Bigl(\sum_{\omega} \|f(\omega)\|^{2s}\Bigr)^{1/s}
         + (2s - 1)\Bigl(\sum_{\omega} \|g(\omega)\|^{2s}\Bigr)^{1/s},
   \]
   proved via exact $L^2$ orthogonality at $s = 1$ and the polynomial $C^2$ bound
   $\varphi''(t) \le 2(2s - 1)\bigl(\sum_\omega \|g(\omega)\|^{2s}\bigr)^{1/s}$ on
   $\varphi(t) = \bigl(\sum_\omega \|f(\omega) + t g(\omega)\|^{2s}\bigr)^{1/s}$ for $s \ge 2$.
3. **Exponential sum moments on $\mathbb{Z}/N\mathbb{Z}$ (`ZMod.expSum`,
   `ZMod.sum_norm_expSum_pow_eq_card_mod`, `ZMod.sum_norm_expSum_pow_eq_addHigherEnergy`)**:
   character orthogonality equates the $2s$-th moment of the exponential sum of
   $A \subseteq \mathbb{Z}$ on $\mathbb{Z}/N\mathbb{Z}$ with
   $N \cdot \mathrm{addHigherEnergy}\ s\ 2\ A$ whenever $\forall a \in A,\ 2s|a| < N$.
4. **$p$-Adic valuation fibers and decoupling (`Finset.padicFiber`,
   `Finset.addHigherEnergy_rpow_le_of_padic_decomp`,
   `Finset.addHigherEnergy_rpow_le_sum_padicFiber`)**: decomposing
   $A \subseteq \mathbb{Z} \setminus \{0\}$ into $p$-adic valuation levels $p^j A_j$ ($p > 1$,
   hence for every prime $p$) on $\mathbb{Z}/(p^{J+1} M)\mathbb{Z}$ with projections $\pi_j$ onto
   $\mathbb{Z}/(p^{J-j} M)\mathbb{Z}$ yields
   \[
     \mathrm{addHigherEnergy}(s, 2, A)^{1/s}
       \le (2s - 1) \sum_{j = 0}^{J} \mathrm{addHigherEnergy}(s, 2, A_j)^{1/s}.
   \]
5. **Non-vacuity and sharpness witnesses**: exact computation
   `Finset.addHigherEnergy 2 2 {0, 1} = 6`, exact $L^2$ orthogonality at $s = 1$, asymptotic
   optimality of $2s - 1$ for every $s \ge 1$ on `Fin 2`, the geometric triple
   $A = \{1, p, p^2\}$ achieving equality at $s = 1$ and $\sqrt{15} > 3$ at $s = 2$, and failure
   when $0 \in A$.

## Main declarations

* `Finset.mulHigherEnergy_one_left`, `Finset.addHigherEnergy_one_left`,
  `Finset.card_pow_le_mulHigherEnergy`, `Finset.card_pow_le_addHigherEnergy`,
  `Finset.mulHigherEnergy_image_of_injective`, `Finset.addHigherEnergy_image_of_injective`:
  `s = 1` evaluation, diagonal lower bound, and injective homomorphism invariance.
* `Finset.sum_norm_add_sq_eq_of_fiber_mean_zero`: exact $L^2$ martingale Pythagorean identity.
* `Finset.rpow_sum_norm_add_pow_le_of_fiber_mean_zero`: finite martingale $L^{2s}$ 2-smoothness
  inequality with sharp constant $2s - 1$.
* `Finset.rpow_sum_norm_sum_le_of_martingale`,
  `Finset.rpow_sum_norm_sum_le_mul_sum_of_martingale`: inductive martingale decoupling bounds.
* `ZMod.expSum`, `ZMod.sum_norm_expSum_pow_eq_card_mod`,
  `ZMod.sum_norm_expSum_pow_eq_addHigherEnergy`: $2s$-th exponential-sum moment identities on
  `ZMod N`.
* `Finset.padicFiber`, `Finset.addHigherEnergy_rpow_le_of_padic_decomp`,
  `Finset.addHigherEnergy_rpow_le_sum_padicFiber`,
  `Finset.addHigherEnergy_rpow_le_sum_padicFiber_sup`: Bourgain–Chang $p$-adic energy decoupling.
* Witnesses: `Finset.addHigherEnergy_pair_zero_one_two`,
  `Finset.exists_martingale_rpow_sum_eq_one`, `Finset.exists_martingale_rpow_sum_gt`,
  `Finset.padicFiber_geometric_triple`, `Finset.addHigherEnergy_geometric_triple_eq_one`,
  `Finset.addHigherEnergy_geometric_triple_gt_sum`, `Finset.exists_padicFiber_fail_of_zero_mem`.
-/

@[expose] public section

open scoped BigOperators Combinatorics.Additive

namespace Finset

/-! ### Higher-Order Multiplicative and Additive Energy Helpers -/

section HigherEnergyHelpers

variable {α : Type*} [CommMonoid α] [DecidableEq α]

/-- At tuple length `s = 1`, `mulHigherEnergy 1 k A` equals `#A` for every exponent `k`. -/
@[to_additive (attr := simp) addHigherEnergy_one_left
/-- At tuple length `s = 1`, `addHigherEnergy 1 k A` equals `#A` for every exponent `k`. -/]
theorem mulHigherEnergy_one_left (k : ℕ) (A : Finset α) :
    mulHigherEnergy 1 k A = #A := by
  have himg : (Fintype.piFinset fun _ : Fin 1 ↦ A).image (fun a ↦ ∏ i, a i) = A := by
    ext x
    simp only [mem_image, Fintype.mem_piFinset, Fin.prod_univ_one]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha 0, fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩⟩
  have hrep : ∀ x ∈ A, mulRepCount 1 A x = 1 := by
    intro x hx
    rw [mulRepCount_def, card_eq_one]
    refine ⟨fun _ ↦ x, ?_⟩
    ext a
    simp only [mem_filter, Fintype.mem_piFinset, Fin.prod_univ_one, mem_singleton]
    refine ⟨fun ha ↦ funext fun i ↦ by rw [Fin.eq_zero i, ha.2], fun ha ↦ ?_⟩
    subst ha
    exact ⟨fun _ ↦ hx, rfl⟩
  rw [mulHigherEnergy_def, himg]
  calc
    ∑ n ∈ A, mulRepCount 1 A n ^ k = ∑ _n ∈ A, 1 ^ k :=
      sum_congr rfl fun n hn ↦ by rw [hrep n hn]
    _ = #A := by simp

/-- For every `1 ≤ k`, `#A ^ s ≤ mulHigherEnergy s k A` since every positive representation count
satisfies `m ≤ m ^ k`. -/
@[to_additive card_pow_le_addHigherEnergy
/-- For every `1 ≤ k`, `#A ^ s ≤ addHigherEnergy s k A` since every positive representation count
satisfies `r ≤ r ^ k`. -/]
theorem card_pow_le_mulHigherEnergy {s k : ℕ} (hk : 1 ≤ k) (A : Finset α) :
    #A ^ s ≤ mulHigherEnergy s k A := by
  rw [← sum_mulRepCount s A, mulHigherEnergy_def]
  refine sum_le_sum fun n _ ↦ ?_
  rcases eq_or_ne (mulRepCount s A n) 0 with h0 | hne
  · simp [h0]
  · exact le_trans (by simp) (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) hk)

/-- Injective monoid homomorphisms preserve `mulHigherEnergy`. -/
@[to_additive
/-- Injective additive monoid homomorphisms preserve `addHigherEnergy`. -/]
theorem mulHigherEnergy_image_of_injective {β : Type*} [CommMonoid β] [DecidableEq β]
    {f : α →* β} (hf : Function.Injective f) (s k : ℕ) (A : Finset α) :
    mulHigherEnergy s k (A.image f) = mulHigherEnergy s k A := by
  have hrep : ∀ n ∈ (Fintype.piFinset fun _ : Fin s ↦ A).image (fun a ↦ ∏ i, a i),
      mulRepCount s (A.image f) (f n) = mulRepCount s A n := by
    intro n _
    symm
    rw [mulRepCount_def, mulRepCount_def]
    refine card_bij (fun b _ i ↦ f (b i)) ?_ ?_ ?_
    · intro b hb
      rw [mem_filter, Fintype.mem_piFinset] at hb ⊢
      exact ⟨fun i ↦ mem_image_of_mem f (hb.1 i), by rw [← map_prod, hb.2]⟩
    · intro b₁ _ b₂ _ h
      exact funext fun i ↦ hf (congrFun h i)
    · intro c hc
      rw [mem_filter, Fintype.mem_piFinset] at hc
      choose a haA using fun i ↦ mem_image.mp (hc.1 i)
      refine ⟨a, ?_, funext fun i ↦ (haA i).2⟩
      rw [mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ (haA i).1, hf ?_⟩
      rw [map_prod, ← hc.2]
      exact prod_congr rfl fun i _ ↦ (haA i).2
  rw [mulHigherEnergy_def, mulHigherEnergy_def]
  have himg : (Fintype.piFinset fun _ : Fin s ↦ A.image f).image (fun c ↦ ∏ i, c i) =
      ((Fintype.piFinset fun _ : Fin s ↦ A).image fun a ↦ ∏ i, a i).image f := by
    ext y
    simp only [mem_image, Fintype.mem_piFinset]
    refine ⟨fun ⟨c, hc, hcy⟩ ↦ ?_, fun ⟨n, ⟨a, ha, han⟩, hny⟩ ↦ ?_⟩
    · choose a haA using hc
      refine ⟨∏ i, a i, ⟨a, fun i ↦ (haA i).1, rfl⟩, ?_⟩
      rw [map_prod, ← hcy]
      exact prod_congr rfl fun i _ ↦ (haA i).2
    · refine ⟨fun i ↦ f (a i), fun i ↦ ⟨a i, ha i, rfl⟩, ?_⟩
      rw [← map_prod, han, hny]
  rw [himg, sum_image (fun _ _ _ _ h ↦ hf h)]
  exact sum_congr rfl fun n hn ↦ by rw [hrep n hn]

end HigherEnergyHelpers

/-! ### Finite Martingale $L^{2s}$ 2-Smoothness Inequality -/

section MartingaleTwoSmoothness

/-- Fiber orthogonality: if `h : Ω → ℂ` is constant on fibers of `π : Ω → Ω'` and `g : Ω → ℂ`
has mean `0` on every `π`-fiber, then `∑ ω, h ω * star (g ω) = 0`. -/
theorem sum_mul_star_eq_zero_of_fiber_mean_zero {Ω Ω' : Type*}
    [Fintype Ω] [DecidableEq Ω']
    (π : Ω → Ω') {h g : Ω → ℂ}
    (hh : ∀ ω₁ ω₂, π ω₁ = π ω₂ → h ω₁ = h ω₂)
    (hg : ∀ y : Ω', ∑ ω ∈ univ.filter fun ω ↦ π ω = y, g ω = 0) :
    ∑ ω : Ω, h ω * star (g ω) = 0 := by
  have hpart : ∑ ω : Ω, h ω * star (g ω) =
      ∑ y ∈ univ.image π, ∑ ω ∈ univ.filter fun ω ↦ π ω = y, h ω * star (g ω) := by
    rw [← sum_fiberwise_of_maps_to (t := univ.image π) (fun ω _ ↦ mem_image_of_mem π (mem_univ ω))]
  rw [hpart]
  refine sum_eq_zero fun y hy ↦ ?_
  obtain ⟨ω₀, _, hπ₀⟩ := mem_image.1 hy
  calc ∑ ω ∈ univ.filter fun ω ↦ π ω = y, h ω * star (g ω)
      = ∑ ω ∈ univ.filter fun ω ↦ π ω = y, h ω₀ * star (g ω) :=
        sum_congr rfl fun ω hω ↦ by rw [hh ω ω₀ ((mem_filter.1 hω).2.trans hπ₀.symm)]
    _ = h ω₀ * star (∑ ω ∈ univ.filter fun ω ↦ π ω = y, g ω) := by
        rw [← mul_sum, star_sum]
    _ = 0 := by rw [hg y, star_zero, mul_zero]

private lemma norm_sq_eq_mul_star_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma norm_add_real_mul_sq (z w : ℂ) (t : ℝ) :
    ‖z + (t : ℂ) * w‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * (z * star w).re + t ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_sq_eq_mul_star_re, norm_sq_eq_mul_star_re z, norm_sq_eq_mul_star_re w]
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, add_mul, mul_add,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **Exact $L^2$ martingale orthogonality**: when `f` is `π`-invariant and `g` has fiber-mean
`0`, `∑ ω, ‖f ω + g ω‖ ^ 2 = ∑ ω, ‖f ω‖ ^ 2 + ∑ ω, ‖g ω‖ ^ 2`. -/
theorem sum_norm_add_sq_eq_of_fiber_mean_zero {Ω Ω' : Type*}
    [Fintype Ω] [DecidableEq Ω']
    (π : Ω → Ω') {f g : Ω → ℂ}
    (hf : ∀ ω₁ ω₂, π ω₁ = π ω₂ → f ω₁ = f ω₂)
    (hg : ∀ y : Ω', ∑ ω ∈ univ.filter fun ω ↦ π ω = y, g ω = 0) :
    ∑ ω : Ω, ‖f ω + g ω‖ ^ 2 = ∑ ω : Ω, ‖f ω‖ ^ 2 + ∑ ω : Ω, ‖g ω‖ ^ 2 := by
  have hcross : ∑ ω : Ω, (f ω * star (g ω)).re = 0 := by
    have h0 := sum_mul_star_eq_zero_of_fiber_mean_zero π hf hg
    simpa [Complex.re_sum] using congrArg Complex.re h0
  have hterm : ∀ ω : Ω, ‖f ω + g ω‖ ^ 2 =
      ‖f ω‖ ^ 2 + 2 * (f ω * star (g ω)).re + ‖g ω‖ ^ 2 := fun ω ↦ by
    simpa using norm_add_real_mul_sq (f ω) (g ω) 1
  simp_rw [hterm, sum_add_distrib, ← mul_sum, hcross, mul_zero, add_zero]

private lemma sum_pow_pos_of_ne_zero {Ω Ω' : Type*}
    [Fintype Ω] [DecidableEq Ω']
    (π : Ω → Ω') {f g : Ω → ℂ} {s : ℕ}
    (hf : ∀ ω₁ ω₂, π ω₁ = π ω₂ → f ω₁ = f ω₂)
    (hg : ∀ y : Ω', ∑ ω ∈ univ.filter fun ω ↦ π ω = y, g ω = 0)
    (hfne : ∃ ω₀ : Ω, f ω₀ ≠ 0) (t : ℝ) :
    0 < ∑ ω : Ω, ‖f ω + (t : ℂ) * g ω‖ ^ (2 * s) := by
  refine lt_of_le_of_ne (sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun heq ↦ ?_
  have hzero : ∀ ω : Ω, f ω + (t : ℂ) * g ω = 0 := fun ω ↦ by
    have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _).1 heq.symm
      ω (mem_univ ω)
    exact norm_eq_zero.1 (pow_eq_zero_iff'.1 h1).1
  obtain ⟨ω₀, hω₀⟩ := hfne
  let S : Finset Ω := univ.filter fun ω ↦ π ω = π ω₀
  have hsum : ∑ ω ∈ S, (f ω + (t : ℂ) * g ω) = 0 := sum_eq_zero fun ω _ ↦ hzero ω
  rw [sum_add_distrib, ← mul_sum, hg (π ω₀), mul_zero, add_zero] at hsum
  have hfS : ∑ ω ∈ S, f ω = (#S : ℂ) * f ω₀ := by
    rw [sum_congr rfl fun ω hω ↦ hf ω ω₀ (mem_filter.1 hω).2, sum_const, nsmul_eq_mul]
  rw [hfS, mul_eq_zero] at hsum
  have hS_pos : 0 < #S := Finset.Nonempty.card_pos ⟨ω₀, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  exact hsum.elim (Nat.cast_ne_zero.2 hS_pos.ne') hω₀

private lemma second_deriv_rpow_sum_le {Ω : Type*} [Fintype Ω] {f g : Ω → ℂ} {s : ℕ}
    (hs : 2 ≤ s) (t : ℝ) :
    let r : Ω → ℝ → ℝ := fun ω u ↦ ‖f ω‖ ^ 2 + 2 * u * (f ω * star (g ω)).re + u ^ 2 * ‖g ω‖ ^ 2
    let r' : Ω → ℝ → ℝ := fun ω u ↦ 2 * (f ω * star (g ω)).re + 2 * u * ‖g ω‖ ^ 2
    ∑ ω : Ω,
      ((s : ℝ) * ((s - 1 : ℕ) : ℝ) * (r ω t) ^ (s - 2) * (r' ω t) ^ 2 +
        (s : ℝ) * (r ω t) ^ (s - 1) * (2 * ‖g ω‖ ^ 2)) ≤
      2 * (s : ℝ) * (2 * s - 1 : ℝ) *
        (∑ ω : Ω, (r ω t) ^ s) ^ (1 - 1 / (s : ℝ)) *
        (∑ ω : Ω, ‖g ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) := by
  intro r r'
  have hr_eq : ∀ ω u, r ω u = ‖f ω + (u : ℂ) * g ω‖ ^ 2 := fun ω u ↦
    (norm_add_real_mul_sq (f ω) (g ω) u).symm
  have hr_nonneg : ∀ ω u, 0 ≤ r ω u := fun ω u ↦ by rw [hr_eq]; positivity
  have hr'_eq : ∀ ω, r' ω t = 2 * ((f ω + (t : ℂ) * g ω) * star (g ω)).re := fun ω ↦ by
    rw [add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul, ← norm_sq_eq_mul_star_re]
    dsimp [r']
    ring
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by linarith
  have hterm : ∀ ω : Ω,
      (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (r ω t) ^ (s - 2) * (r' ω t) ^ 2 +
        (s : ℝ) * (r ω t) ^ (s - 1) * (2 * ‖g ω‖ ^ 2) ≤
      2 * (s : ℝ) * (2 * s - 1 : ℝ) * ((r ω t) ^ (s - 1) * ‖g ω‖ ^ 2) := by
    intro ω
    have hr'_sq : (r' ω t) ^ 2 ≤ 4 * r ω t * ‖g ω‖ ^ 2 := by
      have habs : |r' ω t| ≤ 2 * ‖f ω + (t : ℂ) * g ω‖ * ‖g ω‖ := by
        rw [hr'_eq ω, abs_mul, abs_of_nonneg (by norm_num)]
        calc (2 : ℝ) * |((f ω + (t : ℂ) * g ω) * star (g ω)).re|
            ≤ 2 * ‖(f ω + (t : ℂ) * g ω) * star (g ω)‖ :=
              mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
          _ = 2 * ‖f ω + (t : ℂ) * g ω‖ * ‖g ω‖ := by rw [norm_mul, norm_star, mul_assoc]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq; rw [hr_eq ω t]; linarith
    have hcoeff_nonneg : 0 ≤ (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (r ω t) ^ (s - 2) :=
      mul_nonneg (mul_nonneg hs_pos.le (Nat.cast_nonneg _)) (pow_nonneg (hr_nonneg ω t) _)
    have h1 := mul_le_mul_of_nonneg_left hr'_sq hcoeff_nonneg
    have hpow_split : (r ω t) ^ (s - 2) * r ω t = (r ω t) ^ (s - 1) := by
      rw [← pow_succ, show s - 2 + 1 = s - 1 by omega]
    have hnat : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (r ω t) ^ (s - 2) * (4 * r ω t * ‖g ω‖ ^ 2) =
        4 * (s : ℝ) * ((s : ℝ) - 1) * ((r ω t) ^ (s - 1) * ‖g ω‖ ^ 2) := by
      rw [hnat]
      calc (s : ℝ) * ((s : ℝ) - 1) * (r ω t) ^ (s - 2) * (4 * r ω t * ‖g ω‖ ^ 2)
          = 4 * (s : ℝ) * ((s : ℝ) - 1) * (((r ω t) ^ (s - 2) * r ω t) * ‖g ω‖ ^ 2) := by ring
        _ = 4 * (s : ℝ) * ((s : ℝ) - 1) * ((r ω t) ^ (s - 1) * ‖g ω‖ ^ 2) := by rw [hpow_split]
    rw [h2] at h1; rw [hnat] at h1 ⊢
    calc (s : ℝ) * ((s : ℝ) - 1) * (r ω t) ^ (s - 2) * (r' ω t) ^ 2 +
          (s : ℝ) * (r ω t) ^ (s - 1) * (2 * ‖g ω‖ ^ 2)
        ≤ 4 * (s : ℝ) * ((s : ℝ) - 1) * ((r ω t) ^ (s - 1) * ‖g ω‖ ^ 2) +
            (s : ℝ) * (r ω t) ^ (s - 1) * (2 * ‖g ω‖ ^ 2) := by linarith [h1]
      _ = 2 * (s : ℝ) * (2 * s - 1 : ℝ) * ((r ω t) ^ (s - 1) * ‖g ω‖ ^ 2) := by ring
  have hsum_le :
      ∑ ω : Ω, ((s : ℝ) * ((s - 1 : ℕ) : ℝ) * (r ω t) ^ (s - 2) * (r' ω t) ^ 2 +
          (s : ℝ) * (r ω t) ^ (s - 1) * (2 * ‖g ω‖ ^ 2)) ≤
        2 * (s : ℝ) * (2 * s - 1 : ℝ) * ∑ ω : Ω, (r ω t) ^ (s - 1) * ‖g ω‖ ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun ω _ ↦ hterm ω
  have hpq : Real.HolderConjugate ((s : ℝ) / ((s : ℝ) - 1)) (s : ℝ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (by linarith)).2 (by linarith), ?_⟩
    have hs1 : (s : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hs1, hs_pos.ne']; ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (univ : Finset Ω))
    (f := fun ω ↦ (r ω t) ^ (s - 1)) (g := fun ω ↦ ‖g ω‖ ^ 2) hpq
    (fun ω _ ↦ pow_nonneg (hr_nonneg ω t) _) (fun ω _ ↦ sq_nonneg _)
  have hleft : ∑ ω : Ω, ((r ω t) ^ (s - 1)) ^ ((s : ℝ) / ((s : ℝ) - 1)) = ∑ ω : Ω, (r ω t) ^ s :=
    sum_congr rfl fun ω _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hr_nonneg ω t), Nat.cast_sub (by omega),
        Nat.cast_one, mul_div_cancel₀ _ (by linarith : (s : ℝ) - 1 ≠ 0), Real.rpow_natCast]
  have hright : ∑ ω : Ω, (‖g ω‖ ^ 2) ^ (s : ℝ) = ∑ ω : Ω, ‖g ω‖ ^ (2 * s) :=
    sum_congr rfl fun ω _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
        ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [hleft, hright, show 1 / ((s : ℝ) / ((s : ℝ) - 1)) = 1 - 1 / (s : ℝ) by
    field_simp [hs_pos.ne']] at hholder
  have hconst_nonneg : 0 ≤ 2 * (s : ℝ) * (2 * s - 1 : ℝ) := by
    have : (1 : ℝ) ≤ 2 * s - 1 := by linarith
    positivity
  calc _ ≤ 2 * (s : ℝ) * (2 * s - 1 : ℝ) * ∑ ω : Ω, (r ω t) ^ (s - 1) * ‖g ω‖ ^ 2 := hsum_le
    _ ≤ 2 * (s : ℝ) * (2 * s - 1 : ℝ) *
          ((∑ ω : Ω, (r ω t) ^ s) ^ (1 - 1 / (s : ℝ)) *
            (∑ ω : Ω, ‖g ω‖ ^ (2 * s)) ^ (1 / (s : ℝ))) :=
        mul_le_mul_of_nonneg_left hholder hconst_nonneg
    _ = _ := by ring

private lemma rpow_sum_norm_add_pow_le_aux {Ω Ω' : Type*}
    [Fintype Ω] [DecidableEq Ω']
    (π : Ω → Ω') {f g : Ω → ℂ} {s : ℕ} (hs : 2 ≤ s)
    (hf : ∀ ω₁ ω₂, π ω₁ = π ω₂ → f ω₁ = f ω₂)
    (hg : ∀ y : Ω', ∑ ω ∈ univ.filter fun ω ↦ π ω = y, g ω = 0)
    (hfne : ∃ ω₀ : Ω, f ω₀ ≠ 0) :
    (∑ ω : Ω, ‖f ω + g ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) ≤
      (∑ ω : Ω, ‖f ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) +
        (2 * s - 1 : ℝ) * (∑ ω : Ω, ‖g ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) := by
  let r : Ω → ℝ → ℝ := fun ω t ↦
    ‖f ω‖ ^ 2 + 2 * t * (f ω * star (g ω)).re + t ^ 2 * ‖g ω‖ ^ 2
  let r' : Ω → ℝ → ℝ := fun ω t ↦
    2 * (f ω * star (g ω)).re + 2 * t * ‖g ω‖ ^ 2
  have hr_eq : ∀ ω t, r ω t = ‖f ω + (t : ℂ) * g ω‖ ^ 2 := fun ω t ↦
    (norm_add_real_mul_sq (f ω) (g ω) t).symm
  have hr_deriv : ∀ ω t, HasDerivAt (r ω) (r' ω t) t := fun ω t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ‖f ω‖ ^ 2 + 2 * x * (f ω * star (g ω)).re)
        (2 * (f ω * star (g ω)).re) t := by
      simpa using ((hasDerivAt_id t).const_mul 2 |>.mul_const ((f ω * star (g ω)).re)).const_add
        (‖f ω‖ ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * ‖g ω‖ ^ 2) (2 * t * ‖g ω‖ ^ 2) t := by
      simpa using (hasDerivAt_pow 2 t).mul_const (‖g ω‖ ^ 2)
    convert h1.add h2 using 1
  have hr'_deriv : ∀ ω t, HasDerivAt (r' ω) (2 * ‖g ω‖ ^ 2) t := fun ω t ↦ by
    simpa [r', mul_assoc] using ((hasDerivAt_id t).const_mul 2 |>.mul_const (‖g ω‖ ^ 2)).const_add
      (2 * (f ω * star (g ω)).re)
  let F : ℝ → ℝ := fun t ↦ ∑ ω : Ω, (r ω t) ^ s
  let F₁ : ℝ → ℝ := fun t ↦ ∑ ω : Ω, (s : ℝ) * (r ω t) ^ (s - 1) * r' ω t
  let F₂ : ℝ → ℝ := fun t ↦ ∑ ω : Ω,
    ((s : ℝ) * ((s - 1 : ℕ) : ℝ) * (r ω t) ^ (s - 2) * (r' ω t) ^ 2 +
      (s : ℝ) * (r ω t) ^ (s - 1) * (2 * ‖g ω‖ ^ 2))
  have hF_eq : ∀ t, F t = ∑ ω : Ω, ‖f ω + (t : ℂ) * g ω‖ ^ (2 * s) := fun t ↦
    sum_congr rfl fun ω _ ↦ by rw [hr_eq ω t, ← pow_mul, mul_comm 2 s]
  have hF_pos : ∀ t, 0 < F t := fun t ↦ by rw [hF_eq t]; exact sum_pow_pos_of_ne_zero π hf hg hfne t
  have hF_deriv : ∀ t, HasDerivAt F (F₁ t) t := fun t ↦
    HasDerivAt.fun_sum fun ω _ ↦ by
      simpa [Function.comp_def, mul_assoc] using (hasDerivAt_pow s (r ω t)).comp t (hr_deriv ω t)
  have hF₁_deriv : ∀ t, HasDerivAt F₁ (F₂ t) t := fun t ↦
    HasDerivAt.fun_sum fun ω _ ↦ by
      have hpow : HasDerivAt (fun x ↦ (s : ℝ) * (r ω x) ^ (s - 1))
          ((s : ℝ) * (((s - 1 : ℕ) : ℝ) * (r ω t) ^ (s - 2) * r' ω t)) t := by
        have h' := (hasDerivAt_pow (s - 1) (r ω t)).comp t (hr_deriv ω t)
        rw [show s - 1 - 1 = s - 2 by omega] at h'
        exact h'.const_mul (s : ℝ)
      convert hpow.mul (hr'_deriv ω t) using 1; ring
  have hF₁_zero : F₁ 0 = 0 := by
    have hf_inv : ∀ ω₁ ω₂, π ω₁ = π ω₂ →
        (((s : ℝ) * ‖f ω₁‖ ^ (2 * (s - 1)) : ℝ) : ℂ) * f ω₁ =
        (((s : ℝ) * ‖f ω₂‖ ^ (2 * (s - 1)) : ℝ) : ℂ) * f ω₂ := fun ω₁ ω₂ hπ ↦ by
      rw [hf ω₁ ω₂ hπ]
    have hre : (∑ ω : Ω, (((s : ℝ) * ‖f ω‖ ^ (2 * (s - 1)) : ℝ) : ℂ) * f ω * star (g ω)).re =
        0 := by rw [sum_mul_star_eq_zero_of_fiber_mean_zero π hf_inv hg, Complex.zero_re]
    simp only [Complex.re_sum, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    have hF10 : F₁ 0 = 2 * ∑ ω : Ω, (s : ℝ) * ‖f ω‖ ^ (2 * (s - 1)) * (f ω * star (g ω)).re := by
      rw [mul_sum]
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [show r ω 0 = ‖f ω‖ ^ 2 by simp [r], show r' ω 0 = 2 * (f ω * star (g ω)).re by simp [r'],
        ← pow_mul, mul_comm 2 (s - 1)]
      ring
    rw [hF10, show ∑ ω : Ω, (s : ℝ) * ‖f ω‖ ^ (2 * (s - 1)) * (f ω * star (g ω)).re = 0 from by
      simpa [mul_assoc, Complex.mul_re] using hre, mul_zero]
  let G : ℝ := (∑ ω : Ω, ‖g ω‖ ^ (2 * s)) ^ (1 / (s : ℝ))
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by linarith
  let φ : ℝ → ℝ := fun t ↦ (F t) ^ (1 / (s : ℝ))
  let φ' : ℝ → ℝ := fun t ↦ (1 / (s : ℝ)) * (F t) ^ (1 / (s : ℝ) - 1) * F₁ t
  let φ'' : ℝ → ℝ := fun t ↦
    (1 / (s : ℝ)) * ((1 / (s : ℝ) - 1) * (F t) ^ (1 / (s : ℝ) - 2) * (F₁ t) ^ 2 +
      (F t) ^ (1 / (s : ℝ) - 1) * F₂ t)
  have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    convert (hF_deriv t).rpow_const (Or.inl (hF_pos t).ne') using 1
    simp only [φ', mul_assoc, mul_comm (F₁ t)]
  have hφ'_deriv : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hpow := (hF_deriv t).rpow_const (Or.inl (hF_pos t).ne') (p := 1 / (s : ℝ) - 1)
    convert ((hpow.const_mul (1 / (s : ℝ))).mul (hF₁_deriv t)) using 1
    simp only [φ'']; ring_nf
  have hφ''_le : ∀ t, φ'' t ≤ 2 * (2 * s - 1 : ℝ) * G := fun t ↦ by
    have hfirst_nonpos : (1 / (s : ℝ) - 1) * (F t) ^ (1 / (s : ℝ) - 2) * (F₁ t) ^ 2 ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((div_le_one hs_pos).2 (by linarith)))
        (mul_nonneg (Real.rpow_nonneg (hF_pos t).le _) (sq_nonneg (F₁ t)))
    have hdrop : φ'' t ≤ (1 / (s : ℝ)) * (F t) ^ (1 / (s : ℝ) - 1) * F₂ t := by
      simpa [φ'', mul_assoc] using mul_le_mul_of_nonneg_left
        (add_le_of_nonpos_left hfirst_nonpos) (by positivity : 0 ≤ 1 / (s : ℝ))
    have hrpow_cancel : (F t) ^ (1 / (s : ℝ) - 1) * (F t) ^ (1 - 1 / (s : ℝ)) = 1 := by
      rw [← Real.rpow_add (hF_pos t), show (1 / (s : ℝ) - 1) + (1 - 1 / (s : ℝ)) = 0 by ring,
        Real.rpow_zero]
    calc φ'' t ≤ (1 / (s : ℝ)) * (F t) ^ (1 / (s : ℝ) - 1) * F₂ t := hdrop
      _ ≤ (1 / (s : ℝ)) * (F t) ^ (1 / (s : ℝ) - 1) *
            (2 * (s : ℝ) * (2 * s - 1 : ℝ) * (F t) ^ (1 - 1 / (s : ℝ)) * G) :=
          mul_le_mul_of_nonneg_left (second_deriv_rpow_sum_le hs t)
            (mul_nonneg (by positivity) (Real.rpow_nonneg (hF_pos t).le _))
      _ = 2 * (2 * s - 1 : ℝ) * G *
            ((F t) ^ (1 / (s : ℝ) - 1) * (F t) ^ (1 - 1 / (s : ℝ))) *
            ((1 / (s : ℝ)) * s) := by ring
      _ = 2 * (2 * s - 1 : ℝ) * G := by
          rw [hrpow_cancel, one_div_mul_cancel hs_pos.ne', mul_one, mul_one]
  let C : ℝ := (2 * s - 1 : ℝ) * G
  let ψ : ℝ → ℝ := fun t ↦ C * t ^ 2 - φ t
  let ψ' : ℝ → ℝ := fun t ↦ 2 * C * t - φ' t
  have hψ_deriv : ∀ t, HasDerivAt ψ (ψ' t) t := fun t ↦
    (by convert (hasDerivAt_pow 2 t).const_mul C using 1; ring :
      HasDerivAt (fun x : ℝ ↦ C * x ^ 2) (2 * C * t) t).sub (hφ_deriv t)
  have hψ'_deriv : ∀ t, HasDerivAt ψ' (2 * C - φ'' t) t := fun t ↦
    (by simpa using (hasDerivAt_id t).const_mul (2 * C) :
      HasDerivAt (fun x : ℝ ↦ 2 * C * x) (2 * C) t).sub (hφ'_deriv t)
  have hψ'_mono : Monotone ψ' := fun a b hab ↦
    monotoneOn_of_hasDerivWithinAt_nonneg convex_univ
      (continuous_iff_continuousAt.2 fun t ↦ (hψ'_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hψ'_deriv t).hasDerivWithinAt)
      (fun t _ ↦ sub_nonneg.2 (by simpa [C, mul_assoc] using hφ''_le t))
      (Set.mem_univ a) (Set.mem_univ b) hab
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun t ↦ (hψ_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt) fun t ht ↦ by
        rw [← (show ψ' 0 = 0 by simp [ψ', φ', hF₁_zero])]
        exact hψ'_mono (interior_subset ht)
  have h01 := hψ_mono (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (by norm_num) zero_le_one
  have hφ0 : φ 0 = (∑ ω : Ω, ‖f ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) := by simp [φ, hF_eq]
  have hφ1 : φ 1 = (∑ ω : Ω, ‖f ω + g ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) := by simp [φ, hF_eq]
  dsimp [ψ] at h01
  linarith [hφ0, hφ1]

/-- **Finite martingale $L^{2s}$ 2-smoothness inequality**: for finite `Ω`, `π : Ω → Ω'`,
`f g : Ω → ℂ` with `f` constant on `π`-fibers and `g` having mean `0` on every `π`-fiber, and
any integer `1 ≤ s`,
`(∑ ω, ‖f ω + g ω‖ ^ (2 * s)) ^ (1 / s) ≤`
`(∑ ω, ‖f ω‖ ^ (2 * s)) ^ (1 / s) + (2 * s - 1) * (∑ ω, ‖g ω‖ ^ (2 * s)) ^ (1 / s)`. -/
theorem rpow_sum_norm_add_pow_le_of_fiber_mean_zero {Ω Ω' : Type*}
    [Fintype Ω] [DecidableEq Ω']
    (π : Ω → Ω') {f g : Ω → ℂ} {s : ℕ} (hs : 1 ≤ s)
    (hf : ∀ ω₁ ω₂, π ω₁ = π ω₂ → f ω₁ = f ω₂)
    (hg : ∀ y : Ω', ∑ ω ∈ univ.filter fun ω ↦ π ω = y, g ω = 0) :
    (∑ ω : Ω, ‖f ω + g ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) ≤
      (∑ ω : Ω, ‖f ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) +
        (2 * s - 1 : ℝ) * (∑ ω : Ω, ‖g ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) := by
  by_cases hs1 : s = 1
  · subst hs1
    simp only [Nat.cast_one, div_one, Real.rpow_one, mul_one]
    linarith [sum_norm_add_sq_eq_of_fiber_mean_zero π hf hg]
  · have hs2 : 2 ≤ s := by omega
    by_cases hfne : ∃ ω₀ : Ω, f ω₀ ≠ 0
    · exact rpow_sum_norm_add_pow_le_aux π hs2 hf hg hfne
    · push Not at hfne
      have hf0 : ∀ ω, ‖f ω‖ ^ (2 * s) = 0 := fun ω ↦ by
        rw [hfne ω, norm_zero, zero_pow (by positivity)]
      have hfg : ∀ ω, f ω + g ω = g ω := fun ω ↦ by rw [hfne ω, zero_add]
      simp_rw [hfg, hf0, sum_const_zero]
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 hs
      rw [Real.zero_rpow (one_div_ne_zero hs_pos.ne'), zero_add]
      have hconst : (1 : ℝ) ≤ 2 * s - 1 := by
        have : (1 : ℝ) ≤ s := by exact_mod_cast hs
        linarith
      exact le_mul_of_one_le_left
        (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) _) hconst

/-- **Inductive martingale-difference $L^{2s}$ decoupling**: for a finite sequence
`g : ℕ → Ω → ℂ` adapted to projections `π : ∀ j, Ω → Ω' j` such that each `g j'` (`j < j' ≤ J`)
is `π j`-invariant and each `g j` (`j < J`) has `π j`-fiber mean `0`,
`(∑ ω, ‖∑ j ∈ range (J + 1), g j ω‖ ^ (2 * s)) ^ (1 / s) ≤`
`(∑ ω, ‖g J ω‖ ^ (2 * s)) ^ (1 / s) +`
`(2 * s - 1) * ∑ j ∈ range J, (∑ ω, ‖g j ω‖ ^ (2 * s)) ^ (1 / s)`. -/
theorem rpow_sum_norm_sum_le_of_martingale {Ω : Type*} {Ω' : ℕ → Type*}
    [Fintype Ω] [∀ j, DecidableEq (Ω' j)]
    (π : ∀ j, Ω → Ω' j) (g : ℕ → Ω → ℂ) {J s : ℕ} (hs : 1 ≤ s)
    (hinv : ∀ j < J, ∀ j' ∈ Ioc j J, ∀ ω₁ ω₂, π j ω₁ = π j ω₂ → g j' ω₁ = g j' ω₂)
    (hmean : ∀ j < J, ∀ y : Ω' j, ∑ ω ∈ univ.filter fun ω ↦ π j ω = y, g j ω = 0) :
    (∑ ω : Ω, ‖∑ j ∈ range (J + 1), g j ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) ≤
      (∑ ω : Ω, ‖g J ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) +
        (2 * s - 1 : ℝ) * ∑ j ∈ range J,
          (∑ ω : Ω, ‖g j ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) := by
  have hind : ∀ k ≤ J,
      (∑ ω : Ω, ‖∑ j ∈ Icc (J - k) J, g j ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) ≤
        (∑ ω : Ω, ‖g J ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) +
          (2 * s - 1 : ℝ) * ∑ j ∈ Ico (J - k) J,
            (∑ ω : Ω, ‖g j ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      set j : ℕ := J - (k + 1)
      have hj_lt : j < J := by omega
      have hIcc : Icc j J = insert j (Icc (j + 1) J) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hIco : Ico j J = insert j (Ico (j + 1) J) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      let f : Ω → ℂ := fun ω ↦ ∑ j' ∈ Icc (j + 1) J, g j' ω
      have hf_inv : ∀ ω₁ ω₂, π j ω₁ = π j ω₂ → f ω₁ = f ω₂ := fun ω₁ ω₂ hπ ↦
        sum_congr rfl fun j' hj' ↦
          hinv j hj_lt j' (mem_Ioc.2 ⟨by have := (mem_Icc.1 hj').1; omega, (mem_Icc.1 hj').2⟩)
            ω₁ ω₂ hπ
      have hsum_eq : ∀ ω : Ω, ∑ j' ∈ Icc j J, g j' ω = f ω + g j ω := fun ω ↦ by
        rw [hIcc, sum_insert (by simp), add_comm]
      simp_rw [hsum_eq]
      have hstep := rpow_sum_norm_add_pow_le_of_fiber_mean_zero (π j) hs hf_inv (hmean j hj_lt)
      have hih := ih (Nat.le_of_succ_le hk)
      rw [show J - k = j + 1 by omega] at hih
      rw [hIco, sum_insert (by simp), mul_add]
      linarith
  have hJ := hind J le_rfl
  rwa [show Icc (J - J) J = range (J + 1) by ext; simp,
    show Ico (J - J) J = range J by ext; simp] at hJ

/-- Uniform-coefficient form of `Finset.rpow_sum_norm_sum_le_of_martingale`:
`(∑ ω, ‖∑ j ∈ range (J + 1), g j ω‖ ^ (2 * s)) ^ (1 / s) ≤`
`(2 * s - 1) * ∑ j ∈ range (J + 1), (∑ ω, ‖g j ω‖ ^ (2 * s)) ^ (1 / s)`. -/
theorem rpow_sum_norm_sum_le_mul_sum_of_martingale {Ω : Type*} {Ω' : ℕ → Type*}
    [Fintype Ω] [∀ j, DecidableEq (Ω' j)]
    (π : ∀ j, Ω → Ω' j) (g : ℕ → Ω → ℂ) {J s : ℕ} (hs : 1 ≤ s)
    (hinv : ∀ j < J, ∀ j' ∈ Ioc j J, ∀ ω₁ ω₂, π j ω₁ = π j ω₂ → g j' ω₁ = g j' ω₂)
    (hmean : ∀ j < J, ∀ y : Ω' j, ∑ ω ∈ univ.filter fun ω ↦ π j ω = y, g j ω = 0) :
    (∑ ω : Ω, ‖∑ j ∈ range (J + 1), g j ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) ≤
      (2 * s - 1 : ℝ) * ∑ j ∈ range (J + 1),
        (∑ ω : Ω, ‖g j ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) := by
  have hbase := rpow_sum_norm_sum_le_of_martingale π g hs hinv hmean
  have hconst : (1 : ℝ) ≤ 2 * s - 1 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hJ_nonneg : 0 ≤ (∑ ω : Ω, ‖g J ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) :=
    Real.rpow_nonneg (sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) _
  have hJ_le := le_mul_of_one_le_left hJ_nonneg hconst
  rw [sum_range_succ, mul_add]
  linarith

end MartingaleTwoSmoothness

end Finset

/-! ### Exponential Sum Moments and $p$-Adic Fiber Structure on `ZMod N` -/

namespace ZMod

open Finset

section ExpSum

private lemma addChar_map_sum {G M ι : Type*} [AddCommMonoid G] [CommMonoid M]
    (ψ : AddChar G M) (s : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [AddChar.map_add_eq_mul]

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The unnormalized exponential sum `∑ a ∈ A, stdAddChar (ξ * a)` of a finite integer set
`A : Finset ℤ` at frequency `ξ : ZMod N`. -/
noncomputable def expSum (N : ℕ) [NeZero N] (A : Finset ℤ) (ξ : ZMod N) : ℂ :=
  ∑ a ∈ A, (stdAddChar (N := N) (ξ * a) : ℂ)

/-- Definitional unfolding of `ZMod.expSum`. -/
lemma expSum_def (N : ℕ) [NeZero N] (A : Finset ℤ) (ξ : ZMod N) :
    expSum N A ξ = ∑ a ∈ A, (stdAddChar (N := N) (ξ * a) : ℂ) := rfl

/-- The exponential sum of the empty set is `0`. -/
@[simp]
lemma expSum_empty (N : ℕ) [NeZero N] (ξ : ZMod N) : expSum N ∅ ξ = 0 := by simp [expSum]

/-- The exponential sum of a singleton `{a}` equals `stdAddChar (ξ * a)`. -/
@[simp]
lemma expSum_singleton (N : ℕ) [NeZero N] (a : ℤ) (ξ : ZMod N) :
    expSum N {a} ξ = (stdAddChar (N := N) (ξ * a) : ℂ) := by simp [expSum]

private lemma sum_stdAddChar_mul (N : ℕ) [NeZero N] (d : ZMod N) :
    ∑ ξ : ZMod N, (stdAddChar (N := N) (ξ * d) : ℂ) = if d = 0 then (N : ℂ) else 0 := by
  simpa [ZMod.card] using AddChar.sum_mulShift d (isPrimitive_stdAddChar N)

/-- Modular `2s`-th moment identity: on `ZMod N` (`[NeZero N]`),
`∑ ξ : ZMod N, ‖expSum N A ξ‖ ^ (2 * s)` equals `N` times the number of pairs `(x, y) ∈ Aˢ × Aˢ`
whose sums are congruent modulo `N`. -/
theorem sum_norm_expSum_pow_eq_card_mod (N : ℕ) [NeZero N] (s : ℕ) (A : Finset ℤ) :
    ∑ ξ : ZMod N, ‖expSum N A ξ‖ ^ (2 * s) =
      (N : ℝ) *
        (#{p ∈ (Fintype.piFinset fun _ : Fin s ↦ A) ×ˢ (Fintype.piFinset fun _ : Fin s ↦ A) |
          ((∑ i : Fin s, p.1 i : ℤ) : ZMod N) = ((∑ i : Fin s, p.2 i : ℤ) : ZMod N)} : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  let P := Fintype.piFinset fun _ : Fin s ↦ A
  have hpow : ∀ ξ : ZMod N,
      (‖expSum N A ξ‖ : ℂ) ^ (2 * s) =
        (expSum N A ξ) ^ s * (star (expSum N A ξ)) ^ s := fun ξ ↦ by
    have hsq : (‖expSum N A ξ‖ : ℂ) ^ 2 = expSum N A ξ * star (expSum N A ξ) := by
      rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [pow_mul, hsq, mul_pow]
  have hexp_pow : ∀ ξ : ZMod N,
      (expSum N A ξ) ^ s =
        ∑ x ∈ P, (stdAddChar (N := N) (ξ * ((∑ i : Fin s, x i : ℤ) : ZMod N)) : ℂ) := fun ξ ↦ by
    rw [expSum_def, sum_pow']
    exact sum_congr rfl fun x _ ↦ by rw [← addChar_map_sum, ← mul_sum, Int.cast_sum]
  have hstar_pow : ∀ ξ : ZMod N,
      (star (expSum N A ξ)) ^ s =
        ∑ y ∈ P, (stdAddChar (N := N) (-(ξ * ((∑ i : Fin s, y i : ℤ) : ZMod N))) : ℂ) :=
    fun ξ ↦ by
      have hstar : star (expSum N A ξ) = ∑ a ∈ A, (stdAddChar (N := N) (-(ξ * a)) : ℂ) := by
        rw [expSum_def, star_sum]
        exact sum_congr rfl fun a _ ↦ ((stdAddChar (N := N)).map_neg_eq_conj (ξ * a)).symm
      rw [hstar, sum_pow']
      exact sum_congr rfl fun y _ ↦ by
        rw [← addChar_map_sum, sum_neg_distrib, ← mul_sum, Int.cast_sum]
  have hprod : ∀ ξ : ZMod N,
      (‖expSum N A ξ‖ : ℂ) ^ (2 * s) =
        ∑ p ∈ P ×ˢ P,
          (stdAddChar (N := N)
            (ξ * (((∑ i : Fin s, p.1 i : ℤ) : ZMod N) -
              ((∑ i : Fin s, p.2 i : ℤ) : ZMod N))) : ℂ) := fun ξ ↦ by
    rw [hpow ξ, hexp_pow ξ, hstar_pow ξ, sum_mul]
    simp_rw [mul_sum]
    rw [← sum_product']
    exact sum_congr rfl fun p _ ↦ by
      rw [← (stdAddChar (N := N)).map_add_eq_mul]; congr 1; ring
  simp_rw [hprod]
  rw [sum_comm]
  have hterm : ∀ p ∈ P ×ˢ P,
      ∑ ξ : ZMod N,
        (stdAddChar (N := N)
          (ξ * (((∑ i : Fin s, p.1 i : ℤ) : ZMod N) -
            ((∑ i : Fin s, p.2 i : ℤ) : ZMod N))) : ℂ) =
        if ((∑ i : Fin s, p.1 i : ℤ) : ZMod N) = ((∑ i : Fin s, p.2 i : ℤ) : ZMod N)
        then (N : ℂ) else 0 := fun p _ ↦ by simp_rw [sum_stdAddChar_mul N, sub_eq_zero]
  rw [sum_congr rfl hterm, sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero, mul_comm]
  simp only [P, Int.cast_sum]

/-- **Moment–energy identity on `ZMod N`**: if `[NeZero N]` and `∀ a ∈ A, 2 * s * a.natAbs < N`,
then `∑ ξ : ZMod N, ‖expSum N A ξ‖ ^ (2 * s) = N * addHigherEnergy s 2 A`. -/
theorem sum_norm_expSum_pow_eq_addHigherEnergy (N : ℕ) [NeZero N] (s : ℕ) (A : Finset ℤ)
    (hN : ∀ a ∈ A, 2 * s * a.natAbs < N) :
    ∑ ξ : ZMod N, ‖expSum N A ξ‖ ^ (2 * s) = (N : ℝ) * (Finset.addHigherEnergy s 2 A : ℝ) := by
  rw [sum_norm_expSum_pow_eq_card_mod, Finset.addHigherEnergy_two_eq_card_filter]
  congr 2
  refine congr_arg Finset.card (filter_congr ?_)
  rintro ⟨x, y⟩ hxy
  rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hxy
  refine ⟨fun hmod ↦ ?_, fun heq ↦ by rw [heq]⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · have hne : Nonempty (Fin s) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hs0)
    have htri : (∑ i : Fin s, x i - ∑ i : Fin s, y i).natAbs ≤
        ∑ i : Fin s, (x i).natAbs + ∑ i : Fin s, (y i).natAbs :=
      (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (natAbs_sum_le _ _) (natAbs_sum_le _ _))
    have h1 : 2 * s * ∑ i : Fin s, (x i).natAbs < ∑ _i : Fin s, N := by
      rw [mul_sum]; exact sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ hN (x i) (hxy.1 i)
    have h2 : 2 * s * ∑ i : Fin s, (y i).natAbs < ∑ _i : Fin s, N := by
      rw [mul_sum]; exact sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ hN (y i) (hxy.2 i)
    rw [sum_const, card_fin, smul_eq_mul] at h1 h2
    have hdiff_lt : (∑ i : Fin s, x i - ∑ i : Fin s, y i).natAbs < N :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_left (2 * s) htri)
        (by rw [mul_add]; linarith))
    have hdvd_int : (N : ℤ) ∣ ∑ i : Fin s, x i - ∑ i : Fin s, y i := by
      rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact sub_eq_zero.1 (Int.natAbs_eq_zero.1
      (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 hdvd_int) hdiff_lt))

section PadicFibersOnZMod

private lemma castHom_expSum_invariant {p M J j j' : ℕ} [NeZero (p ^ (J + 1) * M)]
    (hj : j < j') (B : Finset ℤ)
    (hdvd : p ^ (J - j) * M ∣ p ^ (J + 1) * M)
    (ξ₁ ξ₂ : ZMod (p ^ (J + 1) * M))
    (hπ : castHom hdvd (ZMod (p ^ (J - j) * M)) ξ₁ =
      castHom hdvd (ZMod (p ^ (J - j) * M)) ξ₂) :
    expSum (p ^ (J + 1) * M) (B.image fun b ↦ (p : ℤ) ^ j' * b) ξ₁ =
      expSum (p ^ (J + 1) * M) (B.image fun b ↦ (p : ℤ) ^ j' * b) ξ₂ := by
  rw [expSum_def, expSum_def]
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨b, _, rfl⟩ := mem_image.1 ha
  have hsub : castHom hdvd (ZMod (p ^ (J - j) * M)) (ξ₁ - ξ₂) = 0 := by rw [map_sub, hπ, sub_self]
  have hdvd_val : ((p ^ (J - j) * M : ℕ) : ℤ) ∣ ((ξ₁ - ξ₂).val : ℤ) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hsub
    exact Int.natCast_dvd_natCast.2 ((ZMod.natCast_eq_zero_iff _ _).1 hsub)
  have hpow_dvd : ((p ^ (J + 1) * M : ℕ) : ℤ) ∣ ((p ^ (J - j) * M : ℕ) : ℤ) * (p : ℤ) ^ j' := by
    push_cast
    rw [show ((p : ℤ) ^ (J - j) * M) * (p : ℤ) ^ j' = (p : ℤ) ^ ((J - j) + j') * M by
      rw [pow_add]; ring]
    exact mul_dvd_mul_right (pow_dvd_pow (p : ℤ) (by omega)) (M : ℤ)
  have hdvdN : ((p ^ (J + 1) * M : ℕ) : ℤ) ∣ ((ξ₁ - ξ₂).val : ℤ) * ((p : ℤ) ^ j' * b) := by
    refine dvd_trans hpow_dvd ?_
    rw [show ((ξ₁ - ξ₂).val : ℤ) * ((p : ℤ) ^ j' * b) =
      (((ξ₁ - ξ₂).val : ℤ) * b) * (p : ℤ) ^ j' by ring]
    exact mul_dvd_mul_right (dvd_mul_of_dvd_left hdvd_val b) _
  have hmul_zero : (ξ₁ - ξ₂) * (((p : ℤ) ^ j' * b : ℤ) : ZMod (p ^ (J + 1) * M)) = 0 := by
    rw [← (by rw [Int.cast_natCast, ZMod.natCast_zmod_val] :
      (((ξ₁ - ξ₂).val : ℤ) : ZMod (p ^ (J + 1) * M)) = ξ₁ - ξ₂),
      ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvdN
  rw [sub_mul, sub_eq_zero] at hmul_zero
  exact congrArg (fun x ↦ (stdAddChar (N := p ^ (J + 1) * M) x : ℂ)) hmul_zero

private lemma sum_fiber_expSum_eq_zero {p M J j : ℕ} [NeZero (p ^ (J + 1) * M)]
    (hp : 1 < p) (hM : 0 < M) (hj : j ≤ J)
    (B : Finset ℤ) (hB : ∀ b ∈ B, ¬ ((p : ℤ) ∣ b))
    (hdvd : p ^ (J - j) * M ∣ p ^ (J + 1) * M)
    (y : ZMod (p ^ (J - j) * M)) :
    ∑ ξ ∈ univ.filter (fun ξ ↦ castHom hdvd (ZMod (p ^ (J - j) * M)) ξ = y),
      expSum (p ^ (J + 1) * M) (B.image fun b ↦ (p : ℤ) ^ j * b) ξ = 0 := by
  let N := p ^ (J + 1) * M
  let K := p ^ (J - j) * M
  have hp0 : 0 < p := by omega
  have hK0 : 0 < K := mul_pos (pow_pos hp0 _) hM
  have hNK : p ^ (j + 1) * K = N := by
    dsimp [N, K]; rw [← mul_assoc, ← pow_add, show j + 1 + (J - j) = J + 1 by omega]
  have hNeK : NeZero K := ⟨hK0.ne'⟩
  have hNep : NeZero (p ^ (j + 1)) := ⟨(pow_pos hp0 _).ne'⟩
  have hinj_mul : Function.Injective (fun b : ℤ ↦ (p : ℤ) ^ j * b) :=
    mul_right_injective₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hp0.ne'))
  simp_rw [expSum_def, sum_image (fun b₁ _ b₂ _ h ↦ hinj_mul h)]
  rw [sum_comm]
  refine sum_eq_zero fun b hb ↦ ?_
  let ξ₀ : ZMod N := (y.val : ZMod N)
  have hπξ₀ : castHom hdvd (ZMod K) ξ₀ = y := by
    dsimp [ξ₀]; rw [ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]
  let toZ : ZMod (p ^ (j + 1)) → ZMod N := fun k ↦ ξ₀ + ((k.val * K : ℕ) : ZMod N)
  let ofZ : ZMod N → ZMod (p ^ (j + 1)) := fun ξ ↦ (((ξ - ξ₀).val / K : ℕ) : ZMod (p ^ (j + 1)))
  have hbij : ∑ ξ ∈ univ.filter (fun ξ ↦ castHom hdvd (ZMod K) ξ = y),
      (stdAddChar (N := N) (ξ * ((p : ℤ) ^ j * b)) : ℂ) =
      ∑ k : ZMod (p ^ (j + 1)),
        (stdAddChar (N := N) (toZ k * ((p : ℤ) ^ j * b)) : ℂ) := by
    refine (sum_bij (fun k _ ↦ toZ k) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro k _
      rw [mem_filter]
      exact ⟨mem_univ _, by
        rw [map_add, hπξ₀, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]⟩
    · intro k₁ _ k₂ _ h
      have hval := congr_arg ZMod.val (add_left_cancel h :
        ((k₁.val * K : ℕ) : ZMod N) = ((k₂.val * K : ℕ) : ZMod N))
      rw [ZMod.val_natCast_of_lt (by rw [← hNK]; exact Nat.mul_lt_mul_of_pos_right k₁.val_lt hK0),
        ZMod.val_natCast_of_lt (by rw [← hNK]; exact Nat.mul_lt_mul_of_pos_right k₂.val_lt hK0)]
        at hval
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right hK0 hval)
    · intro ξ hξ
      have hsub : castHom hdvd (ZMod K) (ξ - ξ₀) = 0 := by
        rw [map_sub, (mem_filter.1 hξ).2, hπξ₀, sub_self]
      have hdvd_val : K ∣ (ξ - ξ₀).val := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hsub
        exact (ZMod.natCast_eq_zero_iff _ _).1 hsub
      have hlt : (ξ - ξ₀).val / K < p ^ (j + 1) := by
        rw [Nat.div_lt_iff_lt_mul hK0, hNK]; exact ZMod.val_lt (ξ - ξ₀)
      refine ⟨ofZ ξ, mem_univ _, ?_⟩
      dsimp [toZ, ofZ]
      rw [ZMod.val_natCast_of_lt hlt, Nat.div_mul_cancel hdvd_val, ZMod.natCast_zmod_val,
        add_sub_cancel]
  simp_rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hbij ⊢
  rw [hbij]
  let χ : AddChar (ZMod (p ^ (j + 1))) ℂ :=
    { toFun := fun k ↦ stdAddChar (N := N) (((k.val * K : ℕ) : ZMod N) * ((p : ℤ) ^ j * b))
      map_zero_eq_one' := by
        simp only [ZMod.val_zero, zero_mul, Nat.cast_zero, AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun k₁ k₂ ↦ by
        rw [← (stdAddChar (N := N)).map_add_eq_mul]
        congr 1
        have hmod : ((k₁ + k₂).val * K : ℕ) ≡ (k₁.val + k₂.val) * K [MOD N] := by
          rw [← hNK, Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
            ZMod.val_add, Nat.mod_mod]
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hmod]
        push_cast; ring }
  have hχ_ne : χ ≠ 0 := by
    intro h0
    have hval1 : (1 : ZMod (p ^ (j + 1))).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (one_lt_pow₀ hp (Nat.succ_ne_zero j))
    have hχ1 : stdAddChar (N := N)
        ((((1 : ZMod (p ^ (j + 1))).val * K : ℕ) : ZMod N) * ((p : ℤ) ^ j * b)) = 1 := by
      change χ 1 = 1
      rw [h0]; rfl
    rw [hval1, one_mul, ← (stdAddChar (N := N)).map_zero_eq_one] at hχ1
    have hdvd_b : (N : ℤ) ∣ (K : ℤ) * ((p : ℤ) ^ j * b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using injective_stdAddChar hχ1
    have hN_eq : (N : ℤ) = ((K : ℤ) * (p : ℤ) ^ j) * (p : ℤ) := by
      exact_mod_cast (show N = K * p ^ j * p by rw [← hNK, pow_succ]; ring)
    have hrhs_eq : (K : ℤ) * ((p : ℤ) ^ j * b) = ((K : ℤ) * (p : ℤ) ^ j) * b := by ring
    rw [hN_eq, hrhs_eq, mul_dvd_mul_iff_left (by positivity)] at hdvd_b
    exact hB b hb hdvd_b
  have hsum_χ : ∑ k : ZMod (p ^ (j + 1)), (χ k : ℂ) = 0 :=
    AddChar.sum_eq_zero_iff_ne_zero.2 hχ_ne
  have hfac : ∀ k : ZMod (p ^ (j + 1)),
      (stdAddChar (N := N) (toZ k * ((p : ZMod N) ^ j * (b : ZMod N))) : ℂ) =
        (stdAddChar (N := N) (ξ₀ * ((p : ZMod N) ^ j * (b : ZMod N))) : ℂ) * (χ k : ℂ) := fun k ↦ by
    dsimp [toZ]
    rw [add_mul, (stdAddChar (N := N)).map_add_eq_mul]
    change _ = _ * stdAddChar (N := N) (((k.val * K : ℕ) : ZMod N) * ((p : ℤ) ^ j * b))
    congr 1; congr 1
    push_cast; ring
  rw [sum_congr rfl fun k _ ↦ hfac k, ← mul_sum, hsum_χ, mul_zero]

end PadicFibersOnZMod

end ExpSum

end ZMod

/-! ### $p$-Adic Valuation Fibers and Energy Decoupling -/

namespace Finset

section PadicDecoupling

/-- The `j`-th `p`-adic valuation fiber of `A : Finset ℤ`: the finite set of integers `b` with
`¬ ((p : ℤ) ∣ b)` such that `(p : ℤ) ^ j * b ∈ A`. -/
def padicFiber (p : ℕ) (A : Finset ℤ) (j : ℕ) : Finset ℤ :=
  (A.filter fun a ↦ (p : ℤ) ^ j ∣ a ∧ ¬ (p : ℤ) ^ (j + 1) ∣ a).image fun a ↦ a / (p : ℤ) ^ j

/-- Definitional unfolding of `Finset.padicFiber`. -/
lemma padicFiber_def (p : ℕ) (A : Finset ℤ) (j : ℕ) :
    padicFiber p A j =
      (A.filter fun a ↦ (p : ℤ) ^ j ∣ a ∧ ¬ (p : ℤ) ^ (j + 1) ∣ a).image
        fun a ↦ a / (p : ℤ) ^ j :=
  rfl

/-- Membership characterization of `Finset.padicFiber` when `p ≠ 0`. -/
@[simp, grind =]
lemma mem_padicFiber_iff {p : ℕ} (hp : p ≠ 0) {A : Finset ℤ} {j : ℕ} {b : ℤ} :
    b ∈ padicFiber p A j ↔ (p : ℤ) ^ j * b ∈ A ∧ ¬ ((p : ℤ) ∣ b) := by
  have hpj : (p : ℤ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.2 hp)
  rw [padicFiber_def, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_filter] at ha
    refine ⟨by rw [Int.mul_ediv_cancel' ha.2.1]; exact ha.1, fun hdvd ↦ ha.2.2 ?_⟩
    rw [← Int.mul_ediv_cancel' ha.2.1, pow_succ]
    exact mul_dvd_mul_left ((p : ℤ) ^ j) hdvd
  · rintro ⟨hmem, hndvd⟩
    refine ⟨(p : ℤ) ^ j * b, mem_filter.2 ⟨hmem, dvd_mul_right _ _, ?_⟩,
      Int.mul_ediv_cancel_left b hpj⟩
    intro hdvd
    apply hndvd
    rw [pow_succ] at hdvd
    exact (mul_dvd_mul_iff_left hpj).1 hdvd

/-- The `j`-th `p`-adic fiber of the empty set is empty. -/
@[simp]
lemma padicFiber_empty (p j : ℕ) : padicFiber p ∅ j = ∅ := by
  simp [padicFiber_def]

/-- `Finset.padicFiber` is monotone in `A`. -/
lemma padicFiber_mono {p j : ℕ} {A B : Finset ℤ} (hAB : A ⊆ B) :
    padicFiber p A j ⊆ padicFiber p B j :=
  image_subset_image (filter_subset_filter _ hAB)

private lemma pairwiseDisjoint_image_pow_mul {p : ℕ} (hp : 1 < p) (A_j : ℕ → Finset ℤ)
    (hndvd : ∀ j b, b ∈ A_j j → ¬ ((p : ℤ) ∣ b)) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint fun j ↦ (A_j j).image fun b ↦ (p : ℤ) ^ j * b := by
  have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have haux : ∀ {j₁ j₂ : ℕ} {b₁ b₂ : ℤ}, j₁ < j₂ → b₁ ∈ A_j j₁ →
      (p : ℤ) ^ j₁ * b₁ = (p : ℤ) ^ j₂ * b₂ → False := by
    intro j₁ j₂ b₁ b₂ hlt hb₁ heq
    rw [show (p : ℤ) ^ j₂ = (p : ℤ) ^ j₁ * (p : ℤ) ^ (j₂ - j₁) by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le], mul_assoc] at heq
    have hb1_eq := mul_left_cancel₀ (pow_ne_zero j₁ hpz) heq
    apply hndvd j₁ b₁ hb₁
    rw [hb1_eq, ← Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hlt), pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  intro j₁ _ j₂ _ hne
  simp only [Function.onFun, disjoint_left]
  intro a ha₁ ha₂
  obtain ⟨b₁, hb₁, rfl⟩ := mem_image.1 ha₁
  obtain ⟨b₂, hb₂, heq⟩ := mem_image.1 ha₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact haux hlt hb₁ heq.symm
  · exact haux hlt hb₂ heq

private lemma exists_padic_valuation {p : ℕ} (hp : 1 < p) {a : ℤ} (ha : a ≠ 0) :
    ∃ j : ℕ, (p : ℤ) ^ j ∣ a ∧ ¬ (p : ℤ) ^ (j + 1) ∣ a := by
  suffices h : ∀ n : ℕ, ∀ x : ℤ, x ≠ 0 → x.natAbs ≤ n →
      ∃ j : ℕ, (p : ℤ) ^ j ∣ x ∧ ¬ (p : ℤ) ^ (j + 1) ∣ x from
    h a.natAbs a ha le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hxn
    by_cases hdvd : (p : ℤ) ∣ x
    · obtain ⟨y, rfl⟩ := hdvd
      have hy0 : y ≠ 0 := right_ne_zero_of_mul hx
      have hy_lt : y.natAbs < n := by
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hxn
        have hlt : y.natAbs < p * y.natAbs := lt_mul_of_one_lt_left (Int.natAbs_pos.2 hy0) hp
        omega
      obtain ⟨j, hj1, hj2⟩ := ih y.natAbs hy_lt y hy0 le_rfl
      refine ⟨j + 1, by rw [pow_succ']; exact mul_dvd_mul_left (p : ℤ) hj1, ?_⟩
      rw [pow_succ', mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (by omega))]
      exact hj2
    · exact ⟨0, one_dvd x, by simpa using hdvd⟩

/-- If `1 < p`, `(0 : ℤ) ∉ A`, and `∀ a ∈ A, ¬ ((p : ℤ) ^ (J + 1) ∣ a)`, then `A` is the
disjoint union of the dilated `p`-adic fibers `(padicFiber p A j).image ((p : ℤ) ^ j * ·)` over
`0 ≤ j ≤ J`. -/
lemma biUnion_image_padicFiber_eq {p : ℕ} (hp : 1 < p) {A : Finset ℤ}
    (h0 : (0 : ℤ) ∉ A) {J : ℕ} (hJ : ∀ a ∈ A, ¬ ((p : ℤ) ^ (J + 1) ∣ a)) :
    (range (J + 1)).biUnion (fun j ↦ (padicFiber p A j).image fun b ↦ (p : ℤ) ^ j * b) = A := by
  have hp0 : p ≠ 0 := by omega
  ext a
  rw [mem_biUnion]
  constructor
  · rintro ⟨j, _, ha⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    exact ((mem_padicFiber_iff hp0).1 hb).1
  · intro ha
    have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
    obtain ⟨j, hj1, hj2⟩ := exists_padic_valuation hp ha0
    have hj_le : j ≤ J := by
      by_contra hgt
      push Not at hgt
      exact hJ a ha (dvd_trans (pow_dvd_pow (p : ℤ) hgt) hj1)
    refine ⟨j, mem_range.2 (Nat.lt_succ_of_le hj_le), mem_image.2 ?_⟩
    exact ⟨a / (p : ℤ) ^ j, mem_image.2 ⟨a, mem_filter.2 ⟨ha, hj1, hj2⟩, rfl⟩,
      Int.mul_ediv_cancel' hj1⟩

/-- For `1 < p`, every `a ∈ A` satisfies `¬ ((p : ℤ) ^ (A.sup Int.natAbs + 1) ∣ a)` when
`0 ∉ A`. -/
lemma not_pow_succ_sup_dvd {p : ℕ} (hp : 1 < p) {A : Finset ℤ} (h0 : (0 : ℤ) ∉ A)
    {a : ℤ} (ha : a ∈ A) :
    ¬ ((p : ℤ) ^ (A.sup Int.natAbs + 1) ∣ a) := by
  intro hdvd
  have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
  have hdvd_nat : p ^ (A.sup Int.natAbs + 1) ∣ a.natAbs := by
    simpa [Int.natAbs_natCast] using Int.natCast_dvd.1 hdvd
  have hle : p ^ (A.sup Int.natAbs + 1) ≤ a.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 ha0) hdvd_nat
  have hsup : a.natAbs ≤ A.sup Int.natAbs := le_sup ha
  have hlt : A.sup Int.natAbs < p ^ (A.sup Int.natAbs + 1) :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hp)
  omega

/-- **Bourgain–Chang $p$-adic energy decoupling inequality (decomposed form)**:
if `1 < p`, `1 ≤ s`, `A` is covered by the dilated subsets `(A_j j).image ((p : ℤ) ^ j * ·)` for
`0 ≤ j ≤ J`, and every `b ∈ A_j j` satisfies `¬ ((p : ℤ) ∣ b)`, then
`(addHigherEnergy s 2 A : ℝ) ^ (1 / s) ≤`
`(2 * s - 1) * ∑ j ∈ range (J + 1), (addHigherEnergy s 2 (A_j j) : ℝ) ^ (1 / s)`. -/
theorem addHigherEnergy_rpow_le_of_padic_decomp {p s J : ℕ} (hp : 1 < p) (hs : 1 ≤ s)
    {A : Finset ℤ} {A_j : ℕ → Finset ℤ}
    (hcov : A ⊆ (range (J + 1)).biUnion fun j ↦ (A_j j).image fun b ↦ (p : ℤ) ^ j * b)
    (hndvd : ∀ j ≤ J, ∀ b ∈ A_j j, ¬ ((p : ℤ) ∣ b)) :
    (addHigherEnergy s 2 A : ℝ) ^ (1 / (s : ℝ)) ≤
      (2 * s - 1 : ℝ) * ∑ j ∈ range (J + 1),
        (addHigherEnergy s 2 (A_j j) : ℝ) ^ (1 / (s : ℝ)) := by
  let B : ℕ → Finset ℤ := fun j ↦ if j ≤ J then A_j j else ∅
  have hB_ndvd : ∀ j b, b ∈ B j → ¬ ((p : ℤ) ∣ b) := fun j b hb ↦ by
    dsimp [B] at hb
    split_ifs at hb with hj
    · exact hndvd j hj b hb
    · simp at hb
  let A' : Finset ℤ := (range (J + 1)).biUnion fun j ↦ (B j).image fun b ↦ (p : ℤ) ^ j * b
  have hAA' : A ⊆ A' := fun a ha ↦ by
    obtain ⟨j, hj, hb⟩ := mem_biUnion.1 (hcov ha)
    exact mem_biUnion.2 ⟨j, hj, by simpa [B, Nat.lt_succ_iff.1 (mem_range.1 hj)] using hb⟩
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hmono : (addHigherEnergy s 2 A : ℝ) ^ (1 / (s : ℝ)) ≤
      (addHigherEnergy s 2 A' : ℝ) ^ (1 / (s : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast addHigherEnergy_mono hAA') (by positivity)
  refine hmono.trans ?_
  let K : ℕ := 2 * s * A'.sup Int.natAbs + 1
  let M : ℕ := p * K + 1
  let N : ℕ := p ^ (J + 1) * M
  have hp0 : 0 < p := by omega
  have hM0 : 0 < M := Nat.succ_pos _
  have hN0 : 0 < N := mul_pos (pow_pos hp0 _) hM0
  have hNeN : NeZero N := ⟨hN0.ne'⟩
  have hbound_A' : ∀ a ∈ A', 2 * s * a.natAbs < N := fun a ha ↦ by
    have hle : 2 * s * a.natAbs < K := by
      have := Nat.mul_le_mul_left (2 * s) (le_sup ha : a.natAbs ≤ A'.sup Int.natAbs)
      omega
    have hKM : K ≤ M := (Nat.le_mul_of_pos_left K hp0).trans (Nat.le_succ _)
    exact (hle.trans_le hKM).trans_le (Nat.le_mul_of_pos_left M (pow_pos hp0 _))
  have hdisj := pairwiseDisjoint_image_pow_mul hp B hB_ndvd (range (J + 1))
  let g : ℕ → ZMod N → ℂ := fun j ξ ↦
    ZMod.expSum N ((B j).image fun b ↦ (p : ℤ) ^ j * b) ξ
  have hexp_split : ∀ ξ : ZMod N, ZMod.expSum N A' ξ = ∑ j ∈ range (J + 1), g j ξ := fun ξ ↦ by
    simp only [ZMod.expSum_def, A', g]; exact sum_biUnion hdisj
  let Ω' : ℕ → Type := fun j ↦ ZMod (p ^ (J - j) * M)
  have hdvd : ∀ j : ℕ, p ^ (J - j) * M ∣ N := fun j ↦
    mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) M
  let π : ∀ j, ZMod N → Ω' j := fun j ↦ ZMod.castHom (hdvd j) (Ω' j)
  have hinv : ∀ j < J, ∀ j' ∈ Ioc j J, ∀ ξ₁ ξ₂, π j ξ₁ = π j ξ₂ → g j' ξ₁ = g j' ξ₂ :=
    fun j _ j' hj' ξ₁ ξ₂ hπ ↦
      ZMod.castHom_expSum_invariant (mem_Ioc.1 hj').1 (B j') (hdvd j) ξ₁ ξ₂ hπ
  have hmean : ∀ j < J, ∀ y : Ω' j, ∑ ξ ∈ univ.filter fun ξ ↦ π j ξ = y, g j ξ = 0 :=
    fun j hj y ↦ ZMod.sum_fiber_expSum_eq_zero hp hM0 hj.le (B j) (hB_ndvd j) (hdvd j) y
  have hmart := rpow_sum_norm_sum_le_mul_sum_of_martingale π g hs hinv hmean
  simp_rw [← hexp_split] at hmart
  have hmom_A' := ZMod.sum_norm_expSum_pow_eq_addHigherEnergy N s A' hbound_A'
  have hmom_j : ∀ j ∈ range (J + 1),
      ∑ ξ : ZMod N, ‖g j ξ‖ ^ (2 * s) = (N : ℝ) * (addHigherEnergy s 2 (A_j j) : ℝ) := by
    intro j hj
    have hj_le : j ≤ J := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hsub_j : (B j).image (fun b ↦ (p : ℤ) ^ j * b) ⊆ A' :=
      subset_biUnion_of_mem (fun j ↦ (B j).image fun b ↦ (p : ℤ) ^ j * b) hj
    rw [ZMod.sum_norm_expSum_pow_eq_addHigherEnergy N s _ fun a ha ↦ hbound_A' a (hsub_j ha)]
    have hinj_hom : Function.Injective (AddMonoidHom.mulLeft ((p : ℤ) ^ j)) :=
      mul_right_injective₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hp0.ne'))
    rw [show B j = A_j j by simp [B, hj_le]]
    have himg : addHigherEnergy s 2 ((A_j j).image fun b ↦ (p : ℤ) ^ j * b) =
        addHigherEnergy s 2 (A_j j) :=
      addHigherEnergy_image_of_injective hinj_hom s 2 (A_j j)
    rw [himg]
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN_rpow_pos : 0 < (N : ℝ) ^ (1 / (s : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 hN0) _
  rw [hmom_A', Real.mul_rpow hN_nonneg (Nat.cast_nonneg _)] at hmart
  have hrhs_rewrite :
      ∑ j ∈ range (J + 1), (∑ ξ : ZMod N, ‖g j ξ‖ ^ (2 * s)) ^ (1 / (s : ℝ)) =
        (N : ℝ) ^ (1 / (s : ℝ)) *
          ∑ j ∈ range (J + 1), (addHigherEnergy s 2 (A_j j) : ℝ) ^ (1 / (s : ℝ)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj ↦ by
      rw [hmom_j j hj, Real.mul_rpow hN_nonneg (Nat.cast_nonneg _)]
  rw [hrhs_rewrite] at hmart
  exact le_of_mul_le_mul_left (by linarith) hN_rpow_pos

/-- **Bourgain–Chang $p$-adic energy decoupling inequality** for an arbitrary `A : Finset ℤ` with
`0 ∉ A` and `1 < p` (in particular, any prime `p`): for any `J` such that
`∀ a ∈ A, ¬ ((p : ℤ) ^ (J + 1) ∣ a)`,
`(addHigherEnergy s 2 A : ℝ) ^ (1 / s) ≤`
`(2 * s - 1) * ∑ j ∈ range (J + 1), (addHigherEnergy s 2 (padicFiber p A j) : ℝ) ^ (1 / s)`. -/
theorem addHigherEnergy_rpow_le_sum_padicFiber {p s J : ℕ} (hp : 1 < p) (hs : 1 ≤ s)
    {A : Finset ℤ} (h0 : (0 : ℤ) ∉ A) (hJ : ∀ a ∈ A, ¬ ((p : ℤ) ^ (J + 1) ∣ a)) :
    (addHigherEnergy s 2 A : ℝ) ^ (1 / (s : ℝ)) ≤
      (2 * s - 1 : ℝ) * ∑ j ∈ range (J + 1),
        (addHigherEnergy s 2 (padicFiber p A j) : ℝ) ^ (1 / (s : ℝ)) := by
  have hp0 : p ≠ 0 := by omega
  refine addHigherEnergy_rpow_le_of_padic_decomp hp hs ?_ fun _ _ _ hb ↦
    ((mem_padicFiber_iff hp0).1 hb).2
  rw [biUnion_image_padicFiber_eq hp h0 hJ]

/-- Explicit-horizon $p$-adic energy decoupling inequality using `J = A.sup Int.natAbs`. -/
theorem addHigherEnergy_rpow_le_sum_padicFiber_sup {p s : ℕ} (hp : 1 < p) (hs : 1 ≤ s)
    {A : Finset ℤ} (h0 : (0 : ℤ) ∉ A) :
    (addHigherEnergy s 2 A : ℝ) ^ (1 / (s : ℝ)) ≤
      (2 * s - 1 : ℝ) * ∑ j ∈ range (A.sup Int.natAbs + 1),
        (addHigherEnergy s 2 (padicFiber p A j) : ℝ) ^ (1 / (s : ℝ)) :=
  addHigherEnergy_rpow_le_sum_padicFiber hp hs h0 fun _ ha ↦ not_pow_succ_sup_dvd hp h0 ha

end PadicDecoupling

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for higher-order additive energy:
`addHigherEnergy 2 2 ({0, 1} : Finset ℤ) = 6`. -/
theorem addHigherEnergy_pair_zero_one_two : addHigherEnergy 2 2 ({0, 1} : Finset ℤ) = 6 := by
  rw [addHigherEnergy_two_two_eq_addEnergy]; decide

/-- Sharpness witness at `s = 1`: exact equality holds in the martingale $L^2$ orthogonality
inequality on `Fin 2`. -/
theorem exists_martingale_rpow_sum_eq_one :
    ∃ (π : Fin 2 → Unit) (f g : Fin 2 → ℂ),
      (∀ ω₁ ω₂, π ω₁ = π ω₂ → f ω₁ = f ω₂) ∧
      (∀ y : Unit, ∑ ω ∈ univ.filter fun ω ↦ π ω = y, g ω = 0) ∧
      (∑ ω : Fin 2, ‖f ω + g ω‖ ^ (2 * 1)) ^ (1 / (1 : ℝ)) =
        (∑ ω : Fin 2, ‖f ω‖ ^ (2 * 1)) ^ (1 / (1 : ℝ)) +
          (2 * (1 : ℕ) - 1 : ℝ) * (∑ ω : Fin 2, ‖g ω‖ ^ (2 * 1)) ^ (1 / (1 : ℝ)) := by
  refine ⟨fun _ ↦ (), fun _ ↦ 1, ![1, -1], fun _ _ _ ↦ rfl, fun _ ↦ by simp, ?_⟩
  simp [Fin.sum_univ_two]; norm_num

/-- Sharpness of the constant `2 * s - 1` in the martingale $L^{2s}$ 2-smoothness inequality:
for every `s ≥ 1` and every `c < 2 * s - 1`, there exist `π : Fin 2 → Unit` and `f, g : Fin 2 → ℂ`
satisfying the fiber hypotheses for which the `c`-bound strictly fails. -/
theorem exists_martingale_rpow_sum_gt {s : ℕ} (hs : 1 ≤ s) {c : ℝ} (hc : c < (2 * s - 1 : ℝ)) :
    ∃ (π : Fin 2 → Unit) (f g : Fin 2 → ℂ),
      (∀ ω₁ ω₂, π ω₁ = π ω₂ → f ω₁ = f ω₂) ∧
      (∀ y : Unit, ∑ ω ∈ univ.filter fun ω ↦ π ω = y, g ω = 0) ∧
      (∑ ω : Fin 2, ‖f ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) +
          c * (∑ ω : Fin 2, ‖g ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) <
        (∑ ω : Fin 2, ‖f ω + g ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) := by
  let a : ℝ := (s : ℝ) * (2 * s - 1 : ℝ)
  let h : ℝ → ℝ := fun t ↦ (1 + a * t) ^ (1 / (s : ℝ))
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hderiv : HasDerivAt h (2 * s - 1 : ℝ) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add 1
    convert hlin.rpow_const (Or.inl (by norm_num : (1 + a * 0 : ℝ) ≠ 0)) (p := 1 / (s : ℝ)) using 1
    simp only [mul_zero, add_zero, Real.one_rpow, mul_one, a]; field_simp [hs_pos.ne']
  have htend := (Metric.tendsto_nhdsWithin_nhds).1 (hasDerivAt_iff_tendsto_slope.1 hderiv)
  obtain ⟨δ, hδ_pos, hδ⟩ := htend ((2 * s - 1 : ℝ) - c) (sub_pos.2 hc)
  let t : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hslope := hδ ht_pos.ne' (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos))
  rw [slope_def_field, sub_zero, Real.dist_eq, abs_lt] at hslope
  have hc_lt_slope : c * t < h t - 1 := by
    have h0_eq : h 0 = 1 := by simp [h]
    rw [← h0_eq, ← lt_div_iff₀ ht_pos]; linarith [hslope.1]
  let ε : ℝ := Real.sqrt t
  have hε_pos : 0 < ε := Real.sqrt_pos.2 ht_pos
  have hε_sq : ε ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hε_lt_one : ε < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  refine ⟨fun _ ↦ (), fun _ ↦ 1, ![(ε : ℂ), -(ε : ℂ)], fun _ _ _ ↦ rfl,
    fun _ ↦ by simp [Fin.sum_univ_two], ?_⟩
  have hf_sum : (∑ ω : Fin 2, ‖(1 : ℂ)‖ ^ (2 * s)) ^ (1 / (s : ℝ)) = (2 : ℝ) ^ (1 / (s : ℝ)) := by
    simp
  have hg_sum : (∑ ω : Fin 2, ‖(![(ε : ℂ), -(ε : ℂ)] : Fin 2 → ℂ) ω‖ ^ (2 * s)) ^ (1 / (s : ℝ)) =
      (2 : ℝ) ^ (1 / (s : ℝ)) * t := by
    have h1 : ∑ ω : Fin 2, ‖(![(ε : ℂ), -(ε : ℂ)] : Fin 2 → ℂ) ω‖ ^ (2 * s) = 2 * ε ^ (2 * s) := by
      simp [Fin.sum_univ_two, abs_of_pos hε_pos, two_mul]
    rw [h1, Real.mul_rpow (by norm_num) (pow_nonneg hε_pos.le _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le, Nat.cast_mul, Nat.cast_ofNat,
      ← hε_sq, ← Real.rpow_natCast, Nat.cast_ofNat]
    congr 1; field_simp [hs_pos.ne']
  have ha_pos : 0 < a := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    exact mul_pos hs_pos (by linarith)
  have h1at : 0 ≤ 1 + a * t := by positivity
  have hfg_binom : 2 * (1 + a * t) ≤ ‖(1 : ℂ) + (ε : ℂ)‖ ^ (2 * s) +
      ‖(1 : ℂ) - (ε : ℂ)‖ ^ (2 * s) := by
    have hnorm1 : ‖(1 : ℂ) + (ε : ℂ)‖ = 1 + ε := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have hnorm2 : ‖(1 : ℂ) - (ε : ℂ)‖ = 1 - ε := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [hnorm1, hnorm2, add_pow, sub_eq_add_neg, add_pow, ← sum_add_distrib]
    have heven : ∀ k ∈ range (2 * s + 1),
        (1 : ℝ) ^ k * ε ^ (2 * s - k) * ((2 * s).choose k : ℝ) +
          (1 : ℝ) ^ k * (-ε) ^ (2 * s - k) * ((2 * s).choose k : ℝ) =
          if Even (2 * s - k) then 2 * ε ^ (2 * s - k) * ((2 * s).choose k : ℝ) else 0 :=
      fun k _ ↦ by
        rcases Nat.even_or_odd (2 * s - k) with hev | hod
        · simp [hev, hev.neg_pow]; ring
        · simp [Nat.not_even_iff_odd.2 hod, hod.neg_pow]
    rw [sum_congr rfl heven]
    have hsub : {2 * s, 2 * s - 2} ⊆ range (2 * s + 1) := fun k hk ↦ by
      simp only [mem_insert, mem_singleton, mem_range] at hk ⊢; rcases hk with rfl | rfl <;> omega
    have hsum_ge :
        ∑ k ∈ {2 * s, 2 * s - 2},
          (if Even (2 * s - k) then 2 * ε ^ (2 * s - k) * ((2 * s).choose k : ℝ) else 0) ≤
        ∑ k ∈ range (2 * s + 1),
          (if Even (2 * s - k) then 2 * ε ^ (2 * s - k) * ((2 * s).choose k : ℝ) else 0) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by split_ifs <;> positivity
    rw [sum_pair (by omega : 2 * s ≠ 2 * s - 2)] at hsum_ge
    have h2s0 : 2 * s - 2 * s = 0 := Nat.sub_self _
    have h2s2 : 2 * s - (2 * s - 2) = 2 := by omega
    have he0 : Even 0 := ⟨0, rfl⟩
    have he2 : Even 2 := ⟨1, rfl⟩
    simp only [h2s0, h2s2, he0, he2, ↓reduceIte, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one] at hsum_ge
    have hchoose : ((2 * s).choose (2 * s - 2) : ℝ) = a := by
      rw [Nat.choose_symm (by omega), Nat.choose_two_right,
        Nat.cast_div (dvd_mul_of_dvd_left (dvd_mul_right 2 s) _) (by norm_num),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; dsimp [a]; ring
    rw [hchoose, hε_sq] at hsum_ge
    linarith [hsum_ge]
  have hfg_sum : (2 : ℝ) ^ (1 / (s : ℝ)) * h t ≤
      (∑ ω : Fin 2, ‖(1 : ℂ) + (![(ε : ℂ), -(ε : ℂ)] : Fin 2 → ℂ) ω‖ ^ (2 * s)) ^
        (1 / (s : ℝ)) := by
    have hsum2 : ∑ ω : Fin 2, ‖(1 : ℂ) + (![(ε : ℂ), -(ε : ℂ)] : Fin 2 → ℂ) ω‖ ^ (2 * s) =
        ‖(1 : ℂ) + (ε : ℂ)‖ ^ (2 * s) + ‖(1 : ℂ) - (ε : ℂ)‖ ^ (2 * s) := by
      simp [Fin.sum_univ_two, sub_eq_add_neg]
    rw [hsum2, ← Real.mul_rpow (by norm_num) h1at]
    exact Real.rpow_le_rpow (by positivity) hfg_binom (by positivity)
  rw [hf_sum, hg_sum]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / (s : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  calc (2 : ℝ) ^ (1 / (s : ℝ)) + c * ((2 : ℝ) ^ (1 / (s : ℝ)) * t)
      = (2 : ℝ) ^ (1 / (s : ℝ)) * (1 + c * t) := by ring
    _ < (2 : ℝ) ^ (1 / (s : ℝ)) * h t := mul_lt_mul_of_pos_left (by linarith) h2pos
    _ ≤ _ := hfg_sum

/-- For any `p > 1` (in particular, any prime `p`), the geometric triple
`A = {1, (p : ℤ), (p : ℤ) ^ 2}` has `(0 : ℤ) ∉ A`, singleton fibers `padicFiber p A j = {1}`
for `j ∈ {0, 1, 2}`, and empty fibers for `j ≥ 3`. -/
theorem padicFiber_geometric_triple {p : ℕ} (hp : 1 < p) :
    let A : Finset ℤ := {1, (p : ℤ), (p : ℤ) ^ 2}
    (0 : ℤ) ∉ A ∧
      padicFiber p A 0 = {1} ∧
      padicFiber p A 1 = {1} ∧
      padicFiber p A 2 = {1} ∧
      ∀ j, 3 ≤ j → padicFiber p A j = ∅ := by
  intro A
  have hp0 : p ≠ 0 := by omega
  have hpz : (1 : ℤ) < p := by exact_mod_cast hp
  have hpz0 : (p : ℤ) ≠ 0 := by positivity
  have hndvd1 : ¬ ((p : ℤ) ∣ 1) := fun h ↦ by
    have : p ≤ 1 := by exact_mod_cast Int.le_of_dvd zero_lt_one h
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [A, mem_insert, mem_singleton]; push Not
    exact ⟨by norm_num, by positivity, by positivity⟩
  · ext b; rw [mem_padicFiber_iff hp0]
    simp only [A, pow_zero, one_mul, mem_insert, mem_singleton]
    refine ⟨fun ⟨hb, hnd⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, h ▸ hndvd1⟩⟩
    rcases hb with rfl | rfl | rfl
    · rfl
    · exact absurd (dvd_refl _) hnd
    · exact absurd (dvd_pow_self (p : ℤ) (by norm_num)) hnd
  · ext b; rw [mem_padicFiber_iff hp0]
    simp only [A, pow_one, mem_insert, mem_singleton]
    refine ⟨fun ⟨hb, hnd⟩ ↦ ?_, fun h ↦ ⟨Or.inr (Or.inl (by rw [h, mul_one])), h ▸ hndvd1⟩⟩
    rcases hb with h1 | h2 | h3
    · exact absurd ⟨b, h1.symm⟩ hndvd1
    · exact mul_left_cancel₀ hpz0 (by linarith)
    · have hb_eq : b = (p : ℤ) := mul_left_cancel₀ hpz0 (by rw [h3, sq])
      exact absurd (hb_eq ▸ dvd_refl _) hnd
  · ext b; rw [mem_padicFiber_iff hp0]
    simp only [A, mem_insert, mem_singleton]
    refine ⟨fun ⟨hb, hnd⟩ ↦ ?_, fun h ↦ ⟨Or.inr (Or.inr (by rw [h, mul_one])), h ▸ hndvd1⟩⟩
    rcases hb with h1 | h2 | h3
    · exact absurd ⟨(p : ℤ) * b, by linarith⟩ hndvd1
    · have h1 : (p : ℤ) * b = 1 :=
        mul_left_cancel₀ hpz0 (by rw [sq, mul_assoc] at h2; linarith)
      exact absurd ⟨b, h1.symm⟩ hndvd1
    · exact mul_left_cancel₀ (pow_ne_zero 2 hpz0) (by rw [h3, mul_one])
  · intro j hj; ext b; rw [mem_padicFiber_iff hp0]
    simp only [A, mem_insert, mem_singleton, notMem_empty, iff_false, not_and, not_not]
    intro hb; by_contra hnd
    have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hnd
    have hle_z : ((p : ℤ) ^ j * b).natAbs ≤ p ^ 2 := by
      rcases hb with h | h | h
      · rw [h]; norm_num; exact one_le_pow₀ hp.le
      · rw [h, Int.natAbs_natCast]; exact le_self_pow₀ hp.le (by norm_num)
      · rw [h, ← Nat.cast_pow, Int.natAbs_natCast]
    have hnat : p ^ j * b.natAbs ≤ p ^ 2 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using hle_z
    have hj_le : j ≤ 2 := (Nat.pow_le_pow_iff_right hp).1
      ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hb0)).trans hnat)
    omega

/-- At `s = 1`, the geometric triple `A = {1, p, p^2}` (`1 < p`) achieves exact equality in
Bourgain–Chang's $p$-adic decoupling inequality. -/
theorem addHigherEnergy_geometric_triple_eq_one {p : ℕ} (hp : 1 < p) :
    let A : Finset ℤ := {1, (p : ℤ), (p : ℤ) ^ 2}
    (addHigherEnergy 1 2 A : ℝ) ^ (1 / (1 : ℝ)) =
      (2 * (1 : ℕ) - 1 : ℝ) * ∑ j ∈ range 3,
        (addHigherEnergy 1 2 (padicFiber p A j) : ℝ) ^ (1 / (1 : ℝ)) := by
  intro A
  obtain ⟨_, hf0, hf1, hf2, _⟩ := padicFiber_geometric_triple hp
  have hpz : (1 : ℤ) < p := by exact_mod_cast hp
  have hcard : #A = 3 := by
    simp only [A]
    rw [card_insert_of_notMem (by simp [hpz.ne, (by nlinarith : (1 : ℤ) ≠ (p : ℤ) ^ 2)]),
      card_insert_of_notMem (by simp [(by nlinarith : (p : ℤ) ≠ (p : ℤ) ^ 2)]), card_singleton]
  rw [addHigherEnergy_one_left, hcard, sum_range_succ, sum_range_succ, sum_range_one,
    hf0, hf1, hf2]
  norm_num

/-- At `s = 2`, the geometric triple `A = {1, p, p^2}` (`1 < p`) has
`(addHigherEnergy 2 2 A) ^ (1/2) = √15 > 3`, showing that a factor strictly greater than `1` is
necessary in Bourgain–Chang's $p$-adic decoupling inequality for `s ≥ 2`. -/
theorem addHigherEnergy_geometric_triple_gt_sum {p : ℕ} (hp : 1 < p) :
    let A : Finset ℤ := {1, (p : ℤ), (p : ℤ) ^ 2}
    ∑ j ∈ range 3, (addHigherEnergy 2 2 (padicFiber p A j) : ℝ) ^ (1 / (2 : ℝ)) <
      (addHigherEnergy 2 2 A : ℝ) ^ (1 / (2 : ℝ)) ∧
    (addHigherEnergy 2 2 A : ℝ) ^ (1 / (2 : ℝ)) = Real.sqrt 15 := by
  intro A
  obtain ⟨_, hf0, hf1, hf2, _⟩ := padicFiber_geometric_triple hp
  have hpz : (1 : ℤ) < p := by exact_mod_cast hp
  have h11 : addHigherEnergy 2 2 {(1 : ℤ)} = 1 := by
    rw [addHigherEnergy_two_two_eq_addEnergy, addEnergy_eq_card_filter]
    decide
  have hsum : ∑ j ∈ range 3,
      (addHigherEnergy 2 2 (padicFiber p A j) : ℝ) ^ (1 / (2 : ℝ)) = 3 := by
    rw [sum_range_succ, sum_range_succ, sum_range_one, hf0, hf1, hf2, h11]
    norm_num
  have hdistinct_sums : ∀ a b c d : ℤ, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d ha hb hc hd heq
    simp only [A, mem_insert, mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | (exfalso; nlinarith)
  have hE : addHigherEnergy 2 2 A = 15 := by
    rw [addHigherEnergy_two_two_eq_addEnergy, addEnergy_eq_card_filter, card_filter, sum_product]
    have hinner : ∀ x ∈ A ×ˢ A,
        ∑ y ∈ A ×ˢ A, (if x.1 + x.2 = y.1 + y.2 then (1 : ℕ) else 0) =
          if x.1 = x.2 then 1 else 2 := by
      rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := mem_product.1 hab
      have hfilt : (A ×ˢ A).filter (fun y ↦ a + b = y.1 + y.2) =
          if a = b then {(a, a)} else {(a, b), (b, a)} := by
        ext ⟨c, d⟩
        simp only [mem_filter, mem_product]
        split_ifs with heq
        · subst heq; simp only [mem_singleton, Prod.mk.injEq]
          refine ⟨fun ⟨⟨hc, hd⟩, hsum⟩ ↦ ?_,
            fun ⟨hc, hd⟩ ↦ ⟨⟨hc.symm ▸ ha, hd.symm ▸ ha⟩, by rw [hc, hd]⟩⟩
          rcases hdistinct_sums a a c d ha ha hc hd hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨rfl, rfl⟩
        · simp only [mem_insert, mem_singleton, Prod.mk.injEq]
          refine ⟨fun ⟨⟨hc, hd⟩, hsum⟩ ↦ ?_, fun h ↦ by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hb, add_comm]⟩
          rcases hdistinct_sums a b c d ha hb hc hd hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
      rw [← card_filter, hfilt]
      split_ifs with heq
      · simp
      · exact card_pair (fun h ↦ heq (Prod.ext_iff.1 h).1)
    rw [sum_congr rfl hinner, sum_product]
    have h1p : (1 : ℤ) ≠ p := hpz.ne
    have h1p2 : (1 : ℤ) ≠ (p : ℤ) ^ 2 := by nlinarith
    have hpp2 : (p : ℤ) ≠ (p : ℤ) ^ 2 := by nlinarith
    simp [A, sum_insert, h1p, h1p2, hpp2, h1p.symm, h1p2.symm, hpp2.symm]
  have hsqrt : ((15 : ℕ) : ℝ) ^ (1 / (2 : ℝ)) = Real.sqrt 15 := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [hE, hsum, hsqrt]
  exact ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), rfl⟩

/-- Sharpness of the `0 ∉ A` hypothesis in `Finset.addHigherEnergy_rpow_le_sum_padicFiber`:
for `A = {0}`, `1 ≤ addHigherEnergy s 2 A`, whereas every `p`-adic fiber `padicFiber p A j` is
empty, so the right-hand side vanishes. -/
theorem exists_padicFiber_fail_of_zero_mem {p s J : ℕ} (hp : p ≠ 0) (hs : 1 ≤ s) :
    let A : Finset ℤ := {0}
    (0 : ℤ) ∈ A ∧
      (2 * s - 1 : ℝ) * ∑ j ∈ range (J + 1),
        (addHigherEnergy s 2 (padicFiber p A j) : ℝ) ^ (1 / (s : ℝ)) <
      (addHigherEnergy s 2 A : ℝ) ^ (1 / (s : ℝ)) := by
  intro A
  refine ⟨mem_singleton_self 0, ?_⟩
  have hfib_empty : ∀ j : ℕ, padicFiber p A j = ∅ := fun j ↦ by
    ext b; rw [mem_padicFiber_iff hp]
    simp only [A, mem_singleton, mul_eq_zero, notMem_empty, iff_false, not_and]
    rintro (hpj | rfl)
    · exact absurd hpj (pow_ne_zero j (Nat.cast_ne_zero.2 hp))
    · simp
  simp_rw [hfib_empty, addHigherEnergy_empty hs 2, Nat.cast_zero,
    Real.zero_rpow (one_div_ne_zero (Nat.cast_pos.2 hs).ne'), sum_const_zero, mul_zero]
  have h1 : (1 : ℝ) ≤ (addHigherEnergy s 2 A : ℝ) := by
    have hpow := card_pow_le_addHigherEnergy (s := s) (by decide : 1 ≤ 2) A
    exact_mod_cast (show 1 ≤ #A ^ s by simp [A]).trans hpow
  exact Real.rpow_pos_of_pos (by linarith) _

end Witnesses

end Finset
