module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Dirichlet Hyperbola Method and Totient Partial Sums

This module develops the Dirichlet hyperbola method for arithmetic functions, its quantitative
$O(x^{3/2})$ error bound for partial sums of Euler's totient function $\varphi(n)$, and exact
and asymptotic counts of coprime lattice pairs in $[1, N]^2$:

1. **Hyperbola lattice region** (`PaperLib.ArithmeticFunction.hyperbolaRegion`): defines the finite
   set of positive integer pairs $(d, m) \in [1, \lfloor x \rfloor]^2$ with $dm \le x$, establishes
   its membership characterization and symmetry under coordinate swap, and equates partial sums
   $\sum_{1 \le n \le x} (g * h)(n)$ of Dirichlet convolutions to sums over `hyperbolaRegion x`.
2. **Dirichlet hyperbola identities**
   (`PaperLib.ArithmeticFunction.sum_Icc_mul_eq_dirichletHyperbola_real`,
   `PaperLib.ArithmeticFunction.sum_Icc_mul_eq_dirichletHyperbola`): decomposes `hyperbolaRegion x`
   for any $a > 0$ and $b = x / a$ into the union of the horizontal slice $d \le a$ and vertical
   slice $m \le b$ minus their $[1, \lfloor a \rfloor] \times [1, \lfloor b \rfloor]$ intersection,
   deducing both the real-cutoff and natural-cutoff hyperbola summation formulas as well as the
   symmetric square-root cutoff and divisor-count specialization.
3. **Quantitative $O(x^{3/2})$ Euler totient bound**
   (`PaperLib.ArithmeticFunction.abs_sum_Icc_totient_sub_three_div_pi_sq_mul_sq_le`,
   `PaperLib.ArithmeticFunction.exists_abs_sum_Icc_totient_sub_le_rpow`,
   `PaperLib.ArithmeticFunction.isBigO_sum_Icc_totient_sub_rpow`): applies the Dirichlet hyperbola
   identity to $\varphi = \mu * \mathrm{id}$ at $a = b = \sqrt{x}$ together with
   $\sum_{n=1}^\infty \mu(n) / n^2 = 6 / \pi^2$ to obtain the explicit error bound
   $|\sum_{n \le x} \varphi(n) - \frac{3}{\pi^2} x^2| \le \frac{9}{2} x^{3/2}$ for all $x \ge 1$.
4. **Coprime lattice pair counts and density**
   (`PaperLib.ArithmeticFunction.card_coprime_Icc_prod_Icc`,
   `PaperLib.ArithmeticFunction.cast_card_coprime_Icc_prod_Icc_int`,
   `PaperLib.ArithmeticFunction.exists_abs_card_coprime_Icc_prod_Icc_sub_le`,
   `PaperLib.ArithmeticFunction.tendsto_card_coprime_Icc_prod_Icc_div_sq`): relates the number of
   coprime pairs in $[1, N]^2$ to $2 \sum_{b=1}^N \varphi(b) - 1$, establishes an $O(N^{3/2})$
   quantitative error bound around $\frac{6}{\pi^2} N^2$, and proves convergence of the coprimality
   density to $6 / \pi^2$.

## Main declarations

- `PaperLib.ArithmeticFunction.hyperbolaRegion`,
  `PaperLib.ArithmeticFunction.hyperbolaRegion_def`,
  `PaperLib.ArithmeticFunction.mem_hyperbolaRegion_iff`,
  `PaperLib.ArithmeticFunction.sum_Icc_mul_eq_sum_hyperbolaRegion`: hyperbola lattice region and
  partial-sum identity for Dirichlet convolutions.
- `PaperLib.ArithmeticFunction.sum_Icc_mul_eq_dirichletHyperbola_real`,
  `PaperLib.ArithmeticFunction.sum_Icc_mul_eq_dirichletHyperbola`,
  `PaperLib.ArithmeticFunction.sum_Icc_mul_eq_dirichletHyperbola_sqrt`: real-cutoff,
  natural-cutoff, and square-root-cutoff Dirichlet hyperbola identities.
- `PaperLib.ArithmeticFunction.abs_sum_Icc_totient_sub_three_div_pi_sq_mul_sq_le`,
  `PaperLib.ArithmeticFunction.exists_abs_sum_Icc_totient_sub_le_rpow`,
  `PaperLib.ArithmeticFunction.isBigO_sum_Icc_totient_sub_rpow`: explicit $O(x^{3/2})$ error bound
  and asymptotic relation for $\sum_{n \le x} \varphi(n)$.
- `PaperLib.ArithmeticFunction.card_coprime_Icc_prod_Icc`,
  `PaperLib.ArithmeticFunction.cast_card_coprime_Icc_prod_Icc_int`,
  `PaperLib.ArithmeticFunction.exists_abs_card_coprime_Icc_prod_Icc_sub_le`,
  `PaperLib.ArithmeticFunction.isBigO_card_coprime_Icc_prod_Icc_sub_rpow`,
  `PaperLib.ArithmeticFunction.tendsto_card_coprime_Icc_prod_Icc_div_sq`: exact formulas,
  $O(N^{3/2})$ bound, and limiting density $6 / \pi^2$ for coprime lattice pairs in $[1, N]^2$.
- `PaperLib.ArithmeticFunction.hyperbolaRegion_six`,
  `PaperLib.ArithmeticFunction.card_coprime_Icc_prod_Icc_four`,
  `PaperLib.ArithmeticFunction.not_card_coprime_Icc_prod_Icc_at_zero`: concrete benchmark
  evaluations and boundary sharpness witness.
-/

public section

namespace PaperLib.ArithmeticFunction

section HyperbolaRegion

/-- The finite lattice region `{(d, m) ∈ [1, ⌊x⌋₊] × [1, ⌊x⌋₊] : d * m ≤ x}` under the
hyperbola `d * m = x`. -/
@[expose] noncomputable def hyperbolaRegion (x : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun p ↦ (p.1 : ℝ) * (p.2 : ℝ) ≤ x

/-- Definitional equality for `PaperLib.ArithmeticFunction.hyperbolaRegion`. -/
theorem hyperbolaRegion_def (x : ℝ) :
    hyperbolaRegion x =
      (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun p ↦ (p.1 : ℝ) * (p.2 : ℝ) ≤ x :=
  rfl

/-- Membership characterization for `PaperLib.ArithmeticFunction.hyperbolaRegion`: a pair
`p : ℕ × ℕ` lies in `hyperbolaRegion x` if and only if `1 ≤ p.1`, `1 ≤ p.2`, and
`(p.1 : ℝ) * (p.2 : ℝ) ≤ x`. -/
@[grind =]
theorem mem_hyperbolaRegion_iff {x : ℝ} {p : ℕ × ℕ} :
    p ∈ hyperbolaRegion x ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ x := by
  rw [hyperbolaRegion_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hmul⟩
    exact ⟨h1, h2, hmul⟩
  · rintro ⟨h1, h2, hmul⟩
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1
    have hp2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h2
    have hd : p.1 ≤ ⌊x⌋₊ := Nat.le_floor (by nlinarith)
    have hm : p.2 ≤ ⌊x⌋₊ := Nat.le_floor (by nlinarith)
    exact ⟨⟨⟨h1, hd⟩, ⟨h2, hm⟩⟩, hmul⟩

/-- For `x < 1`, `PaperLib.ArithmeticFunction.hyperbolaRegion x` is empty. -/
theorem hyperbolaRegion_eq_empty_of_lt_one {x : ℝ} (hx : x < 1) :
    hyperbolaRegion x = ∅ := by
  ext p
  simp only [mem_hyperbolaRegion_iff, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2 hmul
  have hge : (1 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by exact_mod_cast Nat.mul_pos h1 h2
  linarith

/-- Coordinate-swap invariance of `PaperLib.ArithmeticFunction.hyperbolaRegion`. -/
theorem swap_mem_hyperbolaRegion_iff {x : ℝ} {p : ℕ × ℕ} :
    p.swap ∈ hyperbolaRegion x ↔ p ∈ hyperbolaRegion x := by
  simp only [mem_hyperbolaRegion_iff, Prod.fst_swap, Prod.snd_swap]
  rw [mul_comm]
  tauto

/-- For a natural number `n`, `hyperbolaRegion n` coincides with the computable filter
`(Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 * p.2 ≤ n`. -/
theorem hyperbolaRegion_natCast (n : ℕ) :
    hyperbolaRegion (n : ℝ) =
      (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 * p.2 ≤ n := by
  ext p
  simp only [mem_hyperbolaRegion_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, hmul⟩
    have hmulN : p.1 * p.2 ≤ n := by exact_mod_cast hmul
    exact ⟨⟨⟨h1, by nlinarith⟩, ⟨h2, by nlinarith⟩⟩, hmulN⟩
  · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hmul⟩
    exact ⟨h1, h2, by exact_mod_cast hmul⟩

/-- Partial sum of a Dirichlet convolution expressed over
`PaperLib.ArithmeticFunction.hyperbolaRegion`:
`∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g * h) n = ∑ p ∈ hyperbolaRegion x, g p.1 * h p.2`. -/
theorem sum_Icc_mul_eq_sum_hyperbolaRegion {R : Type*} [CommRing R]
    (g h : ArithmeticFunction R) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g * h) n = ∑ p ∈ hyperbolaRegion x, g p.1 * h p.2 := by
  have hIcc : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hreg : hyperbolaRegion x =
      (Finset.Ioc 0 ⌊x⌋₊ ×ˢ Finset.Ioc 0 ⌊x⌋₊).filter fun p ↦ p.1 * p.2 ≤ ⌊x⌋₊ := by
    ext p
    simp only [mem_hyperbolaRegion_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2, hmul⟩
      have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1
      have hp2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h2
      have hd : p.1 ≤ ⌊x⌋₊ := Nat.le_floor (by nlinarith)
      have hm : p.2 ≤ ⌊x⌋₊ := Nat.le_floor (by nlinarith)
      have hprod : p.1 * p.2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; exact hmul)
      exact ⟨⟨⟨h1, hd⟩, ⟨h2, hm⟩⟩, hprod⟩
    · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hprod⟩
      have hfloor_pos : 0 < ⌊x⌋₊ := lt_of_lt_of_le (Nat.mul_pos h1 h2) hprod
      have hx_nonneg : 0 ≤ x := zero_le_one.trans (Nat.floor_pos.mp hfloor_pos)
      have hmul : (p.1 : ℝ) * (p.2 : ℝ) ≤ x := by
        calc (p.1 : ℝ) * (p.2 : ℝ) = ((p.1 * p.2 : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hprod
          _ ≤ x := Nat.floor_le hx_nonneg
      exact ⟨h1, h2, hmul⟩
  rw [hIcc, hreg, _root_.ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]

end HyperbolaRegion

section HyperbolaIdentity

private lemma hyperbolaRegion_union_eq (x a b : ℝ) (ha : 0 < a) (hb : b = x / a) :
    ((hyperbolaRegion x).filter fun p ↦ p.1 ≤ ⌊a⌋₊) ∪
      ((hyperbolaRegion x).filter fun p ↦ p.2 ≤ ⌊b⌋₊) = hyperbolaRegion x := by
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, mem_hyperbolaRegion_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · rintro ⟨h1, h2, hmul⟩
    by_cases hpa : p.1 ≤ ⌊a⌋₊
    · exact Or.inl ⟨⟨h1, h2, hmul⟩, hpa⟩
    · refine Or.inr ⟨⟨h1, h2, hmul⟩, Nat.le_floor ?_⟩
      have hlt : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
      have hpd : (⌊a⌋₊ : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : ⌊a⌋₊ + 1 ≤ p.1)
      have had : a < (p.1 : ℝ) := lt_of_lt_of_le hlt hpd
      have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast h2
      have hax : a * (p.2 : ℝ) ≤ x := by nlinarith
      rw [hb, le_div_iff₀ ha]
      linarith

private lemma hyperbolaRegion_inter_eq (x a b : ℝ) (ha : 0 < a) (hb : b = x / a) :
    ((hyperbolaRegion x).filter fun p ↦ p.1 ≤ ⌊a⌋₊) ∩
      ((hyperbolaRegion x).filter fun p ↦ p.2 ≤ ⌊b⌋₊) =
      Finset.Icc 1 ⌊a⌋₊ ×ˢ Finset.Icc 1 ⌊b⌋₊ := by
  ext p
  simp only [Finset.mem_inter, Finset.mem_filter, mem_hyperbolaRegion_iff,
    Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2, _⟩, hpa⟩, ⟨_, hpb⟩⟩
    exact ⟨⟨h1, hpa⟩, ⟨h2, hpb⟩⟩
  · rintro ⟨⟨h1, hpa⟩, ⟨h2, hpb⟩⟩
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (Nat.floor_pos.mp (lt_of_lt_of_le h2 hpb))
    have hp1_le : (p.1 : ℝ) ≤ a := (Nat.cast_le.mpr hpa).trans (Nat.floor_le ha.le)
    have hp2_le : (p.2 : ℝ) ≤ b := (Nat.cast_le.mpr hpb).trans (Nat.floor_le hb_pos.le)
    have hmul : (p.1 : ℝ) * (p.2 : ℝ) ≤ x := by
      calc (p.1 : ℝ) * (p.2 : ℝ) ≤ a * b :=
            mul_le_mul hp1_le hp2_le (Nat.cast_nonneg _) ha.le
        _ = x := by rw [hb, mul_div_cancel₀ x ha.ne']
    exact ⟨⟨⟨h1, h2, hmul⟩, hpa⟩, ⟨⟨h1, h2, hmul⟩, hpb⟩⟩

private lemma sum_hyperbolaRegion_filter_fst_le {R : Type*} [CommRing R]
    (f : ℕ × ℕ → R) (x a : ℝ) :
    ∑ p ∈ (hyperbolaRegion x).filter fun p ↦ p.1 ≤ ⌊a⌋₊, f p =
      ∑ d ∈ Finset.Icc 1 ⌊a⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f (d, m) := by
  have hsig : (∑ d ∈ Finset.Icc 1 ⌊a⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f (d, m)) =
      ∑ q ∈ (Finset.Icc 1 ⌊a⌋₊).sigma fun d ↦ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, f (q.1, q.2) :=
    (Finset.sum_sigma (Finset.Icc 1 ⌊a⌋₊) (fun d ↦ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊)
      (fun q ↦ f (q.1, q.2))).symm
  rw [hsig]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, mem_hyperbolaRegion_iff, Finset.mem_sigma,
      Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨hd, hm, hmul⟩, hda⟩
    have hd_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hd
    have hm_le : p.2 ≤ ⌊x / (p.1 : ℝ)⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hd_pos).mpr (by linarith))
    exact ⟨⟨hd, hda⟩, hm, hm_le⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Sigma.fst h) (by simpa using (Sigma.ext_iff.mp h).2)
  · rintro ⟨d, m⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      mem_hyperbolaRegion_iff] at hq ⊢
    rcases hq with ⟨⟨hd, hda⟩, hm, hmd⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdiv_pos : 0 < x / (d : ℝ) :=
      lt_of_lt_of_le zero_lt_one (Nat.floor_pos.mp (lt_of_lt_of_le hm hmd))
    have hmul : (d : ℝ) * (m : ℝ) ≤ x := by
      rw [mul_comm, ← le_div_iff₀ hd_pos]
      exact (Nat.cast_le.mpr hmd).trans (Nat.floor_le hdiv_pos.le)
    exact ⟨(d, m), ⟨⟨hd, hm, hmul⟩, hda⟩, rfl⟩
  · intro p _
    rfl

private lemma sum_hyperbolaRegion_filter_snd_le {R : Type*} [CommRing R]
    (f : ℕ × ℕ → R) (x b : ℝ) :
    ∑ p ∈ (hyperbolaRegion x).filter fun p ↦ p.2 ≤ ⌊b⌋₊, f p =
      ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, f (d, m) := by
  have hsig : (∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, f (d, m)) =
      ∑ q ∈ (Finset.Icc 1 ⌊b⌋₊).sigma fun m ↦ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, f (q.2, q.1) :=
    (Finset.sum_sigma (Finset.Icc 1 ⌊b⌋₊) (fun m ↦ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊)
      (fun q ↦ f (q.2, q.1))).symm
  rw [hsig]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, mem_hyperbolaRegion_iff, Finset.mem_sigma,
      Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨hd, hm, hmul⟩, hmb⟩
    have hm_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hm
    have hd_le : p.1 ≤ ⌊x / (p.2 : ℝ)⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hm_pos).mpr hmul)
    exact ⟨⟨hm, hmb⟩, hd, hd_le⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (by simpa using (Sigma.ext_iff.mp h).2) (congrArg Sigma.fst h)
  · rintro ⟨m, d⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      mem_hyperbolaRegion_iff] at hq ⊢
    rcases hq with ⟨⟨hm, hmb⟩, hd, hdm⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hdiv_pos : 0 < x / (m : ℝ) :=
      lt_of_lt_of_le zero_lt_one (Nat.floor_pos.mp (lt_of_lt_of_le hd hdm))
    have hmul : (d : ℝ) * (m : ℝ) ≤ x := by
      rw [← le_div_iff₀ hm_pos]
      exact (Nat.cast_le.mpr hdm).trans (Nat.floor_le hdiv_pos.le)
    exact ⟨(d, m), ⟨⟨hd, hm, hmul⟩, hmb⟩, rfl⟩
  · intro p _
    rfl

/-- Real-cutoff Dirichlet hyperbola identity: for any `0 < a` and `b = x / a`,
`∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g * h) n` splits into the two hyperbola branches `d ≤ ⌊a⌋₊` and
`m ≤ ⌊b⌋₊` minus their `⌊a⌋₊ × ⌊b⌋₊` rectangle intersection. -/
theorem sum_Icc_mul_eq_dirichletHyperbola_real {R : Type*} [CommRing R]
    (g h : ArithmeticFunction R) (x a b : ℝ) (ha : 0 < a) (hb : b = x / a) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g * h) n =
      (∑ d ∈ Finset.Icc 1 ⌊a⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, g d * h m) +
        (∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, g d * h m) -
          ∑ d ∈ Finset.Icc 1 ⌊a⌋₊, ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, g d * h m := by
  rw [sum_Icc_mul_eq_sum_hyperbolaRegion]
  set S₁ := (hyperbolaRegion x).filter fun p ↦ p.1 ≤ ⌊a⌋₊
  set S₂ := (hyperbolaRegion x).filter fun p ↦ p.2 ≤ ⌊b⌋₊
  have hunion : S₁ ∪ S₂ = hyperbolaRegion x := hyperbolaRegion_union_eq x a b ha hb
  have hinter : S₁ ∩ S₂ = Finset.Icc 1 ⌊a⌋₊ ×ˢ Finset.Icc 1 ⌊b⌋₊ :=
    hyperbolaRegion_inter_eq x a b ha hb
  have hie : ∑ p ∈ S₁ ∪ S₂, g p.1 * h p.2 + ∑ p ∈ S₁ ∩ S₂, g p.1 * h p.2 =
      ∑ p ∈ S₁, g p.1 * h p.2 + ∑ p ∈ S₂, g p.1 * h p.2 :=
    Finset.sum_union_inter
  rw [hunion, hinter] at hie
  have hsub : ∑ p ∈ hyperbolaRegion x, g p.1 * h p.2 =
      ∑ p ∈ S₁, g p.1 * h p.2 + ∑ p ∈ S₂, g p.1 * h p.2 -
        ∑ p ∈ Finset.Icc 1 ⌊a⌋₊ ×ˢ Finset.Icc 1 ⌊b⌋₊, g p.1 * h p.2 :=
    eq_sub_of_add_eq hie
  rw [hsub, sum_hyperbolaRegion_filter_fst_le, sum_hyperbolaRegion_filter_snd_le]
  dsimp only
  rw [← Finset.sum_product' (f := fun d m ↦ g d * h m)]

/-- Natural-cutoff Dirichlet hyperbola identity: for `n : ℕ`, `0 < a`, and `b = (n : ℝ) / a`,
`∑ k ∈ Finset.Icc 1 n, (g * h) k` splits along `x ≤ ⌊a⌋₊` and `y ≤ ⌊b⌋₊`. -/
theorem sum_Icc_mul_eq_dirichletHyperbola {R : Type*} [CommRing R]
    (g h : ArithmeticFunction R) (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : b = (n : ℝ) / a) :
    ∑ k ∈ Finset.Icc 1 n, (g * h) k =
      (∑ x ∈ Finset.Icc 1 ⌊a⌋₊, ∑ y ∈ Finset.Icc 1 (n / x), g x * h y) +
        (∑ y ∈ Finset.Icc 1 ⌊b⌋₊, ∑ x ∈ Finset.Icc 1 (n / y), g x * h y) -
          ∑ x ∈ Finset.Icc 1 ⌊a⌋₊, ∑ y ∈ Finset.Icc 1 ⌊b⌋₊, g x * h y := by
  have hreal := sum_Icc_mul_eq_dirichletHyperbola_real g h (n : ℝ) a b ha hb
  rw [Nat.floor_natCast] at hreal
  rw [hreal]
  congr 2
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Nat.floor_div_eq_div]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Nat.floor_div_eq_div]

/-- Symmetric square-root cutoff of the Dirichlet hyperbola identity for `0 < x`. -/
theorem sum_Icc_mul_eq_dirichletHyperbola_sqrt {R : Type*} [CommRing R]
    (g h : ArithmeticFunction R) {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g * h) n =
      (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, g d * h m) +
        (∑ m ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, g d * h m) -
          ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, ∑ m ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, g d * h m := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hb : Real.sqrt x = x / Real.sqrt x := by
    rw [eq_div_iff hsqrt_pos.ne', Real.mul_self_sqrt hx.le]
  exact sum_Icc_mul_eq_dirichletHyperbola_real g h x (Real.sqrt x) (Real.sqrt x) hsqrt_pos hb

end HyperbolaIdentity

section TotientHyperbolaBound

open scoped ArithmeticFunction.Moebius

private lemma moebius_mul_id_apply_real (n : ℕ) :
    (((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) *
      ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) n =
      (n.totient : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  have h := congrArg (Int.cast : ℤ → ℝ) (Nat.cast_totient_eq_sum_moebius n)
  push_cast at h ⊢
  exact h.symm

private lemma sum_Icc_natCast_eq (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  have h : 2 * ∑ m ∈ Finset.Icc 1 M, m = M * (M + 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  have hr := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hr
  linarith

private lemma abs_floor_mul_add_one_div_two_sub_sq_div_two_le {y : ℝ} (hy : 0 ≤ y) :
    |((⌊y⌋₊ : ℝ) * ((⌊y⌋₊ : ℝ) + 1) / 2 - y ^ 2 / 2)| ≤ y / 2 := by
  set M : ℝ := (⌊y⌋₊ : ℝ)
  have hM_nonneg : 0 ≤ M := Nat.cast_nonneg _
  have hM_le : M ≤ y := Nat.floor_le hy
  have hy_lt : y < M + 1 := Nat.lt_floor_add_one y
  have h1 : M * (M + 1) - y ^ 2 ≤ y := by nlinarith
  have h2 : -y ≤ M * (M + 1) - y ^ 2 := by nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_sum_moebius_div_sq_tail_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2| ≤ (N : ℝ)⁻¹ := by
  have hNpos : 0 < N := hN
  have htsum : ∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 = 6 / Real.pi ^ 2 :=
    ArithmeticFunction.tsum_moebius_div_sq
  have hsplit := ArithmeticFunction.summable_moebius_div_sq.sum_add_tsum_nat_add (N + 1)
  have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hrange : (∑ d ∈ Finset.range (N + 1), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
    rw [hset, Finset.sum_insert (by simp)]
    simp
  rw [hrange, htsum] at hsplit
  have hdiff : ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2 =
      -∑' k : ℕ, (ArithmeticFunction.moebius (k + (N + 1)) : ℝ) /
        ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    linarith
  rw [hdiff, abs_neg]
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖(ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
    (summable_nat_add_iff (N + 1)).mpr ArithmeticFunction.summable_norm_moebius_div_sq
  have hbound : ‖∑' k : ℕ,
        (ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ ≤
      ∑' k : ℕ,
        ‖(ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
    norm_tsum_le_tsum_norm hnorm_sum
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  have htel : HasSum (fun k : ℕ ↦ ((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹)
      ((N : ℝ)⁻¹) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).mpr ?_
    · have hk1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
      have hk2 : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact sub_nonneg.mpr (inv_anti₀ hk1 hk2)
    · have hpart : ∀ m : ℕ,
          (∑ k ∈ Finset.range m, (((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹)) =
            (N : ℝ)⁻¹ - ((N + m : ℕ) : ℝ)⁻¹ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          simp only [Nat.cast_add, Nat.cast_one]
          ring
      simp_rw [hpart]
      have ht : Filter.Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa only [Nat.cast_add] using
          Filter.tendsto_atTop_add_const_left Filter.atTop (N : ℝ) tendsto_natCast_atTop_atTop
      have htend : Filter.Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ht
      simpa using tendsto_const_nhds.sub htend
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum htel.summable
  have hk_nonneg : (0 : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hk_nonneg]
  have hmu : |(ArithmeticFunction.moebius (k + (N + 1)) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k + (N + 1))
  have hden : ((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    have h1 : ((N + k : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + k ≤ k + (N + 1))
    have h2 : ((N + k + 1 : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + k + 1 ≤ k + (N + 1))
    nlinarith
  have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
  calc |(ArithmeticFunction.moebius (k + (N + 1)) : ℝ)| / ((k + (N + 1) : ℕ) : ℝ) ^ 2
      ≤ 1 / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hmu (by positivity)
    _ ≤ 1 / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos hpos1 hpos2) hden
    _ = ((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹ := by
        have ha : ((N + k : ℕ) : ℝ) ≠ 0 := hpos1.ne'
        have hb : ((N + k + 1 : ℕ) : ℝ) ≠ 0 := hpos2.ne'
        field_simp [ha, hb]
        push_cast
        ring

private lemma abs_sum_Icc_moebius_le (K : ℕ) :
    |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ)| ≤ K := by
  calc |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ Finset.Icc 1 K, |(ArithmeticFunction.moebius d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 K, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    _ = K := by simp

/-- Explicit $O(x^{3/2})$ error bound for partial sums of Euler's totient function via the
Dirichlet hyperbola method at $a = b = \sqrt{x}$:
`|(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ)) - 3 * x ^ 2 / Real.pi ^ 2|`
is bounded above by `(9 / 2) * x ^ ((3 : ℝ) / 2)` for all `1 ≤ x`. -/
theorem abs_sum_Icc_totient_sub_three_div_pi_sq_mul_sq_le {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ)) - 3 * x ^ 2 / Real.pi ^ 2| ≤
      (9 / 2) * x ^ ((3 : ℝ) / 2) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_one : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  set s : ℕ := ⌊Real.sqrt x⌋₊
  have hs_pos : 1 ≤ s := Nat.le_floor (by simpa using hsqrt_one)
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt x := Nat.floor_le hsqrt_pos.le
  have hsqrt_lt_s1 : Real.sqrt x < (s : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
  have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  have hrpow_three_halves : (Real.sqrt x) ^ 3 = x ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hx_mul_sqrt : x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
    calc x * Real.sqrt x = (Real.sqrt x * Real.sqrt x) * Real.sqrt x := by rw [hsqrt_sq]
      _ = (Real.sqrt x) ^ 3 := by ring
      _ = x ^ ((3 : ℝ) / 2) := hrpow_three_halves
  have hx_sq_div_sqrt : x ^ 2 / Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
    calc x ^ 2 / Real.sqrt x = (Real.sqrt x * Real.sqrt x) ^ 2 / Real.sqrt x := by
          rw [hsqrt_sq]
      _ = (Real.sqrt x) ^ 3 := by field_simp [hsqrt_pos.ne']
      _ = x ^ ((3 : ℝ) / 2) := hrpow_three_halves
  have hrpow_nonneg : 0 ≤ x ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hx_pos.le _
  let μR : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℤ)
  let idR : ArithmeticFunction ℝ := (ArithmeticFunction.id : ArithmeticFunction ℕ)
  have hhyp := sum_Icc_mul_eq_dirichletHyperbola_sqrt μR idR hx_pos
  have htot_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μR * idR) n :=
    Finset.sum_congr rfl fun n _ ↦ (moebius_mul_id_apply_real n).symm
  rw [htot_eq, hhyp]
  let T₁ : ℝ := ∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) *
    (((⌊x / (d : ℝ)⌋₊ : ℝ) * ((⌊x / (d : ℝ)⌋₊ : ℝ) + 1)) / 2)
  let T₂ : ℝ := ∑ m ∈ Finset.Icc 1 s, (m : ℝ) *
    ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ)
  let T₃ : ℝ := (∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ)) *
    ∑ m ∈ Finset.Icc 1 s, (m : ℝ)
  have hT₁ : (∑ d ∈ Finset.Icc 1 s, ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, μR d * idR m) = T₁ := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [μR, idR, ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.id_apply, ← Finset.mul_sum, sum_Icc_natCast_eq]
  have hT₂ : (∑ m ∈ Finset.Icc 1 s, ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, μR d * idR m) = T₂ := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [μR, idR, ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.id_apply, mul_comm, ← Finset.mul_sum]
  have hT₃ : (∑ d ∈ Finset.Icc 1 s, ∑ m ∈ Finset.Icc 1 s, μR d * idR m) = T₃ := by
    simp only [μR, idR, ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.id_apply, ← Finset.sum_mul_sum, T₃]
  rw [hT₁, hT₂, hT₃]
  let E₁ : ℝ := ∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) *
    (((⌊x / (d : ℝ)⌋₊ : ℝ) * ((⌊x / (d : ℝ)⌋₊ : ℝ) + 1)) / 2 - (x / (d : ℝ)) ^ 2 / 2)
  have hT₁_decomp : T₁ - 3 * x ^ 2 / Real.pi ^ 2 =
      (x ^ 2 / 2) * (∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2) + E₁ := by
    have hsum_sq : (x ^ 2 / 2) *
          ∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
        ∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) * ((x / (d : ℝ)) ^ 2 / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    have hcomb : (x ^ 2 / 2) *
          ∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 + E₁ = T₁ := by
      rw [hsum_sq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    calc T₁ - 3 * x ^ 2 / Real.pi ^ 2
        = ((x ^ 2 / 2) * ∑ d ∈ Finset.Icc 1 s,
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 + E₁) -
            3 * x ^ 2 / Real.pi ^ 2 := by rw [hcomb]
      _ = (x ^ 2 / 2) * (∑ d ∈ Finset.Icc 1 s,
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2) + E₁ := by
          ring
  set A : ℝ := (x ^ 2 / 2) *
    (∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2)
  have hdecomp : T₁ + T₂ - T₃ - 3 * x ^ 2 / Real.pi ^ 2 = A + E₁ + T₂ - T₃ := by
    linarith
  have hs1 : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : s + 1 ≤ 2 * s)
  have hs_inv_le : (s : ℝ)⁻¹ ≤ 2 / Real.sqrt x := by
    have hsqrt_le_2s : Real.sqrt x ≤ 2 * (s : ℝ) := hsqrt_lt_s1.le.trans hs1
    rw [le_div_iff₀ hsqrt_pos, inv_mul_le_iff₀ hs_posR]
    linarith
  have hbound_tail : |A| ≤ x ^ ((3 : ℝ) / 2) := by
    dsimp [A]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (x ^ 2 / 2) *
          |∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
            6 / Real.pi ^ 2|
        ≤ (x ^ 2 / 2) * (s : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (abs_sum_moebius_div_sq_tail_le hs_pos) (by positivity)
      _ ≤ (x ^ 2 / 2) * (2 / Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hs_inv_le (by positivity)
      _ = x ^ 2 / Real.sqrt x := by ring
      _ = x ^ ((3 : ℝ) / 2) := hx_sq_div_sqrt
  have hbound_E₁ : |E₁| ≤ (1 / 2) * x ^ ((3 : ℝ) / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 s, |(ArithmeticFunction.moebius d : ℝ) *
            (((⌊x / (d : ℝ)⌋₊ : ℝ) * ((⌊x / (d : ℝ)⌋₊ : ℝ) + 1)) / 2 - (x / (d : ℝ)) ^ 2 / 2)|
        ≤ ∑ _d ∈ Finset.Icc 1 s, x / 2 := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [abs_mul]
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hfl := abs_floor_mul_add_one_div_two_sub_sq_div_two_le
            (div_nonneg hx_pos.le hd_pos.le)
          have hdiv_le : (x / (d : ℝ)) / 2 ≤ x / 2 := by
            have hxd : x / (d : ℝ) ≤ x :=
              div_le_of_le_mul₀ hd_pos.le hx_pos.le (le_mul_of_one_le_right hx_pos.le hd_ge1)
            linarith
          calc |(ArithmeticFunction.moebius d : ℝ)| *
                |((⌊x / (d : ℝ)⌋₊ : ℝ) * ((⌊x / (d : ℝ)⌋₊ : ℝ) + 1)) / 2 -
                  (x / (d : ℝ)) ^ 2 / 2|
              ≤ 1 * ((x / (d : ℝ)) / 2) := mul_le_mul hmu hfl (abs_nonneg _) zero_le_one
            _ = (x / (d : ℝ)) / 2 := one_mul _
            _ ≤ x / 2 := hdiv_le
      _ = (s : ℝ) * (x / 2) := by simp
      _ ≤ Real.sqrt x * (x / 2) := mul_le_mul_of_nonneg_right hs_le_sqrt (by positivity)
      _ = (1 / 2) * (x * Real.sqrt x) := by ring
      _ = (1 / 2) * x ^ ((3 : ℝ) / 2) := by rw [hx_mul_sqrt]
  have hbound_T₂ : |T₂| ≤ x ^ ((3 : ℝ) / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.Icc 1 s, |(m : ℝ) *
            ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ)|
        ≤ ∑ _m ∈ Finset.Icc 1 s, x := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hmu_sum : |∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ)| ≤
              x / (m : ℝ) := by
            calc |∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ)|
                ≤ (⌊x / (m : ℝ)⌋₊ : ℝ) := abs_sum_Icc_moebius_le _
              _ ≤ x / (m : ℝ) := Nat.floor_le (div_nonneg hx_pos.le hm_pos.le)
          calc (m : ℝ) * |∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ)|
              ≤ (m : ℝ) * (x / (m : ℝ)) := mul_le_mul_of_nonneg_left hmu_sum hm_pos.le
            _ = x := mul_div_cancel₀ x hm_pos.ne'
      _ = (s : ℝ) * x := by simp
      _ ≤ Real.sqrt x * x := mul_le_mul_of_nonneg_right hs_le_sqrt hx_pos.le
      _ = x * Real.sqrt x := by ring
      _ = x ^ ((3 : ℝ) / 2) := hx_mul_sqrt
  have hbound_T₃ : |T₃| ≤ x ^ ((3 : ℝ) / 2) := by
    have htri_nonneg : 0 ≤ (s : ℝ) * ((s : ℝ) + 1) / 2 := by positivity
    rw [abs_mul, sum_Icc_natCast_eq, abs_of_nonneg htri_nonneg]
    have hmu_s : |∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ)| ≤ (s : ℝ) :=
      abs_sum_Icc_moebius_le s
    have htri_s : (s : ℝ) * ((s : ℝ) + 1) / 2 ≤ (s : ℝ) ^ 2 := by nlinarith
    calc |∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ)| *
          ((s : ℝ) * ((s : ℝ) + 1) / 2)
        ≤ (s : ℝ) * (s : ℝ) ^ 2 :=
          mul_le_mul hmu_s htri_s htri_nonneg (Nat.cast_nonneg _)
      _ = (s : ℝ) ^ 3 := by ring
      _ ≤ (Real.sqrt x) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_sqrt 3
      _ = x ^ ((3 : ℝ) / 2) := hrpow_three_halves
  rw [hdecomp]
  have htri1 : |A + E₁ + T₂ - T₃| ≤ |A + E₁ + T₂| + |T₃| := by
    simpa using abs_sub_le (A + E₁ + T₂) 0 T₃
  have htri2 : |A + E₁ + T₂| ≤ |A + E₁| + |T₂| := abs_add_le _ _
  have htri3 : |A + E₁| ≤ |A| + |E₁| := abs_add_le _ _
  linarith

/-- Existential $O(x^{3/2})$ error bound for partial sums of Euler's totient function for all
`1 < x`. -/
theorem exists_abs_sum_Icc_totient_sub_le_rpow :
    ∃ C > 0, ∀ x : ℝ, 1 < x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ)) - 3 * x ^ 2 / Real.pi ^ 2| ≤
        C * x ^ ((3 : ℝ) / 2) :=
  ⟨9 / 2, by norm_num, fun _ hx ↦ abs_sum_Icc_totient_sub_three_div_pi_sq_mul_sq_le hx.le⟩

/-- Asymptotic big-$O$ bound
`(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, φ n) - 3 * x ^ 2 / π ^ 2 = O(x ^ (3 / 2))` as `x → ∞`. -/
theorem isBigO_sum_Icc_totient_sub_rpow :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ)) - 3 * x ^ 2 / Real.pi ^ 2)
      =O[Filter.atTop] fun x : ℝ ↦ x ^ ((3 : ℝ) / 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨9 / 2, Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
  have hrpow_nonneg : 0 ≤ x ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg]
  exact abs_sum_Icc_totient_sub_three_div_pi_sq_mul_sq_le hx

end TotientHyperbolaBound

section CoprimeLattice

/-- Exact count of coprime lattice pairs `(a, b) ∈ [1, N] × [1, N]` for `1 ≤ N`:
`((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ Nat.Coprime p.1 p.2).card =
  1 + 2 * ∑ b ∈ Finset.Icc 2 N, b.totient`. -/
theorem card_coprime_Icc_prod_Icc {N : ℕ} (hN : 1 ≤ N) :
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ Nat.Coprime p.1 p.2).card =
      1 + 2 * ∑ b ∈ Finset.Icc 2 N, b.totient := by
  let S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ Nat.Coprime p.1 p.2
  let D := S.filter fun p ↦ p.1 = p.2
  let U := S.filter fun p ↦ p.1 < p.2
  let L := S.filter fun p ↦ p.2 < p.1
  have hD_eq : D = {(1, 1)} := by
    ext ⟨a, b⟩
    simp only [D, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hcop⟩, rfl⟩
      have ha : a = 1 := (Nat.coprime_self a).mp hcop
      exact ⟨ha, ha⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨⟨⟨le_rfl, hN⟩, ⟨le_rfl, hN⟩⟩, Nat.coprime_one_left 1⟩, rfl⟩
  have hD : D.card = 1 := by rw [hD_eq, Finset.card_singleton]
  have hU : U.card = ∑ b ∈ Finset.Icc 2 N, b.totient := by
    have hbij : U.card =
        ((Finset.Icc 2 N).sigma fun b ↦ (Finset.range b).filter b.Coprime).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        simp only [U, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_sigma, Finset.mem_range] at hp ⊢
        rcases hp with ⟨⟨⟨⟨ha1, _⟩, ⟨_, hbN⟩⟩, hcop⟩, hab⟩
        exact ⟨⟨by omega, hbN⟩, hab, hcop.symm⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (by simpa using (Sigma.ext_iff.mp h).2) (congrArg Sigma.fst h)
      · rintro ⟨b, a⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range,
          U, S, Finset.mem_product] at hq ⊢
        rcases hq with ⟨⟨hb2, hbN⟩, hab, hcop⟩
        have ha0 : a ≠ 0 := by
          rintro rfl
          simp only [Nat.coprime_zero_right] at hcop
          omega
        exact ⟨(a, b), ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, hbN⟩⟩, hcop.symm⟩, hab⟩, rfl⟩
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Nat.totient_eq_card_coprime]
  have hL : L.card = U.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [L, U, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      rcases hp with ⟨⟨⟨ha, hb⟩, hcop⟩, hba⟩
      exact ⟨⟨⟨hb, ha⟩, hcop.symm⟩, hba⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      simp only [U, L, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨⟨ha, hb⟩, hcop⟩, hab⟩
      exact ⟨p.swap, ⟨⟨⟨hb, ha⟩, hcop.symm⟩, hab⟩, Prod.swap_swap p⟩
  have hdisj_UL : Disjoint U L :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ Nat.lt_asymm h1 h2
  have hdisj_D : Disjoint D (U ∪ L) :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega,
       Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega⟩
  have hunion : S = D ∪ (U ∪ L) := by
    ext p
    by_cases hpS : p ∈ S <;> simp [D, U, L, hpS]; omega
  change S.card = 1 + 2 * ∑ b ∈ Finset.Icc 2 N, b.totient
  rw [hunion, Finset.card_union_of_disjoint hdisj_D, Finset.card_union_of_disjoint hdisj_UL,
    hD, hL, hU]
  ring

/-- Signed integer identity relating the coprime lattice count on `[1, N] × [1, N]` to
`∑ b ∈ Finset.Icc 1 N, (b.totient : ℤ)` for `1 ≤ N`. -/
theorem cast_card_coprime_Icc_prod_Icc_int {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ Nat.Coprime p.1 p.2).card : ℤ) =
      2 * (∑ b ∈ Finset.Icc 1 N, (b.totient : ℤ)) - 1 := by
  have hcard := congrArg (Nat.cast : ℕ → ℤ) (card_coprime_Icc_prod_Icc hN)
  push_cast at hcard
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext b
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsum : ∑ b ∈ Finset.Icc 1 N, (b.totient : ℤ) =
      1 + ∑ b ∈ Finset.Icc 2 N, (b.totient : ℤ) := by
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  linarith

/-- Quantitative $O(N^{3/2})$ error bound for the number of coprime lattice pairs in
`[1, N] × [1, N]`. -/
theorem exists_abs_card_coprime_Icc_prod_Icc_sub_le :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      |(((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) -
          6 / Real.pi ^ 2 * (N : ℝ) ^ 2| ≤ C * (N : ℝ) ^ ((3 : ℝ) / 2) := by
  refine ⟨10, by norm_num, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hint := congrArg (Int.cast : ℤ → ℝ) (cast_card_coprime_Icc_prod_Icc_int hN)
  push_cast at hint
  have htot := abs_sum_Icc_totient_sub_three_div_pi_sq_mul_sq_le hN1
  rw [Nat.floor_natCast] at htot
  have hdiff : (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) - 6 / Real.pi ^ 2 * (N : ℝ) ^ 2 =
      2 * ((∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ)) -
        3 * (N : ℝ) ^ 2 / Real.pi ^ 2) + (-1) := by
    rw [hint]
    ring
  have hone_le : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow hN1 (by norm_num)
  calc |(((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) - 6 / Real.pi ^ 2 * (N : ℝ) ^ 2|
      = |2 * ((∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ)) -
          3 * (N : ℝ) ^ 2 / Real.pi ^ 2) + (-1)| := by rw [hdiff]
    _ ≤ |2 * ((∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ)) -
          3 * (N : ℝ) ^ 2 / Real.pi ^ 2)| + |(-1 : ℝ)| := abs_add_le _ _
    _ = 2 * |(∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ)) -
          3 * (N : ℝ) ^ 2 / Real.pi ^ 2| + 1 := by
        rw [abs_mul, abs_of_pos (by norm_num), abs_neg, abs_one]
    _ ≤ 2 * ((9 / 2) * (N : ℝ) ^ ((3 : ℝ) / 2)) + 1 := by linarith
    _ ≤ 9 * (N : ℝ) ^ ((3 : ℝ) / 2) + (N : ℝ) ^ ((3 : ℝ) / 2) := by linarith
    _ = 10 * (N : ℝ) ^ ((3 : ℝ) / 2) := by ring

/-- Limiting coprimality density: the fraction of coprime pairs in `[1, N] × [1, N]` converges
to `6 / π ^ 2` as `N → ∞`. -/
theorem tendsto_card_coprime_Icc_prod_Icc_div_sq :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) /
          (N : ℝ) ^ 2)
      Filter.atTop (nhds (6 / Real.pi ^ 2)) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_card_coprime_Icc_prod_Icc_sub_le
  have hg : Filter.Tendsto (fun N : ℕ ↦ C * (Real.sqrt N)⁻¹) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hg
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsqrt_sq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := hN2_pos.ne'
  rw [Real.norm_eq_abs]
  have hdiv : (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) / (N : ℝ) ^ 2 - 6 / Real.pi ^ 2 =
      ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) - 6 / Real.pi ^ 2 * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
    field_simp [hN2]
  rw [hdiv, abs_div, abs_of_pos hN2_pos]
  have hb := hbound N hN
  have hrpow_eq : (N : ℝ) ^ ((3 : ℝ) / 2) / (N : ℝ) ^ 2 = (Real.sqrt N)⁻¹ := by
    have hr3 : (N : ℝ) ^ ((3 : ℝ) / 2) = (Real.sqrt N) ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    have hn2 : (N : ℝ) ^ 2 = (Real.sqrt N) ^ 4 := by
      calc (N : ℝ) ^ 2 = (Real.sqrt N * Real.sqrt N) ^ 2 := by rw [hsqrt_sq]
        _ = (Real.sqrt N) ^ 4 := by ring
    rw [hr3, hn2]
    field_simp [hsqrt_pos.ne']
  calc |(((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) - 6 / Real.pi ^ 2 * (N : ℝ) ^ 2| / (N : ℝ) ^ 2
      ≤ (C * (N : ℝ) ^ ((3 : ℝ) / 2)) / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hb (by positivity)
    _ = C * ((N : ℝ) ^ ((3 : ℝ) / 2) / (N : ℝ) ^ 2) := by ring
    _ = C * (Real.sqrt N)⁻¹ := by rw [hrpow_eq]

/-- Asymptotic big-$O$ bound for coprime lattice pairs in `[1, N] × [1, N]` as `N → ∞`. -/
theorem isBigO_card_coprime_Icc_prod_Icc_sub_rpow :
    (fun N : ℕ ↦
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) -
        6 / Real.pi ^ 2 * (N : ℝ) ^ 2)
      =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_card_coprime_Icc_prod_Icc_sub_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  have hrpow_nonneg : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg]
  exact hbound N hN

end CoprimeLattice

section Witnesses

/-- Concrete benchmark evaluation: the hyperbola region under `d * m ≤ 6` contains `14` pairs. -/
theorem hyperbolaRegion_six :
    (hyperbolaRegion 6).card = 14 := by
  have h : hyperbolaRegion (6 : ℝ) =
      (Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter fun p ↦ p.1 * p.2 ≤ 6 := by
    simpa using hyperbolaRegion_natCast 6
  rw [h]
  decide

/-- Concrete benchmark evaluation: `[1, 4] × [1, 4]` contains `11` coprime lattice pairs. -/
theorem card_coprime_Icc_prod_Icc_four :
    ((Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).filter fun p ↦ Nat.Coprime p.1 p.2).card = 11 := by
  decide

/-- Sharpness witness for `1 ≤ N` in `PaperLib.ArithmeticFunction.card_coprime_Icc_prod_Icc`: at
`N = 0`, the coprime lattice count is `0` while `1 + 2 * ∑ b ∈ Finset.Icc 2 0, b.totient = 1`. -/
theorem not_card_coprime_Icc_prod_Icc_at_zero :
    ((Finset.Icc 1 0 ×ˢ Finset.Icc 1 0).filter fun p ↦ Nat.Coprime p.1 p.2).card ≠
      1 + 2 * ∑ b ∈ Finset.Icc 2 0, b.totient := by
  decide

end Witnesses

end PaperLib.ArithmeticFunction
