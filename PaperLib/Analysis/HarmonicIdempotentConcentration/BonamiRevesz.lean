module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.TaylorIdempotent

import PaperLib.Analysis.HarmonicIdempotentConcentration.BonamiReveszProof
import TauCeti.Analysis.Fourier.AddCircle

/-!
# The Bonami–Révész Peaking Gap-Idempotent Theorem and Torus Concentration

This module formalizes the Bonami–Révész peaking gap-idempotent theorem on `UnitAddCircle`
($\mathbb{T} = \mathbb{R}/\mathbb{Z}$), proves sharp unconditional obstructions and base-case
identities under standard Lean axioms, and derives torus arc lifting and product-dilation
consequences:
1. **Peaking gap-idempotent formulation** (`AddCircle.HasGapPeakingAt`): local $(1 - \varepsilon)$
   $L^p([0, 1])$ concentration of Taylor idempotents $T_H$ with arbitrarily large frequency gaps on
   arbitrary high-density measurable subsets of $[\alpha - \delta, \alpha + \delta]$.
2. **Singleton base case and $L^2$ Parseval gap obstruction**
   (`AddCircle.integral_Icc_taylorIdempotent_singleton_eq`,
   `AddCircle.integral_Icc_taylorIdempotent_sq_le_of_hasFreqGapsGt`,
   `AddCircle.not_hasGapPeakingAt_two`): singleton Taylor idempotents have exact uniform
   $2\delta$-proportional local $L^p$ mass, and any frequency-gap Taylor idempotent with gaps
   $> N$ satisfies $\int_{[\alpha - \delta, \alpha + \delta]} \|T_H(\bar{x})\|^2\,dx \le
   \bigl(4\delta + \frac{4}{\pi^2 \delta (N + 1)^2}\bigr) \int_0^1 \|T_H(\bar{x})\|^2\,dx$,
   refuting `AddCircle.HasGapPeakingAt 2 α` for every $\alpha \in \mathbb{R}$.
3. **Cosine-majorant $2/3$ obstruction and even-exponent failure at $\alpha = 1/2$**
   (`AddCircle.integral_half_sub_add_le_two_thirds_of_re_fourierCoeff_nonneg`,
   `AddCircle.integral_half_sub_add_taylorIdempotent_pow_two_mul_le`,
   `AddCircle.not_hasGapPeakingAt_half_two_mul`): for every $m \ge 1$, $H \subset \mathbb{N}$, and
   $\delta \le 1/6$, $\int_{[1/2 - \delta, 1/2 + \delta]} \|T_H(\bar{x})\|^{2m}\,dx \le
   \frac{2}{3} \int_0^1 \|T_H(\bar{x})\|^{2m}\,dx$, refuting `HasGapPeakingAt (2 * m) (1 / 2)`.
4. **Torus arc lifting and product-dilation assembly**
   (`AddCircle.HasGapPeakingAt.exists_torus_arc_peaking_half`,
   `AddCircle.HasGapPeakingAt.exists_torus_peaking_half`,
   `AddCircle.HasGapPeakingAt.exists_product_taylorIdempotent`) and the Bonami–Révész peaking
   theorem (`AddCircle.bonamiRevesz_peaking_idempotent`) with its specializations.

## Main declarations

- `AddCircle.HasGapPeakingAt`, `AddCircle.hasGapPeakingAt_iff`, `AddCircle.HasGapPeakingAt.pos`,
  `AddCircle.not_hasGapPeakingAt_of_nonpos`: peaking gap-idempotent property and positivity.
- `AddCircle.integral_Icc_taylorIdempotent_singleton_eq`,
  `AddCircle.integral_Icc_taylorIdempotent_sq_le_of_hasFreqGapsGt`,
  `AddCircle.not_hasGapPeakingAt_two`: proved under standard Lean axioms, singleton $L^p$
  identity, $L^2$ triangle-tent
  Parseval gap obstruction, and impossibility at $p = 2$ for every center $\alpha \in \mathbb{R}$.
- `AddCircle.integral_half_sub_add_le_two_thirds_of_re_fourierCoeff_nonneg`,
  `AddCircle.integral_half_sub_add_taylorIdempotent_pow_two_mul_le`,
  `AddCircle.not_hasGapPeakingAt_half_two_mul`: unconditional $2/3$ cosine-envelope obstruction
  and impossibility at $(2m, 1/2)$ for $m \ge 1$.
- `AddCircle.HasGapPeakingAt.exists_torus_arc_peaking_half`,
  `AddCircle.HasGapPeakingAt.exists_torus_peaking_half`,
  `AddCircle.HasGapPeakingAt.exists_product_taylorIdempotent`: proved under standard Lean axioms,
  conditional torus arc
  concentration and product-dilation assembly.
- `AddCircle.bonamiRevesz_peaking_idempotent`, `AddCircle.hasGapPeakingAt_zero`,
  `AddCircle.hasGapPeakingAt_half`, `AddCircle.hasGapPeakingAt_one_zero`,
  `AddCircle.hasGapPeakingAt_one_half`, `AddCircle.exists_torus_arc_peaking_half`,
  `AddCircle.exists_torus_peaking_half`, `AddCircle.exists_product_taylorIdempotent_zero`,
  `AddCircle.exists_product_taylorIdempotent_half`: Bonami–Révész peaking gap-idempotent theorem
  and its specializations.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AddCircle

/-! ### Part 1: Peaking Gap-Idempotent Property -/

section GapPeakingDefs

/-- **Peaking gap-idempotent property** at exponent $p \in \mathbb{R}$ and center
$\alpha \in \mathbb{R}$: $p > 0$, and for every $\varepsilon > 0$ there exist $\delta_0 > 0$ and
$\eta > 0$ such that for all $0 < \delta < \delta_0$, every gap threshold $N \in \mathbb{N}$, and
every Lebesgue measurable set $E \subseteq \mathbb{R}$ satisfying
$|E \cap [\alpha - \delta, \alpha + \delta]| > 2 (1 - \eta) \delta$, there exists a nonempty finite
set $H \subset \mathbb{N}$ with `AddCircle.HasFreqGapsGt N H` such that
$\int_{E \cap [\alpha - \delta, \alpha + \delta]} \|T_H(\bar{x})\|^p\,dx >
(1 - \varepsilon) \int_0^1 \|T_H(\bar{x})\|^p\,dx$. -/
def HasGapPeakingAt (p α : ℝ) : Prop :=
  0 < p ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ₀ > 0, ∃ η > 0,
        ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
          ∀ (N : ℕ) ⦃E : Set ℝ⦄, MeasurableSet E →
            ENNReal.ofReal (2 * (1 - η) * δ) <
              volume (E ∩ Set.Icc (α - δ) (α + δ)) →
            ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
              (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
                ∫ x in E ∩ Set.Icc (α - δ) (α + δ),
                  ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p

/-- Definitional characterization of `AddCircle.HasGapPeakingAt`. -/
@[simp, grind =]
theorem hasGapPeakingAt_iff (p α : ℝ) :
    HasGapPeakingAt p α ↔
      0 < p ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε →
          ∃ δ₀ > 0, ∃ η > 0,
            ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
              ∀ (N : ℕ) ⦃E : Set ℝ⦄, MeasurableSet E →
                ENNReal.ofReal (2 * (1 - η) * δ) <
                  volume (E ∩ Set.Icc (α - δ) (α + δ)) →
                ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
                  (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
                    ∫ x in E ∩ Set.Icc (α - δ) (α + δ),
                      ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p :=
  Iff.rfl

/-- Every exponent satisfying `AddCircle.HasGapPeakingAt` is strictly positive. -/
theorem HasGapPeakingAt.pos {p α : ℝ} (h : HasGapPeakingAt p α) : 0 < p :=
  h.1

/-- No non-positive exponent $p \le 0$ satisfies `AddCircle.HasGapPeakingAt`. -/
theorem not_hasGapPeakingAt_of_nonpos {p : ℝ} (hp : p ≤ 0) (α : ℝ) :
    ¬ HasGapPeakingAt p α :=
  fun h ↦ not_lt_of_ge hp h.pos

end GapPeakingDefs

/-! ### Part 2: Singleton Base Case and $L^2$ Parseval Gap Obstruction -/

section L2ParsevalObstruction

/-- **Singleton base case**: for every frequency $a \in \mathbb{N}$, exponent $p \in \mathbb{R}$,
center $\alpha \in \mathbb{R}$, and half-width $\delta \ge 0$, the singleton Taylor idempotent
$T_{\{a\}}(x) = e_a(x)$ has constant unit modulus and hence exact proportional local $L^p$ mass
$\int_{[\alpha - \delta, \alpha + \delta]} \|T_{\{a\}}(\bar{x})\|^p\,dx =
2\delta \int_0^1 \|T_{\{a\}}(\bar{x})\|^p\,dx$. -/
theorem integral_Icc_taylorIdempotent_singleton_eq (a : ℕ) (p α : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ x in Set.Icc (α - δ) (α + δ), ‖taylorIdempotent {a} (x : UnitAddCircle)‖ ^ p) =
      2 * δ * ∫ x in (0 : ℝ)..1, ‖taylorIdempotent {a} (x : UnitAddCircle)‖ ^ p := by
  have hnorm : ∀ x : ℝ, ‖taylorIdempotent {a} (x : UnitAddCircle)‖ ^ p = 1 := fun x ↦ by
    rw [taylorIdempotent_apply, Finset.sum_singleton, fourier_apply, Circle.norm_coe,
      Real.one_rpow]
  simp_rw [hnorm]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le (by linarith),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

private lemma sum_range_inv_sq_le_two (r : ℕ) :
    ∑ i ∈ Finset.range r, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases r with _ | r
  · simp
  · suffices h : ∀ k : ℕ,
        ∑ i ∈ Finset.range (k + 1), (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 - ((k + 1 : ℕ) : ℝ)⁻¹ by
      have hpos : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith [h r]
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hstep : (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          ((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹ := by
        have hdiff : ((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹ =
            (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))⁻¹ := by
          field_simp
          push_cast
          ring
        rw [hdiff]
        refine inv_anti₀ (mul_pos h1 h2) ?_
        push_cast
        nlinarith
      linarith

private lemma sum_inv_sq_le_two_div_of_linear_gap {N r : ℕ} {h : ℕ} {g : Fin r → ℕ}
    (hg : ∀ i : Fin r, ((i.1 + 1 : ℕ) : ℝ) * ((N : ℝ) + 1) ≤ |(h : ℝ) - (g i : ℝ)|) :
    ∑ i : Fin r, ((((h : ℤ) - (g i : ℤ) : ℤ) : ℝ) ^ 2)⁻¹ ≤ 2 / (((N : ℝ) + 1) ^ 2) := by
  have hterm : ∀ i : Fin r,
      ((((h : ℤ) - (g i : ℤ) : ℤ) : ℝ) ^ 2)⁻¹ ≤
        (((i.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ / (((N : ℝ) + 1) ^ 2) := fun i ↦ by
    have hsq : (((i.1 + 1 : ℕ) : ℝ) ^ 2) * (((N : ℝ) + 1) ^ 2) ≤
        (((h : ℤ) - (g i : ℤ) : ℤ) : ℝ) ^ 2 := by
      have hpos : 0 ≤ ((i.1 + 1 : ℕ) : ℝ) * ((N : ℝ) + 1) := by positivity
      have hsq' : (((i.1 + 1 : ℕ) : ℝ) * ((N : ℝ) + 1)) ^ 2 ≤ |(h : ℝ) - (g i : ℝ)| ^ 2 :=
        pow_le_pow_left₀ hpos (hg i) 2
      rw [sq_abs] at hsq'
      have hring : (((h : ℤ) - (g i : ℤ) : ℤ) : ℝ) ^ 2 = ((h : ℝ) - (g i : ℝ)) ^ 2 := by
        push_cast
        ring
      rw [hring]
      linarith [mul_pow ((i.1 + 1 : ℕ) : ℝ) ((N : ℝ) + 1) 2]
    have hpos_lhs : (0 : ℝ) < (((i.1 + 1 : ℕ) : ℝ) ^ 2) * (((N : ℝ) + 1) ^ 2) := by positivity
    calc ((((h : ℤ) - (g i : ℤ) : ℤ) : ℝ) ^ 2)⁻¹
      _ ≤ ((((i.1 + 1 : ℕ) : ℝ) ^ 2) * (((N : ℝ) + 1) ^ 2))⁻¹ := inv_anti₀ hpos_lhs hsq
      _ = (((i.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ / (((N : ℝ) + 1) ^ 2) := by rw [mul_inv, div_eq_mul_inv]
  calc ∑ i : Fin r, ((((h : ℤ) - (g i : ℤ) : ℤ) : ℝ) ^ 2)⁻¹
    _ ≤ ∑ i : Fin r, (((i.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ / (((N : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i ∈ Finset.range r, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) / (((N : ℝ) + 1) ^ 2) := by
        rw [← Finset.sum_div,
          Fin.sum_univ_eq_sum_range (f := fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹)]
    _ ≤ 2 / (((N : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_right (sum_range_inv_sq_le_two r) (by positivity)

private lemma sum_eq_sum_orderEmbOfFin {S : Finset ℕ} (F : ℕ → ℝ) :
    ∑ x ∈ S, F x = ∑ i : Fin S.card, F (S.orderEmbOfFin rfl i) := by
  let e := S.orderEmbOfFin rfl
  have hmap : Finset.univ.map e.toEmbedding = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl i
    · intro hx
      have hx' : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      exact hx'
  nth_rw 1 [← hmap]
  rw [Finset.sum_map]
  rfl

private lemma sum_erase_inv_sq_le_of_hasFreqGapsGt {N : ℕ} {H : Finset ℕ}
    (hgap : HasFreqGapsGt N H) {h : ℕ} (hh : h ∈ H) :
    ∑ h' ∈ H.erase h, ((((h : ℤ) - (h' : ℤ) : ℤ) : ℝ) ^ 2)⁻¹ ≤
      4 / (((N : ℝ) + 1) ^ 2) := by
  let H_gt : Finset ℕ := H.filter (h < ·)
  let H_lt : Finset ℕ := H.filter (· < h)
  have hsplit : H.erase h = H_gt ∪ H_lt := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, H_gt, H_lt]
    constructor
    · rintro ⟨hne, hxH⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hxH, hlt⟩
      · exact Or.inl ⟨hxH, hgt⟩
    · rintro (⟨hxH, hgt⟩ | ⟨hxH, hlt⟩)
      · exact ⟨ne_of_gt hgt, hxH⟩
      · exact ⟨ne_of_lt hlt, hxH⟩
  have hdisj : Disjoint H_gt H_lt := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, H_gt, H_lt] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hgt_bound : ∑ h' ∈ H_gt, ((((h : ℤ) - (h' : ℤ) : ℤ) : ℝ) ^ 2)⁻¹ ≤
      2 / (((N : ℝ) + 1) ^ 2) := by
    rw [sum_eq_sum_orderEmbOfFin]
    let e := H_gt.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin H_gt.card, e i ∈ H ∧ h < e i := fun i ↦ by
      have hi : e i ∈ H_gt := Finset.orderEmbOfFin_mem H_gt rfl i
      simpa only [Finset.mem_filter, H_gt] using hi
    have hstep : ∀ (n : ℕ) (hn : n < H_gt.card), h + (n + 1) * (N + 1) ≤ e ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn
        have ⟨hmem, hlt⟩ := he_mem ⟨0, hn⟩
        have hg := hgap h hh (e ⟨0, hn⟩) hmem hlt
        omega
      | succ n ih =>
        intro hn
        have hn' : n < H_gt.card := Nat.lt_of_succ_lt hn
        have hprev := ih hn'
        have hlt : e ⟨n, hn'⟩ < e ⟨n + 1, hn⟩ := e.strictMono (by exact Nat.lt_succ_self n)
        have hg := hgap (e ⟨n, hn'⟩) (he_mem ⟨n, hn'⟩).1 (e ⟨n + 1, hn⟩) (he_mem ⟨n + 1, hn⟩).1 hlt
        nlinarith
    refine sum_inv_sq_le_two_div_of_linear_gap (g := fun i ↦ e i) fun i ↦ ?_
    have hle_i : h + (i.1 + 1) * (N + 1) ≤ e i := hstep i.1 i.2
    have hcast : ((h + (i.1 + 1) * (N + 1) : ℕ) : ℝ) ≤ (e i : ℝ) := by exact_mod_cast hle_i
    have hsub : ((i.1 + 1 : ℕ) : ℝ) * ((N : ℝ) + 1) ≤ (e i : ℝ) - (h : ℝ) := by
      push_cast at hcast ⊢
      linarith
    have hnn : 0 ≤ (e i : ℝ) - (h : ℝ) := le_trans (by positivity) hsub
    rw [abs_sub_comm, abs_of_nonneg hnn]
    exact hsub
  have hlt_bound : ∑ h' ∈ H_lt, ((((h : ℤ) - (h' : ℤ) : ℤ) : ℝ) ^ 2)⁻¹ ≤
      2 / (((N : ℝ) + 1) ^ 2) := by
    rw [sum_eq_sum_orderEmbOfFin]
    let e := H_lt.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin H_lt.card, e i ∈ H ∧ e i < h := fun i ↦ by
      have hi : e i ∈ H_lt := Finset.orderEmbOfFin_mem H_lt rfl i
      simpa only [Finset.mem_filter, H_lt] using hi
    have hstep : ∀ (n : ℕ) (hn : n < H_lt.card),
        e (Fin.rev ⟨n, hn⟩) + (n + 1) * (N + 1) ≤ h := by
      intro n
      induction n with
      | zero =>
        intro hn
        have ⟨hmem, hlt⟩ := he_mem (Fin.rev ⟨0, hn⟩)
        have hg := hgap (e (Fin.rev ⟨0, hn⟩)) hmem h hh hlt
        omega
      | succ n ih =>
        intro hn
        have hn' : n < H_lt.card := Nat.lt_of_succ_lt hn
        have hprev := ih hn'
        have hlt_idx : Fin.rev ⟨n + 1, hn⟩ < Fin.rev ⟨n, hn'⟩ := by
          simp only [Fin.lt_def, Fin.val_rev]
          omega
        have hlt : e (Fin.rev ⟨n + 1, hn⟩) < e (Fin.rev ⟨n, hn'⟩) := e.strictMono hlt_idx
        have hg := hgap (e (Fin.rev ⟨n + 1, hn⟩)) (he_mem _).1
          (e (Fin.rev ⟨n, hn'⟩)) (he_mem _).1 hlt
        nlinarith
    have hrev_sum : (∑ i : Fin H_lt.card, ((((h : ℤ) - (e i : ℤ) : ℤ) : ℝ) ^ 2)⁻¹) =
        ∑ i : Fin H_lt.card, ((((h : ℤ) - (e (Fin.rev i) : ℤ) : ℤ) : ℝ) ^ 2)⁻¹ :=
      (Equiv.sum_comp Fin.revPerm fun i ↦ ((((h : ℤ) - (e i : ℤ) : ℤ) : ℝ) ^ 2)⁻¹).symm
    change ∑ i : Fin H_lt.card, ((((h : ℤ) - (e i : ℤ) : ℤ) : ℝ) ^ 2)⁻¹ ≤ _
    rw [hrev_sum]
    refine sum_inv_sq_le_two_div_of_linear_gap (g := fun i ↦ e (Fin.rev i)) fun i ↦ ?_
    have hle_i : e (Fin.rev i) + (i.1 + 1) * (N + 1) ≤ h := hstep i.1 i.2
    have hcast : ((e (Fin.rev i) + (i.1 + 1) * (N + 1) : ℕ) : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast hle_i
    have hsub : ((i.1 + 1 : ℕ) : ℝ) * ((N : ℝ) + 1) ≤ (h : ℝ) - (e (Fin.rev i) : ℝ) := by
      push_cast at hcast ⊢
      linarith
    have hnn : 0 ≤ (h : ℝ) - (e (Fin.rev i) : ℝ) := le_trans (by positivity) hsub
    rw [abs_of_nonneg hnn]
    exact hsub
  have hsum4 : 2 / (((N : ℝ) + 1) ^ 2) + 2 / (((N : ℝ) + 1) ^ 2) = 4 / (((N : ℝ) + 1) ^ 2) := by
    ring
  linarith

private lemma integral_tent_cos {L : ℝ} (hL : 0 < L) (k : ℤ) :
    (∫ y in (-L)..L, (1 - |y| / L) * Real.cos (2 * Real.pi * (k : ℝ) * y)) =
      if k = 0 then L
      else (1 - Real.cos (2 * Real.pi * (k : ℝ) * L)) /
        (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * L) := by
  have hcont : Continuous fun y : ℝ ↦ (1 - |y| / L) * Real.cos (2 * Real.pi * (k : ℝ) * y) := by
    fun_prop
  have heven : (∫ y in (-L)..L, (1 - |y| / L) * Real.cos (2 * Real.pi * (k : ℝ) * y)) =
      2 * ∫ y in (0 : ℝ)..L, (1 - y / L) * Real.cos (2 * Real.pi * (k : ℝ) * y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-L) 0) (hcont.intervalIntegrable 0 L)]
    have hleft : (∫ y in (-L)..0, (1 - |y| / L) * Real.cos (2 * Real.pi * (k : ℝ) * y)) =
        ∫ y in (0 : ℝ)..L, (1 - |y| / L) * Real.cos (2 * Real.pi * (k : ℝ) * y) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun y : ℝ ↦ (1 - |y| / L) * Real.cos (2 * Real.pi * (k : ℝ) * y)) (a := 0) (b := L)
      rw [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [abs_neg, mul_neg, Real.cos_neg]
    rw [hleft, ← two_mul]
    congr 1
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hL.le] at hy
    rw [abs_of_nonneg hy.1]
  rw [heven]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    let F : ℝ → ℝ := fun y ↦ y - y ^ 2 / (2 * L)
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F (1 - y / L) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * L)) (2 * y / (2 * L)) y := by
        simpa using (hasDerivAt_pow 2 y).div_const (2 * L)
      have hsub := h1.sub h2
      convert hsub using 1
      field_simp [hL.ne']
    have hint : IntervalIntegrable (fun y : ℝ ↦ 1 - y / L) volume 0 L :=
      (by fun_prop : Continuous fun y : ℝ ↦ 1 - y / L).intervalIntegrable 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    field_simp [hL.ne']
    ring
  · set ω : ℝ := 2 * Real.pi * (k : ℝ)
    have hω : ω ≠ 0 := by
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk'
    let F : ℝ → ℝ := fun y ↦
      (1 - y / L) * (Real.sin (ω * y) / ω) - Real.cos (ω * y) / (ω ^ 2 * L)
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt F ((1 - y / L) * Real.cos (ω * y)) y := fun y _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t / L) (-1 / L) y := by
        have h := ((hasDerivAt_id' y).div_const L).const_sub (1 : ℝ)
        simpa only [neg_div] using h
      have harg : HasDerivAt (fun t : ℝ ↦ ω * t) ω y := by
        simpa using (hasDerivAt_id y).const_mul ω
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t) / ω) (Real.cos (ω * y)) y := by
        have := (harg.sin).div_const ω
        convert this using 1
        field_simp [hω]
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t) / (ω ^ 2 * L))
          (-Real.sin (ω * y) / (ω * L)) y := by
        have := (harg.cos).div_const (ω ^ 2 * L)
        convert this using 1
        field_simp [hω, hL.ne']
      have htot := (hlin.mul hsin).sub hcos
      convert htot using 1
      field_simp [hω, hL.ne']
      ring
    have hint : IntervalIntegrable (fun y : ℝ ↦ (1 - y / L) * Real.cos (ω * y)) volume 0 L :=
      (by fun_prop : Continuous fun y : ℝ ↦ (1 - y / L) * Real.cos (ω * y)).intervalIntegrable 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    simp only [div_self hL.ne', sub_self, zero_mul, zero_sub, mul_zero, Real.sin_zero, zero_div,
      Real.cos_zero, sub_zero]
    have hωsq : ω ^ 2 = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
      dsimp only [ω]
      ring
    field_simp [hω, hL.ne', Real.pi_ne_zero, Int.cast_ne_zero.mpr hk]
    rw [hωsq]
    ring

private lemma integral_tent_fourier {L : ℝ} (hL : 0 < L) (k : ℤ) :
    (∫ y in (-L)..L, ((1 - |y| / L : ℝ) : ℂ) * fourier k (y : UnitAddCircle)) =
      if k = 0 then (L : ℂ)
      else (((1 - Real.cos (2 * Real.pi * (k : ℝ) * L)) /
        (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * L) : ℝ) : ℂ) := by
  have hfourier : ∀ y : ℝ,
      fourier k (y : UnitAddCircle) =
        (Real.cos (2 * Real.pi * (k : ℝ) * y) : ℂ) +
          (Real.sin (2 * Real.pi * (k : ℝ) * y) : ℂ) * Complex.I := fun y ↦ by
    rw [fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ) / ((1 : ℝ) : ℂ) =
        ((2 * Real.pi * (k : ℝ) * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp : (fun y : ℝ ↦ ((1 - |y| / L : ℝ) : ℂ) * fourier k (y : UnitAddCircle)) =
      fun y : ℝ ↦
        (((1 - |y| / L) * Real.cos (2 * Real.pi * (k : ℝ) * y) : ℝ) : ℂ) +
          (((1 - |y| / L) * Real.sin (2 * Real.pi * (k : ℝ) * y) : ℝ) : ℂ) * Complex.I := by
    ext y
    rw [hfourier y, mul_add]
    push_cast
    ring
  have hcont_c : Continuous fun y : ℝ ↦
      (((1 - |y| / L) * Real.cos (2 * Real.pi * (k : ℝ) * y) : ℝ) : ℂ) := by
    fun_prop
  have hcont_s : Continuous fun y : ℝ ↦
      (((1 - |y| / L) * Real.sin (2 * Real.pi * (k : ℝ) * y) : ℝ) : ℂ) * Complex.I := by
    fun_prop
  rw [hexp, intervalIntegral.integral_add (hcont_c.intervalIntegrable (-L) L)
    (hcont_s.intervalIntegrable (-L) L), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hodd : (∫ y in (-L)..L, (1 - |y| / L) * Real.sin (2 * Real.pi * (k : ℝ) * y)) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ ↦ (1 - |y| / L) * Real.sin (2 * Real.pi * (k : ℝ) * y))
      (a := -L) (b := L)
    rw [neg_neg] at hneg
    have hfun : (fun y : ℝ ↦ (1 - |-y| / L) * Real.sin (2 * Real.pi * (k : ℝ) * -y)) =
        fun y : ℝ ↦ -((1 - |y| / L) * Real.sin (2 * Real.pi * (k : ℝ) * y)) := by
      ext y
      rw [abs_neg, mul_neg, Real.sin_neg, mul_neg]
    rw [hfun, intervalIntegral.integral_neg] at hneg
    linarith
  rw [hodd, Complex.ofReal_zero, zero_mul, add_zero, integral_tent_cos hL k]
  split_ifs <;> rfl

private lemma integral_Icc_le_two_mul_tent {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ y : ℝ, 0 ≤ f y) {δ : ℝ} (hδ0 : 0 < δ) :
    (∫ y in Set.Icc (-δ) δ, f y) ≤
      2 * ∫ y in (-(2 * δ))..(2 * δ), (1 - |y| / (2 * δ)) * f y := by
  set L : ℝ := 2 * δ
  have hL : 0 < L := by positivity
  let w : ℝ → ℝ := fun y ↦ 1 - |y| / L
  have hw_cont : Continuous w := by dsimp only [w]; fun_prop
  have h1 : (∫ y in Set.Icc (-δ) δ, f y) ≤ ∫ y in Set.Icc (-δ) δ, (2 * w y) * f y := by
    refine setIntegral_mono_on hf_cont.integrableOn_Icc
      ((hw_cont.const_mul 2).mul hf_cont).integrableOn_Icc measurableSet_Icc fun y hy ↦ ?_
    have habs : |y| ≤ δ := abs_le.mpr hy
    have hw_ge : 1 ≤ 2 * w y := by
      dsimp only [w, L]
      have hdiv : |y| / (2 * δ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    exact le_mul_of_one_le_left (hf_nn y) hw_ge
  have h2 : (∫ y in Set.Icc (-δ) δ, (2 * w y) * f y) ≤
      ∫ y in Set.Icc (-L) L, (2 * w y) * f y := by
    refine setIntegral_mono_set ((hw_cont.const_mul 2).mul hf_cont).integrableOn_Icc ?_
      (Filter.Eventually.of_forall fun y ⟨hy1, hy2⟩ ↦ ⟨by linarith, by linarith⟩)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have habs : |y| ≤ L := abs_le.mpr hy
    have hw_nn : 0 ≤ w y := by
      dsimp only [w]
      have : |y| / L ≤ 1 := (div_le_one hL).mpr habs
      linarith
    exact mul_nonneg (mul_nonneg (by norm_num) hw_nn) (hf_nn y)
  have h3 : (∫ y in Set.Icc (-L) L, (2 * w y) * f y) = 2 * ∫ y in (-L)..L, w y * f y := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -L ≤ L),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ by ring
  linarith

private lemma integral_tent_mul_norm_sq_eq_sum (H : Finset ℕ) (α L : ℝ) :
    (∫ y in (-L)..L, (1 - |y| / L) * ‖taylorIdempotent H (((α + y : ℝ) : UnitAddCircle))‖ ^ 2) =
      ∑ h ∈ H, ∑ h' ∈ H,
        (fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
          ∫ y in (-L)..L, ((1 - |y| / L : ℝ) : ℂ) *
            fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)).re := by
  let w : ℝ → ℝ := fun y ↦ 1 - |y| / L
  let f : ℝ → ℝ := fun y ↦ ‖taylorIdempotent H (((α + y : ℝ) : UnitAddCircle))‖ ^ 2
  have hw_cont : Continuous w := by dsimp only [w]; fun_prop
  have hexp_pt : ∀ y : ℝ, ((w y * f y : ℝ) : ℂ) =
      ∑ h ∈ H, ∑ h' ∈ H,
        fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
          (((w y : ℝ) : ℂ) * fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)) := fun y ↦ by
    have hfC : ((f y : ℝ) : ℂ) =
        ∑ h ∈ H, ∑ h' ∈ H,
          fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
            fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle) := by
      let u : UnitAddCircle := ((α + y : ℝ) : UnitAddCircle)
      have hsq : ((f y : ℝ) : ℂ) = taylorIdempotent H u * starRingEnd ℂ (taylorIdempotent H u) := by
        dsimp only [f, u]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, taylorIdempotent_apply, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun h' _ ↦ ?_
      rw [← fourier_neg, ← fourier_add, ← sub_eq_add_neg]
      have hu : u = (α : UnitAddCircle) + (y : UnitAddCircle) := QuotientAddGroup.mk_add _ α y
      rw [hu, fourier_apply, smul_add, toCircle_add, Circle.coe_mul, ← fourier_apply,
        ← fourier_apply]
    rw [Complex.ofReal_mul, hfC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ ↦ by ring
  have hC : ((∫ y in (-L)..L, w y * f y : ℝ) : ℂ) =
      ∑ h ∈ H, ∑ h' ∈ H,
        fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
          ∫ y in (-L)..L, ((w y : ℝ) : ℂ) *
            fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle) := by
    rw [← intervalIntegral.integral_ofReal, show (fun y : ℝ ↦ ((w y * f y : ℝ) : ℂ)) =
        fun y : ℝ ↦ ∑ h ∈ H, ∑ h' ∈ H,
          fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
            (((w y : ℝ) : ℂ) * fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)) from
      funext hexp_pt]
    have hcont_inner : ∀ h ∈ H, ∀ h' ∈ H,
        Continuous fun y : ℝ ↦
          fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
            (((w y : ℝ) : ℂ) * fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)) :=
      fun h _ h' _ ↦
        continuous_const.mul ((Complex.continuous_ofReal.comp hw_cont).mul
          ((fourier ((h : ℤ) - (h' : ℤ))).continuous.comp (AddCircle.continuous_mk' 1)))
    have hint_outer : ∀ h ∈ H,
        IntervalIntegrable (fun y : ℝ ↦ ∑ h' ∈ H,
          fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
            (((w y : ℝ) : ℂ) * fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)))
          volume (-L) L := fun h hh ↦ by
      have hc : Continuous fun y : ℝ ↦ ∑ h' ∈ H,
          fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
            (((w y : ℝ) : ℂ) * fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)) := by
        have := hcont_inner h hh
        fun_prop
      exact hc.intervalIntegrable (-L) L
    rw [intervalIntegral.integral_finsetSum hint_outer]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun h' hh' ↦
      (hcont_inner h hh h' hh').intervalIntegrable (-L) L]
    exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
  have hre := congr_arg Complex.re hC
  simpa only [Complex.ofReal_re, Complex.re_sum] using hre

private lemma tent_row_sum_le_of_hasFreqGapsGt {N : ℕ} {H : Finset ℕ} (hgap : HasFreqGapsGt N H)
    (α : ℝ) {L : ℝ} (hL : 0 < L) {h : ℕ} (hh : h ∈ H) :
    (∑ h' ∈ H, (fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
      ∫ y in (-L)..L, ((1 - |y| / L : ℝ) : ℂ) *
        fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)).re) ≤
      L + 4 / (Real.pi ^ 2 * L * ((N : ℝ) + 1) ^ 2) := by
  rw [← Finset.add_sum_erase H _ hh]
  have hdiag : (fourier ((h : ℤ) - (h : ℤ)) (α : UnitAddCircle) *
      ∫ y in (-L)..L, ((1 - |y| / L : ℝ) : ℂ) *
        fourier ((h : ℤ) - (h : ℤ)) (y : UnitAddCircle)).re = L := by
    rw [sub_self, fourier_zero, one_mul, integral_tent_fourier hL 0]
    simp
  rw [hdiag]
  have hoff : ∀ h' ∈ H.erase h,
      (fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
        ∫ y in (-L)..L, ((1 - |y| / L : ℝ) : ℂ) *
          fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)).re ≤
        (Real.pi ^ 2 * L)⁻¹ * ((((h : ℤ) - (h' : ℤ) : ℤ) : ℝ) ^ 2)⁻¹ := fun h' hh' ↦ by
    have hne : (h : ℤ) - (h' : ℤ) ≠ 0 := by
      have hne' : h' ≠ h := (Finset.mem_erase.mp hh').1
      omega
    rw [integral_tent_fourier hL ((h : ℤ) - (h' : ℤ))]
    simp only [hne, ↓reduceIte]
    set k : ℝ := (((h : ℤ) - (h' : ℤ) : ℤ) : ℝ)
    have hk : k ≠ 0 := Int.cast_ne_zero.mpr hne
    set c : ℝ := (1 - Real.cos (2 * Real.pi * k * L)) / (2 * Real.pi ^ 2 * k ^ 2 * L)
    have hc_nn : 0 ≤ c :=
      div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * k * L)]) (by positivity)
    have hc_le : c ≤ (Real.pi ^ 2 * L)⁻¹ * (k ^ 2)⁻¹ := by
      dsimp only [c]
      calc (1 - Real.cos (2 * Real.pi * k * L)) / (2 * Real.pi ^ 2 * k ^ 2 * L)
        _ ≤ 2 / (2 * Real.pi ^ 2 * k ^ 2 * L) :=
            div_le_div_of_nonneg_right
              (by linarith [Real.neg_one_le_cos (2 * Real.pi * k * L)]) (by positivity)
        _ = (Real.pi ^ 2 * L)⁻¹ * (k ^ 2)⁻¹ := by field_simp [Real.pi_ne_zero, hL.ne', hk]
    have hre_le : (fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) * (c : ℂ)).re ≤ c := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hnorm_le : (fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle)).re ≤ 1 := by
        calc (fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle)).re
          _ ≤ ‖fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle)‖ := Complex.re_le_norm _
          _ = 1 := by rw [fourier_apply, Circle.norm_coe]
      exact mul_le_of_le_one_left hc_nn hnorm_le
    exact hre_le.trans hc_le
  have hsum_off : (∑ h' ∈ H.erase h,
      (fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
        ∫ y in (-L)..L, ((1 - |y| / L : ℝ) : ℂ) *
          fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)).re) ≤
      4 / (Real.pi ^ 2 * L * ((N : ℝ) + 1) ^ 2) := by
    calc ∑ h' ∈ H.erase h,
        (fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
          ∫ y in (-L)..L, ((1 - |y| / L : ℝ) : ℂ) *
            fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)).re
      _ ≤ ∑ h' ∈ H.erase h,
          (Real.pi ^ 2 * L)⁻¹ * ((((h : ℤ) - (h' : ℤ) : ℤ) : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hoff
      _ = (Real.pi ^ 2 * L)⁻¹ *
          ∑ h' ∈ H.erase h, ((((h : ℤ) - (h' : ℤ) : ℤ) : ℝ) ^ 2)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.pi ^ 2 * L)⁻¹ * (4 / (((N : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_erase_inv_sq_le_of_hasFreqGapsGt hgap hh) (by positivity)
      _ = 4 / (Real.pi ^ 2 * L * ((N : ℝ) + 1) ^ 2) := by
          field_simp [Real.pi_ne_zero, hL.ne']
  linarith

/-- **$L^2$ Parseval gap obstruction for Taylor idempotents**: for every gap threshold
$N \in \mathbb{N}$, every finite frequency set $H \subset \mathbb{N}$ satisfying
`AddCircle.HasFreqGapsGt N H`, every center $\alpha \in \mathbb{R}$, and every half-width
$\delta > 0$,
$\int_{[\alpha - \delta, \alpha + \delta]} \|T_H(\bar{x})\|^2\,dx \le
\bigl(4\delta + \frac{4}{\pi^2 \delta (N + 1)^2}\bigr) \int_0^1 \|T_H(\bar{x})\|^2\,dx$. -/
theorem integral_Icc_taylorIdempotent_sq_le_of_hasFreqGapsGt {N : ℕ} {H : Finset ℕ}
    (hgap : HasFreqGapsGt N H) (α : ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    (∫ x in Set.Icc (α - δ) (α + δ), ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ 2) ≤
      (4 * δ + 4 / (Real.pi ^ 2 * δ * ((N : ℝ) + 1) ^ 2)) *
        ∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ 2 := by
  set L : ℝ := 2 * δ
  have hL : 0 < L := by positivity
  let f : ℝ → ℝ := fun y ↦ ‖taylorIdempotent H (((α + y : ℝ) : UnitAddCircle))‖ ^ 2
  have hf_cont : Continuous f :=
    (((continuous_taylorIdempotent H).comp
      ((AddCircle.continuous_mk' 1).comp (continuous_const.add continuous_id))).norm).pow 2
  have hshift : (∫ x in Set.Icc (α - δ) (α + δ), ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ 2) =
      ∫ y in Set.Icc (-δ) δ, f y := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : α - δ ≤ α + δ),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun x : ℝ ↦ ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ 2) α (a := -δ) (b := δ)
    rw [show α + -δ = α - δ by ring] at hcomp
    exact hcomp.symm
  have hsum_le : (∫ y in (-L)..L, (1 - |y| / L) * f y) ≤
      (H.card : ℝ) * (L + 4 / (Real.pi ^ 2 * L * ((N : ℝ) + 1) ^ 2)) := by
    rw [integral_tent_mul_norm_sq_eq_sum H α L]
    calc ∑ h ∈ H, ∑ h' ∈ H,
          (fourier ((h : ℤ) - (h' : ℤ)) (α : UnitAddCircle) *
            ∫ y in (-L)..L, ((1 - |y| / L : ℝ) : ℂ) *
              fourier ((h : ℤ) - (h' : ℤ)) (y : UnitAddCircle)).re
      _ ≤ ∑ _h ∈ H, (L + 4 / (Real.pi ^ 2 * L * ((N : ℝ) + 1) ^ 2)) :=
          Finset.sum_le_sum fun h hh ↦ tent_row_sum_le_of_hasFreqGapsGt hgap α hL hh
      _ = (H.card : ℝ) * (L + 4 / (Real.pi ^ 2 * L * ((N : ℝ) + 1) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hparseval : (H.card : ℝ) =
      ∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ 2 := by
    have h1 := integral_norm_sq_taylorIdempotent H
    have h2 := integral_norm_rpow_unitAddCircle_eq_intervalIntegral (taylorIdempotent H) 2 0
    rw [zero_add] at h2
    simp_rw [Real.rpow_two] at h2
    linarith
  have hcoeff : 2 * (L + 4 / (Real.pi ^ 2 * L * ((N : ℝ) + 1) ^ 2)) =
      4 * δ + 4 / (Real.pi ^ 2 * δ * ((N : ℝ) + 1) ^ 2) := by
    dsimp only [L]
    field_simp [Real.pi_ne_zero, hδ0.ne']
    ring
  rw [hshift, ← hparseval]
  calc ∫ y in Set.Icc (-δ) δ, f y
    _ ≤ 2 * ∫ y in (-L)..L, (1 - |y| / L) * f y :=
        integral_Icc_le_two_mul_tent hf_cont (fun _ ↦ sq_nonneg _) hδ0
    _ ≤ 2 * ((H.card : ℝ) * (L + 4 / (Real.pi ^ 2 * L * ((N : ℝ) + 1) ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = 2 * (L + 4 / (Real.pi ^ 2 * L * ((N : ℝ) + 1) ^ 2)) * (H.card : ℝ) := by ring
    _ = (4 * δ + 4 / (Real.pi ^ 2 * δ * ((N : ℝ) + 1) ^ 2)) * (H.card : ℝ) := by rw [hcoeff]

/-- **Failure of peaking gap-idempotents at $p = 2$ for every center $\alpha \in \mathbb{R}$**:
Parseval orthogonality forces large-gap Taylor idempotents to equidistribute in $L^2$, refuting
`AddCircle.HasGapPeakingAt 2 α`. -/
theorem not_hasGapPeakingAt_two (α : ℝ) : ¬ HasGapPeakingAt 2 α := by
  intro hpeak
  obtain ⟨δ₀, hδ₀, η, hη, hprop⟩ := hpeak.2 (ε := (1 / 2 : ℝ)) (by norm_num)
  set δ : ℝ := min (δ₀ / 2) (1 / 16)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have hδ_le16 : δ ≤ 1 / 16 := min_le_right _ _
  set N : ℕ := ⌈16 / δ⌉₊
  have hmeas_lt : ENNReal.ofReal (2 * (1 - η) * δ) <
      volume (Set.univ ∩ Set.Icc (α - δ) (α + δ)) := by
    rw [Set.univ_inter, Real.volume_Icc]
    have hlen : (α + δ) - (α - δ) = 2 * δ := by ring
    rw [hlen]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * δ)).mpr (by nlinarith)
  obtain ⟨H, hH_ne, hH_gap, hgt⟩ := hprop hδ_pos hδ_lt N MeasurableSet.univ hmeas_lt
  rw [Set.univ_inter] at hgt
  simp_rw [Real.rpow_two] at hgt
  have hub := integral_Icc_taylorIdempotent_sq_le_of_hasFreqGapsGt hH_gap α hδ_pos
  have hpos : 0 < ∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ 2 := by
    simpa only [Real.rpow_two] using
      intervalIntegral_norm_rpow_taylorIdempotent_pos hH_ne (by norm_num : (0 : ℝ) < 2)
  have hN_ge : 16 / δ ≤ (N : ℝ) + 1 := by
    have hceil : 16 / δ ≤ (N : ℝ) := Nat.le_ceil (16 / δ)
    linarith
  have hprod_ge : 16 ≤ δ * ((N : ℝ) + 1) ^ 2 := by
    have h1 : 16 ≤ δ * ((N : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left hN_ge hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at this
    have h2 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith
  have hpi_sq : (4 : ℝ) ≤ Real.pi ^ 2 := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hden_gt : (16 : ℝ) < Real.pi ^ 2 * δ * ((N : ℝ) + 1) ^ 2 := by
    have : (16 : ℝ) * 1 < (Real.pi ^ 2) * (δ * ((N : ℝ) + 1) ^ 2) := by nlinarith
    linarith
  have htail_lt : 4 / (Real.pi ^ 2 * δ * ((N : ℝ) + 1) ^ 2) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcoeff_lt : 4 * δ + 4 / (Real.pi ^ 2 * δ * ((N : ℝ) + 1) ^ 2) < 1 - 1 / 2 := by
    linarith
  have hub_strict : (∫ x in Set.Icc (α - δ) (α + δ), ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ 2) <
      (1 - 1 / 2) * ∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ 2 :=
    lt_of_le_of_lt hub (mul_lt_mul_of_pos_right hcoeff_lt hpos)
  linarith

end L2ParsevalObstruction

/-! ### Part 3: Cosine-Majorant $2/3$ Bound and Even-Exponent Obstruction at $1/2$ -/

section EvenExponentObstruction

/-- **Cosine-majorant $2/3$ obstruction around $1/2$**: if
$f : \mathrm{UnitAddCircle} \to \mathbb{C}$
is continuous with $\mathrm{Im}\,f(u) = 0$ and $\mathrm{Re}\,f(u) \ge 0$ for all
$u \in \mathrm{UnitAddCircle}$, and $\mathrm{Re}\,\widehat{f}(1) \ge 0$, then for every real
$\delta \le 1 / 6$,
$\int_{[1/2 - \delta, 1/2 + \delta]} \mathrm{Re}\,f(\bar{x})\,dx \le
\frac{2}{3} \int_0^1 \mathrm{Re}\,f(\bar{x})\,dx$. -/
theorem integral_half_sub_add_le_two_thirds_of_re_fourierCoeff_nonneg {f : UnitAddCircle → ℂ}
    (hcont : Continuous f) (him : ∀ u : UnitAddCircle, (f u).im = 0)
    (hnn : ∀ u : UnitAddCircle, 0 ≤ (f u).re) (hc1 : 0 ≤ (fourierCoeff f 1).re)
    {δ : ℝ} (hδ6 : δ ≤ 1 / 6) :
    (∫ x in Set.Icc (1 / 2 - δ) (1 / 2 + δ), (f (x : UnitAddCircle)).re) ≤
      (2 / 3 : ℝ) * ∫ x in (0 : ℝ)..1, (f (x : UnitAddCircle)).re := by
  let F : ℝ → ℝ := fun x ↦ (f (x : UnitAddCircle)).re
  have hcontF : Continuous F :=
    Complex.continuous_re.comp (hcont.comp (AddCircle.continuous_mk' 1))
  have hf_eq : ∀ x : ℝ, f (x : UnitAddCircle) = (F x : ℂ) := fun x ↦
    Complex.ext (Complex.ofReal_re _).symm
      ((him (x : UnitAddCircle)).trans (Complex.ofReal_im _).symm)
  let Ψ : ℝ → ℝ := fun x ↦ (2 / 3 : ℝ) * (1 - Real.cos (2 * Real.pi * x))
  have hcontΨ : Continuous Ψ := by dsimp only [Ψ]; fun_prop
  have hΨ_nn : ∀ x : ℝ, 0 ≤ Ψ x := fun x ↦ by
    dsimp only [Ψ]
    linarith [Real.cos_le_one (2 * Real.pi * x)]
  have hΨ_ge1 : ∀ x ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ), 1 ≤ Ψ x := by
    rintro x ⟨hx1, hx2⟩
    dsimp only [Ψ]
    have harg : 2 * Real.pi * x = 2 * Real.pi * (x - 1 / 2) + Real.pi := by ring
    rw [harg, Real.cos_add_pi]
    have habs : |2 * Real.pi * (x - 1 / 2)| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hx_abs : |x - 1 / 2| ≤ 1 / 6 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc 2 * Real.pi * |x - 1 / 2| ≤ 2 * Real.pi * (1 / 6) :=
            mul_le_mul_of_nonneg_left hx_abs (by positivity)
        _ = Real.pi / 3 := by ring
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (x - 1 / 2)) := by
      calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
        _ ≤ Real.cos |2 * Real.pi * (x - 1 / 2)| :=
            Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
        _ = Real.cos (2 * Real.pi * (x - 1 / 2)) := Real.cos_abs _
    linarith
  have hsub : Set.Icc (1 / 2 - δ) (1 / 2 + δ) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩
  have hstep1 : (∫ x in Set.Icc (1 / 2 - δ) (1 / 2 + δ), F x) ≤
      ∫ x in (0 : ℝ)..1, F x * Ψ x := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    calc ∫ x in Set.Icc (1 / 2 - δ) (1 / 2 + δ), F x
      _ ≤ ∫ x in Set.Icc (1 / 2 - δ) (1 / 2 + δ), F x * Ψ x :=
          setIntegral_mono_on hcontF.integrableOn_Icc
            (hcontF.mul hcontΨ).integrableOn_Icc measurableSet_Icc fun x hx ↦
            le_mul_of_one_le_right (hnn (x : UnitAddCircle)) (hΨ_ge1 x hx)
      _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, F x * Ψ x :=
          setIntegral_mono_set (hcontF.mul hcontΨ).integrableOn_Icc
            (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hnn (x : UnitAddCircle)) (hΨ_nn x))
            (Filter.Eventually.of_forall hsub)
  have hre_fc1 : (fourierCoeff f 1).re =
      ∫ x in (0 : ℝ)..1, F x * Real.cos (2 * Real.pi * x) := by
    have hfc := fourierCoeff_eq_intervalIntegral f 1 0
    simp only [div_one, one_smul, zero_add, smul_eq_mul] at hfc
    have hintC : IntervalIntegrable
        (fun x : ℝ ↦ fourier (-1) (x : UnitAddCircle) * f (x : UnitAddCircle)) volume 0 1 :=
      (((fourier (-1)).continuous.comp (AddCircle.continuous_mk' 1)).mul
        (hcont.comp (AddCircle.continuous_mk' 1))).intervalIntegrable 0 1
    rw [hfc]
    change Complex.reCLM
      (∫ x in (0 : ℝ)..1, fourier (-1) (x : UnitAddCircle) * f (x : UnitAddCircle)) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm hintC]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.reCLM_apply, hf_eq x, TauCeti.fourier_neg_one_coe_apply (T := 1) x, div_one]
    simp only [sub_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hcos_nn : 0 ≤ ∫ x in (0 : ℝ)..1, F x * Real.cos (2 * Real.pi * x) := by
    linarith [hre_fc1, hc1]
  have hexpand : (∫ x in (0 : ℝ)..1, F x * Ψ x) =
      (2 / 3 : ℝ) * (∫ x in (0 : ℝ)..1, F x) -
        (2 / 3 : ℝ) * ∫ x in (0 : ℝ)..1, F x * Real.cos (2 * Real.pi * x) := by
    have hfun : (fun x : ℝ ↦ F x * Ψ x) =
        fun x : ℝ ↦ (2 / 3 : ℝ) * F x - (2 / 3 : ℝ) * (F x * Real.cos (2 * Real.pi * x)) := by
      ext x; dsimp only [Ψ]; ring
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ (2 / 3 : ℝ) * F x) volume 0 1 :=
      (hcontF.const_mul (2 / 3)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ (2 / 3 : ℝ) * (F x * Real.cos (2 * Real.pi * x))) volume 0 1 :=
      ((hcontF.mul (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (2 * Real.pi * x))).const_mul
        (2 / 3)).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

/-- **Even-exponent $2/3$ obstruction for Taylor idempotents around $1/2$**: for every integer
$m \ge 1$, every finite frequency set $H \subset \mathbb{N}$, and every real $\delta \le 1 / 6$,
$\int_{[1/2 - \delta, 1/2 + \delta]} \|T_H(\bar{x})\|^{2m}\,dx \le
\frac{2}{3} \int_0^1 \|T_H(\bar{x})\|^{2m}\,dx$. -/
theorem integral_half_sub_add_taylorIdempotent_pow_two_mul_le (H : Finset ℕ)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ6 : δ ≤ 1 / 6) :
    (∫ x in Set.Icc (1 / 2 - δ) (1 / 2 + δ), ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ (2 * m)) ≤
      (2 / 3 : ℝ) * ∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ (2 * m) := by
  let g : UnitAddCircle → ℂ := taylorIdempotent H ^ m
  let h : UnitAddCircle → ℂ := fun u ↦ starRingEnd ℂ (g u)
  have hg_cont : Continuous g := (continuous_taylorIdempotent H).pow m
  have hh_cont : Continuous h := Complex.continuous_conj.comp hg_cont
  have hmaj_g : IsFourierMajorant g g :=
    (isFourierMajorant_self_taylorIdempotent H).pow_of_continuous hm
      (continuous_taylorIdempotent H) (continuous_taylorIdempotent H)
  have hmaj_prod : IsFourierMajorant (g * h) (g * h) :=
    hmaj_g.mul_of_continuous hg_cont hg_cont hh_cont hh_cont hmaj_g.conj
  let f : UnitAddCircle → ℂ := fun u ↦ ((‖taylorIdempotent H u‖ ^ (2 * m) : ℝ) : ℂ)
  have hprod_eq : g * h = f := by
    ext u
    dsimp only [Pi.mul_apply, g, h, Pi.pow_apply, f]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm m 2]
  rw [hprod_eq] at hmaj_prod
  have hcont_f : Continuous f :=
    Complex.continuous_ofReal.comp (((continuous_taylorIdempotent H).norm).pow (2 * m))
  have hle := integral_half_sub_add_le_two_thirds_of_re_fourierCoeff_nonneg hcont_f
    (fun _ ↦ Complex.ofReal_im _)
    (fun _ ↦ by dsimp only [f]; rw [Complex.ofReal_re]; positivity)
    (hmaj_prod.re_fourierCoeff_nonneg 1) hδ6
  simpa only [f, Complex.ofReal_re] using hle

/-- **Failure of peaking gap-idempotents at $\alpha = 1/2$ for positive even exponents**: for every
integer $m \ge 1$, `AddCircle.HasGapPeakingAt (2 * m) (1 / 2)` is false. -/
theorem not_hasGapPeakingAt_half_two_mul {m : ℕ} (hm : 1 ≤ m) :
    ¬ HasGapPeakingAt (2 * (m : ℝ)) (1 / 2) := by
  intro hpeak
  obtain ⟨δ₀, hδ₀, η, hη, hprop⟩ := hpeak.2 (ε := (1 / 6 : ℝ)) (by norm_num)
  set δ : ℝ := min (δ₀ / 2) (1 / 6)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have hδ_le6 : δ ≤ 1 / 6 := min_le_right _ _
  have hmeas_lt : ENNReal.ofReal (2 * (1 - η) * δ) <
      volume (Set.univ ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) := by
    rw [Set.univ_inter, Real.volume_Icc]
    have hlen : (1 / 2 + δ) - (1 / 2 - δ) = 2 * δ := by ring
    rw [hlen]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * δ)).mpr (by nlinarith)
  obtain ⟨H, hH_ne, _, hgt⟩ := hprop hδ_pos hδ_lt 0 MeasurableSet.univ hmeas_lt
  rw [Set.univ_inter] at hgt
  have hrpow : ∀ x : ℝ,
      ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ (2 * (m : ℝ)) =
        ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ (2 * m) := fun x ↦ by
    exact_mod_cast Real.rpow_natCast ‖taylorIdempotent H (x : UnitAddCircle)‖ (2 * m)
  simp_rw [hrpow] at hgt
  have hub := integral_half_sub_add_taylorIdempotent_pow_two_mul_le H hm hδ_le6
  have hpos : 0 < ∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ (2 * m) := by
    have hp_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    simpa only [hrpow] using intervalIntegral_norm_rpow_taylorIdempotent_pos hH_ne hp_pos
  linarith

end EvenExponentObstruction

/-! ### Part 4: Conditional Torus Arc Concentration and Product-Dilation Assembly -/

section PeakingConsequences

private lemma volume_unitAddCircle_eq_haarAddCircle :
    (volume : Measure UnitAddCircle) = haarAddCircle := by
  rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- **Torus arc concentration around $\overline{1/2}$**: if `AddCircle.HasGapPeakingAt p (1 / 2)`
holds, then for every $\varepsilon > 0$ there exist $\delta_0 \in (0, 1 / 2]$ and $\eta > 0$ such
that for all $0 < \delta < \delta_0$, every gap threshold $N \in \mathbb{N}$, and every measurable
set $S \subseteq \mathrm{UnitAddCircle}$ whose intersection with the projected arc
$\pi([1/2 - \delta, 1/2 + \delta])$ has Haar measure $> 2 (1 - \eta) \delta$, there exists a
nonempty finite set $H \subset \mathbb{N}$ with `AddCircle.HasFreqGapsGt N H` satisfying
$\int_{S \cap \pi([1/2 - \delta, 1/2 + \delta])} \|T_H(u)\|^p\,d\mu_1(u) >
(1 - \varepsilon) \int_{\mathrm{UnitAddCircle}} \|T_H(u)\|^p\,d\mu_1(u)$. -/
theorem HasGapPeakingAt.exists_torus_arc_peaking_half {p : ℝ}
    (hpeak : HasGapPeakingAt p (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            haarAddCircle (S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖ ^ p ∂haarAddCircle) <
              ∫ u in S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2 - δ) (1 / 2 + δ),
                ‖taylorIdempotent H u‖ ^ p ∂haarAddCircle := by
  obtain ⟨δ₀', hδ₀', η, hη, hprop⟩ := hpeak.2 hε
  set δ₀ : ℝ := min δ₀' (1 / 2)
  refine ⟨δ₀, lt_min hδ₀' (by norm_num), min_le_right _ _, η, hη,
    fun δ hδ0 hδ_lt N S hS hmeas ↦ ?_⟩
  have hδ_lt' : δ < δ₀' := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  let I : Set ℝ := Set.Icc (1 / 2 - δ) (1 / 2 + δ)
  let A : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' I
  let U : Set UnitAddCircle := S ∩ A
  have hA_meas : MeasurableSet A :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
  have hU_meas : MeasurableSet U := hS.inter hA_meas
  let E : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' S
  have hE_meas : MeasurableSet E := hS.preimage AddCircle.measurable_mk'
  have hpre_eq : (((↑) : ℝ → UnitAddCircle) ⁻¹' U) ∩ Set.Ioc 0 (0 + 1) = E ∩ I := by
    ext x
    simp only [U, A, E, I, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_Ioc,
      Set.mem_Icc, zero_add]
    refine ⟨?_, fun ⟨hxS, hx1, hx2⟩ ↦ ⟨⟨hxS, x, ⟨hx1, hx2⟩, rfl⟩, by linarith, by linarith⟩⟩
    rintro ⟨⟨hxS, y, ⟨hy1, hy2⟩, hyx⟩, hx0, hx1⟩
    have hy_mem : y ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨by linarith, by linarith⟩
    have hx_mem : x ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨hx0, by linarith⟩
    have hyx_eq : y = x :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := 0) hy_mem hx_mem).mp hyx
    subst hyx_eq
    exact ⟨hxS, hy1, hy2⟩
  have hmp := UnitAddCircle.measurePreserving_mk 0
  have hmeas_E : ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ I) := by
    rw [← hpre_eq, ← Measure.restrict_apply' measurableSet_Ioc,
      hmp.measure_preimage hU_meas.nullMeasurableSet, volume_unitAddCircle_eq_haarAddCircle]
    exact hmeas
  obtain ⟨H, hH_ne, hH_gap, hgt⟩ := hprop hδ0 hδ_lt' N hE_meas hmeas_E
  refine ⟨H, hH_ne, hH_gap, ?_⟩
  rw [← volume_unitAddCircle_eq_haarAddCircle]
  have htot := integral_norm_rpow_unitAddCircle_eq_intervalIntegral (taylorIdempotent H) p 0
  rw [zero_add] at htot
  rw [htot]
  let g : UnitAddCircle → ℝ := fun u ↦ ‖taylorIdempotent H u‖ ^ p
  have hg_cont : Continuous g :=
    (continuous_taylorIdempotent H).norm.rpow_const fun _ ↦ Or.inr hpeak.pos.le
  have hpull : (∫ u in U, g u) = ∫ x in E ∩ I, g (x : UnitAddCircle) := by
    rw [← hmp.map_eq]
    have hmap := setIntegral_map (μ := volume.restrict (Set.Ioc 0 (0 + 1)))
      (g := ((↑) : ℝ → UnitAddCircle)) (f := g) hU_meas
      (by rw [hmp.map_eq]; exact hg_cont.aestronglyMeasurable)
      AddCircle.measurable_mk'.aemeasurable
    rw [hmap, Measure.restrict_restrict (hU_meas.preimage AddCircle.measurable_mk'), hpre_eq]
  change (1 - ε) * (∫ x in (0 : ℝ)..1, g (x : UnitAddCircle)) < ∫ u in U, g u
  rwa [hpull]

/-- **Torus set concentration around $\overline{1/2}$**: pullback formulation of
`AddCircle.HasGapPeakingAt.exists_torus_arc_peaking_half` bounding $\int_S \|T_H(u)\|^p\,du$ from
below whenever the pullback of $S$ to $[1/2 - \delta, 1/2 + \delta]$ has Lebesgue measure
$> 2 (1 - \eta) \delta$. -/
theorem HasGapPeakingAt.exists_torus_peaking_half {p : ℝ} (hpeak : HasGapPeakingAt p (1 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, δ₁ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₁ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            volume (((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖ ^ p) <
              ∫ u in S, ‖taylorIdempotent H u‖ ^ p := by
  obtain ⟨δ₁, hδ₁, hδ₁_le, η, hη, harc⟩ := hpeak.exists_torus_arc_peaking_half hε
  refine ⟨δ₁, hδ₁, hδ₁_le, η, hη, fun δ hδ0 hδ_lt N S hS hmeas ↦ ?_⟩
  have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδ_lt hδ₁_le
  let I : Set ℝ := Set.Icc (1 / 2 - δ) (1 / 2 + δ)
  let A : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' I
  have hA_meas : MeasurableSet A :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
  have hmp := UnitAddCircle.measurePreserving_mk 0
  have hsub_pre : (((↑) : ℝ → UnitAddCircle) ⁻¹' S) ∩ I ⊆
      (((↑) : ℝ → UnitAddCircle) ⁻¹' (S ∩ A)) ∩ Set.Ioc 0 (0 + 1) :=
    fun x ⟨hxS, hx1, hx2⟩ ↦ ⟨⟨hxS, x, ⟨hx1, hx2⟩, rfl⟩, by linarith, by linarith⟩
  have hmeas_arc : ENNReal.ofReal (2 * (1 - η) * δ) < haarAddCircle (S ∩ A) := by
    rw [← volume_unitAddCircle_eq_haarAddCircle,
      ← hmp.measure_preimage (hS.inter hA_meas).nullMeasurableSet,
      Measure.restrict_apply' measurableSet_Ioc]
    exact lt_of_lt_of_le hmeas (measure_mono hsub_pre)
  obtain ⟨H, hH_ne, hH_gap, hgt⟩ := harc hδ0 hδ_lt N hS hmeas_arc
  rw [← volume_unitAddCircle_eq_haarAddCircle] at hgt
  refine ⟨H, hH_ne, hH_gap, lt_of_lt_of_le hgt ?_⟩
  have hg_cont : Continuous fun u : UnitAddCircle ↦ ‖taylorIdempotent H u‖ ^ p :=
    (continuous_taylorIdempotent H).norm.rpow_const fun _ ↦ Or.inr hpeak.pos.le
  exact setIntegral_mono_set
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (Filter.Eventually.of_forall Set.inter_subset_left)

/-- **Product-dilation assembly of gap-idempotent polynomials**: if `AddCircle.HasGapPeakingAt p α`
holds, then for every $\varepsilon > 0$ there exist $\delta_0 > 0$ and $\eta > 0$ such that for
all $0 < \delta < \delta_0$, any $G, M \in \mathbb{N}$, any nonempty finite set
$H_1 \subset \{0, \dots, M - 1\}$ satisfying `AddCircle.HasFreqGapsGt G H₁`, any integer dilation
$q \ge M + G$, and any Lebesgue measurable set $E \subseteq \mathbb{R}$ with
$|E \cap [\alpha - \delta, \alpha + \delta]| > 2 (1 - \eta) \delta$, there exist nonempty finite
sets $H_2 \subset \mathbb{N}$ and $H = \mathrm{taylorProdSupport}\,q\,H_1\,H_2 \subset \mathbb{N}$
such that $H$ satisfies `AddCircle.HasFreqGapsGt G H`,
$T_H(x) = T_{H_1}(x) \cdot T_{H_2}(q \cdot x)$ for all $x \in \mathrm{UnitAddCircle}$, and $T_{H_2}$
concentrates $> 1 - \varepsilon$ of its $L^p([0, 1])$ norm on
$E \cap [\alpha - \delta, \alpha + \delta]$. -/
theorem HasGapPeakingAt.exists_product_taylorIdempotent {p α : ℝ} (hpeak : HasGapPeakingAt p α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ {G M q : ℕ} {H₁ : Finset ℕ},
          H₁.Nonempty → (∀ h ∈ H₁, h < M) → HasFreqGapsGt G H₁ → M + G ≤ q →
          ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
            ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (α - δ) (α + δ)) →
            ∃ H₂ H : Finset ℕ, H = taylorProdSupport q H₁ H₂ ∧
              H₂.Nonempty ∧ H.Nonempty ∧ HasFreqGapsGt G H ∧
              (∀ x : UnitAddCircle,
                taylorIdempotent H x =
                  taylorIdempotent H₁ x * taylorIdempotent H₂ (q • x)) ∧
              (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H₂ (x : UnitAddCircle)‖ ^ p) <
                ∫ x in E ∩ Set.Icc (α - δ) (α + δ),
                  ‖taylorIdempotent H₂ (x : UnitAddCircle)‖ ^ p := by
  obtain ⟨δ₀, hδ₀, η, hη, hprop⟩ := hpeak.2 hε
  refine ⟨δ₀, hδ₀, η, hη, fun δ hδ0 hδ_lt G M q H₁ hH₁_ne hH₁_lt hH₁_gap hq E hE hmeas ↦ ?_⟩
  obtain ⟨H₂, hH₂_ne, hH₂_gap, hgt⟩ := hprop hδ0 hδ_lt 0 hE hmeas
  refine ⟨H₂, taylorProdSupport q H₁ H₂, rfl, hH₂_ne, nonempty_taylorProdSupport q hH₁_ne hH₂_ne,
    hasFreqGapsGt_taylorProdSupport hH₁_lt hH₁_gap hH₂_gap (by omega : M + G ≤ q * (0 + 1)),
    fun x ↦ (taylorIdempotent_mul_comp_nsmul hH₁_lt hH₂_gap (by omega : M ≤ q * (0 + 1)) x).symm,
    hgt⟩

end PeakingConsequences

/-! ### Part 5: Bonami–Révész Peaking Gap-Idempotent Theorem and Corollaries -/

section BonamiReveszTheorem

/- Architectural overview (`rem:hic-bonami-revesz-architecture`):
The pure-proof under standard Lean axioms of `bonamiRevesz_peaking_idempotent` (Bonami–Révész,
*Integral concentration
of idempotent trigonometric polynomials with gaps*, *American Journal of Mathematics* 131 (2009),
pp. 1065–1108) is assembled across `GapPeakingAmplify`, `TriadicPeaking`, `DirichletKernel`,
`DirichletPeaking`, and `BonamiReveszProof`:
1. A deterministic triadic-dilation amplification engine (`TriadicPeaking`) converts any
   uniformly approximated positive $1$-periodic profile peaking strictly at $\alpha$ into
   arbitrarily gapped Taylor idempotents concentrating $> 1 - \varepsilon$ of their $L^p$ mass on
   every high-density measurable subset of $[\alpha - \delta, \alpha + \delta]$.
2. Explicit three-term idempotent building blocks handle $\alpha = 0$ ($p > 2$ and $0 < p < 2$)
   and $\alpha = 1 / 2$ ($0 < p < 2$) via strict convexity / concavity of $t \mapsto t^{p/2}$.
3. For $\alpha = 1 / 2$ and non-even $p > 2$, a Dirichlet-kernel perturbation block
   (`DirichletKernel`, `DirichletPeaking`) extracts a strictly negative sign-changing cosine
   coefficient via Fourier analysis of $|\cos(\pi y)|^{p-1}$ and $L^p$ Taylor expansion. -/

/-- **Bonami–Révész Peaking Gap-Idempotent Theorem** (Bonami–Révész, *Amer. J. Math.* 131 (2009),
pp. 1065–1108):
1. For every $p > 0$ with $p \neq 2$, `AddCircle.HasGapPeakingAt p 0` holds.
2. For every $p > 0$ that is not a positive even integer ($p \neq 2m$ for all $m \ge 1$),
   `AddCircle.HasGapPeakingAt p (1 / 2)` holds. -/
theorem bonamiRevesz_peaking_idempotent :
    (∀ ⦃p : ℝ⦄, 0 < p → p ≠ 2 → HasGapPeakingAt p 0) ∧
      (∀ ⦃p : ℝ⦄, 0 < p → (∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ)) →
        HasGapPeakingAt p (1 / 2)) :=
  ⟨fun _ hp0 hp2 ↦ bonamiRevesz_peaking_zero hp0 hp2,
    fun _ hp0 hnot ↦ bonamiRevesz_peaking_half hp0 hnot⟩

/-- Specialization of `AddCircle.bonamiRevesz_peaking_idempotent` at $\alpha = 0$ for
$p > 0$ with $p \neq 2$. -/
theorem hasGapPeakingAt_zero {p : ℝ} (hp0 : 0 < p) (hp2 : p ≠ 2) :
    HasGapPeakingAt p 0 :=
  bonamiRevesz_peaking_idempotent.1 hp0 hp2

/-- Specialization of `AddCircle.bonamiRevesz_peaking_idempotent` at $\alpha = 1 / 2$ for
any positive exponent $p$ not equal to a positive even integer. -/
theorem hasGapPeakingAt_half {p : ℝ} (hp0 : 0 < p)
    (hnot_even : ∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ)) :
    HasGapPeakingAt p (1 / 2) :=
  bonamiRevesz_peaking_idempotent.2 hp0 hnot_even

/-- $L^1$ specialization of `AddCircle.bonamiRevesz_peaking_idempotent` at $\alpha = 0$:
`AddCircle.HasGapPeakingAt 1 0` holds. -/
theorem hasGapPeakingAt_one_zero : HasGapPeakingAt 1 0 :=
  hasGapPeakingAt_zero zero_lt_one (by norm_num)

/-- $L^1$ specialization of `AddCircle.bonamiRevesz_peaking_idempotent` at $\alpha = 1 / 2$:
`AddCircle.HasGapPeakingAt 1 (1 / 2)` holds. -/
theorem hasGapPeakingAt_one_half : HasGapPeakingAt 1 (1 / 2) :=
  hasGapPeakingAt_half zero_lt_one fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith

/-- Unconditional torus arc concentration around $\overline{1/2}$ for any positive exponent $p$ not
equal to a positive even integer, combining `AddCircle.hasGapPeakingAt_half` with
`AddCircle.HasGapPeakingAt.exists_torus_arc_peaking_half`. -/
theorem exists_torus_arc_peaking_half {p : ℝ} (hp0 : 0 < p)
    (hnot_even : ∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            haarAddCircle (S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖ ^ p ∂haarAddCircle) <
              ∫ u in S ∩ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2 - δ) (1 / 2 + δ),
                ‖taylorIdempotent H u‖ ^ p ∂haarAddCircle :=
  (hasGapPeakingAt_half hp0 hnot_even).exists_torus_arc_peaking_half hε

/-- Unconditional torus set concentration around $\overline{1/2}$ for any positive exponent $p$ not
equal to a positive even integer, combining `AddCircle.hasGapPeakingAt_half` with
`AddCircle.HasGapPeakingAt.exists_torus_peaking_half`. -/
theorem exists_torus_peaking_half {p : ℝ} (hp0 : 0 < p)
    (hnot_even : ∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, δ₁ ≤ 1 / 2 ∧ ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₁ →
        ∀ (N : ℕ) ⦃S : Set UnitAddCircle⦄, MeasurableSet S →
          ENNReal.ofReal (2 * (1 - η) * δ) <
            volume (((↑) : ℝ → UnitAddCircle) ⁻¹' S ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
          ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
            (1 - ε) * (∫ u : UnitAddCircle, ‖taylorIdempotent H u‖ ^ p) <
              ∫ u in S, ‖taylorIdempotent H u‖ ^ p :=
  (hasGapPeakingAt_half hp0 hnot_even).exists_torus_peaking_half hε

/-- Unconditional product-dilation gap-idempotent assembly around $\alpha = 0$ for $p > 0$ with
$p \neq 2$, combining `AddCircle.hasGapPeakingAt_zero` with
`AddCircle.HasGapPeakingAt.exists_product_taylorIdempotent`. -/
theorem exists_product_taylorIdempotent_zero {p : ℝ} (hp0 : 0 < p) (hp2 : p ≠ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ {G M q : ℕ} {H₁ : Finset ℕ},
          H₁.Nonempty → (∀ h ∈ H₁, h < M) → HasFreqGapsGt G H₁ → M + G ≤ q →
          ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
            ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (-δ) δ) →
            ∃ H₂ H : Finset ℕ, H = taylorProdSupport q H₁ H₂ ∧
              H₂.Nonempty ∧ H.Nonempty ∧ HasFreqGapsGt G H ∧
              (∀ x : UnitAddCircle,
                taylorIdempotent H x =
                  taylorIdempotent H₁ x * taylorIdempotent H₂ (q • x)) ∧
              (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H₂ (x : UnitAddCircle)‖ ^ p) <
                ∫ x in E ∩ Set.Icc (-δ) δ,
                  ‖taylorIdempotent H₂ (x : UnitAddCircle)‖ ^ p := by
  simpa only [zero_sub, zero_add] using
    (hasGapPeakingAt_zero hp0 hp2).exists_product_taylorIdempotent hε

/-- Unconditional product-dilation gap-idempotent assembly around $\alpha = 1 / 2$ for any
positive exponent $p$ not equal to a positive even integer, combining
`AddCircle.hasGapPeakingAt_half` with
`AddCircle.HasGapPeakingAt.exists_product_taylorIdempotent`. -/
theorem exists_product_taylorIdempotent_half {p : ℝ} (hp0 : 0 < p)
    (hnot_even : ∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∃ η > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
        ∀ {G M q : ℕ} {H₁ : Finset ℕ},
          H₁.Nonempty → (∀ h ∈ H₁, h < M) → HasFreqGapsGt G H₁ → M + G ≤ q →
          ∀ ⦃E : Set ℝ⦄, MeasurableSet E →
            ENNReal.ofReal (2 * (1 - η) * δ) < volume (E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) →
            ∃ H₂ H : Finset ℕ, H = taylorProdSupport q H₁ H₂ ∧
              H₂.Nonempty ∧ H.Nonempty ∧ HasFreqGapsGt G H ∧
              (∀ x : UnitAddCircle,
                taylorIdempotent H x =
                  taylorIdempotent H₁ x * taylorIdempotent H₂ (q • x)) ∧
              (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H₂ (x : UnitAddCircle)‖ ^ p) <
                ∫ x in E ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ),
                  ‖taylorIdempotent H₂ (x : UnitAddCircle)‖ ^ p :=
  (hasGapPeakingAt_half hp0 hnot_even).exists_product_taylorIdempotent hε

end BonamiReveszTheorem

end AddCircle
