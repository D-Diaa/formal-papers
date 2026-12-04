/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular

import PaperLib.SetTheory.Cardinal.WeakPower
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# König's Inequality, Hausdorff's Recursion, and Bukovský–Hechler Cardinal Exponentiation

This module develops classical cardinal arithmetic around König's sum-product inequality,
Hausdorff's successor exponentiation recursion, the gimel function $\gimel(\kappa)$, and the
Tarski–Bukovský–Hechler reduction of cardinal exponentiation, all proved under standard Lean axioms:

1. **König's sum-product inequality and cofinality bounds**: strict sum-product inequality
   $\sum_{i \in \iota} \kappa_i < \prod_{i \in \iota} \lambda_i$, supremum and power corollaries,
   cofinality lower bounds $\kappa < \kappa^{\mathrm{cf}(\kappa)}$,
   $\kappa < \mathrm{cf}(2^\kappa)$, $\lambda < \mathrm{cf}(\kappa^\lambda)$, and the refutation
   $2^{\aleph_0} \ne \aleph_\omega$.
2. **Regularity and singularity API**: regularity of successor cardinals, cofinality
   characterizations, and the short-sum characterization of regularity.
3. **Hausdorff's recursion and Bernstein's formula**:
   $(\kappa^+)^\lambda = \kappa^\lambda \cdot \kappa^+$ for $\kappa \ge \aleph_0$ and
   $\lambda \ne 0$, and Bernstein's iterated successor formula
   $\aleph_n^\lambda = 2^\lambda \cdot \aleph_n$ for $\lambda \ge \aleph_0$.
4. **The gimel function $\gimel(\kappa) = \kappa^{\mathrm{cf}(\kappa)}$**: definition, boundary
   evaluations at finite cardinals, $\aleph_0$, regular cardinals, and successor cardinals,
   monotonicity bounds, and König's strict inequality $\kappa < \gimel(\kappa)$.
5. **Tarski–Bukovský–Hechler reduction and Bukovský's continuum theorem**: all four cases and the
   combined trichotomy for $\kappa^\lambda$ ($\aleph_0 \le \kappa, \lambda$), together with
   Bukovský's theorem on $2^\kappa$ for singular $\kappa$.

## Main definitions

- `PaperLib.SetTheory.Cofinality.gimel`: the gimel function
  $\gimel(\kappa) := \kappa^{\mathrm{cf}(\kappa)}$ on `Cardinal.{u}`.

## Main results

- `PaperLib.SetTheory.Cofinality.konig_sum_lt_prod_cardinal`,
  `PaperLib.SetTheory.Cofinality.konig_iSup_lt_prod_cardinal`,
  `PaperLib.SetTheory.Cofinality.konig_sum_lt_pow_cardinal`,
  `PaperLib.SetTheory.Cofinality.cardinal_lt_pow_cofinality`,
  `PaperLib.SetTheory.Cofinality.cof_twoPow_gt_cardinal`,
  `PaperLib.SetTheory.Cofinality.cof_pow_gt_exponent`,
  `PaperLib.SetTheory.Cofinality.twoPow_ne_of_cof_le`,
  `PaperLib.SetTheory.Cofinality.twoPow_aleph0_ne_aleph_omega0`: König's inequality, cofinality
  lower bounds, and $2^{\aleph_0} \ne \aleph_\omega$.
- `PaperLib.SetTheory.Cofinality.isRegular_succCardinal`,
  `PaperLib.SetTheory.Cofinality.cof_ord_succCardinal`,
  `PaperLib.SetTheory.Cofinality.cof_ord_isRegular`,
  `PaperLib.SetTheory.Cofinality.isRegular_iff_sum_lt`,
  `PaperLib.SetTheory.Cofinality.isSingular_iff_cof_lt`: regularity and singularity
  characterizations.
- `PaperLib.SetTheory.Cofinality.hausdorff_succCardinal_pow`,
  `PaperLib.SetTheory.Cofinality.bernstein_aleph_nat_pow`: Hausdorff's recursion and Bernstein's
  iterated successor power formula.
- `PaperLib.SetTheory.Cofinality.gimel_def`, `PaperLib.SetTheory.Cofinality.gimel_zero`,
  `PaperLib.SetTheory.Cofinality.gimel_one`, `PaperLib.SetTheory.Cofinality.gimel_of_pos_lt_aleph0`,
  `PaperLib.SetTheory.Cofinality.gimel_le_twoPow`,
  `PaperLib.SetTheory.Cofinality.gimel_le_pow_of_cof_le`, `PaperLib.SetTheory.Cofinality.lt_gimel`,
  `PaperLib.SetTheory.Cofinality.gimel_of_isRegular`, `PaperLib.SetTheory.Cofinality.gimel_aleph0`,
  `PaperLib.SetTheory.Cofinality.gimel_succ`: API for `gimel`.
- `PaperLib.SetTheory.Cofinality.pow_eq_twoPow_of_le`,
  `PaperLib.SetTheory.Cofinality.pow_eq_of_exists_lt_pow_le`,
  `PaperLib.SetTheory.Cofinality.pow_eq_self_of_forall_pow_lt_of_lt_cof`,
  `PaperLib.SetTheory.Cofinality.pow_eq_gimel_of_forall_pow_lt_of_cof_le`,
  `PaperLib.SetTheory.Cofinality.tarski_bukovsky_pow_trichotomy`,
  `PaperLib.SetTheory.Cofinality.bukovsky_twoPow_singular`: Tarski–Bukovský–Hechler reduction and
  Bukovský's theorem on $2^\kappa$ for singular cardinals.

## References

* T. Jech, *Set Theory* (2003), Springer Monographs in Mathematics, Chapter 5, ISBN
  978-3-540-44085-7.

## Tags

cardinal arithmetic, cofinality, König's theorem, Hausdorff's formula, gimel function,
Bukovský's theorem
-/

public section

open Cardinal Function Order Ordinal Set
open scoped Cardinal Ordinal

universe u

namespace PaperLib.SetTheory.Cofinality

/-! ### Private Helpers -/

private lemma noMaxOrder_ord_toType {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    NoMaxOrder κ.ord.ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (Cardinal.isSuccLimit_ord hκ).isSuccPrelimit

private lemma exists_lt_of_forall_lt_cof_ord {μ κ : Cardinal.{u}} (hμ : μ < κ.ord.cof)
    (f : μ.ord.ToType → κ.ord.ToType) : ∃ x : κ.ord.ToType, ∀ i, f i < x := by
  by_contra! hcof
  have hiscof : IsCofinal (Set.range f) := fun a ↦
    let ⟨b, hb⟩ := hcof a
    ⟨f b, Set.mem_range_self b, hb⟩
  have hle := Order.cof_le hiscof
  rw [Ordinal.cof_toType] at hle
  exact (hle.trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType μ))).not_gt hμ

private lemma pow_le_mul_of_lt_cof_ord {κ lam B : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hcof : lam < κ.ord.cof) (hsub : ∀ μ < κ, μ ^ lam ≤ B) :
    κ ^ lam ≤ κ * B := by
  choose b hb using fun f : lam.ord.ToType → κ.ord.ToType ↦
    exists_lt_of_forall_lt_cof_ord hcof f
  let Φ : (lam.ord.ToType → κ.ord.ToType) → Σ x : κ.ord.ToType, (lam.ord.ToType → Set.Iic x) :=
    fun f ↦ ⟨b f, fun i ↦ ⟨f i, (hb f i).le⟩⟩
  have hΦ : Injective Φ := by
    intro f g hfg
    funext i
    exact congr_arg
      (fun p : Σ x : κ.ord.ToType, (lam.ord.ToType → Set.Iic x) ↦ (p.2 i).1) hfg
  have hpiece : ∀ x : κ.ord.ToType, #(lam.ord.ToType → Set.Iic x) ≤ B := by
    intro x
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    have hx_lt : #(Set.Iic x) < κ :=
      (Cardinal.mk_Iic_lt x
        (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
        (by rw [Cardinal.mk_ord_toType]; exact hκ)).trans_eq
        (Cardinal.mk_ord_toType κ)
    exact hsub #(Set.Iic x) hx_lt
  have h_arrow : κ ^ lam = #(lam.ord.ToType → κ.ord.ToType) := by
    rw [← Cardinal.power_def, Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
  calc κ ^ lam = #(lam.ord.ToType → κ.ord.ToType) := h_arrow
    _ ≤ #(Σ x : κ.ord.ToType, (lam.ord.ToType → Set.Iic x)) := Cardinal.mk_le_of_injective hΦ
    _ = Cardinal.sum (fun x : κ.ord.ToType ↦ #(lam.ord.ToType → Set.Iic x)) := Cardinal.mk_sigma _
    _ ≤ #κ.ord.ToType * ⨆ x : κ.ord.ToType, #(lam.ord.ToType → Set.Iic x) :=
          Cardinal.sum_le_mk_mul_iSup _
    _ ≤ κ * B := by
          rw [Cardinal.mk_ord_toType]
          exact mul_le_mul' le_rfl (ciSup_le' hpiece)

/-! ### 1. König's Sum-Product Theorem and Cofinality Bounds -/

section KonigInequalities

/-- **König's theorem**: for any family of cardinals `κ lam : ι → Cardinal.{u}` with
`∀ i, κ i < lam i`, the cardinal sum is strictly smaller than the cardinal product:
$\sum_{i \in \iota} \kappa_i < \prod_{i \in \iota} \lambda_i$. -/
theorem konig_sum_lt_prod_cardinal {ι : Type u} (κ lam : ι → Cardinal.{u})
    (h : ∀ i, κ i < lam i) :
    Cardinal.sum κ < Cardinal.prod lam :=
  Cardinal.sum_lt_prod κ lam h

/-- **König's supremum-product bound**: if `∀ i, κ i < lam i`, then
$\sup_{i \in \iota} \kappa_i < \prod_{i \in \iota} \lambda_i$. -/
theorem konig_iSup_lt_prod_cardinal {ι : Type u} (κ lam : ι → Cardinal.{u})
    (h : ∀ i, κ i < lam i) :
    (⨆ i, κ i) < Cardinal.prod lam := by
  have h1 : Cardinal.lift.{u} (⨆ i, κ i) ≤ Cardinal.sum κ :=
    Cardinal.lift_iSup_le_sum κ
  rw [Cardinal.lift_id] at h1
  exact h1.trans_lt (konig_sum_lt_prod_cardinal κ lam h)

/-- **König's sum-power bound**: if `∀ i, κ i < μ`, then
$\sum_{i \in \iota} \kappa_i < \mu^{\#\iota}$. -/
theorem konig_sum_lt_pow_cardinal {ι : Type u} (κ : ι → Cardinal.{u}) (μ : Cardinal.{u})
    (h : ∀ i, κ i < μ) :
    Cardinal.sum κ < μ ^ (#ι) := by
  have hprod : Cardinal.prod (fun _ : ι ↦ μ) = μ ^ (#ι) := by
    simp only [Cardinal.prod_const, Cardinal.lift_id]
  rw [← hprod]
  exact konig_sum_lt_prod_cardinal κ (fun _ ↦ μ) h

/-- For every infinite cardinal $\kappa \ge \aleph_0$, $\kappa < \kappa^{\mathrm{cf}(\kappa)}$. -/
theorem cardinal_lt_pow_cofinality {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    κ < κ ^ κ.ord.cof :=
  Cardinal.lt_power_cof_ord hκ

/-- For every infinite cardinal $\kappa \ge \aleph_0$, $\kappa < \mathrm{cf}(2^\kappa)$. -/
theorem cof_twoPow_gt_cardinal {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    κ < ((2 : Cardinal.{u}) ^ κ).ord.cof :=
  Cardinal.lt_cof_ord_power hκ one_lt_two

/-- For any cardinals $1 < \kappa$ and $\aleph_0 \le \lambda$,
$\lambda < \mathrm{cf}(\kappa^\lambda)$. -/
theorem cof_pow_gt_exponent {κ lam : Cardinal.{u}} (hκ : 1 < κ) (hlam : ℵ₀ ≤ lam) :
    lam < (κ ^ lam).ord.cof :=
  Cardinal.lt_cof_ord_power hlam hκ

/-- If $\mathrm{cf}(\mu) \le \kappa$ with $\aleph_0 \le \kappa$, then $2^\kappa \ne \mu$. -/
theorem twoPow_ne_of_cof_le {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hcof : μ.ord.cof ≤ κ) :
    (2 : Cardinal.{u}) ^ κ ≠ μ := by
  intro heq
  have hlt := cof_twoPow_gt_cardinal hκ
  rw [heq] at hlt
  exact hlt.not_ge hcof

/-- Explicit ruling out of $2^{\aleph_0} = \aleph_\omega$: since
$\mathrm{cf}(\aleph_\omega) = \aleph_0 < \mathrm{cf}(2^{\aleph_0})$, we have
$2^{\aleph_0} \ne \aleph_\omega$. -/
theorem twoPow_aleph0_ne_aleph_omega0 :
    (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≠ ℵ_ (ω : Ordinal.{u}) := by
  apply twoPow_ne_of_cof_le le_rfl
  rw [Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]

-- Non-vacuity witness for König's sum-product theorem on `ULift.{u} ℕ`.
example :
    Cardinal.sum (fun n : ULift.{u} ℕ ↦ (n.down : Cardinal.{u})) <
      Cardinal.prod (fun n : ULift.{u} ℕ ↦ ((n.down + 1 : ℕ) : Cardinal.{u})) :=
  konig_sum_lt_prod_cardinal _ _ fun n ↦ Nat.cast_lt.mpr (Nat.lt_succ_self n.down)

end KonigInequalities

/-! ### 2. Regularity and Singularity API -/

section RegularAndSingular

/-- Every infinite successor cardinal $\kappa^+$ ($\aleph_0 \le \kappa$) is regular. -/
theorem isRegular_succCardinal {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (Order.succ κ).IsRegular :=
  Cardinal.isRegular_succ hκ

/-- For every infinite cardinal $\kappa \ge \aleph_0$, $\mathrm{cf}(\kappa^+) = \kappa^+$. -/
theorem cof_ord_succCardinal {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (Order.succ κ).ord.cof = Order.succ κ :=
  (isRegular_succCardinal hκ).cof_ord

/-- Every regular cardinal satisfies $\mathrm{cf}(\kappa) = \kappa$. -/
theorem cof_ord_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    κ.ord.cof = κ :=
  hκ.cof_ord

/-- Characterization of regularity for infinite cardinals $\kappa \ge \aleph_0$: $\kappa$ is
regular if and only if for every index type $\iota$ with $\#\iota < \kappa$ and every family
$f : \iota \to \mathrm{Cardinal}$ with $\forall i, f(i) < \kappa$, we have
$\sum_{i \in \iota} f(i) < \kappa$. -/
theorem isRegular_iff_sum_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    κ.IsRegular ↔
      ∀ (ι : Type u), #ι < κ → ∀ f : ι → Cardinal.{u}, (∀ i, f i < κ) →
        Cardinal.sum f < κ := by
  refine ⟨fun hreg ι hι f hf ↦ Cardinal.sum_lt_of_isRegular hreg hι hf, fun H ↦ ?_⟩
  refine ⟨hκ, ?_⟩
  by_contra! hcof
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  obtain ⟨s, hs_cof, hs_mk⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at hs_mk
  have hs_lt : #s < κ := hs_mk.symm ▸ hcof
  have hunion : (⋃ x : s, Set.Iio x.1) = Set.univ := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
    obtain ⟨b, hab⟩ := exists_gt a
    obtain ⟨c, hc, hbc⟩ := hs_cof b
    exact ⟨⟨c, hc⟩, hab.trans_le hbc⟩
  have hlt_each : ∀ x : s, #(Set.Iio x.1) < κ := fun x ↦
    (Cardinal.mk_Iio_lt x.1 (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType κ)
  have hsum_lt : Cardinal.sum (fun x : s ↦ #(Set.Iio x.1)) < κ :=
    H s hs_lt (fun x ↦ #(Set.Iio x.1)) hlt_each
  have hle_sum : κ ≤ Cardinal.sum (fun x : s ↦ #(Set.Iio x.1)) := by
    calc κ = #κ.ord.ToType := (Cardinal.mk_ord_toType κ).symm
      _ = #(Set.univ : Set κ.ord.ToType) := Cardinal.mk_univ.symm
      _ = #(⋃ x : s, Set.Iio x.1) := by rw [hunion]
      _ ≤ Cardinal.sum (fun x : s ↦ #(Set.Iio x.1)) := Cardinal.mk_iUnion_le_sum_mk
  exact hsum_lt.not_ge hle_sum

/-- Characterization of singularity for infinite cardinals $\kappa \ge \aleph_0$: $\kappa$ is
singular if and only if $\mathrm{cf}(\kappa) < \kappa$. -/
theorem isSingular_iff_cof_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    κ.IsSingular ↔ κ.ord.cof < κ :=
  ⟨fun hsing ↦ hsing.cof_ord_lt, fun hcof ↦ ⟨hκ, hcof.ne⟩⟩

-- Positive regularity and singularity sanity checks.
example : (ℵ₀ : Cardinal.{u}).IsRegular := Cardinal.isRegular_aleph0

example : (ℵ₁ : Cardinal.{u}).IsRegular := Cardinal.isRegular_aleph_one

example : (ℵ_ (ω : Ordinal.{u})).IsSingular ∧ ¬ (ℵ_ (ω : Ordinal.{u})).IsRegular :=
  ⟨Cardinal.isSingular_aleph_omega0, Cardinal.isSingular_aleph_omega0.not_isRegular⟩

-- Finite cardinals are neither regular nor singular: sharpness witness at `0`.
example : ¬ (0 : Cardinal.{u}).IsRegular ∧ ¬ (0 : Cardinal.{u}).IsSingular :=
  ⟨fun h ↦ h.ne_zero rfl, fun h ↦ h.pos.false⟩

end RegularAndSingular

/-! ### 3. Hausdorff's Recursion and Bernstein's Iterated Successor Formula -/

section HausdorffBernstein

/-- **Hausdorff's recursion formula**: for every infinite cardinal $\kappa \ge \aleph_0$ and every
nonzero cardinal $\lambda \ne 0$,
$(\kappa^+)^\lambda = \kappa^\lambda \cdot \kappa^+$. -/
theorem hausdorff_succCardinal_pow {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hlam : lam ≠ 0) :
    (Order.succ κ) ^ lam = κ ^ lam * Order.succ κ := by
  have hsucc_inf : ℵ₀ ≤ Order.succ κ := hκ.trans (Order.le_succ κ)
  have hsucc_pos : 0 < Order.succ κ := Cardinal.succ_pos κ
  have h1_le_lam : (1 : Cardinal.{u}) ≤ lam := Cardinal.one_le_iff_ne_zero.mpr hlam
  rcases le_or_gt (Order.succ κ) lam with hle | hlt
  · have hlam_inf : ℵ₀ ≤ lam := hsucc_inf.trans hle
    have hpow1 : (Order.succ κ) ^ lam = (2 : Cardinal.{u}) ^ lam :=
      Cardinal.power_eq_two_power hlam_inf
        (Cardinal.two_le_iff_one_lt.mpr (one_lt_aleph0.trans_le hsucc_inf)) hle
    have hpow2 : κ ^ lam = (2 : Cardinal.{u}) ^ lam :=
      Cardinal.power_eq_two_power hlam_inf
        (Cardinal.two_le_iff_one_lt.mpr (one_lt_aleph0.trans_le hκ))
        ((Order.le_succ κ).trans hle)
    rw [hpow1, hpow2]
    exact (Cardinal.mul_eq_left (hlam_inf.trans (Cardinal.cantor lam).le)
      (hle.trans (Cardinal.cantor lam).le) hsucc_pos.ne').symm
  · apply le_antisymm
    · have hcof_lt : lam < (Order.succ κ).ord.cof := by
        rw [(isRegular_succCardinal hκ).cof_ord]
        exact hlt
      exact (pow_le_mul_of_lt_cof_ord hsucc_inf hcof_lt fun μ hμ ↦
        Cardinal.power_le_power_right (Order.le_of_lt_succ hμ)).trans_eq (mul_comm _ _)
    · have hκ_le : κ ^ lam ≤ (Order.succ κ) ^ lam :=
        Cardinal.power_le_power_right (Order.le_succ κ)
      have hsucc_le : Order.succ κ ≤ (Order.succ κ) ^ lam :=
        Cardinal.self_le_power (Order.succ κ) h1_le_lam
      exact Cardinal.mul_le_of_le (hsucc_inf.trans hsucc_le) hκ_le hsucc_le

-- Sharpness counterexample for Hausdorff's recursion formula at `lam = 0`:
-- `(ℵ₀⁺)^0 = 1 ≠ ℵ₀^0 * ℵ₀⁺ = ℵ₁`.
example :
    (Order.succ (ℵ₀ : Cardinal.{u})) ^ (0 : Cardinal.{u}) ≠
      (ℵ₀ : Cardinal.{u}) ^ (0 : Cardinal.{u}) * Order.succ (ℵ₀ : Cardinal.{u}) := by
  rw [Cardinal.power_zero, Cardinal.power_zero, one_mul]
  exact (one_lt_aleph0.trans (Order.lt_succ (ℵ₀ : Cardinal.{u}))).ne

/-- **Bernstein's iterated successor formula**: for every natural number $n$ and every infinite
cardinal $\lambda \ge \aleph_0$,
$\aleph_n^\lambda = 2^\lambda \cdot \aleph_n$. -/
theorem bernstein_aleph_nat_pow (n : ℕ) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) :
    (ℵ_ (n : Ordinal.{u})) ^ lam = (2 : Cardinal.{u}) ^ lam * ℵ_ (n : Ordinal.{u}) := by
  have hlam_ne : lam ≠ 0 := (aleph0_pos.trans_le hlam).ne'
  induction n with
  | zero =>
    rw [Nat.cast_zero, Cardinal.aleph_zero]
    have hpow : (ℵ₀ : Cardinal.{u}) ^ lam = (2 : Cardinal.{u}) ^ lam :=
      Cardinal.power_eq_two_power hlam (Cardinal.two_le_iff_one_lt.mpr one_lt_aleph0) hlam
    rw [hpow]
    exact (Cardinal.mul_eq_left (hlam.trans (Cardinal.cantor lam).le)
      (hlam.trans (Cardinal.cantor lam).le) aleph0_ne_zero).symm
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : Ordinal.{u}) = (k : Ordinal.{u}) + 1 := Nat.cast_succ k
    rw [hcast, ← Cardinal.succ_aleph (k : Ordinal.{u})]
    rw [hausdorff_succCardinal_pow (Cardinal.aleph0_le_aleph _) hlam_ne, ih, mul_assoc]
    have hmul : ℵ_ (k : Ordinal.{u}) * Order.succ (ℵ_ (k : Ordinal.{u})) =
        Order.succ (ℵ_ (k : Ordinal.{u})) :=
      Cardinal.mul_eq_right
        ((Cardinal.aleph0_le_aleph _).trans (Order.le_succ _))
        (Order.le_succ _)
        (Cardinal.aleph_pos _).ne'
    rw [hmul]

end HausdorffBernstein

/-! ### 4. The Gimel Function $\gimel(\kappa) = \kappa^{\mathrm{cf}(\kappa)}$ -/

section GimelFunction

/-- The **gimel function** $\gimel(\kappa) := \kappa^{\mathrm{cf}(\kappa)}$ on cardinals. -/
noncomputable def gimel (κ : Cardinal.{u}) : Cardinal.{u} :=
  κ ^ κ.ord.cof

/-- Definitional unfolding of `gimel`. -/
theorem gimel_def (κ : Cardinal.{u}) : gimel κ = κ ^ κ.ord.cof := by
  rw [gimel]

/-- Evaluation of $\gimel$ at $0$: $\gimel(0) = 1$. -/
@[simp]
theorem gimel_zero : gimel (0 : Cardinal.{u}) = 1 := by
  rw [gimel_def, Cardinal.ord_zero, Ordinal.cof_zero, Cardinal.power_zero]

/-- Evaluation of $\gimel$ at $1$: $\gimel(1) = 1$. -/
@[simp]
theorem gimel_one : gimel (1 : Cardinal.{u}) = 1 := by
  rw [gimel_def, Cardinal.one_power]

/-- For every nonzero finite cardinal $0 < \kappa < \aleph_0$, $\gimel(\kappa) = \kappa$. -/
theorem gimel_of_pos_lt_aleph0 {κ : Cardinal.{u}} (h0 : 0 < κ) (hκ : κ < ℵ₀) :
    gimel κ = κ := by
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hκ
  rcases eq_or_ne n 0 with rfl | hn
  · exact absurd h0 (by simp)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hcof : ((m + 1 : ℕ) : Cardinal.{u}).ord.cof = 1 := by
      rw [Cardinal.ord_natCast, Nat.cast_succ, Ordinal.cof_add_one]
    rw [gimel_def, hcof, Cardinal.power_one]

/-- For every infinite cardinal $\kappa \ge \aleph_0$, $\gimel(\kappa) \le 2^\kappa$. -/
theorem gimel_le_twoPow {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    gimel κ ≤ (2 : Cardinal.{u}) ^ κ := by
  rw [gimel_def]
  exact (Cardinal.power_le_power_left (aleph0_pos.trans_le hκ).ne'
    (Ordinal.cof_ord_le κ)).trans_eq (Cardinal.power_self_eq hκ)

/-- If $\kappa \ne 0$ and $\mathrm{cf}(\kappa) \le \lambda$, then
$\gimel(\kappa) \le \kappa^\lambda$. -/
theorem gimel_le_pow_of_cof_le {κ lam : Cardinal.{u}} (hκ : κ ≠ 0) (hcof : κ.ord.cof ≤ lam) :
    gimel κ ≤ κ ^ lam := by
  rw [gimel_def]
  exact Cardinal.power_le_power_left hκ hcof

/-- For every infinite cardinal $\kappa \ge \aleph_0$, $\kappa < \gimel(\kappa)$ by König's
theorem. -/
theorem lt_gimel {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : κ < gimel κ := by
  rw [gimel_def]
  exact cardinal_lt_pow_cofinality hκ

/-- For every regular cardinal $\kappa$, $\gimel(\kappa) = 2^\kappa$. -/
theorem gimel_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    gimel κ = (2 : Cardinal.{u}) ^ κ := by
  rw [gimel_def, hκ.cof_ord, Cardinal.power_self_eq hκ.aleph0_le]

/-- Evaluation of $\gimel$ at $\aleph_0$: $\gimel(\aleph_0) = 2^{\aleph_0}$. -/
@[grind =]
theorem gimel_aleph0 : gimel (ℵ₀ : Cardinal.{u}) = (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) :=
  gimel_of_isRegular Cardinal.isRegular_aleph0

/-- Evaluation of $\gimel$ on infinite successor cardinals: $\gimel(\kappa^+) = 2^{\kappa^+}$ for
$\aleph_0 \le \kappa$. -/
theorem gimel_succ {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    gimel (Order.succ κ) = (2 : Cardinal.{u}) ^ Order.succ κ :=
  gimel_of_isRegular (isRegular_succCardinal hκ)

-- Non-vacuity and sharpness witness for `gimel`: `ℵ₀ < gimel ℵ₀`, whereas
-- `gimel 1 = 1` and `gimel 2 = 2` on finite cardinals.
example :
    (ℵ₀ : Cardinal.{u}) < gimel (ℵ₀ : Cardinal.{u}) ∧
      gimel (1 : Cardinal.{u}) = 1 ∧
      gimel (2 : Cardinal.{u}) = 2 :=
  ⟨lt_gimel le_rfl, gimel_one, gimel_of_pos_lt_aleph0 zero_lt_two ofNat_lt_aleph0⟩

end GimelFunction

/-! ### 5. Tarski–Bukovský–Hechler Cardinal Exponentiation Reduction -/

section TarskiBukovskyHechler

/-- **Case 1 of Tarski–Bukovský–Hechler**: if $\aleph_0 \le \kappa$ and $\kappa \le \lambda$, then
$\kappa^\lambda = 2^\lambda$. -/
theorem pow_eq_twoPow_of_le {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hle : κ ≤ lam) :
    κ ^ lam = (2 : Cardinal.{u}) ^ lam :=
  Cardinal.power_eq_two_power (hκ.trans hle)
    (Cardinal.two_le_iff_one_lt.mpr (one_lt_aleph0.trans_le hκ)) hle

/-- **Case 2 of Tarski–Bukovský–Hechler**: if $\lambda < \kappa$, $\aleph_0 \le \lambda$, and
there exists $\mu < \kappa$ with $\kappa \le \mu^\lambda$, then $\kappa^\lambda = \mu^\lambda$. -/
theorem pow_eq_of_exists_lt_pow_le {κ lam μ : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    (hμ : μ < κ) (hle : κ ≤ μ ^ lam) :
    κ ^ lam = μ ^ lam := by
  refine le_antisymm ?_ (Cardinal.power_le_power_right hμ.le)
  calc κ ^ lam ≤ (μ ^ lam) ^ lam := Cardinal.power_le_power_right hle
    _ = μ ^ (lam * lam) := Cardinal.power_mul.symm
    _ = μ ^ lam := by rw [Cardinal.mul_eq_self hlam]

/-- **Case 3 of Tarski–Bukovský–Hechler**: if $\lambda < \kappa$, $\aleph_0 \le \lambda$,
$\forall \mu < \kappa,\; \mu^\lambda < \kappa$, and $\lambda < \mathrm{cf}(\kappa)$, then
$\kappa^\lambda = \kappa$. -/
theorem pow_eq_self_of_forall_pow_lt_of_lt_cof {κ lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    (hlt : lam < κ) (hsub : ∀ μ < κ, μ ^ lam < κ) (hcof : lam < κ.ord.cof) :
    κ ^ lam = κ := by
  have hκ_inf : ℵ₀ ≤ κ := hlam.trans hlt.le
  have hκ_ne : κ ≠ 0 := (aleph0_pos.trans_le hκ_inf).ne'
  have h1_le_lam : (1 : Cardinal.{u}) ≤ lam := one_lt_aleph0.le.trans hlam
  refine le_antisymm ?_ (by simpa only [Cardinal.power_one] using
    Cardinal.power_le_power_left hκ_ne h1_le_lam)
  exact (pow_le_mul_of_lt_cof_ord hκ_inf hcof fun μ hμ ↦ (hsub μ hμ).le).trans_eq
    (Cardinal.mul_eq_self hκ_inf)

/-- **Case 4 of Tarski–Bukovský–Hechler**: if $\lambda < \kappa$, $\aleph_0 \le \lambda$,
$\forall \mu < \kappa,\; \mu^\lambda < \kappa$, and $\mathrm{cf}(\kappa) \le \lambda$, then
$\kappa^\lambda = \gimel(\kappa)$ (via decomposing functions $\lambda \to \kappa$ into
$\mathrm{cf}(\kappa)$-many partial functions into levels $< \kappa$). -/
theorem pow_eq_gimel_of_forall_pow_lt_of_cof_le {κ lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    (hlt : lam < κ) (hsub : ∀ μ < κ, μ ^ lam < κ) (hcof : κ.ord.cof ≤ lam) :
    κ ^ lam = gimel κ := by
  have hκ_inf : ℵ₀ ≤ κ := hlam.trans hlt.le
  have hκ_ne : κ ≠ 0 := (aleph0_pos.trans_le hκ_inf).ne'
  refine le_antisymm ?_ (gimel_le_pow_of_cof_le hκ_ne hcof)
  obtain ⟨C, hC_cof, hC_type⟩ := Ordinal.exists_ord_cof_eq κ.ord.ToType
  have hC_mk : #C = κ.ord.cof := by
    rw [← Ordinal.card_type (· < · : C → C → Prop), hC_type, Ordinal.cof_toType, Cardinal.card_ord]
  let Ψ : (lam.ord.ToType → κ.ord.ToType) → ∀ c : C, lam.ord.ToType → Option (Set.Iic c.1) :=
    fun f c i ↦ if h : f i ≤ c.1 then some ⟨f i, h⟩ else none
  have hΨ : Injective Ψ := by
    intro f g hfg
    funext i
    obtain ⟨c, hcC, hic⟩ := hC_cof (f i)
    have hci : Ψ f ⟨c, hcC⟩ i = Ψ g ⟨c, hcC⟩ i :=
      congr_fun (congr_fun hfg ⟨c, hcC⟩) i
    simp only [Ψ, hic, dite_true] at hci
    split_ifs at hci with hgi
    · exact congr_arg Subtype.val (Option.some.inj hci)
  have hpiece : ∀ c : C, #(lam.ord.ToType → Option (Set.Iic c.1)) ≤ κ := by
    intro c
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType,
      Cardinal.mk_option]
    have hc_lt : #(Set.Iic c.1) < κ :=
      (Cardinal.mk_Iic_lt c.1
        (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
        (by rw [Cardinal.mk_ord_toType]; exact hκ_inf)).trans_eq
        (Cardinal.mk_ord_toType κ)
    have hc1_lt : #(Set.Iic c.1) + 1 < κ := Cardinal.add_one_lt_of_lt hκ_inf hc_lt
    exact (hsub (#(Set.Iic c.1) + 1) hc1_lt).le
  have h_arrow : κ ^ lam = #(lam.ord.ToType → κ.ord.ToType) := by
    rw [← Cardinal.power_def, Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
  calc κ ^ lam = #(lam.ord.ToType → κ.ord.ToType) := h_arrow
    _ ≤ #(∀ c : C, lam.ord.ToType → Option (Set.Iic c.1)) := Cardinal.mk_le_of_injective hΨ
    _ = Cardinal.prod (fun c : C ↦ #(lam.ord.ToType → Option (Set.Iic c.1))) := Cardinal.mk_pi _
    _ ≤ Cardinal.prod (fun _ : C ↦ κ) := Cardinal.prod_le_prod _ _ hpiece
    _ = κ ^ κ.ord.cof := by simp only [Cardinal.prod_const, Cardinal.lift_id, hC_mk]
    _ = gimel κ := (gimel_def κ).symm

/-- **Tarski–Bukovský–Hechler reduction theorem**: for all infinite cardinals
$\aleph_0 \le \kappa, \lambda$:
1. If $\kappa \le \lambda$, then $\kappa^\lambda = 2^\lambda$.
2. If $\lambda < \kappa$ and $\exists \mu < \kappa,\; \kappa \le \mu^\lambda$, then
   $\kappa^\lambda = \mu^\lambda$ for any such $\mu < \kappa$.
3. If $\lambda < \kappa$ and $\forall \mu < \kappa,\; \mu^\lambda < \kappa$, then
   $\kappa^\lambda = \kappa$ when $\lambda < \mathrm{cf}(\kappa)$ and
   $\kappa^\lambda = \gimel(\kappa)$ when $\mathrm{cf}(\kappa) \le \lambda$. -/
theorem tarski_bukovsky_pow_trichotomy {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hlam : ℵ₀ ≤ lam) :
    (κ ≤ lam → κ ^ lam = (2 : Cardinal.{u}) ^ lam) ∧
    (lam < κ → (∃ μ < κ, κ ≤ μ ^ lam) → ∃ μ < κ, κ ^ lam = μ ^ lam) ∧
    (lam < κ → (∀ μ < κ, μ ^ lam < κ) →
      κ ^ lam = if lam < κ.ord.cof then κ else gimel κ) := by
  refine ⟨fun hle ↦ pow_eq_twoPow_of_le hκ hle,
    fun _ ⟨μ, hμ, hle⟩ ↦ ⟨μ, hμ, pow_eq_of_exists_lt_pow_le hlam hμ hle⟩,
    fun hlt hsub ↦ ?_⟩
  split_ifs with hcof
  · exact pow_eq_self_of_forall_pow_lt_of_lt_cof hlam hlt hsub hcof
  · exact pow_eq_gimel_of_forall_pow_lt_of_cof_le hlam hlt hsub (le_of_not_gt hcof)

/-- Helper for Bukovský's theorem: when $\theta \mapsto 2^\theta$ is not eventually constant below
a singular cardinal $\kappa$, we have $\mathrm{cf}(2^{<\kappa}) = \mathrm{cf}(\kappa)$. -/
private lemma cof_two_powerlt_eq_cof_of_not_eventuallyConst {κ : Cardinal.{u}}
    (hnot : ∀ θ₀ < κ, ∃ θ < κ, θ₀ ≤ θ ∧ (2 : Cardinal.{u}) ^ θ₀ < (2 : Cardinal.{u}) ^ θ) :
    ((2 : Cardinal.{u}) ^< κ).ord.cof = κ.ord.cof := by
  set lam := (2 : Cardinal.{u}) ^< κ
  let eκ : κ.ord.ToType ≃o Set.Iio κ.ord := Ordinal.ToType.mk.symm
  let eL : lam.ord.ToType ≃o Set.Iio lam.ord := Ordinal.ToType.mk.symm
  apply le_antisymm
  · -- Step 1: transfer a cofinal subset of `κ.ord.ToType` to `(2 ^< κ).ord.ToType`.
    obtain ⟨C, hC_cof, hC_mk⟩ := Order.exists_cof_eq κ.ord.ToType
    rw [Ordinal.cof_toType] at hC_mk
    have hlt_pow : ∀ c : C, ((2 : Cardinal.{u}) ^ (eκ c.1).1.card).ord < lam.ord := fun c ↦
      Cardinal.ord_lt_ord.mpr
        (Cardinal.two_power_lt_two_powerlt_of_not_eventuallyConst hnot
          (Cardinal.lt_ord.mp (eκ c.1).2))
    let S : Set lam.ord.ToType :=
      Set.range fun c : C ↦ eL.symm ⟨((2 : Cardinal.{u}) ^ (eκ c.1).1.card).ord, hlt_pow c⟩
    have hS_cof : IsCofinal S := by
      intro x
      have hx_lt : (eL x).1.card < lam := Cardinal.lt_ord.mp (eL x).2
      obtain ⟨θ, hθκ, hle_x⟩ : ∃ θ < κ, (eL x).1.card < (2 : Cardinal.{u}) ^ θ := by
        by_contra! hall
        exact hx_lt.not_ge (Cardinal.powerlt_le.mpr hall)
      let y₀ : κ.ord.ToType := eκ.symm ⟨θ.ord, Cardinal.ord_lt_ord.mpr hθκ⟩
      obtain ⟨c, hcC, hyc⟩ := hC_cof y₀
      refine ⟨eL.symm ⟨((2 : Cardinal.{u}) ^ (eκ c).1.card).ord, hlt_pow ⟨c, hcC⟩⟩,
        ⟨⟨c, hcC⟩, rfl⟩, ?_⟩
      have hord_y₀ : θ.ord ≤ (eκ c).1 := by
        have hmono : (eκ y₀).1 ≤ (eκ c).1 := Subtype.coe_le_coe.mpr (eκ.monotone hyc)
        simpa only [y₀, OrderIso.apply_symm_apply] using hmono
      have hθ_le : θ ≤ (eκ c).1.card := by
        simpa only [Cardinal.card_ord] using Ordinal.card_le_card hord_y₀
      have hlt_card : (eL x).1.card < (2 : Cardinal.{u}) ^ (eκ c).1.card :=
        hle_x.trans_le (Cardinal.power_le_power_left two_ne_zero hθ_le)
      have hord_le : (eL x).1 ≤ ((2 : Cardinal.{u}) ^ (eκ c).1.card).ord :=
        (Cardinal.lt_ord.mpr hlt_card).le
      refine eL.le_iff_le.mp (Subtype.coe_le_coe.mp ?_)
      rw [OrderIso.apply_symm_apply]
      exact hord_le
    have hle := Order.cof_le hS_cof
    rw [Ordinal.cof_toType] at hle
    exact hle.trans (Cardinal.mk_range_le.trans_eq hC_mk)
  · -- Step 2: pull back a cofinal subset of `(2 ^< κ).ord.ToType` into `κ.ord.ToType`.
    obtain ⟨S, hS_cof, hS_mk⟩ := Order.exists_cof_eq lam.ord.ToType
    rw [Ordinal.cof_toType] at hS_mk
    have hex : ∀ s : S, ∃ θ < κ, (eL s.1).1.card < (2 : Cardinal.{u}) ^ θ := by
      intro s
      have hs_lt : (eL s.1).1.card < lam := Cardinal.lt_ord.mp (eL s.1).2
      by_contra! hall
      exact hs_lt.not_ge (Cardinal.powerlt_le.mpr hall)
    choose θf hθf_lt hθf_gt using hex
    let C : Set κ.ord.ToType :=
      Set.range fun s : S ↦ eκ.symm ⟨(θf s).ord, Cardinal.ord_lt_ord.mpr (hθf_lt s)⟩
    have hC_cof : IsCofinal C := by
      intro x
      have hx_lt : (eκ x).1.card < κ := Cardinal.lt_ord.mp (eκ x).2
      let μ₀ : Cardinal.{u} := (eκ x).1.card
      have h2_lt : (2 : Cardinal.{u}) ^ μ₀ < lam :=
        Cardinal.two_power_lt_two_powerlt_of_not_eventuallyConst hnot hx_lt
      let y : lam.ord.ToType :=
        eL.symm ⟨((2 : Cardinal.{u}) ^ μ₀).ord, Cardinal.ord_lt_ord.mpr h2_lt⟩
      obtain ⟨s, hsS, hys⟩ := hS_cof y
      refine ⟨eκ.symm ⟨(θf ⟨s, hsS⟩).ord, Cardinal.ord_lt_ord.mpr (hθf_lt ⟨s, hsS⟩)⟩,
        ⟨⟨s, hsS⟩, rfl⟩, ?_⟩
      have hy_le : ((2 : Cardinal.{u}) ^ μ₀).ord ≤ (eL s).1 := by
        have hmono : (eL y).1 ≤ (eL s).1 := Subtype.coe_le_coe.mpr (eL.monotone hys)
        simpa only [y, OrderIso.apply_symm_apply] using hmono
      have h2_le : (2 : Cardinal.{u}) ^ μ₀ ≤ (eL s).1.card := by
        simpa only [Cardinal.card_ord] using Ordinal.card_le_card hy_le
      have hpow_lt : (2 : Cardinal.{u}) ^ μ₀ < (2 : Cardinal.{u}) ^ θf ⟨s, hsS⟩ :=
        h2_le.trans_lt (hθf_gt ⟨s, hsS⟩)
      have hμ_lt : μ₀ < θf ⟨s, hsS⟩ := by
        by_contra! hge
        exact hpow_lt.not_ge (Cardinal.power_le_power_left two_ne_zero hge)
      have hord_le : (eκ x).1 ≤ (θf ⟨s, hsS⟩).ord := (Cardinal.lt_ord.mpr hμ_lt).le
      refine eκ.le_iff_le.mp (Subtype.coe_le_coe.mp ?_)
      rw [OrderIso.apply_symm_apply]
      exact hord_le
    have hle := Order.cof_le hC_cof
    rw [Ordinal.cof_toType] at hle
    exact hle.trans (Cardinal.mk_range_le.trans_eq hS_mk)

/-- **Bukovský's theorem on $2^\kappa$ for singular cardinals**: if $\kappa$ is a singular
cardinal (`κ.IsSingular`), then:
1. If $\theta \mapsto 2^\theta$ is eventually constant below $\kappa$, i.e., there exists
   $\theta_0 < \kappa$ such that $2^\theta = 2^{\theta_0}$ for all $\theta$ with
   $\theta_0 \le \theta < \kappa$, then $2^\kappa = 2^{<\kappa}$.
2. Otherwise ($\forall \theta_0 < \kappa,\; \exists \theta < \kappa,\;
   \theta_0 \le \theta \wedge 2^{\theta_0} < 2^\theta$), we have
   $2^\kappa = \gimel(2^{<\kappa})$. -/
theorem bukovsky_twoPow_singular {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    ((∃ θ₀ < κ, ∀ θ, θ₀ ≤ θ → θ < κ → (2 : Cardinal.{u}) ^ θ = (2 : Cardinal.{u}) ^ θ₀) →
      (2 : Cardinal.{u}) ^ κ = (2 : Cardinal.{u}) ^< κ) ∧
    ((∀ θ₀ < κ, ∃ θ < κ, θ₀ ≤ θ ∧ (2 : Cardinal.{u}) ^ θ₀ < (2 : Cardinal.{u}) ^ θ) →
      (2 : Cardinal.{u}) ^ κ = gimel ((2 : Cardinal.{u}) ^< κ)) := by
  have hcof_pos : 0 < κ.ord.cof :=
    Ordinal.cof_pos.mpr (Cardinal.ord_pos.mpr hκ.pos)
  have hcof_inf : ℵ₀ ≤ κ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.mpr
      (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hκ.aleph0_le))
  refine ⟨fun ⟨θ₀, hθ₀, hconst⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · set θ₁ : Cardinal.{u} := max θ₀ κ.ord.cof
    have hθ₁_lt : θ₁ < κ := max_lt hθ₀ hκ.cof_ord_lt
    have hθ₁_eq : (2 : Cardinal.{u}) ^ θ₁ = (2 : Cardinal.{u}) ^ θ₀ :=
      hconst θ₁ (le_max_left _ _) hθ₁_lt
    have hlt_eq : (2 : Cardinal.{u}) ^< κ = (2 : Cardinal.{u}) ^ θ₁ := by
      refine le_antisymm (Cardinal.powerlt_le.2 fun θ hθ ↦ ?_) (Cardinal.le_powerlt 2 hθ₁_lt)
      rcases le_total θ₀ θ with hle | hle
      · rw [hconst θ hle hθ, hθ₁_eq]
      · exact (Cardinal.power_le_power_left two_ne_zero hle).trans_eq hθ₁_eq.symm
    rw [Cardinal.two_power_eq_two_powerlt_power_cof_ord hκ.aleph0_le, hlt_eq,
      ← Cardinal.power_mul]
    have hmul : θ₁ * κ.ord.cof = θ₁ :=
      Cardinal.mul_eq_left (hcof_inf.trans (le_max_right _ _)) (le_max_right _ _) hcof_pos.ne'
    rw [hmul]
  · rw [gimel_def, Cardinal.two_power_eq_two_powerlt_power_cof_ord hκ.aleph0_le,
      cof_two_powerlt_eq_cof_of_not_eventuallyConst hnot]

end TarskiBukovskyHechler

end PaperLib.SetTheory.Cofinality
