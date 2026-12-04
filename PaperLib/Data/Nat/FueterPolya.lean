/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Data.Nat.CantorPairing

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.NatAntidiagonal

/-!
# The Parabolic Fueter–Pólya Classification Theorem

In 1923, Rudolf Fueter and George Pólya proved that Cantor's pairing polynomial `Nat.cantorPair`
and its coordinate transpose `Function.swap Nat.cantorPair` are the unique quadratic polynomials in
`ℚ[X, Y]` inducing bijections `ℕ × ℕ → ℕ`. While ruling out non-parabolic quadratic forms
(`B ^ 2 ≠ 4 * A * C`) invokes Lindemann's transcendence theorem, the parabolic locus
`B ^ 2 = 4 * A * C` admits a purely arithmetic classification via discrete differences, modular
pigeonhole collisions, weighted antidiagonal counting, and adjacent-antidiagonal rigidity.

This module establishes the complete parabolic Fueter–Pólya theorem over `ℚ` together with an
explicit injective non-surjective parabolic polynomial `PaperLib.Nat.shiftedCantorPair`
demonstrating that bijectivity cannot be weakened to injectivity alone. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Nat.shiftedCantorPair`: shifted parabolic quadratic pairing
  `(x, y) ↦ Nat.cantorPair x y + (x + y)`, witnessing that injectivity alone does not force
  `Nat.cantorPair` or `Function.swap Nat.cantorPair`.

## Main results

* `PaperLib.Nat.cast_cantorPair_rat`: rational quadratic expansion of `Nat.cantorPair`.
* `PaperLib.Nat.bijective_uncurry_iff_eq_cantorPair_or_swap`,
  `PaperLib.Nat.bijective_uncurry_iff_forall_eq_cantorPair_or_swap`: complete classification of
  bijective parabolic rational quadratic polynomials `ℕ × ℕ → ℕ` as `Nat.cantorPair` and
  `Function.swap Nat.cantorPair`.
* `PaperLib.Nat.shiftedCantorPair_def`, `PaperLib.Nat.cast_shiftedCantorPair_rat`,
  `PaperLib.Nat.injective_uncurry_shiftedCantorPair`,
  `PaperLib.Nat.not_surjective_uncurry_shiftedCantorPair`: arithmetic properties and sharpness of
  `PaperLib.Nat.shiftedCantorPair`.

## References

* R. Fueter and G. Pólya, *Rationale Abzählung der Gitterpunkte*, Vierteljahrsschrift der
  Naturforschenden Gesellschaft in Zürich **68** (1923), 380–386.
* J. S. Lew and A. L. Rosenberg, *Polynomial indexing of integer lattice-points I. General
  concepts and quadratic polynomials*, Journal of Number Theory **10** (1978), 192–214,
  doi:10.1016/0022-314x(78)90035-5.
* M. B. Nathanson, *Cantor polynomials and the Fueter–Pólya theorem*, American Mathematical
  Monthly **123** (2016), no. 10, 1001–1012, doi:10.4169/amer.math.monthly.123.10.1001.

## Tags

Fueter-Pólya theorem, Cantor pairing, quadratic pairing polynomial, antidiagonal
-/

public section

namespace PaperLib.Nat

open Function

/-- Rational polynomial expansion of `Nat.cantorPair`:
`(Nat.cantorPair x y : ℚ) = (1 / 2) * x ^ 2 + x * y + (1 / 2) * y ^ 2 + (1 / 2) * x + (3 / 2) * y`.
-/
theorem cast_cantorPair_rat (x y : ℕ) :
    (Nat.cantorPair x y : ℚ) =
      (1 / 2 : ℚ) * (x : ℚ) ^ 2 + (x : ℚ) * (y : ℚ) + (1 / 2 : ℚ) * (y : ℚ) ^ 2 +
        (1 / 2 : ℚ) * (x : ℚ) + (3 / 2 : ℚ) * (y : ℚ) := by
  have h : (2 : ℚ) * (Nat.cantorPair x y : ℚ) =
      ((x : ℚ) + (y : ℚ)) * ((x : ℚ) + (y : ℚ) + 1) + 2 * (y : ℚ) := by
    exact_mod_cast Nat.two_mul_cantorPair x y
  linarith

/-! ### The Parabolic Fueter–Pólya Theorem -/

private lemma linear_step_nonneg {f₀ δ : ℤ} (hf₀ : 0 ≤ f₀)
    (h : ∀ k : ℕ, 0 ≤ f₀ + (k : ℤ) * δ) : 0 ≤ δ := by
  by_contra hneg
  push Not at hneg
  have hbad := h (f₀.toNat + 1)
  have hf₀_toNat : (f₀.toNat : ℤ) = f₀ := Int.toNat_of_nonneg hf₀
  push_cast [hf₀_toNat] at hbad
  nlinarith [hbad, hneg, hf₀]

private lemma neg_natAbs_mul_le_mul {c : ℤ} {u w : ℕ} (huw : (u : ℤ) ≤ (w : ℤ)) :
    -((c.natAbs : ℤ) * (w : ℤ)) ≤ c * (u : ℤ) := by
  calc
    -((c.natAbs : ℤ) * (w : ℤ)) ≤ -((c.natAbs : ℤ) * (u : ℤ)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left huw (Int.natCast_nonneg _))
    _ = -((c.natAbs : ℤ)) * (u : ℤ) := by ring
    _ ≤ c * (u : ℤ) := mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)

private lemma choose_add_two_two_int (s : ℕ) :
    ((s + 2).choose 2 : ℤ) = ((s + 1).choose 2 : ℤ) + (s : ℤ) + 1 := by
  exact_mod_cast (by
    rw [Nat.choose_succ_succ' (s + 1) 1, Nat.choose_one_right]
    ring : (s + 2).choose 2 = (s + 1).choose 2 + s + 1)

private lemma fueterPolya_step1_clear_denom {f : ℕ → ℕ → ℕ} {A B C D E F : ℚ}
    (hdisc : B ^ 2 = 4 * A * C)
    (hpoly : ∀ x y : ℕ, (f x y : ℚ) =
      A * (x : ℚ) ^ 2 + B * (x : ℚ) * (y : ℚ) + C * (y : ℚ) ^ 2 +
        D * (x : ℚ) + E * (y : ℚ) + F) :
    ∃ a₂ b₂ c₂ d₁ e₁ f₀ : ℤ,
      0 ≤ f₀ ∧ b₂ ^ 2 = a₂ * c₂ ∧
      ∀ x y : ℕ, 2 * (f x y : ℤ) =
        a₂ * (x : ℤ) ^ 2 + 2 * b₂ * (x : ℤ) * (y : ℤ) + c₂ * (y : ℤ) ^ 2 +
          d₁ * (x : ℤ) + e₁ * (y : ℤ) + 2 * f₀ := by
  let g : ℕ → ℕ → ℤ := fun x y ↦ (f x y : ℤ)
  let a₂ : ℤ := g 2 0 - 2 * g 1 0 + g 0 0
  let c₂ : ℤ := g 0 2 - 2 * g 0 1 + g 0 0
  let b₂ : ℤ := g 1 1 - g 1 0 - g 0 1 + g 0 0
  let f₀ : ℤ := g 0 0
  let d₁ : ℤ := 2 * g 1 0 - 2 * g 0 0 - a₂
  let e₁ : ℤ := 2 * g 0 1 - 2 * g 0 0 - c₂
  have hp00 := hpoly 0 0
  have hp10 := hpoly 1 0
  have hp20 := hpoly 2 0
  have hp01 := hpoly 0 1
  have hp02 := hpoly 0 2
  have hp11 := hpoly 1 1
  norm_num at hp00 hp10 hp20 hp01 hp02 hp11
  have hF : (f₀ : ℚ) = F := by
    simp only [f₀, g, Int.cast_natCast, hp00]
  have ha₂ : (a₂ : ℚ) = 2 * A := by
    simp only [a₂, g, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    linarith
  have hc₂ : (c₂ : ℚ) = 2 * C := by
    simp only [c₂, g, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    linarith
  have hb₂ : (b₂ : ℚ) = B := by
    simp only [b₂, g, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    linarith
  have hd₁ : (d₁ : ℚ) = 2 * D := by
    simp only [d₁, g, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, ha₂]
    linarith
  have he₁ : (e₁ : ℚ) = 2 * E := by
    simp only [e₁, g, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hc₂]
    linarith
  refine ⟨a₂, b₂, c₂, d₁, e₁, f₀, Int.natCast_nonneg (f 0 0), ?_, fun x y ↦ ?_⟩
  · exact_mod_cast (show (b₂ : ℚ) ^ 2 = (a₂ : ℚ) * (c₂ : ℚ) by
      rw [hb₂, ha₂, hc₂]
      linarith)
  · have hxy := hpoly x y
    exact_mod_cast (show (2 : ℚ) * ((f x y : ℤ) : ℚ) =
        (a₂ : ℚ) * ((x : ℤ) : ℚ) ^ 2 + 2 * (b₂ : ℚ) * ((x : ℤ) : ℚ) * ((y : ℤ) : ℚ) +
          (c₂ : ℚ) * ((y : ℤ) : ℚ) ^ 2 + (d₁ : ℚ) * ((x : ℤ) : ℚ) +
          (e₁ : ℚ) * ((y : ℤ) : ℚ) + 2 * (f₀ : ℚ) by
      push_cast
      rw [ha₂, hb₂, hc₂, hd₁, he₁, hF]
      linarith)

private lemma quad_coeff_nonneg_of_eval_nonneg {a d f₀ : ℤ}
    (h : ∀ x : ℕ, 0 ≤ a * (x : ℤ) ^ 2 + d * (x : ℤ) + 2 * f₀) (hf₀ : 0 ≤ f₀) :
    0 ≤ a := by
  by_contra ha
  push Not at ha
  let X : ℕ := d.natAbs + 2 * f₀.natAbs + 1
  have hX := h X
  have hd : d ≤ (d.natAbs : ℤ) := Int.le_natAbs
  have hf : f₀ ≤ (f₀.natAbs : ℤ) := Int.le_natAbs
  have hXge1 : (1 : ℤ) ≤ (X : ℤ) := by
    simp only [X]
    omega
  have ha1 : a ≤ -1 := by omega
  have hmul2 : a * (X : ℤ) ^ 2 ≤ -(X : ℤ) ^ 2 := by nlinarith [ha1, sq_nonneg (X : ℤ)]
  have hbound : d * (X : ℤ) + 2 * f₀ < (X : ℤ) ^ 2 := by
    have hdX : d * (X : ℤ) ≤ (d.natAbs : ℤ) * (X : ℤ) :=
      mul_le_mul_of_nonneg_right hd (by omega)
    have h2fX : 2 * f₀ ≤ 2 * (f₀.natAbs : ℤ) * (X : ℤ) := by nlinarith [hf, hXge1]
    have hsum : (d.natAbs : ℤ) + 2 * (f₀.natAbs : ℤ) < (X : ℤ) := by
      simp only [X, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      omega
    nlinarith [hdX, h2fX, hsum, hXge1]
  linarith [hX, hmul2, hbound]

private lemma axis_coeff_pos_of_injective {f : ℕ → ℕ → ℕ} (hinj : Injective (uncurry f))
    {a₂ b₂ c₂ d₁ e₁ f₀ : ℤ} (hf₀ : 0 ≤ f₀) (hdisc : b₂ ^ 2 = a₂ * c₂)
    (heval : ∀ x y : ℕ, 2 * (f x y : ℤ) =
      a₂ * (x : ℤ) ^ 2 + 2 * b₂ * (x : ℤ) * (y : ℤ) + c₂ * (y : ℤ) ^ 2 +
        d₁ * (x : ℤ) + e₁ * (y : ℤ) + 2 * f₀) :
    0 < a₂ := by
  have ha_nonneg : 0 ≤ a₂ := quad_coeff_nonneg_of_eval_nonneg (d := d₁) (f₀ := f₀) (fun x ↦ by
    have hx := heval x 0
    norm_num at hx
    linarith [hx, Int.natCast_nonneg (f x 0)]) hf₀
  refine lt_of_le_of_ne ha_nonneg (Ne.symm fun ha0 ↦ ?_)
  -- Step 1: When `a₂ = 0`, the discriminant forces `b₂ = 0`, so `f(·, 0)` is linear with `δ > 0`.
  have hb0 : b₂ = 0 := sq_eq_zero_iff.mp (by rw [hdisc, ha0, zero_mul])
  have h00 : (f 0 0 : ℤ) = f₀ := by
    have h := heval 0 0
    norm_num at h
    omega
  let δ : ℤ := (f 1 0 : ℤ) - f₀
  have hd₁ : d₁ = 2 * δ := by
    have h := heval 1 0
    subst ha0 hb0
    norm_num at h
    linarith
  have hfx0 : ∀ x : ℕ, (f x 0 : ℤ) = f₀ + δ * (x : ℤ) := fun x ↦ by
    have h := heval x 0
    rw [ha0, hb0, hd₁] at h
    norm_num at h
    linarith
  have hδ_nonneg : 0 ≤ δ :=
    linear_step_nonneg hf₀ fun x ↦ by linarith [hfx0 x, Int.natCast_nonneg (f x 0)]
  have hne10 : f 1 0 ≠ f 0 0 := fun h ↦ by
    have hp := hinj (show uncurry f (1, 0) = uncurry f (0, 0) from h)
    injection hp with h1 _
    omega
  have hδ_pos : 0 < δ := by
    have : (f 1 0 : ℤ) = f₀ + δ * 1 := hfx0 1
    omega
  -- Step 2: Values `f(0, 2 m δ)` lie in the same residue class mod `δ`, colliding with `f(·, 0)`.
  let δn : ℕ := δ.toNat
  have hδn : (δn : ℤ) = δ := Int.toNat_of_nonneg hδ_pos.le
  have hdiv : ∀ m : ℕ, (f 0 (2 * m * δn) : ℤ) - f₀ =
      δ * (2 * c₂ * (m : ℤ) ^ 2 * δ + e₁ * (m : ℤ)) := fun m ↦ by
    have hm := heval 0 (2 * m * δn)
    subst ha0 hb0
    push_cast [hδn] at hm
    linarith
  by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ f₀ ≤ (f 0 (2 * m * δn) : ℤ)
  · obtain ⟨m, hm1, hmge⟩ := hex
    let kℤ : ℤ := 2 * c₂ * (m : ℤ) ^ 2 * δ + e₁ * (m : ℤ)
    have hk_mul : δ * kℤ = (f 0 (2 * m * δn) : ℤ) - f₀ := (hdiv m).symm
    have hk_nonneg : 0 ≤ kℤ := by nlinarith [hk_mul, hδ_pos, hmge]
    let q : ℕ := kℤ.toNat
    have hq : (q : ℤ) = kℤ := Int.toNat_of_nonneg hk_nonneg
    have hfq : f q 0 = f 0 (2 * m * δn) := by
      exact_mod_cast (show (f q 0 : ℤ) = (f 0 (2 * m * δn) : ℤ) by
        rw [hfx0 q, hq]
        linarith [hk_mul])
    have hp := hinj (show uncurry f (q, 0) = uncurry f (0, 2 * m * δn) from hfq)
    have hy0 : 0 = 2 * m * δn := (Prod.ext_iff.mp hp).2
    have : 0 < δn := by omega
    nlinarith [hy0, hm1]
  · push Not at hex
    have hlt_f0 : ∀ m : ℕ, 1 ≤ m → f 0 (2 * m * δn) < f 0 0 := fun m hm ↦ by
      have hm_lt := hex m hm
      omega
    let φ : Fin (f 0 0 + 1) → Fin (f 0 0) := fun i ↦
      ⟨f 0 (2 * (i.val + 1) * δn), hlt_f0 (i.val + 1) (by omega)⟩
    obtain ⟨i, j, hij, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simp)
    have heq_f : f 0 (2 * (i.val + 1) * δn) = f 0 (2 * (j.val + 1) * δn) :=
      congrArg Fin.val hφ
    have hp := hinj (show uncurry f (0, 2 * (i.val + 1) * δn) =
        uncurry f (0, 2 * (j.val + 1) * δn) from heq_f)
    have hy_eq : 2 * (i.val + 1) * δn = 2 * (j.val + 1) * δn := (Prod.ext_iff.mp hp).2
    have : 0 < δn := by omega
    have hij_val : i.val = j.val := by nlinarith [hy_eq]
    exact hij (Fin.ext hij_val)

private lemma fueterPolya_step2_pos_coeffs {f : ℕ → ℕ → ℕ} (hinj : Injective (uncurry f))
    {a₂ b₂ c₂ d₁ e₁ f₀ : ℤ} (hf₀ : 0 ≤ f₀) (hdisc : b₂ ^ 2 = a₂ * c₂)
    (heval : ∀ x y : ℕ, 2 * (f x y : ℤ) =
      a₂ * (x : ℤ) ^ 2 + 2 * b₂ * (x : ℤ) * (y : ℤ) + c₂ * (y : ℤ) ^ 2 +
        d₁ * (x : ℤ) + e₁ * (y : ℤ) + 2 * f₀) :
    0 < a₂ ∧ 0 < b₂ ∧ 0 < c₂ := by
  -- Step 1: Axis positivity `a₂ > 0` and `c₂ > 0` by coordinate symmetry.
  have ha₂ : 0 < a₂ := axis_coeff_pos_of_injective hinj hf₀ hdisc heval
  have hinj_swap : Injective (uncurry (swap f)) :=
    (uncurry_flip f).symm ▸ hinj.comp Prod.swap_injective
  have hc₂ : 0 < c₂ :=
    axis_coeff_pos_of_injective (a₂ := c₂) (b₂ := b₂) (c₂ := a₂) (d₁ := e₁) (e₁ := d₁)
      hinj_swap hf₀ (by linarith) fun x y ↦ by
        have h := heval y x
        dsimp [swap]
        linarith
  refine ⟨ha₂, ?_, hc₂⟩
  -- Step 2: Rule out `b₂ ≤ 0` via linear growth along the null direction `(c₂, -b₂)`.
  have hb_ne : b₂ ≠ 0 := by
    intro hb0
    rw [hb0] at hdisc
    nlinarith [ha₂, hc₂, hdisc]
  by_contra hb_nonpos
  have hb_neg : b₂ < 0 := lt_of_le_of_ne (not_lt.mp hb_nonpos) hb_ne
  let u₀ : ℕ := c₂.toNat
  let v₀ : ℕ := (-b₂).toNat
  have hu₀ : (u₀ : ℤ) = c₂ := Int.toNat_of_nonneg hc₂.le
  have hv₀ : (v₀ : ℤ) = -b₂ := Int.toNat_of_nonneg (by omega)
  have hshift_two : ∀ x y : ℕ,
      2 * (f (x + u₀) (y + v₀) : ℤ) - 2 * (f x y : ℤ) = d₁ * (u₀ : ℤ) + e₁ * (v₀ : ℤ) := by
    intro x y
    have h1 := heval (x + u₀) (y + v₀)
    have h2 := heval x y
    push_cast at h1
    rw [hu₀, hv₀] at h1 ⊢
    nlinarith [h1, h2, hdisc]
  let δ' : ℤ := (f u₀ v₀ : ℤ) - (f 0 0 : ℤ)
  have h2δ' : 2 * δ' = d₁ * (u₀ : ℤ) + e₁ * (v₀ : ℤ) := by
    have hs0 := hshift_two 0 0
    simp only [zero_add, δ'] at hs0 ⊢
    linarith
  have hstep : ∀ x y k : ℕ, (f (x + k * u₀) (y + k * v₀) : ℤ) = (f x y : ℤ) + (k : ℤ) * δ' := by
    intro x y k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hshift_two (x + k * u₀) (y + k * v₀)
      have hrew1 : x + (k + 1) * u₀ = x + k * u₀ + u₀ := by ring
      have hrew2 : y + (k + 1) * v₀ = y + k * v₀ + v₀ := by ring
      rw [hrew1, hrew2]
      push_cast
      linarith [hs, h2δ', ih]
  have hδ'_nonneg : 0 ≤ δ' :=
    linear_step_nonneg (Int.natCast_nonneg (f 0 0)) fun k ↦ by
      linarith [hstep 0 0 k, Int.natCast_nonneg (f (0 + k * u₀) (0 + k * v₀))]
  have hδ'_ne : δ' ≠ 0 := by
    intro h0
    have heq : f u₀ v₀ = f 0 0 := by exact_mod_cast (show (f u₀ v₀ : ℤ) = (f 0 0 : ℤ) by omega)
    have hp := hinj (show uncurry f (u₀, v₀) = uncurry f (0, 0) from heq)
    have : v₀ = 0 := (Prod.ext_iff.mp hp).2
    omega
  have hδ'_pos : 0 < δ' := lt_of_le_of_ne hδ'_nonneg (Ne.symm hδ'_ne)
  -- Step 3: Pigeonhole mod `δ'` along the `x`-axis produces a collision along `(u₀, v₀)`.
  let δn : ℕ := δ'.toNat
  have hδn : (δn : ℤ) = δ' := Int.toNat_of_nonneg hδ'_pos.le
  have hδn_pos : 0 < δn := by omega
  let ψ : Fin (δn + 1) → Fin δn := fun i ↦ ⟨f i.val 0 % δn, Nat.mod_lt _ hδn_pos⟩
  obtain ⟨i, j, hij, hψ⟩ := Fintype.exists_ne_map_eq_of_card_lt ψ (by simp)
  have hmod : f i.val 0 % δn = f j.val 0 % δn := congrArg Fin.val hψ
  have hwlog : ∀ w₁ w₂ : ℕ, w₁ ≠ w₂ → f w₁ 0 ≤ f w₂ 0 → f w₁ 0 % δn = f w₂ 0 % δn → False := by
    intro w₁ w₂ hne hle hrem
    let k : ℕ := (f w₂ 0 - f w₁ 0) / δn
    have hk : f w₂ 0 - f w₁ 0 = k * δn :=
      (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hrem.symm))).symm
    have hcoll_int : (f (w₁ + k * u₀) (k * v₀) : ℤ) = (f w₂ 0 : ℤ) := by
      have hs := hstep w₁ 0 k
      simp only [zero_add] at hs
      rw [hs, ← hδn]
      have hnat : f w₁ 0 + k * δn = f w₂ 0 := by omega
      exact_mod_cast hnat
    have hcoll : f (w₁ + k * u₀) (k * v₀) = f w₂ 0 := Int.ofNat.inj hcoll_int
    have hp := hinj (show uncurry f (w₁ + k * u₀, k * v₀) = uncurry f (w₂, 0) from hcoll)
    obtain ⟨hx_eq, hy_eq⟩ := Prod.ext_iff.mp hp
    have : 0 < v₀ := by omega
    have hk0 : k = 0 := by nlinarith [hy_eq]
    rw [hk0, zero_mul, add_zero] at hx_eq
    exact hne hx_eq
  rcases le_total (f i.val 0) (f j.val 0) with hle | hle
  · exact hwlog i.val j.val (fun h ↦ hij (Fin.ext h)) hle hmod
  · exact hwlog j.val i.val (fun h ↦ hij (Fin.ext h.symm)) hle hmod.symm

private lemma pos_parabolic_factor {a₂ b₂ c₂ : ℤ}
    (ha : 0 < a₂) (hb : 0 < b₂) (hc : 0 < c₂) (hdisc : b₂ ^ 2 = a₂ * c₂) :
    ∃ g₀ p q : ℕ, 0 < g₀ ∧ 0 < p ∧ 0 < q ∧
      a₂ = (g₀ * p ^ 2 : ℕ) ∧ b₂ = (g₀ * p * q : ℕ) ∧ c₂ = (g₀ * q ^ 2 : ℕ) := by
  let a : ℕ := a₂.toNat
  let b : ℕ := b₂.toNat
  let c : ℕ := c₂.toNat
  have ha_eq : (a : ℤ) = a₂ := Int.toNat_of_nonneg ha.le
  have hb_eq : (b : ℤ) = b₂ := Int.toNat_of_nonneg hb.le
  have hc_eq : (c : ℤ) = c₂ := Int.toNat_of_nonneg hc.le
  have ha_pos : 0 < a := by omega
  have hdisc_nat : b ^ 2 = a * c := by
    exact_mod_cast (by rw [hb_eq, ha_eq, hc_eq]; exact hdisc : (b : ℤ) ^ 2 = (a : ℤ) * (c : ℤ))
  let r : ℕ := Nat.gcd a b
  have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left b ha_pos
  let p : ℕ := a / r
  let q : ℕ := b / r
  have hap : a = r * p := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hbq : b = r * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hp_pos : 0 < p := by nlinarith [hap, ha_pos]
  have hq_pos : 0 < q := by
    have : 0 < b := by omega
    nlinarith [hbq]
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hr_pos
  have hrq2 : r * q ^ 2 = p * c := by
    have h1 : (r * q) ^ 2 = (r * p) * c := by rw [← hap, ← hbq, hdisc_nat]
    have h2 : r * (r * q ^ 2) = r * (p * c) := by
      calc
        r * (r * q ^ 2) = (r * q) ^ 2 := by ring
        _ = (r * p) * c := h1
        _ = r * (p * c) := by ring
    exact Nat.eq_of_mul_eq_mul_left hr_pos h2
  have hp_dvd_r : p ∣ r :=
    (hcop.pow_right 2).dvd_of_dvd_mul_right ⟨c, hrq2⟩
  let g₀ : ℕ := r / p
  have hrg : r = g₀ * p := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hp_dvd_r).symm
  have hg_pos : 0 < g₀ := by nlinarith [hrg, hr_pos]
  have hc_val : c = g₀ * q ^ 2 := by
    have hpc : p * c = p * (g₀ * q ^ 2) := by
      rw [← hrq2, hrg]
      ring
    exact Nat.eq_of_mul_eq_mul_left hp_pos hpc
  refine ⟨g₀, p, q, hg_pos, hp_pos, hq_pos, ?_, ?_, ?_⟩
  · rw [← ha_eq, hap, hrg]
    exact_mod_cast (by ring : g₀ * p * p = g₀ * p ^ 2)
  · rw [← hb_eq, hbq, hrg]
  · rw [← hc_eq, hc_val]

private lemma card_lt_weighted_antidiag_bound {p q M : ℕ} (hp_pos : 0 < p) (hq_pos : 0 < q) :
    2 * ((Finset.range (q * M) ×ˢ Finset.range (p * M)).filter
      fun xy : ℕ × ℕ ↦ p * xy.1 + q * xy.2 < p * q * M).card ≤ p * q * M * (M + 1) := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (q * M) ×ˢ Finset.range (p * M)).filter
      fun xy ↦ p * xy.1 + q * xy.2 < p * q * M
  let T : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Finset.range q ×ˢ Finset.range p) ×ˢ (Finset.range M).biUnion Finset.antidiagonal
  have hS_le_T : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun xy ↦ ((xy.1 % q, xy.2 % p), (xy.1 / q, xy.2 / p))) (fun ⟨x, y⟩ hxy ↦ ?_)
      (fun ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq ↦ ?_)
    · simp only [Finset.mem_coe, S, Finset.mem_filter] at hxy
      have hlt : p * x + q * y < p * q * M := hxy.2
      have hx_div := Nat.div_add_mod x q
      have hy_div := Nat.div_add_mod y p
      have hij_lt : x / q + y / p < M := by
        have hmul_le : p * q * (x / q + y / p) ≤ p * x + q * y := by
          calc
            p * q * (x / q + y / p) = p * (q * (x / q)) + q * (p * (y / p)) := by ring
            _ ≤ p * x + q * y :=
              Nat.add_le_add (Nat.mul_le_mul_left p (by omega))
                (Nat.mul_le_mul_left q (by omega))
        exact Nat.lt_of_mul_lt_mul_left (hmul_le.trans_lt hlt)
      simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_antidiagonal]
      exact ⟨⟨Nat.mod_lt x hq_pos, Nat.mod_lt y hp_pos⟩, ⟨x / q + y / p, hij_lt, rfl⟩⟩
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨hxm, hym⟩, ⟨hxd, hyd⟩⟩ := heq
      have hx1 := Nat.div_add_mod x₁ q
      have hx2 := Nat.div_add_mod x₂ q
      have hy1 := Nat.div_add_mod y₁ p
      have hy2 := Nat.div_add_mod y₂ p
      ext <;> dsimp
      · rw [← hx1, ← hx2, hxd, hxm]
      · rw [← hy1, ← hy2, hyd, hym]
  have hT_card : 2 * T.card = p * q * M * (M + 1) := by
    simp only [T, Finset.card_product, Finset.card_range]
    calc
      2 * (q * p * ((Finset.range M).biUnion Finset.antidiagonal).card) =
          p * q * (2 * ((Finset.range M).biUnion Finset.antidiagonal).card) := by ring
      _ = p * q * (M * (M + 1)) := by rw [Finset.Nat.two_mul_card_biUnion_range_antidiagonal]
      _ = p * q * M * (M + 1) := by ring
  exact (Nat.mul_le_mul_left 2 hS_le_T).trans_eq hT_card

private lemma parabolic_lower_bound_of_ge {g₀ p q K x y : ℕ} {d₁ e₁ f₀ : ℤ}
    (hg_pos : 0 < g₀) (hp_pos : 0 < p) (hq_pos : 0 < q) (hf₀ : 0 ≤ f₀)
    (hCK : d₁.natAbs + e₁.natAbs ≤ K) (hge : K ≤ p * x + q * y) :
    (g₀ : ℤ) * (K : ℤ) ^ 2 - ((d₁.natAbs + e₁.natAbs : ℕ) : ℤ) * (K : ℤ) ≤
      (g₀ : ℤ) * (p * (x : ℤ) + q * (y : ℤ)) ^ 2 + d₁ * (x : ℤ) + e₁ * (y : ℤ) + 2 * f₀ := by
  let C₁ : ℕ := d₁.natAbs + e₁.natAbs
  let w : ℕ := p * x + q * y
  have hw_eq : (w : ℤ) = p * (x : ℤ) + q * (y : ℤ) := by simp [w]
  have hx_le_w : (x : ℤ) ≤ (w : ℤ) :=
    Nat.cast_le.mpr ((Nat.le_mul_of_pos_left x hp_pos).trans (Nat.le_add_right _ _))
  have hy_le_w : (y : ℤ) ≤ (w : ℤ) :=
    Nat.cast_le.mpr ((Nat.le_mul_of_pos_left y hq_pos).trans (Nat.le_add_left _ _))
  have hdx : -((d₁.natAbs : ℤ) * (w : ℤ)) ≤ d₁ * (x : ℤ) := neg_natAbs_mul_le_mul hx_le_w
  have hey : -((e₁.natAbs : ℤ) * (w : ℤ)) ≤ e₁ * (y : ℤ) := neg_natAbs_mul_le_mul hy_le_w
  have hlin_ge : -((C₁ : ℤ) * (w : ℤ)) ≤ d₁ * (x : ℤ) + e₁ * (y : ℤ) := by
    have hC_def : (C₁ : ℤ) * (w : ℤ) =
        (d₁.natAbs : ℤ) * (w : ℤ) + (e₁.natAbs : ℤ) * (w : ℤ) := by
      simp only [C₁, Nat.cast_add]
      ring
    linarith [hdx, hey, hC_def]
  have hquad_mono : (g₀ : ℤ) * (K : ℤ) ^ 2 - (C₁ : ℤ) * (K : ℤ) ≤
      (g₀ : ℤ) * (w : ℤ) ^ 2 - (C₁ : ℤ) * (w : ℤ) := by
    have hw_ge : (K : ℤ) ≤ (w : ℤ) := Nat.cast_le.mpr hge
    have hC_le : (C₁ : ℤ) ≤ (K : ℤ) := Nat.cast_le.mpr hCK
    have hg1 : (1 : ℤ) ≤ (g₀ : ℤ) := Nat.cast_le.mpr hg_pos
    have hfac2 : 0 ≤ (g₀ : ℤ) * ((w : ℤ) + (K : ℤ)) - (C₁ : ℤ) := by
      have hwk : (K : ℤ) ≤ (g₀ : ℤ) * ((w : ℤ) + (K : ℤ)) :=
        (by omega : (K : ℤ) ≤ 1 * ((w : ℤ) + (K : ℤ))).trans
          (mul_le_mul_of_nonneg_right hg1 (by omega))
      linarith [hwk, hC_le]
    have hprod : 0 ≤ ((w : ℤ) - (K : ℤ)) * ((g₀ : ℤ) * ((w : ℤ) + (K : ℤ)) - (C₁ : ℤ)) :=
      mul_nonneg (sub_nonneg.mpr hw_ge) hfac2
    have hid : (g₀ : ℤ) * (w : ℤ) ^ 2 - (C₁ : ℤ) * (w : ℤ) -
        ((g₀ : ℤ) * (K : ℤ) ^ 2 - (C₁ : ℤ) * (K : ℤ)) =
        ((w : ℤ) - (K : ℤ)) * ((g₀ : ℤ) * ((w : ℤ) + (K : ℤ)) - (C₁ : ℤ)) := by ring
    linarith [hprod, hid]
  rw [← hw_eq]
  linarith [hlin_ge, hquad_mono, hf₀]

private lemma fueterPolya_step3_unit_coeffs {f : ℕ → ℕ → ℕ} (hsurj : Surjective (uncurry f))
    {a₂ b₂ c₂ d₁ e₁ f₀ : ℤ}
    (ha : 0 < a₂) (hb : 0 < b₂) (hc : 0 < c₂) (hf₀ : 0 ≤ f₀) (hdisc : b₂ ^ 2 = a₂ * c₂)
    (heval : ∀ x y : ℕ, 2 * (f x y : ℤ) =
      a₂ * (x : ℤ) ^ 2 + 2 * b₂ * (x : ℤ) * (y : ℤ) + c₂ * (y : ℤ) ^ 2 +
        d₁ * (x : ℤ) + e₁ * (y : ℤ) + 2 * f₀) :
    a₂ = 1 ∧ b₂ = 1 ∧ c₂ = 1 := by
  -- Step 1: Factor the positive parabolic form as `g₀ (p x + q y)^2`.
  obtain ⟨g₀, p, q, hg_pos, hp_pos, hq_pos, ha_eq, hb_eq, hc_eq⟩ :=
    pos_parabolic_factor ha hb hc hdisc
  have hform : ∀ x y : ℕ, 2 * (f x y : ℤ) =
      (g₀ : ℤ) * (p * (x : ℤ) + q * (y : ℤ)) ^ 2 + d₁ * (x : ℤ) + e₁ * (y : ℤ) + 2 * f₀ := by
    intro x y
    rw [heval x y, ha_eq, hb_eq, hc_eq]
    push_cast
    ring
  -- Step 2: Compare surjective coverage of `[0, N)` against the weighted antidiagonal count.
  let C₁ : ℕ := d₁.natAbs + e₁.natAbs
  let M : ℕ := C₁ + 2
  have hpq1 : 1 ≤ p * q := Nat.mul_pos hp_pos hq_pos
  have hpqM_pos : 0 < p * q * M := Nat.mul_pos hpq1 (by simp [M])
  have hpqM_gt_C : C₁ < p * q * M :=
    (by simp [M] : C₁ < 1 * M).trans_le (Nat.mul_le_mul_right M hpq1)
  let K : ℕ := p * q * M
  let Bnd : ℕ := g₀ * K ^ 2 - C₁ * K
  have hBnd_int : (Bnd : ℤ) = (g₀ : ℤ) * (K : ℤ) ^ 2 - (C₁ : ℤ) * (K : ℤ) := by
    have hle : C₁ * K ≤ g₀ * K ^ 2 := by
      have hCK : C₁ < K := hpqM_gt_C
      nlinarith [hg_pos, hCK]
    rw [Int.ofNat_sub hle]
    push_cast
    ring
  have hlarge : ∀ x y : ℕ, K ≤ p * x + q * y → (Bnd : ℤ) ≤ 2 * (f x y : ℤ) := fun x y hge ↦ by
    rw [hBnd_int, hform x y]
    exact parabolic_lower_bound_of_ge hg_pos hp_pos hq_pos hf₀ hpqM_gt_C.le hge
  let N : ℕ := (Bnd + 1) / 2
  have h2N : Bnd ≤ 2 * N := by omega
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (q * M) ×ˢ Finset.range (p * M)).filter fun xy ↦ p * xy.1 + q * xy.2 < K
  have hcover : Finset.range N ⊆ S.image (uncurry f) := by
    intro z hz
    rw [Finset.mem_range] at hz
    obtain ⟨⟨x, y⟩, hz_eq⟩ := hsurj z
    dsimp [uncurry] at hz_eq
    subst hz_eq
    rw [Finset.mem_image]
    refine ⟨(x, y), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hlt : p * x + q * y < K := by
      by_contra hge_not
      have hbnd := hlarge x y (not_lt.mp hge_not)
      have hz2_int : 2 * (f x y : ℤ) < (Bnd : ℤ) := by exact_mod_cast (by omega : 2 * f x y < Bnd)
      linarith [hbnd, hz2_int]
    have hpx_lt : p * x < p * (q * M) :=
      (Nat.le_add_right _ _).trans_lt (hlt.trans_eq (mul_assoc p q M))
    have hqy_lt : q * y < q * (p * M) :=
      (Nat.le_add_left _ _).trans_lt (hlt.trans_eq (by ring))
    exact ⟨⟨Nat.lt_of_mul_lt_mul_left hpx_lt, Nat.lt_of_mul_lt_mul_left hqy_lt⟩, hlt⟩
  have hN_le_S : N ≤ S.card :=
    (Finset.card_range N).symm.trans_le ((Finset.card_le_card hcover).trans Finset.card_image_le)
  have hS_bound : 2 * S.card ≤ K * (M + 1) := card_lt_weighted_antidiag_bound hp_pos hq_pos
  have hBnd_le : Bnd ≤ K * (M + 1) := by omega
  -- Step 3: Conclude `g₀ * p * q ≤ 1`, hence `g₀ = p = q = 1`.
  have hgpq_le : g₀ * p * q ≤ 1 := by
    have h2 : K * (g₀ * K) ≤ K * (M + 1 + C₁) := by
      calc
        K * (g₀ * K) = g₀ * K ^ 2 := by ring
        _ ≤ K * (M + 1) + C₁ * K := by omega
        _ = K * (M + 1 + C₁) := by ring
    have h3 : (g₀ * p * q) * M ≤ M + 1 + C₁ := by
      have hk := Nat.le_of_mul_le_mul_left h2 hpqM_pos
      rwa [show g₀ * K = (g₀ * p * q) * M by simp only [K]; ring] at hk
    by_contra hgt
    have h2M : 2 * M ≤ (g₀ * p * q) * M := Nat.mul_le_mul_right M (by omega)
    have : M = C₁ + 2 := rfl
    omega
  have hg1 : g₀ = 1 := by nlinarith [hgpq_le, hg_pos, hp_pos, hq_pos]
  have hp1 : p = 1 := by nlinarith [hgpq_le, hg_pos, hp_pos, hq_pos]
  have hq1 : q = 1 := by nlinarith [hgpq_le, hg_pos, hp_pos, hq_pos]
  subst hg1 hp1 hq1
  simp [ha_eq, hb_eq, hc_eq]

private lemma not_injective_of_linear_gap_ge_two {f : ℕ → ℕ → ℕ} {d e f₀ : ℤ}
    (hform : ∀ x y : ℕ, (f x y : ℤ) =
      ((x + y + 1).choose 2 : ℤ) + d * (x : ℤ) + e * (y : ℤ) + f₀)
    (hgap : 2 ≤ d - e) : ¬ Injective (uncurry f) := by
  intro hinj
  let kℤ : ℤ := max 1 (e + 2)
  have hk_pos : 1 ≤ kℤ := le_max_left 1 (e + 2)
  have hk_ge_e : e + 2 ≤ kℤ := le_max_right 1 (e + 2)
  let k : ℕ := kℤ.toNat
  have hk : (k : ℤ) = kℤ := Int.toNat_of_nonneg (by omega)
  let sℤ : ℤ := kℤ * (d - e) - e - 1
  have hs_ge_k : kℤ ≤ sℤ := by nlinarith [hk_pos, hk_ge_e, hgap]
  let s : ℕ := sℤ.toNat
  have hs : (s : ℤ) = sℤ := Int.toNat_of_nonneg (by omega)
  have hks : k ≤ s := by omega
  have heq_int : (f k (s - k) : ℤ) = (f 0 (s + 1) : ℤ) := by
    rw [hform k (s - k), hform 0 (s + 1)]
    have hsum_eq : k + (s - k) + 1 = s + 1 := by omega
    have hsk_cast : ((s - k : ℕ) : ℤ) = (s : ℤ) - (k : ℤ) := Int.ofNat_sub hks
    rw [hsum_eq, zero_add, hsk_cast, choose_add_two_two_int s]
    push_cast
    rw [hk, hs]
    dsimp [sℤ]
    ring
  have heq_nat : f k (s - k) = f 0 (s + 1) := Int.ofNat.inj heq_int
  have hp := hinj (show uncurry f (k, s - k) = uncurry f (0, s + 1) from heq_nat)
  have hk0 : k = 0 := (Prod.ext_iff.mp hp).1
  omega

private lemma eq_cantorPair_of_antidiag_shift {f : ℕ → ℕ → ℕ} (hbij : Bijective (uncurry f))
    {d f₀ : ℤ} (hf₀ : 0 ≤ f₀)
    (hform : ∀ x y : ℕ, (f x y : ℤ) =
      (Nat.cantorPair x y : ℤ) + d * ((x : ℤ) + (y : ℤ)) + f₀) :
    f = Nat.cantorPair := by
  have hd_nonneg : 0 ≤ d := by
    by_contra hd_neg
    push Not at hd_neg
    let s : ℕ := (-d).toNat
    have hs : (s : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    have hs1 : 1 ≤ s := by omega
    have heq_int : (f (s - 1) 1 : ℤ) = (f (s + 1) 0 : ℤ) := by
      rw [hform (s - 1) 1, hform (s + 1) 0, Nat.cantorPair_def, Nat.cantorPair_def]
      have hsum1 : s - 1 + 1 = s := by omega
      have hs_sub : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := Int.ofNat_sub hs1
      rw [hsum1, add_zero, hs_sub]
      push_cast
      rw [choose_add_two_two_int s, hs]
      ring
    have heq_nat : f (s - 1) 1 = f (s + 1) 0 := Int.ofNat.inj heq_int
    have hp := hbij.injective (show uncurry f (s - 1, 1) = uncurry f (s + 1, 0) from heq_nat)
    have h10 : (1 : ℕ) = 0 := (Prod.ext_iff.mp hp).2
    omega
  have hpos_of_ne : ∀ x y : ℕ, (x, y) ≠ (0, 0) → 1 + d + f₀ ≤ (f x y : ℤ) := by
    intro x y hne
    have h0 : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ ↦ hne (Prod.ext hx hy)
    have hcp : Nat.cantorPair x y ≠ 0 := mt Nat.cantorPair_eq_zero_iff.mp h0
    rw [hform x y]
    nlinarith [show (1 : ℤ) ≤ (Nat.cantorPair x y : ℤ) by omega,
      show (1 : ℤ) ≤ (x : ℤ) + (y : ℤ) by omega, hd_nonneg]
  have hf₀_zero : f₀ = 0 := by
    obtain ⟨⟨x₀, y₀⟩, hz0⟩ := hbij.surjective 0
    rcases eq_or_ne (x₀, y₀) (0, 0) with h00 | hne
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h00
      have h0 := hform 0 0
      dsimp [uncurry] at hz0
      rw [hz0, Nat.cantorPair_zero_zero] at h0
      norm_num at h0
      omega
    · have hge := hpos_of_ne x₀ y₀ hne
      dsimp [uncurry] at hz0
      rw [hz0] at hge
      omega
  have hd_zero : d = 0 := by
    by_contra hd_ne
    have hd1 : 1 ≤ d := lt_of_le_of_ne hd_nonneg (Ne.symm hd_ne)
    obtain ⟨⟨x₁, y₁⟩, hz1⟩ := hbij.surjective 1
    rcases eq_or_ne (x₁, y₁) (0, 0) with h00 | hne
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h00
      have h0 := hform 0 0
      dsimp [uncurry] at hz1
      rw [hz1, Nat.cantorPair_zero_zero, hf₀_zero] at h0
      norm_num at h0
    · have hge := hpos_of_ne x₁ y₁ hne
      dsimp [uncurry] at hz1
      rw [hz1, hf₀_zero] at hge
      omega
  funext x y
  have hxy := hform x y
  rw [hd_zero, hf₀_zero, zero_mul, add_zero, add_zero] at hxy
  exact Int.ofNat.inj hxy

private lemma fueterPolya_step4_linear_rigidity {f : ℕ → ℕ → ℕ} (hbij : Bijective (uncurry f))
    {d₁ e₁ f₀ : ℤ} (hf₀ : 0 ≤ f₀)
    (heval : ∀ x y : ℕ, 2 * (f x y : ℤ) =
      ((x : ℤ) + (y : ℤ)) ^ 2 + d₁ * (x : ℤ) + e₁ * (y : ℤ) + 2 * f₀) :
    f = Nat.cantorPair ∨ f = swap Nat.cantorPair := by
  -- Step 1: Parity forces `d₁ = 2 d + 1` and `e₁ = 2 e + 1`.
  let d : ℤ := (d₁ - 1) / 2
  let e : ℤ := (e₁ - 1) / 2
  have hd_odd : d₁ = 2 * d + 1 := by
    have h10 := heval 1 0
    norm_num at h10
    omega
  have he_odd : e₁ = 2 * e + 1 := by
    have h01 := heval 0 1
    norm_num at h01
    omega
  have hform : ∀ x y : ℕ, (f x y : ℤ) =
      ((x + y + 1).choose 2 : ℤ) + d * (x : ℤ) + e * (y : ℤ) + f₀ := by
    intro x y
    have h2 := heval x y
    have htri :
        2 * ((x + y + 1).choose 2 : ℤ) = ((x : ℤ) + (y : ℤ)) * ((x : ℤ) + (y : ℤ) + 1) := by
      exact_mod_cast (by simpa [mul_comm] using Nat.choose_succ_right_eq (x + y + 1) 1 :
        2 * (x + y + 1).choose 2 = (x + y) * (x + y + 1))
    rw [hd_odd, he_odd] at h2
    linarith [h2, htri]
  -- Step 2: Injectivity forces `|d - e| = 1`.
  have hne_de : d ≠ e := by
    intro hde
    have heq_int : (f 1 0 : ℤ) = (f 0 1 : ℤ) := by
      rw [hform 1 0, hform 0 1, hde]
      norm_num
    have heq_nat : f 1 0 = f 0 1 := Int.ofNat.inj heq_int
    have hp := hbij.injective (show uncurry f (1, 0) = uncurry f (0, 1) from heq_nat)
    have h10 : (1 : ℕ) = 0 := (Prod.ext_iff.mp hp).1
    omega
  have hgap_lt2 : d - e < 2 := by
    by_contra hge
    exact not_injective_of_linear_gap_ge_two hform (not_lt.mp hge) hbij.injective
  have hbij_swap : Bijective (uncurry (swap f)) :=
    (uncurry_flip f).symm ▸ hbij.comp Prod.swap_bijective
  have hform_swap : ∀ x y : ℕ, (swap f x y : ℤ) =
      ((x + y + 1).choose 2 : ℤ) + e * (x : ℤ) + d * (y : ℤ) + f₀ := by
    intro x y
    dsimp [swap]
    rw [hform y x, add_comm y x]
    ring
  have hgap_swap_lt2 : e - d < 2 := by
    by_contra hge
    exact not_injective_of_linear_gap_ge_two hform_swap (not_lt.mp hge) hbij_swap.injective
  -- Step 3: Bijectivity kills the antidiagonal shift in both `e = d + 1` and `d = e + 1` cases.
  have hcases : e = d + 1 ∨ d = e + 1 := by omega
  rcases hcases with hed | hde
  · left
    refine eq_cantorPair_of_antidiag_shift (d := d) hbij hf₀ fun x y ↦ ?_
    rw [hform x y, hed, Nat.cantorPair_def]
    push_cast
    ring
  · right
    have hswap_eq : swap f = Nat.cantorPair :=
      eq_cantorPair_of_antidiag_shift (d := e) hbij_swap hf₀ fun x y ↦ by
        rw [hform_swap x y, hde, Nat.cantorPair_def]
        push_cast
        ring
    funext x y
    exact congrFun (congrFun hswap_eq y) x

/-- **Parabolic Fueter–Pólya Theorem**: let `f : ℕ → ℕ → ℕ` be represented on `ℕ × ℕ` by a
rational quadratic polynomial `A x² + B x y + C y² + D x + E y + F` with parabolic discriminant
`B ^ 2 = 4 * A * C`. Then `Function.uncurry f : ℕ × ℕ → ℕ` is bijective if and only if
`f = Nat.cantorPair` or `f = Function.swap Nat.cantorPair`. -/
theorem bijective_uncurry_iff_eq_cantorPair_or_swap {f : ℕ → ℕ → ℕ} {A B C D E F : ℚ}
    (hdisc : B ^ 2 = 4 * A * C)
    (hpoly : ∀ x y : ℕ, (f x y : ℚ) =
      A * (x : ℚ) ^ 2 + B * (x : ℚ) * (y : ℚ) + C * (y : ℚ) ^ 2 +
        D * (x : ℚ) + E * (y : ℚ) + F) :
    Bijective (uncurry f) ↔ f = Nat.cantorPair ∨ f = swap Nat.cantorPair := by
  constructor
  · intro hbij
    -- Step 1: Clear rational denominators via discrete differences.
    obtain ⟨a₂, b₂, c₂, d₁, e₁, f₀, hf₀, hdisc_int, heval⟩ :=
      fueterPolya_step1_clear_denom hdisc hpoly
    -- Step 2: Establish positivity `a₂, b₂, c₂ > 0`.
    obtain ⟨ha, hb, hc⟩ := fueterPolya_step2_pos_coeffs hbij.injective hf₀ hdisc_int heval
    -- Step 3: Force unit leading coefficients `a₂ = b₂ = c₂ = 1` by antidiagonal counting.
    obtain ⟨ha1, hb1, hc1⟩ :=
      fueterPolya_step3_unit_coeffs hbij.surjective ha hb hc hf₀ hdisc_int heval
    -- Step 4: Determine linear and constant terms by antidiagonal rigidity.
    refine fueterPolya_step4_linear_rigidity (d₁ := d₁) (e₁ := e₁) hbij hf₀ fun x y ↦ ?_
    rw [heval x y, ha1, hb1, hc1]
    ring
  · rintro (rfl | rfl)
    · exact Nat.bijective_uncurry_cantorPair
    · exact (uncurry_flip Nat.cantorPair).symm ▸
        Nat.bijective_uncurry_cantorPair.comp Prod.swap_bijective

/-- Pointwise formulation of the parabolic Fueter–Pólya theorem: a parabolic rational quadratic
polynomial `f : ℕ → ℕ → ℕ` induces a bijection `ℕ × ℕ → ℕ` if and only if either
`∀ x y, f x y = Nat.cantorPair x y` or `∀ x y, f x y = Nat.cantorPair y x`. -/
theorem bijective_uncurry_iff_forall_eq_cantorPair_or_swap {f : ℕ → ℕ → ℕ} {A B C D E F : ℚ}
    (hdisc : B ^ 2 = 4 * A * C)
    (hpoly : ∀ x y : ℕ, (f x y : ℚ) =
      A * (x : ℚ) ^ 2 + B * (x : ℚ) * (y : ℚ) + C * (y : ℚ) ^ 2 +
        D * (x : ℚ) + E * (y : ℚ) + F) :
    Bijective (uncurry f) ↔
      (∀ x y, f x y = Nat.cantorPair x y) ∨ (∀ x y, f x y = Nat.cantorPair y x) := by
  rw [bijective_uncurry_iff_eq_cantorPair_or_swap hdisc hpoly]
  simp [funext_iff, swap]

/-! ### Sharpness: injectivity alone does not force `Nat.cantorPair` -/

/-- Shifted parabolic quadratic pairing `Nat.cantorPair x y + (x + y)`, witnessing that injectivity
alone (without surjectivity) does not force `Nat.cantorPair` or `Function.swap Nat.cantorPair` in
the parabolic Fueter–Pólya theorem. -/
def shiftedCantorPair (x y : ℕ) : ℕ :=
  Nat.cantorPair x y + (x + y)

/-- Definitional formula for `PaperLib.Nat.shiftedCantorPair`. -/
theorem shiftedCantorPair_def (x y : ℕ) :
    shiftedCantorPair x y = Nat.cantorPair x y + (x + y) := by
  rfl

/-- `PaperLib.Nat.shiftedCantorPair` is represented over `ℚ` by a quadratic polynomial with
parabolic discriminant `1 ^ 2 = 4 * (1 / 2) * (1 / 2)`. -/
theorem cast_shiftedCantorPair_rat (x y : ℕ) :
    (shiftedCantorPair x y : ℚ) =
      (1 / 2 : ℚ) * (x : ℚ) ^ 2 + 1 * (x : ℚ) * (y : ℚ) + (1 / 2 : ℚ) * (y : ℚ) ^ 2 +
        (3 / 2 : ℚ) * (x : ℚ) + (5 / 2 : ℚ) * (y : ℚ) + 0 := by
  rw [shiftedCantorPair_def, Nat.cast_add, cast_cantorPair_rat]
  push_cast
  ring

/-- `Function.uncurry PaperLib.Nat.shiftedCantorPair` is injective on `ℕ × ℕ`. -/
theorem injective_uncurry_shiftedCantorPair : Injective (uncurry shiftedCantorPair) := by
  have hmono : ∀ x₁ y₁ x₂ y₂ : ℕ,
      (x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ < y₂)) →
      shiftedCantorPair x₁ y₁ < shiftedCantorPair x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ h
    have hcp : Nat.cantorPair x₁ y₁ < Nat.cantorPair x₂ y₂ :=
      Nat.cantorPair_lt_cantorPair_iff.mpr h
    rw [shiftedCantorPair_def, shiftedCantorPair_def]
    rcases h with hsum | ⟨hsum, _⟩ <;> omega
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
  dsimp [uncurry] at heq
  rcases lt_trichotomy (Nat.cantorPair x₁ y₁) (Nat.cantorPair x₂ y₂) with hlt | heq_cp | hgt
  · exact absurd heq (ne_of_lt (hmono x₁ y₁ x₂ y₂ (Nat.cantorPair_lt_cantorPair_iff.mp hlt)))
  · obtain ⟨rfl, rfl⟩ := Nat.cantorPair_eq_cantorPair.mp heq_cp
    rfl
  · exact absurd heq.symm (ne_of_lt (hmono x₂ y₂ x₁ y₁ (Nat.cantorPair_lt_cantorPair_iff.mp hgt)))

/-- `PaperLib.Nat.shiftedCantorPair` misses `1 : ℕ`, hence
`Function.uncurry PaperLib.Nat.shiftedCantorPair` is not surjective and equals neither
`Nat.cantorPair` nor `Function.swap Nat.cantorPair`. -/
theorem not_surjective_uncurry_shiftedCantorPair :
    ¬ Surjective (uncurry shiftedCantorPair) ∧
      shiftedCantorPair ≠ Nat.cantorPair ∧
      shiftedCantorPair ≠ swap Nat.cantorPair := by
  have hmiss : ∀ x y : ℕ, shiftedCantorPair x y ≠ 1 := by
    intro x y
    rw [shiftedCantorPair_def]
    by_cases h0 : x = 0 ∧ y = 0
    · simp [h0]
    · have hcp : Nat.cantorPair x y ≠ 0 := mt Nat.cantorPair_eq_zero_iff.mp h0
      omega
  refine ⟨fun hsurj ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨⟨x, y⟩, hxy⟩ := hsurj 1
    exact hmiss x y hxy
  · have := congrFun (congrFun h1 1) 0
    exact hmiss 1 0 (by simpa [Nat.cantorPair_def] using this)
  · have := congrFun (congrFun h2 0) 1
    exact hmiss 0 1 (by simpa [swap, Nat.cantorPair_def] using this)

end PaperLib.Nat
