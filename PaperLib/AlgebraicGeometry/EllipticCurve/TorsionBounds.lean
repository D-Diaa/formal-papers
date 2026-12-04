/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

/-!
# Universal Torsion Bounds on Elliptic Curves in All Characteristics

This PaperLib module establishes universal divisibility and cardinality bounds on the $N$-torsion
subgroups $E(F)[N] = \mathrm{torsionBy}(E(F), N)$ of an elliptic curve $W$ over an arbitrary
field $F$, covering both the tame regime $\mathrm{char}(F) \nmid N$ and the wild characteristics
$\mathrm{char}(F) = 2$ (for $N = 2$) and $\mathrm{char}(F) = 3$ (for $N = 3$). All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `WeierstrassCurve.natCard_torsionBy_dvd_sq`: $|E(F)[N]| \mid N^2$ whenever $(N : F) \ne 0$.
* `WeierstrassCurve.natCard_torsionBy_prime_mem`: $|E(F)[p]| \in \{1, p, p^2\}$ for prime $p$
  with $(p : F) \ne 0$.
* `WeierstrassCurve.natCard_torsionBy_two_le_of_char_two`,
  `WeierstrassCurve.natCard_torsionBy_two_mem`, `WeierstrassCurve.natCard_torsionBy_two_le`:
  universal $2$-torsion bounds in characteristic $2$ ($|E(F)[2]| \in \{1, 2\}$) and arbitrary
  characteristic ($|E(F)[2]| \in \{1, 2, 4\}$ and $|E(F)[2]| \le 4$).
* `WeierstrassCurve.natCard_torsionBy_three_mem_of_char_three`,
  `WeierstrassCurve.natCard_torsionBy_three_le_of_char_three`,
  `WeierstrassCurve.natCard_torsionBy_three_mem`, `WeierstrassCurve.natCard_torsionBy_three_le`:
  universal $3$-torsion bounds in characteristic $3$ ($|E(F)[3]| \in \{1, 3\}$ and
  $|E(F)[3]| \le 3$) and arbitrary characteristic ($|E(F)[3]| \in \{1, 3, 9\}$ and
  $|E(F)[3]| \le 9$).
* `WeierstrassCurve.torsionBounds_witnesses`: explicit finite-field sharpness witnesses realizing
  $|E(\mathbb{F}_p)[2]| \in \{1, 2, 4\}$ over $\mathbb{F}_5$,
  $|E(\mathbb{F}_2)[2]| \in \{1, 2\}$, $|E(\mathbb{F}_3)[3]| \in \{1, 3\}$, and
  $|E(\mathbb{F}_p)[3]| \in \{1, 3, 9\}$ over $\mathbb{F}_5$ and $\mathbb{F}_7$.

## References

* [N. M. Katz and B. Mazur, *Arithmetic moduli of elliptic curves*][katz_mazur] (1985), Annals of
  Mathematics Studies 108, xiv+514, Ch. 2, doi:10.1515/9781400881710, ISBN 0-691-08349-5, MR772569.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009] (2009), Graduate Texts in
  Mathematics 106, Ch. III, §§1–2, 6 and Ch. V, §3, doi:10.1007/978-0-387-09494-6, ISBN
  978-0-387-09493-9.

## Tags

elliptic curves, torsion subgroup, division polynomials, finite fields, characteristic 2,
characteristic 3
-/

public section

namespace WeierstrassCurve

open Polynomial

private lemma mem_torsionBy_two_iff {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {x y : F} (hns : W.toAffine.Nonsingular x y) :
    Affine.Point.some x y hns ∈ AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) ↔
      W.toAffine.polynomialY.evalEval x y = 0 := by
  rw [← Affine.Point.some_add_self_eq_zero_iff hns, ← two_zsmul]
  exact Submodule.mem_torsionBy_iff _ _

private lemma mem_torsionBy_three_iff {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {x y : F} (hns : W.toAffine.Nonsingular x y) :
    Affine.Point.some x y hns ∈ AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ) ↔
      (W.ΨSq 3).eval x = 0 := by
  refine Iff.trans (Submodule.mem_torsionBy_iff _ _) ?_
  rw [← zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero]
  exact (eval_ΨSq_eq_zero_iff_zsmul_eq_zero W hns 3).symm

private lemma natCard_eq_one_of_forall_eq_zero {G : Type*} [Zero G] (h : ∀ P : G, P = 0) :
    Nat.card G = 1 :=
  have : Subsingleton G := ⟨fun P Q ↦ (h P).trans (h Q).symm⟩
  Nat.card_unique

private lemma natCard_torsionBy_eq_one_of_forall {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {n : ℤ}
    (h : ∀ x y : F, (hns : W.toAffine.Nonsingular x y) →
      Affine.Point.some x y hns ∉ AddSubgroup.torsionBy W.toAffine.Point n) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point n) = 1 :=
  natCard_eq_one_of_forall_eq_zero fun ⟨P, hP⟩ ↦ by
    rcases P with _ | ⟨x, y, hns⟩
    · rfl
    · exact absurd hP (h x y hns)

/-! ### General tame torsion divisibility -/

section GeneralTorsion

private lemma natCard_torsionBy_dvd_sq_of_hom {F K : Type*} [Field F] [Field K] [IsSepClosed K]
    [DecidableEq F] (W : WeierstrassCurve F) (f : F →+* K) [(W.map f).IsElliptic]
    (N : ℕ) (hN : (N : F) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) ∣ N ^ 2 := by
  classical
  have hN0 : N ≠ 0 := fun h0 ↦ hN (by simp [h0])
  have : NeZero N := ⟨hN0⟩
  have hNK : (N : K) ≠ 0 := by
    rw [← map_natCast f]
    exact (map_ne_zero f).mpr hN
  have hdvd : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) ∣
      Nat.card (AddSubgroup.torsionBy (W.map f).toAffine.Point (N : ℤ)) :=
    AddSubgroup.card_dvd_of_injective (W.torsionMapAlong f (N : ℤ))
      (W.torsionMapAlong_injective f (N : ℤ))
  obtain ⟨e⟩ := (W.map f).torsion_addEquiv_prod N hNK
  have hcard : Nat.card (AddSubgroup.torsionBy (W.map f).toAffine.Point (N : ℤ)) = N ^ 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, sq]
  exact hcard ▸ hdvd

/-- If $N \in \mathbb{N}$ is invertible in the field $F$, then the $N$-torsion subgroup of an
elliptic curve $W / F$ has cardinality dividing $N^2$. -/
theorem natCard_torsionBy_dvd_sq {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (N : ℕ) (hN : (N : F) ≠ 0) [DecidableEq F] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) ∣ N ^ 2 :=
  natCard_torsionBy_dvd_sq_of_hom W (algebraMap F (SeparableClosure F)) N hN

/-- If $p$ is a prime invertible in the field $F$, then $|W(F)[p]| \in \{1, p, p^2\}$. -/
theorem natCard_torsionBy_prime_mem {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (hpF : (p : F) ≠ 0) [DecidableEq F] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) ∈ ({1, p, p ^ 2} : Set ℕ) := by
  obtain ⟨k, hk, heq⟩ := (Nat.dvd_prime_pow hp.out).mp (natCard_torsionBy_dvd_sq W p hpF)
  rw [heq]
  interval_cases k
  · exact Or.inl (pow_zero p)
  · exact Or.inr (Or.inl (pow_one p))
  · exact Or.inr (Or.inr rfl)

end GeneralTorsion

/-! ### 2-torsion in all characteristics -/

section TwoTorsion

private lemma natCard_eq_two_of_ne_zero {G : Type*} [AddCommGroup G] {P : G} (hP : P ≠ 0)
    (hmem : ∀ Q : G, Q = 0 ∨ Q = P) : Nat.card G = 2 := by
  classical
  let e : Bool ≃ G :=
    { toFun := fun b ↦ if b then P else 0
      invFun := fun Q ↦ decide (Q = P)
      left_inv := fun b ↦ by cases b <;> simp [hP.symm]
      right_inv := fun Q ↦ by rcases hmem Q with rfl | rfl <;> simp [hP.symm] }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Over a field of characteristic $2$, the $2$-torsion subgroup of an elliptic curve has
cardinality in $\{1, 2\}$. -/
theorem natCard_torsionBy_two_le_of_char_two {F : Type*} [Field F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [DecidableEq F] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) ∈ ({1, 2} : Set ℕ) := by
  -- Step 1: reduce `W_Y(x, y)` to `a₁ * x + a₃` and dispose of `a₁ = 0`.
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hψ : ∀ x y : F, W.toAffine.polynomialY.evalEval x y = W.a₁ * x + W.a₃ := fun x y ↦ by
    rw [Affine.evalEval_polynomialY, h2, zero_mul, zero_add]
  by_cases ha₁ : W.a₁ = 0
  · have ha₃ : W.a₃ ≠ 0 := by
      have hΔ := W.isUnit_Δ.ne_zero
      rw [W.Δ_of_char_two, ha₁] at hΔ
      simpa using hΔ
    exact Or.inl (natCard_torsionBy_eq_one_of_forall fun x y hns hmem ↦
      ha₃ (by simpa [hψ, ha₁] using (mem_torsionBy_two_iff hns).mp hmem))
  -- Step 2: if a nonzero `2`-torsion point exists when `a₁ ≠ 0`, it is unique.
  · by_cases htriv : ∀ P : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ), P = 0
    · exact Or.inl (natCard_eq_one_of_forall_eq_zero htriv)
    · push Not at htriv
      obtain ⟨⟨P₁_val, hP₁_mem⟩, hP₁⟩ := htriv
      rcases P₁_val with _ | ⟨x₁, y₁, hns₁⟩
      · exact absurd rfl hP₁
      have hψ₁ : W.toAffine.polynomialY.evalEval x₁ y₁ = 0 :=
        (mem_torsionBy_two_iff hns₁).mp hP₁_mem
      have hx₁ : W.a₁ * x₁ + W.a₃ = 0 := hψ x₁ y₁ ▸ hψ₁
      refine Or.inr (natCard_eq_two_of_ne_zero (P := ⟨_, hP₁_mem⟩) hP₁ fun ⟨Q, hQ⟩ ↦ ?_)
      rcases Q with _ | ⟨x₂, y₂, hns₂⟩
      · exact Or.inl rfl
      · have hψ₂ : W.toAffine.polynomialY.evalEval x₂ y₂ = 0 :=
          (mem_torsionBy_two_iff hns₂).mp hQ
        have hx₂ : W.a₁ * x₂ + W.a₃ = 0 := hψ x₂ y₂ ▸ hψ₂
        have hx : x₂ = x₁ := by
          have hsub : W.a₁ * (x₂ - x₁) = 0 := by linear_combination hx₂ - hx₁
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left ha₁)
        subst hx
        obtain rfl := Affine.Y_eq_of_evalEval_polynomialY_eq_zero hns₁.1 hψ₁ hns₂.1
        exact Or.inr rfl

/-- Over an arbitrary field $F$, the $2$-torsion subgroup of an elliptic curve has cardinality in
$\{1, 2, 4\}$. -/
theorem natCard_torsionBy_two_mem {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    [DecidableEq F] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) ∈ ({1, 2, 4} : Set ℕ) := by
  by_cases h2 : (2 : F) = 0
  · have : CharP F 2 := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero Nat.prime_two
      (by simpa using h2))
    rcases natCard_torsionBy_two_le_of_char_two W with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa using natCard_torsionBy_prime_mem W 2 (by simpa using h2)

/-- Over an arbitrary field $F$, the $2$-torsion subgroup of an elliptic curve has at most $4$
elements. -/
theorem natCard_torsionBy_two_le {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    [DecidableEq F] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) ≤ 4 := by
  have hmem := natCard_torsionBy_two_mem W
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

end TwoTorsion

/-! ### 3-torsion in all characteristics -/

section ThreeTorsion

private lemma eval_ΨSq_three_of_char_three {F : Type*} [Field F] [CharP F 3]
    (W : WeierstrassCurve F) (x : F) :
    (W.ΨSq 3).eval x = (W.b₂ * x ^ 3 + W.b₈) ^ 2 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  rw [ΨSq_three, Ψ₃]
  simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
  linear_combination (x ^ 4 + W.b₄ * x ^ 2 + W.b₆ * x) *
    (3 * x ^ 4 + 2 * W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + 2 * W.b₈) * h3

private lemma b₂_ne_zero_of_char_three_of_eval_ΨSq_three_eq_zero {F : Type*} [Field F] [CharP F 3]
    (W : WeierstrassCurve F) [W.IsElliptic] {x : F} (hx : (W.ΨSq 3).eval x = 0) :
    W.b₂ ≠ 0 := by
  intro hb₂
  rw [eval_ΨSq_three_of_char_three, hb₂, zero_mul, zero_add,
    pow_eq_zero_iff two_ne_zero] at hx
  have hb₄ : W.b₄ = 0 := by
    have hrel := W.b_relation_of_char_three
    rw [hx, hb₂, zero_mul, zero_sub, zero_eq_neg] at hrel
    exact (pow_eq_zero_iff two_ne_zero).mp hrel
  exact W.isUnit_Δ.ne_zero (by rw [W.Δ_of_char_three, hb₂, hb₄]; ring)

private lemma natCard_eq_three_of_ne_zero {G : Type*} [AddCommGroup G] {P : G} (hP : P ≠ 0)
    (hneg : P ≠ -P) (hmem : ∀ Q : G, Q = 0 ∨ Q = P ∨ Q = -P) : Nat.card G = 3 := by
  classical
  let e : Fin 3 ≃ G :=
    { toFun := ![0, P, -P]
      invFun := fun Q ↦ if Q = 0 then 0 else if Q = P then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hP, neg_ne_zero.mpr hP, hneg.symm]
      right_inv := fun Q ↦ by
        rcases hmem Q with rfl | rfl | rfl <;> simp [hP, neg_ne_zero.mpr hP, hneg.symm] }
  rw [Nat.card_congr e.symm, Nat.card_fin]

private lemma torsionBy_three_ne_neg {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {x y : F} (hns : W.toAffine.Nonsingular x y)
    (hmem : Affine.Point.some x y hns ∈ AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) :
    (⟨_, hmem⟩ : AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) ≠ -⟨_, hmem⟩ := by
  intro heq
  have h2P : (2 : ℤ) • Affine.Point.some x y hns = 0 := by
    rw [two_zsmul]
    exact eq_neg_iff_add_eq_zero.mp (congrArg Subtype.val heq)
  have h3P : (3 : ℤ) • Affine.Point.some x y hns = 0 :=
    (Submodule.mem_torsionBy_iff _ _).mp hmem
  have h1P : Affine.Point.some x y hns = 0 := by
    calc Affine.Point.some x y hns
        = ((3 : ℤ) - (2 : ℤ)) • Affine.Point.some x y hns := by norm_num
      _ = (3 : ℤ) • Affine.Point.some x y hns - (2 : ℤ) • Affine.Point.some x y hns :=
        sub_zsmul _ _ _
      _ = 0 := by rw [h3P, h2P, sub_zero]
  exact Affine.Point.some_ne_zero hns h1P

/-- Over a field of characteristic $3$, the $3$-torsion subgroup of an elliptic curve has
cardinality in $\{1, 3\}$. -/
theorem natCard_torsionBy_three_mem_of_char_three {F : Type*} [Field F] [CharP F 3]
    (W : WeierstrassCurve F) [W.IsElliptic] [DecidableEq F] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) ∈ ({1, 3} : Set ℕ) := by
  -- Step 1: isolate the trivial-torsion case.
  by_cases htriv : ∀ P : AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ), P = 0
  · exact Or.inl (natCard_eq_one_of_forall_eq_zero htriv)
  -- Step 2: pick a nonzero `3`-torsion point `P₁ = (x₁, y₁)` and force `b₂ ≠ 0`.
  · push Not at htriv
    obtain ⟨⟨P₁_val, hP₁_mem⟩, hP₁⟩ := htriv
    rcases P₁_val with _ | ⟨x₁, y₁, hns₁⟩
    · exact absurd rfl hP₁
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    have hΨ₁ : (W.ΨSq 3).eval x₁ = 0 := (mem_torsionBy_three_iff hns₁).mp hP₁_mem
    have hb₂ : W.b₂ ≠ 0 := b₂_ne_zero_of_char_three_of_eval_ΨSq_three_eq_zero W hΨ₁
    have hr₁ : W.b₂ * x₁ ^ 3 + W.b₈ = 0 := by
      rwa [eval_ΨSq_three_of_char_three, pow_eq_zero_iff two_ne_zero] at hΨ₁
    -- Step 3: show every other `3`-torsion point shares `x₁`, hence lies in `{0, P₁, -P₁}`.
    refine Or.inr (natCard_eq_three_of_ne_zero (P := ⟨_, hP₁_mem⟩) hP₁
        (torsionBy_three_ne_neg hns₁ hP₁_mem) fun ⟨Q, hQ⟩ ↦ ?_)
    rcases Q with _ | ⟨x₂, y₂, hns₂⟩
    · exact Or.inl rfl
    · have hΨ₂ : (W.ΨSq 3).eval x₂ = 0 := (mem_torsionBy_three_iff hns₂).mp hQ
      have hr₂ : W.b₂ * x₂ ^ 3 + W.b₈ = 0 := by
        rwa [eval_ΨSq_three_of_char_three, pow_eq_zero_iff two_ne_zero] at hΨ₂
      have hcube : (x₁ - x₂) ^ 3 = 0 := by
        have hsub : W.b₂ * (x₁ ^ 3 - x₂ ^ 3) = 0 := by linear_combination hr₁ - hr₂
        have hx3 : x₁ ^ 3 - x₂ ^ 3 = 0 := (mul_eq_zero.mp hsub).resolve_left hb₂
        linear_combination hx3 - (x₁ ^ 2 * x₂ - x₁ * x₂ ^ 2) * h3
      have hx : x₂ = x₁ := (sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hcube)).symm
      rcases Affine.Point.eq_or_eq_neg_of_xCoord_eq (Affine.Point.some_ne_zero hns₂)
          (Affine.Point.some_ne_zero hns₁) (by simp [hx]) with h | h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))

/-- Over a field of characteristic $3$, the $3$-torsion subgroup of an elliptic curve has at most
$3$ elements. -/
theorem natCard_torsionBy_three_le_of_char_three {F : Type*} [Field F] [CharP F 3]
    (W : WeierstrassCurve F) [W.IsElliptic] [DecidableEq F] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) ≤ 3 := by
  have hmem := natCard_torsionBy_three_mem_of_char_three W
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

/-- Over an arbitrary field $F$, the $3$-torsion subgroup of an elliptic curve has cardinality in
$\{1, 3, 9\}$. -/
theorem natCard_torsionBy_three_mem {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    [DecidableEq F] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) ∈ ({1, 3, 9} : Set ℕ) := by
  by_cases h3 : (3 : F) = 0
  · have : CharP F 3 := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero Nat.prime_three
      (by simpa using h3))
    rcases natCard_torsionBy_three_mem_of_char_three W with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    simpa using natCard_torsionBy_prime_mem W 3 (by simpa using h3)

/-- Over an arbitrary field $F$, the $3$-torsion subgroup of an elliptic curve has at most $9$
elements. -/
theorem natCard_torsionBy_three_le {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    [DecidableEq F] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) ≤ 9 := by
  have hmem := natCard_torsionBy_three_mem W
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

end ThreeTorsion

/-! ### Concrete sharpness witnesses over finite fields -/

section Witnesses

private lemma eval_ΨSq_three_shortCurve {F : Type*} [Field F] (A B x : F) :
    ((shortCurve A B).ΨSq 3).eval x =
      (3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2) ^ 2 := by
  rw [ΨSq_three, Ψ₃]
  simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
  simp only [b₂, b₄, b₆, b₈, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
    shortCurve_a₆]
  ring

private def p5_two_pts : Fin 3 → ZMod 5 := ![0, 1, 4]

private def p7_three_pts : Fin 8 → ZMod 7 × ZMod 7 :=
  ![(0, 3), (0, 4), (3, 1), (3, 6), (5, 1), (5, 6), (6, 1), (6, 6)]

private lemma zmod5_Δ_checks :
    (shortCurve (1 : ZMod 5) 1).Δ ≠ 0 ∧ (shortCurve (0 : ZMod 5) 1).Δ ≠ 0 ∧
    (shortCurve (-1 : ZMod 5) 0).Δ ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> · rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; decide

private lemma zmod5_two_checks :
    (∀ y : ZMod 5, 2 * y = 0 → y = 0) ∧
    (∀ x : ZMod 5, (0 : ZMod 5) ^ 2 ≠ x ^ 3 + 1 * x + 1) ∧
    ((0 : ZMod 5) ^ 2 = 4 ^ 3 + 0 * 4 + 1 ∧ -(3 * (4 : ZMod 5) ^ 2) ≠ 0) ∧
    (∀ x : ZMod 5, (0 : ZMod 5) ^ 2 = x ^ 3 + 0 * x + 1 → x = 4) ∧
    (∀ i : Fin 3, (p5_two_pts i) ^ 3 - p5_two_pts i = 0 ∧
      -(3 * (p5_two_pts i) ^ 2 + (-1)) ≠ 0) ∧
    (∀ i j : Fin 3, p5_two_pts i = p5_two_pts j → i = j) ∧
    (∀ x : ZMod 5, (0 : ZMod 5) ^ 2 = x ^ 3 + (-1) * x + 0 →
      ∃ i : Fin 3, p5_two_pts i = x) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma zmod5_three_checks :
    (∀ x : ZMod 5, (3 * x ^ 4 + 6 * (-1) * x ^ 2 + 12 * 0 * x - (-1) ^ 2) ^ 2 ≠ 0) ∧
    ((1 : ZMod 5) ^ 2 = 0 ^ 3 + 0 * 0 + 1 ∧ 2 * (1 : ZMod 5) ≠ 0) ∧
    (∀ x y : ZMod 5, y ^ 2 = x ^ 3 + 0 * x + 1 →
      (3 * x ^ 4 + 6 * 0 * x ^ 2 + 12 * 1 * x - 0 ^ 2) ^ 2 = 0 → x = 0) := by
  refine ⟨by decide, by decide, by decide⟩

private lemma zmod2_checks :
    (⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve (ZMod 2)).Δ ≠ 0 ∧
    (⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).Δ ≠ 0 ∧
    ((1 : ZMod 2) ^ 2 + 1 * 0 * 1 + 0 * 1 = 0 ^ 3 + 0 * 0 ^ 2 + 0 * 0 + 1 ∧
      1 * (1 : ZMod 2) - (3 * 0 ^ 2 + 2 * 0 * 0 + 0) ≠ 0) ∧
    (∀ x y : ZMod 2, 2 * y + 1 * x + 0 = 0 →
      y ^ 2 + 1 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + 1 → x = 0 ∧ y = 1) := by
  refine ⟨?_, ?_, by decide, by decide⟩ <;> · rw [WeierstrassCurve.Δ_of_char_two]; decide

private lemma zmod3_checks :
    (shortCurve (1 : ZMod 3) 0).Δ ≠ 0 ∧
    (⟨0, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 3)).Δ ≠ 0 ∧
    ((1 : ZMod 3) ^ 2 + 0 * 2 * 1 + 0 * 1 = 2 ^ 3 + 1 * 2 ^ 2 + 0 * 2 + 1 ∧
      2 * (1 : ZMod 3) + 0 * 2 + 0 ≠ 0 ∧ ((4 : ZMod 3) * 2 ^ 3 + 4) ^ 2 = 0) ∧
    (∀ x : ZMod 3, ((4 : ZMod 3) * x ^ 3 + 4) ^ 2 = 0 → x = 2) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; decide
  · rw [WeierstrassCurve.Δ_of_char_three]; decide

private lemma zmod7_checks :
    (shortCurve (0 : ZMod 7) 2).Δ ≠ 0 ∧
    (∀ x y : ZMod 7, y ^ 2 = x ^ 3 + 0 * x + 2 → ∃ i : Fin 8, p7_three_pts i = (x, y)) ∧
    (∀ i : Fin 8, let (x, y) := p7_three_pts i
      y ^ 2 = x ^ 3 + 0 * x + 2 ∧ 2 * y ≠ 0 ∧
        (3 * x ^ 4 + 6 * 0 * x ^ 2 + 12 * 2 * x - 0 ^ 2) ^ 2 = 0) ∧
    (∀ i j : Fin 8, p7_three_pts i = p7_three_pts j → i = j) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; decide

private lemma natCard_eq_succ_of_fin {G : Type*} [AddCommGroup G] {k : ℕ} (f : Fin k → G)
    (hne : ∀ i, f i ≠ 0) (hinj : Function.Injective f)
    (hsurj : ∀ Q : G, Q ≠ 0 → ∃ i, f i = Q) : Nat.card G = k + 1 := by
  let g : Option (Fin k) → G
    | none => 0
    | some i => f i
  have hbij : Function.Bijective g := ⟨fun a b hab ↦ by
    rcases a with _ | i <;> rcases b with _ | j
    · rfl
    · exact absurd hab.symm (hne j)
    · exact absurd hab (hne i)
    · exact congrArg some (hinj hab), fun Q ↦ by
    by_cases h0 : Q = 0
    · exact ⟨none, h0.symm⟩
    · obtain ⟨i, hi⟩ := hsurj Q h0
      exact ⟨some i, hi⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin]

private lemma natCard_torsionBy_two_eq_two_of_unique {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {x₁ y₁ : F} (hns₁ : W.toAffine.Nonsingular x₁ y₁)
    (hψ₁ : W.toAffine.polynomialY.evalEval x₁ y₁ = 0)
    (huniq : ∀ x y : F, W.toAffine.Nonsingular x y → W.toAffine.polynomialY.evalEval x y = 0 →
      x = x₁ ∧ y = y₁) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) = 2 := by
  have hmem₁ := (mem_torsionBy_two_iff hns₁).mpr hψ₁
  refine natCard_eq_two_of_ne_zero (P := ⟨_, hmem₁⟩)
    (fun h ↦ Affine.Point.some_ne_zero hns₁ (by simpa using congrArg Subtype.val h))
    fun ⟨Q, hQ⟩ ↦ ?_
  rcases Q with _ | ⟨x, y, hns⟩
  · exact Or.inl rfl
  · obtain ⟨rfl, rfl⟩ := huniq x y hns ((mem_torsionBy_two_iff hns).mp hQ)
    exact Or.inr rfl

private lemma natCard_torsionBy_three_eq_three_of_unique {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {x₁ y₁ : F} (hns₁ : W.toAffine.Nonsingular x₁ y₁)
    (hΨ₁ : (W.ΨSq 3).eval x₁ = 0)
    (huniq : ∀ x y : F, W.toAffine.Nonsingular x y → (W.ΨSq 3).eval x = 0 → x = x₁) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (3 : ℤ)) = 3 := by
  have hmem₁ := (mem_torsionBy_three_iff hns₁).mpr hΨ₁
  refine natCard_eq_three_of_ne_zero (P := ⟨_, hmem₁⟩)
    (fun h ↦ Affine.Point.some_ne_zero hns₁ (by simpa using congrArg Subtype.val h))
    (torsionBy_three_ne_neg hns₁ hmem₁) fun ⟨Q, hQ⟩ ↦ ?_
  rcases Q with _ | ⟨x, y, hns⟩
  · exact Or.inl rfl
  · have hx := huniq x y hns ((mem_torsionBy_three_iff hns).mp hQ)
    rcases Affine.Point.eq_or_eq_neg_of_xCoord_eq (Affine.Point.some_ne_zero hns)
        (Affine.Point.some_ne_zero hns₁) (by simp [hx]) with h | h
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))

private lemma shortCurve_nonsingular_of {F : Type*} [Field F] {A B x y : F}
    (heq : y ^ 2 = x ^ 3 + A * x + B) (hxy : -(3 * x ^ 2 + A) ≠ 0 ∨ 2 * y ≠ 0) :
    (shortCurve A B).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', shortCurve_equation_iff]
  refine ⟨heq, hxy.imp (fun h ↦ ?_) (fun h ↦ ?_)⟩
  · simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₄, zero_mul, mul_zero, zero_sub, add_zero]
    exact h
  · simp only [shortCurve_a₁, shortCurve_a₃, zero_mul, add_zero]
    exact h

private lemma shortCurve_zmod5_y_eq_zero {A B x y : ZMod 5}
    (hψ : (shortCurve A B).toAffine.polynomialY.evalEval x y = 0) : y = 0 := by
  rw [Affine.evalEval_polynomialY, shortCurve_a₁, shortCurve_a₃, zero_mul, add_zero,
    add_zero] at hψ
  exact zmod5_two_checks.1 y hψ

private lemma zmod5_two_witnesses :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ((shortCurve (1 : ZMod 5) 1).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (1 : ZMod 5) 1).toAffine.Point (2 : ℤ)) = 1) ∧
    ((shortCurve (0 : ZMod 5) 1).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (0 : ZMod 5) 1).toAffine.Point (2 : ℤ)) = 2) ∧
    ((shortCurve (-1 : ZMod 5) 0).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy
        (shortCurve (-1 : ZMod 5) 0).toAffine.Point (2 : ℤ)) = 4) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨⟨⟨IsUnit.mk0 _ zmod5_Δ_checks.1⟩, ?_⟩, ⟨⟨IsUnit.mk0 _ zmod5_Δ_checks.2.1⟩, ?_⟩,
    ⟨⟨IsUnit.mk0 _ zmod5_Δ_checks.2.2⟩, ?_⟩⟩
  · refine natCard_torsionBy_eq_one_of_forall fun x y hns hmem ↦ ?_
    obtain rfl := shortCurve_zmod5_y_eq_zero ((mem_torsionBy_two_iff hns).mp hmem)
    exact zmod5_two_checks.2.1 x ((shortCurve_equation_iff (1 : ZMod 5) 1 x 0).mp hns.1)
  · have hns₁ := shortCurve_nonsingular_of zmod5_two_checks.2.2.1.1
      (Or.inl zmod5_two_checks.2.2.1.2)
    refine natCard_torsionBy_two_eq_two_of_unique hns₁
      (by rw [Affine.evalEval_polynomialY]; simp) fun x y hns hψ ↦ ?_
    obtain rfl := shortCurve_zmod5_y_eq_zero hψ
    exact ⟨zmod5_two_checks.2.2.2.1 x ((shortCurve_equation_iff (0 : ZMod 5) 1 x 0).mp hns.1), rfl⟩
  · have mk2 : ∀ i : Fin 3,
        ∃ hns : (shortCurve (-1 : ZMod 5) 0).toAffine.Nonsingular (p5_two_pts i) 0,
          Affine.Point.some (p5_two_pts i) 0 hns ∈
            AddSubgroup.torsionBy (shortCurve (-1 : ZMod 5) 0).toAffine.Point (2 : ℤ) := fun i ↦ by
      obtain ⟨heq, hdx⟩ := zmod5_two_checks.2.2.2.2.1 i
      have heq' : (0 : ZMod 5) ^ 2 = (p5_two_pts i) ^ 3 + (-1) * p5_two_pts i + 0 := by
        linear_combination -heq
      have hns := shortCurve_nonsingular_of heq' (Or.inl hdx)
      exact ⟨hns, (mem_torsionBy_two_iff hns).mpr (by rw [Affine.evalEval_polynomialY]; simp)⟩
    refine natCard_eq_succ_of_fin (fun i : Fin 3 ↦ (⟨_, (mk2 i).2⟩ :
        AddSubgroup.torsionBy (shortCurve (-1 : ZMod 5) 0).toAffine.Point (2 : ℤ)))
      (fun i h ↦ Affine.Point.some_ne_zero (mk2 i).1 (congrArg Subtype.val h))
      (fun i j hij ↦ by
        injection congrArg Subtype.val hij with hx
        exact zmod5_two_checks.2.2.2.2.2.1 i j hx)
      fun ⟨Q, hQ⟩ h0 ↦ by
        rcases Q with _ | ⟨x, y, hns⟩
        · exact absurd rfl h0
        · obtain rfl := shortCurve_zmod5_y_eq_zero ((mem_torsionBy_two_iff hns).mp hQ)
          obtain ⟨i, hi⟩ := zmod5_two_checks.2.2.2.2.2.2 x
            ((shortCurve_equation_iff (-1 : ZMod 5) 0 x 0).mp hns.1)
          exact ⟨i, Subtype.ext (by simp only [hi])⟩

private lemma zmod2_two_witnesses :
    ((⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve (ZMod 2)).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy
        (⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point (2 : ℤ)) = 1) ∧
    ((⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy
        (⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point (2 : ℤ)) = 2) := by
  have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
  let W2b : WeierstrassCurve (ZMod 2) := ⟨1, 0, 0, 0, 1⟩
  refine ⟨⟨⟨IsUnit.mk0 _ zmod2_checks.1⟩, ?_⟩, ⟨⟨IsUnit.mk0 _ zmod2_checks.2.1⟩, ?_⟩⟩
  · refine natCard_torsionBy_eq_one_of_forall fun _ _ hns hmem ↦ ?_
    have hψ := (mem_torsionBy_two_iff hns).mp hmem
    rw [Affine.evalEval_polynomialY] at hψ
    simp only [h2, zero_mul, zero_add] at hψ
    exact one_ne_zero hψ
  · have hns₁ : W2b.toAffine.Nonsingular 0 1 := by
      rw [Affine.nonsingular_iff', Affine.equation_iff]
      exact ⟨zmod2_checks.2.2.1.1, Or.inl zmod2_checks.2.2.1.2⟩
    refine natCard_torsionBy_two_eq_two_of_unique hns₁
      (by rw [Affine.evalEval_polynomialY]; simp [h2]) fun x y hns hψ ↦ by
        rw [Affine.evalEval_polynomialY] at hψ
        have heq := (W2b.toAffine.equation_iff x y).mp hns.1
        dsimp only [W2b] at hψ heq
        exact zmod2_checks.2.2.2 x y hψ heq

private lemma zmod3_three_witnesses :
    ((shortCurve (1 : ZMod 3) 0).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (1 : ZMod 3) 0).toAffine.Point (3 : ℤ)) = 1) ∧
    ((⟨0, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 3)).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy
        (⟨0, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 3)).toAffine.Point (3 : ℤ)) = 3) := by
  let W3b : WeierstrassCurve (ZMod 3) := ⟨0, 1, 0, 0, 1⟩
  refine ⟨⟨⟨IsUnit.mk0 _ zmod3_checks.1⟩, ?_⟩, ⟨⟨IsUnit.mk0 _ zmod3_checks.2.1⟩, ?_⟩⟩
  · refine natCard_torsionBy_eq_one_of_forall fun x _ hns hmem ↦ ?_
    have hΨ := (mem_torsionBy_three_iff hns).mp hmem
    rw [eval_ΨSq_three_of_char_three] at hΨ
    simp [b₂, b₈] at hΨ
  · have hns₁ : W3b.toAffine.Nonsingular 2 1 := by
      rw [Affine.nonsingular_iff', Affine.equation_iff]
      exact ⟨zmod3_checks.2.2.1.1, Or.inr zmod3_checks.2.2.1.2.1⟩
    refine natCard_torsionBy_three_eq_three_of_unique hns₁
      (by rw [eval_ΨSq_three_of_char_three]; simpa [W3b, b₂, b₈] using zmod3_checks.2.2.1.2.2)
      fun x _ _ hΨ ↦ by
        rw [eval_ΨSq_three_of_char_three] at hΨ
        simp only [b₂, b₈, mul_zero, sub_zero, mul_one] at hΨ
        exact zmod3_checks.2.2.2 x hΨ

private lemma zmod5_three_witnesses :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ((shortCurve (-1 : ZMod 5) 0).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy
        (shortCurve (-1 : ZMod 5) 0).toAffine.Point (3 : ℤ)) = 1) ∧
    ((shortCurve (0 : ZMod 5) 1).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy
        (shortCurve (0 : ZMod 5) 1).toAffine.Point (3 : ℤ)) = 3) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨⟨⟨IsUnit.mk0 _ zmod5_Δ_checks.2.2⟩, ?_⟩, ⟨⟨IsUnit.mk0 _ zmod5_Δ_checks.2.1⟩, ?_⟩⟩
  · refine natCard_torsionBy_eq_one_of_forall fun x _ hns hmem ↦ ?_
    have hΨ := (mem_torsionBy_three_iff hns).mp hmem
    rw [eval_ΨSq_three_shortCurve] at hΨ
    exact zmod5_three_checks.1 x hΨ
  · have hns₁ := shortCurve_nonsingular_of zmod5_three_checks.2.1.1
      (Or.inr zmod5_three_checks.2.1.2)
    refine natCard_torsionBy_three_eq_three_of_unique hns₁
      (by rw [eval_ΨSq_three_shortCurve]; simp) fun x y hns hΨ ↦ ?_
    rw [eval_ΨSq_three_shortCurve] at hΨ
    exact zmod5_three_checks.2.2 x y ((shortCurve_equation_iff (0 : ZMod 5) 1 x y).mp hns.1) hΨ

private lemma zmod7_three_witness :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (shortCurve (0 : ZMod 7) 2).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (0 : ZMod 7) 2).toAffine.Point (3 : ℤ)) = 9 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let W7 : WeierstrassCurve (ZMod 7) := shortCurve 0 2
  refine ⟨⟨IsUnit.mk0 _ zmod7_checks.1⟩, ?_⟩
  have mk3 : ∀ i : Fin 8,
      ∃ hns : W7.toAffine.Nonsingular (p7_three_pts i).1 (p7_three_pts i).2,
        Affine.Point.some (p7_three_pts i).1 (p7_three_pts i).2 hns ∈
          AddSubgroup.torsionBy W7.toAffine.Point (3 : ℤ) := fun i ↦ by
    obtain ⟨heq, hy, hΨeval⟩ := zmod7_checks.2.2.1 i
    have hns := shortCurve_nonsingular_of heq (Or.inr hy)
    refine ⟨hns, (mem_torsionBy_three_iff hns).mpr ?_⟩
    rw [eval_ΨSq_three_shortCurve]; exact hΨeval
  refine natCard_eq_succ_of_fin (fun i : Fin 8 ↦
      (⟨_, (mk3 i).2⟩ : AddSubgroup.torsionBy W7.toAffine.Point (3 : ℤ)))
    (fun i h ↦ Affine.Point.some_ne_zero (mk3 i).1 (congrArg Subtype.val h))
    (fun i j hij ↦ by
      injection congrArg Subtype.val hij with hx hy
      exact zmod7_checks.2.2.2 i j (Prod.ext hx hy))
    fun ⟨Q, hQ⟩ h0 ↦ by
      rcases Q with _ | ⟨x, y, hns⟩
      · exact absurd rfl h0
      · obtain ⟨i, hi⟩ :=
          zmod7_checks.2.1 x y ((shortCurve_equation_iff (0 : ZMod 7) 2 x y).mp hns.1)
        obtain ⟨hx, hy⟩ := Prod.ext_iff.mp hi
        exact ⟨i, Subtype.ext (by simp only [hx, hy])⟩

/-- Explicit finite-field sharpness witnesses realizing every possible torsion cardinality:
$N_2 \in \{1, 2, 4\}$ over $\mathbb{F}_5$, $N_2 \in \{1, 2\}$ in characteristic $2$,
$N_3 \in \{1, 3\}$ in characteristic $3$, and $N_3 \in \{1, 3, 9\}$ over $\mathbb{F}_5$ and
$\mathbb{F}_7$. -/
theorem torsionBounds_witnesses :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ((shortCurve (1 : ZMod 5) 1).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (1 : ZMod 5) 1).toAffine.Point (2 : ℤ)) = 1) ∧
    ((shortCurve (0 : ZMod 5) 1).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (0 : ZMod 5) 1).toAffine.Point (2 : ℤ)) = 2) ∧
    ((shortCurve (-1 : ZMod 5) 0).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (-1 : ZMod 5) 0).toAffine.Point (2 : ℤ)) = 4) ∧
    ((⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve (ZMod 2)).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy
        (⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point (2 : ℤ)) = 1) ∧
    ((⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy
        (⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)).toAffine.Point (2 : ℤ)) = 2) ∧
    ((shortCurve (1 : ZMod 3) 0).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (1 : ZMod 3) 0).toAffine.Point (3 : ℤ)) = 1) ∧
    ((⟨0, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 3)).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy
        (⟨0, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 3)).toAffine.Point (3 : ℤ)) = 3) ∧
    ((shortCurve (-1 : ZMod 5) 0).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (-1 : ZMod 5) 0).toAffine.Point (3 : ℤ)) = 1) ∧
    ((shortCurve (0 : ZMod 5) 1).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (0 : ZMod 5) 1).toAffine.Point (3 : ℤ)) = 3) ∧
    ((shortCurve (0 : ZMod 7) 2).IsElliptic ∧
      Nat.card (AddSubgroup.torsionBy (shortCurve (0 : ZMod 7) 2).toAffine.Point (3 : ℤ)) = 9) :=
  ⟨zmod5_two_witnesses.1, zmod5_two_witnesses.2.1, zmod5_two_witnesses.2.2,
    zmod2_two_witnesses.1, zmod2_two_witnesses.2, zmod3_three_witnesses.1, zmod3_three_witnesses.2,
    zmod5_three_witnesses.1, zmod5_three_witnesses.2, zmod7_three_witness⟩

end Witnesses

end WeierstrassCurve

end
