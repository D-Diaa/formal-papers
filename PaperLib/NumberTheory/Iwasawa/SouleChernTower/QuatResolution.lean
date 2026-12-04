/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.FreeMatComplex

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit `4`-Periodic Mod-`2` Projective Resolution of `QuaternionGroup n`

Constructs the Cartan–Eilenberg `4`-periodic free `𝔽_2`-projective resolution `quatResolution n`
of `QuaternionGroup n` (`|QuaternionGroup n| = 4 n`, `n > 0`) on top of `FreeMatComplex`:

1. **Explicit `4`-Periodic Projective Resolution (`quatResolution`)**:
   ranks `(1, 2, 2, 1)` mod `4`, exact at every degree for every `n > 0`, with zero dual
   differentials over `ZMod 2` when `Even n` (since `maAug (qS n) = (n : ZMod 2)`).
2. **Exact Mod-`2` Cohomology (`quatCohomEquiv`, `finrank_groupCohomology_quaternionGroup`)**:
   for `Even n` (`n > 0`), `H^k(QuaternionGroup n; ZMod 2) ≃ₗ[ZMod 2] (Fin (qRank k) → ZMod 2)`
   and `dim_{ZMod 2} H^k(QuaternionGroup n; ZMod 2) = qRank k`.
3. **Natural Chain-Map Evaluation (`quatCohomEquiv_map_of_chainMat`)**:
   for `Even n₁` and `Even n₂` (`n₁, n₂ > 0`), computes `groupCohomology.map f (𝟙 _)` on
   `quatCohomEquiv` directly from `maAug (F k)`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press, 1956, Ch. XII, §7.
* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Sections 8–9.
-/

public noncomputable section

open CategoryTheory Limits Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.FreeMatComplex
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuatResolution

/-! ### 1. Quaternion Group-Algebra Elements and `4`-Periodic Complex -/

/-- Rank of degree `k` in the `4`-periodic quaternion resolution: `2` if `k ≡ 1, 2 (mod 4)`,
else `1` (`\label{def:sct-qr-rank}`). -/
@[expose] def qRank (k : ℕ) : ℕ :=
  if k % 4 = 1 ∨ k % 4 = 2 then 2 else 1

/-- Standard quaternion group-algebra elements `x, y, xy, S, N ∈ 𝔽_2[QuaternionGroup n]`
(`\label{def:sct-qr-elems}`). -/
@[expose] def qX (n : ℕ) : MonoidAlgebra (ZMod 2) (QuaternionGroup n) :=
  maSingle (QuaternionGroup.a 1)
/-- Group-algebra generator `y = xa_0 ∈ 𝔽_2[QuaternionGroup n]`. -/
@[expose] def qY (n : ℕ) : MonoidAlgebra (ZMod 2) (QuaternionGroup n) :=
  maSingle (QuaternionGroup.xa 0)
/-- Group-algebra product `xy = a_1 · xa_0 ∈ 𝔽_2[QuaternionGroup n]`. -/
@[expose] def qXY (n : ℕ) : MonoidAlgebra (ZMod 2) (QuaternionGroup n) :=
  maSingle (QuaternionGroup.a 1 * QuaternionGroup.xa 0)
/-- Half-norm sum `S = ∑_{i < n} a_i ∈ 𝔽_2[QuaternionGroup n]`. -/
@[expose] def qS (n : ℕ) : MonoidAlgebra (ZMod 2) (QuaternionGroup n) :=
  ∑ i ∈ Finset.range n, maSingle (QuaternionGroup.a (i : ZMod (2 * n)))
/-- Total group norm `N = ∑_g g ∈ 𝔽_2[QuaternionGroup n]`. -/
@[expose] def qNorm (n : ℕ) [NeZero n] : MonoidAlgebra (ZMod 2) (QuaternionGroup n) :=
  ∑ g : QuaternionGroup n, maSingle g

theorem qRank_zero : qRank 0 = 1 := rfl
theorem qRank_of_mod4_zero {k : ℕ} (h : k % 4 = 0) : qRank k = 1 := by simp [qRank, h]
theorem qRank_of_mod4_one {k : ℕ} (h : k % 4 = 1) : qRank k = 2 := by simp [qRank, h]
theorem qRank_of_mod4_two {k : ℕ} (h : k % 4 = 2) : qRank k = 2 := by simp [qRank, h]
theorem qRank_of_mod4_three {k : ℕ} (h : k % 4 = 3) : qRank k = 1 := by simp [qRank, h]
@[simp] theorem maAug_qX (n : ℕ) : maAug (qX n) = 1 := maAug_single _
@[simp] theorem maAug_qY (n : ℕ) : maAug (qY n) = 1 := maAug_single _
theorem mapDomain_qX {H : Type} [Group H] {n : ℕ} (f : QuaternionGroup n →* H) :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (qX n) = maSingle (f (QuaternionGroup.a 1)) :=
  mapDomain_maSingle f _
theorem mapDomain_qY {H : Type} [Group H] {n : ℕ} (f : QuaternionGroup n →* H) :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (qY n) =
      maSingle (f (QuaternionGroup.xa 0)) := mapDomain_maSingle f _
theorem mapDomain_qXY {H : Type} [Group H] {n : ℕ} (f : QuaternionGroup n →* H) :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (qXY n) =
      maSingle (f (QuaternionGroup.a 1) * f (QuaternionGroup.xa 0)) := by
  rw [qXY, mapDomain_maSingle, map_mul]
theorem mapDomain_qS {H : Type} [Group H] {n : ℕ} (f : QuaternionGroup n →* H) :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (qS n) =
      ∑ i ∈ Finset.range n, maSingle (f (QuaternionGroup.a (i : ZMod (2 * n)))) := by
  rw [qS, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mapDomain_maSingle f _
theorem mapDomain_qNorm {H : Type} [Group H] {n : ℕ} [NeZero n] (f : QuaternionGroup n →* H) :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (qNorm n) =
      ∑ g : QuaternionGroup n, maSingle (f g) := by
  rw [qNorm, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mapDomain_maSingle f _
theorem maSingle_a_mul_qX (n : ℕ) (i : ZMod (2 * n)) :
    maSingle (QuaternionGroup.a i) * qX n = maSingle (QuaternionGroup.a (i + 1)) := by
  rw [qX, maSingle_mul, QuaternionGroup.a_mul_a]
theorem maSingle_a_mul_qXY (n : ℕ) (i : ZMod (2 * n)) :
    maSingle (QuaternionGroup.a i) * qXY n = maSingle (QuaternionGroup.xa (0 - 1 - i)) := by
  rw [qXY, QuaternionGroup.a_mul_xa, maSingle_mul, QuaternionGroup.a_mul_xa]
theorem qS_two : qS 2 = 1 + qX 2 := by
  rw [qS, Finset.sum_range_succ, Finset.sum_range_one]
  have ha0 : QuaternionGroup.a (0 : ZMod (2 * 2)) = (1 : QuaternionGroup 2) := rfl
  simp [qX, ha0]
theorem qS_eq_sum (n : ℕ) :
    qS n = ∑ i ∈ Finset.range n, maSingle (QuaternionGroup.a (i : ZMod (2 * n))) := rfl
theorem qNorm_eq_sum (n : ℕ) [NeZero n] : qNorm n = ∑ g : QuaternionGroup n, maSingle g := rfl
theorem qY_mul_qXY_two : qY 2 * qXY 2 = qX 2 := by
  rw [qY, qXY, qX, maSingle_mul, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_xa]; rfl

theorem qX_mul_qS (n : ℕ) [NeZero n] :
    (qX n + 1) * qS n = maSingle (QuaternionGroup.a (n : ZMod (2 * n))) + 1 := by
  have hmul : qX n * qS n =
      ∑ i ∈ Finset.range n, maSingle (QuaternionGroup.a ((i + 1 : ℕ) : ZMod (2 * n))) := by
    rw [qS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [qX, maSingle_mul, QuaternionGroup.a_mul_a]; congr 2; push_cast; ring
  rw [add_mul, one_mul, hmul, qS]
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero]
    have h0 := ma_add_self (∑ x ∈ Finset.range m,
      maSingle (QuaternionGroup.a ((x + 1 : ℕ) : ZMod (2 * (m + 1)))))
    calc _ = ((∑ x ∈ Finset.range m,
              maSingle (QuaternionGroup.a ((x + 1 : ℕ) : ZMod (2 * (m + 1))))) +
            (∑ x ∈ Finset.range m,
              maSingle (QuaternionGroup.a ((x + 1 : ℕ) : ZMod (2 * (m + 1)))))) +
            (maSingle (QuaternionGroup.a (((m + 1 : ℕ) : ZMod (2 * (m + 1))))) +
              maSingle (QuaternionGroup.a (0 : ZMod (2 * (m + 1))))) := by abel
      _ = maSingle (QuaternionGroup.a (((m + 1 : ℕ) : ZMod (2 * (m + 1))))) + 1 := by
            rw [h0, zero_add, show QuaternionGroup.a (0 : ZMod (2 * (m + 1))) = 1 from rfl,
              maSingle_one]

theorem qS_mul_qX (n : ℕ) [NeZero n] :
    qS n * (qX n + 1) = maSingle (QuaternionGroup.a (n : ZMod (2 * n))) + 1 := by
  have hcomm : qS n * qX n = qX n * qS n := by
    rw [qS, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [qX, maSingle_mul, maSingle_mul, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a, add_comm]
  calc qS n * (qX n + 1) = qX n * qS n + qS n := by rw [mul_add, mul_one, hcomm]
    _ = (qX n + 1) * qS n := by rw [add_mul, one_mul]
    _ = maSingle (QuaternionGroup.a (n : ZMod (2 * n))) + 1 := qX_mul_qS n

theorem qY_sq (n : ℕ) : qY n * qY n = maSingle (QuaternionGroup.a (n : ZMod (2 * n))) := by
  rw [qY, maSingle_mul, QuaternionGroup.xa_mul_xa]; simp

theorem qXY_sq (n : ℕ) :
    qXY n * qXY n = maSingle (QuaternionGroup.a (n : ZMod (2 * n))) := by
  rw [qXY, maSingle_mul, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_xa]; simp

theorem qXY_mul_qX (n : ℕ) : qXY n * qX n = qY n := by
  rw [qXY, qX, qY, maSingle_mul, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]; simp

theorem qX_mul_qY (n : ℕ) : qX n * qY n = qXY n := by
  rw [qX, qY, qXY, maSingle_mul]

private lemma mul_qNorm {n : ℕ} [NeZero n] (g : QuaternionGroup n) :
    maSingle g * qNorm n = qNorm n := by
  rw [qNorm, Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ maSingle_mul g h

private lemma qNorm_mul {n : ℕ} [NeZero n] (g : QuaternionGroup n) :
    qNorm n * maSingle g = qNorm n := by
  rw [qNorm, Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ maSingle_mul h g

private lemma elem_mul_qNorm {n : ℕ} [NeZero n]
    (u : MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :
    u * qNorm n = maAug u • qNorm n := by
  conv_lhs => rw [ma_sum_coeff u]
  rw [Finset.sum_mul, maAug_eq_sum u, Finset.sum_smul]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [smul_mul_assoc, mul_qNorm]

/-- `4`-periodic differential matrices `quatMat n k` for `QuaternionGroup n`
(`\label{def:sct-qr-mat}`). -/
@[expose] def quatMat (n : ℕ) [NeZero n] (k : ℕ) :
    Fin (qRank (k + 1)) → Fin (qRank k) → MonoidAlgebra (ZMod 2) (QuaternionGroup n) :=
  match k % 4 with
  | 0 => fun i _ ↦ if i.1 = 0 then qX n + 1 else qY n + 1
  | 1 => fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then qS n else qY n + 1)
      else (if j.1 = 0 then qXY n + 1 else qX n + 1)
  | 2 => fun _ j ↦ if j.1 = 0 then qX n + 1 else qXY n + 1
  | _ => fun _ _ ↦ qNorm n

theorem quatMat_of_mod4_zero (n : ℕ) [NeZero n] {k : ℕ} (h : k % 4 = 0)
    (i : Fin (qRank (k + 1))) (j : Fin (qRank k)) :
    quatMat n k i j = if i.1 = 0 then qX n + 1 else qY n + 1 := by simp [quatMat, h]
theorem quatMat_of_mod4_one (n : ℕ) [NeZero n] {k : ℕ} (h : k % 4 = 1)
    (i : Fin (qRank (k + 1))) (j : Fin (qRank k)) :
    quatMat n k i j = if i.1 = 0 then (if j.1 = 0 then qS n else qY n + 1)
      else (if j.1 = 0 then qXY n + 1 else qX n + 1) := by simp [quatMat, h]
theorem quatMat_of_mod4_two (n : ℕ) [NeZero n] {k : ℕ} (h : k % 4 = 2)
    (i : Fin (qRank (k + 1))) (j : Fin (qRank k)) :
    quatMat n k i j = if j.1 = 0 then qX n + 1 else qXY n + 1 := by simp [quatMat, h]
theorem quatMat_of_mod4_three (n : ℕ) [NeZero n] {k : ℕ} (h : k % 4 = 3)
    (i : Fin (qRank (k + 1))) (j : Fin (qRank k)) : quatMat n k i j = qNorm n := by
  simp [quatMat, h]

private lemma sum_fin_eq1 {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : m = 1) (f : Fin m → α) :
    ∑ j : Fin m, f j = f ⟨0, by omega⟩ := by subst hm; exact Fin.sum_univ_one f
private lemma sum_fin_eq2 {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : m = 2) (f : Fin m → α) :
    ∑ j : Fin m, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by subst hm; exact Fin.sum_univ_two f

private lemma quatMat_comp_zero (n : ℕ) [NeZero n] (k : ℕ)
    (i : Fin (qRank (k + 2))) (l : Fin (qRank k)) :
    ∑ j : Fin (qRank (k + 1)), quatMat n (k + 1) i j * quatMat n k j l = 0 := by
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [sum_fin_eq2 (qRank_of_mod4_one (by omega : (k + 1) % 4 = 1)),
      quatMat_of_mod4_one n (by omega), quatMat_of_mod4_zero n h0,
      quatMat_of_mod4_one n (by omega), quatMat_of_mod4_zero n h0]
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte, one_ne_zero, qS_mul_qX]
      have hy : (qY n + 1) * (qY n + 1) = maSingle (QuaternionGroup.a (n : ZMod (2 * n))) + 1 := by
        simp only [add_mul, mul_add, one_mul, mul_one, qY_sq]
        calc _ = maSingle (QuaternionGroup.a (n : ZMod (2 * n))) + (qY n + qY n) + 1 := by abel
          _ = _ := by rw [ma_add_self, add_zero]
      rw [hy, ma_add_self]
    · simp only [hi, ↓reduceIte, one_ne_zero, add_mul, mul_add, one_mul, mul_one, qXY_mul_qX,
        qX_mul_qY]
      calc _ = (qY n + qY n) + (qXY n + qXY n) + (qX n + qX n) + (1 + 1) := by abel
        _ = 0 := by simp [ma_add_self]
  · rw [sum_fin_eq2 (qRank_of_mod4_two (by omega : (k + 1) % 4 = 2)),
      quatMat_of_mod4_two n (by omega), quatMat_of_mod4_one n h1,
      quatMat_of_mod4_two n (by omega), quatMat_of_mod4_one n h1]
    by_cases hl : l.1 = 0
    · simp only [hl, ↓reduceIte, one_ne_zero, qX_mul_qS]
      have hxy : (qXY n + 1) * (qXY n + 1) =
          maSingle (QuaternionGroup.a (n : ZMod (2 * n))) + 1 := by
        simp only [add_mul, mul_add, one_mul, mul_one, qXY_sq]
        calc _ = maSingle (QuaternionGroup.a (n : ZMod (2 * n))) + (qXY n + qXY n) + 1 := by abel
          _ = _ := by rw [ma_add_self, add_zero]
      rw [hxy, ma_add_self]
    · simp only [hl, ↓reduceIte, one_ne_zero, add_mul, mul_add, one_mul, mul_one, qX_mul_qY,
        qXY_mul_qX]
      calc _ = (qXY n + qXY n) + (qX n + qX n) + (qY n + qY n) + (1 + 1) := by abel
        _ = 0 := by simp [ma_add_self]
  · rw [sum_fin_eq1 (qRank_of_mod4_three (by omega : (k + 1) % 4 = 3)),
      quatMat_of_mod4_three n (by omega), quatMat_of_mod4_two n h2]
    by_cases hl : l.1 = 0
    · rw [ite_eq_left hl, mul_add, mul_one, qX, qNorm_mul, ma_add_self]
    · rw [ite_eq_right hl, mul_add, mul_one, qXY, qNorm_mul, ma_add_self]
  · rw [sum_fin_eq1 (qRank_of_mod4_zero (by omega : (k + 1) % 4 = 0)),
      quatMat_of_mod4_zero n (by omega), quatMat_of_mod4_three n h3]
    by_cases hi : i.1 = 0
    · rw [ite_eq_left hi, add_mul, one_mul, qX, mul_qNorm, ma_add_self]
    · rw [ite_eq_right hi, add_mul, one_mul, qY, mul_qNorm, ma_add_self]

private abbrev quatComplex (n : ℕ) [NeZero n] :
    ChainComplex (Rep.{0} (ZMod 2) (QuaternionGroup n)) ℕ :=
  ChainComplex.of (fun k ↦ Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank k)))
    (fun k ↦ freeMatHom (quatMat n k))
    (fun k ↦ by
      rw [freeMatHom_comp]
      have hfun : (fun i l ↦ ∑ j : Fin (qRank (k + 1)), quatMat n (k + 1) i j * quatMat n k j l) =
          fun _ _ ↦ (0 : MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
        funext fun i ↦ funext fun l ↦ quatMat_comp_zero n k i l
      rw [hfun, freeMatHom_zero])

private def quatAug (n : ℕ) :
    Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank 0)) ⟶
      Rep.trivial (ZMod 2) (QuaternionGroup n) (ZMod 2) :=
  freeAug (QuaternionGroup n)

private lemma quatAug_apply (n : ℕ)
    (v : Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank 0))) :
    quatAug n v = maAug (v ⟨0, by simp [qRank]⟩) :=
  freeAug_apply v

private lemma quatMat_aug_zero (n : ℕ) [NeZero n] (hn : Even n) (k : ℕ)
    (i : Fin (qRank (k + 1))) (j : Fin (qRank k)) :
    maAug (quatMat n k i j) = 0 := by
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · simp only [quatMat, h0]
    split_ifs <;> simp [qX, qY, maAug_single, zmod2_one_add_one]
  · simp only [quatMat, h1]
    split_ifs
    · rw [qS, map_sum]
      have hsum : ∑ x ∈ Finset.range n, maAug (maSingle (QuaternionGroup.a (x : ZMod (2 * n)))) =
          (n : ZMod 2) := by simp [maAug_single]
      rw [hsum]; obtain ⟨m, rfl⟩ := hn
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast; calc (m : ZMod 2) + m = (2 : ZMod 2) * m := by ring
        _ = 0 := by rw [h2, zero_mul]
    · simp [qY, maAug_single, zmod2_one_add_one]
    · simp [qXY, maAug_single, zmod2_one_add_one]
    · simp [qX, maAug_single, zmod2_one_add_one]
  · simp only [quatMat, h2]
    split_ifs <;> simp [qX, qXY, maAug_single, zmod2_one_add_one]
  · simp only [quatMat, h3, qNorm, map_sum]
    have hsum : ∑ g : QuaternionGroup n, maAug (maSingle g) =
        (Fintype.card (QuaternionGroup n) : ZMod 2) := by simp [maAug_single]
    rw [hsum, QuaternionGroup.card]
    have h4 : (4 : ZMod 2) = 0 := by decide
    push_cast; rw [h4, zero_mul]

/-! ### 2. Exactness of `quatComplex n` -/

private abbrev CR (n : ℕ) := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod (2 * n)))
private def crSingle {n : ℕ} (i : ZMod (2 * n)) : CR n := maSingle (Multiplicative.ofAdd i)
private def crX (n : ℕ) : CR n := crSingle (1 : ZMod (2 * n))
private def crXInv (n : ℕ) : CR n := crSingle (-1 : ZMod (2 * n))
private def crS (n : ℕ) : CR n := ∑ i ∈ Finset.range n, crSingle (i : ZMod (2 * n))
private def crSInv (n : ℕ) : CR n := ∑ i ∈ Finset.range n, crSingle (-(i : ZMod (2 * n)))
private def crNorm (n : ℕ) [NeZero n] : CR n := ∑ i : ZMod (2 * n), crSingle i

private lemma crSingle_mul {n : ℕ} (i j : ZMod (2 * n)) :
    crSingle i * crSingle j = crSingle (i + j) := by
  rw [crSingle, crSingle, maSingle_mul, ← ofAdd_add]; rfl

private lemma crS_mul_X_add_one (n : ℕ) [NeZero n] :
    crS n * (crX n + 1) = crSingle (n : ZMod (2 * n)) + 1 := by
  rw [mul_add, mul_one, crS, Finset.sum_mul]
  have h1 : ∑ i ∈ Finset.range n, crSingle (i : ZMod (2 * n)) * crX n =
      ∑ i ∈ Finset.range n, crSingle ((i + 1 : ℕ) : ZMod (2 * n)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [crX, crSingle_mul]; congr 1; push_cast; rfl
  rw [h1]
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero]
    have h0 := ma_add_self (∑ x ∈ Finset.range m, crSingle ((x + 1 : ℕ) : ZMod (2 * (m + 1))))
    calc _ = ((∑ x ∈ Finset.range m, crSingle ((x + 1 : ℕ) : ZMod (2 * (m + 1)))) +
            (∑ x ∈ Finset.range m, crSingle ((x + 1 : ℕ) : ZMod (2 * (m + 1))))) +
          (crSingle (((m + 1 : ℕ) : ZMod (2 * (m + 1)))) + crSingle (0 : ZMod (2 * (m + 1)))) := by
            abel
      _ = crSingle (((m + 1 : ℕ) : ZMod (2 * (m + 1)))) + 1 := by
            rw [h0, zero_add]
            simp only [crSingle, ofAdd_zero, maSingle_one]

private lemma crSInv_add_crX_mul_crS (n : ℕ) [NeZero n] :
    crSInv n + crX n * crS n = crNorm n := by
  have _ : NeZero (2 * n) := ⟨(Nat.mul_pos (by omega) (NeZero.pos n)).ne'⟩
  have h1 : crX n * crS n = ∑ i ∈ Finset.range n, crSingle ((i + 1 : ℕ) : ZMod (2 * n)) := by
    rw [crS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [crX, crSingle_mul]; congr 1; push_cast; ring
  rw [h1, crSInv, crNorm]
  apply MonoidAlgebra.ext; ext z
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hEval : ∀ {ι : Type} (s : Finset ι) (f : ι → ZMod (2 * n)),
      (∑ i ∈ s, crSingle (f i)).coeff z =
        ∑ i ∈ s, if f i = Multiplicative.toAdd z then (1 : ZMod 2) else 0 := fun s f ↦ by
    rw [MonoidAlgebra.coeff_sum]
    change (Finsupp.applyAddHom z) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : Multiplicative.ofAdd (f i) = z ↔ f i = Multiplicative.toAdd z :=
      ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by rw [h]; rfl⟩
    change (crSingle (f i)).coeff z = _
    rw [crSingle, maSingle_coeff, Finsupp.single_apply, if_congr hiff rfl rfl]
  rw [hEval, hEval, hEval]
  let j : ZMod (2 * n) := Multiplicative.toAdd z
  change (∑ i ∈ Finset.range n, if -(i : ZMod (2 * n)) = j then (1 : ZMod 2) else 0) +
      (∑ i ∈ Finset.range n, if ((i + 1 : ℕ) : ZMod (2 * n)) = j then (1 : ZMod 2) else 0) =
      ∑ k : ZMod (2 * n), if k = j then (1 : ZMod 2) else 0
  have hRhs : ∑ k : ZMod (2 * n), (if k = j then (1 : ZMod 2) else 0) = 1 := by simp
  rw [hRhs]
  have hjlt : j.val < 2 * n := j.val_lt
  by_cases hj0 : j.val = 0
  · have hjz : j = 0 := (ZMod.val_eq_zero j).1 hj0
    have hL1 : ∑ i ∈ Finset.range n, (if -(i : ZMod (2 * n)) = 0 then (1 : ZMod 2) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hi0; rw [Finset.mem_range] at hi; rw [ite_eq_right]
        intro hneg
        have hv := congrArg ZMod.val (neg_eq_zero.1 hneg)
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; exact hi0 hv
      · intro hm; exact absurd (Finset.mem_range.2 (NeZero.pos n)) hm
    have hL2 : ∑ i ∈ Finset.range n,
        (if ((i + 1 : ℕ) : ZMod (2 * n)) = 0 then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [ite_eq_right]
        intro hz; have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    rw [hjz, hL1, hL2, add_zero]
  · by_cases hjle : j.val ≤ n
    · have hL1 : ∑ i ∈ Finset.range n, (if -(i : ZMod (2 * n)) = j then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_range] at hi; rw [ite_eq_right]
          intro hneg
          have hsum : (i : ZMod (2 * n)) + j = 0 := by rw [← hneg]; ring
          have hv := congrArg ZMod.val hsum
          rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero,
            Nat.mod_eq_of_lt (by omega)] at hv
          omega
      have hL2 : ∑ i ∈ Finset.range n,
          (if ((i + 1 : ℕ) : ZMod (2 * n)) = j then (1 : ZMod 2) else 0) = 1 := by
        rw [Finset.sum_eq_single (j.val - 1)]
        · rw [ite_eq_left]; rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
        · intro i hi hine; rw [Finset.mem_range] at hi; rw [ite_eq_right]
          intro heq; have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by omega)] at hv; omega
        · intro hm; exact absurd (Finset.mem_range.2 (by omega)) hm
      rw [hL1, hL2, zero_add]
    · have hL1 :
          ∑ i ∈ Finset.range n, (if -(i : ZMod (2 * n)) = j then (1 : ZMod 2) else 0) = 1 := by
        rw [Finset.sum_eq_single (2 * n - j.val)]
        · rw [ite_eq_left]
          have hadd : ((2 * n - j.val : ℕ) : ZMod (2 * n)) + j = 0 := by
            calc ((2 * n - j.val : ℕ) : ZMod (2 * n)) + j
                = ((2 * n - j.val : ℕ) : ZMod (2 * n)) + (j.val : ZMod (2 * n)) := by
                    rw [ZMod.natCast_zmod_val]
              _ = (((2 * n - j.val) + j.val : ℕ) : ZMod (2 * n)) := by rw [Nat.cast_add]
              _ = ((2 * n : ℕ) : ZMod (2 * n)) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 0 := ZMod.natCast_self (2 * n)
          exact (eq_neg_of_add_eq_zero_right hadd).symm
        · intro i hi hine; rw [Finset.mem_range] at hi; rw [ite_eq_right]
          intro hneg
          have hsum : (i : ZMod (2 * n)) + j = 0 := by rw [← hneg]; ring
          have hv := congrArg ZMod.val hsum
          rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hv
          have hlt : i + j.val < 2 * (2 * n) := by omega
          have hpos : 0 < i + j.val := by omega
          have ht1 : t = 1 := by nlinarith
          subst ht1; omega
        · intro hm; exact absurd (Finset.mem_range.2 (by omega)) hm
      have hL2 : ∑ i ∈ Finset.range n,
          (if ((i + 1 : ℕ) : ZMod (2 * n)) = j then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_range] at hi; rw [ite_eq_right]
          intro heq; have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by omega)] at hv; omega
      rw [hL1, hL2, add_zero]

private lemma cr_ker_mul_X_add_one {n : ℕ} [NeZero n] (a : CR n)
    (h : a * (crX n + 1) = 0) : ∃ α : ZMod 2, a = α • crNorm n := by
  have _ : NeZero (2 * n) := ⟨(Nat.mul_pos (by omega) (NeZero.pos n)).ne'⟩
  have hstep : ∀ i : ZMod (2 * n),
      a.coeff (Multiplicative.ofAdd i) = a.coeff (Multiplicative.ofAdd (i + 1)) := fun i ↦ by
    have h0 := congrArg (fun u : CR n ↦ u.coeff (Multiplicative.ofAdd (i + 1))) h
    rw [mul_add, mul_one, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, crX, crSingle, ma_coeff_mul_single] at h0
    have hsub : Multiplicative.ofAdd (i + 1) * (Multiplicative.ofAdd (1 : ZMod (2 * n)))⁻¹ =
        Multiplicative.ofAdd i := by rw [← ofAdd_neg, ← ofAdd_add]; simp
    rw [hsub] at h0
    have heq := eq_neg_of_add_eq_zero_left h0
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hneg : -(a.coeff (Multiplicative.ofAdd (i + 1))) =
        a.coeff (Multiplicative.ofAdd (i + 1)) := by
      have hx : a.coeff (Multiplicative.ofAdd (i + 1)) +
          a.coeff (Multiplicative.ofAdd (i + 1)) = 0 := by
        calc _ = (2 : ZMod 2) * a.coeff (Multiplicative.ofAdd (i + 1)) := by ring
          _ = 0 := by rw [h2, zero_mul]
      exact (eq_neg_of_add_eq_zero_left hx).symm
    exact heq.trans hneg
  have hconst : ∀ m : ℕ,
      a.coeff (Multiplicative.ofAdd (m : ZMod (2 * n))) = a.coeff (Multiplicative.ofAdd 0) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, ← hstep, ih]
  refine ⟨a.coeff (Multiplicative.ofAdd 0), ?_⟩
  apply MonoidAlgebra.ext; ext z
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, crNorm, MonoidAlgebra.coeff_sum]
  have hN1 : (Finsupp.applyAddHom z) (∑ k : ZMod (2 * n), (crSingle k).coeff) = 1 := by
    rw [map_sum, Finset.sum_eq_single (Multiplicative.toAdd z)]
    · simp [crSingle, maSingle_coeff]
    · intro k _ hk
      have hne : Multiplicative.ofAdd k ≠ z := fun h ↦ hk (by rw [← h]; rfl)
      simp [crSingle, maSingle_coeff, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  change a.coeff z = a.coeff (Multiplicative.ofAdd 0) * (Finsupp.applyAddHom z) _
  rw [hN1, mul_one]
  have hz : z = Multiplicative.ofAdd ((Multiplicative.toAdd z).val : ZMod (2 * n)) := by
    rw [ZMod.natCast_zmod_val]; rfl
  conv_lhs => rw [hz]
  exact hconst (Multiplicative.toAdd z).val

private lemma cr_ker_aug {n : ℕ} [NeZero n] (a : CR n) (h : maAug a = 0) :
    ∃ c : CR n, a = c * (crXInv n + 1) := by
  have _ : NeZero (2 * n) := ⟨(Nat.mul_pos (by omega) (NeZero.pos n)).ne'⟩
  have hsingle : ∀ m : ℕ, ∃ c : CR n, crSingle (m : ZMod (2 * n)) + 1 = c * (crXInv n + 1) := by
    intro m; induction m with
    | zero =>
      exact ⟨0, by
        rw [Nat.cast_zero, zero_mul, crSingle, ofAdd_zero, maSingle_one]
        exact ma_add_self (1 : CR n)⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + crSingle ((m + 1 : ℕ) : ZMod (2 * n)), ?_⟩
      rw [add_mul, ← hc, mul_add, mul_one, crXInv, crSingle_mul]
      have hsub : ((m + 1 : ℕ) : ZMod (2 * n)) + (-1 : ZMod (2 * n)) = (m : ZMod (2 * n)) := by
        push_cast; ring
      rw [hsub]
      calc _ = (crSingle (m : ZMod (2 * n)) + crSingle (m : ZMod (2 * n))) +
            (crSingle ((m + 1 : ℕ) : ZMod (2 * n)) + 1) := by rw [ma_add_self, zero_add]
        _ = _ := by abel
  choose cOf hcOf using hsingle
  refine ⟨∑ z : Multiplicative (ZMod (2 * n)), a.coeff z • cOf (Multiplicative.toAdd z).val, ?_⟩
  rw [Finset.sum_mul]
  have hstep : ∑ z : Multiplicative (ZMod (2 * n)),
        (a.coeff z • cOf (Multiplicative.toAdd z).val) * (crXInv n + 1) =
      ∑ z : Multiplicative (ZMod (2 * n)), a.coeff z • (maSingle z + 1) :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [smul_mul_assoc, ← hcOf (Multiplicative.toAdd z).val, ZMod.natCast_zmod_val]; rfl
  rw [hstep]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [← ma_sum_coeff a, ← maAug_eq_sum a, h, zero_smul, add_zero]

private def qrEmbed {n : ℕ} : CR n →ₐ[ZMod 2] MonoidAlgebra (ZMod 2) (QuaternionGroup n) :=
  MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2)
    { toFun := fun z ↦ QuaternionGroup.a (Multiplicative.toAdd z)
      map_one' := rfl
      map_mul' := fun _ _ ↦ (QuaternionGroup.a_mul_a _ _).symm }

private lemma qrEmbed_single {n : ℕ} (i : ZMod (2 * n)) :
    qrEmbed (crSingle i) = maSingle (QuaternionGroup.a i) := by
  exact mapDomain_maSingle _ _

private lemma qrEmbed_crS (n : ℕ) : qrEmbed (crS n) = qS n := by
  simp [crS, qS, map_sum, qrEmbed_single]

private lemma qrEmbed_crX (n : ℕ) : qrEmbed (crX n) = qX n := qrEmbed_single 1

private def qrPart0 {n : ℕ} [NeZero n]
    (u : MonoidAlgebra (ZMod 2) (QuaternionGroup n)) : CR n :=
  ∑ i : ZMod (2 * n), u.coeff (QuaternionGroup.a i) • crSingle i

private def qrPart1 {n : ℕ} [NeZero n]
    (u : MonoidAlgebra (ZMod 2) (QuaternionGroup n)) : CR n :=
  ∑ i : ZMod (2 * n), u.coeff (QuaternionGroup.xa (-i)) • crSingle i

private lemma qr_decomp {n : ℕ} [NeZero n]
    (u : MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :
    u = qrEmbed (qrPart0 u) + qrEmbed (qrPart1 u) * qY n := by
  have _ : NeZero (2 * n) := ⟨(Nat.mul_pos (by omega) (NeZero.pos n)).ne'⟩
  simp only [qrPart0, qrPart1, map_sum, map_smul, qrEmbed_single, Finset.sum_mul]
  apply MonoidAlgebra.ext; ext g
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum]
  change u.coeff g = (Finsupp.applyAddHom g) _ + (Finsupp.applyAddHom g) _
  rw [map_sum, map_sum]
  cases g with
  | a j =>
    rw [Finset.sum_eq_single j]
    · have hS1 : ∑ i : ZMod (2 * n), (Finsupp.applyAddHom (QuaternionGroup.a j))
          ((u.coeff (QuaternionGroup.xa (-i)) • maSingle (QuaternionGroup.a i) * qY n).coeff) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [smul_mul_assoc, qY, maSingle_mul, QuaternionGroup.a_mul_xa]
          simp [maSingle_coeff]
      rw [hS1, add_zero]; simp [maSingle_coeff]
    · intro i _ hi; simp [maSingle_coeff, hi]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  | xa j =>
    have hS0 : ∑ i : ZMod (2 * n), (Finsupp.applyAddHom (QuaternionGroup.xa j))
        ((u.coeff (QuaternionGroup.a i) • maSingle (QuaternionGroup.a i)).coeff) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [maSingle_coeff]
    rw [hS0, zero_add, Finset.sum_eq_single (-j)]
    · rw [smul_mul_assoc, qY, maSingle_mul, QuaternionGroup.a_mul_xa]
      simp [maSingle_coeff]
    · intro i _ hi
      rw [smul_mul_assoc, qY, maSingle_mul, QuaternionGroup.a_mul_xa]
      have hne : -i ≠ j := fun heq ↦ hi (by rw [← heq, neg_neg])
      simp [maSingle_coeff, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma qr_eq_zero_iff {n : ℕ} [NeZero n] (a b : CR n) :
    qrEmbed a + qrEmbed b * qY n = 0 ↔ a = 0 ∧ b = 0 := by
  have _ : NeZero (2 * n) := ⟨(Nat.mul_pos (by omega) (NeZero.pos n)).ne'⟩
  constructor
  · intro h
    have hexp : ∀ c : CR n, qrEmbed c =
        ∑ i : ZMod (2 * n), c.coeff (Multiplicative.ofAdd i) • maSingle (QuaternionGroup.a i) := by
      intro c
      conv_lhs => rw [ma_sum_coeff c, map_sum]
      exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun z ↦ by
        simp [map_smul, ← qrEmbed_single, crSingle]
    have h0 : ∀ j : ZMod (2 * n),
        (qrEmbed a + qrEmbed b * qY n).coeff (QuaternionGroup.a j) =
          a.coeff (Multiplicative.ofAdd j) := fun j ↦ by
      rw [hexp a, hexp b, Finset.sum_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom (QuaternionGroup.a j)) _ +
        (Finsupp.applyAddHom (QuaternionGroup.a j)) _ = _
      rw [map_sum, map_sum]
      have hS1 : ∑ i : ZMod (2 * n), (Finsupp.applyAddHom (QuaternionGroup.a j))
          ((b.coeff (Multiplicative.ofAdd i) • maSingle (QuaternionGroup.a i) * qY n).coeff) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [smul_mul_assoc, qY, maSingle_mul, QuaternionGroup.a_mul_xa]
          simp [maSingle_coeff]
      rw [hS1, add_zero, Finset.sum_eq_single j]
      · simp [maSingle_coeff]
      · intro i _ hi; simp [maSingle_coeff, hi]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have h1 : ∀ j : ZMod (2 * n),
        (qrEmbed a + qrEmbed b * qY n).coeff (QuaternionGroup.xa (-j)) =
          b.coeff (Multiplicative.ofAdd j) := fun j ↦ by
      rw [hexp a, hexp b, Finset.sum_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom (QuaternionGroup.xa (-j))) _ +
        (Finsupp.applyAddHom (QuaternionGroup.xa (-j))) _ = _
      rw [map_sum, map_sum]
      have hS0 : ∑ i : ZMod (2 * n), (Finsupp.applyAddHom (QuaternionGroup.xa (-j)))
          ((a.coeff (Multiplicative.ofAdd i) • maSingle (QuaternionGroup.a i)).coeff) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [maSingle_coeff]
      rw [hS0, zero_add, Finset.sum_eq_single j]
      · rw [smul_mul_assoc, qY, maSingle_mul, QuaternionGroup.a_mul_xa]
        simp [maSingle_coeff]
      · intro i _ hi
        rw [smul_mul_assoc, qY, maSingle_mul, QuaternionGroup.a_mul_xa]
        have hne : -i ≠ -j := fun heq ↦ hi (neg_inj.1 heq)
        simp [maSingle_coeff, hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    constructor <;> (apply MonoidAlgebra.ext; ext z)
    · change a.coeff (Multiplicative.ofAdd (Multiplicative.toAdd z)) = _
      rw [← h0 (Multiplicative.toAdd z), h]; simp
    · change b.coeff (Multiplicative.ofAdd (Multiplicative.toAdd z)) = _
      rw [← h1 (Multiplicative.toAdd z), h]; simp
  · rintro ⟨rfl, rfl⟩; simp

private lemma qY_mul_qrEmbed_single {n : ℕ} (i : ZMod (2 * n)) :
    qY n * qrEmbed (crSingle i) = qrEmbed (crSingle (-i)) * qY n := by
  rw [qrEmbed_single, qrEmbed_single, qY, maSingle_mul, maSingle_mul,
    QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa]; simp

private lemma qr_ker_d1 {n : ℕ} [NeZero n]
    (u : MonoidAlgebra (ZMod 2) (QuaternionGroup n)) (h : maAug u = 0) :
    ∃ a b : MonoidAlgebra (ZMod 2) (QuaternionGroup n),
      u = a * (qX n + 1) + b * (qY n + 1) := by
  have _ : NeZero (2 * n) := ⟨(Nat.mul_pos (by omega) (NeZero.pos n)).ne'⟩
  have ha_pow : ∀ m : ℕ, ∃ a : MonoidAlgebra (ZMod 2) (QuaternionGroup n),
      maSingle (QuaternionGroup.a (m : ZMod (2 * n))) + 1 = a * (qX n + 1) := by
    intro m; induction m with
    | zero =>
      exact ⟨0, by
        rw [Nat.cast_zero, zero_mul,
          show QuaternionGroup.a (0 : ZMod (2 * n)) = 1 from rfl, maSingle_one]
        exact ma_add_self (1 : MonoidAlgebra (ZMod 2) (QuaternionGroup n))⟩
    | succ m ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a + maSingle (QuaternionGroup.a (m : ZMod (2 * n))), ?_⟩
      rw [add_mul, ← ha, mul_add, mul_one, qX, maSingle_mul, QuaternionGroup.a_mul_a]
      have hEq : (m : ZMod (2 * n)) + 1 = ((m + 1 : ℕ) : ZMod (2 * n)) := by push_cast; rfl
      rw [hEq]
      calc _ = (maSingle (QuaternionGroup.a (m : ZMod (2 * n))) +
            maSingle (QuaternionGroup.a (m : ZMod (2 * n)))) +
            (maSingle (QuaternionGroup.a ((m + 1 : ℕ) : ZMod (2 * n))) + 1) := by
              rw [ma_add_self, zero_add]
        _ = _ := by abel
  have hsingle : ∀ g : QuaternionGroup n,
      ∃ a b : MonoidAlgebra (ZMod 2) (QuaternionGroup n),
        maSingle g + 1 = a * (qX n + 1) + b * (qY n + 1) := fun g ↦ by
    cases g with
    | a i =>
      obtain ⟨a, ha⟩ := ha_pow i.val; rw [ZMod.natCast_zmod_val] at ha
      exact ⟨a, 0, by rw [zero_mul, add_zero]; exact ha⟩
    | xa i =>
      obtain ⟨a, ha⟩ := ha_pow (-i).val; rw [ZMod.natCast_zmod_val] at ha
      refine ⟨a, maSingle (QuaternionGroup.a (-i)), ?_⟩
      rw [← ha, mul_add, mul_one, qY, maSingle_mul, QuaternionGroup.a_mul_xa]
      simp only [zero_sub, neg_neg]
      calc _ = (maSingle (QuaternionGroup.a (-i)) + maSingle (QuaternionGroup.a (-i))) +
            (maSingle (QuaternionGroup.xa i) + 1) := by rw [ma_add_self, zero_add]
        _ = _ := by abel
  choose aOf bOf habOf using hsingle
  refine ⟨∑ g : QuaternionGroup n, u.coeff g • aOf g,
    ∑ g : QuaternionGroup n, u.coeff g • bOf g, ?_⟩
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  have hstep : ∑ g : QuaternionGroup n,
        ((u.coeff g • aOf g) * (qX n + 1) + (u.coeff g • bOf g) * (qY n + 1)) =
      ∑ g : QuaternionGroup n, u.coeff g • (maSingle g + 1) :=
    Finset.sum_congr rfl fun g _ ↦ by
      rw [smul_mul_assoc, smul_mul_assoc, ← smul_add, ← habOf g]
  rw [hstep]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [← ma_sum_coeff u, ← maAug_eq_sum u, h, zero_smul, add_zero]

private lemma qr_ker_d3 {n : ℕ} [NeZero n]
    (u : MonoidAlgebra (ZMod 2) (QuaternionGroup n))
    (h1 : u * (qX n + 1) = 0) (h2 : u * (qXY n + 1) = 0) :
    ∃ α : ZMod 2, u = α • qNorm n := by
  have hx : u * qX n = u := by
    rw [mul_add, mul_one] at h1; exact (eq_neg_of_add_eq_zero_left h1).trans (ma_neg_eq u)
  have hxy : u * qXY n = u := by
    rw [mul_add, mul_one] at h2; exact (eq_neg_of_add_eq_zero_left h2).trans (ma_neg_eq u)
  have hy : u * qY n = u := by rw [← qXY_mul_qX, ← mul_assoc, hxy, hx]
  have hmul : ∀ g h : QuaternionGroup n, u * maSingle g = u → u * maSingle h = u →
      u * maSingle (g * h) = u := fun g h hg hh ↦ by rw [← maSingle_mul, ← mul_assoc, hg, hh]
  have ha : ∀ m : ℕ, u * maSingle (QuaternionGroup.a (m : ZMod (2 * n))) = u := by
    intro m; induction m with
    | zero => simp [maSingle_one]
    | succ m ih =>
      have heq : QuaternionGroup.a ((m + 1 : ℕ) : ZMod (2 * n)) =
          QuaternionGroup.a (m : ZMod (2 * n)) * QuaternionGroup.a 1 := by
        rw [QuaternionGroup.a_mul_a]; congr 1; push_cast; rfl
      rw [heq]; exact hmul _ _ ih hx
  have hall : ∀ g : QuaternionGroup n, u * maSingle g = u := fun g ↦ by
    cases g with
    | a i => simpa [ZMod.natCast_zmod_val] using ha i.val
    | xa i =>
      have heq : QuaternionGroup.xa i = QuaternionGroup.xa 0 * QuaternionGroup.a i := by
        rw [QuaternionGroup.xa_mul_a, zero_add]
      rw [heq]; exact hmul _ _ hy (by simpa [ZMod.natCast_zmod_val] using ha i.val)
  refine ⟨u.coeff 1, ?_⟩
  apply MonoidAlgebra.ext; ext g
  have hval : u.coeff g = u.coeff 1 := by
    have hs := congrArg (fun w : MonoidAlgebra (ZMod 2) (QuaternionGroup n) ↦ w.coeff g) (hall g)
    rw [ma_coeff_mul_single, mul_inv_cancel] at hs; exact hs.symm
  rw [hval, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, qNorm,
    MonoidAlgebra.coeff_sum]
  change u.coeff 1 = u.coeff 1 *
    (Finsupp.applyAddHom g) (∑ h : QuaternionGroup n, (maSingle h).coeff)
  rw [map_sum, Finset.sum_eq_single g]
  · simp [maSingle_coeff]
  · intro h _ hne; simp [maSingle_coeff, hne]
  · intro hm; exact absurd (Finset.mem_univ g) hm

private lemma qr_ker_d2 {n : ℕ} [NeZero n]
    (u v : MonoidAlgebra (ZMod 2) (QuaternionGroup n))
    (h1 : u * qS n + v * (qXY n + 1) = 0)
    (h2 : u * (qY n + 1) + v * (qX n + 1) = 0) :
    ∃ c : MonoidAlgebra (ZMod 2) (QuaternionGroup n),
      u = c * (qX n + 1) ∧ v = c * (qXY n + 1) := by
  have _ : NeZero (2 * n) := ⟨(Nat.mul_pos (by omega) (NeZero.pos n)).ne'⟩
  let u0 := qrPart0 u; let u1 := qrPart1 u
  let v0 := qrPart0 v; let v1 := qrPart1 v
  have hu : u = qrEmbed u0 + qrEmbed u1 * qY n := qr_decomp u
  have hv : v = qrEmbed v0 + qrEmbed v1 * qY n := qr_decomp v
  have hY_X : qY n * qX n = qrEmbed (crXInv n) * qY n := by
    rw [← qrEmbed_crX]; exact qY_mul_qrEmbed_single 1
  have hY_S : qY n * qS n = qrEmbed (crSInv n) * qY n := by
    rw [qS, crSInv, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← qrEmbed_single]; exact qY_mul_qrEmbed_single (i : ZMod (2 * n))
  have hY_XY : qY n * qXY n = qrEmbed (crSingle ((n : ZMod (2 * n)) + (-1 : ZMod (2 * n)))) := by
    rw [qY, qXY, maSingle_mul, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_xa, qrEmbed_single]
    simp
  have h2_exp :
      qrEmbed (u0 + u1 * crSingle (n : ZMod (2 * n)) + v0 * (crX n + 1)) +
        qrEmbed (u0 + u1 + v1 * (crXInv n + 1)) * qY n = 0 := by
    have hc : u * (qY n + 1) + v * (qX n + 1) =
        qrEmbed (u0 + u1 * crSingle (n : ZMod (2 * n)) + v0 * (crX n + 1)) +
          qrEmbed (u0 + u1 + v1 * (crXInv n + 1)) * qY n := by
      rw [hu, hv]
      simp only [add_mul, mul_add, mul_one, map_add, map_mul, qrEmbed_crX,
        qrEmbed_single, mul_assoc, qY_sq, hY_X]
      abel
    exact hc.symm.trans h2
  obtain ⟨h20, h21⟩ := (qr_eq_zero_iff _ _).1 h2_exp
  have hu0_eq : u0 = u1 + v1 * (crXInv n + 1) := by
    calc u0 = u0 + ((u1 + v1 * (crXInv n + 1)) + (u1 + v1 * (crXInv n + 1))) := by
            rw [ma_add_self, add_zero]
      _ = (u0 + u1 + v1 * (crXInv n + 1)) + (u1 + v1 * (crXInv n + 1)) := by abel
      _ = _ := by rw [h21, zero_add]
  have hXInv_mul_X : crXInv n * (crX n + 1) = crXInv n + 1 := by
    rw [mul_add, mul_one, crXInv, crX, crSingle_mul]; simp [crSingle, maSingle_one]; abel
  have hv0_diff : (u1 * crS n + v0 + v1 * crXInv n) * (crX n + 1) = 0 := by
    calc _ = u1 * (crS n * (crX n + 1)) + v0 * (crX n + 1) +
            v1 * (crXInv n * (crX n + 1)) := by simp only [add_mul, mul_assoc]
      _ = u1 * (crSingle (n : ZMod (2 * n)) + 1) + v0 * (crX n + 1) +
            v1 * (crXInv n + 1) := by rw [crS_mul_X_add_one, hXInv_mul_X]
      _ = (u1 + v1 * (crXInv n + 1)) + u1 * crSingle (n : ZMod (2 * n)) +
            v0 * (crX n + 1) := by rw [mul_add, mul_one]; abel
      _ = u0 + u1 * crSingle (n : ZMod (2 * n)) + v0 * (crX n + 1) := by rw [← hu0_eq]
      _ = 0 := h20
  obtain ⟨α, hα⟩ := cr_ker_mul_X_add_one _ hv0_diff
  have hv0_eq : v0 = u1 * crS n + v1 * crXInv n + α • crNorm n := by
    calc v0 = v0 + ((u1 * crS n + v1 * crXInv n) + (u1 * crS n + v1 * crXInv n)) := by
            rw [ma_add_self, add_zero]
      _ = (u1 * crS n + v0 + v1 * crXInv n) + (u1 * crS n + v1 * crXInv n) := by abel
      _ = α • crNorm n + (u1 * crS n + v1 * crXInv n) := by rw [hα]
      _ = _ := by abel
  have h1_exp :
      qrEmbed (u0 * crS n + v0 + v1 * crSingle ((n : ZMod (2 * n)) + (-1 : ZMod (2 * n)))) +
        qrEmbed (u1 * crSInv n + v0 * crX n + v1) * qY n = 0 := by
    have hc : u * qS n + v * (qXY n + 1) =
        qrEmbed (u0 * crS n + v0 + v1 * crSingle ((n : ZMod (2 * n)) + (-1 : ZMod (2 * n)))) +
          qrEmbed (u1 * crSInv n + v0 * crX n + v1) * qY n := by
      rw [hu, hv]
      have hqXY' : qXY n = qX n * qY n := (qX_mul_qY n).symm
      simp only [add_mul, mul_add, mul_one, map_add, map_mul, qrEmbed_crS, qrEmbed_crX,
        mul_assoc, hY_S, hY_XY]
      rw [hqXY', ← mul_assoc (qrEmbed v0) (qX n) (qY n)]
      abel
    exact hc.symm.trans h1
  obtain ⟨h10, h11⟩ := (qr_eq_zero_iff _ _).1 h1_exp
  have hXInv_S : (crXInv n + 1) * crS n =
      crXInv n + crSingle ((n : ZMod (2 * n)) + (-1 : ZMod (2 * n))) := by
    calc (crXInv n + 1) * crS n
        = crXInv n * ((crX n + 1) * crS n) := by
            rw [← mul_assoc, mul_add, mul_one, crXInv, crX, crSingle_mul, neg_add_cancel]
            simp only [crSingle, ofAdd_zero, maSingle_one]; rw [add_comm]
      _ = crXInv n * (crS n * (crX n + 1)) := by congr 1; exact mul_comm _ _
      _ = crXInv n * (crSingle (n : ZMod (2 * n)) + 1) := by rw [crS_mul_X_add_one]
      _ = _ := by
            rw [mul_add, mul_one, crXInv, crSingle_mul, add_comm (-1 : ZMod (2 * n)), add_comm]
  have hα0 : α • crNorm n = 0 := by
    rw [hu0_eq, hv0_eq, add_mul, mul_assoc, hXInv_S] at h10
    have hcancel : u1 * crS n +
        v1 * (crXInv n + crSingle ((n : ZMod (2 * n)) + (-1 : ZMod (2 * n)))) +
        (u1 * crS n + v1 * crXInv n + α • crNorm n) +
        v1 * crSingle ((n : ZMod (2 * n)) + (-1 : ZMod (2 * n))) = α • crNorm n := by
      rw [mul_add]
      calc _ = (u1 * crS n + u1 * crS n) + (v1 * crXInv n + v1 * crXInv n) +
            (v1 * crSingle ((n : ZMod (2 * n)) + (-1 : ZMod (2 * n))) +
              v1 * crSingle ((n : ZMod (2 * n)) + (-1 : ZMod (2 * n)))) + α • crNorm n := by abel
        _ = α • crNorm n := by simp [ma_add_self]
    exact hcancel.symm.trans h10
  have hv0_eq' : v0 = u1 * crS n + v1 * crXInv n := by rw [hv0_eq, hα0, add_zero]
  have hXInv_X : crXInv n * crX n = 1 := by
    rw [crXInv, crX, crSingle_mul]; simp [crSingle, maSingle_one]
  have hu1_norm : u1 * crNorm n = 0 := by
    rw [hv0_eq', add_mul, mul_assoc v1, hXInv_X, mul_one] at h11
    have hcancel : u1 * crSInv n + (u1 * crS n * crX n + v1) + v1 = u1 * crNorm n := by
      calc _ = u1 * (crSInv n + crX n * crS n) + (v1 + v1) := by
              rw [mul_add, mul_assoc, mul_comm (crS n) (crX n)]; abel
        _ = u1 * crNorm n := by rw [crSInv_add_crX_mul_crS, ma_add_self, add_zero]
    exact hcancel.symm.trans h11
  have hu1_aug : maAug u1 = 0 := by
    have hmul : u1 * crNorm n = maAug u1 • crNorm n := by
      conv_lhs => rw [ma_sum_coeff u1]
      rw [Finset.sum_mul, maAug_eq_sum u1, Finset.sum_smul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [smul_mul_assoc]; congr 1
      rw [crNorm, Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.addLeft (Multiplicative.toAdd z)) _ _ fun j ↦ by
        rw [crSingle, maSingle_mul]
        change maSingle (Multiplicative.ofAdd (Multiplicative.toAdd z) * Multiplicative.ofAdd j) = _
        rw [← ofAdd_add]; rfl
    rw [hmul] at hu1_norm
    have hev := congrArg (fun w : CR n ↦ w.coeff 1) hu1_norm
    have hN1 : (crNorm n).coeff 1 = 1 := by
      rw [crNorm, MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom (1 : Multiplicative (ZMod (2 * n)))) _ = 1
      rw [map_sum, Finset.sum_eq_single (0 : ZMod (2 * n))]
      · simp [crSingle]
      · intro k _ hk; simp [crSingle, hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simpa [hN1] using hev
  obtain ⟨c1, hc1⟩ := cr_ker_aug u1 hu1_aug
  let c0 : CR n := (v1 + c1) * crXInv n
  refine ⟨qrEmbed c0 + qrEmbed c1 * qY n, ?_, ?_⟩
  · have hc0_X : c0 * (crX n + 1) = u0 := by
      rw [hu0_eq, hc1]
      calc c0 * (crX n + 1) = (v1 + c1) * (crXInv n * (crX n + 1)) := mul_assoc _ _ _
        _ = (v1 + c1) * (crXInv n + 1) := by rw [hXInv_mul_X]
        _ = c1 * (crXInv n + 1) + v1 * (crXInv n + 1) := by rw [add_mul, add_comm]
    rw [hu, ← hc0_X, hc1]
    simp only [add_mul, mul_add, mul_one, map_add, map_mul, qrEmbed_crX, mul_assoc, hY_X]
    abel
  · have hc0_part : c0 + c1 * crSingle ((n : ZMod (2 * n)) + (-1 : ZMod (2 * n))) = v0 := by
      rw [hv0_eq', hc1, mul_assoc, hXInv_S]
      simp only [c0, add_mul, mul_add]; abel
    have hc1_part : c0 * crX n + c1 = v1 := by
      simp only [c0, mul_assoc, hXInv_X, mul_one]
      calc v1 + c1 + c1 = v1 + (c1 + c1) := by abel
        _ = v1 := by rw [ma_add_self, add_zero]
    rw [hv, add_mul, mul_add, mul_add, mul_one, mul_one, mul_assoc, hY_XY]
    have hqXY' : qXY n = qrEmbed (crX n) * qY n := by rw [qrEmbed_crX, qX_mul_qY]
    rw [hqXY', ← mul_assoc (qrEmbed c0), ← map_mul, ← hc0_part, ← hc1_part]
    simp only [map_add, map_mul, add_mul]; abel

private lemma quatComplex_d_succ (n : ℕ) [NeZero n] (k : ℕ) :
    (quatComplex n).d (k + 1) k = freeMatHom (quatMat n k) := by
  dsimp only [quatComplex]
  exact ChainComplex.of_d _ _ k

private lemma quatComplex_d1_exact {n : ℕ} [NeZero n]
    (v : Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank 1)))
    (hv : freeMatHom (quatMat n 0) v = 0) :
    ∃ w : Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank 2)),
      freeMatHom (quatMat n 1) w = v := by
  let f1 : (Fin (qRank 1) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) →ₗ[ZMod 2]
      (Fin (qRank 0) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
    (freeMatHom (quatMat n 0)).hom.toLinearMap
  let f2 : (Fin (qRank 2) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) →ₗ[ZMod 2]
      (Fin (qRank 1) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
    (freeMatHom (quatMat n 1)).hom.toLinearMap
  let f3 : (Fin (qRank 3) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) →ₗ[ZMod 2]
      (Fin (qRank 2) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
    (freeMatHom (quatMat n 2)).hom.toLinearMap
  let augL : (Fin (qRank 0) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) →ₗ[ZMod 2] ZMod 2 :=
    (quatAug n).hom.toLinearMap
  have h12 : LinearMap.range f2 ≤ LinearMap.ker f1 := by
    rintro _ ⟨w, rfl⟩
    change (freeMatHom (quatMat n 1) ≫ freeMatHom (quatMat n 0)) w = 0
    have hcomp : freeMatHom (quatMat n 1) ≫ freeMatHom (quatMat n 0) = 0 := by
      rw [freeMatHom_comp]
      have hfun : (fun i l ↦ ∑ j : Fin (qRank 1), quatMat n 1 i j * quatMat n 0 j l) =
          fun _ _ ↦ (0 : MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
        funext fun i ↦ funext fun l ↦ quatMat_comp_zero n 0 i l
      rw [hfun, freeMatHom_zero]
    rw [hcomp]; rfl
  have hker_f1_range : LinearMap.range f1 = LinearMap.ker augL := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      change quatAug n (freeMatHom (quatMat n 0) w) = 0
      rw [quatAug_apply, freeMatHom_apply_coord, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_mul]
      have hz : maAug (quatMat n 0 i ⟨0, by simp [qRank]⟩) = 0 := by
        simp only [quatMat, Nat.zero_mod]
        split_ifs <;> simp [qX, qY, maAug_single, zmod2_one_add_one]
      rw [hz, mul_zero]
    · intro hx
      have hx0 : maAug (x ⟨0, by simp [qRank]⟩) = 0 := by
        have h' : quatAug n x = 0 := hx
        rw [quatAug_apply] at h'; exact h'
      obtain ⟨a, b, hab⟩ := qr_ker_d1 _ hx0
      refine ⟨Finsupp.single ⟨0, by simp [qRank]⟩ a + Finsupp.single ⟨1, by simp [qRank]⟩ b,
        Finsupp.ext fun j ↦ ?_⟩
      have hj : j = ⟨0, by simp [qRank]⟩ := Fin.ext (by have := j.isLt; simp [qRank] at this; omega)
      subst hj
      change freeMatHom (quatMat n 0) _ _ = _
      rw [freeMatHom_apply_coord]
      have hr1 : qRank 1 = 2 := by simp [qRank]
      rw [Fintype.sum_equiv (finCongr hr1) _
        (fun i : Fin 2 ↦ (Finsupp.single (⟨0, by simp [qRank]⟩ : Fin (qRank 1)) a +
            Finsupp.single (⟨1, by simp [qRank]⟩ : Fin (qRank 1)) b) (finCongr hr1.symm i) *
          quatMat n 0 (finCongr hr1.symm i) ⟨0, by simp [qRank]⟩) (fun _ ↦ by simp),
        Fin.sum_univ_two]
      simpa [quatMat, Finsupp.single_apply, Fin.ext_iff] using hab.symm
  have hker_f2 : LinearMap.ker f2 = LinearMap.range f3 := by
    ext w
    constructor
    · intro hw
      have h0 : freeMatHom (quatMat n 1) w ⟨0, by simp [qRank]⟩ = 0 := by
        have : freeMatHom (quatMat n 1) w = 0 := hw; rw [this]; simp
      have h1 : freeMatHom (quatMat n 1) w ⟨1, by simp [qRank]⟩ = 0 := by
        have : freeMatHom (quatMat n 1) w = 0 := hw; rw [this]; simp
      rw [freeMatHom_apply_coord] at h0 h1
      have hr2 : qRank 2 = 2 := by simp [qRank]
      have hc0' : (finCongr hr2.symm) 0 = ⟨0, by simp [qRank]⟩ := Fin.ext rfl
      have hc1' : (finCongr hr2.symm) 1 = ⟨1, by simp [qRank]⟩ := Fin.ext rfl
      have heq0 : w ⟨0, by simp [qRank]⟩ * qS n + w ⟨1, by simp [qRank]⟩ * (qXY n + 1) = 0 := by
        rw [Fintype.sum_equiv (finCongr hr2) _
          (fun i : Fin 2 ↦ w (finCongr hr2.symm i) *
            quatMat n 1 (finCongr hr2.symm i) ⟨0, by simp [qRank]⟩) (fun _ ↦ by simp),
          Fin.sum_univ_two, hc0', hc1'] at h0
        simpa [quatMat] using h0
      have heq1 :
          w ⟨0, by simp [qRank]⟩ * (qY n + 1) + w ⟨1, by simp [qRank]⟩ * (qX n + 1) = 0 := by
        rw [Fintype.sum_equiv (finCongr hr2) _
          (fun i : Fin 2 ↦ w (finCongr hr2.symm i) *
            quatMat n 1 (finCongr hr2.symm i) ⟨1, by simp [qRank]⟩) (fun _ ↦ by simp),
          Fin.sum_univ_two, hc0', hc1'] at h1
        simpa [quatMat] using h1
      obtain ⟨c, hc0, hc1⟩ := qr_ker_d2 _ _ heq0 heq1
      refine ⟨Finsupp.single ⟨0, by simp [qRank]⟩ c, Finsupp.ext fun j ↦ ?_⟩
      change freeMatHom (quatMat n 2) _ j = w j
      rw [freeMatHom_apply_coord]
      have hr3 : qRank 3 = 1 := by simp [qRank]
      have hc30 : (finCongr hr3.symm) 0 = ⟨0, by simp [qRank]⟩ := Fin.ext rfl
      rw [Fintype.sum_equiv (finCongr hr3) _
        (fun i : Fin 1 ↦ (Finsupp.single (⟨0, by simp [qRank]⟩ : Fin (qRank 3)) c)
          (finCongr hr3.symm i) * quatMat n 2 (finCongr hr3.symm i) j) (fun _ ↦ by simp),
        Fin.sum_univ_one, hc30, Finsupp.single_eq_same]
      have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.isLt; simp [qRank] at this; omega
      rcases hj with hj0 | hj1
      · have hjeq : j = ⟨0, by simp [qRank]⟩ := Fin.ext hj0; subst hjeq
        simpa [quatMat] using hc0.symm
      · have hjeq : j = ⟨1, by simp [qRank]⟩ := Fin.ext hj1; subst hjeq
        simpa [quatMat] using hc1.symm
    · rintro ⟨x, rfl⟩
      change (freeMatHom (quatMat n 2) ≫ freeMatHom (quatMat n 1)) x = 0
      have hcomp : freeMatHom (quatMat n 2) ≫ freeMatHom (quatMat n 1) = 0 := by
        rw [freeMatHom_comp]
        have hfun : (fun i l ↦ ∑ j : Fin (qRank 2), quatMat n 2 i j * quatMat n 1 j l) =
            fun _ _ ↦ (0 : MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
          funext fun i ↦ funext fun l ↦ quatMat_comp_zero n 1 i l
        rw [hfun, freeMatHom_zero]
      rw [hcomp]; rfl
  let genN : Fin (qRank 3) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n) :=
    Finsupp.single ⟨0, by simp [qRank]⟩ (qNorm n)
  have hker_f3_eq_span : LinearMap.ker f3 = Submodule.span (ZMod 2) {genN} := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_))
    · have h0 : freeMatHom (quatMat n 2) x ⟨0, by simp [qRank]⟩ = 0 := by
        have : freeMatHom (quatMat n 2) x = 0 := hx; rw [this]; simp
      have h1 : freeMatHom (quatMat n 2) x ⟨1, by simp [qRank]⟩ = 0 := by
        have : freeMatHom (quatMat n 2) x = 0 := hx; rw [this]; simp
      rw [freeMatHom_apply_coord] at h0 h1
      have hr3 : qRank 3 = 1 := by simp [qRank]
      have hc30 : (finCongr hr3.symm) 0 = ⟨0, by simp [qRank]⟩ := Fin.ext rfl
      have h0' : x ⟨0, by simp [qRank]⟩ * (qX n + 1) = 0 := by
        rw [Fintype.sum_equiv (finCongr hr3) _
          (fun i : Fin 1 ↦ x (finCongr hr3.symm i) *
            quatMat n 2 (finCongr hr3.symm i) ⟨0, by simp [qRank]⟩) (fun _ ↦ by simp),
          Fin.sum_univ_one, hc30] at h0
        simpa [quatMat] using h0
      have h1' : x ⟨0, by simp [qRank]⟩ * (qXY n + 1) = 0 := by
        rw [Fintype.sum_equiv (finCongr hr3) _
          (fun i : Fin 1 ↦ x (finCongr hr3.symm i) *
            quatMat n 2 (finCongr hr3.symm i) ⟨1, by simp [qRank]⟩) (fun _ ↦ by simp),
          Fin.sum_univ_one, hc30] at h1
        simpa [quatMat] using h1
      obtain ⟨α, hα⟩ := qr_ker_d3 _ h0' h1'
      rw [Submodule.mem_span_singleton]
      refine ⟨α, Finsupp.ext fun j ↦ ?_⟩
      have hj : j = ⟨0, by simp [qRank]⟩ := Fin.ext (by have := j.isLt; simp [qRank] at this; omega)
      subst hj
      simp [genN, hα]
    · refine Finsupp.ext fun j ↦ ?_
      change freeMatHom (quatMat n 2) genN j = 0
      rw [freeMatHom_apply_coord]
      have hr3 : qRank 3 = 1 := by simp [qRank]
      have hc30 : (finCongr hr3.symm) 0 = ⟨0, by simp [qRank]⟩ := Fin.ext rfl
      rw [Fintype.sum_equiv (finCongr hr3) _
        (fun i : Fin 1 ↦ genN (finCongr hr3.symm i) *
          quatMat n 2 (finCongr hr3.symm i) j) (fun _ ↦ by simp), Fin.sum_univ_one, hc30]
      have hgN : genN ⟨0, by simp [qRank]⟩ = qNorm n := Finsupp.single_eq_same
      rw [hgN]
      simp only [quatMat, show 2 % 4 = 2 by rfl]
      split_ifs
      · rw [mul_add, mul_one, qX, qNorm_mul, ma_add_self]
      · rw [mul_add, mul_one, qXY, qNorm_mul, ma_add_self]
  have hgenN_ne : genN ≠ 0 := by
    intro h0
    have hN : qNorm n = 0 := by
      simpa [genN] using congrArg
        (fun f : Fin (qRank 3) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n) ↦
          f ⟨0, by simp [qRank]⟩) h0
    have h1' : (qNorm n).coeff 1 = 1 := by
      rw [qNorm, MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom (1 : QuaternionGroup n)) _ = 1
      rw [map_sum, Finset.sum_eq_single (1 : QuaternionGroup n)]
      · simp
      · intro g _ hg; simp [hg]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hN, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1'
    exact zero_ne_one h1'
  let f3map : ZMod 2 →ₗ[ZMod 2] LinearMap.ker f3 :=
    { toFun := fun α ↦
        ⟨α • genN, by rw [hker_f3_eq_span, Submodule.mem_span_singleton]; exact ⟨α, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b genN)
      map_smul' := fun a b ↦ Subtype.ext (mul_smul a b genN) }
  let e3 : ZMod 2 ≃ₗ[ZMod 2] LinearMap.ker f3 :=
    LinearEquiv.ofBijective f3map
      ⟨fun a b hab ↦ by
          have hsub : (a - b) • genN = 0 := by
            rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val hab
          by_contra hne
          have h1 : a - b = 1 := by
            fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide
          rw [h1, one_smul] at hsub; exact hgenN_ne hsub,
       fun ⟨x, hx⟩ ↦ by
          rw [hker_f3_eq_span, Submodule.mem_span_singleton] at hx
          obtain ⟨α, rfl⟩ := hx; exact ⟨α, rfl⟩⟩
  have hker_f3_dim : Module.finrank (ZMod 2) (LinearMap.ker f3) = 1 := by
    rw [← e3.finrank_eq, Module.finrank_self]
  have haug_surj : Function.Surjective augL := fun c ↦
    ⟨Finsupp.single ⟨0, by simp [qRank]⟩ (c • 1), by
      change quatAug n _ = c; rw [quatAug_apply]; simp⟩
  have _ : Module.Finite (ZMod 2) (MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (QuaternionGroup n) (ZMod 2))
  have _ : Module.Finite (ZMod 2) (Fin (qRank 0) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
    Module.Finite.finsupp
  have _ : Module.Finite (ZMod 2) (Fin (qRank 1) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
    Module.Finite.finsupp
  have _ : Module.Finite (ZMod 2) (Fin (qRank 2) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
    Module.Finite.finsupp
  have _ : Module.Finite (ZMod 2) (Fin (qRank 3) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
    Module.Finite.finsupp
  have hdim_r : ∀ r : ℕ,
      Module.finrank (ZMod 2) (Fin r →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n)) =
        r * Module.finrank (ZMod 2) (MonoidAlgebra (ZMod 2) (QuaternionGroup n)) :=
    fun r ↦ by
      rw [(Finsupp.linearEquivFunOnFinite (ZMod 2) _ (Fin r)).finrank_eq,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  have hRpos : 1 ≤ Module.finrank (ZMod 2) (MonoidAlgebra (ZMod 2) (QuaternionGroup n)) := by
    have : Module.finrank (ZMod 2) (MonoidAlgebra (ZMod 2) (QuaternionGroup n)) =
        Fintype.card (QuaternionGroup n) :=
      Module.finrank_eq_card_basis (MonoidAlgebra.basis (QuaternionGroup n) (ZMod 2))
    rw [this, QuaternionGroup.card]; have := NeZero.pos n; omega
  have hrk_aug : Module.finrank (ZMod 2) (LinearMap.range augL) = 1 := by
    rw [LinearMap.range_eq_top.2 haug_surj, finrank_top, Module.finrank_self]
  have h0_add := LinearMap.finrank_range_add_finrank_ker augL
  have h1_add := LinearMap.finrank_range_add_finrank_ker f1
  have h2_add := LinearMap.finrank_range_add_finrank_ker f2
  have h3_add := LinearMap.finrank_range_add_finrank_ker f3
  rw [hdim_r, hrk_aug, ← hker_f1_range] at h0_add
  rw [hdim_r] at h1_add; rw [hdim_r, hker_f2] at h2_add; rw [hdim_r, hker_f3_dim] at h3_add
  change 1 + _ = 1 * _ at h0_add; change _ + _ = 2 * _ at h1_add
  change _ + _ = 2 * _ at h2_add; change _ + 1 = 1 * _ at h3_add
  have heq : LinearMap.range f2 = LinearMap.ker f1 :=
    Submodule.eq_of_le_of_finrank_le h12 (by omega)
  have hmem : v ∈ LinearMap.range f2 := heq.symm ▸ (hv : v ∈ LinearMap.ker f1)
  exact hmem

private lemma quatComplex_exact_succ (n : ℕ) [NeZero n] (k : ℕ) :
    ((quatComplex n).sc (k + 1)).Exact := by
  have hprev : (ComplexShape.down ℕ).prev (k + 1) = k + 2 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) from rfl)
  have hnext : (ComplexShape.down ℕ).next (k + 1) = k :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)
  rw [rep_shortComplex_exact_iff]
  have hd_prev_gen : ∀ m (hm : m = k + 2),
      (quatComplex n).d m (k + 1) =
        eqToHom (congrArg (quatComplex n).X hm) ≫ freeMatHom (quatMat n (k + 1)) := by
    rintro _ rfl
    exact (quatComplex_d_succ n (k + 1)).trans (Category.id_comp _).symm
  have hd_next_gen : ∀ m (hm : k = m),
      (quatComplex n).d (k + 1) m =
        freeMatHom (quatMat n k) ≫ eqToHom (congrArg (quatComplex n).X hm) := by
    rintro _ rfl
    exact (quatComplex_d_succ n k).trans (Category.comp_id _).symm
  have hd_prev := hd_prev_gen _ hprev
  have hd_next := hd_next_gen _ hnext.symm
  intro v hv
  let v₀ : Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank (k + 1))) := v
  have hv0 : freeMatHom (quatMat n k) v₀ = 0 := by
    have h' : (quatComplex n).d (k + 1) ((ComplexShape.down ℕ).next (k + 1)) v = 0 := hv
    have h1 := congrArg (eqToHom (congrArg (quatComplex n).X hnext)) h'
    rw [map_zero] at h1
    have hcomp : (quatComplex n).d (k + 1) ((ComplexShape.down ℕ).next (k + 1)) ≫
        eqToHom (congrArg (quatComplex n).X hnext) = freeMatHom (quatMat n k) := by
      rw [hd_next, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have h2 : ((quatComplex n).d (k + 1) ((ComplexShape.down ℕ).next (k + 1)) ≫
        eqToHom (congrArg (quatComplex n).X hnext)) v = 0 := h1
    rw [hcomp] at h2; exact h2
  suffices h : ∃ w : Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank (k + 2))),
      freeMatHom (quatMat n (k + 1)) w = v₀ by
    obtain ⟨w, hw⟩ := h
    refine ⟨(eqToHom (congrArg (quatComplex n).X hprev.symm)) w, ?_⟩
    change (eqToHom (congrArg (quatComplex n).X hprev.symm) ≫
      (quatComplex n).d ((ComplexShape.down ℕ).prev (k + 1)) (k + 1)) w = v₀
    rw [hd_prev, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    exact hw
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hr1 : qRank (k + 1) = qRank 1 := by simp [qRank]; omega
    have hr2 : qRank (k + 2) = qRank 2 := by simp [qRank]; omega
    have hr0 : qRank k = qRank 0 := by simp [qRank]; omega
    let v' : Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank 1)) :=
      Finsupp.equivMapDomain (finCongr hr1) v₀
    have hv' : freeMatHom (quatMat n 0) v' = 0 := Finsupp.ext fun j ↦ by
      have h := congrArg (fun f : Fin (qRank k) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n) ↦
        f (finCongr hr0.symm j)) hv0
      simp only [Finsupp.zero_apply] at h ⊢
      rw [freeMatHom_apply_coord] at h ⊢
      rw [← h]
      refine Fintype.sum_equiv (finCongr hr1.symm) _ _ fun i ↦ ?_
      have hvi : v' i = v₀ (finCongr hr1.symm i) := by simp [v']
      rw [hvi]; congr 1
      simp [quatMat, h0]
    obtain ⟨w', hw'⟩ := quatComplex_d1_exact v' hv'
    refine ⟨Finsupp.equivMapDomain (finCongr hr2.symm) w', Finsupp.ext fun j ↦ ?_⟩
    have h := congrArg (fun f : Fin (qRank 1) →₀ MonoidAlgebra (ZMod 2) (QuaternionGroup n) ↦
      f (finCongr hr1 j)) hw'
    rw [freeMatHom_apply_coord] at h ⊢
    have hvj : v' (finCongr hr1 j) = v₀ j := by simp [v']
    rw [hvj] at h; rw [← h]
    refine Fintype.sum_equiv (finCongr hr2) _ _ fun i ↦ ?_
    simp [quatMat, show (k + 1) % 4 = 1 by omega]
  · have hrk : qRank k = 2 := by simp [qRank, h1]
    have hr1 : qRank (k + 1) = 2 := by simp [qRank]; omega
    have hr2 : qRank (k + 2) = 1 := by simp [qRank]; omega
    have h0' : freeMatHom (quatMat n k) v₀ ⟨0, by omega⟩ = 0 := by rw [hv0]; simp
    have h1' : freeMatHom (quatMat n k) v₀ ⟨1, by omega⟩ = 0 := by rw [hv0]; simp
    rw [freeMatHom_apply_coord] at h0' h1'
    have heq0 : v₀ ⟨0, by omega⟩ * qS n + v₀ ⟨1, by omega⟩ * (qXY n + 1) = 0 := by
      rw [sum_fin_eq2 hr1] at h0'; simpa [quatMat, h1] using h0'
    have heq1 : v₀ ⟨0, by omega⟩ * (qY n + 1) + v₀ ⟨1, by omega⟩ * (qX n + 1) = 0 := by
      rw [sum_fin_eq2 hr1] at h1'; simpa [quatMat, h1] using h1'
    obtain ⟨c, hc0', hc1'⟩ := qr_ker_d2 _ _ heq0 heq1
    refine ⟨Finsupp.single ⟨0, by omega⟩ c, Finsupp.ext fun j ↦ ?_⟩
    rw [freeMatHom_apply_coord, sum_fin_eq1 hr2, Finsupp.single_eq_same]
    have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.isLt; omega
    rcases hj with hj0 | hj1
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hjeq]; simpa [quatMat, show (k + 1) % 4 = 2 by omega] using hc0'.symm
    · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hjeq]; simpa [quatMat, show (k + 1) % 4 = 2 by omega] using hc1'.symm
  · have hrk : qRank k = 2 := by simp [qRank, h2]
    have hr1 : qRank (k + 1) = 1 := by simp [qRank]; omega
    have hr2 : qRank (k + 2) = 1 := by simp [qRank]; omega
    have h0' : freeMatHom (quatMat n k) v₀ ⟨0, by omega⟩ = 0 := by rw [hv0]; simp
    have h1' : freeMatHom (quatMat n k) v₀ ⟨1, by omega⟩ = 0 := by rw [hv0]; simp
    rw [freeMatHom_apply_coord] at h0' h1'
    have h0'' : v₀ ⟨0, by omega⟩ * (qX n + 1) = 0 := by
      rw [sum_fin_eq1 hr1] at h0'; simpa [quatMat, h2] using h0'
    have h1'' : v₀ ⟨0, by omega⟩ * (qXY n + 1) = 0 := by
      rw [sum_fin_eq1 hr1] at h1'; simpa [quatMat, h2] using h1'
    obtain ⟨α, hα⟩ := qr_ker_d3 _ h0'' h1''
    refine ⟨Finsupp.single ⟨0, by omega⟩ (α • 1), Finsupp.ext fun j ↦ ?_⟩
    have hjeq : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
    subst hjeq
    rw [freeMatHom_apply_coord, sum_fin_eq1 hr2, Finsupp.single_eq_same]
    simp [quatMat, show (k + 1) % 4 = 3 by omega, hα]
  · have hrk : qRank k = 1 := by simp [qRank, h3]
    have hr1 : qRank (k + 1) = 1 := by simp [qRank]; omega
    have hr2 : qRank (k + 2) = 2 := by simp [qRank]; omega
    have h0' : freeMatHom (quatMat n k) v₀ ⟨0, by omega⟩ = 0 := by rw [hv0]; simp
    rw [freeMatHom_apply_coord] at h0'
    have hN : v₀ ⟨0, by omega⟩ * qNorm n = 0 := by
      rw [sum_fin_eq1 hr1] at h0'; simpa [quatMat, h3] using h0'
    rw [elem_mul_qNorm] at hN
    have haug0 : maAug (v₀ ⟨0, by omega⟩) = 0 := by
      have hev := congrArg (fun w : MonoidAlgebra (ZMod 2) (QuaternionGroup n) ↦ w.coeff 1) hN
      have hN1 : (qNorm n).coeff 1 = 1 := by
        rw [qNorm, MonoidAlgebra.coeff_sum]
        change (Finsupp.applyAddHom (1 : QuaternionGroup n)) _ = 1
        rw [map_sum, Finset.sum_eq_single (1 : QuaternionGroup n)]
        · simp
        · intro g _ hg; simp [hg]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simpa [hN1] using hev
    obtain ⟨a, b, hab⟩ := qr_ker_d1 _ haug0
    refine ⟨Finsupp.single ⟨0, by omega⟩ a + Finsupp.single ⟨1, by omega⟩ b, Finsupp.ext fun j ↦ ?_⟩
    have hjeq : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
    subst hjeq
    rw [freeMatHom_apply_coord, sum_fin_eq2 hr2]
    simpa [quatMat, show (k + 1) % 4 = 0 by omega, Finsupp.single_apply, Fin.ext_iff] using hab.symm

private lemma quatComplex_d0_comp_aug (n : ℕ) [NeZero n] :
    (quatComplex n).d 1 0 ≫ quatAug n = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  let v₀ : Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank 1)) := v
  have hd : (quatComplex n).d 1 0 = freeMatHom (quatMat n 0) := quatComplex_d_succ n 0
  change quatAug n ((quatComplex n).d 1 0 v₀) = 0
  rw [hd]
  change quatAug n (freeMatHom (quatMat n 0) v₀) = 0
  rw [quatAug_apply, freeMatHom_apply_coord, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_mul]
  have hz : maAug (quatMat n 0 i ⟨0, by simp [qRank]⟩) = 0 := by
    simp only [quatMat, Nat.zero_mod]
    split_ifs <;> simp [qX, qY, maAug_single, zmod2_one_add_one]
  rw [hz, mul_zero]

private def quatPi (n : ℕ) [NeZero n] :
    quatComplex n ⟶
      (ChainComplex.single₀ _).obj (Rep.trivial (ZMod 2) (QuaternionGroup n) (ZMod 2)) :=
  ((quatComplex n).toSingle₀Equiv _).symm ⟨quatAug n, quatComplex_d0_comp_aug n⟩

private lemma quatPi_f_zero (n : ℕ) [NeZero n] : (quatPi n).f 0 = quatAug n :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- Explicit `4`-periodic free `ZMod 2`-projective resolution of `QuaternionGroup n`
(`\label{def:sct-qr-res}`). -/
def quatResolution (n : ℕ) [NeZero n] :
    ProjectiveResolution (Rep.trivial (ZMod 2) (QuaternionGroup n) (ZMod 2)) where
  complex := quatComplex n
  projective k :=
    (inferInstance : Projective (Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank k))))
  π := quatPi n
  quasiIso := quasiIso_toSingle₀_of_exact (quatComplex n) _ (quatPi n)
    (fun c ↦ by
      let c₀ : ZMod 2 := c
      refine ⟨Finsupp.single ⟨0, by simp [qRank]⟩ (c₀ • 1), ?_⟩
      change ((quatPi n).f 0) (Finsupp.single ⟨0, by simp [qRank]⟩ (c₀ • 1)) = c₀
      rw [quatPi_f_zero]
      change quatAug n (Finsupp.single ⟨0, by simp [qRank]⟩ (c₀ • 1)) = c₀
      rw [quatAug_apply]; simp)
    (fun v hv ↦ by
      let v₀ : Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank 0)) := v
      have hv0 : maAug (v₀ ⟨0, by simp [qRank]⟩) = 0 := by
        have h' : ((quatPi n).f 0) v₀ = 0 := hv
        rw [quatPi_f_zero] at h'
        change quatAug n v₀ = 0 at h'
        rw [quatAug_apply] at h'; exact h'
      obtain ⟨a, b, hab⟩ := qr_ker_d1 _ hv0
      let w0 : Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank 1)) :=
        Finsupp.single ⟨0, by simp [qRank]⟩ a + Finsupp.single ⟨1, by simp [qRank]⟩ b
      refine ⟨w0, Finsupp.ext fun j ↦ ?_⟩
      have hjeq : j = ⟨0, by simp [qRank]⟩ :=
        Fin.ext (by have := j.isLt; simp [qRank] at this; omega)
      subst hjeq
      have hd : (quatComplex n).d 1 0 = freeMatHom (quatMat n 0) := quatComplex_d_succ n 0
      change (quatComplex n).d 1 0 w0 ⟨0, by simp [qRank]⟩ = v₀ ⟨0, by simp [qRank]⟩
      rw [hd]
      change freeMatHom (quatMat n 0) w0 ⟨0, by simp [qRank]⟩ = v₀ ⟨0, by simp [qRank]⟩
      rw [freeMatHom_apply_coord]
      have hr1 : qRank 1 = 2 := by simp [qRank]
      have hc0 : (finCongr hr1.symm) 0 = ⟨0, by simp [qRank]⟩ := Fin.ext rfl
      have hc1 : (finCongr hr1.symm) 1 = ⟨1, by simp [qRank]⟩ := Fin.ext rfl
      rw [Fintype.sum_equiv (finCongr hr1) _
        (fun i : Fin 2 ↦ w0 (finCongr hr1.symm i) *
          quatMat n 0 (finCongr hr1.symm i) ⟨0, by simp [qRank]⟩) (fun _ ↦ by simp),
        Fin.sum_univ_two, hc0, hc1]
      simpa [w0, quatMat, Finsupp.single_apply, Fin.ext_iff] using hab.symm)
    (quatComplex_exact_succ n)

/-! ### 3. Explicit Cohomology Identification and Chain-Map Evaluation -/

private lemma quatCohom_d_zero (n : ℕ) [NeZero n] (hn : Even n) (j : ℕ) :
    ((quatResolution n).complex.linearYonedaObj (ZMod 2)
      (Rep.trivial (ZMod 2) (QuaternionGroup n) (ZMod 2))).d j (j + 1) = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
  let f₀ : Rep.free (ZMod 2) (QuaternionGroup n) (Fin (qRank j)) ⟶
      Rep.trivial (ZMod 2) (QuaternionGroup n) (ZMod 2) := f
  apply (freeTrivHomEquiv (qRank (j + 1))).injective
  change freeTrivHomEquiv (qRank (j + 1)) ((quatResolution n).complex.d (j + 1) j ≫ f₀) =
    freeTrivHomEquiv (qRank (j + 1)) 0
  rw [map_zero]; funext i
  have hd : (quatResolution n).complex.d (j + 1) j = freeMatHom (quatMat n j) :=
    quatComplex_d_succ n j
  rw [hd]
  change freeTrivHomEquiv (qRank (j + 1)) (freeMatHom (quatMat n j) ≫ f₀) i = 0
  rw [freeTrivHomEquiv_comp_freeMatHom]
  exact Finset.sum_eq_zero fun l _ ↦ by rw [quatMat_aug_zero n hn j i l, zero_mul]

private lemma quatCohom_d_in_out (n : ℕ) [NeZero n] (hn : Even n) (k : ℕ) :
    let C := (quatResolution n).complex.linearYonedaObj (ZMod 2)
      (Rep.trivial (ZMod 2) (QuaternionGroup n) (ZMod 2))
    C.d ((ComplexShape.up ℕ).prev k) k = 0 ∧ C.d k ((ComplexShape.up ℕ).next k) = 0 := by
  refine ⟨?_, ?_⟩
  · cases k with
    | zero => exact HomologicalComplex.shape _ _ _ (by simp)
    | succ m =>
      rw [(ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel m (m + 1) from rfl)]
      exact quatCohom_d_zero n hn m
  · rw [(ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel k (k + 1) from rfl)]
    exact quatCohom_d_zero n hn k

/-- Explicit isomorphism `H^k(QuaternionGroup n; ZMod 2) ≃ₗ[ZMod 2] (Fin (qRank k) → ZMod 2)`
for even `n > 0` (`\label{thm:sct-qr-cohom-iso}`). -/
def quatCohomEquiv (n : ℕ) [NeZero n] (hn : Even n) (k : ℕ) :
    groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup n) (ZMod 2)) k ≃ₗ[ZMod 2]
      (Fin (qRank k) → ZMod 2) := by
  let C := ((quatResolution n).complex.linearYonedaObj (ZMod 2)
    (Rep.trivial (ZMod 2) (QuaternionGroup n) (ZMod 2)))
  obtain ⟨hd_in, hd_out⟩ := quatCohom_d_in_out n hn k
  have : IsIso (C.homologyπ k) := C.isIso_homologyπ _ k rfl hd_in
  have : IsIso (C.iCycles k) := C.isIso_iCycles k _ rfl hd_out
  let eH : C.homology k ≅ C.X k := (asIso (C.homologyπ k)).symm ≪≫ asIso (C.iCycles k)
  exact (groupCohomologyIso (Rep.trivial (ZMod 2) (QuaternionGroup n) (ZMod 2)) k
    (quatResolution n) ≪≫ eH).toLinearEquiv.trans (freeTrivHomEquiv (qRank k))

/-- Exact mod-`2` Betti numbers of `QuaternionGroup n` (`2 ∣ n`, `n > 0`):
`dim_{ZMod 2} H^k(QuaternionGroup n; ZMod 2) = qRank k` (`\label{thm:sct-qr-finrank}`). -/
theorem finrank_groupCohomology_quaternionGroup (n : ℕ) [NeZero n] (hn : Even n) (k : ℕ) :
    Module.finrank (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup n) (ZMod 2)) k) = qRank k := by
  rw [(quatCohomEquiv n hn k).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- Action of a chain map built from `freeResMatHom f (F k)` on `quatCohomEquiv`:
in degree `k`, `quatCohomEquiv ∘ map f 1` multiplies `quatCohomEquiv` by `maAug (F k)`
(`\label{thm:sct-qr-chainmap}`). -/
theorem quatCohomEquiv_map_of_chainMat {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Even n₁) (hn₂ : Even n₂) (f : QuaternionGroup n₁ →* QuaternionGroup n₂)
    (F : ∀ k : ℕ, Fin (qRank k) → Fin (qRank k) → MonoidAlgebra (ZMod 2) (QuaternionGroup n₂))
    (hcomm : ∀ k (i : Fin (qRank (k + 1))) (l : Fin (qRank k)),
      ∑ j : Fin (qRank k),
          MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (quatMat n₁ k i j) * F k j l =
        ∑ j : Fin (qRank (k + 1)), F (k + 1) i j * quatMat n₂ k j l)
    (h0 : maAug (F 0 ⟨0, by simp [qRank]⟩ ⟨0, by simp [qRank]⟩) = 1)
    (k : ℕ) (z : groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup n₂) (ZMod 2)) k)
    (i : Fin (qRank k)) :
    quatCohomEquiv n₁ hn₁ k
        (groupCohomology.map f (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup n₁) (ZMod 2))) k z) i =
      ∑ j : Fin (qRank k), maAug (F k i j) * quatCohomEquiv n₂ hn₂ k z j := by
  let α : (quatResolution n₁).complex ⟶
      ((Rep.resFunctor f).mapHomologicalComplex _).obj (quatResolution n₂).complex :=
    { f := fun m ↦ freeResMatHom f (F m)
      comm' := fun m m' hmm' ↦ by
        have hm : m = m' + 1 := hmm'.symm
        subst hm
        have hd₁ : (quatResolution n₁).complex.d (m' + 1) m' = freeMatHom (quatMat n₁ m') :=
          quatComplex_d_succ n₁ m'
        have hd₂ : (quatResolution n₂).complex.d (m' + 1) m' = freeMatHom (quatMat n₂ m') :=
          quatComplex_d_succ n₂ m'
        change freeResMatHom f (F (m' + 1)) ≫
            (Rep.resFunctor f).map ((quatResolution n₂).complex.d (m' + 1) m') =
          (quatResolution n₁).complex.d (m' + 1) m' ≫ freeResMatHom f (F m')
        rw [hd₁, hd₂]
        change freeResMatHom f (F (m' + 1)) ≫
            (Rep.resFunctor f).map (freeMatHom (quatMat n₂ m')) =
          freeMatHom (quatMat n₁ m') ≫ freeResMatHom f (F m')
        rw [freeMatHom_comp_freeResMatHom, freeResMatHom_comp_res_freeMatHom]
        congr 1; exact funext fun i ↦ funext fun l ↦ (hcomm m' i l).symm }
  have hα : α.f 0 ≫ (Rep.resFunctor f).map ((quatResolution n₂).π.f 0) =
      (quatResolution n₁).π.f 0 := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    let v₀ : Rep.free (ZMod 2) (QuaternionGroup n₁) (Fin (qRank 0)) := v
    have hr0 : qRank 0 = 1 := by simp [qRank]
    have hv : v₀ = Finsupp.single ⟨0, by omega⟩ (v₀ ⟨0, by omega⟩) := Finsupp.ext fun j ↦ by
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega); subst hj; simp
    have hπ₁ : (quatResolution n₁).π.f 0 = quatAug n₁ := quatPi_f_zero n₁
    have hπ₂ : (quatResolution n₂).π.f 0 = quatAug n₂ := quatPi_f_zero n₂
    change ((quatResolution n₂).π.f 0) (freeResMatHom f (F 0) v₀) =
      ((quatResolution n₁).π.f 0) v₀
    rw [hπ₁, hπ₂, hv, freeResMatHom_apply_single]
    change quatAug n₂ _ = quatAug n₁ _
    rw [quatAug_apply, quatAug_apply, Finsupp.single_eq_same]
    have hsum : (∑ j : Fin (qRank 0), Finsupp.single j
        (MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (v₀ ⟨0, by omega⟩) *
          F 0 ⟨0, by omega⟩ j)) ⟨0, by omega⟩ =
        MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (v₀ ⟨0, by omega⟩) *
          F 0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      change (Finsupp.applyAddHom (⟨0, by omega⟩ : Fin (qRank 0)))
        (∑ j : Fin (qRank 0), Finsupp.single j
          (MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) f (v₀ ⟨0, by omega⟩) *
            F 0 ⟨0, by omega⟩ j)) = _
      rw [map_sum, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj; exact absurd (Fin.ext (by have := j.isLt; omega)) hj
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum, map_mul, h0, mul_one]
    exact maAug_mapDomain f _
  let φtriv : Rep.res f (Rep.trivial (ZMod 2) (QuaternionGroup n₂) (ZMod 2)) ⟶
      Rep.trivial (ZMod 2) (QuaternionGroup n₁) (ZMod 2) :=
    𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup n₁) (ZMod 2))
  have hnat := MonoidHom.groupCohomologyIso_hom_naturality f φtriv
    (quatResolution n₁) (quatResolution n₂) α hα k
  have hnat_app := congrArg (fun φ ↦ φ z) hnat
  let C₁ := (quatResolution n₁).complex.linearYonedaObj (ZMod 2)
    (Rep.trivial (ZMod 2) (QuaternionGroup n₁) (ZMod 2))
  let C₂ := (quatResolution n₂).complex.linearYonedaObj (ZMod 2)
    (Rep.trivial (ZMod 2) (QuaternionGroup n₂) (ZMod 2))
  let ψ := f.linearYonedaObjMap φtriv α
  obtain ⟨hd_in₁, hd_out₁⟩ := quatCohom_d_in_out n₁ hn₁ k
  obtain ⟨hd_in₂, hd_out₂⟩ := quatCohom_d_in_out n₂ hn₂ k
  have _ : IsIso (C₁.homologyπ k) := C₁.isIso_homologyπ _ k rfl hd_in₁
  have _ : IsIso (C₁.iCycles k) := C₁.isIso_iCycles k _ rfl hd_out₁
  have _ : IsIso (C₂.homologyπ k) := C₂.isIso_homologyπ _ k rfl hd_in₂
  have _ : IsIso (C₂.iCycles k) := C₂.isIso_iCycles k _ rfl hd_out₂
  let eH₁ : C₁.homology k ≅ C₁.X k := (asIso (C₁.homologyπ k)).symm ≪≫ asIso (C₁.iCycles k)
  let eH₂ : C₂.homology k ≅ C₂.X k := (asIso (C₂.homologyπ k)).symm ≪≫ asIso (C₂.iCycles k)
  have hsq : HomologicalComplex.homologyMap ψ k ≫ eH₁.hom = eH₂.hom ≫ ψ.f k := by
    apply (cancel_epi (C₂.homologyπ k)).1
    calc C₂.homologyπ k ≫ (HomologicalComplex.homologyMap ψ k ≫ eH₁.hom)
        = (HomologicalComplex.cyclesMap ψ k ≫ C₁.homologyπ k) ≫ eH₁.hom := by
            rw [← Category.assoc, HomologicalComplex.homologyπ_naturality]
      _ = HomologicalComplex.cyclesMap ψ k ≫ C₁.iCycles k := by
            simp [eH₁, Category.assoc]
      _ = C₂.iCycles k ≫ ψ.f k := HomologicalComplex.cyclesMap_i ψ k
      _ = C₂.homologyπ k ≫ (eH₂.hom ≫ ψ.f k) := by
            simp [eH₂, Category.assoc]
  let g₂ : Rep.free (ZMod 2) (QuaternionGroup n₂) (Fin (qRank k)) ⟶
      Rep.trivial (ZMod 2) (QuaternionGroup n₂) (ZMod 2) :=
    eH₂.hom ((groupCohomologyIso (Rep.trivial (ZMod 2) (QuaternionGroup n₂) (ZMod 2)) k
      (quatResolution n₂)).hom z)
  have heval : quatCohomEquiv n₁ hn₁ k
      (groupCohomology.map f (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup n₁) (ZMod 2))) k z) =
      freeTrivHomEquiv (qRank k) (ψ.f k g₂) := by
    have h1 : (groupCohomologyIso (Rep.trivial (ZMod 2) (QuaternionGroup n₁) (ZMod 2)) k
        (quatResolution n₁)).hom
        (groupCohomology.map f φtriv k z) =
      HomologicalComplex.homologyMap ψ k
        ((groupCohomologyIso _ k (quatResolution n₂)).hom z) := hnat_app
    have h2 := congrArg (fun φ ↦ φ ((groupCohomologyIso _ k (quatResolution n₂)).hom z)) hsq
    change freeTrivHomEquiv (qRank k) (eH₁.hom
      ((groupCohomologyIso _ k (quatResolution n₁)).hom
        (groupCohomology.map f φtriv k z))) = _
    rw [h1]
    exact congrArg (freeTrivHomEquiv (qRank k)) h2
  have hψg₂ : ψ.f k g₂ = freeResMatHom f (F k) ≫ (Rep.resFunctor f).map g₂ := by
    have h1 := MonoidHom.linearYonedaObjMap_f_apply f φtriv α k g₂
    exact h1.trans (by
      change freeResMatHom f (F k) ≫ (Rep.resFunctor f).map g₂ ≫ 𝟙 _ = _
      rw [Category.comp_id])
  rw [heval, hψg₂]
  exact freeTrivHomEquiv_comp_freeResMatHom f (F k) g₂ i

/-! ### 4. Ground Witnesses and Sharpness -/

/-- Ground witnesses and sharpness for `QuatResolution`:
1. `dim_{ZMod 2} H^k(Q_8; ZMod 2) = (1, 2, 2, 1)` for `k = 0, 1, 2, 3`, and
   `dim_{ZMod 2} H^5(Q_{16}; ZMod 2) = 2`;
2. Sharpness: `H^1(Q_8; ZMod 2)` is nontrivial (`finrank = 2 ≠ 0`)
   (`\label{prop:sct-qr-ground}`). -/
theorem ground_and_sharpness_quatResolution :
    Module.finrank (ZMod 2) (groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) 0)
      = 1 ∧ Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) 1) = 2 ∧
      Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) 2) = 2 ∧
      Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) 3) = 1 ∧
      Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup 4) (ZMod 2)) 5) = 2 ∧
      Nontrivial (groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) 1) := by
  have h2 := finrank_groupCohomology_quaternionGroup 2 ⟨1, rfl⟩ 1
  exact ⟨finrank_groupCohomology_quaternionGroup 2 ⟨1, rfl⟩ 0, h2,
    finrank_groupCohomology_quaternionGroup 2 ⟨1, rfl⟩ 2,
    finrank_groupCohomology_quaternionGroup 2 ⟨1, rfl⟩ 3,
    finrank_groupCohomology_quaternionGroup 4 ⟨2, rfl⟩ 5,
    Module.nontrivial_of_finrank_pos (R := ZMod 2) (by rw [h2]; decide)⟩

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuatResolution
