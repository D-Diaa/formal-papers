/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuatResolution

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Explicit Mod-`2` Cohomology Fusion Maps for Generalized Quaternion Groups

Computes the action of the two conjugacy classes of `Q_8` subgroups (`q8Incl₀`, `q8Incl₁`), the
outer twist `quatTwist` of `QuaternionGroup n`, and the Hurwitz `C_3`-automorphism `q8C3Aut` of
`Q_8` on `H^k(-; ZMod 2)` via explicit `4`-periodic chain maps over `QuatResolution`:

1. **Standard Inclusion `q8Incl₀ m : Q_8 →* Q_{8m}`**:
   explicit chain map `F_0 = [1]`, `F_1 = diag(T, 1)`, `F_2 = diag(1, T)`, `F_3 = [T]`
   (`T = ∑_{i < m} a^i`), acting on `H^{4q+1}` by `diag(m mod 2, 1)` and on `H^{4q+2}` by
   `diag(1, m mod 2)` (killing the first coordinate on `H^{4q+1}` and the second on `H^{4q+2}`
   when `m` is even, and acting as the identity when `m` is odd).
2. **Outer Twist `quatTwist n : Q_{4n} ≃* Q_{4n}` and Second Inclusion `q8Incl₁ m`**:
   `quatTwist` sends `a i ↦ a i`, `xa i ↦ xa (i - 1)`, acting by `[[1, 0], [1, 1]]` on `H^{4q+1}`
   and `[[1, 1], [0, 1]]` on `H^{4q+2}`. Together `q8Incl₀ m` and `q8Incl₁ m = quatTwist ∘ q8Incl₀`
   are jointly injective on `H^k(Q_{8m}; ZMod 2)` for every `k ≡ 1, 2 (mod 4)` and every `m ≥ 1`.
3. **Hurwitz `C_3`-Automorphism `q8C3Aut : Q_8 ≃* Q_8`**:
   cyclic permutation `a 1 ↦ xa 0 ↦ xa 3 ↦ a 1`, acting by `[[0, 1], [1, 1]]` on `H^{4q+1}(Q_8;
   ZMod 2)` and `H^{4q+2}(Q_8; ZMod 2)`, so it has no nonzero fixed points in those degrees.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press, 1956, Ch. XII, §7.
* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Section 9.
-/

public noncomputable section

open CategoryTheory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.FreeMatComplex
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuatResolution
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuatFusionMaps

/-! ### 1. Standard `Q_8` Inclusion `q8Incl₀` and Its Chain Map -/

private def zmod4Mul (m : ℕ) : ZMod 4 →+ ZMod (2 * (2 * m)) where
  toFun i := ((m * i.val : ℕ) : ZMod (2 * (2 * m)))
  map_zero' := by simp
  map_add' i j := by
    have h4m : ((4 * m : ℕ) : ZMod (2 * (2 * m))) = 0 := by
      rw [show 4 * m = 2 * (2 * m) by ring]; exact ZMod.natCast_self _
    have hmod : ∀ a b : ℕ, a < 4 → b < 4 →
        ((m * ((a + b) % 4) : ℕ) : ZMod (2 * (2 * m))) =
          ((m * a : ℕ) : ZMod (2 * (2 * m))) + ((m * b : ℕ) : ZMod (2 * (2 * m))) := by
      intro a b ha hb
      by_cases hlt : a + b < 4
      · rw [Nat.mod_eq_of_lt hlt, mul_add, Nat.cast_add]
      · have hsub : (a + b) % 4 = a + b - 4 := by omega
        have heq : m * (a + b - 4) + 4 * m = m * a + m * b := by
          have h1 : (a + b - 4) + 4 = a + b := by omega
          calc m * (a + b - 4) + 4 * m = m * ((a + b - 4) + 4) := by ring
            _ = m * (a + b) := by rw [h1]
            _ = m * a + m * b := mul_add m a b
        calc ((m * ((a + b) % 4) : ℕ) : ZMod (2 * (2 * m)))
            = ((m * (a + b - 4) : ℕ) : ZMod (2 * (2 * m))) +
                ((4 * m : ℕ) : ZMod (2 * (2 * m))) := by rw [hsub, h4m, add_zero]
          _ = ((m * (a + b - 4) + 4 * m : ℕ) : ZMod (2 * (2 * m))) := (Nat.cast_add _ _).symm
          _ = ((m * a + m * b : ℕ) : ZMod (2 * (2 * m))) := by rw [heq]
          _ = _ := Nat.cast_add _ _
    simpa [ZMod.val_add] using hmod i.val j.val i.val_lt j.val_lt

/-- Standard inclusion `Q_8 →* QuaternionGroup (2 * m)` sending `a i ↦ a (m * i)` and
`xa i ↦ xa (m * i)` (`\label{def:sct-qfm-incl0}`). -/
def q8Incl₀ (m : ℕ) : QuaternionGroup 2 →* QuaternionGroup (2 * m) where
  toFun
    | QuaternionGroup.a i => QuaternionGroup.a (zmod4Mul m i)
    | QuaternionGroup.xa i => QuaternionGroup.xa (zmod4Mul m i)
  map_one' := by
    change QuaternionGroup.a (zmod4Mul m 0) = QuaternionGroup.a 0
    rw [map_zero]
  map_mul' x y := by
    cases x with
    | a i =>
      cases y with
      | a j =>
        change QuaternionGroup.a (zmod4Mul m (i + j)) =
          QuaternionGroup.a (zmod4Mul m i) * QuaternionGroup.a (zmod4Mul m j)
        rw [QuaternionGroup.a_mul_a, map_add]
      | xa j =>
        change QuaternionGroup.xa (zmod4Mul m (j - i)) =
          QuaternionGroup.a (zmod4Mul m i) * QuaternionGroup.xa (zmod4Mul m j)
        rw [QuaternionGroup.a_mul_xa, map_sub]
    | xa i =>
      cases y with
      | a j =>
        change QuaternionGroup.xa (zmod4Mul m (i + j)) =
          QuaternionGroup.xa (zmod4Mul m i) * QuaternionGroup.a (zmod4Mul m j)
        rw [QuaternionGroup.xa_mul_a, map_add]
      | xa j =>
        change QuaternionGroup.a (zmod4Mul m (2 + j - i)) =
          QuaternionGroup.xa (zmod4Mul m i) * QuaternionGroup.xa (zmod4Mul m j)
        rw [QuaternionGroup.xa_mul_xa, map_sub, map_add]
        congr 1
        have h2 : zmod4Mul m 2 = ((2 * m : ℕ) : ZMod (2 * (2 * m))) := by
          change ((m * (2 : ZMod 4).val : ℕ) : ZMod (2 * (2 * m))) = _
          rw [show (2 : ZMod 4).val = 2 by decide, show m * 2 = 2 * m by ring]
        rw [h2]

theorem q8Incl₀_injective (m : ℕ) [NeZero m] : Function.Injective (q8Incl₀ m) := by
  have hmul_inj : Function.Injective (zmod4Mul m) := by
    intro i j hij
    have hv := congrArg ZMod.val hij
    simp only [zmod4Mul, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hv
    have hm : 0 < m := NeZero.pos m
    have hi : m * i.val < 2 * (2 * m) := by have := i.val_lt; nlinarith
    have hj : m * j.val < 2 * (2 * m) := by have := j.val_lt; nlinarith
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
    exact (ZMod.val_injective 4) (Nat.eq_of_mul_eq_mul_left hm hv)
  intro x y hxy
  cases x <;> cases y <;> simp only [q8Incl₀, MonoidHom.coe_mk, OneHom.coe_mk] at hxy
  · exact congrArg QuaternionGroup.a (hmul_inj (QuaternionGroup.a.inj hxy))
  · cases hxy
  · cases hxy
  · exact congrArg QuaternionGroup.xa (hmul_inj (QuaternionGroup.xa.inj hxy))

private lemma zmod4Mul_one (m : ℕ) : zmod4Mul m 1 = (m : ZMod (2 * (2 * m))) := by
  change ((m * (1 : ZMod 4).val : ℕ) : ZMod (2 * (2 * m))) = _
  rw [show (1 : ZMod 4).val = 1 by decide, mul_one]

private def qT (m : ℕ) : MonoidAlgebra (ZMod 2) (QuaternionGroup (2 * m)) :=
  ∑ i ∈ Finset.range m, maSingle (QuaternionGroup.a (i : ZMod (2 * (2 * m))))

private lemma qT_mul_qX_add_one (m : ℕ) [NeZero m] :
    qT m * (qX (2 * m) + 1) =
      maSingle (QuaternionGroup.a (m : ZMod (2 * (2 * m)))) + 1 := by
  rw [mul_add, mul_one]
  have hmul : qT m * qX (2 * m) =
      ∑ i ∈ Finset.range m, maSingle (QuaternionGroup.a ((i + 1 : ℕ) : ZMod (2 * (2 * m)))) := by
    rw [qT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [maSingle_a_mul_qX]; congr 2; push_cast; rfl
  rw [hmul, qT]
  rcases m with _ | r
  · exact absurd rfl (NeZero.ne 0)
  · rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero]
    have h0 := ma_add_self (∑ x ∈ Finset.range r,
      maSingle (QuaternionGroup.a ((x + 1 : ℕ) : ZMod (2 * (2 * (r + 1))))))
    calc _ = ((∑ x ∈ Finset.range r,
              maSingle (QuaternionGroup.a ((x + 1 : ℕ) : ZMod (2 * (2 * (r + 1)))))) +
            (∑ x ∈ Finset.range r,
              maSingle (QuaternionGroup.a ((x + 1 : ℕ) : ZMod (2 * (2 * (r + 1))))))) +
            (maSingle (QuaternionGroup.a (((r + 1 : ℕ) : ZMod (2 * (2 * (r + 1)))))) +
              maSingle (QuaternionGroup.a (0 : ZMod (2 * (2 * (r + 1)))))) := by abel
      _ = _ := by
            rw [h0, zero_add,
              show QuaternionGroup.a (0 : ZMod (2 * (2 * (r + 1)))) = 1 from rfl, maSingle_one]

private lemma q8Incl₀_map_qS_mul_qT (m : ℕ) :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m) (qS 2) * qT m = qS (2 * m) := by
  have hmX : MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m) (qX 2) =
      maSingle (QuaternionGroup.a (m : ZMod (2 * (2 * m)))) := by
    rw [mapDomain_qX]
    change maSingle (QuaternionGroup.a (zmod4Mul m 1)) = _
    rw [zmod4Mul_one]
  rw [qS_two, map_add, map_one, hmX, add_mul, one_mul, qT, Finset.mul_sum, qS_eq_sum,
    show 2 * m = m + m by omega, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [maSingle_mul, QuaternionGroup.a_mul_a]; congr 2; push_cast; rfl

private lemma q8Incl₀_map_qXY_mul_qT (m : ℕ) :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m) (qXY 2) * qT m =
      qT m * qXY (2 * m) := by
  have hmXY : MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m) (qXY 2) =
      maSingle (QuaternionGroup.xa (-(m : ZMod (2 * (2 * m))))) := by
    rw [mapDomain_qXY]
    change maSingle (QuaternionGroup.a (zmod4Mul m 1) * QuaternionGroup.xa (zmod4Mul m 0)) = _
    rw [QuaternionGroup.a_mul_xa, map_zero, zmod4Mul_one, zero_sub]
  rw [hmXY, qT, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_range_reflect
    (fun i ↦ maSingle (QuaternionGroup.a (i : ZMod (2 * (2 * m)))) * qXY (2 * m)) m]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [maSingle_mul, QuaternionGroup.xa_mul_a, maSingle_a_mul_qXY]
  congr 2
  have hcast : ((m - 1 - i : ℕ) : ZMod (2 * (2 * m))) + (1 : ZMod (2 * (2 * m))) +
      (i : ZMod (2 * (2 * m))) = (m : ZMod (2 * (2 * m))) := by
    have hnat : ((m - 1 - i + 1 + i : ℕ) : ZMod (2 * (2 * m))) = (m : ZMod (2 * (2 * m))) :=
      congrArg Nat.cast (by omega)
    simpa [Nat.cast_add] using hnat
  calc -(m : ZMod (2 * (2 * m))) + (i : ZMod (2 * (2 * m)))
      = -(((m - 1 - i : ℕ) : ZMod (2 * (2 * m))) + 1 + i) + i := by rw [hcast]
    _ = 0 - 1 - ((m - 1 - i : ℕ) : ZMod (2 * (2 * m))) := by ring

private lemma q8Incl₀_map_qNorm_mul_qT (m : ℕ) [NeZero m] :
    MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m) (qNorm 2) * qT m =
      qNorm (2 * m) := by
  have _ : NeZero (2 * m) := ⟨(Nat.mul_pos (by omega) (NeZero.pos m)).ne'⟩
  have _ : NeZero (2 * (2 * m)) := ⟨(Nat.mul_pos (by omega) (NeZero.pos (2 * m))).ne'⟩
  rw [mapDomain_qNorm, qT, Finset.sum_mul, qNorm_eq_sum]
  simp only [Finset.mul_sum, maSingle_mul]
  let e : QuaternionGroup 2 × Fin m ≃ QuaternionGroup (2 * m) :=
    Equiv.ofBijective (fun p ↦ q8Incl₀ m p.1 * QuaternionGroup.a (p.2.1 : ZMod (2 * (2 * m))))
      ⟨fun ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ h ↦ by
        have hlt : ∀ (r : ZMod 4) (i : Fin m), m * r.val + i.1 < 2 * (2 * m) := fun r i ↦ by
          have := r.val_lt; have := i.isLt; nlinarith
        have hdiv : ∀ (r₁ r₂ : ZMod 4) (i₁ i₂ : Fin m),
            zmod4Mul m r₁ + (i₁.1 : ZMod (2 * (2 * m))) =
              zmod4Mul m r₂ + (i₂.1 : ZMod (2 * (2 * m))) → r₁ = r₂ ∧ i₁ = i₂ := by
          intro r₁ r₂ j₁ j₂ heq
          simp only [zmod4Mul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← Nat.cast_add] at heq
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (hlt r₁ j₁), ZMod.val_natCast_of_lt (hlt r₂ j₂)] at hv
          have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
          have hq : r₁.val = r₂.val := by
            have := congrArg (· / m) hv
            rwa [Nat.mul_add_div (NeZero.pos m), Nat.mul_add_div (NeZero.pos m),
              Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂, add_zero, add_zero] at this
          exact ⟨(ZMod.val_injective 4) hq, Fin.ext (by nlinarith)⟩
        cases x₁ with
        | a r₁ =>
          cases x₂ with
          | a r₂ =>
            simp only [q8Incl₀, MonoidHom.coe_mk, OneHom.coe_mk, QuaternionGroup.a_mul_a] at h
            obtain ⟨hr, hi⟩ := hdiv r₁ r₂ i₁ i₂ (QuaternionGroup.a.inj h)
            exact Prod.ext (congrArg QuaternionGroup.a hr) hi
          | xa r₂ =>
            simp only [q8Incl₀, MonoidHom.coe_mk, OneHom.coe_mk,
              QuaternionGroup.a_mul_a, QuaternionGroup.xa_mul_a] at h
            cases h
        | xa r₁ =>
          cases x₂ with
          | a r₂ =>
            simp only [q8Incl₀, MonoidHom.coe_mk, OneHom.coe_mk,
              QuaternionGroup.a_mul_a, QuaternionGroup.xa_mul_a] at h
            cases h
          | xa r₂ =>
            simp only [q8Incl₀, MonoidHom.coe_mk, OneHom.coe_mk, QuaternionGroup.xa_mul_a] at h
            obtain ⟨hr, hi⟩ := hdiv r₁ r₂ i₁ i₂ (QuaternionGroup.xa.inj h)
            exact Prod.ext (congrArg QuaternionGroup.xa hr) hi,
       fun g ↦ by
        have hdecomp : ∀ t : ZMod (2 * (2 * m)),
            ∃ (r : ZMod 4) (i : Fin m), zmod4Mul m r + (i.1 : ZMod (2 * (2 * m))) = t := by
          intro t
          have ht : t.val < 2 * (2 * m) := t.val_lt
          have hq : t.val / m < 4 := by
            rw [Nat.div_lt_iff_lt_mul (NeZero.pos m)]; omega
          refine ⟨(t.val / m : ℕ), ⟨t.val % m, Nat.mod_lt _ (NeZero.pos m)⟩, ?_⟩
          simp only [zmod4Mul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← Nat.cast_add]
          rw [ZMod.val_natCast_of_lt hq, Nat.div_add_mod, ZMod.natCast_zmod_val]
        cases g with
        | a t =>
          obtain ⟨r, i, ht⟩ := hdecomp t
          exact ⟨⟨QuaternionGroup.a r, i⟩, by
            simp only [q8Incl₀, MonoidHom.coe_mk, OneHom.coe_mk, QuaternionGroup.a_mul_a, ht]⟩
        | xa t =>
          obtain ⟨r, i, ht⟩ := hdecomp t
          exact ⟨⟨QuaternionGroup.xa r, i⟩, by
            simp only [q8Incl₀, MonoidHom.coe_mk, OneHom.coe_mk, QuaternionGroup.xa_mul_a, ht]⟩⟩
  rw [← Fintype.sum_equiv e (fun p ↦ maSingle (e p)) (fun g ↦ maSingle g) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ maSingle (q8Incl₀ m g *
    QuaternionGroup.a (i : ZMod (2 * (2 * m))))) m]
  rfl

private def q8Incl₀Mat (m : ℕ) (k : ℕ) :
    Fin (qRank k) → Fin (qRank k) → MonoidAlgebra (ZMod 2) (QuaternionGroup (2 * m)) :=
  match k % 4 with
  | 0 => fun _ _ ↦ 1
  | 1 => fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then qT m else if i.1 = 1 ∧ j.1 = 1 then 1 else 0
  | 2 => fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 1 then qT m else 0
  | _ => fun _ _ ↦ qT m

private lemma mod4_cases {P : Prop} (k : ℕ)
    (h0 : k % 4 = 0 → P) (h1 : k % 4 = 1 → P) (h2 : k % 4 = 2 → P) (h3 : k % 4 = 3 → P) : P := by
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · exact h0 h
  · exact h1 h
  · exact h2 h
  · exact h3 h

private lemma q8Incl₀Mat_comm (m : ℕ) [NeZero m] (k : ℕ)
    (i : Fin (qRank (k + 1))) (l : Fin (qRank k)) :
    ∑ j : Fin (qRank k),
        MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m) (quatMat 2 k i j) *
          q8Incl₀Mat m k j l =
      ∑ j : Fin (qRank (k + 1)), q8Incl₀Mat m (k + 1) i j * quatMat (2 * m) k j l := by
  have _ : NeZero (2 * m) := ⟨(Nat.mul_pos (by omega) (NeZero.pos m)).ne'⟩
  have hmX : MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m) (qX 2 + 1) =
      qT m * (qX (2 * m) + 1) := by
    rw [map_add, map_one, mapDomain_qX, qT_mul_qX_add_one]
    change maSingle (QuaternionGroup.a (zmod4Mul m 1)) + 1 = _
    rw [zmod4Mul_one]
  have hmY : MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m) (qY 2 + 1) =
      qY (2 * m) + 1 := by
    rw [map_add, map_one, mapDomain_qY]
    change maSingle (QuaternionGroup.xa (zmod4Mul m 0)) + 1 = _
    rw [map_zero]; rfl
  have hmXY : MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m) (qXY 2 + 1) * qT m =
      qT m * (qXY (2 * m) + 1) := by
    rw [map_add, map_one, add_mul, mul_add, one_mul, mul_one, q8Incl₀_map_qXY_mul_qT]
  refine mod4_cases k (fun h0 ↦ ?_) (fun h1 ↦ ?_) (fun h2 ↦ ?_) (fun h3 ↦ ?_)
  · have h1' : (k + 1) % 4 = 1 := by omega
    have hrk : qRank k = 1 := qRank_of_mod4_zero h0
    have hr1 : qRank (k + 1) = 2 := qRank_of_mod4_one h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 1 ↦
        MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m)
          (quatMat 2 k i (finCongr hrk.symm j)) * q8Incl₀Mat m k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 2 ↦
        q8Incl₀Mat m (k + 1) i (finCongr hr1.symm j) * quatMat (2 * m) k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    simp only [quatMat_of_mod4_zero _ h0, q8Incl₀Mat, h0, h1', finCongr_apply, Fin.val_cast,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.isLt; omega
    rcases hi with hi0 | hi1
    · simp only [hi0, ↓reduceIte, zero_ne_one, and_false, and_true, mul_one, zero_mul, add_zero,
        hmX]
    · simp only [hi1, one_ne_zero, zero_ne_one, ↓reduceIte, and_false, and_true, mul_one, zero_mul,
        zero_add, one_mul, hmY]
  · have h1' : (k + 1) % 4 = 2 := by omega
    have hrk : qRank k = 2 := qRank_of_mod4_one h1
    have hr1 : qRank (k + 1) = 2 := qRank_of_mod4_two h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
        MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m)
          (quatMat 2 k i (finCongr hrk.symm j)) * q8Incl₀Mat m k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 2 ↦
        q8Incl₀Mat m (k + 1) i (finCongr hr1.symm j) * quatMat (2 * m) k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    simp only [quatMat_of_mod4_one _ h1, q8Incl₀Mat, h1, h1', finCongr_apply, Fin.val_cast,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.isLt; omega
    have hl : l.1 = 0 ∨ l.1 = 1 := by have := l.isLt; omega
    rcases hi with hi0 | hi1 <;> rcases hl with hl0 | hl1
    · simp only [hi0, hl0, ↓reduceIte, zero_ne_one, and_false, and_true, mul_zero, zero_mul,
        add_zero, one_mul, q8Incl₀_map_qS_mul_qT]
    · simp only [hi0, hl1, one_ne_zero, zero_ne_one, ↓reduceIte, and_false, and_true, mul_zero,
        zero_mul, zero_add, add_zero, mul_one, one_mul, hmY]
    · simp only [hi1, hl0, one_ne_zero, zero_ne_one, ↓reduceIte, and_false, and_true, mul_zero,
        zero_mul, zero_add, add_zero, hmXY]
    · simp only [hi1, hl1, one_ne_zero, zero_ne_one, ↓reduceIte, and_false, and_true, mul_zero,
        zero_mul, zero_add, mul_one, hmX]
  · have h1' : (k + 1) % 4 = 3 := by omega
    have hrk : qRank k = 2 := qRank_of_mod4_two h2
    have hr1 : qRank (k + 1) = 1 := qRank_of_mod4_three h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
        MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m)
          (quatMat 2 k i (finCongr hrk.symm j)) * q8Incl₀Mat m k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 1 ↦
        q8Incl₀Mat m (k + 1) i (finCongr hr1.symm j) * quatMat (2 * m) k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    simp only [quatMat_of_mod4_two _ h2, q8Incl₀Mat, h2, h1', finCongr_apply, Fin.val_cast,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have hl : l.1 = 0 ∨ l.1 = 1 := by have := l.isLt; omega
    rcases hl with hl0 | hl1
    · simp only [hl0, ↓reduceIte, zero_ne_one, and_false, and_true, mul_one, mul_zero, add_zero,
        hmX]
    · simp only [hl1, one_ne_zero, zero_ne_one, ↓reduceIte, and_false, and_true, mul_zero,
        zero_add, hmXY]
  · have h1' : (k + 1) % 4 = 0 := by omega
    have hrk : qRank k = 1 := qRank_of_mod4_three h3
    have hr1 : qRank (k + 1) = 1 := qRank_of_mod4_zero h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 1 ↦
        MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (q8Incl₀ m)
          (quatMat 2 k i (finCongr hrk.symm j)) * q8Incl₀Mat m k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 1 ↦
        q8Incl₀Mat m (k + 1) i (finCongr hr1.symm j) * quatMat (2 * m) k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    simp only [quatMat_of_mod4_three _ h3, q8Incl₀Mat, h3, h1', one_mul, q8Incl₀_map_qNorm_mul_qT]

private lemma quatCohomEquiv_map_q8Incl₀ (m : ℕ) [NeZero m] [NeZero (2 * m)] (k : ℕ)
    (z : groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2)) k)
    (i : Fin (qRank k)) :
    quatCohomEquiv 2 (show Even 2 from ⟨1, rfl⟩) k
        (groupCohomology.map (q8Incl₀ m)
          (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k z) i =
      ∑ j : Fin (qRank k),
        maAug (q8Incl₀Mat m k i j) *
          quatCohomEquiv (2 * m) (show Even (2 * m) from ⟨m, by omega⟩) k z j :=
  quatCohomEquiv_map_of_chainMat (show Even 2 from ⟨1, rfl⟩) (show Even (2 * m) from ⟨m, by omega⟩)
    (q8Incl₀ m) (q8Incl₀Mat m) (q8Incl₀Mat_comm m) (by simp [q8Incl₀Mat]) k z i

/-! ### 2. Outer Twist `quatTwist` and Second `Q_8` Inclusion `q8Incl₁` -/

/-- Outer automorphism `quatTwist n : Q_{4n} ≃* Q_{4n}` sending `a i ↦ a i`, `xa i ↦ xa (i - 1)`
(`\label{def:sct-qfm-twist}`). -/
def quatTwist (n : ℕ) : QuaternionGroup n ≃* QuaternionGroup n where
  toFun
    | QuaternionGroup.a i => QuaternionGroup.a i
    | QuaternionGroup.xa i => QuaternionGroup.xa (i - 1)
  invFun
    | QuaternionGroup.a i => QuaternionGroup.a i
    | QuaternionGroup.xa i => QuaternionGroup.xa (i + 1)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_mul' x y := by
    cases x <;> cases y
    · rfl
    · change QuaternionGroup.xa (_ - _ - 1) = QuaternionGroup.xa (_ - 1 - _)
      congr 1; ring
    · change QuaternionGroup.xa (_ + _ - 1) = QuaternionGroup.xa (_ - 1 + _)
      congr 1; ring
    · change QuaternionGroup.a (_ + _ - _) = QuaternionGroup.a (_ + (_ - 1) - (_ - 1))
      congr 1; ring

/-- Second `Q_8` conjugacy-class inclusion `q8Incl₁ m = quatTwist (2 * m) ∘ q8Incl₀ m`
(`\label{def:sct-qfm-incl1}`). -/
def q8Incl₁ (m : ℕ) : QuaternionGroup 2 →* QuaternionGroup (2 * m) :=
  (quatTwist (2 * m)).toMonoidHom.comp (q8Incl₀ m)

private def quatTwistMat (n : ℕ) (k : ℕ) :
    Fin (qRank k) → Fin (qRank k) → MonoidAlgebra (ZMod 2) (QuaternionGroup n) :=
  match k % 4 with
  | 0 => fun _ _ ↦ 1
  | 1 => fun i j ↦ if i.1 = 0 then (if j.1 = 0 then 1 else 0) else (if j.1 = 0 then 1 else qX n)
  | 2 => fun i j ↦ if i.1 = 0 then 1 else (if j.1 = 0 then 0 else qX n)
  | _ => fun _ _ ↦ 1

private lemma quatTwistMat_comm (n : ℕ) [NeZero n] (k : ℕ)
    (i : Fin (qRank (k + 1))) (l : Fin (qRank k)) :
    ∑ j : Fin (qRank k),
        MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (quatTwist n).toMonoidHom
          (quatMat n k i j) * quatTwistMat n k j l =
      ∑ j : Fin (qRank (k + 1)), quatTwistMat n (k + 1) i j * quatMat n k j l := by
  let τ := MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) (quatTwist n).toMonoidHom
  have hτX : τ (qX n) = qX n := by rw [mapDomain_qX]; rfl
  have hτY : τ (qY n) = qXY n := by
    rw [mapDomain_qY]
    change maSingle (QuaternionGroup.xa (0 - 1)) =
      maSingle (QuaternionGroup.a 1 * QuaternionGroup.xa 0)
    rw [QuaternionGroup.a_mul_xa]
  have hτXY : τ (qXY n) = qX n * qXY n := by
    rw [mapDomain_qXY, ← qX_mul_qY, ← mul_assoc]
    change maSingle (QuaternionGroup.a 1 * QuaternionGroup.xa (0 - 1)) =
      maSingle (QuaternionGroup.a 1) * maSingle (QuaternionGroup.a 1) *
        maSingle (QuaternionGroup.xa 0)
    rw [maSingle_mul, maSingle_mul, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa,
      QuaternionGroup.a_mul_xa]; congr 2; ring
  have hτS : τ (qS n) = qS n := by rw [mapDomain_qS, qS_eq_sum]; rfl
  have hτN : τ (qNorm n) = qNorm n := by
    rw [mapDomain_qNorm, qNorm_eq_sum]
    exact Fintype.sum_equiv (quatTwist n).toEquiv _ _ fun _ ↦ rfl
  refine mod4_cases k (fun h0 ↦ ?_) (fun h1 ↦ ?_) (fun h2 ↦ ?_) (fun h3 ↦ ?_)
  · have h1' : (k + 1) % 4 = 1 := by omega
    have hrk : qRank k = 1 := qRank_of_mod4_zero h0
    have hr1 : qRank (k + 1) = 2 := qRank_of_mod4_one h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 1 ↦
        τ (quatMat n k i (finCongr hrk.symm j)) * quatTwistMat n k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 2 ↦
        quatTwistMat n (k + 1) i (finCongr hr1.symm j) * quatMat n k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    simp only [quatMat_of_mod4_zero _ h0, quatTwistMat, h0, h1', finCongr_apply, Fin.val_cast,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.isLt; omega
    rcases hi with hi0 | hi1
    · simp only [hi0, ↓reduceIte, map_add, map_one, hτX, mul_one, one_mul, zero_mul, add_zero]
    · simp only [hi1, one_ne_zero, ↓reduceIte, map_add, map_one, hτY, mul_one, one_mul,
        mul_add, qX_mul_qY]
      calc qXY n + 1 = (qX n + qX n) + (qXY n + 1) := by rw [ma_add_self, zero_add]
        _ = _ := by abel
  · have h1' : (k + 1) % 4 = 2 := by omega
    have hrk : qRank k = 2 := qRank_of_mod4_one h1
    have hr1 : qRank (k + 1) = 2 := qRank_of_mod4_two h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
        τ (quatMat n k i (finCongr hrk.symm j)) * quatTwistMat n k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 2 ↦
        quatTwistMat n (k + 1) i (finCongr hr1.symm j) * quatMat n k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    simp only [quatMat_of_mod4_one _ h1, quatTwistMat, h1, h1', finCongr_apply, Fin.val_cast,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.isLt; omega
    have hl : l.1 = 0 ∨ l.1 = 1 := by have := l.isLt; omega
    rcases hi with hi0 | hi1 <;> rcases hl with hl0 | hl1
    · simp only [hi0, hl0, ↓reduceIte, mul_one, one_mul, map_add, map_one, hτS, hτY]
    · simp only [hi0, hl1, one_ne_zero, ↓reduceIte, mul_zero, zero_add, one_mul, map_add, map_one,
        hτY, add_mul, one_mul, qXY_mul_qX]
      calc qY n + qX n = (qY n + qX n) + (1 + 1) := by rw [ma_add_self, add_zero]
        _ = _ := by abel
    · simp only [hi1, hl0, one_ne_zero, ↓reduceIte, zero_mul, zero_add, mul_one, map_add, map_one,
        hτXY, hτX, mul_add]
      calc qX n * qXY n + 1 + (qX n + 1) = qX n * qXY n + qX n + (1 + 1) := by abel
        _ = _ := by rw [ma_add_self, add_zero]
    · simp only [hi1, hl1, one_ne_zero, ↓reduceIte, mul_zero, zero_mul, zero_add, map_add, map_one,
        hτX, add_mul, mul_add, one_mul, mul_one]
  · have h1' : (k + 1) % 4 = 3 := by omega
    have hrk : qRank k = 2 := qRank_of_mod4_two h2
    have hr1 : qRank (k + 1) = 1 := qRank_of_mod4_three h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
        τ (quatMat n k i (finCongr hrk.symm j)) * quatTwistMat n k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 1 ↦
        quatTwistMat n (k + 1) i (finCongr hr1.symm j) * quatMat n k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    simp only [quatMat_of_mod4_two _ h2, quatTwistMat, h2, h1', finCongr_apply, Fin.val_cast,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have hl : l.1 = 0 ∨ l.1 = 1 := by have := l.isLt; omega
    rcases hl with hl0 | hl1
    · simp only [hl0, ↓reduceIte, mul_one, mul_zero, add_zero, one_mul, map_add, map_one, hτX]
    · simp only [hl1, one_ne_zero, ↓reduceIte, mul_one, one_mul, map_add, map_one, hτX, hτXY,
        add_mul, mul_assoc, qXY_mul_qX, qX_mul_qY]
      calc qX n + 1 + (qXY n + qX n) = (qX n + qX n) + (qXY n + 1) := by abel
        _ = _ := by rw [ma_add_self, zero_add]
  · have h1' : (k + 1) % 4 = 0 := by omega
    have hrk : qRank k = 1 := qRank_of_mod4_three h3
    have hr1 : qRank (k + 1) = 1 := qRank_of_mod4_zero h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 1 ↦
        τ (quatMat n k i (finCongr hrk.symm j)) * quatTwistMat n k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 1 ↦
        quatTwistMat n (k + 1) i (finCongr hr1.symm j) * quatMat n k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    simp only [quatMat_of_mod4_three _ h3, quatTwistMat, h3, h1', mul_one, one_mul, hτN]

theorem q8Incl₁_injective (m : ℕ) [NeZero m] : Function.Injective (q8Incl₁ m) :=
  (quatTwist (2 * m)).injective.comp (q8Incl₀_injective m)

/-- Injectivity of `q8Incl₀ m` on `H^k(QuaternionGroup (2 * m); ZMod 2)` for `k ≡ 0 (mod 4)`
and every `m ≥ 1`. -/
theorem eq_zero_of_map_q8Incl₀_eq_zero_of_mod4_zero (m : ℕ) [NeZero m] (k : ℕ)
    (hk : k % 4 = 0)
    (z : groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2)) k)
    (h0 : groupCohomology.map (q8Incl₀ m)
      (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k z = 0) : z = 0 := by
  have _ : NeZero (2 * m) := ⟨(Nat.mul_pos (by omega) (NeZero.pos m)).ne'⟩
  have hev : Even (2 * m) := ⟨m, by omega⟩
  let v := quatCohomEquiv (2 * m) hev k z
  have hrk : qRank k = 1 := qRank_of_mod4_zero hk
  have hc0 : (finCongr hrk.symm) 0 = ⟨0, by omega⟩ := Fin.ext rfl
  have hv0 : v ⟨0, by omega⟩ = 0 := by
    have hi := quatCohomEquiv_map_q8Incl₀ m k z ⟨0, by omega⟩
    rw [h0, map_zero] at hi
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 1 ↦
        maAug (q8Incl₀Mat m k ⟨0, by omega⟩ (finCongr hrk.symm j)) *
          v (finCongr hrk.symm j))
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one, hc0] at hi
    simpa [q8Incl₀Mat, hk] using hi.symm
  apply (quatCohomEquiv (2 * m) hev k).injective
  rw [map_zero]; funext r
  rw [show r = ⟨0, by omega⟩ from Fin.ext (by have := r.isLt; omega)]
  exact hv0

/-- Joint injectivity of `q8Incl₀ m` and `q8Incl₁ m` on `H^k(QuaternionGroup (2 * m); ZMod 2)`
for all `k ≡ 1, 2 (mod 4)` and every `m ≥ 1` (`\label{thm:sct-qfm-joint-inj}`). -/
theorem eq_zero_of_map_q8Incl₀_and_q8Incl₁_eq_zero (m : ℕ) [NeZero m] (k : ℕ)
    (hk : k % 4 = 1 ∨ k % 4 = 2)
    (z : groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2)) k)
    (h0 : groupCohomology.map (q8Incl₀ m)
      (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k z = 0)
    (h1 : groupCohomology.map (q8Incl₁ m)
      (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k z = 0) : z = 0 := by
  have _ : NeZero (2 * m) := ⟨(Nat.mul_pos (by omega) (NeZero.pos m)).ne'⟩
  have hev : Even (2 * m) := ⟨m, by omega⟩
  have h1' : groupCohomology.map (q8Incl₀ m)
      (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k
      (groupCohomology.map (quatTwist (2 * m)).toMonoidHom
        (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2))) k z) = 0 := by
    let φ₁ : Rep.res (quatTwist (2 * m)).toMonoidHom
        (Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2)) ⟶
        Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2) :=
      𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2))
    let φ₂ : Rep.res (q8Incl₀ m)
        (Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2)) ⟶
        Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2) :=
      𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))
    have hcomp := groupCohomology.map_comp (quatTwist (2 * m)).toMonoidHom (q8Incl₀ m) φ₁ φ₂ k
    have hid : Rep.resMap (q8Incl₀ m) φ₁ ≫ φ₂ =
        𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) := by
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
      apply LinearMap.ext; intro x; rfl
    rw [hid] at hcomp
    have hcomp' := congrArg (fun φ ↦ φ z) hcomp
    exact hcomp'.symm.trans h1
  let v := quatCohomEquiv (2 * m) hev k z
  let zτ := groupCohomology.map (quatTwist (2 * m)).toMonoidHom
    (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2))) k z
  let w := quatCohomEquiv (2 * m) hev k zτ
  have hw : ∀ i : Fin (qRank k),
      w i = ∑ j : Fin (qRank k), maAug (quatTwistMat (2 * m) k i j) * v j := fun i ↦
    quatCohomEquiv_map_of_chainMat hev hev (quatTwist (2 * m)).toMonoidHom
      (quatTwistMat (2 * m)) (quatTwistMat_comm (2 * m)) (by simp [quatTwistMat]) k z i
  have hrk : qRank k = 2 := hk.elim qRank_of_mod4_one qRank_of_mod4_two
  have hc0 : (finCongr hrk.symm) 0 = ⟨0, by omega⟩ := Fin.ext rfl
  have hc1 : (finCongr hrk.symm) 1 = ⟨1, by omega⟩ := Fin.ext rfl
  apply (quatCohomEquiv (2 * m) hev k).injective
  rw [map_zero]; funext r
  rcases hk with hk1 | hk2
  · have hv1 : v ⟨1, by omega⟩ = 0 := by
      have hi := quatCohomEquiv_map_q8Incl₀ m k z ⟨1, by omega⟩
      rw [h0, map_zero] at hi
      rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
          maAug (q8Incl₀Mat m k ⟨1, by omega⟩ (finCongr hrk.symm j)) *
            v (finCongr hrk.symm j))
        (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
        Fin.sum_univ_two, hc0, hc1] at hi
      simpa [q8Incl₀Mat, hk1] using hi.symm
    have hw1 : w ⟨1, by omega⟩ = 0 := by
      have hi := quatCohomEquiv_map_q8Incl₀ m k zτ ⟨1, by omega⟩
      rw [h1', map_zero] at hi
      rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
          maAug (q8Incl₀Mat m k ⟨1, by omega⟩ (finCongr hrk.symm j)) *
            w (finCongr hrk.symm j))
        (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
        Fin.sum_univ_two, hc0, hc1] at hi
      simpa [q8Incl₀Mat, hk1] using hi.symm
    have hw1_eval := hw ⟨1, by omega⟩
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
        maAug (quatTwistMat (2 * m) k ⟨1, by omega⟩ (finCongr hrk.symm j)) *
          v (finCongr hrk.symm j))
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two, hc0, hc1] at hw1_eval
    simp only [quatTwistMat, hk1, maAug_qX, map_one, one_mul, one_ne_zero,
      ↓reduceIte, hw1, hv1, add_zero] at hw1_eval
    have hr : r.1 = 0 ∨ r.1 = 1 := by have := r.isLt; omega
    rcases hr with hr0 | hr1'
    · rw [show r = ⟨0, by omega⟩ from Fin.ext hr0]; exact hw1_eval.symm
    · rw [show r = ⟨1, by omega⟩ from Fin.ext hr1']; exact hv1
  · have hv0 : v ⟨0, by omega⟩ = 0 := by
      have hi := quatCohomEquiv_map_q8Incl₀ m k z ⟨0, by omega⟩
      rw [h0, map_zero] at hi
      rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
          maAug (q8Incl₀Mat m k ⟨0, by omega⟩ (finCongr hrk.symm j)) *
            v (finCongr hrk.symm j))
        (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
        Fin.sum_univ_two, hc0, hc1] at hi
      simpa [q8Incl₀Mat, hk2] using hi.symm
    have hw0 : w ⟨0, by omega⟩ = 0 := by
      have hi := quatCohomEquiv_map_q8Incl₀ m k zτ ⟨0, by omega⟩
      rw [h1', map_zero] at hi
      rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
          maAug (q8Incl₀Mat m k ⟨0, by omega⟩ (finCongr hrk.symm j)) *
            w (finCongr hrk.symm j))
        (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
        Fin.sum_univ_two, hc0, hc1] at hi
      simpa [q8Incl₀Mat, hk2] using hi.symm
    have hw0_eval := hw ⟨0, by omega⟩
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
        maAug (quatTwistMat (2 * m) k ⟨0, by omega⟩ (finCongr hrk.symm j)) *
          v (finCongr hrk.symm j))
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two, hc0, hc1] at hw0_eval
    simp only [quatTwistMat, hk2, map_one, one_mul, ↓reduceIte, hw0, hv0, zero_add] at hw0_eval
    have hr : r.1 = 0 ∨ r.1 = 1 := by have := r.isLt; omega
    rcases hr with hr0 | hr1'
    · rw [show r = ⟨0, by omega⟩ from Fin.ext hr0]; exact hv0
    · rw [show r = ⟨1, by omega⟩ from Fin.ext hr1']; exact hw0_eval.symm

/-! ### 3. Hurwitz `C_3`-Automorphism `q8C3Aut` of `Q_8` -/

private def q8C3Fun : QuaternionGroup 2 → QuaternionGroup 2
  | QuaternionGroup.a 0 => QuaternionGroup.a 0
  | QuaternionGroup.a 1 => QuaternionGroup.xa 0
  | QuaternionGroup.a 2 => QuaternionGroup.a 2
  | QuaternionGroup.a 3 => QuaternionGroup.xa 2
  | QuaternionGroup.xa 0 => QuaternionGroup.xa 3
  | QuaternionGroup.xa 1 => QuaternionGroup.a 3
  | QuaternionGroup.xa 2 => QuaternionGroup.xa 1
  | QuaternionGroup.xa 3 => QuaternionGroup.a 1

private def q8C3InvFun : QuaternionGroup 2 → QuaternionGroup 2 :=
  fun x ↦ q8C3Fun (q8C3Fun x)

/-- Hurwitz `C_3`-automorphism of `Q_8 = QuaternionGroup 2`, cyclically permuting
`a 1 ↦ xa 0 ↦ xa 3 ↦ a 1` (`\label{def:sct-qfm-c3}`). -/
def q8C3Aut : QuaternionGroup 2 ≃* QuaternionGroup 2 where
  toFun := q8C3Fun
  invFun := q8C3InvFun
  left_inv x := by cases x with | a i => fin_cases i <;> decide | xa i => fin_cases i <;> decide
  right_inv x := by cases x with | a i => fin_cases i <;> decide | xa i => fin_cases i <;> decide
  map_mul' x y := by
    cases x with
    | a i =>
      cases y with
      | a j => fin_cases i <;> fin_cases j <;> decide
      | xa j => fin_cases i <;> fin_cases j <;> decide
    | xa i =>
      cases y with
      | a j => fin_cases i <;> fin_cases j <;> decide
      | xa j => fin_cases i <;> fin_cases j <;> decide

@[simp] theorem q8C3Aut_a_one : q8C3Aut (QuaternionGroup.a 1) = QuaternionGroup.xa 0 := by
  simp [q8C3Aut, q8C3Fun]

@[simp] theorem q8C3Aut_xa_zero : q8C3Aut (QuaternionGroup.xa 0) = QuaternionGroup.xa 3 := by
  simp [q8C3Aut, q8C3Fun]

private def q8C3Mat (k : ℕ) :
    Fin (qRank k) → Fin (qRank k) → MonoidAlgebra (ZMod 2) (QuaternionGroup 2) :=
  match k % 4 with
  | 0 => fun _ _ ↦ 1
  | 1 => fun i j ↦ if i.1 = 0 then (if j.1 = 0 then 0 else 1) else (if j.1 = 0 then 1 else qX 2)
  | 2 => fun i j ↦ if i.1 = 0 then (if j.1 = 0 then 0 else 1) else (if j.1 = 0 then 1 else qY 2)
  | _ => fun _ _ ↦ 1

private lemma q8C3Mat_comm (k : ℕ) (i : Fin (qRank (k + 1))) (l : Fin (qRank k)) :
    ∑ j : Fin (qRank k),
        MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) q8C3Aut.toMonoidHom
          (quatMat 2 k i j) * q8C3Mat k j l =
      ∑ j : Fin (qRank (k + 1)), q8C3Mat (k + 1) i j * quatMat 2 k j l := by
  let σ := MonoidAlgebra.mapDomainAlgHom (ZMod 2) (ZMod 2) q8C3Aut.toMonoidHom
  have hσX : σ (qX 2) = qY 2 := by rw [mapDomain_qX]; rfl
  have hσY : σ (qY 2) = qXY 2 := by rw [mapDomain_qY]; rfl
  have hσXY : σ (qXY 2) = qX 2 := by rw [mapDomain_qXY]; rfl
  have hσS : σ (qS 2) = 1 + qY 2 := by rw [qS_two, map_add, map_one, hσX]
  have hσN : σ (qNorm 2) = qNorm 2 := by
    rw [mapDomain_qNorm, qNorm_eq_sum]
    exact Fintype.sum_equiv q8C3Aut.toEquiv _ _ fun _ ↦ rfl
  have hY_XY : qY 2 * qXY 2 = qX 2 := qY_mul_qXY_two
  refine mod4_cases k (fun h0 ↦ ?_) (fun h1 ↦ ?_) (fun h2 ↦ ?_) (fun h3 ↦ ?_)
  · have h1' : (k + 1) % 4 = 1 := by omega
    have hrk : qRank k = 1 := qRank_of_mod4_zero h0
    have hr1 : qRank (k + 1) = 2 := qRank_of_mod4_one h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 1 ↦
        σ (quatMat 2 k i (finCongr hrk.symm j)) * q8C3Mat k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 2 ↦
        q8C3Mat (k + 1) i (finCongr hr1.symm j) * quatMat 2 k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    simp only [quatMat_of_mod4_zero _ h0, q8C3Mat, h0, h1', finCongr_apply, Fin.val_cast,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.isLt; omega
    rcases hi with hi0 | hi1
    · simp only [hi0, ↓reduceIte, map_add, map_one, hσX, mul_one, zero_mul, zero_add, one_mul]
    · simp only [hi1, one_ne_zero, ↓reduceIte, map_add, map_one, hσY, mul_one, one_mul,
        mul_add, qX_mul_qY]
      calc qXY 2 + 1 = (qX 2 + qX 2) + (qXY 2 + 1) := by rw [ma_add_self, zero_add]
        _ = _ := by abel
  · have h1' : (k + 1) % 4 = 2 := by omega
    have hrk : qRank k = 2 := qRank_of_mod4_one h1
    have hr1 : qRank (k + 1) = 2 := qRank_of_mod4_two h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
        σ (quatMat 2 k i (finCongr hrk.symm j)) * q8C3Mat k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 2 ↦
        q8C3Mat (k + 1) i (finCongr hr1.symm j) * quatMat 2 k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    simp only [quatMat_of_mod4_one _ h1, q8C3Mat, h1, h1', finCongr_apply, Fin.val_cast,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.isLt; omega
    have hl : l.1 = 0 ∨ l.1 = 1 := by have := l.isLt; omega
    rcases hi with hi0 | hi1 <;> rcases hl with hl0 | hl1
    · simp only [hi0, hl0, ↓reduceIte, mul_zero, zero_mul, zero_add, mul_one, one_mul,
        map_add, map_one, hσY]
    · simp only [hi0, hl1, one_ne_zero, ↓reduceIte, zero_mul, zero_add, mul_one, one_mul,
        map_add, map_one, hσS, hσY, add_mul, qXY_mul_qX]
      calc 1 + qY 2 + (qY 2 + qX 2) = (qY 2 + qY 2) + (qX 2 + 1) := by abel
        _ = _ := by rw [ma_add_self, zero_add]
    · simp only [hi1, hl0, one_ne_zero, ↓reduceIte, mul_zero, zero_add, mul_one, one_mul,
        map_add, map_one, hσX, qS_two, mul_add, hY_XY]
      calc qY 2 + 1 = (qX 2 + qX 2) + (qY 2 + 1) := by rw [ma_add_self, zero_add]
        _ = _ := by abel
    · simp only [hi1, hl1, one_ne_zero, ↓reduceIte, mul_one, one_mul, map_add, map_one,
        hσXY, hσX, add_mul, mul_add]
      calc qX 2 + 1 + (qY 2 * qX 2 + qX 2)
          = (qX 2 + qX 2) + (qY 2 * qX 2 + 1) := by abel
        _ = (qY 2 + qY 2) + (qY 2 * qX 2 + 1) := by rw [ma_add_self, ma_add_self]
        _ = _ := by abel
  · have h1' : (k + 1) % 4 = 3 := by omega
    have hrk : qRank k = 2 := qRank_of_mod4_two h2
    have hr1 : qRank (k + 1) = 1 := qRank_of_mod4_three h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
        σ (quatMat 2 k i (finCongr hrk.symm j)) * q8C3Mat k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_two]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 1 ↦
        q8C3Mat (k + 1) i (finCongr hr1.symm j) * quatMat 2 k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    simp only [quatMat_of_mod4_two _ h2, q8C3Mat, h2, h1', finCongr_apply, Fin.val_cast,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have hl : l.1 = 0 ∨ l.1 = 1 := by have := l.isLt; omega
    rcases hl with hl0 | hl1
    · simp only [hl0, ↓reduceIte, mul_zero, zero_add, mul_one, one_mul, map_add, map_one, hσXY]
    · simp only [hl1, one_ne_zero, ↓reduceIte, mul_one, one_mul, map_add, map_one, hσX, hσXY,
        add_mul, qX_mul_qY]
      calc qY 2 + 1 + (qXY 2 + qY 2) = (qY 2 + qY 2) + (qXY 2 + 1) := by abel
        _ = _ := by rw [ma_add_self, zero_add]
  · have h1' : (k + 1) % 4 = 0 := by omega
    have hrk : qRank k = 1 := qRank_of_mod4_three h3
    have hr1 : qRank (k + 1) = 1 := qRank_of_mod4_zero h1'
    rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 1 ↦
        σ (quatMat 2 k i (finCongr hrk.symm j)) * q8C3Mat k (finCongr hrk.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    rw [Fintype.sum_equiv (finCongr hr1) _ (fun j : Fin 1 ↦
        q8C3Mat (k + 1) i (finCongr hr1.symm j) * quatMat 2 k (finCongr hr1.symm j) l)
      (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
      Fin.sum_univ_one]
    simp only [quatMat_of_mod4_three _ h3, q8C3Mat, h3, h1', mul_one, one_mul, hσN]

/-- The Hurwitz `C_3`-automorphism `q8C3Aut` has no nonzero fixed points in
`H^k(QuaternionGroup 2; ZMod 2)` for `k ≡ 1, 2 (mod 4)` (`\label{thm:sct-qfm-c3-fix}`). -/
theorem eq_zero_of_map_q8C3Aut_eq (k : ℕ) (hk : k % 4 = 1 ∨ k % 4 = 2)
    (z : groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) k)
    (hfix : groupCohomology.map q8C3Aut.toMonoidHom
      (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k z = z) : z = 0 := by
  have hev2 : Even 2 := ⟨1, rfl⟩
  let v := quatCohomEquiv 2 hev2 k z
  have hrk : qRank k = 2 := hk.elim qRank_of_mod4_one qRank_of_mod4_two
  have hc0 : (finCongr hrk.symm) 0 = ⟨0, by omega⟩ := Fin.ext rfl
  have hc1 : (finCongr hrk.symm) 1 = ⟨1, by omega⟩ := Fin.ext rfl
  have hact : ∀ i : Fin (qRank k),
      v i = ∑ j : Fin (qRank k), maAug (q8C3Mat k i j) * v j := fun i ↦ by
    have h := quatCohomEquiv_map_of_chainMat hev2 hev2 q8C3Aut.toMonoidHom q8C3Mat
      q8C3Mat_comm (by simp [q8C3Mat]) k z i
    rw [hfix] at h; exact h
  have h0' := hact ⟨0, by omega⟩
  have h1' := hact ⟨1, by omega⟩
  rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
      maAug (q8C3Mat k ⟨0, by omega⟩ (finCongr hrk.symm j)) * v (finCongr hrk.symm j))
    (fun _ ↦ by simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
    Fin.sum_univ_two, hc0, hc1] at h0'
  rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 2 ↦
      maAug (q8C3Mat k ⟨1, by omega⟩ (finCongr hrk.symm j)) * v (finCongr hrk.symm j))
    (fun _ ↦ by simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
    Fin.sum_univ_two, hc0, hc1] at h1'
  have h01 : v ⟨0, by omega⟩ = v ⟨1, by omega⟩ := by
    rcases hk with hk1 | hk2
    · simpa [q8C3Mat, hk1] using h0'
    · simpa [q8C3Mat, hk2] using h0'
  have hsum : v ⟨1, by omega⟩ = v ⟨0, by omega⟩ + v ⟨1, by omega⟩ := by
    rcases hk with hk1 | hk2
    · simpa [q8C3Mat, hk1, maAug_qX] using h1'
    · simpa [q8C3Mat, hk2, maAug_qY] using h1'
  have hv0 : v ⟨0, by omega⟩ = 0 := by
    have h := hsum.symm
    have hadd : v ⟨0, by omega⟩ + v ⟨1, by omega⟩ = v ⟨1, by omega⟩ := h
    have hcancel := congrArg (· + v ⟨1, by omega⟩) hadd
    have h2 : v ⟨1, by omega⟩ + v ⟨1, by omega⟩ = 0 := by
      generalize v ⟨1, by omega⟩ = x; fin_cases x <;> decide
    calc v ⟨0, by omega⟩ = v ⟨0, by omega⟩ + (v ⟨1, by omega⟩ + v ⟨1, by omega⟩) := by
            rw [h2, add_zero]
      _ = (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) + v ⟨1, by omega⟩ := (add_assoc _ _ _).symm
      _ = v ⟨1, by omega⟩ + v ⟨1, by omega⟩ := hcancel
      _ = 0 := h2
  have hv1 : v ⟨1, by omega⟩ = 0 := h01.symm.trans hv0
  apply (quatCohomEquiv 2 hev2 k).injective
  rw [map_zero]; funext r
  have hr : r.1 = 0 ∨ r.1 = 1 := by have := r.isLt; omega
  rcases hr with hr0 | hr1
  · rw [show r = ⟨0, by omega⟩ from Fin.ext hr0]; exact hv0
  · rw [show r = ⟨1, by omega⟩ from Fin.ext hr1]; exact hv1

/-! ### 4. Order of `q8C3Aut` and Sharpness in Degrees `0, 3 (mod 4)` -/

/-- The Hurwitz automorphism `q8C3Aut` satisfies `q8C3Aut^3 = id`. -/
theorem q8C3Aut_cube (x : QuaternionGroup 2) :
    q8C3Aut (q8C3Aut (q8C3Aut x)) = x := by
  cases x with
  | a i => fin_cases i <;> decide
  | xa i => fin_cases i <;> decide

/-- `q8C3Aut` acts nontrivially on `QuaternionGroup 2` (so it has exact order `3`). -/
theorem q8C3Aut_a_one_ne :
    q8C3Aut (QuaternionGroup.a 1) ≠ QuaternionGroup.a 1 := by
  decide

/-- In every degree `k ≡ 0, 3 (mod 4)`, the Hurwitz `C_3`-automorphism `q8C3Aut` acts as the
identity on `H^k(QuaternionGroup 2; ZMod 2)` (`\label{prop:sct-qfm-ground}`). -/
theorem map_q8C3Aut_eq_self_of_mod4_zero_or_three (k : ℕ) (hk : k % 4 = 0 ∨ k % 4 = 3)
    (z : groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) k) :
    groupCohomology.map q8C3Aut.toMonoidHom
      (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k z = z := by
  have hev2 : Even 2 := ⟨1, rfl⟩
  have hrk : qRank k = 1 := hk.elim qRank_of_mod4_zero qRank_of_mod4_three
  have hc0 : (finCongr hrk.symm) 0 = ⟨0, by omega⟩ := Fin.ext rfl
  apply (quatCohomEquiv 2 hev2 k).injective
  funext i
  rw [quatCohomEquiv_map_of_chainMat hev2 hev2 q8C3Aut.toMonoidHom q8C3Mat
    q8C3Mat_comm (by simp [q8C3Mat]) k z i]
  rw [Fintype.sum_equiv (finCongr hrk) _ (fun j : Fin 1 ↦
      maAug (q8C3Mat k i (finCongr hrk.symm j)) *
        quatCohomEquiv 2 hev2 k z (finCongr hrk.symm j))
    (fun _ ↦ by rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]),
    Fin.sum_univ_one, hc0]
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
  rw [hi]
  rcases hk with hk0 | hk3
  · simp [q8C3Mat, hk0]
  · simp [q8C3Mat, hk3]

/-- In every degree `k ≡ 0, 3 (mod 4)`, `q8C3Aut` fixes a nonzero class in
`H^k(QuaternionGroup 2; ZMod 2)`, showing that the degree restriction `k % 4 = 1 ∨ k % 4 = 2`
in `eq_zero_of_map_q8C3Aut_eq` is sharp. -/
theorem exists_ne_zero_map_q8C3Aut_eq_self (k : ℕ) (hk : k % 4 = 0 ∨ k % 4 = 3) :
    ∃ z : groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) k,
      z ≠ 0 ∧ groupCohomology.map q8C3Aut.toMonoidHom
        (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k z = z := by
  have hev2 : Even 2 := ⟨1, rfl⟩
  have hrk : qRank k = 1 := hk.elim qRank_of_mod4_zero qRank_of_mod4_three
  let z := (quatCohomEquiv 2 hev2 k).symm (fun _ ↦ 1)
  refine ⟨z, fun h0 ↦ ?_, map_q8C3Aut_eq_self_of_mod4_zero_or_three k hk z⟩
  have h := congrArg (fun x ↦ quatCohomEquiv 2 hev2 k x ⟨0, by omega⟩) h0
  simp [z] at h

/-- Combined summary of `q8C3Aut_cube`, `q8C3Aut_a_one_ne`, `q8Incl₀_injective 2`, and
`exists_ne_zero_map_q8C3Aut_eq_self 0`. -/
theorem ground_and_sharpness_quatFusionMaps :
    (∀ x : QuaternionGroup 2, q8C3Aut (q8C3Aut (q8C3Aut x)) = x) ∧
      q8C3Aut (QuaternionGroup.a 1) ≠ QuaternionGroup.a 1 ∧
      Function.Injective (q8Incl₀ 2) ∧
      ∃ z : groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) 0,
        z ≠ 0 ∧ groupCohomology.map q8C3Aut.toMonoidHom
          (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) 0 z = z :=
  ⟨q8C3Aut_cube, q8C3Aut_a_one_ne, q8Incl₀_injective 2,
    exists_ne_zero_map_q8C3Aut_eq_self 0 (Or.inl rfl)⟩

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuatFusionMaps
