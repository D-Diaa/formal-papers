module

public import PaperLib.RingTheory.Noncommutative.Commutativity.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.RingTheory.NonUnitalSubring.Quotient
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.LittleWedderburn

/-!
# Jacobson's Potent Commutativity Theorem

This module proves Jacobson's $x^{n(x)} = x$ commutativity theorem for arbitrary associative
non-unital rings (`[NonUnitalRing R] [PaperLib.Ring.IsPotent R]`), under standard Lean axioms.
Starting from additive torsion (`PaperLib.Ring.IsPotent.isOfFinAddOrder`), primary annihilator
decomposition, and Peirce corner rings along central idempotents, we establish that every finite
potent ring is commutative via Wedderburn's little theorem, deduce commutativity of potent unital
$\mathbb{F}_p$-algebras via right-multiplication eigenspaces over finite-field monogenic closures,
and conclude `PaperLib.Ring.IsPotent.mul_comm` in full generality.

## Main declarations

- `PaperLib.Ring.IsPotent.isOfFinAddOrder`: in any potent non-unital ring, every element has
  finite additive order.
- `PaperLib.Ring.IsPotent.exists_ppow_prime_pow_eq_of_prime_pow_nsmul`: if $(p ^ k) \cdot z = 0$
  in a potent non-unital ring for a prime $p$, then $p \cdot z = 0$ and $z^{p^d} = z$ for some
  $d \ge 1$.
- `PaperLib.Ring.IsPotent.mul_comm`, `PaperLib.Ring.IsPotent.nonUnitalCommRing`,
  `PaperLib.Ring.IsPotent.commRing`: Jacobson's potent commutativity theorem $xy = yx$ for
  `[NonUnitalRing R] [PaperLib.Ring.IsPotent R]`, together with explicit `NonUnitalCommRing` and
  `CommRing` constructors.
- `PaperLib.Ring.isNPotent_zmod_six_three`, `PaperLib.Ring.isPotent_zmod_six`,
  `PaperLib.Ring.exists_mul_self_ne_zmod_six`: `ZMod 6` is a concrete uniformly `3`-potent,
  non-Boolean potent ring of composite characteristic.
-/

public section

namespace PaperLib

open Semigroup Polynomial

namespace Ring

/-! ### 1. Additive Torsion in Potent Non-Unital Rings -/

private lemma ppow_pred_mul_self_of_ppow_eq {S : Type*} [Semigroup S] {x : S} {n : ℕ+}
    (hn : 1 < n) (hx : ppow x n = x) :
    ppow x ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩ * x = x := by
  let np : ℕ+ := ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩
  have hn1 : np + 1 = n := PNat.eq (by
    have : 1 < (n : ℕ) := hn
    rw [PNat.add_coe, PNat.one_coe]; change (n : ℕ) - 1 + 1 = (n : ℕ); omega)
  calc ppow x np * x = ppow x np * ppow x 1 := rfl
    _ = ppow x (np + 1) := (ppow_add x np 1).symm
    _ = ppow x n := by rw [hn1]
    _ = x := hx

private lemma ppow_nsmul {R : Type*} [NonUnitalRing R] (c : ℕ) (x : R) (n : ℕ+) :
    ppow (c • x) n = (c ^ (n : ℕ)) • ppow x n := by
  induction n using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [ppow_succ, ih, smul_mul_assoc, mul_smul_comm, ← mul_nsmul', ← ppow_succ,
      PNat.add_coe, PNat.one_coe, pow_succ]

private lemma ppow_iterate_pred_add_one {S : Type*} [Semigroup S] {x : S} {m : ℕ+}
    (hm : 1 < m) (hx : ppow x m = x) (q : ℕ) :
    ppow x (⟨((m : ℕ) - 1) * q + 1, Nat.succ_pos _⟩ : ℕ+) = x := by
  induction q with
  | zero => exact (congrArg (ppow x) (PNat.eq rfl)).trans (ppow_one x)
  | succ q ih =>
    let a : ℕ+ := ⟨((m : ℕ) - 1) * q + 1, Nat.succ_pos _⟩
    let b : ℕ+ := ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt hm⟩
    have heq : (⟨((m : ℕ) - 1) * (q + 1) + 1, Nat.succ_pos _⟩ : ℕ+) = a + b := PNat.eq (by
      rw [PNat.add_coe]; change ((m : ℕ) - 1) * (q + 1) + 1 = ((m : ℕ) - 1) * q + 1 + ((m : ℕ) - 1)
      ring)
    have h1b : 1 + b = m := PNat.eq (by
      have : 1 < (m : ℕ) := hm
      rw [PNat.add_coe, PNat.one_coe]; change 1 + ((m : ℕ) - 1) = (m : ℕ); omega)
    rw [heq, ppow_add, ih]
    calc x * ppow x b = ppow x 1 * ppow x b := rfl
      _ = ppow x m := by rw [← ppow_add, h1b]
      _ = x := hx

/-- In any potent non-unital ring `R`, every element has finite additive order. -/
theorem IsPotent.isOfFinAddOrder {R : Type*} [NonUnitalRing R] [IsPotent R] (x : R) :
    IsOfFinAddOrder x := by
  obtain ⟨m, hm, hxm⟩ := IsPotent.exists_ppow_eq x
  obtain ⟨k, hk, h2xk⟩ := IsPotent.exists_ppow_eq (2 • x)
  have hm_nat : 1 < (m : ℕ) := hm
  have hk_nat : 1 < (k : ℕ) := hk
  let d : ℕ := ((m : ℕ) - 1) * ((k : ℕ) - 1)
  have hd_pos : 0 < d := Nat.mul_pos (Nat.sub_pos_of_lt hm_nat) (Nat.sub_pos_of_lt hk_nat)
  let N : ℕ+ := ⟨d + 1, Nat.succ_pos d⟩
  have hxN : ppow x N = x := ppow_iterate_pred_add_one hm hxm ((k : ℕ) - 1)
  have h2xN : ppow (2 • x) N = 2 • x := by
    have hd_comm : d = ((k : ℕ) - 1) * ((m : ℕ) - 1) := Nat.mul_comm _ _
    have hN' : N = ⟨((k : ℕ) - 1) * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ :=
      PNat.eq (congrArg (· + 1) hd_comm)
    rw [hN']
    exact ppow_iterate_pred_add_one hk h2xk ((m : ℕ) - 1)
  have hpow_eq : (2 ^ (N : ℕ)) • x = 2 • x := by
    calc (2 ^ (N : ℕ)) • x = (2 ^ (N : ℕ)) • ppow x N := by rw [hxN]
      _ = ppow (2 • x) N := (ppow_nsmul 2 x N).symm
      _ = 2 • x := h2xN
  have hN_ge : 2 ≤ (N : ℕ) := by change 2 ≤ d + 1; omega
  have h2pow_gt : 2 < 2 ^ (N : ℕ) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ < 2 ^ (N : ℕ) := Nat.pow_lt_pow_right (by omega) (by omega)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 ^ (N : ℕ) - 2, Nat.sub_pos_of_lt h2pow_gt, ?_⟩
  have hsplit : (2 ^ (N : ℕ) - 2) • x + 2 • x = 0 + 2 • x := by
    rw [← add_nsmul, Nat.sub_add_cancel h2pow_gt.le, zero_add]
    exact hpow_eq
  exact add_right_cancel hsplit

/-! ### 2. Corner Rings Along Central Idempotents and Finite Potent Rings -/

section CornerRing

@[ext]
private structure CentralCorner (R : Type*) [NonUnitalRing R] (e : R) where
  val : R
  prop : e * val = val

private instance instFintypeCentralCorner {R : Type*} [NonUnitalRing R] [Fintype R]
    [DecidableEq R] (e : R) : Fintype (CentralCorner R e) :=
  Fintype.ofEquiv {x : R // e * x = x}
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.val, x.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[instance_reducible]
private def centralCornerRing {R : Type*} [NonUnitalRing R] {e : R}
    (he_idem : IsIdempotentElem e) (he_cent : e ∈ NonUnitalSubring.center R) :
    Ring (CentralCorner R e) where
  zero := ⟨0, mul_zero e⟩
  one := ⟨e, he_idem.eq⟩
  add x y := ⟨x.val + y.val, by rw [mul_add, x.prop, y.prop]⟩
  neg x := ⟨-x.val, by rw [mul_neg, x.prop]⟩
  sub x y := ⟨x.val - y.val, by rw [mul_sub, x.prop, y.prop]⟩
  mul x y := ⟨x.val * y.val, by rw [← mul_assoc, x.prop]⟩
  nsmul n x := ⟨n • x.val, by rw [mul_smul_comm, x.prop]⟩
  zsmul z x := ⟨z • x.val, by rw [mul_smul_comm, x.prop]⟩
  natCast n := ⟨n • e, by rw [mul_smul_comm, he_idem.eq]⟩
  intCast z := ⟨z • e, by rw [mul_smul_comm, he_idem.eq]⟩
  add_assoc a b c := CentralCorner.ext (add_assoc a.val b.val c.val)
  zero_add a := CentralCorner.ext (zero_add a.val)
  add_zero a := CentralCorner.ext (add_zero a.val)
  nsmul_zero a := CentralCorner.ext (zero_nsmul a.val)
  nsmul_succ n a := CentralCorner.ext (succ_nsmul a.val n)
  sub_eq_add_neg a b := CentralCorner.ext (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := CentralCorner.ext (zero_zsmul a.val)
  zsmul_succ' n a := CentralCorner.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := CentralCorner.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := CentralCorner.ext (neg_add_cancel a.val)
  add_comm a b := CentralCorner.ext (add_comm a.val b.val)
  mul_assoc a b c := CentralCorner.ext (mul_assoc a.val b.val c.val)
  one_mul a := CentralCorner.ext a.prop
  mul_one a := CentralCorner.ext (by
    change a.val * e = a.val
    rw [(NonUnitalSubring.mem_center_iff.mp he_cent a.val), a.prop])
  zero_mul a := CentralCorner.ext (zero_mul a.val)
  mul_zero a := CentralCorner.ext (mul_zero a.val)
  left_distrib a b c := CentralCorner.ext (mul_add a.val b.val c.val)
  right_distrib a b c := CentralCorner.ext (add_mul a.val b.val c.val)
  natCast_zero := CentralCorner.ext (zero_nsmul e)
  natCast_succ n := CentralCorner.ext (succ_nsmul e n)
  intCast_ofNat n := CentralCorner.ext (natCast_zsmul e n)
  intCast_negSucc n := CentralCorner.ext (negSucc_zsmul e n)

private lemma val_centralCorner_ppow {R : Type*} [NonUnitalRing R] {e : R}
    (he_idem : IsIdempotentElem e) (he_cent : e ∈ NonUnitalSubring.center R) :
    let _ : Ring (CentralCorner R e) := centralCornerRing he_idem he_cent
    ∀ (x : CentralCorner R e) (n : ℕ+), (ppow x n).val = ppow x.val n := by
  intro r x n
  induction n using PNat.recOn with
  | one => rfl
  | succ k ih =>
    rw [ppow_succ, ppow_succ]
    change (ppow x k).val * x.val = ppow x.val k * x.val
    rw [ih]

private lemma isPotent_centralCorner {R : Type*} [NonUnitalRing R] [IsPotent R] {e : R}
    (he_idem : IsIdempotentElem e) (he_cent : e ∈ NonUnitalSubring.center R) :
    let _ : Ring (CentralCorner R e) := centralCornerRing he_idem he_cent
    IsPotent (CentralCorner R e) := by
  intro r
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨n, hn, hxn⟩ := IsPotent.exists_ppow_eq x.val
  exact ⟨n, hn, CentralCorner.ext (by
    rw [val_centralCorner_ppow he_idem he_cent x n, hxn])⟩

private def cornerSplitEquiv {C : Type*} [Ring C] {e : C}
    (he_idem : IsIdempotentElem e) :
    C ≃ CentralCorner C e × CentralCorner C (1 - e) where
  toFun x :=
    ⟨⟨e * x, by rw [← mul_assoc, he_idem.eq]⟩,
     ⟨(1 - e) * x, by
       have h1e : IsIdempotentElem (1 - e) := he_idem.one_sub
       rw [← mul_assoc, h1e.eq]⟩⟩
  invFun p := p.1.val + p.2.val
  left_inv x := by
    dsimp
    rw [← add_mul, add_sub_cancel, one_mul]
  right_inv p := by
    rcases p with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hev : e * v = 0 := by
      calc e * v = e * ((1 - e) * v) := by rw [hv]
        _ = (e * (1 - e)) * v := (mul_assoc _ _ _).symm
        _ = 0 := by rw [mul_sub, mul_one, he_idem.eq, sub_self, zero_mul]
    have h1eu : (1 - e) * u = 0 := by
      calc (1 - e) * u = (1 - e) * (e * u) := by rw [hu]
        _ = ((1 - e) * e) * u := (mul_assoc _ _ _).symm
        _ = 0 := by rw [sub_mul, one_mul, he_idem.eq, sub_self, zero_mul]
    ext
    · dsimp; rw [mul_add, hu, hev, add_zero]
    · dsimp; rw [mul_add, h1eu, hv, zero_add]

private lemma centralCorner_mul_eq_of_comm {R : Type*} [NonUnitalRing R] {e : R}
    (he_idem : IsIdempotentElem e) (he_cent : e ∈ NonUnitalSubring.center R) {x y : R}
    (hcomm : (e * x) * (e * y) = (e * y) * (e * x)) :
    e * (x * y) = e * (y * x) := by
  have hey : e * y = y * e := (NonUnitalSubring.mem_center_iff.mp he_cent y).symm
  have hex : e * x = x * e := (NonUnitalSubring.mem_center_iff.mp he_cent x).symm
  have hl : (e * x) * (e * y) = e * (x * y) := by
    calc (e * x) * (e * y) = e * (x * (e * y)) := mul_assoc _ _ _
      _ = e * (x * (y * e)) := by rw [hey]
      _ = e * ((x * y) * e) := by rw [mul_assoc x y e]
      _ = e * (e * (x * y)) := by rw [NonUnitalSubring.mem_center_iff.mp he_cent (x * y)]
      _ = (e * e) * (x * y) := (mul_assoc _ _ _).symm
      _ = e * (x * y) := by rw [he_idem.eq]
  have hr : (e * y) * (e * x) = e * (y * x) := by
    calc (e * y) * (e * x) = e * (y * (e * x)) := mul_assoc _ _ _
      _ = e * (y * (x * e)) := by rw [hex]
      _ = e * ((y * x) * e) := by rw [mul_assoc y x e]
      _ = e * (e * (y * x)) := by rw [NonUnitalSubring.mem_center_iff.mp he_cent (y * x)]
      _ = (e * e) * (y * x) := (mul_assoc _ _ _).symm
      _ = e * (y * x) := by rw [he_idem.eq]
  rwa [hl, hr] at hcomm

private def centralCornerProjHom {R : Type*} [NonUnitalRing R] {e : R}
    (he_idem : IsIdempotentElem e) (he_cent : e ∈ NonUnitalSubring.center R) :
    let _ : Ring (CentralCorner R e) := centralCornerRing he_idem he_cent
    R →ₙ+* CentralCorner R e :=
  let _ : Ring (CentralCorner R e) := centralCornerRing he_idem he_cent
  { toFun := fun z ↦ ⟨e * z, by rw [← mul_assoc, he_idem.eq]⟩
    map_mul' := fun u v ↦ CentralCorner.ext (by
      change e * (u * v) = (e * u) * (e * v)
      have heu : u * e = e * u := NonUnitalSubring.mem_center_iff.mp he_cent u
      calc e * (u * v) = (e * e) * (u * v) := by rw [he_idem.eq]
        _ = e * ((e * u) * v) := by simp only [mul_assoc]
        _ = e * ((u * e) * v) := by rw [heu]
        _ = (e * u) * (e * v) := by simp only [mul_assoc])
    map_zero' := CentralCorner.ext (mul_zero e)
    map_add' := fun u v ↦ CentralCorner.ext (mul_add e u v) }

private def centralCornerUnitalProjHom {A : Type*} [Ring A] {e : A}
    (he_idem : IsIdempotentElem e) (he_cent : e ∈ NonUnitalSubring.center A) :
    let _ : Ring (CentralCorner A e) := centralCornerRing he_idem he_cent
    A →+* CentralCorner A e :=
  let _ : Ring (CentralCorner A e) := centralCornerRing he_idem he_cent
  { centralCornerProjHom he_idem he_cent with map_one' := CentralCorner.ext (mul_one e) }

private lemma pow_eq_pow_fin_of_pow_eq {M : Type*} [Monoid M] {a : M} {m : ℕ}
    (hm : 1 < m) (ha : a ^ m = a) (k : ℕ) : ∃ j : Fin m, a ^ k = a ^ j.1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < m
    · exact ⟨⟨k, hk⟩, rfl⟩
    · let k' : ℕ := k - (m - 1)
      have hk'_lt : k' < k := by omega
      have hk_split : k = (k' - 1) + m := by omega
      have hk'_pos : 1 ≤ k' := by omega
      have hpow_eq : a ^ k = a ^ k' := by
        calc a ^ k = a ^ ((k' - 1) + m) := by rw [hk_split]
          _ = a ^ (k' - 1) * a ^ m := pow_add a (k' - 1) m
          _ = a ^ (k' - 1) * a ^ 1 := by rw [ha, pow_one]
          _ = a ^ ((k' - 1) + 1) := (pow_add a (k' - 1) 1).symm
          _ = a ^ k' := by rw [Nat.sub_add_cancel hk'_pos]
      obtain ⟨j, hj⟩ := ih k' hk'_lt
      exact ⟨j, hpow_eq.trans hj⟩

private theorem mul_comm_of_finite_isPotent_aux :
    ∀ n : ℕ, ∀ {D : Type*} [Ring D] [Fintype D] [IsPotent D],
      Fintype.card D = n → ∀ x y : D, x * y = y * x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D _ _ _ hcard x y
    classical
    by_cases hsub : Subsingleton D
    · exact Subsingleton.elim _ _
    · rw [not_subsingleton_iff_nontrivial] at hsub
      by_cases hall : ∀ z : D, z ≠ 0 → ∃ m : ℕ, z ^ (m + 1) = 1
      · have hdom : IsDomain D :=
          { mul_left_cancel_of_ne_zero := fun {a} ha {b c} (hab : a * b = a * c) ↦ by
              obtain ⟨m, hm⟩ := hall a ha
              have hinv : a ^ m * a = 1 := by rwa [← pow_succ]
              calc b = (a ^ m * a) * b := by rw [hinv, one_mul]
                _ = a ^ m * (a * c) := by rw [mul_assoc, hab]
                _ = c := by rw [← mul_assoc, hinv, one_mul]
            mul_right_cancel_of_ne_zero := fun {a} ha {b c} (hab : b * a = c * a) ↦ by
              obtain ⟨m, hm⟩ := hall a ha
              have hinv : a * a ^ m = 1 := by rwa [← pow_succ']
              calc b = b * (a * a ^ m) := by rw [hinv, mul_one]
                _ = (c * a) * a ^ m := by rw [← mul_assoc, hab]
                _ = c := by rw [mul_assoc, hinv, mul_one]
            exists_pair_ne := hsub.exists_pair_ne }
        exact (Finite.isDomain_to_isField D).mul_comm x y
      · push Not at hall
        obtain ⟨z, hz0, hz_not_one⟩ := hall
        obtain ⟨r, hr, hzr⟩ := IsPotent.exists_ppow_eq z
        let rp : ℕ+ := ⟨(r : ℕ) - 1, Nat.sub_pos_of_lt hr⟩
        let e : D := ppow z rp
        have he_idem : IsIdempotentElem e := isIdempotentElem_ppow_pred_of_ppow_eq hr hzr
        have he_cent : e ∈ NonUnitalSubring.center D := ppow_pred_mem_center_of_ppow_eq hr hzr
        have hez : e * z = z := ppow_pred_mul_self_of_ppow_eq hr hzr
        have he0 : e ≠ 0 := fun h0 ↦ hz0 (by rw [h0, zero_mul] at hez; exact hez.symm)
        have he1 : e ≠ 1 := by
          intro h1
          have hm : z ^ (((r : ℕ) - 2) + 1) = 1 := by
            rcases eq_or_lt_of_le (show (2 : ℕ) ≤ (r : ℕ) from hr) with hr2 | hr2
            · have hrp1 : rp = 1 := PNat.eq (by change (r : ℕ) - 1 = 1; omega)
              have hz1 : z = 1 := by simpa [e, hrp1] using h1
              rw [hz1, one_pow]
            · have hsub2 : ((r : ℕ) - 2) + 1 = (rp : ℕ) := by
                change (r : ℕ) - 2 + 1 = (r : ℕ) - 1; omega
              rw [hsub2, ← ppow_eq_pow]; exact h1
          exact hz_not_one ((r : ℕ) - 2) hm
        have h1e_idem : IsIdempotentElem (1 - e) := he_idem.one_sub
        have h1e_cent : 1 - e ∈ NonUnitalSubring.center D := by
          rw [NonUnitalSubring.mem_center_iff]; intro w
          rw [mul_sub, sub_mul, mul_one, one_mul, NonUnitalSubring.mem_center_iff.mp he_cent w]
        let r1 : Ring (CentralCorner D e) := centralCornerRing he_idem he_cent
        let r2 : Ring (CentralCorner D (1 - e)) := centralCornerRing h1e_idem h1e_cent
        let p1 : @IsPotent (CentralCorner D e) r1.toSemigroup :=
          isPotent_centralCorner he_idem he_cent
        let p2 : @IsPotent (CentralCorner D (1 - e)) r2.toSemigroup :=
          isPotent_centralCorner h1e_idem h1e_cent
        have hcard_prod : Fintype.card D =
            Fintype.card (CentralCorner D e) * Fintype.card (CentralCorner D (1 - e)) := by
          rw [Fintype.card_congr (cornerSplitEquiv he_idem), Fintype.card_prod]
        have h1_gt : 1 < Fintype.card (CentralCorner D e) :=
          Fintype.one_lt_card_iff.mpr ⟨⟨0, mul_zero e⟩, ⟨e, he_idem.eq⟩,
            fun h0e ↦ he0 (congrArg CentralCorner.val h0e).symm⟩
        have h2_gt : 1 < Fintype.card (CentralCorner D (1 - e)) :=
          Fintype.one_lt_card_iff.mpr ⟨⟨0, mul_zero (1 - e)⟩, ⟨1 - e, h1e_idem.eq⟩,
            fun h01e ↦ he1 (sub_eq_zero.mp (congrArg CentralCorner.val h01e).symm).symm⟩
        have hlt1 : Fintype.card (CentralCorner D e) < n := by
          rw [← hcard, hcard_prod]; exact lt_mul_of_one_lt_right (by omega) h2_gt
        have hlt2 : Fintype.card (CentralCorner D (1 - e)) < n := by
          rw [← hcard, hcard_prod]; exact lt_mul_of_one_lt_left (by omega) h1_gt
        have hcomm1 := @ih (Fintype.card (CentralCorner D e)) hlt1
          (CentralCorner D e) r1 inferInstance p1 rfl
          ⟨e * x, by rw [← mul_assoc, he_idem.eq]⟩ ⟨e * y, by rw [← mul_assoc, he_idem.eq]⟩
        have hcomm2 := @ih (Fintype.card (CentralCorner D (1 - e))) hlt2
          (CentralCorner D (1 - e)) r2 inferInstance p2 rfl
          ⟨(1 - e) * x, by rw [← mul_assoc, h1e_idem.eq]⟩
          ⟨(1 - e) * y, by rw [← mul_assoc, h1e_idem.eq]⟩
        have hex := centralCorner_mul_eq_of_comm he_idem he_cent (congrArg CentralCorner.val hcomm1)
        have h1ex :=
          centralCorner_mul_eq_of_comm h1e_idem h1e_cent (congrArg CentralCorner.val hcomm2)
        calc x * y = e * (x * y) + (1 - e) * (x * y) := by rw [← add_mul, add_sub_cancel, one_mul]
          _ = e * (y * x) + (1 - e) * (y * x) := by rw [hex, h1ex]
          _ = y * x := by rw [← add_mul, add_sub_cancel, one_mul]

private theorem mul_comm_of_finite_isPotent {C : Type*} [Ring C] [Finite C] [IsPotent C] :
    ∀ x y : C, x * y = y * x := by
  classical
  cases nonempty_fintype C
  exact mul_comm_of_finite_isPotent_aux (Fintype.card C) rfl

end CornerRing

/-! ### 3. Potent Unital $\mathbb{F}_p$-Algebras -/

section PotentFpAlgebra

private lemma charP_of_prime_nsmul_eq_zero {A : Type*} [Ring A] [Nontrivial A] {p : ℕ}
    (hp : p.Prime) (hchar : ∀ z : A, p • z = 0) : CharP A p := by
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
  · by_contra hndvd
    have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hndvd
    have h1 := Nat.gcd_eq_gcd_ab p n
    rw [hcop.gcd_eq_one, Nat.cast_one] at h1
    have hp0 : (p : A) = 0 := by rw [← nsmul_one, hchar 1]
    have hcastA : (1 : A) = 0 := by
      calc (1 : A) = ((1 : ℤ) : A) := (Int.cast_one (R := A)).symm
        _ = (((p : ℤ) * Nat.gcdA p n + (n : ℤ) * Nat.gcdB p n : ℤ) : A) := by rw [← h1]
        _ = (p : A) * (Nat.gcdA p n : A) + (n : A) * (Nat.gcdB p n : A) := by push_cast; rfl
        _ = 0 := by rw [hp0, hn, zero_mul, zero_mul, add_zero]
    exact one_ne_zero hcastA
  · rw [hk, Nat.cast_mul, ← nsmul_one p, hchar 1, zero_mul]

private lemma exists_pow_prime_pow_eq_self {A : Type*} [Ring A] [IsPotent A] {p : ℕ}
    (hp : p.Prime) (hchar : ∀ z : A, p • z = 0) (a : A) :
    ∃ d : ℕ, 0 < d ∧ a ^ (p ^ d) = a := by
  by_cases hsub : Subsingleton A
  · exact ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have hcharP : CharP A p := charP_of_prime_nsmul_eq_zero hp hchar
    have hfact : Fact p.Prime := ⟨hp⟩
    have hred : IsReduced A := (isNonUnitalReduced_iff_isReduced (R := A)).mp inferInstance
    obtain ⟨n, hn, han⟩ := IsPotent.exists_ppow_eq a
    have hfin_cl : Finite ↥(Subsemigroup.closure ({a} : Set A)) :=
      finite_closure_singleton_iff_not_injective_ppow.mpr
        (fun hinj ↦ hn.ne' (hinj (by rw [han, ppow_one])))
    let f : ℕ → ↥(Subsemigroup.closure ({a} : Set A)) := fun k ↦
      ⟨ppow a ⟨p ^ k, pow_pos hp.pos k⟩,
        mem_closure_singleton_iff_exists_ppow.mpr ⟨⟨p ^ k, pow_pos hp.pos k⟩, rfl⟩⟩
    obtain ⟨i, j, hij_ne, hfij⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hpow_eq : ∀ k : ℕ, (f k : A) = a ^ (p ^ k) :=
      fun k ↦ ppow_eq_pow a ⟨p ^ k, pow_pos hp.pos k⟩
    have hij_val : a ^ (p ^ i) = a ^ (p ^ j) := by
      have := congrArg Subtype.val hfij; rwa [hpow_eq, hpow_eq] at this
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm hfij.symm hij_val.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
    refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
    have hcomm : Commute (a ^ (p ^ (j - i))) a := Commute.pow_left rfl _
    have hnil : (a ^ (p ^ (j - i)) - a) ^ (p ^ i) = 0 := by
      rw [sub_pow_char_pow_of_commute p i hcomm, ← pow_mul, ← pow_add,
        Nat.sub_add_cancel hij.le, hij_val, sub_self]
    exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨p ^ i, hnil⟩)

private lemma finite_subring_closure_singleton_of_pow_eq {A : Type*} [Ring A] {p : ℕ}
    (hp : p.Prime) (hchar : ∀ z : A, p • z = 0) {a : A} {d : ℕ} (hd : 0 < d)
    (ha : a ^ (p ^ d) = a) :
    Finite ↥(Subring.closure ({a} : Set A)) := by
  classical
  have hne : NeZero p := ⟨hp.ne_zero⟩
  let mod : Module (ZMod p) A := AddCommGroup.zmodModule hchar
  let alg : Algebra (ZMod p) A := ZMod.algebraOfModule p A
  let evalFn : (Fin (p ^ d) → ZMod p) → A := fun f ↦ ∑ i : Fin (p ^ d), f i • a ^ i.1
  let carrierSet : Set A := Set.range evalFn
  have hpow_mem : ∀ k : ℕ, a ^ k ∈ carrierSet := by
    intro k
    obtain ⟨j, hj⟩ := pow_eq_pow_fin_of_pow_eq (one_lt_pow₀ hp.one_lt hd.ne') ha k
    exact ⟨fun i ↦ if i = j then 1 else 0, by simp [evalFn, hj]⟩
  let Agrp : AddSubgroup A :=
    { carrier := carrierSet
      zero_mem' := ⟨0, by simp [evalFn]⟩
      add_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨f + g, by simp [evalFn, add_smul, Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro _ ⟨f, rfl⟩
        exact ⟨-f, by simp [evalFn, neg_smul, Finset.sum_neg_distrib]⟩ }
  have hsmul_mem : ∀ (c : ZMod p) {u : A}, u ∈ carrierSet → c • u ∈ carrierSet := by
    rintro c _ ⟨f, rfl⟩; exact ⟨c • f, by simp [evalFn, Finset.smul_sum, mul_smul]⟩
  let Rsub : Subring A :=
    { carrier := carrierSet
      one_mem' := by simpa using hpow_mem 0
      mul_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        simp only [evalFn, Finset.sum_mul]
        refine Agrp.sum_mem fun i _ ↦ ?_
        simp only [Finset.mul_sum]
        refine Agrp.sum_mem fun j _ ↦ ?_
        change (f i • a ^ i.1) * (g j • a ^ j.1) ∈ carrierSet
        rw [Algebra.smul_def, Algebra.smul_def, mul_assoc,
          ← mul_assoc (a ^ i.1), (Algebra.commutes (g j) (a ^ i.1)).symm,
          mul_assoc (algebraMap (ZMod p) A (g j)), ← pow_add, ← mul_assoc, ← map_mul,
          ← Algebra.smul_def]
        exact hsmul_mem (f i * g j) (hpow_mem (i.1 + j.1))
      zero_mem' := Agrp.zero_mem
      add_mem' := fun {u v} hu hv ↦ Agrp.add_mem hu hv
      neg_mem' := fun {u} hu ↦ Agrp.neg_mem hu }
  have ha_mem : a ∈ Rsub := by change a ∈ carrierSet; simpa using hpow_mem 1
  have hle : Subring.closure ({a} : Set A) ≤ Rsub :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
  have hfin_range : Finite ↥carrierSet := Set.finite_range evalFn
  exact Finite.of_injective
    (fun z : ↥(Subring.closure ({a} : Set A)) ↦ (⟨z.1, hle z.2⟩ : ↥carrierSet))
    (fun u v huv ↦ Subtype.ext (congrArg (fun w : ↥carrierSet ↦ w.1) huv))

private lemma isPotent_subring {A : Type*} [Ring A] [IsPotent A] (S : Subring A) :
    IsPotent ↥S := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨n, hn, hxn⟩ := IsPotent.exists_ppow_eq (x : A)
  exact ⟨n, hn, Subtype.ext (by rw [ppow_eq_pow, Subring.coe_pow, ← ppow_eq_pow, hxn])⟩

private lemma mul_comm_potent_fp_of_domain_closure {A : Type*} [Ring A] [IsPotent A] {p : ℕ}
    (hp : p.Prime) (hchar : ∀ z : A, p • z = 0) {a b : A}
    (hfin : Finite ↥(Subring.closure ({a} : Set A)))
    (hno_idem : ∀ e : ↥(Subring.closure ({a} : Set A)),
      IsIdempotentElem e → e = 0 ∨ e = 1) :
    a * b = b * a := by
  classical
  by_contra hab_ne
  have hntA : Nontrivial A := ⟨⟨a * b, b * a, hab_ne⟩⟩
  let F := ↥(Subring.closure ({a} : Set A))
  have hF_pot : IsPotent F := isPotent_subring (Subring.closure ({a} : Set A))
  let fF : Fintype F := Fintype.ofFinite F
  have hF_comm : ∀ x y : F, x * y = y * x := @mul_comm_of_finite_isPotent F _ hfin hF_pot
  have hF_nt : Nontrivial F := ⟨⟨0, 1, fun h01 ↦ one_ne_zero (congrArg Subtype.val h01).symm⟩⟩
  have hmul_left : ∀ {x : F}, x ≠ 0 → ∀ {u v : F}, x * u = x * v → u = v := by
    intro x hx u v huv
    obtain ⟨n, hn, hxn⟩ := @IsPotent.exists_ppow_eq F _ hF_pot x
    let np : ℕ+ := ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn⟩
    have hidem : IsIdempotentElem (ppow x np) := isIdempotentElem_ppow_pred_of_ppow_eq hn hxn
    have hex : ppow x np * x = x := ppow_pred_mul_self_of_ppow_eq hn hxn
    rcases hno_idem (ppow x np) hidem with h0 | h1
    · rw [h0, zero_mul] at hex; exact False.elim (hx hex.symm)
    · have hpow1 : x ^ ((n : ℕ) - 1) = 1 := by
        have := ppow_eq_pow x np; change ppow x np = x ^ ((n : ℕ) - 1) at this; rwa [← this]
      have hpow_pred : x ^ ((n : ℕ) - 2) * x = 1 := by
        rcases eq_or_lt_of_le (show (2 : ℕ) ≤ (n : ℕ) from hn) with hn2 | hn2
        · have hsub1 : (n : ℕ) - 1 = 1 := by omega
          have hx1 : x = 1 := by simpa [hsub1] using hpow1
          simp [hx1]
        · rw [← pow_succ]; have hsub2 : (n : ℕ) - 2 + 1 = (n : ℕ) - 1 := by omega
          rwa [hsub2]
      calc u = (x ^ ((n : ℕ) - 2) * x) * u := by rw [hpow_pred, one_mul]
        _ = x ^ ((n : ℕ) - 2) * (x * v) := by rw [mul_assoc, huv]
        _ = v := by rw [← mul_assoc, hpow_pred, one_mul]
  have hF_dom : IsDomain F :=
    { mul_left_cancel_of_ne_zero := fun {x} hx {u v} (huv : x * u = x * v) ↦ hmul_left hx huv
      mul_right_cancel_of_ne_zero := fun {x} hx {u v} (huv : u * x = v * x) ↦
        hmul_left hx (by rw [hF_comm x u, hF_comm x v, huv])
      exists_pair_ne := hF_nt.exists_pair_ne }
  let fieldF : Field F := (Finite.isDomain_to_isField F).toField
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let α : F := (g : F)
  have hα_gen : Subring.closure ({α} : Set F) = ⊤ := by
    rw [eq_top_iff]; intro x _
    by_cases hx0 : x = 0
    · rw [hx0]; exact Subring.zero_mem _
    · let ux : Fˣ := Units.mk0 x hx0
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff ux g).mp (mem_powers_iff_mem_zpowers.mpr (hg ux))
      have hkx : α ^ k = x := by simpa [α, ux] using congrArg Units.val hk
      rw [← hkx]; exact pow_mem (Subring.subset_closure rfl) k
  have hF_eq_α : Subring.closure ({(α : A)} : Set A) = Subring.closure ({a} : Set A) := by
    apply le_antisymm
    · exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr α.2)
    · intro z hz
      have hzF : (⟨z, hz⟩ : F) ∈ Subring.closure ({α} : Set F) := by rw [hα_gen]; trivial
      simpa using Subring.mem_closure_image_of (Subring.subtype (Subring.closure ({a} : Set A))) hzF
  have hαb_ne : (α : A) * b ≠ b * (α : A) := by
    intro hαb
    let cent_b : Subring A := Subring.centralizer ({b} : Set A)
    have hα_mem : (α : A) ∈ cent_b := Subring.mem_centralizer_iff.mpr
      (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hαb.symm)
    have hcl_le : Subring.closure ({a} : Set A) ≤ cent_b := by
      rw [← hF_eq_α]; exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hα_mem)
    exact hab_ne ((Subring.mem_centralizer_iff.mp (hcl_le (Subring.subset_closure rfl)) b rfl).symm)
  let modFA : Module F A := Module.compHom A (Subring.subtype (Subring.closure ({a} : Set A)))
  let ρ : Module.End F A :=
    { toFun := fun z ↦ z * (α : A)
      map_add' := fun u v ↦ add_mul u v (α : A)
      map_smul' := fun c u ↦ mul_assoc (c : A) u (α : A) }
  let q : ℕ := Fintype.card F
  have hρ_pow : ∀ (n : ℕ) (z : A), (ρ ^ n) z = z * ((α ^ n : F) : A) := by
    intro n; induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z; rw [pow_succ', mul_apply_eq_comp, ih]
      change (z * ((α ^ n : F) : A)) * (α : A) = z * ((α ^ (n + 1) : F) : A)
      rw [pow_succ, Subring.coe_mul, mul_assoc]
  have hρ_poly : aeval ρ (X ^ q - X : F[X]) = 0 := by
    ext z; simp only [map_sub, map_pow, aeval_X, LinearMap.sub_apply, LinearMap.zero_apply]
    rw [hρ_pow q z, FiniteField.pow_card α]; exact sub_self (z * (α : A))
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  have hroots : (X ^ q - X : F[X]).roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X F
  have hsplits : Splits (X ^ q - X : F[X]) := by
    rw [splits_iff_card_roots, hroots, natDegree_X_pow_sub_X hq_gt1, ← Finset.card_def,
      Finset.card_univ]
  have hmonic : Monic (X ^ q - X : F[X]) :=
    monic_X_pow_sub (by rw [degree_X]; exact WithBot.coe_lt_coe.mpr hq_gt1)
  have hpoly_eq : (X ^ q - X : F[X]) = ∏ μ : F, (X - C μ) := by
    conv_lhs => rw [hsplits.eq_prod_roots_of_monic hmonic, hroots]
    rfl
  let S_other : Finset F := Finset.univ.erase α
  let L : List F := S_other.toList
  have hpoly_split : (X ^ q - X : F[X]) =
      (L.map (fun μ : F ↦ (X - C μ : F[X]))).prod * (X - C α) := by
    rw [hpoly_eq, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ α),
      ← Finset.prod_map_toList]
  have haeval_list_prod : ∀ (M : List F),
      aeval ρ (M.map (fun μ : F ↦ (X - C μ : F[X]))).prod =
        (M.map (fun μ : F ↦ ρ - algebraMap F (Module.End F A) μ)).prod := by
    intro M; induction M with
    | nil => simp
    | cons μ₀ M' ih => simp [List.map_cons, List.prod_cons, map_mul, map_sub, ih]
  let v₀ : A := (ρ - algebraMap F (Module.End F A) α) b
  have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr hαb_ne.symm
  have hlist_zero : (L.map (fun μ : F ↦ ρ - algebraMap F (Module.End F A) μ)).prod v₀ = 0 := by
    have haev := hρ_poly
    rw [hpoly_split, map_mul, haeval_list_prod L, map_sub, aeval_X, aeval_C] at haev
    change ((L.map (fun μ : F ↦ ρ - algebraMap F (Module.End F A) μ)).prod *
      (ρ - algebraMap F (Module.End F A) α)) b = 0
    rw [haev, LinearMap.zero_apply]
  have hex_eig_list : ∀ (M : List F) (v : A), v ≠ 0 →
      (M.map (fun μ : F ↦ ρ - algebraMap F (Module.End F A) μ)).prod v = 0 →
      ∃ μ ∈ M, ∃ w : A, w ≠ 0 ∧ (ρ - algebraMap F (Module.End F A) μ) w = 0 := by
    intro M; induction M with
    | nil =>
      intro v hv h0
      rw [List.map_nil, List.prod_nil, one_apply_eq_self] at h0; exact False.elim (hv h0)
    | cons μ₀ M' ih =>
      intro v hv h0; rw [List.map_cons, List.prod_cons, mul_apply_eq_comp] at h0
      set v' := (M'.map (fun μ : F ↦ ρ - algebraMap F (Module.End F A) μ)).prod v
      by_cases hv' : v' = 0
      · obtain ⟨μ, hμM', w, hw0, hw_eq⟩ := ih v hv hv'
        exact ⟨μ, List.mem_cons_of_mem μ₀ hμM', w, hw0, hw_eq⟩
      · exact ⟨μ₀, List.mem_cons_self, v', hv', h0⟩
  obtain ⟨μ, hμ_list, w, hw0, hw_eig⟩ := hex_eig_list L v₀ hv₀_ne hlist_zero
  have hμα : μ ≠ α := Finset.ne_of_mem_erase (Finset.mem_toList.mp hμ_list)
  have hw_α : w * (α : A) = (μ : A) * w := sub_eq_zero.mp hw_eig
  have hw_pow : ∀ k : ℕ, w * ((α ^ k : F) : A) = ((μ ^ k : F) : A) * w := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Subring.coe_mul, Subring.coe_mul, ← mul_assoc, ih, mul_assoc, hw_α,
        ← mul_assoc]
  have hne_p : NeZero p := ⟨hp.ne_zero⟩
  have hcharF : ∀ z : F, p • z = 0 := fun z ↦ Subtype.ext (hchar z.1)
  let modZpA : Module (ZMod p) A := AddCommGroup.zmodModule hchar
  let algZpA : Algebra (ZMod p) A := ZMod.algebraOfModule p A
  let modZpF : Module (ZMod p) F := AddCommGroup.zmodModule hcharF
  let algZpF : Algebra (ZMod p) F := ZMod.algebraOfModule p F
  have halg_coe : ∀ c : ZMod p, ((algebraMap (ZMod p) F c : F) : A) = algebraMap (ZMod p) A c := by
    intro c; obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [map_natCast, map_natCast]; exact Subring.coe_natCast _ n
  have hw_poly : ∀ P : (ZMod p)[X], w * ((aeval α P : F) : A) = ((aeval μ P : F) : A) * w := by
    intro P; induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [map_add, map_add, Subring.coe_add, Subring.coe_add, mul_add, add_mul, ih₁, ih₂]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, Subring.coe_mul, Subring.coe_mul, halg_coe, ← mul_assoc,
        (Algebra.commutes c w).symm, mul_assoc, hw_pow n, ← mul_assoc]
  have hsurj_eval : ∀ x : F, ∃ P : (ZMod p)[X], aeval α P = x := by
    let imSub : Subring F := (aeval α : (ZMod p)[X] →ₐ[ZMod p] F).range.toSubring
    have htop : Subring.closure ({α} : Set F) ≤ imSub :=
      Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ⟨X, aeval_X α⟩)
    rw [hα_gen] at htop; intro x; exact htop trivial
  obtain ⟨mw, hmw, hwmw⟩ := IsPotent.exists_ppow_eq w
  let mwp : ℕ+ := ⟨(mw : ℕ) - 1, Nat.sub_pos_of_lt hmw⟩
  let ew : A := ppow w mwp
  have hew_idem : IsIdempotentElem ew := isIdempotentElem_ppow_pred_of_ppow_eq hmw hwmw
  have hew_cent : ew ∈ NonUnitalSubring.center A := ppow_pred_mem_center_of_ppow_eq hmw hwmw
  have hew_w : ew * w = w := ppow_pred_mul_self_of_ppow_eq hmw hwmw
  let Cw := CentralCorner A ew
  let rCw : Ring Cw := centralCornerRing hew_idem hew_cent
  let pCw : @IsPotent Cw rCw.toSemigroup := isPotent_centralCorner hew_idem hew_cent
  let embF : F →+* Cw :=
    (centralCornerUnitalProjHom hew_idem hew_cent).comp (Subring.subtype _)
  let wCw : Cw := ⟨w, hew_w⟩
  have hwCw_mw : wCw ^ (mw : ℕ) = wCw := by
    rw [← ppow_eq_pow]
    exact CentralCorner.ext (by rw [val_centralCorner_ppow hew_idem hew_cent wCw mw, hwmw])
  have hwCw_pow_lt : ∀ k : ℕ, ∃ j : Fin (mw : ℕ), wCw ^ k = wCw ^ j.1 :=
    pow_eq_pow_fin_of_pow_eq hmw hwCw_mw
  have hw_twist_F : ∀ x : F, ∃ y : F, wCw * embF x = embF y * wCw := by
    intro x; obtain ⟨P, rfl⟩ := hsurj_eval x
    refine ⟨aeval μ P, CentralCorner.ext ?_⟩
    change w * (ew * ((aeval α P : F) : A)) = (ew * ((aeval μ P : F) : A)) * w
    have hew_comm : w * ew = ew * w := NonUnitalSubring.mem_center_iff.mp hew_cent w
    calc w * (ew * ((aeval α P : F) : A)) = (ew * w) * ((aeval α P : F) : A) := by
          rw [← mul_assoc, hew_comm]
      _ = ew * (((aeval μ P : F) : A) * w) := by rw [mul_assoc, hw_poly P]
      _ = (ew * ((aeval μ P : F) : A)) * w := (mul_assoc _ _ _).symm
  have hw_pow_twist_F : ∀ (k : ℕ) (x : F), ∃ y : F, wCw ^ k * embF x = embF y * wCw ^ k := by
    intro k; induction k with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ k ih =>
      intro x; obtain ⟨y₁, hy₁⟩ := hw_twist_F x; obtain ⟨y₂, hy₂⟩ := ih y₁
      exact ⟨y₂, by rw [pow_succ, mul_assoc, hy₁, ← mul_assoc, hy₂, mul_assoc, ← pow_succ]⟩
  let evalCw : (Fin (mw : ℕ) → F) → Cw := fun f ↦ ∑ i : Fin (mw : ℕ), embF (f i) * wCw ^ i.1
  let carrierCw : Set Cw := Set.range evalCw
  let AgrpCw : AddSubgroup Cw :=
    { carrier := carrierCw
      zero_mem' := ⟨0, by simp [evalCw]⟩
      add_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨f + g, by simp [evalCw, map_add, add_mul, Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro _ ⟨f, rfl⟩
        exact ⟨-f, by simp [evalCw, map_neg, neg_mul, Finset.sum_neg_distrib]⟩ }
  have htermCw : ∀ (x : F) (k : ℕ), embF x * wCw ^ k ∈ carrierCw := by
    intro x k; obtain ⟨j, hj⟩ := hwCw_pow_lt k; rw [hj]
    refine ⟨fun i ↦ if i = j then x else 0, ?_⟩
    simp only [evalCw]; rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj_abs; exact False.elim (hj_abs (Finset.mem_univ j))
  let SCw : Subring Cw :=
    { carrier := carrierCw
      one_mem' := by simpa using htermCw 1 0
      mul_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        simp only [evalCw, Finset.sum_mul]
        refine AgrpCw.sum_mem fun i _ ↦ ?_
        simp only [Finset.mul_sum]
        refine AgrpCw.sum_mem fun j _ ↦ ?_
        change (embF (f i) * wCw ^ i.1) * (embF (g j) * wCw ^ j.1) ∈ carrierCw
        obtain ⟨y, hy⟩ := hw_pow_twist_F i.1 (g j)
        have hprod : (embF (f i) * wCw ^ i.1) * (embF (g j) * wCw ^ j.1) =
            embF (f i * y) * wCw ^ (i.1 + j.1) := by
          calc (embF (f i) * wCw ^ i.1) * (embF (g j) * wCw ^ j.1)
              = embF (f i) * ((wCw ^ i.1 * embF (g j)) * wCw ^ j.1) := by simp only [mul_assoc]
            _ = (embF (f i) * embF y) * (wCw ^ i.1 * wCw ^ j.1) := by rw [hy]; simp only [mul_assoc]
            _ = embF (f i * y) * wCw ^ (i.1 + j.1) := by rw [← map_mul, ← pow_add]
        rw [hprod]; exact htermCw (f i * y) (i.1 + j.1)
      zero_mem' := AgrpCw.zero_mem
      add_mem' := fun {u v} hu hv ↦ AgrpCw.add_mem hu hv
      neg_mem' := fun {u} hu ↦ AgrpCw.neg_mem hu }
  have hSCw_fin : Finite ↥SCw := Set.finite_range evalCw
  have hSCw_pot : IsPotent ↥SCw := @isPotent_subring Cw rCw pCw SCw
  have hSCw_comm : ∀ u v : ↥SCw, u * v = v * u :=
    @mul_comm_of_finite_isPotent ↥SCw _ hSCw_fin hSCw_pot
  have hemb_α_mem : embF α ∈ SCw := by change embF α ∈ carrierCw; simpa using htermCw α 0
  have hwCw_mem : wCw ∈ SCw := by change wCw ∈ carrierCw; simpa using htermCw 1 1
  have hcomm_val : w * (ew * (α : A)) = (ew * (α : A)) * w :=
    congrArg (fun z : ↥SCw ↦ z.1.val) (hSCw_comm ⟨wCw, hwCw_mem⟩ ⟨embF α, hemb_α_mem⟩)
  have hlhs : w * (ew * (α : A)) = (μ : A) * w := by
    rw [← mul_assoc, NonUnitalSubring.mem_center_iff.mp hew_cent w, hew_w, hw_α]
  have hrhs : (ew * (α : A)) * w = (α : A) * w := by
    rw [(NonUnitalSubring.mem_center_iff.mp hew_cent (α : A)).symm, mul_assoc, hew_w]
  rw [hlhs, hrhs] at hcomm_val
  have hdiff_w : (((α - μ : F) : A)) * w = 0 := by
    change ((α : A) - (μ : A)) * w = 0; rw [sub_mul]; exact sub_eq_zero.mpr hcomm_val.symm
  have hαμ_ne : α - μ ≠ 0 := sub_ne_zero.mpr hμα.symm
  let u_inv : F := (Units.mk0 (α - μ) hαμ_ne)⁻¹.val
  have hu_mul : u_inv * (α - μ) = 1 := Units.inv_mul (Units.mk0 (α - μ) hαμ_ne)
  have hw_zero : w = 0 := by
    calc w = (((u_inv * (α - μ) : F) : A)) * w := by rw [hu_mul]; exact (one_mul w).symm
      _ = (u_inv : A) * (((α - μ : F) : A) * w) := by rw [Subring.coe_mul, mul_assoc]
      _ = 0 := by rw [hdiff_w, mul_zero]
  exact hw0 hw_zero

private lemma centralCornerCardLt {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime)
    (hchar : ∀ z : A, p • z = 0) {a : A} {d : ℕ} (hd : 0 < d) (had : a ^ (p ^ d) = a)
    (hfin : Finite ↥(Subring.closure ({a} : Set A)))
    {e : A} (he_idem : IsIdempotentElem e) (he_cent : e ∈ NonUnitalSubring.center A)
    {uF vF : ↥(Subring.closure ({a} : Set A))} (huv_ne : uF ≠ vF)
    (huv_eq : e * uF.1 = e * vF.1) :
    let _ : Ring (CentralCorner A e) := centralCornerRing he_idem he_cent
    Nat.card ↥(Subring.closure ({(⟨e * a, by rw [← mul_assoc, he_idem.eq]⟩ : CentralCorner A e)} :
      Set (CentralCorner A e))) < Nat.card ↥(Subring.closure ({a} : Set A)) := by
  classical
  let _ : Ring (CentralCorner A e) := centralCornerRing he_idem he_cent
  have hchar1 : ∀ z : CentralCorner A e, p • z = 0 := fun z ↦ CentralCorner.ext (hchar z.val)
  let proj : ↥(Subring.closure ({a} : Set A)) →+* CentralCorner A e :=
    (centralCornerUnitalProjHom he_idem he_cent).comp (Subring.subtype _)
  let aF : ↥(Subring.closure ({a} : Set A)) := ⟨a, Subring.subset_closure rfl⟩
  let a1 : CentralCorner A e := proj aF
  have htop_a : Subring.closure ({aF} : Set _) = ⊤ := by
    rw [eq_top_iff]; intro z _
    let liftSub : Subring A :=
      (Subring.closure ({aF} : Set _)).map (Subring.subtype (Subring.closure ({a} : Set A)))
    have hle : Subring.closure ({a} : Set A) ≤ liftSub :=
      Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ⟨aF, Subring.subset_closure rfl, rfl⟩)
    obtain ⟨u, hu, huz⟩ := hle z.2
    exact (Subtype.ext huz : u = z) ▸ hu
  have hcl : Subring.closure ({a1} : Set (CentralCorner A e)) = (⊤ : Subring _).map proj := by
    rw [← htop_a, proj.map_closure, Set.image_singleton]
  have ha1_pd : a1 ^ (p ^ d) = a1 := by
    rw [← map_pow]; ext; change e * (a ^ (p ^ d)) = e * a; rw [had]
  have hfin1 : Finite ↥(Subring.closure ({a1} : Set (CentralCorner A e))) :=
    finite_subring_closure_singleton_of_pow_eq hp hchar1 hd ha1_pd
  let _ : Fintype ↥(Subring.closure ({a} : Set A)) := Fintype.ofFinite _
  let _ : Fintype ↥(Subring.closure ({a1} : Set (CentralCorner A e))) := Fintype.ofFinite _
  let surj : ↥(Subring.closure ({a} : Set A)) →
      ↥(Subring.closure ({a1} : Set (CentralCorner A e))) :=
    fun z ↦ ⟨proj z, by rw [hcl]; exact ⟨z, trivial, rfl⟩⟩
  have hsurj : Function.Surjective surj := by
    rintro ⟨w, hw⟩; rw [hcl] at hw; obtain ⟨z, _, rfl⟩ := hw; exact ⟨z, rfl⟩
  have hnot_inj : ¬ Function.Injective surj := fun hinj ↦
    huv_ne (hinj (Subtype.ext (CentralCorner.ext huv_eq)))
  change Nat.card ↥(Subring.closure ({a1} : Set (CentralCorner A e))) <
    Nat.card ↥(Subring.closure ({a} : Set A))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective surj hsurj hnot_inj

private theorem mul_comm_of_potent_fp_aux :
    ∀ m : ℕ, ∀ {A : Type*} [Ring A] [IsPotent A] {p : ℕ}, p.Prime →
      (∀ z : A, p • z = 0) → ∀ (a b : A),
      Nat.card ↥(Subring.closure ({a} : Set A)) = m → a * b = b * a := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A _ _ p hp hchar a b hm
    obtain ⟨d, hd, had⟩ := exists_pow_prime_pow_eq_self hp hchar a
    have hfin : Finite ↥(Subring.closure ({a} : Set A)) :=
      finite_subring_closure_singleton_of_pow_eq hp hchar hd had
    by_cases hno_idem : ∀ e : ↥(Subring.closure ({a} : Set A)),
        IsIdempotentElem e → e = 0 ∨ e = 1
    · exact mul_comm_potent_fp_of_domain_closure hp hchar hfin hno_idem
    · push Not at hno_idem
      obtain ⟨eF, heF_idem, heF0, heF1⟩ := hno_idem
      let e : A := eF.1
      have he_idem : IsIdempotentElem e := congrArg Subtype.val heF_idem
      have he_cent : e ∈ NonUnitalSubring.center A :=
        PaperLib.IsIdempotentElem.mem_center_of_isReversible he_idem
      have h1e_idem : IsIdempotentElem (1 - e) := he_idem.one_sub
      have h1e_cent : 1 - e ∈ NonUnitalSubring.center A := by
        rw [NonUnitalSubring.mem_center_iff]; intro w
        rw [mul_sub, sub_mul, mul_one, one_mul, NonUnitalSubring.mem_center_iff.mp he_cent w]
      let r1 : Ring (CentralCorner A e) := centralCornerRing he_idem he_cent
      let r2 : Ring (CentralCorner A (1 - e)) := centralCornerRing h1e_idem h1e_cent
      let p1 : @IsPotent (CentralCorner A e) r1.toSemigroup :=
        isPotent_centralCorner he_idem he_cent
      let p2 : @IsPotent (CentralCorner A (1 - e)) r2.toSemigroup :=
        isPotent_centralCorner h1e_idem h1e_cent
      have hchar1 : ∀ z : CentralCorner A e, p • z = 0 := fun z ↦ CentralCorner.ext (hchar z.val)
      have hchar2 : ∀ z : CentralCorner A (1 - e), p • z = 0 :=
        fun z ↦ CentralCorner.ext (hchar z.val)
      have hlt1 := centralCornerCardLt hp hchar hd had hfin he_idem he_cent heF1
        (by change e * e = e * 1; rw [he_idem.eq, mul_one])
      have hlt2 := centralCornerCardLt hp hchar hd had hfin h1e_idem h1e_cent heF0 (by
        change (1 - e) * e = (1 - e) * 0
        rw [sub_mul, one_mul, he_idem.eq, sub_self, mul_zero])
      rw [hm] at hlt1 hlt2
      have hcomm1 := @ih _ hlt1 (CentralCorner A e) r1 p1 p hp hchar1
        ⟨e * a, by rw [← mul_assoc, he_idem.eq]⟩ ⟨e * b, by rw [← mul_assoc, he_idem.eq]⟩ rfl
      have hcomm2 := @ih _ hlt2 (CentralCorner A (1 - e)) r2 p2 p hp hchar2
        ⟨(1 - e) * a, by rw [← mul_assoc, h1e_idem.eq]⟩
        ⟨(1 - e) * b, by rw [← mul_assoc, h1e_idem.eq]⟩ rfl
      have hex := centralCorner_mul_eq_of_comm he_idem he_cent (congrArg CentralCorner.val hcomm1)
      have h1ex :=
        centralCorner_mul_eq_of_comm h1e_idem h1e_cent (congrArg CentralCorner.val hcomm2)
      calc a * b = e * (a * b) + (1 - e) * (a * b) := by rw [← add_mul, add_sub_cancel, one_mul]
        _ = e * (b * a) + (1 - e) * (b * a) := by rw [hex, h1ex]
        _ = b * a := by rw [← add_mul, add_sub_cancel, one_mul]

private theorem mul_comm_of_potent_fp {A : Type*} [Ring A] [IsPotent A] {p : ℕ}
    (hp : p.Prime) (hchar : ∀ z : A, p • z = 0) (a b : A) :
    a * b = b * a :=
  mul_comm_of_potent_fp_aux (Nat.card ↥(Subring.closure ({a} : Set A))) hp hchar a b rfl

end PotentFpAlgebra

/-! ### 4. Jacobson's Potent Commutativity Theorem -/

section JacobsonTheorem

private lemma mul_comm_nonUnital_potent_of_prime_nsmul {P : Type*} [NonUnitalRing P] [IsPotent P]
    {p : ℕ} (hp : p.Prime) (hchar : ∀ z : P, p • z = 0) (x y : P) :
    x * y = y * x := by
  obtain ⟨nx, hnx, hx_eq⟩ := IsPotent.exists_ppow_eq x
  obtain ⟨ny, hny, hy_eq⟩ := IsPotent.exists_ppow_eq y
  let ex : P := ppow x ⟨(nx : ℕ) - 1, Nat.sub_pos_of_lt hnx⟩
  let ey : P := ppow y ⟨(ny : ℕ) - 1, Nat.sub_pos_of_lt hny⟩
  have hex_idem : IsIdempotentElem ex := isIdempotentElem_ppow_pred_of_ppow_eq hnx hx_eq
  have hey_idem : IsIdempotentElem ey := isIdempotentElem_ppow_pred_of_ppow_eq hny hy_eq
  have hex_cent : ex ∈ NonUnitalSubring.center P := ppow_pred_mem_center_of_ppow_eq hnx hx_eq
  have hey_cent : ey ∈ NonUnitalSubring.center P := ppow_pred_mem_center_of_ppow_eq hny hy_eq
  have hex_x : ex * x = x := ppow_pred_mul_self_of_ppow_eq hnx hx_eq
  have hey_y : ey * y = y := ppow_pred_mul_self_of_ppow_eq hny hy_eq
  let e : P := ex + ey - ex * ey
  have hex_ey_comm : ex * ey = ey * ex := (NonUnitalSubring.mem_center_iff.mp hex_cent ey).symm
  have he_cent : e ∈ NonUnitalSubring.center P :=
    NonUnitalSubring.sub_mem _ (NonUnitalSubring.add_mem _ hex_cent hey_cent)
      (NonUnitalSubring.mul_mem _ hex_cent hey_cent)
  have he_ex : e * ex = ex := by
    calc e * ex = ex * ex + ey * ex - (ex * ey) * ex := by rw [sub_mul, add_mul]
      _ = ex + ex * ey - ex * (ex * ey) := by
          rw [hex_idem.eq, ← hex_ey_comm, mul_assoc, hex_ey_comm]
      _ = ex := by rw [← mul_assoc, hex_idem.eq, add_sub_cancel_right]
  have he_ey : e * ey = ey := by
    calc e * ey = ex * ey + ey * ey - (ex * ey) * ey := by rw [sub_mul, add_mul]
      _ = ex * ey + ey - ex * ey := by rw [hey_idem.eq, mul_assoc, hey_idem.eq]
      _ = ey := add_sub_cancel_left (ex * ey) ey
  have he_idem : IsIdempotentElem e := by
    change e * e = e
    rw [mul_sub, mul_add, ← mul_assoc, he_ex, he_ey]
  have hex_e : e * x = x := by rw [← hex_x, ← mul_assoc, he_ex]
  have hey_e : e * y = y := by rw [← hey_y, ← mul_assoc, he_ey]
  let rC : Ring (CentralCorner P e) := centralCornerRing he_idem he_cent
  let pC : @IsPotent (CentralCorner P e) rC.toSemigroup := isPotent_centralCorner he_idem he_cent
  have hcharC : ∀ z : CentralCorner P e, p • z = 0 := fun z ↦ CentralCorner.ext (hchar z.val)
  exact congrArg CentralCorner.val
    (@mul_comm_of_potent_fp (CentralCorner P e) rC pC p hp hcharC ⟨x, hex_e⟩ ⟨y, hey_e⟩)

private def nsmulAnnIdeal {R : Type*} [NonUnitalRing R] (n : ℕ) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {z : R | n • z = 0} (smul_zero n)
    (fun {a b} (ha : n • a = 0) (hb : n • b = 0) ↦ by
      change n • (a + b) = 0; rw [smul_add, ha, hb, add_zero])
    (fun {a} (ha : n • a = 0) ↦ by change n • (-a) = 0; rw [smul_neg, ha, neg_zero])
    (fun {a b} (hb : n • b = 0) ↦ by change n • (a * b) = 0; rw [← mul_smul_comm, hb, mul_zero])
    (fun {a b} (ha : n • a = 0) ↦ by change n • (a * b) = 0; rw [← smul_mul_assoc, ha, zero_mul])

private lemma mem_nsmulAnnSubring_iff {R : Type*} [NonUnitalRing R] {n : ℕ} {z : R} :
    z ∈ (nsmulAnnIdeal n).toNonUnitalSubring ↔ n • z = 0 := by
  rw [TwoSidedIdeal.mem_toNonUnitalSubring]; simp [nsmulAnnIdeal]

private lemma eq_zero_of_coprime_nsmul_eq_zero {G : Type*} [AddCommGroup G] {a b : ℕ}
    (hcop : Nat.Coprime a b) {c : G} (ha : a • c = 0) (hb : b • c = 0) : c = 0 := by
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  calc c = ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) • c := by rw [← hbez, one_zsmul]
    _ = ((a : ℤ) * Nat.gcdA a b) • c + ((b : ℤ) * Nat.gcdB a b) • c := add_zsmul c _ _
    _ = Nat.gcdA a b • ((a : ℤ) • c) + Nat.gcdB a b • ((b : ℤ) • c) := by
        rw [mul_comm (a : ℤ), mul_zsmul, mul_comm (b : ℤ), mul_zsmul]
    _ = 0 := by rw [natCast_zsmul, ha, natCast_zsmul, hb, smul_zero, smul_zero, add_zero]

private lemma coe_nonUnitalSubring_ppow {R : Type*} [NonUnitalRing R] (S : NonUnitalSubring R)
    (u : ↥S) (r : ℕ+) : ((ppow u r : ↥S) : R) = ppow (u : R) r := by
  induction r using PNat.recOn with
  | one => rfl
  | succ r ihr => rw [ppow_succ, ppow_succ]; exact congrArg (· * (u : R)) ihr

private lemma isPotent_nonUnitalSubring {R : Type*} [NonUnitalRing R] [IsPotent R]
    (S : NonUnitalSubring R) : IsPotent ↥S :=
  ⟨fun u ↦ let ⟨m, hm, hum⟩ := IsPotent.exists_ppow_eq (u : R)
    ⟨m, hm, Subtype.ext ((coe_nonUnitalSubring_ppow S u m).trans hum)⟩⟩

private lemma p_nsmul_eq_zero_of_potent_prime_pow_nsmul :
    ∀ k : ℕ, ∀ {P : Type*} [NonUnitalRing P] [IsPotent P] {p : ℕ},
      (∀ z : P, (p ^ k) • z = 0) → ∀ z : P, p • z = 0 := by
  intro k; induction k with
  | zero => intro P _ _ p hchar z; rw [show z = 0 by simpa using hchar z, smul_zero]
  | succ k ih =>
    intro P _ _ p hchar z
    rcases Nat.eq_zero_or_pos k with rfl | _hk_pos
    · simpa using hchar z
    · have hp2_zero : ∀ x : P, (p ^ 2) • x = 0 := by
        intro x
        let J : TwoSidedIdeal P := nsmulAnnIdeal (p ^ k)
        have hpotJ : IsPotent ↥J.toNonUnitalSubring := isPotent_nonUnitalSubring _
        have hcharJ : ∀ u : ↥J.toNonUnitalSubring, (p ^ k) • u = 0 :=
          fun u ↦ Subtype.ext (mem_nsmulAnnSubring_iff.mp u.2)
        have hpJ := @ih ↥J.toNonUnitalSubring _ hpotJ p hcharJ
        have hpx_mem : p • x ∈ J.toNonUnitalSubring :=
          mem_nsmulAnnSubring_iff.mpr (by rw [← mul_nsmul', ← pow_succ, hchar x])
        have hval := congrArg Subtype.val (hpJ ⟨p • x, hpx_mem⟩)
        change p • (p • x) = 0 at hval; rwa [← mul_nsmul', ← sq] at hval
      obtain ⟨m, hm, hzm⟩ := IsPotent.exists_ppow_eq z
      obtain ⟨r, hr, hpzr⟩ := IsPotent.exists_ppow_eq (p • z)
      let d : ℕ := ((m : ℕ) - 1) * ((r : ℕ) - 1)
      have hd_pos : 0 < d := Nat.mul_pos (Nat.sub_pos_of_lt hm) (Nat.sub_pos_of_lt hr)
      let N : ℕ+ := ⟨d + 1, Nat.succ_pos d⟩
      have hzN : ppow z N = z := ppow_iterate_pred_add_one hm hzm ((r : ℕ) - 1)
      have hpzN : ppow (p • z) N = p • z := by
        have hN' : N = ⟨((r : ℕ) - 1) * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ :=
          PNat.eq (congrArg (· + 1) (Nat.mul_comm _ _))
        rw [hN']; exact ppow_iterate_pred_add_one hr hpzr ((m : ℕ) - 1)
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p (show 2 ≤ (N : ℕ) by change 2 ≤ d + 1; omega)
      calc p • z = (p ^ (N : ℕ)) • ppow z N := by rw [← ppow_nsmul, hpzN]
        _ = q • ((p ^ 2) • z) := by rw [hzN, hq, mul_comm, mul_nsmul']
        _ = 0 := by rw [hp2_zero z, smul_zero]

private theorem mul_comm_of_potent_nsmul_ann :
    ∀ n : ℕ, 0 < n → ∀ {S : Type*} [NonUnitalRing S] [IsPotent S],
      (∀ z : S, n • z = 0) → ∀ a b : S, a * b = b * a := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn_pos S _ _ hn_zero a b
    by_cases hn1 : n = 1
    · rw [show a = 0 by simpa [hn1] using hn_zero a, zero_mul, mul_zero]
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨k, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn_pos.ne' p hp.ne_one
      have hk_pos : 0 < k := by
        by_contra hk0; rw [show k = 0 by omega, pow_zero, one_mul] at hpn; exact hpm hpn
      have hm_pos : 0 < m := by
        by_contra hm0; rw [show m = 0 by omega, mul_zero] at hn_pos; omega
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
      let Sp := ↥(nsmulAnnIdeal (R := S) (p ^ k)).toNonUnitalSubring
      have hpot_Sp : IsPotent Sp := isPotent_nonUnitalSubring _
      have hpk_Sp : ∀ u : Sp, (p ^ k) • u = 0 :=
        fun u ↦ Subtype.ext (mem_nsmulAnnSubring_iff.mp u.2)
      have hp_Sp : ∀ u : Sp, p • u = 0 :=
        @p_nsmul_eq_zero_of_potent_prime_pow_nsmul k Sp _ hpot_Sp p hpk_Sp
      have hcomm_Sp : ∀ u v : Sp, u * v = v * u :=
        @mul_comm_nonUnital_potent_of_prime_nsmul Sp _ hpot_Sp p hp hp_Sp
      have hma_mem : m • a ∈ (nsmulAnnIdeal (R := S) (p ^ k)).toNonUnitalSubring :=
        mem_nsmulAnnSubring_iff.mpr (by rw [← mul_nsmul', hn_zero a])
      have hmb_mem : m • b ∈ (nsmulAnnIdeal (R := S) (p ^ k)).toNonUnitalSubring :=
        mem_nsmulAnnSubring_iff.mpr (by rw [← mul_nsmul', hn_zero b])
      have hm2_comm : (m * m) • (a * b - b * a) = 0 := by
        have hval := congrArg Subtype.val (hcomm_Sp ⟨m • a, hma_mem⟩ ⟨m • b, hmb_mem⟩)
        change (m • a) * (m • b) = (m • b) * (m • a) at hval
        rw [smul_mul_assoc, mul_smul_comm, ← mul_nsmul',
          smul_mul_assoc, mul_smul_comm, ← mul_nsmul'] at hval
        rw [smul_sub, hval, sub_self]
      let Sm := ↥(nsmulAnnIdeal (R := S) m).toNonUnitalSubring
      have hpot_Sm : IsPotent Sm := isPotent_nonUnitalSubring _
      have hm_Sm : ∀ u : Sm, m • u = 0 := fun u ↦ Subtype.ext (mem_nsmulAnnSubring_iff.mp u.2)
      have hm_lt : m < p ^ k * m :=
        lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt hk_pos.ne')
      have hcomm_Sm : ∀ u v : Sm, u * v = v * u := @ih m hm_lt hm_pos Sm _ hpot_Sm hm_Sm
      have hpka_mem : (p ^ k) • a ∈ (nsmulAnnIdeal (R := S) m).toNonUnitalSubring :=
        mem_nsmulAnnSubring_iff.mpr (by rw [← mul_nsmul', mul_comm, hn_zero a])
      have hpkb_mem : (p ^ k) • b ∈ (nsmulAnnIdeal (R := S) m).toNonUnitalSubring :=
        mem_nsmulAnnSubring_iff.mpr (by rw [← mul_nsmul', mul_comm, hn_zero b])
      have hp2k_comm : (p ^ k * p ^ k) • (a * b - b * a) = 0 := by
        have hval := congrArg Subtype.val
          (hcomm_Sm ⟨(p ^ k) • a, hpka_mem⟩ ⟨(p ^ k) • b, hpkb_mem⟩)
        change ((p ^ k) • a) * ((p ^ k) • b) = ((p ^ k) • b) * ((p ^ k) • a) at hval
        rw [smul_mul_assoc, mul_smul_comm, ← mul_nsmul',
          smul_mul_assoc, mul_smul_comm, ← mul_nsmul'] at hval
        rw [smul_sub, hval, sub_self]
      have hcop_sq : Nat.Coprime (p ^ k * p ^ k) (m * m) :=
        (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
      exact sub_eq_zero.mp (eq_zero_of_coprime_nsmul_eq_zero hcop_sq hp2k_comm hm2_comm)

/-- **Jacobson's Potent Commutativity Theorem** (Jacobson 1945): in any potent non-unital ring `R`
(every `x : R` satisfies `ppow x n = x` for some `n > 1`), multiplication is commutative. -/
theorem IsPotent.mul_comm {R : Type*} [NonUnitalRing R] [IsPotent R] (x y : R) :
    x * y = y * x := by
  obtain ⟨mx, hmx_pos, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (IsPotent.isOfFinAddOrder x)
  obtain ⟨my, hmy_pos, hmy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (IsPotent.isOfFinAddOrder y)
  let M : ℕ := mx * my
  have hM_pos : 0 < M := Nat.mul_pos hmx_pos hmy_pos
  let IM : TwoSidedIdeal R := nsmulAnnIdeal M
  have hx_mem : x ∈ IM.toNonUnitalSubring := mem_nsmulAnnSubring_iff.mpr (by
    calc (mx * my) • x = (my * mx) • x := by rw [Nat.mul_comm]
      _ = my • (mx • x) := mul_nsmul' x my mx
      _ = 0 := by rw [hmx, smul_zero])
  have hy_mem : y ∈ IM.toNonUnitalSubring := mem_nsmulAnnSubring_iff.mpr (by
    change (mx * my) • y = 0; rw [mul_nsmul', hmy, smul_zero])
  have hpot_IM : IsPotent ↥IM.toNonUnitalSubring := isPotent_nonUnitalSubring _
  have hM_IM : ∀ u : ↥IM.toNonUnitalSubring, M • u = 0 :=
    fun u ↦ Subtype.ext (mem_nsmulAnnSubring_iff.mp u.2)
  exact congrArg Subtype.val
    (@mul_comm_of_potent_nsmul_ann M hM_pos ↥IM.toNonUnitalSubring _ hpot_IM hM_IM
      ⟨x, hx_mem⟩ ⟨y, hy_mem⟩)

/-- Explicit constructor upgrading a `NonUnitalRing` satisfying `[IsPotent R]` to a
`NonUnitalCommRing` via Jacobson's potent commutativity theorem. -/
@[expose, instance_reducible]
def IsPotent.nonUnitalCommRing (R : Type*) [NonUnitalRing R] [IsPotent R] :
    NonUnitalCommRing R :=
  { ‹NonUnitalRing R› with mul_comm := IsPotent.mul_comm }

/-- Explicit constructor upgrading a `Ring` satisfying `[IsPotent R]` to a `CommRing` via
Jacobson's potent commutativity theorem. -/
@[expose, instance_reducible]
def IsPotent.commRing (R : Type*) [Ring R] [IsPotent R] : CommRing R :=
  { ‹Ring R› with mul_comm := IsPotent.mul_comm }

/-- In any potent non-unital ring `Q`, if `(p ^ k) • z = 0` for a prime `p` and `k : ℕ`, then
`p • z = 0` and there exists `d > 0` such that `ppow z ⟨p ^ d, _⟩ = z`. -/
theorem IsPotent.exists_ppow_prime_pow_eq_of_prime_pow_nsmul {Q : Type*} [NonUnitalRing Q]
    [IsPotent Q] {p k : ℕ} (hp : p.Prime) {z : Q} (hpz : (p ^ k) • z = 0) :
    p • z = 0 ∧ ∃ d : ℕ, 0 < d ∧ ppow z ⟨p ^ d, pow_pos hp.pos d⟩ = z := by
  let Jpk : TwoSidedIdeal Q := nsmulAnnIdeal (p ^ k)
  have hpot_Jpk : IsPotent ↥Jpk.toNonUnitalSubring := isPotent_nonUnitalSubring _
  have hpk_Jpk : ∀ u : ↥Jpk.toNonUnitalSubring, (p ^ k) • u = 0 :=
    fun u ↦ Subtype.ext (mem_nsmulAnnSubring_iff.mp u.2)
  have hp_Jpk : ∀ u : ↥Jpk.toNonUnitalSubring, p • u = 0 :=
    @p_nsmul_eq_zero_of_potent_prime_pow_nsmul k ↥Jpk.toNonUnitalSubring _ hpot_Jpk p hpk_Jpk
  have hpz1 : p • z = 0 := congrArg Subtype.val (hp_Jpk ⟨z, mem_nsmulAnnSubring_iff.mpr hpz⟩)
  let J : TwoSidedIdeal Q := nsmulAnnIdeal p
  have hpotJ : IsPotent ↥J.toNonUnitalSubring := isPotent_nonUnitalSubring _
  have hredJ : IsNonUnitalReduced ↥J.toNonUnitalSubring := hpotJ.toIsNonUnitalReduced
  have hcharJ : ∀ u : ↥J.toNonUnitalSubring, p • u = 0 :=
    fun u ↦ Subtype.ext (mem_nsmulAnnSubring_iff.mp u.2)
  let zJ : ↥J.toNonUnitalSubring := ⟨z, mem_nsmulAnnSubring_iff.mpr hpz1⟩
  obtain ⟨nz, hnz, hznz⟩ := @IsPotent.exists_ppow_eq ↥J.toNonUnitalSubring _ hpotJ zJ
  let eJ : ↥J.toNonUnitalSubring := ppow zJ ⟨(nz : ℕ) - 1, Nat.sub_pos_of_lt hnz⟩
  have heJ_idem : IsIdempotentElem eJ := isIdempotentElem_ppow_pred_of_ppow_eq hnz hznz
  have heJ_cent : eJ ∈ NonUnitalSubring.center ↥J.toNonUnitalSubring :=
    @ppow_pred_mem_center_of_ppow_eq ↥J.toNonUnitalSubring _ hredJ zJ nz hnz hznz
  have heJ_zJ : eJ * zJ = zJ := ppow_pred_mul_self_of_ppow_eq hnz hznz
  let rC : Ring (CentralCorner ↥J.toNonUnitalSubring eJ) := centralCornerRing heJ_idem heJ_cent
  let pC : @IsPotent (CentralCorner ↥J.toNonUnitalSubring eJ) rC.toSemigroup :=
    @isPotent_centralCorner ↥J.toNonUnitalSubring _ hpotJ eJ heJ_idem heJ_cent
  have hcharC : ∀ u : CentralCorner ↥J.toNonUnitalSubring eJ, p • u = 0 :=
    fun u ↦ CentralCorner.ext (hcharJ u.val)
  let zC : CentralCorner ↥J.toNonUnitalSubring eJ := ⟨zJ, heJ_zJ⟩
  obtain ⟨d, hd, hzd⟩ :=
    @exists_pow_prime_pow_eq_self (CentralCorner ↥J.toNonUnitalSubring eJ) rC pC p hp hcharC zC
  let pd : ℕ+ := ⟨p ^ d, pow_pos hp.pos d⟩
  have hvalC : (ppow zC pd).val = zJ := by rw [ppow_eq_pow]; exact congrArg CentralCorner.val hzd
  rw [val_centralCorner_ppow heJ_idem heJ_cent zC pd] at hvalC
  exact ⟨hpz1, d, hd, (coe_nonUnitalSubring_ppow _ zJ pd).symm.trans (congrArg Subtype.val hvalC)⟩

end JacobsonTheorem

/-! ### 5. Concrete Composite-Characteristic Witness -/

section Witness

/-- `ZMod 6` is uniformly `3`-potent (`x ^ 3 = x` for every `x : ZMod 6`). -/
instance isNPotent_zmod_six_three : IsNPotent (ZMod 6) 3 where
  one_lt := show (1 : ℕ) < 3 by decide
  ppow_eq x := by rw [ppow_eq_pow]; change x ^ 3 = x; revert x; decide

/-- `ZMod 6` is a concrete non-Boolean potent ring of composite characteristic (`x ^ 3 = x` for
every `x : ZMod 6`). -/
instance isPotent_zmod_six : IsPotent (ZMod 6) :=
  IsNPotent.toIsPotent (3 : ℕ+)

/-- `ZMod 6` is not a Boolean ring (`2 ^ 2 = 4 ≠ 2` in `ZMod 6`), witnessing that
`PaperLib.Ring.IsPotent` strictly generalizes Boolean rings. -/
theorem exists_mul_self_ne_zmod_six : ∃ x : ZMod 6, x * x ≠ x :=
  ⟨2, by decide⟩

end Witness

end Ring

end PaperLib
