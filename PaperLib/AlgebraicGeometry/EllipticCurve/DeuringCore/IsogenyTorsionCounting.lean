module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.AlgebraicGeometry.EllipticCurve.SupersingularAut
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

/-!
# Torsion Subgroup Counting for Elliptic Curves

This module counts finite additive subgroups of a given order in `(ℤ/nℤ)²` and in the
`n`-torsion subgroup `W[n]` of an elliptic curve over an algebraically closed field under
standard Lean axioms.

## Main results

- `PaperLib.WeierstrassCurve.natCard_addSubgroup_zmod_sq_eq_sigma` and
  `PaperLib.WeierstrassCurve.natCard_addSubgroup_torsionBy_eq_sigma`: for `1 ≤ n` (invertible
  on `W`), the number of order-`n` subgroups of `(ℤ/nℤ)²` and of `W[n]` equals
  `∑ d ∈ n.divisors, d`.

## References

- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Hansischen Univ. **14** (1941), 197–272.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 106, Springer, 2009.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

open PaperLib.WeierstrassCurve TauCeti

universe u

noncomputable section

/-! ### Section 1: Finite-group torsion subgroup counting -/

section TorsionSubgroupCounting

private lemma addSubgroup_eq_of_le_of_card_eq {G : Type*} [AddCommGroup G]
    {H K : AddSubgroup G} [Finite K] (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) :
    H = K := by
  classical
  have : Finite H :=
    Finite.of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite H
  have hbij : Function.Bijective (AddSubgroup.inclusion hle) :=
    (Fintype.bijective_iff_injective_and_card (AddSubgroup.inclusion hle)).mpr
      ⟨AddSubgroup.inclusion_injective hle,
        by simpa [← Nat.card_eq_fintype_card] using hcard⟩
  ext x
  refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.surjective ⟨x, hx⟩
  have heq : y = x := congrArg Subtype.val hyx
  exact heq ▸ hy

private lemma addSubgroup_eq_prod_of_coprime {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) (K : AddSubgroup (A × B)) :
    K = (K.comap (AddMonoidHom.inl A B)).prod (K.comap (AddMonoidHom.inr A B)) := by
  let m : ℕ := Nat.card A
  let k : ℕ := Nat.card B
  let u : ℤ := Nat.gcdA m k
  let v : ℤ := Nat.gcdB m k
  have huv : (m : ℤ) * u + (k : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab m k
    rw [hcop.gcd_eq_one] at h
    simpa [u, v, m, k] using h.symm
  ext ⟨a, b⟩
  simp only [AddSubgroup.mem_prod, AddSubgroup.mem_comap, AddMonoidHom.inl_apply,
    AddMonoidHom.inr_apply]
  constructor
  · intro hab
    have hma : (m : ℤ) • a = 0 := by rw [natCast_zsmul]; exact card_nsmul_eq_zero'
    have hkb : (k : ℤ) • b = 0 := by rw [natCast_zsmul]; exact card_nsmul_eq_zero'
    have h1 : (a, (0 : B)) = ((k : ℤ) * v) • (a, b) := by
      ext
      · calc a = ((m : ℤ) * u + (k : ℤ) * v) • a := by rw [huv, one_zsmul]
          _ = u • ((m : ℤ) • a) + ((k : ℤ) * v) • a := by
              rw [add_zsmul, mul_comm (m : ℤ) u, mul_zsmul]
          _ = ((k : ℤ) * v) • a := by rw [hma, zsmul_zero, zero_add]
      · change 0 = ((k : ℤ) * v) • b
        rw [mul_comm (k : ℤ) v, mul_zsmul, hkb, zsmul_zero]
    have h2 : ((0 : A), b) = ((m : ℤ) * u) • (a, b) := by
      ext
      · change 0 = ((m : ℤ) * u) • a
        rw [mul_comm (m : ℤ) u, mul_zsmul, hma, zsmul_zero]
      · calc b = ((m : ℤ) * u + (k : ℤ) * v) • b := by rw [huv, one_zsmul]
          _ = ((m : ℤ) * u) • b + v • ((k : ℤ) • b) := by
              rw [add_zsmul, show ((k : ℤ) * v) • b = v • ((k : ℤ) • b) by rw [mul_comm, mul_zsmul]]
          _ = ((m : ℤ) * u) • b := by rw [hkb, zsmul_zero, add_zero]
    exact ⟨h1 ▸ K.zsmul_mem hab ((k : ℤ) * v), h2 ▸ K.zsmul_mem hab ((m : ℤ) * u)⟩
  · rintro ⟨ha, hb⟩
    have hsum : (a, (0 : B)) + ((0 : A), b) = (a, b) := by ext <;> simp
    exact hsum ▸ K.add_mem ha hb

private lemma natCard_addSubgroup_prod_eq_mul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] (hcop : Nat.Coprime (Nat.card A) (Nat.card B))
    {m k : ℕ} (hm : m ∣ Nat.card A) (hk : k ∣ Nat.card B) :
    Nat.card { K : AddSubgroup (A × B) // Nat.card K = m * k } =
      Nat.card { K₁ : AddSubgroup A // Nat.card K₁ = m } *
        Nat.card { K₂ : AddSubgroup B // Nat.card K₂ = k } := by
  classical
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm Nat.card_pos
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk Nat.card_pos
  have hcard_prod : ∀ (K₁ : AddSubgroup A) (K₂ : AddSubgroup B),
      Nat.card ↥(K₁.prod K₂) = Nat.card K₁ * Nat.card K₂ := fun K₁ K₂ ↦ by
    let e : ↥(K₁.prod K₂) ≃ K₁ × K₂ :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_prod]
  let eqv : { K : AddSubgroup (A × B) // Nat.card K = m * k } ≃
      { K₁ : AddSubgroup A // Nat.card K₁ = m } ×
        { K₂ : AddSubgroup B // Nat.card K₂ = k } :=
    { toFun := fun ⟨K, hK⟩ ↦
        let K₁ := K.comap (AddMonoidHom.inl A B)
        let K₂ := K.comap (AddMonoidHom.inr A B)
        have hmul : Nat.card K₁ * Nat.card K₂ = m * k := by
          rw [← hcard_prod K₁ K₂, ← addSubgroup_eq_prod_of_coprime hcop K, hK]
        have hm1 : m ∣ Nat.card K₁ :=
          ((hcop.coprime_dvd_left hm).coprime_dvd_right
            (AddSubgroup.card_addSubgroup_dvd_card K₂)).dvd_of_dvd_mul_right ⟨k, hmul⟩
        have hk2 : k ∣ Nat.card K₂ :=
          ((hcop.symm.coprime_dvd_left hk).coprime_dvd_right
            (AddSubgroup.card_addSubgroup_dvd_card K₁)).dvd_of_dvd_mul_left
            ⟨m, (mul_comm m k ▸ hmul : _)⟩
        have hm_le : m ≤ Nat.card K₁ := Nat.le_of_dvd Nat.card_pos hm1
        have hk_le : k ≤ Nat.card K₂ := Nat.le_of_dvd Nat.card_pos hk2
        (⟨K₁, by nlinarith⟩, ⟨K₂, by nlinarith⟩)
      invFun := fun ⟨⟨K₁, h1⟩, ⟨K₂, h2⟩⟩ ↦ ⟨K₁.prod K₂, by rw [hcard_prod, h1, h2]⟩
      left_inv := fun ⟨K, _⟩ ↦ Subtype.ext (addSubgroup_eq_prod_of_coprime hcop K).symm
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
        ext x <;> simp [AddSubgroup.mem_prod, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply] }
  rw [Nat.card_congr eqv, Nat.card_prod]

private lemma natCard_addSubgroup_congr {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) (n : ℕ) :
    Nat.card { K : AddSubgroup G₁ // Nat.card K = n } =
      Nat.card { K : AddSubgroup G₂ // Nat.card K = n } := by
  let eqv : { K : AddSubgroup G₁ // Nat.card K = n } ≃
      { K : AddSubgroup G₂ // Nat.card K = n } :=
    { toFun := fun ⟨K, hK⟩ ↦
        ⟨K.map e.toAddMonoidHom, hK ▸
          (Nat.card_congr (K.equivMapOfInjective e.toAddMonoidHom e.injective).toEquiv).symm⟩
      invFun := fun ⟨K, hK⟩ ↦
        ⟨K.map e.symm.toAddMonoidHom, hK ▸
          (Nat.card_congr
            (K.equivMapOfInjective e.symm.toAddMonoidHom e.symm.injective).toEquiv).symm⟩
      left_inv := fun ⟨K, _⟩ ↦ Subtype.ext <| by ext x; simp [AddSubgroup.mem_map]
      right_inv := fun ⟨K, _⟩ ↦ Subtype.ext <| by ext y; simp [AddSubgroup.mem_map] }
  exact Nat.card_congr eqv

private lemma natCard_addSubgroup_zmod_sq_mul_of_coprime {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hcop : Nat.Coprime m k) :
    Nat.card { K : AddSubgroup (ZMod (m * k) × ZMod (m * k)) // Nat.card K = m * k } =
      Nat.card { K : AddSubgroup (ZMod m × ZMod m) // Nat.card K = m } *
        Nat.card { K : AddSubgroup (ZMod k × ZMod k) // Nat.card K = k } := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  have : NeZero (m * k) := ⟨by nlinarith⟩
  let e1 : ZMod (m * k) ≃+ ZMod m × ZMod k := (ZMod.chineseRemainder hcop).toAddEquiv
  let e : ZMod (m * k) × ZMod (m * k) ≃+ (ZMod m × ZMod m) × (ZMod k × ZMod k) :=
    (AddEquiv.prodCongr e1 e1).trans
      { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  rw [natCard_addSubgroup_congr e (m * k)]
  have hcop2 : Nat.Coprime (Nat.card (ZMod m × ZMod m)) (Nat.card (ZMod k × ZMod k)) := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, ← sq, ← sq]
    exact hcop.pow 2 2
  have hm2 : m ∣ Nat.card (ZMod m × ZMod m) := by
    rw [Nat.card_prod, Nat.card_zmod]; exact dvd_mul_right m m
  have hk2 : k ∣ Nat.card (ZMod k × ZMod k) := by
    rw [Nat.card_prod, Nat.card_zmod]; exact dvd_mul_right k k
  exact natCard_addSubgroup_prod_eq_mul hcop2 hm2 hk2

private lemma exists_addOrderOf_eq_prime_pow_of_card_torsionBy_le {q : ℕ} (hq : q.Prime) :
    ∀ (e : ℕ) {K : Type*} [AddCommGroup K] [Finite K],
      Nat.card K = q ^ e → Nat.card (AddSubgroup.torsionBy K (q : ℤ)) ≤ q →
      ∃ x : K, addOrderOf x = q ^ e := by
  intro e
  induction e with
  | zero => intro K _ _ _ _; exact ⟨0, by simp⟩
  | succ e ih =>
    intro K _ _ hcard htor
    classical
    have : Fact q.Prime := ⟨hq⟩
    let _ := Fintype.ofFinite K
    have hdvd_q : q ∣ Fintype.card K := by
      rw [← Nat.card_eq_fintype_card, hcard]
      exact dvd_pow_self q (Nat.succ_ne_zero e)
    by_cases he0 : e = 0
    · subst he0
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q hdvd_q
      exact ⟨x, by simpa using hx⟩
    · obtain ⟨y₀, hy₀⟩ := exists_prime_addOrderOf_dvd_card q hdvd_q
      have hy₀_mem : y₀ ∈ AddSubgroup.torsionBy K (q : ℤ) := by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← hy₀]
        exact addOrderOf_nsmul_eq_zero y₀
      have htor_gt1 : 1 < Nat.card (AddSubgroup.torsionBy K (q : ℤ)) := by
        rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
        refine ⟨0, ⟨y₀, hy₀_mem⟩, fun h ↦ ?_⟩
        have h0 : y₀ = 0 := (congrArg Subtype.val h).symm
        rw [h0, addOrderOf_zero] at hy₀
        exact hq.ne_one hy₀.symm
      have htor_dvd : Nat.card (AddSubgroup.torsionBy K (q : ℤ)) ∣ q ^ (e + 1) := by
        rw [← hcard]; exact AddSubgroup.card_addSubgroup_dvd_card _
      have htor_eq_q : Nat.card (AddSubgroup.torsionBy K (q : ℤ)) = q := by
        obtain ⟨k, _, hcard_k⟩ := (Nat.dvd_prime_pow hq).mp htor_dvd
        have hk0 : k ≠ 0 := fun hk0 ↦ by rw [hk0, pow_zero] at hcard_k; omega
        have hk1 : k ≤ 1 := by
          by_contra hk2
          have hlt : q ^ 1 < q ^ k := Nat.pow_lt_pow_right hq.one_lt (by omega)
          rw [pow_one, ← hcard_k] at hlt; omega
        have : k = 1 := by omega
        subst this; simpa using hcard_k
      let φ : K →+ K := nsmulAddMonoidHom q
      have hker : φ.ker = AddSubgroup.torsionBy K (q : ℤ) := by
        ext x; simp [φ]
      have hcard_mul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
      have hcard_range : Nat.card φ.range = q ^ e := by
        rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, hker, htor_eq_q,
          hcard, pow_succ] at hcard_mul
        exact mul_right_cancel₀ hq.ne_zero hcard_mul.symm
      have htor_range_le : Nat.card (AddSubgroup.torsionBy φ.range (q : ℤ)) ≤ q := by
        have hle : Nat.card (AddSubgroup.torsionBy φ.range (q : ℤ)) ≤
            Nat.card (AddSubgroup.torsionBy K (q : ℤ)) :=
          Nat.card_le_card_of_injective
            (fun z ↦ (⟨z.1.1, AddSubgroup.torsionBy.nsmul_iff.mpr
              (congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp z.2))⟩ :
              AddSubgroup.torsionBy K (q : ℤ)))
            (fun z₁ z₂ hab ↦ Subtype.ext (Subtype.ext
              (congrArg (fun w : AddSubgroup.torsionBy K (q : ℤ) ↦ (w : K)) hab)))
        exact hle.trans htor_eq_q.le
      obtain ⟨z, hz⟩ := ih hcard_range htor_range_le
      obtain ⟨x, hx⟩ := z.2
      have hxz : addOrderOf (q • x) = q ^ e := by
        have hmem : q • x ∈ φ.range := ⟨x, rfl⟩
        have h1 : addOrderOf (⟨q • x, hmem⟩ : φ.range) = q ^ e :=
          (Subtype.ext hx : (⟨q • x, hmem⟩ : φ.range) = z).symm ▸ hz
        simpa [AddSubgroup.addOrderOf_coe] using h1
      have hord_dvd : addOrderOf x ∣ q ^ (e + 1) := by
        rw [← hcard, Nat.card_eq_fintype_card]; exact addOrderOf_dvd_card
      obtain ⟨m, _, hm_eq⟩ := (Nat.dvd_prime_pow hq).mp hord_dvd
      have hns : addOrderOf (q • x) = addOrderOf x / Nat.gcd (addOrderOf x) q :=
        addOrderOf_nsmul' x hq.ne_zero
      have hm_ne0 : m ≠ 0 := fun h0 ↦ by
        rw [hm_eq, h0, pow_zero, Nat.gcd_one_left, Nat.div_one] at hns
        rw [hns] at hxz
        have hlt : 1 < q ^ e := one_lt_pow₀ hq.one_lt he0
        omega
      have hgcd : Nat.gcd (q ^ m) q = q := Nat.gcd_eq_right (dvd_pow_self q hm_ne0)
      rw [hm_eq, hgcd, show q ^ m = q ^ (m - 1) * q from by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne0), pow_succ],
        Nat.mul_div_cancel _ hq.pos] at hns
      have hm_eq_e : m - 1 = e := Nat.pow_right_injective hq.one_lt (hns.symm.trans hxz)
      exact ⟨x, by rw [hm_eq, show m = e + 1 by omega]⟩

private lemma zmod_nsmul_eq_zero_iff_castHom {n d : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (hd0 : 0 < d) (a : ZMod n) :
    (n / d) • a = 0 ↔ ZMod.castHom hd (ZMod d) a = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero d := ⟨hd0.ne'⟩
  have ha : (n / d) • a = ((n / d * a.val : ℕ) : ZMod n) := by
    rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hc : ZMod.castHom hd (ZMod d) a = (a.val : ZMod d) := by
    rw [ZMod.castHom_apply, ← ZMod.natCast_zmod_val a, ZMod.cast_natCast hd, ZMod.natCast_zmod_val]
  rw [ha, hc, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  have hn_eq : n = (n / d) * d := (Nat.div_mul_cancel hd).symm
  rw [show (n ∣ (n / d) * a.val) = ((n / d) * d ∣ (n / d) * a.val) from congrArg (· ∣ _) hn_eq,
    Nat.mul_dvd_mul_iff_left (Nat.div_pos (Nat.le_of_dvd hn hd) hd0)]

private lemma natCard_zmod_pow_succ_q_torsion {q m : ℕ} (hq : q.Prime) :
    Nat.card { c : ZMod (q ^ (m + 1)) // q • c = 0 } = q := by
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero (q ^ (m + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let π₀ : ZMod (q ^ (m + 1)) →+ ZMod (q ^ m) :=
    (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))).toAddMonoidHom
  have hsurj : Function.Surjective π₀ := fun y ↦
    ⟨(y.val : ZMod (q ^ (m + 1))), by
      change (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))) _ = y
      rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow q (Nat.le_succ m)),
        ZMod.natCast_zmod_val]⟩
  have hdiv : q ^ (m + 1) / q ^ m = q := by
    rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hq.pos m)]
  have heq : { c : ZMod (q ^ (m + 1)) // q • c = 0 } ≃ π₀.ker :=
    Equiv.subtypeEquivRight fun c ↦ by
      have hz := zmod_nsmul_eq_zero_iff_castHom (pow_dvd_pow q (Nat.le_succ m))
        (pow_pos hq.pos (m + 1)) (pow_pos hq.pos m) c
      rw [AddMonoidHom.mem_ker]
      rwa [hdiv] at hz
  have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π₀.ker
  have hq_card : Nat.card (ZMod (q ^ (m + 1)) ⧸ π₀.ker) = q ^ m := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π₀ hsurj).toEquiv,
      Nat.card_zmod]
  rw [hq_card] at hmul
  have htot : Nat.card (ZMod (q ^ (m + 1))) = q ^ m * q := by rw [Nat.card_zmod, pow_succ]
  rw [htot] at hmul
  rw [Nat.card_congr heq]
  exact mul_left_cancel₀ (pow_ne_zero m hq.ne_zero) hmul.symm

private lemma zmod_cyclic_equiv {G : Type*} [AddCommGroup G] (K : AddSubgroup G)
    {x₀ : G} {n : ℕ} (hn : 0 < n) (hx₀_ord : addOrderOf x₀ = n)
    (hK_eq : K = AddSubgroup.zmultiples x₀) (hK_card : Nat.card K = n) :
    ∃ e : ZMod n ≃ K,
      (∀ c : ZMod n, (e c).1 = c.val • x₀) ∧
      (∀ (k : ℕ) (c : ZMod n), k • (e c).1 = 0 ↔ k • c = 0) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite K := Nat.finite_of_card_ne_zero (hK_card.symm ▸ hn.ne')
  let f : ZMod n → K := fun c ↦
    ⟨c.val • x₀, hK_eq ▸ AddSubgroup.mem_zmultiples_iff.mpr ⟨(c.val : ℤ), natCast_zsmul x₀ _⟩⟩
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ by
    have hpt : c₁.val • x₀ = c₂.val • x₀ := congrArg Subtype.val h
    wlog hle : c₁.val ≤ c₂.val generalizing c₁ c₂
    · exact (this c₂ c₁ h.symm hpt.symm (le_of_not_ge hle)).symm
    have hdiff : (c₂.val - c₁.val) • x₀ = 0 := by
      apply add_right_cancel (b := c₁.val • x₀)
      rw [← add_nsmul, Nat.sub_add_cancel hle, hpt, zero_add]
    have hdvd : n ∣ c₂.val - c₁.val := by
      have h0 := addOrderOf_dvd_of_nsmul_eq_zero hdiff
      rwa [hx₀_ord] at h0
    have hsub : c₂.val - c₁.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt c₂))
    exact ZMod.val_injective n (by omega)
  let _ := Fintype.ofFinite K
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hK_card]⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun c ↦ rfl, fun k c ↦ ?_⟩
  change k • (c.val • x₀) = 0 ↔ k • c = 0
  rw [← mul_nsmul', ← addOrderOf_dvd_iff_nsmul_eq_zero,
    show k • c = ((k * c.val : ℕ) : ZMod n) from by
      rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val],
    ZMod.natCast_eq_zero_iff]
  constructor
  · intro h; rwa [hx₀_ord] at h
  · intro h; rwa [hx₀_ord]

private lemma natCard_zmod_pow_succ_cyclic_subgroups {q m : ℕ} (hq : q.Prime) :
    Nat.card { K : AddSubgroup (ZMod (q ^ (m + 1)) × ZMod (q ^ (m + 1))) //
      Nat.card K = q ^ (m + 1) ∧
        ∃ x : ZMod (q ^ (m + 1)) × ZMod (q ^ (m + 1)),
          addOrderOf x = q ^ (m + 1) ∧ K = AddSubgroup.zmultiples x } =
      q ^ (m + 1) + q ^ m := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q ^ (m + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let G := ZMod (q ^ (m + 1)) × ZMod (q ^ (m + 1))
  let π : ZMod (q ^ (m + 1)) →+ ZMod q :=
    (ZMod.castHom (dvd_pow_self q (Nat.succ_ne_zero m)) (ZMod q)).toAddMonoidHom
  have hπ_surj : Function.Surjective π := fun y ↦
    ⟨(y.val : ZMod (q ^ (m + 1))), by
      change (ZMod.castHom (dvd_pow_self q (Nat.succ_ne_zero m)) (ZMod q)) _ = y
      rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self q (Nat.succ_ne_zero m)),
        ZMod.natCast_zmod_val]⟩
  have hπ_ker : Nat.card π.ker = q ^ m := by
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
    have hq_card : Nat.card (ZMod (q ^ (m + 1)) ⧸ π.ker) = q := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv,
        Nat.card_zmod]
    rw [hq_card] at hmul
    have htot : Nat.card (ZMod (q ^ (m + 1))) = q * q ^ m := by rw [Nat.card_zmod, pow_succ']
    rw [htot] at hmul
    exact mul_left_cancel₀ hq.ne_zero hmul.symm
  have hdiv_pow : q ^ (m + 1) / q = q ^ m := by
    rw [pow_succ', Nat.mul_div_cancel_left _ hq.pos]
  have hns_ker : ∀ a : ZMod (q ^ (m + 1)), q ^ m • a = 0 ↔ a ∈ π.ker := fun a ↦ by
    have hz := zmod_nsmul_eq_zero_iff_castHom (dvd_pow_self q (Nat.succ_ne_zero m))
      (pow_pos hq.pos (m + 1)) hq.pos a
    rw [AddMonoidHom.mem_ker]
    rwa [hdiv_pow] at hz
  have hG_pow : ∀ x : G, q ^ (m + 1) • x = 0 := fun x ↦ by
    ext
    · exact show q ^ (m + 1) • x.1 = 0 by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · exact show q ^ (m + 1) • x.2 = 0 by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hord_iff : ∀ x : G, addOrderOf x = q ^ (m + 1) ↔ q ^ m • x ≠ 0 := fun x ↦ by
    have hdvd : addOrderOf x ∣ q ^ (m + 1) := addOrderOf_dvd_of_nsmul_eq_zero (hG_pow x)
    constructor
    · intro hord h0
      have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
      rw [hord] at hd
      have hle := Nat.le_of_dvd (pow_pos hq.pos m) hd
      have hlt : q ^ m < q ^ (m + 1) := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self m)
      omega
    · intro hne
      obtain ⟨r, _, hreq⟩ := (Nat.dvd_prime_pow hq).mp hdvd
      have hrm : r = m + 1 := by
        by_contra hlt
        exact hne (addOrderOf_dvd_iff_nsmul_eq_zero.mp (hreq ▸ pow_dvd_pow q (by omega)))
      exact hreq.trans (congrArg (q ^ ·) hrm)
  let Gen := { x : G // addOrderOf x = q ^ (m + 1) }
  let Cyc := { K : AddSubgroup G // Nat.card K = q ^ (m + 1) ∧
    ∃ x : G, addOrderOf x = q ^ (m + 1) ∧ K = AddSubgroup.zmultiples x }
  have hNonGen_card : Nat.card { x : G // q ^ m • x = 0 } = q ^ (2 * m) := by
    let eqvNG : { x : G // q ^ m • x = 0 } ≃ π.ker × π.ker :=
      { toFun := fun ⟨x, hx⟩ ↦
          (⟨x.1, (hns_ker x.1).mp (congrArg Prod.fst hx)⟩,
           ⟨x.2, (hns_ker x.2).mp (congrArg Prod.snd hx)⟩)
        invFun := fun ⟨a, b⟩ ↦ ⟨(a.1, b.1), Prod.ext ((hns_ker a.1).mpr a.2)
          ((hns_ker b.1).mpr b.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eqvNG, Nat.card_prod, hπ_ker, ← pow_add, two_mul]
  have hGen_card : Nat.card Gen = q ^ (2 * m + 2) - q ^ (2 * m) := by
    let _ := Fintype.ofFinite G
    have hGen_eq : Fintype.card Gen = Fintype.card { x : G // ¬ q ^ m • x = 0 } :=
      Fintype.card_congr (Equiv.subtypeEquivRight hord_iff)
    have hG_card : Fintype.card G = q ^ (2 * m + 2) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_zmod, ← pow_add]
      congr 1; omega
    have hNG_f : Fintype.card { x : G // q ^ m • x = 0 } = q ^ (2 * m) := by
      rw [← hNonGen_card, Nat.card_eq_fintype_card]
    rw [Nat.card_eq_fintype_card, hGen_eq, Fintype.card_subtype_compl, hG_card, hNG_f]
  let toCyc : Gen → Cyc := fun x ↦
    ⟨AddSubgroup.zmultiples x.1, by rw [Nat.card_zmultiples, x.2], ⟨x.1, x.2, rfl⟩⟩
  have hfiber_card : ∀ K : Cyc, Nat.card { x : Gen // toCyc x = K } = q ^ (m + 1) - q ^ m := by
    intro K
    obtain ⟨x₀, hx₀_ord, hK_eq⟩ := K.2.2
    obtain ⟨eqvK, _, hns_iff⟩ :=
      zmod_cyclic_equiv K.1 (pow_pos hq.pos (m + 1)) hx₀_ord hK_eq K.2.1
    have hmem_iff : ∀ x : Gen, toCyc x = K ↔ x.1 ∈ K.1 := fun x ↦ by
      refine ⟨fun h ↦ (congrArg Subtype.val h : AddSubgroup.zmultiples x.1 = K.1) ▸
        AddSubgroup.mem_zmultiples x.1, fun hxK ↦ Subtype.ext ?_⟩
      let _ := Fintype.ofFinite K.1
      exact addSubgroup_eq_of_le_of_card_eq (AddSubgroup.zmultiples_le.mpr hxK)
        (by rw [Nat.card_zmultiples, x.2, K.2.1])
    let toF : { x : Gen // toCyc x = K } → { c : ZMod (q ^ (m + 1)) // q ^ m • c ≠ 0 } :=
      fun ⟨x, hx⟩ ↦ ⟨eqvK.symm ⟨x.1, (hmem_iff x).mp hx⟩, fun hqc ↦
        (hord_iff x.1).mp x.2 <| by
          have hval : (eqvK (eqvK.symm ⟨x.1, (hmem_iff x).mp hx⟩)).1 = x.1 :=
            congrArg Subtype.val (eqvK.apply_symm_apply _)
          rw [← hval]
          exact (hns_iff (q ^ m) _).mpr hqc⟩
    let invF : { c : ZMod (q ^ (m + 1)) // q ^ m • c ≠ 0 } → { x : Gen // toCyc x = K } :=
      fun ⟨c, hc⟩ ↦
        have hy_ord : addOrderOf (eqvK c).1 = q ^ (m + 1) :=
          (hord_iff (eqvK c).1).mpr (mt (hns_iff (q ^ m) c).mp hc)
        ⟨⟨(eqvK c).1, hy_ord⟩, (hmem_iff ⟨(eqvK c).1, hy_ord⟩).mpr (eqvK c).2⟩
    let fiberEqv : { x : Gen // toCyc x = K } ≃
        { c : ZMod (q ^ (m + 1)) // q ^ m • c ≠ 0 } :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨x, hx⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; dsimp [toF, invF]
          exact congrArg Subtype.val (eqvK.apply_symm_apply ⟨x.1, (hmem_iff x).mp hx⟩)
        right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (eqvK.symm_apply_apply c) }
    rw [Nat.card_congr fiberEqv]
    have hker_eq : Fintype.card { c : ZMod (q ^ (m + 1)) // q ^ m • c = 0 } = q ^ m := by
      have he : { c : ZMod (q ^ (m + 1)) // q ^ m • c = 0 } ≃ π.ker :=
        Equiv.subtypeEquivRight hns_ker
      rw [← Nat.card_eq_fintype_card, Nat.card_congr he, hπ_ker]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card, hker_eq]
  let _ := Fintype.ofFinite Gen
  let _ := Fintype.ofFinite Cyc
  have hfib := Finset.card_eq_sum_card_fiberwise (f := toCyc) (s := Finset.univ)
    (t := (Finset.univ : Finset Cyc)) (fun _ _ ↦ Finset.mem_univ _)
  have hsum_eq : ∑ b : Cyc, ({ a ∈ (Finset.univ : Finset Gen) | toCyc a = b }).card =
      Fintype.card Cyc * (q ^ (m + 1) - q ^ m) := by
    calc ∑ b : Cyc, ({ a ∈ (Finset.univ : Finset Gen) | toCyc a = b }).card
      _ = ∑ _b : Cyc, (q ^ (m + 1) - q ^ m) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hc : ({ a ∈ (Finset.univ : Finset Gen) | toCyc a = b }).card =
              Fintype.card { x : Gen // toCyc x = b } := by
            rw [Fintype.card_subtype]
          rw [hc, ← Nat.card_eq_fintype_card, hfiber_card b]
      _ = Fintype.card Cyc * (q ^ (m + 1) - q ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Finset.card_univ, hsum_eq, ← Nat.card_eq_fintype_card, hGen_card] at hfib
  have hpos_diff : 0 < q ^ (m + 1) - q ^ m := by
    have hlt : q ^ m < q ^ (m + 1) := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self m)
    omega
  have hprod_eq : q ^ (2 * m + 2) - q ^ (2 * m) =
      (q ^ (m + 1) + q ^ m) * (q ^ (m + 1) - q ^ m) := by
    zify [Nat.pow_le_pow_right hq.pos (show 2 * m ≤ 2 * m + 2 by omega),
      Nat.pow_le_pow_right hq.pos (show m ≤ m + 1 by omega)]
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, pow_add, show 2 * m = m + m by omega, pow_add]
    ring
  rw [hprod_eq] at hfib
  rw [Nat.card_eq_fintype_card]
  exact mul_right_cancel₀ hpos_diff.ne' hfib.symm

private def zmodMulPrimeAddHom {q k : ℕ} (hq : q.Prime) :
    ZMod (q ^ k) →+ ZMod (q ^ (k + 1)) where
  toFun a := ((q * a.val : ℕ) : ZMod (q ^ (k + 1)))
  map_zero' := by simp
  map_add' a b := by
    have : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
    have : NeZero (q ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hq.ne_zero⟩
    have hmul : q * ((a.val + b.val) % q ^ k) = (q * (a.val + b.val)) % (q ^ (k + 1)) := by
      rw [pow_succ', Nat.mul_mod_mul_left]
    rw [ZMod.val_add, hmul, ZMod.natCast_mod, mul_add, Nat.cast_add]

private lemma zmodMulPrimeAddHom_injective {q k : ℕ} (hq : q.Prime) :
    Function.Injective (zmodMulPrimeAddHom (q := q) (k := k) hq) := fun a b h ↦ by
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  have : NeZero (q ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hq.ne_zero⟩
  have hval := congrArg ZMod.val h
  dsimp [zmodMulPrimeAddHom] at hval
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hq.pos),
    Nat.mod_eq_of_lt (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b) hq.pos)]
    at hval
  exact ZMod.val_injective (q ^ k) (mul_left_cancel₀ hq.ne_zero hval)

private lemma mem_range_zmodMulPrimeAddHom_iff {q k : ℕ} (hq : q.Prime)
    (b : ZMod (q ^ (k + 1))) :
    b ∈ (zmodMulPrimeAddHom (q := q) (k := k) hq).range ↔ q ^ k • b = 0 := by
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  have : NeZero (q ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hq.ne_zero⟩
  have hns : q ^ k • b = ((q ^ k * b.val : ℕ) : ZMod (q ^ (k + 1))) := by
    rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
  constructor
  · rintro ⟨a, rfl⟩
    rw [nsmul_eq_mul]
    dsimp [zmodMulPrimeAddHom]
    rw [← Nat.cast_mul, ← mul_assoc, ← pow_succ, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_right _ _
  · intro hb
    rw [hns, ZMod.natCast_eq_zero_iff] at hb
    have hb' : q ^ k * q ∣ q ^ k * b.val := by convert hb using 2; exact pow_succ q k
    rw [Nat.mul_dvd_mul_iff_left (pow_pos hq.pos k)] at hb'
    obtain ⟨r, hr⟩ := hb'
    have hr_lt : r < q ^ k := by
      have hb_lt := ZMod.val_lt b
      rw [hr, pow_succ'] at hb_lt
      exact lt_of_mul_lt_mul_left hb_lt (Nat.zero_le q)
    refine ⟨(r : ZMod (q ^ k)), ?_⟩
    dsimp [zmodMulPrimeAddHom]
    rw [ZMod.val_natCast_of_lt hr_lt, ← hr, ZMod.natCast_zmod_val]

private def card_image_quot_eq {q k : ℕ} (hq0 : q ≠ 0) {G₁ G₂ : Type*} [AddCommGroup G₁]
    [AddCommGroup G₂] (Φ : G₁ →+ G₂) (H₀ : AddSubgroup G₁) (hker : Φ.ker = H₀)
    (hΦ_surj : Function.Surjective Φ) (hH₀_card : Nat.card H₀ = q ^ 2) :
    { K : AddSubgroup G₁ // H₀ ≤ K ∧ Nat.card K = q ^ (k + 2) } ≃
      { K' : AddSubgroup G₂ // Nat.card K' = q ^ k } :=
  { toFun := fun ⟨K, hle, hK⟩ ↦
      ⟨K.map Φ, by
        let φK : K →+ K.map Φ :=
          { toFun := fun x ↦ ⟨Φ x.1, AddSubgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
            map_zero' := Subtype.ext (map_zero Φ)
            map_add' := fun a b ↦ Subtype.ext (map_add Φ a.1 b.1) }
        have hφ_surj : Function.Surjective φK := fun ⟨_, hy⟩ ↦ by
          obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩
        have hker_eqv : φK.ker ≃ H₀ :=
          { toFun := fun x ↦ ⟨x.1.1, by
              rw [← hker, AddMonoidHom.mem_ker]; exact congrArg Subtype.val x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, Subtype.ext <| by
              have hx : x.1 ∈ Φ.ker := hker.symm ▸ x.2
              exact AddMonoidHom.mem_ker.mp hx⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φK.ker
        rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φK hφ_surj).toEquiv,
          Nat.card_congr hker_eqv, hH₀_card, hK, pow_add] at hmul
        exact mul_right_cancel₀ (pow_ne_zero 2 hq0) hmul.symm⟩
    invFun := fun ⟨K', hK'⟩ ↦
      ⟨K'.comap Φ, fun x hx ↦ by
        change Φ x ∈ K'
        rw [AddMonoidHom.mem_ker.mp (hker.symm ▸ hx)]
        exact K'.zero_mem, by
        let φK : K'.comap Φ →+ K' :=
          { toFun := fun x ↦ ⟨Φ x.1, x.2⟩
            map_zero' := Subtype.ext (map_zero Φ)
            map_add' := fun a b ↦ Subtype.ext (map_add Φ a.1 b.1) }
        have hφ_surj : Function.Surjective φK := fun ⟨y, hy⟩ ↦ by
          obtain ⟨x, rfl⟩ := hΦ_surj y; exact ⟨⟨x, hy⟩, rfl⟩
        have hker_eqv : φK.ker ≃ H₀ :=
          { toFun := fun x ↦ ⟨x.1.1, by
              rw [← hker, AddMonoidHom.mem_ker]; exact congrArg Subtype.val x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, by
              change Φ x.1 ∈ K'
              rw [AddMonoidHom.mem_ker.mp (hker.symm ▸ x.2)]
              exact K'.zero_mem⟩, Subtype.ext <| by
              have hx : x.1 ∈ Φ.ker := hker.symm ▸ x.2
              exact AddMonoidHom.mem_ker.mp hx⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φK.ker
        rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φK hφ_surj).toEquiv,
          Nat.card_congr hker_eqv, hH₀_card, hK'] at hmul
        rw [hmul, pow_add]⟩
    left_inv := fun ⟨K, hle, _⟩ ↦ Subtype.ext (AddSubgroup.comap_map_eq_self (hker.symm ▸ hle))
    right_inv := fun ⟨K',
      _⟩ ↦ Subtype.ext (AddSubgroup.map_comap_eq_self_of_surjective hΦ_surj K') }

private lemma natCard_addSubgroup_zmod_sq_primePow {q : ℕ} (hq : q.Prime) :
    ∀ e : ℕ,
      Nat.card { K : AddSubgroup (ZMod (q ^ e) × ZMod (q ^ e)) // Nat.card K = q ^ e } =
        ∑ i ∈ Finset.range (e + 1), q ^ i := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rcases e with _ | m
    · rw [pow_zero, Finset.range_one, Finset.sum_singleton, pow_zero]
      have : Unique { K : AddSubgroup (ZMod 1 × ZMod 1) // Nat.card K = 1 } :=
        ⟨⟨⟨⊥, by simp⟩⟩, fun ⟨K, _⟩ ↦ Subtype.ext (Subsingleton.elim K ⊥)⟩
      exact Nat.card_unique
    · classical
      have : NeZero q := ⟨hq.ne_zero⟩
      have : NeZero (q ^ (m + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
      have : NeZero (q ^ m) := ⟨pow_ne_zero _ hq.ne_zero⟩
      let G := ZMod (q ^ (m + 1)) × ZMod (q ^ (m + 1))
      let H₀ := AddSubgroup.torsionBy G (q : ℤ)
      let π₁ : ZMod (q ^ (m + 1)) →+ ZMod (q ^ m) :=
        (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))).toAddMonoidHom
      let Φ : G →+ ZMod (q ^ m) × ZMod (q ^ m) := π₁.prodMap π₁
      have hπ₁_surj : Function.Surjective π₁ := fun y ↦
        ⟨(y.val : ZMod (q ^ (m + 1))), by
          change (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))) _ = y
          rw [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow q (Nat.le_succ m)),
            ZMod.natCast_zmod_val]⟩
      have hΦ_surj : Function.Surjective Φ := hπ₁_surj.prodMap hπ₁_surj
      have hdiv_m : q ^ (m + 1) / q ^ m = q := by
        rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hq.pos m)]
      have hns_m : ∀ a : ZMod (q ^ (m + 1)), q • a = 0 ↔ π₁ a = 0 := fun a ↦ by
        have hz := zmod_nsmul_eq_zero_iff_castHom (pow_dvd_pow q (Nat.le_succ m))
          (pow_pos hq.pos (m + 1)) (pow_pos hq.pos m) a
        rwa [hdiv_m] at hz
      have hΦ_ker : Φ.ker = H₀ := by
        ext ⟨a, b⟩
        rw [AddMonoidHom.mem_ker]
        change (π₁ a, π₁ b) = (0, 0) ↔ (a, b) ∈ AddSubgroup.torsionBy G (q : ℤ)
        rw [AddSubgroup.torsionBy.nsmul_iff, Prod.ext_iff, Prod.ext_iff]
        exact and_congr (hns_m a).symm (hns_m b).symm
      have hH₀_card : Nat.card H₀ = q ^ 2 := by
        have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Φ.ker
        have hq_card : Nat.card (G ⧸ Φ.ker) = q ^ (2 * m) := by
          rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ_surj).toEquiv,
            Nat.card_prod, Nat.card_zmod, ← pow_add, two_mul]
        have htot : Nat.card G = q ^ (2 * m) * q ^ 2 := by
          rw [Nat.card_prod, Nat.card_zmod, ← pow_add, ← pow_add]
          congr 1; omega
        rw [hq_card, hΦ_ker, htot] at hmul
        exact mul_left_cancel₀ (pow_ne_zero (2 * m) hq.ne_zero) hmul.symm
      let All := { K : AddSubgroup G // Nat.card K = q ^ (m + 1) }
      let CycPred : All → Prop := fun K ↦ ¬ H₀ ≤ K.1
      have hCyc_iff : ∀ K : All, CycPred K ↔
          ∃ x : G, addOrderOf x = q ^ (m + 1) ∧ K.1 = AddSubgroup.zmultiples x := fun K ↦ by
        constructor
        · intro hnot
          have hinter_lt : (K.1 ⊓ H₀ : AddSubgroup G) ≠ H₀ := fun heq ↦
            hnot (heq ▸ inf_le_left)
          have hdvd_inter : Nat.card ↥(K.1 ⊓ H₀) ∣ q ^ 2 := by
            rw [← hH₀_card]; exact AddSubgroup.card_dvd_of_le inf_le_right
          have hcard_ne : Nat.card ↥(K.1 ⊓ H₀) ≠ q ^ 2 := fun hcard_eq ↦ by
            let _ := Fintype.ofFinite H₀
            exact hinter_lt (addSubgroup_eq_of_le_of_card_eq inf_le_right
              (hcard_eq.trans hH₀_card.symm))
          obtain ⟨r, _, hcard_r⟩ := (Nat.dvd_prime_pow hq).mp hdvd_inter
          have hr_le : r ≤ 1 := by
            by_contra h2
            have : r = 2 := by omega
            subst this; exact hcard_ne hcard_r
          have htor_K : Nat.card (AddSubgroup.torsionBy K.1 (q : ℤ)) ≤ q := by
            let eT : AddSubgroup.torsionBy K.1 (q : ℤ) ≃ ↥(K.1 ⊓ H₀) :=
              { toFun := fun x ↦ ⟨x.1.1, x.1.2, AddSubgroup.torsionBy.nsmul_iff.mpr
                  (congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp x.2))⟩
                invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, AddSubgroup.torsionBy.nsmul_iff.mpr
                  (Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp y.2.2))⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            rw [Nat.card_congr eT, hcard_r]
            simpa using Nat.pow_le_pow_right hq.pos hr_le
          obtain ⟨x, hx⟩ :=
            exists_addOrderOf_eq_prime_pow_of_card_torsionBy_le hq (m + 1) K.2 htor_K
          have hx_ord : addOrderOf x.1 = q ^ (m + 1) := by
            simpa [AddSubgroup.addOrderOf_coe] using hx
          let _ := Fintype.ofFinite K.1
          exact ⟨x.1, hx_ord, (addSubgroup_eq_of_le_of_card_eq
            (AddSubgroup.zmultiples_le.mpr x.2)
            (by rw [Nat.card_zmultiples, hx_ord, K.2])).symm⟩
        · rintro ⟨x, hx_ord, hK_eq⟩ hHle
          have htor_eq : Nat.card (AddSubgroup.torsionBy K.1 (q : ℤ)) = Nat.card H₀ := by
            let eT : AddSubgroup.torsionBy K.1 (q : ℤ) ≃ H₀ :=
              { toFun := fun y ↦ ⟨y.1.1, AddSubgroup.torsionBy.nsmul_iff.mpr
                  (congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp y.2))⟩
                invFun := fun y ↦ ⟨⟨y.1, hHle y.2⟩, AddSubgroup.torsionBy.nsmul_iff.mpr
                  (Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp y.2))⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            exact Nat.card_congr eT
          obtain ⟨eqvK, _, hns_iff⟩ :=
            zmod_cyclic_equiv K.1 (pow_pos hq.pos (m + 1)) hx_ord hK_eq K.2
          let eSub : AddSubgroup.torsionBy K.1 (q : ℤ) ≃
              { c : ZMod (q ^ (m + 1)) // q • c = 0 } :=
            { toFun := fun y ↦ ⟨eqvK.symm y.1, (hns_iff q (eqvK.symm y.1)).mp <| by
                have hy : (eqvK (eqvK.symm y.1)).1 = y.1.1 := congrArg Subtype.val
                  (eqvK.apply_symm_apply y.1)
                rw [hy]
                exact congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp y.2)⟩
              invFun := fun ⟨c, hc⟩ ↦ ⟨eqvK c, AddSubgroup.torsionBy.nsmul_iff.mpr
                (Subtype.ext ((hns_iff q c).mpr hc))⟩
              left_inv := fun y ↦ Subtype.ext (eqvK.apply_symm_apply y.1)
              right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (eqvK.symm_apply_apply c) }
          have hK_tor_eq : Nat.card (AddSubgroup.torsionBy K.1 (q : ℤ)) = q := by
            rw [Nat.card_congr eSub, natCard_zmod_pow_succ_q_torsion hq]
          rw [htor_eq, hH₀_card] at hK_tor_eq
          have hlt : q < q ^ 2 := by nlinarith [hq.two_le]
          omega
      have hCyc_card : Nat.card { K : All // CycPred K } = q ^ (m + 1) + q ^ m := by
        let eqvC : { K : All // CycPred K } ≃
            { K : AddSubgroup G // Nat.card K = q ^ (m + 1) ∧
              ∃ x : G, addOrderOf x = q ^ (m + 1) ∧ K = AddSubgroup.zmultiples x } :=
          { toFun := fun ⟨K, hK⟩ ↦ ⟨K.1, K.2, (hCyc_iff K).mp hK⟩
            invFun := fun ⟨K, h1, h2⟩ ↦ ⟨⟨K, h1⟩, (hCyc_iff ⟨K, h1⟩).mpr h2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _, _⟩ ↦ rfl }
        rw [Nat.card_congr eqvC]
        exact natCard_zmod_pow_succ_cyclic_subgroups hq
      let _ := Fintype.ofFinite All
      have hsum_all : Nat.card All =
          Nat.card { x : All // CycPred x } + Nat.card { x : All // ¬ CycPred x } := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype_compl CycPred]
        exact (Nat.add_sub_cancel' (Fintype.card_subtype_le _)).symm
      rcases m with _ | k
      · have hnone : Nat.card { K : All // ¬ CycPred K } = 0 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          refine ⟨fun ⟨K, hK⟩ ↦ ?_⟩
          have hdvd := AddSubgroup.card_dvd_of_le (not_not.mp hK)
          rw [hH₀_card, K.2, pow_one] at hdvd
          have hle2 := Nat.le_of_dvd hq.pos hdvd
          nlinarith [hq.two_le]
        rw [hsum_all, hCyc_card, hnone, add_zero, Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, pow_zero, pow_one, add_comm]
      · have : NeZero (q ^ k) := ⟨pow_ne_zero _ hq.ne_zero⟩
        let G' := ZMod (q ^ (k + 1)) × ZMod (q ^ (k + 1))
        let G'' := ZMod (q ^ k) × ZMod (q ^ k)
        let eqv0 : { K : All // ¬ CycPred K } ≃
            { K : AddSubgroup G // H₀ ≤ K ∧ Nat.card K = q ^ (k + 2) } :=
          { toFun := fun ⟨⟨K, hK⟩, hnot⟩ ↦ ⟨K, not_not.mp hnot, hK⟩
            invFun := fun ⟨K, hle, hK⟩ ↦ ⟨⟨K, hK⟩, not_not.mpr hle⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let eqv1 := eqv0.trans (card_image_quot_eq hq.ne_zero Φ H₀ hΦ_ker hΦ_surj hH₀_card)
        let ι₁ := zmodMulPrimeAddHom (q := q) (k := k) hq
        let ι : G'' →+ G' := ι₁.prodMap ι₁
        have hι_inj : Function.Injective ι :=
          (zmodMulPrimeAddHom_injective hq).prodMap (zmodMulPrimeAddHom_injective hq)
        have hι_range : ∀ K' : AddSubgroup G', Nat.card K' = q ^ k → K' ≤ ι.range :=
          fun K' hK' ⟨a, b⟩ hab ↦ by
            let _ := Fintype.ofFinite K'
            have hq_tor : q ^ k • (⟨(a, b), hab⟩ : K') = 0 := hK' ▸ card_nsmul_eq_zero'
            have hpt : q ^ k • (a, b) = 0 := congrArg Subtype.val hq_tor
            obtain ⟨a₀, ha₀⟩ := (mem_range_zmodMulPrimeAddHom_iff hq a).mpr (congrArg Prod.fst hpt)
            obtain ⟨b₀, hb₀⟩ := (mem_range_zmodMulPrimeAddHom_iff hq b).mpr (congrArg Prod.snd hpt)
            exact ⟨(a₀, b₀), Prod.ext ha₀ hb₀⟩
        let eqv2 : { K'' : AddSubgroup G'' // Nat.card K'' = q ^ k } ≃
            { K' : AddSubgroup G' // Nat.card K' = q ^ k } :=
          { toFun := fun ⟨K'', hK''⟩ ↦
              ⟨K''.map ι,
                (Nat.card_congr (K''.equivMapOfInjective ι hι_inj).toEquiv).symm.trans hK''⟩
            invFun := fun ⟨K', hK'⟩ ↦
              ⟨K'.comap ι, by
                have hc := Nat.card_congr ((K'.comap ι).equivMapOfInjective ι hι_inj).toEquiv
                rwa [AddSubgroup.map_comap_eq_self (hι_range K' hK'), hK'] at hc⟩
            left_inv := fun ⟨K'', _⟩ ↦
              Subtype.ext (AddSubgroup.comap_map_eq_self_of_injective hι_inj K'')
            right_inv := fun ⟨K', hK'⟩ ↦
              Subtype.ext (AddSubgroup.map_comap_eq_self (hι_range K' hK')) }
        have hNonCyc_card : Nat.card { K : All // ¬ CycPred K } =
            ∑ i ∈ Finset.range (k + 1), q ^ i := by
          rw [Nat.card_congr eqv1, ← Nat.card_congr eqv2]
          exact ih k (by omega)
        rw [hsum_all, hCyc_card, hNonCyc_card, Finset.sum_range_succ _ (k + 2),
          Finset.sum_range_succ _ (k + 1)]
        ring

/-- For every `n ≥ 1`, the number of subgroups of `(ℤ / nℤ) × (ℤ / nℤ)` of cardinality `n`
equals the sum of divisors `∑ d ∈ n.divisors, d`. -/
theorem natCard_addSubgroup_zmod_sq_eq_sigma (n : ℕ) (hn : 1 ≤ n) :
    Nat.card { K : AddSubgroup (ZMod n × ZMod n) // Nat.card K = n } =
      ∑ d ∈ n.divisors, d := by
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one =>
    have : Unique { K : AddSubgroup (ZMod 1 × ZMod 1) // Nat.card K = 1 } :=
      ⟨⟨⟨⊥, by simp⟩⟩, fun ⟨K, _⟩ ↦ Subtype.ext (Subsingleton.elim K ⊥)⟩
    simp [Nat.card_unique]
  | prime_pow_mul a q k hq hndvd hk ih =>
    have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun ha0 ↦ by
      rw [ha0] at hndvd; exact hndvd (dvd_zero q)
    have hcop : Nat.Coprime (q ^ k) a := (hq.coprime_iff_not_dvd.mpr hndvd).pow_left k
    have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q hq.pos
    rw [natCard_addSubgroup_zmod_sq_mul_of_coprime hqk ha hcop,
      natCard_addSubgroup_zmod_sq_primePow hq k, ih ha, hcop.sum_divisors_mul,
      Nat.divisors_prime_pow hq, Finset.sum_map, Function.Embedding.coeFn_mk]

/-- For an elliptic curve `W` over an algebraically closed field `Ω` and `n ≥ 1` invertible in `Ω`,
the number of order-`n` subgroups of `W[n]` equals `∑ d ∈ n.divisors, d`. -/
theorem natCard_addSubgroup_torsionBy_eq_sigma {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [DecidableEq Ω] (W : WeierstrassCurve Ω) [W.IsElliptic] (n : ℕ) (hn : 1 ≤ n)
    (hchar : (n : Ω) ≠ 0) :
    Nat.card { K : AddSubgroup (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) //
      Nat.card K = n } = ∑ d ∈ n.divisors, d := by
  obtain ⟨b⟩ := W.nonempty_basis_torsionBy n hchar
  let e : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) ≃+ ZMod n × ZMod n :=
    b.equivFun.toAddEquiv.trans
      { toFun := fun f ↦ (f 0, f 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext <;> rfl
        map_add' := fun _ _ ↦ rfl }
  rw [natCard_addSubgroup_congr e n]
  exact natCard_addSubgroup_zmod_sq_eq_sigma n hn

end TorsionSubgroupCounting

/-! ### Section 2: Characteristic-`2` torsion subgroup counting witness -/

/- Non-degenerate characteristic-`2` witness: over `AlgebraicClosure (ZMod 2)`, the Deuring curve
`y² + y = x³` has `4` subgroups of order `3` inside its `3`-torsion `E[3]`. -/
example :
    let _ := Classical.decEq (AlgebraicClosure (ZMod 2))
    Nat.card { K : AddSubgroup (AddSubgroup.torsionBy
      (deuringNormalForm (0 : AlgebraicClosure (ZMod 2))).toAffine.Point (3 : ℤ)) //
      Nat.card K = 3 } = 4 := by
  let _ := Classical.decEq (AlgebraicClosure (ZMod 2))
  let Ω := AlgebraicClosure (ZMod 2)
  let E := deuringNormalForm (0 : Ω)
  have h3 : ((3 : ℕ) : Ω) ≠ 0 := by
    intro h0
    have hdvd : 2 ∣ 3 := (CharP.cast_eq_zero_iff Ω 2 3).mp h0
    norm_num at hdvd
  have h := natCard_addSubgroup_torsionBy_eq_sigma E 3 (by decide) h3
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hdiv, Finset.sum_pair (by decide)] at h
  exact h

end

end PaperLib.WeierstrassCurve

end
