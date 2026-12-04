module

public import Mathlib.RingTheory.Perfection
public import TauCeti.RingTheory.WittVector.Primitive.Basic

import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.Perfect.Basic

/-!
# Pretilt Completeness and Distinguished Regularity

Fix a prime `p`. This module develops the pretilt functoriality, completeness, and distinguished
Witt regularity foundations for integral perfectoid rings:

1. **Mod-`p` and perfection maps**: induced ring homomorphisms `ModP.map` on `A ⧸ (p)` and
   coordinatewise ring equivalences `Perfection.mapEquiv` on perfections in characteristic `p`.
2. **Unit detection, Jacobson membership, and automatic completeness on pretilts**:
   for any commutative ring `O` with `¬IsUnit (p : O)`,
   units of `PreTilt O p` are detected on the zeroth coordinate (`PreTilt.isUnit_iff_coeff_zero`),
   lifts of Jacobson-radical elements lie in `Ideal.jacobson ⊥`
   (`PreTilt.mem_jacobson_of_coeff_zero_mem`, `PreTilt.mem_jacobson_of_coeff_zero_eq_zero`), and
   `PreTilt O p` is `(w)`-adically complete whenever `(PreTilt.coeff 0 w) ^ m = 0` for `m ≠ 0`
   (`PreTilt.isAdicComplete_of_coeff_zero_eq_zero`,
   `PreTilt.isAdicComplete_of_coeff_zero_pow_eq_zero`), with no completeness hypothesis on `O`.
3. **Unconditional nonzerodivisor regularity of distinguished Witt vectors**:
   over any perfect `𝔽_p`-algebra `S` (with no
   topological, domain, or adic Hausdorffness assumptions on `S`), every distinguished Witt vector
   `ξ ∈ WittVector p S` belongs to `(WittVector p S)⁰`
   (`WittVector.IsDistinguished.mem_nonZeroDivisors_of_perfectRing`).

## Main declarations

* `ModP.map`, `ModP.map_def`, `ModP.map_mk`
* `Perfection.mapEquiv`, `Perfection.mapEquiv_toRingHom`, `Perfection.coeff_mapEquiv`,
  `Perfection.coeff_mapEquiv_symm`
* `PreTilt.ext`, `PreTilt.isUnit_iff_coeff_zero`, `PreTilt.mem_jacobson_of_coeff_zero_mem`,
  `PreTilt.mem_jacobson_of_coeff_zero_eq_zero`, `PreTilt.coeff_zero_surjective`,
  `PreTilt.isAdicComplete_of_coeff_zero_eq_zero`,
  `PreTilt.isAdicComplete_of_coeff_zero_pow_eq_zero`
* `WittVector.IsDistinguished.mem_nonZeroDivisors_of_perfectRing`
-/

public section

open Finset Ideal
open scoped nonZeroDivisors

namespace ModP

/-- The ring homomorphism `ModP A p →+* ModP B p` induced by `f : A →+* B`. -/
def map (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    ModP A p →+* ModP B p :=
  Ideal.quotientMap (span {(p : B)}) f <| by
    rw [span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact mem_span_singleton_self (p : B)

/-- Unfolding characterization of `ModP.map` via `Ideal.quotientMap`. -/
theorem map_def (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    ∃ h : span {(p : A)} ≤ (span {(p : B)}).comap f,
      map p f = Ideal.quotientMap (span {(p : B)}) f h :=
  ⟨_, rfl⟩

/-- Applying `ModP.map p f` to the quotient class of `a : A` gives the quotient class of `f a`. -/
@[simp, grind =]
theorem map_mk (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    map p f (Ideal.Quotient.mk (span {(p : A)}) a) =
      Ideal.Quotient.mk (span {(p : B)}) (f a) :=
  Ideal.quotientMap_mk

end ModP

namespace Perfection

section MapEquiv

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommSemiring R] [CommSemiring S]
  [CharP R p] [CharP S p]

/-- Ring isomorphism `Perfection R p ≃+* Perfection S p` induced coordinatewise by a ring
isomorphism `e : R ≃+* S` between commutative semirings of characteristic `p`. -/
def mapEquiv (e : R ≃+* S) : Perfection R p ≃+* Perfection S p :=
  RingEquiv.ofRingHom (map p e.toRingHom) (map p e.symm.toRingHom)
    (RingHom.ext fun x ↦ ext fun n ↦ e.apply_symm_apply (coeff S p n x))
    (RingHom.ext fun x ↦ ext fun n ↦ e.symm_apply_apply (coeff R p n x))

/-- The underlying ring homomorphism of `Perfection.mapEquiv p e` is
`Perfection.map p (e : R →+* S)`. -/
@[simp, grind =]
theorem mapEquiv_toRingHom (e : R ≃+* S) :
    (mapEquiv p e : Perfection R p →+* Perfection S p) = map p (e : R →+* S) := by
  rfl

variable {p}

/-- The `n`-th coordinate of `Perfection.mapEquiv p e x` is `e` applied to the `n`-th coordinate
of `x`. -/
@[simp, grind =]
theorem coeff_mapEquiv (e : R ≃+* S) (x : Perfection R p) (n : ℕ) :
    coeff S p n (mapEquiv p e x) = e (coeff R p n x) := by
  rfl

/-- The `n`-th coordinate of `(Perfection.mapEquiv p e).symm y` is `e.symm` applied to the `n`-th
coordinate of `y`. -/
@[simp, grind =]
theorem coeff_mapEquiv_symm (e : R ≃+* S) (y : Perfection S p) (n : ℕ) :
    coeff R p n ((mapEquiv p e).symm y) = e.symm (coeff S p n y) := by
  rfl

end MapEquiv

end Perfection

namespace PreTilt

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- An element of `PreTilt O p` is a unit iff its zeroth coordinate in `ModP O p` is a unit. -/
@[simp, grind =]
theorem isUnit_iff_coeff_zero {x : PreTilt O p} : IsUnit x ↔ IsUnit (PreTilt.coeff 0 x) := by
  refine ⟨fun hx ↦ hx.map (PreTilt.coeff 0), fun hx ↦ ?_⟩
  have hunit (n : ℕ) : IsUnit (PreTilt.coeff n x) :=
    (isUnit_pow_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
      (Perfection.coeffMonoidHom_pow_p_pow_self x n ▸ hx)
  let y : PreTilt O p :=
    ⟨fun n ↦ ↑(hunit n).unit⁻¹, fun n ↦ (hunit n).mul_right_inj.mp <| by
      rw [← coeff_pow_p x n, ← mul_pow, (hunit (n + 1)).mul_val_inv, one_pow, coeff_pow_p,
        (hunit n).mul_val_inv]⟩
  have hy (n : ℕ) : PreTilt.coeff n y = ↑(hunit n).unit⁻¹ := rfl
  exact isUnit_iff_exists_inv.mpr ⟨y, ext fun n ↦ by
    rw [map_mul, map_one, hy, (hunit n).mul_val_inv]⟩

/-- Any `w ∈ PreTilt O p` whose zeroth coordinate reduces `π ∈ Ideal.jacobson ⊥` lies in
`Ideal.jacobson ⊥`. -/
theorem mem_jacobson_of_coeff_zero_mem {π : O} (hπ : π ∈ Ideal.jacobson ⊥) {w : PreTilt O p}
    (hw : PreTilt.coeff 0 w = Ideal.Quotient.mk _ π) : w ∈ Ideal.jacobson ⊥ := by
  have hπ' : ∀ a : O, IsUnit (π * a + 1) :=
    Ring.mem_jacobson_iff.mp (by simpa only [Ideal.jacobson_bot] using hπ)
  suffices hw' : w ∈ Ring.jacobson (PreTilt O p) by simpa only [Ideal.jacobson_bot] using hw'
  refine Ring.mem_jacobson_iff.mpr fun z ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 z)
  have hmap : PreTilt.coeff 0 (w * z + 1) = Ideal.Quotient.mk _ (π * a + 1) := by
    rw [map_add, map_mul, map_one, hw, ← ha, map_add, map_mul, map_one]
  rw [isUnit_iff_coeff_zero, hmap]
  exact (hπ' a).map _

/-- Every `t ∈ PreTilt O p` with `PreTilt.coeff 0 t = 0` lies in `Ideal.jacobson ⊥`. -/
theorem mem_jacobson_of_coeff_zero_eq_zero {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) :
    t ∈ Ideal.jacobson ⊥ :=
  mem_jacobson_of_coeff_zero_mem (zero_mem _) (by rw [ht, map_zero])

/-- If `x ↦ x ^ p` is surjective on `ModP O p`, then `PreTilt.coeff 0` is surjective. -/
theorem coeff_zero_surjective (hF : Function.Surjective (fun x : ModP O p ↦ x ^ p)) :
    Function.Surjective (PreTilt.coeff (O := O) (p := p) 0) :=
  Perfection.coeffMonoidHom_surjective hF 0

private theorem coeff_pow_eq_zero_of_ge {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0)
    {k j : ℕ} (hkj : p ^ k ≤ j) : PreTilt.coeff k (t ^ j) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  have hk : PreTilt.coeff k t ^ p ^ k = PreTilt.coeff 0 t :=
    Perfection.coeffMonoidHom_pow_p_pow_self t k
  rw [pow_add, map_mul, map_pow, hk, ht, zero_mul]

private def tsumAux {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) (c : ℕ → PreTilt O p) :
    PreTilt O p :=
  ⟨fun k ↦ ∑ j ∈ range (p ^ k), PreTilt.coeff k (t ^ j * c j), fun k ↦ by
    have h1 : (∑ j ∈ range (p ^ (k + 1)), PreTilt.coeff (k + 1) (t ^ j * c j)) ^ p =
        ∑ j ∈ range (p ^ (k + 1)), PreTilt.coeff k (t ^ j * c j) := by
      rw [← frobenius_def, map_sum]
      exact sum_congr rfl fun j _ ↦ by rw [frobenius_def, coeff_pow_p]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ k))
    have hzero : ∑ x ∈ range m, PreTilt.coeff k (t ^ (p ^ k + x) * c (p ^ k + x)) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [map_mul, coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _), zero_mul]
    rw [h1, hm, sum_range_add, hzero, add_zero]⟩

private theorem coeff_tsumAux {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0)
    (c : ℕ → PreTilt O p) (k : ℕ) :
    PreTilt.coeff k (tsumAux ht c) = ∑ j ∈ range (p ^ k), PreTilt.coeff k (t ^ j * c j) := rfl

private theorem tsumAux_split {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0)
    (c : ℕ → PreTilt O p) (n : ℕ) :
    tsumAux ht c = ∑ j ∈ range n, t ^ j * c j + t ^ n * tsumAux ht (fun j ↦ c (n + j)) := by
  ext k
  rw [map_add, map_sum, map_mul, coeff_tsumAux, coeff_tsumAux]
  rcases le_or_gt (p ^ k) n with hkn | hnk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have h1 : ∑ x ∈ range d, PreTilt.coeff k (t ^ (p ^ k + x) * c (p ^ k + x)) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [map_mul, coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _), zero_mul]
    have h2 : PreTilt.coeff k (t ^ (p ^ k + d)) = 0 :=
      coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _)
    rw [sum_range_add, h1, h2, add_zero, zero_mul, add_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnk.le
    have hp : p ^ k = d + n := by omega
    conv_lhs => rw [hd, sum_range_add]
    congr 1
    have hzero : ∑ x ∈ range n,
        PreTilt.coeff k (t ^ n) * PreTilt.coeff k (t ^ (d + x) * c (n + (d + x))) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [← map_mul, ← mul_assoc, ← pow_add, map_mul,
          coeff_pow_eq_zero_of_ge ht (by omega : p ^ k ≤ n + (d + x)), zero_mul]
    rw [mul_sum, hp, sum_range_add, hzero, add_zero]
    exact sum_congr rfl fun j _ ↦ by rw [← map_mul, ← mul_assoc, ← pow_add]

/-- For every `t ∈ PreTilt O p` with `PreTilt.coeff 0 t = 0`, `PreTilt O p` is `(t)`-adically
complete and separated, with no completeness assumption on `O`. -/
theorem isAdicComplete_of_coeff_zero_eq_zero {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) :
    IsAdicComplete (Ideal.span {t}) (PreTilt O p) where
  haus' x hx := ext fun k ↦ by
    have hk := hx (p ^ k)
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hk
    obtain ⟨c, rfl⟩ := hk
    rw [map_zero, map_mul, coeff_pow_eq_zero_of_ge ht le_rfl, zero_mul]
  prec' f hf := by
    classical
    have hd (n : ℕ) : ∃ c : PreTilt O p, t ^ n * c = f (n + 1) - f n := by
      have h := SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm
      rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
      exact h.imp fun _ hc ↦ hc.symm
    choose c hc using hd
    refine ⟨f 0 + tsumAux ht c, fun n ↦ ?_⟩
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, tsumAux_split ht c n]
    have htel : ∑ j ∈ range n, t ^ j * c j = f n - f 0 := by
      simp only [hc]; exact sum_range_sub f n
    exact ⟨-(tsumAux ht fun j ↦ c (n + j)), by linear_combination -htel⟩

/-- For every `w ∈ PreTilt O p` with `(PreTilt.coeff 0 w) ^ m = 0` (`m ≠ 0`), `PreTilt O p` is
`(w)`-adically complete and separated. -/
theorem isAdicComplete_of_coeff_zero_pow_eq_zero {w : PreTilt O p} {m : ℕ} (hm : m ≠ 0)
    (hw : PreTilt.coeff 0 w ^ m = 0) : IsAdicComplete (Ideal.span {w}) (PreTilt O p) := by
  have : IsAdicComplete (Ideal.span {w ^ m}) (PreTilt O p) :=
    isAdicComplete_of_coeff_zero_eq_zero (by rw [map_pow, hw])
  rw [← Ideal.span_singleton_pow] at this
  exact IsAdicComplete.of_pow_le_of_pow_le (I := Ideal.span {w} ^ m) (k := m) (l := 1) le_rfl
    (by rw [pow_one]; exact Ideal.pow_le_self hm)

end PreTilt

namespace WittVector

/-- Over any perfect `𝔽_p`-algebra `S` (with no topological, domain, or adic separatedness
hypotheses on `S`), every distinguished Witt vector `ξ ∈ WittVector p S` belongs to
`(WittVector p S)⁰`. -/
theorem IsDistinguished.mem_nonZeroDivisors_of_perfectRing {p : ℕ} [Fact p.Prime] {S : Type*}
    [CommRing S] [CharP S p] [PerfectRing S p] {ξ : WittVector p S} (hξ : ξ.IsDistinguished) :
    ξ ∈ (WittVector p S)⁰ := by
  have : IsReduced S := TauCeti.isReduced_of_perfectRing S p
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  set a := ξ.coeff 0
  have hstep {x : WittVector p S} (hx : ξ * x = 0) :
      ∃ x' : WittVector p S, x = p * x' ∧ ξ * x' = 0 := by
    obtain ⟨x', hx'⟩ : ∃ x' : WittVector p S, x = teichmuller p (x.coeff 0) + p * x' := by
      simpa only [range_one, sum_singleton, pow_zero, pow_one, mul_one,
        teichmullerCoeff_zero] using exists_eq_sum_teichmullerCoeff_add_pow_mul x 1
    have hax₀ : a * x.coeff 0 = 0 := by
      simpa only [mul_coeff_zero, zero_coeff] using congrArg (coeff · 0) hx
    have hteich : teichmuller p a * teichmuller p (x.coeff 0) = 0 := by
      rw [← map_mul, hax₀, teichmuller_zero]
    have hp_prod : (u * teichmuller p (x.coeff 0) + teichmuller p a * x' + p * u * x') *
        (p : WittVector p S) = 0 := by
      have hexp : (teichmuller p a + p * u) * (teichmuller p (x.coeff 0) + p * x') =
          teichmuller p a * teichmuller p (x.coeff 0) +
            (u * teichmuller p (x.coeff 0) + teichmuller p a * x' + p * u * x') * p := by ring
      rw [← hu, ← hx', hx, hteich, zero_add] at hexp
      exact hexp.symm
    have hc0 : (u : WittVector p S).coeff 0 * x.coeff 0 + a * x'.coeff 0 = 0 := by
      simpa only [add_coeff_zero, mul_coeff_zero, teichmuller_coeff_zero, coeff_p_zero, zero_mul,
        add_zero, zero_coeff] using congrArg (coeff · 0) (eq_zero_of_p_mul_eq_zero _ hp_prod)
    have hsq : (u : WittVector p S).coeff 0 * x.coeff 0 ^ 2 = 0 := by
      calc
        (u : WittVector p S).coeff 0 * x.coeff 0 ^ 2 =
            x.coeff 0 * ((u : WittVector p S).coeff 0 * x.coeff 0 + a * x'.coeff 0) -
              (a * x.coeff 0) * x'.coeff 0 := by ring
        _ = 0 := by rw [hc0, hax₀, mul_zero, zero_mul, sub_zero]
    have hu0 : IsUnit ((u : WittVector p S).coeff 0) := isUnit_iff_isUnit_coeff_zero.mp u.isUnit
    have hx0 : x.coeff 0 = 0 :=
      IsNilpotent.eq_zero ⟨2, hu0.mul_right_inj.mp (hsq.trans (mul_zero _).symm)⟩
    have hx_eq : x = p * x' := by rw [hx', hx0, teichmuller_zero, zero_add]
    exact ⟨x', hx_eq, eq_zero_of_p_mul_eq_zero _ (by linear_combination hx - ξ * hx_eq)⟩
  have hpow (n : ℕ) :
      ∀ {x : WittVector p S}, ξ * x = 0 → (p : WittVector p S) ^ n ∣ x := by
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      obtain ⟨x', rfl, hx'⟩ := hstep hx
      exact pow_succ' (p : WittVector p S) n ▸ mul_dvd_mul_left _ (ih hx')
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
    IsHausdorff.haus (isAdicCompleteIdealSpanP (p := p) (k := S)).toIsHausdorff x fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hpow n hx

end WittVector
