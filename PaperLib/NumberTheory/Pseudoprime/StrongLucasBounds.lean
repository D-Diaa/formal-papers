module

public import PaperLib.NumberTheory.Pseudoprime.ProthWilliamsFrobenius
public import PaperLib.NumberTheory.Pseudoprime.MillerRabin

import TauCeti.Data.ZMod.Divisibility
import TauCeti.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Ring

/-!
# Norm-1 Lucas Torus, Strong-Lucas & QFT Liar Bounds, and Baillie–PSW Bounds

Quantitative liar bounds in the norm-1 Lucas torus `lucasNormOneSubgroup N D` and quadratic
Frobenius ring `quadFrobeniusRing N D`, together with structural constraints on composite
numbers passing the Baillie–PSW primality test, formalized under standard Lean axioms.

## Main results

1. **Exact `1/2` and `1/4` Strong-Lucas Liar Bounds**:
   - `PaperLib.NumberTheory.Pseudoprime.strongLucasLiarSet_card_le`: exact `1/2` strong-Lucas
     liar bound `2 * Nat.card (strongLucasLiarSet N D) ≤ Nat.card (lucasNormOneSubgroup N D)` for
     odd composite `N > 1` with `jacobiSym D N = -1`.
   - `PaperLib.NumberTheory.Pseudoprime.strongLucasLiarSet_card_le_of_not_squarefree_semiprime`:
     sharpened `1/4` strong-Lucas liar bound when `N` is not a squarefree semiprime.
2. **Exact `1/4` Grantham Strong-QFT Liar Bound**:
   - `PaperLib.NumberTheory.Pseudoprime.strongQuadFrobeniusLiarSet_card_le`:
     `4 * Nat.card (strongQuadFrobeniusLiarSet N D) ≤ Nat.card (quadFrobeniusRing N D)ˣ`.
3. **Baillie–PSW & Wieferich Structural Constraints**:
   - `PaperLib.NumberTheory.Pseudoprime.isStrongBailliePSWPseudoprime_wieferich_of_sq_dvd`:
     Wieferich congruence `(2 : ZMod (p ^ 2)) ^ (p - 1) = 1` when `p ^ 2 ∣ N`.
   - `PaperLib.NumberTheory.Pseudoprime.bailliePSW_strongLucas_pseudoprimeBound`: combined
     structural constraints for Baillie–PSW and strong-Lucas composites.
4. **Sharpness Witness**:
   - `PaperLib.NumberTheory.Pseudoprime.strongLucasLiarSet_35_two_sharp`: equality witness at
     `N = 35`, `D = 2`.

## References

* R. Baillie and S. S. Wagstaff, Jr., *Lucas pseudoprimes*, Mathematics of Computation **35**
  (1980), no. 152, 1391–1417, DOI:10.1090/s0025-5718-1980-0583518-6.
* C. Pomerance, J. L. Selfridge, and S. S. Wagstaff, Jr., *The pseudoprimes to 25 * 10^9*,
  Mathematics of Computation **35** (1980), no. 151, 1003–1026,
  DOI:10.1090/s0025-5718-1980-0572872-7.
* R. Crandall and C. Pomerance, *Prime Numbers*, Springer, 2001,
  DOI:10.1007/978-1-4684-9316-0.
* P. Ribenboim, *The New Book of Prime Number Records*, Springer, 1996,
  DOI:10.1007/978-1-4612-0759-7.

## Tags

lucas torus, strong lucas pseudoprime, quadratic frobenius test, baillie-psw, wieferich prime
-/

public section

namespace PaperLib.NumberTheory.Pseudoprime

section StrongLucasAndQFTBounds

private abbrev QF := quadFrobeniusRing

private abbrev L1 := lucasNormOneSubgroup

private abbrev QFC := quadFrobeniusConjHom

private abbrev SLL := strongLucasLiarSet

private abbrev SQFL := strongQuadFrobeniusLiarSet

private lemma cast_nz_jacobi {D : ℤ} {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (hpN : p ∣ N) (hjac : jacobiSym D N ≠ 0) : (D : ZMod p) ≠ 0 := fun hD0 ↦ by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ := hpN; have : NeZero m := ⟨fun h ↦ hN (h ▸ mul_zero p)⟩
  have h0 : jacobiSym D p = 0 := by
    rwa [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
  rw [jacobiSym.mul_right, h0, zero_mul] at hjac; exact hjac rfl

private lemma jacobi_pm_one {D : ℤ} {p : ℕ} [Fact p.Prime] (hD : (D : ZMod p) ≠ 0) :
    jacobiSym D p = 1 ∨ jacobiSym D p = -1 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]; exact legendreSym.eq_one_or_neg_one p hD

private lemma isUnit_intCast {N : ℕ} {a : ℤ} (hc : Nat.Coprime N a.natAbs) :
    IsUnit (a : ZMod N) := by
  obtain ⟨u, v, huv⟩ :=
    (Int.isCoprime_iff_nat_coprime (a := (N : ℤ)) (b := a)).mpr (by simpa using hc)
  refine IsUnit.of_mul_eq_one (v : ZMod N) ?_
  have h := congrArg (Int.castRingHom (ZMod N)) huv
  have h0 : ((N : ℤ) : ZMod N) = 0 := by simp
  simp only [map_add, map_mul, map_one, eq_intCast, h0, mul_zero, zero_add] at h
  rwa [mul_comm]

private lemma isUnit_two {N : ℕ} (hodd : Odd N) : IsUnit (2 : ZMod N) := by
  simpa using isUnit_intCast (a := 2) (by simpa [Nat.coprime_two_right] using hodd)

private lemma not_sq_jacobi {N : ℕ} {D : ℤ} (hjac : jacobiSym D N = -1) : ¬ IsSquare N := by
  rintro ⟨m, hm⟩; have : NeZero m := ⟨fun h ↦ by rw [h, mul_zero] at hm; simp [hm] at hjac⟩
  rw [hm, jacobiSym.mul_right, ← sq] at hjac; linarith [sq_nonneg (jacobiSym D m)]

private lemma card_preimage_surj {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (S : Set H) :
    Nat.card { g : G // f g ∈ S } = Nat.card S * Nat.card f.ker := by
  have hfc (h : S) : Nat.card { g : G // f g = h.1 } = Nat.card f.ker := by
    obtain ⟨g₀, hg₀⟩ := hf h.1
    exact Nat.card_congr ⟨fun ⟨g, hg⟩ ↦ ⟨g₀⁻¹ * g, by simp [hg, hg₀]⟩,
      fun ⟨k, hk⟩ ↦ ⟨g₀ * k, by simp [MonoidHom.mem_ker.mp hk, hg₀]⟩,
      fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  rw [Nat.card_congr (show { g : G // f g ∈ S } ≃ Σ h : S, { g : G // f g = h.1 } from
    ⟨fun ⟨g, hg⟩ ↦ ⟨⟨f g, hg⟩, ⟨g, rfl⟩⟩, fun ⟨⟨_, hh⟩, ⟨g, hg⟩⟩ ↦ ⟨g, hg ▸ hh⟩,
      fun _ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl⟩), Nat.card_sigma_of_forall_card_eq hfc, mul_comm]

private lemma card_surj {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) : Nat.card G = Nat.card H * Nat.card f.ker := by
  simpa [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Set.mem_univ _)] using
    card_preimage_surj f hf .univ

private lemma card_zmod_p {p : ℕ} (hp : p.Prime) : Nat.card (ZMod p)ˣ = p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]

private lemma card_zmod_pp {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]


private lemma isUnit_of_forall_prime_cast_ne_zero {N : ℕ} (hN : N ≠ 0) (x : ZMod N)
    (hx : ∀ p : ℕ, p.Prime → ∀ hpN : p ∣ N, ZMod.castHom hpN (ZMod p) x ≠ 0) : IsUnit x := by
  have : NeZero N := ⟨hN⟩; rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  refine Nat.coprime_of_dvd fun p hp hpx hpN ↦ hx p hp hpN ?_
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]; exact hpx

private lemma coprime_of_jacobiSym_eq_neg_one {N : ℕ} (hN : N ≠ 0) {D : ℤ}
    (hjac : jacobiSym D N = -1) : Nat.Coprime N D.natAbs := by
  by_contra hnc
  have h0 : jacobiSym D N = 0 := jacobiSym.eq_zero_iff.mpr ⟨hN, by rwa [Int.gcd_def, Nat.gcd_comm]⟩
  omega

/-! #### 4.2 CRT Decomposition and Hilbert's Theorem 90 -/

private def quadMapRingHom {N M : ℕ} (f : ZMod N →+* ZMod M) (D : ℤ) : QF N D →+* QF M D where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> [exact map_one f; exact map_zero f]
  map_mul' _ _ := by ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul,
    add_zero, map_add, map_mul, map_intCast]
  map_zero' := by ext <;> exact map_zero f
  map_add' _ _ := by ext <;> exact map_add f _ _

@[simp] private lemma quadMapRingHom_re {N M : ℕ} (f : ZMod N →+* ZMod M) (D : ℤ) (z : QF N D) :
    (quadMapRingHom f D z).re = f z.re := rfl

@[simp] private lemma quadMapRingHom_im {N M : ℕ} (f : ZMod N →+* ZMod M) (D : ℤ) (z : QF N D) :
    (quadMapRingHom f D z).im = f z.im := rfl

private lemma quadMapRingHom_norm {N M : ℕ} (f : ZMod N →+* ZMod M) (D : ℤ) (z : QF N D) :
    (quadMapRingHom f D z).norm = f z.norm := by
  simp [QuadraticAlgebra.norm_def]

private lemma quadMapRingHom_star {N M : ℕ} (f : ZMod N →+* ZMod M) (D : ℤ) (z : QF N D) :
    quadMapRingHom f D (star z) = star (quadMapRingHom f D z) := by ext <;> simp [map_neg]

private noncomputable def quadFrobeniusPiEquiv {N : ℕ} (hN : N ≠ 0) (D : ℤ) :
    QF N D ≃+* Π p : N.primeFactors, QF (p ^ N.factorization p) D where
  toFun z p := ⟨ZMod.equivPi N hN z.re p, ZMod.equivPi N hN z.im p⟩
  invFun g := ⟨(ZMod.equivPi N hN).symm (fun p ↦ (g p).re),
    (ZMod.equivPi N hN).symm (fun p ↦ (g p).im)⟩
  left_inv z := by ext <;> exact (ZMod.equivPi N hN).symm_apply_apply _
  right_inv g := by funext p; ext <;> exact congrFun ((ZMod.equivPi N hN).apply_symm_apply _) p
  map_mul' _ _ := by
    funext p; ext <;> [dsimp only; dsimp only] <;> simp only [QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, zero_mul, add_zero, map_add, map_mul, map_intCast, Pi.add_apply,
      Pi.mul_apply, Pi.intCast_apply]
  map_add' _ _ := by funext p; ext <;> exact congrFun ((ZMod.equivPi N hN).map_add _ _) p

private lemma quadFrobeniusPiEquiv_norm {N : ℕ} (hN : N ≠ 0) (D : ℤ)
    (z : QF N D) (p : N.primeFactors) :
    (quadFrobeniusPiEquiv hN D z p).norm = ZMod.equivPi N hN z.norm p := by
  simp only [quadFrobeniusPiEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, QuadraticAlgebra.norm_def,
    zero_mul, add_zero, map_sub, map_mul, map_intCast, Pi.sub_apply, Pi.mul_apply, Pi.intCast_apply]

private noncomputable def quadFrobeniusUnitsEquivPi {N : ℕ} (hN : N ≠ 0) (D : ℤ) :
    (QF N D)ˣ ≃* Π p : N.primeFactors, (QF (p ^ N.factorization p) D)ˣ :=
  (Units.mapEquiv (quadFrobeniusPiEquiv hN D).toMulEquiv).trans MulEquiv.piUnits

private noncomputable def lucasNormOneSubgroupEquivPi {N : ℕ} (hN : N ≠ 0) (D : ℤ) :
    L1 N D ≃* Π p : N.primeFactors, L1 (p ^ N.factorization p) D where
  toFun γ p := ⟨quadFrobeniusUnitsEquivPi hN D γ.1 p, by
    rw [mem_lucasNormOneSubgroup_iff]; change (quadFrobeniusPiEquiv hN D γ.1 p).norm = 1
    rw [quadFrobeniusPiEquiv_norm, mem_lucasNormOneSubgroup_iff.mp γ.2, map_one, Pi.one_apply]⟩
  invFun g := ⟨(quadFrobeniusUnitsEquivPi hN D).symm (fun p ↦ (g p).1), by
    rw [mem_lucasNormOneSubgroup_iff, ← (ZMod.equivPi N hN).injective.eq_iff, map_one]; funext p
    have hp := congrArg (fun f : Π q : N.primeFactors, (QF _ D)ˣ ↦ ((f p).1 : QF _ D).norm)
      ((quadFrobeniusUnitsEquivPi hN D).apply_symm_apply (fun p ↦ (g p).1))
    rw [← quadFrobeniusPiEquiv_norm]; exact hp.trans (mem_lucasNormOneSubgroup_iff.mp (g p).2)⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := by funext p; exact Subtype.ext (by simp)
  map_mul' _ _ := by funext p; exact Subtype.ext (by simp)

private def lucasNormRatioHom (N : ℕ) (D : ℤ) : (QF N D)ˣ →* L1 N D where
  toFun α := ⟨α / QFC N D α, by
    dsimp only [L1]
    rw [lucasNormOneSubgroup_def, MonoidHom.mem_ker, map_div, div_eq_one, Units.ext_iff]
    change (α : QF N D).norm = (star (α : QF N D)).norm
    simp [QuadraticAlgebra.norm_def]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (Units.ext (by
    simp only [Subgroup.coe_mul, Units.val_mul, map_mul, div_eq_mul_inv, mul_inv]; ring))

private lemma lucasNormRatioHom_ker_im_zero {N : ℕ} (hodd : Odd N) (D : ℤ)
    {α : (QF N D)ˣ} (hα : α ∈ (lucasNormRatioHom N D).ker) : (α : QF N D).im = 0 := by
  have heq : (α : QF N D) = star (α : QF N D) := by
    have h1 := Subtype.ext_iff.mp (MonoidHom.mem_ker.mp hα)
    dsimp [lucasNormRatioHom] at h1; rwa [div_eq_one, Units.ext_iff] at h1
  have him := congrArg QuadraticAlgebra.im heq; simp only [QuadraticAlgebra.im_star] at him
  exact (isUnit_two hodd).mul_left_cancel (by simp; linear_combination him)

private local instance instQuadFrobeniusRingFinite (N : ℕ) [NeZero N] (D : ℤ) : Finite (QF N D) :=
  Finite.of_injective (fun z ↦ (z.re, z.im)) fun _ _ h ↦
    QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private noncomputable def lucasNormRatioHom_ker_equiv {N : ℕ} (hodd : Odd N) (D : ℤ) :
    (lucasNormRatioHom N D).ker ≃* (ZMod N)ˣ where
  toFun α := (isUnit_of_forall_prime_cast_ne_zero hodd.pos.ne' (α.1 : QF N D).re fun p hp hpN ↦ by
    have : Fact p.Prime := ⟨hp⟩
    have hu := (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp α.1.isUnit).map
      (ZMod.castHom hpN (ZMod p))
    rw [show (α.1 : QF N D).norm = (α.1 : QF N D).re ^ 2 by
      simp [QuadraticAlgebra.norm_def, lucasNormRatioHom_ker_im_zero hodd D α.2, sq], map_pow] at hu
    intro h0; rw [h0, zero_pow (by decide)] at hu; exact hu.ne_zero rfl).unit
  invFun u := ⟨Units.map (algebraMap (ZMod N) (QF N D)).toMonoidHom u, by
    rw [MonoidHom.mem_ker]; apply Subtype.ext; dsimp [lucasNormRatioHom]
    rw [div_eq_one, Units.ext_iff]; ext <;> simp⟩
  left_inv α := by ext <;> [rfl; exact (lucasNormRatioHom_ker_im_zero hodd D α.2).symm]
  right_inv _ := by ext; rfl
  map_mul' α β := by
    ext; simp [lucasNormRatioHom_ker_im_zero hodd D α.2, lucasNormRatioHom_ker_im_zero hodd D β.2]

private noncomputable def quadFrobeniusSplitEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {D : ℤ}
    {δ : ZMod p} (hδ : δ ^ 2 = (D : ZMod p)) (hδ0 : δ ≠ 0) : QF p D ≃+* ZMod p × ZMod p where
  toFun z := (z.re + δ * z.im, z.re - δ * z.im)
  invFun w := ⟨(2 : ZMod p)⁻¹ * (w.1 + w.2), (2 * δ : ZMod p)⁻¹ * (w.1 - w.2)⟩
  left_inv z := by
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    ext <;> [simp; simp] <;> field_simp [h2, hδ0] <;> ring
  right_inv w := by
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    ext <;> dsimp <;> field_simp [h2, hδ0] <;> ring
  map_mul' z w := by
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      Prod.fst_mul, Prod.snd_mul] <;> linear_combination (z.im * w.im) * hδ.symm
  map_add' _ _ := by ext <;> simp <;> ring

private lemma quadFrobeniusSplitEquiv_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {D : ℤ}
    {δ : ZMod p} (hδ : δ ^ 2 = (D : ZMod p)) (hδ0 : δ ≠ 0) (z : QF p D) :
    quadFrobeniusSplitEquiv hp2 hδ hδ0 (star z) = (quadFrobeniusSplitEquiv hp2 hδ hδ0 z).swap := by
  ext <;> simp [quadFrobeniusSplitEquiv, sub_eq_add_neg, mul_neg]

private lemma quadFrobeniusSplitEquiv_norm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {D : ℤ}
    {δ : ZMod p} (hδ : δ ^ 2 = (D : ZMod p)) (hδ0 : δ ≠ 0) (z : QF p D) :
    (quadFrobeniusSplitEquiv hp2 hδ hδ0 z).1 * (quadFrobeniusSplitEquiv hp2 hδ hδ0 z).2 =
      z.norm := by
  dsimp [quadFrobeniusSplitEquiv]; simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero]
  linear_combination (z.im ^ 2) * hδ.symm

private lemma hilbert90_prime_local {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {D : ℤ}
    (hDp : (D : ZMod p) ≠ 0) (γ : QF p D) (hnorm : γ.norm = 1) :
    ∃ c : QF p D, (c + γ * star c).norm ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  by_cases hsq : IsSquare (D : ZMod p)
  · obtain ⟨δ, hδ⟩ := hsq
    let e := quadFrobeniusSplitEquiv hp2 (show δ ^ 2 = (D : ZMod p) by rw [sq, hδ])
      (fun h0 ↦ hDp (by rw [hδ, h0, mul_zero]))
    refine ⟨e.symm (1, 0), fun h0 ↦ ?_⟩
    have hmul : (e γ).1 * (e γ).2 = 1 := by rw [quadFrobeniusSplitEquiv_norm, hnorm]
    have hswap : e (star (e.symm (1, 0))) = (0, 1) := by
      rw [quadFrobeniusSplitEquiv_star, e.apply_symm_apply]; rfl
    have he := congrArg (fun x : ZMod p × ZMod p ↦ x.1 * x.2)
      (show e (e.symm (1, 0) + γ * star (e.symm (1, 0))) = (1, (e γ).2) by
        rw [map_add, map_mul, e.apply_symm_apply, hswap]; ext <;> simp)
    rw [quadFrobeniusSplitEquiv_norm, h0, one_mul] at he; rw [← he,
      mul_zero] at hmul; exact zero_ne_one hmul
  · have : Fact (∀ r : ZMod p, r ^ 2 ≠ (D : ZMod p) + 0 * r) :=
      ⟨fun r hr ↦ hsq ⟨r, by rw [← sq, hr, zero_mul, add_zero]⟩⟩
    by_cases hγ : γ = -1
    · refine ⟨QuadraticAlgebra.omega, ?_⟩
      have heq : (QuadraticAlgebra.omega + (-1 : QF p D) * star QuadraticAlgebra.omega : QF p D) =
        ⟨0, 2⟩ := by
        ext <;> [simp; (simp; ring)]
      rw [hγ, heq, show (⟨0, (2 : ZMod p)⟩ : QF p D).norm = -((D : ZMod p) * 2 * 2) by
        simp [QuadraticAlgebra.norm_def]]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hDp h2) h2)
    · refine ⟨1, ?_⟩; rw [star_one, mul_one, ne_eq, QuadraticAlgebra.norm_eq_zero_iff_eq_zero]
      exact fun h0 ↦ hγ (by linear_combination h0)

private lemma lucasNormRatioHom_surjective {N : ℕ} (hN : 0 < N) (hodd : Odd N) {D : ℤ}
    (hcop : Nat.Coprime N D.natAbs) : Function.Surjective (lucasNormRatioHom N D) := by
  intro γ; by_cases hN1 : N = 1
  · subst hN1; exact ⟨1, Subsingleton.elim _ _⟩
  · have hN0 : N ≠ 0 := hN.ne'
    let γ_at (p : N.primeFactors) :=
      quadMapRingHom (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1)) D γ.1
    have hlocal : ∀ p : N.primeFactors, ∃ c : QF p.1 D, (c + γ_at p * star c).norm ≠ 0 := fun p ↦ by
      have hp := Nat.prime_of_mem_primeFactors p.2; have : Fact p.1.Prime := ⟨hp⟩
      have hDp : (D : ZMod p.1) ≠ 0 := fun h0 ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
        (Nat.dvd_of_mem_primeFactors p.2)
          (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd D p.1).mp h0)))
      refine hilbert90_prime_local
        (fun h ↦ hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors p.2)) hDp (γ_at p) ?_
      rw [quadMapRingHom_norm, mem_lucasNormOneSubgroup_iff.mp γ.2, map_one]
    choose c_fn hc_fn using hlocal
    let c := (quadFrobeniusPiEquiv hN0 D).symm (fun p ↦ ⟨((c_fn p).re.val : ZMod _),
      ((c_fn p).im.val : ZMod _)⟩)
    let α : QF N D := c + (γ.1 : QF N D) * star c
    have hα_unit : IsUnit α := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
      refine isUnit_of_forall_prime_cast_ne_zero hN0 α.norm fun p hp hpN ↦ ?_
      have : Fact p.Prime := ⟨hp⟩; let p' : N.primeFactors :=
        ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩⟩
      let π := ZMod.castHom hpN (ZMod p)
      let πq : ZMod (p ^ N.factorization p) →+* ZMod p :=
        ZMod.castHom (dvd_pow_self p (hp.factorization_pos_of_dvd hN0 hpN).ne') (ZMod p)
      have hfac : π = πq.comp ((Pi.evalRingHom _ p').comp (ZMod.equivPi N hN0).toRingHom) :=
        Subsingleton.elim _ _
      have hc_eq : quadMapRingHom π D c = c_fn p' := by
        ext <;> [change π c.re = (c_fn p').re; change π c.im = (c_fn p').im] <;>
        · rw [hfac, RingHom.coe_comp, Function.comp_apply, RingHom.coe_comp, Function.comp_apply]
          change πq ((ZMod.equivPi N hN0) ((ZMod.equivPi N hN0).symm _) p') = _
          rw [(ZMod.equivPi N hN0).apply_symm_apply]; simp [πq]
      rw [← quadMapRingHom_norm π D α]
      simpa [α, γ_at, map_add, map_mul, quadMapRingHom_star, hc_eq] using hc_fn p'
    refine ⟨hα_unit.unit, Subtype.ext ?_⟩
    have hmul : α = (γ.1 : QF N D) * star α := calc
      α = c + (γ.1 : QF N D) * star c := rfl
      _ = (γ.1 : QF N D) * (star (γ.1 : QF N D) * c + star c) := by
          rw [mul_add, ← mul_assoc, mem_lucasNormOneSubgroup_iff_mul_star.mp γ.2, one_mul, add_comm]
      _ = (γ.1 : QF N D) * star α := by simp [α, star_add, star_mul, mul_comm, add_comm]
    dsimp [lucasNormRatioHom]
    rw [div_eq_iff_eq_mul, Units.ext_iff, Units.val_mul, quadFrobeniusConjHom_val, IsUnit.unit_spec]
    exact hmul

private lemma card_quadFrobeniusUnits_eq_totient_mul_normOne {N : ℕ} (hN : 0 < N) (hodd : Odd N)
    {D : ℤ} (hcop : Nat.Coprime N D.natAbs) :
    Nat.card (QF N D)ˣ = Nat.card (ZMod N)ˣ * Nat.card (L1 N D) := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [card_surj (lucasNormRatioHom N D) (lucasNormRatioHom_surjective hN hodd hcop),
    Nat.card_congr (lucasNormRatioHom_ker_equiv hodd D).toEquiv, mul_comm (Nat.card (L1 N D))]

/-! #### 4.3 Generic Finite Abelian Splitting and Cyclic `2`-Group Counting -/

private noncomputable def twoExp (A : Type*) : ℕ := (Nat.card A).factorization 2

private noncomputable def oddSub (A : Type*) [CommGroup A] : Subgroup A :=
  (powMonoidHom (ordCompl[2] (Nat.card A)) : A →* A).ker

private noncomputable def twoSub (A : Type*) [CommGroup A] : Subgroup A :=
  (powMonoidHom (2 ^ twoExp A) : A →* A).ker

private lemma commGroup_equiv_odd_prod_two (A : Type*) [CommGroup A] [Finite A] :
    (∃ e : oddSub A × twoSub A ≃* A, ∀ u v, e (u, v) = u.1 * v.1) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card (oddSub A) → p ≠ 2) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card (twoSub A) → p = 2) ∧
      Nat.card (oddSub A) = ordCompl[2] (Nat.card A) ∧ Nat.card (twoSub A) = 2 ^ twoExp A := by
  set m := ordCompl[2] (Nat.card A); set k := twoExp A
  have hpos : 0 < Nat.card A := Nat.card_pos
  have hsplit : 2 ^ k * m = Nat.card A := Nat.ordProj_mul_ordCompl_eq_self (Nat.card A) 2
  have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hpos.ne'
  have hcop : Nat.Coprime m (2 ^ k) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd).symm.pow_right k
  have hbez : (m : ℤ) * m.gcdA (2 ^ k) + ((2 ^ k : ℕ) : ℤ) * m.gcdB (2 ^ k) = 1 := by
    have h := Nat.gcd_eq_gcd_ab m (2 ^ k); rw [hcop.gcd_eq_one] at h; exact h.symm
  let mulHom : oddSub A × twoSub A →* A :=
    { toFun := fun ⟨u, v⟩ ↦ u.1 * v.1, map_one' := mul_one 1
      map_mul' := fun _ _ ↦ by simp only [Subgroup.coe_mul]; exact mul_mul_mul_comm _ _ _ _ }
  have hmul_inj : Function.Injective mulHom :=
    (injective_iff_map_eq_one mulHom).mpr fun ⟨u, v⟩ h ↦ by
    have hv2 : v.1 ^ (2 ^ k) = 1 := MonoidHom.mem_ker.mp v.2
    have hu2 : u.1 ^ (2 ^ k) = 1 := by rw [eq_inv_of_mul_eq_one_left h, inv_pow, hv2, inv_one]
    have hu1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one (MonoidHom.mem_ker.mp u.2)) (orderOf_dvd_of_pow_eq_one hu2)))
    exact Prod.ext (Subtype.ext hu1) (Subtype.ext (by simpa [mulHom, hu1] using h))
  have hz (a b : ℕ) (hab : a * b = Nat.card A) (c : ℤ) (x : A) : (x ^ ((b : ℤ) * c)) ^ a = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show ((b : ℤ) * c) * a =
      ((a * b : ℕ) : ℤ) * c by push_cast; ring,
      hab, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  let invFn (x : A) : oddSub A × twoSub A :=
    (⟨x ^ (((2 ^ k : ℕ) : ℤ) * m.gcdB (2 ^ k)), hz m (2 ^ k) (mul_comm m (2 ^ k) ▸ hsplit) _ x⟩,
     ⟨x ^ ((m : ℤ) * m.gcdA (2 ^ k)), hz (2 ^ k) m hsplit _ x⟩)
  have hright (x : A) : mulHom (invFn x) = x := by
    change x ^ (((2 ^ k : ℕ) : ℤ) * m.gcdB (2 ^ k)) * x ^ ((m : ℤ) * m.gcdA (2 ^ k)) = x
    rw [← zpow_add, add_comm, hbez, zpow_one]
  let eqv : oddSub A × twoSub A ≃* A :=
    ⟨⟨mulHom, invFn, fun _ ↦ hmul_inj (hright _), hright⟩, mulHom.map_mul⟩
  have hdiv {n : ℕ} (H : Subgroup A) (hH : H = (powMonoidHom n : A →* A).ker)
      {p : ℕ} (hp : p.Prime) (hpd : p ∣ Nat.card H) : p ∣ n := by
    have : Fact p.Prime := ⟨hp⟩; obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' p hpd
    rw [← hu]; exact orderOf_dvd_of_pow_eq_one (Subtype.ext (hH ▸ u.2))
  have hp_odd : ∀ p : ℕ, p.Prime → p ∣ Nat.card (oddSub A) → p ≠ 2 :=
    fun p hp hpd h2 ↦ hm_odd (h2 ▸ hdiv (oddSub A) rfl hp hpd)
  have hp_2 : ∀ p : ℕ, p.Prime → p ∣ Nat.card (twoSub A) → p = 2 := fun p hp hpd ↦
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (hdiv (twoSub A) rfl hp hpd))
  have hpc : Nat.card (oddSub A) * Nat.card (twoSub A) = 2 ^ k * m := by
    rw [← Nat.card_prod, Nat.card_congr eqv.toEquiv, hsplit]
  have hco2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ hp_odd 2 Nat.prime_two h rfl).symm.pow_right k
  have hc2m : Nat.Coprime m (Nat.card (twoSub A)) :=
    Nat.coprime_of_dvd fun p hp hpm hp2 ↦ hm_odd (hp_2 p hp hp2 ▸ hpm)
  have ho : Nat.card (oddSub A) = m := Nat.dvd_antisymm
    (hco2.dvd_of_dvd_mul_right ⟨Nat.card (twoSub A), by linarith [hpc]⟩)
    (hc2m.dvd_of_dvd_mul_right ⟨2 ^ k, by linarith [hpc]⟩)
  refine ⟨⟨eqv, fun _ _ ↦ rfl⟩, hp_odd, hp_2, ho, ?_⟩
  rw [ho] at hpc; exact mul_left_cancel₀ (Nat.ordCompl_pos 2 hpos.ne').ne' (by rw [hpc, mul_comm])

private lemma cyclic_twoGroup_card_pow_mul_odd_eq_involution {C : Type*} [CommGroup C] [Finite C]
    [IsCyclic C] {t : ℕ} (ht : 1 ≤ t) (hcard : Nat.card C = 2 ^ t) {η : C}
    (hη2 : η ^ 2 = 1) (hη1 : η ≠ 1) {d : ℕ} (hd : Odd d) (r : ℕ) :
    Nat.card { v : C // v ^ (2 ^ r * d) = η } = if r < t then 2 ^ r else 0 := by
  classical
  split_ifs with hr
  · have hgcd : (2 ^ t).gcd (2 ^ r * d) = 2 ^ r := by
      have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hd.not_two_dvd_nat).pow_left (t - r)
      rw [show 2 ^ t = 2 ^ r * 2 ^ (t - r) by rw [← pow_add, Nat.add_sub_cancel' hr.le],
        Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
    have h2R : 2 ∣ Nat.card (powMonoidHom (2 ^ r * d) : C →* C).range := by
      rw [IsCyclic.card_powMonoidHom_range, hcard, hgcd, Nat.pow_div hr.le (by decide),
        ← Nat.sub_add_cancel (by omega : 1 ≤ t - r), pow_succ']; exact dvd_mul_right 2 _
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' 2 h2R
    have hζ1 : ζ.1 ≠ 1 := fun h1 ↦ by
      have : ζ = 1 := Subtype.ext h1; rw [this, orderOf_one] at hζ; omega
    have hζ2 : ζ.1 ^ 2 = 1 := by
      have h := pow_orderOf_eq_one ζ; rw [hζ] at h; exact congrArg Subtype.val h
    have hK2 : Nat.card (powMonoidHom 2 : C →* C).ker = 2 := by
      rw [IsCyclic.card_powMonoidHom_ker, hcard, Nat.gcd_eq_right
        (by rw [← Nat.sub_add_cancel ht, pow_succ']; exact dvd_mul_right 2 _)]
    have hζη : ζ.1 = η := by
      by_contra hne
      let s3 : Finset (powMonoidHom 2 : C →* C).ker := {⟨1, one_pow 2⟩, ⟨η, hη2⟩, ⟨ζ.1, hζ2⟩}
      have hs3 : s3.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hη1.symm, hζ1.symm]),
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, Ne.symm hne]),
            Finset.card_singleton]
      have hfin := Fintype.ofFinite (powMonoidHom 2 : C →* C).ker
      have hle := @Finset.card_le_univ _ hfin s3
      rw [@Fintype.card_eq_nat_card _ hfin, hK2] at hle; omega
    obtain ⟨v₀, hv₀⟩ := ζ.2; have hv : v₀ ^ (2 ^ r * d) = η := by simpa [hζη] using hv₀
    have heqv : { v : C // v ^ (2 ^ r * d) = η } ≃ (powMonoidHom (2 ^ r * d) : C →* C).ker :=
      ⟨fun ⟨v, h⟩ ↦ ⟨v₀⁻¹ * v, by
          rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow, hv, h, inv_mul_cancel]⟩,
        fun ⟨k, hk⟩ ↦ ⟨v₀ * k, by rw [mul_pow, hv, show k ^ (2 ^ r * d) = 1 from hk, mul_one]⟩,
        fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
    rw [Nat.card_congr heqv, IsCyclic.card_powMonoidHom_ker, hcard, hgcd]
  · obtain ⟨m, hm⟩ := Nat.pow_dvd_pow 2 (not_lt.mp hr)
    have : IsEmpty { v : C // v ^ (2 ^ r * d) = η } := ⟨fun ⟨v, hv⟩ ↦ hη1 (hv.symm.trans (by
      have hvt : v ^ (2 ^ t) = 1 := by rw [← hcard]; exact pow_card_eq_one' (x := v)
      rw [hm, pow_mul, pow_mul, hvt, one_pow, one_pow]))⟩
    exact Nat.card_of_isEmpty

private lemma sum_two_pow_mul_le (k s' : ℕ) (hs : 1 ≤ s') :
    (2 ≤ k → 2 * (1 + ∑ r ∈ Finset.range s', 2 ^ (k * r)) ≤ 2 ^ (k * s')) ∧
    (3 ≤ k → 4 * (1 + ∑ r ∈ Finset.range s', 2 ^ (k * r)) ≤ 2 ^ (k * s')) := by
  induction s' with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp only [zero_add, Finset.sum_range_one, mul_zero, pow_zero, mul_one]
      exact ⟨fun hk ↦ le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk),
        fun hk ↦ le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)⟩
    · obtain ⟨ih2, ih3⟩ := ih hm
      rw [Finset.sum_range_succ, show k * (m + 1) = k + k * m by ring, pow_add]
      refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
      · have := ih2 hk; have h4 : 4 ≤ 2 ^ k := le_trans (by decide)
          (Nat.pow_le_pow_right (by decide) hk)
        have := Nat.mul_le_mul_right (2 ^ (k * m)) (by omega : 3 ≤ 2 ^ k); omega
      · have := ih3 hk; have h8 : 8 ≤ 2 ^ k := le_trans (by decide)
          (Nat.pow_le_pow_right (by decide) hk)
        have := Nat.mul_le_mul_right (2 ^ (k * m)) (by omega : 5 ≤ 2 ^ k); omega

/-! #### 4.4 Prime-Power Torus Structure and Quantitative Bounds -/

private lemma lucasNormOneSubgroup_prime_struct {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {D : ℤ}
    (hDp : (D : ZMod p) ≠ 0) :
    IsCyclic (L1 p D) ∧ 2 ∣ Nat.card (L1 p D) ∧
      (IsSquare (D : ZMod p) → Nat.card (L1 p D) = p - 1) ∧
      (¬ IsSquare (D : ZMod p) → Nat.card (L1 p D) = p + 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  have hcop : Nat.Coprime p D.natAbs := hp.coprime_iff_not_dvd.mpr fun hd ↦
    hDp ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr (Int.natCast_dvd.mpr hd))
  by_cases hsq : IsSquare (D : ZMod p)
  · obtain ⟨δ, hδ⟩ := hsq
    have hδ2 : δ ^ 2 = (D : ZMod p) := by rw [sq, hδ]
    have hδ0 : δ ≠ 0 := fun h ↦ hDp (by rw [hδ, h, mul_zero])
    let e := quadFrobeniusSplitEquiv hp2 hδ2 hδ0
    let eU := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
    let phi : L1 p D ≃* (ZMod p)ˣ :=
      { toFun := fun γ ↦ (eU γ.1).1
        invFun := fun u ↦ ⟨eU.symm (u, u⁻¹), by
          have h := quadFrobeniusSplitEquiv_norm hp2 hδ2 hδ0 (eU.symm (u, u⁻¹)).1
          have heq : (e (eU.symm (u, u⁻¹)).1).1 * (e (eU.symm (u, u⁻¹)).1).2 =
              ((eU (eU.symm (u, u⁻¹))).1 : ZMod p) * ((eU (eU.symm (u, u⁻¹))).2 : ZMod p) := rfl
          rw [mem_lucasNormOneSubgroup_iff, ← h, heq, eU.apply_symm_apply]
          dsimp; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
        left_inv := fun γ ↦ Subtype.ext (eU.injective (by
          have hn : (eU γ.1).1.1 * (eU γ.1).2.1 = 1 := by
            change (e γ.1.1).1 * (e γ.1.1).2 = 1
            rw [quadFrobeniusSplitEquiv_norm, mem_lucasNormOneSubgroup_iff.mp γ.2]
          rw [eU.apply_symm_apply]; exact Prod.ext rfl (Units.ext
            (by rw [Units.val_inv_eq_inv_val]; exact eq_inv_of_mul_eq_one_right hn)).symm))
        right_inv := fun u ↦ congrArg Prod.fst (eU.apply_symm_apply (u, u⁻¹))
        map_mul' := fun γ₁ γ₂ ↦ congrArg Prod.fst (eU.map_mul γ₁.1 γ₂.1) }
    have hc : Nat.card (L1 p D) = p - 1 := by rw [Nat.card_congr phi.toEquiv, card_zmod_p hp]
    have h2 : 2 ∣ p - 1 := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by omega⟩
    exact ⟨isCyclic_of_injective phi.toMonoidHom phi.injective, hc ▸ h2,
      fun _ ↦ hc, fun h ↦ absurd ⟨δ, hδ⟩ h⟩
  · have : Fact (∀ r : ZMod p, r ^ 2 ≠ (D : ZMod p) + 0 * r) :=
      ⟨fun r hr ↦ hsq ⟨r, by rw [← sq, hr, zero_mul, add_zero]⟩⟩
    let eqP : QF p D ≃ ZMod p × ZMod p :=
      ⟨fun z ↦ (z.re, z.im), fun w ↦ ⟨w.1, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let _ : Fintype (QF p D) := Fintype.ofEquiv _ eqP.symm
    have hunits : Nat.card (QF p D)ˣ = (p - 1) * (p + 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, Fintype.card_congr eqP, Fintype.card_prod,
        ZMod.card, ← sq]; zify [Nat.one_le_pow 2 p hp.pos, hp.one_lt.le]; ring
    have hm := card_quadFrobeniusUnits_eq_totient_mul_normOne hp.pos hodd hcop
    rw [hunits, card_zmod_p hp] at hm
    have hc : Nat.card (L1 p D) = p + 1 :=
      mul_left_cancel₀ (Nat.sub_ne_zero_of_lt hp.one_lt) hm.symm
    have h2 : 2 ∣ p + 1 := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k + 1, by omega⟩
    exact ⟨Subgroup.isCyclic _, hc ▸ h2, fun h ↦ absurd h hsq, fun _ ↦ hc⟩

private def lucasNegOne (N : ℕ) (D : ℤ) : L1 N D :=
  ⟨-1, by
    rw [mem_lucasNormOneSubgroup_iff]
    simp [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩

@[simp] private lemma lucasNegOne_val (N : ℕ) (D : ℤ) : (lucasNegOne N D : (QF N D)ˣ) = -1 := rfl

private lemma lucasNegOne_ne_one {N : ℕ} (hN : 1 < N) (hodd : Odd N) (D : ℤ) :
    lucasNegOne N D ≠ 1 := fun h1 ↦ by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  have hr := congrArg (fun γ : L1 N D ↦ (γ.1 : QF N D).re) h1
  simp only [lucasNegOne_val, Units.val_neg, Units.val_one, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.re_one, Subgroup.coe_one] at hr
  exact (isUnit_two hodd).ne_zero (by linear_combination -hr)

private lemma lucasNormOneSubgroup_primePow_struct {p e d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) {D : ℤ} (hDp : (D : ZMod p) ≠ 0) (hd_odd : Odd d) (hcop_pd : Nat.Coprime p d) :
    let T := L1 (p ^ e) D
    Nat.card T = p ^ (e - 1) * Nat.card (L1 p D) ∧ IsCyclic (twoSub T) ∧ 1 ≤ twoExp T ∧
      lucasNegOne (p ^ e) D ∈ twoSub T ∧ lucasNegOne (p ^ e) D ≠ 1 ∧
      lucasNegOne (p ^ e) D ^ 2 = 1 ∧
      p ^ (e - 1) * Nat.card { u : oddSub T // u ^ d = 1 } ≤ Nat.card (oddSub T) := by
  intro T; have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  have hodd_pe : Odd (p ^ e) := hodd_p.pow; have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  have hcop_pD : Nat.Coprime p D.natAbs := hp.coprime_iff_not_dvd.mpr fun hd ↦
    hDp ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr (Int.natCast_dvd.mpr hd))
  let π : ZMod (p ^ e) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hπ_ker : Nat.card π.toAddMonoidHom.ker = p ^ (e - 1) := by
    have hc (n : ℕ) [NeZero n] : Nat.card (Multiplicative (ZMod n)) = n := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have h := card_surj π.toAddMonoidHom.toMultiplicative
      fun y : Multiplicative (ZMod p) ↦
        ⟨Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ZMod (p ^ e)), by
          change π ((Multiplicative.toAdd y).val : ZMod (p ^ e)) = Multiplicative.toAdd y
          rw [map_natCast, ZMod.natCast_zmod_val]⟩
    rw [hc, hc] at h
    exact mul_left_cancel₀ hp.ne_zero (h.symm.trans (by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']))
  let φ := quadMapRingHom π D; let redU : (QF (p ^ e) D)ˣ →* (QF p D)ˣ := Units.map φ.toMonoidHom
  have hunit_lift (z : QF (p ^ e) D) (hz : π z.norm ≠ 0) : IsUnit z := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← ZMod.natCast_zmod_val z.norm,
      ZMod.isUnit_iff_coprime]
    refine (hp.coprime_iff_not_dvd.mpr fun hd ↦ hz ?_).symm.pow_right e
    rw [← ZMod.natCast_zmod_val z.norm, map_natCast, ZMod.natCast_eq_zero_iff]; exact hd
  have hredU_surj : Function.Surjective redU := fun w ↦ by
    let z : QF (p ^ e) D := ⟨w.1.re.val, w.1.im.val⟩
    have hz : φ z = w.1 := by ext <;> simp [φ, z, π]
    exact ⟨(hunit_lift z ((quadMapRingHom_norm π D z ▸ hz ▸
      QuadraticAlgebra.isUnit_iff_norm_isUnit.mp w.isUnit).ne_zero)).unit, Units.ext hz⟩
  have hredU_ker : Nat.card redU.ker = p ^ (e - 1) * p ^ (e - 1) := by
    let eqv : redU.ker ≃ π.toAddMonoidHom.ker × π.toAddMonoidHom.ker :=
      { toFun := fun α ↦
          (⟨(α.1 : QF (p ^ e) D).re - 1, by
            have h1 := congrArg QuadraticAlgebra.re (Units.ext_iff.mp (MonoidHom.mem_ker.mp α.2))
            change π _ = 1 at h1; change π (_ - 1) = 0; rw [map_sub, h1, map_one, sub_self]⟩,
           ⟨(α.1 : QF (p ^ e) D).im, congrArg QuadraticAlgebra.im
             (Units.ext_iff.mp (MonoidHom.mem_ker.mp α.2))⟩)
        invFun := fun ⟨a, b⟩ ↦
          let z : QF (p ^ e) D := ⟨1 + a.1, b.1⟩
          have hzn : π z.norm = 1 := by
            simp [z, QuadraticAlgebra.norm_def, show π a.1 = 0 from a.2, show π b.1 = 0 from b.2]
          ⟨(hunit_lift z (hzn ▸ one_ne_zero)).unit, by
            rw [MonoidHom.mem_ker]; apply Units.ext; ext
            · change π (1 + a.1) = 1; rw [map_add, map_one, show π a.1 = 0 from a.2, add_zero]
            · exact b.2⟩
        left_inv := fun _ ↦ Subtype.ext (Units.ext (by ext <;> simp))
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
    rw [Nat.card_congr eqv, Nat.card_prod, hπ_ker]
  have hcard_T : Nat.card T = p ^ (e - 1) * Nat.card (L1 p D) := by
    have hU := card_surj redU hredU_surj
    rw [card_quadFrobeniusUnits_eq_totient_mul_normOne hpe_pos hodd_pe (hcop_pD.pow_left e),
      card_quadFrobeniusUnits_eq_totient_mul_normOne hp.pos hodd_p hcop_pD,
      card_zmod_pp hp he, card_zmod_p hp, hredU_ker] at hU
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
      (Nat.sub_ne_zero_of_lt hp.one_lt)) (by linarith [hU])
  let redT : T →* L1 p D :=
    { toFun := fun γ ↦ ⟨redU γ.1, by
        rw [mem_lucasNormOneSubgroup_iff]; change (φ γ.1.1).norm = 1
        rw [quadMapRingHom_norm, mem_lucasNormOneSubgroup_iff.mp γ.2, map_one]⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp [map_mul]) }
  have hker_dvd : Nat.card redT.ker ∣ p ^ (e - 1) * p ^ (e - 1) := hredU_ker ▸
    Subgroup.card_dvd_of_injective
      ({ toFun := fun γ ↦ ⟨γ.1.1, Subtype.ext_iff.mp (MonoidHom.mem_ker.mp γ.2)⟩
         map_one' := rfl, map_mul' := fun _ _ ↦ rfl } : redT.ker →* redU.ker)
      fun _ _ hab ↦ Subtype.ext (Subtype.ext (congrArg (·.1) hab))
  have hker_pow (γ : T) (hγ : γ ∈ redT.ker) : γ ^ (p ^ (e - 1) * p ^ (e - 1)) = 1 := by
    obtain ⟨q, hq⟩ := hker_dvd
    exact congrArg Subtype.val (show (⟨γ, hγ⟩ : redT.ker) ^ (p ^ (e - 1) * p ^ (e - 1)) = 1 by
      rw [hq, pow_mul, pow_card_eq_one', one_pow])
  have hp_struct := lucasNormOneSubgroup_prime_struct hp hp2 hDp
  have : IsCyclic (L1 p D) := hp_struct.1
  have hs_pos : 1 ≤ twoExp T := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two
    (Nat.card_pos.ne')).mp (hcard_T ▸ dvd_mul_of_dvd_right hp_struct.2.1 _)
  have hsplit := commGroup_equiv_odd_prod_two T
  have hcop_p2 : Nat.Coprime p 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_p.not_two_dvd_nat).symm
  have hH2_cyc : IsCyclic (twoSub T) := isCyclic_of_injective (redT.comp (twoSub T).subtype)
    ((injective_iff_map_eq_one (redT.comp (twoSub T).subtype)).mpr fun v hv ↦ by
      have hc := ((hcop_p2.pow_left (e - 1)).mul_left (hcop_p2.pow_left (e -
        1))).pow_right (twoExp T)
      have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hker_pow v.1 (MonoidHom.mem_ker.mpr hv)))
        (orderOf_dvd_of_pow_eq_one (MonoidHom.mem_ker.mp v.2))
      rw [hc.gcd_eq_one, Nat.dvd_one] at ho; exact Subtype.ext (orderOf_eq_one_iff.mp ho))
  have hneg1_sq : lucasNegOne (p ^ e) D ^ 2 = 1 := Subtype.ext (by simp)
  have hneg1_mem : lucasNegOne (p ^ e) D ∈ twoSub T := by
    rw [twoSub, MonoidHom.mem_ker, powMonoidHom_apply, ← Nat.sub_add_cancel hs_pos, pow_succ',
      pow_mul, hneg1_sq, one_pow]
  have hneg1_ne := lucasNegOne_ne_one (Nat.one_lt_pow (by omega) hp.one_lt) hodd_pe D
  have hsplit_p := commGroup_equiv_odd_prod_two (L1 p D)
  have hH_odd_card : Nat.card (oddSub T) = p ^ (e - 1) * Nat.card (oddSub (L1 p D)) := by
    rw [hsplit.2.2.2.1, hsplit_p.2.2.2.1, hcard_T, Nat.ordCompl_mul, Nat.factorization_pow,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hodd_p.not_two_dvd_nat, mul_zero, pow_zero, Nat.div_one]
  have htor_le : Nat.card { u : oddSub T // u ^ d = 1 } ≤ Nat.card (oddSub (L1 p D)) := by
    let f : { u : oddSub T // u ^ d = 1 } → oddSub (L1 p D) := fun u ↦ ⟨redT u.1.1, by
      dsimp only [oddSub]
      rw [MonoidHom.mem_ker, powMonoidHom_apply, ← orderOf_dvd_iff_pow_eq_one]
      have hd_red : (redT u.1.1) ^ d = 1 := by
        rw [← map_pow, show u.1.1 ^ d = 1 from Subtype.ext_iff.mp u.2, map_one]
      have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hd_odd.not_two_dvd_nat).symm.pow_right
        ((Nat.card (L1 p D)).factorization 2)
      exact (hc.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hd_red)).dvd_of_dvd_mul_left
        (by rw [Nat.ordProj_mul_ordCompl_eq_self]
            exact orderOf_dvd_of_pow_eq_one (pow_card_eq_one' (x := redT u.1.1)))⟩
    refine Nat.card_le_card_of_injective f fun u₁ u₂ hu ↦ ?_
    have hker : u₁.1.1 * (u₂.1.1)⁻¹ ∈ redT.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv,
        show redT u₁.1.1 = redT u₂.1.1 from congrArg Subtype.val hu, mul_inv_cancel]
    have hpow2 : (u₁.1.1 * (u₂.1.1)⁻¹) ^ d = 1 := by
      rw [mul_pow, inv_pow, show u₁.1.1 ^ d = 1 from Subtype.ext_iff.mp u₁.2,
        show u₂.1.1 ^ d = 1 from Subtype.ext_iff.mp u₂.2, inv_one, mul_one]
    have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hker_pow _ hker))
      (orderOf_dvd_of_pow_eq_one hpow2)
    rw [((hcop_pd.pow_left (e - 1)).mul_left (hcop_pd.pow_left (e - 1))).gcd_eq_one,
      Nat.dvd_one] at ho
    exact Subtype.ext (Subtype.ext (eq_of_mul_inv_eq_one (orderOf_eq_one_iff.mp ho)))
  exact ⟨hcard_T, hH2_cyc, hs_pos, hneg1_mem, hneg1_ne, hneg1_sq,
    hH_odd_card ▸ Nat.mul_le_mul_left _ htor_le⟩

private lemma lucasNormOneSubgroupEquivPi_negOne {N : ℕ} (hN0 : N ≠ 0) (D : ℤ)
    (p : N.primeFactors) :
    lucasNormOneSubgroupEquivPi hN0 D (lucasNegOne N D) p =
      lucasNegOne (p.1 ^ N.factorization p.1) D := by
  apply Subtype.ext; apply Units.ext; ext
  · change ZMod.equivPi N hN0 (-1 : ZMod N) p = (-1 : ZMod _)
    rw [map_neg, map_one, Pi.neg_apply, Pi.one_apply]
  · change ZMod.equivPi N hN0 (-0 : ZMod N) p = -(0 : ZMod _); simp

private abbrev torusPP (N : ℕ) (D : ℤ) (p : N.primeFactors) : Type :=
  L1 (p.1 ^ N.factorization p.1) D

private lemma strongLucasLiarSet_card_eq_sum {N : ℕ} (hN : 1 < N) (hodd : Odd N) (D : ℤ) :
    let T := L1 N D; let s := (N + 1).factorization 2; let d := ordCompl[2] (N + 1)
    Nat.card (SLL N D) = Nat.card { γ : T // γ ^ d = 1 } +
        ∑ r ∈ Finset.range s, Nat.card { γ : T // γ ^ (2 ^ r * d) = lucasNegOne N D } := by
  classical
  intro T s d; have : NeZero N := ⟨by omega⟩
  have hne1 := lucasNegOne_ne_one hN hodd D
  have hsq1 : lucasNegOne N D ^ 2 = 1 := Subtype.ext (by simp)
  have hd0 {γ : T} {r : ℕ} (h0 : γ ^ d = 1) (hr : γ ^ (2 ^ r * d) = lucasNegOne N D) :
      False := by rw [mul_comm, pow_mul, h0, one_pow] at hr; exact hne1 hr.symm
  have hdr {γ : T} {r₁ r₂ : ℕ} (hlt : r₁ < r₂) (h1 : γ ^ (2 ^ r₁ * d) = lucasNegOne N D)
      (h2 : γ ^ (2 ^ r₂ * d) = lucasNegOne N D) : False := by
    rw [show 2 ^ r₂ * d = (2 ^ r₁ * d) * 2 ^ (r₂ - r₁) by
        rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hlt.le], pow_mul, h1,
      show 2 ^ (r₂ - r₁) = 2 * 2 ^ (r₂ - r₁ - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
      pow_mul, hsq1, one_pow] at h2
    exact hne1 h2.symm
  let eqv : SLL N D ≃ { γ : T // γ ^ d = 1 } ⊕
      Σ r : Fin s, { γ : T // γ ^ (2 ^ r.1 * d) = lucasNegOne N D } :=
    { toFun := fun ⟨γ, hm, hc⟩ ↦ if h0 : (⟨γ, hm⟩ : T) ^ d = 1 then Sum.inl ⟨⟨γ, hm⟩, h0⟩
        else have hex : ∃ r, r < s ∧ (⟨γ, hm⟩ : T) ^ (2 ^ r * d) = lucasNegOne N D :=
            hc.elim (fun h0' ↦ absurd (Subtype.ext h0') h0) fun ⟨r, hrs, hr⟩ ↦ ⟨r, hrs,
              Subtype.ext hr⟩
          Sum.inr ⟨⟨hex.choose, hex.choose_spec.1⟩, ⟨⟨γ, hm⟩, hex.choose_spec.2⟩⟩
      invFun := fun
        | Sum.inl ⟨γ, h0⟩ => ⟨γ.1, γ.2, Or.inl (Subtype.ext_iff.mp h0)⟩
        | Sum.inr ⟨r, ⟨γ, hr⟩⟩ => ⟨γ.1, γ.2, Or.inr ⟨r.1, r.2, Subtype.ext_iff.mp hr⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | Sum.inl ⟨γ, h0⟩ => by dsimp only; split_ifs with h0' <;> [rfl; exact absurd h0 h0']
        | Sum.inr ⟨r, ⟨γ, hr⟩⟩ => by
            dsimp only; split_ifs with h0'
            · exact absurd h0' fun h0 ↦ hd0 h0 hr
            · have hex : ∃ r', r' < s ∧ γ ^ (2 ^ r' * d) = lucasNegOne N D := ⟨r.1, r.2, hr⟩
              have hfin : (⟨hex.choose, hex.choose_spec.1⟩ : Fin s) = r := Fin.ext (by
                by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
                · exact hdr hlt hex.choose_spec.2 hr
                · exact hdr hlt hr hex.choose_spec.2)
              congr 1; exact Sigma.ext hfin (by subst hfin; rfl) }
  rw [Nat.card_congr eqv, Nat.card_sum, Nat.card_sigma,
    Fin.sum_univ_eq_sum_range fun r ↦ Nat.card { γ : T // γ ^ (2 ^ r * d) = lucasNegOne N D }]

private lemma tPP_struct {N d : ℕ} (hN0 : N ≠ 0) (hodd : Odd N) {D : ℤ}
    (hcop : Nat.Coprime N D.natAbs) (hd_odd : Odd d) (hd_dvd : d ∣ N + 1) (p : N.primeFactors) :
    Nat.card (torusPP N D p) = p.1 ^ (N.factorization p.1 - 1) * Nat.card (L1 p.1 D) ∧
      IsCyclic (twoSub (torusPP N D p)) ∧ 1 ≤ twoExp (torusPP N D p) ∧
      lucasNegOne (p.1 ^ N.factorization p.1) D ∈ twoSub (torusPP N D p) ∧
      lucasNegOne (p.1 ^ N.factorization p.1) D ≠ 1 ∧
      lucasNegOne (p.1 ^ N.factorization p.1) D ^ 2 = 1 ∧
      p.1 ^ (N.factorization p.1 - 1) * Nat.card { u : oddSub (torusPP N D p) // u ^ d = 1 } ≤
        Nat.card (oddSub (torusPP N D p)) := by
  have hp := Nat.prime_of_mem_primeFactors p.2; have hpd := Nat.dvd_of_mem_primeFactors p.2
  exact lucasNormOneSubgroup_primePow_struct hp (fun h ↦ hodd.not_two_dvd_nat (h ▸ hpd))
    (hp.factorization_pos_of_dvd hN0 hpd) (fun h0 ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸
      Nat.dvd_gcd hpd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd D p.1).mp h0))))
    hd_odd (hp.coprime_iff_not_dvd.mpr fun h ↦
      hp.not_dvd_one ((Nat.dvd_add_right hpd).mp (dvd_trans h hd_dvd)))

private lemma torusTwo_card_pow {N d : ℕ} (hN0 : N ≠ 0) (hodd : Odd N) {D : ℤ}
    (hcop : Nat.Coprime N D.natAbs) (hd_odd : Odd d) (hd_dvd : d ∣ N + 1)
    (p : N.primeFactors) (η : twoSub (torusPP N D p))
    (hη : (η : torusPP N D p) = lucasNegOne (p.1 ^ N.factorization p.1) D) (r : ℕ) :
    Nat.card { v : twoSub (torusPP N D p) // v ^ (2 ^ r * d) = η } =
      if r < twoExp (torusPP N D p) then 2 ^ r else 0 := by
  have st := tPP_struct hN0 hodd hcop hd_odd hd_dvd p
  have : NeZero (p.1 ^ N.factorization p.1) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have hfin : Finite (torusPP N D p) := inferInstance
  have : Finite (twoSub (torusPP N D p)) := @Subtype.finite _ hfin _
  have : IsCyclic (twoSub (torusPP N D p)) := st.2.1
  exact cyclic_twoGroup_card_pow_mul_odd_eq_involution st.2.2.1
    (@commGroup_equiv_odd_prod_two (torusPP N D p) _ hfin).2.2.2.2
    (Subtype.ext (by change (η : torusPP N D p) ^ 2 = 1; rw [hη]; exact st.2.2.2.2.2.1))
    (fun h1 ↦ st.2.2.2.2.1 (hη ▸ congrArg Subtype.val h1)) hd_odd r

private lemma strongLucasLiarSet_card_eq {N : ℕ} (hN : 1 < N) (hodd : Odd N) {D : ℤ}
    (hcop : Nat.Coprime N D.natAbs) :
    let s := (N + 1).factorization 2; let d := ordCompl[2] (N + 1)
    let s' := sInf (insert s (Set.range (fun p : N.primeFactors ↦ twoExp (torusPP N D p))))
    1 ≤ s' ∧ s' ≤ s ∧ (∀ p : N.primeFactors, s' ≤ twoExp (torusPP N D p)) ∧
      Nat.card (L1 N D) = (∏ p : N.primeFactors, Nat.card (oddSub (torusPP N D p))) *
        (∏ p : N.primeFactors, 2 ^ twoExp (torusPP N D p)) ∧
      Nat.card (SLL N D) =
        (∏ p : N.primeFactors, Nat.card { u : oddSub (torusPP N D p) // u ^ d = 1 }) *
          (1 + ∑ r ∈ Finset.range s', 2 ^ (N.primeFactors.card * r)) := by
  classical
  intro s d s'; have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩; let T := L1 N D
  have hs_pos : 1 ≤ s := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp
    (by rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩)
  have hd_odd : Odd d := Nat.odd_iff.mpr
    (by have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : N + 1 ≠ 0); omega)
  have hd_dvd : d ∣ N + 1 := Nat.ordCompl_dvd (N + 1) 2
  have hst := fun p ↦ tPP_struct hN0 hodd hcop hd_odd hd_dvd p
  have hs'_pos : 1 ≤ s' := le_csInf (Set.insert_nonempty s _) fun x hx ↦
    hx.elim (fun h ↦ h ▸ hs_pos) fun ⟨p, hp⟩ ↦ hp ▸ (hst p).2.2.1
  have hs'_le_s : s' ≤ s := Nat.sInf_le (Set.mem_insert s _)
  have hs'_le_p (p : N.primeFactors) : s' ≤ twoExp (torusPP N D p) :=
    Nat.sInf_le (Set.mem_insert_of_mem s ⟨p, rfl⟩)
  have hfin_Tp (p : N.primeFactors) : Finite (torusPP N D p) := by
    have : NeZero (p.1 ^ N.factorization p.1) :=
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    infer_instance
  let split_p (p : N.primeFactors) := @commGroup_equiv_odd_prod_two (torusPP N D p) _ (hfin_Tp p)
  have hcard_H2 (p : N.primeFactors) : Nat.card (twoSub (torusPP N D p)) =
    2 ^ twoExp (torusPP N D p) :=
    (split_p p).2.2.2.2
  let eqv_p (p : N.primeFactors) := (split_p p).1.choose
  let Φ₁ := lucasNormOneSubgroupEquivPi hN0 D
  let Φ : (Π p : N.primeFactors, oddSub (torusPP N D p)) ×
      (Π p : N.primeFactors, twoSub (torusPP N D p)) ≃* T :=
    { toFun := fun ⟨u, v⟩ ↦ Φ₁.symm (fun p ↦ eqv_p p (u p, v p))
      invFun := fun γ ↦ (fun p ↦ ((eqv_p p).symm (Φ₁ γ p)).1, fun p ↦ ((eqv_p p).symm (Φ₁ γ p)).2)
      left_inv := fun ⟨_, _⟩ ↦ by ext p <;> simp [Φ₁.apply_symm_apply]
      right_inv := fun _ ↦ by simp
      map_mul' := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ by
        change Φ₁.symm (fun p ↦ eqv_p p (u₁ p * u₂ p, v₁ p * v₂ p)) =
          Φ₁.symm (fun p ↦ eqv_p p (u₁ p, v₁ p)) * Φ₁.symm (fun p ↦ eqv_p p (u₂ p, v₂ p))
        rw [← map_mul]; congr 1; funext p; exact (eqv_p p).map_mul (u₁ p, v₁ p) (u₂ p, v₂ p) }
  have hcard_T : Nat.card T = (∏ p : N.primeFactors, Nat.card (oddSub (torusPP N D p))) *
      (∏ p : N.primeFactors, 2 ^ twoExp (torusPP N D p)) := by
    rw [← Nat.card_congr Φ.toEquiv, Nat.card_prod, Nat.card_pi, Nat.card_pi]
    exact congrArg _ (Finset.prod_congr rfl fun p _ ↦ hcard_H2 p)
  let η : Π p : N.primeFactors, twoSub (torusPP N D p) := fun p ↦ ⟨lucasNegOne _ D, (hst p).2.2.2.1⟩
  have hΦ_neg1 : Φ (1, η) = lucasNegOne N D := by
    change Φ₁.symm (fun p ↦ eqv_p p (1, η p)) = lucasNegOne N D
    rw [MulEquiv.symm_apply_eq]; funext p
    rw [(split_p p).1.choose_spec, Subgroup.coe_one, one_mul]
    exact (lucasNormOneSubgroupEquivPi_negOne hN0 D p).symm
  have hpow_d_H2 {p : N.primeFactors} {v : twoSub (torusPP N D p)} (hv : v ^ d = 1) : v = 1 := by
    have : Finite (twoSub (torusPP N D p)) := @Subtype.finite _ (hfin_Tp p) _
    have h2 : orderOf v ∣ 2 ^ twoExp (torusPP N D p) := by
      rw [← hcard_H2 p]; let hf := Fintype.ofFinite (twoSub (torusPP N D p))
      rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp
      (((Nat.prime_two.coprime_iff_not_dvd.mpr hd_odd.not_two_dvd_nat).symm.pow_right
          _).gcd_eq_one ▸
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hv) h2))
  have hpow_Hodd (k : ℕ) {p : N.primeFactors} {u : oddSub (torusPP N D p)}
      (hu : u ^ (2 ^ k * d) = 1) : u ^ d = 1 := by
    have : Finite (oddSub (torusPP N D p)) := @Subtype.finite _ (hfin_Tp p) _
    have ho := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
      (split_p p).2.1 2 Nat.prime_two h2 rfl).symm.pow_right k
    have h2 : orderOf (u ^ d) ∣ Nat.card (oddSub (torusPP N D p)) := by
      let hf := Fintype.ofFinite (oddSub (torusPP N D p))
      rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (ho.gcd_eq_one ▸ Nat.dvd_gcd h2
      (orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, hu]))))
  have hcard_pow (k : ℕ) (η₂ : Π p : N.primeFactors, twoSub (torusPP N D p)) :
      Nat.card { γ : T // γ ^ (2 ^ k * d) = Φ (1, η₂) } =
        (∏ p : N.primeFactors, Nat.card { u : oddSub (torusPP N D p) // u ^ d = 1 }) *
          ∏ p : N.primeFactors, Nat.card { v : twoSub (torusPP N D p) // v ^ (2 ^ k * d) =
            η₂ p } := by
    let e : { γ : T // γ ^ (2 ^ k * d) = Φ (1, η₂) } ≃
        (Π p : N.primeFactors, { u : oddSub (torusPP N D p) // u ^ d = 1 }) ×
          (Π p : N.primeFactors, { v : twoSub (torusPP N D p) // v ^ (2 ^ k * d) = η₂ p }) :=
      { toFun := fun ⟨γ, hγ⟩ ↦
          have huv : Φ.symm γ ^ (2 ^ k * d) = (1, η₂) := by rw [← map_pow, hγ, Φ.symm_apply_apply]
          (fun p ↦ ⟨(Φ.symm γ).1 p, hpow_Hodd k (congrFun (congrArg Prod.fst huv) p)⟩,
           fun p ↦ ⟨(Φ.symm γ).2 p, congrFun (congrArg Prod.snd huv) p⟩)
        invFun := fun ⟨u, v⟩ ↦ ⟨Φ (fun p ↦ (u p).1, fun p ↦ (v p).1), by
          have hp : ((fun p ↦ (u p).1, fun p ↦ (v p).1) :
              (Π p, oddSub (torusPP N D p)) × (Π p, twoSub (torusPP N D p))) ^ (2 ^ k * d) =
              (1, η₂) :=
            Prod.ext (funext fun p ↦ by
              change (u p).1 ^ (2 ^ k * d) = 1; rw [mul_comm, pow_mul, (u p).2, one_pow])
              (funext fun p ↦ (v p).2)
          rw [← map_pow, hp]⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Φ.symm.injective (by simp))
        right_inv := fun ⟨_, _⟩ ↦
          Prod.ext (funext fun _ ↦ Subtype.ext (by simp)) (funext fun _ ↦ Subtype.ext (by simp)) }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_pi, Nat.card_pi]
  have hcard_0 : Nat.card { γ : T // γ ^ d = 1 } =
      ∏ p : N.primeFactors, Nat.card { u : oddSub (torusPP N D p) // u ^ d = 1 } := by
    have h := hcard_pow 0 1; simp only [pow_zero, one_mul, Prod.mk_one_one, map_one] at h
    have h1 (p : N.primeFactors) : Nat.card { v : twoSub (torusPP N D p) // v ^ d = 1 } = 1 :=
      @Nat.card_unique _ ⟨⟨1, one_pow _⟩⟩
        ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((hpow_d_H2 ha).trans (hpow_d_H2 hb).symm)⟩
    simpa [h1] using h
  have hsum_r : ∑ r ∈ Finset.range s, Nat.card { γ : T // γ ^ (2 ^ r * d) = lucasNegOne N D } =
      (∏ p : N.primeFactors, Nat.card { u : oddSub (torusPP N D p) // u ^ d = 1 }) *
        ∑ r ∈ Finset.range s', 2 ^ (N.primeFactors.card * r) := by
    have hprod_eq (r : ℕ) (hr : r < s) :
        (∏ p : N.primeFactors, if r < twoExp (torusPP N D p) then 2 ^ r else 0) =
          if r < s' then 2 ^ (N.primeFactors.card * r) else 0 := by
      split_ifs with hrs'
      · rw [Finset.prod_congr rfl fun p _ ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (lt_of_lt_of_le hrs' (hs'_le_p p)) h, Finset.prod_const, Finset.card_univ,
          Fintype.card_coe, ← pow_mul, mul_comm]
      · obtain ⟨p₀, hp₀⟩ := (Set.mem_insert_iff.mp (Nat.sInf_mem (Set.insert_nonempty s
          (Set.range fun p : N.primeFactors ↦ twoExp (torusPP N D p))))).resolve_left (by omega)
        dsimp only at hp₀
        exact Finset.prod_eq_zero (Finset.mem_univ p₀)
          (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
    calc ∑ r ∈ Finset.range s, Nat.card { γ : T // γ ^ (2 ^ r * d) = lucasNegOne N D }
        = (∏ p : N.primeFactors, Nat.card { u : oddSub (torusPP N D p) // u ^ d = 1 }) *
            ∑ r ∈ Finset.range s, if r < s' then 2 ^ (N.primeFactors.card * r) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [← hΦ_neg1, hcard_pow r η, Finset.prod_congr rfl fun p _ ↦
            torusTwo_card_pow hN0 hodd hcop hd_odd hd_dvd p (η p) rfl r,
            hprod_eq r (Finset.mem_range.mp hr)]
      _ = _ := by
          congr 1; rw [← Finset.sum_subset (Finset.range_mono hs'_le_s) (fun r _ hr ↦
            ite_eq_right_iff.mpr fun hlt ↦ absurd (Finset.mem_range.mpr hlt) hr)]
          exact Finset.sum_congr rfl fun r hr ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hr) h
  refine ⟨hs'_pos, hs'_le_s, hs'_le_p, hcard_T, ?_⟩
  rw [strongLucasLiarSet_card_eq_sum hN hodd D, hcard_0, hsum_r, ← mul_one_add]

private lemma strongLucasLiarSet_card_le_aux {N : ℕ} (hN : 1 < N) (hodd : Odd N) (hnp : ¬ N.Prime)
    {D : ℤ} (hjac : jacobiSym D N = -1) :
    2 * Nat.card (SLL N D) ≤ Nat.card (L1 N D) ∧
      (N.primeFactors.card ≠ 2 ∨ ¬ Squarefree N → 4 * Nat.card (SLL N D) ≤ Nat.card (L1 N D)) := by
  have hN0 : N ≠ 0 := by omega
  have hcop := coprime_of_jacobiSym_eq_neg_one hN0 hjac
  obtain ⟨hs'_pos, _, hs'_le_p, hcard_T, hcard_S⟩ := strongLucasLiarSet_card_eq hN hodd hcop
  set k := N.primeFactors.card
  obtain ⟨p_any, hp_any⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  let p_ex : N.primeFactors := ⟨p_any, Nat.mem_primeFactors.mpr ⟨hp_any.1, hp_any.2, hN0⟩⟩
  let d := ordCompl[2] (N + 1)
  let s' := sInf (insert ((N + 1).factorization 2)
    (Set.range fun p : N.primeFactors ↦ twoExp (torusPP N D p)))
  let U_tor := ∏ p : N.primeFactors, Nat.card { u : oddSub (torusPP N D p) // u ^ d = 1 }
  let U_odd := ∏ p : N.primeFactors, Nat.card (oddSub (torusPP N D p))
  have hd_odd : Odd d := Nat.odd_iff.mpr
    (by have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : N + 1 ≠ 0); omega)
  have hU_prod : (∏ p : N.primeFactors, p.1 ^ (N.factorization p.1 - 1)) * U_tor ≤ U_odd := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_le_prod fun p _ ↦
      (tPP_struct hN0 hodd hcop hd_odd (Nat.ordCompl_dvd (N + 1) 2) p).2.2.2.2.2.2
  have hU_le : U_tor ≤ U_odd := Finset.prod_le_prod fun p _ ↦
    have : NeZero (p.1 ^ N.factorization p.1) :=
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
  have hs'_prod : 2 ^ (k * s') ≤ ∏ p : N.primeFactors, 2 ^ twoExp (torusPP N D p) := by
    rw [show 2 ^ (k * s') = ∏ _p : N.primeFactors, 2 ^ s' by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul, mul_comm]]
    exact Finset.prod_le_prod fun p _ ↦ Nat.pow_le_pow_right (by decide) (hs'_le_p p)
  have hge1_k : 1 ≤ k := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨p_ex.1, p_ex.2⟩)
  have hle_single (p : N.primeFactors) :
      p.1 ^ (N.factorization p.1 - 1) ≤ ∏ q : N.primeFactors, q.1 ^ (N.factorization q.1 - 1) :=
    Finset.single_le_prod (f := fun q : N.primeFactors ↦ q.1 ^ (N.factorization q.1 - 1))
      (fun q _ ↦ Nat.one_le_pow _ q.1 (Nat.prime_of_mem_primeFactors q.2).pos) (Finset.mem_univ p)
  have hk1_factor (hnsqf : ¬ Squarefree N) : 3 * U_tor ≤ U_odd := by
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℕ, 2 ≤ N.factorization p₀ := by
      by_contra hall; push Not at hall
      exact hnsqf ((Nat.squarefree_iff_factorization_le_one hN0).mpr fun p ↦
        Nat.lt_succ_iff.mp (hall p))
    have hm : p₀ ∈ N.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have hp2 : p₀ ≠ 2 := fun h2 ↦ hodd.not_two_dvd_nat (h2 ▸ Nat.dvd_of_mem_primeFactors hm)
    have h3 : 3 ≤ p₀ ^ (N.factorization p₀ - 1) := le_trans
      (by have := (Nat.prime_of_mem_primeFactors hm).two_le; omega) (Nat.le_self_pow (by omega) p₀)
    exact le_trans (Nat.mul_le_mul_right U_tor (le_trans h3 (hle_single ⟨p₀, hm⟩))) hU_prod
  have hk1_case (hk1 : k = 1) : 4 * Nat.card (SLL N D) ≤ Nat.card (L1 N D) := by
    have hpf_eq : N.primeFactors = {p_ex.1} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hk1
      have : p_ex.1 = x := Finset.mem_singleton.mp (hx ▸ p_ex.2); rwa [← this] at hx
    have hp₀ := Nat.prime_of_mem_primeFactors p_ex.2
    have hN_pow : p_ex.1 ^ N.factorization p_ex.1 = N := by
      simpa [Finsupp.prod, Nat.support_factorization, hpf_eq] using
        Nat.prod_factorization_pow_eq_self hN0
    have he3 : 3 ≤ N.factorization p_ex.1 := by
      by_contra hlt; push Not at hlt
      have := hp₀.factorization_pos_of_dvd hN0 (Nat.dvd_of_mem_primeFactors p_ex.2)
      rcases (show N.factorization p_ex.1 = 1 ∨ N.factorization p_ex.1 = 2 by omega) with h1 | h2
      · rw [h1, pow_one] at hN_pow; exact hnp (hN_pow ▸ hp₀)
      · exact not_sq_jacobi hjac (hN_pow ▸ h2 ▸ ⟨p_ex.1, sq p_ex.1⟩)
    have hp2 : p_ex.1 ≠ 2 := fun h2 ↦ hodd.not_two_dvd_nat (h2 ▸ Nat.dvd_of_mem_primeFactors p_ex.2)
    have hp3 : 3 ≤ p_ex.1 := by have := hp₀.two_le; omega
    have h9 : 9 * U_tor ≤ U_odd := le_trans (Nat.mul_le_mul_right U_tor (le_trans (le_trans
      (by norm_num)
        (le_trans (Nat.pow_le_pow_left hp3 2) (Nat.pow_le_pow_right hp₀.pos (by omega))))
      (hle_single p_ex))) hU_prod
    have hgeom : 1 + ∑ r ∈ Finset.range s', 2 ^ (k * r) = 2 ^ (k * s') := by
      rw [hk1]; simp only [one_mul]; have hs1 : 1 ≤ s' := hs'_pos
      generalize s' = u at hs1 ⊢; induction u with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
        · norm_num
        · rw [Finset.sum_range_succ, ← add_assoc, ih hm, pow_succ']; ring
    rw [hcard_S, hcard_T, hgeom, ← mul_assoc]
    exact Nat.mul_le_mul (le_trans (by omega : 4 * U_tor ≤ 9 * U_tor) h9) hs'_prod
  refine ⟨?_, fun hcond ↦ ?_⟩
  · rcases eq_or_lt_of_le hge1_k with hk1 | hk2
    · exact le_trans (by omega) (hk1_case hk1.symm)
    · rw [hcard_S, hcard_T, mul_left_comm]
      exact Nat.mul_le_mul hU_le (le_trans ((sum_two_pow_mul_le k s' hs'_pos).1 hk2) hs'_prod)
  · rcases Nat.lt_trichotomy k 2 with _ | _ | hk3
    · exact hk1_case (by omega)
    · rw [hcard_S, hcard_T, show 4 * (U_tor * (1 + ∑ r ∈ Finset.range s', 2 ^ (k * r))) =
        (2 * U_tor) * (2 * (1 + ∑ r ∈ Finset.range s', 2 ^ (k * r))) by ring]
      exact Nat.mul_le_mul (le_trans (by omega) (hk1_factor (hcond.resolve_left (by omega))))
        (le_trans ((sum_two_pow_mul_le k s' hs'_pos).1 (by omega)) hs'_prod)
    · rw [hcard_S, hcard_T, mul_left_comm]
      exact Nat.mul_le_mul hU_le (le_trans ((sum_two_pow_mul_le k s' hs'_pos).2 hk3) hs'_prod)

/-- **Exact 1/2 strong-Lucas liar bound**: for odd composite `N > 1` with `jacobiSym D N = -1`,
`2 * Nat.card (strongLucasLiarSet N D) ≤ Nat.card (lucasNormOneSubgroup N D)`. -/
theorem strongLucasLiarSet_card_le {N : ℕ} (hN : 1 < N) (hodd : Odd N) (hnp : ¬ N.Prime)
    {D : ℤ} (hjac : jacobiSym D N = -1) :
    2 * Nat.card (strongLucasLiarSet N D) ≤ Nat.card (lucasNormOneSubgroup N D) :=
  (strongLucasLiarSet_card_le_aux hN hodd hnp hjac).1

/-- **Sharpened 1/4 strong-Lucas liar bound**: if odd composite `N > 1` with `jacobiSym D N = -1`
is not a squarefree product of two primes, then
`4 * Nat.card (strongLucasLiarSet N D) ≤ Nat.card (lucasNormOneSubgroup N D)`. -/
theorem strongLucasLiarSet_card_le_of_not_squarefree_semiprime {N : ℕ} (hN : 1 < N)
    (hodd : Odd N) (hnp : ¬ N.Prime) {D : ℤ} (hjac : jacobiSym D N = -1)
    (hcond : N.primeFactors.card ≠ 2 ∨ ¬ Squarefree N) :
    4 * Nat.card (strongLucasLiarSet N D) ≤ Nat.card (lucasNormOneSubgroup N D) :=
  (strongLucasLiarSet_card_le_aux hN hodd hnp hjac).2 hcond

private lemma sqf_card_le_semiprime {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (ho₁ : Odd p₁) (ho₂ : Odd p₂) {D : ℤ}
    (hjac₁ : jacobiSym D p₁ = 1) (hjac₂ : jacobiSym D p₂ = -1) :
    4 * Nat.card (SQFL (p₁ * p₂) D) ≤ Nat.card (QF (p₁ * p₂) D)ˣ := by
  classical
  let N := p₁ * p₂; have hodd : Odd N := ho₁.mul ho₂
  have hp₁_ne2 : p₁ ≠ 2 := fun h ↦ ho₁.not_two_dvd_nat (h ▸ dvd_rfl)
  have hp₂_ne2 : p₂ ≠ 2 := fun h ↦ ho₂.not_two_dvd_nat (h ▸ dvd_rfl)
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩; have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  have : NeZero N := ⟨mul_ne_zero hp₁.ne_zero hp₂.ne_zero⟩
  have hDp₁ := cast_nz_jacobi hp₁.ne_zero hp₁ dvd_rfl (by rw [hjac₁]; decide)
  have hDp₂ := cast_nz_jacobi hp₂.ne_zero hp₂ dvd_rfl (by rw [hjac₂]; decide)
  let cr := ZMod.chineseRemainder ((Nat.coprime_primes hp₁ hp₂).mpr hne)
  let eR : QF N D ≃+* QF p₁ D × QF p₂ D :=
    { toFun := fun z ↦ (⟨(cr z.re).1, (cr z.im).1⟩, ⟨(cr z.re).2, (cr z.im).2⟩)
      invFun := fun w ↦ ⟨cr.symm (w.1.re, w.2.re), cr.symm (w.1.im, w.2.im)⟩
      left_inv := fun _ ↦ by ext <;> exact cr.symm_apply_apply _
      right_inv := fun _ ↦ Prod.ext
        (QuadraticAlgebra.ext (congrArg (·.1) (cr.apply_symm_apply _))
          (congrArg (·.1) (cr.apply_symm_apply _)))
        (QuadraticAlgebra.ext (congrArg (·.2) (cr.apply_symm_apply _))
          (congrArg (·.2) (cr.apply_symm_apply _)))
      map_mul' := fun _ _ ↦ by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      map_add' := fun _ _ ↦ by ext <;> simp }
  let eU := (Units.mapEquiv eR.toMulEquiv).trans MulEquiv.prodUnits
  have heR_star (z : QF N D) : eR (star z) = (star (eR z).1, star (eR z).2) := by ext <;> simp [eR]
  have heU_conj (α : (QF N D)ˣ) : eU (QFC N D α) = (QFC p₁ D (eU α).1, QFC p₂ D (eU α).2) :=
    Prod.ext (Units.ext (congrArg (·.1) (heR_star α.1))) (Units.ext (congrArg (·.2) (heR_star α.1)))
  obtain ⟨δ, hδ⟩ : IsSquare (D : ZMod p₁) := by
    have : Fact p₁.Prime := ⟨hp₁⟩; by_contra hns
    have := (ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := D) (p := p₁)).mpr hns; omega
  let sp := @quadFrobeniusSplitEquiv p₁ ⟨hp₁⟩ hp₁_ne2 D δ (by rw [sq, hδ])
    (fun h ↦ hDp₁ (by rw [hδ, h, mul_zero]))
  let spU := (Units.mapEquiv sp.toMulEquiv).trans MulEquiv.prodUnits
  have hcard_R1 : Nat.card (QF p₁ D)ˣ = (p₁ - 1) * (p₁ - 1) := by
    rw [Nat.card_congr spU.toEquiv, Nat.card_prod, card_zmod_p hp₁]
  let Q₁ : Set (QF p₁ D)ˣ := { α₁ | (α₁ : QF p₁ D) ^ N = star (α₁ : QF p₁ D) }
  have hQ₁_pow (α₁ : Q₁) : (spU α₁.1).2 = (spU α₁.1).1 ^ N := by
    have h := congrArg sp α₁.2; rw [map_pow, @quadFrobeniusSplitEquiv_star p₁ ⟨hp₁⟩] at h
    exact Units.ext (congrArg Prod.fst h).symm
  have hcard_Q₁ : Nat.card Q₁ ≤ p₁ - 1 := by
    have h := Nat.card_le_card_of_injective (fun α₁ : Q₁ ↦ (spU α₁.1).1) fun a b hab ↦
      Subtype.ext (spU.injective (Prod.ext hab (by dsimp at hab; rw [hQ₁_pow a, hQ₁_pow b, hab])))
    rwa [card_zmod_p hp₁] at h
  have hcard_RN : Nat.card (QF N D)ˣ = Nat.card (QF p₁ D)ˣ * Nat.card (QF p₂ D)ˣ := by
    rw [Nat.card_congr eU.toEquiv, Nat.card_prod]
  have hQ₁_mem (α : (QF N D)ˣ) (hα : α ∈ quadraticFrobeniusLiarSet N D) : (eU α).1 ∈ Q₁ := by
    have h := congrArg (·.1) (congrArg eR (mem_quadraticFrobeniusLiarSet_iff.mp hα))
    rwa [map_pow, heR_star] at h
  by_cases hp₁_ge5 : 5 ≤ p₁
  · have hle := Nat.card_le_card_of_injective (fun α : SQFL N D ↦ (⟨(eU α.1).1, hQ₁_mem α.1 α.2.1⟩,
        (eU α.1).2) : SQFL N D → Q₁ × (QF p₂ D)ˣ) fun _ _ hab ↦ Subtype.ext (eU.injective
        (Prod.ext (congrArg (fun x ↦ x.1.1) hab) (congrArg (·.2) hab)))
    rw [Nat.card_prod] at hle
    calc 4 * Nat.card (SQFL N D) ≤ (4 * Nat.card Q₁) * Nat.card (QF p₂ D)ˣ := by linarith [hle]
      _ ≤ ((p₁ - 1) * (p₁ - 1)) * Nat.card (QF p₂ D)ˣ := Nat.mul_le_mul_right _
          (le_trans (Nat.mul_le_mul_left 4 hcard_Q₁) (Nat.mul_le_mul_right _ (by omega)))
      _ = Nat.card (QF N D)ˣ := by rw [← hcard_R1, ← hcard_RN]
  · have hp₁_sub : p₁ - 1 = 2 := by rcases ho₁ with ⟨k₁, hk₁⟩; have := hp₁.two_le; omega
    have hQ₁_symm (α₁ : Q₁) : lucasNormRatioHom p₁ D α₁.1 = 1 := by
      have hu2 : (spU α₁.1).1 ^ 2 = 1 := by
        simpa [ZMod.card_units_eq_totient, Nat.totient_prime hp₁, hp₁_sub] using
          pow_card_eq_one' (x := (spU α₁.1).1)
      obtain ⟨t, ht⟩ := hodd; have hpowN : (spU α₁.1).1 ^ N = (spU α₁.1).1 := by
        rw [ht, pow_add, pow_mul, hu2, one_pow, one_mul, pow_one]
      have hsp : sp (star (α₁.1 : QF p₁ D)) = sp (α₁.1 : QF p₁ D) := by
        rw [@quadFrobeniusSplitEquiv_star p₁ ⟨hp₁⟩]; ext <;> dsimp
        · exact congrArg Units.val (hQ₁_pow α₁ ▸ hpowN)
        · exact congrArg Units.val (hQ₁_pow α₁ ▸ hpowN).symm
      exact Subtype.ext (div_eq_one.mpr (Units.ext (sp.injective hsp).symm))
    let d := ordCompl[2] (N + 1); let S₂ : Set (L1 p₂ D) := { γ₂ | γ₂ ^ d = 1 }
    let inj2 : SQFL N D → Q₁ × { α₂ : (QF p₂ D)ˣ // lucasNormRatioHom p₂ D α₂ ∈ S₂ } :=
      fun ⟨α, hαQ, hαL⟩ ↦
      have hd_mem : lucasNormRatioHom p₂ D (eU α).2 ∈ S₂ := by
        rcases (mem_strongLucasLiarSet_iff.mp hαL).2 with h0 | ⟨r, _, hr⟩
        · have h := congrArg (fun x : (QF N D)ˣ ↦ (eU x).2) h0
          rw [map_pow, map_one, map_div, heU_conj] at h; exact Subtype.ext h
        · exfalso; have h := congrArg (fun x : (QF N D)ˣ ↦ (eU x).1) hr
          have hneg : (eU (-1 : (QF N D)ˣ)).1 = -1 := by
            apply Units.ext; ext <;>
              [change (cr (-1 : ZMod N)).1 = -1; change (cr (-0 : ZMod N)).1 = -(0 : ZMod p₁)] <;>
              simp
          rw [map_pow, map_div, heU_conj, hneg] at h
          have h1 : (lucasNormRatioHom p₁ D (eU α).1).1 = 1 :=
            congrArg Subtype.val (hQ₁_symm ⟨(eU α).1, hQ₁_mem α hαQ⟩)
          change (lucasNormRatioHom p₁ D (eU α).1).1 ^ (2 ^ r * d) = -1 at h
          rw [h1, one_pow] at h; exact lucasNegOne_ne_one hp₁.one_lt ho₁ D (Subtype.ext h.symm)
      (⟨(eU α).1, hQ₁_mem α hαQ⟩, ⟨(eU α).2, hd_mem⟩)
    have hle_prod := Nat.card_le_card_of_injective inj2 fun _ _ hab ↦ Subtype.ext (eU.injective
      (Prod.ext (congrArg (fun x ↦ x.1.1) hab) (congrArg (fun x ↦ x.2.1) hab)))
    rw [Nat.card_prod] at hle_prod
    have hsurj₂ := lucasNormRatioHom_surjective hp₂.pos ho₂
      (coprime_of_jacobiSym_eq_neg_one hp₂.ne_zero hjac₂)
    have hcard_R2 := card_preimage_surj (lucasNormRatioHom p₂ D) hsurj₂ S₂
    have hcard_R2_all := card_surj (lucasNormRatioHom p₂ D) hsurj₂
    have hS₂_half : 2 * Nat.card S₂ ≤ Nat.card (L1 p₂ D) := by
      let T₂ := L1 p₂ D; have hst₂ := lucasNormOneSubgroup_prime_struct hp₂ hp₂_ne2 hDp₂
      have : IsCyclic T₂ := hst₂.1
      have hd_odd : Odd d := Nat.odd_iff.mpr
        (by have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : N + 1 ≠ 0); omega)
      obtain ⟨m, hm⟩ := hst₂.2.1
      have hdvd : Nat.gcd (Nat.card T₂) d ∣ Nat.card T₂ / 2 := by
        rw [hm, Nat.mul_div_cancel_left _ (by decide), Nat.gcd_comm,
          (Nat.prime_two.coprime_iff_not_dvd.mpr hd_odd.not_two_dvd_nat).gcd_mul_left_cancel_right]
        exact Nat.gcd_dvd_right _ _
      rw [show Nat.card S₂ = Nat.gcd (Nat.card T₂) d from IsCyclic.card_powMonoidHom_ker T₂ d]
      exact le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (Nat.div_pos
        (Nat.le_of_dvd Nat.card_pos hst₂.2.1) (by decide)) hdvd)) (Nat.mul_div_le _ 2)
    have hR₁_half : 2 * Nat.card Q₁ ≤ Nat.card (QF p₁ D)ˣ := by
      rw [hcard_R1, hp₁_sub]; exact Nat.mul_le_mul_left 2 (hp₁_sub ▸ hcard_Q₁)
    calc 4 * Nat.card (SQFL N D) ≤ (2 * Nat.card Q₁) * (2 * Nat.card { α₂ : (QF p₂ D)ˣ //
          lucasNormRatioHom p₂ D α₂ ∈ S₂ }) := by linarith [hle_prod]
      _ ≤ Nat.card (QF p₁ D)ˣ * Nat.card (QF p₂ D)ˣ := Nat.mul_le_mul hR₁_half
          (by rw [hcard_R2, hcard_R2_all, ← mul_assoc]; exact Nat.mul_le_mul_right _ hS₂_half)
      _ = Nat.card (QF N D)ˣ := hcard_RN.symm

/-- **Exact 1/4 Grantham strong quadratic Frobenius liar bound** for odd composite `N > 1` with
`jacobiSym D N = -1`. -/
theorem strongQuadFrobeniusLiarSet_card_le {N : ℕ} (hN : 1 < N) (hodd : Odd N) (hnp : ¬ N.Prime)
    {D : ℤ} (hjac : jacobiSym D N = -1) :
    4 * Nat.card (strongQuadFrobeniusLiarSet N D) ≤ Nat.card (quadFrobeniusRing N D)ˣ := by
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩; have hcop := coprime_of_jacobiSym_eq_neg_one hN0 hjac
  by_cases hcond : N.primeFactors.card ≠ 2 ∨ ¬ Squarefree N
  · have h4 := (strongLucasLiarSet_card_le_aux hN hodd hnp hjac).2 hcond
    let S_sub : Set (L1 N D) := { γ | γ.1 ∈ SLL N D }
    have hcard_S : Nat.card S_sub = Nat.card (SLL N D) := Nat.card_congr
      ⟨fun ⟨γ, h⟩ ↦ ⟨γ.1, h⟩, fun ⟨γ, h⟩ ↦ ⟨⟨γ, (mem_strongLucasLiarSet_iff.mp h).1⟩, h⟩,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hle := Nat.card_le_card_of_injective (fun α : SQFL N D ↦
      (⟨α.1, (mem_strongQuadFrobeniusLiarSet_iff.mp α.2).2⟩ :
        { α : (QF N D)ˣ // lucasNormRatioHom N D α ∈ S_sub }))
      fun _ _ hab ↦ Subtype.ext (congrArg
        (Subtype.val : { α : (QF N D)ˣ // lucasNormRatioHom N D α ∈ S_sub } → _) hab)
    rw [card_preimage_surj (lucasNormRatioHom N D)
      (lucasNormRatioHom_surjective (by omega) hodd hcop)
      S_sub, hcard_S] at hle
    have hker : Nat.card (lucasNormRatioHom N D).ker = Nat.card (ZMod N)ˣ :=
      Nat.card_congr (lucasNormRatioHom_ker_equiv hodd D).toEquiv
    calc 4 * Nat.card (SQFL N D) ≤
      (4 * Nat.card (SLL N D)) * Nat.card (lucasNormRatioHom N D).ker := by
          linarith [hle]
      _ ≤ Nat.card (L1 N D) * Nat.card (ZMod N)ˣ := hker ▸ Nat.mul_le_mul_right _ h4
      _ = Nat.card (QF N D)ˣ := by
          rw [mul_comm, card_quadFrobeniusUnits_eq_totient_mul_normOne (by omega) hodd hcop]
  · push Not at hcond; obtain ⟨q₁, q₂, hne, hpf⟩ := Finset.card_eq_two.mp hcond.1
    have hq_info (q : ℕ) (hqm : q ∈ ({q₁, q₂} : Finset ℕ)) :
        q.Prime ∧ q ∣ N ∧ N.factorization q = 1 ∧ (D : ZMod q) ≠ 0 := by
      have hm : q ∈ N.primeFactors := hpf ▸ hqm
      have hqp := Nat.prime_of_mem_primeFactors hm; have hqd := Nat.dvd_of_mem_primeFactors hm
      exact ⟨hqp, hqd, le_antisymm ((Nat.squarefree_iff_factorization_le_one hN0).mp hcond.2 q)
        (hqp.factorization_pos_of_dvd hN0 hqd), cast_nz_jacobi hN0 hqp hqd (by rw [hjac]; decide)⟩
    obtain ⟨hq₁, hq₁N, hf₁, hDq₁⟩ := hq_info q₁ (Finset.mem_insert_self q₁ {q₂})
    obtain ⟨hq₂, hq₂N, hf₂, hDq₂⟩ :=
      hq_info q₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hN_eq : N = q₁ * q₂ := by
      have h := (Nat.prod_factorization_pow_eq_self hN0).symm
      rwa [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hne, hf₁, hf₂,
        pow_one, pow_one] at h
    have : Fact q₁.Prime := ⟨hq₁⟩; have : Fact q₂.Prime := ⟨hq₂⟩
    have : NeZero q₁ := ⟨hq₁.ne_zero⟩; have : NeZero q₂ := ⟨hq₂.ne_zero⟩
    have hmul : jacobiSym D N = jacobiSym D q₁ * jacobiSym D q₂ := by
      rw [hN_eq, jacobiSym.mul_right]
    rcases jacobi_pm_one hDq₁ with hj1 | hjm1 <;> rcases jacobi_pm_one hDq₂ with h21 | h2m1
    · rw [hjac, hj1, h21] at hmul; omega
    · rw [hN_eq]; exact sqf_card_le_semiprime hq₁ hq₂ hne (hodd.of_dvd_nat hq₁N)
        (hodd.of_dvd_nat hq₂N) hj1 h2m1
    · rw [hN_eq.trans (mul_comm q₁ q₂)]
      exact sqf_card_le_semiprime hq₂ hq₁ hne.symm (hodd.of_dvd_nat hq₂N)
        (hodd.of_dvd_nat hq₁N) h21 hjm1
    · rw [hjac, hjm1, h2m1] at hmul; omega

/-- **Wieferich square-factor constraint**: if `N` satisfies
`Nat.IsStrongProbablePrime N 2` and `p ^ 2 ∣ N`, then `(2 : ZMod (p ^ 2)) ^ (p - 1) = 1`. -/
theorem isStrongBailliePSWPseudoprime_wieferich_of_sq_dvd {N p : ℕ}
    (hspp : Nat.IsStrongProbablePrime N 2) (hp : p.Prime) (hp2N : p ^ 2 ∣ N) :
    (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  have h1N : 1 < N := hspp.one_lt; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hpow := congrArg (ZMod.castHom hp2N (ZMod (p ^ 2))) hspp.zmod_pow_sub_one_eq_one
  simp only [map_pow, map_one] at hpow
  let u : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 (hspp.coprime.coprime_dvd_right hp2N)
  have hu_pow : u ^ (N - 1) = 1 := Units.ext (by
    change (2 : ZMod (p ^ 2)) ^ (N - 1) = 1; simpa [map_ofNat] using hpow)
  have hu_card : u ^ (p * (p - 1)) = 1 := by
    have h := pow_card_eq_one' (x := u); rwa [card_zmod_pp hp (by decide), pow_one] at h
  have hcop : Nat.Coprime p (N - 1) := hp.coprime_iff_not_dvd.mpr fun hdiv ↦ by
    have h1 := Nat.dvd_sub (dvd_trans (dvd_pow_self p (by decide)) hp2N) hdiv
    rw [Nat.sub_sub_self h1N.le] at h1; exact hp.not_dvd_one h1
  have hord := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu_pow) (orderOf_dvd_of_pow_eq_one hu_card)
  rw [hcop.gcd_mul_left_cancel_right] at hord
  simpa [u] using congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp
    (dvd_trans hord (Nat.gcd_dvd_right _ _)))

/-- **Baillie–PSW and Strong-Lucas Structural Pseudoprime Bound** for composite `N` passing
both `Nat.IsStrongProbablePrime N 2` and `Nat.IsStrongLucasProbablePrime P Q N`. -/
theorem bailliePSW_strongLucas_pseudoprimeBound {N : ℕ} {P Q : ℤ} (hnp : ¬ N.Prime)
    (hspp : Nat.IsStrongProbablePrime N 2) (hslp : Nat.IsStrongLucasProbablePrime P Q N) :
    let D := P ^ 2 - 4 * Q
    1 < N ∧ Odd N ∧ jacobiSym D N = -1 ∧ ¬ IsSquare N ∧ Nat.Coprime N (2 * Q * D).natAbs ∧
      2 * Nat.card (strongLucasLiarSet N D) ≤ Nat.card (lucasNormOneSubgroup N D) ∧
      4 * Nat.card (strongQuadFrobeniusLiarSet N D) ≤ Nat.card (quadFrobeniusRing N D)ˣ ∧
      (∀ p : ℕ, p.Prime → p ^ 2 ∣ N → (2 : ZMod (p ^ 2)) ^ (p - 1) = 1) := by
  intro D; obtain ⟨hN, hodd, hjac, _⟩ := (Nat.isStrongLucasProbablePrime_def P Q N).mp hslp
  exact ⟨hN, hodd, hjac, not_sq_jacobi hjac,
    by simpa using Int.isCoprime_iff_nat_coprime.mp hslp.isCoprime_two_mul_Q_mul_disc,
    strongLucasLiarSet_card_le hN hodd hnp hjac,
      strongQuadFrobeniusLiarSet_card_le hN hodd hnp hjac,
    fun _ hp hp2 ↦ isStrongBailliePSWPseudoprime_wieferich_of_sq_dvd hspp hp hp2⟩

/-- **Sharpness witness at $N = 35, D = 2$**: `strongLucasLiarSet 35 2` has exact cardinality `18`
inside `lucasNormOneSubgroup 35 2` of cardinality `36`. -/
theorem strongLucasLiarSet_35_two_sharp :
    jacobiSym 2 35 = -1 ∧
      Nat.card (strongLucasLiarSet 35 2) = 18 ∧ Nat.card (lucasNormOneSubgroup 35 2) = 36 := by
  have hjac : jacobiSym 2 35 = -1 := by norm_num
  obtain ⟨_, _, hle_p, hcard_T, hcard_S⟩ :=
    strongLucasLiarSet_card_eq (N := 35) (by decide) ⟨17, rfl⟩ (D := 2) (by decide)
  have hfac2 {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) : n.factorization 2 = k := by
    rw [hn, Nat.factorization_mul (pow_ne_zero _ (by decide)) hm.pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
  have hs : (35 + 1 : ℕ).factorization 2 = 2 := hfac2 ⟨4, rfl⟩ rfl
  have hp5 : (5 : ℕ).Prime := (by decide); have hp7 : (7 : ℕ).Prime := (by decide)
  have hpf : (35 : ℕ).primeFactors = {5, 7} := by
    rw [show (35 : ℕ) = 5 * 7 by rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
      hp5.primeFactors, hp7.primeFactors]; rfl
  have hf57 : (35 : ℕ).factorization 5 = 1 ∧ (35 : ℕ).factorization 7 = 1 := by
    rw [show (35 : ℕ) = 5 * 7 by rfl, Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [hp5.factorization, hp7.factorization]
  have hT5 : Nat.card (L1 5 2) = 6 := by
    have : Fact (Nat.Prime 5) := ⟨hp5⟩
    exact (lucasNormOneSubgroup_prime_struct hp5 (by decide) (by decide)).2.2.2
      ((ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := 2) (p := 5)).mp (by norm_num))
  have hT7 : Nat.card (L1 7 2) = 6 :=
    (lucasNormOneSubgroup_prime_struct hp7 (by decide) (by decide)).2.2.1 ⟨3, by decide⟩
  have hcalc (p : (35 : ℕ).primeFactors) (hp : p.1 = 5 ∨ p.1 = 7) :
      twoExp (torusPP 35 2 p) = 1 ∧ Nat.card (oddSub (torusPP 35 2 p)) = 3 ∧
        Nat.card { u : oddSub (torusPP 35 2 p) // u ^ 9 = 1 } = 3 := by
    have : NeZero (p.1 ^ (35 : ℕ).factorization p.1) :=
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    have hfin : Finite (torusPP 35 2 p) := inferInstance
    have hTp6 : Nat.card (torusPP 35 2 p) = 6 := by
      rcases hp with h | h
      · change Nat.card (L1 (p.1 ^ (35 : ℕ).factorization p.1) 2) = 6
        rw [h, hf57.1, pow_one, hT5]
      · change Nat.card (L1 (p.1 ^ (35 : ℕ).factorization p.1) 2) = 6
        rw [h, hf57.2, pow_one, hT7]
    have hsp : twoExp (torusPP 35 2 p) = 1 := hfac2 ⟨1, rfl⟩ (hTp6.trans rfl)
    have hodd3 : Nat.card (oddSub (torusPP 35 2 p)) = 3 := by
      have h := (@commGroup_equiv_odd_prod_two (torusPP 35 2 p) _ hfin).2.2.2.1
      rw [show (Nat.card (torusPP 35 2 p)).factorization 2 = 1 from hsp, hTp6] at h
      revert h; norm_num
    have hu9 : ∀ u : oddSub (torusPP 35 2 p), u ^ 9 = 1 := fun u ↦ by
      have : Finite (oddSub (torusPP 35 2 p)) := @Subtype.finite _ hfin _
      have h3 : u ^ 3 = 1 := by rw [← hodd3]; exact pow_card_eq_one' (x := u)
      rw [show (9 : ℕ) = 3 * 3 from rfl, pow_mul, h3, one_pow]
    exact ⟨hsp, hodd3, by rw [Nat.card_congr (Equiv.subtypeUnivEquiv hu9), hodd3]⟩
  have h5m : 5 ∈ (35 : ℕ).primeFactors := hpf ▸ Finset.mem_insert_self 5 {7}
  have h7m : 7 ∈ (35 : ℕ).primeFactors :=
    hpf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 7)
  have h57 (p : (35 : ℕ).primeFactors) : p.1 = 5 ∨ p.1 = 7 := by
    simpa using (hpf ▸ p.2 : p.1 ∈ ({5, 7} : Finset ℕ))
  let e35 : (35 : ℕ).primeFactors ≃ Bool :=
    ⟨fun p ↦ decide (p.1 = 5), fun b ↦ bif b then ⟨5, h5m⟩ else ⟨7, h7m⟩,
      fun p ↦ Subtype.ext (by rcases h57 p with h | h <;> simp [h]), by rintro (_ | _) <;> rfl⟩
  have hprod (f : (35 : ℕ).primeFactors → ℕ) : ∏ p, f p = f ⟨5, h5m⟩ * f ⟨7, h7m⟩ := by
    rw [Fintype.prod_equiv e35 f (fun b ↦ f (e35.symm b)) fun _ ↦ by simp, Fintype.prod_bool]; rfl
  have hc5 := hcalc ⟨5, h5m⟩ (Or.inl rfl); have hc7 := hcalc ⟨7, h7m⟩ (Or.inr rfl)
  have hs'_eq : sInf (insert ((35 + 1 : ℕ).factorization 2)
      (Set.range fun p : (35 : ℕ).primeFactors ↦ twoExp (torusPP 35 2 p))) = 1 :=
    le_antisymm (hc5.1 ▸ hle_p ⟨5, h5m⟩) (le_csInf (Set.insert_nonempty _ _) fun x hx ↦ by
      rcases hx with rfl | ⟨p, rfl⟩
      · rw [hs]; decide
      · dsimp only; rw [(hcalc p (h57 p)).1])
  rw [hprod _, hprod _, hc5.2.1, hc7.2.1, hc5.1, hc7.1] at hcard_T
  have htor9 : ∏ p : (35 : ℕ).primeFactors,
      Nat.card { u : oddSub (torusPP 35 2 p) // u ^ ordCompl[2] (35 + 1) = 1 } = 9 := by
    rw [show ordCompl[2] (35 + 1) = 9 by rw [hs]; norm_num, hprod _, hc5.2.2, hc7.2.2]
  rw [htor9, hs'_eq, hpf, Finset.card_pair (by decide), Finset.sum_range_one] at hcard_S
  exact ⟨hjac, by rw [hcard_S]; norm_num, hcard_T⟩

/-- **Strong Lucas pseudoprime witness at $N = 5459 = 53 \cdot 103$** for `(1, 2)` (`D = -7`). -/
private theorem strongLucasPseudoprime_5459_witness :
    Nat.IsStrongLucasPseudoprime 1 2 5459 ∧ jacobiSym (1 ^ 2 - 4 * 2) 5459 = -1 ∧
      2 * Nat.card (strongLucasLiarSet 5459 (1 ^ 2 - 4 * 2)) ≤
        Nat.card (lucasNormOneSubgroup 5459 (1 ^ 2 - 4 * 2)) ∧
      4 * Nat.card (strongQuadFrobeniusLiarSet 5459 (1 ^ 2 - 4 * 2)) ≤
        Nat.card (quadFrobeniusRing 5459 (1 ^ 2 - 4 * 2))ˣ := by
  have hps := Nat.isStrongLucasPseudoprime_5459.1
  obtain ⟨hnp, hslp⟩ := (Nat.isStrongLucasPseudoprime_def 1 2 5459).mp hps
  obtain ⟨hN, hodd, hjac, _⟩ := (Nat.isStrongLucasProbablePrime_def 1 2 5459).mp hslp
  exact ⟨hps, hjac, strongLucasLiarSet_card_le hN hodd hnp hjac,
    strongQuadFrobeniusLiarSet_card_le hN hodd hnp hjac⟩


end StrongLucasAndQFTBounds

end PaperLib.NumberTheory.Pseudoprime
