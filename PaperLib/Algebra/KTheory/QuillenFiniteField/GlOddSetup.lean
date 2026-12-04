/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlBlockWreath
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomSolomon
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTorus
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlExtField
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlMonomialLift
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlSylowWreath
public import PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTransfer

/-!
# Odd-Prime Sylow Detection, Weyl Invariance, and Brauer-Lift Chern Classes for `GL_N(𝔽_q)`

For every finite field `F` of cardinality `q`, every odd prime `ℓ ∤ q` with Adams multiplicative
order `r = adamsMulOrder q ℓ hndvd`, and every rank `N : ℕ` (`m = N / r`), this module constructs:

1. **Sylow `ℓ`-Subgroup and Torus Detection**:
   - `oddSylowEmb`: injective embedding of `SylowBlockWreath (CyclicGrp (ℓ^a)) ℓ m` into `GL_N(F)`
     with index coprime to `ℓ` (`oddSylow_coprime_index`).
   - `oddTorusHom` & `oddTorus_detection`: injectivity of restriction
     `H^*(GL_N(F); ZMod ℓ) → H^*(T_m; ZMod ℓ)` for ALL ranks `N` (including `N ≥ ℓ`).
2. **Weyl Group Invariance**:
   - `mem_weylInvariantSubalg_res_oddTorus`: the restriction of every class in
     `H^*(GL_N(F); ZMod ℓ)` to `T_m` is invariant under the symmetric group `S_m` and the
     Frobenius scaling group `(C_r)^m`, hence lies in `Set.range (weylHom (ZMod ℓ) m r)`.
3. **Monomial Brauer-Lift Chern Classes**:
   - `oddRawC N d` via `GlMonomialLift.monomialLiftMatHom` + `GlBrauerTrace.glChernClass`,
     vanishing whenever `¬ r ∣ d` (`oddRawC_eq_zero_of_not_dvd`).
   - Normalized polynomial generators `oddCGen N j ∈ H^{2r(j+1)}(GL_N(F); ZMod ℓ)` whose
     restrictions to `T_m` equal `weylHom (ZMod ℓ) m r (PolyExtAlg.xGen j)` on the nose.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–5.
-/

public noncomputable section

open Matrix
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Odd-Prime Torus, Sylow Wreath Embedding, and All-Rank Detection -/

section OddSylowDetection

variable (F : Type) [Field F] [Fintype F]
variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

private lemma cyclicGrp_eq_gen_pow {n : ℕ} [NeZero n] (x : CyclicGrp n) :
    x = cyclicGrpGen n ^ (Multiplicative.toAdd x).val := by
  apply Multiplicative.toAdd.injective
  simp [toAdd_pow, nsmul_eq_mul]

/-- Exact `ℓ`-adic valuation `a = v_ℓ(q^r - 1) ≥ 1` for `r = adamsMulOrder q ℓ hndvd`. -/
def oddSylowExp (hndvd : ¬ ℓ ∣ Fintype.card F) : ℕ :=
  multiplicity ℓ
    (Fintype.card F ^ LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd - 1)

omit [Field F] in
theorem oddSylowExp_eq (hndvd : ¬ ℓ ∣ Fintype.card F) :
    oddSylowExp F ℓ hndvd =
      multiplicity ℓ
        (Fintype.card F ^ LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd - 1) := by
  rfl

/-- Order `n = ℓ ^ a` of the cyclic `ℓ`-Sylow subgroup of `(𝔽_{q^r})ˣ`. -/
def oddTorusOrder (hndvd : ¬ ℓ ∣ Fintype.card F) : ℕ :=
  ℓ ^ oddSylowExp F ℓ hndvd

omit [Field F] in
theorem oddTorusOrder_eq (hndvd : ¬ ℓ ∣ Fintype.card F) :
    oddTorusOrder F ℓ hndvd = ℓ ^ oddSylowExp F ℓ hndvd := by rfl

omit [Field F] in
theorem oddTorusOrder_dvd_pow_sub_one (hndvd : ¬ ℓ ∣ Fintype.card F) :
    oddTorusOrder F ℓ hndvd ∣
      Fintype.card F ^ LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd - 1 :=
  pow_multiplicity_dvd _ _

theorem one_le_oddSylowExp (hndvd : ¬ ℓ ∣ Fintype.card F) :
    1 ≤ oddSylowExp F ℓ hndvd := by
  let q := Fintype.card F
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  have hqr_ne : q ^ r - 1 ≠ 0 := by
    have : 2 ≤ q ^ r := le_trans hq (Nat.le_self_pow (by omega) q)
    omega
  have hdvd : ℓ ∣ q ^ r - 1 := by
    have hnat : AdamsOrder.adamsOrder q r = q ^ r - 1 := by
      have := (AdamsOrder.one_le_adamsOrder hq hr).2.2; omega
    have hz := (LangFrobeniusCohomology.adamsOrder_zmod_eq_zero_iff hq hr hndvd).mpr (dvd_refl r)
    rw [hnat] at hz
    exact (ZMod.natCast_eq_zero_iff _ ℓ).mp hz
  exact one_le_multiplicity_of_dvd hqr_ne hdvd

instance instNeZeroOddTorusOrder (hndvd : ¬ ℓ ∣ Fintype.card F) :
    NeZero (oddTorusOrder F ℓ hndvd) :=
  ⟨pow_ne_zero _ hℓ.out.ne_zero⟩

theorem prime_dvd_oddTorusOrder (hndvd : ¬ ℓ ∣ Fintype.card F) :
    ℓ ∣ oddTorusOrder F ℓ hndvd :=
  dvd_pow_self ℓ (by have := one_le_oddSylowExp F ℓ hndvd; omega)

/-- Generator of the cyclic `ℓ`-Sylow subgroup of `(𝔽_{q^r})ˣ`, of exact order `ℓ^a`. -/
def oddPrimUnit (hndvd : ¬ ℓ ∣ Fintype.card F) :
    (FiniteExtField F (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd))ˣ :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  (extPrimElem F r hr) ^ ((Fintype.card F ^ r - 1) / oddTorusOrder F ℓ hndvd)

theorem orderOf_oddPrimUnit (hndvd : ¬ ℓ ∣ Fintype.card F) :
    orderOf (oddPrimUnit F ℓ hndvd) = oddTorusOrder F ℓ hndvd := by
  let q := Fintype.card F
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  let n := oddTorusOrder F ℓ hndvd
  let _ : Fintype (FiniteExtField F r) := fintypeFiniteExtField F r hr
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hdvd : n ∣ q ^ r - 1 := oddTorusOrder_dvd_pow_sub_one F ℓ hndvd
  have _hn_pos : 0 < n := NeZero.pos n
  have hqr_pos : 0 < q ^ r - 1 := by
    have : 2 ≤ q ^ r := le_trans hq (Nat.le_self_pow (by omega) q)
    omega
  have hqdiv_dvd : (q ^ r - 1) / n ∣ q ^ r - 1 := Nat.div_dvd_of_dvd hdvd
  unfold oddPrimUnit
  rw [orderOf_pow, orderOf_extPrimElem F r hr, Nat.gcd_eq_right hqdiv_dvd]
  exact Nat.div_div_self hdvd hqr_pos.ne'

/-- Injective homomorphism `CyclicGrp (ℓ^a) →* (FiniteExtField F r)ˣ` sending the generator to
`oddPrimUnit`. -/
def oddCyclicHom (hndvd : ¬ ℓ ∣ Fintype.card F) :
    CyclicGrp (oddTorusOrder F ℓ hndvd) →*
      (FiniteExtField F (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd))ˣ where
  toFun x := oddPrimUnit F ℓ hndvd ^ (ZMod.val (Multiplicative.toAdd x))
  map_one' := by simp [toAdd_one]
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add]
    have hmod : oddPrimUnit F ℓ hndvd ^
          (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) %
            oddTorusOrder F ℓ hndvd) =
        oddPrimUnit F ℓ hndvd ^ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) := by
      conv_rhs =>
        rw [← pow_mod_orderOf (oddPrimUnit F ℓ hndvd), orderOf_oddPrimUnit F ℓ hndvd]
    rw [hmod, pow_add]

theorem oddCyclicHom_apply (hndvd : ¬ ℓ ∣ Fintype.card F)
    (x : CyclicGrp (oddTorusOrder F ℓ hndvd)) :
    oddCyclicHom F ℓ hndvd x = oddPrimUnit F ℓ hndvd ^ (ZMod.val (Multiplicative.toAdd x)) := by rfl

theorem oddCyclicHom_gen (hndvd : ¬ ℓ ∣ Fintype.card F) :
    oddCyclicHom F ℓ hndvd (cyclicGrpGen (oddTorusOrder F ℓ hndvd)) = oddPrimUnit F ℓ hndvd := by
  change oddPrimUnit F ℓ hndvd ^ ZMod.val (1 : ZMod (oddTorusOrder F ℓ hndvd)) = _
  have hgt : 1 < oddTorusOrder F ℓ hndvd := by
    have ha := one_le_oddSylowExp F ℓ hndvd
    have h2 : 2 ≤ ℓ := hℓ.out.two_le
    calc 1 < ℓ := by omega
      _ ≤ ℓ ^ oddSylowExp F ℓ hndvd := Nat.le_self_pow (by omega) ℓ
  have : Fact (1 < oddTorusOrder F ℓ hndvd) := ⟨hgt⟩
  rw [ZMod.val_one, pow_one]

theorem oddCyclicHom_injective (hndvd : ¬ ℓ ∣ Fintype.card F) :
    Function.Injective (oddCyclicHom F ℓ hndvd) := fun x y hxy ↦ by
  apply Multiplicative.toAdd.injective
  have hx := ZMod.val_lt (Multiplicative.toAdd x)
  have hy := ZMod.val_lt (Multiplicative.toAdd y)
  have hmod : ZMod.val (Multiplicative.toAdd x) % orderOf (oddPrimUnit F ℓ hndvd) =
      ZMod.val (Multiplicative.toAdd y) % orderOf (oddPrimUnit F ℓ hndvd) :=
    pow_eq_pow_iff_modEq.mp hxy
  rw [orderOf_oddPrimUnit F ℓ hndvd, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
  exact ZMod.val_injective (oddTorusOrder F ℓ hndvd) hmod

/-- Primitive `ℓ`-th root of unity `ζ = oddPrimUnit ^ (ℓ^(a-1))` in `(FiniteExtField F r)ˣ`. -/
def oddZeta (hndvd : ¬ ℓ ∣ Fintype.card F) :
    (FiniteExtField F (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd))ˣ :=
  oddPrimUnit F ℓ hndvd ^ (ℓ ^ (oddSylowExp F ℓ hndvd - 1))

theorem orderOf_oddZeta (hndvd : ¬ ℓ ∣ Fintype.card F) :
    orderOf (oddZeta F ℓ hndvd) = ℓ := by
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  let _ : Fintype (FiniteExtField F r) := fintypeFiniteExtField F r hr
  have ha := one_le_oddSylowExp F ℓ hndvd
  have hmul : ℓ ^ (oddSylowExp F ℓ hndvd - 1) * ℓ = oddTorusOrder F ℓ hndvd := by
    unfold oddTorusOrder
    rw [← pow_succ, Nat.sub_add_cancel ha]
  unfold oddZeta
  rw [orderOf_pow, orderOf_oddPrimUnit F ℓ hndvd,
    Nat.gcd_eq_right ⟨ℓ, hmul.symm⟩, ← hmul,
    Nat.mul_div_cancel_left ℓ (Nat.pow_pos hℓ.out.pos)]

theorem oddZeta_pow (hndvd : ¬ ℓ ∣ Fintype.card F) :
    oddZeta F ℓ hndvd ^ ℓ = 1 := by
  have h := pow_orderOf_eq_one (oddZeta F ℓ hndvd)
  rwa [orderOf_oddZeta F ℓ hndvd] at h

/-- Inclusion `CyclicGrp ℓ →* CyclicGrp (ℓ^a)` sending the generator to `g^(ℓ^(a-1))`. -/
def oddZetaIncl (hndvd : ¬ ℓ ∣ Fintype.card F) :
    CyclicGrp ℓ →* CyclicGrp (oddTorusOrder F ℓ hndvd) :=
  cyclicPowerHom ℓ (oddTorusOrder F ℓ hndvd) (ℓ ^ (oddSylowExp F ℓ hndvd - 1)) ⟨1, by
    have ha := one_le_oddSylowExp F ℓ hndvd
    unfold oddTorusOrder
    rw [mul_one, ← pow_succ, Nat.sub_add_cancel ha]⟩

theorem oddZetaIncl_gen (hndvd : ¬ ℓ ∣ Fintype.card F) :
    oddZetaIncl F ℓ hndvd (cyclicGrpGen ℓ) =
      (cyclicGrpGen (oddTorusOrder F ℓ hndvd)) ^ (ℓ ^ (oddSylowExp F ℓ hndvd - 1)) :=
  cyclicPowerHom_gen _ _ _ _

theorem oddCyclicHom_oddZetaIncl (hndvd : ¬ ℓ ∣ Fintype.card F) (c : CyclicGrp ℓ) :
    oddCyclicHom F ℓ hndvd (oddZetaIncl F ℓ hndvd c) =
      oddZeta F ℓ hndvd ^ (Multiplicative.toAdd c).val := by
  conv_lhs => rw [cyclicGrp_eq_gen_pow c, map_pow, oddZetaIncl, cyclicPowerHom_gen,
    map_pow, map_pow, oddCyclicHom_gen]
  rfl

/-- Diagonal `1 × 1` matrix representation of `CyclicGrp (ℓ^a)` over `FiniteExtField F r`. -/
def oddMatOne (hndvd : ¬ ℓ ∣ Fintype.card F) :
    CyclicGrp (oddTorusOrder F ℓ hndvd) →*
      Matrix.GeneralLinearGroup (Fin 1)
        (FiniteExtField F (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) where
  toFun x :=
    { val := Matrix.diagonal (fun _ : Fin 1 ↦ (oddCyclicHom F ℓ hndvd x : _))
      inv := Matrix.diagonal (fun _ : Fin 1 ↦ (((oddCyclicHom F ℓ hndvd x)⁻¹ : _ˣ) : _))
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal, Matrix.one_apply]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal, Matrix.one_apply] }
  map_one' := by apply Units.ext; ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  map_mul' x y := by
    apply Units.ext
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal]

theorem oddMatOne_injective (hndvd : ¬ ℓ ∣ Fintype.card F) :
    Function.Injective (oddMatOne F ℓ hndvd) := fun x y hxy ↦
  oddCyclicHom_injective F ℓ hndvd <| Units.ext <| by
    have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 1) _ ↦ M.1 0 0) hxy
    simpa [oddMatOne] using h00

/-- Diagonal `m × m` matrix `diag(u_0, …, u_{m-1})` in `GL_m(K)` for any `u : Fin m → Kˣ`. -/
def glDiagUnits {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → Rˣ) :
    Matrix.GeneralLinearGroup (Fin m) R where
  val := Matrix.diagonal (fun i ↦ (u i : R))
  inv := Matrix.diagonal (fun i ↦ (((u i)⁻¹ : Rˣ) : R))
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal, Matrix.one_apply]

@[simp]
theorem glDiagUnits_val {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → Rˣ) :
    (glDiagUnits u).1 = Matrix.diagonal (fun i ↦ (u i : R)) := by rfl

/-- Sylow `ℓ`-subgroup embedding `SylowBlockWreath (CyclicGrp (ℓ^a)) ℓ (N/r) →* GL (Fin N) F`. -/
def oddSylowEmb (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    SylowBlockWreath (CyclicGrp (oddTorusOrder F ℓ hndvd)) ℓ
        (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd) →*
      Matrix.GeneralLinearGroup (Fin N) F :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  let m := N / r
  let emb : Matrix.GeneralLinearGroup (Fin (m * 1)) (FiniteExtField F r) →*
      Matrix.GeneralLinearGroup (Fin N) F :=
    (glExtToGlF F r hr m N (Nat.div_mul_le_self N r)).comp
      (glCongr (finCongr (mul_one m))).toMonoidHom
  emb.comp (sylowBlockWreathMatHom ℓ m 1 (oddMatOne F ℓ hndvd))

theorem oddSylowEmb_injective (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    Function.Injective (oddSylowEmb F ℓ hndvd N) := by
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  exact (glExtToGlF_injective F r hr (N / r) N (Nat.div_mul_le_self N r)).comp
    ((glCongr (finCongr (mul_one (N / r)))).injective.comp
      (sylowBlockWreathMatHom_injective ℓ (N / r) 1 Nat.zero_lt_one
        (oddMatOne_injective F ℓ hndvd)))

/-- The Sylow `ℓ`-subgroup `P = oddSylowEmb.range ≤ GL (Fin N) F`. -/
def oddSylowSubgroup (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin N) F) :=
  (oddSylowEmb F ℓ hndvd N).range

theorem oddSylowSubgroup_card (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    Nat.card (oddSylowSubgroup F ℓ hndvd N) =
      ℓ ^ ((N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd) *
        oddSylowExp F ℓ hndvd +
        multiplicity ℓ
          (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd).factorial) := by
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let m := N / r
  have heq : Nat.card (oddSylowSubgroup F ℓ hndvd N) =
      Nat.card (SylowBlockWreath (CyclicGrp (oddTorusOrder F ℓ hndvd)) ℓ m) :=
    Nat.card_congr (Equiv.ofBijective (oddSylowEmb F ℓ hndvd N).rangeRestrict
      ⟨fun a b h ↦ oddSylowEmb_injective F ℓ hndvd N (congrArg Subtype.val h),
        (oddSylowEmb F ℓ hndvd N).rangeRestrict_surjective⟩).symm
  rw [heq, card_sylowBlockWreath]
  have hcyc : Nat.card (CyclicGrp (oddTorusOrder F ℓ hndvd)) = oddTorusOrder F ℓ hndvd := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hcyc, oddTorusOrder, ← pow_mul, mul_comm (oddSylowExp F ℓ hndvd) m, ← pow_add]

theorem oddSylow_coprime_index (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    Nat.Coprime (oddSylowSubgroup F ℓ hndvd N).index ℓ := by
  refine coprime_index_of_card_eq_prime_pow_padicValNat ℓ (oddSylowSubgroup F ℓ hndvd N) ?_
  rw [oddSylowSubgroup_card, padicValNat_card_GL_odd F N ℓ hodd hndvd]
  rfl

/-- Maximal `ℓ`-torus embedding `T_m = CyclicTorus (ℓ^a) (N/r) →* GL (Fin N) F`. -/
def oddTorusHom (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    CyclicTorus (oddTorusOrder F ℓ hndvd)
        (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd) →*
      Matrix.GeneralLinearGroup (Fin N) F :=
  (oddSylowEmb F ℓ hndvd N).comp
    (sylowBlockWreathBaseIncl (CyclicGrp (oddTorusOrder F ℓ hndvd)) ℓ
      (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd))

theorem oddTorusHom_eq_glExtToGlF (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (t : CyclicTorus (oddTorusOrder F ℓ hndvd)
      (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    let hr := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
    oddTorusHom F ℓ hndvd N t =
      glExtToGlF F r hr (N / r) N (Nat.div_mul_le_self N r)
        (glDiagUnits fun i ↦ oddCyclicHom F ℓ hndvd (t i)) := by
  intro r hr
  dsimp only [oddTorusHom, oddSylowEmb]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← MonoidHom.comp_apply
    (sylowBlockWreathMatHom ℓ (N / r) 1 (oddMatOne F ℓ hndvd)),
    sylowBlockWreathMatHom_comp_baseIncl]
  refine congrArg (glExtToGlF F r hr (N / r) N (Nat.div_mul_le_self N r)) ?_
  apply Units.ext; ext i j
  rw [MulEquiv.coe_toMonoidHom, glCongr_val_apply, blockDiagMatHom_val_apply]
  have hsym : ∀ k : Fin (N / r),
      finProdFinEquiv.symm ((finCongr (mul_one (N / r))).symm k) = (k, (0 : Fin 1)) := fun k ↦ by
    apply finProdFinEquiv.injective
    rw [finProdFinEquiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [hsym i, hsym j]
  by_cases hij : i = j
  · subst hij; simp [oddMatOne, glDiagUnits]
  · simp [hij, glDiagUnits]

/-- **All-Rank Odd-Prime Torus Detection Theorem**: for every finite field `F`, odd prime `ℓ ∤ q`,
and EVERY rank `N : ℕ` (including `N ≥ ℓ`), restriction from `GL (Fin N) F` to the maximal
`ℓ`-torus `T_{N/r}` is injective on `CohomologyRing (ZMod ℓ)`. -/
theorem oddTorus_detection (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    Function.Injective
      (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd N)) := by
  let q := Fintype.card F
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  let m := N / r
  let n := oddTorusOrder F ℓ hndvd
  let K := FiniteExtField F r
  have hℓF : (ℓ : F) ≠ 0 := by
    intro h0
    have hdvd_char : ringChar F ∣ ℓ := (CharP.cast_eq_zero_iff F (ringChar F) ℓ).mp h0
    have hprime_char : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have hchar_eq : ringChar F = ℓ := (hℓ.out.eq_one_or_self_of_dvd _ hdvd_char).resolve_left
      hprime_char.ne_one
    have hchar_dvd_q : ringChar F ∣ Fintype.card F := by
      rcases FiniteField.card F (ringChar F) with ⟨k, hk⟩
      rw [hk.2]; exact dvd_pow_self _ k.ne_zero
    exact hndvd (hchar_eq ▸ hchar_dvd_q)
  have hℓK : (ℓ : K) ≠ 0 := fun h0 ↦ hℓF ((algebraMap F K).injective (by simpa using h0))
  have hℓ_unit : IsUnit (ℓ : K) := isUnit_iff_ne_zero.mpr hℓK
  have hsum : ∀ c : ZMod ℓ, c ≠ 0 →
      ∑ b : ZMod ℓ, (oddZeta F ℓ hndvd : K) ^ (c.val * b.val) = 0 := by
    intro c hc
    have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h0 ↦ hc (by
      rw [← ZMod.natCast_zmod_val c, h0, Nat.cast_zero])
    have hc_lt : c.val < ℓ := ZMod.val_lt c
    have hw_ne : (oddZeta F ℓ hndvd : K) ^ c.val ≠ 1 := fun h1 ↦ by
      have hu : oddZeta F ℓ hndvd ^ c.val = 1 := Units.ext (by simpa using h1)
      have hdvd := orderOf_dvd_of_pow_eq_one hu
      rw [orderOf_oddZeta F ℓ hndvd] at hdvd
      have hle := Nat.le_of_dvd hc_pos hdvd
      omega
    have hw_pow : ((oddZeta F ℓ hndvd : K) ^ c.val) ^ ℓ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      have h1 := congrArg Units.val (oddZeta_pow F ℓ hndvd)
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at h1
      rw [h1, one_pow]
    have hbij : ∑ b : ZMod ℓ, (oddZeta F ℓ hndvd : K) ^ (c.val * b.val) =
        ∑ k ∈ Finset.range ℓ, ((oddZeta F ℓ hndvd : K) ^ c.val) ^ k := by
      refine Finset.sum_bij (fun b _ ↦ b.val) (fun b _ ↦ Finset.mem_range.mpr (ZMod.val_lt b))
        (fun _ _ _ _ h ↦ ZMod.val_injective ℓ h)
        (fun k hk ↦ ⟨(k : ZMod ℓ), Finset.mem_univ _, by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]⟩)
        (fun b _ ↦ by rw [pow_mul])
    rw [hbij, geom_sum_eq hw_ne, hw_pow, sub_self, zero_div]
  intro y₁ y₂ hEq
  suffices h0 : ∀ y : groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F),
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd N) y = 0 → y = 0 by
    exact sub_eq_zero.mp (h0 (y₁ - y₂) (by rw [map_sub, hEq, sub_self]))
  intro y hy
  let emb : Matrix.GeneralLinearGroup (Fin (m * 1)) K →* Matrix.GeneralLinearGroup (Fin N) F :=
    (glExtToGlF F r hr m N (Nat.div_mul_le_self N r)).comp
      (glCongr (finCongr (mul_one m))).toMonoidHom
  have hBase : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      (prodCommHom (emb.comp (blockDiagMatHom m 1 (oddMatOne F ℓ hndvd)))
        (1 : PUnit →* Matrix.GeneralLinearGroup (Fin N) F) (fun _ _ ↦ by simp)) y = 0 := by
    have hfac : prodCommHom (emb.comp (blockDiagMatHom m 1 (oddMatOne F ℓ hndvd)))
        (1 : PUnit →* Matrix.GeneralLinearGroup (Fin N) F) (fun _ _ ↦ by simp) =
        (oddTorusHom F ℓ hndvd N).comp (MonoidHom.fst (CyclicTorus n m) PUnit) := by
      ext ⟨t, u⟩ : 1
      simp only [prodCommHom_apply, MonoidHom.comp_apply, MonoidHom.one_apply, mul_one,
        MonoidHom.coe_fst, oddTorusHom, oddSylowEmb, emb]
      rw [← MonoidHom.comp_apply (sylowBlockWreathMatHom ℓ m 1 (oddMatOne F ℓ hndvd)),
        sylowBlockWreathMatHom_comp_baseIncl]
    rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hy, map_zero]
  have hSylow := sylowBlockWreath_detection (R := K) (H₀ := CyclicGrp n) (E_rem := PUnit)
    ℓ m 1 (oddMatOne F ℓ hndvd) (oddZeta F ℓ hndvd) (oddZeta_pow F ℓ hndvd) hℓ_unit hsum
    (oddZetaIncl F ℓ hndvd) (fun c h ↦ mul_comm _ _)
    (fun c ↦ by
      ext i j; fin_cases i; fin_cases j
      simpa [oddMatOne, Matrix.diagonal] using
        congrArg Units.val (oddCyclicHom_oddZetaIncl F ℓ hndvd c))
    emb (1 : PUnit →* Matrix.GeneralLinearGroup (Fin N) F) (fun _ _ ↦ by simp) y hBase
  -- Pull back along `inl : SylowBlockWreath → SylowBlockWreath × PUnit`, then descend to `P`:
  have hEmb0 : groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddSylowEmb F ℓ hndvd N) y = 0 := by
    have hfac : oddSylowEmb F ℓ hndvd N =
        (prodCommHom (emb.comp (sylowBlockWreathMatHom ℓ m 1 (oddMatOne F ℓ hndvd)))
          (1 : PUnit →* Matrix.GeneralLinearGroup (Fin N) F)
          (fun _ _ ↦ by simp)).comp (MonoidHom.inl _ PUnit) := by
      ext w : 1
      simp only [MonoidHom.comp_apply, prodCommHom_apply,
        MonoidHom.one_apply, mul_one, oddSylowEmb, emb]
      rfl
    rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hSylow, map_zero]
  have hSub0 : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      (oddSylowSubgroup F ℓ hndvd N).subtype y = 0 := by
    let eP : SylowBlockWreath (CyclicGrp n) ℓ m ≃* oddSylowSubgroup F ℓ hndvd N :=
      MulEquiv.ofBijective (oddSylowEmb F ℓ hndvd N).rangeRestrict
        ⟨fun a b h ↦ oddSylowEmb_injective F ℓ hndvd N (congrArg Subtype.val h),
          (oddSylowEmb F ℓ hndvd N).rangeRestrict_surjective⟩
    have hfac : (oddSylowSubgroup F ℓ hndvd N).subtype =
        (oddSylowEmb F ℓ hndvd N).comp eP.symm.toMonoidHom := by
      ext x : 1
      have hx := eP.apply_symm_apply x
      exact (congrArg Subtype.val hx).symm
    rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hEmb0, map_zero]
  exact cohomologyRingMap_subtype_injective_of_coprime ℓ (oddSylowSubgroup F ℓ hndvd N)
    (oddSylow_coprime_index F ℓ hodd hndvd N) (by rw [hSub0, map_zero])

end OddSylowDetection

/-! ### 2. Weyl Group Invariance on `T_m` -/

section OddWeylInvariance

variable (F : Type) [Field F] [Fintype F]
variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- Unit `(q : ZMod ℓ)` of exact order `r = adamsMulOrder q ℓ hndvd`. -/
def oddQUnit (hndvd : ¬ ℓ ∣ Fintype.card F) : (ZMod ℓ)ˣ :=
  Units.mk0 (Fintype.card F : ZMod ℓ) fun h0 ↦
    hndvd ((ZMod.natCast_eq_zero_iff (Fintype.card F) ℓ).mp h0)

theorem orderOf_oddQUnit (hndvd : ¬ ℓ ∣ Fintype.card F) :
    orderOf (oddQUnit F ℓ hndvd) =
      LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd := by
  let q := Fintype.card F
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  have hiff : ∀ k : ℕ, 1 ≤ k → (oddQUnit F ℓ hndvd ^ k = 1 ↔ r ∣ k) := fun k hk ↦ by
    have hnat : AdamsOrder.adamsOrder q k + 1 = q ^ k :=
      (AdamsOrder.one_le_adamsOrder hq hk).2.2
    have hcast : ((AdamsOrder.adamsOrder q k : ℕ) : ZMod ℓ) =
        (oddQUnit F ℓ hndvd : ZMod ℓ) ^ k - 1 := by
      have hadd : ((AdamsOrder.adamsOrder q k : ℕ) : ZMod ℓ) + 1 =
          (oddQUnit F ℓ hndvd : ZMod ℓ) ^ k := by
        simpa [Nat.cast_add, Nat.cast_pow, oddQUnit] using congrArg (Nat.cast (R := ZMod ℓ)) hnat
      rw [← hadd, add_sub_cancel_right]
    rw [← LangFrobeniusCohomology.adamsOrder_zmod_eq_zero_iff hq hk hndvd, hcast, sub_eq_zero,
      ← Units.val_pow_eq_pow_val]
    exact Units.ext_iff
  exact Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((hiff r hr).mpr (dvd_refl r)))
    ((hiff (orderOf (oddQUnit F ℓ hndvd)) (orderOf_pos _)).mp (pow_orderOf_eq_one _))

/-- Permutation matrix `e_j ↦ e_{σ j}` in `GL_m(R)`. -/
def glPermMat {R : Type*} [CommRing R] {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Matrix.GeneralLinearGroup (Fin m) R where
  val := monomialMatrix σ (fun _ ↦ (1 : R))
  inv := monomialMatrix σ⁻¹ (fun _ ↦ (1 : R))
  val_inv := by
    rw [monomialMatrix_mul, mul_inv_cancel]
    ext i j; by_cases hij : i = j <;> simp [monomialMatrix_apply, Matrix.one_apply, hij]
  inv_val := by
    rw [monomialMatrix_mul, inv_mul_cancel]
    ext i j; by_cases hij : i = j <;> simp [monomialMatrix_apply, Matrix.one_apply, hij]

@[simp]
theorem glPermMat_val {R : Type*} [CommRing R] {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (glPermMat (R := R) σ).1 = monomialMatrix σ (fun _ ↦ (1 : R)) := by rfl

theorem glPermMat_conj_glDiagUnits {R : Type*} [CommRing R] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (u : Fin m → Rˣ) :
    (glPermMat σ)⁻¹ * glDiagUnits u * glPermMat σ = glDiagUnits (fun i ↦ u (σ i)) := by
  apply Units.ext
  have hdiag : (glDiagUnits u).1 = monomialMatrix (1 : Equiv.Perm (Fin m)) (fun k ↦ (u k : R)) := by
    ext i j; by_cases hij : i = j <;> simp [glDiagUnits, Matrix.diagonal, monomialMatrix_apply, hij]
  rw [Units.val_mul, Units.val_mul, hdiag]
  change monomialMatrix σ⁻¹ (fun _ ↦ (1 : R)) *
      monomialMatrix (1 : Equiv.Perm (Fin m)) (fun k ↦ (u k : R)) *
      monomialMatrix σ (fun _ ↦ (1 : R)) =
    Matrix.diagonal (fun k ↦ (u (σ k) : R))
  rw [monomialMatrix_mul, monomialMatrix_mul, mul_one, inv_mul_cancel]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [monomialMatrix_apply, Matrix.diagonal]
  · simp [monomialMatrix_apply, Matrix.diagonal, hij]

/-- Block-diagonal Frobenius power matrix `diag(extFrobMat^(c 0), …, extFrobMat^(c (m-1)), I)` in
`GL (Fin N) F`. -/
def oddFrobBlockMat (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (c : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd) → ℕ) :
    Matrix.GeneralLinearGroup (Fin N) F :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  let m := N / r
  let e := extBlockSplitEquiv r m N (Nat.div_mul_le_self N r)
  let A : Matrix (Fin m × Fin r) (Fin m × Fin r) F :=
    Matrix.of fun p q ↦ if p.1 = q.1 then ((extFrobMat F r hr) ^ (c p.1)).1 p.2 q.2 else 0
  let B : Matrix (Fin m × Fin r) (Fin m × Fin r) F :=
    Matrix.of fun p q ↦ if p.1 = q.1 then (((extFrobMat F r hr) ^ (c p.1))⁻¹).1 p.2 q.2 else 0
  let I : Matrix (Fin (N - m * r)) (Fin (N - m * r)) F := 1
  { val := Matrix.reindex e e (Matrix.fromBlocks A 0 0 I)
    inv := Matrix.reindex e e (Matrix.fromBlocks B 0 0 I)
    val_inv := by
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ e.symm _,
        Matrix.fromBlocks_multiply]
      have h11 : A * B = 1 := by
        ext ⟨i₁, s₁⟩ ⟨i₂, s₂⟩
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i₁]
        · by_cases h12 : i₁ = i₂
          · subst h12
            have hinv : ((extFrobMat F r hr) ^ (c i₁)).1 *
                (((extFrobMat F r hr) ^ (c i₁))⁻¹).1 = 1 :=
              congrArg Units.val (mul_inv_cancel _)
            simpa [A, B, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply] using
              congrArg (fun M : Matrix (Fin r) (Fin r) F ↦ M s₁ s₂) hinv
          · simp only [A, B, Matrix.of_apply, h12, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq,
              false_and]
            exact Finset.sum_eq_zero fun _ _ ↦ by simp
        · intro k _ hki
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [A, Matrix.of_apply, Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h11, I, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
        Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    inv_val := by
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ e.symm _,
        Matrix.fromBlocks_multiply]
      have h11 : B * A = 1 := by
        ext ⟨i₁, s₁⟩ ⟨i₂, s₂⟩
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i₁]
        · by_cases h12 : i₁ = i₂
          · subst h12
            have hinv : (((extFrobMat F r hr) ^ (c i₁))⁻¹).1 *
                ((extFrobMat F r hr) ^ (c i₁)).1 = 1 :=
              congrArg Units.val (inv_mul_cancel _)
            simpa [A, B, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply] using
              congrArg (fun M : Matrix (Fin r) (Fin r) F ↦ M s₁ s₂) hinv
          · simp only [A, B, Matrix.of_apply, h12, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq,
              false_and]
            exact Finset.sum_eq_zero fun _ _ ↦ by simp
        · intro k _ hki
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [B, Matrix.of_apply, Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h11, I, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
        Matrix.fromBlocks_one, Matrix.submatrix_one_equiv] }

private lemma extFrobMat_pow_conj_extBlockHom (r : ℕ) (hr : 1 ≤ r) (u : (FiniteExtField F r)ˣ) :
    ∀ k : ℕ, (extFrobMat F r hr) ^ k * extBlockHom F r hr u * ((extFrobMat F r hr) ^ k)⁻¹ =
      extBlockHom F r hr (u ^ (Fintype.card F ^ k))
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', _root_.mul_inv_rev]
    calc extFrobMat F r hr * extFrobMat F r hr ^ k * extBlockHom F r hr u *
            ((extFrobMat F r hr ^ k)⁻¹ * (extFrobMat F r hr)⁻¹)
        = extFrobMat F r hr * (extFrobMat F r hr ^ k * extBlockHom F r hr u *
            (extFrobMat F r hr ^ k)⁻¹) * (extFrobMat F r hr)⁻¹ := by group
      _ = extFrobMat F r hr * extBlockHom F r hr (u ^ Fintype.card F ^ k) *
            (extFrobMat F r hr)⁻¹ := by rw [extFrobMat_pow_conj_extBlockHom r hr u k]
      _ = extBlockHom F r hr (u ^ Fintype.card F ^ (k + 1)) := by
            rw [extFrobMat_conj_extBlockHom F r hr, ← pow_mul, mul_comm (Fintype.card F ^ k),
              ← pow_succ']

theorem oddFrobBlockMat_conj_oddTorusHom (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (c : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd) → ℕ)
    (t : CyclicTorus (oddTorusOrder F ℓ hndvd)
      (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    oddTorusHom F ℓ hndvd N
        (cyclicTorusPowerHom (oddTorusOrder F ℓ hndvd) _ (fun i ↦ Fintype.card F ^ c i) t) =
      ((oddFrobBlockMat F ℓ hndvd N c)⁻¹)⁻¹ * oddTorusHom F ℓ hndvd N t *
        (oddFrobBlockMat F ℓ hndvd N c)⁻¹ := by
  let q := Fintype.card F
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  let m := N / r
  let e := extBlockSplitEquiv r m N (Nat.div_mul_le_self N r)
  rw [inv_inv, oddTorusHom_eq_glExtToGlF, oddTorusHom_eq_glExtToGlF]
  apply Units.ext
  have hreind : ∀ X Y : Matrix (Fin N) (Fin N) F,
      Matrix.reindex e.symm e.symm X = Matrix.reindex e.symm e.symm Y → X = Y := fun X Y h ↦ by
    ext i j
    have h1 := congrArg (fun M : Matrix _ _ F ↦ M (e.symm i) (e.symm j)) h
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using h1
  apply hreind
  have hreind_inv : ∀ M : Matrix ((Fin m × Fin r) ⊕ Fin (N - m * r))
        ((Fin m × Fin r) ⊕ Fin (N - m * r)) F,
      Matrix.reindex e.symm e.symm (Matrix.reindex e e M) = M := fun M ↦ by
    ext a b; simp [Matrix.reindex_apply]
  have hto_reind : ∀ u : Fin m → (FiniteExtField F r)ˣ,
      Matrix.reindex e.symm e.symm
        (glExtToGlF F r hr m N (Nat.div_mul_le_self N r) (glDiagUnits u)).1 =
      Matrix.fromBlocks
        (Matrix.of fun p q : Fin m × Fin r ↦
          if p.1 = q.1 then (extBlockHom F r hr (u p.1)).1 p.2 q.2 else 0)
        0 0 1 := fun u ↦ by
    rw [glExtToGlF_val, hreind_inv]
    congr 1; ext ⟨i₁, s₁⟩ ⟨i₂, s₂⟩
    by_cases h12 : i₁ = i₂
    · subst h12; simp [glDiagUnits, extBlockHom_val]
    · simp [glDiagUnits, h12]
  have hfrob_reind : Matrix.reindex e.symm e.symm (oddFrobBlockMat F ℓ hndvd N c).1 =
      Matrix.fromBlocks
        (Matrix.of fun p q : Fin m × Fin r ↦
          if p.1 = q.1 then ((extFrobMat F r hr) ^ (c p.1)).1 p.2 q.2 else 0)
        0 0 1 :=
    hreind_inv _
  have hfrob_inv_reind : Matrix.reindex e.symm e.symm (oddFrobBlockMat F ℓ hndvd N c)⁻¹.1 =
      Matrix.fromBlocks
        (Matrix.of fun p q : Fin m × Fin r ↦
          if p.1 = q.1 then (((extFrobMat F r hr) ^ (c p.1))⁻¹).1 p.2 q.2 else 0)
        0 0 1 :=
    hreind_inv _
  have hreind_mul : ∀ X Y : Matrix (Fin N) (Fin N) F,
      Matrix.reindex e.symm e.symm (X * Y) =
        Matrix.reindex e.symm e.symm X * Matrix.reindex e.symm e.symm Y := fun X Y ↦ by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      ← Matrix.submatrix_mul_equiv X Y e.symm.symm e.symm.symm e.symm.symm]
  rw [Units.val_mul, Units.val_mul, hreind_mul, hreind_mul,
    hto_reind, hto_reind, hfrob_reind, hfrob_inv_reind,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  congr 1
  ext ⟨i₁, s₁⟩ ⟨i₂, s₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
  rw [Finset.sum_eq_single i₁]
  · by_cases h12 : i₁ = i₂
    · subst h12
      simp only [↓reduceIte]
      have hmid : ∀ x : Fin r,
          (∑ k : Fin m, ∑ y : Fin r,
            (if i₁ = k then ((extFrobMat F r hr) ^ (c i₁)).1 s₁ y else 0) *
              if k = i₁ then (extBlockHom F r hr (oddCyclicHom F ℓ hndvd (t k))).1 y x else 0) =
          (((extFrobMat F r hr) ^ (c i₁)).1 *
            (extBlockHom F r hr (oddCyclicHom F ℓ hndvd (t i₁))).1) s₁ x := fun x ↦ by
        rw [Finset.sum_eq_single i₁]
        · simp [Matrix.mul_apply]
        · intro k _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hmid]
      have hconj := congrArg (fun M : Matrix.GeneralLinearGroup (Fin r) F ↦ M.1 s₁ s₂)
        (extFrobMat_pow_conj_extBlockHom F r hr (oddCyclicHom F ℓ hndvd (t i₁)) (c i₁))
      have hpow_cyc : oddCyclicHom F ℓ hndvd
          (cyclicTorusPowerHom (oddTorusOrder F ℓ hndvd) m (fun i ↦ q ^ c i) t i₁) =
          oddCyclicHom F ℓ hndvd (t i₁) ^ (q ^ c i₁) := by
        rw [cyclicTorusPowerHom_apply]
        conv_lhs => rw [cyclicGrp_eq_gen_pow (t i₁), map_pow, cyclicPowerHom_gen, map_pow,
          map_pow, oddCyclicHom_gen]
        conv_rhs => rw [cyclicGrp_eq_gen_pow (t i₁), map_pow, oddCyclicHom_gen]
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow_cyc, ← hconj]
      rfl
    · simp only [h12, ↓reduceIte]
      exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
  · intro k _ hk
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hzero : (∑ a : Fin m, ∑ y : Fin r,
        (if i₁ = a then ((extFrobMat F r hr) ^ (c i₁)).1 s₁ y else 0) *
          if a = k then (extBlockHom F r hr (oddCyclicHom F ℓ hndvd (t a))).1 y x else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hia : i₁ = a
      · subst hia; simp [Ne.symm hk]
      · simp [hia]
    rw [hzero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Odd-Prime Weyl Group Invariance Theorem**: for every `y ∈ H^*(GL_N(F); ZMod ℓ)`, its
restriction to the maximal `ℓ`-torus `T_m` lies in `weylInvariantSubalg (oddQUnit F ℓ hndvd)`. -/
theorem mem_weylInvariantSubalg_res_oddTorus (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F)
    (N : ℕ) (y : groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F)) :
    (torusCohomologyRingEquiv ℓ (oddTorusOrder F ℓ hndvd)
        (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)).symm
      (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd N) y) ∈
    weylInvariantSubalg (oddQUnit F ℓ hndvd) := by
  let q := Fintype.card F
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  let m := N / r
  let n := oddTorusOrder F ℓ hndvd
  let torE := torusCohomologyRingEquiv ℓ n m (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
  rw [mem_weylInvariantSubalg]
  refine ⟨?_, ?_⟩
  · rw [isPermInvariant_iff]
    intro σ
    apply torE.injective
    rw [torusCohomologyRingEquiv_permAct, torE.apply_symm_apply,
      ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
    have hconj : ∀ t : CyclicTorus n m,
        (oddTorusHom F ℓ hndvd N).comp (cyclicTorusPermHom n m σ) t =
          (glExtToGlF F r hr m N (Nat.div_mul_le_self N r) (glPermMat σ))⁻¹ *
            oddTorusHom F ℓ hndvd N t *
            glExtToGlF F r hr m N (Nat.div_mul_le_self N r) (glPermMat σ) := fun t ↦ by
      rw [MonoidHom.comp_apply, oddTorusHom_eq_glExtToGlF, oddTorusHom_eq_glExtToGlF,
        ← map_inv, ← map_mul, ← map_mul, glPermMat_conj_glDiagUnits]
      simp [cyclicTorusPermHom_apply]; rfl
    rw [cohomologyRingMap_eq_of_conj _ hconj]
  · intro c
    apply torE.injective
    have hcast_eq : (fun i : Fin m ↦ ((oddQUnit F ℓ hndvd : ZMod ℓ) ^ c i)) =
        fun i : Fin m ↦ ((q ^ c i : ℕ) : ZMod ℓ) := by
      funext i; simp [oddQUnit, q]
    rw [hcast_eq, torusCohomologyRingEquiv_scaleAct, torE.apply_symm_apply,
      ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
    rw [cohomologyRingMap_eq_of_conj (oddFrobBlockMat F ℓ hndvd N c)⁻¹
      (oddFrobBlockMat_conj_oddTorusHom F ℓ hndvd N c)]

end OddWeylInvariance

/-! ### 3. Monomial Brauer-Lift Chern Classes for `GL_N(𝔽_q)` -/

section OddBrauerChern

variable (F : Type) [Field F] [Fintype F]
variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

private lemma prime_cast_ne_zero_algClos (hndvd : ¬ ℓ ∣ Fintype.card F) :
    (ℓ : AlgebraicClosure F) ≠ 0 := by
  have hℓF : (ℓ : F) ≠ 0 := by
    intro h0
    have hdvd_char : ringChar F ∣ ℓ := (CharP.cast_eq_zero_iff F (ringChar F) ℓ).mp h0
    have hprime_char : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have hchar_eq : ringChar F = ℓ := (hℓ.out.eq_one_or_self_of_dvd _ hdvd_char).resolve_left
      hprime_char.ne_one
    have hchar_dvd_q : ringChar F ∣ Fintype.card F := by
      rcases FiniteField.card F (ringChar F) with ⟨k, hk⟩
      rw [hk.2]; exact dvd_pow_self _ k.ne_zero
    exact hndvd (hchar_eq ▸ hchar_dvd_q)
  intro h0
  exact hℓF ((algebraMap F (AlgebraicClosure F)).injective (by simpa using h0))

/-- Exponent `K_N = max a (m*a + v_ℓ(m!))` so `ℓ^a ∣ ℓ^{K_N}` and `|P_N| ∣ ℓ^{K_N}`. -/
def oddBrauerExp (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) : ℕ :=
  let m := N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  max (oddSylowExp F ℓ hndvd) (m * oddSylowExp F ℓ hndvd + multiplicity ℓ m.factorial)

/-- Chosen injective root-of-unity embedding `θ : μ_{ℓ^{K_N}}(F̄) →* ℂˣ` extending
`oddPrimUnit ↦ primitiveCyclicChar (ℓ^a) (cyclicGrpGen (ℓ^a))`. -/
def oddBrauerTheta (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    rootsOfUnitySubgroup (AlgebraicClosure F) (ℓ ^ oddBrauerExp F ℓ hndvd N) →* ℂˣ :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let γAlg : (AlgebraicClosure F)ˣ :=
    Units.map (FiniteExtSubfield F r).subtype.toMonoidHom (oddPrimUnit F ℓ hndvd)
  have hγ_ord : orderOf γAlg = ℓ ^ oddSylowExp F ℓ hndvd := by
    have hinj : Function.Injective (Units.map (FiniteExtSubfield F r).subtype.toMonoidHom) :=
      fun u v h ↦ Units.ext (Subtype.ext (congrArg Units.val h))
    exact (orderOf_injective _ hinj (oddPrimUnit F ℓ hndvd)).trans (orderOf_oddPrimUnit F ℓ hndvd)
  Classical.choose (exists_rootsOfUnity_embedding_extending (E := AlgebraicClosure F)
    ℓ (oddSylowExp F ℓ hndvd) (oddBrauerExp F ℓ hndvd N)
    (prime_cast_ne_zero_algClos F ℓ hndvd)
    (one_le_oddSylowExp F ℓ hndvd) (le_max_left _ _) γAlg hγ_ord)

theorem oddBrauerTheta_spec (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    let γAlg : (AlgebraicClosure F)ˣ :=
      Units.map (FiniteExtSubfield F r).subtype.toMonoidHom (oddPrimUnit F ℓ hndvd)
    have hγK : γAlg ∈ rootsOfUnitySubgroup (AlgebraicClosure F) (ℓ ^ oddBrauerExp F ℓ hndvd N) := by
      rw [mem_rootsOfUnitySubgroup]
      have hdvd : ℓ ^ oddSylowExp F ℓ hndvd ∣ ℓ ^ oddBrauerExp F ℓ hndvd N :=
        pow_dvd_pow ℓ (le_max_left _ _)
      rcases hdvd with ⟨c, hc⟩
      have hord : orderOf γAlg = ℓ ^ oddSylowExp F ℓ hndvd := by
        have hinj : Function.Injective (Units.map (FiniteExtSubfield F r).subtype.toMonoidHom) :=
          fun u v h ↦ Units.ext (Subtype.ext (congrArg Units.val h))
        exact (orderOf_injective _ hinj _).trans (orderOf_oddPrimUnit F ℓ hndvd)
      rw [hc, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
    Function.Injective (oddBrauerTheta F ℓ hndvd N) ∧
    oddBrauerTheta F ℓ hndvd N ⟨γAlg, hγK⟩ =
      primitiveCyclicChar (oddTorusOrder F ℓ hndvd) (cyclicGrpGen (oddTorusOrder F ℓ hndvd)) := by
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let γAlg : (AlgebraicClosure F)ˣ :=
    Units.map (FiniteExtSubfield F r).subtype.toMonoidHom (oddPrimUnit F ℓ hndvd)
  have hγ_ord : orderOf γAlg = ℓ ^ oddSylowExp F ℓ hndvd := by
    have hinj : Function.Injective (Units.map (FiniteExtSubfield F r).subtype.toMonoidHom) :=
      fun u v h ↦ Units.ext (Subtype.ext (congrArg Units.val h))
    exact (orderOf_injective _ hinj (oddPrimUnit F ℓ hndvd)).trans (orderOf_oddPrimUnit F ℓ hndvd)
  unfold oddBrauerTheta
  dsimp only [oddTorusOrder]
  exact Classical.choose_spec (exists_rootsOfUnity_embedding_extending (E := AlgebraicClosure F)
    ℓ (oddSylowExp F ℓ hndvd) (oddBrauerExp F ℓ hndvd N)
    (prime_cast_ne_zero_algClos F ℓ hndvd)
    (one_le_oddSylowExp F ℓ hndvd) (le_max_left _ _) γAlg hγ_ord)

theorem oddSylow_isMonomialIn (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (h : oddSylowSubgroup F ℓ hndvd N) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    let hr := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
    let S := glExtDiagMat F r hr (N / r) N (Nat.div_mul_le_self N r)
    IsMonomialIn (rootsOfUnitySubgroup (AlgebraicClosure F) (ℓ ^ oddBrauerExp F ℓ hndvd N))
      (S.1 * (h.1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1) := by
  intro r hr S
  let q := Fintype.card F
  let m := N / r
  let n := oddTorusOrder F ℓ hndvd
  let M := ℓ ^ oddBrauerExp F ℓ hndvd N
  have hnM : n ∣ M := pow_dvd_pow ℓ (le_max_left _ _)
  rcases h.2 with ⟨w, hw⟩
  let A : Matrix.GeneralLinearGroup (Fin m) (FiniteExtField F r) :=
    glCongr (finCongr (mul_one m))
      (sylowBlockWreathMatHom ℓ m 1 (oddMatOne F ℓ hndvd) w)
  have hA_eq : h.1 = glExtToGlF F r hr m N (Nat.div_mul_le_self N r) A := hw.symm
  have hA_mon : IsMonomialIn (rootsOfUnitySubgroup (FiniteExtField F r) n) A.1 := by
    have h1 : ∀ c : CyclicGrp n,
        IsMonomialIn (rootsOfUnitySubgroup (FiniteExtField F r) n) (oddMatOne F ℓ hndvd c).1 := by
      intro c
      refine ⟨1, fun _ ↦ ⟨oddCyclicHom F ℓ hndvd c, ?_⟩, ?_⟩
      · rw [mem_rootsOfUnitySubgroup, ← map_pow]
        have hcn : c ^ n = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rw [hcn, map_one]
      · ext i j; fin_cases i; fin_cases j; simp [oddMatOne, monomialMatrix_apply]
    have h2 := isMonomialIn_sylowBlockWreathMatHom ℓ m 1 (oddMatOne F ℓ hndvd) h1 w
    exact isMonomialIn_glCongr (finCongr (mul_one m)) h2
  rcases hA_mon with ⟨σ, u, hAu⟩
  dsimp only [S]
  rw [hA_eq, glExtDiagMat_conj_monomial F r hr m N (Nat.div_mul_le_self N r) A σ
    (fun j ↦ ((u j).1 : FiniteExtField F r)) hAu]
  let e := extBlockSplitEquiv r m N (Nat.div_mul_le_self N r)
  let wU : Fin N → rootsOfUnitySubgroup (AlgebraicClosure F) M := fun k ↦
    match e.symm k with
    | Sum.inl p =>
      let uA : (AlgebraicClosure F)ˣ :=
        Units.map (FiniteExtSubfield F r).subtype.toMonoidHom (u p.1).1
      ⟨uA ^ (q ^ p.2.val), by
        rw [mem_rootsOfUnitySubgroup, ← pow_mul, mul_comm (q ^ p.2.val) M, pow_mul]
        rcases hnM with ⟨d, hd⟩
        have hun : uA ^ n = 1 := by
          rw [← map_pow]
          exact (congrArg _ (mem_rootsOfUnitySubgroup.mp (u p.1).2)).trans (map_one _)
        rw [hd, pow_mul, hun, one_pow, one_pow]⟩
    | Sum.inr _ => 1
  refine ⟨extBlockPerm r m N (Nat.div_mul_le_self N r) σ, wU, ?_⟩
  congr 1; funext k
  rw [extBlockWeights_apply]
  dsimp only [wU]
  cases e.symm k with
  | inl p => rfl
  | inr _ => rfl

theorem oddSylow_pow_brauerExp (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (h : oddSylowSubgroup F ℓ hndvd N) :
    h ^ (ℓ ^ oddBrauerExp F ℓ hndvd N) = 1 := by
  let _ : Fintype (oddSylowSubgroup F ℓ hndvd N) := Fintype.ofFinite _
  have hdvd : Fintype.card (oddSylowSubgroup F ℓ hndvd N) ∣ ℓ ^ oddBrauerExp F ℓ hndvd N := by
    rw [← Nat.card_eq_fintype_card, oddSylowSubgroup_card]
    exact pow_dvd_pow ℓ (le_max_right _ _)
  rcases hdvd with ⟨c, hc⟩
  rw [hc, pow_mul, pow_card_eq_one, one_pow]

/-- Raw degree-`2d` Brauer-lift Chern class `oddRawC N d ∈ H^{2d}(GL_N(F); ZMod ℓ)`. -/
def oddRawC (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N d : ℕ) :
    groupCohomology (Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod ℓ))
      (2 * d) :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  let S := glExtDiagMat F r hr (N / r) N (Nat.div_mul_le_self N r)
  let M := ℓ ^ oddBrauerExp F ℓ hndvd N
  let θ := oddBrauerTheta F ℓ hndvd N
  let P := oddSylowSubgroup F ℓ hndvd N
  have hME : (M : AlgebraicClosure F) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ (prime_cast_ne_zero_algClos F ℓ hndvd)
  glChernClass ℓ P (oddSylow_coprime_index F ℓ hodd hndvd N)
    (clmRepOfMatrix (monomialLiftMatHom θ P S (oddSylow_isMonomialIn F ℓ hndvd N)))
    (glBrauerClassFn N M θ) (glBrauerClassFn_conj N M θ)
    (character_monomialLiftMatHom hME θ (oddBrauerTheta_spec F ℓ hndvd N).1 P S
      (oddSylow_isMonomialIn F ℓ hndvd N) (oddSylow_pow_brauerExp F ℓ hndvd N)) d

/-- Normalization unit `(-1)^(r-1) * (repChernUnit ℓ (ℓ^a))^r` in `(ZMod ℓ)ˣ`. -/
def oddChernUnit (hndvd : ¬ ℓ ∣ Fintype.card F) : (ZMod ℓ)ˣ :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  ((-1 : (ZMod ℓ)ˣ) ^ (r - 1)) *
    (repChernUnit ℓ (oddTorusOrder F ℓ hndvd) (prime_dvd_oddTorusOrder F ℓ hndvd)) ^ r

private lemma chernClass_sum_zero {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
    (r : α → R) (d : ℕ) :
    AlgebraicTopology.chernClass (Sum.elim r (fun _ : β ↦ (0 : R))) d =
      AlgebraicTopology.chernClass r d := by
  change (AlgebraicTopology.totalChernPoly (Sum.elim r (fun _ : β ↦ (0 : R)))).coeff d =
    (AlgebraicTopology.totalChernPoly r).coeff d
  congr 1
  rw [AlgebraicTopology.totalChernPoly_def, AlgebraicTopology.totalChernPoly_def,
    Fintype.prod_sum_type]
  simp

private lemma chernClass_brauerOrbitRoots_mvPoly {R : Type*} [Field R] {m : ℕ}
    (u : Rˣ) {r : ℕ} (hr : 1 ≤ r) (hord : orderOf u = r) (c : R) (d : ℕ) :
    AlgebraicTopology.chernClass
        (brauerOrbitRoots (MvPolynomial.C (u : R) : MvPolynomial (Fin m) R) r
          (fun i : Fin m ↦ MvPolynomial.C c * MvPolynomial.X i)) d =
      if r ∣ d then
        ((-1 : R) ^ (r - 1) * c ^ r) ^ (d / r) •
          MvPolynomial.aeval (fun i : Fin m ↦ (MvPolynomial.X i : MvPolynomial (Fin m) R) ^ r)
            (MvPolynomial.esymm (Fin m) R (d / r))
      else 0 := by
  let K := FractionRing (MvPolynomial (Fin m) R)
  let ι : MvPolynomial (Fin m) R →+* K := algebraMap _ K
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  apply hι
  let uK : Kˣ := Units.map (ι.comp MvPolynomial.C).toMonoidHom u
  have hordK : orderOf uK = r := by
    have hinj : Function.Injective (Units.map (ι.comp MvPolynomial.C).toMonoidHom) :=
      fun a b h ↦ Units.ext (MvPolynomial.C_injective _ _ (hι (congrArg Units.val h)))
    exact (orderOf_injective _ hinj u).trans hord
  have hL : ι (AlgebraicTopology.chernClass
        (brauerOrbitRoots (MvPolynomial.C (u : R) : MvPolynomial (Fin m) R) r
          (fun i : Fin m ↦ MvPolynomial.C c * MvPolynomial.X i)) d) =
      AlgebraicTopology.chernClass
        (brauerOrbitRoots (uK : K) r (fun i : Fin m ↦ ι (MvPolynomial.C c * MvPolynomial.X i)))
        d := by
    rw [AlgebraicTopology.map_chernClass ι]
    congr 1; funext ⟨i, s⟩
    simp [brauerOrbitRoots_apply, uK]
  rw [hL, chernClass_brauerOrbitRoots uK hr hordK]
  split_ifs with hdvd
  · unfold MvPolynomial.esymm
    rw [Algebra.smul_def, map_mul, map_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcard : s.card = d / r := (Finset.mem_powersetCard.mp hs).2
    rw [map_prod, map_prod, map_prod]
    simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X, MvPolynomial.algebraMap_eq,
      map_pow, map_mul, map_neg, map_one, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, ← pow_mul]
    ring
  · exact (map_zero ι).symm

/-- **Exact Torus Restriction of `oddRawC N d`**: vanishes when `¬ r ∣ d`, and equals
`(oddChernUnit)^(d/r) • esymm_{d/r}(x_0^r, …, x_{m-1}^r)` when `r ∣ d`! -/
theorem oddRawC_res_torus (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N d : ℕ) :
    let q := Fintype.card F
    let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
    let m := N / r
    let n := oddTorusOrder F ℓ hndvd
    let torE := torusCohomologyRingEquiv ℓ n m (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
    torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd N)
        (DirectSum.of (fun k ↦ (groupCohomology
          (Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod ℓ)) k : Type))
          (2 * d) (oddRawC F ℓ hodd hndvd N d))) =
      if r ∣ d then
        ((oddChernUnit F ℓ hndvd : ZMod ℓ) ^ (d / r)) •
          PolyExtAlg.polyIncl (MvPolynomial.aeval
            (fun i : Fin m ↦ (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod ℓ)) ^ r)
            (MvPolynomial.esymm (Fin m) (ZMod ℓ) (d / r)))
      else 0 := by
  intro q r m n torE
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  let P := oddSylowSubgroup F ℓ hndvd N
  let S := glExtDiagMat F r hr m N (Nat.div_mul_le_self N r)
  let M := ℓ ^ oddBrauerExp F ℓ hndvd N
  let θ := oddBrauerTheta F ℓ hndvd N
  let e := extBlockSplitEquiv r m N (Nat.div_mul_le_self N r)
  let ιT : CyclicTorus n m →* P :=
    (oddSylowEmb F ℓ hndvd N).rangeRestrict.comp (sylowBlockWreathBaseIncl (CyclicGrp n) ℓ m)
  have hιT_sub : P.subtype.comp ιT = oddTorusHom F ℓ hndvd N := by
    ext t : 1; rfl
  -- Define `φ : Fin N → (CyclicTorus n m →* CyclicGrp n)` and `u : Fin N → CyclicTorus n m → μ_M`:
  let φ : Fin N → (CyclicTorus n m →* CyclicGrp n) := fun k ↦
    match e.symm k with
    | Sum.inl p =>
      (cyclicPowerHom n n (q ^ p.2.val) ⟨q ^ p.2.val, mul_comm _ _⟩).comp
        (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) p.1)
    | Sum.inr _ => 1
  have hnM : n ∣ M := pow_dvd_pow ℓ (le_max_left _ _)
  let u : Fin N → CyclicTorus n m → rootsOfUnitySubgroup (AlgebraicClosure F) M := fun k t ↦
    match e.symm k with
    | Sum.inl p =>
      let uA : (AlgebraicClosure F)ˣ :=
        Units.map (FiniteExtSubfield F r).subtype.toMonoidHom (oddCyclicHom F ℓ hndvd (t p.1))
      ⟨uA ^ (q ^ p.2.val), by
        rw [mem_rootsOfUnitySubgroup, ← pow_mul, mul_comm (q ^ p.2.val) M, pow_mul]
        rcases hnM with ⟨c, hc⟩
        have hun : uA ^ n = 1 := by
          rw [← map_pow, ← map_pow]
          have htn : t p.1 ^ n = 1 := by
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
          rw [htn, map_one, map_one]
        rw [hc, pow_mul, hun, one_pow, one_pow]⟩
    | Sum.inr _ => 1
  have hdiag : ∀ t : CyclicTorus n m,
      S.1 * ((ιT t).1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1 =
        Matrix.diagonal (fun k ↦ ((u k t).1 : AlgebraicClosure F)) := fun t ↦ by
    have ht_eq : (ιT t).1 = glExtToGlF F r hr m N (Nat.div_mul_le_self N r)
        (glDiagUnits fun i ↦ oddCyclicHom F ℓ hndvd (t i)) :=
      oddTorusHom_eq_glExtToGlF F ℓ hndvd N t
    rw [ht_eq, glExtDiagMat_conj_monomial F r hr m N (Nat.div_mul_le_self N r) _ 1
      (fun i ↦ (oddCyclicHom F ℓ hndvd (t i) : FiniteExtField F r)) (by
        ext i j; by_cases hij : i = j <;> simp [glDiagUnits, monomialMatrix_apply, hij])]
    rw [extBlockPerm_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [monomialMatrix_apply, Equiv.Perm.coe_one, id_eq, ↓reduceIte,
        Matrix.diagonal_apply_eq, extBlockWeights_apply, u]
      cases e.symm i with
      | inl p => rfl
      | inr _ => rfl
    · simp [monomialMatrix_apply, hij]
  have hθu : ∀ (k : Fin N) (t : CyclicTorus n m),
      θ (u k t) = primitiveCyclicChar n (φ k t) := fun k t ↦ by
    cases he : e.symm k with
    | inr _ => simp [u, φ, he]
    | inl p =>
      let γAlg : (AlgebraicClosure F)ˣ :=
        Units.map (FiniteExtSubfield F r).subtype.toMonoidHom (oddPrimUnit F ℓ hndvd)
      have hγK : γAlg ∈ rootsOfUnitySubgroup (AlgebraicClosure F) M := by
        rw [mem_rootsOfUnitySubgroup]
        rcases hnM with ⟨c, hc⟩
        have hord : orderOf γAlg = n := by
          have hinj : Function.Injective (Units.map (FiniteExtSubfield F r).subtype.toMonoidHom) :=
            fun a b h ↦ Units.ext (Subtype.ext (congrArg Units.val h))
          exact (orderOf_injective _ hinj _).trans (orderOf_oddPrimUnit F ℓ hndvd)
        rw [hc, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
      have hu_pow : u k t =
          (⟨γAlg, hγK⟩ : rootsOfUnitySubgroup (AlgebraicClosure F) M) ^
            (ZMod.val (Multiplicative.toAdd (t p.1)) * q ^ p.2.val) := by
        apply Subtype.ext; apply Units.ext
        dsimp only [u]; rw [he]
        simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, pow_mul]
        change ((oddPrimUnit F ℓ hndvd ^ ZMod.val (Multiplicative.toAdd (t p.1)) :
            FiniteExtField F r) : AlgebraicClosure F) ^ (q ^ p.2.val) = _
        simp [γAlg]
      have hφ_pow : φ k t =
          cyclicGrpGen n ^ (ZMod.val (Multiplicative.toAdd (t p.1)) * q ^ p.2.val) := by
        dsimp only [φ]; rw [he]
        change (cyclicPowerHom n n (q ^ p.2.val) ⟨q ^ p.2.val, mul_comm _ _⟩) (t p.1) = _
        conv_lhs => rw [cyclicGrp_eq_gen_pow (t p.1), map_pow, cyclicPowerHom_gen, ← pow_mul,
          mul_comm]
      rw [hu_pow, map_pow, (oddBrauerTheta_spec F ℓ hndvd N).2, ← map_pow, ← hφ_pow]
  have heq_diag := monomialLiftMatHomDiagonalEquiv θ P S (oddSylow_isMonomialIn F ℓ hndvd N)
    ιT φ u hdiag hθu
  have hME : (M : AlgebraicClosure F) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ (prime_cast_ne_zero_algClos F ℓ hndvd)
  have hres := res_glChernClass_diagCharRep ℓ n (prime_dvd_oddTorusOrder F ℓ hndvd) P
    (oddSylow_coprime_index F ℓ hodd hndvd N)
    (clmRepOfMatrix (monomialLiftMatHom θ P S (oddSylow_isMonomialIn F ℓ hndvd N)))
    (glBrauerClassFn N M θ) (glBrauerClassFn_conj N M θ)
    (character_monomialLiftMatHom hME θ (oddBrauerTheta_spec F ℓ hndvd N).1 P S
      (oddSylow_isMonomialIn F ℓ hndvd N) (oddSylow_pow_brauerExp F ℓ hndvd N))
    ιT φ heq_diag d
  dsimp only at hres
  rw [hιT_sub] at hres
  unfold oddRawC
  rw [hres]
  -- Pull back `AlgebraicTopology.chernClass` along `torE.symm` to `PolyExtAlg (ZMod ℓ) m`!
  let rC : Fin N → Subalgebra.center (ZMod ℓ)
      (groupCohomology.CohomologyRing (ZMod ℓ) (CyclicTorus n m)) := fun k ↦
    ⟨repTopChern ℓ (CyclicTorus n m) (Bundle.characterRep ((primitiveCyclicChar n).comp (φ k))),
      Subalgebra.mem_center_iff.mpr fun z ↦ (repTopChern_comm ℓ _ _ z).symm⟩
  let fPoly : Fin N → MvPolynomial (Fin m) (ZMod ℓ) := fun k ↦
    match e.symm k with
    | Sum.inl p =>
      MvPolynomial.C ((oddQUnit F ℓ hndvd : ZMod ℓ) ^ p.2.val *
        (repChernUnit ℓ n (prime_dvd_oddTorusOrder F ℓ hndvd) : ZMod ℓ)) * MvPolynomial.X p.1
    | Sum.inr _ => 0
  have hrC_eq : ∀ k : Fin N, torE.symm (rC k).val = PolyExtAlg.polyIncl (fPoly k) := fun k ↦ by
    dsimp only [rC, fPoly]
    rw [repTopChern_characterRep_comp ℓ n (prime_dvd_oddTorusOrder F ℓ hndvd)]
    dsimp only [φ]
    cases he : e.symm k with
    | inr _ =>
      dsimp only
      have h1 : (1 : CyclicTorus n m →* CyclicGrp n) =
          (cyclicPowerHom n n 0 ⟨0, by simp⟩).comp
            (1 : CyclicTorus n m →* CyclicGrp n) :=
        MonoidHom.ext fun _ ↦ by simp
      rw [h1, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
        cohomologyRingMap_cyclicPowerHom_X (s := 0) (by simp)]
      simp only [Nat.cast_zero, zero_smul, map_zero, smul_zero]
    | inl p =>
      dsimp only
      rw [groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
        cohomologyRingMap_cyclicPowerHom_X (s := q ^ p.2.val) rfl,
        map_smul, map_smul, map_smul, ← torusCohomologyRingEquiv_xGen ℓ n m
          (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd) p.1,
        torE.symm_apply_apply, PolyExtAlg.xGen_eq_polyIncl, ← map_smul, ← map_smul,
        smul_smul, MvPolynomial.C_mul', mul_comm ((repChernUnit ℓ n _ : ZMod ℓ))]
      simp only [oddQUnit, q, Units.val_mk0, Nat.cast_pow]
  -- Map `AlgebraicTopology.chernClass` through `Subalgebra.center` (both `CommRing`s!):
  have hch_map : torE.symm (AlgebraicTopology.chernClass rC d).val =
      PolyExtAlg.polyIncl (AlgebraicTopology.chernClass fPoly d) := by
    let eC : Subalgebra.center (ZMod ℓ) (groupCohomology.CohomologyRing (ZMod ℓ) (CyclicTorus n m))
        →+* Subalgebra.center (ZMod ℓ) (PolyExtAlg (ZMod ℓ) m) :=
      { toFun := fun x ↦ ⟨torE.symm x.1, Subalgebra.mem_center_iff.mpr fun z ↦ by
          have hz := Subalgebra.mem_center_iff.mp x.2 (torE z)
          have h := congrArg torE.symm hz
          simpa using h⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    let pC : MvPolynomial (Fin m) (ZMod ℓ) →+*
        Subalgebra.center (ZMod ℓ) (PolyExtAlg (ZMod ℓ) m) :=
      { toFun := fun p ↦ ⟨PolyExtAlg.polyIncl p, Subalgebra.mem_center_iff.mpr fun z ↦
          PolyExtAlg.mul_polyIncl z p⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    have hcenter : eC (AlgebraicTopology.chernClass rC d) =
        pC (AlgebraicTopology.chernClass fPoly d) := by
      rw [AlgebraicTopology.map_chernClass eC, AlgebraicTopology.map_chernClass pC]
      congr 1; funext k
      exact Subtype.ext (hrC_eq k)
    exact congrArg Subtype.val hcenter
  rw [hch_map]
  -- Reindex `fPoly` along `e : (Fin m × Fin r) ⊕ Fin (N - m*r) ≃ Fin N` and drop zeros!
  have hfPoly_reind : AlgebraicTopology.chernClass fPoly d =
      AlgebraicTopology.chernClass (fPoly ∘ e) d := by
    change (AlgebraicTopology.totalChernPoly fPoly).coeff d =
      (AlgebraicTopology.totalChernPoly (fPoly ∘ e)).coeff d
    refine congrArg (fun p : Polynomial _ ↦ p.coeff d) ?_
    rw [AlgebraicTopology.totalChernPoly_def, AlgebraicTopology.totalChernPoly_def]
    exact (Equiv.prod_comp e _).symm
  have hfPoly_sum : fPoly ∘ e =
      Sum.elim
        (brauerOrbitRoots (MvPolynomial.C (oddQUnit F ℓ hndvd : ZMod ℓ) :
            MvPolynomial (Fin m) (ZMod ℓ)) r
          (fun i : Fin m ↦
            MvPolynomial.C (repChernUnit ℓ n (prime_dvd_oddTorusOrder F ℓ hndvd) : ZMod ℓ) *
              MvPolynomial.X i))
        (fun _ : Fin (N - m * r) ↦ (0 : MvPolynomial (Fin m) (ZMod ℓ))) := by
    funext z; rcases z with p | t
    · simp only [Function.comp_apply, fPoly, e.symm_apply_apply, Sum.elim_inl,
        brauerOrbitRoots_apply]
      rw [← mul_assoc, map_mul, ← map_pow]
    · simp [fPoly, e.symm_apply_apply]
  rw [hfPoly_reind, hfPoly_sum, chernClass_sum_zero,
    chernClass_brauerOrbitRoots_mvPoly (oddQUnit F ℓ hndvd) hr (orderOf_oddQUnit F ℓ hndvd)]
  split_ifs with hdvd
  · rw [map_smul]; rfl
  · exact map_zero _

/-- Vanishing of non-multiple-of-`r` Chern classes `oddRawC N d = 0` whenever `¬ r ∣ d`. -/
theorem oddRawC_eq_zero_of_not_dvd (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N d : ℕ)
    (hnot : ¬ LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd ∣ d) :
    oddRawC F ℓ hodd hndvd N d = 0 := by
  let n := oddTorusOrder F ℓ hndvd
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let torE := torusCohomologyRingEquiv ℓ n (N / r) (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
  have hres := oddRawC_res_torus F ℓ hodd hndvd N d
  dsimp only at hres
  rw [ite_eq_right hnot] at hres
  have hring0 : DirectSum.of (fun k ↦ (groupCohomology
        (Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod ℓ)) k : Type))
      (2 * d) (oddRawC F ℓ hodd hndvd N d) = 0 :=
    oddTorus_detection F ℓ hodd hndvd N (torE.symm.injective (by rw [hres, map_zero, map_zero]))
  have hval := congrArg (fun z : groupCohomology.CohomologyRing (ZMod ℓ)
      (Matrix.GeneralLinearGroup (Fin N) F) ↦ z (2 * d)) hring0
  simpa [DirectSum.of_eq_same] using hval

/-- Normalized polynomial generator `c_{(j+1)r} ∈ H^{2r(j+1)}(GL_N(F); ZMod ℓ)` restricting on
`T_m` to `weylHom (ZMod ℓ) m r (PolyExtAlg.xGen j)` on the nose. -/
def oddCGen (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  (((oddChernUnit F ℓ hndvd)⁻¹ ^ (j.val + 1) : (ZMod ℓ)ˣ) : ZMod ℓ) •
    DirectSum.of (fun k ↦ (groupCohomology
      (Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod ℓ)) k : Type))
      (2 * ((j.val + 1) * r)) (oddRawC F ℓ hodd hndvd N ((j.val + 1) * r))

theorem oddCGen_deg (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ)
    (hd : d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1)) :
    oddCGen F ℓ hodd hndvd N j d = 0 := by
  unfold oddCGen
  rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (by
    intro heq; apply hd; rw [heq]; ring), smul_zero]

theorem oddCGen_res_torus (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    let m := N / r
    let torE := torusCohomologyRingEquiv ℓ (oddTorusOrder F ℓ hndvd) m
      (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
    torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd N)
        (oddCGen F ℓ hodd hndvd N j)) =
      weylHom (ZMod ℓ) m r (PolyExtAlg.xGen j) := by
  intro r m torE
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  unfold oddCGen
  rw [map_smul, map_smul, oddRawC_res_torus F ℓ hodd hndvd N ((j.val + 1) * r),
    ite_eq_left (dvd_mul_left r (j.val + 1)), Nat.mul_div_cancel (j.val + 1) (by omega),
    smul_smul]
  have hunit : (((oddChernUnit F ℓ hndvd)⁻¹ ^ (j.val + 1) : (ZMod ℓ)ˣ) : ZMod ℓ) *
      ((oddChernUnit F ℓ hndvd : ZMod ℓ) ^ (j.val + 1)) = 1 := by
    rw [Units.val_pow_eq_pow_val, ← mul_pow, Units.inv_mul, one_pow]
  rw [hunit, one_smul]
  have hpb : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod ℓ) m) (PolyExtAlg.xGen j) =
      PolyExtAlg.polyIncl (MvPolynomial.esymm (Fin m) (ZMod ℓ) (j.val + 1)) := by
    apply PolyExtAlg.ext; intro I
    rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.polyIncl_coeff,
      PolyExtAlg.polyIncl_coeff]
    split_ifs
    · exact esymmPolyHom_X (ZMod ℓ) m j
    · exact map_zero _
  rw [weylHom_apply, solomonHom_apply, hpb, PolyExtAlg.extMap_polyIncl, weylPowerHom_polyIncl]

end OddBrauerChern

end PaperLib.Algebra.KTheory.QuillenFiniteField
