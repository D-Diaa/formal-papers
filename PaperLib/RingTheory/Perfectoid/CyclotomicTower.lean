module

public import PaperLib.RingTheory.Perfectoid.Untilt
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.WittVector.Primitive.Quotient

/-!
# Ring Ultraproducts, the `p`-Cyclotomic Tower, and `ℤ_p^{cyc}`

Fix a prime `p`. This module develops ring ultraproducts and constructs the cyclotomic integral
perfectoid ring `ℤ_p^{cyc}` as the `(p)`-adic completion of the `p`-cyclotomic tower:

1. **Ring Ultraproducts**:
   defines `RingUltraproduct R 𝒰` as `(∀ i, R i) ⧸ ultraproductIdeal R 𝒰` with Łoś-style zero,
   nontriviality, and polynomial-evaluation criteria.
2. **The `p`-Cyclotomic Tower and `ℤ[ζ_{p^∞}]`**:
   constructs `CyclotomicTowerRing p k = ℤ[X] ⧸ (Φ_{p^k}(X))`, its directed colimit
   `CyclotomicInfRing p` (`ℤ[ζ_{p^∞}]`) with universal property, and the canonical homomorphism
   `cyclotomicInfRingToUltraproductHom` into any nonprincipal ultraproduct of rings carrying
   roots of `Φ_{p^k}`.
3. **`p`-Adic Completion `ℤ_p^{cyc}` and Integral Perfectoidness**:
   defines `CyclotomicPadicRing p := AdicCompletion (Ideal.span {(p : CyclotomicInfRing p)})
   (CyclotomicInfRing p)` with its universal extension property to `(p)`-adically complete rings,
   proves nontriviality, `p`-torsion-freeness, and
   `TauCeti.Perfectoid.IsIntegralPerfectoid p (CyclotomicPadicRing p)`.

## Main declarations

* `ultraproductIdeal`, `RingUltraproduct`, `RingUltraproduct.mk`,
  `RingUltraproduct.mk_eq_zero_iff`, `RingUltraproduct.mk_eq_mk_iff`,
  `RingUltraproduct.nontrivial_iff`, `RingUltraproduct.nontrivial_of_eventually_nontrivial`,
  `RingUltraproduct.aeval_mk`, `RingUltraproduct.aeval_mk_eq_zero_iff`
* `TauCeti.Perfectoid.CyclotomicTowerRing`, `TauCeti.Perfectoid.CyclotomicTowerRing.zeta`,
  `TauCeti.Perfectoid.cyclotomicTowerMap`, `TauCeti.Perfectoid.CyclotomicInfRing`,
  `TauCeti.Perfectoid.CyclotomicInfRing.zeta`, `TauCeti.Perfectoid.CyclotomicInfRing.homEquiv`,
  `TauCeti.Perfectoid.cyclotomicInfRingToUltraproductHom`,
  `TauCeti.Perfectoid.CyclotomicPadicRing`, `TauCeti.Perfectoid.CyclotomicPadicRing.extend`,
  `TauCeti.Perfectoid.CyclotomicPadicRing.homEquiv`,
  `TauCeti.Perfectoid.instNontrivialCyclotomicPadicRing`,
  `TauCeti.Perfectoid.not_isUnit_natCast_cyclotomicPadicRing`,
  `TauCeti.Perfectoid.isSMulRegular_natCast_cyclotomicPadicRing`,
  `TauCeti.Perfectoid.instIsIntegralPerfectoidCyclotomicPadicRing`
-/

public section

open Ideal Polynomial

/-! ### Part 1: Ring Ultraproducts -/

section Ultraproduct

/-- The ultraproduct ideal of a family of commutative rings `R : ι → Type*` along an ultrafilter
`𝒰 : Ultrafilter ι`, consisting of all sequences vanishing on a set in `𝒰`. -/
def ultraproductIdeal {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] (𝒰 : Ultrafilter ι) :
    Ideal (∀ i, R i) where
  carrier := {x | {i | x i = 0} ∈ 𝒰}
  add_mem' {x y} hx hy := Filter.mem_of_superset (Filter.inter_mem hx hy) fun i ⟨hxi, hyi⟩ ↦ by
    have hx0 : x i = 0 := hxi
    have hy0 : y i = 0 := hyi
    change x i + y i = 0
    rw [hx0, hy0, add_zero]
  zero_mem' := by
    change {i | (0 : R i) = 0} ∈ (𝒰 : Filter ι)
    simp only [Set.ofPred_true, Filter.univ_mem]
  smul_mem' c {x} hx := Filter.mem_of_superset hx fun i hxi ↦ by
    have hx0 : x i = 0 := hxi
    change c i * x i = 0
    rw [hx0, mul_zero]

/-- Characterization of membership in `ultraproductIdeal`. -/
@[simp, grind =]
theorem mem_ultraproductIdeal {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    (𝒰 : Ultrafilter ι) (x : ∀ i, R i) :
    x ∈ ultraproductIdeal R 𝒰 ↔ {i | x i = 0} ∈ 𝒰 := Iff.rfl

/-- The ring ultraproduct `(∏ i, R i) ⧸ ultraproductIdeal R 𝒰` of a family of commutative rings
along an ultrafilter `𝒰`. -/
@[expose]
def RingUltraproduct {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] (𝒰 : Ultrafilter ι) :
    Type _ :=
  (∀ i, R i) ⧸ ultraproductIdeal R 𝒰

namespace RingUltraproduct

variable {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] (𝒰 : Ultrafilter ι)

/-- Commutative ring structure on `RingUltraproduct R 𝒰` inherited from the quotient of `∀ i, R i`.
-/
instance instCommRing : CommRing (RingUltraproduct R 𝒰) :=
  inferInstanceAs (CommRing ((∀ i, R i) ⧸ ultraproductIdeal R 𝒰))

/-- Algebra structure on `RingUltraproduct R 𝒰` over a base ring `S` acting on every factor `R i`.
-/
instance (priority := low) instAlgebra {S : Type*} [CommRing S] [∀ i, Algebra S (R i)] :
    Algebra S (RingUltraproduct R 𝒰) :=
  inferInstanceAs (Algebra S ((∀ i, R i) ⧸ ultraproductIdeal R 𝒰))

/-- Canonical quotient homomorphism `(∀ i, R i) →+* RingUltraproduct R 𝒰`. -/
def mk : (∀ i, R i) →+* RingUltraproduct R 𝒰 :=
  Ideal.Quotient.mk (ultraproductIdeal R 𝒰)

/-- Unfolding characterization of `RingUltraproduct.mk`. -/
theorem mk_def : mk R 𝒰 = Ideal.Quotient.mk (ultraproductIdeal R 𝒰) := by rfl

/-- `RingUltraproduct.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R 𝒰) :=
  Ideal.Quotient.mk_surjective

/-- A sequence vanishes in `RingUltraproduct R 𝒰` iff its zero locus belongs to `𝒰`. -/
@[simp, grind =]
theorem mk_eq_zero_iff (x : ∀ i, R i) : mk R 𝒰 x = 0 ↔ {i | x i = 0} ∈ 𝒰 :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Two sequences represent the same element of `RingUltraproduct R 𝒰` iff they agree on a set in
`𝒰`. -/
@[simp, grind =]
theorem mk_eq_mk_iff (x y : ∀ i, R i) : mk R 𝒰 x = mk R 𝒰 y ↔ {i | x i = y i} ∈ 𝒰 := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  simp only [Pi.sub_apply, sub_eq_zero]

/-- `RingUltraproduct R 𝒰` is nontrivial iff `R i` is nontrivial for `𝒰`-almost all `i`. -/
theorem nontrivial_iff : Nontrivial (RingUltraproduct R 𝒰) ↔ {i | Nontrivial (R i)} ∈ 𝒰 := by
  have h1 : Nontrivial (RingUltraproduct R 𝒰) ↔ (1 : RingUltraproduct R 𝒰) ≠ 0 :=
    ⟨fun _ ↦ one_ne_zero, fun h ↦ ⟨1, 0, h⟩⟩
  have hcompl : ({i | (1 : ∀ j, R j) i = 0}ᶜ : Set ι) = {i | Nontrivial (R i)} := by
    ext i
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Pi.one_apply]
    exact ⟨fun h ↦ ⟨1, 0, h⟩, fun _ ↦ one_ne_zero⟩
  rw [h1, ← map_one (mk R 𝒰), ne_eq, mk_eq_zero_iff, ← Ultrafilter.compl_mem_iff_notMem, hcompl]

/-- If `R i` is nontrivial for `𝒰`-almost all `i`, then `RingUltraproduct R 𝒰` is nontrivial. -/
theorem nontrivial_of_eventually_nontrivial (h : {i | Nontrivial (R i)} ∈ 𝒰) :
    Nontrivial (RingUltraproduct R 𝒰) :=
  (nontrivial_iff R 𝒰).mpr h

/-- Polynomial evaluation on `RingUltraproduct R 𝒰` is computed coordinatewise for any compatible
base-ring action `S`. -/
theorem aeval_mk_of_algebraMap {S : Type*} [CommRing S] [∀ i, Algebra S (R i)]
    [Algebra S (RingUltraproduct R 𝒰)]
    (hmap : ∀ s : S, algebraMap S (RingUltraproduct R 𝒰) s = mk R 𝒰 (fun i ↦ algebraMap S (R i) s))
    (P : S[X]) (x : ∀ i, R i) :
    Polynomial.aeval (mk R 𝒰 x) P = mk R 𝒰 (fun i ↦ Polynomial.aeval (x i) P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rfl
  | monomial n s =>
    simp only [Polynomial.aeval_monomial]
    rw [hmap s, ← map_pow, ← map_mul]
    rfl

/-- Polynomial evaluation over `S` on `RingUltraproduct R 𝒰` is computed coordinatewise. -/
@[grind =]
theorem aeval_mk {S : Type*} [CommRing S] [∀ i, Algebra S (R i)] (P : S[X]) (x : ∀ i, R i) :
    @Polynomial.aeval S (RingUltraproduct R 𝒰) _ _ (instAlgebra R 𝒰) (mk R 𝒰 x) P =
      mk R 𝒰 (fun i ↦ Polynomial.aeval (x i) P) :=
  @aeval_mk_of_algebraMap _ R _ 𝒰 S _ _ (instAlgebra R 𝒰) (fun _ ↦ rfl) P x

/-- Łoś's theorem for polynomial equations over `S` in `RingUltraproduct R 𝒰`: `P(mk x) = 0` iff
`P(x i) = 0` for `𝒰`-almost all `i`. -/
@[grind =]
theorem aeval_mk_eq_zero_iff {S : Type*} [CommRing S] [∀ i, Algebra S (R i)]
    (P : S[X]) (x : ∀ i, R i) :
    @Polynomial.aeval S (RingUltraproduct R 𝒰) _ _ (instAlgebra R 𝒰) (mk R 𝒰 x) P = 0 ↔
      {i | Polynomial.aeval (x i) P = 0} ∈ 𝒰 := by
  rw [aeval_mk, mk_eq_zero_iff]

/-- Łoś's theorem for integer polynomial equations in `RingUltraproduct R 𝒰`. -/
@[grind =]
theorem aeval_int_mk_eq_zero_iff (P : ℤ[X]) (x : ∀ i, R i) :
    @Polynomial.aeval ℤ (RingUltraproduct R 𝒰) _ _ (Ring.toIntAlgebra _) (mk R 𝒰 x) P = 0 ↔
      {i | Polynomial.aeval (x i) P = 0} ∈ 𝒰 := by
  rw [@aeval_mk_of_algebraMap _ R _ 𝒰 ℤ _ _ (Ring.toIntAlgebra _) (fun s ↦ by
    simp only [eq_intCast]; rfl) P x, mk_eq_zero_iff]

end RingUltraproduct

end Ultraproduct

/-! ### Part 2: The `p`-Cyclotomic Polynomial Tower and `ℤ[ζ_{p^∞}]` -/

namespace TauCeti.Perfectoid

section CyclotomicTower

variable (p : ℕ)

private lemma cyclotomic_prime_pow_dvd_comp [hp : Fact p.Prime] {m k : ℕ} (h : m ≤ k) :
    Polynomial.cyclotomic (p ^ k) ℤ ∣
      (Polynomial.cyclotomic (p ^ m) ℤ).comp (X ^ p ^ (k - m)) := by
  cases m with
  | zero =>
    rw [pow_zero, Nat.sub_zero, Polynomial.cyclotomic_one, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.one_comp]
    cases k with
    | zero =>
      rw [pow_zero, pow_one, Polynomial.cyclotomic_one]
    | succ r =>
      refine ⟨X ^ p ^ r - 1, ?_⟩
      exact (Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p r).symm
  | succ s =>
    cases k with
    | zero => omega
    | succ r =>
      have hsr : s ≤ r := Nat.le_of_succ_le_succ h
      have hdiff : r + 1 - (s + 1) = r - s := Nat.succ_sub_succ r s
      rw [hdiff, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out,
        Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out, Polynomial.sum_comp]
      refine dvd_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_).symm
      rw [Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, ← pow_mul,
        ← pow_mul]
      congr 1
      calc
        p ^ (r - s) * (p ^ s * i) = (p ^ (r - s) * p ^ s) * i := by ring
        _ = p ^ (r - s + s) * i := by rw [← pow_add]
        _ = p ^ r * i := by rw [Nat.sub_add_cancel hsr]

/-- The `k`-th level of the `p`-cyclotomic tower, `ℤ[X] ⧸ (Φ_{p^k}(X))`. -/
@[expose]
def CyclotomicTowerRing (k : ℕ) : Type :=
  ℤ[X] ⧸ span {Polynomial.cyclotomic (p ^ k) ℤ}

namespace CyclotomicTowerRing

variable {p}

/-- Commutative ring structure on `CyclotomicTowerRing p k`. -/
noncomputable instance instCommRing (k : ℕ) : CommRing (CyclotomicTowerRing p k) :=
  inferInstanceAs (CommRing (ℤ[X] ⧸ span {Polynomial.cyclotomic (p ^ k) ℤ}))

variable (p)

/-- Canonical quotient map `ℤ[X] →+* CyclotomicTowerRing p k`. -/
noncomputable def mk (k : ℕ) : ℤ[X] →+* CyclotomicTowerRing p k :=
  Ideal.Quotient.mk (span {Polynomial.cyclotomic (p ^ k) ℤ})

/-- Unfolding characterization of `CyclotomicTowerRing.mk`. -/
theorem mk_def (k : ℕ) : mk p k = Ideal.Quotient.mk (span {Polynomial.cyclotomic (p ^ k) ℤ}) := by
  rfl

/-- `CyclotomicTowerRing.mk p k` is surjective. -/
theorem mk_surjective (k : ℕ) : Function.Surjective (mk p k) :=
  Ideal.Quotient.mk_surjective

/-- The canonical generator `ζ_{p^k} = mk X` of `CyclotomicTowerRing p k`. -/
noncomputable def zeta (k : ℕ) : CyclotomicTowerRing p k := mk p k X

/-- Unfolding characterization of `CyclotomicTowerRing.zeta`. -/
theorem zeta_def (k : ℕ) : zeta p k = mk p k X := by rfl

/-- Evaluating a polynomial `f ∈ ℤ[X]` at `zeta p k` equals `mk p k f`. -/
@[simp, grind =]
theorem aeval_zeta (k : ℕ) (f : ℤ[X]) : Polynomial.aeval (zeta p k) f = mk p k f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, eq_intCast, zeta_def, ← map_pow,
      ← map_intCast (mk p k), ← map_mul]
    congr 1
    rw [← Polynomial.C_eq_intCast, Int.cast_id, Polynomial.C_mul_X_pow_eq_monomial]

/-- The generator `zeta p k` is a root of the `p^k`-th cyclotomic polynomial `Φ_{p^k}(X)`. -/
@[grind =]
theorem aeval_cyclotomic_zeta (k : ℕ) :
    Polynomial.aeval (zeta p k) (Polynomial.cyclotomic (p ^ k) ℤ) = 0 := by
  rw [aeval_zeta]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)

/-- Universal property of `CyclotomicTowerRing p k`: any root `b` of `Φ_{p^k}(X)` in a commutative
ring `B` determines a ring homomorphism `CyclotomicTowerRing p k →+* B` sending `zeta p k ↦ b`. -/
noncomputable def lift {k : ℕ} {B : Type*} [CommRing B] (b : B)
    (hb : Polynomial.aeval b (Polynomial.cyclotomic (p ^ k) ℤ) = 0) :
    CyclotomicTowerRing p k →+* B :=
  Ideal.Quotient.lift (span {Polynomial.cyclotomic (p ^ k) ℤ}) (Polynomial.aeval b).toRingHom
    fun f hf ↦ by
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hf
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, hb, zero_mul]

/-- Evaluating `CyclotomicTowerRing.lift` on `mk p k f` gives `Polynomial.aeval b f`. -/
@[simp, grind =]
theorem lift_mk {k : ℕ} {B : Type*} [CommRing B] (b : B)
    (hb : Polynomial.aeval b (Polynomial.cyclotomic (p ^ k) ℤ) = 0) (f : ℤ[X]) :
    lift p b hb (mk p k f) = Polynomial.aeval b f := by rfl

/-- `CyclotomicTowerRing.lift` maps `zeta p k` to `b`. -/
@[simp, grind =]
theorem lift_zeta {k : ℕ} {B : Type*} [CommRing B] (b : B)
    (hb : Polynomial.aeval b (Polynomial.cyclotomic (p ^ k) ℤ) = 0) :
    lift p b hb (zeta p k) = b := by
  rw [zeta_def, lift_mk, Polynomial.aeval_X]

/-- Two ring homomorphisms out of `CyclotomicTowerRing p k` coincide iff they agree on `zeta p k`.
-/
@[ext]
theorem hom_ext {k : ℕ} {B : Type*} [CommRing B] {f g : CyclotomicTowerRing p k →+* B}
    (h : f (zeta p k) = g (zeta p k)) : f = g := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨P, rfl⟩ := mk_surjective p k x
  rw [← aeval_zeta p k P]
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial n a => simp only [Polynomial.aeval_monomial, eq_intCast, map_mul, map_intCast,
      map_pow, h]

end CyclotomicTowerRing

variable [hp : Fact p.Prime]

/-- Transition homomorphism `CyclotomicTowerRing p m →+* CyclotomicTowerRing p k` for `m ≤ k`,
sending `ζ_{p^m} ↦ ζ_{p^k}^{p^{k-m}}`. -/
noncomputable def cyclotomicTowerMap {m k : ℕ} (h : m ≤ k) :
    CyclotomicTowerRing p m →+* CyclotomicTowerRing p k :=
  CyclotomicTowerRing.lift p (CyclotomicTowerRing.zeta p k ^ p ^ (k - m)) <| by
    have hcomp : Polynomial.aeval (CyclotomicTowerRing.zeta p k ^ p ^ (k - m))
        (Polynomial.cyclotomic (p ^ m) ℤ) =
        Polynomial.aeval (CyclotomicTowerRing.zeta p k)
          ((Polynomial.cyclotomic (p ^ m) ℤ).comp (X ^ p ^ (k - m))) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    rw [hcomp]
    obtain ⟨q, hq⟩ := cyclotomic_prime_pow_dvd_comp p h
    rw [hq, map_mul, CyclotomicTowerRing.aeval_cyclotomic_zeta, zero_mul]

/-- `cyclotomicTowerMap p h` sends `zeta p m` to `zeta p k ^ p ^ (k - m)`. -/
@[simp, grind =]
theorem cyclotomicTowerMap_zeta {m k : ℕ} (h : m ≤ k) :
    cyclotomicTowerMap p h (CyclotomicTowerRing.zeta p m) =
      CyclotomicTowerRing.zeta p k ^ p ^ (k - m) :=
  CyclotomicTowerRing.lift_zeta p _ _

/-- `cyclotomicTowerMap p le_rfl` is the identity homomorphism. -/
@[simp, grind =]
theorem cyclotomicTowerMap_id (m : ℕ) :
    cyclotomicTowerMap p (le_refl m) = RingHom.id (CyclotomicTowerRing p m) :=
  CyclotomicTowerRing.hom_ext p (by simp)

/-- Composition of transition homomorphisms in the `p`-cyclotomic tower. -/
theorem cyclotomicTowerMap_comp {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    (cyclotomicTowerMap p hnk).comp (cyclotomicTowerMap p hmn) =
      cyclotomicTowerMap p (hmn.trans hnk) := by
  refine CyclotomicTowerRing.hom_ext p ?_
  rw [RingHom.comp_apply, cyclotomicTowerMap_zeta, map_pow, cyclotomicTowerMap_zeta,
    cyclotomicTowerMap_zeta, ← pow_mul, ← pow_add]
  congr 2
  omega

/-- `DirectedSystem` instance for the `p`-cyclotomic tower. -/
instance instDirectedSystemCyclotomicTower :
    DirectedSystem (CyclotomicTowerRing p) (fun _ _ h ↦ cyclotomicTowerMap p h) where
  map_self _ x := RingHom.congr_fun (cyclotomicTowerMap_id p _) x
  map_map _ _ _ hij hjk x := RingHom.congr_fun (cyclotomicTowerMap_comp p hij hjk) x

/-- The infinite `p`-cyclotomic ring `ℤ[ζ_{p^∞}]`, defined as the directed colimit of
`CyclotomicTowerRing p k = ℤ[X] ⧸ (Φ_{p^k}(X))`. -/
@[expose]
def CyclotomicInfRing : Type :=
  DirectLimit (CyclotomicTowerRing p) (fun _ _ h ↦ cyclotomicTowerMap p h)

namespace CyclotomicInfRing

variable {p}

/-- Commutative ring structure on `CyclotomicInfRing p`. -/
noncomputable instance instCommRing : CommRing (CyclotomicInfRing p) :=
  inferInstanceAs (CommRing
    (DirectLimit (CyclotomicTowerRing p) (fun _ _ h ↦ cyclotomicTowerMap p h)))

variable (p)

/-- Canonical ring homomorphism from the `k`-th tower level into `CyclotomicInfRing p`. -/
noncomputable def ofLevel (k : ℕ) : CyclotomicTowerRing p k →+* CyclotomicInfRing p :=
  DirectLimit.Ring.of (CyclotomicTowerRing p) (fun _ _ h ↦ cyclotomicTowerMap p h) k

/-- Unfolding characterization of `CyclotomicInfRing.ofLevel`. -/
theorem ofLevel_def (k : ℕ) :
    ofLevel p k =
      DirectLimit.Ring.of (CyclotomicTowerRing p) (fun _ _ h ↦ cyclotomicTowerMap p h) k := by rfl

/-- Compatibility of `ofLevel` with the tower transition maps. -/
@[simp, grind =]
theorem ofLevel_cyclotomicTowerMap {m k : ℕ} (h : m ≤ k) (x : CyclotomicTowerRing p m) :
    ofLevel p k (cyclotomicTowerMap p h x) = ofLevel p m x :=
  DirectLimit.Ring.of_f (G := CyclotomicTowerRing p)
    (f := fun _ _ h ↦ cyclotomicTowerMap p h) h x

/-- The canonical `p^k`-th root of unity `ζ_{p^k}` in `CyclotomicInfRing p`. -/
noncomputable def zeta (k : ℕ) : CyclotomicInfRing p := ofLevel p k (CyclotomicTowerRing.zeta p k)

/-- Unfolding characterization of `CyclotomicInfRing.zeta`. -/
theorem zeta_def (k : ℕ) : zeta p k = ofLevel p k (CyclotomicTowerRing.zeta p k) := by rfl

/-- Compatibility of `p`-power roots in `CyclotomicInfRing p`: `ζ_{p^{k+1}}^p = ζ_{p^k}`. -/
@[simp, grind =]
theorem zeta_succ_pow (k : ℕ) : zeta p (k + 1) ^ p = zeta p k := by
  have h1 : CyclotomicTowerRing.zeta p (k + 1) ^ p =
      cyclotomicTowerMap p (Nat.le_succ k) (CyclotomicTowerRing.zeta p k) := by
    rw [cyclotomicTowerMap_zeta, show k + 1 - k = 1 by omega, pow_one]
  rw [zeta_def, zeta_def, ← map_pow, h1, ofLevel_cyclotomicTowerMap]

/-- Iterated `p`-power relation in `CyclotomicInfRing p`: for `m ≤ k`,
`ζ_{p^k}^{p^{k-m}} = ζ_{p^m}`. -/
theorem zeta_pow_sub {m k : ℕ} (h : m ≤ k) : zeta p k ^ p ^ (k - m) = zeta p m := by
  rw [zeta_def, zeta_def, ← map_pow, ← cyclotomicTowerMap_zeta p h, ofLevel_cyclotomicTowerMap]

/-- In `CyclotomicInfRing p`, `zeta p 0 = 1`. -/
@[simp, grind =]
theorem zeta_zero : zeta p 0 = 1 := by
  have h := CyclotomicTowerRing.aeval_cyclotomic_zeta p 0
  rw [pow_zero, Polynomial.cyclotomic_one, map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at h
  rw [zeta_def, h, map_one]

/-- `zeta p k` is a root of `Φ_{p^k}(X)` in `CyclotomicInfRing p`. -/
@[simp, grind =]
theorem aeval_cyclotomic_zeta (k : ℕ) :
    Polynomial.aeval (zeta p k) (Polynomial.cyclotomic (p ^ k) ℤ) = 0 := by
  rw [zeta_def]
  change Polynomial.aeval ((ofLevel p k).toIntAlgHom (CyclotomicTowerRing.zeta p k))
      (Polynomial.cyclotomic (p ^ k) ℤ) = 0
  rw [Polynomial.aeval_algHom_apply, CyclotomicTowerRing.aeval_cyclotomic_zeta, map_zero]

/-- Universal property of `CyclotomicInfRing p`: any compatible sequence of cyclotomic roots in a
commutative ring `B` induces a ring homomorphism `CyclotomicInfRing p →+* B`. -/
noncomputable def lift {B : Type*} [CommRing B] (z : ℕ → B) (hpow : ∀ m, z (m + 1) ^ p = z m)
    (hcyc : ∀ m, Polynomial.aeval (z m) (Polynomial.cyclotomic (p ^ m) ℤ) = 0) :
    CyclotomicInfRing p →+* B :=
  DirectLimit.Ring.lift (CyclotomicTowerRing p) (fun _ _ h ↦ cyclotomicTowerMap p h) B
    (fun k ↦ CyclotomicTowerRing.lift p (z k) (hcyc k)) fun m k hmk x ↦ by
      have hcomp : (CyclotomicTowerRing.lift p (z k) (hcyc k)).comp (cyclotomicTowerMap p hmk) =
          CyclotomicTowerRing.lift p (z m) (hcyc m) := by
        refine CyclotomicTowerRing.hom_ext p ?_
        rw [RingHom.comp_apply, cyclotomicTowerMap_zeta, map_pow, CyclotomicTowerRing.lift_zeta,
          CyclotomicTowerRing.lift_zeta]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
        rw [Nat.add_sub_cancel_left]
        clear hmk
        induction d with
        | zero => simp
        | succ d ih =>
          rw [pow_succ', pow_mul, ← add_assoc, hpow, ih]
      exact RingHom.congr_fun hcomp x

/-- `CyclotomicInfRing.lift` maps `zeta p k` to `z k`. -/
@[simp, grind =]
theorem lift_zeta {B : Type*} [CommRing B] (z : ℕ → B) (hpow : ∀ m, z (m + 1) ^ p = z m)
    (hcyc : ∀ m, Polynomial.aeval (z m) (Polynomial.cyclotomic (p ^ m) ℤ) = 0) (k : ℕ) :
    lift p z hpow hcyc (zeta p k) = z k :=
  CyclotomicTowerRing.lift_zeta p (z k) (hcyc k)

/-- Two ring homomorphisms out of `CyclotomicInfRing p` coincide iff they agree on all `zeta p k`.
-/
@[ext]
theorem hom_ext {B : Type*} [CommRing B] {f g : CyclotomicInfRing p →+* B}
    (h : ∀ k, f (zeta p k) = g (zeta p k)) : f = g :=
  DirectLimit.Ring.hom_ext (P := B) fun k ↦ CyclotomicTowerRing.hom_ext p (h k)

/-- Universal-property equivalence classifying ring homomorphisms `CyclotomicInfRing p →+* B` by
compatible systems of roots of `Φ_{p^k}` in `B`. -/
noncomputable def homEquiv (B : Type*) [CommRing B] :
    (CyclotomicInfRing p →+* B) ≃
      {z : ℕ → B // (∀ m, z (m + 1) ^ p = z m) ∧
        ∀ m, Polynomial.aeval (z m) (Polynomial.cyclotomic (p ^ m) ℤ) = 0} where
  toFun f := ⟨fun k ↦ f (zeta p k),
    fun m ↦ by rw [← map_pow, zeta_succ_pow],
    fun m ↦ by
      change Polynomial.aeval (f.toIntAlgHom (zeta p m)) (Polynomial.cyclotomic (p ^ m) ℤ) = 0
      rw [Polynomial.aeval_algHom_apply, aeval_cyclotomic_zeta, map_zero]⟩
  invFun z := lift p z.1 z.2.1 z.2.2
  left_inv f := hom_ext p fun k ↦ lift_zeta p _ _ _ k
  right_inv z := Subtype.ext <| funext fun k ↦ lift_zeta p z.1 z.2.1 z.2.2 k

/-- Evaluating `CyclotomicInfRing.homEquiv` on `f` gives the sequence `k ↦ f (zeta p k)`. -/
@[simp, grind =]
theorem homEquiv_apply {B : Type*} [CommRing B] (f : CyclotomicInfRing p →+* B) (k : ℕ) :
    (homEquiv p B f).1 k = f (zeta p k) := by rfl

end CyclotomicInfRing

/-! ### Part 3: Ultraproduct Homomorphism and `p`-Adic Completion `ℤ_p^{cyc}` -/

private lemma eventually_ge_mem_of_le_cofinite {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.cofinite) (m : ℕ) : {k : ℕ | m ≤ k} ∈ 𝒰 := by
  apply h𝒰
  rw [Filter.mem_cofinite]
  exact (Set.finite_lt_nat m).subset fun k hk ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hk
    exact hk

/-- **`ℤ[ζ_{p^∞}]`-to-ultraproduct homomorphism**: given any sequence of commutative rings
`R : ℕ → Type*` equipped with roots `ζ k ∈ R k` of `Φ_{p^k}(X)` and any nonprincipal ultrafilter
`𝒰 : Ultrafilter ℕ`, there is a canonical ring homomorphism
`CyclotomicInfRing p →+* RingUltraproduct R 𝒰` mapping `ζ_{p^m}` to the ultraproduct class of
`k ↦ ζ k ^ (p ^ (k - m))` (for `k ≥ m`). -/
noncomputable def cyclotomicInfRingToUltraproductHom {R : ℕ → Type*} [∀ k, CommRing (R k)]
    (ζ : ∀ k, R k) (hζ : ∀ k, Polynomial.aeval (ζ k) (Polynomial.cyclotomic (p ^ k) ℤ) = 0)
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.cofinite) :
    CyclotomicInfRing p →+* RingUltraproduct R 𝒰 :=
  CyclotomicInfRing.lift p
    (fun m ↦ RingUltraproduct.mk R 𝒰 (fun k ↦ if m ≤ k then ζ k ^ p ^ (k - m) else 0))
    (fun m ↦ by
      rw [← map_pow, RingUltraproduct.mk_eq_mk_iff]
      refine Filter.mem_of_superset (eventually_ge_mem_of_le_cofinite h𝒰 (m + 1)) fun k hk ↦ ?_
      have hmk1 : m + 1 ≤ k := hk
      have hmk : m ≤ k := Nat.le_of_succ_le hmk1
      change (if m + 1 ≤ k then ζ k ^ p ^ (k - (m + 1)) else 0) ^ p =
        if m ≤ k then ζ k ^ p ^ (k - m) else 0
      simp only [hmk1, hmk, ↓reduceIte, ← pow_mul, ← pow_succ]
      congr 2
      omega)
    (fun m ↦ by
      rw [RingUltraproduct.aeval_int_mk_eq_zero_iff]
      refine Filter.mem_of_superset (eventually_ge_mem_of_le_cofinite h𝒰 m) fun k hk ↦ ?_
      have hmk : m ≤ k := hk
      change Polynomial.aeval (if m ≤ k then ζ k ^ p ^ (k - m) else 0)
        (Polynomial.cyclotomic (p ^ m) ℤ) = 0
      simp only [hmk, ↓reduceIte]
      have hcomp : Polynomial.aeval (ζ k ^ p ^ (k - m)) (Polynomial.cyclotomic (p ^ m) ℤ) =
          Polynomial.aeval (ζ k) ((Polynomial.cyclotomic (p ^ m) ℤ).comp (X ^ p ^ (k - m))) := by
        rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
      rw [hcomp]
      obtain ⟨q, hq⟩ := cyclotomic_prime_pow_dvd_comp p hmk
      rw [hq, map_mul, hζ k, zero_mul])

/-- Evaluating `cyclotomicInfRingToUltraproductHom` on `CyclotomicInfRing.zeta p m`. -/
@[simp, grind =]
theorem cyclotomicInfRingToUltraproductHom_zeta {R : ℕ → Type*} [∀ k, CommRing (R k)]
    (ζ : ∀ k, R k) (hζ : ∀ k, Polynomial.aeval (ζ k) (Polynomial.cyclotomic (p ^ k) ℤ) = 0)
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.cofinite) (m : ℕ) :
    cyclotomicInfRingToUltraproductHom p ζ hζ 𝒰 h𝒰 (CyclotomicInfRing.zeta p m) =
      RingUltraproduct.mk R 𝒰 (fun k ↦ if m ≤ k then ζ k ^ p ^ (k - m) else 0) :=
  CyclotomicInfRing.lift_zeta p _ _ _ m

/-- The `p`-adic cyclotomic ring `ℤ_p^{cyc}`, defined as the `(p)`-adic completion of
`CyclotomicInfRing p = ℤ[ζ_{p^∞}]`. -/
@[expose]
def CyclotomicPadicRing : Type :=
  AdicCompletion (span {(p : CyclotomicInfRing p)}) (CyclotomicInfRing p)

namespace CyclotomicPadicRing

variable {p}

/-- Commutative ring structure on `CyclotomicPadicRing p`. -/
noncomputable instance instCommRing : CommRing (CyclotomicPadicRing p) :=
  inferInstanceAs (CommRing
    (AdicCompletion (span {(p : CyclotomicInfRing p)}) (CyclotomicInfRing p)))

variable (p)

/-- Canonical completion homomorphism `CyclotomicInfRing p →+* CyclotomicPadicRing p`. -/
noncomputable def of : CyclotomicInfRing p →+* CyclotomicPadicRing p :=
  algebraMap (CyclotomicInfRing p)
    (AdicCompletion (span {(p : CyclotomicInfRing p)}) (CyclotomicInfRing p))

/-- Unfolding characterization of `CyclotomicPadicRing.of`. -/
theorem of_def :
    of p =
      algebraMap (CyclotomicInfRing p)
        (AdicCompletion (span {(p : CyclotomicInfRing p)}) (CyclotomicInfRing p)) := by rfl

/-- The canonical `p^k`-th root of unity `ζ_{p^k}` in `CyclotomicPadicRing p`. -/
noncomputable def zeta (k : ℕ) : CyclotomicPadicRing p := of p (CyclotomicInfRing.zeta p k)

/-- Unfolding characterization of `CyclotomicPadicRing.zeta`. -/
theorem zeta_def (k : ℕ) : zeta p k = of p (CyclotomicInfRing.zeta p k) := by rfl

/-- `zeta p (k + 1) ^ p = zeta p k` in `CyclotomicPadicRing p`. -/
@[simp, grind =]
theorem zeta_succ_pow (k : ℕ) : zeta p (k + 1) ^ p = zeta p k := by
  rw [zeta_def, zeta_def, ← map_pow, CyclotomicInfRing.zeta_succ_pow]

/-- `zeta p 0 = 1` in `CyclotomicPadicRing p`. -/
@[simp, grind =]
theorem zeta_zero : zeta p 0 = 1 := by
  rw [zeta_def, CyclotomicInfRing.zeta_zero, map_one]

/-- `zeta p k` is a root of `Φ_{p^k}(X)` in `CyclotomicPadicRing p`. -/
@[simp, grind =]
theorem aeval_cyclotomic_zeta (k : ℕ) :
    Polynomial.aeval (zeta p k) (Polynomial.cyclotomic (p ^ k) ℤ) = 0 := by
  rw [zeta_def]
  change Polynomial.aeval ((of p).toIntAlgHom (CyclotomicInfRing.zeta p k))
      (Polynomial.cyclotomic (p ^ k) ℤ) = 0
  rw [Polynomial.aeval_algHom_apply, CyclotomicInfRing.aeval_cyclotomic_zeta, map_zero]

/-- `CyclotomicPadicRing p` is `(p)`-adically complete and separated. -/
instance instIsAdicComplete :
    IsAdicComplete (span {(p : CyclotomicPadicRing p)}) (CyclotomicPadicRing p) := by
  let I : Ideal (CyclotomicInfRing p) := span {(p : CyclotomicInfRing p)}
  have hfg : I.FG := ⟨{(p : CyclotomicInfRing p)}, by simp [I]⟩
  have hcomp : IsAdicComplete
      (I.map (algebraMap (CyclotomicInfRing p) (AdicCompletion I (CyclotomicInfRing p))))
      (AdicCompletion I (CyclotomicInfRing p)) :=
    (IsAdicComplete.map_algebraMap_iff I _).mpr (AdicCompletion.isAdicComplete hfg)
  have hmap : I.map (algebraMap (CyclotomicInfRing p) (AdicCompletion I (CyclotomicInfRing p))) =
      span {(p : AdicCompletion I (CyclotomicInfRing p))} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact hmap ▸ hcomp

/-- Universal extension of any ring homomorphism `f : CyclotomicInfRing p →+* B` into a
`(p)`-adically complete commutative ring `B` to `CyclotomicPadicRing p →+* B`. -/
noncomputable def extend {B : Type*} [CommRing B] [IsAdicComplete (span {(p : B)}) B]
    (f : CyclotomicInfRing p →+* B) : CyclotomicPadicRing p →+* B :=
  ((AdicCompletion.ofAlgEquiv (span {(p : B)})).symm.toRingHom).comp
    (AdicCompletion.mapₐ f.toIntAlgHom <| by
      rw [span_singleton_le_iff_mem, Ideal.mem_comap]
      change f p ∈ span {(p : B)}
      rw [map_natCast]
      exact mem_span_singleton_self (p : B)).toRingHom

/-- `CyclotomicPadicRing.extend f` extends `f` along `CyclotomicPadicRing.of p`. -/
@[simp, grind =]
theorem extend_of {B : Type*} [CommRing B] [IsAdicComplete (span {(p : B)}) B]
    (f : CyclotomicInfRing p →+* B) (x : CyclotomicInfRing p) :
    extend p f (of p x) = f x := by
  change (AdicCompletion.ofAlgEquiv (span {(p : B)})).symm
      (AdicCompletion.mapₐ f.toIntAlgHom _ (AdicCompletion.of _ _ x)) = f x
  rw [AdicCompletion.mapₐ_of]
  exact (AdicCompletion.ofAlgEquiv (span {(p : B)})).symm_apply_apply (f x)

private lemma adicCompletion_eval_sub_mem {R : Type*} [CommRing R] {I : Ideal R} (hfg : I.FG)
    {n : ℕ} {x : AdicCompletion I R} {r : R}
    (hr : Ideal.Quotient.mk (I ^ n) r = AdicCompletion.evalₐ I n x) :
    x - AdicCompletion.of I R r ∈ (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
  have hker : x - AdicCompletion.of I R r ∈ (AdicCompletion.eval I R n).ker := by
    have hle : I ^ n ≤ I ^ n • (⊤ : Submodule R R) := le_of_eq (by simp)
    rw [LinearMap.mem_ker, map_sub, ← AdicCompletion.factor_evalₐ_eq_eval I x hle,
      ← AdicCompletion.factor_evalₐ_eq_eval I (AdicCompletion.of I R r) hle,
      AdicCompletion.evalₐ_of, ← hr, sub_self]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval hfg, Ideal.smul_top_eq_map,
    Submodule.restrictScalars_mem] at hker
  exact hker

/-- Two ring homomorphisms from `CyclotomicPadicRing p` into a `(p)`-adically Hausdorff ring `B`
coincide iff they agree after precomposition with `CyclotomicPadicRing.of p`. -/
theorem hom_ext {B : Type*} [CommRing B] [IsHausdorff (span {(p : B)}) B]
    {g₁ g₂ : CyclotomicPadicRing p →+* B} (h : g₁.comp (of p) = g₂.comp (of p)) : g₁ = g₂ := by
  let I : Ideal (CyclotomicInfRing p) := span {(p : CyclotomicInfRing p)}
  have hfg : I.FG := ⟨{(p : CyclotomicInfRing p)}, by simp [I]⟩
  refine RingHom.ext fun x ↦ (IsHausdorff.eq_iff_smodEq (I := span {(p : B)})).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  let x' : AdicCompletion I (CyclotomicInfRing p) := x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x')
  have hmem := adicCompletion_eval_sub_mem hfg hr
  have hmap :
      (I ^ n).map (algebraMap (CyclotomicInfRing p) (AdicCompletion I (CyclotomicInfRing p))) =
      span {(p : AdicCompletion I (CyclotomicInfRing p)) ^ n} := by
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  rw [hmap, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  let c' : CyclotomicPadicRing p := c
  have hx : x = of p r + (p : CyclotomicPadicRing p) ^ n * c' := eq_add_of_sub_eq' hc
  refine ⟨g₁ c' - g₂ c', ?_⟩
  have hr_eq : g₁ (of p r) = g₂ (of p r) := RingHom.congr_fun h r
  rw [hx, map_add, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, hr_eq]
  ring

/-- Universal-property equivalence `(CyclotomicPadicRing p →+* B) ≃ (CyclotomicInfRing p →+* B)`
for any `(p)`-adically complete commutative ring `B`. -/
noncomputable def homEquiv (B : Type*) [CommRing B] [IsAdicComplete (span {(p : B)}) B] :
    (CyclotomicPadicRing p →+* B) ≃ (CyclotomicInfRing p →+* B) where
  toFun g := g.comp (of p)
  invFun := extend p
  left_inv g := hom_ext p (RingHom.ext (extend_of p (g.comp (of p))))
  right_inv f := RingHom.ext (extend_of p f)

/-- Evaluating `CyclotomicPadicRing.homEquiv` on `g` gives `g.comp (of p)`. -/
@[simp, grind =]
theorem homEquiv_apply {B : Type*} [CommRing B] [IsAdicComplete (span {(p : B)}) B]
    (g : CyclotomicPadicRing p →+* B) (x : CyclotomicInfRing p) :
    homEquiv p B g x = g (of p x) := by rfl

end CyclotomicPadicRing

/-! ### Part 4: Nontriviality, `p`-Torsion-Freeness, and Integral Perfectoidness of `ℤ_p^{cyc}` -/

section IntegralPerfectoidCyclotomic

private noncomputable def cyclotomicInfAug : CyclotomicInfRing p →+* ZMod p :=
  CyclotomicInfRing.lift p (fun _ ↦ 1) (fun _ ↦ one_pow p) fun m ↦ by
    cases m with
    | zero =>
      rw [pow_zero, Polynomial.cyclotomic_one, map_sub, Polynomial.aeval_X, map_one, sub_self]
    | succ r =>
      rw [Polynomial.aeval_def, Polynomial.eval₂_one_cyclotomic_prime_pow (p := p),
        CharP.cast_eq_zero (ZMod p) p]

private noncomputable def cyclotomicPadicAug : CyclotomicPadicRing p →+* ZMod p :=
  let hspan : span {(p : ZMod p)} = ⊥ := by
    rw [CharP.cast_eq_zero (ZMod p) p, span_singleton_eq_bot]
  let : IsAdicComplete (span {(p : ZMod p)}) (ZMod p) := hspan ▸ inferInstance
  CyclotomicPadicRing.extend p (cyclotomicInfAug p)

/-- The `p`-adic cyclotomic ring `CyclotomicPadicRing p` is nontrivial. -/
instance instNontrivialCyclotomicPadicRing : Nontrivial (CyclotomicPadicRing p) :=
  (cyclotomicPadicAug p).domain_nontrivial

/-- In `CyclotomicPadicRing p`, the prime `p` is not a unit. -/
theorem not_isUnit_natCast_cyclotomicPadicRing : ¬IsUnit (p : CyclotomicPadicRing p) := fun h ↦ by
  have h0 : IsUnit (0 : ZMod p) := by
    simpa only [map_natCast, CharP.cast_eq_zero (ZMod p) p] using h.map (cyclotomicPadicAug p)
  exact not_isUnit_zero h0

/-- `Fact` instance recording `¬IsUnit (p : CyclotomicPadicRing p)`. -/
instance instFactNotIsUnitNatCastCyclotomicPadicRing :
    Fact ¬IsUnit (p : CyclotomicPadicRing p) :=
  ⟨not_isUnit_natCast_cyclotomicPadicRing p⟩

private lemma polynomial_dvd_of_map_zmod_eq_zero {g : ℤ[X]}
    (hg : g.map (Int.castRingHom (ZMod p)) = 0) : C (p : ℤ) ∣ g := by
  refine ⟨∑ i ∈ g.support, monomial i (g.coeff i / (p : ℤ)), ?_⟩
  ext n
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · have h0 : ((g.coeff n : ℤ) : ZMod p) = 0 := by
      simpa only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_zero] using
        congrArg (fun f : (ZMod p)[X] ↦ f.coeff n) hg
    have hdvd : (p : ℤ) ∣ g.coeff n := (ZMod.intCast_zmod_eq_zero_iff_dvd (g.coeff n) p).mp h0
    exact (Int.mul_ediv_cancel' hdvd).symm
  · rw [mul_zero]
    exact (Polynomial.notMem_support_iff.mp hn)

private lemma cyclotomicTowerRing_p_torsionFree (k : ℕ) (x : CyclotomicTowerRing p k)
    (hx : (p : CyclotomicTowerRing p k) * x = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := CyclotomicTowerRing.mk_surjective p k x
  rw [← map_natCast (CyclotomicTowerRing.mk p k), ← map_mul] at hx
  have hmem : (p : ℤ[X]) * f ∈ span {Polynomial.cyclotomic (p ^ k) ℤ} :=
    Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨g, hg⟩ := mem_span_singleton.mp hmem
  have hmap :
      (Polynomial.cyclotomic (p ^ k) (ZMod p)) * (g.map (Int.castRingHom (ZMod p))) = 0 := by
    have h0 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hg
    simp only [Polynomial.map_mul, Polynomial.map_natCast, CharP.cast_eq_zero, zero_mul,
      Polynomial.map_cyclotomic] at h0
    exact h0.symm
  have hcyc_ne : Polynomial.cyclotomic (p ^ k) (ZMod p) ≠ 0 :=
    (Polynomial.cyclotomic.monic (p ^ k) (ZMod p)).ne_zero
  have hg0 : g.map (Int.castRingHom (ZMod p)) = 0 :=
    (mul_eq_zero.mp hmap).resolve_left hcyc_ne
  obtain ⟨h, rfl⟩ := polynomial_dvd_of_map_zmod_eq_zero p hg0
  have hp_ne : (C (p : ℤ) : ℤ[X]) ≠ 0 := by
    rw [ne_eq, Polynomial.C_eq_zero]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hf_eq : f = Polynomial.cyclotomic (p ^ k) ℤ * h := by
    apply mul_left_cancel₀ hp_ne
    calc
      C (p : ℤ) * f = (p : ℤ[X]) * f := by rw [Polynomial.C_eq_natCast]
      _ = Polynomial.cyclotomic (p ^ k) ℤ * (C (p : ℤ) * h) := hg
      _ = C (p : ℤ) * (Polynomial.cyclotomic (p ^ k) ℤ * h) := by ring
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr ⟨h, hf_eq⟩)

private lemma cyclotomicInfRing_p_torsionFree (x : CyclotomicInfRing p)
    (hx : (p : CyclotomicInfRing p) * x = 0) : x = 0 := by
  obtain ⟨k, x₀, rfl⟩ := DirectLimit.exists_eq_mk
    (f := fun _ _ h ↦ cyclotomicTowerMap p h) x
  have h0 : CyclotomicInfRing.ofLevel p k ((p : CyclotomicTowerRing p k) * x₀) =
      CyclotomicInfRing.ofLevel p k 0 := by
    rw [map_mul, map_natCast, map_zero]
    exact hx
  obtain ⟨m, hkm, _, heq⟩ := Quotient.exact h0
  rw [map_mul, map_natCast, map_zero] at heq
  have hx_m : cyclotomicTowerMap p hkm x₀ = 0 := cyclotomicTowerRing_p_torsionFree p m _ heq
  change CyclotomicInfRing.ofLevel p k x₀ = 0
  rw [← CyclotomicInfRing.ofLevel_cyclotomicTowerMap p hkm, hx_m, map_zero]

/-- `CyclotomicPadicRing p` is `p`-torsion-free (`p` is a nonzerodivisor). -/
theorem isSMulRegular_natCast_cyclotomicPadicRing :
    IsSMulRegular (CyclotomicPadicRing p) (p : CyclotomicPadicRing p) := by
  intro x y hxy
  suffices hz : ∀ z : CyclotomicPadicRing p, (p : CyclotomicPadicRing p) * z = 0 → z = 0 by
    exact sub_eq_zero.mp (hz (x - y) (by
      rw [mul_sub, sub_eq_zero]
      exact hxy))
  intro z hz
  let I : Ideal (CyclotomicInfRing p) := span {(p : CyclotomicInfRing p)}
  let z' : AdicCompletion I (CyclotomicInfRing p) := z
  change z' = 0
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1) z')
  have hz' : (p : AdicCompletion I (CyclotomicInfRing p)) * z' = 0 := hz
  have h1 : AdicCompletion.evalₐ I (n + 1) ((p : AdicCompletion I (CyclotomicInfRing p)) * z') =
      0 := by
    rw [hz', map_zero]
  rw [map_mul, map_natCast, ← hr, ← map_natCast (Ideal.Quotient.mk (I ^ (n + 1))), ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have hr_eq : r = (p : CyclotomicInfRing p) ^ n * c := by
    apply sub_eq_zero.mp
    apply cyclotomicInfRing_p_torsionFree p
    rw [mul_sub, hc, ← mul_assoc, ← pow_succ', sub_self]
  rw [map_zero, ← AdicCompletion.factor_evalₐ (Nat.le_succ n) z', ← hr, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨c, hr_eq⟩

private noncomputable def modPCyclotomicPadicToFun :
    ModP (CyclotomicPadicRing p) p →+*
      CyclotomicInfRing p ⧸ span {(p : CyclotomicInfRing p)} :=
  let I : Ideal (CyclotomicInfRing p) := span {(p : CyclotomicInfRing p)}
  Ideal.Quotient.lift (span {(p : CyclotomicPadicRing p)})
    ((Ideal.quotEquivOfEq (pow_one I)).toRingHom.comp (AdicCompletion.evalₐ I 1).toRingHom)
    fun x hx ↦ by
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
      let c' : AdicCompletion I (CyclotomicInfRing p) := c
      change (Ideal.quotEquivOfEq (pow_one I))
          (AdicCompletion.evalₐ I 1 ((p : AdicCompletion I (CyclotomicInfRing p)) * c')) = 0
      rw [map_mul, map_natCast]
      have hp0 : (p : CyclotomicInfRing p ⧸ I ^ 1) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (I ^ 1)), Ideal.Quotient.eq_zero_iff_mem, pow_one]
        exact mem_span_singleton_self _
      rw [hp0, zero_mul, map_zero]

private noncomputable def modPCyclotomicPadicInvFun :
    CyclotomicInfRing p ⧸ span {(p : CyclotomicInfRing p)} →+*
      ModP (CyclotomicPadicRing p) p :=
  Ideal.Quotient.lift (span {(p : CyclotomicInfRing p)})
    ((Ideal.Quotient.mk (span {(p : CyclotomicPadicRing p)})).comp
      (CyclotomicPadicRing.of p)) fun r hr ↦ by
        obtain ⟨c, rfl⟩ := mem_span_singleton.mp hr
        rw [RingHom.comp_apply, map_mul, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (mem_span_singleton_self _)

private noncomputable def modPCyclotomicPadicEquiv :
    ModP (CyclotomicPadicRing p) p ≃+*
      CyclotomicInfRing p ⧸ span {(p : CyclotomicInfRing p)} :=
  let I : Ideal (CyclotomicInfRing p) := span {(p : CyclotomicInfRing p)}
  RingEquiv.ofRingHom (modPCyclotomicPadicToFun p) (modPCyclotomicPadicInvFun p)
    (RingHom.ext fun z ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      change (Ideal.quotEquivOfEq (pow_one I))
        (AdicCompletion.evalₐ I 1 (AdicCompletion.of I (CyclotomicInfRing p) r)) = _
      rw [AdicCompletion.evalₐ_of, Ideal.quotEquivOfEq_mk]
      rfl)
    (RingHom.ext fun z ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hfg : I.FG := ⟨{(p : CyclotomicInfRing p)}, by simp [I]⟩
      let x' : AdicCompletion I (CyclotomicInfRing p) := x
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 x')
      have hmem := CyclotomicPadicRing.adicCompletion_eval_sub_mem hfg hr
      rw [pow_one] at hmem
      have hmap :
          I.map (algebraMap (CyclotomicInfRing p) (AdicCompletion I (CyclotomicInfRing p))) =
            span {(p : AdicCompletion I (CyclotomicInfRing p))} := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast]
      rw [hmap, Ideal.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      let c' : CyclotomicPadicRing p := c
      have hx : x = CyclotomicPadicRing.of p r + (p : CyclotomicPadicRing p) * c' :=
        eq_add_of_sub_eq' hc
      have hto : modPCyclotomicPadicToFun p
          (Ideal.Quotient.mk (span {(p : CyclotomicPadicRing p)}) x) =
          Ideal.Quotient.mk I r := by
        change (Ideal.quotEquivOfEq (pow_one I)) (AdicCompletion.evalₐ I 1 x') = _
        rw [← hr, Ideal.quotEquivOfEq_mk]
      change modPCyclotomicPadicInvFun p
          (modPCyclotomicPadicToFun p (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x
      rw [hto]
      change Ideal.Quotient.mk (span {(p : CyclotomicPadicRing p)}) (CyclotomicPadicRing.of p r) =
        Ideal.Quotient.mk (span {(p : CyclotomicPadicRing p)}) x
      apply Ideal.Quotient.eq.mpr
      rw [hx]
      exact neg_mem_iff.mp (by
        have hsub : -(CyclotomicPadicRing.of p r -
            (CyclotomicPadicRing.of p r + (p : CyclotomicPadicRing p) * c')) =
            (p : CyclotomicPadicRing p) * c' := by ring
        rw [hsub]
        exact Ideal.mul_mem_right _ _ (mem_span_singleton_self _)))

private lemma modPCyclotomicPadicEquiv_mk_of (r : CyclotomicInfRing p) :
    modPCyclotomicPadicEquiv p
        (Ideal.Quotient.mk (span {(p : CyclotomicPadicRing p)}) (CyclotomicPadicRing.of p r)) =
      Ideal.Quotient.mk (span {(p : CyclotomicInfRing p)}) r := by
  let I : Ideal (CyclotomicInfRing p) := span {(p : CyclotomicInfRing p)}
  change modPCyclotomicPadicToFun p
      (Ideal.Quotient.mk (span {(p : CyclotomicPadicRing p)}) (CyclotomicPadicRing.of p r)) = _
  change (Ideal.quotEquivOfEq (pow_one I))
      (AdicCompletion.evalₐ I 1 (AdicCompletion.of I (CyclotomicInfRing p) r)) = _
  rw [AdicCompletion.evalₐ_of, Ideal.quotEquivOfEq_mk]

private lemma nontrivial_cyclotomicInf_modP :
    Nontrivial (CyclotomicInfRing p ⧸ span {(p : CyclotomicInfRing p)}) := by
  have hker : span {(p : CyclotomicInfRing p)} ≤ RingHom.ker (cyclotomicInfAug p) := by
    rw [span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero (ZMod p) p]
  exact (Ideal.Quotient.lift (span {(p : CyclotomicInfRing p)}) (cyclotomicInfAug p) fun _ h ↦
    hker h).domain_nontrivial

private lemma frobenius_surjective_modP_cyclotomicInf :
    Function.Surjective (fun x : CyclotomicInfRing p ⧸ span {(p : CyclotomicInfRing p)} ↦
      x ^ p) := by
  have hchar : CharP (CyclotomicInfRing p ⧸ span {(p : CyclotomicInfRing p)}) p := by
    have : Nontrivial (CyclotomicInfRing p ⧸ span {(p : CyclotomicInfRing p)}) :=
      nontrivial_cyclotomicInf_modP p
    refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  intro z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨k, x, rfl⟩ := DirectLimit.exists_eq_mk
    (f := fun _ _ h ↦ cyclotomicTowerMap p h) r
  obtain ⟨P, rfl⟩ := CyclotomicTowerRing.mk_surjective p k x
  change ∃ y, y ^ p = Ideal.Quotient.mk (span {(p : CyclotomicInfRing p)})
    (CyclotomicInfRing.ofLevel p k (CyclotomicTowerRing.mk p k P))
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    obtain ⟨y₁, hy₁⟩ := h₁
    obtain ⟨y₂, hy₂⟩ := h₂
    refine ⟨y₁ + y₂, ?_⟩
    rw [add_pow_char, hy₁, hy₂, map_add, map_add, map_add]
  | monomial n a =>
    refine ⟨Ideal.Quotient.mk (span {(p : CyclotomicInfRing p)})
        ((a : CyclotomicInfRing p) * CyclotomicInfRing.zeta p (k + 1) ^ n), ?_⟩
    rw [← map_pow, mul_pow, ← pow_mul, mul_comm n p, pow_mul, CyclotomicInfRing.zeta_succ_pow]
    have ha : Ideal.Quotient.mk (span {(p : CyclotomicInfRing p)}) ((a : CyclotomicInfRing p) ^ p) =
        Ideal.Quotient.mk (span {(p : CyclotomicInfRing p)}) (a : CyclotomicInfRing p) := by
      have hzp : ((a : ZMod p) ^ p) = (a : ZMod p) := ZMod.pow_card (a : ZMod p)
      have hdvd : (p : ℤ) ∣ a ^ p - a := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, hzp, sub_self]
      obtain ⟨c, hc⟩ := hdvd
      apply Ideal.Quotient.eq.mpr
      rw [mem_span_singleton]
      refine ⟨(c : CyclotomicInfRing p), ?_⟩
      have hc' : ((a ^ p - a : ℤ) : CyclotomicInfRing p) = ((p * c : ℤ) : CyclotomicInfRing p) :=
        congrArg Int.cast hc
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast] using hc'
    rw [map_mul, ha, ← map_mul]
    congr 1
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    have hC : CyclotomicTowerRing.mk p k (C a) = (a : CyclotomicTowerRing p k) := by
      change CyclotomicTowerRing.mk p k (Int.cast a) = _
      rw [map_intCast]
    rw [hC, map_intCast]
    rfl

private lemma frobenius_surjective_modP_cyclotomicPadic :
    Function.Surjective (fun x : ModP (CyclotomicPadicRing p) p ↦ x ^ p) := fun x ↦ by
  obtain ⟨y, hy⟩ := frobenius_surjective_modP_cyclotomicInf p (modPCyclotomicPadicEquiv p x)
  dsimp only at hy
  refine ⟨(modPCyclotomicPadicEquiv p).symm y, ?_⟩
  apply (modPCyclotomicPadicEquiv p).injective
  rw [map_pow, RingEquiv.apply_symm_apply, hy]

private lemma perfection_dvd_of_coeff_zero_eq_zero {R : Type*} [CommRing R] [CharP R p]
    {a : Perfection R p}
    (h1 : ∀ n (u : R), u ^ p ^ (n + 1) = 0 → Perfection.coeff R p (n + 1) a ∣ u)
    (h2 : ∀ n (u : R), Perfection.coeff R p (n + 1) a * u = 0 → u ^ p = 0)
    {x : Perfection R p} (hx0 : Perfection.coeff R p 0 x = 0) : a ∣ x := by
  have hpow (n : ℕ) : (Perfection.coeff R p (n + 1) x) ^ p ^ (n + 1) = 0 := by
    rw [← hx0]
    exact Perfection.coeffMonoidHom_pow_p_pow_self x (n + 1)
  have hex (n : ℕ) : ∃ q : R, Perfection.coeff R p (n + 1) x =
      Perfection.coeff R p (n + 1) a * q := h1 n _ (hpow n)
  choose q hq using hex
  let y : Perfection R p := ⟨fun n ↦ q n ^ p, fun n ↦ by
    have hmul : Perfection.coeff R p (n + 1) a * (q (n + 1) ^ p - q n) = 0 := by
      have ha_step : Perfection.coeff R p (n + 2) a ^ p = Perfection.coeff R p (n + 1) a :=
        Perfection.coeff_pow_p' a (n + 1)
      have hx_step : Perfection.coeff R p (n + 2) x ^ p = Perfection.coeff R p (n + 1) x :=
        Perfection.coeff_pow_p' x (n + 1)
      calc
        Perfection.coeff R p (n + 1) a * (q (n + 1) ^ p - q n)
            = Perfection.coeff R p (n + 2) a ^ p * q (n + 1) ^ p -
                Perfection.coeff R p (n + 1) a * q n := by rw [mul_sub, ha_step]
        _ = (Perfection.coeff R p (n + 2) a * q (n + 1)) ^ p -
              Perfection.coeff R p (n + 1) x := by rw [← mul_pow, ← hq n]
        _ = Perfection.coeff R p (n + 2) x ^ p - Perfection.coeff R p (n + 1) x := by
            rw [← hq (n + 1)]
        _ = 0 := by rw [hx_step, sub_self]
    have hsub := h2 n _ hmul
    rw [sub_pow_char] at hsub
    exact sub_eq_zero.mp hsub⟩
  refine ⟨y, Perfection.ext fun n ↦ ?_⟩
  rw [map_mul]
  change Perfection.coeff R p n x = Perfection.coeff R p n a * q n ^ p
  rw [← Perfection.coeff_pow_p' a n, ← mul_pow, ← hq n, Perfection.coeff_pow_p' x n]

private lemma X_pow_dvd_of_pow_dvd {K : Type*} [Field K] {f : K[X]} {m d : ℕ} (hd : 0 < d)
    (h : (X : K[X]) ^ (m * d) ∣ f ^ d) : (X : K[X]) ^ m ∣ f := by
  by_cases hf : f = 0
  · rw [hf]; exact dvd_zero _
  · obtain ⟨g, hfg, hndvd⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 0
    simp only [map_zero, sub_zero] at hfg hndvd
    set r := f.rootMultiplicity 0
    suffices hmr : m ≤ r by
      exact (pow_dvd_pow X hmr).trans ⟨g, hfg⟩
    by_contra hlt
    push Not at hlt
    have hle : r * d + 1 ≤ m * d := by nlinarith
    have hdvd1 : (X : K[X]) ^ (r * d + 1) ∣ X ^ (r * d) * g ^ d := by
      have hfd : f ^ d = X ^ (r * d) * g ^ d := by rw [hfg, mul_pow, ← pow_mul]
      exact (pow_dvd_pow X hle).trans (hfd ▸ h)
    rw [pow_succ] at hdvd1
    have hX_ne : (X : K[X]) ^ (r * d) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hXg : (X : K[X]) ∣ g ^ d := (mul_dvd_mul_iff_left hX_ne).mp hdvd1
    have h0 : (g ^ d).coeff 0 = 0 := Polynomial.X_dvd_iff.mp hXg
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero] at h0
    exact hndvd (Polynomial.X_dvd_iff.mpr ((pow_eq_zero_iff hd.ne').mp h0))

private lemma tower_modP_ker_iff (m : ℕ) (hm : 1 ≤ m) (f : ℤ[X]) :
    CyclotomicTowerRing.mk p m f ∈ span {(p : CyclotomicTowerRing p m)} ↔
      (X : (ZMod p)[X]) ^ ((p - 1) * p ^ (m - 1)) ∣
        (f.map (Int.castRingHom (ZMod p))).comp (X + 1) := by
  have hcyc_zmod : Polynomial.cyclotomic (p ^ m) (ZMod p) =
      (X - 1 : (ZMod p)[X]) ^ ((p - 1) * p ^ (m - 1)) := by
    have h1 : Polynomial.cyclotomic (p ^ m * 1) (ZMod p) =
        Polynomial.cyclotomic 1 (ZMod p) ^ (p ^ m - p ^ (m - 1)) :=
      Polynomial.cyclotomic_mul_prime_pow_eq (ZMod p)
        (Nat.Prime.not_dvd_one hp.out) (by omega : 0 < m)
    rw [mul_one, Polynomial.cyclotomic_one] at h1
    rw [h1]
    congr 1
    have hpm : p ^ m = p * p ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    rw [hpm, Nat.mul_sub_right_distrib, one_mul]
  have hcomp_iff : ∀ P : (ZMod p)[X],
      (X - 1 : (ZMod p)[X]) ^ ((p - 1) * p ^ (m - 1)) ∣ P ↔
        (X : (ZMod p)[X]) ^ ((p - 1) * p ^ (m - 1)) ∣ P.comp (X + 1) := fun P ↦ by
    constructor
    · rintro ⟨Q, rfl⟩
      refine ⟨Q.comp (X + 1), ?_⟩
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.one_comp, add_sub_cancel_right]
    · rintro ⟨Q, hQ⟩
      refine ⟨Q.comp (X - 1), ?_⟩
      have hQ' := congrArg (fun R : (ZMod p)[X] ↦ R.comp (X - 1)) hQ
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
        sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp] at hQ'
      exact hQ'
  rw [← hcomp_iff, ← hcyc_zmod]
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hf
    obtain ⟨g, rfl⟩ := CyclotomicTowerRing.mk_surjective p m c
    rw [← map_natCast (CyclotomicTowerRing.mk p m), ← map_mul] at hc
    have hsub : f - (p : ℤ[X]) * g ∈ span {Polynomial.cyclotomic (p ^ m) ℤ} :=
      Ideal.Quotient.eq.mp hc
    obtain ⟨h, hh⟩ := mem_span_singleton.mp hsub
    refine ⟨h.map (Int.castRingHom (ZMod p)), ?_⟩
    have hm' := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hh
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, CharP.cast_eq_zero,
      zero_mul, sub_zero, Polynomial.map_cyclotomic] at hm'
    exact hm'
  · rintro ⟨Q, hQ⟩
    have hsurj : Function.Surjective (Polynomial.map (Int.castRingHom (ZMod p))) :=
      Polynomial.map_surjective _ (ZMod.intCast_surjective)
    obtain ⟨h, hh⟩ := hsurj Q
    have h0 : (f - Polynomial.cyclotomic (p ^ m) ℤ * h).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_cyclotomic, hh, hQ, sub_self]
    obtain ⟨g, hg⟩ := polynomial_dvd_of_map_zmod_eq_zero p h0
    rw [mem_span_singleton]
    refine ⟨CyclotomicTowerRing.mk p m g, ?_⟩
    rw [← map_natCast (CyclotomicTowerRing.mk p m), ← map_mul]
    apply Ideal.Quotient.eq.mpr
    rw [mem_span_singleton]
    refine ⟨h, ?_⟩
    have hf' : f - (p : ℤ[X]) * g = Polynomial.cyclotomic (p ^ m) ℤ * h := by
      have hg' : f - Polynomial.cyclotomic (p ^ m) ℤ * h = (p : ℤ[X]) * g := by
        simpa only [Polynomial.C_eq_natCast] using hg
      linear_combination hg'
    exact hf'

private lemma lift_to_common_level_modP (n : ℕ) (r : CyclotomicInfRing p) :
    ∃ (m : ℕ) (_ : n + 2 ≤ m) (f : ℤ[X]),
      r = CyclotomicInfRing.ofLevel p m (CyclotomicTowerRing.mk p m f) := by
  obtain ⟨k, x, rfl⟩ := DirectLimit.exists_eq_mk
    (f := fun _ _ h ↦ cyclotomicTowerMap p h) r
  let m := max k (n + 2)
  have hkm : k ≤ m := le_max_left _ _
  have hm : n + 2 ≤ m := le_max_right _ _
  obtain ⟨f, hf⟩ := CyclotomicTowerRing.mk_surjective p m (cyclotomicTowerMap p hkm x)
  refine ⟨m, hm, f, ?_⟩
  change CyclotomicInfRing.ofLevel p k x = _
  rw [← CyclotomicInfRing.ofLevel_cyclotomicTowerMap p hkm, ← hf]

private lemma cyclotomicInf_modP_mem_iff_exists_level (m₀ : ℕ) (x : CyclotomicTowerRing p m₀)
    (hx : CyclotomicInfRing.ofLevel p m₀ x ∈ span {(p : CyclotomicInfRing p)}) :
    ∃ (m : ℕ) (hm : m₀ ≤ m),
      cyclotomicTowerMap p hm x ∈ span {(p : CyclotomicTowerRing p m)} := by
  obtain ⟨w, hw⟩ := mem_span_singleton.mp hx
  obtain ⟨k, w₀, rfl⟩ := DirectLimit.exists_eq_mk
    (f := fun _ _ h ↦ cyclotomicTowerMap p h) w
  let l := max m₀ k
  have hml : m₀ ≤ l := le_max_left _ _
  have hkl : k ≤ l := le_max_right _ _
  have heq_inf : CyclotomicInfRing.ofLevel p l (cyclotomicTowerMap p hml x) =
      CyclotomicInfRing.ofLevel p l
        ((p : CyclotomicTowerRing p l) * cyclotomicTowerMap p hkl w₀) := by
    rw [CyclotomicInfRing.ofLevel_cyclotomicTowerMap, map_mul, map_natCast,
      CyclotomicInfRing.ofLevel_cyclotomicTowerMap]
    exact hw
  obtain ⟨m, hlm, _, heq⟩ := Quotient.exact heq_inf
  refine ⟨m, hml.trans hlm, ?_⟩
  rw [map_mul, map_natCast] at heq
  rw [← cyclotomicTowerMap_comp p hml hlm]
  exact mem_span_singleton.mpr ⟨_, heq⟩

private lemma zeta_sub_one_comp_image (m n : ℕ) :
    (((X ^ p ^ (m - (n + 2)) - 1 : ℤ[X]) ^ (p - 1)).map (Int.castRingHom (ZMod p))).comp (X + 1) =
      (X : (ZMod p)[X]) ^ ((p - 1) * p ^ (m - (n + 2))) := by
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
  have hpow : ((X + 1 : (ZMod p)[X]) ^ p ^ (m - (n + 2))) =
      X ^ p ^ (m - (n + 2)) + 1 := by
    rw [add_pow_char_pow, one_pow]
  rw [hpow, add_sub_cancel_right, ← pow_mul, mul_comm]

private lemma cyclotomicInf_modP_H1 (n : ℕ)
    (u : CyclotomicInfRing p ⧸ span {(p : CyclotomicInfRing p)})
    (hu : u ^ p ^ (n + 1) = 0) :
    Ideal.Quotient.mk (span {(p : CyclotomicInfRing p)})
        ((CyclotomicInfRing.zeta p (n + 2) - 1) ^ (p - 1)) ∣ u := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨m₀, hm₀, f₀, rfl⟩ := lift_to_common_level_modP p n r
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, ← map_pow] at hu
  obtain ⟨m, hle, hmem⟩ := cyclotomicInf_modP_mem_iff_exists_level p m₀ _ hu
  have hm : n + 2 ≤ m := hm₀.trans hle
  obtain ⟨f, hf⟩ := CyclotomicTowerRing.mk_surjective p m
    (cyclotomicTowerMap p hle (CyclotomicTowerRing.mk p m₀ f₀))
  rw [map_pow, ← hf, ← map_pow] at hmem
  have hdvd : (X : (ZMod p)[X]) ^ ((p - 1) * p ^ (m - 1)) ∣
      ((f.map (Int.castRingHom (ZMod p))).comp (X + 1)) ^ p ^ (n + 1) := by
    have h1 := (tower_modP_ker_iff p m (by omega) (f ^ p ^ (n + 1))).mp hmem
    simpa only [Polynomial.map_pow, Polynomial.pow_comp] using h1
  have hexp : (p - 1) * p ^ (m - 1) = ((p - 1) * p ^ (m - (n + 2))) * p ^ (n + 1) := by
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  rw [hexp] at hdvd
  have hdiv := X_pow_dvd_of_pow_dvd (pow_pos hp.out.pos (n + 1)) hdvd
  obtain ⟨Q, hQ⟩ := hdiv
  obtain ⟨q_int, hq_int⟩ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective (Q.comp (X - 1))
  let g_int : ℤ[X] := (X ^ p ^ (m - (n + 2)) - 1) ^ (p - 1)
  have hdiff : CyclotomicTowerRing.mk p m (f - g_int * q_int) ∈
      span {(p : CyclotomicTowerRing p m)} := by
    rw [tower_modP_ker_iff p m (by omega)]
    have hcomp_q : (q_int.map (Int.castRingHom (ZMod p))).comp (X + 1) = Q := by
      rw [hq_int, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.one_comp, add_sub_cancel_right, Polynomial.comp_X]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.sub_comp, Polynomial.mul_comp,
      zeta_sub_one_comp_image p m n, hcomp_q, ← hQ, sub_self]
    exact dvd_zero _
  refine ⟨Ideal.Quotient.mk (span {(p : CyclotomicInfRing p)})
      (CyclotomicInfRing.ofLevel p m (CyclotomicTowerRing.mk p m q_int)), ?_⟩
  rw [← map_mul]
  apply Ideal.Quotient.eq.mpr
  have hzeta_img : CyclotomicInfRing.zeta p (n + 2) =
      CyclotomicInfRing.ofLevel p m (CyclotomicTowerRing.mk p m (X ^ p ^ (m - (n + 2)))) := by
    rw [← CyclotomicInfRing.zeta_pow_sub p hm, CyclotomicInfRing.zeta_def, ← map_pow,
      CyclotomicTowerRing.zeta_def, ← map_pow]
  have hleft : (CyclotomicInfRing.ofLevel p m₀ (CyclotomicTowerRing.mk p m₀ f₀)) -
      (CyclotomicInfRing.zeta p (n + 2) - 1) ^ (p - 1) *
        CyclotomicInfRing.ofLevel p m (CyclotomicTowerRing.mk p m q_int) =
      CyclotomicInfRing.ofLevel p m (CyclotomicTowerRing.mk p m (f - g_int * q_int)) := by
    rw [← CyclotomicInfRing.ofLevel_cyclotomicTowerMap p hle, ← hf, hzeta_img]
    simp only [g_int, map_sub, map_mul, map_pow, map_one]
  rw [hleft]
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hdiff
  exact mem_span_singleton.mpr ⟨CyclotomicInfRing.ofLevel p m c, by
    rw [hc, map_mul, map_natCast]⟩

private lemma cyclotomicInf_modP_H2 (n : ℕ)
    (u : CyclotomicInfRing p ⧸ span {(p : CyclotomicInfRing p)})
    (hu : Ideal.Quotient.mk (span {(p : CyclotomicInfRing p)})
        ((CyclotomicInfRing.zeta p (n + 2) - 1) ^ (p - 1)) * u = 0) :
    u ^ p = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨m₀, hm₀, f₀, rfl⟩ := lift_to_common_level_modP p n r
  let g₀ : ℤ[X] := (X ^ p ^ (m₀ - (n + 2)) - 1) ^ (p - 1)
  have hzeta₀ : CyclotomicInfRing.zeta p (n + 2) =
      CyclotomicInfRing.ofLevel p m₀ (CyclotomicTowerRing.mk p m₀ (X ^ p ^ (m₀ - (n + 2)))) := by
    rw [← CyclotomicInfRing.zeta_pow_sub p hm₀, CyclotomicInfRing.zeta_def, ← map_pow,
      CyclotomicTowerRing.zeta_def, ← map_pow]
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hu
  have hu' : CyclotomicInfRing.ofLevel p m₀ (CyclotomicTowerRing.mk p m₀ (g₀ * f₀)) ∈
      span {(p : CyclotomicInfRing p)} := by
    simpa only [g₀, hzeta₀, map_mul, map_pow, map_sub, map_one] using hu
  obtain ⟨m, hle, hmem⟩ := cyclotomicInf_modP_mem_iff_exists_level p m₀ _ hu'
  have hm : n + 2 ≤ m := hm₀.trans hle
  obtain ⟨f, hf⟩ := CyclotomicTowerRing.mk_surjective p m
    (cyclotomicTowerMap p hle (CyclotomicTowerRing.mk p m₀ f₀))
  have hg_img : cyclotomicTowerMap p hle (CyclotomicTowerRing.mk p m₀ g₀) =
      CyclotomicTowerRing.mk p m ((X ^ p ^ (m - (n + 2)) - 1) ^ (p - 1)) := by
    simp only [g₀, map_pow, map_sub, map_one, ← CyclotomicTowerRing.zeta_def,
      cyclotomicTowerMap_zeta, ← pow_mul, ← pow_add]
    congr 3
    rw [show m - m₀ + (m₀ - (n + 2)) = m - (n + 2) by omega]
  rw [map_mul, map_mul, hg_img, ← hf, ← map_mul] at hmem
  have hdvd := (tower_modP_ker_iff p m (by omega) _).mp hmem
  rw [Polynomial.map_mul, Polynomial.mul_comp, zeta_sub_one_comp_image p m n] at hdvd
  set P := (f.map (Int.castRingHom (ZMod p))).comp (X + 1)
  set a := (p - 1) * p ^ (m - (n + 2))
  set b := (p - 1) * p ^ (m - 1)
  have hab : a ≤ b := Nat.mul_le_mul_left (p - 1)
    (Nat.pow_le_pow_right hp.out.pos (by omega))
  have hdiv : (X : (ZMod p)[X]) ^ (b - a) ∣ P := by
    have hX_ne : (X : (ZMod p)[X]) ^ a ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    rw [← Nat.add_sub_of_le hab, pow_add] at hdvd
    exact (mul_dvd_mul_iff_left hX_ne).mp hdvd
  have hpow_dvd : (X : (ZMod p)[X]) ^ (p * (b - a)) ∣ P ^ p := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hdiv p
  have hineq : b ≤ p * (b - a) := by
    have hb_eq : b = a * p ^ (n + 1) := by
      simp only [a, b, mul_assoc, ← pow_add]
      congr 2
      omega
    have hba : b - a = a * (p ^ (n + 1) - 1) := by
      rw [hb_eq, Nat.mul_sub_left_distrib, mul_one]
    have hp2 : 2 ≤ p := hp.out.two_le
    have hpn : 2 ≤ p ^ (n + 1) := by
      calc
        2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (n + 1) := Nat.pow_le_pow_right hp.out.pos (Nat.succ_pos n)
    have hstep : p ^ (n + 1) ≤ p * (p ^ (n + 1) - 1) :=
      (by omega : p ^ (n + 1) ≤ 2 * (p ^ (n + 1) - 1)).trans (Nat.mul_le_mul_right _ hp2)
    calc
      b = a * p ^ (n + 1) := hb_eq
      _ ≤ a * (p * (p ^ (n + 1) - 1)) := Nat.mul_le_mul_left a hstep
      _ = p * (b - a) := by rw [hba]; ring
  have hmem_p : CyclotomicTowerRing.mk p m (f ^ p) ∈ span {(p : CyclotomicTowerRing p m)} := by
    rw [tower_modP_ker_iff p m (by omega)]
    simpa only [Polynomial.map_pow, Polynomial.pow_comp] using
      (pow_dvd_pow X hineq).trans hpow_dvd
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem,
    ← CyclotomicInfRing.ofLevel_cyclotomicTowerMap p hle, ← hf, ← map_pow, ← map_pow]
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hmem_p
  exact mem_span_singleton.mpr ⟨CyclotomicInfRing.ofLevel p m c, by
    rw [hc, map_mul, map_natCast]⟩

private lemma sum_range_prime_eq_sub_one_pow {S : Type*} [CommRing S] [CharP S p] (x : S) :
    ∑ i ∈ Finset.range p, x ^ i = (x - 1) ^ (p - 1) := by
  have hcyc : Polynomial.cyclotomic p (ZMod p) = (X - 1 : (ZMod p)[X]) ^ (p - 1) := by
    have h1 := Polynomial.cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod p)
      (Nat.Prime.not_dvd_one hp.out)
    rwa [one_mul, Polynomial.cyclotomic_one] at h1
  let : Algebra (ZMod p) S := (ZMod.castHom (dvd_refl p) S).toAlgebra
  have hev := congrArg (Polynomial.aeval x) hcyc
  rw [Polynomial.cyclotomic_prime, map_sum, map_pow, map_sub, Polynomial.aeval_X, map_one] at hev
  simpa only [map_pow, Polynomial.aeval_X] using hev

private noncomputable def cyclotomicPadicEps : PreTilt (CyclotomicPadicRing p) p :=
  ⟨fun k ↦ Ideal.Quotient.mk (span {(p : CyclotomicPadicRing p)})
      (CyclotomicPadicRing.zeta p (k + 1)), fun k ↦ by
    rw [← map_pow, CyclotomicPadicRing.zeta_succ_pow]⟩

private noncomputable def cyclotomicPadicXi :
    WittVector p (PreTilt (CyclotomicPadicRing p) p) :=
  ∑ i ∈ Finset.range p, (WittVector.teichmuller p (cyclotomicPadicEps p)) ^ i

private lemma cyclotomicPadic_modP_map_injective
    (hξ_dist : (cyclotomicPadicXi p).IsDistinguished)
    (hξ_ker : WittVector.fontaineTheta (CyclotomicPadicRing p) p (cyclotomicPadicXi p) = 0)
    (hξ_coeff0 : (cyclotomicPadicXi p).coeff 0 = (cyclotomicPadicEps p - 1) ^ (p - 1)) :
    let A := CyclotomicPadicRing p
    let ξ := cyclotomicPadicXi p
    let φ : WittVector p (PreTilt A p) ⧸ span {ξ} →+* A :=
      Ideal.Quotient.lift (span {ξ}) (WittVector.fontaineTheta A p) fun _ hw ↦ by
        obtain ⟨c, rfl⟩ := mem_span_singleton.mp hw
        rw [map_mul, hξ_ker, zero_mul]
    Function.Injective (ModP.map p φ) := by
  let A := CyclotomicPadicRing p
  let qA := Ideal.Quotient.mk (span {(p : A)})
  let t : PreTilt A p := cyclotomicPadicEps p - 1
  let ξ := cyclotomicPadicXi p
  let φ : WittVector p (PreTilt A p) ⧸ span {ξ} →+* A :=
    Ideal.Quotient.lift (span {ξ}) (WittVector.fontaineTheta A p) fun _ hw ↦ by
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hw
      rw [map_mul, hξ_ker, zero_mul]
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h0 : PreTilt.coeff 0 (w.coeff 0) = 0 := by
    rw [ModP.map_mk] at hz
    have hφw : φ (Ideal.Quotient.mk (span {ξ}) w) = WittVector.fontaineTheta A p w := rfl
    rw [hφw, WittVector.mk_fontaineTheta] at hz
    exact hz
  have hdvd : t ^ (p - 1) ∣ w.coeff 0 := by
    refine perfection_dvd_of_coeff_zero_eq_zero p ?_ ?_ h0
    · intro n u hu
      have hu' : (modPCyclotomicPadicEquiv p u) ^ p ^ (n + 1) = 0 := by
        rw [← map_pow, hu, map_zero]
      obtain ⟨v, hv⟩ := cyclotomicInf_modP_H1 p n (modPCyclotomicPadicEquiv p u) hu'
      refine ⟨(modPCyclotomicPadicEquiv p).symm v, ?_⟩
      apply (modPCyclotomicPadicEquiv p).injective
      rw [map_mul, RingEquiv.apply_symm_apply, hv]; congr 1
    · intro n u hu
      apply (modPCyclotomicPadicEquiv p).injective
      rw [map_pow, map_zero]
      refine cyclotomicInf_modP_H2 p n (modPCyclotomicPadicEquiv p u) ?_
      have hmu := congrArg (modPCyclotomicPadicEquiv p) hu
      rw [map_mul, map_zero] at hmu
      have ht_img :
          modPCyclotomicPadicEquiv p (Perfection.coeff (ModP A p) p (n + 1) (t ^ (p - 1))) =
            Ideal.Quotient.mk (span {(p : CyclotomicInfRing p)})
              ((CyclotomicInfRing.zeta p (n + 2) - 1) ^ (p - 1)) := by
        rw [← PreTilt.coeff_def, map_pow, map_sub, map_one]
        change modPCyclotomicPadicEquiv p
            ((qA (CyclotomicPadicRing.zeta p (n + 2)) - 1) ^ (p - 1)) = _
        rw [← map_one qA, ← map_sub, ← map_pow, CyclotomicPadicRing.zeta_def,
          ← map_one (CyclotomicPadicRing.of p), ← map_sub, ← map_pow,
          modPCyclotomicPadicEquiv_mk_of]
      rwa [ht_img] at hmu
  apply hξ_dist.modPQuotientEquiv.injective
  rw [map_zero, hξ_dist.modPQuotientEquiv_mk_mk, Ideal.Quotient.eq_zero_iff_mem,
    mem_span_singleton, hξ_coeff0]
  exact hdvd

/-- **Integral perfectoidness of `ℤ_p^{cyc}`**: for every prime `p`, the `p`-adic cyclotomic ring
`CyclotomicPadicRing p` is an integral perfectoid ring at `p`. -/
instance instIsIntegralPerfectoidCyclotomicPadicRing :
    IsIntegralPerfectoid p (CyclotomicPadicRing p) := by
  let A := CyclotomicPadicRing p
  let qA := Ideal.Quotient.mk (span {(p : A)})
  let ε' := cyclotomicPadicEps p
  have hε'_untilt : ε'.untilt = CyclotomicPadicRing.zeta p 1 := by
    refine Perfection.teichmuller_spec (p := p) (I := span {(p : A)}) fun n ↦ ?_
    refine ⟨CyclotomicPadicRing.zeta p (n + 1), rfl, ?_⟩
    have hpow : CyclotomicPadicRing.zeta p (n + 1) ^ p ^ n = CyclotomicPadicRing.zeta p 1 := by
      rw [CyclotomicPadicRing.zeta_def, CyclotomicPadicRing.zeta_def, ← map_pow]
      congr 1
      have h := CyclotomicInfRing.zeta_pow_sub p (m := 1) (k := n + 1) (by omega)
      simpa only [Nat.add_sub_cancel] using h
    rw [hpow]
  let t : PreTilt A p := ε' - 1
  have ht0_pow : PreTilt.coeff 0 t ^ (p - 1) = 0 := by
    apply (modPCyclotomicPadicEquiv p).injective
    rw [map_zero, map_pow]
    have hcoeff : PreTilt.coeff 0 t = qA (CyclotomicPadicRing.zeta p 1 - 1) := by
      rw [map_sub, map_one]; rfl
    rw [hcoeff, CyclotomicPadicRing.zeta_def, ← map_one (CyclotomicPadicRing.of p), ← map_sub,
      modPCyclotomicPadicEquiv_mk_of, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    have hmem1 : CyclotomicTowerRing.mk p 1 ((X - 1 : ℤ[X]) ^ (p - 1)) ∈
        span {(p : CyclotomicTowerRing p 1)} := by
      rw [tower_modP_ker_iff p 1 le_rfl]
      simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_one, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_right, dvd_refl]
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hmem1
    refine mem_span_singleton.mpr ⟨CyclotomicInfRing.ofLevel p 1 c, ?_⟩
    have h1 := congrArg (CyclotomicInfRing.ofLevel p 1) hc
    simpa only [map_pow, map_sub, map_one, map_mul, map_natCast, CyclotomicInfRing.zeta_def,
      CyclotomicTowerRing.zeta_def] using h1
  have ht_comp : IsAdicComplete (span {t}) (PreTilt A p) :=
    PreTilt.isAdicComplete_of_coeff_zero_pow_eq_zero
      (Nat.sub_ne_zero_of_lt hp.out.one_lt) ht0_pow
  let ξ := cyclotomicPadicXi p
  have hξ_coeff0 : ξ.coeff 0 = t ^ (p - 1) := by
    change WittVector.constantCoeff ξ = t ^ (p - 1)
    dsimp only [ξ, cyclotomicPadicXi]
    rw [map_sum]
    simp only [map_pow, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    exact sum_range_prime_eq_sub_one_pow p ε'
  have hξ_rad : ξ.coeff 0 ∈ (span {t}).radical := by
    refine ⟨1, ?_⟩
    rw [pow_one, hξ_coeff0]
    exact (span {t}).pow_mem_of_mem (mem_span_singleton_self t) (p - 1)
      (Nat.sub_pos_of_lt hp.out.one_lt)
  have hξ_dist : ξ.IsDistinguished := by
    rw [WittVector.isDistinguished_iff]
    let qt := Ideal.Quotient.mk (span {t})
    have hqt_eps : qt ε' = 1 := Ideal.Quotient.eq.mpr (mem_span_singleton_self t)
    have hmap_xi : WittVector.map qt ξ = (p : WittVector p (PreTilt A p ⧸ span {t})) := by
      simp only [ξ, cyclotomicPadicXi, ε', map_sum, map_pow, WittVector.map_teichmuller, hqt_eps,
        map_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hq1 : qt (ξ.coeff 1) = 1 := by
      have hchar_qt : CharP (PreTilt A p ⧸ span {t}) p := by
        have hnt : Nontrivial (PreTilt A p ⧸ span {t}) := by
          refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
          have hu_pow : IsUnit (PreTilt.coeff 0 t ^ (p - 1)) :=
            (PreTilt.isUnit_iff_coeff_zero.mp (span_singleton_eq_top.mp htop)).pow (p - 1)
          rw [ht0_pow] at hu_pow
          exact not_isUnit_zero hu_pow
        refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
        rw [← map_natCast qt, CharP.cast_eq_zero (PreTilt A p) p, map_zero]
      have h1 := congrArg (fun w : WittVector p (PreTilt A p ⧸ span {t}) ↦ w.coeff 1) hmap_xi
      simpa only [WittVector.map_coeff, WittVector.coeff_p_one] using h1
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (Ideal.Quotient.eq.mp (hq1.trans (map_one qt).symm))
    have hξ1 : ξ.coeff 1 = 1 + t * c := eq_add_of_sub_eq' hc
    rw [PreTilt.isUnit_iff_coeff_zero, hξ1, map_add, map_one, map_mul]
    set u := PreTilt.coeff 0 t * PreTilt.coeff 0 c
    have hu_nil : u ^ (p - 1) = 0 := by rw [mul_pow, ht0_pow, zero_mul]
    refine isUnit_iff_exists_inv.mpr ⟨∑ i ∈ Finset.range (p - 1), (-u) ^ i, ?_⟩
    have hgeom := geom_sum_mul_neg (-u) (p - 1)
    rw [mul_comm, sub_neg_eq_add, neg_pow, hu_nil, mul_zero, sub_zero] at hgeom
    exact hgeom
  have hξ_ker : WittVector.fontaineTheta A p ξ = 0 := by
    simp only [ξ, cyclotomicPadicXi, ε', map_sum, map_pow, WittVector.fontaineTheta_teichmuller,
      hε'_untilt]
    have h1 := CyclotomicPadicRing.aeval_cyclotomic_zeta p 1
    rw [pow_one, Polynomial.cyclotomic_prime, map_sum] at h1
    simpa only [map_pow, Polynomial.aeval_X] using h1
  let B := WittVector p (PreTilt A p) ⧸ span {ξ}
  have hB_perf : IsIntegralPerfectoid p B := hξ_dist.isIntegralPerfectoid_quotient hξ_rad
  let φ : B →+* A := Ideal.Quotient.lift (span {ξ}) (WittVector.fontaineTheta A p) fun _ hw ↦ by
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hw
    rw [map_mul, hξ_ker, zero_mul]
  have hφ_surj : Function.Surjective φ := fun a ↦ by
    obtain ⟨w, rfl⟩ := surjective_fontaineTheta (R := A) (p := p)
      (frobenius_surjective_modP_cyclotomicPadic p) a
    exact ⟨Ideal.Quotient.mk (span {ξ}) w, rfl⟩
  have hmodP_inj : Function.Injective (ModP.map p φ) :=
    cyclotomicPadic_modP_map_injective p hξ_dist hξ_ker hξ_coeff0
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hpow (n : ℕ) : (p : B) ^ n ∣ b := by
      induction n generalizing b with
      | zero => rw [pow_zero]; exact one_dvd b
      | succ k ih =>
        have hmk : ModP.map p φ (Ideal.Quotient.mk (span {(p : B)}) b) = 0 := by
          rw [ModP.map_mk, hb, map_zero]
        have hb_mem : b ∈ span {(p : B)} :=
          Ideal.Quotient.eq_zero_iff_mem.mp (hmodP_inj (hmk.trans (map_zero _).symm))
        obtain ⟨b₁, rfl⟩ := mem_span_singleton.mp hb_mem
        have hb₁ : φ b₁ = 0 := by
          apply isSMulRegular_natCast_cyclotomicPadicRing p
          change (p : A) * φ b₁ = (p : A) * 0
          rw [mul_zero, ← map_natCast φ, ← map_mul, hb]
        obtain ⟨c, hc⟩ := ih b₁ hb₁
        exact ⟨c, by rw [hc, pow_succ', mul_assoc]⟩
    apply (IsHausdorff.eq_iff_smodEq (I := span {(p : B)})).mpr fun n ↦ ?_
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hpow n
  exact IsIntegralPerfectoid.of_ringEquiv (RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)

end IntegralPerfectoidCyclotomic

end CyclotomicTower

end TauCeti.Perfectoid
