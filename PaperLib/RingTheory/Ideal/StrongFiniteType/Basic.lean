module

public import PaperLib.RingTheory.Ideal.Oka
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Strong Finite Type Ideals and Rings

An ideal `I` of a commutative semiring `R` is of *strong finite type* (*SFT*,
`PaperLib.Ideal.IsSFT I`) in the sense of Arnold (1973) if there exist a finitely generated subideal
`B ≤ I` and an integer `N ≥ 1` such that `a ^ N ∈ B` for every `a ∈ I`. A commutative semiring `R`
is an *SFT ring* (`PaperLib.Ring.IsSFT R`) if every ideal of `R` is SFT. Unlike requiring `I` itself
to be finitely generated, the SFT condition asks only that elements of `I` become nilpotent of
uniformly bounded index modulo a single finitely generated subideal `B`.

This module develops the foundational theory of SFT ideals and SFT rings, all proved under standard
Lean axioms:

1. **SFT ideals and ideal-level permanence**: `PaperLib.Ideal.IsSFT`, basic API
   (`PaperLib.Ideal.isSFT_def`, `PaperLib.Ideal.isSFT_iff`,
   `PaperLib.Ideal.isSFT_iff_exists_fg_le_pos`), containment of finitely generated ideals
   (`PaperLib.Ideal.IsSFT.of_fg`, `PaperLib.Ideal.isSFT_bot`, `PaperLib.Ideal.isSFT_top`), radical
   equality with a finitely generated subideal (`PaperLib.Ideal.IsSFT.exists_radical_eq`,
   `PaperLib.Ideal.IsSFT.isRadicalFG`), pushforward and pullback along surjective ring homomorphisms
   and ring equivalences, and the Oka property `PaperLib.Ideal.isOka_isSFT` over commutative rings.
2. **SFT rings, permanence, and Cohen's prime criterion**: `PaperLib.Ring.IsSFT`, Noetherian
   sufficiency (`PaperLib.Ring.instIsSFTOfIsNoetherianRing`), preservation under surjective ring
   homomorphisms, quotients, ring equivalences, and finite direct products
   (`PaperLib.Prod.instIsSFT`, `PaperLib.Prod.isSFT_iff`), Cohen-type prime-testability
   (`PaperLib.Ring.isSFT_iff_forall_isPrime`, `PaperLib.Ring.isSFT_of_forall_isPrime_ne_bot`), and
   polynomial contrapositives (`PaperLib.Polynomial.not_isNoetherianRing_of_not_isSFT`,
   `PaperLib.MvPolynomial.not_isSFT_of_not_isSFT_polynomial`).
3. **One-dimensional local SFT domain criterion**: sufficient Frobenius/power-absorption and
   principal-power-divisibility conditions around a nonzero nonunit `c` in a local domain forcing
   `PaperLib.Ring.IsSFT R`, `Spec R = {⊥, IsLocalRing.closedPoint R}`, and `ringKrullDim R = 1`.
4. **Non-vacuity and separation witnesses**: `MvPolynomial ℕ R` is not SFT for any nontrivial
   commutative semiring `R` (`PaperLib.MvPolynomial.not_isSFT_nat`), whereas
   `MvPolynomial ℕ (ZMod 2) ⧸ (X_i ^ 2 | i : ℕ)` yields a nontrivial commutative SFT ring that is
   not Noetherian (`PaperLib.Ring.exists_nontrivial_isSFT_not_isNoetherianRing`,
   `PaperLib.Ideal.exists_isSFT_not_fg`).

## Main definitions

* `PaperLib.Ideal.IsSFT`: strong finite type predicate on ideals of a commutative semiring.
* `PaperLib.Ring.IsSFT`: typeclass for commutative semirings in which every ideal is of strong
  finite type.

## Main results

* `PaperLib.Ideal.isSFT_def`, `PaperLib.Ideal.isSFT_iff`,
  `PaperLib.Ideal.isSFT_iff_exists_fg_le_pos`, `PaperLib.Ideal.IsSFT.of_fg`,
  `PaperLib.Ideal.isSFT_bot`, `PaperLib.Ideal.isSFT_top`,
  `PaperLib.Ideal.IsSFT.exists_radical_eq`, `PaperLib.Ideal.IsSFT.isRadicalFG`.
* `PaperLib.Ideal.IsSFT.map_of_surjective`, `PaperLib.Ideal.IsSFT.of_comap_surjective`,
  `PaperLib.RingEquiv.isSFT_ideal_map_iff`, `PaperLib.RingEquiv.isSFT_ideal_comap_iff`,
  `PaperLib.Ideal.isSFT_prod_iff`, `PaperLib.Ideal.isOka_isSFT`,
  `PaperLib.Ideal.isPrime_of_maximal_not_isSFT`.
* `PaperLib.Ring.isSFT_def`, `PaperLib.Ring.isSFT_iff`, `PaperLib.Ideal.IsSFT.of_isSFT`,
  `PaperLib.Ring.instIsSFTOfIsNoetherianRing`, `PaperLib.Ring.IsSFT.of_surjective`,
  `PaperLib.Ideal.Quotient.instIsSFT`, `PaperLib.RingEquiv.isSFT_iff`,
  `PaperLib.Prod.instIsSFT`, `PaperLib.Prod.isSFT_iff`,
  `PaperLib.Ring.isSFT_iff_forall_isPrime`, `PaperLib.Ring.isSFT_of_forall_isPrime_ne_bot`,
  `PaperLib.Polynomial.not_isNoetherianRing_of_not_isSFT`,
  `PaperLib.MvPolynomial.not_isSFT_of_not_isSFT_polynomial`.
* `PaperLib.IsLocalRing.isSFT_of_pow_mem_span_of_mem_span`,
  `PaperLib.IsLocalRing.eq_bot_or_eq_maximalIdeal_of_isPrime`,
  `PaperLib.IsLocalRing.primeSpectrum_univ_of_pow_mem_span`,
  `PaperLib.IsLocalRing.ringKrullDim_eq_one_of_pow_mem_span`.
* `PaperLib.MvPolynomial.not_isSFT_span_X`, `PaperLib.MvPolynomial.not_isSFT_nat`,
  `PaperLib.Ring.exists_nontrivial_isSFT_not_isNoetherianRing`,
  `PaperLib.Ideal.exists_isSFT_not_fg`.

## References

* Jimmy T. Arnold, *Krull Dimension in Power Series Rings*, Transactions of the American
  Mathematical Society, 1973, `doi:10.1090/s0002-9947-1973-0316451-8`.
* John T. Condo, Jim Coykendall, and David E. Dobbs, *Formal power series rings over
  zero-dimensional SFT-rings*, Communications in Algebra, 1996, `doi:10.1080/00927879608542649`.
* Robert Gilmer, *Multiplicative Ideal Theory*, Queen's University, Kingston, Ontario, 1968.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics,
  vol. 8, Cambridge University Press, 1987, `ISBN 978-1-139-17176-2`,
  `doi:10.1017/cbo9781139171762`.
-/

public section

open Polynomial

/-! ### 1. Strong Finite Type Ideals and Ideal-Level Permanence -/

section IdealSection

open Ideal

namespace PaperLib.Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- An ideal `I` of a commutative semiring `R` is of *strong finite type* (*SFT*) if there exist
a finitely generated subideal `B ≤ I` and an integer `N ≥ 1` such that `a ^ N ∈ B` for every
`a ∈ I`. -/
@[expose]
def IsSFT (I : Ideal R) : Prop :=
  ∃ B : Ideal R, B.FG ∧ B ≤ I ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ a ∈ I, a ^ N ∈ B

/-- Definitional unfolding of `PaperLib.Ideal.IsSFT`. -/
theorem isSFT_def (I : Ideal R) :
    IsSFT I ↔ ∃ B : Ideal R, B.FG ∧ B ≤ I ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ a ∈ I, a ^ N ∈ B :=
  Iff.rfl

/-- Characterization of `PaperLib.Ideal.IsSFT`: `I` is SFT iff there exist a finitely
generated subideal `B ≤ I` and `N ≥ 1` with `a ^ N ∈ B` for all `a ∈ I`. -/
@[grind =]
theorem isSFT_iff {I : Ideal R} :
    IsSFT I ↔ ∃ B : Ideal R, B.FG ∧ B ≤ I ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ a ∈ I, a ^ N ∈ B :=
  Iff.rfl

/-- Strict-positivity formulation of `PaperLib.Ideal.IsSFT`: `I` is SFT iff there exist a finitely
generated subideal `B ≤ I` and `N > 0` with `a ^ N ∈ B` for all `a ∈ I`. -/
theorem isSFT_iff_exists_fg_le_pos {I : Ideal R} :
    IsSFT I ↔ ∃ B : Ideal R, B.FG ∧ B ≤ I ∧ ∃ N : ℕ, 0 < N ∧ ∀ a ∈ I, a ^ N ∈ B := by
  simp only [isSFT_iff, Nat.succ_le_iff]

/-- Every finitely generated ideal is of strong finite type (witnessed by `B = I` and `N = 1`). -/
theorem IsSFT.of_fg {I : Ideal R} (hI : I.FG) : IsSFT I :=
  ⟨I, hI, le_rfl, 1, le_rfl, fun a ha ↦ (pow_one a).symm ▸ ha⟩

/-- The zero ideal `⊥` is of strong finite type in every commutative semiring. -/
@[simp]
theorem isSFT_bot : IsSFT (⊥ : Ideal R) :=
  IsSFT.of_fg Submodule.fg_bot

/-- The unit ideal `⊤` is of strong finite type in every commutative semiring. -/
@[simp]
theorem isSFT_top : IsSFT (⊤ : Ideal R) :=
  IsSFT.of_fg ⟨{1}, by simp⟩

/-- Every SFT ideal `I` contains a finitely generated subideal `B ≤ I` having the same radical
`B.radical = I.radical`. -/
theorem IsSFT.exists_radical_eq {I : Ideal R} (hI : IsSFT I) :
    ∃ B : Ideal R, B.FG ∧ B ≤ I ∧ B.radical = I.radical := by
  obtain ⟨B, hB_fg, hBI, N, _, hpow⟩ := hI
  refine ⟨B, hB_fg, hBI, le_antisymm (radical_mono hBI) (radical_le_radical_iff.mpr fun a ha ↦ ?_)⟩
  exact mem_radical_iff.mpr ⟨N, hpow a ha⟩

/-- Every SFT ideal is radically finitely generated in the sense of `Ideal.IsRadicalFG`. -/
theorem IsSFT.isRadicalFG {I : Ideal R} (hI : IsSFT I) : I.IsRadicalFG := by
  obtain ⟨B, ⟨s, hs⟩, _, hrad⟩ := hI.exists_radical_eq
  exact ⟨s, by rw [← hrad, hs]⟩

end CommSemiring

section Surjective

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Along any surjective ring homomorphism `φ : R →+* S` of commutative semirings, the pushforward
`I.map φ` of an SFT ideal `I` of `R` is SFT in `S`. -/
theorem IsSFT.map_of_surjective {I : Ideal R} (hI : IsSFT I) {φ : R →+* S}
    (hφ : Function.Surjective φ) : IsSFT (I.map φ) := by
  obtain ⟨B, hB_fg, hBI, N, hN, hpow⟩ := hI
  refine ⟨B.map φ, hB_fg.map φ, map_mono hBI, N, hN, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := (mem_map_iff_of_surjective φ hφ).mp hy
  rw [← map_pow]
  exact mem_map_of_mem φ (hpow x hx)

/-- Along a surjective ring homomorphism `φ : R →+* S` of commutative semirings, if the preimage
`J.comap φ` is SFT in `R`, then `J` is SFT in `S`. -/
theorem IsSFT.of_comap_surjective {J : Ideal S} {φ : R →+* S} (hJ : IsSFT (J.comap φ))
    (hφ : Function.Surjective φ) : IsSFT J := by
  simpa only [map_comap_of_surjective φ hφ J] using hJ.map_of_surjective hφ

end Surjective

end PaperLib.Ideal

end IdealSection

namespace PaperLib.RingEquiv

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Ring isomorphisms of commutative semirings preserve and reflect `PaperLib.Ideal.IsSFT` under
pushforward `Ideal.map`. -/
@[grind =]
theorem isSFT_ideal_map_iff (e : R ≃+* S) {I : Ideal R} :
    PaperLib.Ideal.IsSFT (I.map e) ↔ PaperLib.Ideal.IsSFT I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : PaperLib.Ideal.IsSFT (I.map (e : R →+* S)) := by rwa [Ideal.map_coe]
    have h2 := h1.map_of_surjective (φ := (e.symm : S →+* R)) e.symm.surjective
    rwa [Ideal.map_of_equiv] at h2
  · rw [← Ideal.map_coe]
    exact h.map_of_surjective (φ := (e : R →+* S)) e.surjective

/-- Ring isomorphisms of commutative semirings preserve and reflect `PaperLib.Ideal.IsSFT` under
pullback `Ideal.comap`. -/
@[grind =]
theorem isSFT_ideal_comap_iff (e : R ≃+* S) {J : Ideal S} :
    PaperLib.Ideal.IsSFT (J.comap e) ↔ PaperLib.Ideal.IsSFT J := by
  rw [← Ideal.map_symm e]
  exact isSFT_ideal_map_iff e.symm

end PaperLib.RingEquiv

section OkaSection

open Ideal

namespace PaperLib.Ideal

section Oka

variable {R : Type*} [CommRing R]

/-- **Oka property for SFT ideals**: `PaperLib.Ideal.IsSFT` is an Oka predicate on ideals of any
commutative ring `R`. -/
theorem isOka_isSFT : IsOka (IsSFT (R := R)) where
  top := isSFT_top
  oka {I x} hsup hcol := by
    classical
    obtain ⟨B₁, ⟨s₁, hs₁⟩, hB₁_le, N₁, hN₁, hpow₁⟩ := hsup
    obtain ⟨B₂, hB₂_fg, hB₂_le, N₂, hN₂, hpow₂⟩ := hcol
    have hsplit : ∀ g : s₁, ∃ u ∈ I, ∃ v : R, u + v * x = g.1 := fun g ↦ by
      have hg : g.1 ∈ I ⊔ span {x} := hB₁_le (hs₁ ▸ subset_span g.2)
      obtain ⟨u, huI, w, hw, hsum⟩ := Submodule.mem_sup.mp hg
      obtain ⟨v, rfl⟩ := mem_span_singleton'.mp hw
      exact ⟨u, huI, v, hsum⟩
    choose u huI v huv using hsplit
    let C₁ : Ideal R := span ((s₁.attach.image u : Finset R) : Set R)
    let C₂ : Ideal R := Submodule.map (LinearMap.mulLeft R x) B₂
    have hC₁_fg : C₁.FG := ⟨s₁.attach.image u, rfl⟩
    have hC₂_fg : C₂.FG := Submodule.FG.map (LinearMap.mulLeft R x) hB₂_fg
    have hC₁_le : C₁ ≤ I := by
      refine span_le.mpr fun y hy ↦ ?_
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists] at hy
      obtain ⟨g, hg, rfl⟩ := hy
      exact huI ⟨g, hg⟩
    have hC₂_le : C₂ ≤ I := by
      rintro y ⟨z, hz, rfl⟩
      change x * z ∈ I
      rw [mul_comm]
      exact mem_colon_span_singleton.mp (hB₂_le hz)
    refine ⟨C₁ ⊔ C₂, Submodule.FG.sup hC₁_fg hC₂_fg, sup_le hC₁_le hC₂_le,
      N₁ * N₂, Nat.mul_pos hN₁ hN₂, fun a ha ↦ ?_⟩
    have hB₁_sub : B₁ ≤ C₁ ⊔ span {x} := by
      rw [← hs₁, span_le]
      intro g hg
      have hg' : g ∈ s₁ := hg
      have hgeq : u ⟨g, hg'⟩ + v ⟨g, hg'⟩ * x = g := huv ⟨g, hg'⟩
      rw [← hgeq]
      refine Submodule.add_mem_sup (subset_span ?_) (mem_span_singleton'.mpr ⟨v ⟨g, hg'⟩, rfl⟩)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem u (Finset.mem_attach s₁ ⟨g, hg'⟩))
    have haN₁ : a ^ N₁ ∈ C₁ ⊔ span {x} :=
      hB₁_sub (hpow₁ a (mem_sup_left ha))
    obtain ⟨c₁, hc₁, w, hw, hsum⟩ := Submodule.mem_sup.mp haN₁
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hw
    have hr_col : r ∈ I.colon (span {x}) := by
      rw [mem_colon_span_singleton, eq_sub_of_add_eq' hsum]
      exact I.sub_mem (I.pow_mem_of_mem ha N₁ (by omega)) (hC₁_le hc₁)
    have hrN₂ : r ^ N₂ ∈ B₂ := hpow₂ r hr_col
    rw [pow_mul, ← hsum, add_pow, Finset.sum_range_succ']
    refine Submodule.add_mem_sup (C₁.sum_mem fun k _ ↦ ?_) ?_
    · rw [pow_succ]
      exact C₁.mul_mem_right _ (C₁.mul_mem_right _ (C₁.mul_mem_left _ hc₁))
    · simp only [pow_zero, tsub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hmul_mem : x * r ^ N₂ ∈ C₂ := ⟨r ^ N₂, hrN₂, rfl⟩
      have hexp : (r * x) ^ N₂ = x ^ (N₂ - 1) * (x * r ^ N₂) := by
        calc (r * x) ^ N₂ = r ^ N₂ * x ^ N₂ := mul_pow r x N₂
          _ = r ^ N₂ * x ^ ((N₂ - 1) + 1) := by rw [Nat.sub_add_cancel hN₂]
          _ = r ^ N₂ * (x ^ (N₂ - 1) * x) := by rw [pow_succ]
          _ = x ^ (N₂ - 1) * (x * r ^ N₂) := by ring
      rw [hexp]
      exact C₂.mul_mem_left _ hmul_mem

end Oka

end PaperLib.Ideal

end OkaSection

/-! ### 2. SFT Rings, Permanence, Cohen's Theorem, and Polynomial Contrapositives -/

namespace PaperLib.Ring

/-- A commutative semiring `R` is an *SFT ring* (`PaperLib.Ring.IsSFT R`) if every ideal of `R`
is of strong finite type (`PaperLib.Ideal.IsSFT`). -/
class IsSFT (R : Type*) [CommSemiring R] : Prop where
  /-- Every ideal of an SFT ring is of strong finite type. -/
  isSFT_ideal : ∀ I : Ideal R, PaperLib.Ideal.IsSFT I

/-- Definitional unfolding of `PaperLib.Ring.IsSFT`. -/
theorem isSFT_def (R : Type*) [CommSemiring R] :
    IsSFT R ↔ ∀ I : Ideal R, PaperLib.Ideal.IsSFT I :=
  ⟨fun h ↦ h.isSFT_ideal, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.Ring.IsSFT`: `R` is SFT iff every ideal of `R` is SFT. -/
@[grind =]
theorem isSFT_iff {R : Type*} [CommSemiring R] :
    IsSFT R ↔ ∀ I : Ideal R, PaperLib.Ideal.IsSFT I :=
  isSFT_def R

/-- Every Noetherian commutative semiring is an SFT ring. -/
instance instIsSFTOfIsNoetherianRing {R : Type*} [CommSemiring R] [IsNoetherianRing R] :
    IsSFT R where
  isSFT_ideal I := PaperLib.Ideal.IsSFT.of_fg (Ideal.fg_of_isNoetherianRing I)

end PaperLib.Ring

namespace PaperLib.Ideal

/-- Every ideal of an SFT commutative semiring `R` is of strong finite type. -/
theorem IsSFT.of_isSFT {R : Type*} [CommSemiring R] [PaperLib.Ring.IsSFT R] (I : Ideal R) :
    IsSFT I :=
  PaperLib.Ring.IsSFT.isSFT_ideal I

end PaperLib.Ideal

namespace PaperLib.Ring

/-- Surjective ring homomorphisms preserve the SFT property of commutative semirings. -/
theorem IsSFT.of_surjective {R S : Type*} [CommSemiring R] [CommSemiring S] (hR : IsSFT R)
    {φ : R →+* S} (hφ : Function.Surjective φ) : IsSFT S where
  isSFT_ideal J := (hR.isSFT_ideal (J.comap φ)).of_comap_surjective hφ

end PaperLib.Ring

namespace PaperLib.Ideal.Quotient

/-- Every quotient `R ⧸ I` of an SFT commutative ring `R` is an SFT ring. -/
instance instIsSFT {R : Type*} [CommRing R] [hR : PaperLib.Ring.IsSFT R] (I : Ideal R) :
    PaperLib.Ring.IsSFT (R ⧸ I) :=
  hR.of_surjective _root_.Ideal.Quotient.mk_surjective

end PaperLib.Ideal.Quotient

namespace PaperLib.RingEquiv

/-- Ring isomorphisms of commutative semirings preserve and reflect `PaperLib.Ring.IsSFT`. -/
theorem isSFT_iff {R S : Type*} [CommSemiring R] [CommSemiring S] (e : R ≃+* S) :
    PaperLib.Ring.IsSFT R ↔ PaperLib.Ring.IsSFT S :=
  ⟨fun h ↦ h.of_surjective (φ := (e : R →+* S)) e.surjective,
    fun h ↦ h.of_surjective (φ := (e.symm : S →+* R)) e.symm.surjective⟩

end PaperLib.RingEquiv

section Prod

private lemma ideal_prod_fg {R S : Type*} [CommSemiring R] [CommSemiring S]
    {B₁ : Ideal R} {B₂ : Ideal S} (hB₁ : B₁.FG) (hB₂ : B₂.FG) : (Ideal.prod B₁ B₂).FG := by
  classical
  obtain ⟨s₁, hs₁⟩ := hB₁
  obtain ⟨s₂, hs₂⟩ := hB₂
  refine ⟨s₁.image (·, (0 : S)) ∪ s₂.image ((0 : R), ·), le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro ⟨x, y⟩ hp
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hp
    rcases hp with ⟨a, ha, hEq⟩ | ⟨b, hb, hEq⟩
    · cases hEq
      exact ⟨hs₁ ▸ Submodule.subset_span ha, B₂.zero_mem⟩
    · cases hEq
      exact ⟨B₁.zero_mem, hs₂ ▸ Submodule.subset_span hb⟩
  · rintro ⟨b₁, b₂⟩ hab
    rw [Ideal.mem_prod] at hab
    dsimp only at hab
    obtain ⟨hb₁, hb₂⟩ := hab
    have hb₁' : (b₁, (0 : S)) ∈ Submodule.span (R × S)
        ((s₁.image (·, (0 : S)) ∪ s₂.image ((0 : R), ·) : Finset (R × S)) : Set (R × S)) := by
      rw [← hs₁] at hb₁
      induction hb₁ using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hx)))
      | zero => exact Submodule.zero_mem _
      | add x y _ _ ihx ihy =>
        simpa only [Prod.mk_add_mk, add_zero] using Submodule.add_mem _ ihx ihy
      | smul r x _ ih =>
        simpa only [smul_eq_mul, Prod.mk_mul_mk, mul_zero] using Submodule.smul_mem _ (r, 0) ih
    have hb₂' : ((0 : R), b₂) ∈ Submodule.span (R × S)
        ((s₁.image (·, (0 : S)) ∪ s₂.image ((0 : R), ·) : Finset (R × S)) : Set (R × S)) := by
      rw [← hs₂] at hb₂
      induction hb₂ using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hy)))
      | zero => exact Submodule.zero_mem _
      | add x y _ _ ihx ihy =>
        simpa only [Prod.mk_add_mk, zero_add] using Submodule.add_mem _ ihx ihy
      | smul s y _ ih =>
        simpa only [smul_eq_mul, Prod.mk_mul_mk, zero_mul] using Submodule.smul_mem _ (0, s) ih
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using Submodule.add_mem _ hb₁' hb₂'

/-- A product ideal `Ideal.prod I J` in `R × S` is SFT iff both `I` and `J` are SFT. -/
@[grind =]
theorem PaperLib.Ideal.isSFT_prod_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    {I : Ideal R} {J : Ideal S} :
    PaperLib.Ideal.IsSFT (Ideal.prod I J) ↔ PaperLib.Ideal.IsSFT I ∧ PaperLib.Ideal.IsSFT J := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hI, hJ⟩ ↦ ?_⟩
  · simpa only [Ideal.map_fst_prod] using h.map_of_surjective (φ := RingHom.fst R S)
      Prod.fst_surjective
  · simpa only [Ideal.map_snd_prod] using h.map_of_surjective (φ := RingHom.snd R S)
      Prod.snd_surjective
  · obtain ⟨B₁, hB₁_fg, hB₁_le, N₁, hN₁, hpow₁⟩ := hI
    obtain ⟨B₂, hB₂_fg, hB₂_le, N₂, hN₂, hpow₂⟩ := hJ
    refine ⟨Ideal.prod B₁ B₂, ideal_prod_fg hB₁_fg hB₂_fg, Ideal.prod_mono hB₁_le hB₂_le,
      N₁ * N₂, Nat.mul_pos hN₁ hN₂, fun ⟨a, b⟩ hab ↦ ?_⟩
    rw [Ideal.mem_prod] at hab
    refine ⟨?_, ?_⟩
    · change a ^ (N₁ * N₂) ∈ B₁
      rw [pow_mul]
      exact B₁.pow_mem_of_mem (hpow₁ a hab.1) N₂ (by omega)
    · change b ^ (N₁ * N₂) ∈ B₂
      rw [mul_comm N₁ N₂, pow_mul]
      exact B₂.pow_mem_of_mem (hpow₂ b hab.2) N₁ (by omega)

namespace PaperLib.Prod

/-- The binary direct product `R × S` of two SFT commutative semirings is an SFT ring. -/
instance instIsSFT {R S : Type*} [CommSemiring R] [CommSemiring S] [hR : PaperLib.Ring.IsSFT R]
    [hS : PaperLib.Ring.IsSFT S] : PaperLib.Ring.IsSFT (R × S) where
  isSFT_ideal K := by
    rw [Ideal.ideal_prod_eq K, PaperLib.Ideal.isSFT_prod_iff]
    exact ⟨hR.isSFT_ideal _, hS.isSFT_ideal _⟩

/-- A binary direct product `R × S` of commutative semirings is SFT iff both `R` and `S` are
SFT. -/
@[grind =]
theorem isSFT_iff {R S : Type*} [CommSemiring R] [CommSemiring S] :
    PaperLib.Ring.IsSFT (R × S) ↔ PaperLib.Ring.IsSFT R ∧ PaperLib.Ring.IsSFT S :=
  ⟨fun h ↦ ⟨h.of_surjective (φ := RingHom.fst R S) _root_.Prod.fst_surjective,
      h.of_surjective (φ := RingHom.snd R S) _root_.Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

end PaperLib.Prod

end Prod

/-- Every ideal `P` of a commutative ring `R` maximal among non-SFT ideals is prime. -/
theorem PaperLib.Ideal.isPrime_of_maximal_not_isSFT {R : Type*} [CommRing R] {P : Ideal R}
    (hP : Maximal (¬ PaperLib.Ideal.IsSFT ·) P) : P.IsPrime :=
  PaperLib.Ideal.isOka_isSFT.isPrime_of_maximal_not hP

namespace PaperLib.Ring

/-- **Cohen-type theorem for SFT rings**: a commutative ring `R` is SFT if and only if every prime
ideal of `R` is SFT. -/
theorem isSFT_iff_forall_isPrime {R : Type*} [CommRing R] :
    IsSFT R ↔ ∀ P : Ideal R, P.IsPrime → PaperLib.Ideal.IsSFT P := by
  refine ⟨fun h P _ ↦ h.isSFT_ideal P, fun hprime ↦ ⟨fun I ↦ ?_⟩⟩
  refine PaperLib.Ideal.isOka_isSFT.forall_of_forall_prime'
    (fun C _ hC₂ J hJ hsSup ↦ ?_) hprime I
  obtain ⟨B, ⟨s, hs⟩, hBC, N, hN, hpow⟩ := hsSup
  obtain ⟨K, hKC, hsK⟩ : ∃ K ∈ C, (s : Set R) ⊆ K := by
    refine hC₂.directedOn.exists_mem_subset_of_finset_subset_biUnion ⟨J, hJ⟩ (fun x hx ↦ ?_)
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    exact (Submodule.mem_sSup_of_directed ⟨J, hJ⟩ hC₂.directedOn).mp
      (hBC (hs ▸ Ideal.subset_span hx))
  refine ⟨K, hKC, B, ⟨s, hs⟩, ?_, N, hN, fun a ha ↦ ?_⟩
  · exact hs ▸ Ideal.span_le.mpr hsK
  · exact hpow a (le_sSup hKC ha)

/-- If every nonzero prime ideal of a commutative ring `R` is SFT, then `R` is an SFT ring. -/
theorem isSFT_of_forall_isPrime_ne_bot {R : Type*} [CommRing R]
    (hprime : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → PaperLib.Ideal.IsSFT P) : IsSFT R :=
  isSFT_iff_forall_isPrime.mpr fun P hP ↦
    (eq_or_ne P ⊥).elim (fun h ↦ h ▸ PaperLib.Ideal.isSFT_bot) (hprime P hP)

end PaperLib.Ring

namespace PaperLib.Polynomial

/-- Contrapositive of Hilbert's basis theorem for SFT rings: if `R[X]` is not SFT, then `R` is not
Noetherian. -/
theorem not_isNoetherianRing_of_not_isSFT {R : Type*} [CommRing R]
    (h : ¬ PaperLib.Ring.IsSFT R[X]) : ¬ IsNoetherianRing R := fun _ ↦
  have : IsNoetherianRing R[X] := _root_.Polynomial.isNoetherianRing
  h inferInstance

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

/-- If the univariate polynomial ring `R[X]` over a commutative semiring `R` is not SFT, then the
multivariate polynomial ring `MvPolynomial (Fin m) R` is not SFT for every `m ≥ 1`. -/
theorem not_isSFT_of_not_isSFT_polynomial {R : Type*} [CommSemiring R]
    (h : ¬ PaperLib.Ring.IsSFT R[X]) (m : ℕ) (hm : 1 ≤ m) :
    ¬ PaperLib.Ring.IsSFT (_root_.MvPolynomial (Fin m) R) := by
  intro hm_sft
  let φ : _root_.MvPolynomial (Fin m) R →+* R[X] :=
    _root_.MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin m ↦ if i.1 = 0 then Polynomial.X else 0)
  have hφ : Function.Surjective φ := fun p ↦ by
    refine ⟨p.eval₂ _root_.MvPolynomial.C (_root_.MvPolynomial.X ⟨0, hm⟩), ?_⟩
    rw [Polynomial.hom_eval₂]
    have hcomp : φ.comp _root_.MvPolynomial.C = Polynomial.C := by
      ext r
      simp [φ]
    have hX : φ (_root_.MvPolynomial.X ⟨0, hm⟩) = Polynomial.X := by
      simp [φ]
    rw [hcomp, hX, Polynomial.eval₂_C_X]
  exact h (hm_sft.of_surjective hφ)

end PaperLib.MvPolynomial

/-! ### 3. One-Dimensional Local SFT Domain Criterion -/

section LocalCriterionSection

open IsLocalRing

namespace PaperLib.IsLocalRing

section LocalCriterion

variable {R : Type*} [CommSemiring R] [IsLocalRing R]

/-- **Local SFT criterion**: if `R` is a local commutative semiring and `c : R` satisfies
`z ^ k ∈ (c)` for all `z ∈ maximalIdeal R` (for some `k ≥ 1`) and `c ^ D ∈ (a)` (for some
`D ≥ 1`) for every nonzero `a ∈ maximalIdeal R`, then `R` is an SFT ring. -/
theorem isSFT_of_pow_mem_span_of_mem_span {c : R} {k : ℕ} (hk : 1 ≤ k)
    (hpow : ∀ z ∈ maximalIdeal R, z ^ k ∈ Ideal.span {c})
    (hdvd : ∀ a ∈ maximalIdeal R, a ≠ 0 → ∃ D : ℕ, 1 ≤ D ∧ c ^ D ∈ Ideal.span {a}) :
    PaperLib.Ring.IsSFT R where
  isSFT_ideal I := by
    by_cases htop : I = ⊤
    · rw [htop]; exact PaperLib.Ideal.isSFT_top
    by_cases hbot : I = ⊥
    · rw [hbot]; exact PaperLib.Ideal.isSFT_bot
    have hI_le : I ≤ maximalIdeal R := le_maximalIdeal htop
    obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨D, hD, hcD⟩ := hdvd a (hI_le haI) ha0
    refine ⟨Ideal.span {a}, Submodule.fg_span_singleton a,
      (Ideal.span_singleton_le_iff_mem I).mpr haI,
      k * D, Nat.mul_pos hk hD, fun z hzI ↦ ?_⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hpow z (hI_le hzI))
    have hpow_mem : z ^ (k * D) ∈ Ideal.span {c ^ D} := by
      rw [pow_mul, ← hr, mul_pow]
      exact Ideal.mem_span_singleton'.mpr ⟨r ^ D, rfl⟩
    exact ((Ideal.span_singleton_le_iff_mem (Ideal.span {a})).mpr hcD) hpow_mem

/-- Under the local SFT absorption and principal-power-divisibility hypotheses, every prime ideal
of `R` is either `⊥` or `IsLocalRing.maximalIdeal R`. -/
theorem eq_bot_or_eq_maximalIdeal_of_isPrime {c : R} {k : ℕ}
    (hpow : ∀ z ∈ maximalIdeal R, z ^ k ∈ Ideal.span {c})
    (hdvd : ∀ a ∈ maximalIdeal R, a ≠ 0 → ∃ D : ℕ, 1 ≤ D ∧ c ^ D ∈ Ideal.span {a})
    (P : Ideal R) (hP : P.IsPrime) :
    P = ⊥ ∨ P = maximalIdeal R := by
  by_cases hP0 : P = ⊥
  · exact Or.inl hP0
  refine Or.inr (le_antisymm (le_maximalIdeal hP.ne_top) fun z hz ↦ ?_)
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨D, _, hcD⟩ := hdvd a (le_maximalIdeal hP.ne_top haP) ha0
  have hcP : c ∈ P :=
    hP.mem_of_pow_mem D (((Ideal.span_singleton_le_iff_mem P).mpr haP) hcD)
  exact hP.mem_of_pow_mem k (((Ideal.span_singleton_le_iff_mem P).mpr hcP) (hpow z hz))

/-- Under the hypotheses of `PaperLib.IsLocalRing.eq_bot_or_eq_maximalIdeal_of_isPrime` on a local
commutative semiring `R` that is an integral domain (`[IsDomain R]`), the prime spectrum
`PrimeSpectrum R` equals `{⊥, IsLocalRing.closedPoint R}`. -/
theorem primeSpectrum_univ_of_pow_mem_span [IsDomain R] {c : R} {k : ℕ}
    (hpow : ∀ z ∈ maximalIdeal R, z ^ k ∈ Ideal.span {c})
    (hdvd : ∀ a ∈ maximalIdeal R, a ≠ 0 → ∃ D : ℕ, 1 ≤ D ∧ c ^ D ∈ Ideal.span {a}) :
    (Set.univ : Set (PrimeSpectrum R)) = {⊥, closedPoint R} := by
  ext p
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, PrimeSpectrum.ext_iff,
    true_iff]
  exact eq_bot_or_eq_maximalIdeal_of_isPrime hpow hdvd p.asIdeal p.isPrime

/-- Under the hypotheses of `PaperLib.IsLocalRing.eq_bot_or_eq_maximalIdeal_of_isPrime` on a local
commutative semiring `R` that is an integral domain (`[IsDomain R]`) with a nonzero element
`c ∈ maximalIdeal R`, the Krull dimension satisfies `ringKrullDim R = 1`. -/
theorem ringKrullDim_eq_one_of_pow_mem_span [IsDomain R] {c : R} (hc : c ∈ maximalIdeal R)
    (hc0 : c ≠ 0) {k : ℕ} (hpow : ∀ z ∈ maximalIdeal R, z ^ k ∈ Ideal.span {c})
    (hdvd : ∀ a ∈ maximalIdeal R, a ≠ 0 → ∃ D : ℕ, 1 ≤ D ∧ c ^ D ∈ Ideal.span {a}) :
    ringKrullDim R = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ringKrullDim, Order.krullDim_le_one_iff]
    intro p
    rcases eq_bot_or_eq_maximalIdeal_of_isPrime hpow hdvd p.asIdeal p.isPrime with hp | hp
    · exact Or.inl fun q _ ↦ show p.asIdeal ≤ q.asIdeal by rw [hp]; exact bot_le
    · refine Or.inr fun q _ ↦ show q.asIdeal ≤ p.asIdeal from ?_
      rw [hp]
      exact le_maximalIdeal q.isPrime.ne_top
  · rw [ringKrullDim, Order.one_le_krullDim_iff]
    refine ⟨⊥, closedPoint R, bot_lt_iff_ne_bot.mpr fun h ↦ hc0 ?_⟩
    have hm_bot : maximalIdeal R = ⊥ := congrArg PrimeSpectrum.asIdeal h
    exact Ideal.mem_bot.mp (hm_bot ▸ hc)

end LocalCriterion

end PaperLib.IsLocalRing

end LocalCriterionSection

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Over any nontrivial commutative semiring `R`, the ideal `(X₀, X₁, ...)` of `MvPolynomial ℕ R`
is not SFT. -/
theorem PaperLib.MvPolynomial.not_isSFT_span_X {R : Type*} [CommSemiring R] [Nontrivial R] :
    ¬ PaperLib.Ideal.IsSFT
      (Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ R))) := by
  classical
  intro hI
  let I : Ideal (MvPolynomial ℕ R) :=
    Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ R))
  obtain ⟨B, ⟨s, hs⟩, hBI, N, _, hpow⟩ := hI
  let m : ℕ := s.sup fun q ↦ q.vars.sup id + 1
  let g : ℕ → R := fun i ↦ if i = m then 1 else 0
  let ev : MvPolynomial ℕ R →+* R := MvPolynomial.eval g
  have hI_ker : I ≤ Ideal.comap MvPolynomial.constantCoeff ⊥ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  have hB_ker : B ≤ Ideal.comap ev ⊥ := by
    rw [← hs, Ideal.span_le]
    intro p hp
    have hconst : MvPolynomial.constantCoeff p = 0 := by
      simpa only [Ideal.mem_comap, Ideal.mem_bot] using hI_ker (hBI (hs ▸ Ideal.subset_span hp))
    have hm_not_mem : m ∉ p.vars := by
      intro hmem
      have hle : m ≤ p.vars.sup id := Finset.le_sup (f := id) hmem
      have hsup : p.vars.sup id + 1 ≤ m := Finset.le_sup (f := fun q : MvPolynomial ℕ R ↦
        q.vars.sup id + 1) hp
      omega
    have hev : ev p = MvPolynomial.eval (0 : ℕ → R) p := by
      refine MvPolynomial.eval₂_congr (RingHom.id R) g (0 : ℕ → R) fun {i c} hic hcoeff ↦ ?_
      have hivars : i ∈ p.vars :=
        (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨c, Finsupp.mem_support_iff.mpr hcoeff, hic⟩
      have him : i ≠ m := fun hEq ↦ hm_not_mem (hEq ▸ hivars)
      simp [g, him]
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_bot]
    calc ev p = MvPolynomial.eval (0 : ℕ → R) p := hev
      _ = MvPolynomial.constantCoeff p := congrFun (congrArg DFunLike.coe MvPolynomial.eval_zero) p
      _ = 0 := hconst
  have hm_pow : (MvPolynomial.X m : MvPolynomial ℕ R) ^ N ∈ B :=
    hpow (MvPolynomial.X m) (Ideal.subset_span (Set.mem_range_self m))
  have hzero : ev ((MvPolynomial.X m : MvPolynomial ℕ R) ^ N) = 0 := by
    simpa only [Ideal.mem_comap, Ideal.mem_bot] using hB_ker hm_pow
  have hone : ev ((MvPolynomial.X m : MvPolynomial ℕ R) ^ N) = 1 := by
    simp [ev, g]
  exact one_ne_zero (hone.symm.trans hzero)

/-- Over any nontrivial commutative semiring `R`, the polynomial ring `MvPolynomial ℕ R` in
countably many variables is not SFT. -/
theorem PaperLib.MvPolynomial.not_isSFT_nat {R : Type*} [CommSemiring R] [Nontrivial R] :
    ¬ PaperLib.Ring.IsSFT (MvPolynomial ℕ R) := fun h ↦
  PaperLib.MvPolynomial.not_isSFT_span_X (h.isSFT_ideal _)

private noncomputable def sqZeroPolyQuotIdeal : Ideal (MvPolynomial ℕ (ZMod 2)) :=
  Ideal.span (Set.range fun i : ℕ ↦ (MvPolynomial.X i : MvPolynomial ℕ (ZMod 2)) ^ 2)

private abbrev SqZeroPolyQuot : Type :=
  MvPolynomial ℕ (ZMod 2) ⧸ sqZeroPolyQuotIdeal

private lemma sqZeroPolyQuot_def_ideal :
    sqZeroPolyQuotIdeal ≤
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial ℕ (ZMod 2) →+* ZMod 2) := by
  rw [sqZeroPolyQuotIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp

private noncomputable def sqZeroPolyQuotCounit : SqZeroPolyQuot →+* ZMod 2 :=
  Ideal.Quotient.lift sqZeroPolyQuotIdeal MvPolynomial.constantCoeff
    fun _ hx ↦ RingHom.mem_ker.mp (sqZeroPolyQuot_def_ideal hx)

private lemma sqZeroPolyQuot_nontrivial : Nontrivial SqZeroPolyQuot := by
  refine ⟨⟨0, 1, fun h ↦ one_ne_zero (α := ZMod 2) ?_⟩⟩
  have h1 := congrArg sqZeroPolyQuotCounit h.symm
  simp [sqZeroPolyQuotCounit] at h1

private lemma sqZeroPolyQuot_mk_mem_sq_eq_zero {q : MvPolynomial ℕ (ZMod 2)}
    (hq : q ∈ Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ (ZMod 2)))) :
    (Ideal.Quotient.mk sqZeroPolyQuotIdeal q) ^ 2 = 0 := by
  have htwo : (2 : SqZeroPolyQuot) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    change Ideal.Quotient.mk sqZeroPolyQuotIdeal (MvPolynomial.C (2 : ZMod 2)) = 0
    rw [h2, map_zero, map_zero]
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_range_self i)
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add, add_sq, ihx, ihy, zero_add, add_zero, mul_assoc, htwo, zero_mul]
  | smul r x _ ih =>
    rw [smul_eq_mul, map_mul, mul_pow, ih, mul_zero]

private lemma sqZeroPolyQuot_sub_constantCoeff_mem (p : MvPolynomial ℕ (ZMod 2)) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
      Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ (ZMod 2))) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.constantCoeff_C, sub_self]
    exact Submodule.zero_mem _
  | add p q hp hq =>
    have hEq : p + q - MvPolynomial.C (MvPolynomial.constantCoeff (p + q)) =
        (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) +
          (q - MvPolynomial.C (MvPolynomial.constantCoeff q)) := by
      rw [map_add, map_add]
      ring
    rw [hEq]
    exact Submodule.add_mem _ hp hq
  | mul_X p i _ =>
    simp only [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ p (Ideal.subset_span (Set.mem_range_self i))

private lemma sqZeroPolyQuot_isSFT : PaperLib.Ring.IsSFT SqZeroPolyQuot where
  isSFT_ideal I := by
    by_cases hI : I = ⊤
    · rw [hI]; exact PaperLib.Ideal.isSFT_top
    refine ⟨⊥, Submodule.fg_bot, bot_le, 2, by omega, fun y hyI ↦ ?_⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsq : (Ideal.Quotient.mk sqZeroPolyQuotIdeal
        (p - MvPolynomial.C (MvPolynomial.constantCoeff p))) ^ 2 = 0 :=
      sqZeroPolyQuot_mk_mem_sq_eq_zero (sqZeroPolyQuot_sub_constantCoeff_mem p)
    have hcases : MvPolynomial.constantCoeff p = 0 ∨ MvPolynomial.constantCoeff p = 1 := by
      generalize MvPolynomial.constantCoeff p = c
      fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hcases with hc0 | hc1
    · rw [hc0, map_zero, sub_zero] at hsq
      exact Ideal.mem_bot.mpr hsq
    · exfalso
      rw [hc1, map_one, map_sub, map_one] at hsq
      have htwo : (2 : SqZeroPolyQuot) = 0 := by
        have h2 : (2 : ZMod 2) = 0 := by decide
        change Ideal.Quotient.mk sqZeroPolyQuotIdeal (MvPolynomial.C (2 : ZMod 2)) = 0
        rw [h2, map_zero, map_zero]
      have hmul : Ideal.Quotient.mk sqZeroPolyQuotIdeal p *
          Ideal.Quotient.mk sqZeroPolyQuotIdeal p = 1 := by
        have h1 : Ideal.Quotient.mk sqZeroPolyQuotIdeal p *
            Ideal.Quotient.mk sqZeroPolyQuotIdeal p - 1 =
            (Ideal.Quotient.mk sqZeroPolyQuotIdeal p - 1) ^ 2 +
              2 * (Ideal.Quotient.mk sqZeroPolyQuotIdeal p - 1) := by ring
        rw [hsq, htwo, zero_mul, add_zero] at h1
        exact sub_eq_zero.mp h1
      exact hI (Ideal.eq_top_of_isUnit_mem I hyI ⟨⟨_, _, hmul, hmul⟩, rfl⟩)

private lemma sqZeroPolyQuot_maximalIdeal_not_fg :
    let π : MvPolynomial ℕ (ZMod 2) →+* SqZeroPolyQuot :=
      Ideal.Quotient.mk sqZeroPolyQuotIdeal
    ¬ (Ideal.span (Set.range fun i : ℕ ↦ π (MvPolynomial.X i))).FG := by
  classical
  intro π ⟨s, hs⟩
  let M : Ideal SqZeroPolyQuot := Ideal.span (Set.range fun i : ℕ ↦ π (MvPolynomial.X i))
  have hM_ker : M ≤ RingHom.ker sqZeroPolyQuotCounit := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    dsimp [sqZeroPolyQuotCounit, π]
    rw [MvPolynomial.constantCoeff_X]
  have hs_sub : ∀ x : s, ∃ f : MvPolynomial ℕ (ZMod 2), π f = x.1 := fun x ↦
    Ideal.Quotient.mk_surjective x.1
  choose f hf using hs_sub
  let m : ℕ := s.attach.sup fun x ↦ (f x).vars.sup id + 1
  let ψ : MvPolynomial ℕ (ZMod 2) →+* DualNumber (ZMod 2) :=
    MvPolynomial.eval₂Hom (algebraMap (ZMod 2) (DualNumber (ZMod 2)))
      fun i ↦ if i = m then DualNumber.eps else 0
  have hker_ψ : sqZeroPolyQuotIdeal ≤ RingHom.ker ψ := by
    rw [sqZeroPolyQuotIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, MvPolynomial.eval₂Hom_X']
    split_ifs <;> simp
  let ψQ : SqZeroPolyQuot →+* DualNumber (ZMod 2) :=
    Ideal.Quotient.lift sqZeroPolyQuotIdeal ψ fun _ hx ↦ RingHom.mem_ker.mp (hker_ψ hx)
  have hs_ker : M ≤ RingHom.ker ψQ := by
    change Ideal.span (Set.range fun i : ℕ ↦ π (MvPolynomial.X i)) ≤ RingHom.ker ψQ
    rw [← hs, Ideal.span_le]
    intro x hx
    have hxm : m ∉ (f ⟨x, hx⟩).vars := by
      intro hmem
      have hle : m ≤ (f ⟨x, hx⟩).vars.sup id := Finset.le_sup (f := id) hmem
      have hsup : (f ⟨x, hx⟩).vars.sup id + 1 ≤ m := Finset.le_sup
        (f := fun y : s ↦ (f y).vars.sup id + 1) (Finset.mem_attach s ⟨x, hx⟩)
      omega
    have hev : ψ (f ⟨x, hx⟩) =
        algebraMap (ZMod 2) (DualNumber (ZMod 2)) (MvPolynomial.constantCoeff (f ⟨x, hx⟩)) := by
      have h0 : ψ (f ⟨x, hx⟩) = MvPolynomial.eval₂ (algebraMap (ZMod 2) (DualNumber (ZMod 2)))
          (fun _ ↦ 0) (f ⟨x, hx⟩) := by
        refine MvPolynomial.eval₂_congr _ _ _ fun {i c} hic hcoeff ↦ ?_
        have hivars : i ∈ (f ⟨x, hx⟩).vars :=
          (MvPolynomial.mem_vars_iff_mem_support i).mpr
            ⟨c, Finsupp.mem_support_iff.mpr hcoeff, hic⟩
        have him : i ≠ m := fun hEq ↦ hxm (hEq ▸ hivars)
        simp [him]
      rw [h0]
      generalize f ⟨x, hx⟩ = q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    have hxM : x ∈ M := by
      change x ∈ Ideal.span (Set.range fun i : ℕ ↦ π (MvPolynomial.X i))
      rw [← hs]
      exact Ideal.subset_span hx
    have hfx : π (f ⟨x, hx⟩) = x := hf ⟨x, hx⟩
    have hc0 : MvPolynomial.constantCoeff (f ⟨x, hx⟩) = 0 := by
      have h1 : sqZeroPolyQuotCounit x = 0 := hM_ker hxM
      rw [← hfx] at h1
      dsimp only [sqZeroPolyQuotCounit, π] at h1
      rwa [Ideal.Quotient.lift_mk] at h1
    rw [SetLike.mem_coe, RingHom.mem_ker, ← hfx]
    dsimp only [ψQ, π]
    rw [Ideal.Quotient.lift_mk, hev, hc0, map_zero]
  have hm_mem : π (MvPolynomial.X m) ∈ M := Ideal.subset_span (Set.mem_range_self m)
  have heps_zero : DualNumber.eps = (0 : DualNumber (ZMod 2)) := by
    have h0 : ψQ (π (MvPolynomial.X m)) = 0 := hs_ker hm_mem
    dsimp only [ψQ, π] at h0
    rw [Ideal.Quotient.lift_mk] at h0
    simpa [ψ] using h0
  have h10 : (1 : ZMod 2) = 0 := by
    simpa using congrArg TrivSqZeroExt.snd heps_zero
  exact one_ne_zero h10

/-- Non-Noetherian witness: there exists a nontrivial commutative SFT ring that is not
Noetherian (`MvPolynomial ℕ (ZMod 2) ⧸ (X_i ^ 2 | i : ℕ)`). -/
theorem PaperLib.Ring.exists_nontrivial_isSFT_not_isNoetherianRing :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R),
      PaperLib.Ring.IsSFT R ∧ ¬ IsNoetherianRing R :=
  ⟨SqZeroPolyQuot, inferInstance, sqZeroPolyQuot_nontrivial, sqZeroPolyQuot_isSFT, fun _ ↦
    sqZeroPolyQuot_maximalIdeal_not_fg (Ideal.fg_of_isNoetherianRing _)⟩

/-- Separation witness on ideals: there exists a nontrivial commutative ring containing an SFT
ideal that is not finitely generated. -/
theorem PaperLib.Ideal.exists_isSFT_not_fg :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (I : Ideal R),
      PaperLib.Ideal.IsSFT I ∧ ¬ I.FG :=
  let M : Ideal SqZeroPolyQuot :=
    Ideal.span (Set.range fun i : ℕ ↦ Ideal.Quotient.mk sqZeroPolyQuotIdeal (MvPolynomial.X i))
  ⟨SqZeroPolyQuot, inferInstance, sqZeroPolyQuot_nontrivial, M,
    sqZeroPolyQuot_isSFT.isSFT_ideal M, sqZeroPolyQuot_maximalIdeal_not_fg⟩

end Witnesses
