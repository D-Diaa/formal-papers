module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.Algebra.Module.Submodule.Essential

import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Centrally Essential Rings

This module develops the general theory of associative unital *centrally essential* rings:

1. **Definition and essential-extension characterization**: a unital associative ring `R` is
   centrally essential (`PaperLib.Ring.IsCentrallyEssential R`) if `R` is nontrivial and every
   nonzero element `a : R` admits a central element `x ∈ Subring.center R` with
   `a * x ∈ Subring.center R` and `a * x ≠ 0`. Equivalently,
   `(1 : Submodule (Subring.center R) R)` is an essential submodule of `R` over `Subring.center R`.
2. **Permanence properties**: isomorphism invariance, commutative nontrivial rings, opposite rings,
   finite and indexed direct products, and central-idempotent corners.
3. **Abelianness and semiprime commutativity**: every centrally essential ring has all idempotents
   central, and every reduced or semiprime centrally essential ring is commutative. Consequently,
   any noncommutative semiprimary centrally essential ring has nonzero Jacobson radical and a
   nonzero central element in `Ring.leftAnnihilator (Ring.jacobson R : Set R) ⊓ Ring.jacobson R`.

## Main definitions

* `PaperLib.Ring.IsCentrallyEssential`, `PaperLib.Ring.IsCentrallyEssential.commRingOfSemiprime`.

## Main results

* `PaperLib.Ring.isCentrallyEssential_iff`,
  `PaperLib.Ring.isCentrallyEssential_iff_isEssential_one`,
  `PaperLib.RingEquiv.isCentrallyEssential_iff`, `PaperLib.Prod.isCentrallyEssential_iff`,
  `PaperLib.Pi.isCentrallyEssential_iff`, `PaperLib.MulOpposite.isCentrallyEssential_iff`,
  `PaperLib.IsIdempotentElem.isCentrallyEssential_corner`.
* `PaperLib.Ring.IsCentrallyEssential.toIsIdempotentCentral`,
  `PaperLib.Ring.IsCentrallyEssential.isReduced_of_isSemiprimeRing`,
  `PaperLib.Ring.IsCentrallyEssential.mul_comm_of_isReduced`,
  `PaperLib.Ring.IsCentrallyEssential.mul_comm_of_isSemiprimeRing`,
  `PaperLib.Ring.IsCentrallyEssential.jacobson_ne_bot_of_exists_mul_ne_mul`,
  `PaperLib.Ring.IsCentrallyEssential.exists_ne_zero_mem_center_jacobson_leftAnnihilator`.

## References

* V. T. Markov and A. A. Tuganbaev, *Centrally essential rings*, Discrete Math. Appl. **29**
  (2019), 189–194.
* V. T. Markov and A. A. Tuganbaev, *Centrally essential group algebras*, J. Algebra **512**
  (2018), 109–118.
-/

public section

namespace PaperLib

namespace Ring

/-! ### Definition and essential-extension characterization -/

/-- A unital associative ring `R` is *centrally essential* if `R` is nontrivial and every nonzero
element `a : R` has a nonzero central right multiple `a * x ∈ Subring.center R \ {0}` for some
`x ∈ Subring.center R`. -/
class IsCentrallyEssential (R : Type*) [Ring R] : Prop where
  /-- A centrally essential ring has `0 ≠ 1`. -/
  nontrivial' : Nontrivial R
  /-- Every nonzero element admits a central multiplier producing a nonzero central element. -/
  exists_mul_mem_center' :
    ∀ ⦃a : R⦄, a ≠ 0 → ∃ x ∈ Subring.center R, x ≠ 0 ∧ a * x ∈ Subring.center R ∧ a * x ≠ 0

section Basic

variable {R : Type*} [Ring R]

/-- Unfolding characterization of `Ring.IsCentrallyEssential`. -/
@[grind =]
theorem isCentrallyEssential_iff :
    Ring.IsCentrallyEssential R ↔
      Nontrivial R ∧
        ∀ ⦃a : R⦄, a ≠ 0 → ∃ x ∈ Subring.center R, x ≠ 0 ∧ a * x ∈ Subring.center R ∧ a * x ≠ 0 :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every centrally essential ring is nontrivial. -/
scoped instance (priority := 100) IsCentrallyEssential.toNontrivial
    [h : Ring.IsCentrallyEssential R] : Nontrivial R :=
  h.nontrivial'

/-- In a centrally essential ring, every nonzero `a : R` admits a nonzero central element
`x ∈ Subring.center R` such that `a * x ∈ Subring.center R` and `a * x ≠ 0`. -/
theorem IsCentrallyEssential.exists_mul_mem_center [h : Ring.IsCentrallyEssential R]
    {a : R} (ha : a ≠ 0) :
    ∃ x ∈ Subring.center R, x ≠ 0 ∧ a * x ∈ Subring.center R ∧ a * x ≠ 0 :=
  h.exists_mul_mem_center' ha

/-- Left-multiplier counterpart of `Ring.IsCentrallyEssential.exists_mul_mem_center`: since central
elements commute with `a`, `x * a ∈ Subring.center R` and `x * a ≠ 0`. -/
theorem IsCentrallyEssential.exists_mul_mem_center_left [Ring.IsCentrallyEssential R]
    {a : R} (ha : a ≠ 0) :
    ∃ x ∈ Subring.center R, x ≠ 0 ∧ x * a ∈ Subring.center R ∧ x * a ≠ 0 := by
  obtain ⟨x, hxZ, hx0, haxZ, hax0⟩ := IsCentrallyEssential.exists_mul_mem_center ha
  have hxa : x * a = a * x := (Subring.mem_center_iff.mp hxZ a).symm
  exact ⟨x, hxZ, hx0, hxa ▸ haxZ, hxa ▸ hax0⟩

private theorem mem_one_submodule_center_iff {x : R} :
    x ∈ (1 : Submodule (Subring.center R) R) ↔ x ∈ Subring.center R := by
  rw [Submodule.one_eq_span, Submodule.mem_span_singleton]
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ show (z : R) * 1 ∈ Subring.center R from (mul_one (z : R)).symm ▸ z.2,
    fun hx ↦ ⟨⟨x, hx⟩, mul_one x⟩⟩

/-- **Essential Extension Characterization**: a unital associative ring `R` is centrally essential
if and only if `R` is nontrivial and `(1 : Submodule (Subring.center R) R)` (the center `Z(R)`
inside the `Z(R)`-module `R`) is an essential submodule. -/
theorem isCentrallyEssential_iff_isEssential_one :
    Ring.IsCentrallyEssential R ↔
      Nontrivial R ∧ TauCeti.IsEssential (1 : Submodule (Subring.center R) R) := by
  rw [isCentrallyEssential_iff, TauCeti.isEssential_iff_forall_exists_smul]
  refine and_congr_right fun _ ↦ forall₂_congr fun a _ ↦ ?_
  constructor
  · rintro ⟨x, hxZ, _, haxZ, hax0⟩
    refine ⟨⟨x, hxZ⟩, ?_, ?_⟩
    · rw [mem_one_submodule_center_iff]
      change x * a ∈ Subring.center R
      rwa [← Subring.mem_center_iff.mp hxZ a]
    · change x * a ≠ 0
      rwa [← Subring.mem_center_iff.mp hxZ a]
  · rintro ⟨z, hz1, hz0⟩
    rw [mem_one_submodule_center_iff] at hz1
    have hcom : a * (z : R) = (z : R) * a := Subring.mem_center_iff.mp z.2 a
    have hza : (z : R) * a ≠ 0 := hz0
    refine ⟨z, z.2, fun hzzero ↦ hza (by rw [hzzero, zero_mul]), hcom ▸ hz1, hcom ▸ hza⟩

end Basic

/-! ### Permanence properties -/

end Ring

section Permanence

namespace Ring

private theorem isCentrallyEssential_of_ringEquiv {A B : Type*} [Ring A] [Ring B]
    (σ : A ≃+* B) [Ring.IsCentrallyEssential A] : Ring.IsCentrallyEssential B where
  nontrivial' := have : Nontrivial A := IsCentrallyEssential.toNontrivial; σ.injective.nontrivial
  exists_mul_mem_center' b hb := by
    have ha0 : σ.symm b ≠ 0 := fun h ↦ hb (by simpa using congrArg σ h)
    obtain ⟨x, hxZ, hx0, haxZ, hax0⟩ := IsCentrallyEssential.exists_mul_mem_center ha0
    refine ⟨σ x, ?_, fun h ↦ hx0 (σ.injective (by simpa using h)), ?_, ?_⟩
    · exact Subring.mem_center_iff.mpr fun s ↦ by
        simpa [map_mul] using congrArg σ (Subring.mem_center_iff.mp hxZ (σ.symm s))
    · exact Subring.mem_center_iff.mpr fun s ↦ by
        simpa [map_mul] using congrArg σ (Subring.mem_center_iff.mp haxZ (σ.symm s))
    · intro h0
      apply hax0
      apply σ.injective
      simpa [map_mul] using h0

end Ring

namespace RingEquiv

/-- Ring isomorphisms preserve and reflect `PaperLib.Ring.IsCentrallyEssential`. -/
theorem isCentrallyEssential_iff {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) :
    Ring.IsCentrallyEssential R ↔ Ring.IsCentrallyEssential S :=
  ⟨fun _ ↦ Ring.isCentrallyEssential_of_ringEquiv e,
    fun _ ↦ Ring.isCentrallyEssential_of_ringEquiv e.symm⟩

end RingEquiv

namespace Ring

/-- Every nontrivial commutative ring is centrally essential. -/
instance instIsCentrallyEssentialOfCommRing (T : Type*) [CommRing T] [Nontrivial T] :
    Ring.IsCentrallyEssential T where
  nontrivial' := inferInstance
  exists_mul_mem_center' a ha :=
    ⟨1, Subring.one_mem _, one_ne_zero,
      Subring.mem_center_iff.mpr fun g ↦ mul_comm g (a * 1), by simpa using ha⟩

/-- Binary direct products of centrally essential rings are centrally essential. -/
instance instIsCentrallyEssentialProd {R S : Type*} [Ring R] [Ring S]
    [Ring.IsCentrallyEssential R] [Ring.IsCentrallyEssential S] :
    Ring.IsCentrallyEssential (R × S) where
  nontrivial' := have : Nontrivial R := IsCentrallyEssential.toNontrivial; inferInstance
  exists_mul_mem_center' a ha := by
    classical
    by_cases ha1 : a.1 = 0
    · have ha2 : a.2 ≠ 0 := fun h2 ↦ ha (Prod.ext ha1 h2)
      obtain ⟨y, hyZ, hy0, hayZ, hay0⟩ := IsCentrallyEssential.exists_mul_mem_center ha2
      refine ⟨(0, y), Subring.mem_center_iff.mpr fun g ↦
        Prod.ext (by simp) (Subring.mem_center_iff.mp hyZ g.2), ?_, ?_, ?_⟩
      · exact fun h ↦ hy0 (congrArg Prod.snd h)
      · exact Subring.mem_center_iff.mpr fun g ↦ Prod.ext (by simp [ha1])
          (Subring.mem_center_iff.mp hayZ g.2)
      · exact fun h ↦ hay0 (by simpa using congrArg Prod.snd h)
    · obtain ⟨x, hxZ, hx0, haxZ, hax0⟩ := IsCentrallyEssential.exists_mul_mem_center ha1
      refine ⟨(x, 0), Subring.mem_center_iff.mpr fun g ↦
        Prod.ext (Subring.mem_center_iff.mp hxZ g.1) (by simp), ?_, ?_, ?_⟩
      · exact fun h ↦ hx0 (congrArg Prod.fst h)
      · exact Subring.mem_center_iff.mpr fun g ↦ Prod.ext
          (Subring.mem_center_iff.mp haxZ g.1) (by simp)
      · exact fun h ↦ hax0 (by simpa using congrArg Prod.fst h)

/-- First projection of a centrally essential binary product with nontrivial first factor. -/
theorem IsCentrallyEssential.fst {R S : Type*} [Ring R] [Ring S]
    [Nontrivial R] [Ring.IsCentrallyEssential (R × S)] :
    Ring.IsCentrallyEssential R where
  nontrivial' := inferInstance
  exists_mul_mem_center' a ha := by
    obtain ⟨x, hxZ, _, haxZ, hax0⟩ :=
      IsCentrallyEssential.exists_mul_mem_center (R := R × S) (a := (a, 0))
        (fun h0 ↦ ha (congrArg Prod.fst h0))
    have hx1 : x.1 ∈ Subring.center R := Subring.mem_center_iff.mpr fun g ↦
      congrArg Prod.fst (Subring.mem_center_iff.mp hxZ (g, 0))
    have hax1 : a * x.1 ∈ Subring.center R := Subring.mem_center_iff.mpr fun g ↦
      congrArg Prod.fst (Subring.mem_center_iff.mp haxZ (g, 0))
    have hax10 : a * x.1 ≠ 0 := fun h0 ↦ hax0 (Prod.ext h0 (zero_mul x.2))
    exact ⟨x.1, hx1, fun hx0 ↦ hax10 (by rw [hx0, mul_zero]), hax1, hax10⟩

/-- Second projection of a centrally essential binary product with nontrivial second factor. -/
theorem IsCentrallyEssential.snd {R S : Type*} [Ring R] [Ring S]
    [Nontrivial S] [Ring.IsCentrallyEssential (R × S)] :
    Ring.IsCentrallyEssential S :=
  have : Ring.IsCentrallyEssential (S × R) :=
    (RingEquiv.isCentrallyEssential_iff (_root_.RingEquiv.prodComm (R := S) (S := R))).mpr ‹_›
  IsCentrallyEssential.fst (R := S) (S := R)

end Ring

namespace Prod

/-- A binary product of nontrivial rings is centrally essential if and only if both factors are. -/
@[grind =]
theorem isCentrallyEssential_iff {R S : Type*} [Ring R] [Ring S]
    [Nontrivial R] [Nontrivial S] :
    Ring.IsCentrallyEssential (R × S) ↔
      Ring.IsCentrallyEssential R ∧ Ring.IsCentrallyEssential S :=
  ⟨fun _ ↦ ⟨Ring.IsCentrallyEssential.fst (R := R) (S := S),
      Ring.IsCentrallyEssential.snd (R := R) (S := S)⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

end Prod

namespace Ring

/-- Arbitrary nonempty indexed products of centrally essential rings are centrally essential. -/
instance instIsCentrallyEssentialPi {ι : Type*} [Nonempty ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Ring.IsCentrallyEssential (A i)] :
    Ring.IsCentrallyEssential (∀ i, A i) where
  nontrivial' := by
    have : Nontrivial (A (Classical.arbitrary ι)) := IsCentrallyEssential.toNontrivial
    exact ⟨fun _ ↦ 1, fun _ ↦ 0, fun h ↦
      one_ne_zero (α := A (Classical.arbitrary ι)) (congrFun h (Classical.arbitrary ι))⟩
  exists_mul_mem_center' a ha := by
    classical
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    obtain ⟨x₀, hxZ, hx0, haxZ, hax0⟩ :=
      IsCentrallyEssential.exists_mul_mem_center (R := A i₀) hi₀
    refine ⟨Pi.single i₀ x₀, ?_, ?_, ?_, ?_⟩
    · exact Subring.mem_center_iff.mpr fun g ↦ funext fun j ↦ by
        rcases eq_or_ne j i₀ with rfl | hj
        · simpa using Subring.mem_center_iff.mp hxZ (g j)
        · simp [Pi.single_eq_of_ne hj]
    · exact fun h ↦ hx0 (by simpa using congrFun h i₀)
    · exact Subring.mem_center_iff.mpr fun g ↦ funext fun j ↦ by
        rcases eq_or_ne j i₀ with rfl | hj
        · simpa using Subring.mem_center_iff.mp haxZ (g j)
        · simp [Pi.single_eq_of_ne hj]
    · exact fun h ↦ hax0 (by simpa using congrFun h i₀)

/-- Factor extraction from a centrally essential indexed product onto any nontrivial coordinate. -/
theorem IsCentrallyEssential.eval {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    [Ring.IsCentrallyEssential (∀ i, A i)] (i : ι) [Nontrivial (A i)] :
    Ring.IsCentrallyEssential (A i) where
  nontrivial' := inferInstance
  exists_mul_mem_center' a ha := by
    classical
    obtain ⟨x, hxZ, _, haxZ, hax0⟩ :=
      IsCentrallyEssential.exists_mul_mem_center (R := ∀ j, A j) (a := Pi.single i a) fun h ↦
        ha (by simpa using congrFun h i)
    have hxi : x i ∈ Subring.center (A i) := Subring.mem_center_iff.mpr fun g ↦ by
      simpa using congrFun (Subring.mem_center_iff.mp hxZ (Pi.single i g)) i
    have haxi : a * x i ∈ Subring.center (A i) := Subring.mem_center_iff.mpr fun g ↦ by
      simpa using congrFun (Subring.mem_center_iff.mp haxZ (Pi.single i g)) i
    have haxi0 : a * x i ≠ 0 := fun h0 ↦ hax0 <| funext fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simpa using h0
      · simp [Pi.single_eq_of_ne hj]
    exact ⟨x i, hxi, fun hx0 ↦ haxi0 (by rw [hx0, mul_zero]), haxi, haxi0⟩

end Ring

namespace Pi

/-- A nonempty indexed product of nontrivial rings is centrally essential if and only if each
factor is centrally essential. -/
theorem isCentrallyEssential_iff {ι : Type*} [Nonempty ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Nontrivial (A i)] :
    Ring.IsCentrallyEssential (∀ i, A i) ↔ ∀ i, Ring.IsCentrallyEssential (A i) :=
  ⟨fun _ i ↦ Ring.IsCentrallyEssential.eval i, fun _ ↦ inferInstance⟩

end Pi

namespace Ring

/-- Opposite rings of centrally essential rings are centrally essential. -/
instance instIsCentrallyEssentialMulOpposite {R : Type*} [Ring R]
    [Ring.IsCentrallyEssential R] : Ring.IsCentrallyEssential Rᵐᵒᵖ where
  nontrivial' := have : Nontrivial R := IsCentrallyEssential.toNontrivial; inferInstance
  exists_mul_mem_center' a ha := by
    have ha0 : a.unop ≠ 0 := fun h ↦ ha (MulOpposite.unop_injective (by simpa using h))
    obtain ⟨x, hxZ, hx0, haxZ, hax0⟩ := IsCentrallyEssential.exists_mul_mem_center ha0
    have hax_eq : a * MulOpposite.op x = MulOpposite.op (a.unop * x) := by
      have hcomm : x * a.unop = a.unop * x := (Subring.mem_center_iff.mp hxZ a.unop).symm
      calc a * MulOpposite.op x = MulOpposite.op (x * a.unop) := by rfl
        _ = MulOpposite.op (a.unop * x) := congrArg MulOpposite.op hcomm
    refine ⟨MulOpposite.op x, ?_, fun h ↦ hx0 (MulOpposite.op_injective (by simpa using h)),
      ?_, ?_⟩
    · exact Subring.mem_center_iff.mpr fun g ↦ congrArg MulOpposite.op
        (Subring.mem_center_iff.mp hxZ g.unop).symm
    · rw [hax_eq]
      exact Subring.mem_center_iff.mpr fun g ↦ congrArg MulOpposite.op
        (Subring.mem_center_iff.mp haxZ g.unop).symm
    · rw [hax_eq]
      exact fun h ↦ hax0 (MulOpposite.op_injective (by simpa using h))

end Ring

namespace MulOpposite

/-- The opposite ring `Rᵐᵒᵖ` is centrally essential if and only if `R` is centrally essential. -/
theorem isCentrallyEssential_iff {R : Type*} [Ring R] :
    Ring.IsCentrallyEssential Rᵐᵒᵖ ↔ Ring.IsCentrallyEssential R :=
  ⟨fun h ↦ (RingEquiv.isCentrallyEssential_iff (_root_.RingEquiv.opOp R)).mpr
      (@Ring.instIsCentrallyEssentialMulOpposite Rᵐᵒᵖ _ h),
    fun h ↦ @Ring.instIsCentrallyEssentialMulOpposite R _ h⟩

end MulOpposite

namespace IsIdempotentElem

/-- Any nontrivial corner `e R e` cut out by a nonzero central idempotent `e` of a centrally
essential ring is centrally essential. -/
theorem isCentrallyEssential_corner {R : Type*} [Ring R]
    [Ring.IsCentrallyEssential R] {e : R} (he : _root_.IsIdempotentElem e)
    (hce : e ∈ Subring.center R) (he0 : e ≠ 0) :
    Ring.IsCentrallyEssential he.Corner where
  nontrivial' := ⟨1, 0, fun h ↦ he0 (by simpa using congrArg Subtype.val h)⟩
  exists_mul_mem_center' a ha := by
    have ha0 : a.1 ≠ 0 := fun h ↦ ha (Subtype.ext h)
    obtain ⟨x, hxZ, _, haxZ, hax0⟩ := Ring.IsCentrallyEssential.exists_mul_mem_center ha0
    let xc := he.compress x
    have hxc_val : xc.1 = e * x * e := IsIdempotentElem.val_compress he x
    have hae : a.1 * e = a.1 := he.corner_val_mul a
    have hex : e * x = x * e := (Subring.mem_center_iff.mp hce x).symm
    have haxc_val : (a * xc).1 = a.1 * x := by
      have h1 : (a * xc).1 = a.1 * (e * x * e) := by
        rw [IsIdempotentElem.Corner.val_mul, hxc_val]
      rw [h1]
      calc a.1 * (e * x * e) = (a.1 * e) * (x * e) := by noncomm_ring
        _ = a.1 * (e * x) := by rw [hae, hex]
        _ = (a.1 * e) * x := (mul_assoc _ e x).symm
        _ = a.1 * x := by rw [hae]
    have hxcZ : xc ∈ Subring.center he.Corner :=
      Subring.mem_center_iff.mpr fun g ↦ Subtype.ext <| by
        have hge : g.1 * e = g.1 := he.corner_val_mul g
        have heg : e * g.1 = g.1 := he.mul_corner_val g
        have hgx : g.1 * x = x * g.1 := Subring.mem_center_iff.mp hxZ g.1
        have hlhs : (g * xc).1 = g.1 * (e * x * e) := by
          rw [IsIdempotentElem.Corner.val_mul, hxc_val]
        have hrhs : (xc * g).1 = (e * x * e) * g.1 := by
          rw [IsIdempotentElem.Corner.val_mul, hxc_val]
        rw [hlhs, hrhs]
        calc g.1 * (e * x * e) = (g.1 * e) * (x * e) := by noncomm_ring
          _ = g.1 * (e * x) := by rw [hge, hex]
          _ = (g.1 * e) * x := (mul_assoc _ e x).symm
          _ = x * (e * g.1) := by rw [hge, hgx, heg]
          _ = (e * x) * g.1 := by rw [hex]; noncomm_ring
          _ = (e * x * e) * g.1 := by
            conv_lhs => rw [← heg]
            noncomm_ring
    have haxcZ : a * xc ∈ Subring.center he.Corner := Subring.mem_center_iff.mpr fun g ↦
      Subtype.ext <| by
        have hlhs : (g * (a * xc)).1 = g.1 * (a * xc).1 :=
          IsIdempotentElem.Corner.val_mul g (a * xc)
        have hrhs : (a * xc * g).1 = (a * xc).1 * g.1 :=
          IsIdempotentElem.Corner.val_mul (a * xc) g
        rw [hlhs, hrhs, haxc_val]
        exact Subring.mem_center_iff.mp haxZ g.1
    have haxc0 : a * xc ≠ 0 := fun h ↦ hax0 (by simpa [haxc_val] using congrArg Subtype.val h)
    exact ⟨xc, hxcZ, fun hx0 ↦ haxc0 (by rw [hx0, mul_zero]), haxcZ, haxc0⟩

end IsIdempotentElem

end Permanence

namespace Ring

/-! ### Centrality of idempotents and semiprime commutativity -/

section Structure

variable {R : Type*} [Ring R]

/-- **Idempotent Centrality**: every centrally essential ring is abelian
(`Ring.IsIdempotentCentral`), i.e., every idempotent element lies in the center. -/
instance (priority := 100) IsCentrallyEssential.toIsIdempotentCentral
    [Ring.IsCentrallyEssential R] : Ring.IsIdempotentCentral R :=
  Ring.isIdempotentCentral_iff_mul_mul_one_sub_eq_zero.mpr fun e x he ↦ by
    by_contra hne
    obtain ⟨z, hzZ, _, hyZ, hy0⟩ := IsCentrallyEssential.exists_mul_mem_center hne
    set y : R := e * x * (1 - e) * z
    have hey : e * y = y := by
      dsimp [y]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, he.eq]
    have hze : z * e = e * z := (Subring.mem_center_iff.mp hzZ e).symm
    have hye : y * e = 0 := calc
      y * e = (e * x) * (((1 - e) * z) * e) := by dsimp [y]; noncomm_ring
      _ = (e * x) * (((1 - e) * e) * z) := by
          calc (e * x) * (((1 - e) * z) * e) = (e * x) * ((1 - e) * (z * e)) := by noncomm_ring
            _ = (e * x) * ((1 - e) * (e * z)) := by rw [hze]
            _ = (e * x) * (((1 - e) * e) * z) := by noncomm_ring
      _ = 0 := by rw [he.one_sub_mul_self, zero_mul, mul_zero]
    have hcomm : e * y = y * e := Subring.mem_center_iff.mp hyZ e
    exact hy0 (hey.symm.trans (hcomm.trans hye))

/-- Every semiprime centrally essential ring is reduced (`a ^ 2 = 0 → a = 0`). -/
theorem IsCentrallyEssential.isReduced_of_isSemiprimeRing [Ring.IsCentrallyEssential R]
    [IsSemiprimeRing R] : IsReduced R := by
  have hsq : ∀ x : R, x * x = 0 → x = 0 := fun x hx ↦ by
    by_contra hx0
    obtain ⟨z, _, _, hyZ, hy0⟩ := IsCentrallyEssential.exists_mul_mem_center hx0
    set y : R := x * z
    have hxy : x * y = 0 := by
      dsimp [y]
      rw [← mul_assoc, hx, zero_mul]
    have hyx : y * x = 0 := (Subring.mem_center_iff.mp hyZ x).symm.trans hxy
    have hy2 : y * y = 0 := calc
      y * y = (y * x) * z := by dsimp [y]; noncomm_ring
      _ = 0 := by rw [hyx, zero_mul]
    have hsemi : ∀ r : R, y * r * y = 0 := fun r ↦ calc
      y * r * y = y * (r * y) := mul_assoc y r y
      _ = y * (y * r) := by rw [Subring.mem_center_iff.mp hyZ r]
      _ = (y * y) * r := (mul_assoc y y r).symm
      _ = 0 := by rw [hy2, zero_mul]
    exact hy0 (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp ‹IsSemiprimeRing R› y hsemi)
  have hpow : ∀ n : ℕ, ∀ x : R, x ^ n = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx; simp at hx
    | succ k ih =>
      intro x hx
      rcases k with _ | k
      · simpa using hx
      · refine ih x (hsq (x ^ (k + 1)) ?_)
        rw [← pow_add]
        have hexp : k + 1 + 1 ≤ (k + 1) + (k + 1) := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hexp
        rw [ht, pow_add, hx, zero_mul]
  exact ⟨fun a ⟨n, hn⟩ ↦ hpow n a hn⟩

/-- Every reduced centrally essential ring is commutative. -/
theorem IsCentrallyEssential.mul_comm_of_isReduced [Ring.IsCentrallyEssential R] [IsReduced R]
    (a b : R) : a * b = b * a := by
  set c : R := a * b - b * a
  suffices hc : c = 0 from sub_eq_zero.mp hc
  by_contra hc0
  obtain ⟨z₁, hz₁Z, _, hwZ, hw0⟩ := IsCentrallyEssential.exists_mul_mem_center hc0
  set w : R := c * z₁
  have haw : a * w = w * a := Subring.mem_center_iff.mp hwZ a
  by_cases hbw : b * w = 0
  · have hcw : c * w = 0 := calc
      c * w = a * (b * w) - b * (a * w) := by dsimp [c]; noncomm_ring
      _ = a * (b * w) - (b * w) * a := by
          calc a * (b * w) - b * (a * w) = a * (b * w) - b * (w * a) := by rw [haw]
            _ = a * (b * w) - (b * w) * a := by noncomm_ring
      _ = 0 := by rw [hbw, mul_zero, zero_mul, sub_self]
    have hwz₁ : w * z₁ = z₁ * w := Subring.mem_center_iff.mp hz₁Z w
    have hw2 : w ^ 2 = 0 := by
      rw [sq]
      calc w * w = (c * z₁) * w := rfl
        _ = (c * w) * z₁ := by rw [mul_assoc, ← hwz₁, ← mul_assoc]
        _ = 0 := by rw [hcw, zero_mul]
    exact hw0 (IsReduced.eq_zero w ⟨2, hw2⟩)
  · obtain ⟨z₂, hz₂Z, _, huZ, hu0⟩ := IsCentrallyEssential.exists_mul_mem_center hbw
    set u : R := b * w * z₂
    have hbwz : b * (w * z₂) = u := (mul_assoc b w z₂).symm
    have hwzZ : w * z₂ ∈ Subring.center R := Subring.mul_mem _ hwZ hz₂Z
    have hcwz : c * (w * z₂) = 0 := calc
      c * (w * z₂) = a * (b * (w * z₂)) - b * (a * (w * z₂)) := by dsimp [c]; noncomm_ring
      _ = a * u - b * ((w * z₂) * a) := by rw [hbwz, Subring.mem_center_iff.mp hwzZ a]
      _ = a * u - u * a := by
          have hbwa : b * ((w * z₂) * a) = u * a := by rw [← mul_assoc b (w * z₂) a, hbwz]
          rw [hbwa]
      _ = 0 := by rw [Subring.mem_center_iff.mp huZ a, sub_self]
    have hzZ : z₁ * z₂ ∈ Subring.center R := Subring.mul_mem _ hz₁Z hz₂Z
    have hwz2 : (w * z₂) ^ 2 = 0 := by
      rw [sq]
      calc (w * z₂) * (w * z₂) = c * (w * z₂) * (z₁ * z₂) := by
            dsimp [w]
            calc ((c * z₁) * z₂) * (w * z₂) = c * ((z₁ * z₂) * (w * z₂)) := by noncomm_ring
              _ = c * ((w * z₂) * (z₁ * z₂)) := by
                  rw [(Subring.mem_center_iff.mp hzZ (w * z₂)).symm]
              _ = c * (w * z₂) * (z₁ * z₂) := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hcwz, zero_mul]
    have hwz0 : w * z₂ = 0 := IsReduced.eq_zero _ ⟨2, hwz2⟩
    exact hu0 (by rw [← hbwz, hwz0, mul_zero])

/-- **Semiprime Commutativity**: every semiprime centrally essential ring is commutative. -/
theorem IsCentrallyEssential.mul_comm_of_isSemiprimeRing [Ring.IsCentrallyEssential R]
    [IsSemiprimeRing R] (a b : R) : a * b = b * a :=
  have : IsReduced R := IsCentrallyEssential.isReduced_of_isSemiprimeRing
  IsCentrallyEssential.mul_comm_of_isReduced a b

/-- Commutative ring structure on a semiprime centrally essential ring. -/
@[instance_reducible]
def IsCentrallyEssential.commRingOfSemiprime [Ring.IsCentrallyEssential R]
    [IsSemiprimeRing R] : CommRing R where
  __ := ‹Ring R›
  mul_comm := IsCentrallyEssential.mul_comm_of_isSemiprimeRing

/-- Any noncommutative centrally essential ring has nonzero Jacobson radical. -/
theorem IsCentrallyEssential.jacobson_ne_bot_of_exists_mul_ne_mul [Ring.IsCentrallyEssential R]
    (hnc : ∃ a b : R, a * b ≠ b * a) :
    Ring.jacobson R ≠ ⊥ := by
  intro hJ
  have : IsSemiprimeRing R := isSemiprimeRing_of_jacobson_eq_bot hJ
  obtain ⟨a, b, hab⟩ := hnc
  exact hab (IsCentrallyEssential.mul_comm_of_isSemiprimeRing a b)

/-- In any local ring `R` with `Ring.jacobson R ≠ ⊥`, the left annihilator of `Ring.jacobson R` is
contained in `Ring.jacobson R` (since any element outside `Ring.jacobson R` is a unit). -/
theorem leftAnnihilator_jacobson_le_jacobson_of_isLocalRing [IsLocalRing R]
    (hJ : Ring.jacobson R ≠ ⊥) :
    Ring.leftAnnihilator (Ring.jacobson R : Set R) ≤ Ring.jacobson R := by
  intro z hz
  by_contra hzJ
  have hunit : IsUnit z := by
    rwa [TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit, not_not] at hzJ
  obtain ⟨u, rfl⟩ := hunit
  apply hJ
  rw [eq_bot_iff]
  intro j hj
  have huz : (u : R) * j = 0 := (Ring.mem_leftAnnihilator.mp hz) j hj
  have hj0 : j = 0 := calc
    j = (↑u⁻¹ : R) * ((u : R) * j) := by rw [← mul_assoc, u.inv_mul, one_mul]
    _ = 0 := by rw [huz, mul_zero]
  simpa using hj0

/-- In any semiprimary centrally essential ring with `Ring.jacobson R ≠ ⊥`, there is a nonzero
central element lying simultaneously in `Ring.jacobson R` and in
`Ring.leftAnnihilator (Ring.jacobson R : Set R)`. -/
theorem IsCentrallyEssential.exists_ne_zero_mem_center_jacobson_leftAnnihilator
    [Ring.IsCentrallyEssential R] [IsSemiprimaryRing R] (hJ : Ring.jacobson R ≠ ⊥) :
    ∃ z : R, z ≠ 0 ∧ z ∈ Subring.center R ∧ z ∈ Ring.jacobson R ∧
      z ∈ Ring.leftAnnihilator (Ring.jacobson R : Set R) := by
  classical
  obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  let P : ℕ → Prop := fun n ↦ Ring.jacobson R ^ n = ⊥
  have hexP : ∃ n : ℕ, P n := ⟨m, hm⟩
  let k := Nat.find hexP
  have hk0 : Ring.jacobson R ^ k = ⊥ := Nat.find_spec hexP
  have hk_ge2 : 2 ≤ k := by
    by_contra hklt
    rcases (by omega : k = 0 ∨ k = 1) with hk | hk
    · have hk_top : Ring.jacobson R ^ k = ⊤ := by rw [hk]; simp
      exact top_ne_bot (hk_top.symm.trans hk0)
    · have hk_j : Ring.jacobson R ^ k = Ring.jacobson R := by rw [hk, Submodule.pow_one]
      exact hJ (hk_j.symm.trans hk0)
  have hkpred : Ring.jacobson R ^ (k - 1) ≠ ⊥ := Nat.find_min hexP (m := k - 1) (by omega)
  have hex : ∃ a : R, a ∈ Ring.jacobson R ^ (k - 1) ∧ a ≠ 0 := by
    by_contra! h0
    exact hkpred (eq_bot_iff.mpr fun a ha ↦ Ideal.mem_bot.mpr (h0 a ha))
  obtain ⟨a, haJ, ha0⟩ := hex
  obtain ⟨x, _, _, hyZ, hy0⟩ := IsCentrallyEssential.exists_mul_mem_center ha0
  have htwo : (Ring.jacobson R ^ (k - 1)).IsTwoSided := inferInstance
  have hyJk : a * x ∈ Ring.jacobson R ^ (k - 1) :=
    htwo.mul_mem_of_left x haJ
  have hleJ : Ring.jacobson R ^ (k - 1) ≤ Ring.jacobson R :=
    Ideal.pow_le_self (by omega)
  have hyann : a * x ∈ Ring.leftAnnihilator (Ring.jacobson R : Set R) := by
    rw [Ring.mem_leftAnnihilator]
    intro j hj
    have hmul : (a * x) * j ∈ Ring.jacobson R ^ ((k - 1) + 1) := by
      rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul hyJk hj
    rw [Nat.sub_add_cancel (by omega), hk0] at hmul
    exact Ideal.mem_bot.mp hmul
  exact ⟨a * x, hy0, hyZ, hleJ hyJk, hyann⟩

end Structure

/-! ### Domain and separation witnesses -/

/-- `ZMod 2` is centrally essential, being nontrivial and commutative. -/
theorem isCentrallyEssential_zmod_two : Ring.IsCentrallyEssential (ZMod 2) :=
  inferInstance

/-- `PUnit` is not centrally essential, failing nontriviality. -/
theorem not_isCentrallyEssential_punit : ¬ Ring.IsCentrallyEssential PUnit := fun h ↦
  @false_of_nontrivial_of_subsingleton PUnit h.toNontrivial _

end Ring

namespace Matrix

/-- The `2 × 2` matrix ring `Matrix (Fin 2) (Fin 2) (ZMod 2)` is not centrally essential since it
is simple/semiprime yet noncommutative. -/
theorem not_isCentrallyEssential_fin_two_zmod_two :
    ¬ Ring.IsCentrallyEssential (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro hce
  have hE : IsIdempotentElem (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2)) := by
    simp [IsIdempotentElem]
  have hcomm := (Ring.IsIdempotentCentral.commute_of_isIdempotentElem hE
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2))).eq
  have h01 := congrFun (congrFun hcomm 0) 1
  simp at h01

/-- The `2 × 2` upper-triangular matrix ring over `ZMod 2` is not centrally essential since `E₀₀`
is a noncentral idempotent. -/
theorem not_isCentrallyEssential_blockTriangular_fin_two_zmod_two :
    ¬ Ring.IsCentrallyEssential
      (Matrix.blockTriangularSubalgebra (ZMod 2) (ZMod 2) (id : Fin 2 → Fin 2)) := by
  intro hce
  let T := Matrix.blockTriangularSubalgebra (ZMod 2) (ZMod 2) (id : Fin 2 → Fin 2)
  let E00 : T := ⟨Matrix.single 0 0 1, Matrix.blockTriangular_single (b := id) (by decide) 1⟩
  let E01 : T := ⟨Matrix.single 0 1 1, Matrix.blockTriangular_single (b := id) (by decide) 1⟩
  have hE00 : IsIdempotentElem E00 := Subtype.ext (by simp [E00])
  have hcomm := congrArg Subtype.val
    ((Ring.IsIdempotentCentral.commute_of_isIdempotentElem hE00 E01).eq)
  have h01 := congrFun (congrFun hcomm 0) 1
  simp [E00, E01] at h01

end Matrix

end PaperLib
